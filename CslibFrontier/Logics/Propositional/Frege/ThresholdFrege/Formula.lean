/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.TreeKEval.DMFrege

/-!
# Threshold De Morgan formulas (`TCFormula`)

This module defines unbounded-fan-in De Morgan formulas over ordered input lists augmented with
exact counting threshold gates `Th_k(f₁, …, fₘ)` (`Cslib.Logic.PL.TCFormula.atLeast`), together
with Boolean evaluation, pushed-down De Morgan/threshold negation, syntax-tree node count
(`TCFormula.subSize`, counting each indexed threshold gate as a single symbol), connective depth
(`TCFormula.depth`), and exact structure-preserving embeddings from `PHP.DMFormula` and CNF clauses.

## Main definitions

* `Cslib.Logic.PL.TCFormula`: threshold De Morgan formulas (`lit`, `or`, `and`, `atLeast`).
* `Cslib.Logic.PL.TCFormula.eval`, `Cslib.Logic.PL.TCFormula.neg`,
  `Cslib.Logic.PL.TCFormula.subSize`, `Cslib.Logic.PL.TCFormula.depth`: semantics, pushed-down
  negation, syntax-tree node count, and connective depth.
* `Cslib.Logic.PL.TCFormula.ofDM`, `Cslib.Logic.PL.TCFormula.ofClause`: exact embeddings of
  `PHP.DMFormula` and CNF clauses into `TCFormula`.

## Main results

* `Cslib.Logic.PL.TCFormula.eval_neg`, `Cslib.Logic.PL.TCFormula.subSize_neg`,
  `Cslib.Logic.PL.TCFormula.depth_neg`: exact Boolean duality, size invariance, and depth
  invariance of pushed-down negation across all threshold parameters `k : ℕ`.
* `Cslib.Logic.PL.TCFormula.ofDM_neg`, `Cslib.Logic.PL.TCFormula.eval_ofDM`,
  `Cslib.Logic.PL.TCFormula.subSize_ofDM`, `Cslib.Logic.PL.TCFormula.depth_ofDM`: exact
  preservation of negation, semantics, tree-node size, and depth under `TCFormula.ofDM`.

## References

* [M. L. Bonet, T. Pitassi, R. Raz, *On interpolation and automatization for Frege systems*]
  [BonetPitassiRaz2000]
-/

public section

namespace Cslib.Logic.PL

open Cslib.Logic.PL.PHP

/-- Unbounded-fan-in De Morgan formulas over ordered input lists augmented with exact threshold
gates `Th_k(fs)`. The empty disjunction `.or []` represents `⊥` and the empty conjunction
`.and []` represents `⊤`. `atLeast k fs` holds iff at least `k` formulas in `fs` (counted with
multiplicity) evaluate to `true`. -/
inductive TCFormula (V : Type*) where
  /-- A literal `(v, true)` (positive) or `(v, false)` (negated). -/
  | lit (v : V) (pos : Bool)
  /-- Unbounded-fan-in disjunction. -/
  | or (fs : List (TCFormula V))
  /-- Unbounded-fan-in conjunction. -/
  | and (fs : List (TCFormula V))
  /-- Threshold gate: at least `k` formulas in `fs` evaluate to `true`. -/
  | atLeast (k : ℕ) (fs : List (TCFormula V))

namespace TCFormula

variable {V : Type*}

/-- Boolean evaluation of a threshold De Morgan formula. -/
def eval (σ : V → Bool) : TCFormula V → Bool
  | .lit v pos => if pos then σ v else !σ v
  | .or fs => fs.attach.any fun ⟨f, _⟩ => f.eval σ
  | .and fs => fs.attach.all fun ⟨f, _⟩ => f.eval σ
  | .atLeast k fs => decide (k ≤ fs.attach.countP fun ⟨f, _⟩ => f.eval σ)

@[simp] theorem eval_lit (σ : V → Bool) (v : V) (pos : Bool) :
    (TCFormula.lit v pos).eval σ = if pos then σ v else !σ v := by
  rw [eval]

@[simp] theorem eval_or (σ : V → Bool) (fs : List (TCFormula V)) :
    (TCFormula.or fs).eval σ = fs.any (eval σ) := by
  simp [eval]

@[simp] theorem eval_and (σ : V → Bool) (fs : List (TCFormula V)) :
    (TCFormula.and fs).eval σ = fs.all (eval σ) := by
  simp [eval]

@[simp] theorem eval_atLeast (σ : V → Bool) (k : ℕ) (fs : List (TCFormula V)) :
    (TCFormula.atLeast k fs).eval σ = decide (k ≤ fs.countP (eval σ)) := by
  simp [eval]

/-- Negation pushed down to literals via De Morgan's laws and threshold duality:
`¬(Th_k(fs)) = Th_{|fs| + 1 - k}(fs.map neg)`.

Exact Boolean duality (`TCFormula.eval_neg`) holds for every threshold `k : ℕ`. Syntactic
involution `f.neg.neg = f` holds when every threshold satisfies `k ≤ fs.length + 1`; above arity,
truncated `ℕ` subtraction clamps the dual threshold to `0` and double negation normalizes it to
`fs.length + 1` (for example, `(TCFormula.atLeast 2 []).neg.neg = TCFormula.atLeast 1 []`),
preserving Boolean equivalence. -/
def neg : TCFormula V → TCFormula V
  | .lit v pos => .lit v (!pos)
  | .or fs => .and (fs.attach.map fun ⟨f, _⟩ => f.neg)
  | .and fs => .or (fs.attach.map fun ⟨f, _⟩ => f.neg)
  | .atLeast k fs => .atLeast (fs.length + 1 - k) (fs.attach.map fun ⟨f, _⟩ => f.neg)

@[simp] theorem neg_lit (v : V) (pos : Bool) : (lit v pos).neg = lit v (!pos) := by
  rw [neg]

@[simp] theorem neg_or (fs : List (TCFormula V)) : (TCFormula.or fs).neg = .and (fs.map neg) := by
  simp [neg]

@[simp] theorem neg_and (fs : List (TCFormula V)) : (TCFormula.and fs).neg = .or (fs.map neg) := by
  simp [neg]

@[simp] theorem neg_atLeast (k : ℕ) (fs : List (TCFormula V)) :
    (TCFormula.atLeast k fs).neg = .atLeast (fs.length + 1 - k) (fs.map neg) := by
  simp [neg]

/-- Exact Boolean duality of `TCFormula.neg`, including all threshold parameters `k : ℕ`. -/
@[simp] theorem eval_neg (σ : V → Bool) : ∀ f : TCFormula V, f.neg.eval σ = !f.eval σ
  | .lit _ pos => by cases pos <;> simp
  | .or fs => by
    have : ∀ g ∈ fs, g.neg.eval σ = !g.eval σ := fun g _ => eval_neg σ g
    grind [neg_or, eval_and, eval_or, List.all_map, List.all_eq_true, List.any_eq_false]
  | .and fs => by
    have : ∀ g ∈ fs, g.neg.eval σ = !g.eval σ := fun g _ => eval_neg σ g
    grind [neg_and, eval_or, eval_and, List.any_map, List.any_eq_true, List.all_eq_false]
  | .atLeast k fs => by
    have hcongr : fs.countP (eval σ ∘ neg) = fs.countP (!eval σ ·) :=
      List.countP_congr fun g _ => by simp [eval_neg σ g]
    have hsum := List.length_eq_countP_add_countP (eval σ) (l := fs)
    simp only [neg_atLeast, eval_atLeast, List.countP_map, hcongr] at hsum ⊢
    grind

/-- Syntax-tree size (number of nodes) of a `TCFormula`, counting each indexed threshold gate
`atLeast k fs` as a single symbol. -/
def subSize : TCFormula V → ℕ
  | .lit _ _ => 1
  | .or fs => 1 + (fs.attach.map fun ⟨f, _⟩ => f.subSize).sum
  | .and fs => 1 + (fs.attach.map fun ⟨f, _⟩ => f.subSize).sum
  | .atLeast _ fs => 1 + (fs.attach.map fun ⟨f, _⟩ => f.subSize).sum

@[simp] theorem subSize_lit (v : V) (pos : Bool) : (TCFormula.lit v pos).subSize = 1 := by
  rw [subSize]

@[simp] theorem subSize_or (fs : List (TCFormula V)) :
    (TCFormula.or fs).subSize = 1 + (fs.map subSize).sum := by
  simp [subSize]

@[simp] theorem subSize_and (fs : List (TCFormula V)) :
    (TCFormula.and fs).subSize = 1 + (fs.map subSize).sum := by
  simp [subSize]

@[simp] theorem subSize_atLeast (k : ℕ) (fs : List (TCFormula V)) :
    (TCFormula.atLeast k fs).subSize = 1 + (fs.map subSize).sum := by
  simp [subSize]

theorem subSize_pos (f : TCFormula V) : 0 < f.subSize := by
  cases f <;> simp [Nat.add_pos_left]

@[simp] theorem subSize_neg : ∀ f : TCFormula V, f.neg.subSize = f.subSize
  | .lit _ _ => by simp
  | .or fs | .and fs | .atLeast _ fs => by
    simp [List.map_map, List.map_congr_left (l := fs) (f := subSize ∘ neg) fun g _ => subSize_neg g]

/-- Connective depth of a `TCFormula` (literals and nullary connectives have depth `0`). -/
def depth : TCFormula V → ℕ
  | .lit _ _ => 0
  | .or [] => 0
  | .or (f :: fs) => 1 + ((f :: fs).attach.map fun ⟨g, _⟩ => g.depth).foldr max 0
  | .and [] => 0
  | .and (f :: fs) => 1 + ((f :: fs).attach.map fun ⟨g, _⟩ => g.depth).foldr max 0
  | .atLeast _ [] => 0
  | .atLeast _ (f :: fs) => 1 + ((f :: fs).attach.map fun ⟨g, _⟩ => g.depth).foldr max 0

@[simp] theorem depth_lit (v : V) (pos : Bool) : (TCFormula.lit v pos).depth = 0 := by
  rw [depth]

@[simp] theorem depth_or_nil : (TCFormula.or ([] : List (TCFormula V))).depth = 0 := by
  rw [depth]

@[simp] theorem depth_and_nil : (TCFormula.and ([] : List (TCFormula V))).depth = 0 := by
  rw [depth]

@[simp] theorem depth_atLeast_nil (k : ℕ) :
    (TCFormula.atLeast k ([] : List (TCFormula V))).depth = 0 := by
  rw [depth]

@[simp] theorem depth_or_cons (f : TCFormula V) (fs : List (TCFormula V)) :
    (TCFormula.or (f :: fs)).depth = 1 + ((f :: fs).map depth).foldr max 0 := by
  simp [depth]

@[simp] theorem depth_and_cons (f : TCFormula V) (fs : List (TCFormula V)) :
    (TCFormula.and (f :: fs)).depth = 1 + ((f :: fs).map depth).foldr max 0 := by
  simp [depth]

@[simp] theorem depth_atLeast_cons (k : ℕ) (f : TCFormula V) (fs : List (TCFormula V)) :
    (TCFormula.atLeast k (f :: fs)).depth = 1 + ((f :: fs).map depth).foldr max 0 := by
  simp [depth]

private theorem foldr_max_le_iff {fs : List (TCFormula V)} {k : ℕ} :
    (fs.map depth).foldr max 0 ≤ k ↔ ∀ f ∈ fs, f.depth ≤ k := by
  induction fs <;> simp_all

theorem depth_or_le {fs : List (TCFormula V)} {d : ℕ} (h : ∀ f ∈ fs, f.depth ≤ d) :
    (TCFormula.or fs).depth ≤ d + 1 := by
  cases fs <;> simp only [depth_or_nil, depth_or_cons, Nat.zero_le, Nat.add_comm 1,
    Nat.succ_le_succ_iff, foldr_max_le_iff]
  exact h

theorem depth_and_le {fs : List (TCFormula V)} {d : ℕ} (h : ∀ f ∈ fs, f.depth ≤ d) :
    (TCFormula.and fs).depth ≤ d + 1 :=
  (by cases fs <;> simp : (TCFormula.and fs).depth = (TCFormula.or fs).depth) ▸ depth_or_le h

theorem depth_atLeast_le {k : ℕ} {fs : List (TCFormula V)} {d : ℕ}
    (h : ∀ f ∈ fs, f.depth ≤ d) : (TCFormula.atLeast k fs).depth ≤ d + 1 :=
  (by cases fs <;> simp : (TCFormula.atLeast k fs).depth = (TCFormula.or fs).depth) ▸ depth_or_le h

theorem depth_lt_of_mem_or {f : TCFormula V} {fs : List (TCFormula V)} (h : f ∈ fs) :
    f.depth < (TCFormula.or fs).depth := by
  cases fs with
  | nil => cases h
  | cons a l =>
    exact (Nat.lt_succ_of_le (foldr_max_le_iff.mp le_rfl f h)).trans_eq (by simp [Nat.add_comm])

@[simp] theorem depth_neg : ∀ f : TCFormula V, f.neg.depth = f.depth
  | .lit _ _ | .or [] | .and [] | .atLeast _ [] => by simp
  | .or (g :: gs) | .and (g :: gs) | .atLeast _ (g :: gs) => by
    simp [List.map_map, depth_neg g,
      List.map_congr_left (l := gs) (f := depth ∘ neg) fun h _ => depth_neg h]

/-! ### Exact embedding of `DMFormula` and CNF clauses -/

/-- Exact embedding of an unbounded-fan-in De Morgan formula (`PHP.DMFormula`) into
`TCFormula`. -/
def ofDM : DMFormula V → TCFormula V
  | .lit v pos => .lit v pos
  | .or fs => .or (fs.attach.map fun ⟨f, _⟩ => ofDM f)
  | .and fs => .and (fs.attach.map fun ⟨f, _⟩ => ofDM f)

@[simp] theorem ofDM_lit (v : V) (pos : Bool) : ofDM (.lit v pos) = .lit v pos := by
  rw [ofDM]

@[simp] theorem ofDM_or (fs : List (DMFormula V)) : ofDM (.or fs) = .or (fs.map ofDM) := by
  simp [ofDM]

@[simp] theorem ofDM_and (fs : List (DMFormula V)) : ofDM (.and fs) = .and (fs.map ofDM) := by
  simp [ofDM]

@[simp] theorem ofDM_neg : ∀ f : DMFormula V, ofDM f.neg = (ofDM f).neg
  | .lit _ _ => by simp
  | .or fs | .and fs => by
    simp [List.map_map,
      List.map_congr_left (l := fs) (f := ofDM ∘ DMFormula.neg) fun g _ => ofDM_neg g]

@[simp] theorem eval_ofDM (σ : V → Bool) : ∀ f : DMFormula V, (ofDM f).eval σ = f.eval σ
  | .lit _ _ => by simp
  | .or fs => by
    have : ∀ g ∈ fs, (ofDM g).eval σ = g.eval σ := fun g _ => eval_ofDM σ g
    grind [ofDM_or, eval_or, DMFormula.eval_or, List.any_map, List.any_eq_true]
  | .and fs => by
    have : ∀ g ∈ fs, (ofDM g).eval σ = g.eval σ := fun g _ => eval_ofDM σ g
    grind [ofDM_and, eval_and, DMFormula.eval_and, List.all_map, List.all_eq_true]

@[simp] theorem subSize_ofDM : ∀ f : DMFormula V, (ofDM f).subSize = f.subSize
  | .lit _ _ => by simp
  | .or fs | .and fs => by
    simp [List.map_map,
      List.map_congr_left (l := fs) (f := subSize ∘ ofDM) fun g _ => subSize_ofDM g]

private theorem foldr_map_ofDM_eq {fs : List (DMFormula V)}
    (ih : ∀ h ∈ fs, (ofDM h).depth = h.depth) :
    ((fs.map ofDM).map depth).foldr max 0 = DMFormula.listDepth fs := by
  induction fs <;> simp_all

@[simp] theorem depth_ofDM : ∀ f : DMFormula V, (ofDM f).depth = f.depth
  | .lit _ _ | .or [] | .and [] => by simp
  | .or (g :: gs) | .and (g :: gs) => by
    simp only [ofDM_or, ofDM_and, List.map_cons, depth_or_cons, depth_and_cons,
      DMFormula.depth_or_cons, DMFormula.depth_and_cons, List.foldr_cons, DMFormula.listDepth_cons]
    rw [depth_ofDM g, foldr_map_ofDM_eq fun h _ => depth_ofDM h]

/-- A CNF clause encoded as a depth-`≤ 1` disjunction of `TCFormula` literals via
`TCFormula.ofDM ∘ DMFormula.ofClause`. -/
@[expose] def ofClause (c : Clause V) : TCFormula V :=
  ofDM (DMFormula.ofClause c)

theorem ofClause_eq_or (c : Clause V) :
    ofClause c = .or (c.map fun l => .lit l.1 l.2) := by
  simp [ofClause, DMFormula.ofClause, List.map_map, Function.comp_def]

@[simp] theorem eval_ofClause (σ : V → Bool) (c : Clause V) :
    (ofClause c).eval σ = c.eval σ := by
  rw [ofClause, eval_ofDM, DMFormula.eval_ofClause]

theorem depth_ofClause_le (c : Clause V) : (ofClause c).depth ≤ 1 := by
  simpa [ofClause] using DMFormula.depth_ofClause_le c

theorem subSize_ofClause (c : Clause V) : (ofClause c).subSize = 1 + c.length := by
  simp [ofClause_eq_or, List.map_map, Function.comp_def, List.map_const']

end TCFormula

end Cslib.Logic.PL
