/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Unification
public import Cslib.Foundations.Relation.Defs
import Cslib.Foundations.Relation.Basic
import CslibFrontier.Foundations.Relation.Acyclic

/-!
# Valid equivalences on a graph of subterms

In [DworkKanellakisMitchell1984], §2.2, a finite unifier exists exactly when a
valid equivalence identifies the two distinguished nodes. Here the nodes are
the subterms themselves, so all occurrences of the same variable share a node.
The node list is closed under `children`. Position `i` in this list of arguments
corresponds to DKM's arc number `i + 1`. We call the two input terms the roots
even if one is a subterm of the other.

The predicate `Unifiable` uses arbitrary substitutions into finite terms.
`mem_unifiable_iff_finite_support` recovers DKM's finite support convention.

## Main definitions

* `CorrespondenceEquivalence` is the paper's c-e relation. It propagates
  equality from parents to corresponding children.
* `Homogeneous` rules out different function symbols in a class.
* `QuotientChild` describes the arcs after coalescing equivalent nodes.
* `ValidEquivalence` is a homogeneous c-e relation with acyclic quotient.

## Main results

* `ValidEquivalence.of_subst` shows that equality after substitution is a valid equivalence.
* `ValidEquivalence.exists_subst` constructs a substitution identifying every related pair
  by evaluating classes from children to parents.
* `mem_unifiable_iff_validEquivalence` specializes these results to the two roots
  (Proposition 1, finite case, p. 39).
* `mem_unifiable_iff_of_isLeast` justifies the two tests in §3 (p. 42)
  on the least c-e relation identifying the roots.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984], §§2.1–2.2 and 3.
-/

public section

open Cslib.TermRewriting FirstOrder FirstOrder.Language
open Cslib.ForMathlib.Relation (acyclic_of_rank)
open Cslib.ForMathlib.Relation.Acyclic (exists_rank)

namespace Cslib.Complexity.Unification

variable {L : Language} {α : Type*}

/-- A correspondence that is also an equivalence (c-e relation,
[DworkKanellakisMitchell1984], p. 39). On a list closed under `children`,
all four conditions concern only pairs of nodes. The vertices can be
subterms or indices into a table of shared terms. -/
structure CorrespondenceEquivalence {V : Type*} (nodes : List V) (children : V → List V)
    (same : V → V → Prop) : Prop where
  /-- Every node is related to itself. -/
  refl : ∀ x ∈ nodes, same x x
  /-- Equality is symmetric. -/
  symm : ∀ x ∈ nodes, ∀ y ∈ nodes, same x y → same y x
  /-- Equality is transitive. -/
  trans : ∀ x ∈ nodes, ∀ y ∈ nodes, ∀ z ∈ nodes, same x y → same y z → same x z
  /-- Correspondence relates the children at each position present on both sides. -/
  args : ∀ x ∈ nodes, ∀ y ∈ nodes, same x y →
    ∀ p ∈ (children x).zip (children y), same p.1 p.2

/-- Two related applications must have the same head. A variable can join any class. -/
@[expose] def Homogeneous (nodes : List (L.Term α)) (same : L.Term α → L.Term α → Prop) : Prop :=
  ∀ x ∈ nodes, ∀ y ∈ nodes, same x y → isVar x ∨ isVar y ∨ root x = root y

/-- The class of `x` is a child of the class of `y` in DKM's reduced graph.
We allow any representative at either end. Reversing DKM's arcs preserves cycles
and makes a topological numbering visit children before parents. -/
@[expose] def QuotientChild (nodes : List (L.Term α)) (same : L.Term α → L.Term α → Prop)
    (x y : L.Term α) : Prop :=
  x ∈ nodes ∧ y ∈ nodes ∧ ∃ t ∈ nodes, ∃ u ∈ children t, same x u ∧ same t y

/-- A valid equivalence in the sense of [DworkKanellakisMitchell1984], p. 39.
Acyclicity excludes a nonempty path from any class to itself. -/
structure ValidEquivalence (nodes : List (L.Term α)) (same : L.Term α → L.Term α → Prop)
    : Prop extends CorrespondenceEquivalence nodes children same where
  /-- A class contains at most one function symbol. -/
  homogeneous : Homogeneous nodes same
  /-- Identifying nodes creates no cycle. -/
  acyclic : Relation.Acyclic (QuotientChild nodes same)

namespace ValidEquivalence

variable {nodes : List (L.Term α)} {same : L.Term α → L.Term α → Prop}

/-- Equality after substitution is a valid equivalence on any list of terms.
Each child's image is strictly smaller than its parent's, even after changing representatives. -/
theorem of_subst {β : Type*} (nodes : List (L.Term α)) (σ : α → L.Term β) :
    ValidEquivalence nodes (fun x y => x.subst σ = y.subst σ) where
  refl _ _ := rfl
  symm _ _ _ _ := Eq.symm
  trans _ _ _ _ _ _ := Eq.trans
  args x _ y _ h := by
    cases x <;> cases y <;> simp only [children_var, children_func, List.zip_nil_left,
      List.zip_nil_right, List.not_mem_nil, false_implies, implies_true]
    obtain ⟨rfl, _, ht⟩ := Term.func.inj h
    simp only [List.ofFn_eq_map, List.zip_map', List.forall_mem_map]
    exact fun i _ => congrFun (eq_of_heq ht) i
  homogeneous x _ y _ h := by
    cases x <;> cases y <;> simp only [isVar_var, isVar_func, Bool.false_eq_true,
      true_or, false_or]
    simpa only [Term.subst, root_func, Sum.inr.injEq] using congrArg root h
  acyclic := by
    apply acyclic_of_rank (f := fun x => termSize (x.subst σ))
    rintro x y ⟨_, _, t, _, u, hu, hx, hy⟩
    rw [hx, ← hy]
    obtain ⟨i, hi⟩ := mem_children_iff_atPos?.mp hu
    exact termSize_lt_of_mem_children
      (mem_children_iff_atPos?.mpr ⟨i, atPos?_subst_of_atPos? σ hi⟩)

-- A topological numbering may assign different ranks to different members
-- of a class. Use one representative per class to make the rank constant.
private theorem exists_level (h : ValidEquivalence nodes same) :
    ∃ level : L.Term α → ℕ, (∀ x ∈ nodes, level x < nodes.length) ∧
      (∀ x ∈ nodes, ∀ y ∈ nodes, same x y → level x = level y) ∧
      ∀ x ∈ nodes, ∀ y ∈ children x, y ∈ nodes → level y < level x := by
  classical
  obtain ⟨rank, bound, strict⟩ := exists_rank h.acyclic nodes.toFinset fun x y e =>
    ⟨List.mem_toFinset.mpr e.1, List.mem_toFinset.mpr e.2.1⟩
  let cls (x : L.Term α) := {t | t ∈ nodes ∧ same x t}
  let rep x := if hc : (cls x).Nonempty then hc.some else x
  have mem (x) (hx : x ∈ nodes) : rep x ∈ cls x := by
    have hc : (cls x).Nonempty := ⟨x, hx, h.refl x hx⟩
    simpa only [rep, dite_eq_left hc] using hc.some_mem
  refine ⟨fun x => rank (rep x), fun x hx =>
    lt_of_lt_of_le (bound _ (List.mem_toFinset.mpr (mem x hx).1))
      (List.toFinset_card_le _), ?_, ?_⟩
  · intro x hx y hy he
    have eq : cls x = cls y := by
      ext t
      exact and_congr_right fun ht => ⟨h.trans y hy x hx t ht (h.symm x hx y hy he),
        h.trans x hx y hy t ht he⟩
    have hc : (cls y).Nonempty := ⟨y, hy, h.refl y hy⟩
    simp only [rep, eq, dite_eq_left hc]
  · intro x hx y hy hmem
    obtain ⟨hr, he⟩ := mem y hmem
    exact strict _ _ ⟨hr, (mem x hx).1, x, hx, y, hy, h.symm y hmem _ hr he, (mem x hx).2⟩

-- Assign each application the value built from the previous values of its children.
-- Homogeneity fixes the head throughout the class. Correspondence fixes the arguments.
-- A class containing only variables keeps its old value.
private theorem lift_values (h : ValidEquivalence nodes same)
    (closed : ∀ x ∈ nodes, ∀ y ∈ children x, y ∈ nodes)
    (v : L.Term α → L.Term α) (hv : ∀ x ∈ nodes, ∀ y ∈ nodes, same x y → v x = v y) :
    ∃ w : L.Term α → L.Term α,
      (∀ x ∈ nodes, ∀ y ∈ nodes, same x y → w x = w y) ∧
      ∀ {n} (f : L.Functions n) (ts : Fin n → L.Term α),
        Term.func f ts ∈ nodes → w (.func f ts) = .func f (v ∘ ts) := by
  classical
  let values (x : L.Term α) : Set (L.Term α) :=
    {z | ∃ (n : ℕ) (f : L.Functions n) (ts : Fin n → L.Term α),
      Term.func f ts ∈ nodes ∧ same x (.func f ts) ∧ z = .func f (v ∘ ts)}
  let choose (s : Set (L.Term α)) (d : L.Term α) := if hs : s.Nonempty then hs.some else d
  refine ⟨fun x => choose (values x) (v x), ?_, ?_⟩
  · intro x hx y hy he
    have heq : values x = values y := by
      ext z
      refine exists_congr fun n => exists_congr fun f => exists_congr fun ts => ?_
      exact and_congr_right fun ht => and_congr_left fun _ =>
        ⟨h.trans y hy x hx _ ht (h.symm x hx y hy he), h.trans x hx y hy _ ht he⟩
    exact congrArg₂ choose heq (hv x hx y hy he)
  · intro n f ts ht
    have hs : (values (.func f ts)).Nonempty :=
      ⟨_, n, f, ts, ht, h.refl _ ht, rfl⟩
    simp only [choose, dite_eq_left hs]
    obtain ⟨m, g, us, hu, he, hz⟩ := hs.some_mem
    have hh := h.homogeneous _ ht _ hu he
    simp only [isVar_func, Bool.false_eq_true, false_or, root_func, Sum.inr.injEq,
      Sigma.mk.inj_iff] at hh
    obtain ⟨rfl, rfl⟩ := hh
    rw [hz]
    congr 1
    funext i
    have args := h.args _ ht _ hu he
    simp only [children_func, List.ofFn_eq_map, List.zip_map', List.forall_mem_map] at args
    exact (hv (ts i) (closed _ ht _ (by simp))
      (us i) (closed _ hu _ (by simp)) (args i (List.mem_finRange i))).symm

/-- On a list closed under children, a single substitution identifies every pair
of nodes related by a valid equivalence. -/
theorem exists_subst (h : ValidEquivalence nodes same)
    (closed : ∀ x ∈ nodes, ∀ y ∈ children x, y ∈ nodes) :
    ∃ σ : α → L.Term α, ∀ x ∈ nodes, ∀ y ∈ nodes, same x y → x.subst σ = y.subst σ := by
  by_cases hnil : nodes = []
  · exact ⟨Term.var, by simp [hnil]⟩
  obtain ⟨level, bound, agree, strict⟩ := h.exists_level
  have lower {n : ℕ} {f : L.Functions n} {ts : Fin n → L.Term α}
      (ht : Term.func f ts ∈ nodes) (i : Fin n) : level (ts i) < level (.func f ts) :=
    strict _ ht _ (by simp) (closed _ ht _ (by simp))
  -- Keep all values below the current level, so newly assigned applications have
  -- their final arguments. At level zero any common value will do.
  have stage (k : ℕ) : ∃ v : L.Term α → L.Term α,
      (∀ x ∈ nodes, ∀ y ∈ nodes, same x y → v x = v y) ∧
      ∀ {n} (f : L.Functions n) (ts : Fin n → L.Term α), Term.func f ts ∈ nodes →
        level (.func f ts) < k → v (.func f ts) = .func f (v ∘ ts) := by
    induction k with
    | zero =>
      exact ⟨fun _ => nodes.head hnil, fun _ _ _ _ _ => rfl,
        fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨v, hv, app⟩ := ih
      obtain ⟨w, hw, step⟩ := h.lift_values closed v hv
      let u x := if level x < k then v x else w x
      refine ⟨u, ?_, ?_⟩
      · intro x hx y hy he
        simp only [u, agree x hx y hy he, hv x hx y hy he, hw x hx y hy he]
      · intro n f ts ht hk
        have hu : u ∘ ts = v ∘ ts := by
          funext i
          exact ite_eq_left (lt_of_lt_of_le (lower ht i) (Nat.le_of_lt_succ hk))
        rw [hu]
        unfold u
        split
        · exact app f ts ht ‹_›
        · exact step f ts ht
  obtain ⟨v, hv, app⟩ := stage nodes.length
  let σ := v ∘ Term.var
  have eval (x : L.Term α) (hx : x ∈ nodes) : x.subst σ = v x := by
    induction x with
    | var => rfl
    | func f ts ih =>
      rw [app f ts hx (bound _ hx), Term.subst]
      exact congrArg (Term.func f) (funext fun i => ih i (closed _ hx _ (by simp)))
  exact ⟨σ, fun x hx y hy he => (eval x hx).trans ((hv x hx y hy he).trans (eval y hy).symm)⟩

end ValidEquivalence

/-- Proposition 1 of [DworkKanellakisMitchell1984], finite case on the subterm graph.
A unifier exists exactly when a valid equivalence identifies the roots. -/
theorem mem_unifiable_iff_validEquivalence (p : UnificationInstance L α)
    (nodes : List (L.Term α)) (hl : p.lhs ∈ nodes) (hr : p.rhs ∈ nodes)
    (closed : ∀ x ∈ nodes, ∀ y ∈ children x, y ∈ nodes) :
    p ∈ Unifiable L α ↔ ∃ same, ValidEquivalence nodes same ∧ same p.lhs p.rhs := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨_, ValidEquivalence.of_subst nodes σ, hσ⟩
  · rintro ⟨same, h, he⟩
    obtain ⟨σ, hσ⟩ := h.exists_subst closed
    exact ⟨σ, hσ _ hl _ hr he⟩

/-- The two tests of DKM's `naive-unification` (§3, p. 42) suffice on the least c-e
relation identifying the roots. Any clash or quotient cycle survives further identifications. -/
theorem mem_unifiable_iff_of_isLeast (p : UnificationInstance L α)
    (nodes : List (L.Term α)) (hl : p.lhs ∈ nodes) (hr : p.rhs ∈ nodes)
    (closed : ∀ x ∈ nodes, ∀ y ∈ children x, y ∈ nodes)
    {same : L.Term α → L.Term α → Prop}
    (least : IsLeast {r | CorrespondenceEquivalence nodes children r ∧ r p.lhs p.rhs} same) :
    p ∈ Unifiable L α ↔ Homogeneous nodes same ∧ Relation.Acyclic (QuotientChild nodes same) := by
  rw [mem_unifiable_iff_validEquivalence p nodes hl hr closed]
  constructor
  · rintro ⟨r, valid, roots⟩
    have sub : same ≤ r := least.2 ⟨valid.toCorrespondenceEquivalence, roots⟩
    refine ⟨fun x hx y hy he => valid.homogeneous x hx y hy (sub x y he),
      Relation.acyclic_le ?_ valid.acyclic⟩
    rintro x y ⟨hx, hy, t, ht, u, hu, hxu, hty⟩
    exact ⟨hx, hy, t, ht, u, hu, sub x u hxu, sub t y hty⟩
  · rintro ⟨heads, acyclic⟩
    obtain ⟨ce, roots⟩ := least.1
    exact ⟨same, ⟨ce, heads, acyclic⟩, roots⟩

end Cslib.Complexity.Unification
