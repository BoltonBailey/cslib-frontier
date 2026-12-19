/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.TermRewriting.TermGraph
import Cslib.Foundations.Relation.Preserves
import CslibFrontier.Foundations.Data.Nat.Fields

/-!
# Correspondence relations on term graphs

A correspondence relates the children of related vertices at every argument
position present on both sides. Following corresponding children from one pair
gives the least correspondence containing it.

For the reachability test of [DworkKanellakisMitchell1984], §5, Lemma 2, number
the ordered pairs of vertices of a graph with `n` rows from zero to `n * n - 1`.
Using ordered pairs retains the direction of matching.

The diagonal pairs let the same test detect cycles. The reduction for simple
graphs uses uniqueness of predecessors at nonleaves, even before acyclicity
has been established.

## Main definitions

* `TermGraph.IsCorrespondence` asks that related pairs have related corresponding children.
* `TermGraph.Aligned` starts from one pair. `TermGraph.correspondenceClosure` starts
  from a relation.
* `TermGraph.Homogeneous` excludes clashes between function symbols.

## Main results

* `TermGraph.step_iff_mem_zip` reads a step as a pair of children at a common slot.
* `TermGraph.isLeast_aligned` and `TermGraph.isLeast_correspondenceClosure` give the
  two minimality properties.
* `TermGraph.WellFormed.aligned_iff` represents correspondence by bounded reachability.
* `TermGraph.acyclic_iff_no_diagonal_return` detects a cycle using a diagonal query.
* `TermGraph.Simple.pairEdge_unique` gives unique predecessors at pairs with successors.
* `TermGraph.Valid.subst_func_eq_iff` compares function vertices under substitution.
* `TermGraph.Valid.subst_isCorrespondence` shows that equality after substitution
  is a correspondence.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984], pp. 39 and 47–48.
-/

public section

open Relation

namespace Cslib.TermRewriting.TermGraph

variable {S : Type*} [Inhabited S] (G : TermGraph S)

/-- One move to corresponding arguments. -/
@[expose] def Step (p q : ℕ × ℕ) : Prop :=
  p.1 < G.rows.length ∧ p.2 < G.rows.length ∧
    ∃ i < G.arity p.1, i < G.arity p.2 ∧ q = (G.child p.1 i, G.child p.2 i)

/-- A step from two vertices picks a pair in their zipped argument lists.
Only positions present on both sides contribute. -/
theorem step_iff_mem_zip (x y : ℕ) (z : ℕ × ℕ) :
    G.Step (x, y) z ↔ x < G.rows.length ∧ y < G.rows.length ∧
      z ∈ (G.row x).args.zip (G.row y).args := by
  unfold Step
  refine and_congr_right fun _ => and_congr_right fun _ => Iff.symm ?_
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨a, b⟩ := lt_min_iff.mp (List.length_zip ▸ hi)
    exact ⟨i, a, b, by simp [List.getElem_zip, TermGraph.child, a, b]⟩
  · rintro ⟨i, a, b, rfl⟩
    unfold TermGraph.arity at a b
    exact ⟨i, by simp [a, b], by simp [List.getElem_zip, TermGraph.child, a, b]⟩

/-- A correspondence relates the children at every slot present on both sides
([DworkKanellakisMitchell1984], p. 39). -/
@[expose] def IsCorrespondence (R : ℕ → ℕ → Prop) : Prop :=
  Preserves G.Step (Function.uncurry R)

/-- On vertices, the least correspondence relation containing the pair `(x, y)`. -/
@[expose] def Aligned (x y u v : ℕ) : Prop :=
  ReflTransGen G.Step (x, y) (u, v)

/-- Equality of labels, including arity. A variable and a constant are distinct. -/
@[expose] def SameHead (x y : ℕ) : Prop :=
  (G.row x).isVar = (G.row y).isVar ∧ (G.row x).name = (G.row y).name ∧ G.arity x = G.arity y

/-- Homogeneity requires related function vertices to have the same symbol.
A variable can be related to any vertex. -/
@[expose] def Homogeneous (R : ℕ → ℕ → Prop) : Prop :=
  ∀ x < G.rows.length, ∀ y < G.rows.length, R x y →
    (G.row x).isVar = false → (G.row y).isVar = false → G.SameHead x y

/-- Extend every pair of `R` along all paths of corresponding children. -/
@[expose] def correspondenceClosure (R : ℕ → ℕ → Prop) (u v : ℕ) : Prop :=
  ∃ x y, R x y ∧ G.Aligned x y u v

/-- Aligning two vertices gives the least correspondence relating them. -/
theorem isLeast_aligned (x y : ℕ) :
    IsLeast {R | R x y ∧ G.IsCorrespondence R} (G.Aligned x y) := by
  refine ⟨⟨.refl, fun _ _ e a => ReflTransGen.tail a e⟩, ?_⟩
  rintro R ⟨start, step⟩ u v a
  exact (preserves_reflTransGen_iff (r := G.Step) (P := Function.uncurry R)).mpr step a start

/-- Propagation gives the least correspondence containing the starting relation. -/
theorem isLeast_correspondenceClosure (R : ℕ → ℕ → Prop) :
    IsLeast {T | R ≤ T ∧ G.IsCorrespondence T} (G.correspondenceClosure R) := by
  refine ⟨⟨fun x y h => ⟨x, y, h, .refl⟩, ?_⟩, ?_⟩
  · rintro _ _ e ⟨x, y, h, a⟩
    exact ⟨x, y, h, (G.isLeast_aligned x y).1.2 e a⟩
  · rintro T ⟨sub, step⟩ u v ⟨x, y, h, a⟩
    have le : G.Aligned x y ≤ T := (G.isLeast_aligned x y).2 ⟨sub x y h, step⟩
    exact le u v a

/-- A correspondence is a fixed point of propagation along common argument slots. -/
theorem correspondenceClosure_eq_iff (R : ℕ → ℕ → Prop) :
    G.correspondenceClosure R = R ↔ G.IsCorrespondence R := by
  have least := G.isLeast_correspondenceClosure R
  exact ⟨fun e => e ▸ least.1.2, fun corr => le_antisymm (least.2 ⟨le_rfl, corr⟩) least.1.1⟩

variable {G} {x y u v : ℕ}

/-- Following corresponding arguments visits descendants on each side. -/
theorem Aligned.paths (a : G.Aligned x y u v) :
    ReflTransGen G.Edge x u ∧ ReflTransGen G.Edge y v := by
  constructor
  · exact ReflTransGen.lift Prod.fst (p := G.Edge) (fun _ _ e => by
      obtain ⟨hx, _, i, hi, _, rfl⟩ := e
      exact ⟨hx, i, hi, rfl⟩) _ _ a
  · exact ReflTransGen.lift Prod.snd (p := G.Edge) (fun _ _ e => by
      obtain ⟨_, hy, i, _, hi, rfl⟩ := e
      exact ⟨hy, i, hi, rfl⟩) _ _ a

/-- A cycle consists of one argument slot followed by a path back to its source.
Following the same slots in both coordinates lifts any such path to the diagonal. -/
theorem acyclic_iff_no_diagonal_return :
    Acyclic G.Edge ↔ ∀ x < G.rows.length, ∀ i < G.arity x,
      ¬G.Aligned (G.child x i) (G.child x i) x x := by
  constructor
  · exact fun ac a ha i hi p => ac.irrefl a (.head' ⟨ha, i, hi, rfl⟩ p.paths.1)
  · intro h
    constructor
    intro a loop
    obtain ⟨b, ⟨ha, i, hi, rfl⟩, path⟩ := TransGen.head'_iff.mp loop
    exact h a ha i hi (ReflTransGen.lift (fun x => (x, x)) (p := G.Step) (fun x y e => by
      obtain ⟨hx, j, hj, rfl⟩ := e
      exact ⟨hx, hx, j, hj, hj, rfl⟩) _ _ path)

/-- A simple graph has at most one predecessor pair at each pair with an outgoing step. -/
private theorem Simple.unique_pred (h : G.Simple) {a b c d : ℕ × ℕ}
    (ha : G.Step a c) (hb : G.Step b c) (hd : G.Step c d) : a = b := by
  obtain ⟨ax, ay, i, ix, iy, rfl⟩ := ha
  obtain ⟨bx, by', j, jx, jy, e⟩ := hb
  obtain ⟨_, _, k, kx, ky, _⟩ := hd
  obtain ⟨ex, ey⟩ := Prod.mk.inj e
  exact Prod.ext (h _ ax i ix _ bx j jx ex (Nat.zero_lt_of_lt kx)).1
    (h _ ay i iy _ by' j jy ey (Nat.zero_lt_of_lt ky)).1

/-- Directed edge of the correspondence matrix indexed by ordered pairs in row-major order. -/
@[expose] def pairEdge (G : TermGraph S) (i j : ℕ) : Prop :=
  let n := G.rows.length
  G.Step (i / n, i % n) (j / n, j % n)

/-- For a simple graph the correspondence matrix inherits the unique predecessor property. -/
theorem Simple.pairEdge_unique (h : G.Simple) {a b c d : ℕ}
    (ha : G.pairEdge a c) (hb : G.pairEdge b c) (hd : G.pairEdge c d) : a = b := by
  let n := G.rows.length
  have e : (a / n, a % n) = (b / n, b % n) := h.unique_pred ha hb hd
  simpa only [Nat.div_add_mod] using congrArg (fun p => n * p.1 + p.2) e

private theorem split_pair {n : ℕ} (a : ℕ) {b : ℕ} (h : b < n) :
    ((n * a + b) / n, (n * a + b) % n) = (a, b) := by
  rw [Nat.add_comm, Nat.add_mul_div_left_of_lt a h, Nat.add_mul_mod_of_lt a h]

/-- The ordered-pair form of [DworkKanellakisMitchell1984], Lemma 2. The reflexive
closure supplies the diagonal entries of the correspondence matrix. -/
theorem WellFormed.aligned_iff (h : G.WellFormed) (hy : y < G.rows.length)
    (hv : v < G.rows.length) :
    G.Aligned x y u v ↔
      let n := G.rows.length
      ReflTransGen (fun a b => a < n * n ∧ b < n * n ∧ G.pairEdge a b)
        (n * x + y) (n * u + v) := by
  let n := G.rows.length
  constructor
  · apply ReflTransGen.lift (fun p : ℕ × ℕ => n * p.1 + p.2) (r := G.Step)
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨ha, hb, i, ia, ib, e⟩
    have hc : c < n := (Prod.mk.inj e).1.symm ▸ h.closed a ha i ia
    have hd : d < n := (Prod.mk.inj e).2.symm ▸ h.closed b hb i ib
    refine ⟨Nat.mul_add_lt_mul_of_lt_of_lt ha hb, Nat.mul_add_lt_mul_of_lt_of_lt hc hd, ?_⟩
    change G.Step ((n * a + b) / n, (n * a + b) % n) ((n * c + d) / n, (n * c + d) % n)
    rw [split_pair a hb, split_pair c hd]
    exact ⟨ha, hb, i, ia, ib, e⟩
  · intro path
    have p := ReflTransGen.lift (fun i => (i / n, i % n)) (p := G.Step)
      (fun _ _ e => e.2.2) _ _ path
    change ReflTransGen G.Step ((n * x + y) / n, (n * x + y) % n)
      ((n * u + v) / n, (n * u + v) % n) at p
    rwa [split_pair x hy, split_pair u hv] at p

namespace Valid

open FirstOrder

variable {β : Type*}

omit [Inhabited S] in
private theorem app_eq_iff (m n : ℕ) (f g : S) (a b : ℕ → (language S).Term β) :
    Language.Term.func (L := language S) (l := m) f (fun i => a i) =
      .func (l := n) g (fun i => b i) ↔ f = g ∧ m = n ∧ ∀ i < m, a i = b i := by
  constructor
  · intro he
    obtain ⟨rfl, rfl, ht⟩ := Language.Term.func.inj he
    exact ⟨rfl, rfl, fun i hi => congrFun (eq_of_heq ht) ⟨i, hi⟩⟩
  · rintro ⟨rfl, rfl, hab⟩
    exact congrArg (Language.Term.func f) (funext fun i => hab i i.isLt)

variable (h : G.Valid)

/-- Two function vertices give equal terms after substitution exactly when their
symbols agree and corresponding arguments give equal terms. -/
theorem subst_func_eq_iff (hx : x < G.rows.length) (hy : y < G.rows.length)
    (fx : (G.row x).isVar = false) (fy : (G.row y).isVar = false)
    (σ τ : S → (language S).Term β) :
    (h.term x).subst σ = (h.term y).subst τ ↔ G.SameHead x y ∧
      ∀ i < G.arity x, (h.term (G.child x i)).subst σ = (h.term (G.child y i)).subst τ := by
  rw [h.term_eq hx, h.term_eq hy]
  simp only [SameHead, fx, fy, Bool.false_eq_true, ↓reduceIte, Language.Term.subst, true_and]
  exact (app_eq_iff _ _ _ _ (fun i => (h.term (G.child x i)).subst σ)
    (fun i => (h.term (G.child y i)).subst τ)).trans and_assoc.symm

/-- Equality after substitution is a correspondence. Use the same substitution
on both sides for unification and the identity on the right for matching. -/
theorem subst_isCorrespondence (σ τ : S → (language S).Term β) :
    G.IsCorrespondence (fun x y => (h.term x).subst σ = (h.term y).subst τ) := by
  rintro _ _ ⟨hx, hy, i, hi, hj, rfl⟩ eq
  have fx := h.func_of_slot hx hi
  have fy := h.func_of_slot hy hj
  exact ((h.subst_func_eq_iff hx hy fx fy σ τ).mp eq).2 i hi

end Valid
end Cslib.TermRewriting.TermGraph
