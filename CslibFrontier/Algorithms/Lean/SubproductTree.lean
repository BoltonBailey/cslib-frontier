/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Log

import CslibFrontier.Foundations.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-!
# Subproduct Trees and Remainder-Tree Multipoint Evaluation over Commutative Rings

Balanced subproduct trees, top-down monic remainder-tree evaluation, and bivariate difference
products over an arbitrary commutative ring `R`. The balanced tree construction
(`buildSubproductTree`) and top-down remainder traversal (`remainderTreeEval` /
`fastMultipointEval`) follow the supermoduli construction and top-down remainder recursion of
[BorodinMoenck1974] (§5, Lemma on pp. 372–373 and Algorithm *Modular Form* on pp. 373–374) and
[vonZurGathenGerhard2013] (§10.1, p. 295), generalized here from a Euclidean domain with
power-of-two size to an arbitrary commutative ring `R` and arbitrary list length (reducing `p`
modulo the current node's polynomial on entry to each internal node rather than pre-reducing by
each child modulus before recursing). `fastBivariateDiffProd` is an algebraic application computing
the bivariate pairwise difference product via `buildSubproductTree` and `fastMultipointEval`.

Because every internal polynomial stored in a multiplicative subproduct tree is monic, Euclidean
division with remainder by monic polynomials (`Polynomial.modByMonic`, written `%ₘ`) is exact over
any commutative ring `R` without requiring `R` to be a field, an integral domain, or even
nontrivial. In particular, all algebraic identities apply directly to composite residue rings such
as `ZMod 6` and quotient algebras `AdjoinRoot h` for reducible monic polynomials `h`.

## Scope and model boundaries

The polynomial-valued and evaluation definitions (`SubproductTree.rootPoly`, `SubproductTree.map`,
`buildSubproductTree`, `remainderTreeEval`, `fastMultipointEval`, and `fastBivariateDiffProd`) are
`noncomputable`, using Mathlib's abstract polynomial operations and `Polynomial.modByMonic`. The
results proved here are:

* algebraic correctness of ordered multipoint evaluation (`fastMultipointEval_eq_map_eval`) and
  bivariate difference products (`fastBivariateDiffProd_eq_prod`,
  `fastBivariateDiffProd_eq_zero_iff`) over commutative rings, plus naturality under ring
  homomorphisms (`map_buildSubproductTree`, `map_fastMultipointEval`);
* structural tree-depth bounds (`depth_buildSubproductTree_le`,
  `depth_buildSubproductTree_eq_of_length_eq_pow`) and total internal node degree-weight sums
  (`degSum_buildSubproductTree_le_mul_clog`, `degSum_buildSubproductTree_eq_of_length_eq_pow`).

Multiplication and division costs are unmodeled; in particular, this module does not formalize the
arithmetic-operation bounds derived from fast polynomial multiplication and division in
[BorodinMoenck1974] (Theorem 1, p. 372; Corollary 2, p. 375) or [vonZurGathenGerhard2013] (§10.1,
p. 295).

## Main definitions

* `Cslib.Algorithms.Lean.SubproductTree`: binary tree storing monic subproduct polynomials
  over a commutative ring `R`, with projections `rootPoly`, `points`, `depth`, internal-node
  degree-weight sum `degSum`, functorial pushforward `map`, and multiplicative consistency
  invariant `IsMultiplicative`.
* `Cslib.Algorithms.Lean.buildSubproductTree`: balanced divide-and-conquer subproduct tree
  construction over `pts : List R`.
* `Cslib.Algorithms.Lean.remainderTreeEval`,
  `Cslib.Algorithms.Lean.fastMultipointEval`: top-down monic remainder-tree traversal and
  multipoint evaluation computing `[p.eval a | a ← pts]`.
* `Cslib.Algorithms.Lean.fastBivariateDiffProd`: bivariate pairwise difference product
  `∏_{s ∈ sPts} ∏_{t ∈ tPts} (s - t)` via `buildSubproductTree` and `fastMultipointEval`.

## Main results

* `Cslib.Algorithms.Lean.monic_rootPoly_buildSubproductTree`,
  `Cslib.Algorithms.Lean.rootPoly_buildSubproductTree_eq_prod`,
  `Cslib.Algorithms.Lean.natDegree_rootPoly_buildSubproductTree`: monicity, product
  factorization, and exact degree of `(buildSubproductTree pts).rootPoly`.
* `Cslib.Algorithms.Lean.fastMultipointEval_eq_map_eval`,
  `Cslib.Algorithms.Lean.map_fastMultipointEval`: exact agreement of
  `fastMultipointEval pts p` with `pts.map p.eval` over every commutative ring `R` and naturality
  under ring homomorphisms.
* `Cslib.Algorithms.Lean.fastBivariateDiffProd_eq_prod`,
  `Cslib.Algorithms.Lean.fastBivariateDiffProd_eq_zero_of_mem`,
  `Cslib.Algorithms.Lean.fastBivariateDiffProd_eq_zero_iff`: algebraic product identity and
  vanishing characterization for `fastBivariateDiffProd`.
* `Cslib.Algorithms.Lean.depth_buildSubproductTree_le`,
  `Cslib.Algorithms.Lean.depth_buildSubproductTree_eq_of_length_eq_pow`,
  `Cslib.Algorithms.Lean.degSum_buildSubproductTree_le_mul_clog`,
  `Cslib.Algorithms.Lean.degSum_buildSubproductTree_eq_of_length_eq_pow`: logarithmic tree
  depth and sharp `|pts| * ⌈log₂ |pts|⌉` internal degree-weight bounds.

## References

* [BorodinMoenck1974], §5 (Lemma, pp. 372–373; Algorithm *Modular Form*, pp. 373–374).
* [vonZurGathenGerhard2013], §10.1 (Fast multipoint evaluation, p. 295).
-/

public section

namespace Cslib.Algorithms.Lean

open _root_.Polynomial

/-- Binary tree storing monic subproduct polynomials over a commutative ring `R`: `empty`
represents the empty point list with polynomial `1`, `leaf a` represents a singleton point `[a]`
with linear polynomial `X - C a`, and `node poly left right` caches the product polynomial `poly`
above two subtrees `left` and `right`. -/
inductive SubproductTree (R : Type*) [CommRing R] where
  /-- Empty subproduct tree associated with `[]` and root polynomial `1`. -/
  | empty : SubproductTree R
  /-- Singleton leaf associated with `[a]` and root polynomial `X - C a`. -/
  | leaf (a : R) : SubproductTree R
  /-- Internal binary node storing a cached polynomial `poly` over `left` and `right`. -/
  | node (poly : R[X]) (left right : SubproductTree R) : SubproductTree R

/-- Canonical inhabited instance for `SubproductTree R` given by `SubproductTree.empty`. -/
instance instInhabitedSubproductTree {R : Type*} [CommRing R] : Inhabited (SubproductTree R) :=
  ⟨.empty⟩

/-- Root polynomial associated with a `SubproductTree R`: `1` on `empty`, `X - C a` on `leaf a`,
and the stored polynomial `p` on `node p l r`. -/
noncomputable def SubproductTree.rootPoly {R : Type*} [CommRing R] : SubproductTree R → R[X]
  | .empty => 1
  | .leaf a => X - C a
  | .node p _ _ => p

@[simp, grind =]
theorem SubproductTree.rootPoly_empty {R : Type*} [CommRing R] :
    (SubproductTree.empty : SubproductTree R).rootPoly = 1 := by rfl

@[simp, grind =]
theorem SubproductTree.rootPoly_leaf {R : Type*} [CommRing R] (a : R) :
    (SubproductTree.leaf a).rootPoly = X - C a := by rfl

@[simp, grind =]
theorem SubproductTree.rootPoly_node {R : Type*} [CommRing R] (p : R[X])
    (l r : SubproductTree R) : (SubproductTree.node p l r).rootPoly = p := by rfl

/-- Ordered list of evaluation points stored at the leaves of a `SubproductTree R`. -/
def SubproductTree.points {R : Type*} [CommRing R] : SubproductTree R → List R
  | .empty => []
  | .leaf a => [a]
  | .node _ l r => l.points ++ r.points

@[simp, grind =]
theorem SubproductTree.points_empty {R : Type*} [CommRing R] :
    (SubproductTree.empty : SubproductTree R).points = [] := by rfl

@[simp, grind =]
theorem SubproductTree.points_leaf {R : Type*} [CommRing R] (a : R) :
    (SubproductTree.leaf a).points = [a] := by rfl

@[simp, grind =]
theorem SubproductTree.points_node {R : Type*} [CommRing R] (p : R[X])
    (l r : SubproductTree R) : (SubproductTree.node p l r).points = l.points ++ r.points := by rfl

/-- Node height of a `SubproductTree R`: `0` on `empty`, `1` on `leaf a`, and
`max l.depth r.depth + 1` on `node p l r`. -/
def SubproductTree.depth {R : Type*} [CommRing R] : SubproductTree R → ℕ
  | .empty => 0
  | .leaf _ => 1
  | .node _ l r => max l.depth r.depth + 1

@[simp, grind =]
theorem SubproductTree.depth_empty {R : Type*} [CommRing R] :
    (SubproductTree.empty : SubproductTree R).depth = 0 := by rfl

@[simp, grind =]
theorem SubproductTree.depth_leaf {R : Type*} [CommRing R] (a : R) :
    (SubproductTree.leaf a).depth = 1 := by rfl

@[simp, grind =]
theorem SubproductTree.depth_node {R : Type*} [CommRing R] (p : R[X])
    (l r : SubproductTree R) :
    (SubproductTree.node p l r).depth = max l.depth r.depth + 1 := by rfl

/-- Multiplicative consistency predicate on `SubproductTree R`: every internal node stores the
exact product `l.rootPoly * r.rootPoly` of its left and right subtree root polynomials. -/
def SubproductTree.IsMultiplicative {R : Type*} [CommRing R] : SubproductTree R → Prop
  | .empty => True
  | .leaf _ => True
  | .node p l r => p = l.rootPoly * r.rootPoly ∧ l.IsMultiplicative ∧ r.IsMultiplicative

@[simp]
theorem SubproductTree.isMultiplicative_empty {R : Type*} [CommRing R] :
    (SubproductTree.empty : SubproductTree R).IsMultiplicative := by trivial

@[simp]
theorem SubproductTree.isMultiplicative_leaf {R : Type*} [CommRing R] (a : R) :
    (SubproductTree.leaf a).IsMultiplicative := by trivial

/-- Recursive characterization of `SubproductTree.IsMultiplicative` on an internal node. -/
theorem SubproductTree.isMultiplicative_node {R : Type*} [CommRing R] (p : R[X])
    (l r : SubproductTree R) :
    (SubproductTree.node p l r).IsMultiplicative ↔
      p = l.rootPoly * r.rootPoly ∧ l.IsMultiplicative ∧ r.IsMultiplicative := by rfl

/-- Pushforward of a `SubproductTree R` along a ring homomorphism `f : R →+* S`. -/
noncomputable def SubproductTree.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    SubproductTree R → SubproductTree S
  | .empty => .empty
  | .leaf a => .leaf (f a)
  | .node p l r => .node (p.map f) (l.map f) (r.map f)

@[simp, grind =]
theorem SubproductTree.map_empty {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (SubproductTree.empty : SubproductTree R).map f = .empty := by rfl

@[simp, grind =]
theorem SubproductTree.map_leaf {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    (SubproductTree.leaf a).map f = .leaf (f a) := by rfl

@[simp, grind =]
theorem SubproductTree.map_node {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X])
    (l r : SubproductTree R) :
    (SubproductTree.node p l r).map f = .node (p.map f) (l.map f) (r.map f) := by rfl

@[simp, grind =]
theorem SubproductTree.points_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (t : SubproductTree R) : (t.map f).points = t.points.map f := by
  induction t with
  | empty => rfl
  | leaf a => rfl
  | node p l r ihl ihr => simp [ihl, ihr]

@[simp, grind =]
theorem SubproductTree.rootPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (t : SubproductTree R) : (t.map f).rootPoly = t.rootPoly.map f := by
  cases t <;> simp

@[simp, grind =]
theorem SubproductTree.depth_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (t : SubproductTree R) : (t.map f).depth = t.depth := by
  induction t with
  | empty => rfl
  | leaf _ => rfl
  | node _ _ _ ihl ihr => simp [ihl, ihr]

/-- Every multiplicative subproduct tree over a commutative ring has a monic root polynomial. -/
theorem SubproductTree.IsMultiplicative.monic_rootPoly {R : Type*} [CommRing R]
    {t : SubproductTree R} (ht : t.IsMultiplicative) : t.rootPoly.Monic := by
  induction t with
  | empty => exact monic_one
  | leaf a => exact monic_X_sub_C a
  | node p l r ihl ihr =>
    rcases ht with ⟨rfl, hl, hr⟩
    exact (ihl hl).mul (ihr hr)

/-- The root polynomial of any multiplicative subproduct tree equals the ordered product
`∏_{a ∈ t.points} (X - C a)`. -/
theorem SubproductTree.IsMultiplicative.rootPoly_eq_prod {R : Type*} [CommRing R]
    {t : SubproductTree R} (ht : t.IsMultiplicative) :
    t.rootPoly = (t.points.map fun a ↦ X - C a).prod := by
  induction t with
  | empty => simp
  | leaf a => simp
  | node p l r ihl ihr =>
    rcases ht with ⟨rfl, hl, hr⟩
    simp [ihl hl, ihr hr, List.prod_append]

private lemma monic_prod_map_X_sub_C {R : Type*} [CommRing R] (pts : List R) :
    (pts.map fun a ↦ X - C a).prod.Monic := by
  induction pts with
  | nil => exact monic_one
  | cons a rest ih =>
    simpa only [List.map_cons, List.prod_cons] using (monic_X_sub_C a).mul ih

private lemma natDegree_prod_map_X_sub_C {R : Type*} [CommRing R] [Nontrivial R] (pts : List R) :
    (pts.map fun a ↦ X - C a).prod.natDegree = pts.length := by
  induction pts with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.prod_cons,
      (monic_X_sub_C a).natDegree_mul (monic_prod_map_X_sub_C rest),
      natDegree_X_sub_C, ih, List.length_cons, add_comm]

/-- Over a nontrivial commutative ring, the root polynomial of any multiplicative subproduct tree
has `natDegree` equal to `t.points.length`. -/
theorem SubproductTree.IsMultiplicative.natDegree_rootPoly {R : Type*} [CommRing R] [Nontrivial R]
    {t : SubproductTree R} (ht : t.IsMultiplicative) :
    t.rootPoly.natDegree = t.points.length := by
  rw [ht.rootPoly_eq_prod, natDegree_prod_map_X_sub_C]

/-- Pushing a multiplicative subproduct tree forward along a ring homomorphism preserves
multiplicativity. -/
theorem SubproductTree.IsMultiplicative.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {t : SubproductTree R} (ht : t.IsMultiplicative) : (t.map f).IsMultiplicative := by
  induction t with
  | empty => trivial
  | leaf _ => trivial
  | node p l r ihl ihr =>
    rcases ht with ⟨rfl, hl, hr⟩
    exact ⟨by simp [_root_.Polynomial.map_mul], ihl hl, ihr hr⟩

/-- Balanced binary divide-and-conquer construction of the subproduct tree over a point list
`pts : List R`, splitting lists of length at least `2` at `pts.length / 2`. -/
noncomputable def buildSubproductTree {R : Type*} [CommRing R] : List R → SubproductTree R
  | [] => .empty
  | [a] => .leaf a
  | a :: b :: rest =>
    let pts := a :: b :: rest
    let m := pts.length / 2
    let tl := buildSubproductTree (pts.take m)
    let tr := buildSubproductTree (pts.drop m)
    .node (tl.rootPoly * tr.rootPoly) tl tr
termination_by pts => pts.length
decreasing_by
  all_goals
    simp only [List.length_cons, List.length_take, List.length_drop]
    omega

@[simp, grind =]
theorem buildSubproductTree_nil {R : Type*} [CommRing R] :
    buildSubproductTree ([] : List R) = .empty := by
  rw [buildSubproductTree]

@[simp, grind =]
theorem buildSubproductTree_singleton {R : Type*} [CommRing R] (a : R) :
    buildSubproductTree [a] = .leaf a := by
  rw [buildSubproductTree]

/-- Recursive split equation for `buildSubproductTree` on any list of length at least `2`. -/
theorem buildSubproductTree_of_two_le_length {R : Type*} [CommRing R] (pts : List R)
    (h : 2 ≤ pts.length) :
    buildSubproductTree pts =
      let m := pts.length / 2
      let tl := buildSubproductTree (pts.take m)
      let tr := buildSubproductTree (pts.drop m)
      .node (tl.rootPoly * tr.rootPoly) tl tr := by
  match pts, h with
  | a :: b :: rest, _ =>
    rw [buildSubproductTree]

/-- `buildSubproductTree pts` recovers the exact input point list `pts` in order. -/
@[simp, grind =]
theorem points_buildSubproductTree {R : Type*} [CommRing R] (pts : List R) :
    (buildSubproductTree pts).points = pts := by
  induction pts using buildSubproductTree.induct with
  | case1 => simp
  | case2 a => simp
  | case3 a b rest all m ihl ihr =>
    rw [buildSubproductTree]
    change (buildSubproductTree (all.take m)).points ++
        (buildSubproductTree (all.drop m)).points = all
    rw [ihl, ihr, List.take_append_drop]

/-- Every tree built by `buildSubproductTree` satisfies `SubproductTree.IsMultiplicative`. -/
theorem isMultiplicative_buildSubproductTree {R : Type*} [CommRing R] (pts : List R) :
    (buildSubproductTree pts).IsMultiplicative := by
  induction pts using buildSubproductTree.induct with
  | case1 => simp
  | case2 a => simp
  | case3 a b rest all m ihl ihr =>
    rw [buildSubproductTree]
    exact ⟨rfl, ihl, ihr⟩

/-- The root polynomial of `buildSubproductTree pts` is monic over any commutative ring `R`. -/
theorem monic_rootPoly_buildSubproductTree {R : Type*} [CommRing R] (pts : List R) :
    (buildSubproductTree pts).rootPoly.Monic :=
  (isMultiplicative_buildSubproductTree pts).monic_rootPoly

/-- The root polynomial of `buildSubproductTree pts` equals `∏_{a ∈ pts} (X - C a)`. -/
theorem rootPoly_buildSubproductTree_eq_prod {R : Type*} [CommRing R] (pts : List R) :
    (buildSubproductTree pts).rootPoly = (pts.map fun a ↦ X - C a).prod := by
  rw [(isMultiplicative_buildSubproductTree pts).rootPoly_eq_prod, points_buildSubproductTree]

/-- Over any nontrivial commutative ring `R`, `(buildSubproductTree pts).rootPoly` has degree
`pts.length`. -/
theorem natDegree_rootPoly_buildSubproductTree {R : Type*} [CommRing R] [Nontrivial R]
    (pts : List R) : (buildSubproductTree pts).rootPoly.natDegree = pts.length := by
  rw [rootPoly_buildSubproductTree_eq_prod, natDegree_prod_map_X_sub_C]

/-- `buildSubproductTree` commutes with every ring homomorphism `f : R →+* S`. -/
theorem map_buildSubproductTree {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (pts : List R) :
    (buildSubproductTree pts).map f = buildSubproductTree (pts.map f) := by
  induction pts using buildSubproductTree.induct with
  | case1 => simp
  | case2 a => simp
  | case3 a b rest all m ihl ihr =>
    have hlen : 2 ≤ (all.map f).length := by simp [all]
    rw [show a :: b :: rest = all from rfl,
      buildSubproductTree_of_two_le_length all (by simp [all]),
      buildSubproductTree_of_two_le_length (all.map f) hlen]
    have hm : (all.map f).length / 2 = m := by simp [m]
    simp only [SubproductTree.map_node, _root_.Polynomial.map_mul, hm,
      ← List.map_take, ← List.map_drop, ← ihl, ← ihr, SubproductTree.rootPoly_map]
    rfl

private lemma coeff_zero_modByMonic_X_sub_C {R : Type*} [CommRing R] (p : R[X]) (a : R) :
    (p %ₘ (X - C a)).coeff 0 = p.eval a := by
  rw [_root_.Polynomial.modByMonic_X_sub_C_eq_C_eval, coeff_C_zero]

/-- Top-down monic remainder-tree evaluation of `p : R[X]` across a `SubproductTree R`. -/
noncomputable def remainderTreeEval {R : Type*} [CommRing R] :
    SubproductTree R → R[X] → List R
  | .empty, _ => []
  | .leaf a, p => [(p %ₘ (X - C a)).coeff 0]
  | .node q l r, p =>
    let rem := p %ₘ q
    remainderTreeEval l rem ++ remainderTreeEval r rem

@[simp, grind =]
theorem remainderTreeEval_empty {R : Type*} [CommRing R] (p : R[X]) :
    remainderTreeEval (.empty : SubproductTree R) p = [] := by rfl

/-- Equation for `remainderTreeEval` on a singleton leaf. -/
theorem remainderTreeEval_leaf {R : Type*} [CommRing R] (a : R) (p : R[X]) :
    remainderTreeEval (.leaf a) p = [(p %ₘ (X - C a)).coeff 0] := by rfl

@[simp, grind =]
theorem remainderTreeEval_leaf_eq_eval {R : Type*} [CommRing R] (a : R) (p : R[X]) :
    remainderTreeEval (.leaf a) p = [p.eval a] := by
  rw [remainderTreeEval_leaf, coeff_zero_modByMonic_X_sub_C]

@[simp, grind =]
theorem remainderTreeEval_node {R : Type*} [CommRing R] (q : R[X]) (l r : SubproductTree R)
    (p : R[X]) :
    remainderTreeEval (.node q l r) p =
      remainderTreeEval l (p %ₘ q) ++ remainderTreeEval r (p %ₘ q) := by rfl

@[simp, grind =]
theorem length_remainderTreeEval {R : Type*} [CommRing R] (t : SubproductTree R) (p : R[X]) :
    (remainderTreeEval t p).length = t.points.length := by
  induction t generalizing p with
  | empty => rfl
  | leaf _ => rfl
  | node q l r ihl ihr => simp [ihl, ihr]

/-- Pre-reducing `p` modulo `t.rootPoly` leaves `remainderTreeEval t` unchanged on any
multiplicative subproduct tree. -/
theorem SubproductTree.IsMultiplicative.remainderTreeEval_modByMonic_rootPoly
    {R : Type*} [CommRing R] {t : SubproductTree R} (ht : t.IsMultiplicative) (p : R[X]) :
    remainderTreeEval t (p %ₘ t.rootPoly) = remainderTreeEval t p := by
  cases t with
  | empty => rfl
  | leaf a => simp
  | node q l r =>
    have hq : q.Monic := ht.monic_rootPoly
    simp [modByMonic_modByMonic_of_dvd p hq dvd_rfl]

/-- On any multiplicative subproduct tree `t`, top-down remainder-tree traversal computes the exact
list of polynomial evaluations `t.points.map p.eval` over any commutative ring `R`. -/
theorem SubproductTree.IsMultiplicative.remainderTreeEval_eq_map_eval
    {R : Type*} [CommRing R] {t : SubproductTree R} (ht : t.IsMultiplicative) (p : R[X]) :
    remainderTreeEval t p = t.points.map p.eval := by
  induction t generalizing p with
  | empty => rfl
  | leaf a => simp
  | node q l r ihl ihr =>
    rcases ht with ⟨rfl, hl, hr⟩
    have hleft : remainderTreeEval l (p %ₘ (l.rootPoly * r.rootPoly)) = l.points.map p.eval := by
      rw [← hl.remainderTreeEval_modByMonic_rootPoly,
        modByMonic_modByMonic_of_dvd p hl.monic_rootPoly (dvd_mul_right _ _),
        hl.remainderTreeEval_modByMonic_rootPoly, ihl hl]
    have hright : remainderTreeEval r (p %ₘ (l.rootPoly * r.rootPoly)) = r.points.map p.eval := by
      rw [← hr.remainderTreeEval_modByMonic_rootPoly,
        modByMonic_modByMonic_of_dvd p hr.monic_rootPoly (dvd_mul_left _ _),
        hr.remainderTreeEval_modByMonic_rootPoly, ihr hr]
    simp [hleft, hright]

/-- Remainder-tree multipoint evaluation of `p : R[X]` at `pts : List R` via balanced subproduct
tree construction followed by top-down monic remainder traversal (noncomputable; arithmetic costs
unmodeled). -/
noncomputable def fastMultipointEval {R : Type*} [CommRing R]
    (pts : List R) (p : R[X]) : List R :=
  remainderTreeEval (buildSubproductTree pts) p

/-- `fastMultipointEval pts p` agrees identically with `pts.map p.eval` over every commutative
ring `R`. -/
@[simp, grind =]
theorem fastMultipointEval_eq_map_eval {R : Type*} [CommRing R] (pts : List R) (p : R[X]) :
    fastMultipointEval pts p = pts.map p.eval := by
  rw [fastMultipointEval,
    (isMultiplicative_buildSubproductTree pts).remainderTreeEval_eq_map_eval,
    points_buildSubproductTree]

/-- `fastMultipointEval` commutes with every ring homomorphism `f : R →+* S`. -/
theorem map_fastMultipointEval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (pts : List R) (p : R[X]) :
    (fastMultipointEval pts p).map f = fastMultipointEval (pts.map f) (p.map f) := by
  simp [List.map_map, Function.comp_def, _root_.Polynomial.eval_map_apply]

/-- Bivariate pairwise difference product `∏_{s ∈ sPts} ∏_{t ∈ tPts} (s - t)` over a commutative
ring `R`, computed by evaluating `(buildSubproductTree tPts).rootPoly` at `sPts` via
`fastMultipointEval` and multiplying the resulting values (noncomputable; arithmetic costs
unmodeled). -/
noncomputable def fastBivariateDiffProd {R : Type*} [CommRing R] (sPts tPts : List R) : R :=
  let p := (buildSubproductTree tPts).rootPoly
  (fastMultipointEval sPts p).prod

/-- Evaluating `(buildSubproductTree tPts).rootPoly` at `s : R` yields `∏_{t ∈ tPts} (s - t)`. -/
@[simp, grind =]
theorem eval_rootPoly_buildSubproductTree {R : Type*} [CommRing R] (tPts : List R) (s : R) :
    (buildSubproductTree tPts).rootPoly.eval s = (tPts.map fun t ↦ s - t).prod := by
  rw [rootPoly_buildSubproductTree_eq_prod, _root_.Polynomial.eval_list_prod, List.map_map]
  congr 1
  ext t
  simp

/-- `fastBivariateDiffProd sPts tPts` equals the exact iterated product
`∏_{s ∈ sPts} ∏_{t ∈ tPts} (s - t)` over every commutative ring `R`. -/
theorem fastBivariateDiffProd_eq_prod {R : Type*} [CommRing R] (sPts tPts : List R) :
    fastBivariateDiffProd sPts tPts =
      (sPts.map fun s ↦ (tPts.map fun t ↦ s - t).prod).prod := by
  simp [fastBivariateDiffProd]

@[simp, grind =]
theorem fastBivariateDiffProd_nil_left {R : Type*} [CommRing R] (tPts : List R) :
    fastBivariateDiffProd ([] : List R) tPts = 1 := by
  simp [fastBivariateDiffProd_eq_prod]

@[simp, grind =]
theorem fastBivariateDiffProd_nil_right {R : Type*} [CommRing R] (sPts : List R) :
    fastBivariateDiffProd sPts ([] : List R) = 1 := by
  simp [fastBivariateDiffProd_eq_prod]

/-- Multiplicativity of `fastBivariateDiffProd` in its left point list. -/
theorem fastBivariateDiffProd_append_left {R : Type*} [CommRing R] (s₁ s₂ tPts : List R) :
    fastBivariateDiffProd (s₁ ++ s₂) tPts =
      fastBivariateDiffProd s₁ tPts * fastBivariateDiffProd s₂ tPts := by
  simp [fastBivariateDiffProd_eq_prod, List.prod_append]

/-- Multiplicativity of `fastBivariateDiffProd` in its right point list. -/
theorem fastBivariateDiffProd_append_right {R : Type*} [CommRing R] (sPts t₁ t₂ : List R) :
    fastBivariateDiffProd sPts (t₁ ++ t₂) =
      fastBivariateDiffProd sPts t₁ * fastBivariateDiffProd sPts t₂ := by
  simp only [fastBivariateDiffProd_eq_prod, List.map_append, List.prod_append]
  induction sPts with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    ring

/-- Over any commutative ring `R`, a shared element `x ∈ sPts` and `x ∈ tPts` forces
`fastBivariateDiffProd sPts tPts = 0`. -/
theorem fastBivariateDiffProd_eq_zero_of_mem {R : Type*} [CommRing R] {sPts tPts : List R} {x : R}
    (hs : x ∈ sPts) (ht : x ∈ tPts) : fastBivariateDiffProd sPts tPts = 0 := by
  rw [fastBivariateDiffProd_eq_prod]
  apply List.prod_eq_zero
  rw [List.mem_map]
  refine ⟨x, hs, List.prod_eq_zero ?_⟩
  rw [List.mem_map]
  exact ⟨x, ht, sub_self x⟩

/-- Over an integral domain `R`, `fastBivariateDiffProd sPts tPts = 0` if and only if `sPts` and
`tPts` share a common element. -/
theorem fastBivariateDiffProd_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R]
    (sPts tPts : List R) :
    fastBivariateDiffProd sPts tPts = 0 ↔ ∃ x ∈ sPts, x ∈ tPts := by
  constructor
  · intro h
    rw [fastBivariateDiffProd_eq_prod, List.prod_eq_zero_iff, List.mem_map] at h
    rcases h with ⟨s, hs, hprod⟩
    rw [List.prod_eq_zero_iff, List.mem_map] at hprod
    rcases hprod with ⟨t, ht, hsub⟩
    exact ⟨s, hs, by simpa [sub_eq_zero.mp hsub] using ht⟩
  · rintro ⟨x, hs, ht⟩
    exact fastBivariateDiffProd_eq_zero_of_mem hs ht

private lemma clog_two_half_lt {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 (n / 2) + 1 ≤ Nat.clog 2 n ∧ Nat.clog 2 (n - n / 2) + 1 ≤ Nat.clog 2 n := by
  have hrec : Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 := by
    simpa using Nat.clog_of_two_le (b := 2) (by decide) hn
  rw [hrec]
  exact ⟨Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1,
    Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1⟩

private lemma length_split_of_length_eq_pow_succ {α : Type*} {pts : List α} {k : ℕ}
    (h : pts.length = 2 ^ (k + 1)) :
    2 ≤ pts.length ∧
    (pts.take (pts.length / 2)).length = 2 ^ k ∧
    (pts.drop (pts.length / 2)).length = 2 ^ k := by
  have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  rw [pow_succ] at h
  refine ⟨by omega, ?_, ?_⟩
  · rw [List.length_take, h]
    omega
  · rw [List.length_drop, h]
    omega

/-- The depth of `buildSubproductTree pts` is at most `⌈log₂ |pts|⌉ + 1`. -/
theorem depth_buildSubproductTree_le {R : Type*} [CommRing R] (pts : List R) :
    (buildSubproductTree pts).depth ≤ Nat.clog 2 pts.length + 1 := by
  induction pts using buildSubproductTree.induct with
  | case1 => simp
  | case2 a => simp
  | case3 a b rest all m ihl ihr =>
    have hn : 2 ≤ all.length := by simp [all]
    have ⟨hleft, hright⟩ := clog_two_half_lt hn
    rw [show a :: b :: rest = all from rfl, buildSubproductTree_of_two_le_length all hn]
    simp only [SubproductTree.depth_node]
    have htl : (buildSubproductTree (all.take m)).depth ≤ Nat.clog 2 all.length := by
      have hlen : (all.take m).length = all.length / 2 := by simp [all, m]; omega
      exact (ihl.trans (by rw [hlen])).trans hleft
    have htr : (buildSubproductTree (all.drop m)).depth ≤ Nat.clog 2 all.length := by
      have hlen : (all.drop m).length = all.length - all.length / 2 := by simp [all, m]
      exact (ihr.trans (by rw [hlen])).trans hright
    exact Nat.add_le_add_right (max_le htl htr) 1

/-- When `pts.length = 2 ^ k`, `buildSubproductTree pts` has exact depth `k + 1`, demonstrating
sharpness of the `+ 1` term in `depth_buildSubproductTree_le`. -/
theorem depth_buildSubproductTree_eq_of_length_eq_pow {R : Type*} [CommRing R] :
    ∀ {k : ℕ} {pts : List R}, pts.length = 2 ^ k → (buildSubproductTree pts).depth = k + 1
  | 0, pts, h => by
    rcases List.length_eq_one_iff.mp (by simpa using h) with ⟨a, rfl⟩
    simp
  | k + 1, pts, h => by
    obtain ⟨h2, htake, hdrop⟩ := length_split_of_length_eq_pow_succ h
    rw [buildSubproductTree_of_two_le_length pts h2]
    simp [depth_buildSubproductTree_eq_of_length_eq_pow htake,
      depth_buildSubproductTree_eq_of_length_eq_pow hdrop]

/-- Total degree weight of internal nodes across a `SubproductTree R`, summing
`l.points.length + r.points.length` over all internal `.node`s (node-weight sum only; arithmetic
multiplication and division costs are unmodeled). -/
def SubproductTree.degSum {R : Type*} [CommRing R] : SubproductTree R → ℕ
  | .empty => 0
  | .leaf _ => 0
  | .node _ l r => l.points.length + r.points.length + l.degSum + r.degSum

@[simp, grind =]
theorem SubproductTree.degSum_empty {R : Type*} [CommRing R] :
    (SubproductTree.empty : SubproductTree R).degSum = 0 := by rfl

@[simp, grind =]
theorem SubproductTree.degSum_leaf {R : Type*} [CommRing R] (a : R) :
    (SubproductTree.leaf a).degSum = 0 := by rfl

@[simp, grind =]
theorem SubproductTree.degSum_node {R : Type*} [CommRing R] (p : R[X])
    (l r : SubproductTree R) :
    (SubproductTree.node p l r).degSum =
      l.points.length + r.points.length + l.degSum + r.degSum := by rfl

/-- Sharp bound on the total internal degree weight `(buildSubproductTree pts).degSum`: at most
`|pts| * ⌈log₂ |pts|⌉`. -/
theorem degSum_buildSubproductTree_le_mul_clog {R : Type*} [CommRing R] (pts : List R) :
    (buildSubproductTree pts).degSum ≤ pts.length * Nat.clog 2 pts.length := by
  induction pts using buildSubproductTree.induct with
  | case1 => simp
  | case2 a => simp
  | case3 a b rest all m ihl ihr =>
    have hn : 2 ≤ all.length := by simp [all]
    have hrec : Nat.clog 2 all.length = Nat.clog 2 ((all.length + 1) / 2) + 1 := by
      simpa using Nat.clog_of_two_le (b := 2) (by decide) hn
    have htl_len : (all.take m).length = all.length / 2 := by
      simp [all, m]; omega
    have htr_len : (all.drop m).length = all.length - all.length / 2 := by
      simp [all, m]
    have hcl_l : Nat.clog 2 (all.length / 2) ≤ Nat.clog 2 ((all.length + 1) / 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hcl_r : Nat.clog 2 (all.length - all.length / 2) ≤ Nat.clog 2 ((all.length + 1) / 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hsum_len : all.length / 2 + (all.length - all.length / 2) = all.length := by omega
    rw [show a :: b :: rest = all from rfl, buildSubproductTree_of_two_le_length all hn]
    simp only [SubproductTree.degSum_node, points_buildSubproductTree]
    rw [show all.length / 2 = m from rfl, htl_len, htr_len]
    have ihl' : (buildSubproductTree (all.take m)).degSum ≤
        (all.length / 2) * Nat.clog 2 ((all.length + 1) / 2) := by
      rw [htl_len] at ihl
      exact ihl.trans (Nat.mul_le_mul_left _ hcl_l)
    have ihr' : (buildSubproductTree (all.drop m)).degSum ≤
        (all.length - all.length / 2) * Nat.clog 2 ((all.length + 1) / 2) := by
      rw [htr_len] at ihr
      exact ihr.trans (Nat.mul_le_mul_left _ hcl_r)
    calc
      all.length / 2 + (all.length - all.length / 2) +
          (buildSubproductTree (all.take m)).degSum +
          (buildSubproductTree (all.drop m)).degSum
        ≤ all.length +
            ((all.length / 2) * Nat.clog 2 ((all.length + 1) / 2) +
              (all.length - all.length / 2) * Nat.clog 2 ((all.length + 1) / 2)) := by
          omega
      _ = all.length + all.length * Nat.clog 2 ((all.length + 1) / 2) := by
          rw [← Nat.add_mul, hsum_len]
      _ = all.length * (Nat.clog 2 ((all.length + 1) / 2) + 1) := by ring
      _ = all.length * Nat.clog 2 all.length := by rw [← hrec]

/-- When `pts.length = 2 ^ k`, the total internal degree weight `(buildSubproductTree pts).degSum`
equals `k * 2 ^ k` identically, showing tightness of `degSum_buildSubproductTree_le_mul_clog`. -/
theorem degSum_buildSubproductTree_eq_of_length_eq_pow {R : Type*} [CommRing R] :
    ∀ {k : ℕ} {pts : List R}, pts.length = 2 ^ k → (buildSubproductTree pts).degSum = k * 2 ^ k
  | 0, pts, h => by
    rcases List.length_eq_one_iff.mp (by simpa using h) with ⟨a, rfl⟩
    simp
  | k + 1, pts, h => by
    obtain ⟨h2, htake, hdrop⟩ := length_split_of_length_eq_pow_succ h
    rw [buildSubproductTree_of_two_le_length pts h2]
    simp only [SubproductTree.degSum_node, points_buildSubproductTree, htake, hdrop,
      degSum_buildSubproductTree_eq_of_length_eq_pow htake,
      degSum_buildSubproductTree_eq_of_length_eq_pow hdrop, pow_succ]
    ring

end Cslib.Algorithms.Lean
