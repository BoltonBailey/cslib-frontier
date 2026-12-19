/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Hierarchy.Classes
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import Mathlib.Logic.Relation
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith

/-!
# Graph contractions and the path witness for `VBP`

This module defines vertex-table contractions of finite loopless multigraphs (`IncidenceGraph`),
proves their exact monomial/homogeneity/degree structure, bridges them directly onto canonical
`Cslib.Circuits.Arithmetic.PolynomialFamily` (`contractionFamily`), and establishes the
unconditional `VBP` upper bound for the path family (`pathContractionFamily_mem_VBP`) together with
its structural invariants (`path_degree_le`, `path_component_unbounded`, `path_cutwidth`).

## Main definitions

* `Cslib.Circuits.Arithmetic.Hierarchy.IncidenceGraph`: finite loopless multigraphs with named
  edges.
* `Cslib.Circuits.Arithmetic.Hierarchy.IncidenceGraph.contraction`, `contractionPoly`,
  `contractionFamily`: the vertex-table contraction polynomial and its canonical `PolynomialFamily`.
* `Cslib.Circuits.Arithmetic.Hierarchy.IncidenceGraph.toSimpleGraph`, `CutwidthAtMost`,
  `TreewidthAtMost`: underlying simple graph and width parameters (with `TreewidthAtMost` defined
  directly via `SimpleGraph.treewidth`).
* `Cslib.Circuits.Arithmetic.Hierarchy.GraphFamily`: sequences of finite loopless multigraphs and
  their uniform family predicates (`PolynomialOrder`, `BoundedDegree`, `BoundedComponents`,
  `BoundedCutwidth`, `BoundedTreewidth`).
* `Cslib.Circuits.Arithmetic.Hierarchy.IncidenceGraph.path`: the `n`-vertex path multigraph.

## Main results

* `Cslib.Circuits.Arithmetic.Hierarchy.IncidenceGraph.coeff_contraction`,
  `contraction_isHomogeneous`, `totalDegree_contraction`: every edge coloring contributes a
  distinct multilinear monomial of degree `|V(G)|` with coefficient `1`.
* `Cslib.Circuits.Arithmetic.Hierarchy.contractionFamily_isPFamily`: bounded-degree,
  polynomial-order graph families produce p-families over every commutative semiring.
* `Cslib.Circuits.Arithmetic.Hierarchy.IncidenceGraph.path_component_unbounded`,
  `path_cutwidth`: paths have cutwidth at most `1` and unbounded component size.
* `Cslib.Circuits.Arithmetic.Hierarchy.path_exists_affineABP`,
  `pathContractionFamily_mem_VBP`: the path contraction family belongs to `VBP K` over every
  commutative semiring `K`.

## References

* [OpenAI, *Paths, Trees, and Grids Separate Valiant's Hierarchy*][OpenAI2026ValiantHierarchy],
  source revision `d8a83e95f2784780115951f4e26343f0de305676` (`OAI.Hierarchy.{GraphContractions,
  GraphMonomials,GraphFamilyBounds,PathWitness,PathTableVars,ChainProduct,PathContractionDP,
  ChainABP,PathABP}`)
-/

public section

namespace Cslib.Circuits.Arithmetic.Hierarchy

open Cslib.Circuits Cslib.BranchingPrograms MvPolynomial
open scoped BigOperators

universe u

/-! ### Finite loopless multigraphs and vertex-table contractions -/

/-- A finite loopless multigraph with named edges (so parallel edges carry independent color
labels). The endpoint maps `left` and `right` orient each edge only to specify incidence. -/
structure IncidenceGraph where
  /-- Vertex type. -/
  V : Type
  /-- Edge type. -/
  E : Type
  /-- Finiteness of vertices. -/
  [vertexFinite : Fintype V]
  /-- Finiteness of edges. -/
  [edgeFinite : Fintype E]
  /-- First endpoint of each edge. -/
  left : E → V
  /-- Second endpoint of each edge. -/
  right : E → V
  /-- No edge is a self-loop. -/
  loopless : ∀ e, left e ≠ right e

attribute [instance] IncidenceGraph.vertexFinite IncidenceGraph.edgeFinite

namespace IncidenceGraph

section Basic

variable (G : IncidenceGraph)

/-- Edges incident to vertex `v`. -/
abbrev Incident (v : G.V) :=
  {e : G.E // G.left e = v ∨ G.right e = v}

/-- `Fintype` instance on edges incident to `v`. -/
noncomputable instance incidentFintype (v : G.V) : Fintype (G.Incident v) :=
  Fintype.ofFinite _

/-- Degree of vertex `v`: number of incident edges. -/
@[expose] noncomputable def degree (v : G.V) : ℕ :=
  Fintype.card (G.Incident v)

/-- Vertex-table variables at alphabet size `q`: one variable per vertex and local coloring of its
incident edges. -/
abbrev TableVar (q : ℕ) :=
  (v : G.V) × (G.Incident v → Fin q)

/-- `Fintype` instance on vertex-table variables. -/
noncomputable instance tableVarFintype (q : ℕ) : Fintype (G.TableVar q) :=
  Fintype.ofFinite _

/-- Canonical enumeration of vertex-table variables into `Fin (Fintype.card (G.TableVar q))`. -/
@[expose] noncomputable def tableVarEquiv (q : ℕ) :
    G.TableVar q ≃ Fin (Fintype.card (G.TableVar q)) :=
  Fintype.equivFin (G.TableVar q)

/-- The table variable selected at vertex `v` by an edge coloring `a : G.E → Fin q`. -/
@[expose] def tableIndex {q : ℕ} (a : G.E → Fin q) (v : G.V) : G.TableVar q :=
  ⟨v, fun e => a e.val⟩

/-- Monomial contributed by a global edge coloring `a : G.E → Fin q`. -/
@[expose] noncomputable def assignmentMonomial (K : Type u) [CommSemiring K] {q : ℕ}
    (a : G.E → Fin q) : MvPolynomial (G.TableVar q) K :=
  ∏ v : G.V, X (G.tableIndex a v)

/-- Vertex-table contraction polynomial of `G` at edge-color alphabet `Fin q`. -/
@[expose] noncomputable def contraction (K : Type u) [CommSemiring K] (q : ℕ) :
    MvPolynomial (G.TableVar q) K :=
  open Classical in
  ∑ a : G.E → Fin q, G.assignmentMonomial K a

/-- Vertex-table contraction polynomial reindexed onto `Fin (Fintype.card (G.TableVar q))` for use
with canonical `Cslib.Circuits.Arithmetic.PolynomialFamily`. -/
@[expose] noncomputable def contractionPoly (K : Type u) [CommSemiring K] (q : ℕ) :
    MvPolynomial (Fin (Fintype.card (G.TableVar q))) K :=
  MvPolynomial.rename (G.tableVarEquiv q) (G.contraction K q)

/-- Undirected adjacency of two vertices in `G`. -/
@[expose] def Adjacent (u v : G.V) : Prop :=
  ∃ e, (G.left e = u ∧ G.right e = v) ∨ (G.left e = v ∧ G.right e = u)

/-- Reachability (connectedness) in `G`. -/
@[expose] def Connected : G.V → G.V → Prop :=
  Relation.ReflTransGen G.Adjacent

/-- Connected component of vertex `v`. -/
@[expose] noncomputable def component (v : G.V) : Finset G.V :=
  open Classical in
  Finset.univ.filter (G.Connected v)

/-- Edges with exactly one endpoint in the first `cut` vertices under linear ordering `ord`. -/
@[expose] noncomputable def cutEdges (ord : G.V ≃ Fin (Fintype.card G.V)) (cut : ℕ) :
    Finset G.E :=
  open Classical in
  Finset.univ.filter fun e => ¬ ((ord (G.left e)).val < cut ↔ (ord (G.right e)).val < cut)

/-- `G` has cutwidth at most `b` if some linear vertex ordering has at most `b` crossing edges at
every cut position. -/
@[expose] def CutwidthAtMost (b : ℕ) : Prop :=
  ∃ ord : G.V ≃ Fin (Fintype.card G.V), ∀ cut : ℕ, (G.cutEdges ord cut).card ≤ b

/-- Underlying simple graph of `G`, forgetting parallel-edge multiplicities. -/
@[expose] def toSimpleGraph : SimpleGraph G.V where
  Adj := G.Adjacent
  symm := ⟨fun _ _ ⟨e, h⟩ => ⟨e, h.symm⟩⟩
  loopless := ⟨fun _ ⟨e, h⟩ => by
    rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> exact G.loopless e (hl.trans hr.symm)⟩

/-- `G` has treewidth at most `b` if its underlying simple graph has `SimpleGraph.treewidth ≤ b`. -/
@[expose] def TreewidthAtMost (b : ℕ) : Prop :=
  G.toSimpleGraph.treewidth ≤ b

end Basic

/-! ### Monomial structure, homogeneity, and degree bounds -/

section Monomials

variable (G : IncidenceGraph) {q : ℕ}

/-- Exponent vector of the monomial contributed by edge coloring `a : G.E → Fin q`. -/
@[expose] noncomputable def assignmentExponent (a : G.E → Fin q) : G.TableVar q →₀ ℕ :=
  ∑ v, Finsupp.single (G.tableIndex a v) 1

/-- At a table variable `⟨v, t⟩`, the exponent of `assignmentExponent a` is `1` if `t` matches the
restriction of `a` at `v` and `0` otherwise. -/
@[scoped grind =] theorem assignmentExponent_apply (a : G.E → Fin q) (v : G.V)
    (t : G.Incident v → Fin q) :
    G.assignmentExponent a ⟨v, t⟩ =
      open Classical in if (fun e : G.Incident v => a e.val) = t then 1 else 0 := by
  classical
  rw [assignmentExponent, sum_apply, Finset.sum_eq_single v]
  · simp [tableIndex, Finsupp.single_apply, eq_comm]
  · intro u _ hu
    apply Finsupp.single_eq_of_ne
    intro eq
    exact hu (congrArg Sigma.fst eq).symm
  · simp

/-- Distinct global edge colorings produce distinct exponent vectors. -/
theorem assignmentExponent_injective : Function.Injective (G.assignmentExponent (q := q)) := by
  classical
  intro a b eq
  funext e
  let v := G.left e
  have localEq := congrArg (fun d : G.TableVar q →₀ ℕ => d (G.tableIndex b v)) eq
  have ht : (fun z : G.Incident v => a z.val) = fun z : G.Incident v => b z.val := by
    simpa [tableIndex, assignmentExponent_apply] using localEq
  exact congrFun ht ⟨e, Or.inl rfl⟩

/-- Every assignment exponent vector has degree `|V(G)|`. -/
@[simp, scoped grind =] theorem degree_assignmentExponent (a : G.E → Fin q) :
    (G.assignmentExponent a).degree = Fintype.card G.V := by
  classical
  simp [assignmentExponent, Finsupp.degree_single]

variable (K : Type u) [CommSemiring K]

/-- Each assignment monomial equals `monomial (G.assignmentExponent a) 1`. -/
theorem assignmentMonomial_eq_monomial (a : G.E → Fin q) :
    G.assignmentMonomial K a = monomial (G.assignmentExponent a) 1 := by
  classical
  rw [assignmentExponent, monomial_sum_one]
  rfl

/-- Over a nontrivial ring, distinct edge colorings yield distinct assignment monomials. -/
theorem assignmentMonomial_injective [Nontrivial K] :
    Function.Injective (G.assignmentMonomial K (q := q)) := by
  intro a b eq
  rw [assignmentMonomial_eq_monomial, assignmentMonomial_eq_monomial,
    monomial_eq_monomial_iff] at eq
  exact G.assignmentExponent_injective (by simpa using eq)

/-- Coefficient formula for `G.contraction K q`: `1` on realizable assignment exponents and `0`
otherwise. -/
theorem coeff_contraction (d : G.TableVar q →₀ ℕ) :
    (G.contraction K q).coeff d =
      open Classical in if ∃ a, G.assignmentExponent a = d then 1 else 0 := by
  classical
  simp only [contraction, coeff_sum, assignmentMonomial_eq_monomial, coeff_monomial]
  by_cases hit : ∃ a, G.assignmentExponent a = d
  · obtain ⟨a, rfl⟩ := hit
    have uniq (z : G.E → Fin q) : G.assignmentExponent a = G.assignmentExponent z ↔ z = a :=
      ⟨fun h => (G.assignmentExponent_injective h).symm, fun h => h ▸ rfl⟩
    simp [uniq]
  · rw [ite_eq_right hit]
    exact Finset.sum_eq_zero fun z _ => ite_eq_right fun h => hit ⟨z, h.symm⟩

/-- Every realizable assignment exponent has coefficient `1` in `G.contraction K q`. -/
@[simp, scoped grind =] theorem coeff_assignmentExponent (a : G.E → Fin q) :
    (G.contraction K q).coeff (G.assignmentExponent a) = 1 := by
  classical
  rw [coeff_contraction, ite_eq_left ⟨a, rfl⟩]

/-- Every coefficient of `G.contraction K q` is `0` or `1`. -/
theorem coeff_contraction_zero_or_one (d : G.TableVar q →₀ ℕ) :
    (G.contraction K q).coeff d = 0 ∨ (G.contraction K q).coeff d = 1 := by
  classical
  rw [coeff_contraction]
  split <;> simp

/-- `G.contraction K q` is homogeneous of degree `|V(G)|`. -/
theorem contraction_isHomogeneous : (G.contraction K q).IsHomogeneous (Fintype.card G.V) := by
  classical
  apply IsHomogeneous.sum
  intro a _
  rw [assignmentMonomial_eq_monomial]
  exact isHomogeneous_monomial 1 (G.degree_assignmentExponent a)

/-- `G.contractionPoly K q` is homogeneous of degree `|V(G)|`. -/
theorem contractionPoly_isHomogeneous :
    (G.contractionPoly K q).IsHomogeneous (Fintype.card G.V) :=
  IsHomogeneous.rename_isHomogeneous (G.contraction_isHomogeneous K)

/-- The total degree of `G.contraction K q` is at most `|V(G)|`. -/
theorem totalDegree_contraction_le : (G.contraction K q).totalDegree ≤ Fintype.card G.V :=
  (G.contraction_isHomogeneous K).totalDegree_le

/-- The total degree of `G.contractionPoly K q` is at most `|V(G)|`. -/
theorem totalDegree_contractionPoly_le :
    (G.contractionPoly K q).totalDegree ≤ Fintype.card G.V :=
  (G.contractionPoly_isHomogeneous K).totalDegree_le

/-- Over a nontrivial ring, any single edge coloring certifies exact total degree `|V(G)|`. -/
theorem totalDegree_contraction [Nontrivial K] (a : G.E → Fin q) :
    (G.contraction K q).totalDegree = Fintype.card G.V := by
  apply (G.contraction_isHomogeneous K).totalDegree
  intro h
  have c := G.coeff_assignmentExponent K a
  simp [h] at c

/-- Scalar base change commutes with `G.contraction`. -/
@[simp, scoped grind =] theorem map_contraction {L : Type*} [CommSemiring L] (f : K →+* L)
    (q : ℕ) :
    MvPolynomial.map f (G.contraction K q) = G.contraction L q := by
  classical
  simp [contraction, assignmentMonomial]

/-- Scalar base change commutes with `G.contractionPoly`. -/
@[simp, scoped grind =] theorem map_contractionPoly {L : Type*} [CommSemiring L] (f : K →+* L)
    (q : ℕ) :
    MvPolynomial.map f (G.contractionPoly K q) = G.contractionPoly L q := by
  simp [contractionPoly, MvPolynomial.map_rename, map_contraction]

/-- The number of table variables of `G` at alphabet size `q` is `∑ v, q ^ G.degree v`. -/
theorem card_tableVar (q : ℕ) :
    Fintype.card (G.TableVar q) = ∑ v : G.V, q ^ G.degree v := by
  classical
  calc
    Fintype.card (G.TableVar q) = Nat.card (G.TableVar q) := Nat.card_eq_fintype_card.symm
    _ = ∑ v : G.V, q ^ G.degree v := by
      unfold IncidenceGraph.TableVar
      rw [Nat.card_sigma]
      refine Finset.sum_congr rfl fun v _ => ?_
      change Nat.card (G.Incident v → Fin q) = q ^ Fintype.card (G.Incident v)
      rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card]

/-- Bounding all vertex degrees by `b` bounds the table-variable count by `|V(G)| * q ^ b`. -/
theorem card_tableVar_le {q b : ℕ} (hq : 0 < q) (h : ∀ v, G.degree v ≤ b) :
    Fintype.card (G.TableVar q) ≤ Fintype.card G.V * q ^ b := by
  classical
  calc
    Fintype.card (G.TableVar q) = ∑ v : G.V, q ^ G.degree v := G.card_tableVar q
    _ ≤ ∑ _v : G.V, q ^ b := Finset.sum_le_sum fun v _ => Nat.pow_le_pow_right hq (h v)
    _ = Fintype.card G.V * q ^ b := by simp

end Monomials

end IncidenceGraph

/-! ### Graph families and canonical `PolynomialFamily` -/

/-- A sequence of finite loopless multigraphs indexed by `n : ℕ`. -/
abbrev GraphFamily :=
  ℕ → IncidenceGraph

namespace GraphFamily

/-- A graph family has polynomial order if `n ↦ |V(G n)|` is polynomially bounded. -/
@[expose] def PolynomialOrder (G : GraphFamily) : Prop :=
  PolynomiallyBounded fun n => Fintype.card (G n).V

/-- A graph family has uniformly bounded maximum vertex degree. -/
@[expose] def BoundedDegree (G : GraphFamily) : Prop :=
  ∃ b, ∀ n (v : (G n).V), (G n).degree v ≤ b

/-- A graph family has uniformly bounded connected-component orders. -/
@[expose] def BoundedComponents (G : GraphFamily) : Prop :=
  ∃ b, ∀ n (v : (G n).V), ((G n).component v).card ≤ b

/-- A graph family has uniformly bounded cutwidth. -/
@[expose] def BoundedCutwidth (G : GraphFamily) : Prop :=
  ∃ b, ∀ n, (G n).CutwidthAtMost b

/-- A graph family has uniformly bounded treewidth. -/
@[expose] def BoundedTreewidth (G : GraphFamily) : Prop :=
  ∃ b, ∀ n, (G n).TreewidthAtMost b

end GraphFamily

/-- Canonical `PolynomialFamily K` of vertex-table contractions for a `GraphFamily`, with edge
alphabet `Fin n` at index `n`. -/
@[expose] noncomputable def contractionFamily (K : Type u) [CommSemiring K] (G : GraphFamily) :
    PolynomialFamily K where
  vars n := Fintype.card ((G n).TableVar n)
  poly n := (G n).contractionPoly K n

/-- Every polynomial-order, bounded-degree graph family gives a p-family over every commutative
semiring. -/
theorem contractionFamily_isPFamily (K : Type u) [CommSemiring K] (G : GraphFamily)
    (hord : G.PolynomialOrder) (hdeg : G.BoundedDegree) :
    (contractionFamily K G).IsPFamily := by
  obtain ⟨b, hb⟩ := hdeg
  refine ⟨?_, hord.mono_of_le fun n => (G n).totalDegree_contractionPoly_le K⟩
  have hbound : PolynomiallyBounded (fun n => Fintype.card (G n).V * (n + 1) ^ b) := by
    have h1 : PolynomiallyBounded (fun n => Fintype.card (G n).V) := hord
    fun_prop
  refine hbound.mono_of_le fun n => ?_
  dsimp only [contractionFamily]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · calc
      Fintype.card ((G 0).TableVar 0) = ∑ v : (G 0).V, 0 ^ (G 0).degree v :=
        (G 0).card_tableVar 0
      _ ≤ ∑ _v : (G 0).V, 1 := Finset.sum_le_sum fun v _ => by
        cases (G 0).degree v <;> simp
      _ = Fintype.card (G 0).V * (0 + 1) ^ b := by simp
  · exact ((G n).card_tableVar_le hn (hb n)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) b))

/-! ### Finite paths and their structural invariants -/

namespace IncidenceGraph

/-- The `n`-vertex path multigraph: edge `i : Fin (n - 1)` joins vertices `i` and `i + 1`. -/
@[expose] def path (n : ℕ) : IncidenceGraph where
  V := Fin n
  E := Fin (n - 1)
  left i := ⟨i.val, by have := i.isLt; omega⟩
  right i := ⟨i.val + 1, by have := i.isLt; omega⟩
  loopless i h := by
    have bad := congrArg Fin.val h
    change i.val = i.val + 1 at bad
    omega

/-- The `n`-vertex path has order `n`. -/
@[simp] theorem path_order (n : ℕ) : Fintype.card (path n).V = n :=
  Fintype.card_fin n

private theorem path_incident_cases {n : ℕ} {v : Fin n} (e : (path n).Incident v) :
    e.val.val = v.val ∨ e.val.val + 1 = v.val := by
  rcases e.property with h | h
  · exact Or.inl (congrArg Fin.val h)
  · exact Or.inr (congrArg Fin.val h)

/-- Every vertex in `path n` has degree at most `2`. -/
theorem path_degree_le (n : ℕ) (v : (path n).V) : (path n).degree v ≤ 2 := by
  let side : (path n).Incident v → Bool := fun e => decide (e.val.val = v.val)
  have inj : Function.Injective side := by
    intro e f h
    have same : (e.val.val = v.val) ↔ (f.val.val = v.val) := by
      simpa [side] using h
    have he := path_incident_cases e
    have hf := path_incident_cases f
    apply Subtype.ext
    apply Fin.ext
    omega
  simpa [degree] using Fintype.card_le_of_injective side inj

/-- Every pair of vertices in `path n` lies in the same connected component. -/
theorem path_connected (n : ℕ) (u v : (path n).V) : (path n).Connected u v := by
  let first : Fin n := ⟨0, by have := u.isLt; omega⟩
  have fromFirst (k : ℕ) (hk : k < n) :
      (path n).Connected first ⟨k, hk⟩ ∧ (path n).Connected ⟨k, hk⟩ first := by
    induction k with
    | zero => exact ⟨.refl, .refl⟩
    | succ k ih =>
      let prior : Fin n := ⟨k, by omega⟩
      let edge : Fin (n - 1) := ⟨k, by omega⟩
      obtain ⟨forward, backward⟩ := ih prior.isLt
      exact ⟨forward.tail ⟨edge, Or.inl ⟨rfl, rfl⟩⟩,
        backward.head ⟨edge, Or.inr ⟨rfl, rfl⟩⟩⟩
  exact (fromFirst u.val u.isLt).2.trans (fromFirst v.val v.isLt).1

/-- Every vertex's connected component in `path n` is all of `Fin n`. -/
theorem path_component (n : ℕ) (v : (path n).V) : (path n).component v = Finset.univ := by
  classical
  ext w
  simp [component, path_connected]

/-- Every vertex's connected component in `path n` has cardinality `n`. -/
@[simp, scoped grind =] theorem path_component_card (n : ℕ) (v : (path n).V) :
    ((path n).component v).card = n := by
  rw [path_component]
  exact path_order n

/-- Beyond any index `start`, some path has a component of order strictly exceeding `b`. -/
theorem path_component_growth (b start : ℕ) :
    ∃ n, start ≤ n ∧ ∃ v : (path n).V, b < ((path n).component v).card := by
  let n := max b start + 1
  have hb := le_max_left b start
  have hs := le_max_right b start
  let v : (path n).V := ⟨0, Nat.zero_lt_succ _⟩
  refine ⟨n, by dsimp [n]; omega, v, ?_⟩
  exact (show b < n by dsimp [n]; omega).trans_eq (path_component_card n v).symm

/-- The path family does not have uniformly bounded connected components. -/
theorem path_component_unbounded : ¬ GraphFamily.BoundedComponents path := by
  rintro ⟨b, bound⟩
  obtain ⟨n, _, v, bigger⟩ := path_component_growth b 0
  exact (bound n v).not_gt bigger

/-- The path family has polynomial order. -/
theorem path_polynomialOrder : GraphFamily.PolynomialOrder path := by
  have hid : PolynomiallyBounded (fun n : ℕ => n) := by fun_prop
  simpa only [GraphFamily.PolynomialOrder, path_order] using hid

/-- Every `path n` has cutwidth at most `1`. -/
theorem path_cutwidth (n : ℕ) : (path n).CutwidthAtMost 1 := by
  classical
  let order : (path n).V ≃ Fin (Fintype.card (path n).V) := finCongr (path_order n).symm
  refine ⟨order, fun k => Finset.card_le_one.2 ?_⟩
  intro e he f hf
  have crossing (i : (path n).E) (hi : i ∈ (path n).cutEdges order k) :
      i.val + 1 = k := by
    have h := (Finset.mem_filter.mp hi).2
    change ¬ (i.val < k ↔ i.val + 1 < k) at h
    omega
  exact Fin.ext (by have := crossing e he; have := crossing f hf; omega)

end IncidenceGraph

/-! ### Chain-product dynamic programming and `VBP` upper bound for paths -/

section PathVBP

open IncidenceGraph

variable {Q R : Type*} [Fintype Q] [CommSemiring R]

/-- Prefix path-weight table after processing the first `m` transition layers. -/
@[expose] def chainPrefix : (m : ℕ) → (Q → R) → (Fin m → Q → Q → R) → Q → R
  | 0, L, _, z => L z
  | n + 1, L, T, z =>
      ∑ q : Q, chainPrefix n L (fun i => T i.castSucc) q * T (Fin.last n) q z

/-- Base case of `chainPrefix`. -/
@[simp, scoped grind =] theorem chainPrefix_zero (L : Q → R) (T : Fin 0 → Q → Q → R) (z : Q) :
    chainPrefix 0 L T z = L z :=
  rfl

/-- Inductive step of `chainPrefix`. -/
theorem chainPrefix_succ (n : ℕ) (L : Q → R) (T : Fin (n + 1) → Q → Q → R) (z : Q) :
    chainPrefix (n + 1) L T z =
      ∑ q : Q, chainPrefix n L (fun i => T i.castSucc) q * T (Fin.last n) q z :=
  rfl

/-- Any ring homomorphism commutes with `chainPrefix`. -/
theorem map_chainPrefix {S : Type*} [CommSemiring S] (φ : R →+* S) :
    ∀ (m : ℕ) (L : Q → R) (T : Fin m → Q → Q → R) (z : Q),
      φ (chainPrefix m L T z) =
        chainPrefix m (fun x => φ (L x)) (fun i x y => φ (T i x y)) z
  | 0, _, _, _ => rfl
  | n + 1, L, T, z => by
      simp only [chainPrefix_succ, map_sum, map_mul]
      exact Finset.sum_congr rfl fun q _ => by rw [map_chainPrefix φ n]

/-- Left-to-right dynamic programming identity for weighted path sums. -/
theorem sum_chain_product_eq (m : ℕ) (L : Q → R) (T : Fin m → Q → Q → R) (Z : Q → R) :
    (∑ a : Fin (m + 1) → Q,
      L (a 0) * (∏ i : Fin m, T i (a i.castSucc) (a i.succ)) * Z (a (Fin.last m))) =
      ∑ z : Q, chainPrefix m L T z * Z z := by
  classical
  induction m generalizing Z with
  | zero =>
    simpa using Fintype.sum_equiv (Equiv.funUnique (Fin 1) Q)
      (fun a => L (a 0) * Z (a 0)) (fun z => L z * Z z) (fun _ => rfl)
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => Q)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [chainPrefix_succ, ← ih (fun i => T i.castSucc) (fun q => T (Fin.last n) q z),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    let p : Fin (n + 2) → Q := Fin.snoc (α := fun _ : Fin (n + 2) => Q) a z
    change L (p 0) * (∏ i : Fin (n + 1), T i (p i.castSucc) (p i.succ)) * Z (p (Fin.last (n + 1))) =
      _
    dsimp only [p]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_apply_zero, Fin.snoc_castSucc, Fin.snoc_last,
      show (Fin.last n).succ = Fin.last (n + 1) from rfl,
      show ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc from fun _ => rfl, mul_assoc]

private def pathLeftVar (m q : ℕ) (x : Fin q) : (path (m + 2)).TableVar q :=
  ⟨(0 : Fin (m + 2)), fun _ => x⟩

private def pathMiddleVar (m q : ℕ) (i : Fin m) (x y : Fin q) : (path (m + 2)).TableVar q :=
  ⟨i.succ.castSucc, fun e => if e.val.val = i.val then x else y⟩

private def pathRightVar (m q : ℕ) (y : Fin q) : (path (m + 2)).TableVar q :=
  ⟨Fin.last (m + 1), fun _ => y⟩

private def pathSingleVar (q : ℕ) : (path 1).TableVar q :=
  ⟨(0 : Fin 1), fun e => Fin.elim0 e.val⟩

private theorem path_tableIndex_left (m q : ℕ) (a : Fin (m + 1) → Fin q) :
    (path (m + 2)).tableIndex a (0 : Fin (m + 2)) = pathLeftVar m q (a 0) := by
  apply congrArg (Sigma.mk (0 : Fin (m + 2)))
  funext e
  apply congrArg a
  apply Fin.ext
  have h := path_incident_cases e
  change e.val.val = 0 ∨ e.val.val + 1 = 0 at h
  change e.val.val = 0
  omega

private theorem path_tableIndex_middle (m q : ℕ) (a : Fin (m + 1) → Fin q) (i : Fin m) :
    (path (m + 2)).tableIndex a i.succ.castSucc =
      pathMiddleVar m q i (a i.castSucc) (a i.succ) := by
  apply congrArg (Sigma.mk i.succ.castSucc)
  funext e
  have h := path_incident_cases e
  change e.val.val = i.val + 1 ∨ e.val.val + 1 = i.val + 1 at h
  split <;> apply congrArg a <;> apply Fin.ext
  · assumption
  · change e.val.val = i.val + 1
    omega

private theorem path_tableIndex_right (m q : ℕ) (a : Fin (m + 1) → Fin q) :
    (path (m + 2)).tableIndex a (Fin.last (m + 1)) = pathRightVar m q (a (Fin.last m)) := by
  apply congrArg (Sigma.mk (Fin.last (m + 1)))
  funext e
  apply congrArg a
  apply Fin.ext
  have h := path_incident_cases e
  have bound := e.val.isLt
  change e.val.val < m + 1 at bound
  change e.val.val = m + 1 ∨ e.val.val + 1 = m + 1 at h
  change e.val.val = m
  omega

private theorem path_contraction_zero (K : Type u) [CommSemiring K] (q : ℕ) :
    (path 0).contraction K q = 1 := by
  classical
  change (∑ a : Fin 0 → Fin q,
    ∏ v : Fin 0, (X ((path 0).tableIndex a v) : MvPolynomial ((path 0).TableVar q) K)) = 1
  simp

private theorem path_contraction_one (K : Type u) [CommSemiring K] (q : ℕ) :
    (path 1).contraction K q = X (pathSingleVar q) := by
  classical
  change (∑ a : Fin 0 → Fin q,
    ∏ v : Fin 1, (X ((path 1).tableIndex a v) : MvPolynomial ((path 1).TableVar q) K)) = _
  rw [Fintype.sum_unique, Fin.prod_univ_one]
  apply congrArg X
  apply congrArg (Sigma.mk (0 : Fin 1))
  funext e
  exact Fin.elim0 e.val

private theorem path_assignmentMonomial_eq (K : Type u) [CommSemiring K] (m q : ℕ)
    (a : Fin (m + 1) → Fin q) :
    (path (m + 2)).assignmentMonomial K a =
      X (pathLeftVar m q (a 0)) *
        (∏ i : Fin m, X (pathMiddleVar m q i (a i.castSucc) (a i.succ))) *
        X (pathRightVar m q (a (Fin.last m))) := by
  classical
  change (∏ v : Fin (m + 2),
    (X ((path (m + 2)).tableIndex a v) : MvPolynomial ((path (m + 2)).TableVar q) K)) = _
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  change (X ((path (m + 2)).tableIndex a (0 : Fin (m + 2))) :
      MvPolynomial ((path (m + 2)).TableVar q) K) *
    (∏ i : Fin m, X ((path (m + 2)).tableIndex a i.succ.castSucc)) *
    X ((path (m + 2)).tableIndex a (Fin.last (m + 1))) = _
  simp only [path_tableIndex_left, path_tableIndex_middle, path_tableIndex_right]

private theorem path_contraction_eq (K : Type u) [CommSemiring K] (m q : ℕ) :
    (path (m + 2)).contraction K q =
      ∑ z : Fin q,
        chainPrefix m (fun x => X (pathLeftVar m q x))
          (fun i x y => X (pathMiddleVar m q i x y)) z *
          X (pathRightVar m q z) := by
  classical
  calc
    (path (m + 2)).contraction K q =
        ∑ a : Fin (m + 1) → Fin q, (path (m + 2)).assignmentMonomial K a := by
      unfold IncidenceGraph.contraction
      refine Finset.sum_congr ?_ fun _ _ => rfl
      exact congrArg (@Finset.univ (Fin (m + 1) → Fin q)) (Subsingleton.elim _ _)
    _ = _ := by
      simp_rw [path_assignmentMonomial_eq]
      exact sum_chain_product_eq (Q := Fin q)
        (R := MvPolynomial ((path (m + 2)).TableVar q) K) m
        (fun x => X (pathLeftVar m q x))
        (fun i x y => X (pathMiddleVar m q i x y))
        (fun x => X (pathRightVar m q x))

private theorem chainPrefix_exists_affineABP {K : Type u} [CommSemiring K] {n q : ℕ} (k : ℕ)
    (left : Fin q → AffineLabel K n) (middle : Fin k → Fin q → Fin q → AffineLabel K n) :
    ∃ (m : ℕ) (P : AffineABP K n m) (state : Fin q → Fin m),
      (∀ j, P.sums AffineLabel.polynomial (state j) =
        chainPrefix k (fun a => (left a).polynomial)
          (fun i a b => (middle i a b).polynomial) j) ∧
      P.size ≤ 1 + q * 2 + k * (q * (q + 1)) := by
  induction k with
  | zero =>
    obtain ⟨m, P, state, hval, hsize⟩ :=
      AffineABP.exists_layer (LabelledBP.target : AffineABP K n 1) (fun _ : Fin 1 => 0)
        (fun _ j => left j)
    refine ⟨m, P, state, fun j => ?_, ?_⟩
    · simpa [LabelledBP.sums_target] using hval j
    · simpa [AffineABP.size, LabelledBP.edgeCount] using hsize
  | succ k ih =>
    obtain ⟨m, P, state, hprior, hcost⟩ := ih (fun i => middle i.castSucc)
    obtain ⟨m', Q, state', hnext, hcost'⟩ := AffineABP.exists_layer P state (middle (Fin.last k))
    refine ⟨m', Q, state', fun j => ?_, ?_⟩
    · simpa only [chainPrefix_succ, hprior] using hnext j
    · rw [Nat.succ_mul]
      omega

/-- Layered affine ABP realization of a `chainPrefix` weighted path sum. -/
theorem chain_exists_affineABP {K : Type u} [CommSemiring K] {n q : ℕ} (k : ℕ)
    (left right : Fin q → AffineLabel K n) (middle : Fin k → Fin q → Fin q → AffineLabel K n) :
    ∃ (m : ℕ) (P : AffineABP K n m),
      P.polynomial =
        ∑ j : Fin q,
          chainPrefix k (fun a => (left a).polynomial)
            (fun i a b => (middle i a b).polynomial) j *
            (right j).polynomial ∧
      P.size ≤ 1 + q * 2 + k * (q * (q + 1)) + (q + 3) := by
  obtain ⟨m, P, state, hprior, hcost⟩ := chainPrefix_exists_affineABP k left middle
  obtain ⟨m', Q, out, hnext, hcost'⟩ :=
    AffineABP.exists_layer P state (fun i (_ : Fin 1) => right i)
  refine ⟨m' + 1, Q.node [(AffineLabel.ofScalar 1, out 0)], ?_, ?_⟩
  · simp only [AffineABP.polynomial, LabelledBP.value, LabelledBP.source,
      LabelledBP.sums_node_last, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      AffineLabel.polynomial_ofScalar, map_one, one_mul, add_zero]
    simpa only [hprior] using hnext 0
  · change m' + 1 + (Q.edgeCount + 1) ≤ _
    have hQ : m' + Q.edgeCount ≤ P.size + 1 * (q + 1) := hcost'
    omega

/-- For every `n`, `(path n).contractionPoly K n` is computed by an `AffineABP` of size at most
`3 * (n + 1) ^ 3 + 2`. -/
theorem path_exists_affineABP (K : Type u) [CommSemiring K] (n : ℕ) :
    ∃ (m : ℕ) (P : AffineABP K (Fintype.card ((path n).TableVar n)) m),
      P.polynomial = (path n).contractionPoly K n ∧ P.size ≤ 3 * (n + 1) ^ 3 + 2 := by
  match n with
  | 0 =>
    refine ⟨1, LabelledBP.target, ?_, ?_⟩
    · simp [IncidenceGraph.contractionPoly, path_contraction_zero, AffineABP.polynomial,
        LabelledBP.value, LabelledBP.source]
    · simp [AffineABP.size, LabelledBP.edgeCount]
  | 1 =>
    let v : Fin (Fintype.card ((path 1).TableVar 1)) := (path 1).tableVarEquiv 1 (pathSingleVar 1)
    refine ⟨2, LabelledBP.target.node [(AffineLabel.ofVar v, 0)], ?_, ?_⟩
    · simp only [IncidenceGraph.contractionPoly, path_contraction_one, rename_X,
        AffineABP.polynomial, LabelledBP.value, LabelledBP.source, LabelledBP.sums_node_last,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, AffineLabel.polynomial_ofVar,
        LabelledBP.sums_target, mul_one, add_zero, v]
    · simp [AffineABP.size, LabelledBP.edgeCount]
  | m + 2 =>
    let q := m + 2
    let e := (path q).tableVarEquiv q
    obtain ⟨sz, P, hval, hsize⟩ := chain_exists_affineABP (K := K) m
      (fun a => AffineLabel.ofVar (e (pathLeftVar m q a)))
      (fun a => AffineLabel.ofVar (e (pathRightVar m q a)))
      (fun i a b => AffineLabel.ofVar (e (pathMiddleVar m q i a b)))
    refine ⟨sz, P, ?_, hsize.trans ?_⟩
    · rw [hval, IncidenceGraph.contractionPoly, path_contraction_eq]
      simp only [AffineLabel.polynomial_ofVar, map_sum, map_mul, rename_X]
      refine (Finset.sum_congr rfl fun z _ => ?_).symm
      have hmap : MvPolynomial.rename e
          (chainPrefix m (fun x => (X (pathLeftVar m q x) :
              MvPolynomial ((path q).TableVar q) K))
            (fun i x y => X (pathMiddleVar m q i x y)) z) =
          chainPrefix m (fun x => X (e (pathLeftVar m q x)))
            (fun i x y => X (e (pathMiddleVar m q i x y))) z := by
        simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X] using
          map_chainPrefix (MvPolynomial.rename e).toRingHom m
            (fun x => (X (pathLeftVar m q x) : MvPolynomial ((path q).TableVar q) K))
            (fun i x y => X (pathMiddleVar m q i x y)) z
      exact congrArg (· * X (e (pathRightVar m q z))) hmap
    · dsimp only [q]
      nlinarith only [Nat.zero_le m, Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3)]

/-- **Unconditional `VBP` upper bound for paths**: over every commutative semiring `K`, the path
contraction family belongs to `VBP K`. -/
theorem pathContractionFamily_mem_VBP (K : Type u) [CommSemiring K] :
    contractionFamily K path ∈ VBP K := by
  have hpf := contractionFamily_isPFamily K path path_polynomialOrder ⟨2, path_degree_le⟩
  choose m P hPpoly hPsize using path_exists_affineABP K
  refine ⟨hpf, m, P, ?_, hPpoly⟩
  exact (show PolynomiallyBounded (fun n => 3 * (n + 1) ^ 3 + 2) by fun_prop).mono_of_le hPsize

end PathVBP

/-! ### Parallel-edge multigraph boundary witness -/

/-- A 2-vertex multigraph with 2 parallel edges has vertex degree `2`, `8` table variables at
`q = 2`, and contraction total degree `2` (exercising the multigraph boundary of
`IncidenceGraph`). -/
private example :
    let G : IncidenceGraph :=
      { V := Bool, E := Bool, left := fun _ => false, right := fun _ => true,
        loopless := fun _ => Bool.false_ne_true }
    G.degree false = 2 ∧ Fintype.card (G.TableVar 2) = 8 ∧
      (G.contraction ℤ 2).totalDegree = 2 := by
  intro G
  have hdeg (v : G.V) : G.degree v = 2 := by
    have heq : G.Incident v ≃ Bool :=
      { toFun := Subtype.val
        invFun := fun e => ⟨e, by cases v <;> simp [G]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard : G.degree v = Fintype.card Bool :=
      @Fintype.card_congr _ _ (G.incidentFintype v) _ heq
    simpa using hcard
  refine ⟨hdeg false, ?_, ?_⟩
  · have hcard : Fintype.card (G.TableVar 2) = ∑ v : G.V, 2 ^ G.degree v := by
      convert G.card_tableVar 2
    rw [hcard]
    change ∑ v : Bool, 2 ^ G.degree v = 8
    simp [hdeg]
  · simpa [G] using G.totalDegree_contraction ℤ (fun _ => (0 : Fin 2))

end Cslib.Circuits.Arithmetic.Hierarchy
