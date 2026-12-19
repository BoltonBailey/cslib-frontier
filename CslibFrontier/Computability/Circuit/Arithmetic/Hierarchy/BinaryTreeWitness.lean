/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Hierarchy.GraphContractions
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Tauto

/-!
# Complete binary tree contractions and the witness for `VP`

This module constructs the complete binary tree multigraph family `completeBinaryTrees` of height
`⌊log₂ n⌋`, proves its structural invariants (`BinaryTree.degree_le_three`,
`BinaryTree.treewidth_one`, `completeBinaryTrees_polynomialOrder`, and unbounded cutwidth
`BinaryTree.log_cutwidth_unbounded`), and establishes the unconditional `VP` upper bound
(`completeBinaryTreesContractionFamily_mem_VP`) over every commutative semiring via bottom-up
message passing synthesized directly through `Cslib.Circuits.Synthesis`.

## Main definitions

* `Cslib.Circuits.Arithmetic.Hierarchy.BinaryTree.V`, `E`, `graph`: complete binary tree of height
  `h` as an `IncidenceGraph`.
* `Cslib.Circuits.Arithmetic.Hierarchy.completeBinaryTrees`: the graph family
  `n ↦ BinaryTree.graph (Nat.log 2 n)`.
* `Cslib.Circuits.Arithmetic.Hierarchy.BinaryTree.MessageTree`: bottom-up message computation tree
  for binary-tree contractions.

## Main results

* `Cslib.Circuits.Arithmetic.Hierarchy.BinaryTree.card_vertices`, `degree_le_three`,
  `treewidth_one`: order `2 ^ (h + 1) - 1`, maximum degree at most `3`, and treewidth at most `1`.
* `Cslib.Circuits.Arithmetic.Hierarchy.BinaryTree.not_cutwidth_odd`, `log_cutwidth_gt`,
  `log_cutwidth_unbounded`: every linear ordering of `BinaryTree.graph (2 * n + 1)` has a cut of
  at least `n + 1` crossing edges, so `completeBinaryTrees` has unbounded cutwidth.
* `Cslib.Circuits.Arithmetic.Hierarchy.BinaryTree.realizes_contraction`,
  `exists_circuit_contraction`, `completeBinaryTreesContractionFamily_mem_VP`: bottom-up message
  passing synthesizes polynomial-size arithmetic circuits for `completeBinaryTrees`, proving
  `contractionFamily K completeBinaryTrees ∈ VP K` over every commutative semiring `K`.

## References

* [OpenAI, *Paths, Trees, and Grids Separate Valiant's Hierarchy*][OpenAI2026ValiantHierarchy],
  source revision `d8a83e95f2784780115951f4e26343f0de305676` (`OAI.Hierarchy.{BinaryTreeCore,
  BinaryTree,BinaryTreeSplit,BinaryTreeTablePorts,BinaryTreeMessages,BinaryTreeWitnessSize,
  BinaryTreeWitnessCircuit,BinaryTreeCrossing,BinaryTreeCutwidth}`)
-/

public section

namespace Cslib.Circuits.Arithmetic.Hierarchy

open Cslib.Circuits MvPolynomial
open scoped BigOperators

universe u

namespace BinaryTree

/-! ### Complete binary tree vertices, edges, and incidence structure -/

/-- Vertices of the rooted complete binary tree of height `h`. -/
@[expose] def V : ℕ → Type
  | 0 => Unit
  | h + 1 => Option (Bool × V h)

/-- Edges of the rooted complete binary tree of height `h`. -/
@[expose] def E : ℕ → Type
  | 0 => Empty
  | h + 1 => Bool ⊕ (Bool × E h)

/-- Finiteness of vertices of `BinaryTree.V h`. -/
instance vertexFintype : (h : ℕ) → Fintype (V h)
  | 0 => inferInstanceAs (Fintype Unit)
  | h + 1 =>
    letI := vertexFintype h
    inferInstanceAs (Fintype (Option (Bool × V h)))

/-- Finiteness of edges of `BinaryTree.E h`. -/
instance edgeFintype : (h : ℕ) → Fintype (E h)
  | 0 => inferInstanceAs (Fintype Empty)
  | h + 1 =>
    letI := edgeFintype h
    inferInstanceAs (Fintype (Bool ⊕ (Bool × E h)))

/-- Root vertex of the height-`h` complete binary tree. -/
@[expose] def root : (h : ℕ) → V h
  | 0 => ()
  | _ + 1 => none

/-- Embed a height-`h` vertex into child side `c` of the height-`(h + 1)` tree. -/
@[expose] def child {h : ℕ} (c : Bool) (v : V h) : V (h + 1) :=
  some (c, v)

/-- Root edge going to side `c`. -/
@[expose] def rootEdge {h : ℕ} (c : Bool) : E (h + 1) :=
  Sum.inl c

/-- Embed a height-`h` edge into child side `c` of the height-`(h + 1)` tree. -/
@[expose] def childEdge {h : ℕ} (c : Bool) (e : E h) : E (h + 1) :=
  Sum.inr (c, e)

/-- Parent endpoint of an edge in the height-`h` complete binary tree. -/
@[expose] def left : (h : ℕ) → E h → V h
  | 0, e => nomatch e
  | _ + 1, .inl _ => none
  | h + 1, .inr (c, e) => child c (left h e)

/-- Child endpoint of an edge in the height-`h` complete binary tree. -/
@[expose] def right : (h : ℕ) → E h → V h
  | 0, e => nomatch e
  | h + 1, .inl c => child c (root h)
  | h + 1, .inr (c, e) => child c (right h e)

/-- Child side (`false` / `true`) of an edge relative to its parent endpoint. -/
@[expose] def side : (h : ℕ) → E h → Bool
  | 0, e => nomatch e
  | _ + 1, .inl c => c
  | h + 1, .inr (_, e) => side h e

/-- Depth of a vertex from the root. -/
@[expose] def level : (h : ℕ) → V h → ℕ
  | 0, _ => 0
  | _ + 1, none => 0
  | h + 1, some (_, v) => level h v + 1

/-- Parent map on vertices (fixing the root). -/
@[expose] noncomputable def parent : (h : ℕ) → V h → V h
  | 0, v => v
  | _ + 1, none => none
  | h + 1, some (c, v) =>
    open Classical in if v = root h then none else child c (parent h v)

/-- The root is its own parent. -/
@[simp, scoped grind =] theorem parent_root (h : ℕ) : parent h (root h) = root h := by
  cases h <;> rfl

/-- The root lies at level `0`. -/
@[simp, scoped grind =] theorem level_root (h : ℕ) : level h (root h) = 0 := by
  cases h <;> rfl

/-- Every nonroot vertex has strictly smaller parent level. -/
theorem parent_lt : ∀ h (v : V h), v ≠ root h → level h (parent h v) < level h v := by
  intro h
  induction h with
  | zero =>
    intro v ne
    cases v
    exact (ne rfl).elim
  | succ h ih =>
    intro v ne
    rcases v with _ | ⟨c, v⟩
    · exact (ne rfl).elim
    · classical
      by_cases hv : v = root h
      · simp [parent, hv, level]
      · simpa [parent, hv, level, child] using ih v hv

/-- No edge has the root as its child endpoint. -/
@[simp] theorem right_ne_root : ∀ h (e : E h), right h e ≠ root h
  | 0, e => nomatch e
  | _ + 1, .inl _ => by intro eqn; cases eqn
  | _ + 1, .inr (_, _) => by intro eqn; cases eqn

/-- The parent of the child endpoint of an edge is its parent endpoint. -/
@[simp, scoped grind =] theorem parent_right : ∀ h (e : E h), parent h (right h e) = left h e
  | 0, e => nomatch e
  | h + 1, .inl c => by
      classical
      change (if root h = root h then none else child c (parent h (root h))) = none
      simp
  | h + 1, .inr (c, e) => by
      classical
      change (if right h e = root h then root (h + 1) else child c (parent h (right h e))) =
        child c (left h e)
      rw [ite_eq_right (right_ne_root h e), parent_right h e]

/-- No edge in the complete binary tree is a self-loop. -/
theorem left_ne_right (h : ℕ) (e : E h) : left h e ≠ right h e := by
  have lt := parent_lt h (right h e) (right_ne_root h e)
  rw [parent_right] at lt
  exact fun eqn => (Nat.ne_of_lt lt) (congrArg (level h) eqn)

/-- `child` is injective in both arguments. -/
theorem child_inj {h : ℕ} {a b : Bool} {v w : V h} (eqn : child a v = child b w) :
    a = b ∧ v = w := by
  have ep : (a, v) = (b, w) := Option.some.inj eqn
  exact ⟨congrArg Prod.fst ep, congrArg Prod.snd ep⟩

/-- Every nonroot vertex has at most one incoming edge from its parent. -/
theorem right_injective : ∀ h, Function.Injective (right h) := by
  intro h
  induction h with
  | zero => intro e; exact nomatch e
  | succ h ih =>
    rintro (a | ⟨a, e⟩) (b | ⟨b, f⟩) eqn
    · exact congrArg Sum.inl (child_inj (h := h) eqn).1
    · exact ((right_ne_root h f) (child_inj (h := h) eqn).2.symm).elim
    · exact ((right_ne_root h e) (child_inj (h := h) eqn).2).elim
    · obtain ⟨rfl, he⟩ := child_inj (h := h) eqn
      cases ih he
      rfl

/-- An edge is uniquely determined by its parent endpoint and child side. -/
theorem left_side_injective : ∀ h (e f : E h),
    left h e = left h f → side h e = side h f → e = f := by
  intro h
  induction h with
  | zero => intro e; exact nomatch e
  | succ h ih =>
    rintro (a | ⟨a, e⟩) (b | ⟨b, f⟩) eqn hs
    · exact congrArg Sum.inl hs
    · cases eqn
    · cases eqn
    · obtain ⟨rfl, he⟩ := child_inj eqn
      cases ih e f he hs
      rfl

/-- Recurrence for the vertex count of complete binary trees. -/
theorem card_succ (h : ℕ) : Fintype.card (V (h + 1)) = 2 * Fintype.card (V h) + 1 := by
  change Fintype.card (Option (Bool × V h)) = _
  simp

/-- The height-`h` complete binary tree has `2 ^ (h + 1) - 1` vertices. -/
theorem card_vertices (h : ℕ) : Fintype.card (V h) + 1 = 2 ^ (h + 1) := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [card_succ, pow_succ, ← ih]
    omega

/-- The height-`h` complete binary tree has `|V h| - 1` edges. -/
theorem card_edges_add_one : ∀ h, Fintype.card (E h) + 1 = Fintype.card (V h) := by
  intro h
  induction h with
  | zero => decide
  | succ h ih =>
    rw [card_succ]
    change Fintype.card (Bool ⊕ (Bool × E h)) + 1 = _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    omega

/-- The height-`h` complete binary tree as an `IncidenceGraph`. -/
@[expose] def graph (h : ℕ) : IncidenceGraph where
  V := V h
  E := E h
  left := left h
  right := right h
  loopless := left_ne_right h

/-- Every vertex of a complete binary tree has degree at most `3`. -/
theorem degree_le_three (h : ℕ) (v : (graph h).V) : (graph h).degree v ≤ 3 := by
  classical
  let code (e : (graph h).Incident v) : Option Bool :=
    if left h e.val = v then some (side h e.val) else none
  have injective : Function.Injective code := by
    intro e f same
    by_cases he : left h e.val = v <;> by_cases hf : left h f.val = v
    · exact Subtype.ext (left_side_injective h _ _ (he.trans hf.symm)
        (Option.some.inj (by simpa only [code, ite_eq_left he, ite_eq_left hf] using same)))
    · simp only [code, ite_eq_left he, ite_eq_right hf] at same
      cases same
    · simp only [code, ite_eq_right he, ite_eq_left hf] at same
      cases same
    · have re : right h e.val = v := e.property.resolve_left he
      have rf : right h f.val = v := f.property.resolve_left hf
      exact Subtype.ext (right_injective h (re.trans rf.symm))
  simpa [IncidenceGraph.degree] using Fintype.card_le_of_injective code injective

/-- Every complete binary tree has treewidth at most `1`, via
`SimpleGraph.parentGraph_isTree_of_rank` and `SimpleGraph.IsTree.treewidth_le_one`. -/
theorem treewidth_one (h : ℕ) : (graph h).TreewidthAtMost 1 := by
  have hsub : (graph h).toSimpleGraph ≤ SimpleGraph.parentGraph (parent h) := by
    rintro u v ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact SimpleGraph.parentGraph_adj.mpr ⟨left_ne_right h e, Or.inr (parent_right h e)⟩
    · exact SimpleGraph.parentGraph_adj.mpr ⟨(left_ne_right h e).symm, Or.inl (parent_right h e)⟩
  exact (SimpleGraph.treewidth_mono hsub).trans
    (SimpleGraph.parentGraph_isTree_of_rank (parent_root h) (parent_lt h)).treewidth_le_one

/-- Indexing complete binary trees by logarithmic height `⌊log₂ n⌋` gives polynomial order. -/
theorem log_order_polynomial :
    PolynomiallyBounded fun n => Fintype.card (graph (Nat.log 2 n)).V := by
  have hbound : PolynomiallyBounded (fun n : ℕ => 2 * n + 1) := by fun_prop
  refine hbound.mono_of_le fun n => ?_
  dsimp only
  change Fintype.card (V (Nat.log 2 n)) ≤ 2 * n + 1
  have size := card_vertices (Nat.log 2 n)
  rw [pow_succ] at size
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.log_zero_right] at size ⊢
    omega
  · have bound := Nat.pow_log_le_self 2 (Nat.ne_of_gt hn)
    omega

/-! ### Unbounded cutwidth of complete binary trees -/

private def grandChild {h : ℕ} (d : Bool × Bool) (v : V h) : V (h + 2) :=
  child d.1 (child d.2 v)

private def grandEdge {h : ℕ} (d : Bool × Bool) (e : E h) : E (h + 2) :=
  childEdge d.1 (childEdge d.2 e)

private theorem grandChild_injective {h : ℕ} (d : Bool × Bool) :
    Function.Injective (grandChild (h := h) d) := by
  intro u v eqn
  exact (child_inj (child_inj eqn).2).2

private theorem childEdge_inj {h : ℕ} {a b : Bool} {e f : E h}
    (eqn : childEdge a e = childEdge b f) : a = b ∧ e = f :=
  Prod.mk.inj (Sum.inr.inj eqn)

private theorem grandEdge_injective {h : ℕ} (d : Bool × Bool) :
    Function.Injective (grandEdge (h := h) d) := by
  intro e f eqn
  exact (childEdge_inj (childEdge_inj eqn).2).2

private theorem grandEdge_not_mem_range {h : ℕ} {a c : Bool × Bool} (diff : a ≠ c) (e : E h) :
    grandEdge a e ∉ Set.range (grandEdge (h := h) c) := by
  rintro ⟨x, hx⟩
  have outer := childEdge_inj hx
  have eqn : (c.1, c.2) = (a.1, a.2) := Prod.ext outer.1 (childEdge_inj outer.2).1
  exact diff eqn.symm

private theorem agree_root (h : ℕ) : ∀ (color : V h → Prop),
    (∀ e, color (left h e) ↔ color (right h e)) → ∀ v, color v ↔ color (root h) := by
  induction h with
  | zero =>
    intro color _ v
    cases v
    rfl
  | succ h ih =>
    intro color same v
    rcases v with _ | ⟨c, v⟩
    · rfl
    · exact (ih (fun z => color (child c z)) (fun e => same (childEdge c e)) v).trans
        (same (rootEdge c)).symm

private theorem crossing_outside {h : ℕ} (color : V (h + 2) → Prop)
    {a b c : Bool × Bool} (ac : a ≠ c) (bc : b ≠ c) {u v : V h}
    (hu : color (grandChild a u)) (hv : ¬ color (grandChild b v)) :
    ∃ e : E (h + 2), ¬ (color (left (h + 2) e) ↔ color (right (h + 2) e)) ∧
      e ∉ Set.range (grandEdge (h := h) c) := by
  classical
  by_contra missing
  have same (e : E (h + 2)) (outside : e ∉ Set.range (grandEdge (h := h) c)) :
      color (left (h + 2) e) ↔ color (right (h + 2) e) := by
    by_contra differs
    exact missing ⟨e, differs, outside⟩
  have toRoot (d : Bool × Bool) (dc : d ≠ c) (x : V h) :
      color (grandChild d x) ↔ color (root (h + 2)) := by
    have inTree := agree_root h (fun z => color (grandChild d z))
      (fun e => same (grandEdge d e) (grandEdge_not_mem_range dc e)) x
    have second := same (childEdge (h := h + 1) d.1 (rootEdge d.2)) (by
      rintro ⟨e, he⟩
      have impossible : childEdge c.2 e = rootEdge d.2 := (childEdge_inj he).2
      change (Sum.inr (c.2, e) : Bool ⊕ (Bool × E h)) = Sum.inl d.2 at impossible
      cases impossible)
    have first := same (rootEdge (h := h + 1) d.1) (by
      rintro ⟨e, he⟩
      change (Sum.inr (c.1, childEdge c.2 e) : Bool ⊕ (Bool × E (h + 1))) = Sum.inl d.1 at he
      cases he)
    exact inTree.trans (second.symm.trans first.symm)
  exact hv ((toRoot b bc v).mpr ((toRoot a ac u).mp hu))

private noncomputable def rankCut {h : ℕ} (rank : V h → ℕ) (k : ℕ) : Finset (E h) :=
  open Classical in Finset.univ.filter fun e => ¬ (rank (left h e) < k ↔ rank (right h e) < k)

private theorem mem_rankCut {h k : ℕ} {rank : V h → ℕ} (e : E h) :
    e ∈ rankCut rank k ↔ ¬ (rank (left h e) < k ↔ rank (right h e) < k) := by
  classical
  simp [rankCut]

private theorem cut_sides {h k : ℕ} {rank : V h → ℕ} (nonempty : 0 < (rankCut rank k).card) :
    (∃ x, rank x < k) ∧ (∃ y, k ≤ rank y) := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp nonempty
  have diff := (mem_rankCut e).mp he
  by_cases hl : rank (left h e) < k
  · exact ⟨⟨_, hl⟩, ⟨_, Nat.le_of_not_gt fun hr => diff ⟨fun _ => hr, fun _ => hl⟩⟩⟩
  · have hr : rank (right h e) < k := by tauto
    exact ⟨⟨_, hr⟩, ⟨_, Nat.le_of_not_gt hl⟩⟩

private theorem middle_of_three {A : Type} (f : A → ℕ) (a b c : A) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) : ∃ x y z : A, x ≠ y ∧ z ≠ y ∧ f x ≤ f y ∧ f y ≤ f z := by
  by_cases hab : f a ≤ f b
  · by_cases hbc : f b ≤ f c
    · exact ⟨a, b, c, ab, bc.symm, hab, hbc⟩
    · by_cases hac : f a ≤ f c
      · exact ⟨a, c, b, ac, bc, hac, by omega⟩
      · exact ⟨c, a, b, ac.symm, ab.symm, by omega, hab⟩
  · by_cases hac : f a ≤ f c
    · exact ⟨b, a, c, ab.symm, ac.symm, by omega, hac⟩
    · by_cases hbc : f b ≤ f c
      · exact ⟨b, c, a, bc, ac, hbc, by omega⟩
      · exact ⟨c, b, a, bc.symm, ab, by omega, by omega⟩

private theorem expand_cut {h n : ℕ} (rank : V (h + 2) → ℕ)
    (lower : ∀ d : Bool × Bool, ∃ k, n + 1 ≤ (rankCut (rank ∘ grandChild d) k).card) :
    ∃ k, n + 2 ≤ (rankCut rank k).card := by
  classical
  choose k good using lower
  obtain ⟨x, y, z, hxy, hzy, hlo, hhi⟩ := middle_of_three k (false, false) (false, true)
    (true, false) (by decide) (by decide) (by decide)
  obtain ⟨⟨u, hu⟩, _⟩ := cut_sides ((Nat.zero_lt_succ n).trans_le (good x))
  obtain ⟨_, ⟨v, hv⟩⟩ := cut_sides ((Nat.zero_lt_succ n).trans_le (good z))
  have early : rank (grandChild x u) < k y := hu.trans_le hlo
  have late : ¬ rank (grandChild z v) < k y := not_lt.mpr (hhi.trans hv)
  obtain ⟨e, he, outside⟩ := crossing_outside (fun p => rank p < k y) hxy hzy early late
  let emb : E h ↪ E (h + 2) := ⟨grandEdge y, grandEdge_injective y⟩
  let S := (rankCut (rank ∘ grandChild y) (k y)).map emb
  have subset : S ⊆ rankCut rank (k y) := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    exact (mem_rankCut _).mpr ((mem_rankCut (rank := rank ∘ grandChild y) s).mp hs)
  have fresh : e ∉ S := by
    intro heS
    obtain ⟨s, _, hs⟩ := Finset.mem_map.mp heS
    exact outside ⟨s, hs⟩
  have extra : insert e S ⊆ rankCut rank (k y) :=
    Finset.insert_subset ((mem_rankCut e).mpr he) subset
  have cardinal := Finset.card_le_card extra
  simp only [Finset.card_insert_of_notMem fresh, S, Finset.card_map] at cardinal
  exact ⟨k y, (Nat.succ_le_succ (good y)).trans cardinal⟩

private theorem rankCut_odd (n : ℕ) (rank : V (2 * n + 1) → ℕ) (inj : Function.Injective rank) :
    ∃ k, n + 1 ≤ (rankCut rank k).card := by
  induction n with
  | zero =>
    let e : E 1 := rootEdge false
    have diff : rank (left 1 e) ≠ rank (right 1 e) := fun he => left_ne_right 1 e (inj he)
    let k := max (rank (left 1 e)) (rank (right 1 e))
    have mem : e ∈ rankCut rank k := by
      apply (mem_rankCut e).mpr
      dsimp [k]
      omega
    exact ⟨k, Finset.card_pos.mpr ⟨e, mem⟩⟩
  | succ n ih =>
    apply expand_cut (h := 2 * n + 1) rank
    intro d
    exact ih (rank ∘ grandChild d) (inj.comp (grandChild_injective d))

/-- Every linear ordering of the complete binary tree of height `2 * n + 1` has a cut with more
than `n` crossing edges. -/
theorem not_cutwidth_odd (n : ℕ) : ¬ (graph (2 * n + 1)).CutwidthAtMost n := by
  rintro ⟨ord, cap⟩
  obtain ⟨k, hk⟩ := rankCut_odd n (fun v => (ord v).val) (fun _ _ h => ord.injective (Fin.ext h))
  have bound : (rankCut (fun v => (ord v).val) k).card ≤ n := cap k
  omega

private theorem rankCut_height {n h : ℕ} (depth : 2 * n + 1 ≤ h) :
    ∀ rank : V h → ℕ, Function.Injective rank → ∃ k, n + 1 ≤ (rankCut rank k).card := by
  induction depth with
  | refl => exact rankCut_odd n
  | @step h _ ih =>
    intro rank inj
    have vertexInj : Function.Injective (child (h := h) false) := fun _ _ eqn =>
      (child_inj eqn).2
    let emb : E h ↪ E (h + 1) := ⟨childEdge false, fun _ _ eqn => (childEdge_inj eqn).2⟩
    obtain ⟨k, hk⟩ := ih (rank ∘ child false) (inj.comp vertexInj)
    have subset : (rankCut (rank ∘ child false) k).map emb ⊆ rankCut rank k := by
      intro t ht
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp ht
      exact (mem_rankCut _).mpr ((mem_rankCut (rank := rank ∘ child false) e).mp he)
    exact ⟨k, hk.trans (by simpa only [Finset.card_map] using Finset.card_le_card subset)⟩

/-- For `n ≥ 2 ^ (2 * bound + 1)`, the complete binary tree of height `⌊log₂ n⌋` does not have
cutwidth at most `bound`. -/
theorem log_cutwidth_gt {bound n : ℕ} (large : 2 ^ (2 * bound + 1) ≤ n) :
    ¬ (graph (Nat.log 2 n)).CutwidthAtMost bound := by
  rintro ⟨ord, cap⟩
  obtain ⟨k, hk⟩ := rankCut_height (Nat.le_log_of_pow_le (by decide) large)
    (fun v => (ord v).val) (fun _ _ he => ord.injective (Fin.ext he))
  have boundAt : (rankCut (fun v => (ord v).val) k).card ≤ bound := cap k
  omega

/-- The height-`⌊log₂ n⌋` complete binary tree family has unbounded cutwidth beyond every prefix
`start`. -/
theorem log_cutwidth_unbounded (bound start : ℕ) :
    ∃ n, start ≤ n ∧ ¬ (graph (Nat.log 2 n)).CutwidthAtMost bound :=
  ⟨max start (2 ^ (2 * bound + 1)), le_max_left _ _, log_cutwidth_gt (le_max_right _ _)⟩

/-! ### Bottom-up message passing and `VP` upper bound -/

private def glueColor {h q : ℕ} (i j : Fin q) (l r : E h → Fin q) : E (h + 1) → Fin q
  | .inl false => i
  | .inl true => j
  | .inr (false, e) => l e
  | .inr (true, e) => r e

private def colorEquiv (h q : ℕ) :
    (Fin q × Fin q × (E h → Fin q) × (E h → Fin q)) ≃ (E (h + 1) → Fin q) where
  toFun x := glueColor x.1 x.2.1 x.2.2.1 x.2.2.2
  invFun a := (a (rootEdge false), a (rootEdge true),
    fun e => a (childEdge false e), fun e => a (childEdge true e))
  left_inv _ := rfl
  right_inv a := by
    funext e
    rcases e with b | ⟨b, e⟩ <;> cases b <;> rfl

private theorem sum_color_split {h q : ℕ} {A : Type*} [AddCommMonoid A]
    (z : (E (h + 1) → Fin q) → A) :
    open Classical in ∑ a, z a = ∑ i, ∑ j, ∑ l, ∑ r, z (glueColor i j l r) := by
  classical
  rw [← (colorEquiv h q).sum_comp z]
  simp only [Fintype.sum_prod_type]
  rfl

private theorem prod_vertex_split {h : ℕ} {A : Type*} [CommMonoid A] (f : V (h + 1) → A) :
    ∏ v, f v = f (root (h + 1)) * (∏ v, f (child false v)) * (∏ v, f (child true v)) := by
  let g : Option (Bool × V h) → A := f
  change (∏ v : Option (Bool × V h), g v) =
    g none * (∏ v, g (some (false, v))) * (∏ v, g (some (true, v)))
  rw [Fintype.prod_option, Fintype.prod_prod_type, Fintype.prod_bool]
  ac_rfl

private abbrev Port (h : ℕ) (v : V h) :=
  (graph h).Incident v ⊕ PLift (v = root h)

private def portAssignment {h q : ℕ} (z : E h → Fin q) (a : Fin q) (v : V h) : Port h v → Fin q :=
  Sum.elim (fun e => z e.val) (fun _ => a)

private theorem child_ne_root {h : ℕ} (s : Bool) (v : V h) : child s v ≠ root (h + 1) := by
  intro eqn
  cases eqn

private theorem rootEdge_hit {h : ℕ} {s t : Bool} {v : V h}
    (hit : left (h + 1) (rootEdge t) = child s v ∨ right (h + 1) (rootEdge t) = child s v) :
    t = s ∧ root h = v := by
  rcases hit with eqn | eqn
  · exact ((child_ne_root s v) eqn.symm).elim
  · exact child_inj eqn

private theorem childEdge_hit {h : ℕ} {s t : Bool} {e : E h} {v : V h}
    (hit : left (h + 1) (childEdge t e) = child s v ∨ right (h + 1) (childEdge t e) = child s v) :
    t = s ∧ (left h e = v ∨ right h e = v) := by
  rcases hit with eqn | eqn
  · exact ⟨(child_inj (h := h) eqn).1, Or.inl (child_inj (h := h) eqn).2⟩
  · exact ⟨(child_inj (h := h) eqn).1, Or.inr (child_inj (h := h) eqn).2⟩

private def childPort {h : ℕ} (s : Bool) (v : V h) : Port (h + 1) (child s v) → Port h v
  | .inr extra => False.elim ((child_ne_root s v) extra.down)
  | .inl ⟨.inl t, hit⟩ => .inr ⟨(rootEdge_hit (h := h) (s := s) (t := t) (v := v) hit).2.symm⟩
  | .inl ⟨.inr (t, e), hit⟩ =>
      .inl ⟨e, (childEdge_hit (h := h) (s := s) (t := t) (e := e) (v := v) hit).2⟩

private def rootColors {h q : ℕ} (a i j : Fin q) : Port (h + 1) (root (h + 1)) → Fin q
  | .inr _ => a
  | .inl ⟨.inl false, _⟩ => i
  | .inl ⟨.inl true, _⟩ => j
  | .inl ⟨.inr (s, e), hit⟩ =>
      False.elim (hit.elim (child_ne_root s (left h e)) (child_ne_root s (right h e)))

private theorem portAssignment_glue_root {h q : ℕ} (a i j : Fin q) (l r : E h → Fin q) :
    portAssignment (glueColor i j l r) a (root (h + 1)) = rootColors a i j := by
  funext x
  rcases x with ⟨edge, hit⟩ | extra
  · rcases edge with t | ⟨s, e⟩
    · cases t <;> rfl
    · rcases hit with eqn | eqn
      · exact ((child_ne_root s (left h e)) eqn).elim
      · exact ((child_ne_root s (right h e)) eqn).elim
  · rfl

private theorem portAssignment_glue_child {h q : ℕ} (s : Bool) (a i j : Fin q) (l r : E h → Fin q)
    (v : V h) :
    portAssignment (glueColor i j l r) a (child s v) =
      portAssignment (if s then r else l) (if s then j else i) v ∘ childPort s v := by
  funext x
  rcases x with ⟨edge, hit⟩ | extra
  · rcases edge with t | ⟨t, e⟩
    · have eqn : t = s := (rootEdge_hit (h := h) (s := s) (t := t) (v := v) hit).1
      subst t
      cases s <;> rfl
    · have eqn : t = s := (childEdge_hit (h := h) (s := s) (t := t) (e := e) (v := v) hit).1
      subst t
      cases s <;> rfl
  · exact ((child_ne_root s v) extra.down).elim

private theorem portAssignment_leaf {q : ℕ} (z : E 0 → Fin q) (a : Fin q) :
    portAssignment z a (root 0) = fun _ => a := by
  funext x
  rcases x with ⟨e, _⟩ | _
  · exact nomatch e
  · rfl

/-- Bottom-up message-passing tree computing `q` message polynomials at each node of a height-`h`
complete binary tree. -/
inductive MessageTree (σ : Type) (q : ℕ) : ℕ → Type where
  /-- Leaf table reading one variable per incoming parent color. -/
  | leaf (label : Fin q → σ) : MessageTree σ q 0
  /-- Internal fork combining child message vectors across all pairs of child-edge colors. -/
  | fork {h : ℕ} (label : Fin q → Fin q → Fin q → σ)
      (l r : MessageTree σ q h) : MessageTree σ q (h + 1)

namespace MessageTree

variable {σ τ : Type} {q : ℕ}

/-- Map the variable labels of a `MessageTree` along `f : σ → τ`. -/
@[expose] def map (f : σ → τ) : {h : ℕ} → MessageTree σ q h → MessageTree τ q h
  | _, .leaf label => .leaf fun a => f (label a)
  | _, .fork label l r => .fork (fun a i j => f (label a i j)) (l.map f) (r.map f)

/-- Evaluate a `MessageTree` at a variable assignment `x : σ → R` in any commutative semiring. -/
@[expose] def evalOn {R : Type*} [CommSemiring R] (x : σ → R) :
    {h : ℕ} → MessageTree σ q h → Fin q → R
  | _, .leaf label, a => x (label a)
  | _, .fork label l r, a =>
      ∑ i : Fin q, ∑ j : Fin q, x (label a i j) * l.evalOn x i * r.evalOn x j

/-- Formal polynomial vector computed by a `MessageTree` over `K`. -/
@[expose] noncomputable def eval (K : Type u) [CommSemiring K] {h : ℕ} (t : MessageTree σ q h)
    (a : Fin q) : MvPolynomial σ K :=
  t.evalOn X a

/-- Mapping labels commutes with `evalOn`. -/
@[simp, scoped grind =] theorem evalOn_map {R : Type*} [CommSemiring R] (f : σ → τ) (x : τ → R) :
    ∀ {h : ℕ} (t : MessageTree σ q h) (a : Fin q),
      (t.map f).evalOn x a = t.evalOn (x ∘ f) a
  | _, .leaf _, _ => rfl
  | _, .fork _ l r, _ => by
      simp only [map, evalOn]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [evalOn_map f x l i, evalOn_map f x r j]
      rfl

/-- Renaming variables commutes with `MessageTree.eval`. -/
@[simp, scoped grind =] theorem rename_eval (K : Type u) [CommSemiring K] (f : σ → τ) :
    ∀ {h : ℕ} (t : MessageTree σ q h) (a : Fin q),
      MvPolynomial.rename f (t.eval K a) = (t.map f).eval K a
  | _, .leaf _, _ => by simp [eval, map, evalOn]
  | _, .fork _ l r, _ => by
      simp only [eval, map, evalOn, map_sum, map_mul, rename_X]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hl : MvPolynomial.rename f (l.evalOn X i) = (l.map f).evalOn X i :=
        rename_eval K f l i
      have hr : MvPolynomial.rename f (r.evalOn X j) = (r.map f).evalOn X j :=
        rename_eval K f r j
      rw [hl, hr]

/-- Simultaneous arithmetic circuit synthesis for all `q` outputs of a `MessageTree (Fin n) q h`. -/
theorem synthesis (K : Type u) [CommSemiring K] {n : ℕ} :
    ∀ {h : ℕ} (t : MessageTree (Fin n) q h),
      Synthesis (arithInterpretationWith K C)
        (inputs n ∪ {fun _ => (0 : MvPolynomial (Fin n) K)})
        (Set.range fun a x => t.evalOn x a)
        ((2 ^ h - 1) * (q * (q * (3 * q + 1)))) := by
  intro h t
  induction t with
  | leaf label =>
    simp only [Nat.pow_zero, Nat.sub_self, Nat.zero_mul]
    exact Synthesis.of_subset fun _ ⟨a, ha⟩ => ha ▸ Set.mem_union_left _ ⟨label a, rfl⟩
  | @fork h label l r ihl ihr =>
    let S := (inputs n ∪ {fun _ => (0 : MvPolynomial (Fin n) K)}) ∪
      ((Set.range fun i x => l.evalOn x i) ∪ (Set.range fun j x => r.evalOn x j))
    have hzero : (fun _ => (0 : MvPolynomial (Fin n) K)) ∈ S :=
      Set.mem_union_left _ (Set.mem_union_right _ rfl)
    have hstep : Synthesis (arithInterpretationWith K C) S
        (Set.range fun a x =>
          ∑ i : Fin q, ∑ j : Fin q, x (label a i j) * l.evalOn x i * r.evalOn x j)
        (q * (q * (3 * q + 1))) := by
      simpa [Finset.sum_const, smul_eq_mul] using
        Synthesis.family (I := arithInterpretationWith K C) (s := S)
          (f := fun a x =>
            ∑ i : Fin q, ∑ j : Fin q, x (label a i j) * l.evalOn x i * r.evalOn x j)
          (cost := fun _ => q * (3 * q + 1)) fun a => by
          simpa [Finset.sum_const, smul_eq_mul] using
            Synthesis.arith_sum (K := K) (constant := C) (s := S) Finset.univ
              (fun i x => ∑ j : Fin q, x (label a i j) * l.evalOn x i * r.evalOn x j)
              (fun _ => 3 * q) hzero fun i _ => by
              simpa [Finset.sum_const, smul_eq_mul, mul_comm] using
                Synthesis.arith_sum (K := K) (constant := C) (s := S) Finset.univ
                  (fun j x => x (label a i j) * l.evalOn x i * r.evalOn x j)
                  (fun _ => 2) hzero fun j _ =>
                  ((Synthesis.arith_mul (K := K) (constant := C) (s := S)
                      (Set.mem_union_left _ (Set.mem_union_left _ ⟨label a i j, rfl⟩))
                      (Set.mem_union_right _ (Set.mem_union_left _ ⟨i, rfl⟩))).combine
                    (Synthesis.of_mem (Set.mem_union_right _ (Set.mem_union_right _ ⟨j, rfl⟩)))
                    (Synthesis.arith_mul (Set.mem_insert _ _)
                      (Set.mem_insert_of_mem _ rfl))).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    refine ((ihl.union ihr).trans hstep).mono Set.Subset.rfl Set.Subset.rfl ?_
    rw [← Nat.add_mul, ← Nat.add_one_mul]
    exact Nat.mul_le_mul_right _ (by have := @Nat.one_le_two_pow h; rw [pow_succ]; omega)

end MessageTree

private abbrev Tables (σ : Type) (q h : ℕ) :=
  (v : V h) → (Port h v → Fin q) → σ

private def childTables {σ : Type} {q h : ℕ} (T : Tables σ q (h + 1)) (c : Bool) :
    Tables σ q h :=
  fun v z => T (child c v) (z ∘ childPort c v)

private def ofTables {σ : Type} {q : ℕ} : (h : ℕ) → Tables σ q h → MessageTree σ q h
  | 0, T => .leaf fun a => T (root 0) (fun _ => a)
  | h + 1, T => .fork (fun a i j => T (root (h + 1)) (rootColors a i j))
      (ofTables h (childTables T false)) (ofTables h (childTables T true))

private noncomputable def tableWeight {σ : Type} {q h : ℕ} (K : Type u) [CommSemiring K]
    (T : Tables σ q h) (a : Fin q) (z : E h → Fin q) : MvPolynomial σ K :=
  ∏ v, X (T v (portAssignment z a v))

private theorem tableWeight_glue {σ : Type} {q h : ℕ} (K : Type u) [CommSemiring K]
    (T : Tables σ q (h + 1)) (a i j : Fin q) (l r : E h → Fin q) :
    tableWeight K T a (glueColor i j l r) =
      X (T (root (h + 1)) (rootColors a i j)) * tableWeight K (childTables T false) i l *
        tableWeight K (childTables T true) j r := by
  rw [tableWeight, prod_vertex_split]
  simp only [tableWeight, childTables, portAssignment_glue_root, portAssignment_glue_child,
    Bool.false_eq_true, ↓reduceIte]

private theorem eval_ofTables {σ : Type} {q : ℕ} (K : Type u) [CommSemiring K] :
    ∀ (h : ℕ) (T : Tables σ q h) (a : Fin q),
      (ofTables h T).eval K a = open Classical in ∑ z : E h → Fin q, tableWeight K T a z := by
  intro h
  induction h with
  | zero =>
    intro T a
    classical
    let _ : Unique (E 0 → Fin q) := inferInstanceAs (Unique (Empty → Fin q))
    let _ : Unique (V 0) := inferInstanceAs (Unique Unit)
    rw [Fintype.sum_unique, tableWeight, Fintype.prod_unique]
    change X (R := K) (T (root 0) (fun _ => a)) = X (T (root 0) (portAssignment _ a (root 0)))
    rw [portAssignment_leaf]
  | succ h ih =>
    intro T a
    classical
    rw [sum_color_split]
    simp only [ofTables, MessageTree.eval, MessageTree.evalOn, tableWeight_glue]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show (ofTables h (childTables T false)).evalOn X i =
          (ofTables h (childTables T false)).eval K i from rfl,
      show (ofTables h (childTables T true)).evalOn X j =
          (ofTables h (childTables T true)).eval K j from rfl,
      ih, ih,
      Finset.mul_sum (a := X (R := K) (T (root (h + 1)) (rootColors a i j))),
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]

/-- For every `q > 0`, the vertex-table contraction of `BinaryTree.graph h` is an output of a
height-`h` `MessageTree`. -/
theorem realizes_contraction (K : Type u) [CommSemiring K] (h q : ℕ) (hq : 0 < q) :
    ∃ t : MessageTree ((graph h).TableVar q) q h, ∃ i : Fin q,
      t.eval K i = (graph h).contraction K q := by
  classical
  let T : Tables ((graph h).TableVar q) q h := fun v z => ⟨v, fun e => z (.inl e)⟩
  let i : Fin q := ⟨0, hq⟩
  refine ⟨ofTables h T, i, (eval_ofTables K h T i).trans ?_⟩
  unfold IncidenceGraph.contraction IncidenceGraph.assignmentMonomial IncidenceGraph.tableIndex
    tableWeight portAssignment
  refine Finset.sum_congr (congrArg (@Finset.univ (E h → Fin q)) (Subsingleton.elim _ _))
    fun z _ => rfl

/-- For every `h` and `q > 0`, `(graph h).contractionPoly K q` is computed by an arithmetic circuit
of size at most `2 ^ h * (q * (q * (3 * q + 1))) + 1`. -/
theorem exists_circuit_contraction (K : Type u) [CommSemiring K] (h q : ℕ) (hq : 0 < q) :
    ∃ c : Circuit (arithSignature K) (Fintype.card ((graph h).TableVar q)) 1,
      c.polynomial 0 = (graph h).contractionPoly K q ∧
      c.size ≤ 2 ^ h * (q * (q * (3 * q + 1))) + 1 := by
  obtain ⟨t, i, ht⟩ := realizes_contraction K h q hq
  let N := Fintype.card ((graph h).TableVar q)
  let e := (graph h).tableVarEquiv q
  let t' : MessageTree (Fin N) q h := t.map e
  have hzero : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin N) K)) (inputs N)
      {fun _ => (0 : MvPolynomial (Fin N) K)} 1 := by
    simpa only [map_zero] using
      Synthesis.arith_const (K := K) (n := N) (constant := (C : K → MvPolynomial (Fin N) K))
        (s := inputs N) (0 : K)
  have hsyn : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin N) K)) (inputs N)
      {fun x : Fin N → MvPolynomial (Fin N) K => t'.evalOn x i}
      (2 ^ h * (q * (q * (3 * q + 1))) + 1) := by
    refine (hzero.trans (MessageTree.synthesis K t')).mono Set.Subset.rfl
      (Set.singleton_subset_iff.mpr ⟨i, rfl⟩) ?_
    have hle : 2 ^ h - 1 ≤ 2 ^ h := Nat.sub_le _ _
    have hmul := Nat.mul_le_mul_right (q * (q * (3 * q + 1))) hle
    omega
  obtain ⟨c, hc, hsize⟩ := hsyn.exists_circuit_polynomial
  refine ⟨c, hc.trans ?_, hsize⟩
  change t'.eval K i = MvPolynomial.rename e ((graph h).contraction K q)
  rw [← MessageTree.rename_eval, ht]

end BinaryTree

/-- The complete binary tree witness family `n ↦ BinaryTree.graph (Nat.log 2 n)`. -/
@[expose] def completeBinaryTrees : GraphFamily :=
  fun n => BinaryTree.graph (Nat.log 2 n)

/-- `completeBinaryTrees` has polynomial order. -/
theorem completeBinaryTrees_polynomialOrder : completeBinaryTrees.PolynomialOrder :=
  BinaryTree.log_order_polynomial

/-- `completeBinaryTrees` has maximum degree at most `3`. -/
theorem completeBinaryTrees_boundedDegree : completeBinaryTrees.BoundedDegree :=
  ⟨3, fun n => BinaryTree.degree_le_three (Nat.log 2 n)⟩

/-- `completeBinaryTrees` has treewidth at most `1`. -/
theorem completeBinaryTrees_boundedTreewidth : completeBinaryTrees.BoundedTreewidth :=
  ⟨1, fun n => BinaryTree.treewidth_one (Nat.log 2 n)⟩

/-- `completeBinaryTrees` does not have uniformly bounded cutwidth. -/
theorem completeBinaryTrees_not_boundedCutwidth : ¬ completeBinaryTrees.BoundedCutwidth := by
  rintro ⟨b, hb⟩
  obtain ⟨n, _, hn⟩ := BinaryTree.log_cutwidth_unbounded b 0
  exact hn (hb n)

/-- **Unconditional `VP` upper bound for complete binary trees**: over every commutative semiring
`K`, the complete binary tree contraction family belongs to `VP K`. -/
theorem completeBinaryTreesContractionFamily_mem_VP (K : Type u) [CommSemiring K] :
    contractionFamily K completeBinaryTrees ∈ VP K := by
  have hpf := contractionFamily_isPFamily K completeBinaryTrees
    completeBinaryTrees_polynomialOrder completeBinaryTrees_boundedDegree
  have hex (n : ℕ) :
      ∃ c : Circuit (arithSignature K) (Fintype.card ((completeBinaryTrees n).TableVar n)) 1,
        c.polynomial 0 = (completeBinaryTrees n).contractionPoly K n ∧
        c.size ≤ n * (n * (n * (3 * n + 1))) + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · let N0 := Fintype.card ((BinaryTree.graph 0).TableVar 0)
      let idx : (BinaryTree.graph 0).TableVar 0 :=
        ⟨BinaryTree.root 0, fun e => nomatch e.val⟩
      let v : Fin N0 := (BinaryTree.graph 0).tableVarEquiv 0 idx
      have hsyn : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin N0) K))
          (inputs N0) {fun x : Fin N0 → MvPolynomial (Fin N0) K => x v} 0 :=
        Synthesis.of_mem ⟨v, rfl⟩
      obtain ⟨c, hc, hsize⟩ := hsyn.exists_circuit_polynomial
      refine ⟨c, hc.trans ?_, by omega⟩
      have hcontr : (BinaryTree.graph 0).contraction K 0 = X idx := by
        classical
        let _ : Unique (BinaryTree.E 0 → Fin 0) := inferInstanceAs (Unique (Empty → Fin 0))
        let _ : Unique (BinaryTree.V 0) := inferInstanceAs (Unique Unit)
        change (∑ a : BinaryTree.E 0 → Fin 0,
          ∏ u : BinaryTree.V 0, X ((BinaryTree.graph 0).tableIndex a u)) = X idx
        rw [Fintype.sum_unique, Fintype.prod_unique]
        apply congrArg X
        apply congrArg (Sigma.mk (BinaryTree.root 0))
        funext e
        exact nomatch e.val
      change X ((BinaryTree.graph 0).tableVarEquiv 0 idx) =
        MvPolynomial.rename ((BinaryTree.graph 0).tableVarEquiv 0)
          ((BinaryTree.graph 0).contraction K 0)
      rw [hcontr, rename_X]
    · obtain ⟨c, hc, hsize⟩ :=
        BinaryTree.exists_circuit_contraction K (Nat.log 2 n) n hn
      refine ⟨c, hc, hsize.trans ?_⟩
      have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (Nat.ne_of_gt hn)
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hlog) 1
  choose c hcpoly hcsize using hex
  refine ⟨hpf, c, ?_, hcpoly⟩
  exact (show PolynomiallyBounded (fun n => n * (n * (n * (3 * n + 1))) + 1) by
    fun_prop).mono_of_le hcsize

end Cslib.Circuits.Arithmetic.Hierarchy
