/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Tree.Position
import CslibFrontier.Computability.Automata.Tree.Homomorphism

/-!
# Relabeling, Projection Closure, and Positional Tree Languages

This module extends `Cslib.Automata.Tree` with the automata-side closure and atomic-language
constructions used in the MSO-to-automata translation for finite ranked trees
[ThatcherWright1968, Thomas1997, ComonEtAl2008]:

* **Rank-preserving symbol maps and tree relabeling** (`RankedMap`, `RankedMap.id`,
  `RankedMap.comp`, `RTree.map`, `RTree.map_id`, `RTree.map_map`, `RTree.mapWithPos`): relabeling
  a ranked tree along a rank-preserving symbol map (or a position-dependent decoration) preserves
  the tree domain `RTree.Pos` identically (`posEquivMap`, `posEquivMapWithPos`).
* **Projection closure of regular tree languages** (`IsRegular.image_map`): deduced directly from
  linear tree homomorphism closure (`IsRegular.image_treeHom_of_isLinear` and
  `TreeHom.isLinear_ofRelabeling` in `CslibFrontier.Computability.Automata.Tree.Homomorphism`),
  giving closure of `IsRegular` under rank-preserving relabelings (projection of existential
  quantifiers in `Cslib.Logic.TreeMSO`).
* **Finite intersection and atomic positional regular tree languages** (`IsRegular.setOf_forall`,
  `IsRegular.setOf_forall_label`, `IsRegular.setOf_existsUnique_label`,
  `IsRegular.setOf_exists_child`): explicit small bottom-up deterministic tree automata recognizing
  universal node predicates (2 states), unique-occurrence predicates (3 states), and child-relation
  witness predicates (4 states).

## Main definitions

* `Cslib.Automata.Tree.RankedMap`, `Cslib.Automata.Tree.RankedMap.id`,
  `Cslib.Automata.Tree.RankedMap.comp`: rank-preserving maps between ranked alphabets and their
  identity and composition.
* `Cslib.Automata.Tree.RTree.map`, `Cslib.Automata.Tree.RTree.mapWithPos`: rank-preserving tree
  relabeling and position-dependent relabeling.
* `Cslib.Automata.Tree.RTree.posEquivMap`, `Cslib.Automata.Tree.RTree.posEquivMapWithPos`:
  address-preserving bijections between positions before and after relabeling.

## Main results

* `Cslib.Automata.Tree.RTree.map_id`, `Cslib.Automata.Tree.RTree.map_map`: functoriality of tree
  relabeling.
* `Cslib.Automata.Tree.IsRegular.image_map`: projection closure of regular tree languages.
* `Cslib.Automata.Tree.IsRegular.setOf_forall`: finite intersection closure of regular tree
  languages.
* `Cslib.Automata.Tree.IsRegular.setOf_forall_label`,
  `Cslib.Automata.Tree.IsRegular.setOf_existsUnique_label`,
  `Cslib.Automata.Tree.IsRegular.setOf_exists_child`: regularity of atomic positional tree
  languages.

## References

* [H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison, M. Tommasi,
  *Tree Automata Techniques and Applications*][ComonEtAl2008]
* [J. W. Thatcher, J. B. Wright, *Generalized finite automata theory with an application to a
  decision problem of second-order logic*][ThatcherWright1968]
* [W. Thomas, *Languages, automata, and logic*][Thomas1997]
-/

public section

universe u v w

namespace Cslib.Automata.Tree

/-! ### Rank-Preserving Symbol Maps and Tree Relabeling -/

/-- A rank-preserving map of symbols between ranked alphabets `A` and `B`
(a linear non-deleting alphabetic tree homomorphism) [ComonEtAl2008]. -/
@[ext] structure RankedMap (A : RankedAlphabet.{u}) (B : RankedAlphabet.{v}) : Type (max u v) where
  /-- The underlying map on symbols. -/
  toFun : A.Symbol → B.Symbol
  /-- Preservation of symbol arities. -/
  rank_toFun : ∀ f : A.Symbol, B.rank (toFun f) = A.rank f

namespace RankedMap

/-- The identity rank-preserving symbol map. -/
@[expose] def id (A : RankedAlphabet.{u}) : RankedMap A A where
  toFun := _root_.id
  rank_toFun _ := rfl

/-- Composition of rank-preserving symbol maps. -/
@[expose] def comp {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}} {C : RankedAlphabet.{w}}
    (ψ : RankedMap B C) (φ : RankedMap A B) : RankedMap A C where
  toFun f := ψ.toFun (φ.toFun f)
  rank_toFun f := (ψ.rank_toFun (φ.toFun f)).trans (φ.rank_toFun f)

end RankedMap

namespace RTree

variable {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}

/-- Relabel every node of a ranked tree along a rank-preserving symbol map `φ`. -/
@[expose] def map (φ : RankedMap A B) : RTree A → RTree B
  | .node f children =>
      .node (φ.toFun f) fun i => (children (i.cast (φ.rank_toFun f))).map φ

@[simp] theorem map_node (φ : RankedMap A B) (f : A.Symbol) (children : Fin (A.rank f) → RTree A) :
    (node f children).map φ =
      node (φ.toFun f) fun i => (children (i.cast (φ.rank_toFun f))).map φ := rfl

/-- Relabeling along the identity map leaves a tree unchanged. -/
@[simp] theorem map_id (t : RTree A) : t.map (RankedMap.id A) = t := by
  induction t with | node f _ ih => exact congrArg (node f) (funext ih)

/-- Relabeling along `φ` then `ψ` equals relabeling along `ψ.comp φ`. -/
theorem map_map {C : RankedAlphabet.{w}} (ψ : RankedMap B C) (φ : RankedMap A B) (t : RTree A) :
    (t.map φ).map ψ = t.map (ψ.comp φ) := by
  induction t with | node f children ih => simp [RankedMap.comp, ih]

@[simp] theorem rootSym_map (φ : RankedMap A B) (t : RTree A) :
    (t.map φ).rootSym = φ.toFun t.rootSym := by
  cases t
  rfl

/-- Subtree lookup commutes with rank-preserving tree relabeling. -/
theorem subtree?_map (φ : RankedMap A B) (t : RTree A) (p : List ℕ) :
    (t.map φ).subtree? p = (t.subtree? p).map (RTree.map φ) := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    cases t with
    | node f children =>
      by_cases h : i < A.rank f <;> simp [φ.rank_toFun, h, ih]

/-- Address-preserving bijection between positions of `t` and positions of `t.map φ`. -/
@[expose] def posEquivMap (φ : RankedMap A B) (t : RTree A) : t.Pos ≃ (t.map φ).Pos where
  toFun x := ⟨x.val, by
    rw [subtree?_map, Option.isSome_map]
    exact x.property⟩
  invFun y := ⟨y.val, by
    have hy := y.property
    rw [subtree?_map, Option.isSome_map] at hy
    exact hy⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem val_posEquivMap (φ : RankedMap A B) (t : RTree A) (x : t.Pos) :
    (t.posEquivMap φ x).val = x.val := rfl

@[simp] theorem val_posEquivMap_symm (φ : RankedMap A B) (t : RTree A) (y : (t.map φ).Pos) :
    ((t.posEquivMap φ).symm y).val = y.val := rfl

/-- Relabeling maps node labels via `φ.toFun`. -/
@[simp] theorem label_posEquivMap (φ : RankedMap A B) (t : RTree A) (x : t.Pos) :
    (t.map φ).label (t.posEquivMap φ x) = φ.toFun (t.label x) := by
  simp only [label, subtreeAt, val_posEquivMap, subtree?_map, Option.get_map, rootSym_map]

/-- Relabel each node of `t` using a rank-preserving function of its position. -/
@[expose] def mapWithPos : (t : RTree A) → (g : t.Pos → B.Symbol) →
    (∀ x : t.Pos, B.rank (g x) = A.rank (t.label x)) → RTree B
  | .node f children, g, hg =>
      .node (g (rootPos _)) fun i =>
        let j : Fin (A.rank f) := i.cast (hg (rootPos _))
        (children j).mapWithPos
          (fun x => g (childShift j x))
          (fun x => by simpa only [label_childShift] using hg (childShift j x))

/-- Position-dependent relabeling preserves the set of valid addresses. -/
theorem subtree?_mapWithPos_isSome (t : RTree A) (g : t.Pos → B.Symbol)
    (hg : ∀ x : t.Pos, B.rank (g x) = A.rank (t.label x)) (p : List ℕ) :
    ((t.mapWithPos g hg).subtree? p).isSome = (t.subtree? p).isSome := by
  induction t generalizing p with
  | node f children ih =>
    rcases p with _ | ⟨i, p⟩
    · rfl
    · by_cases h : i < A.rank f <;> simp [mapWithPos, hg (rootPos _), h, ih, Fin.cast]

/-- Address-preserving bijection between positions of `t` and positions of `t.mapWithPos g hg`. -/
@[expose] def posEquivMapWithPos (t : RTree A) (g : t.Pos → B.Symbol)
    (hg : ∀ x : t.Pos, B.rank (g x) = A.rank (t.label x)) :
    t.Pos ≃ (t.mapWithPos g hg).Pos where
  toFun x := ⟨x.val, (t.subtree?_mapWithPos_isSome g hg x.val).trans x.property⟩
  invFun y := ⟨y.val, (t.subtree?_mapWithPos_isSome g hg y.val).symm.trans y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem val_posEquivMapWithPos (t : RTree A) (g : t.Pos → B.Symbol)
    (hg : ∀ x : t.Pos, B.rank (g x) = A.rank (t.label x)) (x : t.Pos) :
    (t.posEquivMapWithPos g hg x).val = x.val := rfl

@[simp] theorem val_posEquivMapWithPos_symm (t : RTree A) (g : t.Pos → B.Symbol)
    (hg : ∀ x : t.Pos, B.rank (g x) = A.rank (t.label x)) (y : (t.mapWithPos g hg).Pos) :
    ((t.posEquivMapWithPos g hg).symm y).val = y.val := rfl

/-- The label of `t.mapWithPos g hg` at position `x` is `g x`. -/
@[simp] theorem label_posEquivMapWithPos (t : RTree A) (g : t.Pos → B.Symbol)
    (hg : ∀ x : t.Pos, B.rank (g x) = A.rank (t.label x)) (x : t.Pos) :
    (t.mapWithPos g hg).label (t.posEquivMapWithPos g hg x) = g x := by
  induction t with
  | node f children ih =>
    rcases pos_cases_node x with rfl | ⟨j, y, rfl⟩
    · rfl
    · simp only [label, subtreeAt, val_posEquivMapWithPos, val_childShift]
      simpa only [label, subtreeAt, val_posEquivMapWithPos, mapWithPos, subtree?_cons,
        hg (rootPos _), val_rootPos, subtree?_nil, Option.get_some, rootSym_node, j.isLt,
        ↓reduceDIte, Fin.cast, Fin.eta] using
        ih j _ (fun z => by simpa using hg (childShift j z)) y

/-- Projecting a position-dependent relabeling back along `φ` recovers `t` when `φ ∘ g = label`. -/
theorem map_mapWithPos (φ : RankedMap B A) (t : RTree A) (g : t.Pos → B.Symbol)
    (hg : ∀ x : t.Pos, B.rank (g x) = A.rank (t.label x))
    (hφ : ∀ x : t.Pos, φ.toFun (g x) = t.label x) :
    (t.mapWithPos g hg).map φ = t := by
  induction t with
  | node f children ih =>
    refine (show ∀ f' c' (hf : f' = f), (∀ i, c' (i.cast (by rw [hf])) = children i) →
        node f' c' = node f children from fun | _, _, rfl, hc => congrArg _ (funext hc))
      _ _ (hφ (rootPos _)) fun i => ih i (fun z => g (childShift i z))
        (fun z => by simpa using hg (childShift i z)) (fun z => by simpa using hφ (childShift i z))

end RTree

/-! ### Projection, Finite Intersection, and Positional Regular Tree Languages -/

namespace IsRegular

variable {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}

/-- **Projection closure** [ThatcherWright1968, Thomas1997, ComonEtAl2008]: regular tree languages
are closed under images along rank-preserving symbol maps, deduced from linear tree homomorphism
closure (`IsRegular.image_treeHom_of_isLinear`). -/
theorem image_map (φ : RankedMap A B) {L : Set (RTree A)} (hL : IsRegular L) :
    IsRegular ((RTree.map φ) '' L) := by
  have hmap : RTree.map φ = (TreeHom.ofRelabeling φ.toFun φ.rank_toFun).apply := funext fun t => by
    induction t with | node f children ih => simp [TreeHom.ofRelabeling, ih]
  exact hmap ▸ IsRegular.image_treeHom_of_isLinear _
    (TreeHom.isLinear_ofRelabeling φ.toFun φ.rank_toFun) hL

/-- A finite conjunction of regular tree properties is regular. -/
theorem setOf_forall {ι : Type*} [Finite ι] {P : ι → RTree A → Prop}
    (h : ∀ i, IsRegular {t | P i t}) : IsRegular {t | ∀ i, P i t} := by
  classical
  have := Fintype.ofFinite ι
  simpa using Finset.induction_on (motive := fun s : Finset ι => IsRegular {t | ∀ i ∈ s, P i t})
    Finset.univ (by simpa using IsRegular.univ) fun a _ _ ih => by
      simpa [Set.ofPred_and] using (h a).inter ih

/-- The trees all of whose positions carry a symbol satisfying `p` form a regular tree language
(recognized by a 2-state deterministic bottom-up tree automaton). -/
theorem setOf_forall_label (p : A.Symbol → Prop) :
    IsRegular {t : RTree A | ∀ x : t.Pos, p (t.label x)} := by
  classical
  refine ⟨⟨Bool, fun f qs => decide (p f) && decide (∀ i, qs i = true), {true}⟩, ?_⟩
  ext t
  induction t with
  | node f children ih =>
    simp only [TreeAutomaton.mem_language_iff, TreeAutomaton.eval_node, Finset.mem_singleton,
      Bool.and_eq_true, decide_eq_true_eq, Set.mem_ofPred_eq] at ih ⊢
    exact ⟨fun ⟨hf, hch⟩ x => (RTree.pos_cases_node x).elim (fun hx => hx ▸ hf)
        fun ⟨i, y, hx⟩ => by simpa [hx] using (ih i).mp (hch i) y,
      fun h => ⟨h (RTree.rootPos _), fun i => (ih i).mpr fun y => by
        simpa using h (RTree.childShift i y)⟩⟩

/-- The trees with a unique position carrying a symbol satisfying `p` form a regular tree language
(recognized by a 3-state deterministic bottom-up tree automaton counting occurrences capped at
2). -/
theorem setOf_existsUnique_label (p : A.Symbol → Prop) :
    IsRegular {t : RTree A | ∃! x : t.Pos, p (t.label x)} := by
  classical
  let q : A.Symbol → Bool := fun f => decide (p f)
  let M : TreeAutomaton A :=
    ⟨Fin 3, fun f qs => ⟨min 2 ((if q f then 1 else 0) + ∑ i, (qs i).val), by omega⟩, {1}⟩
  have heval (t : RTree A) : (M.eval t).val = min 2 (t.countSym q) := by
    induction t with
    | node f children ih =>
      simp only [TreeAutomaton.eval_node, RTree.countSym_node, M, ih]
      have := Finset.induction_on (s := (Finset.univ : Finset (Fin (A.rank f))))
        (motive := fun s => min 2 (∑ i ∈ s, min 2 ((children i).countSym q)) =
          min 2 (∑ i ∈ s, (children i).countSym q))
        (by simp) fun _ _ hx hs => by grind [Finset.sum_insert]
      omega
  refine ⟨M, Set.ext fun t => ?_⟩
  rw [TreeAutomaton.mem_language_iff, show M.accept = {1} from rfl, Finset.mem_singleton,
    Fin.ext_iff, heval]
  simp [show min 2 (t.countSym q) = 1 ↔ t.countSym q = 1 by omega, RTree.countSym_eq_one_iff, q]

/-- The trees containing positions `x` and `y` such that `y` is the `k`-th child of `x`, `p` holds
at `x`, and `q` holds at `y` form a regular tree language (recognized by a 4-state deterministic
bottom-up tree automaton). -/
theorem setOf_exists_child (k : ℕ) (p q : A.Symbol → Prop) :
    IsRegular {t : RTree A |
      ∃ x y : t.Pos, y.val = x.val ++ [k] ∧ p (t.label x) ∧ q (t.label y)} := by
  classical
  let M : TreeAutomaton A :=
    ⟨Bool × Bool, fun f qs =>
      (decide (q f), decide (∃ i, (qs i).snd = true) ||
        (decide (p f) && decide (∃ h : k < A.rank f, (qs ⟨k, h⟩).fst = true))),
      Finset.univ.filter (·.snd = true)⟩
  have hfst : ∀ t : RTree A, (M.eval t).fst = decide (q t.rootSym) := fun | .node _ _ => rfl
  refine ⟨M, Set.ext fun t => ?_⟩
  induction t with
  | node f children ih =>
    simp only [TreeAutomaton.mem_language_iff, TreeAutomaton.eval_node, M, Finset.mem_filter,
      Finset.mem_univ, true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Set.mem_ofPred_eq, hfst] at ih ⊢
    simp only [ih]
    refine ⟨?_, ?_⟩
    · rintro (⟨i, x, y, hxy, hx, hy⟩ | ⟨hf, hk, hq⟩)
      · exact ⟨RTree.childShift i x, RTree.childShift i y, by simp [hxy], by simpa, by simpa⟩
      · exact ⟨RTree.rootPos _, RTree.childShift ⟨k, hk⟩ (RTree.rootPos _), rfl, hf, by simpa⟩
    · rintro ⟨x, y, hxy, hx, hy⟩
      rcases RTree.pos_cases_node y with rfl | ⟨j, y', rfl⟩
      · simp at hxy
      · rcases RTree.pos_cases_node x with rfl | ⟨i, x', rfl⟩
        · obtain ⟨rfl, hy'⟩ : j.val = k ∧ y'.val = [] := by simpa using hxy
          exact .inr ⟨hx, j.isLt, by
            simpa [show y' = RTree.rootPos _ from Subtype.ext hy'] using hy⟩
        · obtain ⟨rfl, hxy'⟩ : j = i ∧ y'.val = x'.val ++ [k] := by simpa [Fin.ext_iff] using hxy
          exact .inl ⟨j, x', y', hxy', by simpa using hx, by simpa using hy⟩

end IsRegular

end Cslib.Automata.Tree
