/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Tree.Position
public import CslibFrontier.Computability.Automata.Tree.Yield
import CslibFrontier.Computability.Automata.Tree.Homomorphism
import CslibFrontier.Computability.Languages.ContextFreeLanguage
import CslibFrontier.Foundations.Computability.ContextFreeGrammar

/-!
# Tree-Adjoining Grammars

This module formalizes Tree-Adjoining Grammars (TAGs) following Joshi and Schabes
[JoshiSchabes1997], directly on top of the ranked trees,
single-hole contexts, and `ΣX`-tree yields (`RankedAlphabet.withLeaves`, `RTree.yield`,
`yieldLanguage`, `Context.leftYield`, `Context.rightYield`) of `Cslib.Automata.Tree` without
introducing a parallel tree or yield API:

* **Constraint-annotated ranked trees (`Cslib.Automata.Tree.ConstrainedSymbol`,
  `RankedAlphabet.withConstraint`, `RTree.forgetConstraint`, `RTree.setRootConstraint`)**:
  local adjoining constraints (selective `SA`, null `NA`, obligatory `OA`;
  `Cslib.AdjoinConstraint`) are attached as symbol annotations preserving ranks definitionally.
  Auxiliary trees (`Cslib.AuxiliaryTree`) are non-trivial single-hole `Context`s whose hole is
  the distinguished foot node, together with the foot node's adjoining constraint.
* **TAG substitution and adjoining (`Cslib.TreeAdjoiningGrammar.Step`, `Derives`,
  `treeLanguage`, `stringLanguage`, `Cslib.Language.IsTreeAdjoining`)**: every TAG's plain tree
  alphabet is directly a `ΣX`-alphabet `G.opAlphabet.withLeaves G.TermId` interpreted in an
  arbitrary ambient terminal type `T : Type u` via `G.termLabel : G.TermId → T`. Substitution
  replaces a substitution leaf `X↓` with an `X`-rooted initial tree (`c.subst (G.initTree i)`);
  adjoining splices an `X`-rooted/footed auxiliary context `β` at an allowed internal `X`-node
  (`c.subst (β.ctx.subst (t.setRootConstraint β.footConstraint))`). The tree language
  `G.treeLanguage : Set (RTree G.alphabet)` is explicitly separated from its frontier string yield
  `G.stringLanguage : Language T`.
* **Regular tree-language criterion and CFG embedding (`TreeAdjoiningGrammar.ofCFG`,
  `TreeAdjoiningGrammar.isContextFree_stringLanguage_of_isRegular`)**: any TAG with a regular
  tree language generates a context-free string language (via
  `IsRegular.isContextFree_yieldLanguage` and `Cslib.Language.IsContextFree.image`). Conversely,
  `TreeAdjoiningGrammar.ofCFG` embeds every Mathlib `ContextFreeGrammar T` into a substitution-only
  TAG (`isEmpty_auxId_ofCFG`) whose derived tree language is the linear tree-homomorphism image of
  `Cslib.Automata.Tree.derivationTrees` (with `ε`-rules mapped to depth-1 `A(ε)` trees), proving
  `isRegular_treeLanguage_ofCFG`, `stringLanguage_ofCFG`, and
  `Cslib.ForMathlib.Language.IsContextFree.isTreeAdjoining` (`CFL ⊆ TAL`).

Strict generative-capacity separations (`CFL ⊊ TAL`, `TAGTree ⊈ RegTree`, and weak vs. strong
equivalence) live in `CslibFrontier.Computability.Languages.TreeAdjoiningSeparation`.

## Main definitions

* `Cslib.AdjoinConstraint`: local adjoining constraints (`na`, `sa`, `oa`, `unconstrained`).
* `Cslib.OpKind`, `Cslib.AuxiliaryTree`, `Cslib.TreeAdjoiningGrammar`: TAGs over
  `Cslib.Automata.Tree` ranked `ΣX`-trees and single-hole contexts.
* `Cslib.TreeAdjoiningGrammar.Step`, `Cslib.TreeAdjoiningGrammar.Derives`,
  `Cslib.TreeAdjoiningGrammar.IsComplete`: substitution/adjoining semantics and completeness.
* `Cslib.TreeAdjoiningGrammar.treeLanguage`, `Cslib.TreeAdjoiningGrammar.stringLanguage`,
  `Cslib.Language.IsTreeAdjoining`: tree language, yield string language, and the class `TAL`.
* `Cslib.TreeAdjoiningGrammar.ofCFG`: substitution-only TAG embedding of Mathlib CFGs.

## Main results

* `Cslib.TreeAdjoiningGrammar.yield_step_subst`, `Cslib.TreeAdjoiningGrammar.yield_step_adjoin`:
  frontier yield laws for substitution and adjoining.
* `Cslib.TreeAdjoiningGrammar.leaf_is_terminal_or_epsilon`: every rank-`0` leaf of a derived tree
  in `G.treeLanguage` is a terminal leaf or an `ε` leaf (`OpKind.epsilon`).
* `Cslib.TreeAdjoiningGrammar.isContextFree_stringLanguage_of_isRegular`: every TAG with a
  regular tree language has a context-free string language.
* `Cslib.TreeAdjoiningGrammar.isEmpty_auxId_ofCFG`,
  `Cslib.TreeAdjoiningGrammar.isRegular_treeLanguage_ofCFG`,
  `Cslib.TreeAdjoiningGrammar.stringLanguage_ofCFG`,
  `Cslib.ForMathlib.Language.IsContextFree.isTreeAdjoining`:
  every CFG embeds into a substitution-only TAG with regular parse-tree language (`CFL ⊆ TAL`).

## References

* [A. K. Joshi and Y. Schabes, *Tree-Adjoining Grammars*][JoshiSchabes1997]
-/

public section

universe u

namespace Cslib.Automata.Tree

/-! ### Constraint-annotated ranked alphabets -/

/-- A ranked-alphabet symbol paired with a local adjoining constraint. -/
structure ConstrainedSymbol (Symbol C : Type u) : Type u where
  /-- The underlying ranked-alphabet symbol. -/
  sym : Symbol
  /-- The local constraint attached to the node. -/
  constraint : C
deriving DecidableEq

instance {Symbol C : Type u} [Fintype Symbol] [Fintype C] :
    Fintype (ConstrainedSymbol Symbol C) :=
  Fintype.ofEquiv (Symbol × C)
    { toFun := fun p => ⟨p.fst, p.snd⟩
      invFun := fun s => (s.sym, s.constraint)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Lift a ranked alphabet `A` by pairing every symbol with a constraint of type `C`, preserving
symbol ranks identically. -/
abbrev RankedAlphabet.withConstraint (A : RankedAlphabet.{u}) (C : Type u)
    [Fintype C] [DecidableEq C] : RankedAlphabet.{u} where
  Symbol := ConstrainedSymbol A.Symbol C
  rank s := A.rank s.sym

/-- Erase all node constraints from a constraint-annotated ranked tree, yielding a plain
`RTree A`. -/
@[expose] def RTree.forgetConstraint {A : RankedAlphabet.{u}} {C : Type u}
    [Fintype C] [DecidableEq C] :
    RTree (A.withConstraint C) → RTree A
  | .node s children => .node s.sym fun i => (children i).forgetConstraint

/-- Erase all node constraints from a constraint-annotated single-hole context, yielding a plain
`Context A`. -/
@[expose] def Context.forgetConstraint {A : RankedAlphabet.{u}} {C : Type u}
    [Fintype C] [DecidableEq C] :
    Context (A.withConstraint C) → Context A
  | .hole => .hole
  | .node s idx hc oc =>
    .node s.sym idx hc.forgetConstraint fun i h => (oc i h).forgetConstraint

/-- Replace the constraint at the root of an annotated ranked tree while preserving its underlying
symbol and children. -/
@[expose] def RTree.setRootConstraint {A : RankedAlphabet.{u}} {C : Type u}
    [Fintype C] [DecidableEq C] (c : C) :
    RTree (A.withConstraint C) → RTree (A.withConstraint C)
  | .node s children => .node ⟨s.sym, c⟩ children

/-- Uniformly annotate every node of a plain `RTree A` with the same constraint `c`. -/
private def RTree.tagConstraint {A : RankedAlphabet.{u}} {C : Type u}
    [Fintype C] [DecidableEq C] (c : C) :
    RTree A → RTree (A.withConstraint C)
  | .node f children => .node ⟨f, c⟩ fun i => (children i).tagConstraint c

section ConstraintLaws

variable {A : RankedAlphabet.{u}} {C : Type u} [Fintype C] [DecidableEq C]

@[simp] theorem RTree.forgetConstraint_node (s : ConstrainedSymbol A.Symbol C)
    (children : Fin (A.rank s.sym) → RTree (A.withConstraint C)) :
    (RTree.node (A := A.withConstraint C) s children).forgetConstraint =
      .node s.sym fun i => (children i).forgetConstraint := rfl

@[simp] theorem Context.forgetConstraint_hole :
    (Context.hole : Context (A.withConstraint C)).forgetConstraint = .hole := rfl

@[simp] theorem Context.forgetConstraint_node (s : ConstrainedSymbol A.Symbol C)
    (idx : Fin (A.rank s.sym)) (hc : Context (A.withConstraint C))
    (oc : (i : Fin (A.rank s.sym)) → i ≠ idx → RTree (A.withConstraint C)) :
    (Context.node (A := A.withConstraint C) s idx hc oc).forgetConstraint =
      .node s.sym idx hc.forgetConstraint fun i h => (oc i h).forgetConstraint := rfl

@[simp] theorem RTree.forgetConstraint_setRootConstraint (c : C)
    (t : RTree (A.withConstraint C)) :
    (t.setRootConstraint c).forgetConstraint = t.forgetConstraint :=
  match t with | .node _ _ => rfl

private theorem RTree.forgetConstraint_tagConstraint (c : C) :
    ∀ t : RTree A, (t.tagConstraint c).forgetConstraint = t
  | .node _ ch =>
      congrArg (RTree.node _) (funext fun i => forgetConstraint_tagConstraint c (ch i))

/-- Erasing constraints commutes with single-hole context substitution. -/
theorem Context.forgetConstraint_subst (ctx : Context (A.withConstraint C))
    (t : RTree (A.withConstraint C)) :
    (ctx.subst t).forgetConstraint = ctx.forgetConstraint.subst t.forgetConstraint :=
  match ctx with
  | .hole => rfl
  | .node _ _ hc _ => by
      simp only [RTree.forgetConstraint_node, forgetConstraint_node, subst_node,
        apply_dite RTree.forgetConstraint, forgetConstraint_subst hc t]

/-- Erasing constraints commutes with iterated single-hole context substitution. -/
theorem Context.forgetConstraint_iter (ctx : Context (A.withConstraint C)) (n : ℕ)
    (t : RTree (A.withConstraint C)) :
    (ctx.iter n t).forgetConstraint = ctx.forgetConstraint.iter n t.forgetConstraint :=
  match n with
  | 0 => rfl
  | n + 1 => by
      rw [iter_succ, iter_succ, forgetConstraint_subst, forgetConstraint_iter ctx n t]

end ConstraintLaws

end Cslib.Automata.Tree

namespace Cslib

open Automata.Tree

/-! ### Tree-Adjoining Grammars -/

/-- Local adjoining constraint attached to a tree node [JoshiSchabes1997]:
`allowed` is the finite set of auxiliary trees permitted to adjoin at the node, and
`obligatory = true` requires an adjunction at the node before the tree is complete. -/
structure AdjoinConstraint (AuxId : Type) where
  /-- Auxiliary tree indices permitted to adjoin at this node (`∅` encodes Null Adjunction). -/
  allowed : Finset AuxId
  /-- Whether adjunction is obligatory (`OA`) at this node. -/
  obligatory : Bool := false
deriving DecidableEq

instance {AuxId : Type} [Fintype AuxId] : Fintype (AdjoinConstraint AuxId) :=
  Fintype.ofEquiv (Finset AuxId × Bool)
    { toFun := fun p => ⟨p.fst, p.snd⟩
      invFun := fun c => (c.allowed, c.obligatory)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

namespace AdjoinConstraint

/-- Null Adjunction (`NA`): no auxiliary tree may be adjoined at this node. -/
@[expose] def na {AuxId : Type} : AdjoinConstraint AuxId := ⟨∅, false⟩

/-- Selective Adjunction (`SA`): optional adjunction restricted to auxiliary trees in `s`. -/
@[expose] def sa {AuxId : Type} (s : Finset AuxId) : AdjoinConstraint AuxId := ⟨s, false⟩

/-- Obligatory Adjunction (`OA`): adjunction of some auxiliary tree in `s` is required. -/
@[expose] def oa {AuxId : Type} (s : Finset AuxId) : AdjoinConstraint AuxId := ⟨s, true⟩

/-- Unconstrained optional adjunction: any label-matching auxiliary tree may be adjoined. -/
@[expose] def unconstrained {AuxId : Type} [Fintype AuxId] : AdjoinConstraint AuxId :=
  ⟨Finset.univ, false⟩

end AdjoinConstraint

/-- Role of an operator symbol in a tree-adjoining grammar [JoshiSchabes1997]:
an internal nonterminal node, a frontier substitution leaf (`X↓`), or an empty-string (`ε`) leaf.
Terminal frontier leaves live directly in the disjoint leaf alphabet `TermId` of
`opAlphabet.withLeaves TermId`. -/
inductive OpKind (N : Type) : Type
  /-- An internal node labeled by nonterminal `X`. -/
  | internal (X : N) : OpKind N
  /-- A frontier leaf labeled by nonterminal `X` marked for substitution (`X↓`). -/
  | subst (X : N) : OpKind N
  /-- A frontier leaf labeled by the empty string `ε`. -/
  | epsilon : OpKind N
deriving DecidableEq

/-- An auxiliary tree of a tree-adjoining grammar [JoshiSchabes1997]: a non-trivial
single-hole context over `A.withConstraint (AdjoinConstraint AuxId)` whose hole is the
distinguished foot node, together with its root symbol and foot adjoining constraint. -/
structure AuxiliaryTree (A : RankedAlphabet.{0}) (AuxId : Type)
    [Fintype AuxId] [DecidableEq AuxId] where
  /-- The single-hole context representing the auxiliary tree (its hole is the foot node). -/
  ctx : Context (A.withConstraint (AdjoinConstraint AuxId))
  /-- The root symbol and root constraint (ensuring `ctx ≠ .hole`). -/
  rootSym : ConstrainedSymbol A.Symbol (AdjoinConstraint AuxId)
  /-- Witness that `ctx` is rooted at `rootSym`. -/
  rootSym_eq : ctx.rootSym? = some rootSym
  /-- The adjoining constraint installed on the merged foot node after adjunction. -/
  footConstraint : AdjoinConstraint AuxId

/-- A Tree-Adjoining Grammar (TAG) with substitution and local adjoining constraints
[JoshiSchabes1997], built directly on `Cslib.Automata.Tree.RTree`, `Context`, and
`RankedAlphabet.withLeaves`. -/
structure TreeAdjoiningGrammar (T : Type u) : Type (max u 1) where
  /-- The finite ranked alphabet of non-terminal (operator, substitution, and `ε`) symbols. -/
  opAlphabet : RankedAlphabet.{0}
  /-- The finite index type of terminal frontier leaves. -/
  TermId : Type
  [fintypeTermId : Fintype TermId]
  [decEqTermId : DecidableEq TermId]
  /-- Interpretation of each terminal leaf symbol in the ambient alphabet `T`. -/
  termLabel : TermId → T
  /-- The finite type of nonterminal labels. -/
  NT : Type
  [fintypeNT : Fintype NT]
  [decEqNT : DecidableEq NT]
  /-- The finite index type of initial trees. -/
  InitId : Type
  [fintypeInitId : Fintype InitId]
  [decEqInitId : DecidableEq InitId]
  /-- The finite index type of auxiliary trees. -/
  AuxId : Type
  [fintypeAuxId : Fintype AuxId]
  [decEqAuxId : DecidableEq AuxId]
  /-- Distinguished start nonterminal `S`. -/
  start : NT
  /-- Classification of every operator symbol as internal, substitution leaf, or `ε` leaf. -/
  opKind : opAlphabet.Symbol → OpKind NT
  /-- Substitution leaves and `ε` leaves are nullary (rank `0`). -/
  rank_eq_zero_of_not_internal : ∀ f, (∀ X, opKind f ≠ .internal X) → opAlphabet.rank f = 0
  /-- Every internal node symbol has positive rank (at least one child) [JoshiSchabes1997]. -/
  rank_pos_of_internal : ∀ f X, opKind f = .internal X → 0 < opAlphabet.rank f
  /-- Initial trees of the grammar, annotated with local adjoining constraints. -/
  initTree :
    InitId → RTree ((opAlphabet.withLeaves TermId).withConstraint (AdjoinConstraint AuxId))
  /-- Every initial tree is rooted at an internal nonterminal. -/
  initRoot : ∀ i, ∃ f X, (initTree i).rootSym.sym = .inl f ∧ opKind f = .internal X
  /-- Auxiliary trees of the grammar. -/
  auxTree : AuxId → AuxiliaryTree (opAlphabet.withLeaves TermId) AuxId
  /-- Every auxiliary tree is rooted (and footed) at an internal nonterminal. -/
  auxRoot : ∀ b, ∃ f X, (auxTree b).rootSym.sym = .inl f ∧ opKind f = .internal X

attribute [instance]
  TreeAdjoiningGrammar.fintypeTermId TreeAdjoiningGrammar.decEqTermId
  TreeAdjoiningGrammar.fintypeNT TreeAdjoiningGrammar.decEqNT
  TreeAdjoiningGrammar.fintypeInitId TreeAdjoiningGrammar.decEqInitId
  TreeAdjoiningGrammar.fintypeAuxId TreeAdjoiningGrammar.decEqAuxId

namespace TreeAdjoiningGrammar

variable {T : Type u} (G : TreeAdjoiningGrammar T)

/-- The plain `ΣX`-ranked alphabet `G.opAlphabet.withLeaves G.TermId` of derived trees. -/
abbrev alphabet : RankedAlphabet.{0} :=
  G.opAlphabet.withLeaves G.TermId

/-- The constraint-annotated ranked alphabet used during TAG derivations. -/
abbrev annotatedAlphabet : RankedAlphabet.{0} :=
  G.alphabet.withConstraint (AdjoinConstraint G.AuxId)

/-- The nonterminal label of an internal node symbol, or `none` for leaves. -/
@[expose] def internalNT? : G.alphabet.Symbol → Option G.NT
  | .inl f => match G.opKind f with | .internal X => some X | _ => none
  | .inr _ => none

/-- The nonterminal label of a substitution leaf symbol (`X↓`), or `none` otherwise. -/
@[expose] def substNT? : G.alphabet.Symbol → Option G.NT
  | .inl f => match G.opKind f with | .subst X => some X | _ => none
  | .inr _ => none

/-- One derivation step of a tree-adjoining grammar [JoshiSchabes1997]: either
**substitution** of an `X`-rooted initial tree at a substitution leaf `X↓`, or **adjoining** of
an `X`-rooted/footed auxiliary tree at an internal `X`-node whose local constraint permits it. -/
inductive Step (G : TreeAdjoiningGrammar T) :
    RTree G.annotatedAlphabet → RTree G.annotatedAlphabet → Prop
  /-- **Substitution**: replace a substitution leaf `X↓` inside context `c` with an initial tree
  `G.initTree i` whose root has nonterminal `X`. -/
  | subst (c : Context G.annotatedAlphabet)
      (s : G.alphabet.Symbol) (κ : AdjoinConstraint G.AuxId)
      (ch : Fin (G.alphabet.rank s) → RTree G.annotatedAlphabet)
      (X : G.NT) (i : G.InitId)
      (hleaf : G.substNT? s = some X)
      (hroot : G.internalNT? (G.initTree i).rootSym.sym = some X) :
      Step G (c.subst (.node ⟨s, κ⟩ ch)) (c.subst (G.initTree i))
  /-- **Adjoining**: splice auxiliary tree `G.auxTree b` at an internal node of `t` labeled `X`
  inside context `c`, provided `b` is allowed by `t`'s root constraint and `G.auxTree b` has
  root/foot nonterminal `X`; the merged foot node receives `(G.auxTree b).footConstraint`. -/
  | adjoin (c : Context G.annotatedAlphabet)
      (t : RTree G.annotatedAlphabet)
      (X : G.NT) (b : G.AuxId)
      (hnode : G.internalNT? t.rootSym.sym = some X)
      (hallow : b ∈ t.rootSym.constraint.allowed)
      (haux : G.internalNT? (G.auxTree b).rootSym.sym = some X) :
      Step G (c.subst t)
        (c.subst ((G.auxTree b).ctx.subst
          (t.setRootConstraint (G.auxTree b).footConstraint)))

/-- Multi-step TAG derivation relation (reflexive-transitive closure of `Step`). -/
abbrev Derives (G : TreeAdjoiningGrammar T) :
    RTree G.annotatedAlphabet → RTree G.annotatedAlphabet → Prop :=
  Relation.ReflTransGen G.Step

/-- A single TAG step lifts into any enclosing single-hole context. -/
theorem Step.in_context {G : TreeAdjoiningGrammar T} (c₀ : Context G.annotatedAlphabet)
    {t₁ t₂ : RTree G.annotatedAlphabet} (h : G.Step t₁ t₂) :
    G.Step (c₀.subst t₁) (c₀.subst t₂) :=
  match h with
  | .subst c s κ ch X i hleaf hroot =>
      Context.comp_subst .. ▸ Context.comp_subst .. ▸ .subst (c₀.comp c) s κ ch X i hleaf hroot
  | .adjoin c t X b hnode hallow haux =>
      Context.comp_subst .. ▸ Context.comp_subst .. ▸ .adjoin (c₀.comp c) t X b hnode hallow haux

/-- Multi-step TAG derivations lift into any enclosing single-hole context. -/
theorem Derives.in_context {G : TreeAdjoiningGrammar T} (c₀ : Context G.annotatedAlphabet)
    {t₁ t₂ : RTree G.annotatedAlphabet} (h : G.Derives t₁ t₂) :
    G.Derives (c₀.subst t₁) (c₀.subst t₂) :=
  Relation.ReflTransGen.lift c₀.subst (fun _ _ => Step.in_context c₀) _ _ h

/-- Frontier yield law for TAG substitution: replacing the hole of `c` by `α` inserts `α`'s yield
between the left and right frontier yields of `c`. -/
theorem yield_step_subst (c : Context G.annotatedAlphabet) (α : RTree G.annotatedAlphabet) :
    (c.subst α).forgetConstraint.yield.map G.termLabel =
      c.forgetConstraint.leftYield.map G.termLabel ++
        α.forgetConstraint.yield.map G.termLabel ++
        c.forgetConstraint.rightYield.map G.termLabel := by
  rw [Context.forgetConstraint_subst, Context.yield_subst, List.map_append, List.map_append]

/-- Frontier yield law for TAG adjoining: adjoining `β` at `t` inside `c` wraps `t`'s yield by
`β`'s left and right frontier yields inside `c`'s left and right frontier yields
[JoshiSchabes1997]. -/
theorem yield_step_adjoin (c : Context G.annotatedAlphabet) (t : RTree G.annotatedAlphabet)
    (b : G.AuxId) :
    (c.subst ((G.auxTree b).ctx.subst
      (t.setRootConstraint (G.auxTree b).footConstraint))).forgetConstraint.yield.map
        G.termLabel =
      c.forgetConstraint.leftYield.map G.termLabel ++
        (G.auxTree b).ctx.forgetConstraint.leftYield.map G.termLabel ++
        t.forgetConstraint.yield.map G.termLabel ++
        (G.auxTree b).ctx.forgetConstraint.rightYield.map G.termLabel ++
        c.forgetConstraint.rightYield.map G.termLabel := by
  simp only [Context.forgetConstraint_subst, RTree.forgetConstraint_setRootConstraint,
    Context.yield_subst, List.map_append, List.append_assoc]

/-- An annotated derived tree is *complete* when it contains no unresolved substitution leaves
and no node with an unsatisfied obligatory adjoining (`OA`) constraint. -/
@[expose] def IsComplete (G : TreeAdjoiningGrammar T) : RTree G.annotatedAlphabet → Prop
  | .node s children =>
      G.substNT? s.sym = none ∧ s.constraint.obligatory = false ∧
        ∀ i, G.IsComplete (children i)

/-- The **tree language** `T(G)` of a TAG `G`: plain ranked `ΣX`-trees (`RTree G.alphabet`, with
derivation-time constraints erased) obtained by complete derivations from an initial tree rooted
at `G.start` [JoshiSchabes1997]. -/
@[expose] def treeLanguage (G : TreeAdjoiningGrammar T) : Set (RTree G.alphabet) :=
  {t | ∃ (i : G.InitId) (t' : RTree G.annotatedAlphabet),
    G.internalNT? (G.initTree i).rootSym.sym = some G.start ∧
    G.Derives (G.initTree i) t' ∧
    G.IsComplete t' ∧
    t'.forgetConstraint = t}

/-- The **string language** (yield language) `L(G)` of a TAG `G`: the terminal frontier yields of
trees in `G.treeLanguage`, mapped via `G.termLabel` [JoshiSchabes1997]. -/
@[expose] def stringLanguage (G : TreeAdjoiningGrammar T) : _root_.Language T :=
  (List.map G.termLabel) '' yieldLanguage G.treeLanguage

@[simp] theorem mem_stringLanguage_iff {w : List T} :
    w ∈ G.stringLanguage ↔ ∃ t ∈ G.treeLanguage, t.yield.map G.termLabel = w :=
  ⟨fun ⟨_, ⟨t, ht, rfl⟩, hw⟩ => ⟨t, ht, hw⟩,
    fun ⟨t, ht, hw⟩ => ⟨t.yield, ⟨t, ht, rfl⟩, hw⟩⟩

/-- Every rank-`0` leaf position of a complete derived tree `t ∈ G.treeLanguage` is either a
terminal leaf (`.inr a`) or an empty-string (`ε`) operator leaf (`.inl f` with
`G.opKind f = .epsilon`), ruling out unmarked nonterminal leaves [JoshiSchabes1997]. -/
theorem leaf_is_terminal_or_epsilon {t : RTree G.alphabet} (ht : t ∈ G.treeLanguage)
    (x : t.Pos) (hrank : G.alphabet.rank (t.label x) = 0) :
    (∃ a, t.label x = .inr a) ∨ ∃ f, t.label x = .inl f ∧ G.opKind f = .epsilon := by
  have aux : ∀ (u : RTree G.annotatedAlphabet), G.IsComplete u →
      ∀ (p : u.forgetConstraint.Pos),
        G.alphabet.rank (u.forgetConstraint.label p) = 0 →
        (∃ a, u.forgetConstraint.label p = .inr a) ∨
          ∃ f, u.forgetConstraint.label p = .inl f ∧ G.opKind f = .epsilon := by
    intro u
    induction u with
    | node s ch ih =>
      rintro ⟨hnosub, _, hch⟩ p hr
      rcases RTree.pos_cases_node p with rfl | ⟨i, q, rfl⟩
      · simp only [RTree.forgetConstraint_node, RTree.label_rootPos, RTree.rootSym_node] at hr ⊢
        rcases hs : s.sym with f | a
        · rw [hs] at hr hnosub
          right
          refine ⟨f, rfl, ?_⟩
          cases hk : G.opKind f with
          | internal X => exact absurd hr (Nat.ne_of_gt (G.rank_pos_of_internal f X hk))
          | subst X => simp [substNT?, hk] at hnosub
          | epsilon => rfl
        · exact Or.inl ⟨a, rfl⟩
      · simp only [RTree.forgetConstraint_node, RTree.label_childShift] at hr ⊢
        exact ih i (hch i) q hr
  rcases ht with ⟨_, t', _, _, hcomp, rfl⟩
  exact aux t' hcomp x hrank

/-- Every TAG whose derived tree language is regular (`IsRegular`) generates a context-free string
language, combining `IsRegular.isContextFree_yieldLanguage` and closure of CFLs under
letter-to-letter homomorphisms. -/
theorem isContextFree_stringLanguage_of_isRegular (hreg : IsRegular G.treeLanguage) :
    G.stringLanguage.IsContextFree :=
  Cslib.Language.IsContextFree.image hreg.isContextFree_yieldLanguage
    ⟨List.map G.termLabel, List.map_nil, fun _ _ => List.map_append⟩

end TreeAdjoiningGrammar

namespace Language

/-- A formal language `L : Language T` is a **tree-adjoining language** (`TAL`) if it is the
frontier string language of some tree-adjoining grammar [JoshiSchabes1997]. -/
@[expose] def IsTreeAdjoining {T : Type u} (L : _root_.Language T) : Prop :=
  ∃ G : TreeAdjoiningGrammar T, G.stringLanguage = L

end Language

/-! ### Context-Free Grammars as Substitution-Only TAGs -/

section ContextFreeEmbedding

private theorem TreeAdjoiningGrammar.Derives.node_children {T : Type u}
    {G : TreeAdjoiningGrammar T}
    (s : ConstrainedSymbol G.alphabet.Symbol (AdjoinConstraint G.AuxId))
    (u v : Fin (G.alphabet.rank s.sym) → RTree G.annotatedAlphabet)
    (h : ∀ i, G.Derives (u i) (v i)) :
    G.Derives (.node s u) (.node s v) :=
  rel_node_of_rel_subst (R := G.Derives) (fun _ => .refl) (fun h₁ h₂ => h₁.trans h₂)
    (fun c _ _ hder => hder.in_context c) s u v h

private abbrev cfgOpAlphabet {T₀ : Type} [DecidableEq T₀]
    (g₀ : ContextFreeGrammar T₀) [Fintype g₀.NT] [DecidableEq g₀.NT] : RankedAlphabet.{0} where
  Symbol := { r // r ∈ g₀.rules } ⊕ Option g₀.NT
  rank
    | .inl r => max 1 r.val.output.length
    | .inr _ => 0

private abbrev ofFinCFG {T₀ : Type} [Fintype T₀] [DecidableEq T₀]
    (g₀ : ContextFreeGrammar T₀) [Fintype g₀.NT] [DecidableEq g₀.NT]
    {T : Type u} (toT : T₀ → T) : TreeAdjoiningGrammar T where
  opAlphabet := cfgOpAlphabet g₀
  TermId := T₀
  termLabel := toT
  NT := g₀.NT
  InitId := { r // r ∈ g₀.rules }
  AuxId := Empty
  start := g₀.initial
  opKind
    | .inl r => .internal r.val.input
    | .inr (some X) => .subst X
    | .inr none => .epsilon
  rank_eq_zero_of_not_internal f hf := by
    cases f with
    | inl r => exact (hf r.val.input rfl).elim
    | inr _ => rfl
  rank_pos_of_internal f X hf := by
    cases f with
    | inl r => exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left 1 _)
    | inr o => cases o <;> nomatch hf
  initTree r :=
    .node ⟨.inl (.inl r), .na⟩ fun i =>
      if h : i.val < r.val.output.length then
        match r.val.output[i.val] with
        | .terminal a => .node ⟨.inr a, .na⟩ Fin.elim0
        | .nonterminal B => .node ⟨.inl (.inr (some B)), .na⟩ Fin.elim0
      else
        .node ⟨.inl (.inr none), .na⟩ Fin.elim0
  initRoot r := ⟨.inl r, r.val.input, rfl, rfl⟩
  auxTree := Empty.elim
  auxRoot b := Empty.elim b

private def cfgEmbed {T₀ : Type} [Fintype T₀] [DecidableEq T₀]
    (g₀ : ContextFreeGrammar T₀) [Fintype g₀.NT] [DecidableEq g₀.NT] :
    TreeHom ((ruleAlphabet g₀).withLeaves T₀) ((cfgOpAlphabet g₀).withLeaves T₀) where
  map
    | .inr a => .node (.inr a) Fin.elim0
    | .inl r =>
      .node (.inl (.inl r)) fun i =>
        if h : i.val < r.val.output.length then
          .var ⟨i.val, h⟩
        else
          .node (.inl (.inr none)) Fin.elim0

private theorem cfgEmbed_yield {T₀ : Type} [Fintype T₀] [DecidableEq T₀]
    (g₀ : ContextFreeGrammar T₀) [Fintype g₀.NT] [DecidableEq g₀.NT] :
    ∀ d : RTree ((ruleAlphabet g₀).withLeaves T₀), ((cfgEmbed g₀).apply d).yield = d.yield
  | .node (.inr _) _ => rfl
  | .node (.inl r) ch => by
    simp only [TreeHom.apply_node, cfgEmbed, RTreeTerm.subst_node]
    rcases Nat.eq_zero_or_pos r.val.output.length with h0 | hpos
    · have hlhs : (List.ofFn fun i : Fin (max 1 r.val.output.length) =>
          ((if h : i.val < r.val.output.length then
            RTreeTerm.var ⟨i.val, h⟩
          else
            RTreeTerm.node (A := (cfgOpAlphabet g₀).withLeaves T₀)
              (Sum.inl (Sum.inr none)) Fin.elim0).subst
            fun j => (cfgEmbed g₀).apply (ch j)).yield).flatten = [] := by
        rw [List.flatten_eq_nil_iff]
        intro l hl
        rcases List.mem_ofFn.mp hl with ⟨i, rfl⟩
        have hnot : ¬ i.val < r.val.output.length := by omega
        simp only [hnot, ↓reduceDIte, RTreeTerm.subst_node]
        exact RTree.yield_nullary rfl _
      have hrhs : (List.ofFn fun i : Fin r.val.output.length => (ch i).yield).flatten = [] := by
        rw [List.flatten_eq_nil_iff]
        intro l hl
        rcases List.mem_ofFn.mp hl with ⟨i, rfl⟩
        exact absurd i.isLt (by omega)
      exact hlhs.trans hrhs.symm
    · have hmax : max 1 r.val.output.length = r.val.output.length := Nat.max_eq_right hpos
      refine congrArg List.flatten (List.ext_getElem (by simp [hmax]) fun k hk₁ hk₂ => ?_)
      simp only [List.getElem_ofFn]
      have hk : k < r.val.output.length := by simpa using hk₂
      simp only [hk, ↓reduceDIte, RTreeTerm.subst_var]
      exact cfgEmbed_yield g₀ (ch ⟨k, hk⟩)

private inductive IsPartialDeriv {T₀ : Type} [Fintype T₀] [DecidableEq T₀]
    (g₀ : ContextFreeGrammar T₀) [Fintype g₀.NT] [DecidableEq g₀.NT] :
    Symbol T₀ g₀.NT → RTree ((cfgOpAlphabet g₀).withLeaves T₀) → Prop
  | terminal (a : T₀) (ch : Fin 0 → RTree ((cfgOpAlphabet g₀).withLeaves T₀)) :
      IsPartialDeriv g₀ (.terminal a) (.node (.inr a) ch)
  | subst (X : g₀.NT) (ch : Fin 0 → RTree ((cfgOpAlphabet g₀).withLeaves T₀)) :
      IsPartialDeriv g₀ (.nonterminal X) (.node (.inl (.inr (some X))) ch)
  | rule (r : { r // r ∈ g₀.rules })
      (ch : Fin (max 1 r.val.output.length) → RTree ((cfgOpAlphabet g₀).withLeaves T₀))
      (hch : ∀ (i : Fin (max 1 r.val.output.length)) (h : i.val < r.val.output.length),
        IsPartialDeriv g₀ r.val.output[i.val] (ch i))
      (heps : ∀ (i : Fin (max 1 r.val.output.length)),
        ¬ i.val < r.val.output.length → ∃ ch₀, ch i = .node (.inl (.inr none)) ch₀) :
      IsPartialDeriv g₀ (.nonterminal r.val.input) (.node (.inl (.inl r)) ch)

private theorem isPartialDeriv_initTree {T₀ : Type} [Fintype T₀] [DecidableEq T₀]
    (g₀ : ContextFreeGrammar T₀) [Fintype g₀.NT] [DecidableEq g₀.NT]
    {T : Type u} (toT : T₀ → T) (r : { r // r ∈ g₀.rules }) :
    IsPartialDeriv g₀ (.nonterminal r.val.input)
      ((ofFinCFG g₀ toT).initTree r).forgetConstraint :=
  .rule r _
    (fun i h => by
      dsimp only [ofFinCFG, RTree.forgetConstraint_node]
      simp only [h, ↓reduceDIte]
      cases r.val.output[i.val] <;>
        simp only [RTree.forgetConstraint_node] <;> constructor)
    (fun i h => by
      dsimp only [ofFinCFG, RTree.forgetConstraint_node]
      simp only [h, ↓reduceDIte, RTree.forgetConstraint_node]
      exact ⟨_, rfl⟩)

private theorem isPartialDeriv_subst_context {T₀ : Type} [Fintype T₀] [DecidableEq T₀]
    (g₀ : ContextFreeGrammar T₀) [Fintype g₀.NT] [DecidableEq g₀.NT]
    {X : g₀.NT} {ch : Fin 0 → RTree ((cfgOpAlphabet g₀).withLeaves T₀)}
    {u : RTree ((cfgOpAlphabet g₀).withLeaves T₀)} (hu : IsPartialDeriv g₀ (.nonterminal X) u) :
    ∀ (c : Context ((cfgOpAlphabet g₀).withLeaves T₀)) {s : Symbol T₀ g₀.NT},
      IsPartialDeriv g₀ s (c.subst (.node (.inl (.inr (some X))) ch)) →
      IsPartialDeriv g₀ s (c.subst u)
  | .hole, _, .subst _ _ => hu
  | .node (.inl (.inl r)) _ hc _, _, .rule _ _ hch heps =>
      .rule r _
        (fun i h => by
          split_ifs with hi
          · subst hi
            exact isPartialDeriv_subst_context g₀ hu hc (by simpa using hch i h)
          · simpa [hi] using hch i h)
        (fun i h => by
          split_ifs with hi
          · subst hi
            have ⟨ch₀, heq⟩ := heps i h
            simp only at heq
            cases hc with
            | hole =>
              simp only [Context.subst_hole] at heq
              cases heq
            | node s' idx' _ _ =>
              simp only [Context.subst_node] at heq
              cases heq
              exact idx'.elim0
          · simpa [hi] using heps i h)
  | .node (.inl (.inr _)) idx _ _, _, _ | .node (.inr _) idx _ _, _, _ => idx.elim0

private theorem isPartialDeriv_of_step {T₀ : Type} [Fintype T₀] [DecidableEq T₀]
    (g₀ : ContextFreeGrammar T₀) [Fintype g₀.NT] [DecidableEq g₀.NT]
    {T : Type u} (toT : T₀ → T) {s : Symbol T₀ g₀.NT}
    {t₁ t₂ : RTree (ofFinCFG g₀ toT).annotatedAlphabet}
    (hp : IsPartialDeriv g₀ s t₁.forgetConstraint) :
    (ofFinCFG g₀ toT).Step t₁ t₂ → IsPartialDeriv g₀ s t₂.forgetConstraint
  | .adjoin _ _ _ b .. => Empty.elim b
  | .subst c (Sum.inl (Sum.inr (some _))) _ _ _ r rfl rfl =>
      Context.forgetConstraint_subst c _ ▸
        isPartialDeriv_subst_context g₀ (isPartialDeriv_initTree g₀ toT r) c.forgetConstraint
          (Context.forgetConstraint_subst c _ ▸ hp)
  | .subst _ (Sum.inl (Sum.inl _)) _ _ _ _ hleaf _
  | .subst _ (Sum.inl (Sum.inr none)) _ _ _ _ hleaf _
  | .subst _ (Sum.inr _) _ _ _ _ hleaf _ => nomatch hleaf

private theorem exists_derivationTree_of_partialDeriv {T₀ : Type} [Fintype T₀] [DecidableEq T₀]
    (g₀ : ContextFreeGrammar T₀) [Fintype g₀.NT] [DecidableEq g₀.NT]
    {T : Type u} (toT : T₀ → T) :
    ∀ (t' : RTree (ofFinCFG g₀ toT).annotatedAlphabet) {s : Symbol T₀ g₀.NT},
      IsPartialDeriv g₀ s t'.forgetConstraint → (ofFinCFG g₀ toT).IsComplete t' →
      ∃ d : RTree ((ruleAlphabet g₀).withLeaves T₀),
        IsDerivationTree g₀ s d ∧ (cfgEmbed g₀).apply d = t'.forgetConstraint
  | .node ⟨.inr a, _⟩ _, _, .terminal _ _, _ =>
      ⟨.node (.inr a) Fin.elim0, .terminal a _, congrArg (RTree.node _) (Subsingleton.elim _ _)⟩
  | .node ⟨.inl (.inr (some _)), _⟩ _, _, .subst _ _, ⟨hnosub, _, _⟩ => nomatch hnosub
  | .node ⟨.inl (.inl r), _⟩ ch, _, .rule _ _ hch_p heps_p, ⟨_, _, hch_c⟩ => by
      have hstep (j : Fin r.val.output.length) :
          ∃ d : RTree ((ruleAlphabet g₀).withLeaves T₀),
            IsDerivationTree g₀ r.val.output[j] d ∧
              (cfgEmbed g₀).apply d =
                (ch ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_max_right 1 _)⟩).forgetConstraint :=
        exists_derivationTree_of_partialDeriv g₀ toT _
          (hch_p ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_max_right 1 _)⟩ j.isLt) (hch_c _)
      choose d hd heq using hstep
      refine ⟨.node (.inl r) d, .rule r d hd, ?_⟩
      simp only [TreeHom.apply_node, cfgEmbed, RTreeTerm.subst_node, RTree.forgetConstraint_node]
      refine congrArg (RTree.node _) (funext fun i => ?_)
      by_cases hlen : i.val < r.val.output.length
      · simp only [hlen, ↓reduceDIte, RTreeTerm.subst_var]
        exact heq ⟨i.val, hlen⟩
      · simp only [hlen, ↓reduceDIte]
        rcases heps_p i hlen with ⟨ch₀, hch₀⟩
        dsimp only at hch₀
        rw [hch₀, RTreeTerm.subst_node]
        exact congrArg (RTree.node _) (Subsingleton.elim _ _)

private theorem derives_of_isDerivationTree {T₀ : Type} [Fintype T₀] [DecidableEq T₀]
    (g₀ : ContextFreeGrammar T₀) [Fintype g₀.NT] [DecidableEq g₀.NT]
    {T : Type u} (toT : T₀ → T) :
    ∀ {s : Symbol T₀ g₀.NT} {d : RTree ((ruleAlphabet g₀).withLeaves T₀)},
      IsDerivationTree g₀ s d →
      (ofFinCFG g₀ toT).Derives
        (match s with
          | .terminal a => .node ⟨.inr a, .na⟩ Fin.elim0
          | .nonterminal B => .node ⟨.inl (.inr (some B)), .na⟩ Fin.elim0)
        (((cfgEmbed g₀).apply d).tagConstraint .na)
  | _, _, .terminal a _ =>
      show (ofFinCFG g₀ toT).Derives (.node ⟨.inr a, .na⟩ _) (.node ⟨.inr a, .na⟩ _) from
        congrArg (RTree.node (A := (ofFinCFG g₀ toT).annotatedAlphabet) ⟨.inr a, .na⟩)
          (Subsingleton.elim _ _) ▸ .refl
  | _, _, .rule r _ hch =>
      .head (.subst (G := ofFinCFG g₀ toT) .hole (.inl (.inr (some r.val.input))) .na Fin.elim0
        r.val.input r rfl rfl)
        (TreeAdjoiningGrammar.Derives.node_children _ _ _ fun i => by
          dsimp only [ofFinCFG, TreeHom.apply_node, cfgEmbed, RTreeTerm.subst_node,
            RTree.tagConstraint]
          by_cases hlen : i.val < r.val.output.length
          · simp only [hlen, ↓reduceDIte, RTreeTerm.subst_var]
            exact derives_of_isDerivationTree g₀ toT (hch ⟨i.val, hlen⟩)
          · simp only [hlen, ↓reduceDIte, RTreeTerm.subst_node, RTree.tagConstraint]
            exact Eq.subst (motive := (ofFinCFG g₀ toT).Derives _)
              (congrArg (RTree.node _) (Subsingleton.elim _ _)) .refl)

private theorem isComplete_cfgEmbed_tagNA {T₀ : Type} [Fintype T₀] [DecidableEq T₀]
    (g₀ : ContextFreeGrammar T₀) [Fintype g₀.NT] [DecidableEq g₀.NT]
    {T : Type u} (toT : T₀ → T) :
    ∀ d : RTree ((ruleAlphabet g₀).withLeaves T₀),
      (ofFinCFG g₀ toT).IsComplete (((cfgEmbed g₀).apply d).tagConstraint .na)
  | .node (.inr _) _ => ⟨rfl, rfl, fun i => i.elim0⟩
  | .node (.inl r) ch =>
      ⟨rfl, rfl, fun i => by
        dsimp only [TreeHom.apply_node, cfgEmbed, RTreeTerm.subst_node, RTree.tagConstraint]
        by_cases hlen : i.val < r.val.output.length
        · simp only [hlen, ↓reduceDIte, RTreeTerm.subst_var]
          exact isComplete_cfgEmbed_tagNA g₀ toT (ch ⟨i.val, hlen⟩)
        · simp only [hlen, ↓reduceDIte, RTreeTerm.subst_node, RTree.tagConstraint]
          exact ⟨rfl, rfl, fun j => j.elim0⟩⟩

private theorem treeLanguage_ofFinCFG {T₀ : Type} [Fintype T₀] [DecidableEq T₀]
    (g₀ : ContextFreeGrammar T₀) [Fintype g₀.NT] [DecidableEq g₀.NT]
    {T : Type u} (toT : T₀ → T) :
    (ofFinCFG g₀ toT).treeLanguage = (cfgEmbed g₀).apply '' derivationTrees g₀ :=
  Set.ext fun _ =>
    ⟨fun ⟨r, t', hroot, hder, hcomp, hrfl⟩ => hrfl ▸
      exists_derivationTree_of_partialDeriv g₀ toT t'
        (hder.rec ((show r.val.input = g₀.initial from Option.some.inj hroot) ▸
          isPartialDeriv_initTree g₀ toT r)
          fun _ hs ih => isPartialDeriv_of_step g₀ toT ih hs) hcomp,
     fun ⟨_, hd, hrfl⟩ => hrfl ▸ by
      change IsDerivationTree g₀ (.nonterminal g₀.initial) _ at hd
      generalize hX : g₀.initial = X at hd
      cases hd with
      | rule r ch hch =>
        exact ⟨r, ((cfgEmbed g₀).apply (.node (.inl r) ch)).tagConstraint .na,
          congrArg some hX.symm,
          TreeAdjoiningGrammar.Derives.node_children _ _ _ fun i => by
            dsimp only [ofFinCFG, TreeHom.apply_node, cfgEmbed, RTreeTerm.subst_node,
              RTree.tagConstraint]
            by_cases hlen : i.val < r.val.output.length
            · simp only [hlen, ↓reduceDIte, RTreeTerm.subst_var]
              exact derives_of_isDerivationTree g₀ toT (hch ⟨i.val, hlen⟩)
            · simp only [hlen, ↓reduceDIte, RTreeTerm.subst_node, RTree.tagConstraint]
              exact Eq.subst (motive := (ofFinCFG g₀ toT).Derives _)
                (congrArg (RTree.node _) (Subsingleton.elim _ _)) .refl,
          isComplete_cfgEmbed_tagNA g₀ toT (.node (.inl r) ch),
          RTree.forgetConstraint_tagConstraint AdjoinConstraint.na _⟩⟩

open Classical in
private noncomputable def finUsedNTs {T : Type u} (g : ContextFreeGrammar T) : Finset g.NT :=
  insert g.initial (g.rules.biUnion fun r =>
    insert r.input (r.output.filterMap fun s =>
      match s with | .nonterminal A => some A | .terminal _ => none).toFinset)

open Classical in
private noncomputable def finUsedTerms {T : Type u} (g : ContextFreeGrammar T) : Finset T :=
  g.rules.biUnion fun r =>
    (r.output.filterMap fun s =>
      match s with | .terminal a => some a | .nonterminal _ => none).toFinset

open Classical in
private noncomputable def finToT {T : Type u} (g : ContextFreeGrammar T) :
    Fin (finUsedTerms g).card → T :=
  fun i => ((finUsedTerms g).equivFin.symm i).val

open Classical in
private noncomputable def finToNT {T : Type u} (g : ContextFreeGrammar T) :
    Fin (finUsedNTs g).card → g.NT :=
  fun i => ((finUsedNTs g).equivFin.symm i).val

open Classical in
private noncomputable def finUnliftSym {T : Type u} (g : ContextFreeGrammar T) :
    Symbol T g.NT → Symbol (Fin (finUsedTerms g).card) (Fin (finUsedNTs g).card)
  | .terminal a =>
    if ha : a ∈ finUsedTerms g then .terminal ((finUsedTerms g).equivFin ⟨a, ha⟩)
    else .nonterminal ((finUsedNTs g).equivFin ⟨g.initial, Finset.mem_insert_self _ _⟩)
  | .nonterminal A =>
    if hA : A ∈ finUsedNTs g then .nonterminal ((finUsedNTs g).equivFin ⟨A, hA⟩)
    else .nonterminal ((finUsedNTs g).equivFin ⟨g.initial, Finset.mem_insert_self _ _⟩)

open Classical in
private noncomputable def finUnliftRule {T : Type u} (g : ContextFreeGrammar T)
    (r : ContextFreeRule T g.NT) :
    ContextFreeRule (Fin (finUsedTerms g).card) (Fin (finUsedNTs g).card) :=
  ⟨if h : r.input ∈ finUsedNTs g then (finUsedNTs g).equivFin ⟨r.input, h⟩
      else (finUsedNTs g).equivFin ⟨g.initial, Finset.mem_insert_self _ _⟩,
    r.output.map (finUnliftSym g)⟩

open Classical in
private noncomputable abbrev finCFG {T : Type u} (g : ContextFreeGrammar T) :
    ContextFreeGrammar (Fin (finUsedTerms g).card) where
  NT := Fin (finUsedNTs g).card
  initial := (finUsedNTs g).equivFin ⟨g.initial, Finset.mem_insert_self _ _⟩
  rules := g.rules.image (finUnliftRule g)

private theorem finCFG_language {T : Type u} (g : ContextFreeGrammar T) :
    g.language = (List.map (finToT g)) '' (finCFG g).language := by
  classical
  have hround {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) :
      (finUnliftRule g r).map (finToT g) (finToNT g) = r := by
    rcases r with ⟨inp, out⟩
    simp only [finUnliftRule, ContextFreeRule.map, finToNT, List.map_map, ContextFreeRule.mk.injEq,
      dite_eq_left (by simpa [finUsedNTs] using Or.inr ⟨⟨inp, out⟩, hr, Or.inl rfl⟩ :
        inp ∈ finUsedNTs g), Equiv.symm_apply_apply, true_and]
    refine (List.map_congr_left fun s hs => ?_).trans (List.map_id _)
    cases s with
    | terminal a => simp [finUnliftSym, Symbol.map, finToT, dite_eq_left
        (by simpa [finUsedTerms] using ⟨⟨inp, out⟩, hr, .terminal a, hs, rfl⟩ : a ∈ finUsedTerms g)]
    | nonterminal A => simp [finUnliftSym, Symbol.map, finToNT, dite_eq_left
        (by simpa [finUsedNTs] using Or.inr ⟨⟨inp, out⟩, hr, Or.inr ⟨.nonterminal A, hs, rfl⟩⟩ :
          A ∈ finUsedNTs g)]
  exact ContextFreeGrammar.language_eq_map (g₁ := finCFG g) (g₂ := g) (h := finToNT g)
    (Subtype.val_injective.comp (finUsedNTs g).equivFin.symm.injective) (by simp [finToNT])
    fun r₂ => ⟨fun hr₂ => ⟨_, Finset.mem_image_of_mem _ hr₂, hround hr₂⟩, fun ⟨_, hr₁, hEq⟩ =>
      (Finset.mem_image.mp hr₁).elim fun _ ⟨hr, h⟩ => ((h ▸ hround hr).symm.trans hEq) ▸ hr⟩

/-- Embed any Mathlib `ContextFreeGrammar T` into a substitution-only `TreeAdjoiningGrammar T`
(with `IsEmpty (ofCFG g).AuxId`, witnessed by `isEmpty_auxId_ofCFG`) by restricting `g` to its
finite active terminal and nonterminal alphabets and turning each production `A → X₁ ⋯ Xₖ` into a
depth-1 initial tree rooted at `A` with terminal leaves and substitution leaves `B↓`, or a single
`ε` leaf (`OpKind.epsilon`) when `k = 0`. -/
noncomputable def TreeAdjoiningGrammar.ofCFG {T : Type u} (g : ContextFreeGrammar T) :
    TreeAdjoiningGrammar T :=
  ofFinCFG (finCFG g) (finToT g)

/-- `TreeAdjoiningGrammar.ofCFG g` has no auxiliary trees (substitution-only TAG). -/
theorem TreeAdjoiningGrammar.isEmpty_auxId_ofCFG {T : Type u} (g : ContextFreeGrammar T) :
    IsEmpty (TreeAdjoiningGrammar.ofCFG g).AuxId :=
  Empty.instIsEmpty

/-- The parse-tree language of the substitution-only TAG `TreeAdjoiningGrammar.ofCFG g` is a
regular tree language in the sense of `Cslib.Automata.Tree.IsRegular`. -/
theorem TreeAdjoiningGrammar.isRegular_treeLanguage_ofCFG {T : Type u} (g : ContextFreeGrammar T) :
    IsRegular (TreeAdjoiningGrammar.ofCFG g).treeLanguage := by
  rw [ofCFG, treeLanguage_ofFinCFG]
  refine (isRegular_derivationTrees (finCFG g)).image_treeHom_of_isLinear (cfgEmbed (finCFG g))
    fun s => ?_
  cases s with
  | inr a =>
    exact .node (A := (cfgOpAlphabet (finCFG g)).withLeaves _) (Sum.inr a) Fin.elim0
      (fun i => i.elim0) (fun i => i.elim0)
  | inl r =>
    dsimp only [cfgEmbed]
    constructor
    · intro i
      by_cases h : i.val < r.val.output.length
      · simp only [h, ↓reduceDIte]
        exact .var _
      · simp only [h, ↓reduceDIte]
        constructor <;> exact fun k => k.elim0
    · intro i j hij x ⟨hi, hj⟩
      by_cases h₁ : i.val < r.val.output.length <;> by_cases h₂ : j.val < r.val.output.length
      · simp only [h₁, h₂, ↓reduceDIte, RTreeTerm.occursIn_var_iff] at hi hj
        exact hij (Fin.ext (Fin.mk.inj (hi.symm.trans hj)))
      · simp only [h₂, ↓reduceDIte] at hj
        cases hj with
        | node _ _ k _ => exact k.elim0
      · simp only [h₁, ↓reduceDIte] at hi
        cases hi with
        | node _ _ k _ => exact k.elim0
      · simp only [h₁, ↓reduceDIte] at hi
        cases hi with
        | node _ _ k _ => exact k.elim0

/-- The frontier string language of `TreeAdjoiningGrammar.ofCFG g` equals `g.language`. -/
theorem TreeAdjoiningGrammar.stringLanguage_ofCFG {T : Type u} (g : ContextFreeGrammar T) :
    (TreeAdjoiningGrammar.ofCFG g).stringLanguage = g.language := by
  rw [ofCFG, stringLanguage, treeLanguage_ofFinCFG, finCFG_language,
    ← yieldLanguage_derivationTrees]
  congr 1
  simp [yieldLanguage, Set.image_image, cfgEmbed_yield]

/-- **Inclusion `CFL ⊆ TAL`** [JoshiSchabes1997]: every Mathlib context-free language
is a tree-adjoining language (generated using substitution alone, with no auxiliary trees). -/
theorem ForMathlib.Language.IsContextFree.isTreeAdjoining {T : Type u} {L : _root_.Language T}
    (hL : L.IsContextFree) : Cslib.Language.IsTreeAdjoining L :=
  let ⟨g, hg⟩ := hL
  ⟨TreeAdjoiningGrammar.ofCFG g, (TreeAdjoiningGrammar.stringLanguage_ofCFG g).trans hg⟩

end ContextFreeEmbedding

end Cslib
