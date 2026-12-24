/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Unification.PeelController
public import CslibFrontier.Algorithms.PRAM.Unification.QuotientSetup
public import CslibFrontier.Algorithms.PRAM.Unification.PackedRequests
import Mathlib.Tactic.FinCases

/-!
# A binary quotient stored at representative addresses

The numerical graph puts each quotient descriptor at its flat representative.
Unused addresses are leaves and no edge points to them. The packed table built
from published anchors therefore supports the same peeling test as the quotient.

## Main results

* `BinaryGraphReads.decode_eq` recovers the graph from the descriptor columns.
* `padded_acyclic` and `padded_peeled_all` preserve acyclicity and completion of
  each wave. `padded_readback_at_label` transports readback along the injection
  from quotient classes to representative addresses.
-/

public section

namespace Cslib.TermRewriting.RankedTermGraph.Parallel

open PRAM FirstOrder Relation
open Setoid (kerLift kerLift_injective)

variable {n s M w : ℕ} {L : Language}

private theorem kerLift_fixed {labels : Fin n → Fin n}
    (flat : ∀ i, labels (labels i) = labels i)
    (c : Quotient (Setoid.ker labels)) : labels (kerLift labels c) = kerLift labels c := by
  induction c using Quotient.inductionOn with
  | _ i => exact flat i

private theorem mk_kerLift {labels : Fin n → Fin n} (flat : ∀ i, labels (labels i) = labels i)
    (c : Quotient (Setoid.ker labels)) : Quotient.mk _ (kerLift labels c) = c :=
  kerLift_injective labels (kerLift_fixed flat c)

/-- Flatten a mathematical quotient into the original vertex address space.
Rows absent from the quotient have no constructor. -/
noncomputable def paddedQuotient (G : RankedTermGraph L (Fin n)) (labels : Fin n → Fin n) :
    RankedTermGraph L (Fin n) where
  node i :=
    if labels i = i then
      match (G.quotientGraph (Setoid.ker labels)).node (Quotient.mk _ i) with
      | .var => .var
      | .app f xs => .app f (kerLift labels ∘ xs)
    else .var

private theorem padded_child_iff {G : RankedTermGraph L (Fin n)} {labels : Fin n → Fin n}
    (flat : ∀ i, labels (labels i) = labels i) {a b : Fin n} :
    (paddedQuotient G labels).Child a b ↔
      ∃ x y, kerLift labels x = a ∧ kerLift labels y = b ∧
        (G.quotientGraph (Setoid.ker labels)).Child x y := by
  constructor
  · rintro ⟨ar, f, xs, hn, i, he⟩
    change (if labels b = b then _ else Node.var) = Node.app f xs at hn
    by_cases hb : labels b = b
    · rw [ite_eq_left hb] at hn
      cases hp : (G.quotientGraph (Setoid.ker labels)).node (Quotient.mk _ b) with
      | var => rw [hp] at hn; cases hn
      | app g ys =>
        rw [hp] at hn
        cases hn
        exact ⟨ys i, Quotient.mk _ b, he, hb, ⟨_, _, ys, hp, i, rfl⟩⟩
    · rw [ite_eq_right hb] at hn
      cases hn
  · rintro ⟨x, y, rfl, rfl, ar, f, xs, hn, i, rfl⟩
    refine ⟨ar, f, kerLift labels ∘ xs, ?_, i, rfl⟩
    change (if labels (kerLift labels y) = kerLift labels y then (_ : Node L (Fin n))
      else Node.var) = _
    rw [ite_eq_left (kerLift_fixed flat y), mk_kerLift flat, hn]

/-- Readback preserves the quotient term and names its variables by their representative
addresses. The extra padded leaves are unreachable from these addresses. -/
private theorem padded_readback {G : RankedTermGraph L (Fin n)} {labels : Fin n → Fin n}
    (flat : ∀ i, labels (labels i) = labels i)
    (h : WellFounded (G.quotientGraph (Setoid.ker labels)).Child)
    (padded : WellFounded (paddedQuotient G labels).Child) (c : Quotient (Setoid.ker labels)) :
    (paddedQuotient G labels).readback padded (kerLift labels c) =
      ((G.quotientGraph (Setoid.ker labels)).readback h c).relabel (kerLift labels) := by
  induction c using h.induction with
  | h c ih =>
    have descriptor :
        (paddedQuotient G labels).node (kerLift labels c) =
          match (G.quotientGraph (Setoid.ker labels)).node c with
          | .var => .var
          | .app f xs => .app f (kerLift labels ∘ xs) := by
      change (if labels (kerLift labels c) = kerLift labels c then (_ : Node L (Fin n))
        else .var) = _
      rw [ite_eq_left (kerLift_fixed flat c), mk_kerLift flat]
    cases hn : (G.quotientGraph (Setoid.ker labels)).node c with
    | var =>
      rw [hn] at descriptor
      rw [readback_var descriptor, readback_var hn]
      rfl
    | app f xs =>
      rw [hn] at descriptor
      rw [readback_app descriptor, readback_app hn]
      change Language.Term.func f (fun j => (paddedQuotient G labels).readback padded
        (kerLift labels (xs j))) =
        Language.Term.func f (fun j => ((G.quotientGraph (Setoid.ker labels)).readback h
          (xs j)).relabel (kerLift labels))
      congr 1
      funext j
      exact ih (xs j) ⟨_, f, xs, hn, j, rfl⟩

/-- The representative address of each class when labels encode a given setoid. -/
def quotientAddress (labels : Fin n → Fin n) {part : Setoid (Fin n)}
    (agrees : Setoid.ker labels = part) : Quotient part ↪ Fin n :=
  agrees ▸ (⟨kerLift labels, kerLift_injective labels⟩ : Quotient (Setoid.ker labels) ↪ Fin n)

@[simp] theorem quotientAddress_mk {labels : Fin n → Fin n} {part : Setoid (Fin n)}
    (agrees : Setoid.ker labels = part) (i : Fin n) :
    quotientAddress labels agrees (Quotient.mk _ i) = labels i := by
  subst part
  rfl

/-- Readback from the representative of a vertex in an independently specified quotient. -/
theorem padded_readback_at_label {G : RankedTermGraph L (Fin n)} {labels : Fin n → Fin n}
    (flat : ∀ i, labels (labels i) = labels i) {part : Setoid (Fin n)}
    (agrees : Setoid.ker labels = part) (h : WellFounded (G.quotientGraph part).Child)
    (padded : WellFounded (paddedQuotient G labels).Child) (i : Fin n) :
    (paddedQuotient G labels).readback padded (labels i) =
      ((G.quotientGraph part).readback h (Quotient.mk _ i)).relabel
        (quotientAddress labels agrees) := by
  subst part
  exact padded_readback flat h padded (Quotient.mk _ i)

/-- The same waves remove a quotient class and its numerical representative. -/
private theorem padded_peeled_class {G : RankedTermGraph L (Fin n)} {labels : Fin n → Fin n}
    (flat : ∀ i, labels (labels i) = labels i) (k : ℕ) (c : Quotient (Setoid.ker labels)) :
    (paddedQuotient G labels).peeled k (kerLift labels c) ↔
      (G.quotientGraph (Setoid.ker labels)).peeled k c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    simp only [peeled]
    constructor
    · intro h child edge
      exact (ih child).mp (h _ ((padded_child_iff flat).mpr ⟨child, c, rfl, rfl, edge⟩))
    · intro h child edge
      obtain ⟨x, y, rfl, hy, he⟩ := (padded_child_iff flat).mp edge
      have := kerLift_injective labels hy
      subst y
      exact (ih x).mpr (h x he)

/-- The dummy leaves do not affect completion, including at wave zero. -/
theorem padded_peeled_all {G : RankedTermGraph L (Fin n)} {labels : Fin n → Fin n}
    (flat : ∀ i, labels (labels i) = labels i) {k : ℕ} :
    (∀ v, (paddedQuotient G labels).peeled k v) ↔
      ∀ v, (G.quotientGraph (Setoid.ker labels)).peeled k v := by
  constructor
  · intro h c
    exact (padded_peeled_class flat k c).mp (h _)
  · intro h i
    by_cases hi : labels i = i
    · have eq : kerLift labels (Quotient.mk _ i) = i := hi
      rw [← eq]
      exact (padded_peeled_class flat k _).mpr (h _)
    · cases k with
      | zero => exact (h (Quotient.mk _ i)).elim
      | succ k =>
        intro child edge
        obtain ⟨x, y, _, he, _⟩ := (padded_child_iff flat).mp edge
        exact (hi (he ▸ kerLift_fixed flat y)).elim

/-- Padding the representative address space preserves acyclicity. -/
theorem padded_acyclic {G : RankedTermGraph L (Fin n)} {labels : Fin n → Fin n}
    (flat : ∀ i, labels (labels i) = labels i) :
    Acyclic (paddedQuotient G labels).Child ↔
      Acyclic (G.quotientGraph (Setoid.ker labels)).Child := by
  rw [← exists_peeled_all_iff_acyclic, ← exists_peeled_all_iff_acyclic]
  exact exists_congr fun _ => padded_peeled_all flat

/-- The published numerical anchors pick precisely the occupied binary classes. -/
structure BinaryAnchors (G : RankedTermGraph L (Fin n)) (arrow : L.Functions 2)
    (input : ChildRequests.Inputs n s) : Prop where
  /-- The ID at an occupied row is a constructor belonging to that row's class. -/
  occupied (c : Fin n) (h : input.anchor c < n) :
    ∃ args, G.node ⟨input.anchor c, h⟩ = .app arrow args ∧ input.label ⟨input.anchor c, h⟩ = c
  /-- A class with any constructor receives an ID within the vertex address space. -/
  covers {i : Fin n} {ar : ℕ} {f : L.Functions ar} {args : Fin ar → Fin n} :
    G.node i = .app f args → input.anchor (input.label i) < n

/-- Let published records provide the bounds for the binary extraction kernel. -/
theorem BinaryAnchors.bounds {G : RankedTermGraph L (Fin n)} {arrow : L.Functions 2}
    {input : ChildRequests.Inputs n s} (anchors : BinaryAnchors G arrow input)
    (packed : Packed G input) : QuotientSetup.Bounds input where
  binary c hc := by
    obtain ⟨_, he, _⟩ := anchors.occupied c hc
    obtain ⟨j, hj, _, _, _⟩ := packed.slot he (1 : Fin 2)
    exact hj ▸ j.isLt

/-- The ordered binary descriptors represented by the three immutable columns. -/
@[expose] def BinaryGraphReads (layout : BinaryPeelingLayout n M) (mem : Memory M w)
    (G : RankedTermGraph L (Fin n)) (arrow : L.Functions 2) : Prop :=
  ∀ i, (G.node i = .var ∧ (mem (layout.tag.cell i)).val = 0) ∨
    ∃ args, G.node i = .app arrow args ∧ (mem (layout.tag.cell i)).val = 1 ∧
      (mem (layout.left.cell i)).val = (args 0).val ∧
      (mem (layout.right.cell i)).val = (args 1).val

/-- The tag at a flat label is zero exactly when its class has no constructor. -/
theorem BinaryGraphReads.leaf_iff {layout : BinaryPeelingLayout n M} {memory : Memory M w}
    {labels : Fin n → Fin n} {G : RankedTermGraph L (Fin n)} {arrow : L.Functions 2}
    (desc : BinaryGraphReads layout memory (paddedQuotient G labels) arrow)
    (flat : ∀ i, labels (labels i) = labels i) (v : Fin n) :
    (memory (layout.tag.cell (labels v))).val = 0 ↔
      (G.quotientGraph (Setoid.ker labels)).node (Quotient.mk _ v) = .var := by
  have h := desc (labels v)
  have eq : Quotient.mk (Setoid.ker labels) (labels v) = Quotient.mk _ v :=
    Quotient.sound (flat v)
  simp only [paddedQuotient, flat v, ↓reduceIte, eq] at h
  cases hv : (G.quotientGraph (Setoid.ker labels)).node (Quotient.mk _ v) with
  | var =>
    rw [hv] at h
    rcases h with ⟨_, zero⟩ | ⟨_, eq, _⟩
    · exact iff_of_true zero rfl
    · cases eq
  | app f args =>
    rw [hv] at h
    rcases h with ⟨eq, _⟩ | ⟨_, _, one, _⟩
    · cases eq
    · rw [one]
      simp

/-- Decode the ordered descriptor columns of a binary graph. A constructor row
must carry tag one and two in-range child addresses. -/
def decodeBinaryGraph (layout : BinaryPeelingLayout n M) (mem : Memory M w)
    (arrow : L.Functions 2) : RankedTermGraph L (Fin n) where
  node i :=
    let left := (mem (layout.left.cell i)).val
    let right := (mem (layout.right.cell i)).val
    if (mem (layout.tag.cell i)).val = 1 then
      if bounds : left < n ∧ right < n then
        .app arrow (Fin.cases ⟨left, bounds.1⟩ (fun _ => ⟨right, bounds.2⟩))
      else .var
    else .var

/-- A zero tag decodes to a leaf regardless of the two unused child words. -/
theorem decodeBinaryGraph_var {layout : BinaryPeelingLayout n M} {mem : Memory M w}
    (arrow : L.Functions 2) {i : Fin n} (tag : (mem (layout.tag.cell i)).val = 0) :
    (decodeBinaryGraph layout mem arrow).node i = .var := by
  simp only [decodeBinaryGraph, tag, Nat.zero_ne_one, ite_false]

/-- Decoding represented columns recovers the whole ordered graph. -/
theorem BinaryGraphReads.decode_eq {G : RankedTermGraph L (Fin n)} {arrow : L.Functions 2}
    {layout : BinaryPeelingLayout n M} {mem : Memory M w}
    (reads : BinaryGraphReads layout mem G arrow) : decodeBinaryGraph layout mem arrow = G := by
  have eq : (decodeBinaryGraph layout mem arrow).node = G.node := by
    funext i
    rcases reads i with ⟨hn, htag⟩ | ⟨args, hn, htag, hl, hr⟩
    · exact (decodeBinaryGraph_var arrow htag).trans hn.symm
    · have bounds : (mem (layout.left.cell i)).val < n ∧ (mem (layout.right.cell i)).val < n :=
        ⟨hl ▸ (args 0).isLt, hr ▸ (args 1).isLt⟩
      simp only [decodeBinaryGraph, htag, ite_true, dite_eq_left bounds, hn]
      congr 1
      funext j
      fin_cases j
      · exact Fin.ext hl
      · exact Fin.ext hr
  exact congrArg RankedTermGraph.mk eq

/-- The ordered descriptors give the edge relation needed for leaf peeling. -/
theorem BinaryGraphReads.peelingTable {G : RankedTermGraph L (Fin n)} {arrow : L.Functions 2}
    {layout : BinaryPeelingLayout n M} {mem : Memory M w}
    (words : BinaryGraphReads layout mem G arrow) : BinaryPeelingTable layout mem G := by
  unfold BinaryPeelingTable
  intro parent child
  rcases words parent with ⟨hn, htag⟩ | ⟨args, hn, htag, hl, hr⟩
  · rw [htag]
    refine ⟨?_, fun he => by omega⟩
    rintro ⟨_, _, _, h, _⟩
    rw [hn] at h
    cases h
  · rw [htag, hl, hr]
    simp only [true_and]
    constructor
    · rintro ⟨ar, f, xs, h, i, hi⟩
      cases hn.symm.trans h
      fin_cases i
      · exact Or.inl (congrArg Fin.val hi.symm)
      · exact Or.inr (congrArg Fin.val hi.symm)
    · intro h
      refine ⟨2, arrow, args, hn, ?_⟩
      rcases h with h | h
      · exact ⟨0, Fin.ext h.symm⟩
      · exact ⟨1, Fin.ext h.symm⟩

/-- A peeling run modifies only scratch and mark columns, leaving all descriptors intact. -/
theorem BinaryGraphReads.afterPeeling {G : RankedTermGraph L (Fin n)} {arrow : L.Functions 2}
    {e : ℕ} {layout : PeelControllerLayout n e M} {mem out : Memory M w}
    (reads : BinaryGraphReads layout.binary mem G arrow)
    (frame : Modifies layout.writes mem out) : BinaryGraphReads layout.binary out G arrow := by
  intro i
  obtain ⟨ht, hl, hr⟩ := layout.descriptors frame
  rw [ht, hl, hr]
  exact reads i

/-- Translate the materialized words into ordered descriptors of the quotient. -/
theorem BinaryAnchors.graphReads {G : RankedTermGraph L (Fin n)} {arrow : L.Functions 2}
    {input : ChildRequests.Inputs n s} (anchors : BinaryAnchors G arrow input)
    (packed : Packed G input) (flat : ∀ i, input.label (input.label i) = input.label i)
    (free : G.ClashFree (Setoid.ker input.label)) (closed : G.ChildClosed (Setoid.ker input.label))
    {bounds : QuotientSetup.Bounds input} {layout : BinaryPeelingLayout n M}
    {mem : Memory M w} (words : QuotientSetup.Materialized layout input bounds mem) :
    BinaryGraphReads layout mem (paddedQuotient G input.label) arrow := by
  intro parent
  rw [words.tagWord, words.leftWord, words.rightWord]
  by_cases has : input.anchor parent < n
  · obtain ⟨args, ha, hl⟩ := anchors.occupied parent has
    have parentFixed : input.label parent = parent := by rw [← hl, flat]
    have he : (Quotient.mk (Setoid.ker input.label) ⟨input.anchor parent, has⟩) =
        Quotient.mk _ parent :=
      Quotient.sound (show Setoid.ker input.label _ _ from hl.trans parentFixed.symm)
    have nodeParent :
        (paddedQuotient G input.label).node parent = .app arrow (input.label ∘ args) := by
      change (if input.label parent = parent then (_ : Node L (Fin n)) else Node.var) = _
      rw [ite_eq_left parentFixed, ← he, quotientGraph_app free closed ha]
      rfl
    have side (i : Fin 2) : QuotientSetup.childClass bounds parent i =
        (input.label (args i)).val := by
      obtain ⟨j, hj, _, _, hchild⟩ := packed.slot ha i
      have slot : QuotientSetup.childSlot bounds parent has i = j := Fin.ext hj.symm
      rw [QuotientSetup.childClass, dite_eq_left has, slot, hchild]
    exact .inr ⟨input.label ∘ args, nodeParent, ite_eq_left has, side 0, side 1⟩
  · refine .inl ⟨?_, ite_eq_right has⟩
    change (if input.label parent = parent then (_ : Node L (Fin n)) else Node.var) = Node.var
    by_cases fixed : input.label parent = parent
    · rw [ite_eq_left fixed]
      cases hnode : (G.quotientGraph (Setoid.ker input.label)).node (Quotient.mk _ parent) with
      | var => rfl
      | app sym children =>
        obtain ⟨v, _, hv, he, _⟩ := app_of_quotientGraph_app hnode
        have hvp : input.label v = parent := (Quotient.exact he :
          input.label v = input.label parent).trans fixed
        exact (has (hvp ▸ anchors.covers hv)).elim
    · exact ite_eq_right fixed

end Cslib.TermRewriting.RankedTermGraph.Parallel
