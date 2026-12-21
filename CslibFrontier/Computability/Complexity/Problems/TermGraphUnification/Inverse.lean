/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.TermGraphQuery.Traversal
public import CslibFrontier.Computability.Complexity.Problems.TermGraphUnification.Translation
import CslibFrontier.Foundations.Relation.Acyclic

/-!
# From a simple term DAG to an explicit equation

[DworkKanellakisMitchell1984], §2.1, p. 38, describes writing out a term from
a simple DAG. Here we write both selected terms, framing their binary prefix
traversals as in `encUnificationInstance`. The vertices may overlap or coincide.
Only the two selected subterms need to use the fixed signature.

## Main definitions

* `fromDAG` writes the selected equation for valid simple queries over the fixed signature.

## Main results

* `fromDAG_logSpace` and `fromDAG_eq` give the bit-level inverse translation.
* `fromDAG_toDAG` gives an exact round trip.
-/

public section

open Turing.MultiTapeTM Cslib.TermRewriting FirstOrder
open Cslib.ForMathlib.Relation (acyclic_of_rank)

namespace Cslib.Complexity.TermGraphUnification

open TermGraphQuery

private def nameOf :
    List Bool ⊕ (Σ n, (TermGraph.language (List Bool)).Functions n) → List Bool :=
  Sum.elim id (fun f => f.snd)

private def names (G : TermGraph (List Bool)) (x : ℕ) : List (List Bool) :=
  (prefixTraversal G x).map nameOf

/-- Decode a query word, frame the left traversal and append the right.
Each name serves as a binary symbol number. The writer is total on bit strings.
The output is specified for valid simple queries whose two selected terms
use the fixed signature. Other inputs need not produce a well-formed equation.
As in `prefixTraversal`, repeated scans can make evaluation slow. -/
def fromDAG (w : List Bool) : List Bool :=
  let p := decoder.decode w
  encProd (encList encBits) (encList encBits)
    (names p.graph p.lhs, names p.graph p.rhs)

/-- Write both prefix traversals in deterministic logspace, measured in the
input word length. Even a long variable name is streamed as bits. -/
theorem fromDAG_logSpace : ComputableInLogSpace fromDAG encBits encBits := by
  have graph := encInstance_graph_logSpace.comp' decoder_logSpace
  have left := prefixTraversal_names_logSpace graph
    (encInstance_lhs_logSpace.comp' decoder_logSpace)
  have right := prefixTraversal_names_logSpace graph
    (encInstance_rhs_logSpace.comp' decoder_logSpace)
  exact (left.pair right).encoding_comp

private theorem embed_names (t : Unification.Term) :
    (embed t).listEncode.map nameOf =
      (Unification.termCode Unification.symbolCode t).map encNat := by
  induction t with
  | var => rfl
  | @func n f args ih =>
    let head := encNat (Unification.symbolCode (.inr ⟨n, f⟩))
    change (Language.Term.func (L := TermGraph.language (List Bool)) (l := n) head
      (fun i => embed (args i))).listEncode.map nameOf = _
    simp only [Language.Term.listEncode, List.map_cons, List.map_flatMap, ih,
      Unification.termCode]
    rfl

private theorem names_eq {x : ℕ} {G : TermGraph (List Bool)} (H : G.Valid) (simple : G.Simple)
    (hx : x < G.rows.length) {t : Unification.Term} (term : H.term x = embed t) :
    encList encBits (names G x) = Unification.encTerm Unification.symbolCode t := by
  rw [names, prefixTraversal_eq H simple hx, term, embed_names]
  exact List.flatMap_map encNat Cslib.Encoding.delimit _

/-- Recover the exact framed equation whenever its two embedded terms are
selected in a valid simple DAG. The vertices need not be distinct or roots. -/
theorem fromDAG_eq (p : Instance) (bounds : p.InBounds) (simple : p.graph.Simple)
    (H : p.graph.Valid) {s t : Unification.Term}
    (left : H.term p.lhs = embed s) (right : H.term p.rhs = embed t) :
    fromDAG (encInstance p) =
      encUnificationInstance Unification.language ℕ Unification.symbolCode ⟨s, t⟩ := by
  simp only [fromDAG, decoder.decode_enc, encProd_apply, names_eq H simple bounds.1 left,
    names_eq H simple bounds.2 right]
  rfl

/-- Converting any equation to a simple DAG and back preserves every bit. -/
theorem fromDAG_toDAG (p : UnificationInstance Unification.language ℕ) :
    fromDAG (encInstance (toDAG p)) =
      encUnificationInstance Unification.language ℕ Unification.symbolCode p := by
  obtain ⟨bounds, simple, H, left, right⟩ := toDAG_spec p
  exact fromDAG_eq _ bounds simple H left right

-- The inner pair has a parent. Both slots share the same long variable name.
-- The last row carries a name outside the image of the fixed signature.
attribute [local instance] Nat.decidableBallLT in
private example :
    let v := 2 ^ 130
    let G : TermGraph (List Bool) := ⟨[⟨true, encNat (v + 3), []⟩,
      ⟨false, encNat 0, [2, 0]⟩, ⟨false, encNat 0, [0, 0]⟩, ⟨false, [false], []⟩]⟩
    let x : Unification.Term := .var v
    let u : Unification.Term := .func Unification.Symbol.pair ![x, x]
    let t : Unification.Term := .func Unification.Symbol.pair ![u, x]
    let enc := encUnificationInstance Unification.language ℕ Unification.symbolCode
    fromDAG (encInstance ⟨2, 1, G⟩) = enc ⟨u, t⟩ ∧
      fromDAG (encInstance ⟨2, 2, G⟩) = enc ⟨u, u⟩ := by
  intro v G x u t enc
  let rank (i : ℕ) := if i = 0 then 3 else i
  have order : ∀ a < G.rows.length, ∀ j < G.arity a,
      rank a < rank (G.child a j) := by decide
  have wf : G.WellFormed := by constructor <;> decide
  have only : ∀ a < G.rows.length, ∀ j < G.arity a,
      0 < G.arity (G.child a j) → a = 1 ∧ j = 0 := by decide
  have simple : G.Simple := by
    intro a ha i hi b hb j hj eq pos
    obtain ⟨rfl, rfl⟩ := only a ha i hi pos
    obtain ⟨rfl, rfl⟩ := only b hb j hj (eq ▸ pos)
    exact ⟨rfl, rfl⟩
  have H : G.Valid := ⟨wf, acyclic_of_rank (f := rank) (by
    rintro a _ ⟨ha, j, hj, rfl⟩
    exact order a ha j hj)⟩
  have h₀ : H.term 0 = embed x := by
    rw [H.term_eq (by decide)]
    rfl
  have h₂ : H.term 2 = embed u := by
    rw [H.term_eq (by decide)]
    refine congrArg (@Language.Term.func (TermGraph.language (List Bool)) (List Bool) 2
      (encNat 0)) (funext ?_)
    exact Fin.forall_fin_two.mpr ⟨h₀, h₀⟩
  have h₁ : H.term 1 = embed t := by
    rw [H.term_eq (by decide)]
    refine congrArg (@Language.Term.func (TermGraph.language (List Bool)) (List Bool) 2
      (encNat 0)) (funext ?_)
    exact Fin.forall_fin_two.mpr ⟨h₂, h₀⟩
  exact ⟨fromDAG_eq _ ⟨by decide, by decide⟩ simple H h₂ h₁,
    fromDAG_eq _ ⟨by decide, by decide⟩ simple H h₂ h₂⟩

end Cslib.Complexity.TermGraphUnification
