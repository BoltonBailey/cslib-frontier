/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.TermGraphQuery
public import CslibFrontier.Computability.Complexity.Problems.TermGraphUnification.Signature
import CslibFrontier.Computability.Complexity.Problems.TermGraphUnification.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.UnaryHeader
import CslibFrontier.Foundations.Relation.Acyclic

/-!
# From two explicit terms to a simple term DAG

Write one row per position in the two prefix traversals. The left child of a
pair follows its header. Its right child follows the complete left subtree.
Each occurrence of a variable points to the first occurrence of that variable,
including across the boundary between the terms. The other positions for this
variable are unused constant rows, so row numbers need no renumbering.

## Main definitions

* `toDAG` shares variable leaves and keeps all other occurrences separate.

## Main results

* `toDAG_spec` identifies the two terms of the resulting simple DAG.
* `toDAG_logSpace` writes this query in deterministic logspace.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984],
  §2.1, p. 38. We adapt the single-term conversion to a query on two
  terms, allowing unused rows and sharing variables between the terms.
-/

public section

open Turing.MultiTapeTM Cslib.TermRewriting FirstOrder
open Cslib.ForMathlib.Relation (acyclic_of_rank)

namespace Cslib.Complexity.TermGraphUnification

open Unification (Term Symbol termCode_pair termCode_var termCode_zero termCode_one)
open TermGraphQuery

local notation "code" => Unification.termCode Unification.symbolCode

-- Positions of the two children before redirecting variable occurrences.
private def children (xs : List ℕ) (i : ℕ) : List ℕ :=
  if xs[i]?.getD 0 = 0 then [i + 1, i + 1 + prefixSize (xs.drop (i + 1))] else []

private def vertex (xs : List ℕ) (i : ℕ) : ℕ :=
  let c := xs[i]?.getD 0
  if 3 ≤ c then xs.idxOf c else i

private def entry (xs : List ℕ) (i : ℕ) : TermGraph.Row (List Bool) :=
  let c := xs[i]?.getD 0
  ⟨decide (3 ≤ c) && decide (vertex xs i = i), encNat c, (children xs i).map (vertex xs)⟩

private def table (xs : List ℕ) : TermGraph (List Bool) :=
  ⟨(List.range xs.length).map (entry xs)⟩

/-- A simple DAG for an equation in the fixed prefix signature.

Large examples can be slow under `#eval`. To keep the space bound small we rescan the
input for variable occurrences and subtree boundaries instead of storing a table of offsets. -/
def toDAG (p : UnificationInstance Unification.language ℕ) : Instance :=
  let xs := code p.lhs ++ code p.rhs
  ⟨vertex xs 0, vertex xs (code p.lhs).length, table xs⟩

variable {xs : List ℕ} {i j m n : ℕ}

/-! ### Accounting for all child positions -/

-- List the two roots and all argument slots of two consecutive subtrees.
-- Putting each root next to its own slots recovers the full interval.
private theorem targets_append
    (l : (i :: (List.range' i m).flatMap (children xs)).Perm (List.range' i m))
    (r : ((i + m) :: (List.range' (i + m) n).flatMap (children xs)).Perm
      (List.range' (i + m) n)) :
    (i :: (i + m) :: (List.range' i (m + n)).flatMap (children xs)).Perm
      (List.range' i (m + n)) := by
  have h : List.range' i (m + n) = List.range' i m ++ List.range' (i + m) n := by
    simp
  rw [h, List.flatMap_append]
  exact (List.Perm.cons i List.perm_middle.symm).trans (l.append r)

private theorem read_head {x : ℕ} {tail : List ℕ} (h : xs.drop i = x :: tail) :
    xs[i]?.getD 0 = x ∧ xs.drop (i + 1) = tail := by
  rw [← List.head?_drop, ← List.drop_drop, h]
  exact ⟨rfl, rfl⟩

private theorem read_pair (args : Fin 2 → Term) (tail : List ℕ)
    (h : xs.drop i = code (.func Symbol.pair args) ++ tail) :
    xs[i]?.getD 0 = 0 ∧ xs.drop (i + 1) = code (args 0) ++ (code (args 1) ++ tail) ∧
      xs.drop (i + 1 + (code (args 0)).length) = code (args 1) ++ tail := by
  rw [termCode_pair, List.cons_append, List.append_assoc] at h
  obtain ⟨head, left⟩ := read_head h
  exact ⟨head, left, by rw [← List.drop_drop, left, List.drop_left]⟩

-- Before sharing, every position of a term occurs exactly once as its root
-- or as an argument slot. The suffix may contain arbitrarily many symbols.
private theorem targets (t : Term) (tail : List ℕ) (h : xs.drop i = code t ++ tail) :
    (i :: (List.range' i (code t).length).flatMap (children xs)).Perm
      (List.range' i (code t).length) := by
  induction t generalizing i tail with
  | var v =>
    change xs.drop i = (v + 3) :: tail at h
    simp [termCode_var, List.range'_succ, children, (read_head h).1]
  | @func n f args ih =>
    cases f with
    | zero | one =>
      simp only [termCode_zero, termCode_one, List.singleton_append] at h ⊢
      simp [List.range'_succ, children, (read_head h).1]
    | pair =>
      obtain ⟨head, left, right⟩ := read_pair args tail h
      have sub := targets_append (ih 0 _ left) (ih 1 _ right)
      rw [termCode_pair, List.length_cons, List.length_append, List.range'_succ,
        List.flatMap_cons, children, ite_eq_left head, left, prefixSize_append]
      exact sub.cons i

private theorem forest (s t : Term) :
    let xs := code s ++ code t
    (0 :: (code s).length :: (List.range xs.length).flatMap (children xs)).Perm
      (List.range xs.length) := by
  let xs := code s ++ code t
  have l := targets (xs := xs) (i := 0) s (code t) rfl
  have r := targets (xs := xs) (i := 0 + (code s).length) t [] (by simp [xs])
  simpa only [List.range_eq_range', List.length_append, zero_add] using targets_append l r

/-! ### Sharing variables -/

private theorem vertex_spec (hi : i < xs.length) :
    vertex xs i < xs.length ∧ xs[vertex xs i]?.getD 0 = xs[i]?.getD 0 ∧
      vertex xs (vertex xs i) = vertex xs i := by
  have h : xs[i]?.getD 0 ∈ xs := by
    rw [List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  by_cases hv : 3 ≤ xs[i]?.getD 0
  · have eq : vertex xs i = xs.idxOf (xs[i]?.getD 0) := ite_eq_left hv
    rw [eq]
    refine ⟨List.idxOf_lt_length_of_mem h, ?_, ?_⟩
    · rw [List.getElem?_idxOf h]
      rfl
    · simp only [vertex, List.getElem?_idxOf h, Option.getD_some, ite_eq_left hv]
  · rw [show vertex xs i = i from ite_eq_right hv]
    exact ⟨hi, rfl, ite_eq_right hv⟩

private theorem table_length (xs : List ℕ) : (table xs).rows.length = xs.length := by
  simp [table]

private theorem row_eq (hi : i < xs.length) : (table xs).row i = entry xs i := by
  simp [TermGraph.row, table, hi]

private theorem slot (hi : i < xs.length) (hj : j < (table xs).arity i) :
    ∃ h : j < (children xs i).length, (table xs).child i j = vertex xs (children xs i)[j] := by
  simp only [TermGraph.arity, row_eq hi, entry, List.length_map] at hj
  refine ⟨hj, ?_⟩
  simp [TermGraph.child, row_eq hi, entry, hj]

private theorem child_pos {k : ℕ} (h : k ∈ children xs i) :
    xs[i]?.getD 0 = 0 ∧ i < k := by
  unfold children at h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact ⟨by assumption, by omega⟩
  · contradiction

private theorem valid (bounded : ∀ i < xs.length, ∀ k ∈ children xs i, k < xs.length) :
    (table xs).Valid := by
  constructor
  · constructor
    · rw [table_length]
      intro i hi
      simp only [TermGraph.arity, row_eq hi, entry, Bool.and_eq_true, decide_eq_true_eq,
        List.length_map]
      rintro ⟨hv, _⟩
      simp [children, show xs[i]?.getD 0 ≠ 0 by omega]
    · rw [table_length]
      intro i hi j hj
      simp only [row_eq hi, row_eq hj, entry, Bool.and_eq_true, decide_eq_true_eq,
        EmbeddingLike.apply_eq_iff_eq]
      rintro ⟨_, ei⟩ ⟨vj, ej⟩ e
      rw [← ei, ← ej]
      simp [vertex, vj, e]
    · rw [table_length]
      intro i hi j hj
      obtain ⟨h, eq⟩ := slot hi hj
      rw [eq]
      exact (vertex_spec (bounded i hi _ (List.getElem_mem h))).1
  -- Pair edges go forward. A redirected variable may be earlier, but is a leaf.
  · apply acyclic_of_rank (f := fun i => if xs[i]?.getD 0 = 0 then i else xs.length)
    rintro i _ ⟨hi, j, hj, rfl⟩
    rw [table_length] at hi
    obtain ⟨h, eq⟩ := slot hi hj
    have mem := List.getElem_mem h
    obtain ⟨pair, lt⟩ := child_pos mem
    rw [eq, (vertex_spec (bounded i hi _ mem)).2.1, ite_eq_left pair]
    split
    next zero => simpa [vertex, zero] using lt
    · exact hi

-- Only leaves can be redirected.
private theorem fixed_of_nonleaf (hi : i < xs.length) (h : 0 < (table xs).arity (vertex xs i)) :
    vertex xs i = i := by
  obtain ⟨b, e, _⟩ := vertex_spec hi
  simp only [TermGraph.arity, row_eq b, entry, List.length_map, children, e] at h
  split at h
  next zero => simp [vertex, zero]
  · contradiction

private theorem simple (bounded : ∀ i < xs.length, ∀ k ∈ children xs i, k < xs.length)
    (unique : ((List.range xs.length).flatMap (children xs)).Nodup) : (table xs).Simple := by
  unfold TermGraph.Simple
  rw [table_length]
  intro i hi a ha j hj b hb eq pos
  obtain ⟨u, ea⟩ := slot hi ha
  obtain ⟨v, eb⟩ := slot hj hb
  have pos' := eq ▸ pos
  rw [ea] at pos
  rw [eb] at pos'
  have ma := List.getElem_mem u
  have mb := List.getElem_mem v
  rw [ea, eb, fixed_of_nonleaf (bounded i hi _ ma) pos,
    fixed_of_nonleaf (bounded j hj _ mb) pos'] at eq
  obtain ⟨nodup, disjoint⟩ := List.nodup_flatMap.mp unique
  have mi := List.mem_range.mpr hi
  have mj := List.mem_range.mpr hj
  by_cases h : i = j
  · subst j
    exact ⟨rfl, (nodup i mi).getElem_inj_iff.mp eq⟩
  · exact (List.disjoint_iff_ne.mp (disjoint.forall mi mj h) _ ma _ mb eq).elim

/-! ### The terms at the two selected vertices -/

private theorem term_at (H : (table xs).Valid) (t : Term) (tail : List ℕ)
    (h : xs.drop i = code t ++ tail) :
    H.term (vertex xs i) = embed t := by
  induction t generalizing i tail with
  | var v =>
    have hi : i < xs.length := by
      by_contra! ge
      rw [List.drop_eq_nil_iff.mpr ge] at h
      contradiction
    obtain ⟨b, e, fixed⟩ := vertex_spec hi
    change xs.drop i = (v + 3) :: tail at h
    rw [H.term_eq (by rwa [table_length])]
    simp only [row_eq b, entry, e, fixed, (read_head h).1, Nat.le_add_left,
      decide_true, Bool.and_self, ↓reduceIte]
    rfl
  | @func n f args ih =>
    have hi : i < xs.length := by
      by_contra! ge
      rw [List.drop_eq_nil_iff.mpr ge] at h
      simp [Unification.termCode, Language.Term.listEncode] at h
    have head : xs[i]?.getD 0 = Unification.symbolCode (.inr ⟨n, f⟩) := by
      rw [← List.head?_drop, h]
      rfl
    have fixed : vertex xs i = i := by
      rw [vertex, head]
      cases f <;> rfl
    rw [fixed, H.term_eq (by rwa [table_length])]
    unfold TermGraph.arity TermGraph.child
    rw [row_eq hi]
    unfold entry children
    rw [head]
    cases f with
    | zero | one =>
      refine congrArg (@Language.Term.func (TermGraph.language (List Bool)) (List Bool) 0 _) ?_
      exact Subsingleton.elim _ _
    | pair =>
      obtain ⟨_, left, right⟩ := read_pair args tail h
      rw [left, prefixSize_append]
      refine congrArg (@Language.Term.func (TermGraph.language (List Bool)) (List Bool) 2
        (encNat 0)) (funext ?_)
      exact Fin.forall_fin_two.mpr ⟨ih 0 _ left, ih 1 _ right⟩

/-- The translation is always a valid query on a simple DAG. Unfolding each
selected vertex gives its original term with the fixed symbols renamed. -/
theorem toDAG_spec (p : UnificationInstance Unification.language ℕ) :
    (toDAG p).InBounds ∧ (toDAG p).graph.Simple ∧ ∃ H : (toDAG p).graph.Valid,
      H.term (toDAG p).lhs = embed p.lhs ∧ H.term (toDAG p).rhs = embed p.rhs := by
  let xs := code p.lhs ++ code p.rhs
  have perm := forest p.lhs p.rhs
  have inside : ∀ i ∈ 0 :: (code p.lhs).length :: (List.range xs.length).flatMap (children xs),
      i < xs.length := fun _ h => List.mem_range.mp (perm.mem_iff.mp h)
  have bounded : ∀ i < xs.length, ∀ k ∈ children xs i, k < xs.length := by
    intro i hi k hk
    exact inside k (.tail _ (.tail _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hk⟩)))
  have H := valid bounded
  refine ⟨?_, simple bounded (perm.symm.nodup List.nodup_range).of_cons.of_cons,
    H, term_at H p.lhs (code p.rhs) rfl, term_at H p.rhs [] ?_⟩
  · change vertex xs 0 < (table xs).rows.length ∧
      vertex xs (code p.lhs).length < (table xs).rows.length
    rw [table_length]
    exact ⟨(vertex_spec (inside _ (.head _))).1, (vertex_spec (inside _ (.tail _ (.head _)))).1⟩
  · simp [xs]

/-! ### Writing the query in logspace -/

open Turing.MultiTapeTM.ComputableInLogSpace

section Space

variable {α : Type} {e : α ↪ List Bool} {w : α → List ℕ} {k c : α → ℕ}

-- Only the first argument of the binary comparison contributes to the space bound.
@[local fun_prop]
private theorem isVariable_logSpace (hc : ComputableInLogSpace c e encNat) :
    ComputableInLogSpace (fun a => decide (3 ≤ c a)) e encBool :=
  ((ComputableInLogSpace.const 3).pair hc).comp_of_workSpace computableInTimeAndSpace_natLe
    ⟨(encNat 3).length + 2, fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩

@[local fun_prop]
private theorem vertex_logSpace (hw : ComputableInLogSpace w e (encList encNat))
    (hk : ComputableInLogSpace k e encUnary) :
    ComputableInLogSpace (fun a => vertex (w a) (k a)) e encUnary := by
  have hc := (optionGetD 0).comp' (hw.getElem?' hk)
  have flags : ComputableInLogSpace (fun a =>
      (w a).map fun i => decide (i = (w a)[k a]?.getD 0)) e (encList encBool) := by fun_prop
  have found := (bitsFindIdx id).comp' (listToBits.comp' flags)
  refine ite_decide (isVariable_logSpace hc) (found.congr_fun fun a => ?_) hk
  simp only [List.idxOf, List.findIdx_map, Function.comp_def, id_eq]
  congr 1

attribute [local fun_prop] prefixSize_logSpace

private theorem entry_logSpace (hw : ComputableInLogSpace w e (encList encNat))
    (hk : ComputableInLogSpace k e encUnary) :
    ComputableInLogSpace (fun a => entry (w a) (k a)) e encRow := by
  have hc := (optionGetD 0).comp' (hw.getElem?' hk)
  refine ComputableInLogSpace.congr (encMid := encRowFields) ?_
    (fun _ => encRow_apply _)
  simp only [encRowFields, entry, children, apply_ite (List.map _), List.map_cons, List.map_nil]
  refine pair ?_ (.pair hc.encoding_comp ?_) <;> fun_prop

end Space

/-- Convert the two binary prefix traversals to one table using logarithmic space
in their encoded length. Only positions and lengths use unary counters. -/
theorem toDAG_logSpace :
    ComputableInLogSpace toDAG
      (encUnificationInstance Unification.language ℕ Unification.symbolCode) encInstance := by
  let e := encUnificationInstance Unification.language ℕ Unification.symbolCode
  have words : ComputableInLogSpace (fun p => (code p.lhs, code p.rhs)) e
      (encProd (encList encNat) (encList encNat)) := .of_eq fun _ => rfl
  have xs := words.fst'.listAppend words.snd'
  have lhs := vertex_logSpace xs (.const 0)
  have rhs := vertex_logSpace xs (listLength.comp' words.fst')
  have rows := (listLength.comp' xs).map_range
    (entry_logSpace (xs.comp' (fst e encUnary)) (snd e encUnary))
  exact (lhs.pair (rhs.pair rows)).congr fun _ => rfl

-- The right child of the outer pair skips the whole inner pair, then
-- points back to the same x as on the left of the equation.
private example :
    let x : Term := .var 5
    let z : Term := .func Symbol.zero Fin.elim0
    let t : Term := .func Symbol.pair ![x, z]
    let p := toDAG ⟨x, .func Symbol.pair ![t, x]⟩
    p.graph.child p.rhs 1 = p.lhs := by
  intro x z t p
  have h : prefixSize [0, 8, 1, 8] = 3 := prefixSize_append t [8]
  change vertex [8, 0, 0, 8, 1, 8] (2 + prefixSize [0, 8, 1, 8]) = 0
  rw [h]
  rfl

end Cslib.Complexity.TermGraphUnification
