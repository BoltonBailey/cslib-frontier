/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.CYK.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.CourseOfValues
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Tactic.PolyTime

/-!
# The Cocke–Younger–Kasami algorithm in polynomial time

For a fixed grammar `G` in Chomsky normal form, the membership test
`Cslib.Algorithms.Lean.CYK.cyk G` is computable in polynomial time in the encoded input length on a
deterministic multi-tape Turing machine, for words encoded letter by letter with `encList encT`.
This is the running-time claim in the proof of [Sipser, Theorem 7.16, §7.2, pp.
290–291][Sipser2013]; the word-RAM bound, where the grammar is part of the input, is in
`CslibFrontier.Algorithms.WordRAM.CYK`.

Since `G` is fixed, a table cell is one of finitely many lists, and combining two cells through all
rules is a function on a finite type, which a machine reads off its state table. The machine
stores the table as a list of rows, one for each subword length, and computes the row for length `l`
from the previous rows by `Cslib.ForMathlib.List.courseOfValues`: for each start position it folds
over the split points, looking up two cells for each. The table has polynomial size because the
cells have bounded size.

## Main results

* `Cslib.Algorithms.Lean.CYK.computableInPolyTime_cyk`: CYK for a fixed grammar runs in polynomial
  time in the encoded input length.

## References

* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

namespace Cslib.Algorithms.Lean.CYK

open ChomskyNormalFormGrammar ChomskyNormalFormRule
open Turing.MultiTapeTM

variable {T : Type} [DecidableEq T] (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT]

/-! ### Cells of a fixed grammar range over a finite type -/

/-- The possible contents of a table cell: lists without repetitions of left-hand sides of rules.
For a fixed grammar there are finitely many. -/
private abbrev Cell := {L : List G.NT // L.Nodup ∧ ∀ A ∈ L, ∃ r ∈ G.rules, r.input = A}

private instance : Finite (Cell G) := by
  refine Set.Finite.to_subtype
    (s := {L : List G.NT | L.Nodup ∧ ∀ A ∈ L, ∃ r ∈ G.rules, r.input = A})
    (((G.rules.map input).sublists.flatMap List.permutations).finite_toSet.subset fun L hL => ?_)
  obtain ⟨L', hperm, hsub⟩ := hL.1.subperm (l₂ := G.rules.map input) fun A hA =>
    let ⟨r, hr, h⟩ := hL.2 A hA
    h ▸ List.mem_map_of_mem hr
  exact List.mem_flatMap.mpr ⟨L', List.mem_sublists.mpr hsub, List.mem_permutations.mpr hperm.symm⟩

/-- The cell without nonterminals. -/
private def emptyCell : Cell G := ⟨[], List.nodup_nil, by simp⟩

/-- `scan` on cells, for a match function that only returns left-hand sides of rules. -/
private def scanCell (f : ChomskyNormalFormRule T G.NT → Option G.NT)
    (hf : ∀ r A, f r = some A → r.input = A) (acc : Cell G) : Cell G :=
  ⟨scan G f acc.val, nodup_scan acc.property.left,
    fun A hA => (mem_scan.mp hA).elim (acc.property.right A)
    fun ⟨r, hr, h⟩ => ⟨r, hr, hf r A h⟩⟩

/-- The cell of a single letter. -/
private def leafC (x : Option T) : Cell G :=
  scanCell G (leafMatch G x) (by rintro (_ | _) A <;> simp +contextual [leafMatch, input])
    (emptyCell G)

/-- Add to `acc` the left-hand sides of the rules `A → B C` with `B` in `L` and `C` in `R`. -/
private def nodeC (L R acc : Cell G) : Cell G :=
  scanCell G (nodeMatch G L.val R.val)
    (by rintro (_ | _) A <;> simp +contextual [nodeMatch, input]) acc

/-! ### The table as a list of rows -/

/-- Read the cell `(i, l)` from the list of rows, indexed by subword length. -/
private def readRows (rows : List (List (Cell G))) (i l : ℕ) : Cell G :=
  (rows.getD l []).getD i (emptyCell G)

/-- The cell at start position `i` of the next row. -/
private def nextCell (w : List T) (rows : List (List (Cell G))) (i : ℕ) : Cell G :=
  if rows.length = 1 then leafC G w[i]? else
    (List.range (rows.length - 1)).foldl (fun acc k =>
      nodeC G (readRows G rows i (k + 1)) (readRows G rows (i + k + 1) (rows.length - k - 1)) acc)
      (emptyCell G)

/-- The next row. -/
private def nextRow (w : List T) (rows : List (List (Cell G))) : List (Cell G) :=
  (List.range (w.length + 1)).map (nextCell G w rows)

open Cslib.ForMathlib.List (courseOfValues courseOfValuesVal)

variable {G}

private theorem nextCell_val (w : List T) (rows : List (List (Cell G))) (i : ℕ) :
    (nextCell G w rows i).val = cell G w (fun i l => (readRows G rows i l).val) i rows.length := by
  unfold nextCell cell
  split_ifs
  · rfl
  · exact (List.foldl_hom Subtype.val fun _ _ => rfl).symm

private theorem cell_congr {w : List T} {tbl tbl' : Table G} {i l : ℕ}
    (h : ∀ k < l - 1, tbl i (k + 1) = tbl' i (k + 1) ∧
      tbl (i + k + 1) (l - k - 1) = tbl' (i + k + 1) (l - k - 1)) :
    cell G w tbl i l = cell G w tbl' i l := by
  unfold cell nodeCell
  split_ifs
  · rfl
  · exact List.foldl_ext _ _ _ fun acc k hk => by
      rw [(h k (List.mem_range.mp hk)).1, (h k (List.mem_range.mp hk)).2]

/-- The rows computed by course-of-values recursion agree with the CYK table. -/
private theorem readRows_courseOfValues (w : List T) {n l i : ℕ} (hl : 0 < l) (hln : l < n)
    (hi : i + l ≤ w.length) :
    (readRows G (courseOfValues (nextRow G w) n) i l).val = table G w w.length i l := by
  induction l using Nat.strong_induction_on generalizing i n with
  | _ l ih =>
    have hrow : readRows G (courseOfValues (nextRow G w) n) i l =
        nextCell G w (courseOfValues (nextRow G w) l) i := by
      rw [readRows, Cslib.ForMathlib.List.getD_courseOfValues _ _ hln, courseOfValuesVal, nextRow]
      simp [List.getElem?_range (show i < w.length + 1 by omega)]
    obtain ⟨l, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    rw [hrow, nextCell_val, Cslib.ForMathlib.List.length_courseOfValues,
      table_eq_of_le (by omega : l + 1 ≤ w.length), table, level_apply, ite_eq_left ⟨rfl, hi⟩]
    refine cell_congr fun k hk => ⟨?_, ?_⟩
    · rw [ih (k + 1) (by omega) (by omega) (by omega) (by omega),
        table_eq_of_le (by omega : k + 1 ≤ w.length), table_eq_of_le (by omega : k + 1 ≤ l)]
    · rw [ih _ (by omega) (by omega) (by omega) (by omega),
        table_eq_of_le (by omega : l + 1 - k - 1 ≤ w.length),
        table_eq_of_le (by omega : l + 1 - k - 1 ≤ l)]

private theorem cyk_eq (w : List T) :
    cyk G w = if w = [] then G.nilRule else decide (G.initial ∈
      (readRows G (courseOfValues (nextRow G w) (w.length + 1)) 0 w.length).val) := by
  unfold cyk
  split_ifs with hw
  · rfl
  · rw [readRows_courseOfValues w (List.length_pos_of_ne_nil hw) (by omega) (by omega)]

/-! ### Machine certificates -/

/-- A function that is constant outside a finite list is computable in polynomial time. -/
private theorem computableInPolyTime_of_eq_off_list {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} (f : α → β) (b : β) (S : List α)
    (h : ∀ a ∉ S, f a = b) : ComputableInPolyTime f encA encB := by
  classical
  have key : ComputableInPolyTime (fun a => if a ∈ S then f a else b) encA encB := by
    clear h
    induction S with
    | nil => simpa using ComputableInPolyTime.const b
    | cons s S ih =>
      have hs : ComputableInPolyTime (fun a => decide (a = s)) encA encBool := by fun_prop
      refine (hs.ite' (ComputableInPolyTime.const (f s)) ih).of_enc_eq fun a => congrArg encB ?_
      by_cases ha : a = s <;> simp [ha]
  refine key.of_enc_eq fun a => congrArg encB ?_
  split_ifs with ha
  exacts [rfl, h a ha]

/-- The encodings of the elements of a finite type have bounded length. -/
private theorem exists_length_enc_le {α : Type} [Finite α] (enc : α ↪ List Bool) :
    ∃ c, ∀ a, (enc a).length ≤ c :=
  let ⟨c, hc⟩ := (Set.finite_range fun a => (enc a).length).bddAbove
  ⟨c, fun a => hc (Set.mem_range_self a)⟩

variable {encT : T ↪ List Bool}

private theorem computableInPolyTime_leafC (encC : Cell G ↪ List Bool) :
    ComputableInPolyTime (leafC G) (encSilentOption encT) encC := by
  refine computableInPolyTime_of_eq_off_list _ (emptyCell G)
    (none :: G.rules.flatMap fun | leaf _ a => [some a] | node .. => []) fun x hx => ?_
  refine Subtype.ext (List.eq_nil_iff_forall_not_mem.mpr fun A hA => hx ?_)
  obtain h | ⟨r, hr, h⟩ := mem_scan.mp hA
  · cases h
  · cases r with
    | node => cases h
    | leaf B a =>
      obtain ⟨rfl, -⟩ := Option.ite_none_right_eq_some.mp h
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, hr, List.mem_singleton_self _⟩)

omit [DecidableEq T] [DecidableEq G.NT] in
private theorem computableInPolyTime_readRows {γ : Type} {encIn : γ ↪ List Bool}
    {encC : Cell G ↪ List Bool}
    {rows : γ → List (List (Cell G))} {i l : γ → ℕ}
    (hrows : ComputableInPolyTime rows encIn (encList (encList encC)))
    (hi : ComputableInPolyTime i encIn encUnary) (hl : ComputableInPolyTime l encIn encUnary) :
    ComputableInPolyTime (fun x => readRows G (rows x) (i x) (l x)) encIn encC :=
  (hrows.listGetDWithInput hl []).listGetDWithInput hi (emptyCell G)

private theorem computableInPolyTime_nextCell {γ : Type} {encIn : γ ↪ List Bool}
    {encC : Cell G ↪ List Bool} {w : γ → List T} {rows : γ → List (List (Cell G))} {i : γ → ℕ}
    (hw : ComputableInPolyTime w encIn (encList encT))
    (hrows : ComputableInPolyTime rows encIn (encList (encList encC)))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => nextCell G (w x) (rows x) (i x)) encIn encC := by
  obtain ⟨c, hc⟩ := exists_length_enc_le encC
  have hone : ComputableInPolyTime (fun x => decide ((rows x).length = 1)) encIn encBool := by
    fun_prop
  have hsplits : ComputableInPolyTime (fun x => List.range ((rows x).length - 1)) encIn
      (encList encUnary) := by fun_prop
  have hnode : ComputableInPolyTime (fun q : (Cell G × Cell G) × Cell G => nodeC G q.1.1 q.1.2 q.2)
      (encProd (encProd encC encC) encC) encC := .of_finite _
  have hfold : ComputableInPolyTime (fun x => (List.range ((rows x).length - 1)).foldl
      (fun acc k => nodeC G (readRows G (rows x) (i x) (k + 1))
        (readRows G (rows x) (i x + k + 1) ((rows x).length - k - 1)) acc) (emptyCell G))
      encIn encC := by
    refine .foldlWith_inv (encA := encUnary) .id' hsplits (.const _) (hnode.comp (.prod (.prod
      (computableInPolyTime_readRows ?_ ?_ ?_) (computableInPolyTime_readRows ?_ ?_ ?_)) ?_))
      (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (.const c)
      (fun _ acc _ => hc acc) <;> fun_prop
  have hleaf : ComputableInPolyTime (fun x => leafC G (w x)[i x]?) encIn encC :=
    (computableInPolyTime_leafC (encT := encT) encC).comp (hw.getElem? hi)
  refine (hone.ite' hleaf hfold).of_enc_eq fun x => congrArg encC ?_
  simp only [nextCell, decide_eq_true_eq]

private theorem computableInPolyTime_rows (encC : Cell G ↪ List Bool) :
    ComputableInPolyTime (fun w : List T => courseOfValues (nextRow G w) (w.length + 1))
      (encList encT) (encList (encList encC)) := by
  obtain ⟨c, hc⟩ := exists_length_enc_le encC
  have hcount : ComputableInPolyTime (fun w : List T => w.length + 1) (encList encT) encUnary := by
    fun_prop
  refine .courseOfValuesWithInput (elemBound := fun w => (w.length + 1) * (2 * c + 1)) hcount
    (.mapWithInput (by fun_prop) (computableInPolyTime_nextCell (by fun_prop) (by fun_prop)
      (by fun_prop))) (hcount.polyBounded.mul (.const _)) fun w n _ =>
      length_encList_le_mul _ (by simp [courseOfValuesVal, nextRow]) fun C _ => hc C

/-- **CYK runs in polynomial time**: for a fixed grammar `G` in Chomsky normal form and any letter
encoding `encT : T ↪ List Bool`, the membership test `cyk G` is computable by a multi-tape Turing
machine in time polynomial in the encoded input length `(encList encT w).length`
[Sipser, Theorem 7.16, §7.2, pp. 290–291][Sipser2013]. -/
theorem computableInPolyTime_cyk (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT]
    (encT : T ↪ List Bool) : ComputableInPolyTime (cyk G) (encList encT) encBool := by
  obtain ⟨e⟩ := nonempty_embedding_nat (Cell G)
  have hrows := computableInPolyTime_rows (G := G) (encT := encT) (e.trans encNat)
  have hlast := (ComputableInPolyTime.of_finite (encOut := encBool)
    fun C : Cell G => decide (G.initial ∈ C.val)).comp
      (computableInPolyTime_readRows hrows (.const 0) (ComputableInPolyTime.length_list encT))
  refine (ComputableInPolyTime.ite' (c := fun w : List T => decide (w = [])) (by fun_prop)
    (.const G.nilRule) hlast).of_enc_eq fun w => congrArg encBool ?_
  simp [cyk_eq]

end Cslib.Algorithms.Lean.CYK
