/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.Unification.RoundMachine
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.IndexedArrayTyping
import CslibFrontier.Computability.PRAM.BlockWrite
import Mathlib.Tactic.FinCases
import CslibFrontier.Tactic.Fits

/-!
# From STLC constraint rows to a fixed-size Huet table

Every row has two request slots and two child slots. An equality disables its
child slots by storing the table length as their ordinal. An arrow uses ordinals
zero and one. The original row numbering therefore gives both the addresses of
the output ports and the offsets used by the solver. The graph columns and both
initial edge columns are written in one stage from the same constraint snapshot.

## Main results

`materialize_spec` constructs the packed graph and initial edge columns in at
most eight steps. For `n` rows the bound uses `materializedWords n = 16 * n`
lanes, `1 + 112 * n` work and `32 * n` local words.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph

open FirstOrder TermRewriting TermRewriting.RankedTermGraph.Parallel
open PRAM
open PRAM.ChildRequests (Inputs)
open WordRAM (Fits)

variable {Base : Type*} {n P M w : ℕ}

/-- The helper of an arrow equation is the only constructor introduced by that row. -/
@[expose] def tag (rows : Fin n → ScopedRow n) (v : Fin (3 * n)) : ℕ :=
  match (vertexEquiv n).symm v with
  | .inl _ => 0
  | .inr i => ((rows i).constraint i).field 0

/-- Each helper owns two consecutive slots at its original row number. -/
@[expose] def start (v : Fin (3 * n)) : ℕ :=
  match (vertexEquiv n).symm v with
  | .inl _ => 0
  | .inr i => 2 * i.val

@[simp] theorem tag_port (rows : Fin n → ScopedRow n) (p : Fin (2 * n)) :
    tag rows (port p) = 0 := by simp [tag, port]

@[simp] theorem tag_helper (rows : Fin n → ScopedRow n) (i : Fin n) :
    tag rows (helper i) = ((rows i).constraint i).field 0 := by simp [tag, helper]

@[simp] theorem start_helper (i : Fin n) : start (helper i) = 2 * i.val := by
  simp [start, helper]

theorem tag_eq_zero_iff (rows : Fin n → ScopedRow n) (i : Fin (3 * n)) :
    tag rows i = 0 ↔ (graph Base rows).node i = .var := by
  obtain ⟨p | j, rfl⟩ := (vertexEquiv n).surjective i
  · exact iff_of_true (tag_port rows p) (node_port rows p)
  · change tag rows (helper j) = 0 ↔ (graph Base rows).node (helper j) = .var
    rw [tag_helper, node_helper]
    cases (rows j).constraint j <;> simp [TypeConstraint.field]

private def childColumn (i : Fin 2) : Fin 4 := ⟨2 + i.val, by omega⟩

-- Both fields hold valid ports even on equality rows, where the second is zero.
private def child (equation : TypeConstraint (Fin (2 * n))) (i : Fin n) (k : Fin 2) :
    Fin (3 * n) :=
  ⟨equation.field (childColumn k), by
    have := i.isLt
    cases equation <;> fin_cases k <;> simp [TypeConstraint.field, childColumn] <;> omega⟩

private def ordinal (equation : TypeConstraint (Fin (2 * n))) (k : Fin 2) : ℕ :=
  if equation.field 0 = 0 then 2 * n else k.val

/-- The logical input of the request kernel, with the current labels and anchors. -/
def packedInputs (rows : Fin n → ScopedRow n)
    (label : Fin (3 * n) → Fin (3 * n)) (anchor : Fin (3 * n) → ℕ) :
    Inputs (3 * n) (2 * n) where
  label := label
  anchor := anchor
  start := start
  owner j := helper ((requestEquiv n).symm j).1
  ordinal j :=
    let (i, k) := (requestEquiv n).symm j
    ordinal ((rows i).constraint i) k
  child j :=
    let (i, k) := (requestEquiv n).symm j
    child ((rows i).constraint i) i k

private theorem arrow_child (i : Fin n) (l a b : Fin (2 * n)) (k : Fin 2) :
    child (.arrow l a b) i k = Fin.cases (port a) (fun _ => port b) k := by
  fin_cases k <;> rfl

/-- The active slots are exactly the arguments of all arrow constructors. -/
theorem packed (rows : Fin n → ScopedRow n)
    (label : Fin (3 * n) → Fin (3 * n)) (anchor : Fin (3 * n) → ℕ) :
    Packed (graph Base rows) (packedInputs rows label anchor) where
  slot := by
    intro v arity symbol children hv k
    obtain ⟨p | i, rfl⟩ := (vertexEquiv n).surjective v
    · change (graph Base rows).node (port p) = .app symbol children at hv
      rw [node_port] at hv
      cases hv
    · change (graph Base rows).node (helper i) = .app symbol children at hv
      rw [node_helper] at hv
      cases he : (rows i).constraint i with
      | same => rw [he] at hv; cases hv
      | arrow lhs a b =>
        rw [he] at hv
        cases hv
        refine ⟨requestEquiv n (i, k), ?_⟩
        simp only [packedInputs, requestEquiv_val, Equiv.symm_apply_apply, he, arrow_child,
          show (vertexEquiv n) (.inr i) = helper i from rfl, start_helper, Nat.mul_comm i.val 2]
        exact ⟨trivial, trivial, rfl, trivial⟩
  argument := by
    intro j active
    obtain ⟨⟨i, k⟩, rfl⟩ := (requestEquiv n).surjective j
    simp only [ChildRequests.Inputs.Active, packedInputs, requestEquiv_val,
      Equiv.symm_apply_apply, start_helper] at active ⊢
    cases he : (rows i).constraint i with
    | same =>
      rw [he] at active
      exact (Nat.lt_irrefl _ active).elim
    | arrow lhs a b =>
      refine ⟨2, TypeSymbol.arrow, Fin.cases (port a) (fun _ => port b), k, ?_, ?_, rfl,
        arrow_child i lhs a b k⟩
      · rw [node_helper, he]
      · rw [Nat.mul_comm]

/-- The two vertex columns, three child columns and two initial edge columns. -/
abbrev materializedWords (n : ℕ) := 2 * (3 * n) + 5 * (2 * n)

private abbrev Field (n : ℕ) := (Fin 2 × Fin (3 * n)) ⊕ (Fin 5 × Fin (2 * n))

private def fields (n : ℕ) : Field n ≃ Fin (materializedWords n) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

private def fieldWord (rows : Fin n → ScopedRow n) : Field n → ℕ
  | .inl (col, v) => if col = 0 then tag rows v else start v
  | .inr (col, j) =>
    let input := packedInputs rows id (fun _ => 0)
    match col.val with
    | 0 => (input.owner j).val
    | 1 => input.ordinal j
    | 2 => (input.child j).val
    | 3 => (requestAt rows j).1.val
    | _ => (requestAt rows j).2.val

private def fieldCode (compiler : CompilerLayout n M) : Field n → Expr
  | .inl (col, v) =>
    if col = 0 then
      match (vertexEquiv n).symm v with
      | .inl _ => .literal 0
      | .inr i => .readAt (compiler.outputCell i 0)
    else .literal (start v)
  | .inr (col, j) =>
    let (i, k) := (requestEquiv n).symm j
    let read (c : Fin 4) := Expr.readAt (compiler.outputCell i c)
    let own := Expr.literal (helper i).val
    match col.val with
    | 0 => own
    | 1 => .select (read 0) (.literal k.val) (.literal (2 * n))
    | 2 => read (childColumn k)
    | 3 => if k = 0 then own else .select (read 0) own (read 1)
    | _ => if k = 0 then read 1 else .select (read 0) own (read 2)

private theorem requestLeft (rows : Fin n → ScopedRow n) (i : Fin n) (k : Fin 2) :
    ((request rows i k).1).val =
      if k = 0 then (helper i).val else
      if ((rows i).constraint i).field 0 = 0 then ((rows i).constraint i).field 1
      else (helper i).val := by
  unfold request
  cases (rows i).constraint i <;> fin_cases k <;> rfl

private theorem requestRight (rows : Fin n → ScopedRow n) (i : Fin n) (k : Fin 2) :
    ((request rows i k).2).val =
      if k = 0 then ((rows i).constraint i).field 1 else
      if ((rows i).constraint i).field 0 = 0 then ((rows i).constraint i).field 2
      else (helper i).val := by
  unfold request
  cases (rows i).constraint i <;> fin_cases k <;> rfl

variable {compiler : CompilerLayout n M} {rows : Fin n → ScopedRow n} {mem : Memory M w}

private theorem field_eval (emits : compiler.Emits mem rows)
    (width : M ≤ 2 ^ w) (f : Field n) :
    Evaluates mem (fieldCode compiler f) (fieldWord rows f) 5 1 := by
  have space := compiler.outputFits
  have read (i : Fin n) (c : Fin 4) :
      Evaluates mem (.readAt (compiler.outputCell i c)) (((rows i).constraint i).field c) 2 1 := by
    rw [← emits]
    exact Evaluates.readAt mem _ (Fin.val_lt_of_le _ width)
  rcases f with ⟨col, v⟩ | ⟨col, j⟩
  · simp only [fieldCode, fieldWord, tag]
    by_cases h : col = 0
    · simp only [h, ↓reduceIte]
      cases (vertexEquiv n).symm v with
      | inl => exact (Evaluates.literal mem (WordRAM.fits_zero w)).mono (by decide) le_rfl
      | inr i => exact (read i 0).mono (by decide) le_rfl
    · simp only [h, ↓reduceIte]
      have startFits : Fits w (start v) := by
        unfold start
        split <;> fits
      exact (Evaluates.literal mem startFits).mono (by decide) le_rfl
  · obtain ⟨⟨i, k⟩, rfl⟩ := (requestEquiv n).surjective j
    have idFits : Fits w (helper i).val := by fits [(helper i).isLt]
    have own := (Evaluates.literal mem idFits).mono (show 1 ≤ 2 by decide) le_rfl
    simp only [fieldCode, fieldWord, packedInputs, requestAt, Equiv.symm_apply_apply]
    fin_cases col
    · exact own.mono (by decide) le_rfl
    · apply Evaluates.select (t₂ := 2) (r₂ := 1) (read i 0)
      unfold ordinal
      have := i.isLt
      split <;> exact (Evaluates.literal mem (by fits)).mono (by decide) le_rfl
    · exact (read i (childColumn k)).mono (by decide) le_rfl
    · change Evaluates mem (if k = 0 then _ else _) (request rows i k).1.val 5 1
      rw [requestLeft]
      split
      · exact own.mono (by decide) le_rfl
      · apply Evaluates.select (t₂ := 2) (r₂ := 1) (read i 0)
        split
        · exact read i 1
        · exact own
    · change Evaluates mem (if k = 0 then _ else _) (request rows i k).2.val 5 1
      rw [requestRight]
      split
      · exact (read i 1).mono (by decide) le_rfl
      · apply Evaluates.select (t₂ := 2) (r₂ := 1) (read i 0)
        split
        · exact read i 2
        · exact own

@[simp] theorem packedInputs_label (rows : Fin n → ScopedRow n) (label anchor) :
    (packedInputs rows label anchor).label = label := by simp [packedInputs]

/-- The contiguous output region, ending just before the edge flags. -/
@[expose] def materializedBlock (layout : RoundLayout (3 * n) (2 * n) M) :
    Block (materializedWords n) M :=
  ⟨layout.graph.base + 2 * (3 * n), by
    have := layout.graph.capacity
    unfold materializedWords
    omega⟩

/-- Each lane computes one field of one vertex or slot. -/
def materialize (layout : RoundLayout (3 * n) (2 * n) M)
    (compiler : CompilerLayout n M) : Program P :=
  .stage ((materializedBlock layout).write fun i => fieldCode compiler ((fields n).symm i))

/-- All columns needed for initial labeling and for later requests. -/
structure Materialized (layout : RoundLayout (3 * n) (2 * n) M)
    (rows : Fin n → ScopedRow n) (mem : Memory M w) : Prop where
  /-- All five static columns agree independently of the current partition. -/
  data : ∀ label anchor, layout.StaticReads (packedInputs rows label anchor) (tag rows) mem
  /-- The list of pairs initially assigned to the same component. -/
  edges : ∀ j, (mem (layout.graph.components.left.cell j)).val = (requestAt rows j).1.val ∧
    (mem (layout.graph.components.right.cell j)).val = (requestAt rows j).2.val

private theorem materialized_of_fields (layout : RoundLayout (3 * n) (2 * n) M)
    (stored : ∀ f, (mem ((materializedBlock layout).cell (fields n f))).val = fieldWord rows f) :
    Materialized layout rows mem := by
  have vertex (c : Fin 2) (v : Fin (3 * n)) (a : Fin M)
      (eq : a.val = layout.graph.base + 2 * (3 * n) + (v.val + 3 * n * c.val)) :
      (mem a).val = fieldWord rows (.inl (c, v)) := by
    rw [← stored]
    exact congrArg (fun b => (mem b).val) (Fin.ext eq)
  have slot (c : Fin 5) (j : Fin (2 * n)) (a : Fin M)
      (eq : a.val = layout.graph.base + 2 * (3 * n) + (2 * (3 * n) + (j.val + 2 * n * c.val))) :
      (mem a).val = fieldWord rows (.inr (c, j)) := by
    rw [← stored]
    exact congrArg (fun b => (mem b).val) (Fin.ext eq)
  constructor
  · intro label anchor
    refine ⟨fun v => vertex 0 v _ ?_, fun v => vertex 1 v _ ?_, fun j => slot 0 j _ ?_,
      fun j => slot 1 j _ ?_, fun j => slot 2 j _ ?_⟩
    all_goals
      simp [ChildRequests.Layout.tag, ChildRequests.Layout.start, ChildRequests.Layout.owner,
        ChildRequests.Layout.ordinal, ChildRequests.Layout.child]
    all_goals omega
  · intro j
    refine ⟨slot 3 j _ ?_, slot 4 j _ ?_⟩ <;>
      simp [ChildRequests.Layout.components, Block.cell] <;> omega

/-- One snapshot suffices, even if some output cells are reused compiler cells. -/
theorem materialize_spec (layout : RoundLayout (3 * n) (2 * n) M)
    (lanes : materializedWords n ≤ P) (width : M ≤ 2 ^ w) (emits : compiler.Emits mem rows)
    (rule : WriteRule) :
    (materialize layout compiler : Program P).FramedSpec rule mem
      (Set.range (materializedBlock layout).cell)
      ⟨8, 1 + materializedWords n * 7, M + materializedWords n * 2⟩ (Materialized layout rows) := by
  refine (Block.write_spec (materializedBlock layout) lanes
    (fun _ => Fin.val_lt_of_le _ width)
    (fun i => field_eval emits width ((fields n).symm i)) rule).map ?_
  intro m stored
  apply materialized_of_fields
  intro f
  rw [stored, Equiv.symm_apply_apply]

end Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph
