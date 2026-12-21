/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPlacementInputs
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnerQuery
import CslibFrontier.Foundations.Data.BitString.ZModTwo.Binary
import Mathlib.Algebra.CharP.Two

/-!
# Reading forbidden tag words from the directed graph

Each outgoing arc stores its destination base and flat lane displacement.
An incoming slot indexes the same arrays by its inverse dart number. The
tag comparisons use those displacements and the offsets of earlier neighbors.
A fixed numbering lists every unary and binary comparison, including repeats.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows

open BitString (zmodEquivFin val_zmodEquivFin_zero val_zmodEquivFin_add)
open ShrinkVertexStep PlacementTable

/-- Addresses shared with the owner pass, together with the inverse dart array. -/
structure Arrays extends Tables where
  /-- Base address of the inverse permutation, in target-slot order. -/
  inverse : ℕ

/-- Static input rows for the entire sweep. The offset array is filled in base order. -/
structure Graph {n j r : ℕ} (A : Level n (2 ^ j) (shrinkBits j r)) (T : Arrays)
    (mem : ℕ → ℕ) : Prop where
  /-- Destination base of each outgoing dart. -/
  target (v : Fin n) (i : Fin (2 ^ j)) :
    mem (T.targets + (v.val * 2 ^ j + i.val)) = (A.base (v, i)).1.val
  /-- Lane displacement of each outgoing dart. -/
  shift (v : Fin n) (i : Fin (2 ^ j)) :
    mem (T.shifts + (v.val * 2 ^ j + i.val)) = (BitString.equivFin _ (A.shift (v, i))).val
  /-- Source dart at each incoming slot. -/
  inverse (v : Fin n) (i : Fin (2 ^ j)) :
    let src := A.base.symm (v, i)
    mem (T.inverse + (v.val * 2 ^ j + i.val)) = src.1.val * 2 ^ j + src.2.val

/-- An outgoing dart or inverse slot lies below any limit covering its entire array. -/
theorem arcAddress_lt {n d base limit : ℕ} (bound : base + n * d ≤ limit)
    (v : Fin n) (i : Fin d) : base + (v.val * d + i.val) < limit := by
  apply lt_of_lt_of_le _ bound
  rw [Nat.mul_comm v.val]
  exact Nat.add_lt_add_left (Nat.mul_add_lt_mul_of_lt_of_lt v.isLt i.isLt) _

/-- Graph rows survive changes beyond all three arc tables. -/
theorem Graph.of_agree {n j r base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)} {T : Arrays}
    {mem mem' : ℕ → ℕ} (frame : ∀ z < base, mem' z = mem z)
    (targets : T.targets + n * 2 ^ j ≤ base) (inverse : T.inverse + n * 2 ^ j ≤ base)
    (shifts : T.shifts + n * 2 ^ j ≤ base) (graph : Graph A T mem) : Graph A T mem' := by
  constructor <;> intro v i
  · rw [frame _ (arcAddress_lt targets v i)]
    exact graph.target v i
  · rw [frame _ (arcAddress_lt shifts v i)]
    exact graph.shift v i
  · rw [frame _ (arcAddress_lt inverse v i)]
    exact graph.inverse v i

/-- The two directed orientations, and all unary or binary local-index choices. -/
abbrev Entry (d : ℕ) := (Fin d ⊕ Fin d) × (Fin (d + 1) ⊕ Fin (d + 1) × Fin (d + 1))

/-- Number of candidate words per base, with their multiplicities. -/
abbrev length (d : ℕ) := (d + d) * ((d + 1) + (d + 1) * (d + 1))

/-- Base-independent physical ordering of all candidate words. -/
def numbering (d : ℕ) : Entry d ≃ Fin (length d) :=
  (finSumFinEquiv.prodCongr
    (((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv)).trans finProdFinEquiv

/-- The displacement of one arc in the outgoing array. -/
def shiftWord (T : Arrays) (j : ℕ) (mem : ℕ → ℕ) (arc : ℕ) : ℕ :=
  window (mem (T.shifts + arc)) (2 * 2 ^ j + 1 + j) (tagBits (2 ^ j))

/-- A local choice is either the zero shift or the shift of an outgoing slot. -/
def localWord (T : Arrays) (j : ℕ) (mem : ℕ → ℕ) (v : ℕ) : Fin (2 ^ j + 1) → ℕ :=
  Fin.cases 0 fun a => shiftWord T j mem (v * 2 ^ j + a.val)

/-- Read the outgoing dart and adjacent base using only the numbered graph arrays. -/
def arcWord (T : Arrays) (j : ℕ) (mem : ℕ → ℕ) (v : ℕ) :
    Fin (2 ^ j) ⊕ Fin (2 ^ j) → ℕ × ℕ
  | .inl i =>
    let q := v * 2 ^ j + i.val
    (q, mem (T.targets + q))
  | .inr i =>
    let q := mem (T.inverse + (v * 2 ^ j + i.val))
    (q, q / 2 ^ j)

/-- One forbidden word computed directly from the arc and earlier offset arrays. -/
def entryWord (T : Arrays) (j : ℕ) (mem : ℕ → ℕ) (v : ℕ) (e : Entry (2 ^ j)) : ℕ :=
  let (q, u) := arcWord T j mem v e.1
  let arc := shiftWord T j mem q
  match e.2 with
  | .inl a => arc ^^^ localWord T j mem v a
  | .inr (a, b) =>
    ((arc ^^^ localWord T j mem v a) ^^^ localWord T j mem u b) ^^^
      (if u < v then mem (T.offsets + u) else 0)

variable {n j r : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {T : Arrays} {mem : ℕ → ℕ}

/-- Local word reads recover the selected local shift. -/
theorem local_eq (graph : Graph A T mem) (v : Fin n) (a : Fin (2 ^ j + 1)) :
    localWord T j mem v.val a = (zmodEquivFin _ (localShift A.tagShift v a)).val := by
  refine Fin.cases ?_ (fun i => ?_) a
  · exact (val_zmodEquivFin_zero _).symm
  · change window (mem (T.shifts + (v.val * 2 ^ j + i.val))) _ _ = _
    rw [graph.shift]
    exact (tagShift_word (A := A) (v, i)).symm

/-- The indexed dart recovers both the incident displacement and its neighboring base. -/
theorem arc_eq (graph : Graph A T mem) (v : Fin n) (i : Fin (2 ^ j) ⊕ Fin (2 ^ j)) :
    let e := arcWord T j mem v.val i
    shiftWord T j mem e.1 = (zmodEquivFin _ (incidenceShift A.base A.tagShift (v, i))).val ∧
      e.2 = ((incidences A.base).neighbor v i).val := by
  cases i with
  | inl i =>
    refine ⟨?_, graph.target v i⟩
    dsimp only [arcWord, shiftWord]
    rw [graph.shift]
    exact (tagShift_word (A := A) (v, i)).symm
  | inr i =>
    dsimp only [arcWord]
    rw [graph.inverse]
    let src := A.base.symm (v, i)
    refine ⟨?_, ?_⟩
    · change window (mem (T.shifts + (src.1.val * 2 ^ j + src.2.val))) _ _ = _
      rw [graph.shift]
      exact (tagShift_word (A := A) src).symm
    · change (src.1.val * 2 ^ j + src.2.val) / 2 ^ j = src.1.val
      rw [Nat.mul_comm src.1.val, Nat.mul_add_div (Nat.two_pow_pos j),
        Nat.div_eq_of_lt src.2.isLt, Nat.add_zero]

/-- For any offset assignment, the row enumerates exactly the forbidden set at this vertex.
Only earlier offsets must be stored. Later cells and the current cell may still be dirty. -/
theorem mem_iff (offset : Fin n → Fin (tagBits (2 ^ j)) → ZMod 2)
    (graph : Graph A T mem) (v : Fin n)
    (earlier : ∀ u : Fin n, u < v → mem (T.offsets + u.val) =
      (zmodEquivFin _ (offset u)).val) (t : Fin (tagBits (2 ^ j)) → ZMod 2) :
    let before := fun u => if u < v then offset u else 0
    t ∈ tagForbidden (incidences A.base) (incidenceShift A.base A.tagShift) (localShift A.tagShift)
      v before ↔ ∃ h : Fin (length (2 ^ j)),
        entryWord T j mem v.val ((numbering _).symm h) = (zmodEquivFin _ t).val := by
  intro before
  let G := incidences A.base
  have neg (x : Fin (tagBits (2 ^ j)) → ZMod 2) : -x = x := funext fun i => CharTwo.neg_eq (x i)
  simp only [tagForbidden, Finset.mem_image, Finset.mem_univ, true_and]
  apply (numbering _).exists_congr
  intro e
  rw [Equiv.symm_apply_apply, ← (zmodEquivFin _).apply_eq_iff_eq, ← Fin.val_inj]
  apply iff_of_eq
  apply congrArg (· = (zmodEquivFin _ t).val)
  symm
  obtain ⟨i, a | ⟨a, b⟩⟩ := e
  · obtain ⟨arc, _⟩ := arc_eq graph v i
    simp only [entryWord, val_zmodEquivFin_add, arc, local_eq graph]
  · obtain ⟨arc, neighbor⟩ := arc_eq graph v i
    let u := G.neighbor v i
    have prior : (if u.val < v.val then mem (T.offsets + u.val) else 0) =
        (zmodEquivFin _ (before u)).val := by
      by_cases h : u < v
      · simpa only [before, ite_eq_left h,
        ite_eq_left (show u.val < v.val from h)] using earlier u h
      · simp only [before, ite_eq_right h,
        ite_eq_right (show ¬u.val < v.val from h), val_zmodEquivFin_zero]
    simp only [entryWord, sub_eq_add_neg, neg, val_zmodEquivFin_add, arc, neighbor,
      local_eq graph]
    exact congrArg (fun z => _ ^^^ z) prior

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows
