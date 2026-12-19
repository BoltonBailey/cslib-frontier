/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PointerMachine.Assemble
public import CslibFrontier.Computability.PointerMachine.Blocks
public import CslibFrontier.Computability.WordRAM.PointerMachine.Representation
public import CslibFrontier.DataStructure.AVLTree.PointerMachine.Structured.Dictionary
import CslibFrontier.Tactic.FinsetCard

/-! # Concrete word-RAM operation routines

Memory operations call the verified linked AVL dictionary. Scalar operations use the source
arithmetic basis directly. Register zero carries an address as scalar data, never as a heap
pointer. Each routine halts locally, so the compiler can relocate it to a continuation.
-/

public section
namespace Cslib.WordRAM.PointerMachine
open Cslib.DataStructure
open Cslib.PointerMachine (sequence)
variable {w r : ℕ}

/-- A halting pointer-machine routine for each standard word-RAM data operation. -/
@[expose] def operation (o : Op .standard r) :
    List (Cslib.PointerMachine.Instr (model w) (layout r)) :=
  match o with
  | .load d a => sequence [.moveData 0 (register a), .halt]
      (sequence (AVLTree.PointerMachine.Dictionary.Structured.read (M := model w)
          (.constant 0) .lt).program
        [.moveData (register d) 3, .halt])
  | .store a src => sequence [.moveData 0 (register a), .moveData 3 (register src), .halt]
      (AVLTree.PointerMachine.Dictionary.Structured.write (M := model w)
        (.constant 0) .maxSucc .lt .heavy .le).program
  | _ => [(scalar o).getD .halt, .halt]

private theorem scalar_run (o : Op .standard r)
    (i : Cslib.PointerMachine.Instr (model w) (layout r))
    (lowered : scalar o = some i) (s : Cslib.PointerMachine.State (model w) (layout r))
    (pc : s.pc = 0) :
    Cslib.PointerMachine.Executes (operation o) s { i.effect s with pc := 1 } 2 := by
  obtain ⟨hop, hne, hnext⟩ : operation o = [i, .halt] ∧ i ≠ .halt ∧ i.next s = 1 := by
    cases o with
    | const _ _ | copy _ _ =>
      cases Option.some.inj lowered
      simp [operation, scalar, Cslib.PointerMachine.Instr.next, pc]
    | alu f _ _ =>
      cases f <;> cases Option.some.inj lowered <;>
        simp [operation, scalar, Cslib.PointerMachine.Instr.next, pc]
    | load _ _ | store _ _ => cases lowered
  exact ⟨1, .single (Cslib.PointerMachine.step_eq_some_iff.mpr
    ⟨i, by simp [hop, pc], hne, by simp [hnext]⟩), by simp [hop], rfl⟩

private theorem scalar_rep (o : Op .standard r)
    (i : Cslib.PointerMachine.Instr (model w) (layout r)) (x y : Data r)
    (s : Cslib.PointerMachine.State (model w) (layout r))
    (tree : BinaryTree (SearchTree.PointerMachine.Label (model w) 2)) (avl : AVLTree ℕ)
    (rep : Represents x s tree avl) (lowered : scalar o = some i)
    (evaluated : o.eval w x = some y) :
    Represents y { i.effect s with pc := 1 } tree avl := by
  obtain ⟨d, v, hi, rfl⟩ := scalar_effect_eq_setData rep.registers lowered evaluated
  rw [hi]
  refine ⟨fun j => ?_, rep.heap, rep.matched, rep.valid, rep.distinct, rep.memory, rep.root⟩
  simp only [Data.set_regs, Function.update_apply]
  grind

private theorem move_run (s : Cslib.PointerMachine.State (model w) (layout r))
    (d a : Fin (layout r).dataRegs) (pc : s.pc = 0) :
    Cslib.PointerMachine.Executes [.moveData d a, .halt] s
      { s.setData d (s.data a) with pc := 1 } 2 :=
  ⟨1, .single (by simp [Cslib.PointerMachine.step, pc, Cslib.PointerMachine.Instr.effect,
    Cslib.PointerMachine.Instr.next]), rfl, rfl⟩

private theorem load_rep (d a : Fin r) (x : Data r)
    (s : Cslib.PointerMachine.State (model w) (layout r))
    (tree : BinaryTree (SearchTree.PointerMachine.Label (model w) 2)) (avl : AVLTree ℕ)
    (rep : Represents x s tree avl) (pc : s.pc = 0) :
    ∃ t time, Cslib.PointerMachine.Executes (operation (.load d a)) s t time ∧
      time ≤ 7 * avl.cachedHeight + 13 ∧
      Represents (x.set d (x.mem (x.regs a))) t tree avl ∧ t.heap.length ≤ s.heap.length + 1 := by
  let start := { s.setData 0 (s.data (register a)) with pc := 0 }
  obtain ⟨t, exec, heap, root, result, frame⟩ :=
    AVLTree.PointerMachine.Dictionary.Structured.read_correct (M := model w) (.constant 0) .lt id
      (fun _ _ => rfl) (fun _ _ => rfl) start tree avl x.mem rep.heap rep.matched
      rep.valid rep.memory rep.root
  obtain ⟨time, bound, run⟩ := exec.executes rfl
  refine ⟨_, _,
    (move_run s 0 (register a) pc).sequence (run.sequence (move_run { t with pc := 0 }
      (register d) 3 rfl)),
    by omega, ⟨fun j => ?_, heap ▸ rep.heap, rep.matched, rep.valid, rep.distinct, rep.memory,
      root.trans rep.root⟩,
    by simpa only [heap, start, Cslib.PointerMachine.State.heap_setData] using
      Nat.le_succ s.heap.length⟩
  simp only [Data.set_regs, Function.update_apply]
  grind

private theorem prepare_store (s : Cslib.PointerMachine.State (model w) (layout r))
    (a src : Fin r) (pc : s.pc = 0) :
    Cslib.PointerMachine.Executes
      [.moveData 0 (register a), .moveData 3 (register src), .halt] s
      { (s.setData 0 (s.data (register a))).setData 3 (s.data (register src)) with pc := 2 }
      3 := by
  let t := { s.setData 0 (s.data (register a)) with pc := 1 }
  refine ⟨2, .head s t _ _ ?_ (.single ?_), rfl, rfl⟩
  · simp [Cslib.PointerMachine.step, pc, Cslib.PointerMachine.Instr.effect,
      Cslib.PointerMachine.Instr.next, t]
  · simp [Cslib.PointerMachine.step, Cslib.PointerMachine.Instr.effect,
      Cslib.PointerMachine.Instr.next, t, show register src ≠ 0 by grind]

private theorem store_rep (a src : Fin r) (x : Data r)
    (s : Cslib.PointerMachine.State (model w) (layout r))
    (tree : BinaryTree (SearchTree.PointerMachine.Label (model w) 2)) (avl : AVLTree ℕ)
    (rep : Represents x s tree avl) (pc : s.pc = 0) :
    ∃ t tree' time, Cslib.PointerMachine.Executes (operation (.store a src)) s t time ∧
      time ≤ 112 * avl.cachedHeight + 40 ∧
      Represents (x.write (x.regs a) (x.regs src)) t tree' (AVLTree.insert (x.regs a) avl) ∧
      t.heap.length ≤ s.heap.length + 1 := by
  let start := { (s.setData 0 (s.data (register a))).setData 3 (s.data (register src))
    with pc := 0 }
  have query : start.data 0 = x.regs a := by grind
  have payload : start.data 3 = x.regs src := by grind
  obtain ⟨t, tree', exec, result⟩ :=
    AVLTree.PointerMachine.Dictionary.Structured.write_correct (M := model w)
      (.constant 0) .maxSucc .lt .heavy .le id
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) start tree avl x.mem rep.heap rep.matched rep.valid rep.distinct
      rep.memory rep.root
  obtain ⟨time, bound, run⟩ := exec.executes rfl
  refine ⟨_, tree', _, (prepare_store s a src pc).sequence run, by omega,
    ⟨fun j => by grind [Data.write_regs, result.data],
      result.rep, by simpa only [query] using result.matched,
      AVLTree.valid_insert rep.valid _, result.distinct,
      by simpa only [query, payload, Data.write, id_eq] using result.stored, result.root⟩,
    result.space.2⟩

/-- Every successful source data operation has a concrete halting pointer-machine routine.
A write adds at most one stored address; every routine costs at most a fixed linear function
of the AVL height, hence logarithmic time in the number of stored addresses. -/
theorem operation_correct (o : Op .standard r) (x y : Data r)
    (s : Cslib.PointerMachine.State (model w) (layout r))
    (tree : BinaryTree (SearchTree.PointerMachine.Label (model w) 2)) (avl : AVLTree ℕ)
    (rep : Represents x s tree avl) (pc : s.pc = 0) (evaluated : o.eval w x = some y) :
    ∃ t tree' avl' time, Cslib.PointerMachine.Executes (operation o) s t time ∧
      Represents y t tree' avl' ∧ avl.elements.card ≤ avl'.elements.card ∧
      avl'.elements.card ≤ avl.elements.card + 1 ∧
      time ≤ 294 * Nat.log 2 (avl.elements.card + 1) + 56 ∧
      t.heap.length ≤ s.heap.length + 1 := by
  have height := rep.valid.cachedHeight_le_two_mul_log
  cases hs : scalar (w := w) o with
  | some i =>
    obtain ⟨_, _, hi, _⟩ := scalar_effect_eq_setData rep.registers hs evaluated
    exact ⟨_, tree, avl, 2, scalar_run o i hs s pc,
      scalar_rep o i x y s tree avl rep hs evaluated, le_rfl, by omega, by omega,
      by simp [hi]⟩
  | none =>
    cases o with
    | load d a =>
      cases Option.some.inj evaluated
      obtain ⟨t, time, run, bound, ht, space⟩ := load_rep d a x s tree avl rep pc
      exact ⟨t, tree, avl, time, run, ht, le_rfl, by omega, by omega, space⟩
    | store a src =>
      cases Option.some.inj evaluated
      obtain ⟨t, tree', time, run, bound, ht, space⟩ := store_rep a src x s tree avl rep pc
      exact ⟨t, tree', _, time, run, ht, by finset_card [AVLTree.elements_insert],
        by finset_card [AVLTree.elements_insert], by omega, space⟩
    | const _ _ | copy _ _ => cases hs
    | alu f _ _ => cases f <;> cases hs

end Cslib.WordRAM.PointerMachine
