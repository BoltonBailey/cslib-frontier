/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PointerMachine.Randomized

/-!
# Local-address RAM simulation

A finite RAM interval has address registers separate from scalar registers. Each cell holds a
scalar and a reference. The only address arithmetic is successor and predecessor, with a
distinguished null reference for a move outside the interval.

The pointer representation has one record per cell, with immutable predecessor and successor
links. The representation is supplied at entry. Each RAM instruction translates to one
pointer instruction, and structured executions preserve instruction counts.

Schönhage describes the real-time equivalence of storage modification machines and successor
RAMs [Schonhage1980], abstract. The compiler here goes from the typed local-address RAM to the
pointer machine.

## Main definitions

* `Data`, `Direction`, `Op`, `Test`, `instructionSet`: the typed local-address RAM.
* `layout`, `encode`, `compile`: its linked representation and compiler.
* `evalRand`: the interpretation with randomized scalar operations.

## Main results

* `exec_compile`: exact simulation of structured executions.
* `executes_compile`: the corresponding flat pointer-machine program, including its final halt.
* `execRand_compile`: exact joint distribution of output states and instruction counts for
  structured runs with common probabilistic scalar primitives.
* `runRand_compile`: output distribution of the assembled randomized pointer-machine program.
-/

public section

namespace Cslib.WordRAM.Local

open Cslib PointerMachine

/-- A local-address RAM with `n` cells, `p` address registers and `d` scalar registers. -/
structure Data (M : Model) (n p d : ℕ) where
  /-- Address registers. -/
  addr : Fin p → Option (Fin n)
  /-- Scalar registers. -/
  scalars : Fin d → M.Value
  /-- Data stored at each RAM address. -/
  values : Fin n → M.Value
  /-- References stored at each RAM address. -/
  refs : Fin n → Option (Fin n)

variable {M : Model} {n p d : ℕ}

/-- A local address move. -/
inductive Direction where
  | next
  | prev

/-- Move within the interval, returning null at its endpoints. -/
@[expose] def Direction.move : Direction → Fin n → Option (Fin n)
  | .next, a => if h : a.val + 1 < n then some ⟨a.val + 1, h⟩ else none
  | .prev, a => if a.val = 0 then none else some ⟨a.val - 1, by omega⟩

/-- The operations of the local-address RAM. -/
inductive Op (M : Model) (p d : ℕ) where
  | null (dst : Fin p)
  | copyAddr (dst src : Fin p)
  | move (dir : Direction) (dst src : Fin p)
  | copyData (dst src : Fin d)
  | scalar (o : M.Op) (dst a b : Fin d)
  | loadData (dst : Fin d) (src : Fin p)
  | storeData (dst : Fin p) (src : Fin d)
  | loadAddr (dst src : Fin p)
  | storeAddr (dst src : Fin p)

/-- Operations through null leave the state unchanged. -/
@[expose] def Op.eval (x : Data M n p d) : Op M p d → Data M n p d
  | .null dst => { x with addr := Function.update x.addr dst none }
  | .copyAddr dst src => { x with addr := Function.update x.addr dst (x.addr src) }
  | .move dir dst src => (x.addr src).elim x fun a =>
      { x with addr := Function.update x.addr dst (dir.move a) }
  | .copyData dst src => { x with scalars := Function.update x.scalars dst (x.scalars src) }
  | .scalar o dst a b =>
      { x with scalars := Function.update x.scalars dst (M.evalOp o (x.scalars a) (x.scalars b)) }
  | .loadData dst src => (x.addr src).elim x fun a =>
      { x with scalars := Function.update x.scalars dst (x.values a) }
  | .storeData dst src => (x.addr dst).elim x fun a =>
      { x with values := Function.update x.values a (x.scalars src) }
  | .loadAddr dst src => (x.addr src).elim x fun a =>
      { x with addr := Function.update x.addr dst (x.refs a) }
  | .storeAddr dst src => (x.addr dst).elim x fun a =>
      { x with refs := Function.update x.refs a (x.addr src) }

/-- The local-address RAM can test reference equality and compare scalar data. -/
inductive Test (M : Model) (p d : ℕ) where
  | addrEq (a b : Fin p)
  | scalar (t : M.Test) (a b : Fin d)

/-- Structured instruction semantics for the local-address RAM. -/
@[expose, reducible] def instructionSet (M : Model) (n p d : ℕ) : Program.InstructionSet where
  Data := Data M n p d
  Op := Op M p d
  Test := Test M p d
  eval o x := some (o.eval x)
  Holds
    | .addrEq a b, x => x.addr a = x.addr b
    | .scalar t a b, x => M.evalTest t (x.scalars a) (x.scalars b) = true

instance (t : Test M p d) (x : Data M n p d) :
    Decidable ((instructionSet M n p d).Holds t x) := by
  cases t with
  | addrEq a b => exact inferInstanceAs (Decidable (x.addr a = x.addr b))
  | scalar t a b =>
    exact inferInstanceAs (Decidable (M.evalTest t (x.scalars a) (x.scalars b) = true))

/-- Record fields for the reference, successor and predecessor, and one scalar payload. -/
@[expose, reducible] def layout (p d : ℕ) : Layout := ⟨p, d, 3, 1⟩

private def addrCode (a : Option (Fin n)) : Pointer := a.map Fin.val

private def cell (x : Data M n p d) (a : Fin n) : Record M (layout p d) :=
  ⟨fun f => if f = 0 then addrCode (x.refs a) else if f = 1 then
      addrCode (Direction.next.move a) else addrCode (Direction.prev.move a),
    fun _ => x.values a⟩

/-- Encode an interval as a doubly linked chain of records in address order. -/
def encode (x : Data M n p d) : State M (layout p d) :=
  ⟨0, addrCode ∘ x.addr, x.scalars, List.ofFn (cell x)⟩

/-- Encoded states start at label zero. -/
@[simp] theorem encode_pc (x : Data M n p d) : (encode x).pc = 0 := by simp [encode]

/-- Encoded pointer registers contain the corresponding cell indices. -/
theorem encode_ptr (x : Data M n p d) (r : Fin p) :
    (encode x).ptr r = (x.addr r).map Fin.val := by simp [encode, addrCode]

/-- The linked representation uses exactly one record per source cell. -/
@[simp] theorem encode_heap_length (x : Data M n p d) : (encode x).heap.length = n := by
  simp [encode]

/-- Reading a payload from the encoded heap gives its source cell value. -/
theorem encode_heap_getElem_data (x : Data M n p d) (a : Fin n)
    (h : a.val < (encode x).heap.length) :
    ((encode x).heap[a.val]'h).data 0 = x.values a := by
  simp [encode, List.getElem_ofFn, cell]

private theorem addrCode_bound {a : Option (Fin n)} {i : ℕ} (h : addrCode a = some i) :
    i < n := by
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact a.isLt

/-- All references in the initial linked representation designate allocated records or null. -/
theorem encode_valid (x : Data M n p d) : (encode x).Valid := by
  rw [State.Valid, encode_heap_length]
  refine ⟨fun _ _ h => addrCode_bound h, fun r hr f i h => ?_⟩
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hr
  dsimp [cell] at h
  split_ifs at h <;> exact addrCode_bound h

private theorem deref_encode (x : Data M n p d) (r : Fin p) :
    (encode x).deref r = (x.addr r).map (cell x) := by
  cases h : x.addr r <;> simp [encode, State.deref, addrCode, h, List.getElem?_ofFn]

private def lowerOp : Op M p d → PointerMachine.Op M (layout p d)
  | .null dst => .null dst
  | .copyAddr dst src => .movePtr dst src
  | .move .next dst src => .loadPtr dst 1 src
  | .move .prev dst src => .loadPtr dst 2 src
  | .copyData dst src => .moveData dst src
  | .scalar o dst a b => .op o dst a b
  | .loadData dst src => .loadData dst 0 src
  | .storeData dst src => .storeData 0 dst src
  | .loadAddr dst src => .loadPtr dst 0 src
  | .storeAddr dst src => .storePtr 0 dst src

private def lowerTest : Test M p d → PointerMachine.Test M (layout p d)
  | .addrEq a b => .ptrEq a b
  | .scalar t a b => .data t a b

/-- Compile local-address programs, preserving their control flow. -/
def compile : Program.Code (Op M p d) (Test M p d) → Code M (layout p d) :=
  Program.Code.map lowerOp lowerTest

/-- Compilation preserves the number of assembled instructions. -/
@[simp] theorem size_compile (c : Program.Code (Op M p d) (Test M p d)) :
    (compile c).size = c.size :=
  Program.Code.size_map lowerOp lowerTest c

private theorem test_correct (t : Test M p d) (x : Data M n p d) :
    (lowerTest t).Holds (encode x) ↔ (instructionSet M n p d).Holds t x := by
  cases t with
  | scalar => rfl
  | addrEq a b =>
    change addrCode (x.addr a) = addrCode (x.addr b) ↔ x.addr a = x.addr b
    exact (Option.map_injective Fin.val_injective).eq_iff

private theorem encode_updateAddr (x : Data M n p d) (r : Fin p) (a : Option (Fin n)) :
    encode { x with addr := Function.update x.addr r a } = (encode x).setPtr r (addrCode a) := by
  unfold encode State.setPtr
  congr 1
  funext j
  by_cases h : j = r <;> simp [h, Function.comp_apply]

private theorem encode_modify (x : Data M n p d) (r : Fin p)
    (g : Record M (layout p d) → Record M (layout p d))
    (y : Fin n → Data M n p d)
    (haddr : ∀ a, (y a).addr = x.addr) (hscal : ∀ a, (y a).scalars = x.scalars)
    (hit : ∀ a, g (cell x a) = cell (y a) a)
    (miss : ∀ a i, i ≠ a → cell x i = cell (y a) i) :
    (encode x).modify r g = encode ((x.addr r).elim x y) := by
  cases h : x.addr r with
  | none => simp [State.modify, encode, addrCode, h]
  | some a =>
    simp only [State.modify, encode, addrCode, Function.comp_apply, h, Option.map_some,
      Option.elim_some, haddr a, hscal a]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_modify, List.getElem_ofFn]
    split
    · next he =>
      subst he
      exact hit a
    · next he => exact miss a ⟨i, by simpa using hi⟩ fun h => he (congrArg Fin.val h).symm

private theorem op_correct (o : Op M p d) (x : Data M n p d) :
    (lowerOp o).effect (encode x) = encode (o.eval x) := by
  cases o with
  | null r => exact (encode_updateAddr x r none).symm
  | copyAddr r s => exact (encode_updateAddr x r (x.addr s)).symm
  | copyData | scalar => rfl
  | move dir r s =>
    cases dir <;> cases h : x.addr s <;>
      simp [lowerOp, PointerMachine.Op.effect, PointerMachine.Op.instr, Instr.effect,
        deref_encode, Op.eval, h, cell, encode_updateAddr]
  | loadAddr r s =>
    cases h : x.addr s <;>
      simp [lowerOp, PointerMachine.Op.effect, PointerMachine.Op.instr, Instr.effect,
        deref_encode, Op.eval, h, cell, encode_updateAddr]
  | loadData r s =>
    simp only [lowerOp, PointerMachine.Op.effect, PointerMachine.Op.instr, Instr.effect,
      deref_encode, Op.eval]
    cases x.addr s <;> rfl
  | storeAddr r s =>
    refine encode_modify x r _ _ (fun _ => rfl) (fun _ => rfl) (fun a => ?_)
      (fun a i hi => by simp [cell, Function.update_of_ne hi])
    congr 1
    funext f
    by_cases hf : f = 0 <;> simp [cell, hf, encode, addrCode]
  | storeData r s =>
    refine encode_modify x r _ _ (fun _ => rfl) (fun _ => rfl) (fun a => ?_)
      (fun a i hi => by simp [cell, Function.update_of_ne hi])
    congr 1
    funext f
    simp [cell, encode, Subsingleton.elim f 0]

/-- Every source structured run executes on the linked representation at the same cost. -/
theorem exec_compile {c : Program.Code (Op M p d) (Test M p d)} {x y : Data M n p d}
    {t : ℕ} (h : Program.Exec (instructionSet M n p d) c x y t) :
    PointerMachine.Exec (compile c) (encode x) (encode y) t :=
  h.map (fun o x _ he => Option.some.inj he ▸ congrArg some (op_correct o x)) test_correct

/-- The encoded scalar registers retain their source values. -/
@[simp] theorem encode_data (x : Data M n p d) : (encode x).data = x.scalars := by simp [encode]

/-- Assembling the simulation adds only the final halt to the source instruction count. -/
theorem executes_compile {c : Program.Code (Op M p d) (Test M p d)} {x y : Data M n p d}
    {t : ℕ} (h : Program.Exec (instructionSet M n p d) c x y t) :
    Executes (compile c).program (encode x)
      { encode y with pc := (compile c).size } (t + 1) :=
  (exec_compile h).executes rfl

/-! ## Probabilistic scalar primitives -/

/-- Interpret scalar operations using probabilistic kernels. Address operations and memory
access keep their deterministic meanings. Each operation costs one instruction. -/
@[expose] def evalRand (kernel : M.Op → M.Value → M.Value → ProbComp M.Value)
    (o : Op M p d) (x : Data M n p d) : Option (ProbComp (Data M n p d)) :=
  some (match o with
    | .scalar op dst a b => (fun v => { x with scalars := Function.update x.scalars dst v })
        <$> kernel op (x.scalars a) (x.scalars b)
    | _ => pure (o.eval x))

private theorem eval_rand_correct (kernel : M.Op → M.Value → M.Value → ProbComp M.Value)
    (o : Op M p d) (x : Data M n p d) :
    PointerMachine.Op.evalRand kernel (lowerOp o) (encode x) =
      (evalRand kernel o x).map (encode <$> ·) := by
  cases o with
  | scalar =>
    simp only [evalRand, PointerMachine.Op.evalRand, lowerOp, Option.map_some, Functor.map_map]
    rfl
  | move dir =>
    cases dir <;> simp [evalRand, PointerMachine.Op.evalRand, lowerOp, ← op_correct]
  | _ => simp [evalRand, PointerMachine.Op.evalRand, lowerOp, ← op_correct]

/-- With matching scalar kernels, compilation preserves the entire distribution of results and
instruction counts of each terminating structured execution. -/
theorem execRand_compile (kernel : M.Op → M.Value → M.Value → ProbComp M.Value)
    {c : Program.Code (Op M p d) (Test M p d)} {x : Data M n p d}
    {m : ProbComp (Data M n p d × ℕ)}
    (h : Program.ExecRand (I := instructionSet M n p d) (evalRand kernel) c x m) :
    Program.ExecRand (I := PointerMachine.instructionSet M (layout p d))
      (PointerMachine.Op.evalRand kernel) (compile c) (encode x)
      ((fun z => (encode z.1, z.2)) <$> m) :=
  h.map (fun o x _ he => by rw [eval_rand_correct, he, Option.map_some]) test_correct

/-- A budget covering every structured run reaches the compiled halt with the encoded output
distribution. -/
theorem runRand_compile (kernel : M.Op → M.Value → M.Value → ProbComp M.Value)
    {c : Program.Code (Op M p d) (Test M p d)} {x : Data M n p d}
    {m : ProbComp (Data M n p d × ℕ)} {T : ℕ}
    (h : Program.ExecRand (I := instructionSet M n p d) (evalRand kernel) c x m)
    (hT : ∀ z ∈ m.support, z.2 ≤ T) :
    PointerMachine.runRand kernel (compile c).program T (encode x) =
      (fun z => { encode z.1 with pc := (compile c).size }) <$> m := by
  have hcost : ∀ z ∈ ((fun z => (encode z.1, z.2)) <$> m).support, z.2 ≤ T := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
    exact hT a ha
  simpa only [Functor.map_map, show { encode x with pc := 0 } = encode x from rfl] using
    PointerMachine.runRand_program kernel (execRand_compile kernel h) hcost

end Cslib.WordRAM.Local
