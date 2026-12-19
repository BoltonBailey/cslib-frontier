/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.PointerMachine.Amortized
public import CslibFrontier.Computability.PointerMachine.WordRAM.NaturalSimulation
import CslibFrontier.Tactic.LinarithCast

/-!
# Compiled standard word-RAM splay trees with amortized `O(log n)` instruction bounds

This module compiles `Cslib.DataStructure.SplayTree.PointerMachine.splayAccess` to a finite
standard word-RAM program (`splayAccessProgram`) via the natural-scalar compiler of
`Cslib.PointerMachine.WordRAM.Natural`.

Because `splayAccess` allocates zero heap records (`KeepsSize`), executes no scalar arithmetic
operations, and tests only `<` (`Natural.Test.lt`):

* the compiler overhead is at most `7` word-RAM instructions per pointer-machine instruction,
  independent of the number of extra payload fields `extra` and extra registers `regs`
  (`Natural.overhead_le_of_no_create`);
* `Fits` is an exact step invariant of the compiled program, so word-width requirements depend
  only on the static heap frontier `nodeAddr L s.heap.length` and the stored/queried keys and
  payloads — never on the access-sequence length `xs.length`;
* sequential accesses execute directly on the same persistent word-RAM memory (`WordRAMAccessSeq`),
  writing only the next query key into `dataReg L 0` and restarting at `pc = 0` without
  re-encoding the heap.

Combining the compiled single-access bound (`≤ 252 * rotations + 147 ≤ 399 * splayCost`) with
Sleator and Tarjan's potential-method theorems yields amortized `O(log n)` standard word-RAM
instructions per access (Balance Theorem) as well as the Working Set and Static Optimality bounds
in concrete word-RAM instructions.

## Main definitions

* `splayAccessCode`, `splayAccessProgram`: assembled pointer-machine program and compiled standard
  word-RAM program for self-adjusting splay access.
* `WordRAMAccessSeq`: persistent-memory sequential execution of a standard word-RAM program across
  a list of query keys.

## Main results

* `splayAccess_correct`: single-access compiled standard word-RAM correctness with zero heap
  allocation, payload preservation, and instruction bound `k + 1 ≤ 252 * rotations + 147`
  (`≤ 399 * splayCost`).
* `splayAccessSeq_correct`: multi-access persistent-memory compiled word-RAM correctness and total
  instruction bound `totalSteps ≤ 252 * splaySeqRotations + 147 * xs.length ≤ 399 * splaySeqCost`.
* `splayAccessSeq_amortized_balance`: amortized `O(log n)` standard word-RAM instruction bound
  ([SleatorTarjan1985b], Section 2, Theorem 1, p. 659).
* `splayAccessSeq_amortized_working_set`: working-set bound in standard word-RAM instructions
  ([SleatorTarjan1985b], Section 2, Theorem 4, pp. 659–660).
* `splayAccessSeq_amortized_static_optimality`: static-optimality bound in standard word-RAM
  instructions ([SleatorTarjan1985b], Section 2, Theorem 2, p. 659).
* `splayAccessSeq_le_splayStrategy`: standard word-RAM instruction count bounded by `399` times
  `SplayTree.splayStrategy`'s `touchedCost` and `stepCost`.

## References

* [SleatorTarjan1985b] Daniel Dominic Sleator and Robert Endre Tarjan,
  *Self-Adjusting Binary Search Trees*, Journal of the ACM 32(3), Sections 2–3, pp. 654–665, 1985.
-/

public section

namespace Cslib.DataStructure.SplayTree.WordRAM

open Cslib.PointerMachine SearchTree.PointerMachine
open Cslib.PointerMachine.WordRAM (nodeAddr regCount Repr Fits encodeState dataReg)
open Cslib.PointerMachine.WordRAM.Natural (model scalars)

variable {extra regs : ℕ}

/-! ### Compiled Program and Persistent-Memory Sequence Semantics -/

/-- Assembled halting pointer-machine program for `splayAccess` over the natural scalar model. -/
@[expose] def splayAccessCode : List (Instr model (layout extra regs)) :=
  (PointerMachine.splayAccess (M := model) (extra := extra) (regs := regs) .lt).program

/-- Standard word-RAM program compiled from `splayAccessCode` using the natural scalar basis. -/
@[expose] def splayAccessProgram :
    Cslib.WordRAM.Program .standard (regCount (layout extra regs)) :=
  (scalars (layout extra regs)).compile (splayAccessCode (extra := extra) (regs := regs))

/-- Concrete persistent-memory sequential execution of a compiled standard word-RAM program `prog`
across a sequence of natural query keys `xs`: each query `x` is placed in `queryReg` on the
current word-RAM memory and registers, `prog` runs from `pc = 0` to a `.halt 0` state in `k₁ + 1`
instructions, and `total` sums all instruction counts (including each halt). -/
inductive WordRAMAccessSeq {r : ℕ} (w : ℕ) (queryReg : Fin r)
    (prog : Cslib.WordRAM.Program .standard r) :
    List ℕ → Cslib.WordRAM.Data r → Cslib.WordRAM.Data r → ℕ → Prop
  | nil (z : Cslib.WordRAM.Data r) : WordRAMAccessSeq w queryReg prog [] z z 0
  | cons {x : ℕ} {xs : List ℕ} {z z₁ z₂ : Cslib.WordRAM.Data r} {pc₁ k₁ k₂ : ℕ}
      (run : Cslib.WordRAM.Runs w prog ⟨0, z.set queryReg x⟩ ⟨pc₁, z₁⟩ k₁)
      (halt : Cslib.WordRAM.step w prog ⟨pc₁, z₁⟩ = .halt 0)
      (tail : WordRAMAccessSeq w queryReg prog xs z₁ z₂ k₂) :
      WordRAMAccessSeq w queryReg prog (x :: xs) z z₂ ((k₁ + 1) + k₂)

/-! ### Exact Word-Fit Preservation and Compilation from Arbitrary `Repr` -/

private theorem fits_runs_splayAccess {w n : ℕ} {x y : State model (layout extra regs)}
    (hr : Runs (splayAccessCode (extra := extra) (regs := regs)) x y n)
    (hfit : Fits (scalars (layout extra regs)).encode w x) :
    Fits (scalars (layout extra regs)).encode w y := by
  induction hr with
  | refl => exact hfit
  | tail s _ _ _ hstep ih =>
    obtain ⟨i, hi, -, rfl⟩ := step_eq_some_iff.mp hstep
    have hclean := PointerMachine.mem_splayAccess_program (M := model) .lt
      (List.mem_of_getElem? hi)
    have hlen : (i.effect s).heap.length = s.heap.length := by
      cases i <;>
        simp only [Instr.effect, State.setPtr, State.setData, State.length_heap_modify] <;>
        first | exact (hclean.1 _ rfl).elim | (cases s.deref ‹_› <;> simp)
    have hdata := i.effect_dataValid_of_instr (P := Cslib.WordRAM.Fits w)
      (Q := Cslib.WordRAM.Fits w) (fun _ h => h) (fun r hr => (hclean.1 r hr).elim)
      (fun o d a b ho _ _ => (hclean.2.1 o d a b ho).elim) ⟨ih.data, ih.heapData⟩
    exact ⟨by simpa only [hlen] using ih.free, hdata.1, hdata.2⟩

private theorem executes_splayAccess_compile {w time : ℕ}
    {s t : State model (layout extra regs)}
    {y : Cslib.WordRAM.Data (regCount (layout extra regs))}
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (exec : Executes (splayAccessCode (extra := extra) (regs := regs)) s t time) :
    let S := scalars (layout extra regs)
    ∃ z k, k + 1 ≤ 7 * time ∧
      Cslib.WordRAM.Runs w (splayAccessProgram (extra := extra) (regs := regs))
        ⟨S.blockSize splayAccessCode * s.pc, y⟩
        ⟨S.blockSize splayAccessCode * t.pc, z⟩ k ∧
      Repr S.encode t z ∧
      Cslib.WordRAM.step w (splayAccessProgram (extra := extra) (regs := regs))
        ⟨S.blockSize splayAccessCode * t.pc, z⟩ = .halt 0 ∧
      t.Valid ∧ Fits S.encode w t := by
  let S := scalars (layout extra regs)
  obtain ⟨z, k, hk, hrun, hzr, hhalt⟩ := S.executes_compile_of_repr valid repr exec
    (fun _ _ hz _ => fits_runs_splayAccess hz fit) (fun _ _ _ _ i hi => by
      have hclean := PointerMachine.mem_splayAccess_program (M := model) .lt
        (List.mem_of_getElem? hi)
      cases i with
      | op o d a b => exact (hclean.2.1 o d a b rfl).elim
      | ifTest p a b l =>
        obtain rfl := hclean.2.2 p a b l rfl
        trivial
      | _ => trivial)
  have hov : S.overhead splayAccessCode ≤ 7 :=
    Cslib.PointerMachine.WordRAM.Natural.overhead_le_of_no_create splayAccessCode
      (fun r h => (PointerMachine.mem_splayAccess_program (M := model) .lt h).1 r rfl)
  obtain ⟨_, hr, _, _⟩ := exec
  exact ⟨z, k, hk.trans (Nat.mul_le_mul_right time hov), hrun, hzr, hhalt, hr.valid valid,
    fits_runs_splayAccess hr fit⟩

/-! ### Compiled Single-Access and Amortized Multi-Access Theorems -/

/-- **Compiled standard word-RAM splay access**: executes `splayAccessProgram` from any valid
word-RAM representation `Repr S.encode s y` with `Fits S.encode w s` (for example
`y = encodeState S.encode s` via `repr_encodeState`). Allocates zero heap records, preserves all
node payloads and `Fits`, matches `SplayTree.splay` identically on keys, and halts in at most
`252 * rotations + 147 ≤ 399 * splayCost` standard word-RAM instructions (including halt). -/
theorem splayAccess_correct {w : ℕ}
    (s : State model (layout extra regs)) (tree : BinaryTree (Label model extra))
    (y : Cslib.WordRAM.Data (regCount (layout extra regs)))
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (rep : Represents s.heap none tree) (distinct : AddressesDistinct tree)
    (topReg : s.ptr 1 = root tree) (pc : s.pc = 0) :
    let S := scalars (layout extra regs)
    ∃ (t : State model (layout extra regs)) (result : BinaryTree (Label model extra))
      (z : Cslib.WordRAM.Data (regCount (layout extra regs))) (k : ℕ),
      PointerMachine.SplayAccessResult s t tree result ∧
      k + 1 ≤ 252 * (SplayTree.splay (s.data 0) (keys tree)).rotations + 147 ∧
      k + 1 ≤ 399 * SplayTree.splayCost (SplayTree.splay (s.data 0) (keys tree)) ∧
      Cslib.WordRAM.Runs w (splayAccessProgram (extra := extra) (regs := regs))
        ⟨0, y⟩ ⟨S.blockSize splayAccessCode * t.pc, z⟩ k ∧
      Cslib.WordRAM.step w (splayAccessProgram (extra := extra) (regs := regs))
        ⟨S.blockSize splayAccessCode * t.pc, z⟩ = .halt 0 ∧
      Repr S.encode t z ∧ t.Valid ∧ Fits S.encode w t := by
  obtain ⟨t, result, time, exec, hrot, hcost, res⟩ :=
    PointerMachine.splayAccess_executes (M := model) .lt (fun _ _ => rfl) s tree rep distinct
      topReg pc
  obtain ⟨z, k, hk, hrun, hzr, hhalt, htvalid, htfit⟩ :=
    executes_splayAccess_compile valid repr fit exec
  refine ⟨t, result, z, k, res, by omega, by omega, ?_, hhalt, hzr, htvalid, htfit⟩
  simpa only [pc, Nat.mul_zero] using hrun

private theorem fits_setData_query {w : ℕ} {s : State model (layout extra regs)} {x : ℕ}
    (fit : Fits (scalars (layout extra regs)).encode w s) (hx : Cslib.WordRAM.Fits w x) :
    Fits (scalars (layout extra regs)).encode w { s.setData 0 x with pc := 0 } where
  free := fit.free
  data r := by
    rw [State.data_setData_apply]
    split_ifs
    · exact hx
    · exact fit.data r
  heapData := fit.heapData

private theorem valid_setData_query {s : State model (layout extra regs)} {x : ℕ}
    (hv : s.Valid) : ({ s.setData 0 x with pc := 0 } : State model (layout extra regs)).Valid :=
  ⟨hv.1, hv.2⟩

/-- Compile any concrete pointer-machine `AccessSeqExec` of `splayAccessCode` into a
persistent-memory `WordRAMAccessSeq` of `splayAccessProgram` with at most `7x` instruction
overhead, without re-encoding the heap between accesses. -/
private theorem compile_accessSeq {w totalTime : ℕ} {xs : List model.Value}
    {s t : State model (layout extra regs)}
    {y : Cslib.WordRAM.Data (regCount (layout extra regs))}
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (hxsFit : ∀ x ∈ xs, Cslib.WordRAM.Fits w x)
    (hseq : PointerMachine.AccessSeqExec (splayAccessCode (extra := extra) (regs := regs))
      xs s t totalTime) :
    ∃ z totalSteps,
      WordRAMAccessSeq w (dataReg (layout extra regs) 0)
        (splayAccessProgram (extra := extra) (regs := regs)) xs y z totalSteps ∧
      totalSteps ≤ 7 * totalTime ∧
      Repr (scalars (layout extra regs)).encode t z := by
  match xs, hseq with
  | [], .nil _ => exact ⟨y, 0, .nil y, le_rfl, repr⟩
  | x :: xs, .cons head tail =>
    have hReprIn : Repr (scalars (layout extra regs)).encode { s.setData 0 x with pc := 0 }
        (y.set (dataReg (layout extra regs) 0) x) :=
      (repr.setData 0 x).with_pc 0
    have hxFit : Cslib.WordRAM.Fits w x := hxsFit x List.mem_cons_self
    obtain ⟨z₁, k₁, hk₁, hrun₁, hzr₁, hhalt₁, hv₁, hfit₁⟩ :=
      executes_splayAccess_compile (valid_setData_query valid) hReprIn
        (fits_setData_query fit hxFit) head
    obtain ⟨z₂, k₂, hseq₂, hk₂, hzr₂⟩ :=
      compile_accessSeq hv₁ hzr₁ hfit₁ (fun q hq => hxsFit q (List.mem_cons_of_mem x hq)) tail
    refine ⟨z₂, (k₁ + 1) + k₂, .cons ?_ hhalt₁ hseq₂, by omega, hzr₂⟩
    simpa only [Nat.mul_zero] using hrun₁

/-- **Multi-access persistent-memory standard word-RAM splay tree**: executes `splayAccessProgram`
sequentially across `xs` on the same word-RAM memory without heap allocation or re-encoding, under
word width `w` fitting only the initial state (`Fits S.encode w s`) and the query keys
(`∀ x ∈ xs, Fits w x`), with no dependence on `xs.length`. Total standard word-RAM instructions
(including every halt) are at most
`252 * splaySeqRotations + 147 * xs.length ≤ 399 * splaySeqCost`. -/
theorem splayAccessSeq_correct {w : ℕ} (xs : List ℕ)
    (s : State model (layout extra regs)) (tree : BinaryTree (Label model extra))
    (y : Cslib.WordRAM.Data (regCount (layout extra regs)))
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (hxsFit : ∀ x ∈ xs, Cslib.WordRAM.Fits w x)
    (rep : Represents s.heap none tree) (distinct : AddressesDistinct tree)
    (topReg : s.ptr 1 = root tree) :
    ∃ (t : State model (layout extra regs)) (result : BinaryTree (Label model extra))
      (z : Cslib.WordRAM.Data (regCount (layout extra regs))) (totalSteps : ℕ),
      WordRAMAccessSeq w (dataReg (layout extra regs) 0)
        (splayAccessProgram (extra := extra) (regs := regs)) xs y z totalSteps ∧
      totalSteps ≤ 252 * SplayTree.splaySeqRotations xs (keys tree) + 147 * xs.length ∧
      totalSteps ≤ 399 * SplayTree.splaySeqCost xs (keys tree) ∧
      PointerMachine.SplaySeqResult xs s t tree result ∧
      Repr (scalars (layout extra regs)).encode t z := by
  obtain ⟨t, result, totalTime, hseq, hrot, hcost, hres⟩ :=
    PointerMachine.splayAccessSeq_correct (M := model) .lt (fun _ _ => rfl) xs s tree rep distinct
      topReg
  obtain ⟨z, totalSteps, hwram, hsteps, hzr⟩ :=
    compile_accessSeq valid repr fit hxsFit hseq
  exact ⟨t, result, z, totalSteps, hwram, by omega, by omega, hres, hzr⟩

/-- **Balance Theorem on the Standard Word-RAM** ([SleatorTarjan1985b], Section 2, Theorem 1,
p. 659): on any nonempty `Ordered` linked tree of `n = (elements (keys tree)).card` keys and any
sequence `xs` of `m = xs.length` word-fitting queries (present or absent), `splayAccessProgram`
runs on persistent word-RAM memory with zero heap allocation in at most
`399 * ((3m + n) log₂ n + m)` total standard word-RAM instructions — amortized `O(log n)`
word-RAM instructions per access. -/
theorem splayAccessSeq_amortized_balance {w : ℕ} (xs : List ℕ)
    (s : State model (layout extra regs)) (tree : BinaryTree (Label model extra))
    (y : Cslib.WordRAM.Data (regCount (layout extra regs)))
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (hxsFit : ∀ x ∈ xs, Cslib.WordRAM.Fits w x)
    (rep : Represents s.heap none tree) (distinct : AddressesDistinct tree)
    (topReg : s.ptr 1 = root tree)
    (hord : SearchTree.Ordered (keys tree)) (hne : tree ≠ .nil) :
    ∃ (t : State model (layout extra regs)) (result : BinaryTree (Label model extra))
      (z : Cslib.WordRAM.Data (regCount (layout extra regs))) (totalSteps : ℕ),
      WordRAMAccessSeq w (dataReg (layout extra regs) 0)
        (splayAccessProgram (extra := extra) (regs := regs)) xs y z totalSteps ∧
      (totalSteps : ℝ) ≤ 399 * ((3 * (xs.length : ℝ) + (SearchTree.elements (keys tree)).card) *
        Real.logb 2 (SearchTree.elements (keys tree)).card + xs.length) ∧
      PointerMachine.SplaySeqResult xs s t tree result ∧
      Repr (scalars (layout extra regs)).encode t z := by
  obtain ⟨t, result, z, totalSteps, hseq, -, hcost, hres, hzr⟩ :=
    splayAccessSeq_correct xs s tree y valid repr fit hxsFit rep distinct topReg
  have hne' : keys tree ≠ .nil := by cases tree <;> simp_all [keys, BinaryTree.map]
  have hbal := SplayTree.splaySeqCost_le_balance xs hord hne'
  exact ⟨t, result, z, totalSteps, hseq, by cast_linarith, hres, hzr⟩

/-- Every key stored in a represented tree fits in a `w`-bit word whenever `Fits S.encode w s`. -/
theorem fits_of_mem_elements {w : ℕ} {s : State model (layout extra regs)}
    {tree : BinaryTree (Label model extra)} {parent : Pointer}
    (rep : Represents s.heap parent tree) (fit : Fits (scalars (layout extra regs)).encode w s)
    {x : ℕ} (hx : x ∈ SearchTree.elements (keys tree)) :
    Cslib.WordRAM.Fits w x := by
  induction tree generalizing parent with
  | nil => simp [keys, BinaryTree.map, SearchTree.elements] at hx
  | node v l r ihl ihr =>
    obtain ⟨hv, hl, hr⟩ := rep
    simp only [keys, BinaryTree.map, SearchTree.elements, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hx | hx
    · exact fit.heapData _ (List.mem_of_getElem? hv) 0
    · exact ihl hl hx
    · exact ihr hr hx

/-- **Working Set Theorem on the Standard Word-RAM** ([SleatorTarjan1985b], Section 2, Theorem 4,
pp. 659–660): for any `Ordered` linked tree and sequence `xs` of accesses to present keys,
`splayAccessProgram` executes in at most
`399 * (4m + 6 ∑ⱼ log₂(t(j) + 1) + n (1 + 2 log₂ n))` total standard word-RAM instructions. -/
theorem splayAccessSeq_amortized_working_set {w : ℕ} (xs : List ℕ)
    (s : State model (layout extra regs)) (tree : BinaryTree (Label model extra))
    (y : Cslib.WordRAM.Data (regCount (layout extra regs)))
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (rep : Represents s.heap none tree) (distinct : AddressesDistinct tree)
    (topReg : s.ptr 1 = root tree)
    (hord : SearchTree.Ordered (keys tree))
    (hxs : ∀ x ∈ xs, x ∈ SearchTree.elements (keys tree)) :
    ∃ (t : State model (layout extra regs)) (result : BinaryTree (Label model extra))
      (z : Cslib.WordRAM.Data (regCount (layout extra regs))) (totalSteps : ℕ),
      WordRAMAccessSeq w (dataReg (layout extra regs) 0)
        (splayAccessProgram (extra := extra) (regs := regs)) xs y z totalSteps ∧
      (totalSteps : ℝ) ≤ 399 * (4 * (xs.length : ℝ) +
        6 * ((SplayTree.workingSetNumbers xs).map fun k : ℕ => Real.logb 2 ((k : ℝ) + 1)).sum +
        (SearchTree.elements (keys tree)).card *
          (1 + 2 * Real.logb 2 (SearchTree.elements (keys tree)).card)) ∧
      PointerMachine.SplaySeqResult xs s t tree result ∧
      Repr (scalars (layout extra regs)).encode t z := by
  obtain ⟨t, result, z, totalSteps, hseq, -, hcost, hres, hzr⟩ :=
    splayAccessSeq_correct xs s tree y valid repr fit
      (fun _ hx => fits_of_mem_elements rep fit (hxs _ hx)) rep distinct topReg
  have hws := SplayTree.splaySeqCost_le_working_set xs hord hxs
  exact ⟨t, result, z, totalSteps, hseq, by cast_linarith, hres, hzr⟩

/-- **Static Optimality Theorem on the Standard Word-RAM** ([SleatorTarjan1985b], Section 2,
Theorem 2, p. 659): for any `Ordered` linked tree and sequence `xs` accessing every stored key at
least once, `splayAccessProgram` executes in at most
`399 * (m + 4 ∑ y ∈ t, q(y) log₂(m / q(y)))` total standard word-RAM instructions. -/
theorem splayAccessSeq_amortized_static_optimality {w : ℕ} (xs : List ℕ)
    (s : State model (layout extra regs)) (tree : BinaryTree (Label model extra))
    (y : Cslib.WordRAM.Data (regCount (layout extra regs)))
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (rep : Represents s.heap none tree) (distinct : AddressesDistinct tree)
    (topReg : s.ptr 1 = root tree)
    (hord : SearchTree.Ordered (keys tree))
    (hxs : ∀ x ∈ xs, x ∈ SearchTree.elements (keys tree))
    (hq : ∀ y ∈ SearchTree.elements (keys tree), 1 ≤ xs.count y) :
    ∃ (t : State model (layout extra regs)) (result : BinaryTree (Label model extra))
      (z : Cslib.WordRAM.Data (regCount (layout extra regs))) (totalSteps : ℕ),
      WordRAMAccessSeq w (dataReg (layout extra regs) 0)
        (splayAccessProgram (extra := extra) (regs := regs)) xs y z totalSteps ∧
      (totalSteps : ℝ) ≤ 399 * ((xs.length : ℝ) +
        4 * ∑ k ∈ SearchTree.elements (keys tree),
          (xs.count k : ℝ) * Real.logb 2 ((xs.length : ℝ) / xs.count k)) ∧
      PointerMachine.SplaySeqResult xs s t tree result ∧
      Repr (scalars (layout extra regs)).encode t z := by
  obtain ⟨t, result, z, totalSteps, hseq, -, hcost, hres, hzr⟩ :=
    splayAccessSeq_correct xs s tree y valid repr fit
      (fun _ hx => fits_of_mem_elements rep fit (hxs _ hx)) rep distinct topReg
  have hso := SplayTree.splaySeqCost_le_static_optimality xs hord hxs hq
  exact ⟨t, result, z, totalSteps, hseq, by cast_linarith, hres, hzr⟩

/-- **Standard Word-RAM vs `SplayTree.BSTModel`**: for any `Ordered` linked tree and present
access sequence `xs`, `splayAccessProgram` produces the exact final tree of
`SplayTree.splayStrategy` in at most `399` times its `touchedCost` and `stepCost`. -/
theorem splayAccessSeq_le_splayStrategy {w : ℕ} (xs : List ℕ)
    (s : State model (layout extra regs)) (tree : BinaryTree (Label model extra))
    (y : Cslib.WordRAM.Data (regCount (layout extra regs)))
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (rep : Represents s.heap none tree) (distinct : AddressesDistinct tree)
    (topReg : s.ptr 1 = root tree)
    (hord : SearchTree.Ordered (keys tree))
    (hxs : ∀ x ∈ xs, x ∈ SearchTree.elements (keys tree)) :
    ∃ (t : State model (layout extra regs)) (result : BinaryTree (Label model extra))
      (z : Cslib.WordRAM.Data (regCount (layout extra regs))) (totalSteps : ℕ),
      WordRAMAccessSeq w (dataReg (layout extra regs) 0)
        (splayAccessProgram (extra := extra) (regs := regs)) xs y z totalSteps ∧
      keys result = (SplayTree.splayStrategy.execute hord hxs).finalTree ∧
      totalSteps ≤ 399 * (SplayTree.splayStrategy.execute hord hxs).touchedCost ∧
      totalSteps ≤ 399 * (SplayTree.splayStrategy.execute hord hxs).stepCost ∧
      PointerMachine.SplaySeqResult xs s t tree result ∧
      Repr (scalars (layout extra regs)).encode t z := by
  obtain ⟨t, result, z, totalSteps, hseq, -, hcost, hres, hzr⟩ :=
    splayAccessSeq_correct xs s tree y valid repr fit
      (fun _ hx => fits_of_mem_elements rep fit (hxs _ hx)) rep distinct topReg
  have hfin := SplayTree.splayStrategy_finalTree hord hxs
  have htouch := SplayTree.splaySeqCost_le_splayStrategy_touchedCost hord hxs
  have hstep := SplayTree.splaySeqCost_le_splayStrategy_stepCost hord hxs
  exact ⟨t, result, z, totalSteps, hseq, hres.keys_eq.trans hfin.symm,
    hcost.trans (Nat.mul_le_mul_left 399 htouch),
    hcost.trans (Nat.mul_le_mul_left 399 hstep), hres, hzr⟩

end Cslib.DataStructure.SplayTree.WordRAM
