/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MergeSort.Local.Defs
public import CslibFrontier.Algorithms.WordRAM.MergeSort
import CslibFrontier.Algorithms.WordRAM.MergeSort.Local.Pass

/-!
# Correctness, instruction counts, and backend agreement for local-address merge sort

Defines the top-level structured local-address sorter `code` and its interleaved standard Word-RAM
program `wordRAMProgram`, proves static address-arithmetic and fixed-offset invariants, and
establishes stability, exact instruction bounds, and output agreement across both compiled backends
(the packed pointer machine and the 20-register standard Word RAM).

## Main definitions

* `Cslib.Algorithms.WordRAM.MergeSort.LocalRef.code`: structured local-address merge sort program.
* `Cslib.Algorithms.WordRAM.MergeSort.LocalRef.wordRAMProgram`: lowered 20-register Word-RAM
  program on interleaved index/reference buffers.

## Main results

* `wordRAM_address_arithmetic`, `wordRAM_offsets`: fixed-offset address arithmetic in
  `wordRAMProgram`.
* `code_exec`: `19 * N * L + 24 * N + 26 * L - 9` structured instruction bound (`L = Nat.clog 2 N`).
* `pointer_sorts`, `pointer_sorts_short`, `pointer_sorts_two`, `pointer_sorts_small`,
  `pointer_exec_small`: stable permutation output and instruction counts on the packed pointer
  machine.
* `wordRAM_sorts`, `wordRAM_executes`, `wordRAM_sorts_small`: stable permutation output and
  instruction counts on the interleaved standard Word RAM.
* `packed_backends_agree`: the Word-RAM and pointer-machine backends return the identical numeric
  permutation.

## Implementation notes

The internal implementation stack (`Local.Pass`, layered over `Local.Merge` and `Local.Simulation`)
is imported privately so only the public programs and theorems enter the exported interface. All
backend sorting results follow from three lockstep theorems (`localCode_both`, `shortCode_both`,
`twoCode_both`) over `BothWithin`, avoiding duplicate correctness proofs between the pointer
machine and the flat Word RAM.
-/

public section

namespace Cslib.Algorithms.WordRAM.MergeSort.LocalRef

open Cslib.WordRAM (BinOp Fits Instr Next Runs step_halt)
open Cslib.WordRAM.Local
open Internal
open scoped Internal

/-! ### Top-level programs and static Word-RAM invariants -/

/-- Sort references by key and return the numeric permutation buffer in `resultReg`. -/
def code : Program.Code (Op model 8 11) (Test model 8 11) :=
  .branch (less two len)
    (initEntries ▷ copyScalar width one ▷ .loop (less width len) mergePass)
    (.branch (less one len) sortTwo
      (.branch (less zero len) (instr (.storeData src zero)) .skip))

/-- Standard word-RAM code for the sorter on interleaved index/reference buffers.
The halt returns the base address of the active permutation buffer. -/
def wordRAMProgram : Cslib.WordRAM.Program .standard 20 :=
  (lowerWordCode code).program (ptrReg resultReg)

private def localArithmetic (i : Instr .standard 20) : Bool :=
  match i with
  | .op (.alu (.bin op) dst args) =>
    let args : Fin 2 → Fin 20 := args
    if dst.val < 8 ∨ dst = fieldAddr then
      decide ((op = .add ∨ op = .sub) ∧ (args 0).val < 8 ∧
        (args 1 = scalarReg one ∨ args 1 = scalarReg two))
    else
      decide (8 ≤ (args 0).val ∧ (args 0).val < 19 ∧
        8 ≤ (args 1).val ∧ (args 1).val < 19)
  | .op (.alu .width _ _) => false
  | _ => true

/-- All arithmetic that produces an address uses a cursor and one of the two fixed
offset registers. The other arithmetic uses only scalar operands. -/
theorem wordRAM_address_arithmetic {op : BinOp} {d a b : Fin 20}
    (h : Instr.op (Cslib.WordRAM.Op.bin op d a b) ∈ wordRAMProgram)
    (hd : d.val < 8 ∨ d.val = 19) :
    (op = .add ∨ op = .sub) ∧ a.val < 8 ∧ (b.val = 9 ∨ b.val = 18) := by
  have hl := List.all_eq_true.mp (by decide : wordRAMProgram.all localArithmetic = true) _ h
  have hd' : d.val < 8 ∨ d = fieldAddr := hd.imp_right Fin.ext
  simp only [localArithmetic, Cslib.WordRAM.Op.bin, ite_eq_left hd', decide_eq_true_eq] at hl
  exact ⟨hl.1, hl.2.1, hl.2.2.imp (congrArg Fin.val) (congrArg Fin.val)⟩

private def destination : Cslib.WordRAM.Op .standard 20 → Option (Fin 20)
  | .const d _ | .copy d _ | .load d _ | .alu _ d _ => some d
  | .store _ _ => none

private theorem step_offsets {w : ℕ} {x y : Cslib.WordRAM.State 20}
    (h : Next w wordRAMProgram x y) (i : Fin 20)
    (hi : i = scalarReg one ∨ i = scalarReg two) : y.data.regs i = x.data.regs i := by
  have check : wordRAMProgram.all
      (fun | .op op => decide (destination op ≠ some i) | _ => true) = true := by
    rcases hi with rfl | rfl <;> decide
  unfold Next Cslib.WordRAM.step at h
  split at h <;> try cases h
  · next o ho =>
      have hold := of_decide_eq_true (List.all_eq_true.mp check _ (List.mem_of_getElem? ho))
      split at h <;> cases h
      next z hz =>
        cases o with
        | const =>
          exact (Cslib.WordRAM.Data.put_eq_some.mp hz).2 ▸
            Function.update_of_ne (fun e => hold (congrArg some e.symm)) _ _
        | alu =>
          obtain ⟨_, _, _, rfl⟩ := Cslib.WordRAM.Op.eval_alu_eq_some.mp hz
          exact Function.update_of_ne (fun e => hold (congrArg some e.symm)) _ _
        | copy | load =>
          exact (Option.some.inj hz) ▸
            Function.update_of_ne (fun e => hold (congrArg some e.symm)) _ _
        | store => exact (Option.some.inj hz) ▸ rfl
  all_goals rfl

/-- A run from the prepared input preserves the two fixed address offsets. -/
theorem wordRAM_offsets {w t : ℕ} {keys : List ℕ} {y : Cslib.WordRAM.State 20}
    (h : Runs w wordRAMProgram (wordRAMInput keys) y t) :
    y.data.regs 9 = 1 ∧ y.data.regs 18 = 2 := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ _ _ _ hs ih =>
    exact ⟨(step_offsets hs 9 (Or.inl rfl)).trans ih.1,
      (step_offsets hs 18 (Or.inr rfl)).trans ih.2⟩

private theorem wordRAM_finish {w t : ℕ} {keys : List ℕ} {y : WordData}
    (he : Cslib.WordRAM.Exec w (lowerWordCode code) (wordRAMInput keys).data y t) :
    ∃ z : Cslib.WordRAM.State 20, z.data = y ∧
      Cslib.WordRAM.Runs w wordRAMProgram (wordRAMInput keys) z t ∧
      Cslib.WordRAM.step w wordRAMProgram z = .halt (z.data.regs wordRAMResultReg) :=
  ⟨⟨0 + (lowerWordCode code).size, y⟩, rfl,
    he.runs (Cslib.WordRAM.Program.Contains.self wordRAMProgram).append_left,
    step_halt (by
      simp [wordRAMProgram, Cslib.WordRAM.Code.program, wordRAMResultReg, resultReg, ptrReg])⟩

/-! ### Unified lockstep execution for general and small inputs -/

private structure LocalOutputReadback (keys : List ℕ)
    (y : MachineState (3 * keys.length)) (base : Fin (3 * keys.length)) : Prop where
  addr_eq : y.addr resultReg = some base
  base_lo : keys.length ≤ base.val
  room : base.val + (permutation y).length ≤ 3 * keys.length
  values : ∀ i (hi : i < (permutation y).length) (h3 : base.val + i < 3 * keys.length),
    y.values ⟨base.val + i, h3⟩ = (permutation y)[i]

private theorem localCode_both (keys : List ℕ) (hn : 3 ≤ keys.length) :
    ∃ y, BothWithin keys.length code (inputState keys) y
        (19 * keys.length * Nat.clog 2 keys.length + 24 * keys.length +
          26 * Nat.clog 2 keys.length - 9)
        (22 * keys.length * Nat.clog 2 keys.length + 25 * keys.length +
          26 * Nat.clog 2 keys.length - 9) ∧
      (permutation y).Perm (List.range keys.length) ∧
      (permutation y).Pairwise (StableKeyOrder keys) ∧
      ∃ base : Fin (3 * keys.length), LocalOutputReadback keys y base := by
  have hnpos : 0 < keys.length := by omega
  obtain ⟨a, ha, harest, hi⟩ := initEntries_both keys hnpos
  let b := (Op.copyData width one).eval a
  have hsc (i : Fin 11) (h₁ : i ≠ width) (h₂ : i ≠ remain) (h₃ : i ≠ lvalue) :
      b.scalars i = (inputState keys).scalars i :=
    (Function.update_of_ne h₁ _ _ : b.scalars i = a.scalars i).trans (hi.scalars i h₂ h₃)
  have hw : b.scalars width = 2 ^ (0 : ℕ) := by
    simpa [b, Op.eval, inputState, one] using hi.scalars one (by decide) (by decide)
  have hs : localPos (b.addr src) = keys.length := by
    simp [b, Op.eval, hi.src, inputState, hnpos, localPos]
  have hd : localPos (b.addr dst) = 2 * keys.length := by
    simp [b, Op.eval, hi.dst, inputState, hnpos, localPos, resultReg, dst]
  have hbmodel : LocalSortContents keys b :=
    ⟨hi.keys_eq, Or.inl ⟨hs, hd⟩, ⟨List.range keys.length, fun j hj => by
      simp only [List.length_range] at hj
      refine ⟨⟨keys.length + j, by omega⟩, ⟨j, by omega⟩, by rw [hs], by simp,
        hi.values ⟨j, hj⟩ (by simp [harest, hj]), hi.refs ⟨j, hj⟩ (by simp [harest, hj])⟩,
      .refl _, hw ▸ pow_zero 2 ▸ stableRuns_range keys⟩⟩
  obtain ⟨y, hy, hf, hlarge⟩ := outer_both hbmodel
    (hsc len (by decide) (by decide) (by decide)) (hsc zero (by decide) (by decide) (by decide))
    (hsc one (by decide) (by decide) (by decide)) (hsc two (by decide) (by decide) (by decide)) hw
  obtain ⟨indices, he, hperm, hord⟩ := hf.entries
  have hlen : indices.length = keys.length := by simpa using hperm.length_eq
  have hfinal := localEntries_permutation he hlen
  have hbuf : keys.length ≤ localPos (y.addr src) ∧
      localPos (y.addr src) + keys.length ≤ 3 * keys.length := by
    rcases hf.buffers with ⟨h₁, _⟩ | ⟨h₁, _⟩ <;> omega
  obtain ⟨base, hbase, hbval⟩ :=
    localPos_some (show localPos (y.addr src) < 3 * keys.length by omega)
  refine ⟨y, (BothWithin.branch_pos
      (show (inputState keys).scalars two < (inputState keys).scalars len from hn)
      (ha.seq ((both_copyData width one a).seq hy))).mono ?_ ?_,
    hfinal ▸ hperm, hfinal ▸ hord.finish (hlen.le.trans hlarge),
    base, hbase, by omega, by simp only [hfinal, hlen]; omega, fun i hi' h3 => ?_⟩
  · simp only [outerBudget, Nat.sub_zero, pow_zero, Nat.div_one,
      Nat.mul_comm (Nat.clog 2 keys.length), Nat.add_mul]
    omega
  · simp only [outerBudget, Nat.sub_zero, pow_zero, Nat.div_one,
      Nat.mul_comm (Nat.clog 2 keys.length), Nat.add_mul]
    omega
  · obtain ⟨c, k, hc, hk, hv, _⟩ := he i (hfinal ▸ hi')
    have hc' : (⟨base.val + i, h3⟩ : Fin (3 * keys.length)) = c := Fin.ext (by simp [hc, hbval])
    simpa [hfinal, hc', hk] using hv

private theorem shortCode_both (keys : List ℕ) (hn : keys.length ≤ 1) :
    ∃ y, BothWithin keys.length code (inputState keys) y 6 6 ∧
      permutation y = List.range keys.length ∧
      (0 < keys.length → ∃ base : Fin (3 * keys.length), LocalOutputReadback keys y base) := by
  rcases keys with _ | ⟨a, _ | _⟩
  · exact ⟨inputState [],
      .branch_neg (by decide) (.branch_neg (by decide) (.branch_neg (by decide) .skip)),
      rfl, fun h => by simp at h⟩
  · exact ⟨(Op.storeData src zero).eval (inputState [a]),
      .branch_neg (show ¬(2 : ℕ) < 1 by decide) (.branch_neg (show ¬(1 : ℕ) < 1 by decide)
        (.branch_pos (show (0 : ℕ) < 1 by decide)
          (both_storeData src zero _ (a := ⟨1, by simp⟩) rfl))),
      rfl, fun _ => ⟨⟨1, by simp⟩, rfl, le_rfl, show 1 + 1 ≤ 3 by decide, fun i hi _ => by
        match i, hi with
        | 0, _ => rfl⟩⟩
  · simp at hn

private theorem twoCode_both (a b : ℕ) :
    ∃ y, BothWithin 2 code (inputState [a, b]) y 12 12 ∧
      (permutation y).Perm (List.range 2) ∧ (permutation y).Pairwise (StableKeyOrder [a, b]) ∧
      LocalOutputReadback [a, b] y ⟨2, by simp⟩ := by
  let x : MachineState 6 := inputState [a, b]
  let v := (Op.loadData lvalue key).eval x
  let w := (Op.move .next key key).eval v
  let z := (Op.loadData rvalue key).eval w
  let s := (Op.copyAddr out src).eval z
  let writes (i j : Fin 11) := instr (.storeData out i) ▷ next out ▷ instr (.storeData out j)
  have put (i j : Fin 11) :
      ∃ y, BothWithin 2 (writes i j) s y 3 3 ∧ permutation y = [s.scalars i, s.scalars j] ∧
        LocalOutputReadback [a, b] y ⟨2, by simp⟩ :=
    ⟨_, (both_storeData (n := 2) out i s (a := ⟨2, by decide⟩) rfl).seq
      ((both_next (n := 2) out _ (a := ⟨2, by decide⟩) rfl ⟨by decide, rfl⟩).seq
        (both_storeData (n := 2) out j _ (a := ⟨3, by decide⟩) rfl)),
      rfl, rfl, le_rfl, show 2 + 2 ≤ 6 by decide, fun k hk _ => by
        match k, hk with
        | 0, _ | 1, _ => rfl
        | _ + 2, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 _))⟩
  have hbranch : ∃ y,
      BothWithin 2 (.branch (less rvalue lvalue) (writes one zero) (writes zero one)) s y 5 5 ∧
      (permutation y).Perm (List.range 2) ∧ (permutation y).Pairwise (StableKeyOrder [a, b]) ∧
      LocalOutputReadback [a, b] y ⟨2, by simp⟩ := by
    by_cases hab : b < a
    · obtain ⟨y, hy, hp, hrb⟩ := put one zero
      exact ⟨y, (BothWithin.branch_pos hab hy).mono (by decide) (by decide),
        hp ▸ List.Perm.swap 0 1 [], hp ▸ List.pairwise_pair.mpr (.inl hab), hrb⟩
    · obtain ⟨y, hy, hp, hrb⟩ := put zero one
      exact ⟨y, BothWithin.branch_neg hab hy, hp ▸ .refl _,
        hp ▸ List.pairwise_pair.mpr
          ((lt_or_eq_of_le (Nat.le_of_not_lt hab)).imp_right (⟨·, show (0 : ℕ) < 1 by decide⟩)),
        hrb⟩
  obtain ⟨y, hy, hperm, hord, hrb⟩ := hbranch
  exact ⟨y, .branch_neg (show ¬(2 : ℕ) < 2 by decide) (.branch_pos (show (1 : ℕ) < 2 by decide)
    ((both_loadData (n := 2) lvalue key x (a := ⟨0, by decide⟩) rfl).seq
      ((both_next (n := 2) key v (a := ⟨0, by decide⟩) rfl ⟨by decide, rfl⟩).seq
        ((both_loadData (n := 2) rvalue key w (a := ⟨1, by decide⟩) rfl).seq
          ((both_copyAddr (n := 2) out src z).seq hy))))),
    hperm, hord, hrb⟩

/-! ### Public sorting and backend-agreement theorems -/

/-- From a prepared input of length at least three, the buffered sorter runs within
`19 * N * L + 24 * N + 26 * L - 9` structured instructions, where `L = Nat.clog 2 N`. -/
theorem code_exec (keys : List ℕ) (hn : 3 ≤ keys.length) :
    ∃ y, Program.ExecWithin (instructionSet model (3 * keys.length) 8 11) code (inputState keys) y
      (19 * keys.length * Nat.clog 2 keys.length + 24 * keys.length +
        26 * Nat.clog 2 keys.length - 9) :=
  (localCode_both keys hn).imp fun _ h => h.1.localExec

/-- The packed pointer-machine program returns the stable numeric permutation of the
original keys within the stated instruction bound, including its final halt. -/
theorem pointer_sorts (keys : List ℕ) (hn : 3 ≤ keys.length) :
    ∃ y t, PointerMachine.Executes (compile code).program (encode (inputState keys)) y t ∧
      t ≤ 19 * keys.length * Nat.clog 2 keys.length + 24 * keys.length +
        26 * Nat.clog 2 keys.length - 8 ∧
      (pointerPermutation keys.length y).Perm (List.range keys.length) ∧
      (pointerPermutation keys.length y).Pairwise (StableKeyOrder keys) := by
  obtain ⟨y, hboth, hp, ho, _⟩ := localCode_both keys hn
  obtain ⟨t, ht, he⟩ := hboth.localExec
  exact ⟨_, t + 1, executes_compile he, by omega,
    (pointerPermutation_encode y _) ▸ hp, (pointerPermutation_encode y _) ▸ ho⟩

/-- The packed pointer-machine sorter handles the empty list and singleton within
seven instructions, including halt. The output is the stable permutation of the input. -/
theorem pointer_sorts_short (keys : List ℕ) (hn : keys.length ≤ 1) :
    ∃ y t, PointerMachine.Executes (compile code).program (encode (inputState keys)) y t ∧
      t ≤ 7 ∧ pointerPermutation keys.length y = List.range keys.length := by
  obtain ⟨y, hboth, hy, _⟩ := shortCode_both keys hn
  obtain ⟨t, ht, he⟩ := hboth.localExec
  exact ⟨_, t + 1, executes_compile he, by omega, (pointerPermutation_encode y _).trans hy⟩

/-- The packed pointer-machine sorter returns the stable permutation of two keys. -/
theorem pointer_sorts_two (a b : ℕ) :
    ∃ y t, PointerMachine.Executes (compile code).program (encode (inputState [a, b])) y t ∧
      t ≤ 13 ∧ (pointerPermutation 2 y).Perm (List.range 2) ∧
      (pointerPermutation 2 y).Pairwise (StableKeyOrder [a, b]) := by
  obtain ⟨y, hboth, hp, hs, _⟩ := twoCode_both a b
  obtain ⟨t, ht, he⟩ := hboth.localExec
  exact ⟨_, t + 1, executes_compile he, by omega,
    (pointerPermutation_encode y _) ▸ hp, (pointerPermutation_encode y _) ▸ hs⟩

/-- The packed pointer-machine sorter returns a stable permutation for lengths up to two.
The bound includes the final halt. -/
theorem pointer_sorts_small (keys : List ℕ) (hn : keys.length ≤ 2) :
    ∃ y t, PointerMachine.Executes (compile code).program (encode (inputState keys)) y t ∧
      t ≤ (if keys.length < 2 then 7 else 13) ∧
      (pointerPermutation keys.length y).Perm (List.range keys.length) ∧
      (pointerPermutation keys.length y).Pairwise (StableKeyOrder keys) := by
  rcases keys with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · obtain ⟨y, t, hr, ht, he⟩ := pointer_sorts_short [] (by simp)
    exact ⟨y, t, hr, by simpa using ht, he ▸ .refl _, he ▸ by simp⟩
  · obtain ⟨y, t, hr, ht, he⟩ := pointer_sorts_short [a] (by simp)
    exact ⟨y, t, hr, by simpa using ht, he ▸ .refl _, he ▸ by simp⟩
  · exact pointer_sorts_two a b
  · simp at hn

/-- Small packed pointer-machine inputs halt within seven instructions for lengths zero and
one, or thirteen instructions for length two. -/
theorem pointer_exec_small (keys : List ℕ) (hn : keys.length ≤ 2) :
    ∃ y t, PointerMachine.Executes (compile code).program (encode (inputState keys)) y t ∧
      t ≤ if keys.length < 2 then 7 else 13 := by
  obtain ⟨y, t, hr, ht, _, _⟩ := pointer_sorts_small keys hn
  exact ⟨y, t, hr, ht⟩

section WordRAMBackends

variable {w : ℕ}

private theorem wordRAM_of_both {keys : List ℕ} {yL : MachineState (3 * keys.length)}
    {tL tW tB : ℕ} (hboth : BothWithin keys.length code (inputState keys) yL tL tW)
    (hperm : (permutation yL).Perm (List.range keys.length))
    (hord : (permutation yL).Pairwise (StableKeyOrder keys))
    (hrb : 0 < keys.length → ∃ base : Fin (3 * keys.length), LocalOutputReadback keys yL base)
    (hfit : Fits w (5 * keys.length + 2)) (htB : tW + 1 ≤ tB) :
    ∃ (y : Cslib.WordRAM.State 20) (t : ℕ) (output : List ℕ),
      Cslib.WordRAM.Runs w wordRAMProgram (wordRAMInput keys) y t ∧
      Cslib.WordRAM.step w wordRAMProgram y = .halt (y.data.regs wordRAMResultReg) ∧
      t + 1 ≤ tB ∧
      output.Perm (List.range keys.length) ∧ output.Pairwise (StableKeyOrder keys) ∧
      ∀ i (hi : i < output.length),
        y.data.mem (y.data.regs wordRAMResultReg + 2 * i) = output[i] := by
  obtain ⟨_, ⟨t, ht, he⟩, hsim⟩ :=
    hboth.wordSim w hfit (wordRAMInput keys).data (wordSim_input keys)
  obtain ⟨z, hzy, hrun, hend⟩ := wordRAM_finish he
  refine ⟨z, t, permutation yL, hrun, hend, by omega, hperm, hord, fun i hi => ?_⟩
  obtain ⟨base, hbase⟩ := hrb (by simpa [hperm.length_eq] using Nat.zero_lt_of_lt hi)
  rw [hzy]
  exact wordSim_readback hsim hbase.addr_eq hbase.base_lo hbase.room
    (fun j hj => hbase.values j hj (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hbase.room)) i hi

/-- The flat Word RAM sorter halts at the active output buffer and returns the stable sorted
permutation. The run count includes its final halt. The caller supplies a prepared array of
at least three keys and a word width that holds the keys and interleaved buffer addresses. -/
theorem wordRAM_sorts (keys : List ℕ) (hn : 3 ≤ keys.length)
    (hfit : Fits w (5 * keys.length + 2)) (_hkeys : ∀ k ∈ keys, Fits w k) :
    ∃ (y : Cslib.WordRAM.State 20) (t : ℕ) (output : List ℕ),
      Cslib.WordRAM.Runs w wordRAMProgram (wordRAMInput keys) y t ∧
      Cslib.WordRAM.step w wordRAMProgram y = .halt (y.data.regs wordRAMResultReg) ∧
      t + 1 ≤ 22 * keys.length * Nat.clog 2 keys.length + 25 * keys.length +
        26 * Nat.clog 2 keys.length - 8 ∧
      output.Perm (List.range keys.length) ∧ output.Pairwise (StableKeyOrder keys) ∧
      ∀ i (hi : i < output.length),
        y.data.mem (y.data.regs wordRAMResultReg + 2 * i) = output[i] := by
  obtain ⟨_, hboth, hperm, hord, hrb⟩ := localCode_both keys hn
  exact wordRAM_of_both hboth hperm hord (fun _ => hrb) hfit (by omega)

/-- The direct word-RAM implementation halts from the prepared input within the stated
instruction count, including halt. -/
theorem wordRAM_executes (keys : List ℕ) (hn : 3 ≤ keys.length)
    (hfit : Fits w (5 * keys.length + 2)) (hkeys : ∀ k ∈ keys, Fits w k) :
    ∃ base t, Cslib.WordRAM.Executes w wordRAMProgram (wordRAMInput keys) base t ∧
      t ≤ 22 * keys.length * Nat.clog 2 keys.length + 25 * keys.length +
        26 * Nat.clog 2 keys.length - 8 := by
  obtain ⟨y, t, _, hrun, hend, ht, _⟩ := wordRAM_sorts keys hn hfit hkeys
  exact ⟨_, t + 1, ⟨y, t, hrun, hend, rfl⟩, ht⟩

/-- The standard Word RAM sorter returns a stable permutation for inputs of length at most two.
The bound includes the final halt. -/
theorem wordRAM_sorts_small (keys : List ℕ) (hn : keys.length ≤ 2)
    (hfit : Fits w (5 * keys.length + 2)) (_hkeys : ∀ k ∈ keys, Fits w k) :
    ∃ (y : Cslib.WordRAM.State 20) (t : ℕ) (output : List ℕ),
      Cslib.WordRAM.Runs w wordRAMProgram (wordRAMInput keys) y t ∧
      Cslib.WordRAM.step w wordRAMProgram y = .halt (y.data.regs wordRAMResultReg) ∧
      t + 1 ≤ (if keys.length < 2 then 7 else 13) ∧
      output.Perm (List.range keys.length) ∧ output.Pairwise (StableKeyOrder keys) ∧
      ∀ i (hi : i < output.length),
        y.data.mem (y.data.regs wordRAMResultReg + 2 * i) = output[i] := by
  rcases keys with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · obtain ⟨_, hboth, heq, hrb⟩ := shortCode_both [] (by simp)
    exact wordRAM_of_both hboth (heq ▸ .refl _) (by simp [heq]) hrb hfit (by simp)
  · obtain ⟨_, hboth, heq, hrb⟩ := shortCode_both [a] (by simp)
    exact wordRAM_of_both hboth (heq ▸ .refl _) (by simp [heq]) hrb hfit (by simp)
  · obtain ⟨_, hboth, hperm, hord, hrb⟩ := twoCode_both a b
    exact wordRAM_of_both hboth hperm hord (fun _ => ⟨_, hrb⟩) hfit (by simp)
  · simp at hn

/-- The packed implementations run to completion and their numeric outputs agree.
The two machine states use their own buffer layouts. -/
theorem packed_backends_agree (keys : List ℕ)
    (hfit : Fits w (5 * keys.length + 2)) (hkeys : ∀ k ∈ keys, Fits w k) :
    ∃ (u : Cslib.WordRAM.State 20) (v : PointerMachine.State model (layout 8 11))
      (tWord tPointer : ℕ),
      Cslib.WordRAM.Runs w wordRAMProgram (wordRAMInput keys) u tWord ∧
      Cslib.WordRAM.step w wordRAMProgram u = .halt (u.data.regs wordRAMResultReg) ∧
      PointerMachine.Executes (compile code).program (encode (inputState keys)) v tPointer ∧
      ((List.range keys.length).map fun i => u.data.mem (u.data.regs wordRAMResultReg + 2 * i)) =
        pointerPermutation keys.length v := by
  have hword : ∃ (u : Cslib.WordRAM.State 20) (t : ℕ) (output : List ℕ),
      Cslib.WordRAM.Runs w wordRAMProgram (wordRAMInput keys) u t ∧
      Cslib.WordRAM.step w wordRAMProgram u = .halt (u.data.regs wordRAMResultReg) ∧
      output.Perm (List.range keys.length) ∧ output.Pairwise (StableKeyOrder keys) ∧
      ∀ i (hi : i < output.length),
        u.data.mem (u.data.regs wordRAMResultReg + 2 * i) = output[i] := by
    by_cases hn : 3 ≤ keys.length
    · obtain ⟨u, t, out, hr, hh, _, hs⟩ := wordRAM_sorts keys hn hfit hkeys
      exact ⟨u, t, out, hr, hh, hs⟩
    · obtain ⟨u, t, out, hr, hh, _, hs⟩ := wordRAM_sorts_small keys (by omega) hfit hkeys
      exact ⟨u, t, out, hr, hh, hs⟩
  have hptr : ∃ v t,
      PointerMachine.Executes (compile code).program (encode (inputState keys)) v t ∧
      (pointerPermutation keys.length v).Perm (List.range keys.length) ∧
      (pointerPermutation keys.length v).Pairwise (StableKeyOrder keys) := by
    by_cases hn : 3 ≤ keys.length
    · obtain ⟨v, t, hr, _, hs⟩ := pointer_sorts keys hn
      exact ⟨v, t, hr, hs⟩
    · obtain ⟨v, t, hr, _, hs⟩ := pointer_sorts_small keys (by omega)
      exact ⟨v, t, hr, hs⟩
  obtain ⟨u, wt, output, hrun, hhalt, hperm, hord, hread⟩ := hword
  obtain ⟨v, pt, hpExec, hpPerm, hpOrd⟩ := hptr
  have same := List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (h₁.asym h₂).elim) hord hpOrd
    (hperm.trans hpPerm.symm)
  refine ⟨u, v, wt, pt, hrun, hhalt, hpExec, ?_⟩
  rw [← same]
  refine List.ext_getElem (by simpa using hperm.length_eq.symm) fun i _ hi => ?_
  simpa only [List.getElem_map, List.getElem_range] using hread i hi

end WordRAMBackends

end Cslib.Algorithms.WordRAM.MergeSort.LocalRef
