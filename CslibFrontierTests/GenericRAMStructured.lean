/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.GenericRAM.Algebraic.Structured
import CslibFrontier.Computability.Program.Randomized

/-!
# A linear-time exact Real RAM sum

Read the length header, scan the field-valued payload, and overwrite the header with the
exact sum. An indexed load leaves the input available for the next iteration. The compiled
program returns the sum through a one-cell output slice at address zero.
-/

set_option linter.privateModule false

open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

private noncomputable abbrev entries : ValueEncoding real (List ℝ) :=
  encList encReal

private noncomputable def setup : Code real 7 :=
  .seq (.op (.load 1 0))
    (.seq (.op (.const 3 (.word 1))) (.op (.const 4 (.rational 0))))

private noncomputable def test : Cond real 7 :=
  .test .wordLt ![2, 1]

private noncomputable def body : Code real 7 :=
  .seq (loadAt 5 6 3 2)
    (.seq (.op (.alu .add 4 ![4, 5])) (.op (.alu .wordAdd 2 ![2, 3])))

private noncomputable def sumCode : Code real 7 :=
  .seq setup (.seq (.loop test body) (storeAt 4 6 0 0))

private noncomputable abbrev initial (mem : ℕ → real.Value) : Data real 7 :=
  Data.init (.inl 0) mem

private theorem entries_layout (l : List ℝ) :
    entries.encode l = .inl l.length :: l.map Sum.inr := by
  have h : encReal.encode = fun x => [Sum.inr (α := ℕ) x] :=
    funext fun x => encField_encode x
  simp only [entries, encList_encode, h, ← List.map_eq_flatMap]

private theorem initial_cells {w : ℕ} (l : List ℝ) {mem : ℕ → real.Value}
    (hmem : InitialMemory w (entries.encode l) mem) :
    (initial mem).mem 0 = .inl l.length ∧
      ∀ i (hi : i < l.length), (initial mem).mem (1 + i) = .inr l[i] := by
  have hcells : OutputsSlice (initial mem).mem 0 (.inl l.length :: l.map Sum.inr) := by
    rw [← entries_layout]
    exact hmem.1
  obtain ⟨hhead, htail⟩ := outputsSlice_cons.mp hcells
  refine ⟨hhead, ?_⟩
  intro i hi
  exact (htail i (by simpa using hi)).trans (List.getElem_map (Sum.inr (α := ℕ)))

private structure Scan (l : List ℝ) (mem : ℕ → real.Value) (i : ℕ) (x : Data real 7) : Prop where
  bound : i ≤ l.length
  memory : x.mem = mem
  zero : x.regs 0 = .inl 0
  length : x.regs 1 = .inl l.length
  index : x.regs 2 = .inl i
  one : x.regs 3 = .inl 1
  acc : x.regs 4 = .inr ((l.take i).foldl (· + ·) 0)

private theorem setup_exec (l : List ℝ) (w : ℕ) {mem : ℕ → real.Value}
    (hmem : InitialMemory w (entries.encode l) mem) (hw : 1 < 2 ^ w) (hlen : l.length < 2 ^ w) :
    ∃ x, Exec w setup (initial mem) x 3 ∧ Scan l mem 0 x := by
  let y := (initial mem).set 1 (.inl l.length)
  let z := y.set 3 (.inl 1)
  have hload : Exec (M := real) w (.op (.load 1 0)) (initial mem) y 1 := by
    have hl := (initial_cells l hmem).1
    simpa only [hl] using
      (Exec.load (x := initial mem) (dst := 1) (addr := 0) (a := 0)
        (by simp [initial, Data.init, real, model, address])
        (by simp [real, model, hl, admissible, hlen]))
  have hone : Exec (M := real) w (.op (.const 3 (.word 1))) y z 1 := by
    apply Cslib.Program.Exec.op
    simp [instructionSet, Op.eval, constant, Data.put, admissible, hw, z]
  have hzero : Exec (M := real) w (.op (.const 4 (.rational 0))) z (z.set 4 (.inr 0)) 1 := by
    apply Cslib.Program.Exec.op
    simp [instructionSet, Op.eval, constant, Data.put, admissible]
  exact ⟨_, hload.seq (hone.seq hzero), ⟨by omega, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem test_eval {l : List ℝ} {mem : ℕ → real.Value} {i w : ℕ} {x : Data real 7}
    (h : Scan l mem i x) (hlen : l.length < 2 ^ w) :
    test.eval w x = some (decide (i < l.length)) := by
  have hi := h.bound.trans_lt hlen
  simp [test, Cond.eval, admissible, evalTest, Fin.forall_fin_two,
    h.index, h.length, hi, hlen]

private theorem iteration {l : List ℝ} {mem : ℕ → real.Value} {i w : ℕ} {x : Data real 7}
    (hmem : InitialMemory w (entries.encode l) mem) (h : Scan l mem i x)
    (hlen : l.length < 2 ^ w) (hi : i < l.length) :
    ∃ y, Exec w body x y 4 ∧ Scan l mem (i + 1) y := by
  let a := (l.take i).foldl (· + ·) 0
  let loaded := (x.set 6 (.inl (1 + i))).set 5 (.inr l[i])
  let added := loaded.set 4 (.inr (a + l[i]))
  have hfit : 1 + i < 2 ^ w := by omega
  have hcell : x.mem (1 + i) = .inr l[i] := h.memory ▸ (initial_cells l hmem).2 i hi
  have hload : Exec w (loadAt 5 6 3 2) x loaded 2 := by
    simpa only [hcell] using
      (exec_loadAt (dst := 5) (tmp := 6) h.one h.index hfit (by simp [hcell, admissible]))
  have hadd : Exec (M := real) w (.op (.alu .add 4 ![4, 5])) loaded added 1 := by
    have hreg : loaded.regs 4 = .inr a := by
      simp! [loaded, Data.set, Function.update, h.acc, a]
    apply Cslib.Program.Exec.op
    simp! [instructionSet, Op.eval, model, evalOp, admissible, Data.put, Fin.forall_fin_two,
      Function.comp_def, hreg, added, show loaded.regs 5 = .inr l[i] by rfl]
  have hinc : Exec (M := real) w (.op (.alu .wordAdd 2 ![2, 3])) added
      (added.set 2 (.inl (i + 1))) 1 := by
    apply exec_wordAdd
    · simp! [added, loaded, Data.set, Function.update, h.index]
    · simp! [added, loaded, Data.set, Function.update, h.one]
    · omega
  have hexec : Exec w body x _ 4 := hload.seq (hadd.seq hinc)
  have hframe := hexec.mem_eq_of_no_store (by intro a b; simp [body, loadAt])
  refine ⟨_, hexec, ⟨by omega, hframe.trans h.memory, ?_, ?_, rfl, ?_, ?_⟩⟩
  · simp! [added, loaded, Data.set, Function.update, h.zero]
  · simp! [added, loaded, Data.set, Function.update, h.length]
  · simp! [added, loaded, Data.set, Function.update, h.one]
  · rw [List.take_succ_eq_append_getElem hi, List.foldl_append]
    rfl

private theorem scan {l : List ℝ} {mem : ℕ → real.Value} {w : ℕ} {x : Data real 7}
    (hmem : InitialMemory w (entries.encode l) mem) (hstart : Scan l mem 0 x)
    (hlen : l.length < 2 ^ w) :
    ∃ y, ExecWithin w (.loop test body) x y (l.length * 6 + 2) ∧ Scan l mem l.length y := by
  have hbody (i : ℕ) (d : Data real 7) (h : Scan l mem i d)
      (ht : (instructionSet (M := real) w 7).Holds test d) :
      ∃ j y, ExecWithin w body d y 4 ∧ Scan l mem j y ∧ l.length - j < l.length - i := by
    change test.eval w d = some true at ht
    have hi : i < l.length := by simpa only [test_eval h hlen, Option.some.injEq,
      decide_eq_true_eq] using ht
    obtain ⟨y, he, hy⟩ := iteration hmem h hlen hi
    exact ⟨i + 1, y, he.within, hy, by omega⟩
  have htotal (i : ℕ) (d : Data real 7) (h : Scan l mem i d)
      (ht : ¬(instructionSet (M := real) w 7).Holds test d) :
      (instructionSet (M := real) w 7).Rejects test d := by
    change ¬test.eval w d = some true at ht
    change test.eval w d = some false
    rw [test_eval h hlen] at ht ⊢
    simpa only [Option.some.injEq, decide_eq_true_eq, decide_eq_false_iff_not] using ht
  obtain ⟨j, y, he, hscan, hf⟩ :=
    Cslib.Program.ExecWithin.loop_invariant_state (I := instructionSet (M := real) w 7)
      (t := test) (x := x) (fun i d => Scan l mem i d) (fun i => l.length - i) hbody hstart htotal
  change test.eval w y = some false at hf
  have hj : ¬j < l.length := by
    simpa only [test_eval hscan hlen, Option.some.injEq, decide_eq_false_iff_not] using hf
  have hbound := hscan.bound
  have heq : j = l.length := by omega
  exact ⟨y, by simpa only [Nat.sub_zero] using he, heq ▸ hscan⟩

private theorem sumCode_literalsFit : ProgramLiteralsFit 4 (sumCode.program 0) :=
  programLiteralsFit_program_iff.mpr <| by
    simp [sumCode, setup, body, loadAt, storeAt, InstrLiteralsFit, Const.Fits]

example : RealComputableInO (fun l : List ℝ => l.foldl (· + ·) 0) (· + 1)
    (size := List.length) := by
  apply UniformComputableInOLogWord.of_program (k := 4) (c := 8)
    (sumCode.program 0) (by decide) (by decide) sumCode_literalsFit
  intro l w hw hinput mem hmem
  change InputFits w (entries.encode l) at hinput
  have hlen : l.length < 2 ^ w := by
    have h := hinput.2 (.inl l.length) (by simp)
    simpa [admissible] using h
  have hwidth : 4 ≤ w := by unfold Cslib.WordRAM.logWidth at hw; omega
  have hpow : (2 : ℕ) ^ 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hwidth
  have hpc : sumCode.size < 2 ^ w := (by decide : sumCode.size < 2 ^ 4).trans_le hpow
  obtain ⟨x, hsetup, hx⟩ := setup_exec l w hmem (by omega) hlen
  obtain ⟨y, ⟨n, hn, hloop⟩, hy⟩ := scan hmem hx hlen
  let total := l.foldl (· + ·) 0
  let z := (y.set 6 (.inl 0)).write 0 (.inr total)
  have hacc : y.regs 4 = .inr total := by simpa [total] using hy.acc
  have hstore : Exec (M := real) w (storeAt 4 6 0 0) y z 2 := by
    simpa only [hacc] using
      (exec_storeAt (x := y) (src := 4) (tmp := 6) hy.zero hy.zero
        (by omega) (by decide)
        (by simp [hacc, admissible]))
  have he : Exec w sumCode (initial mem) z (3 + (n + 2)) := hsetup.seq (hloop.seq hstore)
  have hmem : OutputsSlice z.mem 0 (encReal.encode total) := by
    rw [encField_encode, outputsSlice_cons]
    exact ⟨by simp [z, Data.write], by simp [OutputsSlice]⟩
  have hret : z.regs 0 = .inl 0 := by
    simp! [z, Data.write, Data.set, Function.update, hy.zero]
  exact ⟨_, executesSlice_program (out := encReal.encode total) he 0 hpc hret (by omega)
    (by simpa [encField_encode] using (show 1 ≤ 2 ^ w by omega))
    hmem (by simp [encField_encode, admissible]), by omega⟩

example (x : Data real 1) (hx : x.regs 0 = .inl 0) :
    ExecutesSlice (M := real) 0 (Code.program (M := real) .skip 0) ⟨0, x⟩ [] 1 :=
  executesSlice_program (c := .skip) .skip 0 (by decide) hx (by decide)
    (by decide) (by simp [OutputsSlice]) (by simp)

private noncomputable def wrongTagTest : Cond real 1 := .test .wordLt ![0, 0]

example (x : Data real 1) (hx : x.regs 0 = .inr 0) :
    let I := instructionSet (M := real) 0 1
    let evalRand (o : Op real 1) (s : Data real 1) : Option (Cslib.ProbComp (Data real 1)) :=
      (Op.eval (M := real) 0 o s).map pure
    (¬ ∃ y n, Cslib.Program.Exec I (.branch wrongTagTest .skip .skip) x y n) ∧
    (¬ ∃ m, Cslib.Program.ExecRand (I := I) evalRand (.branch wrongTagTest .skip .skip) x m) ∧
    (¬ ∃ m, Cslib.Program.ExecRand (I := I) evalRand (.loop wrongTagTest .skip) x m) ∧
    (¬ ∃ m, Cslib.Program.ExecRand (I := I) evalRand (.loopUntil wrongTagTest .skip) x m) := by
  intro I evalRand
  have hf : Cond.eval (M := real) 0 wrongTagTest x = none := by
    simp [wrongTagTest, hx, Cond.eval, admissible, evalTest, Fin.forall_fin_two]
  have hpos : ¬I.Holds wrongTagTest x := by
    change ¬Cond.eval (M := real) 0 wrongTagTest x = some true
    simp [hf]
  have hneg : ¬I.Rejects wrongTagTest x := by
    change ¬Cond.eval (M := real) 0 wrongTagTest x = some false
    simp [hf]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨y, n, h⟩
    exact (Cslib.Program.Exec.branch_decided h).elim hpos hneg
  all_goals
    rintro ⟨m, h⟩
    cases h <;> first | exact hpos ‹I.Holds _ _› | exact hneg ‹I.Rejects _ _›
