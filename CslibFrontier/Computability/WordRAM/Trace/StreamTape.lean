/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.StreamDispatch

/-!
# A fixed native reader for the public job command tape

An input pair supplies a command tag and a payload word. A fixed exact-basis RAM loop
reads each pair, calls the checked job writer and advances its input cursor. At the end,
it reports success exactly when the rejection flag is clear and no job remains open.

## Main results

* `readPairData_fields` and `tapeStep_handler`: connect the literal loads with the writer state.
* `tapeData_counters`: track the input address, remaining pairs and constant registers.
* `writeTapeCode_exec`: the complete fixed loop including its terminal verdict.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.Writer

/-- Reserve the first nineteen registers for the command writer. -/
abbrev tapeBank : Fin 19 ↪ Fin 23 := Fin.castAddEmb 4

namespace TapeReg

/-- First address of the next input command pair. -/
abbrev address : Fin 23 := 19
/-- Number of command pairs still to read. -/
abbrev remaining : Fin 23 := 20
/-- Literal one for the input cursor and counter. -/
abbrev one : Fin 23 := 21
/-- Literal zero for the loop test. -/
abbrev zero : Fin 23 := 22

end TapeReg

open TapeReg

private def readPair : Code .exact 23 :=
  .seq (.op (.load (tapeBank DispatchReg.mode) address)) <|
    .seq (.op (.exactBin .add address address one)) <|
      .seq (.op (.load (tapeBank (bank Reg.payload)) address))
        (.op (.exactBin .add address address one))

private def callDispatch : Code .exact 23 := dispatchCode.rename tapeBank
private def decrement : Code .exact 23 := .op (.exactBin .sub remaining remaining one)
private def tapeBody : Code .exact 23 := .seq readPair (.seq callDispatch decrement)

/-- A fixed native loop reads consecutive tag/payload pairs and calls the checked writer once
per pair, including no-op slots. -/
private def tapeCode : Code .exact 23 := .loop (.lt zero remaining) tapeBody

/-- The two input loads and the cursor update of a command tick. -/
@[expose] def readPairData (x : Data 23) : Data 23 :=
  let a := x.regs address
  (((x.set (tapeBank DispatchReg.mode) (x.mem a)).set address (a + 1)).set
    (tapeBank (bank Reg.payload)) (x.mem (a + 1))).set address (a + 2)

private noncomputable def afterDispatch (x : Data 23) : Data 23 :=
  (dispatchData ((readPairData x).comap tapeBank)).extend tapeBank (readPairData x)

/-- The full state change of one command-pair iteration. -/
noncomputable def tapeStep (x : Data 23) : Data 23 :=
  (afterDispatch x).set remaining (x.regs remaining - 1)

private theorem readPair_exec (w : ℕ) (x : Data 23) (h₁ : x.regs one = 1)
    (hfit : Fits w (x.regs address + 2)) : Exec w readPair x (readPairData x) 4 := by
  have hfit₁ := hfit.of_le (Nat.le_succ (x.regs address + 1))
  have ha : x.regs address + 1 + 1 = x.regs address + 2 := by omega
  refine WP.Exact.exec ?_
  wram_exec [readPair, h₁, hfit, hfit₁, ha]
  rfl

private theorem outside (i : Fin 23) (hi : 19 ≤ i.val) : i ∉ Set.range tapeBank := by
  rintro ⟨j, hj⟩
  have h : j.val = i.val := congrArg Fin.val hj
  omega

private theorem afterDispatch_reg (x : Data 23) {i : Fin 23} (hi : 19 ≤ i.val) :
    (afterDispatch x).regs i = (readPairData x).regs i :=
  Function.extend_apply' _ _ i (outside i hi)

/-- The physical address and arithmetic bounds needed to read and check the next pair. -/
private structure TapeBounds (w h : ℕ) (x : Data 23) : Prop where
  /-- The input counter is positive. -/
  nonempty : 0 < x.regs remaining
  /-- The input cursor can advance by two cells. -/
  address : Fits w (x.regs TapeReg.address + 2)
  /-- The remaining pair count is one word. -/
  count : Fits w (x.regs remaining)
  /-- The loop's constant one register is initialized. -/
  one : x.regs TapeReg.one = 1
  /-- The loop's constant zero register is initialized. -/
  zero : x.regs TapeReg.zero = 0
  /-- The checked handler's bank meets its word and address bounds after the input loads. -/
  handler : HandlerBounds w ((readPairData x).comap tapeBank)
  /-- The header width is bounded throughout the loop. -/
  header : (readPairData x).regs (tapeBank (bank Reg.width)) ≤ h

private theorem tapeBody_exec (w h : ℕ) (x : Data 23) (hb : TapeBounds w h x) :
    ExecWithin w tapeBody x (tapeStep x) (6 * h + 21) := by
  have hr := readPair_exec w x hb.one hb.address
  have hd := (dispatchCode_exec w ((readPairData x).comap tapeBank) hb.handler).rename
    tapeBank.injective
  have h₁ : (afterDispatch x).regs one = 1 := by
    rw [afterDispatch_reg x (by decide)]
    wram_simp [readPairData, hb.one]
  have hm : (afterDispatch x).regs remaining = x.regs remaining := by
    rw [afterDispatch_reg x (by decide)]
    wram_simp [readPairData]
  have hs := hb.count.of_le (Nat.sub_le (x.regs remaining) 1)
  have hz : Exec w decrement (afterDispatch x) (tapeStep x) 1 := by
    refine WP.Exact.exec ?_
    wram_exec [decrement, h₁, hm, hs]
    · rfl
    · exact hb.nonempty
  have he := hr.within.seq (hd.seq hz.within)
  exact he.mono (by simpa only [Data.comap_regs] using
    (show 4 + (6 * (readPairData x).regs (tapeBank (bank Reg.width)) + 16 + 1) ≤
      6 * h + 21 from by have := hb.header; omega))

/-- Apply the loaded command semantics to the given number of pairs. -/
@[expose] noncomputable def tapeData : ℕ → Data 23 → Data 23
  | 0, x => x
  | k + 1, x => tapeData k (tapeStep x)

/-- The loop's conditions are met along a complete tape run, including the final stop test. -/
private def TapeReady (w h : ℕ) : ℕ → Data 23 → Prop
  | 0, x => x.regs zero = 0 ∧ x.regs remaining = 0
  | k + 1, x => TapeBounds w h x ∧ TapeReady w h k (tapeStep x)

/-- A fixed native command tape reader executes its checked writer in a linear budget. -/
private theorem tapeCode_exec (w h k : ℕ) (x : Data 23) (hr : TapeReady w h k x) :
    ExecWithin w tapeCode x (tapeData k x) ((6 * h + 23) * k + 2) := by
  induction k generalizing x with
  | zero =>
    have hh : ¬ (Cond.lt zero remaining).Holds x := by simp [Cond.Holds, hr.1, hr.2]
    simpa only [tapeCode, tapeData, Nat.mul_zero, Nat.zero_add] using
      (ExecWithin.loop_exit (body := tapeBody) (w := w) hh)
  | succ k ih =>
    have hb : TapeBounds w h x := hr.1
    have ht : (Cond.lt zero remaining).Holds x := by
      simpa only [Cond.Holds, hb.zero] using hb.nonempty
    have he := ExecWithin.loop_iter ht (tapeBody_exec w h x hb) (ih (tapeStep x) hr.2)
    exact he.mono (by
      simp only [Nat.mul_succ]
      omega)

/-- The physical input words are read in tag/payload order. -/
theorem readPairData_fields (x : Data 23) :
    (readPairData x).regs (tapeBank DispatchReg.mode) = x.mem (x.regs address) ∧
    (readPairData x).regs (tapeBank (bank Reg.payload)) = x.mem (x.regs address + 1) ∧
    (readPairData x).mem = x.mem := by
  wram_simp [readPairData]

/-- The physical loop iteration invokes the checked writer on its two loaded words. -/
theorem tapeStep_handler (x : Data 23) :
    (tapeStep x).comap tapeBank = dispatchData ((readPairData x).comap tapeBank) := by
  have hbank (j : Fin 19) : tapeBank j ≠ remaining := by
    intro h
    exact outside remaining (by decide) ⟨j, h⟩
  rw [← Data.comap_extend tapeBank.injective (dispatchData ((readPairData x).comap tapeBank))
    (readPairData x)]
  ext i : 2
  · simp [tapeStep, afterDispatch, Function.update_of_ne (hbank i)]
  · rfl

/-- A command pair advances the physical input cursor and consumes one counter unit. -/
private theorem tapeStep_counters (x : Data 23) :
    (tapeStep x).regs address = x.regs address + 2 ∧
    (tapeStep x).regs remaining = x.regs remaining - 1 ∧
    (tapeStep x).regs zero = x.regs zero ∧
    (tapeStep x).regs one = x.regs one := by
  have ha := afterDispatch_reg x (i := address) (by decide)
  have hz := afterDispatch_reg x (i := zero) (by decide)
  have ho := afterDispatch_reg x (i := one) (by decide)
  wram_simp [tapeStep, ha, hz, ho, readPairData]

/-- The exact cursor and counter after the given number of loaded pairs. -/
theorem tapeData_counters (k : ℕ) (x : Data 23) :
    (tapeData k x).regs address = x.regs address + 2 * k ∧
    (tapeData k x).regs remaining = x.regs remaining - k ∧
    (tapeData k x).regs zero = x.regs zero ∧
    (tapeData k x).regs one = x.regs one := by
  induction k generalizing x with
  | zero => simp [tapeData]
  | succ k ih =>
    obtain ⟨ha, hm, hz, ho⟩ := ih (tapeStep x)
    obtain ⟨ha', hm', hz', ho'⟩ := tapeStep_counters x
    simp only [tapeData, ha, ha', hm, hm', hz, hz', ho, ho', and_true]
    exact ⟨by omega, by omega⟩

/-- Providing bounds at each input prefix suffices for the fixed native command loop. -/
private theorem tapeCode_exec_of_prefix (w h k : ℕ) (x : Data 23) (hzero : x.regs zero = 0)
    (hcount : x.regs remaining = k) (hprefix : ∀ i < k, TapeBounds w h (tapeData i x)) :
    ExecWithin w tapeCode x (tapeData k x) ((6 * h + 23) * k + 2) := by
  apply tapeCode_exec
  induction k generalizing x with
  | zero => exact ⟨hzero, hcount⟩
  | succ k ih =>
    refine ⟨hprefix 0 (Nat.zero_lt_succ _), ih (tapeStep x) ?_ ?_ ?_⟩
    · exact (tapeStep_counters x).2.2.1.trans hzero
    · rw [(tapeStep_counters x).2.1, hcount, Nat.add_sub_cancel]
    · intro i hi
      exact hprefix (i + 1) (Nat.succ_lt_succ hi)

/-- Set the result from the sticky failure flag and require the last job to be closed. -/
private def finishTapeCode (dst : Fin 23) : Code .exact 23 :=
  .branch (.eq (tapeBank DispatchReg.failed) zero)
    (.branch (.eq (tapeBank DispatchReg.active) zero) (.op (.const dst 1)) (.op (.const dst 0)))
    (.op (.const dst 0))

/-- A terminal writer is accepted precisely when no command failed and no job is open. -/
@[expose] def tapeVerdict (x : Data 23) : ℕ :=
  if x.regs (tapeBank DispatchReg.failed) = 0 ∧ x.regs (tapeBank DispatchReg.active) = 0 then
    1
  else 0

/-- Finishing the checked writer takes at most four additional instructions. -/
private theorem finishTapeCode_exec (w : ℕ) (x : Data 23) (dst : Fin 23)
    (hw : w ≠ 0) (hzero : x.regs zero = 0) :
    ExecWithin w (finishTapeCode dst) x (x.set dst (tapeVerdict x)) 4 := by
  refine WP.execWithin ?_
  wram_exec [finishTapeCode, hzero, fits_one hw]
  all_goals simp_all [tapeVerdict]

/-- One fixed program executes the checked command tape and sets its terminal verdict. -/
def writeTapeCode (dst : Fin 23) : Code .exact 23 := .seq tapeCode (finishTapeCode dst)

/-- The complete fixed writer spends a linear number of native instructions in the tape length,
with a coefficient linear in the bound on the header width. For a nonempty tape the final
cursor bound also bounds the remaining count and all intermediate input addresses. -/
theorem writeTapeCode_exec (w h k : ℕ) (x : Data 23) (dst : Fin 23) (hw : w ≠ 0)
    (hzero : x.regs zero = 0) (hone : 0 < k → x.regs one = 1) (hcount : x.regs remaining = k)
    (hfit : 0 < k → Fits w (x.regs address + 2 * k))
    (hhandler : ∀ i < k, HandlerBounds w ((readPairData (tapeData i x)).comap tapeBank))
    (hheader : ∀ i < k, (tapeData i x).regs (tapeBank (bank Reg.width)) ≤ h) :
    ExecWithin w (writeTapeCode dst) x ((tapeData k x).set dst (tapeVerdict (tapeData k x)))
      ((6 * h + 23) * k + 6) := by
  have hprefix (i : ℕ) (hi : i < k) : TapeBounds w h (tapeData i x) := by
    obtain ⟨ha, hm, hz, ho⟩ := tapeData_counters i x
    have hk : 0 < k := Nat.zero_lt_of_lt hi
    rw [hcount] at hm
    refine ⟨by omega, (hfit hk).of_le (by omega), (hfit hk).of_le (by omega),
      ho.trans (hone hk), hz.trans hzero, hhandler i hi, ?_⟩
    have hh := hheader i hi
    wram_simp [readPairData]
    exact hh
  have hc := tapeCode_exec_of_prefix w h k x hzero hcount hprefix
  have hzero' := (tapeData_counters k x).2.2.1.trans hzero
  have hf := finishTapeCode_exec w (tapeData k x) dst hw hzero'
  simpa only [writeTapeCode, Nat.add_assoc, Nat.reduceAdd] using hc.seq hf

end Cslib.WordRAM.RegisterTrace.Jobs.Writer
