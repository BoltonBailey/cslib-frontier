/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.GenericRAM.Structured
public import CslibFrontier.Computability.GenericRAM.Function

/-!
# Indexed memory and slice outputs on the algebraic RAM

The array helpers use a checked word addition followed by one load or store. Their
execution rules identify the changes to the registers and memory explicitly.

## Main definitions

* `loadAt`, `storeAt`: checked access at a base address plus an index.

## Main results

* `exec_loadAt`, `exec_storeAt`: the two-instruction access rules.
* `executesSlice_program`: a structured slice proof yields a counted flat execution.
-/

public section

namespace Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
  {r : ℕ} {w : ℕ} {x : Data (model K less) r}

/-- Checked addition of two word registers, storing the result in `dst`. -/
theorem exec_wordAdd {dst a b : Fin r} {u v : ℕ} (ha : x.regs a = .inl u)
    (hb : x.regs b = .inl v) (hfit : u + v < 2 ^ w) :
    Exec (M := model K less) w (.op (.alu .wordAdd dst ![a, b])) x
      (x.set dst (.inl (u + v))) 1 := by
  have hu : u < 2 ^ w := by omega
  have hv : v < 2 ^ w := by omega
  apply Cslib.Program.Exec.op
  change (Op.alu (M := model K less) .wordAdd dst ![a, b]).eval w x = _
  simp [Op.eval, model, evalOp, admissible, Data.put, Fin.forall_fin_two,
    ha, hb, hu, hv, hfit]

/-- Load from `base + index`. The temporary register receives the computed address first.
If the destination is the temporary register, the load replaces that address with the value. -/
@[expose] def loadAt (dst tmp base index : Fin r) : Code (model K less) r :=
  .seq (.op (.alu .wordAdd tmp ![base, index])) (.op (.load dst tmp))

/-- Store at `base + index`. The source register must be separate from the scratch register
when storing its original value. -/
@[expose] def storeAt (src tmp base index : Fin r) : Code (model K less) r :=
  .seq (.op (.alu .wordAdd tmp ![base, index])) (.op (.store tmp src))

/-- Indexed load costs two instructions and leaves memory unchanged. -/
theorem exec_loadAt {dst tmp base index : Fin r} {a i : ℕ}
    (hb : x.regs base = .inl a) (hi : x.regs index = .inl i) (hfit : a + i < 2 ^ w)
    (hv : admissible w (x.mem (a + i)) = true) :
    Exec w (loadAt dst tmp base index) x
      ((x.set tmp (.inl (a + i))).set dst (x.mem (a + i))) 2 := by
  refine (exec_wordAdd (dst := tmp) hb hi hfit).seq
    (Exec.load (dst := dst) (addr := tmp) (a := a + i) ?_ ?_)
  · change address w ((x.set tmp (.inl (a + i))).regs tmp) = some (a + i)
    simp [Data.set, address, hfit]
  · exact hv

/-- Indexed store costs two instructions, writes only the indexed cell, and changes only the
scratch register. -/
theorem exec_storeAt {src tmp base index : Fin r} {a i : ℕ}
    (hb : x.regs base = .inl a) (hi : x.regs index = .inl i) (hfit : a + i < 2 ^ w)
    (hs : src ≠ tmp) (hv : admissible w (x.regs src) = true) :
    Exec w (storeAt src tmp base index) x
      ((x.set tmp (.inl (a + i))).write (a + i) (x.regs src)) 2 := by
  have hsrc : (x.set tmp (.inl (a + i))).regs src = x.regs src := by
    simp [Data.set, hs]
  rw [← hsrc]
  refine (exec_wordAdd hb hi hfit).seq (Exec.store (a := a + i) ?_ ?_)
  · change address w ((x.set tmp (.inl (a + i))).regs tmp) = some (a + i)
    simp [Data.set, address, hfit]
  · change admissible w ((x.set tmp (.inl (a + i))).regs src) = true
    rw [hsrc, hv]

/-- A structured run returning a fitting slice pointer yields a flat slice execution and
charges the final halt. The compiled program is independent of `w`. -/
theorem executesSlice_program {n ptr : ℕ} {c : Code (model K less) r}
    {y : Data (model K less) r} {out : List (ℕ ⊕ K)}
    (h : Exec w c x y n) (ret : Fin r) (hpc : c.size < 2 ^ w)
    (hret : y.regs ret = .inl ptr) (hptr : ptr < 2 ^ w)
    (hroom : ptr + out.length ≤ 2 ^ w) (hmem : OutputsSlice y.mem ptr out)
    (hvalues : ∀ v ∈ out, admissible w v = true) :
    ExecutesSlice w (c.program ret) ⟨0, x⟩ out (n + 1) := by
  have hlabels (pc : ℕ) (hp : pc ≤ c.size) : (model K less).validPC w pc = true :=
    decide_eq_true (hp.trans_lt hpc)
  have hv : (model K less).validMove w (y.regs ret) = true := by
    rw [hret]
    exact decide_eq_true hptr
  have hh := c.step_halt ret y (hlabels _ le_rfl) hv
  rw [hret] at hh
  exact executesSlice_of_runs (h.runs_program ret hlabels) hh hptr hroom hmem hvalues

/-- A compiled structured algebraic program has width-`w` literals iff every primitive operation in
`c.ops` does. -/
theorem programLiteralsFit_program_iff {c : Code (model K less) r} {out : Fin r} :
    ProgramLiteralsFit w (c.program out) ↔ ∀ o ∈ c.ops, InstrLiteralsFit w (.op o) :=
  c.forall_mem_program_iff out (InstrLiteralsFit w) (fun _ => trivial) (fun _ _ => trivial) trivial

end Cslib.GenericRAM.Algebraic
