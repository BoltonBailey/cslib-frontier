/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Signed.Compile
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Complete signed-program translation with charged input preparation

The input words are encoded individually, using one unsigned word per source integer.
Both machines install their inputs without charging instructions. Their length headers differ:
the unsigned machine supplies the natural length, while the source representation needs its
signed encoding. A five-instruction prologue converts that header in place. The final native
halt returns the encoded signed output and is included in the simulation bound.

## Main definitions

* `ToWordRAM.prologue`, `ToWordRAM.compile`: input preparation and the complete fixed program.

## Main results

* `ToWordRAM.runs_compile_input`: run-prefix simulation preserving all memory and registers.
* `ToWordRAM.executes_compile_input`: every successful source execution transfers with two
  extra bits and at most `32 * t + 5` target instructions.

## References

The translation uses the existing signed RAM input convention and unsigned compiler.
-/

@[expose] public section

namespace Cslib.GenericRAM.Signed.ToWordRAM

open WordRAM (Code ExecWithin Exec)
open WordRAM.Signed
open scoped Cslib.WordRAM Cslib.WordRAM.Signed

variable {r : ℕ}

/-- Convert the native unsigned length header to its signed encoding in five instructions. -/
def prologue : Code .standard (r + 9) := ram[
  zero ← #0; two ← #2; left ← *zero; left ← left * two; *zero ← left ]

/-- The complete program, with a charged header conversion and fixed-size instruction blocks.
Callers supply `input.map encode` and decode the returned word, including for nonnegative values. -/
def compile (p : GenericRAM.Program model r) : WordRAM.Program .standard (r + 9) :=
  prologue.assemble 0 ++ compileFrom (prologue (r := r)).size 0 p

private def prepared (input : List ℤ) : WordRAM.Data (r + 9) :=
  let x := WordRAM.Data.init (input.map encode)
  ((((x.set zero 0).set two 2).set left input.length).set left (input.length * 2)).write 0
    (input.length * 2)

private theorem prepared_represents {w : ℕ} {input : List ℤ} (hi : Signed.InputFits w input) :
    Represents w (Signed.initial (r := r) input).data (prepared input) :=
  ⟨fun _ => Signed.fits_zero hi.1.1,
    fun _ => by simp [prepared, Fin.ext_iff, Signed.initial, GenericRAM.Data.init, encode],
    fun
    | 0 => by simp [prepared, Signed.initial, GenericRAM.Data.init, encode, Nat.mul_comm]
    | a + 1 => by
      cases hv : input[a]? <;>
        simp [prepared, Signed.initial, GenericRAM.Data.init, List.getD, hv, encode]⟩

private theorem exec_prologue {w : ℕ} {input : List ℤ} (hi : Signed.InputFits w input) :
    Exec (w + 2) prologue (WordRAM.Data.init (input.map encode)) (prepared (r := r) input) 5 := by
  have := hi.1
  wram_exec [prologue, WordRAM.Data.init_mem_zero, List.length_map]
  rfl

private theorem prepared_runs {w : ℕ} {input : List ℤ} (hi : Signed.InputFits w input)
    (p : GenericRAM.Program model r) :
    WordRAM.Runs (w + 2) (compile p) (WordRAM.State.init (input.map encode))
      ⟨5, prepared input⟩ 5 := by
  simpa [prologue, Code.size, WordRAM.State.init] using
    (exec_prologue hi).runs ⟨[], compileFrom (prologue (r := r)).size 0 p, by simp [compile], rfl⟩

/-- Complete run-prefix simulation preserves every source memory cell and register, with
charged header preparation and the translated instruction counter. This supports clients
whose observable output is a memory block rather than just the returned register. -/
theorem runs_compile_input {w n : ℕ} {p : GenericRAM.Program model r}
    {input : List ℤ} (hi : Signed.InputFits w input)
    {t : GenericRAM.State model r} (hr : GenericRAM.Runs w p (Signed.initial input) t n) :
    ∃ y k, k ≤ 32 * n + 5 ∧ WordRAM.Runs (w + 2) (compile p)
      (WordRAM.State.init (input.map encode)) ⟨entry 5 t.pc, y⟩ k ∧ Represents w t.data y := by
  obtain ⟨y, k, hk, he, hyr⟩ := runs_compile (prologue.assemble 0) (prepared_represents hi) hr
  refine ⟨y, 5 + k, by omega, (prepared_runs hi p).trans ?_, hyr⟩
  simpa [compile, prologue, Code.size, entry, Signed.initial] using he

/-- The encoded source input fits the target width, including its native length header. -/
theorem inputFits_encode {w : ℕ} {input : List ℤ} (hi : Signed.InputFits w input) :
    WordRAM.InputFits (w + 2) (input.map encode) :=
  ⟨by simpa using ((encode_fits hi.1).mono (by omega)).of_le (by grind), fun _ hv =>
    let ⟨_, hz, h⟩ := List.mem_map.mp hv
    h ▸ (encode_fits (hi.2 _ hz)).mono (by omega)⟩

/-- Complete execution, starting from the ordinary unsigned input convention, costs at most
`32 * t + 5` instructions at width `w + 2` and returns the encoded signed output. Forward
correctness transfers successful runs without claiming reflection of source faults. -/
theorem executes_compile_input {w n : ℕ} {p : GenericRAM.Program model r}
    {input : List ℤ} (hi : Signed.InputFits w input) {v : ℤ}
    (hr : GenericRAM.Executes w p (Signed.initial input) v n) :
    ∃ k ≤ 32 * n + 5, WordRAM.Executes (w + 2) (compile p)
      (WordRAM.State.init (input.map encode)) (encode v) k := by
  obtain ⟨k, hk, he⟩ := executes_compile (prologue.assemble 0) (prepared_represents hi) hr
  refine ⟨5 + k, by omega, WordRAM.Executes.of_runs (prepared_runs hi p) ?_⟩
  simpa [compile, prologue, Code.size, entry, Signed.initial] using he

end Cslib.GenericRAM.Signed.ToWordRAM
