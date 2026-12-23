/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FixedEntryPipeline
public import CslibFrontier.Computability.WordRAM.FrameHeader
import CslibFrontier.Computability.WordRAM.Call

/-!
# Evaluate a public torus entry after installing a guess frame

The caller stores the pipeline pointer and six configuration words below the
frame. The loader reads the pointer from a fixed offset and the evaluator runs
in a bank chosen independently of the input.

## Main results

* `exists_torusEntry_from_frame` returns the acceptance bit with polynomial
  bounds. Outside the reservation, the result agrees with memory before
  the frame was installed.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.WordRAM

/-- Read the pipeline pointer from the caller's header, then test the installed
length-prefixed entry. The acceptance register is in the selected bank. -/
theorem exists_torusEntry_from_frame :
    ∃ (r : ℕ) (test : ∀ {s : ℕ}, (Fin r ↪ Fin s) → ℕ → Code .exact (2 + s))
      (out : Fin r) (T sd se U : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded sd ∧ PolynomiallyBounded se ∧
      PolynomiallyBounded U ∧
      ∀ {s : ℕ} (bank : Fin r ↪ Fin s) (off w start cfg : ℕ) (a : PublicTorusEntry)
        (mem : ℕ → ℕ) (x : Data (2 + s)),
        let n := (encPublicTorusEntry a).length
        let S := entryReservation n (sd n) (U n) (se (U n))
        let input := (encPublicTorusEntry a).map Bool.toNat
        let field := x.regs (FrameHeader.ptr s) + off
        x.mem = ScratchInput.installPrefix mem
          (Data.init input : Data (2 + s)).mem start (n + 1) →
        field < start → mem field = cfg → cfg + 5 < start →
        Block.HoldsList cfg [start, entryDecodeBase start n, sd n, entryRawBase start n (sd n),
          entryEvalBase start n (sd n) (U n), se (U n)] mem →
        Fits w (start + S) →
        ∃ y, ExecWithin w (test bank off) x y (T n) ∧
          y.regs (Fin.natAdd 2 (bank out)) = a.raw.accepts.toNat ∧
          ∀ j, j < start ∨ start + S ≤ j → y.mem j = mem j := by
  obtain ⟨r, pipe, ptr, out, T, sd, se, U, ht, hd, he, hu, run⟩ :=
    exists_fixed_publicTorusEntry_pipeline
  let test {s : ℕ} (bank : Fin r ↪ Fin s) (off : ℕ) :=
    (FrameHeader.load (Fin.natAdd 2 (bank ptr)) off).seq (pipe.rename (Fin.natAdd 2 ∘ bank))
  refine ⟨r, @test, out, fun n => 3 + T n, sd, se, U, by fun_prop, hd, he, hu, ?_⟩
  intro s bank off w start cfg a mem x n S input field image sep header below stored room
  have size : n + 1 ≤ S := by unfold S entryReservation; omega
  have outside (i : ℕ) (hi : i < start ∨ start + S ≤ i) : x.mem i = mem i := by
    rw [image]
    exact ScratchInput.installPrefix_outside (by omega)
  obtain ⟨u, load, hm, hc⟩ := FrameHeader.load_exec (off := off) (Fin.natAdd 2 (bank ptr)) x
    (room.of_le (show field ≤ start + S by omega))
  have block := stored.frame (mem' := u.mem) (fun i _ hi => by
    simp only [List.length_cons, List.length_nil] at hi
    exact (congrFun hm i).trans (outside i (.inl (by omega))))
  have inj := (Fin.natAdd_injective s 2).comp bank.injective
  have atPtr : (u.comap (Fin.natAdd 2 ∘ bank)).regs ptr = cfg :=
    hc.trans ((outside field (.inl sep)).trans header)
  obtain ⟨y, execute, ⟨bit, _, frame⟩, _⟩ := ExecWithin.rename_post inj
    (run a w start cfg (u.comap (Fin.natAdd 2 ∘ bank)) room (room.of_le (by omega)) atPtr
      (block.get 0 (by simp)) (block.get 1 (by simp)) (block.get 2 (by simp))
      (block.get 3 (by simp)) (block.get 4 (by simp)) (block.get 5 (by simp)) (by
        intro j hj
        rw [Data.comap_mem, hm, image]
        exact ScratchInput.installPrefix_read (Nat.lt_succ_of_le hj)))
  refine ⟨y, load.seq execute, bit, fun j hj => ?_⟩
  exact (frame j hj).trans ((congrFun hm j).trans (outside j hj))

end Cslib.Circuits.Arithmetic.ParseTable
