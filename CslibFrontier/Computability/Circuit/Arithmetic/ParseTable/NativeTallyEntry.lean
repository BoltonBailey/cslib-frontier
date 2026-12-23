/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeTallySpec
public import CslibFrontier.Computability.WordRAM.Trace.NativeJobTerminal

/-!
# Count paths through a claim tally and an entry test

The tally branches to a fixed randomized test in another bank. The test ends
in a native halt. On each accepting branch the path carries the weight of the
jobs already issued.

## Main definitions

* `TallyCode.finish` places the test and its halt immediately after the tally.

## Main results

* `TallyCode.finish_length` computes the position of the next instruction.
* `TallyCode.Spec.finish_weight` multiplies the job weight by the number of
  accepting choices and the tally multiplicity.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LocalGuardTail

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.RegisterTrace.Jobs Cslib.Probability

universe u

variable {r e : ℕ}

/-- The tally's continuation address is determined before assembling the entry test. -/
def TallyCode.finish (tally : TallyCode r) (bank : Fin e ↪ Fin r)
    (test : Code .exact e) (out : Fin e) (pc : ℕ) : List (Jobs.Instruction .exact r) :=
  let next := pc + tally.size
  tally.branch pc next ++
    ((((test.rename bank).assemble next).map Jobs.Instruction.native) ++
      [.native (.halt (bank out))])

/-- A separate rejection halt can be placed just beyond this block. -/
theorem TallyCode.finish_length (tally : TallyCode r) (bank : Fin e ↪ Fin r)
    (test : Code .exact e) (out : Fin e) (pc : ℕ) :
    (tally.finish bank test out pc).length = tally.size + (test.size + 1) := by
  simp only [finish, List.length_append, tally.length, List.length_map, Code.length_assemble,
    Code.size_rename, List.length_cons, List.length_nil]

/-- The tally preserves the entry bank on every branch reaching the test.
Thus a single law at the original bank suffices for the full path sum. -/
theorem TallyCode.Spec.finish_weight {M : Type u} [AddCommMonoid M]
    {w ptr base s J pc fuel T R d cap n : ℕ} {tally : TallyCode r} {bank : Fin e ↪ Fin r}
    (spec : TallyCode.Spec.{u} tally bank w ptr base s J) {test : Code .exact e} {out : Fin e}
    {ok : Data e → Prop} {law : PMF Bool} {program : List (Jobs.Instruction .exact r)}
    (x : Data r) (t : Fin s → ℕ) (jobs : List (List Bool)) (weight : List (List Bool) → M)
    (placed : Cslib.Program.Contains program pc (tally.finish bank test out pc))
    (pointer : x.regs tally.pointer = ptr) (ready : spec.Ready x.mem)
    (fit : ∀ i, Fits w (t i))
    (sums : ∀ i : Fin s, (∑ j : Fin J, x.mem (base + i.val * J + j.val)) = t i)
    (bounded : ∀ j ∈ jobs, j.length ≤ cap)
    (run : ExecRandLaw w test (x.comap bank) ok T R (fun z => decide (z.regs out = 1)) law)
    (depth : AtDepth d (codeComp w test (x.comap bank)))
    (mass : law true = (n : ENNReal) / 2 ^ d) (clock : spec.time + (T + 1) ≤ fuel) :
    jobMass w program (fun z => pathWeight cap weight (z.map (prepend (encode jobs))))
      fuel pc x = spec.eval t • (n • weight jobs) := by
  unfold TallyCode.finish at placed
  have tail := placed.append_right
  rw [tally.length] at tail
  refine spec.weight program x t
    (fun z => pathWeight cap weight (z.map (prepend (encode jobs)))) (n • weight jobs)
    placed.append_left pointer ready fit sums clock
    (pathWeight_halt_zero cap weight (encode jobs ++ [])) fun y u hu view => ?_
  rw [← view] at run depth
  exact jobMass_with_issued (y := y) jobs weight bounded tail.append_left
    (by simpa only [List.length_map, Code.length_assemble] using tail.append_right.head)
    (run.rename bank.injective) (run.execRandWithin.atDepth_rename bank.injective depth) mass hu

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LocalGuardTail
