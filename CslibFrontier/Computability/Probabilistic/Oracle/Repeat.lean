/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Composition
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Strict oracle-PPT bounded repetition

Running a strict oracle-PPT program an efficiently computed unary number of times and collecting the
results is strict oracle PPT. Unlike a bounded-growth fold, no caller-supplied output bound is
needed: `IsOraclePPTOn.length_le` bounds every supported encoded output uniformly across all
external oracles.

## Main results

* `Cslib.Probability.IsOraclePPTOn.replicate`: collect sequential runs of an oracle-PPT program in
  a framed list.
* `Cslib.Probability.IsOraclePPTOn.replicate_bool`: collect sequential Boolean oracle runs directly
  as a raw bit string `encBits`.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

variable {Operation α β : Type} [DecidableEq Operation]
  {input : α ↪ List Bool} {output : β ↪ List Bool}

private theorem replicate_eq_iterate {Query : Type} {spec : OracleSpec.{0, 0} Query}
    (count : ℕ) (program : OracleComp spec β) :
    OracleComp.replicate count program =
      OracleComp.iterate count (fun xs => (fun x => xs ++ [x]) <$> program) [] := by
  induction count with
  | zero => rfl
  | succ count ih => rw [OracleComp.replicate_snoc, OracleComp.iterate_succ, ih]

/-- Collect an efficiently computed unary number of sequential runs of a strict oracle-PPT program
without requiring an external output-length bound: `IsOraclePPTOn.length_le` bounds every supported
encoded result uniformly across all external oracles. -/
theorem IsOraclePPTOn.replicate
    {program : α → FunctionOracleComp Operation β} {count : α → ℕ}
    (hprogram : IsOraclePPTOn input output program)
    (hcount : ComputableInPolyTime count input encUnary) :
    IsOraclePPTOn input (encList output)
      (fun a => OracleComp.replicate (count a) (program a)) := by
  have : Finite Operation := hprogram.finite_operations
  obtain ⟨c, d, hlen⟩ := hprogram.length_le
  have hstep : IsOraclePPTOn (encProd input (encList output)) (encList output)
      (fun p : α × List β => (fun x => p.2 ++ [x]) <$> program p.1) :=
    (hprogram.preprocess (ComputableInPolyTime.fst input (encList output))).map_with
      (f := fun (p : α × List β) x => p.2 ++ [x]) (by polytime)
  have hpoly : PolyBounded (fun a => (input a).length)
      (fun a => 2 * (c * ((input a).length + 1) ^ d) + 2) := by growth_poly
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (step := fun a xs => (fun x => xs ++ [x]) <$> program a)
    hcount (ComputableInPolyTime.const []) hstep hpoly fun a xs next hnext => by
      obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      obtain ⟨State, oracle, s, s', hmem⟩ :=
        (ProbOracleComp.mem_support_iff_exists (hne := fun _ => ⟨[]⟩)).mp hr
      rw [← ProbOracleComp.runWith_eq_run_interpret] at hmem
      have hrlen := hlen a State oracle s s' r hmem
      enc_len [encList_append, List.append_nil]
  simpa only [← replicate_eq_iterate] using hloop

/-- Repeated Boolean oracle runs encoded directly as a raw bit string `encBits`. -/
theorem IsOraclePPTOn.replicate_bool
    {program : α → FunctionOracleComp Operation Bool} {count : α → ℕ}
    (hprogram : IsOraclePPTOn input encBool program)
    (hcount : ComputableInPolyTime count input encUnary) :
    IsOraclePPTOn input encBits
      (fun a => OracleComp.replicate (count a) (program a)) := by
  simpa only [id_map'] using (hprogram.replicate hcount).map ComputableInPolyTime.listToBits

end Cslib.Probability
