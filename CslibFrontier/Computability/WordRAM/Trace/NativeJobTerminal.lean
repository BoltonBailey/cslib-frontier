/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeJobMass

/-!
# Exact native entry counts after job issuance

A public verifier may issue jobs before running a native randomized block. At a
fixed binary depth, the probability of returning one determines how many paths
carry the weight of those jobs. The block can start at any program counter.

## Main definitions

* `Cslib.WordRAM.RegisterTrace.BinaryChoice.pathWeight` scores accepted paths by
  their decoded jobs and assigns zero to all other paths.

## Main results

* `Cslib.WordRAM.RegisterTrace.BinaryChoice.jobMass_with_issued` computes the
  weighted count when the assembled block is followed by a native halt.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.BinaryChoice

open Jobs Cslib.Probability

/-- Give each accepted path the weight of its decoded jobs. Failure and rejection have
weight zero. -/
@[expose] def pathWeight {r : ℕ} {M : Type*} [Zero M] (cap : ℕ) (weight : List (List Bool) → M)
    (z : Option (JobPath r)) : M :=
  z.elim 0 (fun y => (y.accepted cap).elim 0 weight)

/-- A rejecting halt contributes nothing, even if some jobs have already been issued. -/
theorem pathWeight_halt_zero {r : ℕ} {M : Type*} [Zero M] (cap : ℕ)
    (weight : List (List Bool) → M) (cs : List Command) :
    pathWeight (r := r) cap weight (some ⟨.halt 0, cs⟩) = 0 := by
  simp [pathWeight, JobPath.accepted]

private theorem nativeJobs_halt_after_code {B : Basis} {r w pc fuel : ℕ}
    {p : List (Instruction B r)} {c : Code B r} {x : Data r} {out : Fin r}
    {m : ProbComp (Data r × ℕ)}
    (hRun : ExecRand w c x m)
    (hCode : Cslib.Program.Contains p pc ((c.assemble pc).map Instruction.native))
    (hHalt : p[pc + c.size]? = some (.native (.halt out)))
    (hFuel : ∀ z ∈ m.support, z.2 + 1 ≤ fuel) :
    nativeJobs w p fuel (.running ⟨pc, x⟩) =
      (fun z => some (⟨.halt (z.1.regs out), []⟩ : JobPath r)) <$> m := by
  rw [nativeJobs_assemble_prefix hRun hCode (fun z hz => (Nat.le_succ _).trans (hFuel z hz))]
  rw [← bind_pure_comp]
  apply OracleComp.bind_congr_on_support
  intro z hz
  have ht : fuel - z.2 = (fuel - z.2 - 1) + 1 := by have := hFuel z hz; omega
  rw [ht, nativeJobs_halt _ _ hHalt]

/-- An ordinary native evaluator at its real label contributes its exact fair-choice
count with the given already-issued commands. -/
theorem jobMass_with_issued {B : Basis} {M : Type*} [AddMonoid M]
    {r w pc fuel T R d cap n : ℕ} {p : List (Instruction B r)}
    {y : Data r} {entry : Code B r} {out : Fin r} {ok : Data r → Prop} {law : PMF Bool}
    (jobs : List (List Bool)) (weight : List (List Bool) → M)
    (hCap : ∀ j ∈ jobs, j.length ≤ cap)
    (hCode : Cslib.Program.Contains p pc ((entry.assemble pc).map Instruction.native))
    (hHalt : p[pc + entry.size]? = some (.native (.halt out)))
    (hEntry : ExecRandLaw w entry y ok T R (fun z => decide (z.regs out = 1)) law)
    (hDepth : AtDepth d (codeComp w entry y))
    (hMass : law true = (n : ENNReal) / 2 ^ d) (hClock : T + 1 ≤ fuel) :
    jobMass w p (fun z => pathWeight cap weight (z.map (prepend (encode jobs)))) fuel pc y =
      n • weight jobs := by
  obtain ⟨m, hRun, _, hSup, hEval⟩ := hEntry
  let accept : Data r × ℕ → Bool := fun z => decide (z.1.regs out = 1)
  have hLaw : (accept <$> m).eval = law := hEval
  have hd : AtDepth d m := hRun.codeComp_eq ▸ hDepth
  have hCount := (hd.map accept).eval_mul_eq_count true
  rw [hLaw, hMass, ENNReal.div_mul_cancel (by simp) (by simp)] at hCount
  let xs := OracleComp.interpret (spec := unifSpec) answers m
  have hOcc : (xs.map accept).count true = n := by
    rw [OracleComp.interpret_map] at hCount
    exact_mod_cast hCount.symm
  unfold jobMass
  rw [nativeJobs_halt_after_code hRun hCode hHalt
    (fun z hz => by have := (hSup z hz).2; omega), OracleComp.interpret_map,
    List.map_eq_map, List.map_map]
  have hSum := List.sum_map_eq_nsmul_single (l := xs.map accept) true
    (fun b => if b then weight jobs else 0) (fun _ h _ => by simp [h])
  change _ = (xs.map accept).count true • weight jobs at hSum
  rw [hOcc] at hSum
  rw [← hSum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply, Option.map_some, prepend, List.append_nil, pathWeight,
    Option.elim_some, JobPath.accepted, accept]
  cases z.1.regs out with
  | zero => simp
  | succ a => cases a <;> simp [decode_encode cap jobs hCap]

end Cslib.WordRAM.RegisterTrace.BinaryChoice
