/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BinaryJobs
public import CslibFrontier.Computability.WordRAM.Randomized.Structured

/-!
# Public job output and randomized native prefixes

A prefix certificate records the exact ticks, final public data and emitted commands.
Its continuation can contain further public choices or rejection. The certificate
preserves the distribution of the continuation and prepends the recorded commands.

A randomized prefix of native instructions emits no commands. Its running time
can vary with its choices. The continuation gets exactly the remaining clock.

## Main results

* `Emission.nativeJobs_eq` prepends a deterministic segment’s commands.
* `nativeJobs_assemble_prefix` factors a randomized native block out of a job program.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open BinaryChoice

variable {B : Basis} {r w : ℕ} {p : List (Instruction B r)}

/-- A deterministic segment of the actual public instruction stream, with its output. -/
inductive Emission (w : ℕ) (p : List (Instruction B r)) :
    State r → State r → ℕ → List Command → Prop
  | nil (s) : Emission w p s s 0 []
  | tick {s v : State r} {cs : List Command}
      (out : emit p ⟨s.pc, s.data.regs⟩ = some cs)
      (run : stepRand w (erase p) (.running s) = pure (.running v)) : Emission w p s v 1 cs
  | seq {s u v : State r} {m n : ℕ} {xs ys : List Command}
      (left : Emission w p s u m xs) (right : Emission w p u v n ys) :
      Emission w p s v (m + n) (xs ++ ys)

/-- A native instruction with a deterministic running step emits no command. -/
private theorem Emission.native {s v : State r} {i : Instr B r} (atPC : p[s.pc]? = some (.native i))
    (run : stepRand w (erase p) (.running s) = pure (.running v)) :
    Emission w p s v 1 [] := by
  apply Emission.tick _ run
  simp [emit, atPC]

/-- A data instruction with a checked native result preserves the job output. -/
theorem Emission.op {pc : ℕ} {x y : Data r} {o : Op B r} (atPC : p[pc]? = some (.native (.op o)))
    (run : o.eval w x = some y) : Emission w p ⟨pc, x⟩ ⟨pc + 1, y⟩ 1 [] := by
  apply Emission.native atPC
  apply stepRand_op _ run
  simp [getElem?_erase, atPC]

/-- A public jump emits no command. -/
theorem Emission.jump {pc t : ℕ} (x : Data r) (atPC : p[pc]? = some (.native (.jump t))) :
    Emission w p ⟨pc, x⟩ ⟨t, x⟩ 1 [] := by
  apply Emission.native atPC
  apply stepRand_jump
  simp [getElem?_erase, atPC]

/-- A branch uses the actual register test and preserves pending output. -/
theorem Emission.branch {pc t : ℕ} (x : Data r) (c : Cond r)
    (atPC : p[pc]? = some (.native (.branch c t))) :
    Emission w p ⟨pc, x⟩ ⟨if c.Holds x then t else pc + 1, x⟩ 1 [] := by
  apply Emission.native atPC
  apply stepRand_branch
  simp [getElem?_erase, atPC]

/-- A literal bit in the named register emits one real public command in one tick. -/
theorem Emission.bit {pc : ℕ} (x : Data r) (i : Fin r) (b : Bool)
    (atPC : p[pc]? = some (.appendBit i)) (hb : x.regs i = b.toNat) :
    Emission w p ⟨pc, x⟩ ⟨pc + 1, x⟩ 1 [.bit b] := by
  apply Emission.tick
  · cases b <;> simp [emit, atPC, hb]
  · apply stepRand_jump
    simp [getElem?_erase, atPC, Instruction.erase]

private abbrev machine (w : ℕ) (B : Basis) (r : ℕ) :
    Cslib.Program.FlatMachine (instructionSet w B r) where
  Instr := Instruction B r
  op o := .native ((flatMachine w B r).op o)
  goto j := .native (.jump j)
  jumpIf c j := .native (.branch c j)
  Step p s t := Emission w p ⟨s.1, s.2⟩ ⟨t.1, t.2⟩ 1 []
  step_op := by
    intro p pc o x y hp he
    cases o with
    | inl op => exact Emission.op hp he
    | inr regs => cases he
  step_goto hp := Emission.jump _ hp
  step_jumpIf_pos := by
    intro p pc label test x hp ht
    change test.Holds x at ht
    simpa only [ht, ↓reduceIte] using Emission.branch (w := w) x test hp
  step_jumpIf_neg := by
    intro p pc label test x hp ht
    change ¬test.Holds x at ht
    simpa only [ht, ↓reduceIte] using Emission.branch (w := w) x test hp

private theorem assemble_machine (c : Code B r) (pc : ℕ) :
    Cslib.Program.Code.assemble (machine w B r) c pc = (c.assemble pc).map Instruction.native := by
  induction c generalizing pc <;>
    simp_all [Code.assemble, Cslib.Program.Code.assemble, machine, flatMachine]

private theorem of_steps {a b : ℕ × Data r} {n : ℕ}
    (h : Relation.RelatesInSteps ((machine w B r).Step p) a b n) :
    Emission w p ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ n [] := by
  induction h with
  | refl => exact Emission.nil _
  | tail _ _ _ _ last ih => exact ih.seq last

/-- A checked deterministic structured routine executes with its exact flat tick count
when placed between arbitrary instructions of the extended job-emitting program. -/
theorem Emission.assemble {c : Code B r} {x y : Data r} {n pc : ℕ} (he : Exec w c x y n)
    (placed : Cslib.Program.Contains p pc ((c.assemble pc).map Instruction.native)) :
    Emission w p ⟨pc, x⟩ ⟨pc + c.size, y⟩ n [] := by
  obtain ⟨pre, post, rfl, rfl⟩ := placed
  have run := Cslib.Program.Exec.runs (machine w B r) he pre post
  rw [assemble_machine] at run
  exact of_steps run

/-- A certified public prefix weighs every continued native path once, prepending its
actual command list and leaving the continuation's random choices untouched. -/
theorem Emission.nativeJobs_eq {s v : State r} {n : ℕ} {cs : List Command}
    (h : Emission w p s v n cs) (t : ℕ) :
    nativeJobs w p (n + t) (.running s) =
      Option.map (prepend cs) <$>
        nativeJobs w p t (.running v) := by
  induction h generalizing t with
  | nil s =>
    rw [Nat.zero_add]
    change _ = Option.map id <$> _
    simp
  | tick out run =>
    rw [Nat.one_add, nativeJobs]
    simp only [view, emitAt, out, run, pure_bind, bind_pure_comp]
  | seq left right ih₁ ih₂ =>
    rw [Nat.add_assoc, ih₁, ih₂, Functor.map_map]
    congr 1
    funext z
    cases z <;> simp [prepend, List.append_assoc]

/-- A deterministic segment that emits no commands leaves the continued paths unchanged. -/
theorem Emission.nativeJobs_eq_of_nil {s v : State r} {n : ℕ}
    (h : Emission w p s v n []) (t : ℕ) :
    nativeJobs w p (n + t) (.running s) = nativeJobs w p t (.running v) := by
  rw [h.nativeJobs_eq]
  change Option.map id <$> _ = _
  simp

/-! ## Native randomized blocks -/

private inductive JobConfig (r : ℕ)
  | failed
  | live (config : RandCfg r) (commands : List Command)

private def jobStep {B : Basis} {r : ℕ} (w : ℕ) (p : List (Instruction B r)) :
    JobConfig r → ProbComp (JobConfig r)
  | .failed => pure .failed
  | .live c prev =>
    match emitAt p (view c) with
    | none => pure .failed
    | some now => (fun d => JobConfig.live d (prev ++ now)) <$> stepRand w (erase p) c

private theorem jobStep_native {B : Basis} {r w pc : ℕ}
    {p : List (Instruction B r)} {i : Instr B r} (x : Data r)
    (hi : p[pc]? = some (.native i)) :
    jobStep w p (.live (.running ⟨pc, x⟩) []) =
      (fun d => JobConfig.live d []) <$> stepRand w (erase p) (.running ⟨pc, x⟩) := by
  simp only [jobStep, view, emitAt, emit, hi, List.nil_append]

private abbrev jobRandMachine (w : ℕ) (B : Basis) (r : ℕ) :
    Cslib.Program.RandomizedFlatMachine (evalGenericOp w) (machine w B r) where
  Config := JobConfig r
  running pc x := (.live (.running ⟨pc, x⟩) [])
  step := jobStep w
  step_op := by
    intro p pc op x m hp h
    rw [jobStep_native x hp]
    rcases op with op | ⟨dst, src⟩
    · obtain ⟨y, he, rfl⟩ := evalGenericOp_inl_eq_some_iff.mp h
      rw [stepRand_op (s := ⟨pc, x⟩) (o := op) (by simp [getElem?_erase, hp, machine,
        flatMachine]) he, map_pure, map_pure]
    · obtain ⟨hfit, rfl⟩ := evalGenericOp_inr_eq_some_iff.mp h
      rw [stepRand_rand_of_fits (s := ⟨pc, x⟩) (dst := dst) (src := src)
        (by simp [getElem?_erase, hp, machine, flatMachine]) hfit, Functor.map_map]
      rfl
  step_goto := by
    intro p pc label x hp
    rw [jobStep_native x hp, stepRand_jump (s := ⟨pc, x⟩) (t := label)
      (by simp [getElem?_erase, hp, machine])]
    simp only [map_pure]
  step_jumpIf_pos := by
    intro p pc label t x hp h
    change t.Holds x at h
    rw [jobStep_native x hp, stepRand_branch (c := t) (s := ⟨pc, x⟩) (t := label)
      (by simp [getElem?_erase, hp, machine])]
    simp only [h, ↓reduceIte, map_pure]
  step_jumpIf_neg := by
    intro p pc label t x hp h
    change ¬t.Holds x at h
    rw [jobStep_native x hp, stepRand_branch (c := t) (s := ⟨pc, x⟩) (t := label)
      (by simp [getElem?_erase, hp, machine])]
    simp only [h, ↓reduceIte, map_pure]

private def jobFinish {r : ℕ} : JobConfig r → Option (JobPath r)
  | .failed => none
  | .live c es => some ⟨view c, es⟩

private theorem jobRun_failed (t : ℕ) :
    (jobRandMachine w B r).run p t .failed = pure .failed := by
  induction t with
  | zero => exact Cslib.Program.RandomizedFlatMachine.run_zero ..
  | succ t ih =>
    rw [Cslib.Program.RandomizedFlatMachine.run_succ]
    change (pure JobConfig.failed >>= _) = _
    rwa [pure_bind]

private theorem jobRun_finish {B : Basis} {r : ℕ} (w : ℕ) (p : List (Instruction B r))
    (t : ℕ) (c : RandCfg r) (before : List Command) :
    jobFinish <$> (jobRandMachine w B r).run p t (.live c before) =
      (Option.map (prepend before)) <$> nativeJobs w p t c := by
  induction t generalizing c before with
  | zero =>
    simp only [Cslib.Program.RandomizedFlatMachine.run_zero, nativeJobs, map_pure, jobFinish,
      Option.map_some, prepend, List.append_nil]
  | succ t ih =>
    rw [Cslib.Program.RandomizedFlatMachine.run_succ, nativeJobs]
    change jobFinish <$> (jobStep w p (.live c before) >>= _) = _
    unfold jobStep
    cases he : emitAt p (view c) with
    | none => simp only [he, pure_bind, jobRun_failed, jobFinish, Option.map_none, map_pure]
    | some now =>
      simp only [he, ← bind_pure_comp, bind_assoc, pure_bind]
      apply congrArg (fun f => stepRand w (erase p) c >>= f)
      funext d
      rw [bind_pure_comp, ih]
      simp only [← bind_pure_comp, Option.map_map]
      have heq : @prepend r (before ++ now) = prepend before ∘ prepend now := by
        funext z
        cases z
        simp only [prepend, Function.comp_apply, List.append_assoc]
      rw [heq]

private theorem nativeJobs_via_run {B : Basis} {r : ℕ} (w : ℕ)
    (p : List (Instruction B r)) (t : ℕ) (c : RandCfg r) :
    nativeJobs w p t c = jobFinish <$> (jobRandMachine w B r).run p t (.live c []) := by
  rw [jobRun_finish]
  change _ = Option.map id <$> _
  simp

/-- A literal native prefix executes with its exact structured time on every path.
The job-bearing suffix starts in the resulting physical data, and only the suffix
emits private job commands. The remaining clock is charged per prefix path. -/
theorem nativeJobs_assemble_prefix {B : Basis} {r w pc T : ℕ} {c : Code B r}
    {x : Data r} {m : ProbComp (Data r × ℕ)} {p : List (Instruction B r)}
    (h : ExecRand w c x m)
    (hp : Cslib.Program.Contains p pc ((c.assemble pc).map Instruction.native))
    (hT : ∀ z ∈ m.support, z.2 ≤ T) :
    nativeJobs w p T (.running ⟨pc, x⟩) = (do
      let z ← m
      nativeJobs w p (T - z.2) (.running ⟨pc + c.size, z.1⟩)) := by
  have hasm : Cslib.Program.Contains p pc
      (Cslib.Program.Code.assemble (machine w B r) c pc) := by
    rwa [assemble_machine]
  have he := Cslib.Program.ExecRand.runRand_assemble (jobRandMachine w B r) h hasm hT
  rw [nativeJobs_via_run]
  change jobFinish <$> (jobRandMachine w B r).run p T
    ((jobRandMachine w B r).running pc x) = _
  rw [he]
  simp only [← bind_pure_comp, bind_assoc]
  apply congrArg (fun f => m >>= f)
  funext z
  rw [bind_pure_comp]
  exact (nativeJobs_via_run w p _ _).symm

end Cslib.WordRAM.RegisterTrace.Jobs
