/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.Structured
public import CslibFrontier.Languages.Probabilistic.Expect
public import CslibFrontier.Probability.PMF.Bind -- shake: keep
public import CslibFrontier.Probability.PMF.Event -- shake: keep
public import CslibFrontier.Probability.PMF.LoopExit
import CslibFrontier.Computability.Program.DistCodeExec
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.VisitSteps
import CslibFrontier.Tactic.SuppCases

/-!
# Expected running time for randomized word RAMs

Expected instruction counts for flat (`Program`) and structured (`Code`) randomized word RAM
programs, valued in the extended nonnegative reals `ℝ≥0∞` so expectations are total without
summability side conditions; nonsummable running-probability tails have value `⊤`.

For a flat program `p` starting at state `s`, the expected running time is defined via the
discrete tail-sum formula over clocked horizons:
`expectedTime w p s = ∑' t : ℕ, (evalRand w p t s).toOuterMeasure {cfg | ∃ u, cfg = .running u}`.
Because `.halted` and `.faulted` are absorbing, each horizon `t` contributes the probability that
execution is still running before either halt or fault after `t` steps. Summing over `t : ℕ` yields
the exact 1-step Bellman equation `expectedStepsFrom_running`, connects directly to structured
`ExecRand` trees via
`ExecRand.expectedTime_program`, reduces to a finite sum under `RandHaltsWithin`
(`RandHaltsWithin.expectedTime_eq_sum`, `expectedTime_le_of_randHaltsWithin`), and recovers exact
deterministic step counts (`Executes.expectedTime_eq`).

For structured `Code B r` programs, `expectedCodeTime` measures the expected instruction count of
`codeComp w c x` when a finite, fault-free `ExecRand` tree exists, and is `⊤` otherwise. Thus
unbounded almost-surely terminating loops can receive a conservative infinite structured cost.
For compiled code, `expectedTime` sums running probabilities up to halt or fault and counts
the final halt on success. The structured cost `expectedCodeTime` satisfies exact sequential
additivity (`expectedCodeTime_seq`), branch laws (`expectedCodeTime_branch_pos`,
`expectedCodeTime_branch_neg`, `expectedCodeTime_branch_le`), and a potential/drift bound for
`while` loops (`expectedCodeTime_loop_le_of_drift`).

## Main definitions

* `Cslib.WordRAM.AlmostSurelyHalts`: zero faults at all horizons and supremum halting probability
  equal to `1`.
* `Cslib.WordRAM.expectedStepsFrom`, `Cslib.WordRAM.expectedTime`: `ℝ≥0∞`-valued expected
  remaining instructions from a `RandCfg r` or initial `State r`.
* `Cslib.WordRAM.expectedCodeTime`: `ℝ≥0∞`-valued expected instruction count of a structured
  `Code B r`.
* `Cslib.WordRAM.RandLoopIteration`: one-step body entry, body assembly and one-step back-jump
  for both loop forms in a containing flat program.
* `Cslib.WordRAM.ExecCodeDist`: compositional structured execution certificate pairing an output
  distribution `μ : PMF (Data r)` with an expected step bound `T : ℝ≥0∞`, closed under
  single-step iteration (`ExecCodeDist.loop_iter`) and unbounded almost-surely terminating
  geometric `while` loops (`ExecCodeDist.loop_geometric`).

## Main results

* `Cslib.WordRAM.expectedStepsFrom_running`: 1-step Bellman equation for `expectedStepsFrom`.
* `Cslib.WordRAM.contains_seq_right`: right-half assembly containment for `Code.seq`.
* `Cslib.WordRAM.RandHaltsWithin.almostSurelyHalts`,
  `Cslib.WordRAM.AlmostSurelyHalts.of_expectedTime_ne_top`: sufficient conditions for almost-sure
  halting.
* `Cslib.WordRAM.RandHaltsWithin.expectedTime_eq_sum`,
  `Cslib.WordRAM.expectedTime_le_of_randHaltsWithin`: finite-horizon reduction under
  `RandHaltsWithin`.
* `Cslib.WordRAM.Executes.expectedTime_eq`: deterministic halting runs have `expectedTime = n`.
* `Cslib.WordRAM.ExecRand.expectedTime_program`: exact bridge between compiled `c.program out` and
  `expectedCodeTime`.
* `Cslib.WordRAM.expectedCodeTime_seq`, `Cslib.WordRAM.expectedCodeTime_branch_le`,
  `Cslib.WordRAM.expectedCodeTime_loop_le_of_drift`: compositional expected-time rules for
  structured `Code`.
* `Cslib.WordRAM.ExecCodeDist.loop_geometric`,
  `Cslib.WordRAM.ExecCodeDist.loop_potential`,
  `Cslib.WordRAM.expectedStepsFrom_loop_le_of_geometric`,
  `Cslib.WordRAM.ExecCodeDist.program_halts`: expected-time and almost-sure halting rules for
  geometric Las Vegas `while` loops, potential-bounded randomized loops, and structured programs.

Discrete and conditional expectation principles are classical background; see
[MitzenmacherUpfal2017], Sections 2.1, 2.3, and 2.4. The particular native tail-sum/Bellman
definitions, finite structured-execution-tree bridge and ranked-loop expected-cost formalization are
original library constructions in this module.

## References

* [M. Mitzenmacher and E. Upfal, *Probability and Computing*][MitzenmacherUpfal2017],
  Sections 2.1, 2.3, and 2.4.
-/

@[expose] public section

open scoped ENNReal

namespace Cslib

/-! ## Almost-sure halting and `ℝ≥0∞`-valued expected running time -/

namespace WordRAM

variable {B : Basis} {r : ℕ}

/-- Set of active (`.running`) configurations. -/
def RandCfg.runningSet (r : ℕ) : Set (RandCfg r) := {cfg | ∃ u, cfg = .running u}

/-- Set of cleanly halted (`.halted`) configurations. -/
def RandCfg.haltedSet (r : ℕ) : Set (RandCfg r) := {cfg | ∃ v d, cfg = .halted v d}

@[simp]
theorem RandCfg.mem_runningSet_iff {cfg : RandCfg r} :
    cfg ∈ RandCfg.runningSet r ↔ ∃ u, cfg = .running u :=
  Iff.rfl

@[simp]
theorem RandCfg.mem_haltedSet_iff {cfg : RandCfg r} :
    cfg ∈ RandCfg.haltedSet r ↔ ∃ v d, cfg = .halted v d :=
  Iff.rfl

/-- Starting from `s`, `p` never faults and halts with probability tending to `1`. -/
def AlmostSurelyHalts (w : ℕ) (p : Program B r) (s : State r) : Prop :=
  RandFaultFree w p s ∧
    (⨆ T : ℕ, (evalRand w p T s).toOuterMeasure (RandCfg.haltedSet r)) = 1

/-- Pointwise halting probability at `.halted v d` is monotone in the horizon `T`. -/
theorem evalRand_halted_mono (w : ℕ) (p : Program B r) (s : State r) (v : ℕ) (d : Data r) :
    Monotone fun T => evalRand w p T s (.halted v d) := by
  refine monotone_nat_of_le_succ fun T => ?_
  conv_rhs => rw [evalRand, runRand_add w p T 1, ProbComp.eval_bind, PMF.bind_apply]
  simp only [runRand_succ, runRand_zero, bind_pure]
  have hself : (runRand w p T (.running s)).eval (.halted v d) *
      (stepRand w p (.halted v d)).eval (.halted v d) = evalRand w p T s (.halted v d) := by
    simp [evalRand, stepRand_halted]
  exact hself ▸ le_tsum (f := fun cfg => (runRand w p T (.running s)).eval cfg *
    (stepRand w p cfg).eval (.halted v d)) (.halted v d)

/-- Halting probability is monotone in the horizon `T` because `.halted` is absorbing. -/
theorem evalRand_haltedSet_mono (w : ℕ) (p : Program B r) (s : State r) :
    Monotone fun T => (evalRand w p T s).toOuterMeasure (RandCfg.haltedSet r) := by
  intro _ _ hle
  simp only [PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun cfg => ?_
  cases cfg with
  | running _ | faulted => simp [RandCfg.haltedSet]
  | halted v d =>
    simp only [Set.indicator_of_mem (show RandCfg.halted v d ∈ RandCfg.haltedSet r from
      ⟨v, d, rfl⟩)]
    exact evalRand_halted_mono w p s v d hle

/-- Any worst-case bounded execution halts almost surely. -/
theorem RandHaltsWithin.almostSurelyHalts {w T : ℕ} {p : Program B r} {s : State r}
    (h : RandHaltsWithin w p s T) : AlmostSurelyHalts w p s :=
  ⟨h.randFaultFree, le_antisymm (iSup_le fun _ => Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
    (le_iSup_of_le T ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun cfg hmem =>
      h cfg (by rwa [support_evalRand] at hmem)).ge)⟩

/-- Expected number of remaining instructions starting from configuration `cfg`, defined via the
tail sum of active-configuration probabilities. -/
noncomputable def expectedStepsFrom (w : ℕ) (p : Program B r) (cfg : RandCfg r) : ℝ≥0∞ :=
  ∑' t : ℕ, (runRand w p t cfg).eval.toOuterMeasure {cfg' | ∃ u, cfg' = .running u}

/-- Expected running time of `p` at word size `w` from initial state `s`, valued in `ℝ≥0∞`. -/
noncomputable def expectedTime (w : ℕ) (p : Program B r) (s : State r) : ℝ≥0∞ :=
  ∑' t : ℕ, (evalRand w p t s).toOuterMeasure {cfg | ∃ u, cfg = .running u}

theorem expectedTime_eq_expectedStepsFrom (w : ℕ) (p : Program B r) (s : State r) :
    expectedTime w p s = expectedStepsFrom w p (.running s) :=
  rfl

@[simp]
theorem expectedStepsFrom_halted (w : ℕ) (p : Program B r) (v : ℕ) (d : Data r) :
    expectedStepsFrom w p (.halted v d) = 0 := by
  simp [expectedStepsFrom, PMF.toOuterMeasure_pure_apply]

@[simp]
theorem expectedStepsFrom_faulted (w : ℕ) (p : Program B r) :
    expectedStepsFrom w p .faulted = 0 := by
  simp [expectedStepsFrom, PMF.toOuterMeasure_pure_apply]

/-- 1-step Bellman equation: an active state `s` incurs `1` immediate step plus the expected
remaining steps from `stepRand w p (.running s)`. -/
theorem expectedStepsFrom_running (w : ℕ) (p : Program B r) (s : State r) :
    expectedStepsFrom w p (.running s) =
      1 + ProbComp.expect (stepRand w p (.running s)) (expectedStepsFrom w p) := by
  simpa only [expectedStepsFrom, ProbComp.expect,
      Set.indicator_of_mem (show RandCfg.running s ∈ {cfg' | ∃ u, cfg' = .running u} from
        ⟨s, rfl⟩), Pi.one_apply] using
    Probability.PMF.tsum_toOuterMeasure_eq_indicator_add
      (step := fun cfg => (stepRand w p cfg).eval)
      (run := fun t cfg => (runRand w p t cfg).eval)
      (E := {cfg' | ∃ u, cfg' = .running u}) (a := .running s)
      (by rw [runRand_zero, ProbComp.eval_pure])
      (fun t => by simp only [runRand_succ, ProbComp.eval_bind])

/-- Under `RandFaultFree`, every horizon partitions probability `1` between `.running` and
`.halted`. -/
theorem RandFaultFree.running_add_halted_eq_one {w : ℕ} {p : Program B r} {s : State r}
    (hf : RandFaultFree w p s) (t : ℕ) :
    (evalRand w p t s).toOuterMeasure {cfg | ∃ u, cfg = .running u} +
      (evalRand w p t s).toOuterMeasure (RandCfg.haltedSet r) = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  refine (tsum_congr fun cfg => ?_).trans (evalRand w p t s).tsum_coe
  cases cfg with
  | running _ | halted _ _ => simp [RandCfg.haltedSet]
  | faulted => simp [RandCfg.haltedSet, hf.evalRand_faulted_eq_zero t]

/-- A fault-free execution with finite expected running time halts almost surely. -/
theorem AlmostSurelyHalts.of_expectedTime_ne_top {w : ℕ} {p : Program B r} {s : State r}
    (hf : RandFaultFree w p s) (htop : expectedTime w p s ≠ ⊤) :
    AlmostSurelyHalts w p s := by
  refine ⟨hf, le_antisymm (iSup_le fun _ => Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
    (tsub_eq_zero_iff_le.mp <| by_contra fun hne => htop <| top_unique ?_)⟩
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hne]
  refine tsum_le_tsum fun t => tsub_le_iff_right.mpr ?_
  have hpart := hf.running_add_halted_eq_one t
  exact hpart.ge.trans <| add_le_add le_rfl <|
    le_iSup (fun k => (evalRand w p k s).toOuterMeasure (RandCfg.haltedSet r)) t

/-- Under `RandHaltsWithin w p s T`, the active-configuration tail sum vanishes from `T` onward and
reduces to a finite sum over `Finset.range T`. -/
theorem RandHaltsWithin.expectedTime_eq_sum {w T : ℕ} {p : Program B r} {s : State r}
    (h : RandHaltsWithin w p s T) :
    expectedTime w p s =
      ∑ t ∈ Finset.range T,
        (evalRand w p t s).toOuterMeasure {cfg | ∃ u, cfg = .running u} := by
  rw [expectedTime, tsum_eq_sum (s := Finset.range T)]
  intro t ht
  rw [evalRand_eq_of_randHaltsWithin h (Nat.le_of_not_lt (Finset.mem_range.not.mp ht)),
    PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  rintro _ hmem ⟨u, rfl⟩
  rw [support_evalRand] at hmem
  obtain ⟨_, _, hvd⟩ := h _ hmem
  cases hvd

/-- A worst-case step bound `RandHaltsWithin w p s T` immediately bounds `expectedTime` by `T`. -/
theorem expectedTime_le_of_randHaltsWithin {w T : ℕ} {p : Program B r} {s : State r}
    (h : RandHaltsWithin w p s T) :
    expectedTime w p s ≤ T :=
  h.expectedTime_eq_sum.trans_le (Probability.PMF.sum_toOuterMeasure_range_le _ _ T)

/-- Along any deterministic `Runs` of length `m`, `expectedStepsFrom` adds `m` to the expected
remaining steps at the destination state. -/
theorem Runs.expectedStepsFrom_eq {w m : ℕ} {p : Program B r} {s t : State r}
    (hrun : Runs w p s t m) :
    expectedStepsFrom w p (.running s) = m + expectedStepsFrom w p (.running t) := by
  induction hrun using Relation.RelatesInSteps.head_induction_on with
  | hrefl => simp
  | @hhead s u m' hsc _ ih =>
    rw [expectedStepsFrom_running, stepRand_of_step_eq_next hsc, ProbComp.expect_pure, ih,
      Nat.cast_add, Nat.cast_one, add_comm (m' : ℝ≥0∞) 1, add_assoc]

/-- Any deterministic halting execution `Executes w p s v n` has exact expected running time `n`. -/
theorem Executes.expectedTime_eq {w n : ℕ} {p : Program B r} {s : State r} {v : ℕ}
    (h : Executes w p s v n) :
    expectedTime w p s = n := by
  obtain ⟨t, m, hrun, hhalt, rfl⟩ := h
  rw [expectedTime_eq_expectedStepsFrom, hrun.expectedStepsFrom_eq, expectedStepsFrom_running,
    stepRand_of_step_eq_halt hhalt, ProbComp.expect_pure, expectedStepsFrom_halted, add_zero,
    Nat.cast_add, Nat.cast_one]

/-! ## Structured `expectedCodeTime` and compilation bridge -/

private theorem wordRAMControlLayout (w : ℕ) (p : Program B r) :
    Program.CodeControlLayout (Op := GenericOp B r) (Cond := Cond r) (σ := Data r) Cond.Holds
      (fun pc (c : Code B r) => p.Contains pc (c.assemble pc))
      (fun pc₁ pc₂ x => stepRand w p (.running ⟨pc₁, x⟩) = pure (.running ⟨pc₂, x⟩)) :=
  Program.CodeControlLayout.ofFlatMachine (flatMachine 0 B r) Cond.Holds p _ (fun _ _ => rfl)
    (fun {pc _ x} h => stepRand_jump (s := ⟨pc, x⟩) h)
    (fun {pc _ _ x} h hc => by simp [stepRand_branch (s := ⟨pc, x⟩) h, hc])
    (fun {pc _ _ x} h hc => by simp [stepRand_branch (s := ⟨pc, x⟩) h, hc])

/-- Extract the right half of a `Code.seq` containment witness at offset `pc + c₁.size`. -/
theorem contains_seq_right {c₁ c₂ : Code B r} {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc ((Code.seq c₁ c₂).assemble pc)) :
    p.Contains (pc + c₁.size) (c₂.assemble (pc + c₁.size)) :=
  (wordRAMControlLayout 0 p).seq_right hp

/-- The branch into a loop body and the jump back after the body each take one instruction.
The two loop forms place the body at different addresses. -/
structure RandLoopIteration (w : ℕ) (p : Program B r) (pc : ℕ) (x : Data r)
    (body : Code B r) where
  /-- Address of the first body instruction. -/
  start : ℕ
  /-- The loop guard sends control to the body in one step. -/
  enter : stepRand w p (.running ⟨pc, x⟩) = pure (.running ⟨start, x⟩)
  /-- The complete assembled body starts at the entry address. -/
  contains : p.Contains start (body.assemble start)
  /-- The instruction after the body jumps to the guard. -/
  back (y : Data r) : stepRand w p (.running ⟨start + body.size, y⟩) = pure (.running ⟨pc, y⟩)

/-- A while loop enters its body when the guard holds. -/
@[no_expose] def RandLoopIteration.ofLoop {w : ℕ} {cond : Cond r} {body : Code B r} {x : Data r}
    {p : Program B r} {pc : ℕ} (hc : cond.Holds x)
    (hp : p.Contains pc ((Code.loop cond body).assemble pc)) : RandLoopIteration w p pc x body :=
  let L := wordRAMControlLayout w p
  ⟨pc + 2, L.loop_enter hp hc, L.loop_body hp, fun _ => L.loop_back hp⟩

/-- An until loop enters its body when the guard fails. -/
@[no_expose]
def RandLoopIteration.ofLoopUntil {w : ℕ} {cond : Cond r} {body : Code B r} {x : Data r}
    {p : Program B r} {pc : ℕ} (hc : ¬cond.Holds x)
    (hp : p.Contains pc ((Code.loopUntil cond body).assemble pc)) :
    RandLoopIteration w p pc x body :=
  let L := wordRAMControlLayout w p
  ⟨pc + 1, L.loopUntil_enter hp hc, L.loopUntil_body hp, fun _ => L.loopUntil_back hp⟩

attribute [local simp] ProbComp.expect_const_add ProbComp.expect_add_const

private theorem pc_branch_pos (pc : ℕ) (cond : Cond r) (pos neg : Code B r) :
    pc + neg.size + 2 + pos.size = pc + (Code.branch cond pos neg).size := by
  simp only [Code.size, Cslib.Program.Code.size]
  omega

private theorem expectedStepsFrom_iteration {w : ℕ} {p : Program B r} {pc exit : ℕ}
    {x : Data r} {body : Code B r} {mb : ProbComp (Data r × ℕ)}
    {ml : Data r → ProbComp (Data r × ℕ)}
    (iter : RandLoopIteration w p pc x body)
    (hb : expectedStepsFrom w p (.running ⟨iter.start, x⟩) =
      ProbComp.expect mb fun z => (z.2 : ℝ≥0∞) +
        expectedStepsFrom w p (.running ⟨iter.start + body.size, z.1⟩))
    (hl : ∀ z ∈ mb.support, expectedStepsFrom w p (.running ⟨pc, z.1⟩) =
      ProbComp.expect (ml z.1) fun u =>
        (u.2 : ℝ≥0∞) + expectedStepsFrom w p (.running ⟨exit, u.1⟩)) :
    expectedStepsFrom w p (.running ⟨pc, x⟩) =
      ProbComp.expect (do
        let z₁ ← mb
        let z₂ ← ml z₁.1
        pure (z₂.1, z₁.2 + z₂.2 + 2)) fun z =>
          (z.2 : ℝ≥0∞) + expectedStepsFrom w p (.running ⟨exit, z.1⟩) := by
  rw [expectedStepsFrom_running, iter.enter, ProbComp.expect_pure, hb, ProbComp.expect_bind,
    ← ProbComp.expect_const_add]
  refine ProbComp.expect_congr_on_support fun z₁ hz₁ => ?_
  rw [expectedStepsFrom_running, iter.back z₁.1, ProbComp.expect_pure, hl z₁ hz₁,
    ProbComp.expect_bind, ← add_assoc, ← add_assoc, add_comm 1 (z₁.2 : ℝ≥0∞),
    add_assoc (z₁.2 : ℝ≥0∞) 1 1, one_add_one_eq_two, ← ProbComp.expect_const_add]
  exact ProbComp.expect_congr_on_support fun z₂ _ => by
    simp only [ProbComp.expect_pure, Nat.cast_add, Nat.cast_ofNat]
    ring

/-- Along an assembled structured execution `ExecRand w c x m` inside `p`, the expected remaining
steps from `⟨pc, x⟩` equal the expected step count of `m` plus the expected continuation steps from
`⟨pc + c.size, y⟩`. -/
theorem ExecRand.expectedStepsFrom_assemble {w : ℕ} {c : Code B r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRand w c x m) {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc (c.assemble pc)) :
    expectedStepsFrom w p (.running ⟨pc, x⟩) =
      ProbComp.expect m (fun z =>
        (z.2 : ℝ≥0∞) + expectedStepsFrom w p (.running ⟨pc + c.size, z.1⟩)) := by
  induction h generalizing pc with
  | skip => simp [Code.size]
  | op ho =>
    rw [expectedStepsFrom_running, stepRand_op hp.head ho]
    simp [Code.size]
  | @rand dst src x hfit =>
    rw [expectedStepsFrom_running, stepRand_rand_of_fits hp.head hfit, ProbComp.expect_bind,
      ProbComp.expect_bind]
    simp [Code.size, Cslib.Program.Code.size]
  | @seq c₁ c₂ x m₁ m₂ _ _ ih₁ ih₂ =>
    rw [ih₁ hp.append_left, ProbComp.expect_bind]
    refine ProbComp.expect_congr_on_support fun z₁ hz₁ => ?_
    rw [ih₂ z₁ hz₁ (contains_seq_right hp), ProbComp.expect_bind, ← ProbComp.expect_const_add]
    exact ProbComp.expect_congr_on_support fun z₂ _ => by
      simp [Code.size, Cslib.Program.Code.size, add_assoc]
  | @branch_pos cond pos neg x m hc _ ih =>
    let L := wordRAMControlLayout w p
    rw [expectedStepsFrom_running, L.branch_pos_enter hp hc, ProbComp.expect_pure,
      ih (L.branch_pos_contains hp), ProbComp.expect_map, ← ProbComp.expect_const_add,
      pc_branch_pos]
    exact ProbComp.expect_congr_on_support fun z _ => by
      simp only [Nat.cast_add, Nat.cast_one]
      ac_rfl
  | @branch_neg cond pos neg x m hc _ ih =>
    let L := wordRAMControlLayout w p
    rw [expectedStepsFrom_running, L.branch_neg_enter hp hc, ProbComp.expect_pure,
      ih (L.branch_neg_contains hp), ProbComp.expect_map, ← ProbComp.expect_const_add]
    refine ProbComp.expect_congr_on_support fun z _ => ?_
    rw [expectedStepsFrom_running, L.branch_neg_jump hp, ProbComp.expect_pure]
    simp only [Nat.cast_add, Nat.cast_ofNat]
    rw [show (2 : ℝ≥0∞) = 1 + 1 from one_add_one_eq_two.symm]
    ac_rfl
  | @loop_exit cond body x hc =>
    let L := wordRAMControlLayout w p
    rw [expectedStepsFrom_running, L.loop_exit_enter hp hc, ProbComp.expect_pure,
      expectedStepsFrom_running, L.loop_exit_jump hp, ProbComp.expect_pure,
      ProbComp.expect_pure, Nat.cast_ofNat, ← add_assoc, one_add_one_eq_two]
  | loop_iter hc _ _ ihb ihl =>
    let iter := RandLoopIteration.ofLoop (w := w) hc hp
    exact expectedStepsFrom_iteration iter (ihb iter.contains) fun z hz => ihl z hz hp
  | loopUntil_exit hc =>
    simpa [ProbComp.expect_pure] using
      Runs.expectedStepsFrom_eq
        (Exec.runs (Cslib.Program.Exec.loopUntil_exit (I := instructionSet w B r) hc) hp)
  | loopUntil_iter hc _ _ ihb ihl =>
    let iter := RandLoopIteration.ofLoopUntil (w := w) hc hp
    exact expectedStepsFrom_iteration iter (ihb iter.contains) fun z hz => ihl z hz hp

/-- Exact bridge: compiling `c` with `c.program out` adds `1` (for the final `halt out`
instruction) to the expected step count of `ExecRand w c x m`. -/
theorem ExecRand.expectedTime_program {w : ℕ} {c : Code B r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRand w c x m) (out : Fin r) :
    expectedTime w (c.program out) ⟨0, x⟩ =
      ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) + 1 := by
  rw [expectedTime_eq_expectedStepsFrom,
    h.expectedStepsFrom_assemble (Program.Contains.self (c.program out)).append_left,
    ← ProbComp.expect_add_const]
  refine ProbComp.expect_congr_on_support fun z _ => ?_
  have hhalt : (c.program out)[0 + c.size]? = some (.halt out) := by simp [Code.program]
  rw [expectedStepsFrom_running, stepRand_halt (s := ⟨0 + c.size, z.1⟩) hhalt]
  simp

/-- When some `ExecRand w c x m` exists, `codeComp w c x` satisfies `ExecRand`. -/
theorem codeComp_execRand {w : ℕ} {c : Code B r} {x : Data r}
    (hex : ∃ m, ExecRand w c x m) : ExecRand w c x (codeComp w c x) := by
  obtain ⟨m, hm⟩ := hex
  rwa [hm.codeComp_eq]

/-- Structured instruction count excluding the final halt. This finite-tree convention assigns
`⊤` when there is no finite fault-free `ExecRand` tree, even for a loop of finite mean cost. -/
noncomputable def expectedCodeTime (w : ℕ) (c : Code B r) (x : Data r) : ℝ≥0∞ :=
  open Classical in
  if ∃ m, ExecRand w c x m then
    ProbComp.expect (codeComp w c x) (fun z => (z.2 : ℝ≥0∞))
  else ⊤

theorem ExecRand.expectedCodeTime_eq {w : ℕ} {c : Code B r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRand w c x m) :
    expectedCodeTime w c x = ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) := by
  classical
  have hex : ∃ m', ExecRand w c x m' := ⟨m, h⟩
  simp only [expectedCodeTime, hex, ↓reduceIte, h.codeComp_eq]

theorem expectedCodeTime_eq_top {w : ℕ} {c : Code B r} {x : Data r}
    (h : ¬∃ m, ExecRand w c x m) : expectedCodeTime w c x = ⊤ := by
  classical
  simp only [expectedCodeTime, h, ↓reduceIte]

theorem Exec.expectedCodeTime_eq {w n : ℕ} {c : Code B r} {x y : Data r}
    (h : Exec w c x y n) :
    expectedCodeTime w c x = n := by
  rw [h.execRand.expectedCodeTime_eq, ProbComp.expect_pure]

theorem expectedCodeTime_program {w : ℕ} {c : Code B r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRand w c x m) (out : Fin r) :
    expectedTime w (c.program out) ⟨0, x⟩ = expectedCodeTime w c x + 1 := by
  rw [h.expectedTime_program, h.expectedCodeTime_eq]

@[simp]
theorem expectedCodeTime_op {w : ℕ} {o : Op B r} {x y : Data r} (ho : o.eval w x = some y) :
    expectedCodeTime w (.op o) x = 1 := by
  simpa only [Nat.cast_one] using (Exec.op ho).expectedCodeTime_eq

@[simp]
theorem expectedCodeTime_rand {w : ℕ} {dst src : Fin r} {x : Data r} (h : Fits w (x.regs src)) :
    expectedCodeTime (B := B) w (.rand dst src) x = 1 := by
  rw [(ExecRand.rand (B := B) (dst := dst) h).expectedCodeTime_eq, ProbComp.expect_bind]
  simp only [ProbComp.expect_pure, Nat.cast_one, ProbComp.expect_const]

private theorem expectedCodeTime_bind_steps {w d : ℕ} {c₁ c₂ c : Code B r} {x : Data r}
    {m₁ : ProbComp (Data r × ℕ)} (h₁ : ExecRand w c₁ x m₁)
    (hbuild : ∀ m₂ : Data r → ProbComp (Data r × ℕ),
      (∀ z ∈ m₁.support, ExecRand w c₂ z.1 (m₂ z.1)) →
      ExecRand w c x (do let z₁ ← m₁; let z₂ ← m₂ z₁.1; pure (z₂.1, z₁.2 + z₂.2 + d)))
    (hinv : ∀ z ∈ m₁.support, (∃ m, ExecRand w c x m) → ∃ m₂, ExecRand w c₂ z.1 m₂) :
    expectedCodeTime w c x =
      expectedCodeTime w c₁ x + d + ProbComp.expect m₁ (fun z => expectedCodeTime w c₂ z.1) := by
  classical
  by_cases h₂ : ∀ z ∈ m₁.support, ∃ m₂, ExecRand w c₂ z.1 m₂
  · have h₂_comp := fun z hz => codeComp_execRand (h₂ z hz)
    rw [(hbuild _ h₂_comp).expectedCodeTime_eq, h₁.expectedCodeTime_eq, ProbComp.expect_bind,
      ← ProbComp.expect_add_const, ← ProbComp.expect_add]
    refine ProbComp.expect_congr_on_support fun z hz => ?_
    rw [ProbComp.expect_bind, (h₂_comp z hz).expectedCodeTime_eq, ← ProbComp.expect_const_add]
    exact ProbComp.expect_congr_on_support fun _ _ => by
      simp only [ProbComp.expect_pure, Nat.cast_add]
      ac_rfl
  · simp only [not_forall] at h₂
    obtain ⟨z₀, hz₀, hnot₂⟩ := h₂
    rw [expectedCodeTime_eq_top (fun hm => hnot₂ (hinv z₀ hz₀ hm)),
      ProbComp.expect_eq_top_of_mem_support hz₀ (expectedCodeTime_eq_top hnot₂), add_top]

/-- Sequential additivity of `expectedCodeTime`: when `c₁` executes via `m₁`, the expected time of
`Code.seq c₁ c₂` equals the expected time of `c₁` plus the `m₁`-expected time of `c₂`. -/
theorem expectedCodeTime_seq {w : ℕ} {c₁ c₂ : Code B r} {x : Data r}
    {m₁ : ProbComp (Data r × ℕ)} (h₁ : ExecRand w c₁ x m₁) :
    expectedCodeTime w (.seq c₁ c₂) x =
      expectedCodeTime w c₁ x + ProbComp.expect m₁ (fun z => expectedCodeTime w c₂ z.1) := by
  simpa only [Nat.cast_zero, add_zero] using
    expectedCodeTime_bind_steps (d := 0) h₁ (fun _ => h₁.seq) fun z₀ hz₀ ⟨_, hm⟩ => by
      obtain ⟨_, _, h₁', h₂', _⟩ := Cslib.Program.ExecRand.seq_inv hm
      obtain rfl := h₁.unique h₁'
      exact ⟨_, h₂' z₀ hz₀⟩

/-- Sequential additivity after a deterministic prefix `Exec w c₁ x y n₁`. -/
theorem expectedCodeTime_seq_of_exec {w n₁ : ℕ} {c₁ c₂ : Code B r} {x y : Data r}
    (h₁ : Exec w c₁ x y n₁) :
    expectedCodeTime w (.seq c₁ c₂) x = n₁ + expectedCodeTime w c₂ y := by
  rw [expectedCodeTime_seq h₁.execRand, h₁.expectedCodeTime_eq, ProbComp.expect_pure]

private theorem expectedCodeTime_step_map {w d : ℕ} {c₁ c : Code B r} {x : Data r}
    (hbuild : ∀ m, ExecRand w c₁ x m → ExecRand w c x ((fun z => (z.1, z.2 + d)) <$> m))
    (hinv : (∃ m, ExecRand w c x m) → ∃ m, ExecRand w c₁ x m) :
    expectedCodeTime w c x = expectedCodeTime w c₁ x + d := by
  classical
  by_cases h₁ : ∃ m, ExecRand w c₁ x m
  · obtain ⟨m, hm⟩ := h₁
    rw [(hbuild m hm).expectedCodeTime_eq, hm.expectedCodeTime_eq, ProbComp.expect_map]
    simp
  · simp only [expectedCodeTime, mt hinv h₁, h₁, ↓reduceIte, top_add]

theorem expectedCodeTime_branch_pos {w : ℕ} {cond : Cond r} {pos neg : Code B r} {x : Data r}
    (hc : cond.Holds x) :
    expectedCodeTime w (.branch cond pos neg) x = expectedCodeTime w pos x + 1 := by
  simpa only [Nat.cast_one] using expectedCodeTime_step_map (d := 1)
    (fun _ hm => hm.branch_pos hc) (fun ⟨_, hm⟩ => Cslib.Program.ExecRand.exists_branch_pos hm hc)

theorem expectedCodeTime_branch_neg {w : ℕ} {cond : Cond r} {pos neg : Code B r} {x : Data r}
    (hc : ¬cond.Holds x) :
    expectedCodeTime w (.branch cond pos neg) x = expectedCodeTime w neg x + 2 := by
  simpa only [Nat.cast_ofNat] using expectedCodeTime_step_map (d := 2)
    (fun _ hm => hm.branch_neg hc) (fun ⟨_, hm⟩ => Cslib.Program.ExecRand.exists_branch_neg hm hc)

/-- Branch convexity / uniform upper bound on `expectedCodeTime (.branch cond pos neg)`. -/
theorem expectedCodeTime_branch_le {w : ℕ} {cond : Cond r} {pos neg : Code B r} {x : Data r}
    {B_steps : ℝ≥0∞}
    (hpos : cond.Holds x → expectedCodeTime w pos x + 1 ≤ B_steps)
    (hneg : ¬cond.Holds x → expectedCodeTime w neg x + 2 ≤ B_steps) :
    expectedCodeTime w (.branch cond pos neg) x ≤ B_steps := by
  by_cases hc : cond.Holds x
  · rw [expectedCodeTime_branch_pos hc]
    exact hpos hc
  · rw [expectedCodeTime_branch_neg hc]
    exact hneg hc

/-- Convex combination of branch expected times under a random input distribution `m`. -/
theorem expect_expectedCodeTime_branch {w : ℕ} {cond : Cond r} {pos neg : Code B r}
    (m : ProbComp (Data r)) :
    ProbComp.expect m (fun x => expectedCodeTime w (.branch cond pos neg) x) =
      ProbComp.expect m (fun x =>
        open Classical in
        if cond.Holds x then expectedCodeTime w pos x + 1 else expectedCodeTime w neg x + 2) :=
  ProbComp.expect_congr_on_support fun x _ => by
    by_cases hc : cond.Holds x <;>
      simp [hc, expectedCodeTime_branch_pos, expectedCodeTime_branch_neg]

theorem expectedCodeTime_loop_exit {w : ℕ} {cond : Cond r} {body : Code B r} {x : Data r}
    (hc : ¬cond.Holds x) :
    expectedCodeTime w (.loop cond body) x = 2 := by
  rw [(ExecRand.loop_exit (body := body) hc).expectedCodeTime_eq, ProbComp.expect_pure]
  rfl

theorem expectedCodeTime_loop_iter {w : ℕ} {cond : Cond r} {body : Code B r} {x : Data r}
    {mb : ProbComp (Data r × ℕ)} (hc : cond.Holds x) (hb : ExecRand w body x mb) :
    expectedCodeTime w (.loop cond body) x =
      expectedCodeTime w body x + 2 +
        ProbComp.expect mb (fun z => expectedCodeTime w (.loop cond body) z.1) := by
  simpa only [Nat.cast_ofNat] using expectedCodeTime_bind_steps (d := 2) hb
    (fun _ => ExecRand.loop_iter hc hb)
    fun _ hz ⟨_, hm⟩ => Cslib.Program.ExecRand.loop_continuation hm hc hb hz

/-- Potential/drift bound for `Code.loop`: if an invariant `I` holds, every iteration decreases a
well-founded `ℕ` ranking `Φ`, and the expected single-iteration cost `(z.2 : ℝ≥0∞) + 2` plus next
potential `Ψ z.1` is at most `Ψ s`, then the loop executes cleanly (`∃ m, ExecRand ...`) and its
`expectedCodeTime` is at most `Ψ x + 2` (accounting for the final `2`-step loop exit). -/
theorem expectedCodeTime_loop_le_of_drift {w : ℕ} {cond : Cond r} {body : Code B r}
    (I : Data r → Prop) (Φ : Data r → ℕ) (Ψ : Data r → ℝ≥0∞) {x : Data r}
    (hx : I x)
    (hstep : ∀ s, I s → cond.Holds s →
      ∃ mb, ExecRand w body s mb ∧
        (∀ z ∈ mb.support, I z.1 ∧ Φ z.1 < Φ s) ∧
        ProbComp.expect mb (fun z => (z.2 : ℝ≥0∞) + 2 + Ψ z.1) ≤ Ψ s) :
    (∃ m, ExecRand w (.loop cond body) x m) ∧
      expectedCodeTime w (.loop cond body) x ≤ Ψ x + 2 := by
  have hstrong : ∀ k s, Φ s = k → I s →
      (∃ m, ExecRand w (.loop cond body) s m) ∧
        expectedCodeTime w (.loop cond body) s ≤ Ψ s + 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro s rfl hs
      by_cases hc : cond.Holds s
      · obtain ⟨mb, hb, hsup, hdrift⟩ := hstep s hs hc
        have hrec := fun z hz => ih (Φ z.1) (hsup z hz).2 z.1 rfl (hsup z hz).1
        refine ⟨⟨_, ExecRand.loop_iter hc hb fun z hz => codeComp_execRand (hrec z hz).1⟩, ?_⟩
        rw [expectedCodeTime_loop_iter hc hb, hb.expectedCodeTime_eq]
        refine (add_le_add le_rfl (ProbComp.expect_mono_on_support fun z hz =>
          (hrec z hz).2)).trans ?_
        rw [add_right_comm _ 2 _, ← ProbComp.expect_add]
        have heq : ProbComp.expect mb (fun z => (z.2 : ℝ≥0∞) + (Ψ z.1 + 2)) =
            ProbComp.expect mb (fun z => (z.2 : ℝ≥0∞) + 2 + Ψ z.1) :=
          ProbComp.expect_congr_on_support fun _ _ => by ac_rfl
        exact heq ▸ add_le_add hdrift le_rfl
      · exact ⟨⟨_, ExecRand.loop_exit hc⟩, expectedCodeTime_loop_exit hc ▸ le_add_self⟩
  exact hstrong (Φ x) x rfl hx

/-! ## Distributional structured execution (`ExecCodeDist`) and geometric Las Vegas loops -/

/-- Non-faulting structured randomized executions transfer instruction-for-instruction along any
defined-evaluation basis simulation `ψ : B.Simulates B'`. -/
theorem ExecRand.mapSimulates {B' : Basis} (ψ : B.Simulates B') {w : ℕ} {c : Code B r}
    {x : Data r} {m : ProbComp (Data r × ℕ)} (h : ExecRand w c x m) :
    ExecRand w (c.mapSimulates ψ) x m := by
  induction h with
  | skip => exact Cslib.Program.ExecRand.skip
  | op ho => exact .op (Op.eval_mapSimulates_of_some ψ ho)
  | rand hfit => exact .rand hfit
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loopUntil_exit hc => exact Cslib.Program.ExecRand.loopUntil_exit hc
  | loopUntil_iter hc _ _ ihb ihl => exact Cslib.Program.ExecRand.loopUntil_iter hc ihb ihl
  | loop_exit hc => exact .loop_exit hc
  | loop_iter hc _ _ ihb ihl => exact .loop_iter hc ihb ihl

/-- Finite-horizon approximation of `expectedStepsFrom`: expected number of active (`.running`)
steps within the first `N` steps starting from configuration `cfg`. -/
noncomputable def expectedStepsWithin (w : ℕ) (p : Program B r) (N : ℕ) (cfg : RandCfg r) :
    ℝ≥0∞ :=
  ∑ t ∈ Finset.range N, (runRand w p t cfg).eval.toOuterMeasure {cfg' | ∃ u, cfg' = .running u}

@[simp]
theorem expectedStepsWithin_zero (w : ℕ) (p : Program B r) (cfg : RandCfg r) :
    expectedStepsWithin w p 0 cfg = 0 := by
  simp [expectedStepsWithin]

@[simp]
theorem expectedStepsWithin_halted (w : ℕ) (p : Program B r) (N v : ℕ) (d : Data r) :
    expectedStepsWithin w p N (.halted v d) = 0 := by
  simp [expectedStepsWithin, PMF.toOuterMeasure_pure_apply]

@[simp]
theorem expectedStepsWithin_faulted (w : ℕ) (p : Program B r) (N : ℕ) :
    expectedStepsWithin w p N .faulted = 0 := by
  simp [expectedStepsWithin, PMF.toOuterMeasure_pure_apply]

theorem expectedStepsWithin_mono (w : ℕ) (p : Program B r) (cfg : RandCfg r) :
    Monotone fun N => expectedStepsWithin w p N cfg := by
  intro N₁ N₂ hN
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hN)

theorem iSup_expectedStepsWithin (w : ℕ) (p : Program B r) (cfg : RandCfg r) :
    (⨆ N : ℕ, expectedStepsWithin w p N cfg) = expectedStepsFrom w p cfg :=
  (ENNReal.tsum_eq_iSup_nat).symm

theorem expectedStepsWithin_le_expectedStepsFrom (w : ℕ) (p : Program B r) (N : ℕ)
    (cfg : RandCfg r) :
    expectedStepsWithin w p N cfg ≤ expectedStepsFrom w p cfg := by
  rw [← iSup_expectedStepsWithin]
  exact le_iSup (fun K => expectedStepsWithin w p K cfg) N

/-- 1-step horizon recursion for `expectedStepsWithin`: at horizon `N + 1`, an active state `s`
incurs `1` step plus the `N`-step continuation expectation. -/
theorem expectedStepsWithin_running_succ (w : ℕ) (p : Program B r) (N : ℕ) (s : State r) :
    expectedStepsWithin w p (N + 1) (.running s) =
      1 + ProbComp.expect (stepRand w p (.running s)) (expectedStepsWithin w p N) := by
  simpa only [expectedStepsWithin, ProbComp.expect,
      Set.indicator_of_mem (show RandCfg.running s ∈ {cfg' | ∃ u, cfg' = .running u} from
        ⟨s, rfl⟩), Pi.one_apply] using
    Probability.PMF.sum_toOuterMeasure_range_succ
      (step := fun cfg => (stepRand w p cfg).eval)
      (run := fun t cfg => (runRand w p t cfg).eval)
      (E := {cfg' | ∃ u, cfg' = .running u}) (a := .running s)
      (by rw [runRand_zero, ProbComp.eval_pure])
      (fun t => by simp only [runRand_succ, ProbComp.eval_bind]) N

theorem expectedStepsWithin_running_le (w : ℕ) (p : Program B r) (N : ℕ) (s : State r) :
    expectedStepsWithin w p N (.running s) ≤
      1 + ProbComp.expect (stepRand w p (.running s)) (expectedStepsWithin w p N) := by
  cases N with
  | zero => simp
  | succ N =>
    rw [expectedStepsWithin_running_succ]
    gcongr
    exact ProbComp.expect_mono fun cfg => expectedStepsWithin_mono w p cfg (Nat.le_succ N)

private theorem evalRand_faulted_eq_zero_of_step {w : ℕ} {p : Program B r} {s s' : State r}
    (hstep : stepRand w p (.running s) = pure (.running s')) {T : ℕ}
    (hcont : ∀ k, k + 1 ≤ T → ∀ t ≤ k, evalRand w p t s' .faulted = 0) :
    ∀ t ≤ T, evalRand w p t s .faulted = 0
  | 0, _ => by simp [evalRand]
  | k + 1, hk => by
    rw [evalRand, runRand_succ, hstep, pure_bind]
    exact hcont k hk k le_rfl

private theorem iSup_evalRand_halted_le_of_step {w : ℕ} {p : Program B r} {s s' : State r}
    (hstep : stepRand w p (.running s) = pure (.running s')) (v : ℕ) (d : Data r) :
    (⨆ T : ℕ, evalRand w p T s' (.halted v d)) ≤ ⨆ T : ℕ, evalRand w p T s (.halted v d) := by
  refine iSup_le fun T => le_iSup_of_le (T + 1) ?_
  simp only [evalRand, runRand_succ, hstep, pure_bind, le_rfl]

private theorem expectedStepsWithin_le_of_runs {w n : ℕ} {p : Program B r} {s s' : State r}
    (h : Runs w p s s' n) (N : ℕ) :
    expectedStepsWithin w p N (.running s) ≤ n + expectedStepsWithin w p N (.running s') := by
  induction h using Relation.RelatesInSteps.head_induction_on with
  | hrefl => simp
  | hhead hs _ ih =>
    have h1 : expectedStepsWithin w p N (.running _) ≤ 1 + expectedStepsWithin w p N (.running _) :=
      (expectedStepsWithin_running_le w p N _).trans_eq <| by
        rw [stepRand_of_step_eq_next hs, ProbComp.expect_pure]
    exact (h1.trans (add_le_add le_rfl ih)).trans_eq (by
      push_cast
      ac_rfl)

private theorem evalRand_faulted_eq_zero_of_runs {w n T : ℕ} {p : Program B r} {s s' : State r}
    (h : Runs w p s s' n) (hcont : ∀ t ≤ T, evalRand w p t s' .faulted = 0) :
    ∀ t ≤ T, evalRand w p t s .faulted = 0 := by
  induction h using Relation.RelatesInSteps.head_induction_on with
  | hrefl => exact hcont
  | hhead hs _ ih =>
    exact evalRand_faulted_eq_zero_of_step (stepRand_of_step_eq_next hs)
      fun _ hk t ht => ih t (by omega)

private theorem iSup_evalRand_halted_le_of_runs {w n : ℕ} {p : Program B r} {s s' : State r}
    (h : Runs w p s s' n) (v : ℕ) (d : Data r) :
    (⨆ T : ℕ, evalRand w p T s' (.halted v d)) ≤ ⨆ T : ℕ, evalRand w p T s (.halted v d) := by
  induction h using Relation.RelatesInSteps.head_induction_on with
  | hrefl => rfl
  | hhead hs _ ih =>
    exact ih.trans (iSup_evalRand_halted_le_of_step (stepRand_of_step_eq_next hs) v d)

/-! ### Compositional distributional execution (`ExecCodeDist`) -/

/-- `ExecCodeDistBy leaf c x μ T`: parameterized over its finite leaf execution predicate `leaf`,
running structured program `c` from data `x` terminates almost surely without faulting, realizes
exit distribution `μ : PMF (Data r)` at the fallthrough address `pc + c.size` of any containing
flat program, and uses at most `T : ℝ≥0∞` expected instructions.

Unlike `ExecRand`, which requires a finite-depth computation tree, `ExecCodeDist` includes
unbounded Las Vegas `while` loops whose each active iteration exits with probability bounded below
by `p_exit > 0` (`ExecCodeDist.loop_geometric`). Parameterized over its finite leaf execution
predicate `leaf` (`ExecCodeDist w` instantiates `leaf` with `ExecRand w`). -/
inductive ExecCodeDistBy {B : Basis} {r : ℕ}
    (leaf : Code B r → Data r → ProbComp (Data r × ℕ) → Prop) :
    Code B r → Data r → PMF (Data r) → ℝ≥0∞ → Prop where
  | of_execRand {c : Code B r} {x : Data r} {m : ProbComp (Data r × ℕ)} :
      leaf c x m →
      ExecCodeDistBy leaf c x (Prod.fst <$> m).eval (ProbComp.expect m fun z => (z.2 : ℝ≥0∞))
  | mono {c : Code B r} {x : Data r} {μ : PMF (Data r)} {T T' : ℝ≥0∞} :
      ExecCodeDistBy leaf c x μ T → T ≤ T' → ExecCodeDistBy leaf c x μ T'
  | seq {c₁ c₂ : Code B r} {x : Data r} {μ₁ : PMF (Data r)}
      {μ₂ : Data r → PMF (Data r)} {T₁ : ℝ≥0∞} {T₂ : Data r → ℝ≥0∞} :
      ExecCodeDistBy leaf c₁ x μ₁ T₁ →
      (∀ y ∈ μ₁.support, ExecCodeDistBy leaf c₂ y (μ₂ y) (T₂ y)) →
      ExecCodeDistBy leaf (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y)
  | branch_pos {cond : Cond r} {pos neg : Code B r} {x : Data r}
      {μ : PMF (Data r)} {T : ℝ≥0∞} :
      cond.Holds x → ExecCodeDistBy leaf pos x μ T →
      ExecCodeDistBy leaf (.branch cond pos neg) x μ (T + 1)
  | branch_neg {cond : Cond r} {pos neg : Code B r} {x : Data r}
      {μ : PMF (Data r)} {T : ℝ≥0∞} :
      ¬cond.Holds x → ExecCodeDistBy leaf neg x μ T →
      ExecCodeDistBy leaf (.branch cond pos neg) x μ (T + 2)
  | loop_iter {cond : Cond r} {body : Code B r} {x : Data r} {μb : PMF (Data r)}
      {μl : Data r → PMF (Data r)} {Tb : ℝ≥0∞} {Tl : Data r → ℝ≥0∞} :
      cond.Holds x →
      ExecCodeDistBy leaf body x μb Tb →
      (∀ y ∈ μb.support, ExecCodeDistBy leaf (.loop cond body) y (μl y) (Tl y)) →
      ExecCodeDistBy leaf (.loop cond body) x (μb.bind μl) (Tb + 2 + ∑' y, μb y * Tl y)
  | loopUntil_iter {cond : Cond r} {body : Code B r} {x : Data r} {μb : PMF (Data r)}
      {μl : Data r → PMF (Data r)} {Tb : ℝ≥0∞} {Tl : Data r → ℝ≥0∞} :
      ¬cond.Holds x →
      ExecCodeDistBy leaf body x μb Tb →
      (∀ y ∈ μb.support, ExecCodeDistBy leaf (.loopUntil cond body) y (μl y) (Tl y)) →
      ExecCodeDistBy leaf (.loopUntil cond body) x (μb.bind μl) (Tb + 2 + ∑' y, μb y * Tl y)
  | loop_geometric {cond : Cond r} {body : Code B r}
      (I Q : Data r → Prop) {μ_body : Data r → PMF (Data r)} {T_body : Data r → ℝ≥0∞}
      {B_body p_exit : ℝ≥0∞} {x : Data r} :
      0 < p_exit → p_exit ≠ ⊤ →
      (∀ z, I z → cond.Holds z → ExecCodeDistBy leaf body z (μ_body z) (T_body z)) →
      (∀ z, I z → cond.Holds z → T_body z ≤ B_body) →
      (∀ z, I z → cond.Holds z →
        ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv cond.Holds I Q y) →
      (∀ z, I z → cond.Holds z →
        p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y}) →
      Probability.PMF.LoopStateInv cond.Holds I Q x →
      ExecCodeDistBy leaf (.loop cond body) x (Probability.PMF.loopExit cond.Holds μ_body x)
        ((B_body + 2) / p_exit + 2)

namespace ExecCodeDistBy

variable {leaf leaf' : Code B r → Data r → ProbComp (Data r × ℕ) → Prop}
  {c c₁ c₂ : Code B r} {x y : Data r} {μ μ' : PMF (Data r)} {T T' T₁ T₂ : ℝ≥0∞}

/-- Rewrite the output distribution and weaken the expected-time bound. -/
theorem congr_dist (h : ExecCodeDistBy leaf c x μ T) (hμ : μ = μ') (hT : T ≤ T') :
    ExecCodeDistBy leaf c x μ' T' :=
  hμ ▸ h.mono hT

/-- Transport `ExecCodeDistBy` along an implication on the leaf execution relation. -/
theorem mono_leaf (himp : ∀ {c x m}, leaf c x m → leaf' c x m)
    (h : ExecCodeDistBy leaf c x μ T) : ExecCodeDistBy leaf' c x μ T := by
  induction h with
  | of_execRand hm => exact .of_execRand (himp hm)
  | mono _ hle ih => exact .mono ih hle
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_iter hc _ _ ihb ihl => exact .loop_iter hc ihb ihl
  | loopUntil_iter hc _ _ ihb ihl => exact .loopUntil_iter hc ihb ihl
  | loop_geometric I Q hp hpt _ hB hinv hpx hx ihb =>
    exact .loop_geometric I Q hp hpt ihb hB hinv hpx hx

/-- Sequencing with a uniform continuation expected-step bound `B₂`. -/
theorem seq_const {μ₁ : PMF (Data r)} {μ₂ : Data r → PMF (Data r)}
    {T₂ : Data r → ℝ≥0∞} {B₂ : ℝ≥0∞}
    (h₁ : ExecCodeDistBy leaf c₁ x μ₁ T₁)
    (h₂ : ∀ y ∈ μ₁.support, ExecCodeDistBy leaf c₂ y (μ₂ y) (T₂ y))
    (hB₂ : ∀ y ∈ μ₁.support, T₂ y ≤ B₂) :
    ExecCodeDistBy leaf (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + B₂) :=
  (h₁.seq h₂).mono (add_le_add le_rfl (Cslib.Probability.PMF.tsum_mul_le_of_support μ₁ hB₂))

/-- Sequencing after a deterministic first stage (`PMF.pure y`). -/
theorem seq_pure (h₁ : ExecCodeDistBy leaf c₁ x (PMF.pure y) T₁)
    (h₂ : ExecCodeDistBy leaf c₂ y μ T₂) :
    ExecCodeDistBy leaf (.seq c₁ c₂) x μ (T₁ + T₂) := by
  classical
  have h := h₁.seq (c₂ := c₂) (μ₂ := fun z => if z = y then μ else PMF.pure z)
    (T₂ := fun z => if z = y then T₂ else 0) fun z hz => by
      supp_cases hz
      simpa only [↓reduceIte] using h₂
  exact h.congr_dist (by simp) (by simp)

private theorem toDistCodeExec (h : ExecCodeDistBy leaf c x μ T) :
    Program.DistCodeExec Cond.Holds (fun _ => True)
      (fun c x μ T => ∃ m, leaf c x m ∧ μ = (Prod.fst <$> m).eval ∧
        T = ProbComp.expect m fun z => (z.2 : ℝ≥0∞)) c x μ T := by
  induction h with
  | of_execRand hm => exact .of_leaf ⟨_, hm, rfl, rfl⟩
  | mono _ hle ih => exact ih.mono hle
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_iter hc _ _ ihb ihl => exact .loop_iter hc ihb ihl
  | loopUntil_iter hc _ _ ihb ihl => exact .loopUntil_iter hc ihb ihl
  | loop_geometric I Q hp _ _ hB hinv hpx hx ihb =>
    exact .loop_geometric I Q hp ihb hB hinv hpx (fun _ => trivial) hx

/-- Propagate a state predicate `S` across the support of an `ExecCodeDistBy` derivation whenever
every leaf under code predicate `R` preserves `S`. -/
theorem support_preserves {R : Code B r → Prop} {S : Data r → Prop}
    (h_leaf : ∀ {c : Code B r} {u : Data r} {m : ProbComp (Data r × ℕ)},
      leaf c u m → R c → S u → ∀ z ∈ m.support, S z.1)
    (h_seq : ∀ {c₁ c₂}, R (.seq c₁ c₂) → R c₁ ∧ R c₂)
    (h_bpos : ∀ {cond pos neg}, R (.branch cond pos neg) → R pos)
    (h_bneg : ∀ {cond pos neg}, R (.branch cond pos neg) → R neg)
    (h_loop : ∀ {cond body}, R (.loop cond body) → R body)
    (h_loopUntil : ∀ {cond body}, R (.loopUntil cond body) → R body)
    (h : ExecCodeDistBy leaf c x μ T) (hR : R c) (hS : S x) :
    ∀ y ∈ μ.support, S y :=
  h.toDistCodeExec.support_preserves
    (fun ⟨m, hm, hμ, _⟩ hRc hSu _ hy => by
      subst hμ
      rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact h_leaf hm hRc hSu z (ProbComp.support_eval m ▸ hz))
    h_seq h_bpos h_bneg h_loop h_loopUntil hR hS

private theorem mem_support_eval_fst_iff {m : ProbComp (Data r × ℕ)} {y : Data r} :
    y ∈ (Prod.fst <$> m).eval.support ↔ ∃ z ∈ m.support, z.1 = y := by
  simp only [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval]

private theorem eval_fst_bindSteps (m₁ : ProbComp (Data r × ℕ))
    (m₂ : Data r → ProbComp (Data r × ℕ)) (step : ℕ → ℕ → ℕ) :
    (Prod.fst <$> (do
        let z₁ ← m₁
        let z₂ ← m₂ z₁.1
        pure (z₂.1, step z₁.2 z₂.2))).eval =
      (Prod.fst <$> m₁).eval.bind (fun y => (Prod.fst <$> m₂ y).eval) := by
  simp only [pmf_norm, PMF.map]

private theorem expect_snd_bindSteps (m₁ : ProbComp (Data r × ℕ))
    (m₂ : Data r → ProbComp (Data r × ℕ)) (d : ℕ) :
    ProbComp.expect (do
        let z₁ ← m₁
        let z₂ ← m₂ z₁.1
        pure (z₂.1, z₁.2 + z₂.2 + d)) (fun z => (z.2 : ℝ≥0∞)) =
      ProbComp.expect m₁ (fun z => (z.2 : ℝ≥0∞)) + d +
        ∑' y, (Prod.fst <$> m₁).eval y * ProbComp.expect (m₂ y) (fun z => (z.2 : ℝ≥0∞)) := by
  simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add]
  have hinner (z₁ : Data r × ℕ) :
      ProbComp.expect (m₂ z₁.1) (fun z₂ => (z₁.2 : ℝ≥0∞) + (z₂.2 : ℝ≥0∞) + d) =
        ((z₁.2 : ℝ≥0∞) + d) + ProbComp.expect (m₂ z₁.1) (fun z₂ => (z₂.2 : ℝ≥0∞)) := by
    rw [show (fun z₂ : Data r × ℕ => (z₁.2 : ℝ≥0∞) + (z₂.2 : ℝ≥0∞) + d) =
        fun z₂ => ((z₁.2 : ℝ≥0∞) + d) + (z₂.2 : ℝ≥0∞) from funext fun _ => by ac_rfl,
      ProbComp.expect_const_add]
  simp_rw [hinner]
  rw [ProbComp.expect_add, ProbComp.expect_add_const,
    ← ProbComp.expect_map Prod.fst m₁ (fun y => ProbComp.expect (m₂ y) fun z₂ => (z₂.2 : ℝ≥0∞))]
  rfl

/-- Eliminate `ExecCodeDistBy (Cslib.Program.ExecRand (I := I) evalOp)` into primitive
instruction/control cases, discharging `of_execRand` once via structural induction on
`Cslib.Program.ExecRand`. -/
theorem elim_prim {evalDet : GenericOp B r → Data r → Option (Data r)}
    {evalOp : GenericOp B r → Data r → Option (ProbComp (Data r))}
    {P : Code B r → Data r → PMF (Data r) → ℝ≥0∞ → Prop}
    (h_congr : ∀ {c x μ μ' T T'}, P c x μ T → μ = μ' → T ≤ T' → P c x μ' T')
    (h_skip : ∀ {x : Data r}, P .skip x (PMF.pure x) 0)
    (h_op : ∀ {o : GenericOp B r} {x : Data r} {m : ProbComp (Data r)},
      evalOp o x = some m → P (Cslib.Program.Code.op o) x m.eval 1)
    (h_seq : ∀ {c₁ c₂ : Code B r} {x : Data r} {μ₁ : PMF (Data r)}
      {μ₂ : Data r → PMF (Data r)} {T₁ : ℝ≥0∞} {T₂ : Data r → ℝ≥0∞},
      P c₁ x μ₁ T₁ → (∀ y ∈ μ₁.support, P c₂ y (μ₂ y) (T₂ y)) →
      P (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y))
    (h_branch_pos : ∀ {cond : Cond r} {pos neg : Code B r} {x : Data r}
      {μ : PMF (Data r)} {T : ℝ≥0∞},
      cond.Holds x → P pos x μ T → P (.branch cond pos neg) x μ (T + 1))
    (h_branch_neg : ∀ {cond : Cond r} {pos neg : Code B r} {x : Data r}
      {μ : PMF (Data r)} {T : ℝ≥0∞},
      ¬cond.Holds x → P neg x μ T → P (.branch cond pos neg) x μ (T + 2))
    (h_loop_exit : ∀ {cond : Cond r} {body : Code B r} {x : Data r},
      ¬cond.Holds x → P (.loop cond body) x (PMF.pure x) 2)
    (h_loopUntil_exit : ∀ {cond : Cond r} {body : Code B r} {x : Data r},
      cond.Holds x → P (.loopUntil cond body) x (PMF.pure x) 1)
    (h_loop_iter : ∀ {cond : Cond r} {body : Code B r} {x : Data r} {μb : PMF (Data r)}
      {μl : Data r → PMF (Data r)} {Tb : ℝ≥0∞} {Tl : Data r → ℝ≥0∞},
      cond.Holds x → P body x μb Tb → (∀ y ∈ μb.support, P (.loop cond body) y (μl y) (Tl y)) →
      P (.loop cond body) x (μb.bind μl) (Tb + 2 + ∑' y, μb y * Tl y))
    (h_loopUntil_iter : ∀ {cond : Cond r} {body : Code B r} {x : Data r} {μb : PMF (Data r)}
      {μl : Data r → PMF (Data r)} {Tb : ℝ≥0∞} {Tl : Data r → ℝ≥0∞},
      ¬cond.Holds x → P body x μb Tb →
      (∀ y ∈ μb.support, P (.loopUntil cond body) y (μl y) (Tl y)) →
      P (.loopUntil cond body) x (μb.bind μl) (Tb + 2 + ∑' y, μb y * Tl y))
    (h_loop_geom : ∀ {cond : Cond r} {body : Code B r}
      (I_inv Q : Data r → Prop) {μ_body : Data r → PMF (Data r)} {T_body : Data r → ℝ≥0∞}
      {B_body p_exit : ℝ≥0∞} {x : Data r},
      0 < p_exit → p_exit ≠ ⊤ →
      (∀ z, I_inv z → cond.Holds z → P body z (μ_body z) (T_body z)) →
      (∀ z, I_inv z → cond.Holds z → T_body z ≤ B_body) →
      (∀ z, I_inv z → cond.Holds z →
        ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv cond.Holds I_inv Q y) →
      (∀ z, I_inv z → cond.Holds z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y}) →
      Probability.PMF.LoopStateInv cond.Holds I_inv Q x →
      P (.loop cond body) x (Probability.PMF.loopExit cond.Holds μ_body x)
        ((B_body + 2) / p_exit + 2))
    (h : ExecCodeDistBy
      (Cslib.Program.ExecRand (I := { instructionSet 0 B r with eval := evalDet }) evalOp)
      c x μ T) : P c x μ T := by
  induction h with
  | @of_execRand c x m hm =>
    refine Cslib.Program.ExecRand.rec
      (motive := fun c x m _ =>
        P c x (Prod.fst <$> m).eval (ProbComp.expect m fun z => (z.2 : ℝ≥0∞)))
      (fun {x} => by simpa [ProbComp.expect_pure] using h_skip (x := x))
      (fun ho => h_congr (h_op ho) (by simp)
        (by simp [ProbComp.expect_map, ProbComp.expect_const]))
      (fun {c₁ c₂ x m₁ m₂} _ _ ih₁ ih₂ =>
        h_congr (h_seq (T₂ := fun y => ProbComp.expect (m₂ y) fun z => (z.2 : ℝ≥0∞))
          ih₁ fun _ hy => let ⟨z, hz, hzy⟩ := mem_support_eval_fst_iff.mp hy; hzy ▸ ih₂ z hz)
          (eval_fst_bindSteps m₁ m₂ (· + ·)).symm
          (by simpa using (expect_snd_bindSteps m₁ m₂ 0).ge))
      (fun hc _ ih => h_congr (h_branch_pos hc ih) (by simp [Functor.map_map])
        (by simp [ProbComp.expect_map]))
      (fun hc _ ih => h_congr (h_branch_neg hc ih) (by simp [Functor.map_map])
        (by simp [ProbComp.expect_map]))
      (fun hc => by simpa [ProbComp.expect_pure] using h_loop_exit hc)
      (fun {cond body x mb ml} hc _ _ ihb ihl =>
        h_congr (h_loop_iter (Tl := fun y => ProbComp.expect (ml y) fun z => (z.2 : ℝ≥0∞))
          hc ihb fun _ hy => let ⟨z, hz, hzy⟩ := mem_support_eval_fst_iff.mp hy; hzy ▸ ihl z hz)
          (eval_fst_bindSteps mb ml (fun a b => a + b + 2)).symm
          (by simpa using (expect_snd_bindSteps mb ml 2).ge))
      (fun hc => by simpa [ProbComp.expect_pure] using h_loopUntil_exit hc)
      (fun {cond body x mb ml} hc _ _ ihb ihl =>
        h_congr (h_loopUntil_iter (Tl := fun y => ProbComp.expect (ml y) fun z => (z.2 : ℝ≥0∞))
          hc ihb fun _ hy => let ⟨z, hz, hzy⟩ := mem_support_eval_fst_iff.mp hy; hzy ▸ ihl z hz)
          (eval_fst_bindSteps mb ml (fun a b => a + b + 2)).symm
          (by simpa using (expect_snd_bindSteps mb ml 2).ge))
      hm
  | mono _ hle ih => exact h_congr ih rfl hle
  | seq _ _ ih₁ ih₂ => exact h_seq ih₁ ih₂
  | branch_pos hc _ ih => exact h_branch_pos hc ih
  | branch_neg hc _ ih => exact h_branch_neg hc ih
  | loop_iter hc _ _ ihb ihl => exact h_loop_iter hc ihb ihl
  | loopUntil_iter hc _ _ ihb ihl => exact h_loopUntil_iter hc ihb ihl
  | loop_geometric I_inv Q hp_pos hp_top _ hB hinv hp_exit hx ih_body =>
    exact h_loop_geom I_inv Q hp_pos hp_top ih_body hB hinv hp_exit hx

/-- Lift a continuation family across a (possibly non-injective) decoding projection
`dec : Data r' → α`, assembling a picked kernel `pick`, propagating a postcondition `P₂`,
commuting with `PMF.bind`, and rewriting the expected continuation cost. -/
theorem bind_pick_of_proj {α : Type*} {B' : Basis} {r' : ℕ}
    {leaf' : Code B' r' → Data r' → ProbComp (Data r' × ℕ) → Prop}
    {c₂' : Code B' r'} {μ₁ : PMF α} {μ₂ : α → PMF α} {T₂' : α → ℝ≥0∞}
    {μ₁' : PMF (Data r')} (dec : Data r' → α) (P₁ P₂ : Data r' → Prop)
    (hs₁ : ∀ u ∈ μ₁'.support, P₁ u) (hm₁ : μ₁'.map dec = μ₁)
    (ih₂ : ∀ u, dec u ∈ μ₁.support → P₁ u →
      ∃ μ₂', ExecCodeDistBy leaf' c₂' u μ₂' (T₂' (dec u)) ∧
        (∀ v ∈ μ₂'.support, P₂ v) ∧ μ₂'.map dec = μ₂ (dec u)) :
    ∃ pick : Data r' → PMF (Data r'),
      (∀ u ∈ μ₁'.support, ExecCodeDistBy leaf' c₂' u (pick u) (T₂' (dec u))) ∧
      (∀ v ∈ (μ₁'.bind pick).support, P₂ v) ∧
      (μ₁'.bind pick).map dec = μ₁.bind μ₂ ∧
      (∑' u, μ₁' u * T₂' (dec u)) = ∑' y, μ₁ y * T₂' y := by
  classical
  let pick (u : Data r') : PMF (Data r') :=
    if hu : dec u ∈ μ₁.support ∧ P₁ u then (ih₂ u hu.1 hu.2).choose else PMF.pure u
  have hpick {u} (hu : u ∈ μ₁'.support) :
      ExecCodeDistBy leaf' c₂' u (pick u) (T₂' (dec u)) ∧
        (∀ v ∈ (pick u).support, P₂ v) ∧ (pick u).map dec = μ₂ (dec u) := by
    have hpu : dec u ∈ μ₁.support ∧ P₁ u :=
      ⟨hm₁ ▸ (PMF.mem_support_map_iff ..).mpr ⟨u, hu, rfl⟩, hs₁ u hu⟩
    have heq : pick u = (ih₂ u hpu.1 hpu.2).choose := dite_eq_left hpu
    simpa only [heq] using (ih₂ u hpu.1 hpu.2).choose_spec
  refine ⟨pick, fun u hu => (hpick hu).1, fun v hv => ?_, ?_, ?_⟩
  · supp_cases hv with ⟨u, hu, hvu⟩
    exact (hpick hu).2.1 v hvu
  · rw [PMF.map_bind, Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun u hu => (hpick hu).2.2,
      ← hm₁]
    exact (PMF.bind_map ..).symm
  · rw [← hm₁, Cslib.Probability.PMF.tsum_map_mul]

/-- Lift a geometric loop step along a (possibly non-injective) decoding projection
`dec : Data r' → α` guarded by a target invariant `Ok : Data r' → Prop`, for any leaf
predicate `leaf'`. -/
theorem loop_geometric_of_proj {α : Type*} {B' : Basis} {r' : ℕ}
    {leaf' : Code B' r' → Data r' → ProbComp (Data r' × ℕ) → Prop}
    {cond : α → Prop} {cond' : Cond r'} {body' : Code B' r'}
    (dec : Data r' → α) (Ok : Data r' → Prop)
    (hcond : ∀ {u}, Ok u → (cond'.Holds u ↔ cond (dec u)))
    {I Q : α → Prop} {μ_body : α → PMF α} {T_body' : α → ℝ≥0∞}
    {B_body' p_exit : ℝ≥0∞} {tgt : Data r'}
    (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (ih_body : ∀ u, Ok u → I (dec u) → cond (dec u) →
      ∃ μ', ExecCodeDistBy leaf' body' u μ' (T_body' (dec u)) ∧
        (∀ v ∈ μ'.support, Ok v) ∧ μ'.map dec = μ_body (dec u))
    (hB' : ∀ z, I z → cond z → T_body' z ≤ B_body')
    (hinv : ∀ z, I z → cond z →
      ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv cond I Q y)
    (hp_exit : ∀ z, I z → cond z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond y})
    (hok : Ok tgt) (ha : Probability.PMF.LoopStateInv cond I Q (dec tgt)) :
    ∃ μ, ExecCodeDistBy leaf' (.loop cond' body') tgt μ ((B_body' + 2) / p_exit + 2) ∧
      (∀ v ∈ μ.support, Ok v) ∧
      μ.map dec = Probability.PMF.loopExit cond μ_body (dec tgt) := by
  obtain ⟨I', Q', μ', hbody', hI', hinv', hp', hxt, hsup, hmap⟩ :=
    Probability.PMF.loopExit_lift_of_proj (Body := ExecCodeDistBy leaf' body') dec Ok hcond hp_pos
      ih_body
      hinv hp_exit hok ha
  exact ⟨Probability.PMF.loopExit cond'.Holds μ' tgt,
    ExecCodeDistBy.loop_geometric I' Q' hp_pos hp_top hbody'
      (fun u hIu hcu => hB' (dec u) (hI' u hIu hcu).1 (hI' u hIu hcu).2) hinv' hp' hxt,
    hsup, hmap⟩

end ExecCodeDistBy

/-- Compositional distributional execution judgment on word width `w`, instantiating
`ExecCodeDistBy` with `ExecRand w`. -/
abbrev ExecCodeDist {B : Basis} {r : ℕ} (w : ℕ) : Code B r → Data r → PMF (Data r) →
    ℝ≥0∞ → Prop :=
  ExecCodeDistBy (ExecRand w)

namespace ExecCodeDist

variable {w : ℕ} {c c₁ c₂ pos neg body : Code B r} {cond : Cond r} {x y : Data r}
  {μ μ₁ μ' : PMF (Data r)} {T T' T₁ T₂ : ℝ≥0∞}

/-- Alias for `ExecCodeDistBy.of_execRand` specialized to `ExecCodeDist w`. -/
theorem of_execRand {m : ProbComp (Data r × ℕ)} (h : ExecRand w c x m) :
    ExecCodeDist w c x (Prod.fst <$> m).eval (ProbComp.expect m fun z => (z.2 : ℝ≥0∞)) :=
  ExecCodeDistBy.of_execRand h

/-- Alias for `ExecCodeDistBy.mono` specialized to `ExecCodeDist w`. -/
theorem mono (h : ExecCodeDist w c x μ T) (hle : T ≤ T') : ExecCodeDist w c x μ T' :=
  ExecCodeDistBy.mono h hle

/-- Alias for `ExecCodeDistBy.seq` specialized to `ExecCodeDist w`. -/
theorem seq {μ₂ : Data r → PMF (Data r)} {T₂ : Data r → ℝ≥0∞}
    (h₁ : ExecCodeDist w c₁ x μ₁ T₁)
    (h₂ : ∀ y ∈ μ₁.support, ExecCodeDist w c₂ y (μ₂ y) (T₂ y)) :
    ExecCodeDist w (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y) :=
  ExecCodeDistBy.seq h₁ h₂

/-- Alias for `ExecCodeDistBy.branch_pos` specialized to `ExecCodeDist w`. -/
theorem branch_pos (hc : cond.Holds x) (h : ExecCodeDist w pos x μ T) :
    ExecCodeDist w (.branch cond pos neg) x μ (T + 1) :=
  ExecCodeDistBy.branch_pos hc h

/-- Alias for `ExecCodeDistBy.branch_neg` specialized to `ExecCodeDist w`. -/
theorem branch_neg (hc : ¬cond.Holds x) (h : ExecCodeDist w neg x μ T) :
    ExecCodeDist w (.branch cond pos neg) x μ (T + 2) :=
  ExecCodeDistBy.branch_neg hc h

/-- Alias for `ExecCodeDistBy.loop_iter` specialized to `ExecCodeDist w`. -/
theorem loop_iter {μb : PMF (Data r)} {μl : Data r → PMF (Data r)} {Tb : ℝ≥0∞}
    {Tl : Data r → ℝ≥0∞} (hc : cond.Holds x) (hb : ExecCodeDist w body x μb Tb)
    (hl : ∀ y ∈ μb.support, ExecCodeDist w (.loop cond body) y (μl y) (Tl y)) :
    ExecCodeDist w (.loop cond body) x (μb.bind μl) (Tb + 2 + ∑' y, μb y * Tl y) :=
  ExecCodeDistBy.loop_iter hc hb hl

/-- Alias for `ExecCodeDistBy.loopUntil_iter` specialized to `ExecCodeDist w`. -/
theorem loopUntil_iter {μb : PMF (Data r)} {μl : Data r → PMF (Data r)} {Tb : ℝ≥0∞}
    {Tl : Data r → ℝ≥0∞} (hc : ¬cond.Holds x) (hb : ExecCodeDist w body x μb Tb)
    (hl : ∀ y ∈ μb.support, ExecCodeDist w (.loopUntil cond body) y (μl y) (Tl y)) :
    ExecCodeDist w (.loopUntil cond body) x (μb.bind μl) (Tb + 2 + ∑' y, μb y * Tl y) :=
  ExecCodeDistBy.loopUntil_iter hc hb hl

/-- Alias for `ExecCodeDistBy.loop_geometric` specialized to `ExecCodeDist w`. -/
theorem loop_geometric (I Q : Data r → Prop) {μ_body : Data r → PMF (Data r)}
    {T_body : Data r → ℝ≥0∞} {B_body p_exit : ℝ≥0∞}
    (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hb : ∀ z, I z → cond.Holds z → ExecCodeDist w body z (μ_body z) (T_body z))
    (hB : ∀ z, I z → cond.Holds z → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z →
      ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv cond.Holds I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y})
    (hx : Probability.PMF.LoopStateInv cond.Holds I Q x) :
    ExecCodeDist w (.loop cond body) x (Probability.PMF.loopExit cond.Holds μ_body x)
      ((B_body + 2) / p_exit + 2) :=
  ExecCodeDistBy.loop_geometric I Q hp_pos hp_top hb hB hinv hp_exit hx

/-- Rewrite the output distribution and weaken the expected-time bound. -/
theorem congr_dist (h : ExecCodeDist w c x μ T) (hμ : μ = μ') (hT : T ≤ T') :
    ExecCodeDist w c x μ' T' :=
  ExecCodeDistBy.congr_dist h hμ hT

/-- Every deterministic `Exec w c x y n` gives `ExecCodeDist w c x (PMF.pure y) n`. -/
theorem of_exec {n : ℕ} (h : Exec w c x y n) :
    ExecCodeDist w c x (PMF.pure y) n := by
  simpa [ProbComp.expect_pure] using of_execRand h.execRand

/-- Every deterministic `ExecWithin w c x y n` gives `ExecCodeDist w c x (PMF.pure y) n`. -/
theorem of_execWithin {n : ℕ} (h : ExecWithin w c x y n) :
    ExecCodeDist w c x (PMF.pure y) n := by
  obtain ⟨m, hm, he⟩ := h
  exact (of_exec he).mono (Nat.cast_le.mpr hm)

/-- Single deterministic operation instruction. -/
theorem op {o : Op B r} (ho : o.eval w x = some y) :
    ExecCodeDist w (.op o) x (PMF.pure y) 1 := by
  simpa using of_exec (Exec.op ho)

/-- Single `rand dst src` instruction. -/
theorem rand {dst src : Fin r} (hfit : Fits w (x.regs src)) :
    ExecCodeDist (B := B) w (.rand dst src) x
      ((ProbComp.unifFin (x.regs src)).eval.map fun k => x.set dst k.val) 1 :=
  (of_execRand (ExecRand.rand (B := B) (dst := dst) (src := src) hfit)).congr_dist
    (by simp [pmf_norm]) (by simp [ProbComp.expect_map, ProbComp.expect_const])

/-- Exiting a loop immediately when `¬cond.Holds x` takes `2` steps and leaves `x` unchanged. -/
theorem loop_exit (hc : ¬cond.Holds x) :
    ExecCodeDist w (.loop cond body) x (PMF.pure x) 2 := by
  simpa using of_exec (Exec.loop_exit hc)

/-- Exiting an until-loop immediately when `cond.Holds x` takes `1` step and leaves `x` unchanged.
-/
theorem loopUntil_exit (hc : cond.Holds x) :
    ExecCodeDist w (.loopUntil cond body) x (PMF.pure x) 1 := by
  simpa using of_exec (Cslib.Program.Exec.loopUntil_exit (I := instructionSet w B r) hc)

/-- **Potential-based randomized loop rule**: if every active state `z` satisfying `I z` runs
`body` into `μb` in expected time `Tb` while strictly decreasing `rank : Data r → ℕ` and paying
`Tb + 2 + Φ y ≤ Φ z` on every supported successor `y`, then `.loop cond body` terminates into a
distribution supported on `{y | I y ∧ ¬cond.Holds y}` in expected time at most `Φ x + 2`. -/
theorem loop_potential (I : Data r → Prop) (rank : Data r → ℕ) (Φ : Data r → ℝ≥0∞)
    (hbody : ∀ z, I z → cond.Holds z →
      ∃ μb Tb, ExecCodeDist w body z μb Tb ∧
        ∀ y ∈ μb.support, I y ∧ rank y < rank z ∧ Tb + 2 + Φ y ≤ Φ z)
    {x : Data r} (hx : I x) :
    ∃ μ, ExecCodeDist w (.loop cond body) x μ (Φ x + 2) ∧
      ∀ y ∈ μ.support, I y ∧ ¬cond.Holds y := by
  induction x using (_root_.measure rank).wf.induction with
  | h z ih =>
    by_cases hc : cond.Holds z
    · classical
      obtain ⟨μb, Tb, hb, hsucc⟩ := hbody z hx hc
      choose! μl hl hpost using fun y (hy : y ∈ μb.support) =>
        ih y (hsucc y hy).2.1 (hsucc y hy).1
      refine ⟨μb.bind μl, (loop_iter hc hb hl).mono ?_, fun y hy => ?_⟩
      · calc Tb + 2 + ∑' y, μb y * (Φ y + 2)
            = ∑' y, μb y * (Tb + 2) + ∑' y, μb y * (Φ y + 2) := by
                rw [ENNReal.tsum_mul_right, μb.tsum_coe, one_mul]
          _ = ∑' y, μb y * ((Tb + 2 + Φ y) + 2) := by
                rw [← tsum_add]
                exact tsum_congr fun y => by ring
          _ ≤ ∑' y, μb y * (Φ z + 2) :=
                Cslib.Probability.PMF.tsum_mul_mono_support μb fun y hy =>
                  add_le_add (hsucc y hy).2.2 le_rfl
          _ = Φ z + 2 := by rw [ENNReal.tsum_mul_right, μb.tsum_coe, one_mul]
      · supp_cases hy with ⟨y₁, hy₁, hy₂⟩
        exact hpost y₁ hy₁ y hy₂
    · refine ⟨PMF.pure z, (loop_exit hc).mono le_add_self, fun y hy => ?_⟩
      supp_cases hy
      exact ⟨hx, hc⟩

/-- Sequencing with a uniform continuation step bound `T₂`. -/
theorem seq_const {μ₂ : Data r → PMF (Data r)} {T₂ : Data r → ℝ≥0∞} {B₂ : ℝ≥0∞}
    (h₁ : ExecCodeDist w c₁ x μ₁ T₁)
    (h₂ : ∀ y ∈ μ₁.support, ExecCodeDist w c₂ y (μ₂ y) (T₂ y))
    (hB₂ : ∀ y ∈ μ₁.support, T₂ y ≤ B₂) :
    ExecCodeDist w (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + B₂) :=
  ExecCodeDistBy.seq_const h₁ h₂ hB₂

/-- Sequencing after a deterministic first stage (`PMF.pure y`). -/
theorem seq_pure (h₁ : ExecCodeDist w c₁ x (PMF.pure y) T₁)
    (h₂ : ExecCodeDist w c₂ y μ T₂) :
    ExecCodeDist w (.seq c₁ c₂) x μ (T₁ + T₂) :=
  ExecCodeDistBy.seq_pure h₁ h₂

private def ExecCodeDistLeaf (w : ℕ) (c : Code B r) (x : Data r) (μ : PMF (Data r))
    (T : ℝ≥0∞) : Prop :=
  (∃ y n, Exec w c x y n ∧ μ = PMF.pure y ∧ T = n) ∨
  (∃ dst src, c = .rand dst src ∧ Fits w (x.regs src) ∧
    μ = ((ProbComp.unifFin (x.regs src)).eval.map fun k => x.set dst k.val) ∧ T = 1)

private theorem toDistCodeExec (h : ExecCodeDist w c x μ T) :
    Program.DistCodeExec Cond.Holds (fun _ => True) (ExecCodeDistLeaf w) c x μ T :=
  ExecCodeDistBy.elim_prim
    (fun ih hμ hT => hμ ▸ ih.mono hT)
    (.of_leaf <| Or.inl ⟨_, 0, Cslib.Program.Exec.skip (I := instructionSet w B r), rfl, by simp⟩)
    (fun {o x m} ho => by
      rcases o with o | ⟨dst, src⟩
      · obtain ⟨y, h', rfl⟩ := evalGenericOp_inl_eq_some_iff.mp ho
        exact .of_leaf <| Or.inl ⟨y, 1, Exec.op h', by simp, by simp⟩
      · obtain ⟨hfit, rfl⟩ := evalGenericOp_inr_eq_some_iff.mp ho
        exact .of_leaf <| Or.inr ⟨dst, src, rfl, hfit, by simp [ProbComp.eval_map], rfl⟩)
    Program.DistCodeExec.seq Program.DistCodeExec.branch_pos Program.DistCodeExec.branch_neg
    (fun hc => .of_leaf <| Or.inl ⟨_, 2, Exec.loop_exit hc, rfl, by simp⟩)
    (fun hc => .of_leaf <| Or.inl ⟨_, 1,
      Cslib.Program.Exec.loopUntil_exit (I := instructionSet w B r) hc, rfl, by simp⟩)
    Program.DistCodeExec.loop_iter Program.DistCodeExec.loopUntil_iter
    (by
      intro _ _ I Q _ _ _ _ _ hp _ ih hB hinv hpx hx
      exact .loop_geometric I Q hp ih hB hinv hpx (fun _ => trivial) hx) h

/-- Every state in the support of `μ` preserves `Data.Bounded w` when `x.Bounded w`. -/
theorem bounded (h : ExecCodeDist w c x μ T) (hx : x.Bounded w) :
    ∀ y ∈ μ.support, y.Bounded w :=
  h.support_preserves (R := fun _ => True)
    (fun hm _ hu _ hz => hm.bounded hu hz) (fun _ => ⟨trivial, trivial⟩)
    (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) trivial hx

/-- Any register `i` not written by `c` (`c.Preserves i`) is preserved across the support of `μ`. -/
theorem regs_eq {i : Fin r} (h : ExecCodeDist w c x μ T) (hi : c.Preserves i) :
    ∀ y ∈ μ.support, y.regs i = x.regs i :=
  h.support_preserves (R := (·.Preserves i))
    (fun hm hR hu _ hz => (hm.regs_eq hR hz).trans hu) id And.left And.right id id hi rfl

/-- Distributional executions transfer along any defined-evaluation basis simulation
`ψ : B.Simulates B'`. -/
theorem mapSimulates {B' : Basis} (ψ : B.Simulates B') (h : ExecCodeDist w c x μ T) :
    ExecCodeDist w (c.mapSimulates ψ) x μ T := by
  induction h with
  | of_execRand hm => exact of_execRand (hm.mapSimulates ψ)
  | mono _ hle ih => exact ih.mono hle
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | branch_pos hc _ ih => exact branch_pos hc ih
  | branch_neg hc _ ih => exact branch_neg hc ih
  | loop_iter hc _ _ ihb ihl => exact loop_iter hc ihb ihl
  | loopUntil_iter hc _ _ ihb ihl => exact loopUntil_iter hc ihb ihl
  | loop_geometric I Q hp_pos hp_top _ hB hinv hp_exit hx ih_body =>
    exact loop_geometric I Q hp_pos hp_top ih_body hB hinv hp_exit hx

private theorem extend_left_injective {r' : ℕ} {f : Fin r → Fin r'} (hf : f.Injective)
    (x : Data r') : Function.Injective (fun y : Data r => y.extend f x) := by
  intro y₁ y₂ h
  have h' := congrArg (Data.comap f) h
  simpa [Data.comap_extend hf] using h'

/-- Lift a geometric loop step along an injective state embedding `g : Data r → Data r'` for any
leaf predicate `leaf'`. -/
theorem loop_geometric_map {r' : ℕ}
    {leaf' : Code B r' → Data r' → ProbComp (Data r' × ℕ) → Prop}
    {cond : Cond r} {cond' : Cond r'} {body' : Code B r'} {g : Data r → Data r'}
    (hg : g.Injective) (hcond : ∀ u, cond'.Holds (g u) ↔ cond.Holds u)
    {I Q : Data r → Prop} {μ_body : Data r → PMF (Data r)} {T_body' : Data r → ℝ≥0∞}
    {B_body' p_exit : ℝ≥0∞} {a : Data r}
    (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (ih_body : ∀ z, I z → cond.Holds z →
      ExecCodeDistBy leaf' body' (g z) ((μ_body z).map g) (T_body' z))
    (hB' : ∀ z, I z → cond.Holds z → T_body' z ≤ B_body')
    (hinv : ∀ z, I z → cond.Holds z →
      ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv cond.Holds I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y})
    (ha : Probability.PMF.LoopStateInv cond.Holds I Q a) :
    ExecCodeDistBy leaf' (.loop cond' body') (g a)
      ((Probability.PMF.loopExit cond.Holds μ_body a).map g) ((B_body' + 2) / p_exit + 2) := by
  obtain ⟨I', Q', μ', T', hbody', hT', hinv', hp', hxt, hmap, _⟩ :=
    Probability.PMF.loopExit_lift_of_injOn (Body := ExecCodeDistBy leaf' body') g (fun _ => True)
      I Q hg.injOn
      (fun z _ => hcond z) hp_pos (fun z hI hc _ => ih_body z hI hc)
      (fun z hI hc _ => hinv z hI hc) (fun _ _ _ _ _ _ => trivial)
      (fun z hI hc _ => hp_exit z hI hc) ha trivial
  exact hmap ▸ ExecCodeDistBy.loop_geometric I' Q' hp_pos hp_top hbody'
    (fun u hIu hcu => let ⟨z, hI, hc, _, hEq⟩ := hT' u hIu hcu; hEq ▸ hB' z hI hc)
    hinv' hp' hxt

/-- Renaming an `ExecCodeDistBy` derivation along an injective register map `f : Fin r → Fin r'`
whenever the leaf relation transports along `f`. -/
theorem _root_.Cslib.WordRAM.ExecCodeDistBy.rename {r' : ℕ}
    {leaf : Code B r → Data r → ProbComp (Data r × ℕ) → Prop}
    {leaf' : Code B r' → Data r' → ProbComp (Data r' × ℕ) → Prop}
    {f : Fin r → Fin r'} (hf : f.Injective)
    (hleaf : ∀ {c : Code B r} {x : Data r'} {m : ProbComp (Data r × ℕ)},
      leaf c (x.comap f) m → leaf' (c.rename f) x ((fun z => (z.1.extend f x, z.2)) <$> m))
    {x : Data r'} (h : ExecCodeDistBy leaf c (x.comap f) μ T) :
    ExecCodeDistBy leaf' (c.rename f) x (μ.map fun y => y.extend f x) T := by
  have stepBind {x' : Data r'} {μ₁ : PMF (Data r)} {μ₂ : Data r → PMF (Data r)} :
      (μ₁.map fun y => y.extend f x').bind
        (fun y' => (μ₂ (y'.comap f)).map fun z => z.extend f x') =
      (μ₁.bind μ₂).map fun z => z.extend f x' := by
    rw [PMF.map_bind, PMF.bind_map]
    exact congrArg (μ₁.bind ·) (funext fun _ => by simp [Data.comap_extend hf])
  generalize hx₀ : x.comap f = x₀ at h
  induction h generalizing x with
  | of_execRand hm =>
    subst hx₀
    exact (ExecCodeDistBy.of_execRand (hleaf hm)).congr_dist
      (by simp only [Functor.map_map, pmf_norm]) (le_of_eq (ProbComp.expect_map ..))
  | mono _ hle ih => exact (ih hx₀).mono hle
  | @seq _ _ _ μ₁ μ₂ _ T₂ _ _ ih₁ ih₂ =>
    subst hx₀
    refine ((ih₁ rfl).seq (T₂ := fun y' => T₂ (y'.comap f)) fun y' hy' => by
      supp_cases hy' with ⟨y₁, hy₁, rfl⟩
      simpa only [Code.rename, Data.comap_extend hf, Data.extend_extend hf] using
        ih₂ y₁ hy₁ (Data.comap_extend hf y₁ x)).congr_dist stepBind (le_of_eq ?_)
    rw [Cslib.Probability.PMF.tsum_map_mul]
    simp [Data.comap_extend hf]
  | branch_pos hc _ ih =>
    subst hx₀
    exact .branch_pos ((Cond.holds_rename _ _).2 hc) (ih rfl)
  | branch_neg hc _ ih =>
    subst hx₀
    exact .branch_neg (mt (Cond.holds_rename _ _).1 hc) (ih rfl)
  | @loop_iter _ _ _ μb μl _ Tl hc _ _ ihb ihl
  | @loopUntil_iter _ _ _ μb μl _ Tl hc _ _ ihb ihl =>
    subst hx₀
    first
      | refine (ExecCodeDistBy.loop_iter ((Cond.holds_rename _ _).2 hc) (ihb rfl)
          (μl := fun y' => (μl (y'.comap f)).map fun z => z.extend f x)
          (Tl := fun y' => Tl (y'.comap f)) ?_).congr_dist stepBind (le_of_eq ?_)
      | refine (ExecCodeDistBy.loopUntil_iter (mt (Cond.holds_rename _ _).1 hc) (ihb rfl)
          (μl := fun y' => (μl (y'.comap f)).map fun z => z.extend f x)
          (Tl := fun y' => Tl (y'.comap f)) ?_).congr_dist stepBind (le_of_eq ?_)
    · intro y' hy'
      supp_cases hy' with ⟨y₁, hy₁, rfl⟩
      simpa only [Code.rename, Code.loop, Code.loopUntil, Cslib.Program.Code.map,
        Data.comap_extend hf, Data.extend_extend hf] using
        ihl y₁ hy₁ (Data.comap_extend hf y₁ x)
    · rw [Cslib.Probability.PMF.tsum_map_mul]
      simp [Data.comap_extend hf]
  | loop_geometric _ _ hp hpt _ hB hinv hpx hx ihb =>
    subst hx₀
    simpa only [Code.rename, Code.loop, Cslib.Program.Code.map, Data.extend_comap hf x] using
      loop_geometric_map (leaf' := leaf') (extend_left_injective hf x)
        (fun u => by rw [Cond.holds_rename, Data.comap_extend hf]) hp hpt
        (fun z hI hc => by
          simpa only [Code.rename, Data.extend_extend hf] using
            ihb z hI hc (Data.comap_extend hf z x))
        hB hinv hpx hx

/-- Renaming a distributional execution along an injective register map `f : Fin r → Fin r'`
transforms the output distribution via `Data.extend f x` and preserves the expected step bound. -/
theorem rename {r' : ℕ} {f : Fin r → Fin r'} (hf : f.Injective) {x : Data r'}
    (h : ExecCodeDist w c (x.comap f) μ T) :
    ExecCodeDist w (c.rename f) x (μ.map fun y => y.extend f x) T :=
  ExecCodeDistBy.rename hf (fun hm => hm.rename hf) h

/-! ### Compilation of `ExecCodeDist` to flat `Program` semantics -/

/-- Finite-horizon Bellman inequality for `ExecCodeDist` inside any containing flat program `p`. -/
theorem expectedStepsWithin_assemble (h : ExecCodeDist w c x μ T) {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc (c.assemble pc)) (N : ℕ) :
    expectedStepsWithin w p N (.running ⟨pc, x⟩) ≤
      T + ∑' y, μ y * expectedStepsWithin w p N (.running ⟨pc + c.size, y⟩) :=
  h.toDistCodeExec.expectedStepsWithin_assemble (wordRAMControlLayout w p)
    (F := fun N pc x => expectedStepsWithin w p N (.running ⟨pc, x⟩))
    (fun _ _ => expectedStepsWithin_zero ..) (fun _ _ => expectedStepsWithin_mono ..)
    (fun hs n => by rw [expectedStepsWithin_running_succ, hs, ProbComp.expect_pure])
    (fun hl hp' n => by
      rcases hl with ⟨y, m, he, rfl, rfl⟩ | ⟨dst, src, rfl, hfit, rfl, rfl⟩
      · rw [Cslib.Probability.PMF.tsum_pure_mul]
        exact expectedStepsWithin_le_of_runs (he.runs hp') n
      · refine (expectedStepsWithin_running_le w p n _).trans_eq ?_
        rw [stepRand_rand_of_fits hp'.head hfit, ProbComp.expect_bind]
        simp only [ProbComp.expect_pure]
        simp only [Cslib.Program.Code.size, Cslib.Probability.PMF.tsum_map_mul, ProbComp.expect])
    hp N

/-- Full-horizon Bellman inequality for `ExecCodeDist` inside any containing flat program `p`. -/
theorem expectedStepsFrom_assemble (h : ExecCodeDist w c x μ T) {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc (c.assemble pc)) :
    expectedStepsFrom w p (.running ⟨pc, x⟩) ≤
      T + ∑' y, μ y * expectedStepsFrom w p (.running ⟨pc + c.size, y⟩) := by
  rw [← iSup_expectedStepsWithin w p (.running ⟨pc, x⟩)]
  refine iSup_le fun N => (h.expectedStepsWithin_assemble hp N).trans ?_
  refine add_le_add le_rfl (tsum_le_tsum fun y => mul_le_mul_right ?_ _)
  exact expectedStepsWithin_le_expectedStepsFrom w p N (.running ⟨pc + c.size, y⟩)

/-- Continuation upper-bound form of `expectedStepsFrom_assemble`. -/
theorem expectedStepsFrom_le (h : ExecCodeDist w c x μ T) {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc (c.assemble pc)) {k : Data r → ℝ≥0∞}
    (hk : ∀ y ∈ μ.support, expectedStepsFrom w p (.running ⟨pc + c.size, y⟩) ≤ k y) :
    expectedStepsFrom w p (.running ⟨pc, x⟩) ≤ T + ∑' y, μ y * k y :=
  (h.expectedStepsFrom_assemble hp).trans
    (add_le_add le_rfl (Cslib.Probability.PMF.tsum_mul_mono_support μ hk))

/-- Along `ExecCodeDist w c x μ T`, if no continuation from `⟨pc + c.size, y⟩` faults within
`T_hor` steps for any supported `y ∈ μ.support`, then running `p` from `⟨pc, x⟩` does not fault
within `T_hor` steps. -/
theorem evalRand_faulted_eq_zero (h : ExecCodeDist w c x μ T) {p : Program B r} {pc T_hor : ℕ}
    (hp : p.Contains pc (c.assemble pc))
    (hcont : ∀ y ∈ μ.support, ∀ t ≤ T_hor, evalRand w p t ⟨pc + c.size, y⟩ .faulted = 0) :
    ∀ t ≤ T_hor, evalRand w p t ⟨pc, x⟩ .faulted = 0 :=
  h.toDistCodeExec.safeWithin_assemble (wordRAMControlLayout w p)
    (Safe := fun pc x H => ∀ t ≤ H, evalRand w p t ⟨pc, x⟩ .faulted = 0)
    (fun hle hs t ht => hs t (ht.trans hle)) (fun _ => trivial)
    (fun _ => ⟨trivial, fun _ _ => trivial⟩)
    (fun _ hs hnext => evalRand_faulted_eq_zero_of_step hs hnext)
    (fun {_ x' _ _ pc' _} hl hp' hc => by
      rcases hl with ⟨y, m, he, rfl, rfl⟩ | ⟨dst, src, rfl, hfit, rfl, rfl⟩
      · exact evalRand_faulted_eq_zero_of_runs (he.runs hp') (hc y (by simp))
      · rintro (_ | k) ht
        · simp [evalRand]
        · rw [evalRand, runRand_succ, stepRand_rand_of_fits (s := ⟨pc', x'⟩) hp'.head hfit,
            bind_assoc]
          simp only [pure_bind, ProbComp.eval_bind, PMF.bind_apply]
          exact Cslib.Probability.PMF.tsum_mul_eq_const_of_support _ fun j hj => by
            simpa [evalRand, Code.size] using
              hc _ ((PMF.mem_support_map_iff ..).mpr ⟨j, hj, rfl⟩) k (by omega))
    hp hcont

/-- If every continuation from `⟨pc + c.size, y⟩` (`y ∈ μ.support`) is fault-free at all horizons,
then running `p` from `⟨pc, x⟩` is fault-free at all horizons. -/
theorem randFaultFree_assemble (h : ExecCodeDist w c x μ T) {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc (c.assemble pc))
    (hcont : ∀ y ∈ μ.support, RandFaultFree w p ⟨pc + c.size, y⟩) :
    RandFaultFree w p ⟨pc, x⟩ := by
  intro T_hor
  rw [← support_evalRand, ← PMF.apply_eq_zero_iff]
  exact h.evalRand_faulted_eq_zero hp
    (fun y hy t _ => (hcont y hy).evalRand_faulted_eq_zero t)
    T_hor le_rfl

/-- Along `ExecCodeDist w c x μ T`, the `μ`-weighted supremum halting probability from
`⟨pc + c.size, y⟩` is a lower bound on the supremum halting probability from `⟨pc, x⟩`. -/
theorem le_iSup_evalRand_halted (h : ExecCodeDist w c x μ T) {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc (c.assemble pc)) (v : ℕ) (d : Data r) :
    (∑' y, μ y * ⨆ T_hor : ℕ, evalRand w p T_hor ⟨pc + c.size, y⟩ (.halted v d)) ≤
      ⨆ T_hor : ℕ, evalRand w p T_hor ⟨pc, x⟩ (.halted v d) :=
  h.toDistCodeExec.le_reach_assemble (wordRAMControlLayout w p)
    (R := fun pc x => ⨆ T_hor : ℕ, evalRand w p T_hor ⟨pc, x⟩ (.halted v d))
    (fun hs => iSup_evalRand_halted_le_of_step hs v d)
    (fun hl hp' => by
      rcases hl with ⟨y, m, he, rfl, rfl⟩ | ⟨dst, src, rfl, hfit, rfl, rfl⟩
      · rw [Cslib.Probability.PMF.tsum_pure_mul]
        exact iSup_evalRand_halted_le_of_runs (he.runs hp') v d
      · rw [Cslib.Probability.PMF.tsum_map_mul]
        exact Probability.PMF.tsum_mul_iSup_le_iSup_of_step
          (fun t => by
            rw [evalRand, runRand_succ, stepRand_rand_of_fits (s := ⟨_, _⟩) hp'.head hfit,
              bind_assoc]
            simp only [pure_bind, ProbComp.eval_bind, PMF.bind_apply, evalRand,
              Cslib.Program.Code.size, le_rfl])
          (fun _ _ => evalRand_halted_mono w p _ v d))
    hp

/-- Compiling `ExecCodeDist w c x μ T` with `c.program out` yields:
1. `expectedTime w (c.program out) ⟨0, x⟩ ≤ T + 1`,
2. `RandFaultFree w (c.program out) ⟨0, x⟩`,
3. `AlmostSurelyHalts w (c.program out) ⟨0, x⟩` whenever `T ≠ ⊤`, and
4. for every `y : Data r`,
   `μ y ≤ ⨆ T_hor : ℕ, evalRand w (c.program out) T_hor ⟨0, x⟩ (.halted (y.regs out) y)`. -/
theorem program_halts (h : ExecCodeDist w c x μ T) (out : Fin r) :
    expectedTime w (c.program out) ⟨0, x⟩ ≤ T + 1 ∧
    RandFaultFree w (c.program out) ⟨0, x⟩ ∧
    (T ≠ ⊤ → AlmostSurelyHalts w (c.program out) ⟨0, x⟩) ∧
    ∀ y : Data r,
      μ y ≤ ⨆ T_hor : ℕ, evalRand w (c.program out) T_hor ⟨0, x⟩ (.halted (y.regs out) y) := by
  have hp : (c.program out).Contains 0 (c.assemble 0) :=
    (Program.Contains.self (c.program out)).append_left
  have hhalt : (c.program out)[0 + c.size]? = some (.halt out) := by simp [Code.program]
  have hexp : expectedTime w (c.program out) ⟨0, x⟩ ≤ T + 1 :=
    (h.expectedStepsFrom_le (k := fun _ => 1) hp fun y _ => by
      rw [expectedStepsFrom_running, stepRand_halt (s := ⟨0 + c.size, y⟩) hhalt,
        ProbComp.expect_pure, expectedStepsFrom_halted, add_zero]).trans_eq (by simp [μ.tsum_coe])
  have hff : RandFaultFree w (c.program out) ⟨0, x⟩ :=
    h.randFaultFree_assemble hp fun y _ t => by
      rw [← support_evalRand, ← PMF.apply_eq_zero_iff]
      cases t with
      | zero => simp [evalRand]
      | succ k =>
        rw [evalRand, runRand_succ, stepRand_halt (s := ⟨0 + c.size, y⟩) hhalt, pure_bind,
          runRand_halted]
        simp [PMF.pure_apply]
  refine ⟨hexp, hff, fun hT => AlmostSurelyHalts.of_expectedTime_ne_top hff
      (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hT, ENNReal.one_ne_top⟩) hexp), fun y => ?_⟩
  have h1 : (1 : ℝ≥0∞) ≤
      ⨆ T_hor : ℕ, evalRand w (c.program out) T_hor ⟨0 + c.size, y⟩ (.halted (y.regs out) y) :=
    le_iSup_of_le 1 <| by
      rw [evalRand, runRand_succ, stepRand_halt (s := ⟨0 + c.size, y⟩) hhalt, pure_bind,
        runRand_zero, ProbComp.eval_pure, PMF.pure_apply_self]
  exact ((by simpa using mul_le_mul_right h1 (μ y) : μ y ≤ _).trans
    (le_tsum (f := fun z => μ z *
      ⨆ T_hor : ℕ, evalRand w (c.program out) T_hor ⟨0 + c.size, z⟩ (.halted (y.regs out) y))
    y)).trans (h.le_iSup_evalRand_halted hp (y.regs out) y)

end ExecCodeDist

theorem ExecRand.expectedStepsWithin_assemble {w : ℕ} {c : Code B r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRand w c x m) {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc (c.assemble pc)) (N : ℕ) :
    expectedStepsWithin w p N (.running ⟨pc, x⟩) ≤
      ProbComp.expect m (fun z =>
        (z.2 : ℝ≥0∞) + expectedStepsWithin w p N (.running ⟨pc + c.size, z.1⟩)) := by
  refine ((ExecCodeDist.of_execRand h).expectedStepsWithin_assemble hp N).trans_eq ?_
  rw [ProbComp.expect_add,
    ← ProbComp.expect_map Prod.fst m (fun y =>
      expectedStepsWithin w p N (.running ⟨pc + c.size, y⟩))]
  rfl

/-- Along `ExecRand w c x m`, if no continuation from `⟨pc + c.size, y⟩` faults within `T` steps
for any supported outcome `y`, then running `p` from `⟨pc, x⟩` does not fault within `T` steps. -/
theorem ExecRand.evalRand_faulted_eq_zero {w : ℕ} {c : Code B r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRand w c x m) {p : Program B r} {pc T : ℕ}
    (hp : p.Contains pc (c.assemble pc))
    (hcont : ∀ z ∈ m.support, ∀ t ≤ T, evalRand w p t ⟨pc + c.size, z.1⟩ .faulted = 0) :
    ∀ t ≤ T, evalRand w p t ⟨pc, x⟩ .faulted = 0 :=
  (ExecCodeDist.of_execRand h).evalRand_faulted_eq_zero hp fun _ hy => by
    obtain ⟨z, hz, rfl⟩ := ExecCodeDistBy.mem_support_eval_fst_iff.mp hy
    exact hcont z hz

/-- Along `ExecRand w c x m`, the expected supremum halting probability from `⟨pc + c.size, y⟩` is a
lower bound on the supremum halting probability from `⟨pc, x⟩`. -/
theorem ExecRand.le_iSup_evalRand_halted {w : ℕ} {c : Code B r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRand w c x m) {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc (c.assemble pc)) (v : ℕ) (d : Data r) :
    ProbComp.expect m (fun z => ⨆ T : ℕ, evalRand w p T ⟨pc + c.size, z.1⟩ (.halted v d)) ≤
      ⨆ T : ℕ, evalRand w p T ⟨pc, x⟩ (.halted v d) :=
  (ProbComp.expect_map Prod.fst m
    (fun y => ⨆ T : ℕ, evalRand w p T ⟨pc + c.size, y⟩ (.halted v d))).symm.trans_le
    ((ExecCodeDist.of_execRand h).le_iSup_evalRand_halted hp v d)

/-- Geometric Las Vegas loop expected-step bound inside any flat program `p` containing
`(Code.loop cond body).assemble pc`. -/
theorem expectedStepsFrom_loop_le_of_geometric {w : ℕ} {cond : Cond r} {body : Code B r}
    (I Q : Data r → Prop) {μ_body : Data r → PMF (Data r)} {T_body : Data r → ℝ≥0∞}
    {B_body p_exit : ℝ≥0∞} {x : Data r}
    (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hbody : ∀ z, I z → cond.Holds z → ExecCodeDist w body z (μ_body z) (T_body z))
    (hB : ∀ z, I z → cond.Holds z → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z →
      ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv cond.Holds I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z →
      p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y})
    (hx_inv : Probability.PMF.LoopStateInv cond.Holds I Q x)
    {p : Program B r} {pc : ℕ} (hp : p.Contains pc ((Code.loop cond body).assemble pc))
    {k : Data r → ℝ≥0∞}
    (hk : ∀ y, ¬cond.Holds y → Q y →
      expectedStepsFrom w p (.running ⟨pc + (Code.loop cond body).size, y⟩) ≤ k y) :
    expectedStepsFrom w p (.running ⟨pc, x⟩) ≤
      ((B_body + 2) / p_exit + 2) + ∑' y, Probability.PMF.loopExit cond.Holds μ_body x y * k y := by
  have hloop := ExecCodeDist.loop_geometric I Q hp_pos hp_top hbody hB hinv hp_exit hx_inv
  refine hloop.expectedStepsFrom_le hp fun y hy => ?_
  obtain ⟨⟨hcy, hQy⟩, _⟩ := Probability.PMF.mem_support_loopExit hp_pos hinv hp_exit hx_inv hy
  exact hk y hcy hQy

end Cslib.WordRAM

end
