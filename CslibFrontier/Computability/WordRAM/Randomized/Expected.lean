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
public import CslibFrontier.Probability.PMF.Bind
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.LoopExit
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.EventBind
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

/-- Halting probability is monotone in the horizon `T` because `.halted` is absorbing. -/
theorem evalRand_haltedSet_mono (w : ℕ) (p : Program B r) (s : State r) :
    Monotone fun T => (evalRand w p T s).toOuterMeasure (RandCfg.haltedSet r) := by
  refine monotone_nat_of_le_succ fun T => ?_
  conv_rhs => rw [evalRand, runRand_add w p T 1, ProbComp.eval_bind]
  simp only [runRand_succ, runRand_zero, bind_pure]
  refine (le_of_eq (mul_one _).symm).trans ?_
  refine Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul_ennreal _ _ _ _ le_rfl ?_
  intro cfg _ hhalt
  obtain ⟨v, d, rfl⟩ := hhalt
  simp [stepRand_halted, PMF.toOuterMeasure_pure_apply, RandCfg.haltedSet]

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
  rw [expectedStepsFrom, tsum_eq_add_tsum_ite 0]
  have hzero : (runRand w p 0 (.running s)).eval.toOuterMeasure
      {cfg' | ∃ u, cfg' = .running u} = 1 := by simp [PMF.toOuterMeasure_pure_apply]
  have hshift := Nat.succ_injective.tsum_eq (f := fun t : ℕ => if t = 0 then 0 else
      (runRand w p t (.running s)).eval.toOuterMeasure {cfg' | ∃ u, cfg' = .running u})
    fun t ht => match t with | 0 => absurd rfl ht | k + 1 => ⟨k, rfl⟩
  simp only [Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hshift
  rw [hzero]; congr 1
  rw [(tsum_congr fun _ => by split_ifs <;> rfl).trans hshift.symm]
  simp_rw [runRand_succ, ProbComp.eval_bind, PMF.toOuterMeasure_bind_apply]
  rw [tsum_comm]
  simp only [ProbComp.expect, expectedStepsFrom, ENNReal.tsum_mul_left]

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
    expectedTime w p s ≤ T := by
  rw [h.expectedTime_eq_sum]
  exact (Finset.sum_le_sum fun _ _ => Cslib.Probability.PMF.toOuterMeasure_le_one _ _).trans_eq
    (by simp)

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

/-- Extract the right half of a `Code.seq` containment witness at offset `pc + c₁.size`. -/
theorem contains_seq_right {c₁ c₂ : Code B r} {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc ((Code.seq c₁ c₂).assemble pc)) :
    p.Contains (pc + c₁.size) (c₂.assemble (pc + c₁.size)) := by
  simpa only [Code.length_assemble] using
    hp.append_right (q₁ := c₁.assemble pc) (q₂ := c₂.assemble (pc + c₁.size))

private theorem contains_branch_pos {cond : Cond r} {pos neg : Code B r} {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc ((Code.branch cond pos neg).assemble pc)) :
    p.Contains (pc + neg.size + 2) (pos.assemble (pc + neg.size + 2)) := by
  have hc' := (hp.cons_tail.append_right (q₁ := neg.assemble (pc + 1))).cons_tail
  rwa [Code.length_assemble, show pc + 1 + neg.size + 1 = pc + neg.size + 2 by omega] at hc'

private theorem stepRand_branch_pos {w : ℕ} {cond : Cond r} {pos neg : Code B r} {x : Data r}
    {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc ((Code.branch cond pos neg).assemble pc)) (hc : cond.Holds x) :
    stepRand w p (.running ⟨pc, x⟩) = pure (.running ⟨pc + neg.size + 2, x⟩) := by
  have hbr : p[pc]? = some (.branch cond (pc + neg.size + 2)) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp.head
  simp [stepRand_branch (s := ⟨pc, x⟩) hbr, hc]

private theorem stepRand_branch_neg {w : ℕ} {cond : Cond r} {pos neg : Code B r} {x : Data r}
    {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc ((Code.branch cond pos neg).assemble pc)) (hc : ¬cond.Holds x) :
    stepRand w p (.running ⟨pc, x⟩) = pure (.running ⟨pc + 1, x⟩) := by
  have hbr : p[pc]? = some (.branch cond (pc + neg.size + 2)) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp.head
  simp [stepRand_branch (s := ⟨pc, x⟩) hbr, hc]

private theorem stepRand_branch_neg_jump {w : ℕ} {cond : Cond r} {pos neg : Code B r}
    {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc ((Code.branch cond pos neg).assemble pc)) (y : Data r) :
    stepRand w p (.running ⟨pc + 1 + neg.size, y⟩) =
      pure (.running ⟨pc + (Code.branch cond pos neg).size, y⟩) := by
  have hj : p[pc + 1 + neg.size]? = some (.jump (pc + neg.size + pos.size + 2)) := by
    simpa using (hp.cons_tail.append_right (q₁ := neg.assemble (pc + 1))).head
  simpa [Code.size, show pc + neg.size + pos.size + 2 = pc + (neg.size + pos.size + 2) by omega]
    using stepRand_jump (s := ⟨pc + 1 + neg.size, y⟩) hj

private theorem contains_loop_body {cond : Cond r} {body : Code B r} {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc ((Code.loop cond body).assemble pc)) :
    p.Contains (pc + 2) (body.assemble (pc + 2)) := by
  simpa [Nat.add_assoc, Code.assemble] using hp.cons_tail.cons_tail.append_left

private theorem stepRand_loop_holds {w : ℕ} {cond : Cond r} {body : Code B r} {x : Data r}
    {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc ((Code.loop cond body).assemble pc)) (hc : cond.Holds x) :
    stepRand w p (.running ⟨pc, x⟩) = pure (.running ⟨pc + 2, x⟩) := by
  simp [stepRand_branch (s := ⟨pc, x⟩) hp.head, hc]

private theorem stepRand_loop_not_holds {w : ℕ} {cond : Cond r} {body : Code B r} {x : Data r}
    {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc ((Code.loop cond body).assemble pc)) (hc : ¬cond.Holds x) :
    stepRand w p (.running ⟨pc, x⟩) = pure (.running ⟨pc + 1, x⟩) := by
  simp [stepRand_branch (s := ⟨pc, x⟩) hp.head, hc]

private theorem stepRand_loop_exit_jump {w : ℕ} {cond : Cond r} {body : Code B r}
    {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc ((Code.loop cond body).assemble pc)) (y : Data r) :
    stepRand w p (.running ⟨pc + 1, y⟩) =
      pure (.running ⟨pc + (Code.loop cond body).size, y⟩) := by
  simpa [Code.size, show pc + body.size + 3 = pc + (body.size + 3) by omega]
    using stepRand_jump (s := ⟨pc + 1, y⟩) hp.cons_tail.head

private theorem stepRand_loop_back {w : ℕ} {cond : Cond r} {body : Code B r}
    {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc ((Code.loop cond body).assemble pc)) (y : Data r) :
    stepRand w p (.running ⟨pc + 2 + body.size, y⟩) = pure (.running ⟨pc, y⟩) := by
  have hj : p[pc + 2 + body.size]? = some (.jump pc) := by
    simpa only [Code.length_assemble] using
      (hp.cons_tail.cons_tail.append_right (q₁ := body.assemble (pc + 2))).head
  exact stepRand_jump (s := ⟨pc + 2 + body.size, y⟩) hj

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
  ⟨pc + 2, stepRand_loop_holds hp hc, contains_loop_body hp, stepRand_loop_back hp⟩

/-- An until loop enters its body when the guard fails. -/
@[no_expose]
def RandLoopIteration.ofLoopUntil {w : ℕ} {cond : Cond r} {body : Code B r} {x : Data r}
    {p : Program B r} {pc : ℕ} (hc : ¬cond.Holds x)
    (hp : p.Contains pc ((Code.loopUntil cond body).assemble pc)) :
    RandLoopIteration w p pc x body where
  start := pc + 1
  enter := by simp [stepRand_branch (s := ⟨pc, x⟩) hp.head, hc]
  contains := hp.cons_tail.append_left
  back y := stepRand_jump (s := ⟨_, y⟩) (by
    simpa only [Code.length_assemble] using
      (hp.cons_tail.append_right (q₁ := body.assemble (pc + 1))).head)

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
    ← ProbComp.expect_const mb 1, ← ProbComp.expect_add]
  refine ProbComp.expect_congr_on_support fun z₁ hz₁ => ?_
  rw [expectedStepsFrom_running, iter.back z₁.1, ProbComp.expect_pure,
    hl z₁ hz₁, ProbComp.expect_bind,
    ← add_assoc, ← add_assoc, ← add_comm (z₁.2 : ℝ≥0∞), add_assoc (z₁.2 : ℝ≥0∞) 1 1,
    one_add_one_eq_two, ← ProbComp.expect_const (ml z₁.1) ((z₁.2 : ℝ≥0∞) + 2),
    ← ProbComp.expect_add]
  exact ProbComp.expect_congr_on_support fun z₂ _ => by
    simp only [ProbComp.expect_pure, Nat.cast_add, Nat.cast_ofNat]
    rw [← add_assoc ((z₁.2 : ℝ≥0∞) + 2) (z₂.2 : ℝ≥0∞), add_right_comm (z₁.2 : ℝ≥0∞) 2]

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
  | skip => simp [ProbComp.expect_pure, Code.size]
  | op ho =>
    rw [expectedStepsFrom_running, stepRand_op hp.head ho, ProbComp.expect_pure,
      ProbComp.expect_pure]
    simp [Code.size]
  | @rand dst src x hfit =>
    rw [expectedStepsFrom_running, stepRand_rand_of_fits hp.head hfit, ProbComp.expect_bind,
      ProbComp.expect_bind]
    simp only [ProbComp.expect_pure, Code.size, Cslib.Program.Code.size, Nat.cast_one]
    rw [ProbComp.expect_add, ProbComp.expect_const]
  | @seq c₁ c₂ x m₁ m₂ _ _ ih₁ ih₂ =>
    rw [ih₁ hp.append_left, ProbComp.expect_bind]
    refine ProbComp.expect_congr_on_support fun z₁ hz₁ => ?_
    rw [ih₂ z₁ hz₁ (contains_seq_right hp), ProbComp.expect_bind,
      ← ProbComp.expect_const (m₂ z₁.1) (z₁.2 : ℝ≥0∞), ← ProbComp.expect_add]
    exact ProbComp.expect_congr_on_support fun z₂ _ => by
      simp only [ProbComp.expect_pure, Code.size, Cslib.Program.Code.size, Nat.cast_add, add_assoc]
  | @branch_pos cond pos neg x m hc _ ih =>
    rw [expectedStepsFrom_running, stepRand_branch_pos hp hc, ProbComp.expect_pure,
      ih (contains_branch_pos hp), ProbComp.expect_map,
      ← ProbComp.expect_const m 1, ← ProbComp.expect_add]
    have hpc : pc + neg.size + 2 + pos.size = pc + (neg.size + pos.size + 2) := by omega
    exact ProbComp.expect_congr_on_support fun z _ => by
      simp only [Code.size, Cslib.Program.Code.size, hpc, Nat.cast_add, Nat.cast_one]; ac_rfl
  | @branch_neg cond pos neg x m hc _ ih =>
    rw [expectedStepsFrom_running, stepRand_branch_neg hp hc, ProbComp.expect_pure,
      ih hp.cons_tail.append_left, ProbComp.expect_map,
      ← ProbComp.expect_const m 1, ← ProbComp.expect_add]
    refine ProbComp.expect_congr_on_support fun z _ => ?_
    rw [expectedStepsFrom_running, stepRand_branch_neg_jump hp z.1, ProbComp.expect_pure]
    simp only [Nat.cast_add, Nat.cast_ofNat]
    rw [show (2 : ℝ≥0∞) = 1 + 1 from one_add_one_eq_two.symm]; ac_rfl
  | @loop_exit cond body x hc =>
    rw [expectedStepsFrom_running, stepRand_loop_not_holds hp hc, ProbComp.expect_pure,
      expectedStepsFrom_running, stepRand_loop_exit_jump hp x, ProbComp.expect_pure,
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
    ← ProbComp.expect_const m 1, ← ProbComp.expect_add]
  refine ProbComp.expect_congr_on_support fun z _ => ?_
  have hhalt : (c.program out)[0 + c.size]? = some (.halt out) := by
    simp [Code.program]
  rw [expectedStepsFrom_running, stepRand_halt (s := ⟨0 + c.size, z.1⟩) hhalt,
    ProbComp.expect_pure, expectedStepsFrom_halted, add_zero]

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

/-- Sequential additivity of `expectedCodeTime`: when `c₁` executes via `m₁`, the expected time of
`Code.seq c₁ c₂` equals the expected time of `c₁` plus the `m₁`-expected time of `c₂`. -/
theorem expectedCodeTime_seq {w : ℕ} {c₁ c₂ : Code B r} {x : Data r}
    {m₁ : ProbComp (Data r × ℕ)} (h₁ : ExecRand w c₁ x m₁) :
    expectedCodeTime w (.seq c₁ c₂) x =
      expectedCodeTime w c₁ x + ProbComp.expect m₁ (fun z => expectedCodeTime w c₂ z.1) := by
  classical
  by_cases h₂ : ∀ z ∈ m₁.support, ∃ m₂, ExecRand w c₂ z.1 m₂
  · have h₂_comp := fun z hz => codeComp_execRand (h₂ z hz)
    rw [(h₁.seq h₂_comp).expectedCodeTime_eq, h₁.expectedCodeTime_eq, ProbComp.expect_bind,
      ← ProbComp.expect_add]
    refine ProbComp.expect_congr_on_support fun z hz => ?_
    rw [ProbComp.expect_bind, (h₂_comp z hz).expectedCodeTime_eq,
      ← ProbComp.expect_const (codeComp w c₂ z.1) (z.2 : ℝ≥0∞), ← ProbComp.expect_add]
    exact ProbComp.expect_congr_on_support fun _ _ => by
      simp only [ProbComp.expect_pure, Nat.cast_add]
  · simp only [not_forall] at h₂; obtain ⟨z₀, hz₀, hnot₂⟩ := h₂
    have hnot_seq : ¬∃ m, ExecRand w (.seq c₁ c₂) x m := fun ⟨_, hm⟩ => by
      obtain ⟨_, _, h₁', h₂', _⟩ := Cslib.Program.ExecRand.seq_inv hm
      obtain rfl := h₁.unique h₁'
      exact hnot₂ ⟨_, h₂' z₀ hz₀⟩
    rw [expectedCodeTime_eq_top hnot_seq,
      ProbComp.expect_eq_top_of_mem_support hz₀ (expectedCodeTime_eq_top hnot₂), add_top]

/-- Sequential additivity after a deterministic prefix `Exec w c₁ x y n₁`. -/
theorem expectedCodeTime_seq_of_exec {w n₁ : ℕ} {c₁ c₂ : Code B r} {x y : Data r}
    (h₁ : Exec w c₁ x y n₁) :
    expectedCodeTime w (.seq c₁ c₂) x = n₁ + expectedCodeTime w c₂ y := by
  rw [expectedCodeTime_seq h₁.execRand, h₁.expectedCodeTime_eq, ProbComp.expect_pure]

theorem expectedCodeTime_branch_pos {w : ℕ} {cond : Cond r} {pos neg : Code B r} {x : Data r}
    (hc : cond.Holds x) :
    expectedCodeTime w (.branch cond pos neg) x = expectedCodeTime w pos x + 1 := by
  classical
  by_cases hp : ∃ m, ExecRand w pos x m
  · obtain ⟨m, hm⟩ := hp
    rw [(hm.branch_pos hc).expectedCodeTime_eq, hm.expectedCodeTime_eq, ProbComp.expect_map,
      ← ProbComp.expect_const m 1, ← ProbComp.expect_add]
    simp [Nat.cast_add]
  · have hnot : ¬∃ m, ExecRand w (.branch cond pos neg) x m := fun ⟨_, hm⟩ => by
      exact hp (Cslib.Program.ExecRand.exists_branch_pos hm hc)
    simp only [expectedCodeTime, hnot, hp, ↓reduceIte, top_add]

theorem expectedCodeTime_branch_neg {w : ℕ} {cond : Cond r} {pos neg : Code B r} {x : Data r}
    (hc : ¬cond.Holds x) :
    expectedCodeTime w (.branch cond pos neg) x = expectedCodeTime w neg x + 2 := by
  classical
  by_cases hn : ∃ m, ExecRand w neg x m
  · obtain ⟨m, hm⟩ := hn
    rw [(hm.branch_neg hc).expectedCodeTime_eq, hm.expectedCodeTime_eq, ProbComp.expect_map,
      ← ProbComp.expect_const m 2, ← ProbComp.expect_add]
    simp [Nat.cast_add]
  · have hnot : ¬∃ m, ExecRand w (.branch cond pos neg) x m := fun ⟨_, hm⟩ => by
      exact hn (Cslib.Program.ExecRand.exists_branch_neg hm hc)
    simp only [expectedCodeTime, hnot, hn, ↓reduceIte, top_add]

/-- Branch convexity / uniform upper bound on `expectedCodeTime (.branch cond pos neg)`. -/
theorem expectedCodeTime_branch_le {w : ℕ} {cond : Cond r} {pos neg : Code B r} {x : Data r}
    {B_steps : ℝ≥0∞}
    (hpos : cond.Holds x → expectedCodeTime w pos x + 1 ≤ B_steps)
    (hneg : ¬cond.Holds x → expectedCodeTime w neg x + 2 ≤ B_steps) :
    expectedCodeTime w (.branch cond pos neg) x ≤ B_steps := by
  by_cases hc : cond.Holds x
  · rw [expectedCodeTime_branch_pos hc]; exact hpos hc
  · rw [expectedCodeTime_branch_neg hc]; exact hneg hc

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
  rw [(ExecRand.loop_exit (body := body) hc).expectedCodeTime_eq, ProbComp.expect_pure]; rfl

theorem expectedCodeTime_loop_iter {w : ℕ} {cond : Cond r} {body : Code B r} {x : Data r}
    {mb : ProbComp (Data r × ℕ)} (hc : cond.Holds x) (hb : ExecRand w body x mb) :
    expectedCodeTime w (.loop cond body) x =
      expectedCodeTime w body x + 2 +
        ProbComp.expect mb (fun z => expectedCodeTime w (.loop cond body) z.1) := by
  classical
  by_cases hl : ∀ z ∈ mb.support, ∃ ml, ExecRand w (.loop cond body) z.1 ml
  · have hl_comp := fun z hz => codeComp_execRand (hl z hz)
    rw [(ExecRand.loop_iter hc hb hl_comp).expectedCodeTime_eq, hb.expectedCodeTime_eq,
      ProbComp.expect_bind, ← ProbComp.expect_const mb 2, ← ProbComp.expect_add,
      ← ProbComp.expect_add]
    refine ProbComp.expect_congr_on_support fun z hz => ?_
    rw [ProbComp.expect_bind, (hl_comp z hz).expectedCodeTime_eq,
      ← ProbComp.expect_const (codeComp w (.loop cond body) z.1) ((z.2 : ℝ≥0∞) + 2),
      ← ProbComp.expect_add]
    exact ProbComp.expect_congr_on_support fun _ _ => by
      simp only [ProbComp.expect_pure, Nat.cast_add, Nat.cast_ofNat]; ac_rfl
  · simp only [not_forall] at hl; obtain ⟨z₀, hz₀, hnot_l⟩ := hl
    have hnot_loop : ¬∃ m, ExecRand w (.loop cond body) x m := fun ⟨_, hm⟩ => by
      exact hnot_l (Cslib.Program.ExecRand.loop_continuation hm hc hb hz₀)
    rw [expectedCodeTime_eq_top hnot_loop,
      ProbComp.expect_eq_top_of_mem_support hz₀ (expectedCodeTime_eq_top hnot_l), add_top]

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
      · exact ⟨⟨_, ExecRand.loop_exit hc⟩, by rw [expectedCodeTime_loop_exit hc]; exact le_add_self⟩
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
  rw [expectedStepsWithin, Finset.sum_range_succ', add_comm]
  have hzero : (runRand w p 0 (.running s)).eval.toOuterMeasure
      {cfg' | ∃ u, cfg' = .running u} = 1 := by simp [PMF.toOuterMeasure_pure_apply]
  rw [hzero]
  simp_rw [runRand_succ, ProbComp.eval_bind, PMF.toOuterMeasure_bind_apply]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  simp only [ProbComp.expect, expectedStepsWithin, Finset.mul_sum]

theorem expectedStepsWithin_running_le (w : ℕ) (p : Program B r) (N : ℕ) (s : State r) :
    expectedStepsWithin w p N (.running s) ≤
      1 + ProbComp.expect (stepRand w p (.running s)) (expectedStepsWithin w p N) := by
  cases N with
  | zero => simp
  | succ N =>
    rw [expectedStepsWithin_running_succ]
    gcongr
    exact ProbComp.expect_mono fun cfg => expectedStepsWithin_mono w p cfg (Nat.le_succ N)

private theorem expectedStepsWithin_le_of_step {w : ℕ} {p : Program B r} {s s' : State r}
    (hstep : stepRand w p (.running s) = pure (.running s')) (N : ℕ) :
    expectedStepsWithin w p N (.running s) ≤
      1 + expectedStepsWithin w p N (.running s') := by
  refine (expectedStepsWithin_running_le w p N s).trans ?_
  rw [hstep, ProbComp.expect_pure]

private theorem tsum_expectedStepsWithin_le_of_step (w : ℕ) {p : Program B r}
    {pc_from pc_to : ℕ}
    (hstep : ∀ y, stepRand w p (.running ⟨pc_from, y⟩) = pure (.running ⟨pc_to, y⟩))
    (μ : PMF (Data r)) (N : ℕ) :
    (∑' y, μ y * expectedStepsWithin w p N (.running ⟨pc_from, y⟩)) ≤
      1 + ∑' y, μ y * expectedStepsWithin w p N (.running ⟨pc_to, y⟩) :=
  (Cslib.Probability.PMF.tsum_mul_mono_support μ
    fun y _ => expectedStepsWithin_le_of_step (hstep y) N).trans_eq
      (Cslib.Probability.PMF.tsum_mul_add_of_support μ fun _ _ => rfl)

private theorem evalRand_faulted_eq_zero_of_step {w : ℕ} {p : Program B r} {s s' : State r}
    (hstep : stepRand w p (.running s) = pure (.running s')) {T : ℕ}
    (hcont : ∀ t ≤ T - 1, evalRand w p t s' .faulted = 0) :
    ∀ t ≤ T, evalRand w p t s .faulted = 0
  | 0, _ => by simp [evalRand]
  | k + 1, hk => by
    rw [evalRand, runRand_succ, hstep, pure_bind]
    exact hcont k (by omega)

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
    exact ((expectedStepsWithin_le_of_step (stepRand_of_step_eq_next hs) N).trans
      (add_le_add le_rfl ih)).trans_eq (by push_cast; ac_rfl)

private theorem evalRand_faulted_eq_zero_of_runs {w n T : ℕ} {p : Program B r} {s s' : State r}
    (h : Runs w p s s' n) (hcont : ∀ t ≤ T, evalRand w p t s' .faulted = 0) :
    ∀ t ≤ T, evalRand w p t s .faulted = 0 := by
  induction h using Relation.RelatesInSteps.head_induction_on with
  | hrefl => exact hcont
  | hhead hs _ ih =>
    exact evalRand_faulted_eq_zero_of_step (stepRand_of_step_eq_next hs)
      fun t ht => ih t (by omega)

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
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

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
      ProbComp.expect_add, ProbComp.expect_const]
  simp_rw [hinner]
  rw [ProbComp.expect_add, ProbComp.expect_add, ProbComp.expect_const,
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
        (by simp [ProbComp.expect_map, ProbComp.expect_add, ProbComp.expect_const]))
      (fun hc _ ih => h_congr (h_branch_neg hc ih) (by simp [Functor.map_map])
        (by simp [ProbComp.expect_map, ProbComp.expect_add, ProbComp.expect_const]))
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
  classical
  let I' (u : Data r') : Prop := I (dec u) ∧ Ok u
  let Q' (u : Data r') : Prop := Q (dec u) ∧ Ok u
  let μ' (u : Data r') : PMF (Data r') :=
    if hu : I' u ∧ cond'.Holds u then
      (ih_body u hu.1.2 hu.1.1 ((hcond hu.1.2).mp hu.2)).choose
    else PMF.pure u
  have hμ' {u} (hIu : I' u) (hcu : cond'.Holds u) :
      ExecCodeDistBy leaf' body' u (μ' u) (T_body' (dec u)) ∧
        (∀ v ∈ (μ' u).support, Ok v) ∧ (μ' u).map dec = μ_body (dec u) := by
    have heq : μ' u = (ih_body u hIu.2 hIu.1 ((hcond hIu.2).mp hcu)).choose :=
      dite_eq_left ⟨hIu, hcu⟩
    simpa only [heq] using (ih_body u hIu.2 hIu.1 ((hcond hIu.2).mp hcu)).choose_spec
  have liftInv {u : Data r'} (hu : Ok u) (h : Probability.PMF.LoopStateInv cond I Q (dec u)) :
      Probability.PMF.LoopStateInv cond'.Holds I' Q' u :=
    h.elim (fun ⟨hc, hI⟩ => Or.inl ⟨(hcond hu).mpr hc, hI, hu⟩)
      (fun ⟨hc, hQ⟩ => Or.inr ⟨mt (hcond hu).mp hc, hQ, hu⟩)
  have hinv' : ∀ u, I' u → cond'.Holds u →
      ∀ v ∈ (μ' u).support, Probability.PMF.LoopStateInv cond'.Holds I' Q' v := by
    intro u hIu hcu v hv
    obtain ⟨-, hokv, hmap⟩ := hμ' hIu hcu
    exact liftInv (hokv v hv) (hinv (dec u) hIu.1 ((hcond hIu.2).mp hcu) (dec v)
      (hmap ▸ (PMF.mem_support_map_iff ..).mpr ⟨v, hv, rfl⟩))
  have hp' : ∀ u, I' u → cond'.Holds u → p_exit ≤ (μ' u).toOuterMeasure {v | ¬cond'.Holds v} := by
    intro u hIu hcu
    obtain ⟨-, hokv, hmap⟩ := hμ' hIu hcu
    refine (hp_exit (dec u) hIu.1 ((hcond hIu.2).mp hcu)).trans_eq ?_
    rw [← hmap, PMF.toOuterMeasure_map_apply]
    refine (PMF.toOuterMeasure_apply_eq_of_inter_support_eq _ ?_).symm
    ext v
    exact ⟨fun ⟨hv, hs⟩ => ⟨(not_congr (hcond (hokv v hs))).mp hv, hs⟩,
      fun ⟨hv, hs⟩ => ⟨(not_congr (hcond (hokv v hs))).mpr hv, hs⟩⟩
  have hxt := liftInv hok ha
  refine ⟨Probability.PMF.loopExit cond'.Holds μ' tgt,
    ExecCodeDistBy.loop_geometric I' Q' hp_pos hp_top (fun u hIu hcu => (hμ' hIu hcu).1)
      (fun u hIu hcu => hB' (dec u) hIu.1 ((hcond hIu.2).mp hcu)) hinv' hp' hxt,
    fun v hv => (Probability.PMF.mem_support_loopExit hp_pos hinv' hp' hxt hv).1.2.2,
    (Probability.PMF.loopExit_map_inv (g := dec) (cond := cond'.Holds) (cond' := cond)
      (I := I') (Q := Q') (μ_body := μ') (μ_body' := μ_body) hinv'
      (fun u hu => (hcond (hu.elim (fun h => h.2.2) (fun h => h.2.2))).symm)
      (fun u hIu hcu => (hμ' hIu hcu).2.2.symm) hxt).symm⟩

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
      ((ProbComp.unifFin (x.regs src)).eval.map fun k => x.set dst k.val) 1 := by
  have h := of_execRand (ExecRand.rand (B := B) (dst := dst) (src := src) hfit)
  refine h.congr_dist ?_ ?_
  · ext z
    simp [ProbComp.eval_map, PMF.map_apply]
  · simp [ProbComp.expect_map, ProbComp.expect_const]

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
                refine tsum_congr fun y => ?_; ring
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
    ExecCodeDist w (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + B₂) := by
  refine (h₁.seq h₂).mono (add_le_add le_rfl ?_)
  exact Cslib.Probability.PMF.tsum_mul_le_of_support μ₁ hB₂

/-- Sequencing after a deterministic first stage (`PMF.pure y`). -/
theorem seq_pure (h₁ : ExecCodeDist w c₁ x (PMF.pure y) T₁)
    (h₂ : ExecCodeDist w c₂ y μ T₂) :
    ExecCodeDist w (.seq c₁ c₂) x μ (T₁ + T₂) :=
  ExecCodeDistBy.seq_pure h₁ h₂

/-- Eliminate `ExecCodeDist` into primitive instruction/loop cases, discharging `of_execRand` once
via `ExecCodeDistBy.elim_prim`. -/
private theorem elim_prim {P : Code B r → Data r → PMF (Data r) → ℝ≥0∞ → Prop}
    (h_congr : ∀ {c x μ μ' T T'}, P c x μ T → μ = μ' → T ≤ T' → P c x μ' T')
    (h_exec : ∀ {c : Code B r} {x y : Data r} {n}, Exec w c x y n → P c x (PMF.pure y) n)
    (h_rand : ∀ {dst src : Fin r} {x : Data r}, Fits w (x.regs src) →
      P (.rand dst src) x ((ProbComp.unifFin (x.regs src)).eval.map fun k => x.set dst k.val) 1)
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
    (h_loop_iter : ∀ {loop body : Code B r} {x : Data r} {μb : PMF (Data r)}
      {μl : Data r → PMF (Data r)} {Tb : ℝ≥0∞} {Tl : Data r → ℝ≥0∞},
      (∀ {p pc}, p.Contains pc (loop.assemble pc) → RandLoopIteration w p pc x body) →
      P body x μb Tb → (∀ y ∈ μb.support, P loop y (μl y) (Tl y)) →
      P loop x (μb.bind μl) (Tb + 2 + ∑' y, μb y * Tl y))
    (h_loop_geom : ∀ {cond : Cond r} {body : Code B r}
      (I Q : Data r → Prop) {μ_body : Data r → PMF (Data r)} {T_body : Data r → ℝ≥0∞}
      {B_body p_exit : ℝ≥0∞} {x : Data r},
      0 < p_exit → p_exit ≠ ⊤ →
      (∀ z, I z → cond.Holds z → P body z (μ_body z) (T_body z)) →
      (∀ z, I z → cond.Holds z → T_body z ≤ B_body) →
      (∀ z, I z → cond.Holds z →
        ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv cond.Holds I Q y) →
      (∀ z, I z → cond.Holds z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y}) →
      Probability.PMF.LoopStateInv cond.Holds I Q x →
      P (.loop cond body) x (Probability.PMF.loopExit cond.Holds μ_body x)
        ((B_body + 2) / p_exit + 2))
    (h : ExecCodeDist w c x μ T) : P c x μ T :=
  ExecCodeDistBy.elim_prim h_congr
    (by
      intro x
      simpa using h_exec (Cslib.Program.Exec.skip (I := instructionSet w B r) (x := x)))
    (fun {o x m} ho => by
      cases o with
      | inl o =>
        cases h' : o.eval w x with
        | none => simp [evalGenericOp, h'] at ho
        | some y =>
          simp only [evalGenericOp, h', Option.map_some, Option.some.injEq] at ho
          subst ho
          simpa using h_exec (Exec.op h')
      | inr draw =>
        cases draw with
        | mk dst src =>
          simp only [evalGenericOp] at ho
          split at ho
          · rename_i hfit
            injection ho with hm
            subst hm
            exact h_congr (h_rand hfit) (by simp [ProbComp.eval_map]) le_rfl
          · cases ho)
    h_seq h_branch_pos h_branch_neg
    (fun hc => by simpa using h_exec (Exec.loop_exit hc))
    (fun hc => by
      simpa using h_exec (Cslib.Program.Exec.loopUntil_exit (I := instructionSet w B r) hc))
    (fun hc => h_loop_iter (RandLoopIteration.ofLoop hc))
    (fun hc => h_loop_iter (RandLoopIteration.ofLoopUntil hc))
    h_loop_geom h

private theorem support_of_execRand_preserves {R : Code B r → Prop} {S : Data r → Prop}
    (h_rand : ∀ {c : Code B r} {u : Data r} {m : ProbComp (Data r × ℕ)},
      ExecRand w c u m → R c → S u → ∀ z ∈ m.support, S z.1)
    (h_seq : ∀ {c₁ c₂}, R (.seq c₁ c₂) → R c₁ ∧ R c₂)
    (h_bpos : ∀ {cond pos neg}, R (.branch cond pos neg) → R pos)
    (h_bneg : ∀ {cond pos neg}, R (.branch cond pos neg) → R neg)
    (h_loop : ∀ {cond body}, R (.loop cond body) → R body)
    (h_loopUntil : ∀ {cond body}, R (.loopUntil cond body) → R body)
    (h : ExecCodeDist w c x μ T) (hR : R c) (hS : S x) :
    ∀ y ∈ μ.support, S y := by
  induction h with
  | of_execRand hm =>
    intro _ hy
    obtain ⟨z, hz, rfl⟩ := ExecCodeDistBy.mem_support_eval_fst_iff.mp hy
    exact h_rand hm hR hS z hz
  | mono _ _ ih => exact ih hR hS
  | seq _ _ ih₁ ih₂ =>
    intro y hy; supp_cases hy with ⟨z, hz, hyz⟩
    exact ih₂ z hz (h_seq hR).2 (ih₁ (h_seq hR).1 hS z hz) y hyz
  | branch_pos _ _ ih => exact ih (h_bpos hR) hS
  | branch_neg _ _ ih => exact ih (h_bneg hR) hS
  | loop_iter _ _ _ ihb ihl =>
    intro y hy; supp_cases hy with ⟨z, hz, hyz⟩
    exact ihl z hz hR (ihb (h_loop hR) hS z hz) y hyz
  | loopUntil_iter _ _ _ ihb ihl =>
    intro y hy
    supp_cases hy with ⟨z, hz, hyz⟩
    exact ihl z hz hR (ihb (h_loopUntil hR) hS z hz) y hyz
  | loop_geometric _ _ hp_pos _ _ _ hinv hp_exit hx_inv ih_body =>
    intro y hy
    obtain ⟨_, K, hK⟩ := Probability.PMF.mem_support_loopExit hp_pos hinv hp_exit hx_inv hy
    exact Probability.PMF.loopIter_support_of_preserves hinv
      (fun z hIz hcz hz _ hu => ih_body z hIz hcz (h_loop hR) hz _ hu) K hx_inv hS y hK

/-- Every state in the support of `μ` preserves `Data.Bounded w` when `x.Bounded w`. -/
theorem bounded (h : ExecCodeDist w c x μ T) (hx : x.Bounded w) :
    ∀ y ∈ μ.support, y.Bounded w :=
  h.support_of_execRand_preserves (R := fun _ => True)
    (fun hm _ hu _ hz => hm.bounded hu hz) (fun _ => ⟨trivial, trivial⟩)
    (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) trivial hx

/-- Any register `i` not written by `c` (`c.Preserves i`) is preserved across the support of `μ`. -/
theorem regs_eq {i : Fin r} (h : ExecCodeDist w c x μ T) (hi : c.Preserves i) :
    ∀ y ∈ μ.support, y.regs i = x.regs i :=
  h.support_of_execRand_preserves (R := (·.Preserves i))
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
  classical
  have : Nonempty (Data r) := ⟨a⟩
  let dec := Function.invFun g
  have hdec (z : Data r) : dec (g z) = z := Function.leftInverse_invFun hg z
  obtain ⟨μ, hμ, hsup, hmap⟩ := ExecCodeDistBy.loop_geometric_of_proj dec (fun u => ∃ z, u = g z)
    (fun ⟨z, hz⟩ => by simpa only [hz, hdec] using hcond z) hp_pos hp_top
    (fun _ ⟨z, hz⟩ hI hc => by
      subst hz
      rw [hdec] at hI hc ⊢
      exact ⟨(μ_body z).map g, ih_body z hI hc, fun v hv => by
        supp_cases hv with ⟨y, _, rfl⟩
        exact ⟨y, rfl⟩, by
          simp only [PMF.map_comp, Function.comp_def, hdec]
          exact PMF.map_id _⟩)
    hB' hinv hp_exit ⟨a, rfl⟩ (by rwa [hdec])
  refine hμ.congr_dist ?_ le_rfl
  rw [hdec] at hmap
  rw [← hmap, PMF.map_comp]
  exact (Cslib.Probability.PMF.map_congr_on_support μ _ id fun v hv => by
    obtain ⟨z, rfl⟩ := hsup v hv
    simp [hdec]).trans (PMF.map_id μ) |>.symm

private theorem rename_loop_geometric {r' : ℕ} {f : Fin r → Fin r'} (hf : f.Injective)
    {cond : Cond r} {body : Code B r} {I Q : Data r → Prop}
    {μ_body : Data r → PMF (Data r)} {T_body : Data r → ℝ≥0∞}
    {B_body p_exit : ℝ≥0∞} {x : Data r'}
    (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hB : ∀ z, I z → cond.Holds z → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z →
      ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv cond.Holds I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y})
    (ih_body : ∀ z, I z → cond.Holds z → ∀ {x' : Data r'}, x'.comap f = z →
      ExecCodeDist w (body.rename f) x' ((μ_body z).map fun y => y.extend f x') (T_body z))
    (hx_inv : Probability.PMF.LoopStateInv cond.Holds I Q (x.comap f)) :
    ExecCodeDist w (.loop (cond.rename f) (body.rename f)) x
      ((Probability.PMF.loopExit cond.Holds μ_body (x.comap f)).map fun y => y.extend f x)
      ((B_body + 2) / p_exit + 2) := by
  have h := loop_geometric_map (leaf' := ExecRand w) (cond' := cond.rename f)
    (body' := body.rename f) (extend_left_injective hf x)
    (fun u => by rw [Cond.holds_rename, Data.comap_extend hf]) hp_pos hp_top
    (fun z hzI hc => by
      simpa only [Data.extend_extend hf] using ih_body z hzI hc (Data.comap_extend hf z x))
    hB hinv hp_exit hx_inv
  rwa [Data.extend_comap hf x] at h

/-- Renaming a distributional execution along an injective register map `f : Fin r → Fin r'`
transforms the output distribution via `Data.extend f x` and preserves the expected step bound. -/
theorem rename {r' : ℕ} {f : Fin r → Fin r'} (hf : f.Injective) {x : Data r'}
    (h : ExecCodeDist w c (x.comap f) μ T) :
    ExecCodeDist w (c.rename f) x (μ.map fun y => y.extend f x) T := by
  generalize hx₀ : x.comap f = x₀ at h
  induction h generalizing x with
  | @of_execRand c _ m hm =>
    subst hx₀
    exact (of_execRand (hm.rename hf)).congr_dist
      (by rw [Functor.map_map, ProbComp.eval_map, ProbComp.eval_map, PMF.map_comp]; rfl)
      (by rw [ProbComp.expect_map])
  | mono _ hle ih => exact (ih hx₀).mono hle
  | @seq c₁ c₂ _ μ₁ μ₂ T₁ T₂ _ _ ih₁ ih₂ =>
    subst hx₀
    have hseq := (ih₁ rfl).seq (μ₂ := fun y' => (μ₂ (y'.comap f)).map fun z => z.extend f x)
      (T₂ := fun y' => T₂ (y'.comap f)) fun y' hy' => by
        supp_cases hy' with ⟨y₁, hy₁, rfl⟩
        simpa only [Data.comap_extend hf, Data.extend_extend hf] using
          ih₂ y₁ hy₁ (x := y₁.extend f x) (Data.comap_extend hf y₁ x)
    refine hseq.congr_dist ?_ ?_
    · rw [PMF.map_bind, PMF.bind_map]
      exact congrArg (μ₁.bind ·) (funext fun _ => by simp [Data.comap_extend hf])
    · rw [Cslib.Probability.PMF.tsum_map_mul]
      simp [Data.comap_extend hf]
  | branch_pos hc _ ih =>
    subst hx₀; exact branch_pos ((Cond.holds_rename _ _).2 hc) (ih rfl)
  | branch_neg hc _ ih =>
    subst hx₀; exact branch_neg (fun h => hc ((Cond.holds_rename _ _).1 h)) (ih rfl)
  | @loop_iter _ _ _ μb μl _ Tl hc _ _ ihb ihl
  | @loopUntil_iter _ _ _ μb μl _ Tl hc _ _ ihb ihl =>
    subst hx₀
    first
      | refine (loop_iter ((Cond.holds_rename _ _).2 hc) (ihb rfl)
          (μl := fun y' => (μl (y'.comap f)).map fun z => z.extend f x)
          (Tl := fun y' => Tl (y'.comap f)) ?_).congr_dist ?_ ?_
      | refine (loopUntil_iter (mt (Cond.holds_rename _ _).1 hc) (ihb rfl)
          (μl := fun y' => (μl (y'.comap f)).map fun z => z.extend f x)
          (Tl := fun y' => Tl (y'.comap f)) ?_).congr_dist ?_ ?_
    · intro y' hy'
      supp_cases hy' with ⟨y₁, hy₁, rfl⟩
      simpa only [Code.rename, Code.loop, Code.loopUntil, Cslib.Program.Code.map,
        Data.comap_extend hf, Data.extend_extend hf] using
        ihl y₁ hy₁ (x := y₁.extend f x) (Data.comap_extend hf y₁ x)
    · rw [PMF.map_bind, PMF.bind_map]
      exact congrArg (μb.bind ·) (funext fun _ => by simp [Data.comap_extend hf])
    · rw [Cslib.Probability.PMF.tsum_map_mul]
      simp [Data.comap_extend hf]
  | loop_geometric _ _ hp_pos hp_top _ hB hinv hp_exit hx_inv ih_body =>
    subst hx₀; exact rename_loop_geometric hf hp_pos hp_top hB hinv hp_exit ih_body hx_inv

/-! ### Compilation of `ExecCodeDist` to flat `Program` semantics -/

private theorem expectedStepsWithin_loop_exit {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc ((Code.loop cond body).assemble pc))
    {z : Data r} (hcz : ¬cond.Holds z) (N : ℕ) :
    expectedStepsWithin w p N (.running ⟨pc, z⟩) ≤
      2 + expectedStepsWithin w p N (.running ⟨pc + (Code.loop cond body).size, z⟩) :=
  ((expectedStepsWithin_le_of_step (stepRand_loop_not_holds hp hcz) N).trans
    (add_le_add le_rfl (expectedStepsWithin_le_of_step (stepRand_loop_exit_jump hp z) N))).trans_eq
    (by rw [← add_assoc, one_add_one_eq_two])

/-- Finite-horizon Bellman inequality for `ExecCodeDist` inside any containing flat program `p`. -/
theorem expectedStepsWithin_assemble (h : ExecCodeDist w c x μ T) {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc (c.assemble pc)) (N : ℕ) :
    expectedStepsWithin w p N (.running ⟨pc, x⟩) ≤
      T + ∑' y, μ y * expectedStepsWithin w p N (.running ⟨pc + c.size, y⟩) := by
  revert pc N
  refine h.elim_prim
    (P := fun c x μ T => ∀ {pc : ℕ}, p.Contains pc (c.assemble pc) → ∀ N : ℕ,
      expectedStepsWithin w p N (.running ⟨pc, x⟩) ≤
        T + ∑' y, μ y * expectedStepsWithin w p N (.running ⟨pc + c.size, y⟩))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ ih hμ hT _ hp N; exact hμ ▸ (ih hp N).trans (add_le_add hT le_rfl)
  · intro _ _ _ _ he _ hp N
    classical simpa [PMF.pure_apply] using expectedStepsWithin_le_of_runs (he.runs hp) N
  · intro _ _ _ hfit _ hp N
    refine (expectedStepsWithin_running_le w p N _).trans_eq ?_
    rw [stepRand_rand_of_fits hp.head hfit, ProbComp.expect_bind]
    simp only [ProbComp.expect_pure]
    simp only [Code.size, Cslib.Program.Code.size, Cslib.Probability.PMF.tsum_map_mul,
      ProbComp.expect]
  · intro c₁ c₂ _ μ₁ μ₂ _ _ ih₁ ih₂ pc hp N
    refine (ih₁ hp.append_left N).trans <| (add_le_add le_rfl ?_).trans_eq (add_assoc _ _ _).symm
    refine (Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y hy =>
      ih₂ y hy (contains_seq_right hp) N).trans_eq ?_
    simp_rw [mul_add, tsum_add]
    congr 1; simp only [Code.size, Cslib.Program.Code.size, Nat.add_assoc]
    exact (Cslib.Probability.PMF.tsum_bind_mul μ₁ μ₂ _).symm
  · intro _ pos neg _ _ _ hc ih pc hp N
    have hpc : pc + neg.size + 2 + pos.size = pc + (neg.size + pos.size + 2) := by omega
    refine ((expectedStepsWithin_le_of_step (stepRand_branch_pos hp hc) N).trans
      (add_le_add le_rfl (ih (contains_branch_pos hp) N))).trans_eq ?_
    simp only [Code.size, Cslib.Program.Code.size, hpc]; ac_rfl
  · intro _ _ _ _ μ _ hc ih _ hp N
    exact ((expectedStepsWithin_le_of_step (stepRand_branch_neg hp hc) N).trans
      (add_le_add le_rfl ((ih hp.cons_tail.append_left N).trans (add_le_add le_rfl
        (tsum_expectedStepsWithin_le_of_step w (stepRand_branch_neg_jump hp) μ N))))).trans_eq <|
      by rw [← one_add_one_eq_two]; ac_rfl
  · intro _ _ _ μb μl _ _ layout ihb ihl _ hp N
    let iter := layout hp
    refine ((expectedStepsWithin_le_of_step iter.enter N).trans
      (add_le_add le_rfl ((ihb iter.contains N).trans (add_le_add le_rfl <|
        (tsum_expectedStepsWithin_le_of_step w iter.back μb N).trans
          (add_le_add le_rfl (Cslib.Probability.PMF.tsum_mul_mono_support μb fun y hy =>
            ihl y hy hp N)))))).trans_eq ?_
    simp_rw [mul_add, tsum_add, Cslib.Probability.PMF.tsum_bind_mul]
    rw [← one_add_one_eq_two]; ac_rfl
  · intro _ _ _ _ _ _ _ _ _ hp_pos _ ih_body hB hinv hp_exit hx_inv pc hp N
    refine Probability.PMF.loopExit_bellman_le
      (F := fun n z => expectedStepsWithin w p n (.running ⟨pc, z⟩)) hp_pos hinv hp_exit
      (fun _ => by simp) (fun n _ z hIz hcz => ?_)
      (fun n hn z hcz _ => (expectedStepsWithin_loop_exit hp hcz (n + 1)).trans
        (add_le_add le_rfl (expectedStepsWithin_mono w p _ hn))) hx_inv
    rw [expectedStepsWithin_running_succ, stepRand_loop_holds hp hcz, ProbComp.expect_pure]
    have hbody := (ih_body z hIz hcz (contains_loop_body hp) n).trans
      (add_le_add (hB z hIz hcz) le_rfl)
    refine (add_le_add le_rfl (hbody.trans (add_le_add le_rfl
      (tsum_expectedStepsWithin_le_of_step w (stepRand_loop_back hp) _ n)))).trans_eq ?_
    rw [← one_add_one_eq_two]
    ac_rfl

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

private theorem evalRand_faulted_loop_exit {p : Program B r} {pc T_hor : ℕ}
    (hp : p.Contains pc ((Code.loop cond body).assemble pc))
    {z : Data r} (hcz : ¬cond.Holds z)
    (hcont : ∀ t ≤ T_hor, evalRand w p t ⟨pc + (Code.loop cond body).size, z⟩ .faulted = 0) :
    ∀ t ≤ T_hor, evalRand w p t ⟨pc, z⟩ .faulted = 0 :=
  evalRand_faulted_eq_zero_of_step (stepRand_loop_not_holds hp hcz)
    (evalRand_faulted_eq_zero_of_step (stepRand_loop_exit_jump hp z)
      fun t ht => hcont t (by omega))

/-- Along `ExecCodeDist w c x μ T`, if no continuation from `⟨pc + c.size, y⟩` faults within
`T_hor` steps for any supported `y ∈ μ.support`, then running `p` from `⟨pc, x⟩` does not fault
within `T_hor` steps. -/
theorem evalRand_faulted_eq_zero (h : ExecCodeDist w c x μ T) {p : Program B r} {pc T_hor : ℕ}
    (hp : p.Contains pc (c.assemble pc))
    (hcont : ∀ y ∈ μ.support, ∀ t ≤ T_hor, evalRand w p t ⟨pc + c.size, y⟩ .faulted = 0) :
    ∀ t ≤ T_hor, evalRand w p t ⟨pc, x⟩ .faulted = 0 := by
  revert pc T_hor
  refine h.elim_prim
    (P := fun c x μ _T => ∀ {pc T_hor : ℕ}, p.Contains pc (c.assemble pc) →
      (∀ y ∈ μ.support, ∀ t ≤ T_hor, evalRand w p t ⟨pc + c.size, y⟩ .faulted = 0) →
      ∀ t ≤ T_hor, evalRand w p t ⟨pc, x⟩ .faulted = 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ ih hμ _ _ _ hp hcont; subst hμ; exact ih hp hcont
  · intro _ _ y _ he _ _ hp hcont
    exact evalRand_faulted_eq_zero_of_runs (he.runs hp) (hcont y (by simp))
  · intro dst src x hfit pc _ hp hcont t ht
    cases t with
    | zero => simp [evalRand]
    | succ k =>
      rw [evalRand, runRand_succ, stepRand_rand_of_fits (s := ⟨pc, x⟩) hp.head hfit, bind_assoc]
      simp only [pure_bind]
      rw [ProbComp.eval_bind, PMF.bind_apply, tsum_eq_zero_iff]
      intro j
      by_cases hj : j ∈ (ProbComp.unifFin (x.regs src)).eval.support
      · have hzero : (runRand w p k (.running ⟨pc + 1, x.set dst j.val⟩)).eval .faulted = 0 := by
          simpa [evalRand, Code.size] using
            hcont _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨j, hj, rfl⟩) k (by omega)
        rw [hzero, mul_zero]
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hj, zero_mul]
  · intro _ _ _ _ _ _ _ ih₁ ih₂ _ _ hp hcont
    refine ih₁ hp.append_left fun y₁ hy₁ =>
      ih₂ y₁ hy₁ (contains_seq_right hp) fun y₂ hy₂ t ht => ?_
    simpa [Code.size, Nat.add_assoc] using
      hcont y₂ ((PMF.mem_support_bind_iff _ _ _).mpr ⟨y₁, hy₁, hy₂⟩) t ht
  · intro _ pos neg _ _ _ hc ih pc _ hp hcont
    have hpc : pc + neg.size + 2 + pos.size = pc + (neg.size + pos.size + 2) := by omega
    exact evalRand_faulted_eq_zero_of_step (stepRand_branch_pos hp hc)
      (ih (contains_branch_pos hp) fun y hy t ht => by
        simpa [Code.size, hpc] using hcont y hy t (by omega))
  · intro _ _ _ _ _ _ hc ih _ _ hp hcont
    exact evalRand_faulted_eq_zero_of_step (stepRand_branch_neg hp hc)
      (ih hp.cons_tail.append_left fun y hy =>
        evalRand_faulted_eq_zero_of_step (stepRand_branch_neg_jump hp y)
          fun t ht => hcont y hy t (by omega))
  · intro _ _ _ _ _ _ _ layout ihb ihl _ _ hp hcont
    let iter := layout hp
    exact evalRand_faulted_eq_zero_of_step iter.enter
      (ihb iter.contains fun y hy =>
        evalRand_faulted_eq_zero_of_step (iter.back y)
          (ihl y hy hp fun z hz t ht =>
            hcont z ((PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy, hz⟩) t (by omega)))
  · intro _ _ _ _ _ _ _ _ _ hp_pos _ ih_body _ hinv hp_exit hx_inv _ _ hp hcont
    refine Probability.PMF.loopExit_safe_within hp_pos hinv hp_exit (fun n _ z hIz hcz ih => ?_)
      (fun n hn z hcz _ hz => evalRand_faulted_loop_exit hp hcz hz n hn) hx_inv hcont
    cases n with
    | zero => simp [evalRand]
    | succ k =>
      rw [evalRand, runRand_succ, stepRand_loop_holds hp hcz, pure_bind]
      exact ih_body z hIz hcz (contains_loop_body hp) (fun u hu =>
        evalRand_faulted_eq_zero_of_step (stepRand_loop_back hp u) fun k' hk' =>
          ih k' (by omega) u hu) k le_rfl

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

private theorem iSup_evalRand_halted_loop_exit {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc ((Code.loop cond body).assemble pc))
    {z : Data r} (hcz : ¬cond.Holds z) (v : ℕ) (d : Data r) :
    (⨆ T_hor : ℕ, evalRand w p T_hor ⟨pc + (Code.loop cond body).size, z⟩ (.halted v d)) ≤
      ⨆ T_hor : ℕ, evalRand w p T_hor ⟨pc, z⟩ (.halted v d) :=
  (iSup_evalRand_halted_le_of_step (stepRand_loop_exit_jump hp z) v d).trans
    (iSup_evalRand_halted_le_of_step (stepRand_loop_not_holds hp hcz) v d)

private theorem iSup_evalRand_halted_loop_step {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc ((Code.loop cond body).assemble pc))
    {z : Data r} {μb : PMF (Data r)} (hcz : cond.Holds z) (v : ℕ) (d : Data r)
    (ihb : (∑' u, μb u * ⨆ T_hor : ℕ, evalRand w p T_hor ⟨pc + 2 + body.size, u⟩ (.halted v d)) ≤
      ⨆ T_hor : ℕ, evalRand w p T_hor ⟨pc + 2, z⟩ (.halted v d)) :
    (∑' u, μb u * ⨆ T_hor : ℕ, evalRand w p T_hor ⟨pc, u⟩ (.halted v d)) ≤
      ⨆ T_hor : ℕ, evalRand w p T_hor ⟨pc, z⟩ (.halted v d) :=
  (tsum_le_tsum fun u =>
    mul_le_mul_right (iSup_evalRand_halted_le_of_step (stepRand_loop_back hp u) v d) _).trans
    (ihb.trans (iSup_evalRand_halted_le_of_step (stepRand_loop_holds hp hcz) v d))

/-- Along `ExecCodeDist w c x μ T`, the `μ`-weighted supremum halting probability from
`⟨pc + c.size, y⟩` is a lower bound on the supremum halting probability from `⟨pc, x⟩`. -/
theorem le_iSup_evalRand_halted (h : ExecCodeDist w c x μ T) {p : Program B r} {pc : ℕ}
    (hp : p.Contains pc (c.assemble pc)) (v : ℕ) (d : Data r) :
    (∑' y, μ y * ⨆ T_hor : ℕ, evalRand w p T_hor ⟨pc + c.size, y⟩ (.halted v d)) ≤
      ⨆ T_hor : ℕ, evalRand w p T_hor ⟨pc, x⟩ (.halted v d) := by
  revert pc
  refine h.elim_prim
    (P := fun c x μ _T => ∀ {pc : ℕ}, p.Contains pc (c.assemble pc) →
      (∑' y, μ y * ⨆ T_hor : ℕ, evalRand w p T_hor ⟨pc + c.size, y⟩ (.halted v d)) ≤
        ⨆ T_hor : ℕ, evalRand w p T_hor ⟨pc, x⟩ (.halted v d))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ ih hμ _ _ hp; exact hμ ▸ ih hp
  · intro _ _ _ _ he _ hp
    classical simpa [PMF.pure_apply] using iSup_evalRand_halted_le_of_runs (he.runs hp) v d
  · intro dst src x hfit pc hp
    rw [Cslib.Probability.PMF.tsum_map_mul]
    simp_rw [ENNReal.mul_iSup]
    rw [ENNReal.tsum_iSup_of_monotone
      (f := fun T_hor k => (ProbComp.unifFin (x.regs src)).eval k *
        evalRand w p T_hor ⟨pc + (Code.rand dst src).size, x.set dst k.val⟩ (.halted v d))
      fun _ _ _ hT => mul_le_mul_right (evalRand_halted_mono w p _ v d hT) _]
    refine iSup_le fun T_hor => le_iSup_of_le (T_hor + 1) ?_
    rw [evalRand, runRand_succ, stepRand_rand_of_fits (s := ⟨pc, x⟩) hp.head hfit, bind_assoc]
    simp only [pure_bind, ProbComp.eval_bind, PMF.bind_apply, evalRand, Code.size,
      Cslib.Program.Code.size, le_rfl]
  · intro _ _ _ μ₁ μ₂ _ _ ih₁ ih₂ _ hp
    rw [Cslib.Probability.PMF.tsum_bind_mul]
    simp_rw [Code.size, Cslib.Program.Code.size, ← Nat.add_assoc]
    exact (Cslib.Probability.PMF.tsum_mul_mono_support μ₁ fun y₁ hy₁ =>
      ih₂ y₁ hy₁ (contains_seq_right hp)).trans (ih₁ hp.append_left)
  · intro cond pos neg _ _ _ hc ih pc hp
    rw [show pc + (Code.branch cond pos neg).size = pc + neg.size + 2 + pos.size by
      simp only [Code.size, Cslib.Program.Code.size]; omega]
    exact (ih (contains_branch_pos hp)).trans
      (iSup_evalRand_halted_le_of_step (stepRand_branch_pos hp hc) v d)
  · intro _ _ _ _ _ _ hc ih _ hp
    exact (tsum_le_tsum fun y => mul_le_mul_right
      (iSup_evalRand_halted_le_of_step (stepRand_branch_neg_jump hp y) v d) _).trans
      ((ih hp.cons_tail.append_left).trans
        (iSup_evalRand_halted_le_of_step (stepRand_branch_neg hp hc) v d))
  · intro _ _ _ μb _ _ _ layout ihb ihl _ hp
    let iter := layout hp
    rw [Cslib.Probability.PMF.tsum_bind_mul]
    exact (Cslib.Probability.PMF.tsum_mul_mono_support μb fun y hy => ihl y hy hp).trans
      ((tsum_le_tsum fun y =>
        mul_le_mul_right (iSup_evalRand_halted_le_of_step (iter.back y) v d) _).trans
        ((ihb iter.contains).trans (iSup_evalRand_halted_le_of_step iter.enter v d)))
  · intro _ _ _ _ _ _ _ _ _ hp_pos _ ih_body _ hinv hp_exit hx_inv _ hp
    exact Probability.PMF.tsum_loopExit_mul_le hp_pos hinv hp_exit
      (fun z hIz hcz => iSup_evalRand_halted_loop_step hp hcz v d
        (ih_body z hIz hcz (contains_loop_body hp)))
      (fun z hcz _ => iSup_evalRand_halted_loop_exit hp hcz v d) hx_inv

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
  have hμ : μ y ≤ μ y *
      ⨆ T_hor : ℕ, evalRand w (c.program out) T_hor ⟨0 + c.size, y⟩ (.halted (y.regs out) y) := by
    simpa using mul_le_mul_right h1 (μ y)
  exact (hμ.trans (le_tsum (f := fun z => μ z *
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
