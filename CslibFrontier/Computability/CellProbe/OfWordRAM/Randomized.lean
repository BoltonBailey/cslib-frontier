/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.CellProbe.OfWordRAM.Deterministic
public import CslibFrontier.Computability.CellProbe.Randomized
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.SuppCases

/-!
# Randomized and Las Vegas Word-RAM Simulation in `RandProbeTree`

Lifts the buffered simulator of `OfWordRAM.Deterministic` to `RandProbeTree` (coin-fixing
reduction after [Yao1977]): buffered randomized step/loop simulation (`simStepRand`, `simLoopRand`),
exact `.halt` telescoping, halting-limit identification (`ExecProgramDist`), finite-horizon
zero-error Las Vegas simulation (`simProgRand`, `simProgRand_lasVegas_spec`,
`exists_uniform_cutoff`), and exact finite-tree `ExecRand` simulation (`simExecRand`,
`simExecRandWide`).

## Main definitions

* `Cslib.CellProbe.SimOutcome.toRandCfg`, `Cslib.CellProbe.SimOutcome.dirty`,
  `Cslib.CellProbe.isContinuingCfg`: configuration projection, dirty count, and continuing-step
  predicate.
* `Cslib.CellProbe.simStepRand`, `Cslib.CellProbe.simLoopRand`, `Cslib.CellProbe.simProgRand`:
  buffered randomized step, loop, and finite-horizon Las Vegas `RandProbeTree` simulators.
* `Cslib.CellProbe.haltedLim`, `Cslib.CellProbe.ExecProgramDist`,
  `Cslib.CellProbe.fallbackOutcome`: distributional execution contract and zero-error fallback.
* `Cslib.CellProbe.probCompMaxSnd`, `Cslib.CellProbe.autoRandFuel`: finite-tree step bound and
  uniform fuel for `ExecRand`.

## Main results

* `Cslib.CellProbe.continuing_sum_add_halted_eq_running_sum`,
  `Cslib.CellProbe.continuing_sum_le_of_almostSurelyHalts`: exact `.halt` telescoping bounds.
* `Cslib.CellProbe.ExecProgramDist.haltedLim_eq`, `Cslib.CellProbe.execProgramDist_of_execCodeDist`,
  `Cslib.CellProbe.simProgRand_lasVegas_spec`, `Cslib.CellProbe.exists_uniform_cutoff`:
  halting-law identification, `ExecCodeDist` lifting, buffered Las Vegas simulation, and uniform
  cutoff selection.
* `Cslib.CellProbe.simExecRandLayout`, `Cslib.CellProbe.simExecRand`,
  `Cslib.CellProbe.simExecRandWide`: exact-distribution finite-tree `ExecRand` simulation.

## References

* [P. B. Miltersen, *Cell Probe Complexity — a Survey*, §1.2][Miltersen1999]
* [A. C.-C. Yao, *Probabilistic Computations: Toward a Unified Measure of Complexity*][Yao1977]
-/

public section

namespace Cslib.CellProbe

open Cslib.WordRAM Cslib.Probability
open scoped ENNReal

/-! ### 1. Buffered randomized step and clocked loop in `RandProbeTree` -/

/-- Project a buffered `SimOutcome` over base memory `m` to the corresponding `WordRAM.RandCfg r`.
-/
def SimOutcome.toRandCfg {r S regCells w wCell : ℕ} (base : ℕ)
    (m : Mem (S + regCells) wCell) : SimOutcome S w r → RandCfg r
  | .running pc regs wb ext => .running ⟨pc, reconstructData base m regs wb ext⟩
  | .halted out regs wb ext => .halted out (reconstructData base m regs wb ext)
  | .faulted => .faulted

/-- Number of buffered modified cells carried by a `SimOutcome`. -/
def SimOutcome.dirty {S w r : ℕ} : SimOutcome S w r → ℕ
  | .running _ _ wb _ => dirtyCount wb
  | .halted _ _ wb _ => dirtyCount wb
  | .faulted => 0

/-- Boolean predicate for active configurations not yet positioned at `Instr.halt` (the only
configurations on which `simStepRand` can increase `probes + dirty` by `1`). -/
def isContinuingCfg {B : Basis} {r : ℕ} (p : Program B r) : RandCfg r → Bool
  | .running s =>
    match p[s.pc]? with
    | some (.halt _) => false
    | _ => true
  | _ => false

private theorem isContinuingCfg_running_iff {B : Basis} {r : ℕ} (w : ℕ) (p : Program B r)
    (s : State r) :
    isContinuingCfg p (.running s) = true ↔ ∀ v, step w p s ≠ .halt v := by
  rcases hp : p[s.pc]? with _ | (o | _ | _ | _ | _) <;> simp only [isContinuingCfg, step, hp] <;>
    (try split) <;> simp

section RandLoop
variable {B : Basis} {r S regCells w wCell : ℕ}

/-- One step of buffered randomized flat-program simulation in `RandProbeTree`: maps `Instr.rand`
to `0`-probe `RandProbeTree.sample (ProbComp.unifFin ...)` and delegates all other instructions to
`RandProbeTree.ofProbeTree (simStepDet ...)`. -/
def simStepRand (base : ℕ) (p : Program B r) :
    SimOutcome S w r → RandProbeTree (S + regCells) wCell (SimOutcome S w r)
  | .running pc regs writeBuf extMem =>
    match p[pc]? with
    | some (.rand dst src) =>
      if Fits w (regs src) then do
        let k ← RandProbeTree.sample (ProbComp.unifFin (regs src))
        pure (.running (pc + 1) (Function.update regs dst k.val) writeBuf extMem)
      else pure .faulted
    | _ => RandProbeTree.ofProbeTree (simStepDet base p (.running pc regs writeBuf extMem))
  | st => pure st

private theorem simStepRand_spec (base : ℕ) (p : Program B r) (st : SimOutcome S w r)
    (m : Mem (S + regCells) wCell) (hcfg : (st.toRandCfg (w := w) base m).Bounded w) :
    let t := simStepRand (regCells := regCells) (w := w) (wCell := wCell) base p st
    (t.run m).map (fun z => z.1.1.toRandCfg base m) =
      (stepRand w p (st.toRandCfg base m)).eval ∧
    ∀ z ∈ (t.run m).support,
      z.1.2 = m ∧
      (z.1.1.toRandCfg (w := w) base m).Bounded w ∧
      z.2 + z.1.1.dirty ≤
        (if isContinuingCfg p (st.toRandCfg base m) then 1 else 0) + st.dirty := by
  intro t
  suffices hmain : (t.run m).map (fun z => z.1.1.toRandCfg base m) =
        (stepRand w p (st.toRandCfg base m)).eval ∧
      ∀ z ∈ (t.run m).support, z.1.2 = m ∧ z.2 + z.1.1.dirty ≤
        (if isContinuingCfg p (st.toRandCfg base m) then 1 else 0) + st.dirty from
    ⟨hmain.1, fun z hz => ⟨(hmain.2 z hz).1, stepRand_bounded hcfg (by
      rw [← ProbComp.support_eval, ← hmain.1, PMF.mem_support_map_iff]
      exact ⟨z, hz, rfl⟩), (hmain.2 z hz).2⟩⟩
  cases st with
  | halted _ _ _ _ => simp [t, simStepRand, SimOutcome.toRandCfg, stepRand_halted, isContinuingCfg]
  | faulted => simp [t, simStepRand, SimOutcome.toRandCfg, stepRand_faulted, isContinuingCfg]
  | running pc regs wb ext =>
    dsimp only [t, simStepRand, SimOutcome.toRandCfg]
    set x := reconstructData (w := w) base m regs wb ext
    split
    · next dst src hp =>
      by_cases hfit : Fits w (regs src)
      · rw [stepRand_rand_of_fits (s := ⟨pc, x⟩) hp hfit]
        simp [hfit, pmf_norm, SimOutcome.dirty, x, Data.set, reconstructData]
      · simp [hfit, stepRand_rand_of_not_fits (s := ⟨pc, x⟩) hp hfit, SimOutcome.dirty]
    · next hnot_rand =>
      obtain ⟨hm_eq, hdet_out⟩ :=
        simStepDet_spec (regCells := regCells) (wCell := wCell) base p pc m hcfg
      rw [stepRand_eq_ofOutcome_of_ne_rand (s := ⟨pc, x⟩) hnot_rand]
      simp only [RandProbeTree.run_ofProbeTree, pmf_norm, PMF.support_pure, Set.mem_singleton_iff,
        forall_eq, hm_eq, true_and]
      cases hs_out : step w p ⟨pc, x⟩ <;> rw [hs_out] at hdet_out
      · obtain ⟨wb', ext', hrun1, hrec', hpr1⟩ := hdet_out
        have hcont : isContinuingCfg p (.running ⟨pc, x⟩) = true :=
          (isContinuingCfg_running_iff w p _).mpr (by simp [hs_out])
        simpa [hrun1, hrec', RandCfg.ofOutcome, SimOutcome.toRandCfg, SimOutcome.dirty, hcont]
          using hpr1
      · simp [hdet_out.1, hdet_out.2, RandCfg.ofOutcome, SimOutcome.dirty, x]
      · simp [hdet_out.1, hdet_out.2, RandCfg.ofOutcome, SimOutcome.dirty]

/-- Clocked `K`-step buffered randomized execution in `RandProbeTree`. -/
def simLoopRand (base : ℕ) (p : Program B r) :
    ℕ → SimOutcome S w r → RandProbeTree (S + regCells) wCell (SimOutcome S w r)
  | 0, st => pure st
  | K + 1, st => do
      let st' ← simStepRand base p st
      simLoopRand base p K st'

private theorem simLoopRand_succ (base : ℕ) (p : Program B r) (K : ℕ) (st : SimOutcome S w r) :
    simLoopRand (regCells := regCells) (wCell := wCell) base p (K + 1) st =
      simLoopRand (regCells := regCells) (wCell := wCell) base p K st >>= simStepRand base p := by
  induction K generalizing st with
  | zero => simp [simLoopRand]
  | succ K ih =>
    rw [simLoopRand, simLoopRand, bind_assoc]
    exact congrArg (simStepRand base p st >>= ·) (funext ih)

private theorem simStepRand_worstCase_probes (base : ℕ) (p : Program B r) (st : SimOutcome S w r)
    (m : Mem (S + regCells) wCell) :
    ∀ z ∈ ((simStepRand (regCells := regCells) (w := w) (wCell := wCell) base p st).run m).support,
      z.1.2 = m ∧ z.2 ≤ 1 := by
  cases st with
  | running pc regs wb ext =>
    dsimp only [simStepRand]
    split
    · split_ifs <;> simp
    · simp [simStepDet_nextMem, simStepDet_probes_le]
  | _ => simp [simStepRand]

private theorem simLoopRand_worstCase_probes (base : ℕ) (p : Program B r) (K : ℕ)
    (st : SimOutcome S w r) (m : Mem (S + regCells) wCell) :
    ∀ z ∈
      ((simLoopRand (regCells := regCells) (w := w) (wCell := wCell) base p K st).run m).support,
      z.1.2 = m ∧ z.2 ≤ K := by
  induction K generalizing st with
  | zero => simp [simLoopRand]
  | succ K ih =>
    intro z hz
    supp_cases hz [simLoopRand, RandProbeTree.run_bind] with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    obtain ⟨hm₁, hpr₁⟩ := simStepRand_worstCase_probes base p st m z₁ hz₁
    obtain ⟨hm₂, hpr₂⟩ := ih z₁.1.1 z₂ (hm₁ ▸ hz₂)
    exact ⟨hm₂, by omega⟩

private theorem simLoopRand_spec (base : ℕ) (p : Program B r) (K : ℕ) (st : SimOutcome S w r)
    (m : Mem (S + regCells) wCell) (hcfg : (st.toRandCfg (w := w) base m).Bounded w) :
    let loop := simLoopRand (regCells := regCells) (w := w) (wCell := wCell) base p K st
    (loop.run m).map (fun z => z.1.1.toRandCfg base m) =
      (runRand w p K (st.toRandCfg base m)).eval ∧
    (∀ z ∈ (loop.run m).support, z.1.2 = m ∧ (z.1.1.toRandCfg (w := w) base m).Bounded w) ∧
    (∑' z, (loop.run m) z * ((z.2 + z.1.1.dirty : ℕ) : ℝ≥0∞)) ≤
      (st.dirty : ℝ≥0∞) +
        ∑ t ∈ Finset.range K,
          (runRand w p t (st.toRandCfg base m)).eval.toOuterMeasure
            {cfg | isContinuingCfg p cfg = true} := by
  induction K with
  | zero => exact ⟨by simp [simLoopRand], by simpa [simLoopRand] using hcfg, by simp [simLoopRand]⟩
  | succ K ih =>
    obtain ⟨hmap_K, hsup_K, hexp_K⟩ := ih
    simp only [simLoopRand_succ]
    set loop_K := simLoopRand (regCells := regCells) (w := w) (wCell := wCell) base p K st
    refine ⟨?_, ?_, ?_⟩
    · rw [RandProbeTree.run_bind, runRand_add w p K 1]
      simp only [pmf_norm, ← hmap_K]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨st₁, m₁⟩, p₁⟩ hz₁ => ?_
      obtain ⟨rfl, hbdd₁⟩ := hsup_K _ hz₁
      simp only [runRand_succ, runRand_zero, bind_pure]
      exact (simStepRand_spec base p st₁ m₁ hbdd₁).1
    · intro z hz
      supp_cases hz [RandProbeTree.run_bind] with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
      obtain ⟨hm₁, hbdd₁⟩ := hsup_K z₁ hz₁
      obtain ⟨hm₂, hbdd₂, -⟩ := (simStepRand_spec base p z₁.1.1 m hbdd₁).2 z₂ (hm₁ ▸ hz₂)
      exact ⟨hm₂, hbdd₂⟩
    · rw [RandProbeTree.run_bind, Probability.PMF.tsum_bind_mul]
      calc _ ≤ ∑' z₁, (loop_K.run m) z₁ * (((z₁.2 + z₁.1.1.dirty : ℕ) : ℝ≥0∞) +
              Set.indicator {cfg | isContinuingCfg p cfg = true} 1 (z₁.1.1.toRandCfg base m)) :=
            Probability.PMF.tsum_mul_mono_support _ fun ⟨⟨st₁, m₁⟩, p₁⟩ hz₁ => ?_
        _ ≤ _ := by
            simp only [mul_add]
            rw [tsum_add, Finset.sum_range_succ, ← add_assoc, ← hmap_K,
              Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, Probability.PMF.tsum_map_mul]
            exact add_le_add hexp_K le_rfl
      obtain ⟨rfl, hbdd₁⟩ := hsup_K _ hz₁
      rw [Probability.PMF.tsum_map_mul]
      refine Probability.PMF.tsum_mul_le_of_support _ fun z₂ hz₂ => ?_
      obtain ⟨-, -, hpr₂⟩ := (simStepRand_spec base p st₁ m₁ hbdd₁).2 z₂ hz₂
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      split_ifs at hpr₂ ⊢ <;> exact_mod_cast (by omega)

end RandLoop

/-! ### 2. Exact telescoping of the `.halt` instruction step -/

private theorem stepRand_haltedSet_identity {B : Basis} {r w : ℕ} (p : Program B r)
    (cfg : RandCfg r) :
    Set.indicator {c | isContinuingCfg p c = true} (1 : RandCfg r → ℝ≥0∞) cfg +
        (stepRand w p cfg).eval.toOuterMeasure (RandCfg.haltedSet r) =
      Set.indicator (RandCfg.runningSet r) (1 : RandCfg r → ℝ≥0∞) cfg +
        Set.indicator (RandCfg.haltedSet r) (1 : RandCfg r → ℝ≥0∞) cfg := by
  rcases cfg with s | ⟨v, d⟩ | _
  · by_cases hrand : ∃ dst src, p[s.pc]? = some (.rand dst src)
    · obtain ⟨dst, src, hp⟩ := hrand
      by_cases hfit : Fits w (s.data.regs src) <;>
        simp [isContinuingCfg_running_iff w p s, step_rand hp, stepRand_rand_of_fits hp,
          stepRand_rand_of_not_fits hp, hfit, PMF.toOuterMeasure_pure_apply]
    · rw [stepRand_eq_ofOutcome_of_ne_rand fun dst src h => hrand ⟨dst, src, h⟩]
      cases hs : step w p s <;>
        simp [isContinuingCfg_running_iff w p s, hs, RandCfg.ofOutcome,
          PMF.toOuterMeasure_pure_apply]
  · simp [isContinuingCfg, stepRand_halted, PMF.toOuterMeasure_pure_apply]
  · simp [isContinuingCfg, stepRand_faulted, PMF.toOuterMeasure_pure_apply]

private theorem evalRand_succ_right {B : Basis} {r : ℕ} (w : ℕ) (p : Program B r) (K : ℕ)
    (s : State r) :
    evalRand w p (K + 1) s = (evalRand w p K s).bind fun cfg => (stepRand w p cfg).eval := by
  rw [evalRand, runRand_add w p K 1, ProbComp.eval_bind]
  simp only [evalRand, runRand_succ, runRand_zero, bind_pure]

theorem continuing_sum_add_halted_eq_running_sum {B : Basis} {r w : ℕ} (p : Program B r)
    (s₀ : State r) (K : ℕ) :
    (∑ t ∈ Finset.range K,
        (evalRand w p t s₀).toOuterMeasure {cfg | isContinuingCfg p cfg = true}) +
      (evalRand w p K s₀).toOuterMeasure (RandCfg.haltedSet r) =
      ∑ t ∈ Finset.range K, (evalRand w p t s₀).toOuterMeasure (RandCfg.runningSet r) := by
  induction K with
  | zero => simp [PMF.toOuterMeasure_pure_apply]
  | succ K ih =>
    have hstep_rel :
        (evalRand w p K s₀).toOuterMeasure {cfg | isContinuingCfg p cfg = true} +
          (evalRand w p (K + 1) s₀).toOuterMeasure (RandCfg.haltedSet r) =
        (evalRand w p K s₀).toOuterMeasure (RandCfg.runningSet r) +
          (evalRand w p K s₀).toOuterMeasure (RandCfg.haltedSet r) := by
      rw [evalRand_succ_right, PMF.toOuterMeasure_bind_apply]
      simp only [Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator (evalRand w p K s₀),
        ← tsum_add, ← mul_add, stepRand_haltedSet_identity]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc, hstep_rel,
      ← add_assoc, add_right_comm _ _ ((evalRand w p K s₀).toOuterMeasure (RandCfg.haltedSet r)),
      ih]

theorem continuing_sum_le_of_almostSurelyHalts {B : Basis} {r w : ℕ} {p : Program B r}
    {s₀ : State r} {T : ℝ≥0∞} (has : AlmostSurelyHalts w p s₀)
    (hexp : expectedTime w p s₀ ≤ T + 1) (K : ℕ) :
    (∑ t ∈ Finset.range K,
        (evalRand w p t s₀).toOuterMeasure {cfg | isContinuingCfg p cfg = true}) ≤ T := by
  refine (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp ?_
  conv_lhs => rw [← has.2, ENNReal.add_iSup]
  refine iSup_le fun M => ?_
  calc _ ≤ (∑ t ∈ Finset.range (max K M),
          (evalRand w p t s₀).toOuterMeasure {cfg | isContinuingCfg p cfg = true}) +
        (evalRand w p (max K M) s₀).toOuterMeasure (RandCfg.haltedSet r) :=
      add_le_add (Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left K M)))
        (evalRand_haltedSet_mono w p s₀ (le_max_right K M))
    _ = _ := continuing_sum_add_halted_eq_running_sum p s₀ _
    _ ≤ T + 1 := (sum_le_tsum _).trans hexp

/-! ### 3. Halting-limit identification, `ExecProgramDist`, and zero-error fallback -/

/-- Supremum halting probability of `p` from `⟨0, x⟩` at `(vy.1, vy.2)`. -/
@[expose] noncomputable def haltedLim {B : Basis} {r : ℕ} (w : ℕ) (p : Program B r) (x : Data r)
    (vy : ℕ × Data r) : ℝ≥0∞ :=
  ⨆ K : ℕ, evalRand w p K ⟨0, x⟩ (.halted vy.1 vy.2)

private theorem halted_injective {r : ℕ} :
    Function.Injective fun vy : ℕ × Data r => RandCfg.halted vy.1 vy.2 :=
  fun ⟨_, _⟩ ⟨_, _⟩ h => by
    cases h
    rfl

/-- Distributional execution contract for a flat `WordRAM.Program B r`: from `⟨0, x⟩`, `p` never
faults, has expected instruction count at most `T`, and dominates `μ : PMF (ℕ × Data r)` at its
supremum halting probabilities. Because `∑' vy, μ vy = 1` and `∑' vy, haltedLim w p x vy ≤ 1`,
domination forces exact equality `haltedLim w p x vy = μ vy` (`ExecProgramDist.haltedLim_eq`) and
almost-sure halting (`ExecProgramDist.almostSurelyHalts`). -/
@[expose] def ExecProgramDist {B : Basis} {r : ℕ} (w : ℕ) (p : Program B r) (x : Data r)
    (μ : PMF (ℕ × Data r)) (T : ℝ≥0∞) : Prop :=
  expectedTime w p ⟨0, x⟩ ≤ T ∧
  RandFaultFree w p ⟨0, x⟩ ∧
  ∀ vy : ℕ × Data r, μ vy ≤ haltedLim w p x vy

namespace ExecProgramDist

variable {B : Basis} {r w : ℕ} {p : Program B r} {x : Data r} {μ : PMF (ℕ × Data r)} {T : ℝ≥0∞}

private theorem halted_tight (h : ExecProgramDist w p x μ T) :
    (⨆ K : ℕ, (evalRand w p K ⟨0, x⟩).toOuterMeasure (RandCfg.haltedSet r)) = 1 ∧
      ∀ vy : ℕ × Data r, haltedLim w p x vy = μ vy := by
  simpa only [PMF.toOuterMeasure_apply_singleton, haltedLim] using
    Probability.PMF.iSup_disjoint_fiber_eq μ
      (fun K => evalRand w p K ⟨0, x⟩)
      (fun vy : ℕ × Data r => {.halted vy.1 vy.2}) (RandCfg.haltedSet r)
      (fun vy => by
        simpa only [PMF.toOuterMeasure_apply_singleton] using
          evalRand_halted_mono w p ⟨0, x⟩ vy.1 vy.2)
      (fun vy => Set.singleton_subset_iff.mpr ⟨vy.1, vy.2, rfl⟩)
      (fun _ _ hne => Set.disjoint_singleton.mpr (halted_injective.ne hne))
      (fun vy => by simpa only [PMF.toOuterMeasure_apply_singleton, haltedLim] using h.2.2 vy)

theorem haltedLim_eq (h : ExecProgramDist w p x μ T) (vy : ℕ × Data r) :
    haltedLim w p x vy = μ vy :=
  h.halted_tight.2 vy

theorem evalRand_halted_le (h : ExecProgramDist w p x μ T) (K : ℕ) (vy : ℕ × Data r) :
    evalRand w p K ⟨0, x⟩ (.halted vy.1 vy.2) ≤ μ vy := by
  rw [← h.haltedLim_eq vy]
  exact le_iSup (fun k => evalRand w p k ⟨0, x⟩ (.halted vy.1 vy.2)) K

theorem almostSurelyHalts (h : ExecProgramDist w p x μ T) :
    AlmostSurelyHalts w p ⟨0, x⟩ :=
  ⟨h.2.1, h.halted_tight.1⟩

end ExecProgramDist

/-- Lift a structured `ExecCodeDist w c x μ T` certificate to `ExecProgramDist` on `c.program out`.
-/
theorem execProgramDist_of_execCodeDist {B : Basis} {r w : ℕ} {c : Code B r} {x : Data r}
    {μ : PMF (Data r)} {T : ℝ≥0∞} (h : ExecCodeDist w c x μ T) (out : Fin r) :
    ExecProgramDist w (c.program out) x (μ.map fun y => (y.regs out, y)) (T + 1) := by
  obtain ⟨hexp, hff, _, hdom⟩ := h.program_halts out
  refine ⟨hexp, hff, fun ⟨v, y⟩ => ?_⟩
  by_cases hv : v = y.regs out
  · subst hv
    exact (Probability.PMF.map_apply_of_injective μ (f := fun y : Data r => (y.regs out, y))
      (fun _ _ h => (Prod.mk.inj h).2) y).trans_le (hdom y)
  · refine ((PMF.apply_eq_zero_iff _ _).mpr fun hmem => ?_).trans_le zero_le
    supp_cases hmem with ⟨a, -, rfl, rfl⟩
    exact hv rfl

/-- Pure-Lean fallback halting outcome for `p` from `⟨0, x⟩`: selects a reachable `(v, y)` with
positive halting limit `0 < haltedLim w p x (v, y)` when one exists, or `(0, x)` otherwise. -/
noncomputable def fallbackOutcome {B : Basis} {r : ℕ} (w : ℕ) (p : Program B r) (x : Data r) :
    ℕ × Data r :=
  letI := Classical.propDecidable
  if h : ∃ vy : ℕ × Data r, 0 < haltedLim w p x vy then Classical.choose h else (0, x)

theorem fallbackOutcome_mem_support {B : Basis} {r w : ℕ} {p : Program B r} {x : Data r}
    {μ : PMF (ℕ × Data r)} {T : ℝ≥0∞} (h : ExecProgramDist w p x μ T) :
    fallbackOutcome w p x ∈ μ.support := by
  obtain ⟨vy₀, hvy₀⟩ := μ.support_nonempty
  have hex : ∃ vy : ℕ × Data r, 0 < haltedLim w p x vy :=
    ⟨vy₀, (h.haltedLim_eq vy₀).symm ▸ pos_iff_ne_zero.mpr hvy₀⟩
  rw [fallbackOutcome, dite_eq_left hex, PMF.mem_support_iff, ← h.haltedLim_eq]
  exact (Classical.choose_spec hex).ne'

/-! ### 4. Buffered finite-horizon Las Vegas simulator `simProgRand` -/

section SimProgRand
variable {B : Basis} {r S regCells w wCell : ℕ} {input : Fin r → Bool} {base : ℕ} {Out : Type}

private noncomputable def finishSimProgRand (L : RegLayout r input base S w regCells wCell)
    (p : Program B r) (regs₀ : Fin r → ℕ) (decode : ℕ → (Fin r → ℕ) → Option Out)
    (defaultAns : Out) : SimOutcome S w r → RandProbeTree (S + regCells) wCell Out
  | .halted v regs' writeBuf' _ => do
      let _ ← RandProbeTree.ofProbeTree (commitHalted L regs' writeBuf')
      pure ((decode v regs').getD defaultAns)
  | _ => do
      let dataVals ← RandProbeTree.ofProbeTree
        (readFin (fun j : Fin S => Fin.castAdd regCells j))
      let x₀ : Data r :=
        { regs := regs₀
          mem := fun a =>
            if ha : base ≤ a ∧ a < base + S then
              (dataVals ⟨a - base, by omega⟩).toNat % 2 ^ w
            else 0 }
      let vy := fallbackOutcome w p x₀
      let _ ← RandProbeTree.ofProbeTree (writeFin (fun c => c) (L.pack vy.2))
      pure ((decode vy.1 vy.2.regs).getD defaultAns)

/-- Buffered finite-horizon `RandProbeTree` simulator for a flat `WordRAM.Program B r`:
1. Reloads persistent registers via `L.reload argRegs` (`regs₀ = (L.unpack argRegs m).regs`).
2. Runs `K` buffered steps via `simLoopRand` without mutating cell memory `m`.
3. On `.halted v regs' writeBuf' _`, flushes `writeBuf'` and spills persistent registers via
   `commitHalted`.
4. On the `> K` tail (`.running`), reads the `S` untouched data cells of `m`, reconstructs
   `x₀ = L.unpack argRegs m` in pure Lean, selects `vy = fallbackOutcome w p x₀` (`∈ μ.support`!),
   and writes `L.pack vy.2` (`2 * S + regCells` probes on the tail), preserving **100% zero-error
   support correctness** at finite tree depth. -/
noncomputable def simProgRand (L : RegLayout r input base S w regCells wCell) (p : Program B r)
    (argRegs : Fin r → ℕ) (decode : ℕ → (Fin r → ℕ) → Option Out) (defaultAns : Out) (K : ℕ) :
    RandProbeTree (S + regCells) wCell Out := do
  let regs₀ ← RandProbeTree.ofProbeTree (L.reload argRegs)
  let out ← simLoopRand base p K (.running 0 regs₀ (fun _ => none) (fun _ => 0))
  finishSimProgRand (w := w) L p regs₀ decode defaultAns out

private theorem finishSimProgRand_fallback_run (L : RegLayout r input base S w regCells wCell)
    (p : Program B r) (argRegs : Fin r → ℕ) (decode : ℕ → (Fin r → ℕ) → Option Out)
    (defaultAns : Out) (m : Mem (S + regCells) wCell) (out : SimOutcome S w r)
    (hnot_halt : ∀ v regs' wb' ext', out ≠ .halted v regs' wb' ext') :
    (finishSimProgRand (w := w) L p (L.unpack argRegs m).regs decode defaultAns out).run m =
      PMF.pure
        (((decode (fallbackOutcome w p (L.unpack argRegs m)).1
            (fallbackOutcome w p (L.unpack argRegs m)).2.regs).getD defaultAns,
          L.pack (fallbackOutcome w p (L.unpack argRegs m)).2),
         2 * S + regCells) := by
  have hx₀_eq :
      ({ regs := (L.unpack argRegs m).regs
         mem := fun a =>
           if ha : base ≤ a ∧ a < base + S then
             (m (Fin.castAdd regCells ⟨a - base, by omega⟩)).toNat % 2 ^ w
           else 0 } : Data r) = L.unpack argRegs m :=
    Data.ext rfl (funext fun a => (L.unpack_mem argRegs m a).symm)
  cases out with
  | halted v regs' wb' ext' => exact absurd rfl (hnot_halt v regs' wb' ext')
  | running _ _ _ _ | faulted =>
    simp only [finishSimProgRand, RandProbeTree.run_bind, RandProbeTree.run_ofProbeTree,
      RandProbeTree.run_pure, pmf_norm, run_readFin, probes_readFin, add_zero, probes_writeFin,
      nextMem_writeFin_id, hx₀_eq]
    exact congrArg PMF.pure (Prod.ext rfl (by omega))

private theorem simLoopRand_init (L : RegLayout r input base S w regCells wCell) (p : Program B r)
    (argRegs : Fin r → ℕ) (K : ℕ) (m : Mem (S + regCells) wCell)
    (harg : ∀ i, input i = true → Fits w (argRegs i)) :
    let loop := simLoopRand (regCells := regCells) (w := w) (wCell := wCell) base p K
      (.running 0 (L.unpack argRegs m).regs (fun _ => none) (fun _ => 0))
    (loop.run m).map (fun z => z.1.1.toRandCfg base m) = evalRand w p K ⟨0, L.unpack argRegs m⟩ ∧
    (∑' z, (loop.run m) z * ((z.2 + z.1.1.dirty : ℕ) : ℝ≥0∞)) ≤
      ∑ t ∈ Finset.range K, (evalRand w p t ⟨0, L.unpack argRegs m⟩).toOuterMeasure
        {cfg | isContinuingCfg p cfg = true} := by
  have hst₀ : (SimOutcome.running 0 (L.unpack argRegs m).regs (fun _ => none)
      (fun _ => 0)).toRandCfg (w := w) base m = .running ⟨0, L.unpack argRegs m⟩ := by
    simp [SimOutcome.toRandCfg, reconstructData_init L argRegs m]
  have hbdd₀ : (SimOutcome.running 0 (L.unpack argRegs m).regs (fun _ => none)
      (fun _ => 0)).toRandCfg (w := w) base m |>.Bounded w := by
    rw [hst₀]
    exact L.unpack_bounded harg m
  obtain ⟨hmap, -, hexp⟩ :=
    simLoopRand_spec (regCells := regCells) (wCell := wCell) base p K _ m hbdd₀
  rw [hst₀] at hmap hexp
  simp only [SimOutcome.dirty, dirtyCount_empty, Nat.cast_zero, zero_add] at hexp
  exact ⟨hmap, hexp⟩

private theorem simProgRand_run (L : RegLayout r input base S w regCells wCell) (p : Program B r)
    (argRegs : Fin r → ℕ) (decode : ℕ → (Fin r → ℕ) → Option Out) (defaultAns : Out) (K : ℕ)
    {m : Mem (S + regCells) wCell} (hm : L.ValidMem m) :
    (simProgRand (w := w) L p argRegs decode defaultAns K).run m =
      ((simLoopRand (regCells := regCells) (w := w) (wCell := wCell) base p K
        (.running 0 (L.unpack argRegs m).regs (fun _ => none) (fun _ => 0))).run m).map fun z =>
        ((fun vy : ℕ × Data r => ((decode vy.1 vy.2.regs).getD defaultAns, L.pack vy.2))
            (match z.1.1.toRandCfg base m with
              | .halted v y => (v, y)
              | _ => fallbackOutcome w p (L.unpack argRegs m)),
          L.reloadProbes + z.2 +
            match z.1.1 with
            | .halted _ _ wb _ => dirtyCount wb + L.spillProbes
            | _ => 2 * S + regCells) := by
  rw [simProgRand, RandProbeTree.run_bind, RandProbeTree.run_ofProbeTree, L.run_reload,
    L.probes_reload, PMF.pure_bind]
  dsimp only
  rw [RandProbeTree.run_bind, PMF.map_bind, ← PMF.bind_pure_comp]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨st_l, m_l⟩, p_l⟩ hz_l => ?_
  obtain rfl : m = m_l := (simLoopRand_worstCase_probes base p K _ m _ hz_l).1.symm
  dsimp only [Function.comp_apply]
  cases st_l with
  | halted v regs' wb' ext' =>
    obtain ⟨hcm_mem, hcm_pr⟩ := commitHalted_spec L hm regs' wb' ext'
    simp only [finishSimProgRand, RandProbeTree.run_bind, RandProbeTree.run_ofProbeTree,
      RandProbeTree.run_pure, pmf_norm, add_zero, hcm_mem, hcm_pr]
    exact congrArg PMF.pure (Prod.ext rfl (Nat.add_assoc _ _ _).symm)
  | _ =>
    rw [finishSimProgRand_fallback_run L p argRegs decode defaultAns m _ (by simp)]
    simp only [pmf_norm]
    exact congrArg PMF.pure (Prod.ext rfl (Nat.add_assoc _ _ _).symm)

private theorem simProgRand_law (L : RegLayout r input base S w regCells wCell) (p : Program B r)
    (argRegs : Fin r → ℕ) (decode : ℕ → (Fin r → ℕ) → Option Out) (defaultAns : Out) (K : ℕ)
    {m : Mem (S + regCells) wCell} (hm : L.ValidMem m)
    (harg : ∀ i, input i = true → Fits w (argRegs i)) :
    ((simProgRand (w := w) L p argRegs decode defaultAns K).run m).map Prod.fst =
      ((evalRand w p K ⟨0, L.unpack argRegs m⟩).map fun cfg =>
        match cfg with
        | .halted v y => (v, y)
        | _ => fallbackOutcome w p (L.unpack argRegs m)).map fun vy =>
          ((decode vy.1 vy.2.regs).getD defaultAns, L.pack vy.2) := by
  rw [simProgRand_run L p argRegs decode defaultAns K hm,
    ← (simLoopRand_init L p argRegs K m harg).1, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  rfl

private theorem simProgRand_expectedProbes_bound (L : RegLayout r input base S w regCells wCell)
    (p : Program B r) (argRegs : Fin r → ℕ) (decode : ℕ → (Fin r → ℕ) → Option Out)
    (defaultAns : Out) (K : ℕ) {m : Mem (S + regCells) wCell} (hm : L.ValidMem m)
    (harg : ∀ i, input i = true → Fits w (argRegs i))
    (hff : RandFaultFree w p ⟨0, L.unpack argRegs m⟩) :
    (simProgRand (w := w) L p argRegs decode defaultAns K).expectedProbes m ≤
      (∑ t ∈ Finset.range K,
          (evalRand w p t ⟨0, L.unpack argRegs m⟩).toOuterMeasure
            {cfg | isContinuingCfg p cfg = true}) +
        (L.overhead : ℝ≥0∞) +
        (evalRand w p K ⟨0, L.unpack argRegs m⟩).toOuterMeasure (RandCfg.runningSet r) *
          ((2 * S + regCells : ℕ) : ℝ≥0∞) := by
  set x₀ := L.unpack argRegs m
  obtain ⟨hmap_loop, hexp_loop⟩ := simLoopRand_init L p argRegs K m harg
  set loop := simLoopRand (regCells := regCells) (w := w) (wCell := wCell) base p K
    (.running 0 x₀.regs (fun _ => none) (fun _ => 0))
  rw [RandProbeTree.expectedProbes, simProgRand_run L p argRegs decode defaultAns K hm,
    Probability.PMF.tsum_map_mul]
  have hov : L.overhead = L.reloadProbes + L.spillProbes := rfl
  calc _ ≤ ∑' z, (loop.run m) z * (((z.2 + z.1.1.dirty : ℕ) : ℝ≥0∞) + (L.overhead : ℝ≥0∞) +
          Set.indicator (RandCfg.runningSet r) 1 (z.1.1.toRandCfg base m) *
            ((2 * S + regCells : ℕ) : ℝ≥0∞)) :=
        Probability.PMF.tsum_mul_mono_support _ fun ⟨⟨st_l, m_l⟩, p_l⟩ hz_l => ?_
    _ ≤ _ := by
        simp only [mul_add, ← mul_assoc]
        rw [tsum_add, tsum_add, Probability.PMF.tsum_mul_const, ENNReal.tsum_mul_right,
          ← hmap_loop, Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
          Probability.PMF.tsum_map_mul]
        exact add_le_add (add_le_add hexp_loop le_rfl) le_rfl
  cases st_l with
  | faulted =>
    exact absurd (support_evalRand w p K _ ▸ hmap_loop ▸
      (PMF.mem_support_map_iff _ _ _).mpr ⟨_, hz_l, rfl⟩) (hff K)
  | halted v regs' wb' ext' =>
    rw [Set.indicator_of_notMem (by simp [SimOutcome.toRandCfg])]
    simp only [SimOutcome.dirty, Nat.cast_add]
    exact_mod_cast (by omega)
  | running pc regs' wb' ext' =>
    rw [Set.indicator_of_mem (by simp [SimOutcome.toRandCfg])]
    simp only [SimOutcome.dirty, Nat.cast_add, Pi.one_apply]
    exact_mod_cast (by omega)

/-- Unconditional worst-case probe bound for `simProgRand` on **any** memory `m`: every path issues
at most `K + 2 * S + regCells + L.overhead` cell probes. -/
theorem simProgRand_worstCase_probes (L : RegLayout r input base S w regCells wCell)
    (p : Program B r) (argRegs : Fin r → ℕ) (decode : ℕ → (Fin r → ℕ) → Option Out)
    (defaultAns : Out) (K : ℕ) (m : Mem (S + regCells) wCell) :
    ∀ z ∈ ((simProgRand (w := w) L p argRegs decode defaultAns K).run m).support,
      z.2 ≤ K + 2 * S + regCells + L.overhead := by
  intro z hz
  supp_cases hz [simProgRand, RandProbeTree.run_bind, RandProbeTree.run_ofProbeTree,
    L.run_reload, L.probes_reload, PMF.pure_bind] with
      ⟨z_mid, ⟨z_loop, hz_loop, z_fin, hz_fin, rfl⟩, rfl⟩
  obtain ⟨hm_loop, hpr_loop⟩ := simLoopRand_worstCase_probes base p K _ m z_loop hz_loop
  have hov : L.overhead = L.reloadProbes + L.spillProbes := rfl
  cases hout : z_loop.1.1 with
  | halted v regs' wb' ext' =>
    have hdirty_le := dirtyCount_le wb'
    supp_cases hz_fin [hout, finishSimProgRand, RandProbeTree.run_bind,
      RandProbeTree.run_ofProbeTree, RandProbeTree.run_pure, pmf_norm, add_zero,
      probes_commitHalted]
    omega
  | _ =>
    rw [hm_loop, hout, finishSimProgRand_fallback_run L p argRegs decode defaultAns m _ (by simp)]
      at hz_fin
    supp_cases hz_fin
    omega

theorem simProgRand_expectedProbes_le_worstCase (L : RegLayout r input base S w regCells wCell)
    (p : Program B r) (argRegs : Fin r → ℕ) (decode : ℕ → (Fin r → ℕ) → Option Out)
    (defaultAns : Out) (K : ℕ) (m : Mem (S + regCells) wCell) :
    (simProgRand (w := w) L p argRegs decode defaultAns K).expectedProbes m ≤
      ((K + 2 * S + regCells + L.overhead : ℕ) : ℝ≥0∞) :=
  Probability.PMF.tsum_mul_le_of_support _ fun z hz =>
    Nat.cast_le.mpr (simProgRand_worstCase_probes L p argRegs decode defaultAns K m z hz)

/-- **Main single-step Las Vegas simulation theorem (`simProgRand_lasVegas_spec`):**
Under `hm : L.ValidMem m`, `harg`, and `hdist : ExecProgramDist w p (L.unpack argRegs m) μ T`:
1. **100% zero-error support soundness (at any finite `K`):** every outcome `(ans, m')` in the
   support of `(simProgRand L p argRegs decode defaultAns K).run m` comes from some
   `vy ∈ μ.support` with `ans = (decode vy.1 vy.2.regs).getD defaultAns` and `m' = L.pack vy.2`!
2. **Expected probe bound:**
   `expectedProbes ≤ continuingSum K + L.overhead + p_run(K) * (2 * S + regCells)`.
3. **Continuation coupling inequality:** for any bounded continuation `g ≤ B_rem` on support,
   `E_{simProgRand}[g] ≤ E_{vy ~ μ}[g (decode vy, L.pack vy.2)] + p_run(K) * B_rem`! -/
theorem simProgRand_lasVegas_spec (L : RegLayout r input base S w regCells wCell) (p : Program B r)
    (argRegs : Fin r → ℕ) (decode : ℕ → (Fin r → ℕ) → Option Out) (defaultAns : Out) (K : ℕ)
    {m : Mem (S + regCells) wCell} (hm : L.ValidMem m)
    (harg : ∀ i, input i = true → Fits w (argRegs i)) {μ : PMF (ℕ × Data r)} {T : ℝ≥0∞}
    (hdist : ExecProgramDist w p (L.unpack argRegs m) μ T) :
    let x₀ := L.unpack argRegs m
    let tree := simProgRand (w := w) L p argRegs decode defaultAns K
    let p_run := (evalRand w p K ⟨0, x₀⟩).toOuterMeasure (RandCfg.runningSet r)
    (∀ z ∈ (tree.run m).support,
      ∃ vy ∈ μ.support, z.1 = ((decode vy.1 vy.2.regs).getD defaultAns, L.pack vy.2)) ∧
    tree.expectedProbes m ≤
      (∑ t ∈ Finset.range K,
          (evalRand w p t ⟨0, x₀⟩).toOuterMeasure {cfg | isContinuingCfg p cfg = true}) +
        (L.overhead : ℝ≥0∞) + p_run * ((2 * S + regCells : ℕ) : ℝ≥0∞) ∧
    ∀ (g : Out × Mem (S + regCells) wCell → ℝ≥0∞) (B_rem : ℝ≥0∞),
      (∀ om ∈ ((tree.run m).map Prod.fst).support, g om ≤ B_rem) →
      (∑' om, ((tree.run m).map Prod.fst) om * g om) ≤
        (∑' vy, μ vy * g ((decode vy.1 vy.2.regs).getD defaultAns, L.pack vy.2)) +
          p_run * B_rem := by
  dsimp only
  set x₀ := L.unpack argRegs m
  have hlaw := simProgRand_law L p argRegs decode defaultAns K hm harg
  refine ⟨fun z hz => ?_,
    simProgRand_expectedProbes_bound L p argRegs decode defaultAns K hm harg hdist.2.1,
    fun g B_rem hg_le => ?_⟩
  · have hz' := (PMF.mem_support_map_iff Prod.fst _ z.1).mpr ⟨z, hz, rfl⟩
    supp_cases hz' [hlaw] with ⟨vy, ⟨cfg, hcfg, rfl⟩, hvy_eq⟩
    refine ⟨_, ?_, hvy_eq.symm⟩
    cases cfg with
    | halted v y =>
      exact (PMF.mem_support_iff _ _).mpr fun h0 =>
        hcfg (nonpos_iff_eq_zero.mp ((hdist.evalRand_halted_le K (v, y)).trans_eq h0))
    | _ => exact fallbackOutcome_mem_support hdist
  · rw [hlaw] at hg_le ⊢
    rw [Probability.PMF.tsum_map_mul, Probability.PMF.tsum_map_mul]
    set f_om : ℕ × Data r → Out × Mem (S + regCells) wCell :=
      fun vy => ((decode vy.1 vy.2.regs).getD defaultAns, L.pack vy.2)
    calc _ ≤ ∑' cfg, (evalRand w p K ⟨0, x₀⟩) cfg *
            ((match cfg with | .halted v y => g (f_om (v, y)) | _ => 0) +
              Set.indicator (RandCfg.runningSet r) 1 cfg * B_rem) :=
          Probability.PMF.tsum_mul_mono_support _ fun cfg hcfg => ?_
      _ = (∑' vy : ℕ × Data r, evalRand w p K ⟨0, x₀⟩ (.halted vy.1 vy.2) * g (f_om vy)) +
            (evalRand w p K ⟨0, x₀⟩).toOuterMeasure (RandCfg.runningSet r) * B_rem := by
          simp only [mul_add, ← mul_assoc]
          rw [tsum_add, ENNReal.tsum_mul_right,
            ← Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
          refine congrArg (· + _) (halted_injective.tsum_eq fun cfg hcfg => ?_).symm
          cases cfg with
          | halted v y => exact ⟨(v, y), rfl⟩
          | _ => exact absurd (mul_zero _) hcfg
      _ ≤ _ := add_le_add
          (tsum_le_tsum fun vy => mul_le_mul' (hdist.evalRand_halted_le K vy) le_rfl) le_rfl
    cases cfg with
    | halted v y => exact le_self_add
    | running s =>
      simpa using hg_le _ ((PMF.mem_support_map_iff _ _ _).mpr
        ⟨_, (PMF.mem_support_map_iff _ _ _).mpr ⟨_, hcfg, rfl⟩, rfl⟩)
    | faulted => exact absurd (support_evalRand w p K _ ▸ hcfg) (hdist.2.1 K)

end SimProgRand

/-! ### 5. Exact finite-tree `ExecRand` simulation (`simExecRand`, `simExecRandWide`) -/

/-- Maximum step count across all leaves of a finite `ProbComp (α × ℕ)` computation tree. -/
noncomputable def probCompMaxSnd {α : Type} : ProbComp (α × ℕ) → ℕ
  | .pure z => z.2
  | .liftBind n cont => Finset.univ.sup fun c : Fin (n + 1) => probCompMaxSnd (cont c)

theorem snd_le_probCompMaxSnd {α : Type} :
    ∀ (m : ProbComp (α × ℕ)) {z : α × ℕ}, z ∈ m.support → z.2 ≤ probCompMaxSnd m
  | .pure w, z, hz => by
    cases OracleComp.eq_of_mem_supportWith_pure hz
    exact le_rfl
  | .liftBind n cont, z, hz => by
    obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff _ _ _).mp (ProbComp.support_eval _ ▸ hz)
    exact (snd_le_probCompMaxSnd (cont c) ((ProbComp.support_eval _).symm ▸ hc)).trans
      (Finset.le_sup (f := fun c' : Fin (n + 1) => probCompMaxSnd (cont c')) (Finset.mem_univ c))

section ExecRandSim
variable {B : Basis} {r S regCells w wCell : ℕ} {input : Fin r → Bool} {base : ℕ} {Out : Type}

/-- Uniform finite-tree fuel across all `m : Mem (S + regCells) wCell` on which `ExecRand` holds. -/
noncomputable def autoRandFuel (L : RegLayout r input base S w regCells wCell) (c : Code B r)
    (argRegs : Fin r → ℕ) : ℕ :=
  Finset.univ.sup fun m : Mem (S + regCells) wCell =>
    letI := Classical.propDecidable
    if h : ∃ mc : ProbComp (Data r × ℕ), ExecRand w c (L.unpack argRegs m) mc then
      probCompMaxSnd (Classical.choose h) + 1
    else 0

theorem le_autoRandFuel_of_execRand (L : RegLayout r input base S w regCells wCell)
    {c : Code B r} {argRegs : Fin r → ℕ} {m : Mem (S + regCells) wCell}
    {mc : ProbComp (Data r × ℕ)} (hexec : ExecRand w c (L.unpack argRegs m) mc)
    {z : Data r × ℕ} (hz : z ∈ mc.support) :
    z.2 + 1 ≤ autoRandFuel L c argRegs := by
  have hex : ∃ mc' : ProbComp (Data r × ℕ), ExecRand w c (L.unpack argRegs m) mc' := ⟨mc, hexec⟩
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ m))
  rw [dite_eq_left hex, (Classical.choose_spec hex).unique hexec]
  exact Nat.add_le_add_right (snd_le_probCompMaxSnd mc hz) 1

/-- Exact finite-tree `ExecRand` simulation over an arbitrary `RegLayout`: reproduces the **exact**
`(output, postMem)` distribution of `mc` with **zero** `η` slack and expected probes bounded by
`(ProbComp.expect mc fun z => (z.2 : ℝ≥0∞)) + L.overhead`. -/
theorem simExecRandLayout (L : RegLayout r input base S w regCells wCell) (c : Code B r)
    (retReg : Fin r) (argRegs : Fin r → ℕ) (decode : (Fin r → ℕ) → Option Out) (defaultAns : Out)
    {m : Mem (S + regCells) wCell} (hm : L.ValidMem m)
    (harg : ∀ i, input i = true → Fits w (argRegs i)) {mc : ProbComp (Data r × ℕ)}
    (hexec : ExecRand w c (L.unpack argRegs m) mc) :
    let tree := simProgRand (w := w) L (c.program retReg) argRegs
      (fun _ regs => decode regs) defaultAns (autoRandFuel L c argRegs)
    (tree.run m).map Prod.fst =
        mc.eval.map (fun z => ((decode z.1.regs).getD defaultAns, L.pack z.1)) ∧
      tree.expectedProbes m ≤
        ProbComp.expect mc (fun z => (z.2 : ℝ≥0∞)) + (L.overhead : ℝ≥0∞) := by
  intro tree
  set K := autoRandFuel L c argRegs
  set x₀ := L.unpack argRegs m
  have heval : evalRand w (c.program retReg) K ⟨0, x₀⟩ =
      mc.eval.map fun z => RandCfg.halted (z.1.regs retReg) z.1 := by
    rw [evalRand, hexec.runRand_program retReg fun z hz => le_autoRandFuel_of_execRand L hexec hz,
      ProbComp.eval_map]
  have hp_run_zero :
      (evalRand w (c.program retReg) K ⟨0, x₀⟩).toOuterMeasure (RandCfg.runningSet r) = 0 := by
    simp [heval, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  have hpdist := execProgramDist_of_execCodeDist
    (by simpa [ProbComp.eval_map] using ExecCodeDist.of_execRand hexec) retReg
  have hexp_sim := simProgRand_expectedProbes_bound L (c.program retReg) argRegs
    (fun _ regs => decode regs) defaultAns K hm harg hpdist.2.1
  rw [hp_run_zero, zero_mul, add_zero] at hexp_sim
  refine ⟨?_, hexp_sim.trans (add_le_add
    (continuing_sum_le_of_almostSurelyHalts hpdist.almostSurelyHalts hpdist.1 K) le_rfl)⟩
  rw [simProgRand_law L _ argRegs _ defaultAns K hm harg, heval, PMF.map_comp, PMF.map_comp]
  rfl

end ExecRandSim

/-- Exact finite-tree `ExecRand` simulation in standard `w`-bit layout (`S + persCount input` cells
of width `w`, additive overhead `2 * persCount input`). -/
theorem simExecRand {B : Basis} {r S w : ℕ} {input : Fin r → Bool} {base : ℕ} {Out : Type}
    (c : Code B r) (retReg : Fin r) (argRegs : Fin r → ℕ)
    (decode : (Fin r → ℕ) → Option Out) (defaultAns : Out)
    (harg : ∀ i, input i = true → Fits w (argRegs i))
    (m : Mem (S + persCount input) w)
    {mc : ProbComp (Data r × ℕ)}
    (hexec : ExecRand w c (unpackData input argRegs base S w m) mc) :
    let L := standardLayout input base S w
    let tree := simProgRand (w := w) L (c.program retReg) argRegs
      (fun _ regs => decode regs) defaultAns (autoRandFuel L c argRegs)
    (tree.run m).map Prod.fst =
        mc.eval.map (fun z => ((decode z.1.regs).getD defaultAns, packMem input base S w z.1)) ∧
      tree.expectedProbes m ≤
        ProbComp.expect mc (fun z => (z.2 : ℝ≥0∞)) + (2 * persCount input : ℕ) := by
  simpa only [standardLayout_pack, standardLayout_unpack, standardLayout_overhead] using
    simExecRandLayout (standardLayout input base S w) c retReg argRegs decode defaultAns
      (standardLayout_validMem input base S w m) harg
      (by simpa only [standardLayout_unpack] using hexec)

/-- Exact finite-tree `ExecRand` simulation in wide-cell single-spill layout (`S + 1` cells of width
`wideWidth input w`, additive overhead `if persCount input = 0 then 0 else 2 ≤ 2`). -/
theorem simExecRandWide {B : Basis} {r S w : ℕ} {input : Fin r → Bool} {base : ℕ} {Out : Type}
    (c : Code B r) (retReg : Fin r) (argRegs : Fin r → ℕ)
    (decode : (Fin r → ℕ) → Option Out) (defaultAns : Out)
    (harg : ∀ i, input i = true → Fits w (argRegs i))
    {m : Mem (S + 1) (wideWidth input w)}
    (hm : (wideLayout input base S w).ValidMem m)
    {mc : ProbComp (Data r × ℕ)}
    (hexec : ExecRand w c (unpackDataWide input argRegs base S w m) mc) :
    let L := wideLayout input base S w
    let tree := simProgRand (w := w) L (c.program retReg) argRegs
      (fun _ regs => decode regs) defaultAns (autoRandFuel L c argRegs)
    (tree.run m).map Prod.fst =
        mc.eval.map (fun z =>
          ((decode z.1.regs).getD defaultAns, packMemWide input base S w z.1)) ∧
      tree.expectedProbes m ≤
        ProbComp.expect mc (fun z => (z.2 : ℝ≥0∞)) +
          ((if persCount input = 0 then 0 else 2 : ℕ) : ℝ≥0∞) := by
  simpa only [wideLayout_pack, wideLayout_unpack, wideLayout_overhead] using
    simExecRandLayout (wideLayout input base S w) c retReg argRegs decode defaultAns hm harg
      (by simpa only [wideLayout_unpack] using hexec)

/-! ### 6. Antitone tail decay and uniform finite-horizon cutoff selection -/

/-- Active-configuration probability `(evalRand w p K s).toOuterMeasure (RandCfg.runningSet r)` is
antitone in `K` because `.halted` and `.faulted` are absorbing. -/
theorem evalRand_runningSet_antitone {B : Basis} {r : ℕ} (w : ℕ) (p : Program B r) (s : State r) :
    Antitone fun K => (evalRand w p K s).toOuterMeasure (RandCfg.runningSet r) := by
  refine antitone_nat_of_succ_le fun K => ?_
  rw [evalRand_succ_right, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun cfg => ?_
  cases cfg with
  | running u => simpa using mul_le_mul_right (Probability.PMF.toOuterMeasure_le_one _ _) _
  | halted _ _ => simp [stepRand_halted, PMF.toOuterMeasure_pure_apply]
  | faulted => simp [stepRand_faulted, PMF.toOuterMeasure_pure_apply]

/-- For any antitone sequence `a : ℕ → ℝ≥0∞` with `∑' t, a t ≠ ⊤`, `(A + B * K) * a K → 0` as
`K → ∞`. -/
theorem exists_cutoff_mul_le {a : ℕ → ℝ≥0∞} (ha : Antitone a) (hsum : (∑' t, a t) ≠ ⊤)
    (A B : ℕ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, a K * ((A : ℝ≥0∞) + (B : ℝ≥0∞) * (K : ℝ≥0∞)) ≤ η := by
  set C : ℕ := max B 1
  obtain ⟨N, hN⟩ := ((ENNReal.tendsto_sum_nat_add a hsum).eventually
    (gt_mem_nhds (ENNReal.div_pos hη.ne' (ENNReal.natCast_ne_top (3 * C))))).exists
  refine ⟨max 1 (2 * N + A + 2), le_max_left _ _, fun K hK => ?_⟩
  have hK_ge : 2 * N + A + 2 ≤ K := (le_max_right 1 _).trans hK
  set M : ℕ := K - N
  have hM_mul_le : (M : ℝ≥0∞) * a K ≤ η / ((3 * C : ℕ) : ℝ≥0∞) :=
    calc (M : ℝ≥0∞) * a K = ∑ _i ∈ Finset.range M, a K := by simp
      _ ≤ ∑ i ∈ Finset.range M, a (i + N) :=
          Finset.sum_le_sum fun i hi =>
            ha (Nat.le_of_lt (Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi)))
      _ ≤ ∑' k, a (k + N) := sum_le_tsum _
      _ ≤ _ := hN.le
  have hB : B ≤ C := le_max_left B 1
  have h1 : 1 ≤ C := le_max_right B 1
  have hnat : A + B * K ≤ 3 * C * M := by nlinarith [show A ≤ M by omega, show K ≤ 2 * M by omega]
  calc a K * ((A : ℝ≥0∞) + (B : ℝ≥0∞) * (K : ℝ≥0∞))
    _ ≤ a K * (((3 * C : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞)) := mul_le_mul' le_rfl (mod_cast hnat)
    _ = ((3 * C : ℕ) : ℝ≥0∞) * ((M : ℝ≥0∞) * a K) := by ac_rfl
    _ ≤ ((3 * C : ℕ) : ℝ≥0∞) * (η / ((3 * C : ℕ) : ℝ≥0∞)) := mul_le_mul' le_rfl hM_mul_le
    _ ≤ η := ENNReal.mul_div_le

/-- Uniform finite-horizon cutoff selection across a finite operation alphabet `opsAlphabet` and the
finite memory space `Mem (S + regCells) wCell`: produces a single `K ≥ 1` such that for every
`o ∈ opsAlphabet` and `m` satisfying `Good o m`, the active-tail product
`p_run(K, o, m) * (A + B * K)` is at most `η`. -/
theorem exists_uniform_cutoff {Op : Type*} {B : Basis} {r S regCells w wCell : ℕ}
    {input : Fin r → Bool} {base : ℕ}
    (L : RegLayout r input base S w regCells wCell)
    (opsAlphabet : Finset Op) (Good : Op → Mem (S + regCells) wCell → Prop)
    (prog : Op → Program B r) (argRegs : Op → Fin r → ℕ)
    (hfin : ∀ o ∈ opsAlphabet, ∀ m, Good o m →
      expectedTime w (prog o) ⟨0, L.unpack (argRegs o) m⟩ ≠ ⊤)
    (A B : ℕ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ o ∈ opsAlphabet, ∀ m, Good o m →
      (evalRand w (prog o) K ⟨0, L.unpack (argRegs o) m⟩).toOuterMeasure (RandCfg.runningSet r) *
        ((A : ℝ≥0∞) + (B : ℝ≥0∞) * (K : ℝ≥0∞)) ≤ η := by
  choose! kPair _ hk using fun (o : Op) (m : Mem (S + regCells) wCell) (ho : o ∈ opsAlphabet)
      (hg : Good o m) =>
    exists_cutoff_mul_le (evalRand_runningSet_antitone w (prog o) ⟨0, L.unpack (argRegs o) m⟩)
      (hfin o ho m hg) A B hη
  refine ⟨max 1 ((opsAlphabet ×ˢ Finset.univ).sup fun om => kPair om.1 om.2), le_max_left _ _,
    fun o ho m hgood => hk o m ho hgood _ ?_⟩
  exact (Finset.le_sup (f := fun om : Op × Mem (S + regCells) wCell => kPair om.1 om.2)
    (b := (o, m)) (Finset.mem_product.mpr ⟨ho, Finset.mem_univ m⟩)).trans (le_max_right 1 _)

end Cslib.CellProbe
