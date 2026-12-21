/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Randomized
public import CslibFrontier.Computability.WordRAM.AddressSpace.Structured
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.PMF.VisitSteps

/-!
# Flat distributional execution and subprogram assembly for address-space word RAMs

This module builds the flat peak-frontier and exact-PMF halting contract
`Cslib.WordRAM.AddressSpace.ExecProgramDist` on top of the clocked randomized semantics in
`CslibFrontier.Computability.WordRAM.AddressSpace.Randomized`. It is universe-polymorphic over the
address space index type `ι : Type*`, weights expected steps by `(Outcome.haltedSet ι r)ᶜ`, and
records only the `AddressSpaceStore` in halted outcomes.

Because `CodeExecPeak` has no `.rand` constructor, any assembled `CodeExecPeak` execution collapses
to a single deterministic `pure` trace (`CodeExecPeak.runRand_pure`). All three subprogram assembly
transfer lemmas (`expectedStepsWithin_assemble`, `safeWithin_assemble`, and
`le_haltedReach_assemble`) follow directly as short corollaries while preserving the full `Data ι r`
state across `pc + c.size`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.Outcome.FrontierLe`: pointwise per-address-space frontier bound on
  non-faulting execution outcomes (`False` on `.fault`).
* `Cslib.WordRAM.AddressSpace.PeakFrontierLe`: every-step non-faulting and per-address-space
  frontier bound on `evalRand`.
* `Cslib.WordRAM.AddressSpace.ExecProgramDist`: flat randomized execution contract bundling
  `PeakFrontierLe`, `expectedTime ≤ T`, and a lower bound by `μ` on limiting halting masses (with
  fault freedom derived via `ExecProgramDist.faultFree`).
* `Cslib.WordRAM.AddressSpace.SafeWithin`: horizon-bounded version of `PeakFrontierLe`.
* `Cslib.WordRAM.AddressSpace.expectedStepsWithin`: finite-horizon truncation of `expectedTime`.
* `Cslib.WordRAM.AddressSpace.expectedRandsWithin`: expected number of `Instr.rand` instructions
  fetched during the first `T` steps.
* `Cslib.WordRAM.AddressSpace.haltedReach`: limiting probability of halting with a fixed
  `AddressSpaceStore`.

## Main results

* `Cslib.WordRAM.AddressSpace.PeakFrontierLe.faultFree`,
  `Cslib.WordRAM.AddressSpace.PeakFrontierLe.mono`,
  `Cslib.WordRAM.AddressSpace.RandFaultFree.peakFrontierLe`,
  `Cslib.WordRAM.AddressSpace.HaltsPeak.peakFrontierLe`: fault freedom, pointwise bound
  weakening, width-bounded peak frontier for fault-free runs (preserving the initial frontier on
  non-growable address spaces), and peak-frontier soundness for deterministic `HaltsPeak` runs.
* `Cslib.WordRAM.AddressSpace.ExecProgramDist.faultFree`,
  `Cslib.WordRAM.AddressSpace.ExecProgramDist.mono`,
  `Cslib.WordRAM.AddressSpace.ExecProgramDist.mono_peak`,
  `Cslib.WordRAM.AddressSpace.ExecProgramDist.iSup_evalRand_halted_eq`,
  `Cslib.WordRAM.AddressSpace.ExecProgramDist.almostSurelyHalts`,
  `Cslib.WordRAM.AddressSpace.ExecProgramDist.mem_support_of_halted`,
  `Cslib.WordRAM.AddressSpace.ExecProgramDist.toSolvesRandAt`: fault freedom, monotonicity, exact
  limiting halting distribution, almost-sure halting, support soundness, and bridge into
  `Program.SolvesRandAt`.
* `Cslib.WordRAM.AddressSpace.not_execProgramDist_halt`: a single `[.halt]` program cannot realize
  a distribution assigning positive mass away from the initial address space store.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.runRand_pure`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.expectedStepsWithin_assemble`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.safeWithin_assemble`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.le_haltedReach_assemble`: pure-trace collapse and
  subprogram assembly transfer for `CodeExecPeak`.
* `Cslib.WordRAM.AddressSpace.expectedRandsWithin_le`,
  `Cslib.WordRAM.AddressSpace.expectedRandsWithin_succ_of_next`,
  `Cslib.WordRAM.AddressSpace.expectedRandsWithin_succ_of_rand`: horizon bound and one-step
  recurrences for `expectedRandsWithin`.
* `Cslib.WordRAM.AddressSpace.stepRand_jump`, `Cslib.WordRAM.AddressSpace.stepRand_branch_pos`,
  `Cslib.WordRAM.AddressSpace.stepRand_branch_neg`,
  `Cslib.WordRAM.AddressSpace.eval_stepRand_rand`,
  `Cslib.WordRAM.AddressSpace.toOuterMeasure_evalRand_succ_rand`: single-step transition lemmas
  (reused by `CslibFrontier.Computability.WordRAM.AddressSpace.CodeDist`) and `Instr.rand`
  event-measure expansion.
-/

public section

open scoped ENNReal
open Cslib (ProbComp)

namespace Cslib.WordRAM.AddressSpace

variable {ι : Type*} {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}

/-! ## Frontier bounds and `ExecProgramDist` -/

/-- Pointwise per-address-space frontier upper bound on non-faulting execution outcomes.
Assigning `False` to `.fault` lets a single predicate carry both safety and frontier bounds. -/
@[expose] def Outcome.FrontierLe (peakBound : ι → ℕ) : Outcome ι r → Prop
  | .next s => ∀ t, (s.data.addressSpaces t).frontier ≤ peakBound t
  | .halt stores => ∀ t, (stores t).frontier ≤ peakBound t
  | .fault => False

/-- Enlarge the per-address-space frontier bound pointwise. -/
theorem Outcome.FrontierLe.mono {p₁ p₂ : ι → ℕ} {cfg : Outcome ι r}
    (h : cfg.FrontierLe p₁) (hp : ∀ t, p₁ t ≤ p₂ t) : cfg.FrontierLe p₂ := by
  cases cfg with
  | next _ | halt _ => exact fun t => (h t).trans (hp t)
  | fault => exact h

/-- Every reachable outcome at any step horizon is non-faulting and keeps each address space's
frontier pointwise at most `peakBound`. -/
@[expose] def PeakFrontierLe [DecidableEq ι] (w : ℕ) (p : Program σ B r) (s : State ι r)
    (peakBound : ι → ℕ) : Prop :=
  ∀ (t : ℕ) (cfg : Outcome ι r),
    cfg ∈ (evalRand w p t s).support → cfg.FrontierLe peakBound

/-- `PeakFrontierLe` directly rules out reaching `.fault`. -/
theorem PeakFrontierLe.faultFree [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {peakBound : ι → ℕ} (h : PeakFrontierLe w p s peakBound) : RandFaultFree w p s :=
  fun t hf => h t .fault hf

/-- Enlarge the pointwise peak-frontier bound in `PeakFrontierLe`. -/
theorem PeakFrontierLe.mono [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {p₁ p₂ : ι → ℕ} (h : PeakFrontierLe w p s p₁) (hp : ∀ t, p₁ t ≤ p₂ t) :
    PeakFrontierLe w p s p₂ :=
  fun t cfg hcfg => (h t cfg hcfg).mono hp

/-- Flat distributional execution contract for `p` starting at state `s` at CPU register width `w`,
bounding per-address-space peak frontiers by `peakBound`, expected steps by `T`, and matching the
exact limiting halting distribution `μ`. -/
structure ExecProgramDist [DecidableEq ι] (w : ℕ) (p : Program σ B r) (s : State ι r)
    (peakBound : ι → ℕ) (T : ℝ≥0∞) (μ : PMF (AddressSpaceStore ι)) : Prop where
  /-- Every reachable outcome is non-faulting with frontiers pointwise at most `peakBound`. -/
  peakLe : PeakFrontierLe w p s peakBound
  /-- Expected running time is at most `T`. -/
  expectedTime_le : expectedTime w p s ≤ T
  /-- Each address space store is halted on with limiting probability at least `μ store`. Because
  `μ` sums to `1`, equality holds everywhere (`ExecProgramDist.iSup_evalRand_halted_eq`). -/
  halted_le : ∀ store : AddressSpaceStore ι,
    μ store ≤ ⨆ t : ℕ, evalRand w p t s (.halt store)

namespace ExecProgramDist

variable [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
  {peakBound peak₁ peak₂ : ι → ℕ} {T T₁ T₂ : ℝ≥0∞} {μ : PMF (AddressSpaceStore ι)}

private theorem halted_fiber_eq (h : ExecProgramDist w p s peakBound T μ) :
    (⨆ t : ℕ, (evalRand w p t s).toOuterMeasure (Outcome.haltedSet ι r)) = 1 ∧
      ∀ store, (⨆ t : ℕ, evalRand w p t s (.halt store)) = μ store := by
  simpa only [PMF.toOuterMeasure_apply_singleton] using
    Cslib.Probability.PMF.iSup_disjoint_fiber_eq μ (fun t => evalRand w p t s)
      (fun store => {Outcome.halt store}) (Outcome.haltedSet ι r)
      (fun store _ _ ht => by
        simpa only [PMF.toOuterMeasure_apply_singleton] using
          absorbing_mass_mono (fun k => runRand_halted w p k store) ht)
      (fun store => Set.singleton_subset_iff.mpr ⟨store, rfl⟩)
      (fun _ _ hne => Set.disjoint_singleton.mpr fun heq => hne (by injection heq))
      (fun store => by simpa only [PMF.toOuterMeasure_apply_singleton] using h.halted_le store)

/-- Randomized execution never reaches `.fault` at any step horizon. -/
theorem faultFree (h : ExecProgramDist w p s peakBound T μ) : RandFaultFree w p s :=
  h.peakLe.faultFree

/-- Relax the expected running-time upper bound. -/
theorem mono (h : ExecProgramDist w p s peakBound T₁ μ) (hT : T₁ ≤ T₂) :
    ExecProgramDist w p s peakBound T₂ μ :=
  ⟨h.peakLe, h.expectedTime_le.trans hT, h.halted_le⟩

/-- Relax the pointwise per-address-space peak-frontier upper bound. -/
theorem mono_peak (h : ExecProgramDist w p s peak₁ T μ) (hp : ∀ t, peak₁ t ≤ peak₂ t) :
    ExecProgramDist w p s peak₂ T μ :=
  ⟨h.peakLe.mono hp, h.expectedTime_le, h.halted_le⟩

/-- `ExecProgramDist` pins the exact limiting halting probability of every store to `μ store`. -/
theorem iSup_evalRand_halted_eq (h : ExecProgramDist w p s peakBound T μ)
    (store₀ : AddressSpaceStore ι) :
    (⨆ t : ℕ, evalRand w p t s (.halt store₀)) = μ store₀ :=
  h.halted_fiber_eq.2 store₀

/-- Every `ExecProgramDist` witness halts almost surely, even when `T = ⊤`. -/
theorem almostSurelyHalts (h : ExecProgramDist w p s peakBound T μ) :
    (⨆ t : ℕ, (evalRand w p t s).toOuterMeasure (Outcome.haltedSet ι r)) = 1 :=
  h.halted_fiber_eq.1

/-- Every halting store reachable at any horizon lies in `μ.support`. -/
theorem mem_support_of_halted (h : ExecProgramDist w p s peakBound T μ) {t : ℕ}
    {store : AddressSpaceStore ι} (hmem : .halt store ∈ (evalRand w p t s).support) :
    store ∈ μ.support := by
  rw [PMF.mem_support_iff] at hmem ⊢
  intro hzero
  have hle : evalRand w p t s (.halt store) ≤ μ store :=
    h.iSup_evalRand_halted_eq store ▸
      le_iSup (fun k => evalRand w p k s (.halt store)) t
  exact hmem (nonpos_iff_eq_zero.mp (hzero ▸ hle))

/-- Lift `ExecProgramDist` witnesses on bounded admissible initial stores whose target distributions
are supported on `spec.post` directly into `Program.SolvesRandAt`. -/
theorem toSolvesRandAt {spec : ProblemSpec σ} {time : AddressSpaceStore ι → ℝ≥0∞}
    (h : ∀ initStores, initStores.Bounded → spec.pre initStores →
      ∃ peakBound μ, ExecProgramDist w p (.init initStores) peakBound (time initStores) μ ∧
        ∀ store ∈ μ.support, spec.post initStores store) :
    p.SolvesRandAt w spec time := by
  intro initStores hb hpre
  obtain ⟨_, _, hexec, hpost⟩ := h initStores hb hpre
  exact ⟨hexec.expectedTime_le, hexec.almostSurelyHalts,
    fun _ fin hfin => hpost fin (hexec.mem_support_of_halted hfin)⟩

end ExecProgramDist

/-- A single `[.halt]` program cannot satisfy `ExecProgramDist` for any distribution assigning
positive mass to an address space store different from `s.data.addressSpaces`. -/
theorem not_execProgramDist_halt [DecidableEq ι] {w : ℕ} {s : State ι r} {peakBound : ι → ℕ}
    {T : ℝ≥0∞} {μ : PMF (AddressSpaceStore ι)} {store : AddressSpaceStore ι}
    (hs : store ∈ μ.support) (hne : store ≠ s.data.addressSpaces) :
    ¬ExecProgramDist (σ := σ) (B := B) w [.halt] s peakBound T μ := by
  intro h
  cases hpc : s.pc with
  | succ k =>
    exact h.faultFree 1 (by simp [evalRand, runRand, stepRand, step, hpc])
  | zero =>
    have hzero : (⨆ t : ℕ, evalRand (σ := σ) (B := B) w [.halt] t s
        (.halt store)) ≤ 0 := iSup_le fun t => le_of_eq <| by
      cases t with
      | zero => simp [evalRand, runRand, PMF.pure_apply]
      | succ t =>
        simp only [evalRand, runRand, stepRand, step, hpc, List.getElem?_cons_zero, pure_bind,
          runRand_halted, ProbComp.eval_pure]
        exact PMF.pure_apply_of_ne _ _ fun heq => hne (by injection heq)
    exact (PMF.mem_support_iff _ _).mp hs
      (nonpos_iff_eq_zero.mp ((h.halted_le store).trans hzero))

/-! ## Finite-horizon Bellman, safety, and reachability primitives -/

/-- Horizon-bounded non-faulting and pointwise peak-frontier invariant on `evalRand`. -/
@[expose] def SafeWithin [DecidableEq ι] (w : ℕ) (p : Program σ B r) (s : State ι r)
    (peakBound : ι → ℕ) (horizon : ℕ) : Prop :=
  ∀ t ≤ horizon, ∀ cfg ∈ (evalRand w p t s).support, cfg.FrontierLe peakBound

/-- Shrink the safety horizon of `SafeWithin`. -/
theorem SafeWithin.anti [DecidableEq ι] {w h₁ h₂ : ℕ} {p : Program σ B r} {s : State ι r}
    {peakBound : ι → ℕ} (h : SafeWithin w p s peakBound h₂) (hle : h₁ ≤ h₂) :
    SafeWithin w p s peakBound h₁ :=
  fun t ht => h t (ht.trans hle)

/-- The initial state of a `SafeWithin` judgment respects `peakBound`. -/
theorem SafeWithin.frontier_le [DecidableEq ι] {w horizon : ℕ} {p : Program σ B r}
    {s : State ι r} {peakBound : ι → ℕ} (h : SafeWithin w p s peakBound horizon) :
    ∀ t, (s.data.addressSpaces t).frontier ≤ peakBound t :=
  h 0 (Nat.zero_le _) (.next s) (by simp [evalRand, runRand])

/-- Finite-horizon expected non-halted steps from `cfg`. -/
@[expose] noncomputable def expectedStepsWithin [DecidableEq ι] (w : ℕ) (p : Program σ B r)
    (N : ℕ) (cfg : Outcome ι r) : ℝ≥0∞ :=
  ∑ t ∈ Finset.range N, (runRand w p t cfg).eval.toOuterMeasure (Outcome.haltedSet ι r)ᶜ

/-- Expected number of `Instr.rand` instructions fetched during the first `T` steps of `p` from `s`
at CPU width `w`. -/
@[expose] noncomputable def expectedRandsWithin [DecidableEq ι] (w : ℕ) (p : Program σ B r)
    (T : ℕ) (s : State ι r) : ℝ≥0∞ :=
  ∑ t ∈ Finset.range T, (evalRand w p t s).toOuterMeasure
    {cfg | ∃ s' dst src, cfg = .next s' ∧ p[s'.pc]? = some (.rand dst src)}

/-- Limiting probability of halting at `store` from `⟨pc, x⟩`. -/
@[expose] noncomputable def haltedReach [DecidableEq ι] (w : ℕ) (p : Program σ B r)
    (store : AddressSpaceStore ι) (pc : ℕ) (x : Data ι r) : ℝ≥0∞ :=
  ⨆ t : ℕ, evalRand w p t ⟨pc, x⟩ (.halt store)

/-- Zero-horizon expected steps vanish. -/
@[simp] theorem expectedStepsWithin_zero [DecidableEq ι] (w : ℕ) (p : Program σ B r)
    (cfg : Outcome ι r) : expectedStepsWithin w p 0 cfg = 0 := by
  simp [expectedStepsWithin]

/-- Halted outcomes accumulate zero non-halted steps. -/
@[simp] theorem expectedStepsWithin_halt [DecidableEq ι] (w : ℕ) (p : Program σ B r) (N : ℕ)
    (store : AddressSpaceStore ι) : expectedStepsWithin w p N (.halt store) = 0 := by
  simp [expectedStepsWithin, Outcome.haltedSet, PMF.toOuterMeasure_pure_apply]

/-- `expectedStepsWithin` is monotone in the truncation horizon `N`. -/
theorem expectedStepsWithin_mono [DecidableEq ι] (w : ℕ) (p : Program σ B r)
    (cfg : Outcome ι r) : Monotone fun N => expectedStepsWithin w p N cfg :=
  fun _ _ hN => Finset.sum_le_sum_of_subset (Finset.range_mono hN)

/-- The supremum of `expectedStepsWithin` over all finite horizons recovers `expectedTime`. -/
theorem iSup_expectedStepsWithin [DecidableEq ι] (w : ℕ) (p : Program σ B r) (s : State ι r) :
    (⨆ N : ℕ, expectedStepsWithin w p N (.next s)) = expectedTime w p s :=
  ENNReal.tsum_eq_iSup_nat.symm

/-- Every finite truncation `expectedStepsWithin` is bounded above by `expectedTime`. -/
theorem expectedStepsWithin_le_expectedTime [DecidableEq ι] (w : ℕ) (p : Program σ B r) (N : ℕ)
    (s : State ι r) : expectedStepsWithin w p N (.next s) ≤ expectedTime w p s :=
  iSup_expectedStepsWithin w p s ▸ le_iSup (fun K => expectedStepsWithin w p K (.next s)) N

private theorem sum_toOuterMeasure_runRand_succ [DecidableEq ι] (w : ℕ) (p : Program σ B r)
    (E : Set (Outcome ι r)) (N : ℕ) (cfg : Outcome ι r) :
    (∑ t ∈ Finset.range (N + 1), (runRand w p t cfg).eval.toOuterMeasure E) =
      E.indicator 1 cfg +
        ∑' cfg', (stepRand w p cfg).eval cfg' *
          ∑ t ∈ Finset.range N, (runRand w p t cfg').eval.toOuterMeasure E :=
  Cslib.Probability.PMF.sum_toOuterMeasure_range_succ
    (step := fun c => (stepRand w p c).eval) (run := fun t c => (runRand w p t c).eval)
    (by simp only [runRand, ProbComp.eval_pure])
    (fun _ => by simp only [runRand, ProbComp.eval_bind]) N

/-- One-step Bellman equation for `expectedStepsWithin` decrementing the horizon `N`. -/
theorem expectedStepsWithin_next_succ [DecidableEq ι] (w : ℕ) (p : Program σ B r) (N : ℕ)
    (s : State ι r) :
    expectedStepsWithin w p (N + 1) (.next s) =
      1 + ∑' cfg', (stepRand w p (.next s)).eval cfg' * expectedStepsWithin w p N cfg' := by
  have hmem : (Outcome.next s : Outcome ι r) ∈ (Outcome.haltedSet ι r)ᶜ := fun ⟨_, h⟩ => by cases h
  simpa only [expectedStepsWithin, Set.indicator_of_mem hmem, Pi.one_apply] using
    sum_toOuterMeasure_runRand_succ w p (Outcome.haltedSet ι r)ᶜ N (.next s)

/-- At most `T` `Instr.rand` instructions are fetched in expectation within `T` steps. -/
theorem expectedRandsWithin_le [DecidableEq ι] (w : ℕ) (p : Program σ B r) (T : ℕ)
    (s : State ι r) : expectedRandsWithin w p T s ≤ T :=
  Cslib.Probability.PMF.sum_toOuterMeasure_range_le _ _ T

/-! ## Single-step helpers -/

/-- Single-step pure transition of `stepRand` on `Instr.jump`. -/
theorem stepRand_jump [DecidableEq ι] {w pc target : ℕ}
    {p : Program σ B r} {x : Data ι r} (hp : p[pc]? = some (.jump target)) :
    stepRand w p (.next ⟨pc, x⟩) = pure (.next ⟨target, x⟩) := by
  simp [stepRand, step, hp]

/-- Single-step pure transition of `stepRand` on a taken `Instr.branch`. -/
theorem stepRand_branch_pos [DecidableEq ι] {w pc target : ℕ}
    {p : Program σ B r} {cond : Cond r} {x : Data ι r}
    (hp : p[pc]? = some (.branch cond target)) (hc : cond.Holds ⟨x.regs, fun _ => 0⟩) :
    stepRand w p (.next ⟨pc, x⟩) = pure (.next ⟨target, x⟩) := by
  simp [stepRand, step, hp, hc]

/-- Single-step pure transition of `stepRand` on a fall-through `Instr.branch`. -/
theorem stepRand_branch_neg [DecidableEq ι] {w pc target : ℕ}
    {p : Program σ B r} {cond : Cond r} {x : Data ι r}
    (hp : p[pc]? = some (.branch cond target)) (hc : ¬cond.Holds ⟨x.regs, fun _ => 0⟩) :
    stepRand w p (.next ⟨pc, x⟩) = pure (.next ⟨pc + 1, x⟩) := by
  simp [stepRand, step, hp, hc]

/-- Universe-polymorphic law of a non-faulting `Instr.rand` step. -/
theorem eval_stepRand_rand [DecidableEq ι] {w pc : ℕ} {p : Program σ B r}
    {x : Data ι r} {dst src : Fin r}
    (hp : p[pc]? = some (.rand dst src)) (hfit : Fits w (x.regs src)) :
    (stepRand w p (.next ⟨pc, x⟩)).eval =
      (ProbComp.unifFin (x.regs src)).eval.map fun k => .next ⟨pc + 1, x.set dst k.val⟩ := by
  simp only [stepRand, hp, hfit, ↓reduceIte, ProbComp.eval_freeMBind, ProbComp.eval_pure]
  rfl

/-- Expand the outer measure of an event after one non-faulting `Instr.rand` step. -/
theorem toOuterMeasure_evalRand_succ_rand [DecidableEq ι] {w t : ℕ} {p : Program σ B r}
    {s : State ι r} {dst src : Fin r}
    (hpc : p[s.pc]? = some (.rand dst src)) (hfit : Fits w (s.data.regs src))
    (E : Set (Outcome ι r)) :
    (evalRand w p (t + 1) s).toOuterMeasure E =
      ∑' j : Fin (s.data.regs src + 1), (ProbComp.unifFin (s.data.regs src)).eval j *
        (evalRand w p t ⟨s.pc + 1, s.data.set dst j.val⟩).toOuterMeasure E := by
  have hsr : (stepRand w p (.next s)).eval = _ := eval_stepRand_rand hpc hfit
  rw [evalRand, runRand, ProbComp.eval_bind, hsr, PMF.toOuterMeasure_bind_apply,
    Cslib.Probability.PMF.tsum_map_mul]
  rfl

private theorem op_eval_frontier_le [DecidableEq ι] {w : ℕ} {o : Op σ B r} {x y : Data ι r}
    {pk : ι → ℕ} (hw : ∀ t, (σ t).canGrow = true → 2 ^ w - 1 ≤ pk t)
    (h : o.eval w x = some y) (hfr : ∀ t, (x.addressSpaces t).frontier ≤ pk t) (t : ι) :
    (y.addressSpaces t).frontier ≤ pk t := by
  cases hcg : (σ t).canGrow with
  | false => exact (Op.eval_frontier_le_of_not_canGrow h hcg).trans (hfr t)
  | true =>
    by_cases hg : ∃ d ht, o = .grow d t ht
    · obtain ⟨d, ht, rfl⟩ := hg
      obtain ⟨hfit, _, hp, rfl⟩ := Op.eval_grow_eq_some.mp h
      obtain ⟨_, rfl⟩ := AddressSpace.push?_eq_some.mp hp
      have hlt : (x.addressSpaces t).frontier + 1 < 2 ^ w := hfit
      have hpk := hw t hcg
      simp only [Data.set, Data.setAddressSpace, Function.update_self]
      omega
    · exact (Op.eval_frontier_le_of_ne_grow h fun d ht ho => hg ⟨d, ht, ho⟩).trans (hfr t)

private theorem evalRand_frontier_le_max [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {pk : ι → ℕ} (hw : ∀ t, (σ t).canGrow = true → 2 ^ w - 1 ≤ pk t) :
    ∀ (n : ℕ) (s : State ι r), frontierOf s ≤ pk →
      ∀ cfg ∈ (evalRand w p n s).support, cfg ≠ .fault → cfg.FrontierLe pk
  | 0, s, hfr, cfg, hcfg, _ => by
    rw [evalRand, runRand, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hcfg
    exact hcfg ▸ hfr
  | n + 1, s, hfr, cfg, hcfg, hnf => by
    rw [evalRand, runRand, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hcfg
    obtain ⟨mid, hmid, hrest⟩ := hcfg
    rcases stepRand_next_cases w p s with hf | ⟨fin, hs, hsr⟩ | ⟨s', hs, hsr⟩ |
        ⟨dst, src, hpc, hfit⟩
    · rw [hf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmid
      exact (hnf (by simpa [hmid, runRand_faulted] using hrest)).elim
    · rw [hsr, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmid
      obtain ⟨_, rfl⟩ := step_eq_halt_iff.mp hs
      exact (by simpa [hmid, runRand_halted] using hrest : cfg = .halt s.data.addressSpaces) ▸ hfr
    · rw [hsr, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmid
      refine evalRand_frontier_le_max hw n s' (fun t => ?_) cfg (hmid ▸ hrest) hnf
      rcases hpc : p[s.pc]? with _ | (o | _ | _ | _ | _) <;> simp only [step, hpc] at hs
      all_goals try contradiction
      · cases hev : o.eval w s.data <;> simp only [hev] at hs
        · cases hs
        · exact Outcome.next.inj hs ▸ op_eval_frontier_le hw hev hfr t
      · exact Outcome.next.inj hs ▸ hfr t
      · exact Outcome.next.inj hs ▸ hfr t
    · rw [show s = ⟨s.pc, s.data⟩ from rfl, eval_stepRand_rand hpc hfit,
        PMF.mem_support_map_iff] at hmid
      obtain ⟨j, _, rfl⟩ := hmid
      exact evalRand_frontier_le_max hw n ⟨s.pc + 1, s.data.set dst j.val⟩ hfr cfg hrest hnf

/-- Every fault-free randomized execution at CPU width `w` keeps each growable address space's
frontier at most `max (frontierOf s t) (2 ^ w - 1)` (because `Op.grow` checks
`Fits w (frontier + 1)`), and each non-growable address space's frontier at most `frontierOf s t`.
-/
theorem RandFaultFree.peakFrontierLe [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    (hff : RandFaultFree w p s) :
    PeakFrontierLe w p s (fun t =>
      if (σ t).canGrow then max (frontierOf s t) (2 ^ w - 1) else frontierOf s t) :=
  fun n cfg hcfg => evalRand_frontier_le_max
    (fun t hcg => by simp only [hcg, ↓reduceIte, le_max_right]) n s
    (fun t => by split_ifs <;> simp) cfg hcfg fun hf => hff n (hf ▸ hcfg)

private example :
    let σ : AddressSpaceSig Bool := fun b => if b then .readWrite .fixed else .readWrite .full
    let st : AddressSpaceStore Bool := fun _ => AddressSpace.ofList 4 [1, 2]
    PeakFrontierLe (σ := σ) (B := Basis.standard) (r := 1) 4 [.halt] (.init st)
      (fun b => if b then 2 else 15) := by
  intro σ st
  have hff : RandFaultFree (σ := σ) (B := Basis.standard) (r := 1) 4 [.halt] (.init st) :=
    fun t hf => by cases t <;> simp [evalRand, runRand, stepRand, step, State.init] at hf
  exact hff.peakFrontierLe.mono fun b => by
    cases b <;> simp [σ, AddressSpaceMode.canGrow, frontierOf, State.init, Data.init, st,
      AddressSpace.ofList]

/-- Propagate `SafeWithin` backward across any pure step to `.next`. -/
theorem safeWithin_of_pure [DecidableEq ι] {w horizon : ℕ} {p : Program σ B r}
    {s s₁ : State ι r} {peakBound : ι → ℕ}
    (hfr : ∀ t, (s.data.addressSpaces t).frontier ≤ peakBound t)
    (hstep : stepRand w p (.next s) = pure (.next s₁))
    (hnext : ∀ k, k + 1 ≤ horizon → SafeWithin w p s₁ peakBound k) :
    SafeWithin w p s peakBound horizon := by
  rintro (_ | k) ht cfg hcfg
  · exact (by simpa [evalRand, runRand] using hcfg : cfg = .next s) ▸ hfr
  · rw [evalRand, runRand, hstep, pure_bind] at hcfg
    exact hnext k ht k le_rfl cfg hcfg

/-- Every deterministic `HaltsPeak` derivation whose postcondition bounds every achieved peak by
`pk` satisfies `PeakFrontierLe` at bound `pk`. -/
theorem HaltsPeak.peakFrontierLe [DecidableEq ι] {w bound : ℕ} {p : Program σ B r} {pk : ι → ℕ}
    {s : State ι r} {post : AddressSpaceStore ι → (ι → ℕ) → Prop}
    (h : HaltsPeak w p s post bound) (hpk : ∀ fin q, post fin q → q ≤ pk) :
    PeakFrontierLe w p s pk := by
  induction bound generalizing s post with
  | zero => cases h
  | succ k ih =>
    rcases h.step_cases with ⟨hh, hp⟩ | ⟨s', hs, hrest⟩
    · have hfr : frontierOf s ≤ pk := hpk _ _ hp
      rintro (_ | t) cfg hcfg
      · exact (by simpa [evalRand, runRand] using hcfg : cfg = .next s) ▸ hfr
      · rw [evalRand, runRand, stepRand_of_step_ne_fault hh (by simp), pure_bind, runRand_halted,
          ProbComp.eval_pure, PMF.mem_support_pure_iff] at hcfg
        exact hcfg ▸ hfr
    · obtain ⟨_, _, hq⟩ := hrest.exists_post
      have hfr : frontierOf s ≤ pk := fun t => (Nat.le_max_left _ _).trans (hpk _ _ hq t)
      intro t
      exact safeWithin_of_pure hfr (stepRand_of_step_ne_fault hs (by simp)) (fun _ _ j _ =>
        ih hrest (fun _ _ hq' i => (Nat.le_max_right _ _).trans (hpk _ _ hq' i)) j) t le_rfl

/-- Propagate `SafeWithin` backward across a non-faulting `Instr.rand` instruction. -/
theorem safeWithin_of_rand [DecidableEq ι] {w pc horizon : ℕ} {p : Program σ B r}
    {x : Data ι r} {peakBound : ι → ℕ} {dst src : Fin r}
    (hfr : ∀ t, (x.addressSpaces t).frontier ≤ peakBound t)
    (hp : p[pc]? = some (.rand dst src)) (hfit : Fits w (x.regs src))
    (hnext : ∀ (k : Fin (x.regs src + 1)) (m : ℕ), m + 1 ≤ horizon →
      SafeWithin w p ⟨pc + 1, x.set dst k.val⟩ peakBound m) :
    SafeWithin w p ⟨pc, x⟩ peakBound horizon := by
  rintro (_ | m) ht cfg hcfg
  · exact (by simpa [evalRand, runRand] using hcfg : cfg = .next ⟨pc, x⟩) ▸ hfr
  · rw [evalRand, runRand, ProbComp.eval_bind, eval_stepRand_rand hp hfit, PMF.bind_map,
      PMF.mem_support_bind_iff] at hcfg
    obtain ⟨k, _, hcfg'⟩ := hcfg
    exact hnext k m ht m le_rfl cfg hcfg'

/-- Strictly decrement the truncation horizon across a pure step to `.next`. -/
theorem expectedStepsWithin_succ_of_pure [DecidableEq ι] {w n : ℕ} {p : Program σ B r}
    {s s₁ : State ι r} (hstep : stepRand w p (.next s) = pure (.next s₁)) :
    expectedStepsWithin w p (n + 1) (.next s) = 1 + expectedStepsWithin w p n (.next s₁) := by
  rw [expectedStepsWithin_next_succ, hstep, ProbComp.eval_pure,
    Cslib.Probability.PMF.tsum_pure_mul]

/-- Upper-bound `expectedStepsWithin` across a pure step to `.next`. -/
theorem expectedStepsWithin_le_of_pure [DecidableEq ι] {w N : ℕ} {p : Program σ B r}
    {s s₁ : State ι r} (hstep : stepRand w p (.next s) = pure (.next s₁)) :
    expectedStepsWithin w p N (.next s) ≤ 1 + expectedStepsWithin w p N (.next s₁) := by
  cases N with
  | zero => simp
  | succ n =>
    exact (expectedStepsWithin_succ_of_pure hstep).trans_le
      (add_le_add le_rfl (expectedStepsWithin_mono w p _ (Nat.le_succ n)))

/-- One-step recurrence for `expectedRandsWithin` across a deterministic continuing step. -/
theorem expectedRandsWithin_succ_of_next [DecidableEq ι] {w T : ℕ} {p : Program σ B r}
    {s s' : State ι r} (hs : step w p s = .next s') :
    expectedRandsWithin w p (T + 1) s = expectedRandsWithin w p T s' := by
  have hnot : (Outcome.next s : Outcome ι r) ∉
      {cfg | ∃ u dst src, cfg = .next u ∧ p[u.pc]? = some (.rand dst src)} := by
    rintro ⟨u, _, _, hu, hpc⟩
    cases hu
    simp [step, hpc] at hs
  simpa only [expectedRandsWithin, evalRand, Set.indicator_of_notMem hnot, zero_add,
      stepRand_of_step_ne_fault hs (by simp), ProbComp.eval_pure,
      Cslib.Probability.PMF.tsum_pure_mul] using
    sum_toOuterMeasure_runRand_succ w p
      {cfg | ∃ u dst src, cfg = .next u ∧ p[u.pc]? = some (.rand dst src)} T (.next s)

/-- One-step recurrence for `expectedRandsWithin` across a non-faulting `Instr.rand` step. -/
theorem expectedRandsWithin_succ_of_rand [DecidableEq ι] {w T : ℕ} {p : Program σ B r}
    {s : State ι r} {dst src : Fin r}
    (hpc : p[s.pc]? = some (.rand dst src)) (hfit : Fits w (s.data.regs src)) :
    expectedRandsWithin w p (T + 1) s =
      1 + ∑' j : Fin (s.data.regs src + 1), (ProbComp.unifFin (s.data.regs src)).eval j *
        expectedRandsWithin w p T ⟨s.pc + 1, s.data.set dst j.val⟩ := by
  have hmem : (Outcome.next s : Outcome ι r) ∈
      {cfg | ∃ u d sr, cfg = .next u ∧ p[u.pc]? = some (.rand d sr)} := ⟨s, dst, src, rfl, hpc⟩
  simpa only [expectedRandsWithin, evalRand, Set.indicator_of_mem hmem, Pi.one_apply,
      eval_stepRand_rand hpc hfit, Cslib.Probability.PMF.tsum_map_mul] using
    sum_toOuterMeasure_runRand_succ w p
      {cfg | ∃ u d sr, cfg = .next u ∧ p[u.pc]? = some (.rand d sr)} T (.next s)

/-- Propagate `haltedReach` backward across a pure step to `.next`. -/
theorem haltedReach_le_of_pure [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {store : AddressSpaceStore ι} {s s₁ : State ι r}
    (hstep : stepRand w p (.next s) = pure (.next s₁)) :
    haltedReach w p store s₁.pc s₁.data ≤ haltedReach w p store s.pc s.data :=
  iSup_le fun t => le_iSup_of_le (t + 1) <| by simp [evalRand, runRand, hstep]

/-- Propagate `haltedReach` backward across a non-faulting `Instr.rand` step. -/
theorem haltedReach_le_of_rand [DecidableEq ι] {w pc : ℕ} {p : Program σ B r}
    {store : AddressSpaceStore ι} {x : Data ι r} {dst src : Fin r}
    (hp : p[pc]? = some (.rand dst src)) (hfit : Fits w (x.regs src)) :
    (∑' k : Fin (x.regs src + 1), (ProbComp.unifFin (x.regs src)).eval k *
      haltedReach w p store (pc + 1) (x.set dst k.val)) ≤ haltedReach w p store pc x :=
  Cslib.Probability.PMF.tsum_mul_iSup_le_iSup_of_step
    (fun t => le_of_eq <| by
      simp only [evalRand, runRand, ProbComp.eval_bind, eval_stepRand_rand hp hfit, PMF.bind_map,
        PMF.bind_apply]
      rfl)
    (fun _ _ _ _ ht => absorbing_mass_mono (fun m => runRand_halted w p m store) ht)

/-! ## Pure-trace collapse and assembly transfer for `CodeExecPeak` -/

/-- An assembled `CodeExecPeak` subprogram executes purely in `k ≤ bound` steps to
`.next ⟨pc + c.size, y⟩` for some `(y, peak)` satisfying `mid`, keeping every intermediate state at
step `j ≤ k` a `.next` state with frontiers pointwise at most `peak`. -/
theorem CodeExecPeak.runRand_pure [DecidableEq ι] {w bound pc : ℕ} {c : Code σ B r}
    {x : Data ι r} {mid : Data ι r → (ι → ℕ) → Prop} (h : CodeExecPeak w c x mid bound)
    {p : Program σ B r} (hp : Cslib.Program.Contains p pc (c.assemble pc)) :
    ∃ (k : ℕ) (y : Data ι r) (peak : ι → ℕ), k ≤ bound ∧ mid y peak ∧
      runRand w p k (.next ⟨pc, x⟩) = pure (.next ⟨pc + c.size, y⟩) ∧
      ∀ j ≤ k, ∃ s, runRand w p j (.next ⟨pc, x⟩) = pure (.next s) ∧
        ∀ t, (s.data.addressSpaces t).frontier ≤ peak t := by
  obtain ⟨y, peak, k, hk, _, hmid, hdr⟩ := DetReach.of_codeExecPeak h hp
  exact ⟨k, y, peak, hk, hmid, hdr.runRand_pure⟩

/-- Finite-horizon Bellman inequality for an assembled `CodeExecPeak` subprogram. -/
theorem CodeExecPeak.expectedStepsWithin_assemble [DecidableEq ι] {w bound pc N : ℕ}
    {c : Code σ B r} {x : Data ι r} {mid : Data ι r → (ι → ℕ) → Prop}
    (h : CodeExecPeak w c x mid bound) {p : Program σ B r}
    (hp : Cslib.Program.Contains p pc (c.assemble pc)) :
    expectedStepsWithin w p N (.next ⟨pc, x⟩) ≤
      (bound : ℝ≥0∞) + ⨆ (y : Data ι r) (_ : ∃ peak, mid y peak),
        expectedStepsWithin w p N (.next ⟨pc + c.size, y⟩) := by
  obtain ⟨k, y, peak, hk, hy, hrun, _⟩ := h.runRand_pure hp
  exact (Cslib.Probability.PMF.sum_toOuterMeasure_range_le_of_shift (k := k)
      (fun j => by rw [runRand_add, hrun, pure_bind]) N).trans
    (add_le_add (Nat.cast_le.mpr hk) (le_iSup₂_of_le (i := y) (j := ⟨peak, hy⟩) le_rfl))

/-- Horizon-bounded safety and peak-frontier transfer for an assembled `CodeExecPeak` subprogram. -/
theorem CodeExecPeak.safeWithin_assemble [DecidableEq ι] {w bound pc horizon : ℕ}
    {c : Code σ B r} {x : Data ι r} {peakBound : ι → ℕ} {mid : Data ι r → (ι → ℕ) → Prop}
    (h : CodeExecPeak w c x mid bound) (hpeak : ∀ y peak, mid y peak → ∀ t, peak t ≤ peakBound t)
    {p : Program σ B r} (hp : Cslib.Program.Contains p pc (c.assemble pc))
    (hcont : ∀ y peak, mid y peak → SafeWithin w p ⟨pc + c.size, y⟩ peakBound horizon) :
    SafeWithin w p ⟨pc, x⟩ peakBound horizon := by
  intro t ht cfg hcfg
  obtain ⟨k, y, peak, _, hy, hrun, hsteps⟩ := h.runRand_pure hp
  rcases le_total t k with htk | hkt
  · obtain ⟨s, hs, hfr⟩ := hsteps t htk
    rw [evalRand, hs, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hcfg
    exact hcfg ▸ fun i => (hfr i).trans (hpeak y peak hy i)
  · obtain ⟨m, rfl⟩ : ∃ m, t = k + m := ⟨t - k, by omega⟩
    rw [evalRand, runRand_add, hrun, pure_bind] at hcfg
    exact hcont y peak hy m (by omega) cfg hcfg

/-- Halting-reachability transfer for an assembled `CodeExecPeak` subprogram. -/
theorem CodeExecPeak.le_haltedReach_assemble [DecidableEq ι] {w bound pc : ℕ} {c : Code σ B r}
    {x : Data ι r} {store : AddressSpaceStore ι} {mid : Data ι r → (ι → ℕ) → Prop}
    (h : CodeExecPeak w c x mid bound) {p : Program σ B r}
    (hp : Cslib.Program.Contains p pc (c.assemble pc)) :
    (⨅ (y : Data ι r) (_ : ∃ peak, mid y peak), haltedReach w p store (pc + c.size) y) ≤
      haltedReach w p store pc x := by
  obtain ⟨k, y, peak, _, hy, hrun, _⟩ := h.runRand_pure hp
  refine (iInf₂_le y ⟨peak, hy⟩).trans <| iSup_le fun t =>
    le_iSup_of_le (k + t) (le_of_eq ?_)
  simp only [evalRand, runRand_add, hrun, pure_bind]

end Cslib.WordRAM.AddressSpace

end
