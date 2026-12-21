/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.StepSim
public import CslibFrontier.Probability.PMF.Coupling
import CslibFrontier.Foundations.Analysis.ENNRealGeomSum
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases

/-!
# Randomized measure transfers for `(c, q)` step-by-step simulations

This module proves the randomized complexity-measure transfer theorems once for
`Cslib.WordRAM.AddressSpace.StepSim` and `Cslib.WordRAM.AddressSpace.WrappedSim`: safety and
peak-frontier preservation (including diverging source programs), subtraction-free expected
running-time bounds in `ℝ≥0∞` (valid at `⊤`), exact limiting halting-distribution transfer
(`ExecProgramDist` with `Cslib.Probability.PMF.RepInv`),
`Program.SolvesRandAt` transport, and finite-horizon joint time-and-output tail bounds (a
`rand`-count-sensitive first-try union bound, a moment-generating-function bound, and closed-form
exponential corollaries). All proofs use only discrete `PMF` expectations and induction in
`ℝ≥0∞`, with full universe polymorphism and no `MeasurableSpace`, filtration, or finiteness
assumptions on `State`.

This module is original library infrastructure; it does not formalize a cited theorem.

## Main definitions

* `Cslib.WordRAM.AddressSpace.StepSimCore.expFactor`: expected-time dilation factor `c / (1 - q)`.

## Main results

* `Cslib.WordRAM.AddressSpace.StepSim.peakFrontierLe`,
  `Cslib.WordRAM.AddressSpace.WrappedSim.peakFrontierLe`: safety and peak-frontier transfer.
* `Cslib.WordRAM.AddressSpace.StepSim.expectedTime_add_le`,
  `Cslib.WordRAM.AddressSpace.StepSim.expectedTime_le_of_add_one`,
  `Cslib.WordRAM.AddressSpace.StepSim.expectedTime_le`,
  `Cslib.WordRAM.AddressSpace.WrappedSim.expectedTime_le_of_add_one`: expected running-time
  transfer in `ℝ≥0∞`.
* `Cslib.WordRAM.AddressSpace.StepSim.haltedIn_iSup_le`,
  `Cslib.WordRAM.AddressSpace.StepSim.execProgramDist_of_decode`,
  `Cslib.WordRAM.AddressSpace.WrappedSim.execProgramDist_of_decode`,
  `Cslib.WordRAM.AddressSpace.WrappedSim.solvesRandAt`: limiting halting-mass, exact-distribution,
  and `Program.SolvesRandAt` transfer.
* `Cslib.WordRAM.AddressSpace.StepSim.tail_firstTry`,
  `Cslib.WordRAM.AddressSpace.StepSim.tail_mgf`,
  `Cslib.WordRAM.AddressSpace.StepSim.tail_exp`,
  `Cslib.WordRAM.AddressSpace.StepSim.tail_of_q_le_half`,
  `Cslib.WordRAM.AddressSpace.StepSim.tail_two_mul`,
  `Cslib.WordRAM.AddressSpace.WrappedSim.tail_le`: joint time-and-output tail bounds and
  prologue horizon shifting.
-/

public section

open scoped ENNReal
open Cslib.ForMathlib.ENNReal (one_sub_mul_geom_sum)
open Cslib (ProbComp)
open Cslib.Probability.PMF (RepInv iSup_disjoint_fiber_eq toOuterMeasure_add_compl_ennreal
  toOuterMeasure_le_one toOuterMeasure_ne_top tsum_map_mul tsum_mul_add_of_support tsum_mul_affine
  tsum_mul_const tsum_mul_mono_support tsum_pure_mul)

namespace Cslib.WordRAM.AddressSpace

/-! ## Dilation factor and trace helpers -/

section RandHelpers

variable {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}

private theorem mem_eval_stepRand_rand {w : ℕ} {p : Program σ B r} {s : State ι r}
    {dst src : Fin r} (hpc : p[s.pc]? = some (.rand dst src)) (hfit : Fits w (s.data.regs src))
    (j : Fin (s.data.regs src + 1)) :
    Outcome.next ⟨s.pc + 1, s.data.set dst j.val⟩ ∈ (stepRand w p (.next s)).eval.support := by
  have hsr : (stepRand w p (.next s)).eval = _ := eval_stepRand_rand hpc hfit
  rw [hsr, PMF.mem_support_map_iff]
  exact ⟨j, ProbComp.support_eval _ ▸ ProbComp.mem_support_unifFin _ j, rfl⟩

private theorem mem_evalRand_succ {w t : ℕ} {p : Program σ B r} {s s' : State ι r}
    {cfg : Outcome ι r} (h₁ : Outcome.next s' ∈ (stepRand w p (.next s)).eval.support)
    (h₂ : cfg ∈ (evalRand w p t s').support) :
    cfg ∈ (evalRand w p (t + 1) s).support := by
  rw [evalRand, runRand, ProbComp.eval_bind, PMF.mem_support_bind_iff]
  exact ⟨.next s', h₁, h₂⟩

private theorem mem_evalRand_zero (w : ℕ) (p : Program σ B r) (s : State ι r) :
    Outcome.next s ∈ (evalRand w p 0 s).support := by
  simp [evalRand, runRand]

omit [DecidableEq ι] in
private theorem toOuterMeasure_haltedIn (ν : PMF (Outcome ι r)) (E : Set (AddressSpaceStore ι)) :
    ν.toOuterMeasure (Outcome.haltedIn E) = ∑' st, E.indicator (fun st => ν (.halt st)) st := by
  rw [PMF.toOuterMeasure_apply]
  have hinj : Function.Injective (Outcome.halt : AddressSpaceStore ι → Outcome ι r) :=
    fun _ _ h => Outcome.halt.inj h
  rw [← hinj.tsum_eq]
  · exact tsum_congr fun st => by by_cases hst : st ∈ E <;> simp [Outcome.haltedIn, hst]
  · intro cfg hcfg
    obtain ⟨st, _, rfl⟩ := Set.mem_of_indicator_ne_zero hcfg
    exact ⟨st, rfl⟩

private theorem iSup_toOuterMeasure_haltedIn (w : ℕ) (p : Program σ B r) (s : State ι r)
    (E : Set (AddressSpaceStore ι)) :
    (⨆ t : ℕ, (evalRand w p t s).toOuterMeasure (Outcome.haltedIn E)) =
      ∑' st, E.indicator (fun st => ⨆ t : ℕ, evalRand w p t s (.halt st)) st := by
  simp_rw [toOuterMeasure_haltedIn]
  rw [← ENNReal.tsum_iSup_of_monotone fun st _ _ ht => by
    by_cases hst : st ∈ E
    · simpa only [Set.indicator_of_mem hst] using
        absorbing_mass_mono (fun k => runRand_halted w p k st) ht
    · simp [hst]]
  exact tsum_congr fun st => by by_cases hst : st ∈ E <;> simp [hst]

private theorem mem_of_iSup_haltedIn_eq_one {w t₀ : ℕ} {p : Program σ B r} {s : State ι r}
    {E : Set (AddressSpaceStore ι)} {fin : AddressSpaceStore ι}
    (h1 : (⨆ t : ℕ, (evalRand w p t s).toOuterMeasure (Outcome.haltedIn E)) = 1)
    (hmem : Outcome.halt fin ∈ (evalRand w p t₀ s).support) : fin ∈ E :=
  by_contra fun hnot => not_mem_support_of_iSup_haltedIn_eq_one h1
    (fun k => runRand_halted w p k fin) (fun ⟨_, hst, heq⟩ => hnot (Outcome.halt.inj heq ▸ hst))
    hmem

private theorem haltsPeak_evalRand_eq {w k N : ℕ} {p : Program σ B r} {P : (ι → ℕ) → Prop}
    {s : State ι r} {fin : AddressSpaceStore ι}
    (h : HaltsPeak w p s (fun fin' q => fin' = fin ∧ P q) k) (hk : k ≤ N) :
    evalRand w p N s = PMF.pure (.halt fin) := by
  obtain ⟨_, rfl, hrun⟩ :=
    runRand_eq_pure_halted_iff.mpr (h.mono (fun _ _ h' => h'.1) hk)
  rw [evalRand, hrun, ProbComp.eval_pure]

private theorem detReach_expectedTime_le {w k : ℕ} {p : Program σ B r} {pk : ι → ℕ}
    {s s' : State ι r} (h : DetReach w p pk s s' k) :
    expectedTime w p s ≤ (k : ℝ≥0∞) + expectedTime w p s' := by
  rw [← iSup_expectedStepsWithin]
  refine iSup_le fun N => ?_
  have hle := (ReachTree.of_detReach () h).expectedStepsWithin_le N
  rw [tsum_pure_mul] at hle
  exact hle.trans (add_le_add le_rfl (expectedStepsWithin_le_expectedTime w p _ s'))

private theorem detReach_peakFrontierLe {w k : ℕ} {p : Program σ B r} {pk : ι → ℕ}
    {s s' : State ι r} (h : DetReach w p pk s s' k) (hcont : PeakFrontierLe w p s' pk) :
    PeakFrontierLe w p s pk := fun t =>
  (ReachTree.of_detReach () h).safeWithin (N := t)
    (fun _ hz _ => (PMF.mem_support_pure_iff _ _).mp hz ▸ fun j _ => hcont j) t le_rfl

omit [DecidableEq ι] in
private theorem tsum_geom_tag {α : Type*} {γ : PMF (ReachExit ι r (Option α))} {μ : PMF α}
    {q_u : ℝ≥0∞} (hnone : (γ.map ReachExit.tag) none = q_u)
    (hsome : ∀ a, (γ.map ReachExit.tag) (some a) = (1 - q_u) * μ a)
    (v₀ : ℝ≥0∞) (f : α → ℝ≥0∞) :
    (∑' z, γ z * z.tag.elim v₀ f) = q_u * v₀ + (1 - q_u) * ∑' a, μ a * f a := by
  rw [← tsum_map_mul γ ReachExit.tag (fun o => o.elim v₀ f),
    Cslib.Probability.tsum_option_eq, Option.elim_none, hnone, ← ENNReal.tsum_mul_left]
  simp only [Option.elim_some, hsome, mul_assoc]

end RandHelpers

section ExpFactor

variable {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
  {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ : ℕ}
  {w₁ w₂ : ℕ} {p₁ : Program σ₁ B₁ r₁} {p₂ : Program σ₂ B₂ r₂}

/-- Expected-time dilation factor `c / (1 - q)` of a `(c, q)` simulation. -/
@[expose] noncomputable def StepSimCore.expFactor (S : StepSimCore w₁ w₂ p₁ p₂) : ℝ≥0∞ :=
  (S.c : ℝ≥0∞) / (1 - S.q)

/-- The expected-time dilation factor `S.expFactor` is finite because `S.q < 1`. -/
theorem StepSimCore.expFactor_ne_top (S : StepSimCore w₁ w₂ p₁ p₂) : S.expFactor ≠ ⊤ :=
  ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (tsub_pos_of_lt S.q_lt_one).ne'

private theorem StepSimCore.c_le_expFactor (S : StepSimCore w₁ w₂ p₁ p₂) :
    (S.c : ℝ≥0∞) ≤ S.expFactor := by
  rw [StepSimCore.expFactor, ENNReal.le_div_iff_mul_le (Or.inl (tsub_pos_of_lt S.q_lt_one).ne')
    (Or.inl (ENNReal.sub_ne_top ENNReal.one_ne_top))]
  exact (mul_le_mul_right tsub_le_self _).trans_eq (mul_one _)

private theorem c_add_q_mul_div (c : ℕ) {q : ℝ≥0∞} (hq : q < 1) :
    (c : ℝ≥0∞) + q * ((c : ℝ≥0∞) / (1 - q)) = (c : ℝ≥0∞) / (1 - q) := by
  have hmul : (1 - q) * ((c : ℝ≥0∞) / (1 - q)) = c :=
    ENNReal.mul_div_cancel (tsub_pos_of_lt hq).ne' (ENNReal.sub_ne_top ENNReal.one_ne_top)
  calc (c : ℝ≥0∞) + q * ((c : ℝ≥0∞) / (1 - q))
      = (1 - q) * ((c : ℝ≥0∞) / (1 - q)) + q * ((c : ℝ≥0∞) / (1 - q)) := by rw [hmul]
    _ = (1 - q + q) * ((c : ℝ≥0∞) / (1 - q)) := (add_mul _ _ _).symm
    _ = (c : ℝ≥0∞) / (1 - q) := by rw [tsub_add_cancel_of_le hq.le, one_mul]

end ExpFactor

/-! ## Safety, expected time, and limiting halting distribution -/

section ExpectedTimeHelpers

variable {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}

private theorem one_le_expectedTime (w : ℕ) (p : Program σ B r) (s : State ι r) :
    1 ≤ expectedTime w p s := by
  have h1 := expectedStepsWithin_next_succ w p 0 s
  simp only [expectedStepsWithin_zero, mul_zero, tsum_zero, add_zero] at h1
  exact h1 ▸ expectedStepsWithin_le_expectedTime w p 1 s

private theorem one_add_tsum_le_expectedTime {w : ℕ} {p : Program σ B r} {s : State ι r}
    {dst src : Fin r} (hpc : p[s.pc]? = some (.rand dst src)) (hfit : Fits w (s.data.regs src)) :
    1 + (∑' j : Fin (s.data.regs src + 1), (ProbComp.unifFin (s.data.regs src)).eval j *
        expectedTime w p ⟨s.pc + 1, s.data.set dst j.val⟩) ≤ expectedTime w p s := by
  simp_rw [← iSup_expectedStepsWithin, ENNReal.mul_iSup]
  rw [ENNReal.tsum_iSup_of_monotone (f := fun N j =>
      (ProbComp.unifFin (s.data.regs src)).eval j *
        expectedStepsWithin w p N (.next ⟨s.pc + 1, s.data.set dst j.val⟩))
      (fun j _ _ hN => mul_le_mul_right (expectedStepsWithin_mono w p _ hN) _), ENNReal.add_iSup]
  refine iSup_le fun N => le_iSup_of_le (N + 1) (le_of_eq ?_)
  have hsr : (stepRand w p (.next s)).eval = _ := eval_stepRand_rand hpc hfit
  rw [expectedStepsWithin_next_succ, hsr, tsum_map_mul]

private theorem one_add_le_expectedTime_of_pure {w : ℕ} {p : Program σ B r} {s s' : State ι r}
    (hsr : stepRand w p (.next s) = pure (.next s')) :
    1 + expectedTime w p s' ≤ expectedTime w p s := by
  rw [← iSup_expectedStepsWithin w p s', ← iSup_expectedStepsWithin w p s, ENNReal.add_iSup]
  exact iSup_le fun N => le_iSup_of_le (N + 1) (expectedStepsWithin_succ_of_pure hsr).ge

end ExpectedTimeHelpers

section GeomExecTransfers

variable {ι α : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}
  {w : ℕ} {p : Program σ B r}

private theorem GeomExec.safeWithin {s : State ι r} {pk : ι → ℕ} {c N : ℕ} {q : ℝ≥0∞}
    {μ : PMF α} {post : α → State ι r → Prop} (h : GeomExec w p s pk c q μ post)
    (hcont : ∀ a s', post a s' → ∀ M < N, SafeWithin w p s' pk M) :
    SafeWithin w p s pk N := by
  obtain ⟨I, hs, hround⟩ := h
  suffices ∀ M, M ≤ N → ∀ u, I u → SafeWithin w p u pk M from this N le_rfl s hs
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro hMN u hu
    obtain ⟨_, γ, _, hrt, hsupp, _, _⟩ := hround u hu
    refine hrt.safeWithin fun z hz hle => ?_
    obtain ⟨h1, _, htag⟩ := hsupp z hz
    cases ht : z.tag with
    | none => exact ih (M - z.steps) (by omega) (by omega) z.state (by simpa [ht] using htag)
    | some a => exact hcont a z.state (by simpa [ht] using htag) (M - z.steps) (by omega)

private theorem GeomExec.expectedStepsWithin_add_le {s : State ι r} {pk : ι → ℕ} {c N : ℕ}
    {q : ℝ≥0∞} {μ : PMF α} {post : α → State ι r → Prop} {f : α → ℝ≥0∞}
    (h : GeomExec w p s pk c q μ post) (hq : q < 1)
    (hcont : ∀ a s', post a s' → ∀ M < N,
      expectedStepsWithin w p M (.next s') + (c : ℝ≥0∞) / (1 - q) ≤ f a) :
    expectedStepsWithin w p N (.next s) + (c : ℝ≥0∞) / (1 - q) ≤
      (c : ℝ≥0∞) / (1 - q) + ∑' a, μ a * f a := by
  set af : ℝ≥0∞ := (c : ℝ≥0∞) / (1 - q)
  set total : ℝ≥0∞ := ∑' a, μ a * f a
  obtain ⟨I, hs, hround⟩ := h
  suffices ∀ M, M ≤ N → ∀ u, I u → expectedStepsWithin w p M (.next u) + af ≤ af + total from
    this N le_rfl s hs
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro hMN u hu
    cases M with
    | zero => simp
    | succ M =>
      obtain ⟨q_u, γ, hqu, hrt, hsupp, hnone, hsome⟩ := hround u hu
      have hstep : expectedStepsWithin w p (M + 1) (.next u) + af ≤
          ∑' z, γ z * ((c : ℝ≥0∞) + z.tag.elim (af + total) f) := by
        calc expectedStepsWithin w p (M + 1) (.next u) + af
            ≤ (∑' z, γ z * ((z.steps : ℝ≥0∞) +
                expectedStepsWithin w p (M + 1 - z.steps) (.next z.state))) +
              ∑' z, γ z * af :=
              add_le_add (hrt.expectedStepsWithin_le (M + 1)) (tsum_mul_const γ af).ge
          _ = ∑' z, γ z * ((z.steps : ℝ≥0∞) +
                (expectedStepsWithin w p (M + 1 - z.steps) (.next z.state) + af)) := by
              rw [← tsum_add]
              exact tsum_congr fun z => by rw [← mul_add, add_assoc]
          _ ≤ _ := by
              refine tsum_mul_mono_support γ fun z hz => ?_
              obtain ⟨h1, h2, htag⟩ := hsupp z hz
              refine add_le_add (Nat.cast_le.mpr h2) ?_
              cases ht : z.tag with
              | none =>
                exact ih (M + 1 - z.steps) (by omega) (by omega) z.state (by simpa [ht] using htag)
              | some a =>
                exact hcont a z.state (by simpa [ht] using htag) (M + 1 - z.steps) (by omega)
      refine hstep.trans ?_
      rw [tsum_mul_add_of_support γ (g := fun _ => (c : ℝ≥0∞)) (fun _ _ => rfl),
        tsum_geom_tag hnone hsome]
      calc (c : ℝ≥0∞) + (q_u * (af + total) + (1 - q_u) * total)
          = ((c : ℝ≥0∞) + q_u * af) + (q_u + (1 - q_u)) * total := by
            rw [mul_add, add_mul, add_assoc, add_assoc]
        _ ≤ ((c : ℝ≥0∞) + q * af) + 1 * total :=
            add_le_add (add_le_add le_rfl (mul_le_mul_left hqu af))
              (by rw [add_tsub_cancel_of_le (hqu.trans hq.le)])
        _ = af + total := by rw [c_add_q_mul_div c hq, one_mul]

private theorem GeomExec.le_iSup_haltedIn {s : State ι r} {pk : ι → ℕ} {c : ℕ} {q : ℝ≥0∞}
    {μ : PMF α} {post : α → State ι r → Prop} {E : Set (AddressSpaceStore ι)} {f : α → ℝ≥0∞}
    (h : GeomExec w p s pk c q μ post) (hq : q < 1)
    (hcont : ∀ a s', post a s' →
      f a ≤ ⨆ N, (evalRand w p N s').toOuterMeasure (Outcome.haltedIn E)) :
    (∑' a, μ a * f a) ≤ ⨆ N, (evalRand w p N s).toOuterMeasure (Outcome.haltedIn E) := by
  let H (u : State ι r) : ℝ≥0∞ := ⨆ N, (evalRand w p N u).toOuterMeasure (Outcome.haltedIn E)
  set A : ℝ≥0∞ := ∑' a, μ a * f a
  obtain ⟨I, hs, hround⟩ := h
  have hiter : ∀ m u, I u → (1 - q ^ m) * A ≤ H u := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro u hu
      obtain ⟨q_u, γ, hqu, hrt, hsupp, hnone, hsome⟩ := hround u hu
      have hrt_le : (∑' z, γ z * H z.state) ≤ H u := by
        simp_rw [H, ENNReal.mul_iSup]
        rw [ENNReal.tsum_iSup_of_monotone fun z _ _ ht =>
          mul_le_mul_right (evalRand_haltedIn_mono w p z.state E ht) _]
        refine iSup_le fun N => le_iSup_of_le (N + c)
          ((tsum_mul_mono_support γ fun z hz => ?_).trans
            (hrt.le_toOuterMeasure (N + c) (Outcome.haltedIn E)))
        have hzc : z.steps ≤ c := (hsupp z hz).2.1
        rw [ite_eq_left (by omega)]
        exact evalRand_haltedIn_mono w p z.state E (by omega)
      have hcoef : 1 - q ^ (m + 1) ≤ q_u * (1 - q ^ m) + (1 - q_u) := by
        refine tsub_le_iff_right.mpr ?_
        calc (1 : ℝ≥0∞)
            = q_u * ((1 - q ^ m) + q ^ m) + (1 - q_u) := by
              rw [tsub_add_cancel_of_le (pow_le_one₀ zero_le hq.le), mul_one,
                add_tsub_cancel_of_le (hqu.trans hq.le)]
          _ = q_u * (1 - q ^ m) + (1 - q_u) + q_u * q ^ m := by
              rw [mul_add, add_right_comm]
          _ ≤ q_u * (1 - q ^ m) + (1 - q_u) + q ^ (m + 1) := by
              rw [pow_succ']
              exact add_le_add le_rfl (mul_le_mul_left hqu _)
      calc (1 - q ^ (m + 1)) * A
          ≤ (q_u * (1 - q ^ m) + (1 - q_u)) * A := mul_le_mul_left hcoef A
        _ = q_u * ((1 - q ^ m) * A) + (1 - q_u) * A := by rw [add_mul, mul_assoc]
        _ = ∑' z, γ z * z.tag.elim ((1 - q ^ m) * A) f := (tsum_geom_tag hnone hsome _ _).symm
        _ ≤ ∑' z, γ z * H z.state := by
            refine tsum_mul_mono_support γ fun z hz => ?_
            have htag := (hsupp z hz).2.2
            cases ht : z.tag with
            | none => exact ih z.state (by simpa [ht] using htag)
            | some a => exact hcont a z.state (by simpa [ht] using htag)
        _ ≤ H u := hrt_le
  have hsup : (⨆ m : ℕ, (1 - q ^ m)) = 1 := by
    simp_rw [← one_sub_mul_geom_sum hq.le]
    rw [← ENNReal.mul_iSup, ← ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_geometric,
      ENNReal.mul_inv_cancel (tsub_pos_of_lt hq).ne' (ENNReal.sub_ne_top ENNReal.one_ne_top)]
  calc A = (⨆ m : ℕ, (1 - q ^ m)) * A := by rw [hsup, one_mul]
    _ = ⨆ m : ℕ, (1 - q ^ m) * A := ENNReal.iSup_mul _ _
    _ ≤ H s := iSup_le fun m => hiter m s hs

end GeomExecTransfers

section Transfers

variable {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
  {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ : ℕ}
  {w₁ w₂ : ℕ} {p₁ : Program σ₁ B₁ r₁} {p₂ : Program σ₂ B₂ r₂}

private theorem StepSim.safeWithin (S : StepSim w₁ w₂ p₁ p₂) {pk₁ : ι₁ → ℕ}
    (hok : S.peakOk pk₁) :
    ∀ N {s₁ : State ι₁ r₁} {s₂ : State ι₂ r₂},
      S.Rel s₁ s₂ → SafeWithin w₁ p₁ s₁ pk₁ N → SafeWithin w₂ p₂ s₂ (S.peakMap pk₁) N := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro s₁ s₂ hrel hs₁
    have hfr₁ : frontierOf s₁ ≤ pk₁ := hs₁.frontier_le
    cases N with
    | zero =>
      intro t ht cfg hcfg
      have ht0 : t = 0 := Nat.le_zero.mp ht
      subst ht0
      rw [evalRand, runRand, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hcfg
      exact hcfg ▸ (S.frontier_le hrel).trans (S.peakMap_mono hfr₁)
    | succ N =>
      rcases stepRand_next_cases w₁ p₁ s₁ with hf | ⟨fin₁, hh, _⟩ | ⟨s₁', hs, hsr⟩ |
          ⟨dst, src, hpc, hfit⟩
      · exact (hs₁ 1 (by omega) .fault (by simp [evalRand, runRand, hf])).elim
      · obtain ⟨_, hhp, _⟩ := S.halt_step hrel hh (S.peakOk_anti hfr₁ hok)
        exact fun t _ => hhp.peakFrontierLe (fun _ _ ⟨_, hq⟩ => hq.trans (S.peakMap_mono hfr₁)) t
      · have hs₁' : SafeWithin w₁ p₁ s₁' pk₁ N := fun t ht cfg hc =>
          hs₁ (t + 1) (Nat.succ_le_succ ht) cfg (mem_evalRand_succ (by simp [hsr]) hc)
        have hsup := sup_le hfr₁ hs₁'.frontier_le
        obtain ⟨s₂', k, hk1, _, hdr, hrel'⟩ := S.det_step hrel hs (S.peakOk_anti hsup hok)
        refine (ReachTree.of_detReach () (hdr.mono_peak (S.peakMap_mono hsup))).safeWithin
          fun z hz _ => ?_
        rw [PMF.mem_support_pure_iff] at hz
        subst hz
        exact ih (N + 1 - k) (by omega) hrel' (hs₁'.anti (by omega))
      · have hg := (S.rand_step hrel hpc hfit (S.peakOk_anti hfr₁ hok)).mono_peak
          (S.peakMap_mono hfr₁)
        refine hg.safeWithin fun j s₂' hrel' M hM => ih M hM hrel' fun t ht cfg hc => ?_
        exact hs₁ (t + 1) (by omega) cfg
          (mem_evalRand_succ (mem_eval_stepRand_rand hpc hfit j) hc)

/-- Safety and peak-frontier transfer for any `StepSim`, including diverging source programs. -/
theorem StepSim.peakFrontierLe (S : StepSim w₁ w₂ p₁ p₂)
    {s₁ : State ι₁ r₁} {s₂ : State ι₂ r₂} {pk₁ : ι₁ → ℕ}
    (hrel : S.Rel s₁ s₂) (hpk : PeakFrontierLe w₁ p₁ s₁ pk₁) (hok : S.peakOk pk₁) :
    PeakFrontierLe w₂ p₂ s₂ (S.peakMap pk₁) :=
  fun t => S.safeWithin hok t hrel (fun j _ => hpk j) t le_rfl

/-- Subtraction-free expected running-time transfer in `ℝ≥0∞`, valid at `⊤` (including both
diverging and faulting source runs whose reachable `.next` states stay within `pk₁`). -/
theorem StepSim.expectedTime_add_le (S : StepSim w₁ w₂ p₁ p₂)
    {s₁ : State ι₁ r₁} {s₂ : State ι₂ r₂} {pk₁ : ι₁ → ℕ}
    (hrel : S.Rel s₁ s₂)
    (hpk : ∀ t s', Outcome.next s' ∈ (evalRand w₁ p₁ t s₁).support → frontierOf s' ≤ pk₁)
    (hok : S.peakOk pk₁) :
    expectedTime w₂ p₂ s₂ + S.expFactor ≤
      S.expFactor * expectedTime w₁ p₁ s₁ + (S.cHalt : ℝ≥0∞) := by
  have hfin : ∀ N {u₁ : State ι₁ r₁} {u₂ : State ι₂ r₂},
      S.Rel u₁ u₂ →
      (∀ t s', Outcome.next s' ∈ (evalRand w₁ p₁ t u₁).support → frontierOf s' ≤ pk₁) →
      expectedStepsWithin w₂ p₂ N (.next u₂) + S.expFactor ≤
        S.expFactor * expectedTime w₁ p₁ u₁ + (S.cHalt : ℝ≥0∞) := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro u₁ u₂ hru hpu
      have hfr₁ : frontierOf u₁ ≤ pk₁ := hpu 0 u₁ (mem_evalRand_zero w₁ p₁ u₁)
      have hbase : S.expFactor ≤ S.expFactor * expectedTime w₁ p₁ u₁ := by
        simpa only [mul_one] using mul_le_mul_right (one_le_expectedTime w₁ p₁ u₁) S.expFactor
      cases N with
      | zero => simpa using hbase.trans le_self_add
      | succ N =>
        rcases stepRand_next_cases w₁ p₁ u₁ with hf | ⟨fin₁, hh, _⟩ | ⟨u₁', hs, hsr⟩ |
            ⟨dst, src, hpc, hfit⟩
        · rw [expectedTime_eq_top_of_fault (t₀ := 1) (by simp [evalRand, runRand, hf]),
            ENNReal.mul_top ((Nat.cast_pos.mpr S.c_pos).trans_le S.c_le_expFactor).ne', top_add]
          exact le_top
        · obtain ⟨fin₂, hhp, _⟩ := S.halt_step hru hh (S.peakOk_anti hfr₁ hok)
          rw [add_comm]
          exact add_le_add hbase ((expectedStepsWithin_le_expectedTime w₂ p₂ _ u₂).trans
            (expectedTime_le_of_halted fun _ hc =>
              ⟨fin₂, by simpa [haltsPeak_evalRand_eq hhp le_rfl] using hc⟩))
        · have hpu' : ∀ t s', Outcome.next s' ∈ (evalRand w₁ p₁ t u₁').support →
              frontierOf s' ≤ pk₁ :=
            fun t s' hc => hpu (t + 1) s' (mem_evalRand_succ (by simp [hsr]) hc)
          have hsup := sup_le hfr₁ (hpu' 0 u₁' (mem_evalRand_zero w₁ p₁ u₁'))
          obtain ⟨u₂', k, hk1, hk2, hdr, hru'⟩ := S.det_step hru hs (S.peakOk_anti hsup hok)
          have hle := (ReachTree.of_detReach () hdr).expectedStepsWithin_le (N + 1)
          rw [tsum_pure_mul] at hle
          calc expectedStepsWithin w₂ p₂ (N + 1) (.next u₂) + S.expFactor
              ≤ (k : ℝ≥0∞) +
                  (expectedStepsWithin w₂ p₂ (N + 1 - k) (.next u₂') + S.expFactor) := by
                rw [← add_assoc]
                exact add_le_add hle le_rfl
            _ ≤ S.expFactor + (S.expFactor * expectedTime w₁ p₁ u₁' + S.cHalt) :=
                add_le_add ((Nat.cast_le.mpr hk2).trans S.c_le_expFactor)
                  (ih (N + 1 - k) (by omega) hru' hpu')
            _ = S.expFactor * (1 + expectedTime w₁ p₁ u₁') + S.cHalt := by
                rw [mul_add, mul_one, add_assoc]
            _ ≤ S.expFactor * expectedTime w₁ p₁ u₁ + S.cHalt :=
                add_le_add (mul_le_mul_right (one_add_le_expectedTime_of_pure hsr) _) le_rfl
        · have hg := S.rand_step hru hpc hfit (S.peakOk_anti hfr₁ hok)
          have hge := hg.expectedStepsWithin_add_le (N := N + 1) S.q_lt_one
            (f := fun j => S.expFactor * expectedTime w₁ p₁ ⟨u₁.pc + 1, u₁.data.set dst j.val⟩ +
              S.cHalt) fun j u₂' hru' M hM =>
              ih M hM hru' fun t s' hc =>
                hpu (t + 1) s' (mem_evalRand_succ (mem_eval_stepRand_rand hpc hfit j) hc)
          refine hge.trans ?_
          rw [tsum_mul_affine, ← add_assoc]
          exact add_le_add (by
            simpa only [mul_add, mul_one, StepSimCore.expFactor] using
              mul_le_mul_right (one_add_tsum_le_expectedTime hpc hfit) S.expFactor) le_rfl
  rw [← iSup_expectedStepsWithin, ENNReal.iSup_add]
  exact iSup_le fun N => hfin N hrel hpk

/-- Expected running-time transfer when the source bound separates the trailing `halt` step as
`T + 1`, avoiding a spurious `S.expFactor` charge on the final `halt`. -/
theorem StepSim.expectedTime_le_of_add_one (S : StepSim w₁ w₂ p₁ p₂)
    {s₁ : State ι₁ r₁} {s₂ : State ι₂ r₂} {pk₁ : ι₁ → ℕ} {T : ℝ≥0∞}
    (hrel : S.Rel s₁ s₂)
    (hpk : ∀ t s', Outcome.next s' ∈ (evalRand w₁ p₁ t s₁).support → frontierOf s' ≤ pk₁)
    (hok : S.peakOk pk₁)
    (hT : expectedTime w₁ p₁ s₁ ≤ T + 1) :
    expectedTime w₂ p₂ s₂ ≤ S.expFactor * T + (S.cHalt : ℝ≥0∞) := by
  refine (ENNReal.add_le_add_iff_right S.expFactor_ne_top).mp ?_
  calc expectedTime w₂ p₂ s₂ + S.expFactor
      ≤ S.expFactor * expectedTime w₁ p₁ s₁ + S.cHalt := S.expectedTime_add_le hrel hpk hok
    _ ≤ S.expFactor * (T + 1) + S.cHalt := add_le_add (mul_le_mul_right hT _) le_rfl
    _ = S.expFactor * T + S.cHalt + S.expFactor := by rw [mul_add, mul_one, add_right_comm]

/-- Expected running-time transfer from an unsplit source bound `expectedTime w₁ p₁ s₁ ≤ T`,
cancelling `S.c` against `S.expFactor` (with truncated natural subtraction when `S.cHalt < S.c`).
-/
theorem StepSim.expectedTime_le (S : StepSim w₁ w₂ p₁ p₂)
    {s₁ : State ι₁ r₁} {s₂ : State ι₂ r₂} {pk₁ : ι₁ → ℕ} {T : ℝ≥0∞}
    (hrel : S.Rel s₁ s₂)
    (hpk : ∀ t s', Outcome.next s' ∈ (evalRand w₁ p₁ t s₁).support → frontierOf s' ≤ pk₁)
    (hok : S.peakOk pk₁)
    (hT : expectedTime w₁ p₁ s₁ ≤ T) :
    expectedTime w₂ p₂ s₂ ≤ S.expFactor * T + ((S.cHalt - S.c : ℕ) : ℝ≥0∞) := by
  refine (ENNReal.add_le_add_iff_right S.expFactor_ne_top).mp ?_
  have hc : (S.cHalt : ℝ≥0∞) ≤ ((S.cHalt - S.c : ℕ) : ℝ≥0∞) + S.expFactor :=
    (Nat.cast_le.mpr (show S.cHalt ≤ S.cHalt - S.c + S.c by omega)).trans <| by
      rw [Nat.cast_add]
      exact add_le_add le_rfl S.c_le_expFactor
  calc expectedTime w₂ p₂ s₂ + S.expFactor
      ≤ S.expFactor * expectedTime w₁ p₁ s₁ + S.cHalt := S.expectedTime_add_le hrel hpk hok
    _ ≤ S.expFactor * T + (((S.cHalt - S.c : ℕ) : ℝ≥0∞) + S.expFactor) :=
        add_le_add (mul_le_mul_right hT _) hc
    _ = S.expFactor * T + ((S.cHalt - S.c : ℕ) : ℝ≥0∞) + S.expFactor := (add_assoc _ _ _).symm

/-- Limiting halting-event lower bound: for any `E₁, E₂` respected by `S.ExitRel`, the target's
limiting probability of halting in `E₂` is at least the source's limiting probability of halting in
`E₁`. Only reachable `.next` source states need lie within `pk₁`, so partially faulting source
programs are permitted. -/
theorem StepSim.haltedIn_iSup_le (S : StepSim w₁ w₂ p₁ p₂)
    {s₁ : State ι₁ r₁} {s₂ : State ι₂ r₂} {pk₁ : ι₁ → ℕ}
    {E₁ : Set (AddressSpaceStore ι₁)} {E₂ : Set (AddressSpaceStore ι₂)}
    (hrel : S.Rel s₁ s₂)
    (hpk : ∀ t s', Outcome.next s' ∈ (evalRand w₁ p₁ t s₁).support → frontierOf s' ≤ pk₁)
    (hok : S.peakOk pk₁)
    (hE : ∀ st₁ ∈ E₁, ∀ st₂, S.ExitRel st₁ st₂ → st₂ ∈ E₂) :
    (⨆ T : ℕ, (evalRand w₁ p₁ T s₁).toOuterMeasure (Outcome.haltedIn E₁)) ≤
      ⨆ N : ℕ, (evalRand w₂ p₂ N s₂).toOuterMeasure (Outcome.haltedIn E₂) := by
  refine iSup_le fun T => ?_
  induction T generalizing s₁ s₂ with
  | zero =>
    simp [evalRand, runRand, PMF.toOuterMeasure_pure_apply, Outcome.haltedIn]
  | succ T ih =>
    have hfr₁ : frontierOf s₁ ≤ pk₁ := hpk 0 s₁ (mem_evalRand_zero w₁ p₁ s₁)
    rcases stepRand_next_cases w₁ p₁ s₁ with hf | ⟨fin₁, hh, hsr⟩ | ⟨s₁', hs, hsr⟩ |
        ⟨dst, src, hpc, hfit⟩
    · simp [evalRand, runRand, hf, PMF.toOuterMeasure_pure_apply, Outcome.haltedIn]
    · by_cases hfin : fin₁ ∈ E₁
      · obtain ⟨fin₂, hhp, hex⟩ := S.halt_step hrel hh (S.peakOk_anti hfr₁ hok)
        refine (toOuterMeasure_le_one _ _).trans (le_iSup_of_le S.cHalt ?_)
        rw [haltsPeak_evalRand_eq hhp le_rfl, PMF.toOuterMeasure_pure_apply,
          ite_eq_left ⟨fin₂, hE fin₁ hfin fin₂ hex, rfl⟩]
      · have hnot : (Outcome.halt fin₁ : Outcome ι₁ r₁) ∉ Outcome.haltedIn E₁ := by
          rintro ⟨st, hst, heq⟩
          cases heq
          exact hfin hst
        simp [evalRand, runRand, hsr, PMF.toOuterMeasure_pure_apply, hnot]
    · have hpk' : ∀ t s', Outcome.next s' ∈ (evalRand w₁ p₁ t s₁').support →
          frontierOf s' ≤ pk₁ :=
        fun t s' hc => hpk (t + 1) s' (mem_evalRand_succ (by simp [hsr]) hc)
      have hsup := sup_le hfr₁ (hpk' 0 s₁' (mem_evalRand_zero w₁ p₁ s₁'))
      obtain ⟨s₂', k, _, _, hdr, hrel'⟩ := S.det_step hrel hs (S.peakOk_anti hsup hok)
      have hlhs : evalRand w₁ p₁ (T + 1) s₁ = evalRand w₁ p₁ T s₁' := by
        simp [evalRand, runRand, hsr]
      rw [hlhs]
      refine (ih hrel' hpk').trans (iSup_le fun N => le_iSup_of_le (k + N) ?_)
      rw [hdr.evalRand_add]
    · rw [toOuterMeasure_evalRand_succ_rand hpc hfit]
      exact (S.rand_step hrel hpc hfit (S.peakOk_anti hfr₁ hok)).le_iSup_haltedIn S.q_lt_one
        fun j s₂' hrel' => ih hrel' fun t s' hc =>
          hpk (t + 1) s' (mem_evalRand_succ (mem_eval_stepRand_rand hpc hfit j) hc)

/-- Exact limiting-distribution transfer via a deterministic decoder `decode` and exit invariant
`exitInv` (assumed only on `μ₁.support`), producing a target `ExecProgramDist` coupled to `μ₁` by
`RepInv`. -/
theorem StepSim.execProgramDist_of_decode (S : StepSim w₁ w₂ p₁ p₂)
    {s₁ : State ι₁ r₁} {s₂ : State ι₂ r₂} {pk₁ : ι₁ → ℕ} {T : ℝ≥0∞}
    {μ₁ : PMF (AddressSpaceStore ι₁)}
    {decode : AddressSpaceStore ι₂ → AddressSpaceStore ι₁}
    {exitInv : AddressSpaceStore ι₂ → Prop}
    (hrel : S.Rel s₁ s₂) (h : ExecProgramDist w₁ p₁ s₁ pk₁ (T + 1) μ₁) (hok : S.peakOk pk₁)
    (hdec : ∀ st₁ ∈ μ₁.support, ∀ st₂, S.ExitRel st₁ st₂ → decode st₂ = st₁ ∧ exitInv st₂) :
    ∃ μ₂ : PMF (AddressSpaceStore ι₂),
      ExecProgramDist w₂ p₂ s₂ (S.peakMap pk₁) (S.expFactor * T + (S.cHalt : ℝ≥0∞)) μ₂ ∧
      RepInv μ₂ μ₁ decode exitInv := by
  let fibSet (st₁ : AddressSpaceStore ι₁) : Set (AddressSpaceStore ι₂) :=
    {st₂ | decode st₂ = st₁ ∧ exitInv st₂}
  have hfib_le (st₁ : AddressSpaceStore ι₁) :
      μ₁ st₁ ≤ ⨆ N, (evalRand w₂ p₂ N s₂).toOuterMeasure (Outcome.haltedIn (fibSet st₁)) := by
    by_cases hmem : st₁ ∈ μ₁.support
    · refine (h.halted_le st₁).trans ((iSup_le fun t => le_iSup_of_le t ?_).trans
        (S.haltedIn_iSup_le hrel (fun t _ hc => h.peakLe t _ hc) hok (E₁ := {st₁})
          fun _ ha b hex => hdec st₁ hmem b (Set.mem_singleton_iff.mp ha ▸ hex)))
      rw [toOuterMeasure_haltedIn, tsum_eq_single st₁ (fun b hb => by simp [hb])]
      simp
    · simp [(PMF.apply_eq_zero_iff μ₁ st₁).mpr hmem]
  obtain ⟨hall, hfib_eq⟩ := iSup_disjoint_fiber_eq μ₁ (fun N => evalRand w₂ p₂ N s₂)
    (fun st₁ => Outcome.haltedIn (fibSet st₁)) (Outcome.haltedIn {st₂ | exitInv st₂})
    (fun st₁ => evalRand_haltedIn_mono w₂ p₂ s₂ _)
    (fun _ _ ⟨st₂, hst₂, heq⟩ => ⟨st₂, hst₂.2, heq⟩)
    (fun _ _ hne => Set.disjoint_left.mpr fun _ ⟨a, ha, h1⟩ ⟨b, hb, h2⟩ => by
      cases h1.symm.trans h2
      exact hne (ha.1.symm.trans hb.1))
    hfib_le
  let f₂ : AddressSpaceStore ι₂ → ℝ≥0∞ := fun st₂ => ⨆ N, evalRand w₂ p₂ N s₂ (.halt st₂)
  have hsum : (∑' st₂, f₂ st₂) = 1 := by
    have huniv : (⨆ N, (evalRand w₂ p₂ N s₂).toOuterMeasure (Outcome.haltedIn Set.univ)) = 1 :=
      le_antisymm (iSup_le fun _ => toOuterMeasure_le_one _ _)
        (hall ▸ iSup_mono fun N => (evalRand w₂ p₂ N s₂).toOuterMeasure.mono
          fun _ ⟨st, _, heq⟩ => ⟨st, trivial, heq⟩)
    simpa [f₂, iSup_toOuterMeasure_haltedIn] using huniv
  let μ₂ : PMF (AddressSpaceStore ι₂) := ⟨f₂, hsum ▸ CompleteLattice.summable.hasSum⟩
  have hinv : ∀ st₂ ∈ μ₂.support, exitInv st₂ := by
    intro st₂ hst₂
    have hne : f₂ st₂ ≠ 0 := (PMF.mem_support_iff μ₂ st₂).mp hst₂
    obtain ⟨N, hN⟩ : ∃ N, evalRand w₂ p₂ N s₂ (.halt st₂) ≠ 0 := by
      by_contra hall0
      push Not at hall0
      exact hne (by simp [f₂, hall0])
    exact mem_of_iSup_haltedIn_eq_one hall ((PMF.mem_support_iff _ _).mpr hN)
  refine ⟨μ₂, ⟨S.peakFrontierLe hrel h.peakLe hok,
    S.expectedTime_le_of_add_one hrel (fun t _ hc => h.peakLe t _ hc) hok h.expectedTime_le,
    fun _ => le_rfl⟩, ?_, hinv⟩
  ext st₁
  rw [← hfib_eq st₁, iSup_toOuterMeasure_haltedIn, PMF.map_apply]
  refine tsum_congr fun st₂ => ?_
  classical
  change (if st₁ = decode st₂ then f₂ st₂ else 0) = (fibSet st₁).indicator f₂ st₂
  by_cases h0 : f₂ st₂ = 0
  · simp [Set.indicator, h0]
  · have hi : exitInv st₂ := hinv st₂ ((PMF.mem_support_iff μ₂ st₂).mpr h0)
    by_cases hd : st₁ = decode st₂
    · simp [fibSet, hd, hi]
    · simp [fibSet, hd, Ne.symm hd]

end Transfers

section WrappedRandTransfers

variable {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
  {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ : ℕ}
  {w₁ w₂ : ℕ} {p₁ : Program σ₁ B₁ r₁} {p₂ : Program σ₂ B₂ r₂}

/-- Safety and peak-frontier transfer through a `WrappedSim`. -/
theorem WrappedSim.peakFrontierLe {s₁ : State ι₁ r₁} {s₂₀ : State ι₂ r₂}
    (W : WrappedSim w₁ w₂ p₁ p₂ s₁ s₂₀) {pk₁ : ι₁ → ℕ}
    (hpk : PeakFrontierLe w₁ p₁ s₁ pk₁) (hok : W.sim.peakOk pk₁) :
    PeakFrontierLe w₂ p₂ s₂₀ (W.pkPre ⊔ W.sim.peakMap pk₁) := by
  obtain ⟨_, _, _, hdr, hrel⟩ := W.prologue
  exact detReach_peakFrontierLe (hdr.mono_peak le_sup_left)
    ((W.sim.peakFrontierLe hrel hpk hok).mono fun t => le_sup_right (a := W.pkPre t))

private theorem WrappedSim.expectedTime_add_le {s₁ : State ι₁ r₁} {s₂₀ : State ι₂ r₂}
    (W : WrappedSim w₁ w₂ p₁ p₂ s₁ s₂₀) {pk₁ : ι₁ → ℕ}
    (hpk : ∀ t s', Outcome.next s' ∈ (evalRand w₁ p₁ t s₁).support → frontierOf s' ≤ pk₁)
    (hok : W.sim.peakOk pk₁) :
    expectedTime w₂ p₂ s₂₀ + W.sim.expFactor ≤
      (W.cPre : ℝ≥0∞) + W.sim.expFactor * expectedTime w₁ p₁ s₁ + (W.sim.cHalt : ℝ≥0∞) := by
  obtain ⟨s₂, k, hk, hdr, hrel⟩ := W.prologue
  calc expectedTime w₂ p₂ s₂₀ + W.sim.expFactor
      ≤ (k : ℝ≥0∞) + (expectedTime w₂ p₂ s₂ + W.sim.expFactor) := by
        rw [← add_assoc]
        exact add_le_add (detReach_expectedTime_le hdr) le_rfl
    _ ≤ (W.cPre : ℝ≥0∞) + (W.sim.expFactor * expectedTime w₁ p₁ s₁ + W.sim.cHalt) :=
        add_le_add (Nat.cast_le.mpr hk) (W.sim.expectedTime_add_le hrel hpk hok)
    _ = _ := (add_assoc _ _ _).symm

/-- Expected running-time transfer through a `WrappedSim` from a `T + 1` source bound. -/
theorem WrappedSim.expectedTime_le_of_add_one {s₁ : State ι₁ r₁} {s₂₀ : State ι₂ r₂}
    (W : WrappedSim w₁ w₂ p₁ p₂ s₁ s₂₀) {pk₁ : ι₁ → ℕ} {T : ℝ≥0∞}
    (hpk : ∀ t s', Outcome.next s' ∈ (evalRand w₁ p₁ t s₁).support → frontierOf s' ≤ pk₁)
    (hok : W.sim.peakOk pk₁)
    (hT : expectedTime w₁ p₁ s₁ ≤ T + 1) :
    expectedTime w₂ p₂ s₂₀ ≤
      (W.cPre : ℝ≥0∞) + W.sim.expFactor * T + (W.sim.cHalt : ℝ≥0∞) := by
  obtain ⟨_, k, hk, hdr, hrel⟩ := W.prologue
  calc expectedTime w₂ p₂ s₂₀
      ≤ (k : ℝ≥0∞) + expectedTime w₂ p₂ _ := detReach_expectedTime_le hdr
    _ ≤ (W.cPre : ℝ≥0∞) + (W.sim.expFactor * T + W.sim.cHalt) :=
        add_le_add (Nat.cast_le.mpr hk) (W.sim.expectedTime_le_of_add_one hrel hpk hok hT)
    _ = _ := (add_assoc _ _ _).symm

/-- Exact limiting-distribution transfer through a `WrappedSim` along a deterministic decoder
(assumed only on `μ₁.support`). -/
theorem WrappedSim.execProgramDist_of_decode {s₁ : State ι₁ r₁} {s₂₀ : State ι₂ r₂}
    (W : WrappedSim w₁ w₂ p₁ p₂ s₁ s₂₀) {pk₁ : ι₁ → ℕ} {T : ℝ≥0∞}
    {μ₁ : PMF (AddressSpaceStore ι₁)}
    {decode : AddressSpaceStore ι₂ → AddressSpaceStore ι₁}
    {exitInv : AddressSpaceStore ι₂ → Prop}
    (h : ExecProgramDist w₁ p₁ s₁ pk₁ (T + 1) μ₁) (hok : W.sim.peakOk pk₁)
    (hdec : ∀ st₁ ∈ μ₁.support, ∀ st₂, W.sim.ExitRel st₁ st₂ → decode st₂ = st₁ ∧ exitInv st₂) :
    ∃ μ₂ : PMF (AddressSpaceStore ι₂),
      ExecProgramDist w₂ p₂ s₂₀ (W.pkPre ⊔ W.sim.peakMap pk₁)
        ((W.cPre : ℝ≥0∞) + W.sim.expFactor * T + (W.sim.cHalt : ℝ≥0∞)) μ₂ ∧
      RepInv μ₂ μ₁ decode exitInv := by
  obtain ⟨s₂, k, _, hdr, hrel⟩ := W.prologue
  obtain ⟨μ₂, hexec, hrep⟩ := W.sim.execProgramDist_of_decode hrel h hok hdec
  refine ⟨μ₂, ⟨W.peakFrontierLe h.peakLe hok,
    W.expectedTime_le_of_add_one (fun t _ hc => h.peakLe t _ hc) hok h.expectedTime_le,
    fun st₂ => ?_⟩, hrep⟩
  exact (hexec.halted_le st₂).trans (iSup_le fun t => le_iSup_of_le (k + t)
    (by rw [hdr.evalRand_add]))

/-- Transport `Program.SolvesRandAt` across a per-input family of `WrappedSim` witnesses, using a
subtraction-free expected-time side condition valid at `⊤`. -/
theorem WrappedSim.solvesRandAt {spec₁ : ProblemSpec σ₁} {spec₂ : ProblemSpec σ₂}
    {time₁ : AddressSpaceStore ι₁ → ℝ≥0∞} {time₂ : AddressSpaceStore ι₂ → ℝ≥0∞}
    (h : p₁.SolvesRandAt w₁ spec₁ time₁)
    (hinit : ∀ st₂, st₂.Bounded → spec₂.pre st₂ →
      ∃ (st₁ : AddressSpaceStore ι₁) (W : WrappedSim w₁ w₂ p₁ p₂ (.init st₁) (.init st₂))
        (pk₁ : ι₁ → ℕ),
        st₁.Bounded ∧ spec₁.pre st₁ ∧
        PeakFrontierLe w₁ p₁ (.init st₁) pk₁ ∧ W.sim.peakOk pk₁ ∧
        (W.cPre : ℝ≥0∞) + W.sim.expFactor * time₁ st₁ + (W.sim.cHalt : ℝ≥0∞) ≤
          time₂ st₂ + W.sim.expFactor ∧
        ∀ fin₁ fin₂, spec₁.post st₁ fin₁ → W.sim.ExitRel fin₁ fin₂ → spec₂.post st₂ fin₂) :
    p₂.SolvesRandAt w₂ spec₂ time₂ := by
  intro st₂ hb₂ hpre₂
  obtain ⟨st₁, W, pk₁, hb₁, hpre₁, hpk, hok, htime, hpost⟩ := hinit st₂ hb₂ hpre₂
  obtain ⟨ht₁, has₁, hp₁⟩ := h st₁ hb₁ hpre₁
  obtain ⟨s₂, k, _, hdr, hrel⟩ := W.prologue
  have ht₂ : expectedTime w₂ p₂ (.init st₂) ≤ time₂ st₂ := by
    refine (ENNReal.add_le_add_iff_right W.sim.expFactor_ne_top).mp ?_
    exact (W.expectedTime_add_le (fun t _ hc => hpk t _ hc) hok).trans
      ((add_le_add (add_le_add le_rfl (mul_le_mul_right ht₁ _)) le_rfl).trans htime)
  let E₁ : Set (AddressSpaceStore ι₁) := {fin₁ | spec₁.post st₁ fin₁}
  let E₂ : Set (AddressSpaceStore ι₂) := {fin₂ | spec₂.post st₂ fin₂}
  have hE₁ : (⨆ t, (evalRand w₁ p₁ t (.init st₁)).toOuterMeasure (Outcome.haltedIn E₁)) = 1 := by
    rw [← has₁]
    refine iSup_congr fun t => ?_
    rw [← Outcome.haltedIn_univ, toOuterMeasure_haltedIn, toOuterMeasure_haltedIn]
    refine tsum_congr fun fin₁ => ?_
    by_cases h0 : evalRand w₁ p₁ t (.init st₁) (.halt fin₁) = 0
    · simp [h0]
    · have hm : fin₁ ∈ E₁ := hp₁ t fin₁ ((PMF.mem_support_iff _ _).mpr h0)
      simp [hm]
  have hE₂ : (⨆ N, (evalRand w₂ p₂ N (.init st₂)).toOuterMeasure (Outcome.haltedIn E₂)) = 1 := by
    refine le_antisymm (iSup_le fun _ => toOuterMeasure_le_one _ _) ?_
    rw [← hE₁]
    refine (W.sim.haltedIn_iSup_le (E₂ := E₂) hrel (fun t _ hc => hpk t _ hc) hok
      fun a ha b hex => hpost a b ha hex).trans ?_
    exact iSup_le fun N => le_iSup_of_le (k + N) (by rw [hdr.evalRand_add])
  refine ⟨ht₂, le_antisymm (iSup_le fun _ => toOuterMeasure_le_one _ _) ?_,
    fun _ _ hfin => mem_of_iSup_haltedIn_eq_one hE₂ hfin⟩
  exact hE₂ ▸ iSup_mono fun N => (evalRand w₂ p₂ N (.init st₂)).toOuterMeasure.mono
    fun _ ⟨st, _, heq⟩ => ⟨st, heq⟩

end WrappedRandTransfers

/-! ## Joint time-and-output tail bounds -/

section TailHelpers

variable {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}

private theorem ReachTree.toOuterMeasure_le {β : Type*} {w : ℕ} {p : Program σ B r} {pk : ι → ℕ}
    {s : State ι r} {γ : PMF (ReachExit ι r β)}
    (h : ReachTree w p pk s γ) (N : ℕ) (E : Set (Outcome ι r)) :
    (evalRand w p N s).toOuterMeasure E ≤
      ∑' z, γ z *
        if z.steps ≤ N then (evalRand w p (N - z.steps) z.state).toOuterMeasure E else 1 := by
  refine (ENNReal.add_le_add_iff_right
    (toOuterMeasure_ne_top (evalRand w p N s) Eᶜ)).mp ?_
  rw [toOuterMeasure_add_compl_ennreal]
  calc (1 : ℝ≥0∞) = ∑' z, γ z * 1 := (tsum_mul_const γ 1).symm
    _ = (∑' z, γ z *
          if z.steps ≤ N then (evalRand w p (N - z.steps) z.state).toOuterMeasure E else 1) +
        ∑' z, γ z *
          if z.steps ≤ N then (evalRand w p (N - z.steps) z.state).toOuterMeasure Eᶜ else 0 := by
        rw [← tsum_add]
        refine tsum_congr fun z => ?_
        rw [← mul_add]
        split_ifs <;> simp [toOuterMeasure_add_compl_ennreal]
    _ ≤ _ := add_le_add le_rfl (h.le_toOuterMeasure N Eᶜ)

private theorem round_bad_le {α : Type*} {w c N : ℕ} {p : Program σ B r} {u : State ι r}
    {pk : ι → ℕ} {q_u v₀ : ℝ≥0∞} {μ : PMF α} {γ : PMF (ReachExit ι r (Option α))}
    {E : Set (AddressSpaceStore ι)} {f : α → ℝ≥0∞}
    (hrt : ReachTree w p pk u γ) (hnone : (γ.map ReachExit.tag) none = q_u)
    (hsome : ∀ a, (γ.map ReachExit.tag) (some a) = (1 - q_u) * μ a) (hcN : c ≤ N)
    (hsupp : ∀ z ∈ γ.support, z.steps ≤ c ∧
      (evalRand w p (N - z.steps) z.state).toOuterMeasure (Outcome.haltedIn E)ᶜ ≤
        z.tag.elim v₀ f) :
    (evalRand w p N u).toOuterMeasure (Outcome.haltedIn E)ᶜ ≤
      q_u * v₀ + (1 - q_u) * ∑' a, μ a * f a := by
  refine (hrt.toOuterMeasure_le N (Outcome.haltedIn E)ᶜ).trans
    ((tsum_mul_mono_support γ (g := fun z => z.tag.elim v₀ f) fun z hz => ?_).trans_eq
      (tsum_geom_tag hnone hsome v₀ f))
  obtain ⟨hzc, hzb⟩ := hsupp z hz
  rwa [ite_eq_left (hzc.trans hcN)]

private theorem bad_eq_one_of_fault {w T : ℕ} {p : Program σ B r} {s : State ι r}
    {E : Set (AddressSpaceStore ι)} (hf : stepRand w p (.next s) = pure .fault) :
    (evalRand w p (T + 1) s).toOuterMeasure (Outcome.haltedIn E)ᶜ = 1 := by
  simp [evalRand, runRand, hf, PMF.toOuterMeasure_pure_apply, Outcome.haltedIn]

private theorem mgf_round_le {q q_u lam : ℝ≥0∞} (hqu : q_u ≤ q) (hq : q < 1)
    (h1 : 1 ≤ lam) (htop : lam ≠ ⊤) (hql : q * lam < 1) (T m : ℕ) :
    q_u * (((1 - q) / (1 - q * lam)) ^ (T + 1) / lam ^ m) +
      (1 - q_u) * (((1 - q) / (1 - q * lam)) ^ T / lam ^ (m + 1)) ≤
      ((1 - q) / (1 - q * lam)) ^ (T + 1) / lam ^ (m + 1) := by
  have hqt : q ≠ ⊤ := hq.ne_top
  have hqut : q_u ≠ ⊤ := (hqu.trans_lt hq).ne_top
  have hd0 : 1 - q * lam ≠ 0 := (tsub_pos_of_lt hql).ne'
  have hlam0 : lam ≠ 0 := (zero_lt_one.trans_le h1).ne'
  have hqu1 : q_u ≤ 1 := hqu.trans hq.le
  have hq1 : q ≤ 1 := hq.le
  have hql1 : q * lam ≤ 1 := hql.le
  ennreal_to_real at hqu hq h1 hql ⊢
  set ρ : ℝ := (1 - q.toReal) / (1 - q.toReal * lam.toReal)
  have hcoef : q_u.toReal * ρ + (1 - q_u.toReal) / lam.toReal ≤ ρ / lam.toReal := by
    rw [show ρ = (1 - q.toReal) / (1 - q.toReal * lam.toReal) from rfl]
    field_simp [show (0 : ℝ) < 1 - q.toReal * lam.toReal by linarith,
      show (0 : ℝ) < lam.toReal by linarith]
    nlinarith
  have hbase : 0 ≤ ρ ^ T / lam.toReal ^ m :=
    div_nonneg (pow_nonneg (div_nonneg (by linarith) (by linarith)) T) (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hcoef hbase
  rw [pow_succ ρ, pow_succ lam.toReal]
  linarith [show q_u.toReal * (ρ ^ T * ρ / lam.toReal ^ m) +
      (1 - q_u.toReal) * (ρ ^ T / (lam.toReal ^ m * lam.toReal)) =
      (q_u.toReal * ρ + (1 - q_u.toReal) / lam.toReal) * (ρ ^ T / lam.toReal ^ m) by ring,
    show ρ / lam.toReal * (ρ ^ T / lam.toReal ^ m) =
      ρ ^ T * ρ / (lam.toReal ^ m * lam.toReal) by ring]

end TailHelpers

section TailBounds

variable {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
  {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ : ℕ}
  {w₁ w₂ : ℕ} {p₁ : Program σ₁ B₁ r₁} {p₂ : Program σ₂ B₂ r₂}
  {s₁ : State ι₁ r₁} {s₂ s₂₀ : State ι₂ r₂} {pk₁ : ι₁ → ℕ}
  {E₁ : Set (AddressSpaceStore ι₁)} {E₂ : Set (AddressSpaceStore ι₂)}

private theorem tail_halt_le (S : StepSim w₁ w₂ p₁ p₂) {fin₁ : AddressSpaceStore ι₁} {T N : ℕ}
    (hrel : S.Rel s₁ s₂) (hh : step w₁ p₁ s₁ = .halt fin₁)
    (hsr : stepRand w₁ p₁ (.next s₁) = pure (.halt fin₁))
    (hok : S.peakOk (frontierOf s₁)) (hN : S.cHalt ≤ N)
    (hE : ∀ st₁ ∈ E₁, ∀ st₂, S.ExitRel st₁ st₂ → st₂ ∈ E₂) :
    (evalRand w₂ p₂ N s₂).toOuterMeasure (Outcome.haltedIn E₂)ᶜ ≤
      (evalRand w₁ p₁ (T + 1) s₁).toOuterMeasure (Outcome.haltedIn E₁)ᶜ := by
  by_cases hfin : fin₁ ∈ E₁
  · obtain ⟨fin₂, hhp, hex⟩ := S.halt_step hrel hh hok
    have hm : (Outcome.halt fin₂ : Outcome ι₂ r₂) ∈ Outcome.haltedIn E₂ :=
      ⟨fin₂, hE fin₁ hfin fin₂ hex, rfl⟩
    simp [haltsPeak_evalRand_eq hhp hN, PMF.toOuterMeasure_pure_apply, hm]
  · have hnot : (Outcome.halt fin₁ : Outcome ι₁ r₁) ∈ (Outcome.haltedIn E₁)ᶜ :=
      fun ⟨_, hst, heq⟩ => hfin (Outcome.halt.inj heq ▸ hst)
    have h1 : (evalRand w₁ p₁ (T + 1) s₁).toOuterMeasure (Outcome.haltedIn E₁)ᶜ = 1 := by
      simp [evalRand, runRand, hsr, PMF.toOuterMeasure_pure_apply, hnot]
    exact h1.symm ▸ toOuterMeasure_le_one _ _

private theorem tail_zero_le (S : StepSim w₁ w₂ p₁ p₂) {N : ℕ}
    (hrel : S.Rel s₁ s₂) (hok : S.peakOk (frontierOf s₁)) (hN : S.cHalt ≤ N)
    (hE : ∀ st₁ ∈ E₁, ∀ st₂, S.ExitRel st₁ st₂ → st₂ ∈ E₂) :
    (evalRand w₂ p₂ N s₂).toOuterMeasure (Outcome.haltedIn E₂)ᶜ ≤
      (evalRand w₁ p₁ 1 s₁).toOuterMeasure (Outcome.haltedIn E₁)ᶜ := by
  rcases stepRand_next_cases w₁ p₁ s₁ with hf | ⟨fin₁, hh, hsr⟩ | ⟨s₁', _, hsr⟩ |
      ⟨dst, src, hpc, hfit⟩
  · exact (bad_eq_one_of_fault hf).symm ▸ toOuterMeasure_le_one _ _
  · exact tail_halt_le S hrel hh hsr hok hN hE
  · have h1 : (evalRand w₁ p₁ 1 s₁).toOuterMeasure (Outcome.haltedIn E₁)ᶜ = 1 := by
      simp [evalRand, runRand, hsr, PMF.toOuterMeasure_pure_apply, Outcome.haltedIn]
    exact h1.symm ▸ toOuterMeasure_le_one _ _
  · have h1 : (evalRand w₁ p₁ 1 s₁).toOuterMeasure (Outcome.haltedIn E₁)ᶜ = 1 := by
      rw [toOuterMeasure_evalRand_succ_rand hpc hfit]
      simp only [evalRand, runRand, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply,
        Outcome.haltedIn, Set.mem_compl_iff, Set.mem_ofPred_eq, reduceCtorEq, and_false,
        exists_false, not_false_eq_true, ↓reduceIte, tsum_mul_const]
    exact h1.symm ▸ toOuterMeasure_le_one _ _

private theorem tail_succ_step (S : StepSim w₁ w₂ p₁ p₂) {T M N : ℕ} {err : ℝ≥0∞}
    (hrel : S.Rel s₁ s₂)
    (hpk : ∀ t ≤ T + 1, ∀ u, Outcome.next u ∈ (evalRand w₁ p₁ t s₁).support → frontierOf u ≤ pk₁)
    (hok : S.peakOk pk₁) (hE : ∀ st₁ ∈ E₁, ∀ st₂, S.ExitRel st₁ st₂ → st₂ ∈ E₂)
    (hN : S.c + M ≤ N) (hM : S.cHalt ≤ M)
    (hdet : ∀ s₁' s₂', step w₁ p₁ s₁ = .next s₁' → S.Rel s₁' s₂' →
      (∀ t ≤ T, ∀ u, Outcome.next u ∈ (evalRand w₁ p₁ t s₁').support → frontierOf u ≤ pk₁) →
      (evalRand w₂ p₂ M s₂').toOuterMeasure (Outcome.haltedIn E₂)ᶜ ≤
        (evalRand w₁ p₁ (T + 1) s₁').toOuterMeasure (Outcome.haltedIn E₁)ᶜ + err)
    (hrand : ∀ dst src, p₁[s₁.pc]? = some (.rand dst src) → Fits w₁ (s₁.data.regs src) →
      frontierOf s₁ ≤ pk₁ →
      (evalRand w₂ p₂ N s₂).toOuterMeasure (Outcome.haltedIn E₂)ᶜ ≤
        (evalRand w₁ p₁ (T + 2) s₁).toOuterMeasure (Outcome.haltedIn E₁)ᶜ + err) :
    (evalRand w₂ p₂ N s₂).toOuterMeasure (Outcome.haltedIn E₂)ᶜ ≤
      (evalRand w₁ p₁ (T + 2) s₁).toOuterMeasure (Outcome.haltedIn E₁)ᶜ + err := by
  have hfr₁ := hpk 0 (Nat.zero_le _) s₁ (mem_evalRand_zero w₁ p₁ s₁)
  rcases stepRand_next_cases w₁ p₁ s₁ with hf | ⟨fin₁, hh, hsr⟩ | ⟨s₁', hs, hsr⟩ |
      ⟨dst, src, hpc, hfit⟩
  · exact ((bad_eq_one_of_fault hf).symm ▸ toOuterMeasure_le_one _ _).trans le_self_add
  · exact (tail_halt_le S hrel hh hsr (S.peakOk_anti hfr₁ hok) (by omega) hE).trans le_self_add
  · have hpk' : ∀ t ≤ T, ∀ u, Outcome.next u ∈ (evalRand w₁ p₁ t s₁').support →
        frontierOf u ≤ pk₁ :=
      fun t ht u hu => hpk (t + 1) (Nat.succ_le_succ ht) u (mem_evalRand_succ (by simp [hsr]) hu)
    have hsup := sup_le hfr₁ (hpk' 0 (Nat.zero_le _) s₁' (mem_evalRand_zero w₁ p₁ s₁'))
    obtain ⟨s₂', k, _, hk, hdr, hrel'⟩ := S.det_step hrel hs (S.peakOk_anti hsup hok)
    refine (evalRand_haltedIn_compl_anti w₂ p₂ s₂ E₂ (a := k + M) (by omega)).trans ?_
    dsimp only
    rw [hdr.evalRand_add]
    simpa [evalRand, runRand, hsr] using hdet s₁' s₂' hs hrel' hpk'
  · exact hrand dst src hpc hfit hfr₁

/-- First-try joint time-and-output tail bound, sensitive to `expectedRandsWithin`. Only reachable
`.next` source states within `T` steps must satisfy `frontierOf ≤ pk₁`. -/
theorem StepSim.tail_firstTry (S : StepSim w₁ w₂ p₁ p₂) (T : ℕ) (hrel : S.Rel s₁ s₂)
    (hpk : ∀ t ≤ T, ∀ s', Outcome.next s' ∈ (evalRand w₁ p₁ t s₁).support → frontierOf s' ≤ pk₁)
    (hok : S.peakOk pk₁) (hE : ∀ st₁ ∈ E₁, ∀ st₂, S.ExitRel st₁ st₂ → st₂ ∈ E₂) :
    (evalRand w₂ p₂ (S.c * T + S.cHalt) s₂).toOuterMeasure (Outcome.haltedIn E₂)ᶜ ≤
      (evalRand w₁ p₁ (T + 1) s₁).toOuterMeasure (Outcome.haltedIn E₁)ᶜ +
        S.q * expectedRandsWithin w₁ p₁ T s₁ := by
  induction T generalizing s₁ s₂ with
  | zero =>
    exact (tail_zero_le S hrel (S.peakOk_anti (hpk 0 le_rfl s₁ (mem_evalRand_zero _ _ _)) hok)
      (by omega) hE).trans le_self_add
  | succ T ih =>
    have hmul : S.c * (T + 1) = S.c * T + S.c := Nat.mul_succ _ _
    refine tail_succ_step S (M := S.c * T + S.cHalt) hrel hpk hok hE (by omega) (by omega)
      (fun _ _ hs hr' hp' => by
        rw [expectedRandsWithin_succ_of_next hs]
        exact ih hr' hp') fun dst src hpc hfit hfr₁ => ?_
    obtain ⟨_, hs₂, hround⟩ := S.rand_step hrel hpc hfit (S.peakOk_anti hfr₁ hok)
    obtain ⟨q_u, γ, hqu, hrt, hsupp, hnone, hsome⟩ := hround s₂ hs₂
    let nxt (j : Fin (s₁.data.regs src + 1)) : State ι₁ r₁ := ⟨s₁.pc + 1, s₁.data.set dst j.val⟩
    let f (j : Fin (s₁.data.regs src + 1)) : ℝ≥0∞ :=
      (evalRand w₁ p₁ (T + 1) (nxt j)).toOuterMeasure (Outcome.haltedIn E₁)ᶜ +
        S.q * expectedRandsWithin w₁ p₁ T (nxt j)
    refine (round_bad_le (c := S.c) (v₀ := 1) (f := f) hrt hnone hsome (by omega)
      fun z hz => ?_).trans ?_
    · obtain ⟨_, hzc, htag⟩ := hsupp z hz
      refine ⟨hzc, ?_⟩
      cases ht : z.tag with
      | none => exact toOuterMeasure_le_one _ _
      | some j =>
        exact (evalRand_haltedIn_compl_anti w₂ p₂ z.state E₂
            (a := S.c * T + S.cHalt) (by omega)).trans
          (ih (by simpa [ht] using htag) fun t ht' u hu => hpk (t + 1) (Nat.succ_le_succ ht') u
            (mem_evalRand_succ (mem_eval_stepRand_rand hpc hfit j) hu))
    · have hfsum : (∑' j, (ProbComp.unifFin (s₁.data.regs src)).eval j * f j) =
          (evalRand w₁ p₁ (T + 2) s₁).toOuterMeasure (Outcome.haltedIn E₁)ᶜ +
            S.q * ∑' j, (ProbComp.unifFin (s₁.data.regs src)).eval j *
              expectedRandsWithin w₁ p₁ T (nxt j) := by
        simp only [f, mul_add, tsum_add, mul_left_comm _ S.q, ENNReal.tsum_mul_left,
          ← toOuterMeasure_evalRand_succ_rand hpc hfit, nxt]
      rw [mul_one, hfsum, expectedRandsWithin_succ_of_rand hpc hfit]
      exact (add_le_add hqu (mul_le_mul_left tsub_le_self _)).trans_eq
        (by rw [one_mul, mul_add, mul_one, add_left_comm])

private theorem tail_le_of_q_zero (S : StepSim w₁ w₂ p₁ p₂) (hq : S.q = 0) (T r : ℕ)
    (hrel : S.Rel s₁ s₂)
    (hpk : ∀ t ≤ T, ∀ s', Outcome.next s' ∈ (evalRand w₁ p₁ t s₁).support → frontierOf s' ≤ pk₁)
    (hok : S.peakOk pk₁) (hE : ∀ st₁ ∈ E₁, ∀ st₂, S.ExitRel st₁ st₂ → st₂ ∈ E₂) :
    (evalRand w₂ p₂ (S.c * (T + r) + S.cHalt) s₂).toOuterMeasure (Outcome.haltedIn E₂)ᶜ ≤
      (evalRand w₁ p₁ (T + 1) s₁).toOuterMeasure (Outcome.haltedIn E₁)ᶜ := by
  refine (evalRand_haltedIn_compl_anti w₂ p₂ s₂ E₂
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_right T r)) _)).trans ?_
  simpa [hq] using S.tail_firstTry T hrel hpk hok hE

/-- Moment-generating-function joint time-and-output tail bound for any `StepSim`, any retry slack
`r : ℕ`, and any `1 ≤ lam` with `S.q * lam < 1`. -/
theorem StepSim.tail_mgf (S : StepSim w₁ w₂ p₁ p₂) (T r : ℕ) {lam : ℝ≥0∞}
    (h1 : 1 ≤ lam) (hql : S.q * lam < 1) (hrel : S.Rel s₁ s₂)
    (hpk : ∀ t ≤ T, ∀ s', Outcome.next s' ∈ (evalRand w₁ p₁ t s₁).support → frontierOf s' ≤ pk₁)
    (hok : S.peakOk pk₁) (hE : ∀ st₁ ∈ E₁, ∀ st₂, S.ExitRel st₁ st₂ → st₂ ∈ E₂) :
    (evalRand w₂ p₂ (S.c * (T + r) + S.cHalt) s₂).toOuterMeasure (Outcome.haltedIn E₂)ᶜ ≤
      (evalRand w₁ p₁ (T + 1) s₁).toOuterMeasure (Outcome.haltedIn E₁)ᶜ +
        ((1 - S.q) / (1 - S.q * lam)) ^ T / lam ^ (r + 1) := by
  by_cases hq0 : S.q = 0
  · exact (tail_le_of_q_zero S hq0 T r hrel hpk hok hE).trans le_self_add
  have htop : lam ≠ ⊤ := fun ht => by simp [ht, hq0] at hql
  set ρ : ℝ≥0∞ := (1 - S.q) / (1 - S.q * lam)
  have hρ1 : 1 ≤ ρ := (ENNReal.le_div_iff_mul_le (Or.inl (tsub_pos_of_lt hql).ne')
    (Or.inl (by finiteness))).mpr ((one_mul _).trans_le
      (tsub_le_tsub_left (by simpa using mul_le_mul_right h1 S.q) 1))
  induction T generalizing r s₁ s₂ with
  | zero =>
    exact (tail_zero_le S hrel (S.peakOk_anti (hpk 0 le_rfl s₁ (mem_evalRand_zero _ _ _)) hok)
      (by omega) hE).trans le_self_add
  | succ T ihT =>
    have hmul (m : ℕ) : S.c * (T + 1 + m) = S.c * (T + m) + S.c := by
      rw [Nat.add_right_comm, Nat.mul_succ]
    have hmr := hmul r
    refine tail_succ_step S (M := S.c * (T + r) + S.cHalt) hrel hpk hok hE (by omega) (by omega)
      (fun _ _ _ hr' hp' => (ihT r hr' hp').trans (add_le_add le_rfl
        (ENNReal.div_le_div_right (pow_le_pow_right₀ hρ1 (Nat.le_succ T)) _)))
      fun dst src hpc hfit hfr₁ => ?_
    obtain ⟨I, hs₂, hround⟩ := S.rand_step hrel hpc hfit (S.peakOk_anti hfr₁ hok)
    let nxt (j : Fin (s₁.data.regs src + 1)) : State ι₁ r₁ := ⟨s₁.pc + 1, s₁.data.set dst j.val⟩
    set B₁ : ℝ≥0∞ := (evalRand w₁ p₁ (T + 2) s₁).toOuterMeasure (Outcome.haltedIn E₁)ᶜ
    have hbad := (toOuterMeasure_evalRand_succ_rand (t := T + 1) hpc hfit
      (Outcome.haltedIn E₁)ᶜ).symm
    suffices ∀ m u, I u →
        (evalRand w₂ p₂ (S.c * (T + 1 + m) + S.cHalt) u).toOuterMeasure
          (Outcome.haltedIn E₂)ᶜ ≤ B₁ + ρ ^ (T + 1) / lam ^ (m + 1) from this r s₂ hs₂
    intro m
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      intro u hu
      obtain ⟨q_u, γ, hqu, hrt, hsupp, hnone, hsome⟩ := hround u hu
      have hmm := hmul m
      refine (round_bad_le (c := S.c) (v₀ := B₁ + ρ ^ (T + 1) / lam ^ m)
        (f := fun j => (evalRand w₁ p₁ (T + 1) (nxt j)).toOuterMeasure (Outcome.haltedIn E₁)ᶜ +
          ρ ^ T / lam ^ (m + 1)) hrt hnone hsome (by omega) fun z hz => ?_).trans ?_
      · obtain ⟨_, hzc, htag⟩ := hsupp z hz
        refine ⟨hzc, (evalRand_haltedIn_compl_anti w₂ p₂ z.state E₂
          (a := S.c * (T + m) + S.cHalt) (by omega)).trans ?_⟩
        cases ht : z.tag with
        | none =>
          cases m with
          | zero =>
            exact (toOuterMeasure_le_one _ _).trans
              ((by simpa using one_le_pow₀ hρ1 (n := T + 1) : (1 : ℝ≥0∞) ≤ _).trans le_add_self)
          | succ m' =>
            rw [show T + (m' + 1) = T + 1 + m' by omega]
            exact ihm m' (Nat.lt_succ_self m') z.state (by simpa [ht] using htag)
        | some j =>
          exact ihT m (by simpa [ht] using htag) fun t ht' v hv =>
            hpk (t + 1) (Nat.succ_le_succ ht') v
              (mem_evalRand_succ (mem_eval_stepRand_rand hpc hfit j) hv)
      · simp only [nxt, mul_add, tsum_add, hbad, tsum_mul_const]
        rw [add_add_add_comm, ← add_mul, add_tsub_cancel_of_le (hqu.trans S.q_lt_one.le), one_mul]
        exact add_le_add le_rfl (mgf_round_le hqu S.q_lt_one h1 htop hql T m)

/-- Closed-form exponential tail bound valid for every `S.q < 1` (instantiating `tail_mgf` at
`lam = (1 + S.q) / (2 * S.q)` when `S.q ≠ 0`). -/
theorem StepSim.tail_exp (S : StepSim w₁ w₂ p₁ p₂) (T r : ℕ) (hrel : S.Rel s₁ s₂)
    (hpk : ∀ t ≤ T, ∀ s', Outcome.next s' ∈ (evalRand w₁ p₁ t s₁).support → frontierOf s' ≤ pk₁)
    (hok : S.peakOk pk₁) (hE : ∀ st₁ ∈ E₁, ∀ st₂, S.ExitRel st₁ st₂ → st₂ ∈ E₂) :
    (evalRand w₂ p₂ (S.c * (T + r) + S.cHalt) s₂).toOuterMeasure (Outcome.haltedIn E₂)ᶜ ≤
      (evalRand w₁ p₁ (T + 1) s₁).toOuterMeasure (Outcome.haltedIn E₁)ᶜ +
        (2 : ℝ≥0∞) ^ T * (2 * S.q / (1 + S.q)) ^ (r + 1) := by
  by_cases hq0 : S.q = 0
  · exact (tail_le_of_q_zero S hq0 T r hrel hpk hok hE).trans le_self_add
  · have hq := S.q_lt_one
    have hqt : S.q ≠ ⊤ := hq.ne_top
    have hq1 : S.q ≤ 1 := hq.le
    have hqpos : 0 < S.q.toReal := ENNReal.toReal_pos hq0 hqt
    have h2q0 : 2 * S.q ≠ 0 := mul_ne_zero (by norm_num) hq0
    let lam : ℝ≥0∞ := (1 + S.q) / (2 * S.q)
    have hlamr : lam.toReal = (1 + S.q.toReal) / (2 * S.q.toReal) := by
      dsimp only [lam]
      ennreal_to_real
    have h1 : 1 ≤ lam := by
      ennreal_to_real at hq ⊢
      rw [one_le_div (by positivity)]
      linarith
    have hql : S.q * lam < 1 := by
      ennreal_to_real at hq ⊢
      rw [hlamr, mul_div_assoc', div_lt_one (by positivity)]
      nlinarith
    have hql1 : S.q * lam ≤ 1 := hql.le
    have hd0 : 1 - S.q * lam ≠ 0 := (tsub_pos_of_lt hql).ne'
    have hρ : (1 - S.q) / (1 - S.q * lam) = 2 := by
      ennreal_to_real at hql ⊢
      rw [div_eq_iff (by linarith), hlamr]
      field_simp
      ring
    refine (S.tail_mgf T r h1 hql hrel hpk hok hE).trans_eq ?_
    rw [hρ, div_eq_mul_inv, ENNReal.inv_pow,
      ENNReal.inv_div (Or.inl (by finiteness)) (Or.inl h2q0)]

/-- Closed-form exponential tail bound for `S.q ≤ 1 / 2` (taking `r = 2 * T + k` in `tail_exp`). -/
theorem StepSim.tail_of_q_le_half (S : StepSim w₁ w₂ p₁ p₂) (hq : S.q ≤ 1 / 2) (T k : ℕ)
    (hrel : S.Rel s₁ s₂)
    (hpk : ∀ t ≤ T, ∀ s', Outcome.next s' ∈ (evalRand w₁ p₁ t s₁).support → frontierOf s' ≤ pk₁)
    (hok : S.peakOk pk₁) (hE : ∀ st₁ ∈ E₁, ∀ st₂, S.ExitRel st₁ st₂ → st₂ ∈ E₂) :
    (evalRand w₂ p₂ (S.c * (3 * T + k) + S.cHalt) s₂).toOuterMeasure (Outcome.haltedIn E₂)ᶜ ≤
      (evalRand w₁ p₁ (T + 1) s₁).toOuterMeasure (Outcome.haltedIn E₁)ᶜ +
        (2 / 3 : ℝ≥0∞) ^ (k + 1) := by
  have ⟨hbase, h89⟩ : 2 * S.q / (1 + S.q) ≤ 2 / 3 ∧ (2 : ℝ≥0∞) * (2 / 3 : ℝ≥0∞) ^ 2 ≤ 1 := by
    have hqt : S.q ≠ ⊤ := S.q_lt_one.ne_top
    have h1q0 : 1 + S.q ≠ 0 := by simp
    constructor <;> ennreal_to_real at hq ⊢
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · norm_num
  rw [show 3 * T + k = T + (2 * T + k) by omega]
  refine (S.tail_exp T (2 * T + k) hrel hpk hok hE).trans (add_le_add le_rfl ?_)
  calc (2 : ℝ≥0∞) ^ T * (2 * S.q / (1 + S.q)) ^ (2 * T + k + 1)
      ≤ 2 ^ T * (2 / 3 : ℝ≥0∞) ^ (2 * T + (k + 1)) := by
        rw [← add_assoc]
        exact mul_le_mul_right (pow_le_pow_left hbase _) _
    _ = (2 * (2 / 3 : ℝ≥0∞) ^ 2) ^ T * (2 / 3 : ℝ≥0∞) ^ (k + 1) := by
        rw [pow_add, pow_mul, mul_pow, mul_assoc]
    _ ≤ 1 ^ T * (2 / 3 : ℝ≥0∞) ^ (k + 1) := mul_le_mul_left (pow_le_pow_left h89 T) _
    _ = (2 / 3 : ℝ≥0∞) ^ (k + 1) := by rw [one_pow, one_mul]

/-- Closed-form exponential tail bound at horizon `S.c * (2 * T + k) + S.cHalt` with
`T`-independent failure term `(2 * S.q) ^ (k + 1)`, valid for every `S.q < 1` (instantiating
`tail_mgf` at `lam = (2 * S.q)⁻¹` when `0 < 2 * S.q ≤ 1`). The bound is non-trivial whenever
`S.q < 1 / 2`. -/
theorem StepSim.tail_two_mul (S : StepSim w₁ w₂ p₁ p₂) (T k : ℕ)
    (hrel : S.Rel s₁ s₂)
    (hpk : ∀ t ≤ T, ∀ s', Outcome.next s' ∈ (evalRand w₁ p₁ t s₁).support → frontierOf s' ≤ pk₁)
    (hok : S.peakOk pk₁) (hE : ∀ st₁ ∈ E₁, ∀ st₂, S.ExitRel st₁ st₂ → st₂ ∈ E₂) :
    (evalRand w₂ p₂ (S.c * (2 * T + k) + S.cHalt) s₂).toOuterMeasure (Outcome.haltedIn E₂)ᶜ ≤
      (evalRand w₁ p₁ (T + 1) s₁).toOuterMeasure (Outcome.haltedIn E₁)ᶜ +
        (2 * S.q) ^ (k + 1) := by
  by_cases hq0 : S.q = 0
  · rw [show 2 * T + k = T + (T + k) by omega]
    exact (tail_le_of_q_zero S hq0 T (T + k) hrel hpk hok hE).trans le_self_add
  · by_cases hqh : 2 * S.q ≤ 1
    · have hqt : S.q ≠ ⊤ := S.q_lt_one.ne_top
      have hqpos : 0 < S.q.toReal := ENNReal.toReal_pos hq0 hqt
      have h2q0 : 2 * S.q ≠ 0 := mul_ne_zero (by norm_num) hq0
      let lam : ℝ≥0∞ := (2 * S.q)⁻¹
      have h1 : 1 ≤ lam := ENNReal.one_le_inv.mpr hqh
      have hql : S.q * lam = 1 / 2 := by
        dsimp only [lam]
        ennreal_to_real
        field_simp
      have hlt : S.q * lam < 1 := by
        rw [hql]
        ennreal_to_real
        norm_num
      have h4q : (1 - S.q) / (1 - S.q * lam) * (2 * S.q) ≤ 1 := by
        rw [hql, one_div, ENNReal.one_sub_inv_two, div_eq_mul_inv, inv_inv]
        have hq1 : S.q ≤ 1 := S.q_lt_one.le
        ennreal_to_real
        nlinarith [sq_nonneg (2 * S.q.toReal - 1)]
      rw [show 2 * T + k = T + (T + k) by omega]
      refine (S.tail_mgf T (T + k) h1 hlt hrel hpk hok hE).trans (add_le_add le_rfl ?_)
      rw [div_eq_mul_inv, ENNReal.inv_pow, inv_inv, show T + k + 1 = T + (k + 1) by omega,
        pow_add, ← mul_assoc, ← mul_pow]
      exact (mul_le_mul_left (pow_le_pow_left h4q T) _).trans_eq (by rw [one_pow, one_mul])
    · exact (toOuterMeasure_le_one _ _).trans
        ((one_le_pow₀ (le_of_not_ge hqh)).trans le_add_self)

/-- Shift a finite-horizon tail bound on `W.sim` across the deterministic prologue of `W`. -/
theorem WrappedSim.tail_le (W : WrappedSim w₁ w₂ p₁ p₂ s₁ s₂₀) (N : ℕ) {b : ℝ≥0∞}
    (htail : ∀ s₂, W.sim.Rel s₁ s₂ →
      (evalRand w₂ p₂ N s₂).toOuterMeasure (Outcome.haltedIn E₂)ᶜ ≤ b) :
    (evalRand w₂ p₂ (W.cPre + N) s₂₀).toOuterMeasure (Outcome.haltedIn E₂)ᶜ ≤ b := by
  obtain ⟨s₂, k, hk, hdr, hrel⟩ := W.prologue
  refine (evalRand_haltedIn_compl_anti w₂ p₂ s₂₀ E₂ (Nat.add_le_add_right hk N)).trans ?_
  simpa only [hdr.evalRand_add] using htail s₂ hrel

end TailBounds

/-! ## Non-vacuity witnesses -/

section Examples

private abbrev exSig : AddressSpaceSig Unit := fun _ => .readWrite .full

private def exRemap {r : ℕ} : Instr exSig Basis.standard r → Instr exSig Basis.standard r
  | .jump t => .jump (2 * t)
  | .branch cd t => .branch cd (2 * t)
  | i => i

private def exPadAux {r : ℕ} (k : ℕ) :
    Program exSig Basis.standard r → Program exSig Basis.standard r
  | [] => []
  | i :: is => .jump (2 * k + 1) :: exRemap i :: exPadAux (k + 1) is

private theorem exPadAux_get {r : ℕ} (p : Program exSig Basis.standard r) :
    ∀ k i, (exPadAux k p)[2 * i]? = (p[i]?.map fun _ => Instr.jump (2 * (k + i) + 1)) ∧
      (exPadAux k p)[2 * i + 1]? = p[i]?.map exRemap := by
  induction p with
  | nil => simp [exPadAux]
  | cons _ _ ih =>
    rintro k (_ | i)
    · simp [exPadAux]
    · simpa only [exPadAux, show 2 * (i + 1) = 2 * i + 1 + 1 by omega,
        show 2 * i + 1 + 1 + 1 = (2 * i + 1) + 1 + 1 from rfl,
        List.getElem?_cons_succ, show k + 1 + i = k + (i + 1) by omega] using ih (k + 1) i

private theorem exPad_singleRand {r : ℕ} (w : ℕ) (p : Program exSig Basis.standard r)
    {s₁ s₂ : State Unit r} {dst src : Fin r}
    (hrel : s₂ = ⟨2 * s₁.pc, s₁.data⟩) (hpc : p[s₁.pc]? = some (.rand dst src))
    (hfit : Fits w (s₁.data.regs src)) :
    ∃ s₂a ka dst' src',
      DetReach w (exPadAux 0 p) (frontierOf s₁) s₂ s₂a ka ∧
      (exPadAux 0 p)[s₂a.pc]? = some (.rand dst' src') ∧
      s₂a.data.regs src' = s₁.data.regs src ∧ Fits w (s₂a.data.regs src') ∧
      ∀ j : Fin (s₁.data.regs src + 1), ∃ s₂' kb, ka + 1 + kb ≤ 2 ∧
        DetReach w (exPadAux 0 p) (frontierOf s₁)
          ⟨s₂a.pc + 1, s₂a.data.set dst' j.val⟩ s₂' kb ∧
        (⟨s₂'.pc, s₂'.data⟩ : State Unit r) = ⟨2 * (s₁.pc + 1), s₁.data.set dst j.val⟩ := by
  subst hrel
  obtain ⟨he, ho⟩ := exPadAux_get p 0 s₁.pc
  simp only [hpc, Option.map_some, Nat.zero_add, exRemap] at he ho
  refine ⟨⟨2 * s₁.pc + 1, s₁.data⟩, 1, dst, src,
    .step le_rfl (by simp [step, he]) (.refl le_rfl), ho, rfl, hfit, fun j => ?_⟩
  refine ⟨⟨2 * (s₁.pc + 1), s₁.data.set dst j.val⟩, 0, le_rfl, ?_, rfl⟩
  rw [show 2 * s₁.pc + 1 + 1 = 2 * (s₁.pc + 1) by omega]
  exact .refl le_rfl

private def exPadSim {r : ℕ} (w : ℕ) (p : Program exSig Basis.standard r) :
    StepSim w w p (exPadAux 0 p) :=
  { Rel := fun s₁ s₂ => s₂ = ⟨2 * s₁.pc, s₁.data⟩
    peakOk := fun _ => True, peakOk_anti := fun _ _ => trivial
    peakMap := id, peakMap_mono := monotone_id
    c := 2, c_pos := by decide, q := 0, q_lt_one := zero_lt_one, cHalt := 2, ExitRel := Eq
    frontier_le := fun h => h ▸ le_rfl
    det_step := fun {s₁ s₁' s₂} hrel hs _ => by
      subst hrel
      obtain ⟨he, ho⟩ := exPadAux_get p 0 s₁.pc
      have hstep2 : step w (exPadAux 0 p) ⟨2 * s₁.pc + 1, s₁.data⟩ =
          .next ⟨2 * s₁'.pc, s₁'.data⟩ ∧ p[s₁.pc]?.isSome := by
        rcases hpc : p[s₁.pc]? with _ | (o | t | ⟨cd, t⟩ | _ | _) <;>
          simp only [step, hpc, Option.map_some, Option.map_none, exRemap] at hs ho
        all_goals try contradiction
        · cases hev : o.eval w s₁.data <;> simp only [hev] at hs
          · cases hs
          · cases hs
            exact ⟨by simp [step, ho, hev, Nat.mul_succ], rfl⟩
        · cases hs
          exact ⟨by simp [step, ho], rfl⟩
        · cases hs
          refine ⟨?_, rfl⟩
          by_cases hc : cd.Holds ⟨s₁.data.regs, fun _ => 0⟩ <;>
            simp [step, ho, hc, Nat.mul_succ]
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hstep2.2
      simp only [hi, Option.map_some, Nat.zero_add] at he
      exact ⟨⟨2 * s₁'.pc, s₁'.data⟩, 2, by decide, le_rfl,
        .step (s' := ⟨2 * s₁.pc + 1, s₁.data⟩) le_sup_left (by simp [step, he])
          (.step le_sup_left hstep2.1 (.refl le_sup_right)), rfl⟩
    rand_step := fun hrel hpc hfit _ => by
      obtain ⟨_, _, _, _, hpre, hpc', hb, hfit', hpost⟩ := exPad_singleRand w p hrel hpc hfit
      exact GeomExec.of_singleRand hpre hpc' hb hfit' hpost
    halt_step := fun {s₁ s₂ _} hrel hs _ => by
      subst hrel
      obtain ⟨hpc, rfl⟩ := step_eq_halt_iff.mp hs
      obtain ⟨he, ho⟩ := exPadAux_get p 0 s₁.pc
      simp only [hpc, Option.map_some, Nat.zero_add, exRemap] at he ho
      exact ⟨s₁.data.addressSpaces, .jump he (.halt ho ⟨rfl, le_rfl⟩), rfl⟩ }

private theorem exPadSim_isSingleRand {r : ℕ} (w : ℕ) (p : Program exSig Basis.standard r) :
    (exPadSim w p).IsSingleRand :=
  fun hrel hpc hfit _ => exPad_singleRand w p hrel hpc hfit

private example :
    let p : Program exSig Basis.standard 2 := [.op (.grow 0 () rfl), .rand 1 0, .halt]
    let st₀ : AddressSpaceStore Unit := fun _ => AddressSpace.empty 4
    let st₁ : AddressSpaceStore Unit :=
      Function.update st₀ () ⟨4, 1, Function.update (fun _ => 0) 0 0⟩
    let spec : ProblemSpec exSig := { pre := (· = st₀), post := fun _ fin => fin = st₁ }
    (exPadSim 4 p).IsSingleRand ∧
      (∃ μ₂, ExecProgramDist 4 (exPadAux 0 p) (.init st₀) (fun _ => 1) 6 μ₂ ∧
        RepInv μ₂ (PMF.pure st₁) id (fun _ => True)) ∧
      (evalRand 4 (exPadAux 0 p) 6 (.init st₀)).toOuterMeasure (Outcome.haltedIn {st₁})ᶜ = 0 ∧
      (exPadAux 0 p).SolvesRandAt 4 spec (fun _ => 6) := by
  intro p st₀ st₁ spec
  let d1 : Data Unit 2 := ⟨Function.update (fun _ => 0) 0 0, st₁⟩
  have h0 : stepRand 4 p (.next (.init st₀)) = pure (.next ⟨1, d1⟩) := by
    simp [stepRand, step, p, st₀, st₁, d1, State.init, Data.init, Op.eval, AddressSpace.empty,
      AddressSpace.push?, Data.setAddressSpace, Data.set, Fits]
  have h1 : (stepRand 4 p (.next ⟨1, d1⟩)).eval =
      (ProbComp.unifFin 0).eval.map fun j => .next ⟨2, d1.set 1 j.val⟩ := by
    have h := eval_stepRand_rand (w := 4) (p := p) (pc := 1) (x := d1) (dst := 1) (src := 0)
      rfl (by simp [d1, Fits])
    have hr0 : d1.regs 0 = 0 := by simp [d1]
    generalize d1.regs 0 = b at h hr0
    exact hr0 ▸ h
  have h2 (j : Fin 1) : stepRand 4 p (.next ⟨2, d1.set 1 j.val⟩) = pure (.halt st₁) := by
    simp [stepRand, step, p, d1, Data.set]
  have hev3 : evalRand 4 p 3 (.init st₀) = PMF.pure (.halt st₁) := by
    simp only [evalRand, runRand, h0, pure_bind, ProbComp.eval_bind, h1, PMF.bind_map,
      Function.comp_def, h2, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const]
  have hpk : PeakFrontierLe 4 p (.init st₀) (fun _ => 1) := by
    intro t cfg hc
    rcases t with _ | _ | _ | t <;>
      simp only [evalRand, runRand, h0, pure_bind, ProbComp.eval_bind, h1, PMF.bind_map,
        Function.comp_def, h2, ProbComp.eval_pure, PMF.pure_bind, runRand_halted, PMF.bind_const,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hc
    · subst hc
      exact fun () => by simp [State.init, Data.init, st₀, AddressSpace.empty]
    · subst hc
      exact fun () => by simp [d1, st₁]
    · obtain ⟨_, _, rfl⟩ := hc
      exact fun () => by simp [d1, st₁, Data.set]
    · subst hc
      exact fun () => by simp [st₁]
  have hex : ExecProgramDist 4 p (.init st₀) (fun _ => 1) (2 + 1) (PMF.pure st₁) :=
    ⟨hpk, (expectedTime_le_of_halted (T := 3) fun _ hc => ⟨st₁, by simpa [hev3] using hc⟩).trans_eq
        (by norm_num),
      fun st => le_iSup_of_le 3 (by by_cases h : st = st₁ <;> simp [hev3, PMF.pure_apply, h])⟩
  obtain ⟨μ₂, hex₂, hrep⟩ := (exPadSim 4 p).execProgramDist_of_decode (decode := id)
    (exitInv := fun _ => True) rfl hex trivial fun _ _ _ h => ⟨h.symm, trivial⟩
  have htail := (exPadSim 4 p).tail_firstTry 2 (E₁ := {st₁}) (E₂ := {st₁}) rfl
    (fun t _ _ hc => hpk t _ hc) trivial fun _ ha _ h => h ▸ ha
  have hsol : p.SolvesRandAt 4 spec (fun _ => 3) :=
    ExecProgramDist.toSolvesRandAt fun st _ hpre =>
      hpre ▸ ⟨_, _, hex.mono (by norm_num), fun _ hm => (PMF.mem_support_pure_iff _ _).mp hm⟩
  refine ⟨exPadSim_isSingleRand 4 p,
    ⟨μ₂, hex₂.mono (by norm_num [StepSimCore.expFactor, exPadSim]), hrep⟩,
    nonpos_iff_eq_zero.mp (htail.trans_eq
      (by simp [exPadSim, hev3, PMF.toOuterMeasure_pure_apply, Outcome.haltedIn])),
    WrappedSim.solvesRandAt hsol fun st hb hpre =>
      ⟨st, (exPadSim 4 p).toWrappedSim rfl, fun _ => 1, hb, hpre, hpre ▸ hpk, trivial,
        by norm_num [StepSim.toWrappedSim, StepSimCore.expFactor, exPadSim],
        fun _ _ hp h => h ▸ hp⟩⟩

private def exRejSrc : Program exSig Basis.standard 3 :=
  [.op (.const 1 2), .rand 0 1, .op (.store () rfl 2 0), .halt]

private def exRejTgt : Program exSig Basis.standard 3 :=
  [.op (.const 1 2), .op (.const 1 3), .rand 0 1, .branch (.eq 0 1) 2, .op (.const 1 2),
    .op (.store () rfl 2 0), .halt]

private def exRejRel (s₁ s₂ : State Unit 3) : Prop :=
  s₁.data = s₂.data ∧
  ((s₁.pc = 0 ∧ s₂.pc = 0) ∨
   (s₁.pc = 1 ∧ s₂.pc = 1 ∧ s₁.data.regs 1 = 2) ∨
   (s₁.pc = 2 ∧ s₂.pc = 5) ∨
   (s₁.pc = 3 ∧ s₂.pc = 6))

private theorem ex_one_sub_quarter : (1 : ℝ≥0∞) - 1 / 4 = 3 / 4 := by
  refine ENNReal.sub_eq_of_eq_add (by norm_num) ?_
  rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

private theorem exRej_geomExec {s₁ s₂ : State Unit 3} (hd : s₁.data = s₂.data)
    (hp1 : s₁.pc = 1) (hp2 : s₂.pc = 1) (hr1 : s₁.data.regs 1 = 2) :
    GeomExec 4 exRejTgt s₂ (frontierOf s₁) 4 (1 / 4) (ProbComp.unifFin 2).eval
      (fun j s₂' => exRejRel ⟨s₁.pc + 1, s₁.data.set 0 j.val⟩ s₂') := by
  let I (u : State Unit 3) : Prop := u.pc = 2 ∧ u.data.regs 1 = 3 ∧
    u.data.regs 2 = s₁.data.regs 2 ∧ u.data.addressSpaces = s₁.data.addressSpaces
  let mid (j : Fin 3) (v : State Unit 3) : Prop := v.pc = 4 ∧ v.data.regs 0 = j.val ∧
    v.data.regs 2 = s₁.data.regs 2 ∧ v.data.addressSpaces = s₁.data.addressSpaces
  have hpre : DetReach 4 exRejTgt (frontierOf s₁) s₂ ⟨2, s₂.data.set 1 3⟩ 1 :=
    .step (fun t => by simp [frontierOf, hd])
      (by simp [step, exRejTgt, hp2, Op.eval, Data.put, Fits])
      (.refl fun t => by simp [frontierOf, Data.set, hd])
  refine GeomExec.of_setup_teardown (c_try := 2) (c_post := 1) (mid := mid) hpre
    ⟨I, ⟨rfl, by simp [Data.set], by simp [Data.set, hd], by simp [Data.set, hd]⟩,
      fun u ⟨hup, hu1, hu2, hua⟩ => ?_⟩ (fun j v ⟨hvp, hv0, hv2, hva⟩ => ?_) le_rfl
  · have hfr : frontierOf u ≤ frontierOf s₁ := fun t => by simp [frontierOf, hua]
    have hrt0 : ReachTree 4 exRejTgt (frontierOf s₁) u
        ((ProbComp.unifFin 3).eval.map fun j => ⟨j, ⟨u.pc + 1, u.data.set 0 j.val⟩, 1⟩) := by
      have h := ReachTree.of_rand (w := 4) (p := exRejTgt) (dst := 0) (src := 1) hfr
        (by simp [exRejTgt, hup]) (by simp [hu1, Fits])
      generalize u.data.regs 1 = b at h hu1
      exact hu1 ▸ h
    let tagOf (j : Fin 4) : Option (Fin 3) := if h : j.val < 3 then some ⟨j.val, h⟩ else none
    let nextOf (j : Fin 4) : State Unit 3 := ⟨if j.val < 3 then 4 else 2, u.data.set 0 j.val⟩
    let κ (z : ReachExit Unit 3 (Fin 4)) : PMF (ReachExit Unit 3 (Option (Fin 3))) :=
      PMF.pure ⟨tagOf z.tag, nextOf z.tag, 1⟩
    have hrt := hrt0.bind (κ := κ) fun z hz => by
      obtain ⟨j, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      refine .of_detReach _ (.step hfr ?_ (.refl hfr))
      by_cases hj : j.val < 3
      · simp [step, exRejTgt, hup, Cond.Holds, Data.set, hu1, show j.val ≠ 3 by omega, nextOf, hj]
      · simp [step, exRejTgt, hup, Cond.Holds, Data.set, hu1, show j.val = 3 by omega, nextOf]
    have htag : (((ProbComp.unifFin 3).eval.map fun j =>
            (⟨j, ⟨u.pc + 1, u.data.set 0 j.val⟩, 1⟩ : ReachExit Unit 3 (Fin 4))).bind fun z =>
          (κ z).map fun y => ⟨y.tag, y.state, z.steps + y.steps⟩).map ReachExit.tag =
        (ProbComp.unifFin 3).eval.map tagOf := by
      simp only [κ, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    refine ⟨1 / 4, _, le_rfl, hrt, fun z hz => ?_, ?_, fun a => ?_⟩
    · dsimp only [κ] at hz
      supp_cases hz with ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨Nat.le_succ 1, le_rfl, ?_⟩
      by_cases hj : j.val < 3
      · simp only [tagOf, dite_eq_left hj, nextOf, ite_eq_left hj]
        exact ⟨rfl, by simp [Data.set], by simp [Data.set, hu2], by simp [Data.set, hua]⟩
      · simp only [tagOf, dite_eq_right hj, nextOf, ite_eq_right hj]
        exact ⟨rfl, by simp [Data.set, hu1], by simp [Data.set, hu2], by simp [Data.set, hua]⟩
    · rw [htag, ProbComp.eval_unifFin, PMF.map_apply, tsum_fintype, Fin.sum_univ_four]
      simp [tagOf, one_div]
    · rw [htag, ProbComp.eval_unifFin, ProbComp.eval_unifFin, PMF.map_apply, tsum_fintype,
        Fin.sum_univ_four]
      have h14 : (1 - (4 : ℝ≥0∞)⁻¹) * (3 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
        rw [show (1 : ℝ≥0∞) - 4⁻¹ = 3 / 4 by simpa [one_div] using ex_one_sub_quarter,
          div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
          one_mul]
      fin_cases a <;> simp [tagOf, h14]
  · refine ⟨⟨5, v.data.set 1 2⟩, 1, le_rfl,
      .step (fun t => by simp [frontierOf, hva])
        (by simp [step, exRejTgt, hvp, Op.eval, Data.put, Fits])
        (.refl fun t => by simp [frontierOf, Data.set, hva]),
      Data.ext (funext fun i => by fin_cases i <;> simp [Data.set, hv0, hr1, hv2])
        (by simp [Data.set, hva]),
      Or.inr (Or.inr (Or.inl ⟨by simp [hp1], rfl⟩))⟩

private theorem exRej_det_step {s₁ s₁' s₂ : State Unit 3} (hrel : exRejRel s₁ s₂)
    (hs : step 4 exRejSrc s₁ = .next s₁') :
    ∃ s₂' k, 1 ≤ k ∧ k ≤ 4 ∧
      DetReach 4 exRejTgt (frontierOf s₁ ⊔ frontierOf s₁') s₂ s₂' k ∧ exRejRel s₁' s₂' := by
  rcases hrel with ⟨hd, ⟨h1, h2⟩ | ⟨h1, _, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩⟩
  · simp only [step, exRejSrc, h1, List.getElem?_cons_zero, Op.eval, Data.put, Fits,
      show 2 < 2 ^ 4 by decide, ↓reduceIte, Outcome.next.injEq] at hs
    subst hs
    exact ⟨⟨1, s₁.data.set 1 2⟩, 1, le_rfl, by decide,
      .step (fun t => by simp [frontierOf, ← hd])
        (by simp [step, exRejTgt, h2, ← hd, Op.eval, Data.put, Fits]) (.refl le_sup_right),
      rfl, Or.inr (Or.inl ⟨rfl, rfl, by simp [Data.set]⟩)⟩
  · simp [step, exRejSrc, h1] at hs
  · simp only [step, exRejSrc, h1, List.getElem?_cons_succ, List.getElem?_cons_zero] at hs
    cases hev : (Op.store (σ := exSig) (B := Basis.standard) () rfl 2 0).eval 4 s₁.data with
    | none => simp [hev] at hs
    | some x =>
      simp only [hev, Outcome.next.injEq] at hs
      subst hs
      exact ⟨⟨6, x⟩, 1, le_rfl, by decide,
        .step (fun t => by simp [frontierOf, ← hd])
          (by simp [step, exRejTgt, h2, ← hd, hev]) (.refl le_sup_right),
        rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · simp [step, exRejSrc, h1] at hs

private noncomputable def exRejSim : StepSim 4 4 exRejSrc exRejTgt :=
  { Rel := exRejRel, peakOk := fun _ => True, peakOk_anti := fun _ _ => trivial
    peakMap := id, peakMap_mono := monotone_id, c := 4, c_pos := by decide
    q := 1 / 4, cHalt := 1, ExitRel := Eq
    q_lt_one :=
      (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num)
    frontier_le := fun ⟨hd, _⟩ t => by simp [frontierOf, hd]
    det_step := fun hrel hs _ => exRej_det_step hrel hs
    rand_step := fun {s₁ s₂ dst src} ⟨hd, hpc⟩ hget _ _ => by
      rcases hpc with ⟨h1, _⟩ | ⟨h1, h2, hr1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · simp [exRejSrc, h1] at hget
      · simp only [exRejSrc, h1, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Instr.rand.injEq] at hget
        obtain ⟨rfl, rfl⟩ := hget
        have hg := exRej_geomExec hd h1 h2 hr1
        generalize s₁.data.regs 1 = b at hr1 ⊢
        exact hr1 ▸ hg
      all_goals simp [exRejSrc, h1] at hget
    halt_step := fun ⟨hd, hpc⟩ hs _ => by
      obtain ⟨hget, rfl⟩ := step_eq_halt_iff.mp hs
      rcases hpc with ⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      · simp [exRejSrc, h1] at hget
      · simp [exRejSrc, h1] at hget
      · simp [exRejSrc, h1] at hget
      · exact ⟨_, .halt (by simp [exRejTgt, h2]) ⟨rfl, fun t => by simp [frontierOf, hd]⟩,
          congrArg Data.addressSpaces hd⟩ }

private def exSt0 : AddressSpaceStore Unit := fun _ => AddressSpace.ofList 4 [0]

private def exStoreOf (j : Fin 3) : AddressSpaceStore Unit :=
  Function.update exSt0 () ⟨4, 1, Function.update (AddressSpace.ofList 4 [0]).mem 0 j.val⟩

private theorem exRejSrc_spec :
    let μ₁ := (ProbComp.unifFin 2).eval.map exStoreOf
    ExecProgramDist 4 exRejSrc (.init exSt0) (fun _ => 1) (3 + 1) μ₁ ∧
      (evalRand 4 exRejSrc 4 (.init exSt0)).toOuterMeasure (Outcome.haltedIn Set.univ)ᶜ = 0 ∧
      expectedRandsWithin 4 exRejSrc 3 (.init exSt0) = 1 := by
  let d1 : Data Unit 3 := (Data.init exSt0).set 1 2
  have h0 : stepRand 4 exRejSrc (.next (.init exSt0)) = pure (.next ⟨1, d1⟩) := by
    simp [stepRand, step, exRejSrc, d1, State.init, Op.eval, Data.put, Fits]
  have h1 : (stepRand 4 exRejSrc (.next ⟨1, d1⟩)).eval =
      (ProbComp.unifFin 2).eval.map fun j => .next ⟨2, d1.set 0 j.val⟩ :=
    eval_stepRand_rand (w := 4) (p := exRejSrc) (pc := 1) (x := d1) (dst := 0) (src := 1)
      rfl (by simp [d1, Data.set, Fits])
  let d3 (j : Fin 3) : Data Unit 3 :=
    (d1.set 0 j.val).setAddressSpace ()
      ⟨4, 1, Function.update (AddressSpace.ofList 4 [0]).mem 0 j.val⟩
  have h2 (j : Fin 3) :
      stepRand 4 exRejSrc (.next ⟨2, d1.set 0 j.val⟩) = pure (.next ⟨3, d3 j⟩) := by
    simp [stepRand, step, exRejSrc, d1, d3, Data.init, Data.set, Op.eval, exSt0,
      AddressSpace.ofList, AddressSpace.write?, Fits, show j.val < 16 by omega]
  have h3 (j : Fin 3) : stepRand 4 exRejSrc (.next ⟨3, d3 j⟩) = pure (.halt (exStoreOf j)) := by
    simp [stepRand, step, exRejSrc, d1, d3, Data.init, Data.set, Data.setAddressSpace, exStoreOf]
  have hev4 : evalRand 4 exRejSrc 4 (.init exSt0) =
      (ProbComp.unifFin 2).eval.map fun j => .halt (exStoreOf j) := by
    simp only [evalRand, runRand, h0, pure_bind, ProbComp.eval_bind, h1, PMF.map,
      Function.comp_def, PMF.bind_bind, PMF.pure_bind, h2, h3, ProbComp.eval_pure]
  have hpk : PeakFrontierLe 4 exRejSrc (.init exSt0) (fun _ => 1) := by
    intro t cfg hc
    rcases t with _ | _ | _ | _ | t <;>
      simp only [evalRand, runRand, h0, pure_bind, ProbComp.eval_bind, h1, PMF.bind_map,
        Function.comp_def, h2, h3, ProbComp.eval_pure, PMF.pure_bind, runRand_halted] at hc <;>
      supp_cases hc
    · exact fun () => by simp [State.init, Data.init, exSt0, AddressSpace.ofList]
    · exact fun () => by simp [d1, Data.set, Data.init, exSt0, AddressSpace.ofList]
    · exact fun () => by simp [d1, Data.set, Data.init, exSt0, AddressSpace.ofList]
    · exact fun () => by simp [d3, Data.setAddressSpace]
    · exact fun () => by simp [exStoreOf]
  have hbad : (evalRand 4 exRejSrc 4 (.init exSt0)).toOuterMeasure (Outcome.haltedIn Set.univ)ᶜ =
      0 := by
    rw [hev4, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    rintro cfg hc hnh
    obtain ⟨j, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
    exact hnh ⟨exStoreOf j, trivial, rfl⟩
  have hrands : expectedRandsWithin 4 exRejSrc 3 (.init exSt0) = 1 := by
    rw [expectedRandsWithin_succ_of_next (s' := ⟨1, d1⟩)
        (by simp [step, exRejSrc, d1, State.init, Op.eval, Data.put, Fits]),
      expectedRandsWithin_succ_of_rand (dst := 0) (src := 1) rfl (by simp [d1, Data.set, Fits])]
    have hz (j : Fin (d1.regs 1 + 1)) :
        expectedRandsWithin 4 exRejSrc 1 ⟨1 + 1, d1.set 0 j.val⟩ = 0 := by
      simp [expectedRandsWithin, evalRand, runRand, PMF.toOuterMeasure_pure_apply, exRejSrc]
    simp [hz]
  exact ⟨⟨hpk, (expectedTime_le_of_halted (T := 4) fun cfg hc => by
      obtain ⟨j, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (hev4 ▸ hc)
      exact ⟨_, rfl⟩).trans_eq (by norm_num),
    fun st => le_iSup_of_le 4 (by
      simp only [hev4, PMF.map_apply]
      exact le_of_eq (tsum_congr fun a => by
        by_cases h : st = exStoreOf a <;> simp [h]))⟩, hbad, hrands⟩

private example :
    PeakFrontierLe 4 exRejTgt (.init exSt0) (fun _ => 1) ∧
    expectedTime 4 exRejTgt (.init exSt0) ≤ 17 ∧
    (∃ μ₂, ExecProgramDist 4 exRejTgt (.init exSt0) (fun _ => 1) 17 μ₂ ∧
      ∀ j : Fin 3, μ₂ (exStoreOf j) = 1 / 3) ∧
    (evalRand 4 exRejTgt 13 (.init exSt0)).toOuterMeasure (Outcome.haltedIn Set.univ)ᶜ ≤ 1 / 4 ∧
    (evalRand 4 exRejTgt 29 (.init exSt0)).toOuterMeasure (Outcome.haltedIn Set.univ)ᶜ ≤
      ((1 - (1 / 4 : ℝ≥0∞)) / (1 - (1 / 4 : ℝ≥0∞) * 2)) ^ 3 / 2 ^ 5 ∧
    (evalRand 4 exRejTgt 41 (.init exSt0)).toOuterMeasure (Outcome.haltedIn Set.univ)ᶜ ≤
      (2 / 3 : ℝ≥0∞) ^ 2 ∧
    (evalRand 4 exRejTgt 33 (.init exSt0)).toOuterMeasure (Outcome.haltedIn Set.univ)ᶜ ≤
      (2 * (1 / 4 : ℝ≥0∞)) ^ 3 := by
  obtain ⟨hex, hbad, hrands⟩ := exRejSrc_spec
  have hrel : exRejSim.Rel (.init exSt0) (.init exSt0) := ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hpk : ∀ t ≤ 3, ∀ s', Outcome.next s' ∈ (evalRand 4 exRejSrc t (.init exSt0)).support →
      frontierOf s' ≤ fun _ => 1 := fun t _ _ hc => hex.peakLe t _ hc
  have hE : ∀ st₁ ∈ (Set.univ : Set (AddressSpaceStore Unit)), ∀ st₂,
      exRejSim.ExitRel st₁ st₂ → st₂ ∈ Set.univ := fun _ _ _ _ => trivial
  obtain ⟨μ₂, hex₂, hrep⟩ := exRejSim.execProgramDist_of_decode (decode := id)
    (exitInv := fun _ => True) hrel hex trivial fun _ _ _ h => ⟨h.symm, trivial⟩
  have hμ : μ₂ = (ProbComp.unifFin 2).eval.map exStoreOf := by
    simpa only [PMF.map_id] using hrep.map_eq
  have htime : exRejSim.expFactor * 3 + (exRejSim.cHalt : ℝ≥0∞) ≤ 17 := by
    simp only [StepSimCore.expFactor, exRejSim, Nat.cast_ofNat, Nat.cast_one]
    rw [ex_one_sub_quarter, div_eq_mul_inv,
      ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      div_eq_mul_inv, mul_assoc, mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    norm_num
  have h13 (j : Fin 3) : μ₂ (exStoreOf j) = 1 / 3 := by
    rw [hμ, ProbComp.eval_unifFin, PMF.map_apply, tsum_eq_single j]
    · simp [one_div]
    · intro k hk
      refine ite_eq_right fun heq => hk ?_
      have hm := congrArg (fun f : AddressSpaceStore Unit => (f ()).mem 0) heq
      simp only [exStoreOf, Function.update_self] at hm
      exact Fin.ext hm.symm
  have hq2 : exRejSim.q * 2 < 1 := by
    change (1 / 4 : ℝ≥0∞) * 2 < 1
    rw [one_div, mul_comm, ← div_eq_mul_inv,
      ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hqhalf : exRejSim.q ≤ 1 / 2 := ENNReal.div_le_div_left (by norm_num) 1
  refine ⟨exRejSim.peakFrontierLe hrel hex.peakLe trivial,
    (exRejSim.expectedTime_le_of_add_one hrel (fun t _ hc => hex.peakLe t _ hc) trivial
      hex.expectedTime_le).trans htime,
    ⟨μ₂, hex₂.mono htime, h13⟩,
    (exRejSim.toWrappedSim hrel).tail_le 13 fun _ hr => by
      simpa [exRejSim, hbad, hrands] using exRejSim.tail_firstTry 3 hr hpk trivial hE,
    by simpa [exRejSim, hbad] using
      exRejSim.tail_mgf 3 4 (lam := 2) (by norm_num) hq2 hrel hpk trivial hE,
    by simpa [exRejSim, hbad] using exRejSim.tail_of_q_le_half hqhalf 3 1 hrel hpk trivial hE,
    by simpa [exRejSim, hbad] using exRejSim.tail_two_mul 3 2 hrel hpk trivial hE⟩

private example :
    expectedTime 4 (exPadAux 0 ([.halt] : Program exSig Basis.standard 1)) (.init exSt0) ≤ 2 := by
  have ht : expectedTime 4 ([.halt] : Program exSig Basis.standard 1) (.init exSt0) ≤ 1 := by
    refine (expectedTime_le_of_halted (T := 1) fun _ hc =>
      ⟨exSt0, by simpa [evalRand, runRand, stepRand, step, State.init, Data.init] using hc⟩)
      |>.trans_eq Nat.cast_one
  have hle := (exPadSim 4 ([.halt] : Program exSig Basis.standard 1)).expectedTime_le
    (s₁ := .init exSt0) (s₂ := .init exSt0) (pk₁ := fun _ => 1) rfl (fun t s' hc => by
      cases t
      · obtain rfl : s' = .init exSt0 := by simpa [evalRand, runRand] using hc
        exact fun () => by simp [frontierOf, State.init, Data.init, exSt0, AddressSpace.ofList]
      · simp [evalRand, runRand, stepRand, step, State.init] at hc) trivial ht
  simpa [StepSimCore.expFactor, exPadSim] using hle

private example :
    let p₁ : Program exSig Basis.standard 1 := []
    let s₀ : State Unit 1 := .init exSt0
    ¬ PeakFrontierLe 4 p₁ s₀ (fun _ => 1) ∧
      expectedTime 4 (exPadAux 0 p₁) s₀ + (exPadSim 4 p₁).expFactor ≤
        (exPadSim 4 p₁).expFactor * expectedTime 4 p₁ s₀ + ((exPadSim 4 p₁).cHalt : ℝ≥0∞) := by
  intro p₁ s₀
  refine ⟨fun h => h 1 .fault (by simp [evalRand, runRand, stepRand, step, State.init, s₀, p₁]),
    (exPadSim 4 p₁).expectedTime_add_le (pk₁ := fun _ => 1) rfl (fun t s' hc => ?_) trivial⟩
  cases t
  · obtain rfl : s' = s₀ := by simpa [evalRand, runRand] using hc
    exact fun () => by simp [s₀, frontierOf, State.init, Data.init, exSt0, AddressSpace.ofList]
  · simp [evalRand, runRand, stepRand, step, State.init, s₀, p₁] at hc

end Examples

end Cslib.WordRAM.AddressSpace

end
