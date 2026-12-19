/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.FourRussians.Common
public import CslibFrontier.DataStructure.WordRAM.Randomized.StateTransition
import CslibFrontier.Tactic.SuppCases

/-!
# Mid-Operation Store Confinement for Fixed-Capacity `StateTransitionImpl`

Mid-operation store-confinement predicates ensuring fixed-capacity deterministic and randomized
`StateTransitionImpl` subroutines never write inside `[lo, hi)`, plus `.toRandomized` bridges.

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.DetInitWritesOutside`,
  `Cslib.DataStructure.WordRAM.FourRussians.DetStepWritesOutside`,
  `Cslib.DataStructure.WordRAM.FourRussians.RandInitWritesOutside`,
  `Cslib.DataStructure.WordRAM.FourRussians.RandStepWritesOutside`: store confinement outside
  `[lo, hi)`.

## Main results

* `Cslib.DataStructure.WordRAM.FourRussians.DetInitWritesOutside.toRandomized`,
  `Cslib.DataStructure.WordRAM.FourRussians.DetStepWritesOutside.toRandomized`: lift deterministic
  confinement across `WordRAM.StateTransitionImpl.toRandomized`.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.WordRAM
open Cslib.DataStructure.SeedCoupled (CoupledState)
open scoped ENNReal

universe u v z

section WritesOutside

variable {B : Basis} {r_ds k_init w base : ℕ}
  {P : Cslib.WordRAM.SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
  {params : Fin k_init → ℕ} {s₀ : D.State}

/-- Deterministic setup of `C` makes every `.store` write outside `[lo, hi)`. -/
@[expose] def DetInitWritesOutside (lo hi : ℕ)
    (C : WordRAM.StateTransitionImpl P D w base params s₀) : Prop :=
  ∀ {x₁ : Data r_ds},
    x₁.Bounded w → x₁.regs P.baseReg = base → x₁.regs P.frontierReg = base + C.space →
    (∀ j, x₁.regs (P.initParams j) = params j) →
    (∀ a ∈ (Block.mk base C.space).footprint, x₁.mem a = 0) →
    ∃ y n ts, n ≤ C.setupTime ∧ TraceExec w P.initSetup x₁ y n ts ∧
      (∀ a ∈ Probe.writes ts, a < lo ∨ hi ≤ a) ∧
      y.regs P.frontierReg = base + C.space ∧ C.rep s₀ y ∧
      C.potential y ≤ C.initPotential ∧ Modifies (Block.mk base C.space).footprint x₁.mem y.mem

/-- Deterministic steps of `C` make every `.store` write outside `[lo, hi)`. -/
@[expose] def DetStepWritesOutside (lo hi : ℕ)
    (C : WordRAM.StateTransitionImpl P D w base params s₀) : Prop :=
  ∀ {s : D.State} {x : Data r_ds} (o : D.Op),
    C.rep s x → D.valid s o → C.argMatch o x.regs →
    ∃ y s' a n ts, TraceExec w P.code x y n ts ∧
      (∀ addr ∈ Probe.writes ts, addr < lo ∨ hi ≤ addr) ∧
      D.step s o s' a ∧ C.decode o y.regs = some a ∧ C.rep s' y ∧
      Modifies (Block.mk base C.space).footprint x.mem y.mem ∧
      n + C.potential y ≤ C.charge s o + C.potential x

/-- Randomized setup of `C` executes via `ExecCodeDistAvoid lo hi`. -/
@[expose] def RandInitWritesOutside (lo hi : ℕ)
    (C : Randomized.StateTransitionImpl P D w base params s₀) : Prop :=
  ∀ {x₁ : Data r_ds},
    x₁.Bounded w → x₁.regs P.baseReg = base → x₁.regs P.frontierReg = base + C.space →
    (∀ j, x₁.regs (P.initParams j) = params j) →
    (∀ a ∈ (Block.mk base C.space).footprint, x₁.mem a = 0) →
    ∃ ν₀ : PMF (C.Seed × Data r_ds),
      ExecCodeDistAvoid lo hi w P.initSetup x₁ (ν₀.map Prod.snd) C.setupTime ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
      ∀ p ∈ ν₀.support,
        p.2.regs P.frontierReg = base + C.space ∧ C.rep p.1 s₀ p.2 ∧
        C.potential p.1 p.2 ≤ C.initPotential ∧
        Modifies (Block.mk base C.space).footprint x₁.mem p.2.mem

/-- Randomized steps of `C` execute via `ExecCodeDistAvoid lo hi`. -/
@[expose] def RandStepWritesOutside (lo hi : ℕ)
    (C : Randomized.StateTransitionImpl P D w base params s₀) : Prop :=
  ∀ (o : D.Op) (ν : PMF (CoupledState C.Seed D.State (Data r_ds))),
    (C.singleState → ∃ s, ∀ t ∈ ν.support, t.state = s) →
    (∀ θ, (ν.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw θ) →
    (∀ t ∈ ν.support, D.valid t.state o ∧ C.rep t.seed t.state t.data ∧ C.argMatch o t.data.regs) →
    ∃ (μ_step : CoupledState C.Seed D.State (Data r_ds) →
        PMF (CoupledState C.Seed D.State (Data r_ds)))
      (T_step : CoupledState C.Seed D.State (Data r_ds) → ℝ≥0∞),
      (∀ t ∈ ν.support,
        ExecCodeDistAvoid lo hi w P.code t.data ((μ_step t).map CoupledState.data) (T_step t) ∧
        ∀ q ∈ (μ_step t).support,
          ∃ a : D.Result o,
            D.step t.state o q.state a ∧ C.decode o q.data.regs = some a ∧
            C.rep q.seed q.state q.data ∧
            Modifies (Block.mk base C.space).footprint t.data.mem q.data.mem) ∧
      (∀ θ', ((ν.bind μ_step).map CoupledState.seed) θ' ≤ C.seedSlack * C.seedLaw θ') ∧
      (C.singleState → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
      (∑' t, ν t * (T_step t + ∑' q, μ_step t q * (C.potential q.seed q.data : ℝ≥0∞))) ≤
        ∑' t, ν t * ((C.charge t.state o : ℝ≥0∞) + (C.potential t.seed t.data : ℝ≥0∞))

end WritesOutside

/-- Lift deterministic setup store confinement across `WordRAM.StateTransitionImpl.toRandomized`. -/
theorem DetInitWritesOutside.toRandomized {B : Basis} {r_ds k_init w base lo hi : ℕ}
    {P : Cslib.WordRAM.SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    {C : WordRAM.StateTransitionImpl P D w base params s₀}
    (h : DetInitWritesOutside lo hi C) : RandInitWritesOutside lo hi C.toRandomized := by
  dsimp only [RandInitWritesOutside, WordRAM.StateTransitionImpl.toRandomized]
  intro x₁ hx₁ hb hfr hpar hz
  obtain ⟨y, n, ts, hn, ht, ho, hfr', hyrep, hpot, hmod⟩ := h hx₁ hb hfr hpar hz
  refine ⟨PMF.pure ((), y), ?_, fun () => by simp only [PMF.pure_map, one_mul, le_rfl],
    fun p hp => by
      supp_cases hp
      exact ⟨hfr', hyrep, hpot, hmod⟩⟩
  rw [PMF.pure_map]
  exact (ExecCodeDistAvoid.of_traceExec ht ho).mono (Nat.cast_le.mpr hn)

/-- Lift deterministic step store confinement across `WordRAM.StateTransitionImpl.toRandomized`. -/
theorem DetStepWritesOutside.toRandomized {B : Basis} {r_ds k_init w base lo hi : ℕ}
    {P : Cslib.WordRAM.SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    {C : WordRAM.StateTransitionImpl P D w base params s₀}
    (h : DetStepWritesOutside lo hi C) : RandStepWritesOutside lo hi C.toRandomized := by
  dsimp only [RandStepWritesOutside, WordRAM.StateTransitionImpl.toRandomized]
  intro o ν _ _ hsupp
  obtain ⟨μ_step, T_step, hstep, hseed, hsingle, hamort⟩ :=
    SeedCoupled.step_ofDet (.unconditional (PMF.pure ()) 1) le_rfl
      CoupledState.seed CoupledState.state CoupledState.data
      C.potential C.charge o (fun s' y _ => ⟨(), s', y⟩)
      (fun s x => D.valid s o ∧ C.rep s x ∧ C.argMatch o x.regs)
      (fun s x y s' a n =>
        ∃ ts, TraceExec w P.code x y n ts ∧ (∀ addr ∈ Probe.writes ts, addr < lo ∨ hi ≤ addr) ∧
          D.step s o s' a ∧ C.decode o y.regs = some a ∧ C.rep s' y ∧
          Modifies (Block.mk base C.space).footprint x.mem y.mem)
      ν hsupp fun ⟨hv, hrep, harg⟩ =>
        let ⟨y, s', a, n, ts, ht, ho, hstep, hdec, hrep', hmod, hpot⟩ := h o hrep hv harg
        ⟨y, s', a, n, ⟨ts, ht, ho, hstep, hdec, hrep', hmod⟩, hpot⟩
  refine ⟨μ_step, T_step, fun t ht => ?_, hseed, hsingle, hamort⟩
  obtain ⟨y, s', a, n, hμ, hT, ts, ht', ho, hstep_a, hdec, hrep', hmod⟩ := hstep t ht
  exact ⟨by
      rw [hμ, hT, PMF.pure_map]
      exact ExecCodeDistAvoid.of_traceExec ht' ho,
    fun q hq => by
      rw [hμ, PMF.mem_support_pure_iff] at hq
      exact hq ▸ ⟨a, hstep_a, hdec, hrep', hmod⟩⟩

end Cslib.DataStructure.WordRAM.FourRussians
