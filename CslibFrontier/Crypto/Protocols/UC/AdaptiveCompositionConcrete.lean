/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete
public import CslibFrontier.Crypto.Protocols.UC.CompositionConcrete
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.UC.MachineClosenessConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Languages.Probabilistic.ZeroCoin
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete Call Budgets, `CorruptSync` Transfers, and Sharpness for Adaptive UC Composition

Original library infrastructure extending `CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition`
and `CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete` in this library's snapshot, call-bounded,
fixed-`n`-party adaptive UC port model (`CorruptionMode` and `PartyMemory`; #6043, #11047). It is
**not** [Canetti2020] Theorem 3 (Section 2.3), Theorem 22 (Section 6.1), or Section 7.1.1's
write-once storage and coin-exposure model: participants are bounded only by external query +
private-sample counts (`Machine.IsBounded` / `AdaptiveEnvWithin`), and `.nonErasing` histories
expose caller-supplied `AdaptiveProtocol.view` snapshots.

## Main definitions

* `Cslib.Crypto.Protocols.UC.orRepeatAdaptiveHybrid`: `ViewStableOnCorrupt` adaptive hybrid
  calling party `0` of its single-session subroutine `k` times and returning the disjunction.
* `Cslib.Crypto.Protocols.UC.bernStepAdaptiveProto`,
  `Cslib.Crypto.Protocols.UC.falseStepAdaptiveProto`: adaptive `1 / 2 ^ L` Bernoulli subroutine
  and `false` reference.
* `Cslib.Crypto.Protocols.UC.thresholdAdaptiveProto`,
  `Cslib.Crypto.Protocols.UC.falseCountAdaptiveProto`: adaptive `k`-call threshold subroutine and
  matching `false` counter reference.

## Main results

* `Cslib.Crypto.Protocols.UC.composeAdaptive_isBounded`,
  `Cslib.Crypto.Protocols.UC.absorbAdaptiveHybrid_isQueryBounded_at`: concrete non-polynomial
  call-budget preservation for `composeAdaptive` (via `adaptiveCompSimBound`) and
  `absorbAdaptiveHybrid` (via `adaptiveAbsorbBound`).
* `Cslib.Crypto.Protocols.UC.composeAdaptive_dummy_indistinguishableWithin_of_corruptSync`,
  `Cslib.Crypto.Protocols.UC.composeAdaptive_indistinguishableWithin_of_corruptSync`: concrete
  `CorruptSync` adaptive composition using `adaptiveAbsorbBound` without `.status` probe overhead.
* `Cslib.Crypto.Protocols.UC.adaptiveWorld_trans_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.composeAdaptive_trans_indistinguishableWithin`: concrete two-step
  transitive adaptive UC simulation and composition under `AdaptiveEnvWithin`.
* `Cslib.Crypto.Protocols.UC.not_composeAdaptive_factor_lt`,
  `Cslib.Crypto.Protocols.UC.not_composeAdaptive_threshold_of_budget_lt`: sharpness of the `k`-fold
  multiplicative error factor and linear `≥ k` lower bound on the absorbed budget at `qZ = 1`
  for `composeAdaptive` across every `mode : CorruptionMode` and `mem : PartyMemory`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 2.3, 4.3, 7.1.1, and 7.2
  (J. ACM 67(5), Art. 28, 2020; ePrint 2000/067 of Feb 11, 2020): background context for the
  adaptive composition model.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
  {NetQ₁ NetR₁ View₁ NetQ₂ NetR₂ View₂ NetQ₃ NetR₃ View₃ : Type}
  {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ NQ₃ NR₃ Viewρ : Type}

/-! ### Concrete call budgets for `composeAdaptive` and `absorbAdaptiveHybrid` -/

/-- Exact pointwise non-polynomial call-budget preservation for `composeAdaptive` matching
`adaptiveCompSimBound qσ qρ`. -/
theorem composeAdaptive_isBounded
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {σ : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁} {κ qρ qσ : ℕ}
    (hρ : (ρ.machine κ).IsBounded qρ) (hσ : (σ.machine κ).IsBounded qσ) :
    ((composeAdaptive ρ σ).machine κ).IsBounded (adaptiveCompSimBound qσ qρ) := by
  refine ⟨?_, fun q s => ?_⟩
  · dsimp only [composeAdaptive]
    exact (hσ.1.bind fun _ => hρ.1.bind fun _ => .pure _ 0).mono (le_max_left _ _)
  · have houter (qρ') :
        OracleComp.IsQueryBounded ((subPartyMachine σ κ).runFrom
          (((ρ.machine κ).handle qρ').run s.outer.inner) s.sub) (qρ * max qσ 1) :=
      isQueryBounded_runFrom_max (isBounded_subPartyMachine hσ).2 (hρ.2 qρ' s.outer.inner) s.sub
    rcases q with ⟨i, x⟩ | (q | (⟨j, subX⟩ | nq))
    · dsimp only [composeAdaptive, StateT.run]
      exact ((houter (.inl (i, x))).bind fun _ => .pure _ 0).mono (le_max_right _ _)
    · dsimp only [composeAdaptive, StateT.run]
      exact ((houter (.inr q)).bind fun _ => .pure _ 0).mono (le_max_right _ _)
    · dsimp only [composeAdaptive, StateT.run]
      split_ifs
      · exact ((hσ.2 (.inl (j, subX)) s.sub.inner).bind fun _ => .pure _ 0).mono
          (le_trans (Nat.le_add_right _ _) (le_max_left _ _))
      · exact .pure _ _
    · dsimp only [composeAdaptive, StateT.run]
      exact ((hσ.2 (.inr nq) s.sub.inner).bind fun _ => .pure _ 0).mono
        (le_trans (Nat.le_add_right _ _) (le_max_left _ _))

/-- Exact pointwise non-polynomial call budget `adaptiveAbsorbBound qZ qρ` of
`absorbAdaptiveHybrid`: charges `qρ` for initialization and `max qρ 1` per environment query,
strictly improving `ucAbsorbBound` and `absorbAdaptiveCheckBound`. -/
theorem absorbAdaptiveHybrid_isQueryBounded_at (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁))}
    {κ qρ qZ : ℕ} {z : List Bool}
    (hρ : (ρ.machine κ).IsBounded qρ) (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    OracleComp.IsQueryBounded (absorbAdaptiveHybrid mode C₀ ρ Z κ z)
      (adaptiveAbsorbBound qZ qρ) := by
  let M := absorbAdaptiveMachine (NQ := NQ₁) (NR := NR₁) (View₁ := View₁) mode (C₀ κ) ρ κ
  have hM := isBounded_absorbAdaptiveMachine (NQ := NQ₁) (NR := NR₁) (View₁ := View₁)
    mode (C₀ κ) ρ hρ
  have hInit : OracleComp.IsQueryBounded M.init qρ := hρ.1.bind fun _ => .pure _ 0
  have hRun := isQueryBounded_runFrom_max hM.2 hZ
  rw [max_eq_left (le_max_right qρ 1)] at hRun
  rw [absorbAdaptiveHybrid_apply, Machine.link]
  exact (Machine.isQueryBounded_sample hInit).bind fun s =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (hRun s)

/-! ### `CorruptSync` and transitive concrete adaptive composition -/

/-- Concrete single-session adaptive UC dummy composition under `S_D.CorruptSync mode C₀ φ`:
eliminates the `.status` probe overhead entirely using `adaptiveAbsorbBound qZ (qρ κ)`. -/
theorem composeAdaptive_dummy_indistinguishableWithin_of_corruptSync {mode : CorruptionMode}
    {C₀ : ℕ → Finset (Fin n)}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    {S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)}
    {qρ qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (hSync : S_D.CorruptSync mode C₀ φ)
    (hρ : ∀ κ, (ρ.machine κ).IsBounded (qρ κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin
      (adaptiveWorld mode π (adaptiveDummyAdversary C₀ NQ₁ NR₁))
      (adaptiveWorld mode φ S_D) AdaptiveEnvWithin ε) :
    (∀ κ, ((adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (Viewρ := Viewρ) mode C₀ S_D).machine κ).IsBounded (qD κ + 1)) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld mode (composeAdaptive ρ π) (adaptiveDummyAdversary C₀ _ _))
        (adaptiveWorld mode (composeAdaptive ρ φ)
          (adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
            (Viewρ := Viewρ) mode C₀ S_D))
        AdaptiveEnvWithin
        (fun κ qZ => ε κ (adaptiveAbsorbBound qZ (qρ κ))) :=
  ⟨fun κ => adaptiveHybridSim_isBounded_at mode C₀ (hSD κ), fun κ qZ test hZ => by
    change adaptiveAdvantage mode (composeAdaptive ρ π) (composeAdaptive ρ φ)
      (adaptiveDummyAdversary C₀ _ _) (adaptiveHybridSim mode C₀ S_D) test.env κ test.aux ≤ _
    rw [adaptiveAdvantage_compose_of_corruptSync mode C₀ ρ π φ hρ_view hπ_view hφ_view S_D hSync]
    exact hReal κ (adaptiveAbsorbBound qZ (qρ κ))
      ⟨absorbAdaptiveHybrid mode C₀ ρ test.env, test.aux⟩
      (absorbAdaptiveHybrid_isQueryBounded_at mode C₀ (hρ κ) hZ)⟩

/-- Concrete single-session adaptive UC composition for arbitrary adversaries `A` under
`S_D.CorruptSync mode A.initial φ`, achieving simulator budget `adaptiveCompSimBound (qD κ + 1)
(qA κ)` and absorbed error `ε κ (adaptiveAbsorbBound (adaptiveAbsorbBound qZ (qA κ))
(qρ κ))`. -/
theorem composeAdaptive_indistinguishableWithin_of_corruptSync {mode : CorruptionMode}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {φ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    {S_D : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)}
    (A : AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁) AdvQ AdvR)
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : π.ViewStableOnCorrupt)
    (hφ_view : φ.ViewStableOnCorrupt)
    (hSync : S_D.CorruptSync mode A.initial φ)
    (hρ : ∀ κ, (ρ.machine κ).IsBounded (qρ κ))
    (hSD : ∀ κ, (S_D.machine κ).IsBounded (qD κ))
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    (hReal : Game.IndistinguishableWithin
      (adaptiveWorld mode π (adaptiveDummyAdversary A.initial NQ₁ NR₁))
      (adaptiveWorld mode φ S_D) AdaptiveEnvWithin ε) :
    let S_out := compAdaptiveSim (adaptiveHybridSim mode A.initial S_D) A
    (∀ κ, (S_out.machine κ).IsBounded (adaptiveCompSimBound (qD κ + 1) (qA κ))) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld mode (composeAdaptive ρ π) A)
        (adaptiveWorld mode (composeAdaptive ρ φ) S_out)
        AdaptiveEnvWithin
        (fun κ qZ =>
          ε κ (adaptiveAbsorbBound (adaptiveAbsorbBound qZ (qA κ)) (qρ κ))) :=
  have ⟨hHD, hIndD⟩ := composeAdaptive_dummy_indistinguishableWithin_of_corruptSync
    hρ_view hπ_view hφ_view hSync hρ hSD hReal
  compAdaptiveSim_indistinguishableWithin A hHD hA hIndD

/-- Concrete transitivity of `Game.IndistinguishableWithin` on `adaptiveWorld`: composes a step
`P → Q` (for `A`, simulator `S₁` of budget `q₁`, error `ε₁`) with a dummy step `Q → R` (simulator
`S_D₂` of budget `q₂`, error `ε₂`) using `compAdaptiveSim S_D₂ S₁`. -/
theorem adaptiveWorld_trans_indistinguishableWithin {mode : CorruptionMode}
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {R : AdaptiveProtocol n In Out NetQ₃ NetR₃ View₃}
    {A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR}
    {S₁ : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR}
    {S_D₂ : AdaptiveAdversary n In Out NetQ₃ NetR₃ View₃
      (AdaptiveNetQ n In NetQ₂) (AdaptiveNetR Out NetR₂ View₂)}
    {q₁ q₂ : ℕ → ℕ} {ε₁ ε₂ : ℕ → ℕ → ℝ≥0}
    (h₁ : ∀ κ, (S₁.machine κ).IsBounded (q₁ κ))
    (h₂ : ∀ κ, (S_D₂.machine κ).IsBounded (q₂ κ))
    (hPQ : Game.IndistinguishableWithin (adaptiveWorld mode P A) (adaptiveWorld mode Q S₁)
      AdaptiveEnvWithin ε₁)
    (hQR : Game.IndistinguishableWithin
      (adaptiveWorld mode Q (adaptiveDummyAdversary S₁.initial NetQ₂ NetR₂))
      (adaptiveWorld mode R S_D₂) AdaptiveEnvWithin ε₂) :
    (∀ κ, ((compAdaptiveSim S_D₂ S₁).machine κ).IsBounded (adaptiveCompSimBound (q₂ κ) (q₁ κ))) ∧
      Game.IndistinguishableWithin (adaptiveWorld mode P A)
        (adaptiveWorld mode R (compAdaptiveSim S_D₂ S₁)) AdaptiveEnvWithin
        (fun κ qZ => ε₁ κ qZ + ε₂ κ (adaptiveAbsorbBound qZ (q₁ κ))) := by
  have ⟨hB, hQR'⟩ := compAdaptiveSim_indistinguishableWithin S₁ h₂ h₁ hQR
  refine ⟨hB, fun κ qZ test hZ => ?_⟩
  exact (Game.advantage_triangle _ (adaptiveWorld mode Q S₁ test κ) _).trans
    (add_le_add (hPQ κ qZ test hZ) (hQR' κ qZ test hZ))

/-- Concrete two-step sequential adaptive composition inside `composeAdaptive ρ`: composes
`π₁ → π₂` and `π₂ → π₃` (against dummy adversaries) for any outer adversary `A`. -/
theorem composeAdaptive_trans_indistinguishableWithin {mode : CorruptionMode}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {π₁ : AdaptiveProtocol n SubIn SubOut NQ₁ NR₁ View₁}
    {π₂ : AdaptiveProtocol n SubIn SubOut NQ₂ NR₂ View₂}
    {π₃ : AdaptiveProtocol n SubIn SubOut NQ₃ NR₃ View₃}
    (A : AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁) AdvQ AdvR)
    {S_D₁ : AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)}
    {S_D₂ : AdaptiveAdversary n SubIn SubOut NQ₃ NR₃ View₃
      (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂)}
    {qρ qD₁ qD₂ qA : ℕ → ℕ} {ε₁ ε₂ : ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ₁_view : π₁.ViewStableOnCorrupt)
    (hπ₂_view : π₂.ViewStableOnCorrupt) (hπ₃_view : π₃.ViewStableOnCorrupt)
    (hρ : ∀ κ, (ρ.machine κ).IsBounded (qρ κ))
    (hSD₁ : ∀ κ, (S_D₁.machine κ).IsBounded (qD₁ κ))
    (hSD₂ : ∀ κ, (S_D₂.machine κ).IsBounded (qD₂ κ))
    (hA : ∀ κ, (A.machine κ).IsBounded (qA κ))
    (h₁₂ : Game.IndistinguishableWithin
      (adaptiveWorld mode π₁ (adaptiveDummyAdversary A.initial NQ₁ NR₁))
      (adaptiveWorld mode π₂ S_D₁) AdaptiveEnvWithin ε₁)
    (h₂₃ : Game.IndistinguishableWithin
      (adaptiveWorld mode π₂ (adaptiveDummyAdversary A.initial NQ₂ NR₂))
      (adaptiveWorld mode π₃ S_D₂) AdaptiveEnvWithin ε₂) :
    let S₁ := compAdaptiveSim (adaptiveHybridSim mode A.initial S_D₁) A
    let S₂ := adaptiveHybridSim mode A.initial S_D₂
    (∀ κ, ((compAdaptiveSim S₂ S₁).machine κ).IsBounded
      (adaptiveCompSimBound (qD₂ κ + 1) (adaptiveCompSimBound (qD₁ κ + 1) (qA κ)))) ∧
      Game.IndistinguishableWithin
        (adaptiveWorld mode (composeAdaptive ρ π₁) A)
        (adaptiveWorld mode (composeAdaptive ρ π₃) (compAdaptiveSim S₂ S₁))
        AdaptiveEnvWithin
        (fun κ qZ =>
          ε₁ κ (absorbAdaptiveCheckBound (adaptiveAbsorbBound qZ (qA κ)) (qρ κ)) +
          ε₂ κ (absorbAdaptiveCheckBound
            (adaptiveAbsorbBound qZ (adaptiveCompSimBound (qD₁ κ + 1) (qA κ))) (qρ κ))) := by
  have ⟨hB₁, hC₁⟩ :=
    composeAdaptive_indistinguishableWithin A hρ_view hπ₁_view hπ₂_view hρ hSD₁ hA h₁₂
  have ⟨hB₂, hC₂⟩ :=
    composeAdaptive_dummy_indistinguishableWithin hρ_view hπ₂_view hπ₃_view hρ hSD₂ h₂₃
  exact adaptiveWorld_trans_indistinguishableWithin hB₁ hB₂ hC₁ hC₂

/-! ### Statistical replacement through `adaptiveRouter` and sharpness witnesses -/

/-- Lift one-step closeness of inner `AdaptiveProtocol` handlers across `adaptiveRouter` along a
state map `rep` preserving `view`, `memory`, and (in `.adaptive` mode) `onCorrupt`. -/
theorem closeTo_closeEval_adaptiveRouter_handle {mode : CorruptionMode}
    {P₁ P₂ : AdaptiveProtocol n In Out NetQ NetR View} (C : Finset (Fin n)) (κ : ℕ)
    (rep : (P₁.machine κ).State → (P₂.machine κ).State)
    (hView : ∀ i s, P₁.view κ i s = P₂.view κ i (rep s))
    (hOnCorrupt : mode = .adaptive → ∀ i s, rep (P₁.onCorrupt κ i s) = P₂.onCorrupt κ i (rep s))
    (hMem : P₁.memory = P₂.memory) {ε : ℝ≥0∞}
    (hstep : ∀ q s, CloseTo
      ((Machine.closeEval (((P₁.machine κ).handle q).run s)).map (Prod.map id rep))
      (Machine.closeEval (((P₂.machine κ).handle q).run (rep s))) ε) :
    let routerRep : AdaptiveRouterState (P₁.machine κ).State View n →
        AdaptiveRouterState (P₂.machine κ).State View n := fun s =>
      { inner := rep s.inner
        corrupted := s.corrupted
        trace := s.trace }
    ∀ q (s : AdaptiveRouterState (P₁.machine κ).State View n), CloseTo
      ((Machine.closeEval (((adaptiveRouter mode P₁ κ C).handle q).run s)).map
        (Prod.map id routerRep))
      (Machine.closeEval (((adaptiveRouter mode P₂ κ C).handle q).run (routerRep s))) ε := by
  intro routerRep q s
  have hrec : ∀ s' c t, routerRep (P₁.recordSnapshot κ s' c t) =
      P₂.recordSnapshot κ (rep s') c t := fun s' c t => by
    simp only [routerRep, AdaptiveProtocol.recordSnapshot, hView]
  have hrun : ∀ q' {γ : Type} (wrap : protocolSpec n In Out NetQ NetR q' → γ)
      (s' : (P₁.machine κ).State),
      CloseTo ((Machine.closeEval (do
          let (out, s'') ← ((P₁.machine κ).handle q').run s'
          pure (wrap out, P₁.recordSnapshot κ s'' s.corrupted s.trace))).map
          (Prod.map id routerRep))
        (Machine.closeEval (do
          let (out, s'') ← ((P₂.machine κ).handle q').run (rep s')
          pure (wrap out, P₂.recordSnapshot κ s'' s.corrupted s.trace))) ε :=
    fun q' {γ} wrap s' => by
    have hmap := (hstep q' s').map fun p => (wrap p.1, P₂.recordSnapshot κ p.2 s.corrupted s.trace)
    rw [PMF.map_comp] at hmap
    dsimp only [PMF.map, Function.comp_def] at hmap
    simp only [Prod.map_fst, Prod.map_snd, id_eq] at hmap
    simpa only [Machine.closeEval_bind, Machine.closeEval_pure, PMF.map_bind, PMF.pure_map,
      Prod.map_apply, id_eq, hrec] using hmap
  have hrefl {α : Type} (x : α × AdaptiveRouterState (P₁.machine κ).State View n) :
      CloseTo ((Machine.closeEval (pure x)).map (Prod.map id routerRep))
        (Machine.closeEval (pure (x.1, routerRep x.2))) ε := by
    rw [Machine.closeEval_pure, PMF.pure_map]
    exact (CloseTo.refl _).mono zero_le
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | nq)
  · dsimp only [adaptiveRouter, StateT.run]
    split_ifs
    · exact hrefl _
    · exact hrun (.inl (i, x)) id s.inner
  · exact hrefl _
  · dsimp only [adaptiveRouter, StateT.run]
    split_ifs
    · exact hrun (.inl (i, x)) AdaptiveNetR.party s.inner
    · exact hrefl _
  · cases mode <;> dsimp only [adaptiveRouter, StateT.run]
    · split_ifs
      · simpa only [AdaptiveProtocol.corruptionReport, routerRep, hView, hMem] using hrefl _
      · exact hrefl _
    · by_cases hi : i ∈ s.corrupted
      · simpa only [hi, ↓reduceIte, AdaptiveProtocol.corruptionReport, routerRep, hView, hMem] using
          hrefl _
      · simp only [hi, ↓reduceIte, Machine.closeEval_pure, PMF.pure_map, Prod.map_apply, id_eq,
          routerRep, AdaptiveProtocol.corruptionReport, hView, hOnCorrupt rfl, hMem]
        exact (CloseTo.refl _).mono zero_le
  · exact hrun (.inr nq) AdaptiveNetR.net s.inner

/-- `askOnceEnv.toAdaptive` with any auxiliary input makes at most `1` total call. -/
theorem askOnceEnv_toAdaptive_withinCalls {AdvQ' AdvR' : Type} (κ : ℕ) (z : List Bool) :
    AdaptiveEnvWithin κ 1 ⟨askOnceEnv.toAdaptive (AdvQ := AdvQ') (AdvR := AdvR'), z⟩ :=
  OracleComp.IsCostBounded.interpret
    (fun q => by rcases q with k | (⟨i, x⟩ | a) <;> exact .query _)
    (askOnceEnv_withinCalls (AdvQ := AdvQ') (AdvR := AdvR') κ)

private theorem liftPartyQuery_map {n : ℕ} {In Out AdvQ AdvR α β : Type}
    (g : α → β) (c : ProbOracleComp (execSpec n In Out AdvQ AdvR) α) :
    liftPartyQuery (n := n) (In := In) (Out := Out) (AdvQ := AdvQ) (AdvR := AdvR)
      (g <$> c) = g <$> liftPartyQuery c := by
  simp only [liftPartyQuery, OracleComp.interpret_map]

private theorem liftPartyQuery_query_party {n : ℕ} {In Out AdvQ AdvR : Type}
    (i : Fin n) (x : In) :
    liftPartyQuery (n := n) (In := In) (Out := Out) (AdvQ := AdvQ) (AdvR := AdvR)
      (ProbOracleComp.query (spec := execSpec n In Out AdvQ AdvR) (.inl (i, x))) =
      ProbOracleComp.query (spec := adaptiveExecSpec n In Out AdvQ AdvR)
        (.inl (.party i x)) := by
  simp only [liftPartyQuery]
  rfl

/-- Against `askOnceEnv.toAdaptive`, every adaptive adversary `S` produces the exact same output
distribution as `adaptiveDummyAdversary S.initial` for any auxiliary word `z`. -/
theorem eval_adaptiveExec_askOnce_eq_dummy {NetQ' NetR' View' AdvQ' AdvR' : Type}
    (mode : CorruptionMode) (π : AdaptiveProtocol 1 Unit Bool NetQ' NetR' View')
    (S : AdaptiveAdversary 1 Unit Bool NetQ' NetR' View' AdvQ' AdvR') (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode π S askOnceEnv.toAdaptive κ z).eval =
      (adaptiveExec mode π (adaptiveDummyAdversary S.initial NetQ' NetR')
        askOnceEnv.toAdaptive κ z).eval := by
  rw [adaptiveExec_eq_adaptiveExec_dummy mode π S, adaptiveExec_dummyAdversary,
    adaptiveExec_dummyAdversary]
  have habs :
      absorbAdaptiveAdversary S askOnceEnv.toAdaptive κ z =
        ProbOracleComp.sample (S.machine κ).init >>= fun _ => askOnceEnv.toAdaptive κ z := by
    dsimp only [absorbAdaptiveAdversary, Machine.link, liftAdaptiveAdversary,
      Environment.toAdaptive, askOnceEnv]
    refine congrArg (ProbOracleComp.sample (S.machine κ).init >>= ·) (funext fun sS => ?_)
    change Prod.fst <$> (Machine.liftRight (adaptivePartySpec 1 Unit Bool) (S.machine κ)).runFrom
        (liftPartyQuery ((Option.getD · false) <$> ProbOracleComp.query
          (spec := execSpec 1 Unit Bool AdvQ' AdvR') (.inl ((0 : Fin 1), ()))))
        sS = _
    rw [liftPartyQuery_map, liftPartyQuery_query_party]
    uc_norm [Machine.liftRight, liftPartyQuery_map, liftPartyQuery_query_party]
  rw [habs, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  refine congrArg (adaptiveRouter mode π κ (S.initial κ)).init.eval.bind (funext fun s => ?_)
  rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom, ProbOracleComp.runWith_sample_bind,
    PMF.bind_const]

private def readUnitAdaptivePartyBit : ProbOracleComp (partySpec 1 Unit Bool) Bool :=
  (Option.getD · false) <$> ProbOracleComp.query (spec := partySpec 1 Unit Bool) (0, ())

/-- Adaptive hybrid protocol calling party `0` of its single-session subroutine `k` times and
returning the disjunction of the `k` answers, parameterized by `mem : PartyMemory`. -/
def orRepeatAdaptiveHybrid (k : ℕ) (mem : PartyMemory) :
    AdaptiveHybridProtocol 1 Unit Bool Unit Unit Unit Bool Unit where
  machine _ := {
    State := Unit
    init := pure ()
    handle := fun q _ => match q with
      | .inl _ => (fun b => (some b, ())) <$>
          ((List.finRange k).foldlM (fun acc _ => (fun b => acc || b) <$> readUnitAdaptivePartyBit)
            false)
      | .inr _ => pure ((), ()) }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := mem

/-- `orRepeatAdaptiveHybrid k mem` satisfies `ViewStableOnCorrupt` in every memory mode. -/
theorem orRepeatAdaptiveHybrid_viewStable (k : ℕ) (mem : PartyMemory) :
    (orRepeatAdaptiveHybrid k mem).ViewStableOnCorrupt := fun _ _ _ _ _ => rfl

/-- `orRepeatAdaptiveHybrid k mem` makes at most `k` subroutine party calls per activation. -/
theorem orRepeatAdaptiveHybrid_isBounded (k : ℕ) (mem : PartyMemory) (κ : ℕ) :
    ((orRepeatAdaptiveHybrid k mem).machine κ).IsBounded k := by
  refine ⟨(OracleComp.IsCostBounded.pure () 0).mono (Nat.zero_le k), fun q _ => ?_⟩
  rcases q with p | u
  · dsimp only [orRepeatAdaptiveHybrid, StateT.run]
    have hread : OracleComp.IsQueryBounded readUnitAdaptivePartyBit 1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
    have hfold : OracleComp.IsQueryBounded
        ((List.finRange k).foldlM (fun acc _ => (fun b => acc || b) <$> readUnitAdaptivePartyBit)
          false) ((List.finRange k).length * 1) :=
      OracleComp.IsCostBounded.foldlM
        (fun _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr hread) false _
    rw [List.length_finRange, Nat.mul_one] at hfold
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hfold
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le k)

private def coinStepAdaptiveProto (coin : ProbComp Bool) (mem : PartyMemory) :
    AdaptiveProtocol 1 Unit Bool Unit Unit Unit where
  machine _ := {
    State := Unit
    init := pure ()
    handle := fun q _ => match q with
      | .inl _ => (fun b => (some b, ())) <$> ProbOracleComp.sample coin
      | .inr _ => pure ((), ()) }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := mem

private theorem coinStepAdaptiveProto_viewStable (coin : ProbComp Bool) (mem : PartyMemory) :
    (coinStepAdaptiveProto coin mem).ViewStableOnCorrupt := fun _ _ _ _ _ => rfl

/-- Adaptive `1`-party protocol drawing a fresh `1 / 2 ^ L` Bernoulli bit on each honest party
query. -/
noncomputable def bernStepAdaptiveProto (L : ℕ) (mem : PartyMemory) :
    AdaptiveProtocol 1 Unit Bool Unit Unit Unit :=
  coinStepAdaptiveProto (ProbComp.sampleZeroCoin L) mem

/-- Adaptive stateless `1`-party reference protocol returning `false` on every party query. -/
def falseStepAdaptiveProto (mem : PartyMemory) :
    AdaptiveProtocol 1 Unit Bool Unit Unit Unit :=
  coinStepAdaptiveProto (pure false) mem

/-- `bernStepAdaptiveProto L mem` satisfies `ViewStableOnCorrupt`. -/
theorem bernStepAdaptiveProto_viewStable (L : ℕ) (mem : PartyMemory) :
    (bernStepAdaptiveProto L mem).ViewStableOnCorrupt :=
  coinStepAdaptiveProto_viewStable _ mem

/-- `falseStepAdaptiveProto mem` satisfies `ViewStableOnCorrupt`. -/
theorem falseStepAdaptiveProto_viewStable (mem : PartyMemory) :
    (falseStepAdaptiveProto mem).ViewStableOnCorrupt :=
  coinStepAdaptiveProto_viewStable _ mem

/-- **Adaptive subroutine upper bound (`≤ qZ * (1 / 2 ^ L)`)**: `bernStepAdaptiveProto L mem` and
`falseStepAdaptiveProto mem` are `AdaptiveEnvWithin`-indistinguishable against the dummy adversary
with error `qZ * (1 / 2 ^ L)` for every `mode`, `C₀`, and `mem`. -/
theorem bernStepAdaptiveProto_dummy_indistinguishableWithin (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin 1)) (L : ℕ) (mem : PartyMemory) :
    Game.IndistinguishableWithin
      (adaptiveWorld mode (bernStepAdaptiveProto L mem) (adaptiveDummyAdversary C₀ _ _))
      (adaptiveWorld mode (falseStepAdaptiveProto mem) (adaptiveDummyAdversary C₀ _ _))
      AdaptiveEnvWithin (fun _ qZ => (qZ : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L)) := by
  intro κ qZ test hZ
  have hN : ProbOracleComp.IsQueryBounded (test.env κ test.aux) qZ :=
    hZ.of_le fun q => by cases q <;> simp
  have hstep : ∀ (κ' : ℕ) q (s : Unit), CloseTo
      ((Machine.closeEval
        ((((bernStepAdaptiveProto L mem).machine κ').handle q).run s)).map
        (Prod.map id (cast rfl)))
      (Machine.closeEval
        ((((falseStepAdaptiveProto mem).machine κ').handle q).run (cast rfl s)))
      ((((1 : ℝ≥0) / 2 ^ L : ℝ≥0) : ℝ≥0∞)) := fun κ' q s => by
    rcases q with ⟨i, u⟩ | u
    · change CloseTo
        ((Machine.closeEval ((fun b => (some b, ())) <$>
            ProbOracleComp.sample (ProbComp.sampleZeroCoin L))).map id)
        (Machine.closeEval ((fun b => (some b, ())) <$> ProbOracleComp.sample (pure false))) _
      rw [PMF.map_id, Machine.closeEval_map, Machine.closeEval_map, Machine.closeEval_sample,
        Machine.closeEval_sample, ProbComp.eval_pure]
      simpa only [PMF.pure_map, ENNReal.coe_div (pow_ne_zero L two_ne_zero), ENNReal.coe_one,
        ENNReal.coe_pow, ENNReal.coe_ofNat] using
        (ProbComp.closeTo_eval_sampleZeroCoin_pure_false L).map (fun b => (some b, ()))
    · change CloseTo ((Machine.closeEval (pure ((), ()))).map id)
        (Machine.closeEval (pure ((), ()))) _
      rw [Machine.closeEval_pure, PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
  have hrun := Machine.indistinguishableWithin_run
    (M₁ := fun κ' => adaptiveRouter mode (bernStepAdaptiveProto L mem) κ' (C₀ κ'))
    (M₂ := fun κ' => adaptiveRouter mode (falseStepAdaptiveProto mem) κ' (C₀ κ'))
    (δ := fun _ => (0 : ℝ≥0)) (ε := fun _ => (1 : ℝ≥0) / 2 ^ L) (fun _ => id)
    (fun κ' => by
      change CloseTo
        ((ProbComp.eval (pure (AdaptiveRouterState.mk () (C₀ κ') fun _ => [()]))).map id)
        (ProbComp.eval (pure (AdaptiveRouterState.mk () (C₀ κ') fun _ => [()]))) _
      rw [ProbComp.eval_pure, PMF.map_id]
      exact (CloseTo.refl _).mono zero_le)
    (fun κ' q s => closeTo_closeEval_adaptiveRouter_handle (mode := mode)
      (P₁ := bernStepAdaptiveProto L mem) (P₂ := falseStepAdaptiveProto mem) (C₀ κ') κ' id
      (fun _ _ => rfl) (fun _ _ _ => rfl) rfl (hstep κ') q s)
    κ qZ (fun _ => test.env κ test.aux) hN
  simpa only [adaptiveWorld, adaptiveExec_dummyAdversary, zero_add] using hrun

private theorem foldlM_pmf_or_true (p : PMF Bool) {k : ℕ} (l : List (Fin k)) :
    l.foldlM (m := PMF) (fun acc _ => PMF.map (fun b => acc || b) p) true = PMF.pure true := by
  induction l with
  | nil => rfl
  | cons _ js ih => simp [List.foldlM_cons, pmf_norm, ih]

private theorem foldlM_pmf_or_pure_false {k : ℕ} (l : List (Fin k)) (acc : Bool) :
    l.foldlM (m := PMF) (fun a _ => PMF.map (fun b => a || b) (PMF.pure false)) acc =
      PMF.pure acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons _ js ih =>
    rw [List.foldlM_cons, PMF.pure_map]
    simp only [bind, PMF.pure_bind, Bool.or_false, ih]

private theorem foldlM_pmf_or_false_apply_false (p : PMF Bool) {k : ℕ} (l : List (Fin k)) :
    (l.foldlM (m := PMF) (fun acc _ => PMF.map (fun b => acc || b) p) false) false =
      (p false) ^ l.length := by
  induction l with
  | nil => simp [List.foldlM_nil]
  | cons _ js ih =>
    simp only [List.foldlM_cons, List.length_cons, pow_succ', bind, PMF.bind_map, PMF.bind_apply,
      tsum_fintype, Fintype.sum_bool, Function.comp_def, Bool.false_or, foldlM_pmf_or_true,
      PMF.pure_apply, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, ih, mul_comm]

private theorem liftSubParty_map {n : ℕ} {SubIn SubOut AdvQ AdvR α β : Type} (f : α → β)
    (program : ProbOracleComp (partySpec n SubIn SubOut) α) :
    liftSubParty (AdvQ := AdvQ) (AdvR := AdvR) (f <$> program) =
      f <$> liftSubParty (AdvQ := AdvQ) (AdvR := AdvR) program :=
  OracleComp.interpret_map _ _ _

private theorem absorbAdaptiveHybrid_orRepeat {k : ℕ} (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin 1)) (memρ : PartyMemory) (κ : ℕ) :
    absorbAdaptiveHybrid (NQ := Unit) (NR := Unit)
      (View₁ := Unit) mode C₀ (orRepeatAdaptiveHybrid k memρ) askOnceEnv.toAdaptive κ [] =
      if 0 ∈ C₀ κ then pure false else
        liftSubParty (AdvQ := AdaptiveNetQ 1 Unit Unit)
          (AdvR := AdaptiveNetR Bool Unit Unit)
          ((List.finRange k).foldlM
            (fun acc _ => (fun b => acc || b) <$> readUnitAdaptivePartyBit) false) := by
  dsimp only [absorbAdaptiveHybrid, Machine.link, Environment.toAdaptive, askOnceEnv]
  rw [show (absorbAdaptiveMachine (NQ := Unit) (NR := Unit) (View₁ := Unit)
      mode (C₀ κ) (orRepeatAdaptiveHybrid k memρ) κ).init =
      pure (AdaptiveRouterState.mk () (C₀ κ) (fun _ => [()])) from by
    simp [absorbAdaptiveMachine, orRepeatAdaptiveHybrid, hybridRouterInit]]
  uc_norm
  change Prod.fst <$> (absorbAdaptiveMachine mode (C₀ κ) (orRepeatAdaptiveHybrid k memρ) κ).runFrom
      (liftPartyQuery ((Option.getD · false) <$> ProbOracleComp.query
        (spec := execSpec 1 Unit Bool _ _) (.inl ((0 : Fin 1), ())))) _ = _
  rw [liftPartyQuery_map, liftPartyQuery_query_party]
  uc_norm
  by_cases h0 : 0 ∈ C₀ κ <;>
    simp only [absorbAdaptiveMachine, orRepeatAdaptiveHybrid, StateT.run, h0,
      ↓reduceIte, liftSubParty_map] <;>
    uc_norm
  simp only [Option.getD, bind_pure]

private theorem eval_adaptiveExec_compose_orRepeat_of_mem (mode : CorruptionMode) {k : ℕ}
    (memρ : PartyMemory) (π : AdaptiveProtocol 1 Unit Bool Unit Unit Unit)
    (hπ_view : π.ViewStableOnCorrupt)
    (S : AdaptiveAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (AdaptiveHybridView Unit Unit)
      (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)))
    (κ : ℕ) (h0 : 0 ∈ S.initial κ) :
    (adaptiveExec mode (composeAdaptive (orRepeatAdaptiveHybrid k memρ) π)
        S askOnceEnv.toAdaptive κ []).eval =
      PMF.pure false := by
  rw [eval_adaptiveExec_askOnce_eq_dummy,
    adaptiveExec_compose_dummy mode S.initial (orRepeatAdaptiveHybrid k memρ) π
      (orRepeatAdaptiveHybrid_viewStable k memρ) hπ_view askOnceEnv.toAdaptive κ [],
    adaptiveExec_dummyAdversary, absorbAdaptiveHybrid_orRepeat,
    Machine.eval_run_eq_bind_closeEval]
  simp only [h0, ↓reduceIte, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map,
    PMF.bind_const]

private theorem eval_runFrom_liftSubParty_foldlM {NQ NR View' T : Type}
    (M : Machine OracleSpec.empty (adaptiveProtocolSpec 1 Unit Bool NQ NR View'))
    (inv : M.State → Prop) (proj : M.State → T) (step : T → PMF (Bool × T))
    (hstep : ∀ s, inv s →
      (Machine.closeEval ((M.handle (.inl (.party 0 ()))).run s)).map
        (fun x => (x.1.getD false, proj x.2)) = step (proj s))
    (hinv_step : ∀ s r s', inv s →
      (r, s') ∈ (Machine.closeEval ((M.handle (.inl (.party 0 ()))).run s)).support → inv s')
    {k : ℕ} (l : List (Fin k)) (acc : Bool) (s : M.State) (hs : inv s) :
    (Machine.closeEval (M.runFrom (liftSubParty (AdvQ := AdaptiveNetQ 1 Unit NQ)
        (AdvR := AdaptiveNetR Bool NR View')
        (l.foldlM (fun a _ => (fun b => a || b) <$> readUnitAdaptivePartyBit) acc)) s)).map
      Prod.fst =
    (l.foldlM (m := PMF) (fun (p : Bool × T) _ =>
        PMF.map (fun (r : Bool × T) => (p.1 || r.1, r.2)) (step p.2)) (acc, proj s)).map
      Prod.fst := by
  induction l generalizing acc s with
  | nil => simp [liftSubParty_pure, Machine.runFrom_pure, Machine.closeEval_pure]
  | cons _ js ih =>
    rw [List.foldlM_cons, readUnitAdaptivePartyBit, liftSubParty_bind, liftSubParty_map,
      liftSubParty_map, liftSubParty_query, List.foldlM_cons]
    uc_norm [PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _
      (fun x : Option Bool × M.State => (js.foldlM (m := PMF) (fun (p : Bool × T) _ =>
        PMF.map (fun (r : Bool × T) => (p.1 || r.1, r.2)) (step p.2))
        (acc || x.1.getD false, proj x.2)).map Prod.fst)
      fun ⟨r, s'⟩ hmem => ih (acc || r.getD false) s' (hinv_step s r s' hs hmem)).trans ?_
    rw [← hstep s hs, PMF.bind_map]
    rfl

private theorem support_adaptiveRouter_party0_corrupt
    (mode : CorruptionMode) (π : AdaptiveProtocol 1 Unit Bool Unit Unit Unit)
    (C : Finset (Fin 1)) (h0 : 0 ∉ C) (κ : ℕ)
    (s : (adaptiveRouter mode π κ C).State) (hs : s.corrupted = C)
    {r : Option Bool} {s' : (adaptiveRouter mode π κ C).State}
    (hmem : (r, s') ∈ (Machine.closeEval (((adaptiveRouter mode π κ C).handle
      (.inl (.party 0 ()))).run s)).support) :
    s'.corrupted = C := by
  dsimp only [adaptiveRouter] at s s'
  simp only [adaptiveRouter, StateT.run, hs, h0, ↓reduceIte, Machine.closeEval_bind,
    Machine.closeEval_pure] at hmem
  have hmem := (PMF.mem_support_bind_iff _ _ _).mp hmem
  rcases hmem with ⟨_, -, h2⟩
  cases (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h2)).2
  rfl

private theorem eval_adaptiveExec_compose_orRepeat_foldlM
    (mode : CorruptionMode) {k : ℕ} (memρ : PartyMemory)
    (π : AdaptiveProtocol 1 Unit Bool Unit Unit Unit)
    (hπ_view : π.ViewStableOnCorrupt)
    (S : AdaptiveAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (AdaptiveHybridView Unit Unit)
      (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)))
    (κ : ℕ) (h0 : 0 ∉ S.initial κ) {T : Type}
    (proj : AdaptiveRouterState (π.machine κ).State Unit 1 → T)
    (s₀ : AdaptiveRouterState (π.machine κ).State Unit 1) (hs₀ : s₀.corrupted = S.initial κ)
    (hinit : (adaptiveRouter mode π κ (S.initial κ)).init.eval = PMF.pure s₀)
    (step : T → PMF (Bool × T))
    (hstep : ∀ s : AdaptiveRouterState (π.machine κ).State Unit 1, s.corrupted = S.initial κ →
      (Machine.closeEval (((adaptiveRouter mode π κ (S.initial κ)).handle
          (.inl (.party 0 ()))).run s)).map (fun x => (x.1.getD false, proj x.2)) = step (proj s)) :
    (adaptiveExec mode (composeAdaptive (orRepeatAdaptiveHybrid k memρ) π)
        S askOnceEnv.toAdaptive κ []).eval =
      ((List.finRange k).foldlM (m := PMF) (fun (p : Bool × T) _ =>
          PMF.map (fun (r : Bool × T) => (p.1 || r.1, r.2)) (step p.2)) (false, proj s₀)).map
        Prod.fst := by
  rw [eval_adaptiveExec_askOnce_eq_dummy,
    adaptiveExec_compose_dummy mode S.initial (orRepeatAdaptiveHybrid k memρ) π
      (orRepeatAdaptiveHybrid_viewStable k memρ) hπ_view askOnceEnv.toAdaptive κ [],
    adaptiveExec_dummyAdversary, Machine.eval_run_eq_bind_closeEval,
    absorbAdaptiveHybrid_orRepeat]
  uc_norm! [h0, ↓reduceIte, hinit]
  exact eval_runFrom_liftSubParty_foldlM (adaptiveRouter mode π κ (S.initial κ))
    (fun s' => s'.corrupted = S.initial κ) proj step hstep
    (fun _ _ _ hc' hm =>
      support_adaptiveRouter_party0_corrupt mode π (S.initial κ) h0 κ _ hc' hm)
    (List.finRange k) false s₀ hs₀

private theorem foldlM_pmf_unit_step {k : ℕ} (p : PMF Bool) (l : List (Fin k)) (acc : Bool) :
    ((l.foldlM (m := PMF) (fun (q : Bool × Unit) _ =>
        PMF.map (fun (r : Bool × Unit) => (q.1 || r.1, r.2))
          (PMF.map (fun b => (b, ())) p)) (acc, ())).map Prod.fst) =
      l.foldlM (m := PMF) (fun a _ => PMF.map (fun b => a || b) p) acc := by
  induction l generalizing acc with
  | nil => simp [List.foldlM_nil]
  | cons _ js ih =>
    rw [List.foldlM_cons, List.foldlM_cons, PMF.map_comp]
    simp only [bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
    exact congrArg p.bind (funext fun b => ih (acc || b))

private theorem eval_adaptiveExec_compose_orRepeat_coinStep
    (mode : CorruptionMode) {k : ℕ} (coin : ProbComp Bool) (memρ memσ : PartyMemory)
    (S : AdaptiveAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (AdaptiveHybridView Unit Unit)
      (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)))
    (κ : ℕ) (h0 : 0 ∉ S.initial κ) :
    (adaptiveExec mode (composeAdaptive (orRepeatAdaptiveHybrid k memρ)
        (coinStepAdaptiveProto coin memσ)) S askOnceEnv.toAdaptive κ []).eval =
      (List.finRange k).foldlM (m := PMF) (fun acc _ => PMF.map (fun b => acc || b) coin.eval)
        false := by
  rw [eval_adaptiveExec_compose_orRepeat_foldlM mode memρ (coinStepAdaptiveProto coin memσ)
      (coinStepAdaptiveProto_viewStable coin memσ) S κ h0 (fun _ => ())
      ⟨(), S.initial κ, fun _ => [()]⟩ rfl
      (by
        dsimp only [adaptiveRouter, coinStepAdaptiveProto, AdaptiveProtocol.applyInitialCorruptions]
        rw [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_pure])
      (fun _ => PMF.map (fun b => (b, ())) coin.eval)
      (fun s hs => by
        dsimp only [adaptiveRouter, coinStepAdaptiveProto, StateT.run]
        simp only [hs, h0, ↓reduceIte, Machine.closeEval_bind, Machine.closeEval_map,
          Machine.closeEval_sample, Machine.closeEval_pure, PMF.map_bind, PMF.pure_map]
        rw [PMF.bind_map]
        rfl)]
  exact foldlM_pmf_unit_step coin.eval (List.finRange k) false

private theorem eval_adaptiveExec_compose_orRepeat_falseStep
    (mode : CorruptionMode) {k : ℕ} (memρ memσ : PartyMemory)
    (S : AdaptiveAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (AdaptiveHybridView Unit Unit)
      (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)))
    (κ : ℕ) :
    (adaptiveExec mode (composeAdaptive (orRepeatAdaptiveHybrid k memρ)
        (falseStepAdaptiveProto memσ)) S askOnceEnv.toAdaptive κ []).eval =
      PMF.pure false := by
  by_cases h0 : 0 ∈ S.initial κ
  · exact eval_adaptiveExec_compose_orRepeat_of_mem mode memρ (falseStepAdaptiveProto memσ)
      (falseStepAdaptiveProto_viewStable memσ) S κ h0
  · rw [falseStepAdaptiveProto, eval_adaptiveExec_compose_orRepeat_coinStep mode (pure false)
        memρ memσ S κ h0, ProbComp.eval_pure, foldlM_pmf_or_pure_false]

/-- **Exact adaptive single-session error amplification (`= 1 - (1 - 1 / 2 ^ L) ^ k`)**: against
ANY (possibly unbounded) adaptive simulator `S`, `1`-call `askOnceEnv.toAdaptive` distinguishes
`composeAdaptive (orRepeatAdaptiveHybrid k memρ) (bernStepAdaptiveProto L memσ)` vs
`composeAdaptive (orRepeatAdaptiveHybrid k memρ) (falseStepAdaptiveProto memσ)` with exact
advantage `1 - (1 - 1 / 2 ^ L) ^ k` (including when `0 ∈ S.initial κ`, where `hideal` still
outputs `false`). -/
theorem adaptiveAdvantage_compose_bernStep_eq (mode : CorruptionMode) (k L : ℕ)
    (memρ memσ : PartyMemory)
    (S : AdaptiveAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (AdaptiveHybridView Unit Unit)
      (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)))
    (κ : ℕ) :
    Game.advantage
        (adaptiveWorld mode
          (composeAdaptive (orRepeatAdaptiveHybrid k memρ) (bernStepAdaptiveProto L memσ))
          (adaptiveDummyAdversary (fun _ => ∅) _ _) ⟨askOnceEnv.toAdaptive, []⟩ κ)
        (adaptiveWorld mode
          (composeAdaptive (orRepeatAdaptiveHybrid k memρ) (falseStepAdaptiveProto memσ))
          S ⟨askOnceEnv.toAdaptive, []⟩ κ) =
      1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k := by
  have hreal :
      adaptiveWorld mode
          (composeAdaptive (orRepeatAdaptiveHybrid k memρ) (bernStepAdaptiveProto L memσ))
          (adaptiveDummyAdversary (fun _ => ∅) _ _) ⟨askOnceEnv.toAdaptive, []⟩ κ =
        (List.finRange k).foldlM (m := PMF)
          (fun acc _ => PMF.map (fun b => acc || b) (ProbComp.sampleZeroCoin L).eval) false :=
    eval_adaptiveExec_compose_orRepeat_coinStep mode (ProbComp.sampleZeroCoin L) memρ memσ
      (adaptiveDummyAdversary (fun _ => ∅) _ _) κ (Finset.notMem_empty 0)
  have hideal :
      adaptiveWorld mode
          (composeAdaptive (orRepeatAdaptiveHybrid k memρ) (falseStepAdaptiveProto memσ))
          S ⟨askOnceEnv.toAdaptive, []⟩ κ =
        PMF.pure false :=
    eval_adaptiveExec_compose_orRepeat_falseStep mode memρ memσ S κ
  have hfalse :
      (adaptiveWorld mode
          (composeAdaptive (orRepeatAdaptiveHybrid k memρ) (bernStepAdaptiveProto L memσ))
          (adaptiveDummyAdversary (fun _ => ∅) _ _) ⟨askOnceEnv.toAdaptive, []⟩ κ) false =
        (((1 - (1 : ℝ≥0) / 2 ^ L) ^ k : ℝ≥0) : ℝ≥0∞) := by
    rw [hreal, foldlM_pmf_or_false_apply_false, List.length_finRange,
      ProbComp.eval_sampleZeroCoin_false, ENNReal.coe_pow]
  rw [hideal, Game.advantage_pure_false,
    eq_tsub_of_add_eq (Game.succProbability_add_failProbability _), Game.failProbability, hfalse,
    ENNReal.toNNReal_coe]

/-- **Sharpness of the `k`-factor adaptive multiplicative error**: for every `k : ℕ`, `mode`,
`memρ`, `memσ`, and factor `c < k`, there exists `L : ℕ` where `bernStepAdaptiveProto L memσ`
vs `falseStepAdaptiveProto memσ` has dummy-adversary `AdaptiveEnvWithin` error
`qZ * (1 / 2 ^ L)`, yet NO adaptive simulator `S` can achieve error at most `c * (1 / 2 ^ L)` at
`(0, 1)` for `composeAdaptive (orRepeatAdaptiveHybrid k memρ)`. -/
theorem not_composeAdaptive_factor_lt (mode : CorruptionMode) (k : ℕ)
    (memρ memσ : PartyMemory) {c : ℝ≥0} (hc : c < k) :
    ∃ L : ℕ,
      Game.IndistinguishableWithin
        (adaptiveWorld mode (bernStepAdaptiveProto L memσ)
          (adaptiveDummyAdversary (fun _ => ∅) _ _))
        (adaptiveWorld mode (falseStepAdaptiveProto memσ)
          (adaptiveDummyAdversary (fun _ => ∅) _ _))
        AdaptiveEnvWithin (fun _ qZ => (qZ : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L)) ∧
      ∀ S : AdaptiveAdversary 1 Unit Bool
          (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
          (AdaptiveHybridView Unit Unit)
          (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
          (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)),
        ∀ ε_bad : ℕ → ℕ → ℝ≥0, ε_bad 0 1 ≤ c * ((1 : ℝ≥0) / 2 ^ L) →
          ¬ Game.IndistinguishableWithin
              (adaptiveWorld mode
                (composeAdaptive (orRepeatAdaptiveHybrid k memρ) (bernStepAdaptiveProto L memσ))
                (adaptiveDummyAdversary (fun _ => ∅) _ _))
              (adaptiveWorld mode
                (composeAdaptive (orRepeatAdaptiveHybrid k memρ) (falseStepAdaptiveProto memσ))
                S)
              AdaptiveEnvWithin ε_bad := by
  obtain ⟨L, hL⟩ := NNReal.exists_mul_one_div_two_pow_lt_one_sub_pow hc
  refine ⟨L, bernStepAdaptiveProto_dummy_indistinguishableWithin mode (fun _ => ∅) L memσ,
    fun S ε_bad hbad =>
      Game.IndistinguishableWithin.not_of_lt 0 1 ⟨askOnceEnv.toAdaptive, []⟩
        (askOnceEnv_toAdaptive_withinCalls 0 []) ?_⟩
  rw [adaptiveAdvantage_compose_bernStep_eq]
  exact lt_of_le_of_lt hbad hL

@[reducible] private def countStepAdaptiveProto (step : ℕ → Bool × ℕ) (mem : PartyMemory) :
    AdaptiveProtocol 1 Unit Bool Unit Unit Unit where
  machine _ := {
    State := ℕ
    init := pure 0
    handle := fun q c => match q with
      | .inl _ => let r := step c; pure (some r.1, r.2)
      | .inr _ => pure ((), c) }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := mem

private theorem countStepAdaptiveProto_viewStable (step : ℕ → Bool × ℕ) (mem : PartyMemory) :
    (countStepAdaptiveProto step mem).ViewStableOnCorrupt := fun _ _ _ _ _ => rfl

/-- Adaptive `1`-party protocol counting honest queries and returning `true` once the count
reaches `k`. -/
def thresholdAdaptiveProto (k : ℕ) (mem : PartyMemory) :
    AdaptiveProtocol 1 Unit Bool Unit Unit Unit :=
  countStepAdaptiveProto (fun c => (decide (k ≤ c + 1), c + 1)) mem

/-- Adaptive `1`-party counter protocol always returning `false` while maintaining the same count.
-/
def falseCountAdaptiveProto (mem : PartyMemory) :
    AdaptiveProtocol 1 Unit Bool Unit Unit Unit :=
  countStepAdaptiveProto (fun c => (false, c + 1)) mem

/-- `thresholdAdaptiveProto k mem` satisfies `ViewStableOnCorrupt`. -/
theorem thresholdAdaptiveProto_viewStable (k : ℕ) (mem : PartyMemory) :
    (thresholdAdaptiveProto k mem).ViewStableOnCorrupt :=
  countStepAdaptiveProto_viewStable _ mem

/-- `falseCountAdaptiveProto mem` satisfies `ViewStableOnCorrupt`. -/
theorem falseCountAdaptiveProto_viewStable (mem : PartyMemory) :
    (falseCountAdaptiveProto mem).ViewStableOnCorrupt :=
  countStepAdaptiveProto_viewStable _ mem

private theorem countStepRouter_handle_eq (mode : CorruptionMode) (f₁ f₂ : ℕ → Bool)
    (mem : PartyMemory) (κ : ℕ) (C : Finset (Fin 1))
    (q : AdaptivePartyQ 1 Unit ⊕ AdaptiveNetQ 1 Unit Unit) (s : AdaptiveRouterState ℕ Unit 1)
    (hagree : f₁ s.inner = f₂ s.inner) :
    Machine.closeEval
        (((adaptiveRouter mode (countStepAdaptiveProto (fun c => (f₁ c, c + 1)) mem) κ C).handle
          q).run s) =
      Machine.closeEval
        (((adaptiveRouter mode (countStepAdaptiveProto (fun c => (f₂ c, c + 1)) mem) κ C).handle
          q).run s) := by
  dsimp only [adaptiveRouter, countStepAdaptiveProto]
  rcases q with (⟨i, _⟩ | _) | (⟨i, _⟩ | i | _) <;>
    simp [StateT.run, AdaptiveProtocol.recordSnapshot, AdaptiveProtocol.corruptionReport]
  · by_cases hi : i ∈ s.corrupted <;> simp [hi, hagree]
  · by_cases hi : i ∈ s.corrupted <;> simp [hi, hagree]

private theorem countStepRouter_handle_le (mode : CorruptionMode) (f : ℕ → Bool)
    (mem : PartyMemory) (κ : ℕ) (C : Finset (Fin 1))
    (q : AdaptivePartyQ 1 Unit ⊕ AdaptiveNetQ 1 Unit Unit) (s : AdaptiveRouterState ℕ Unit 1)
    {r} {s' : AdaptiveRouterState ℕ Unit 1}
    (hm : (r, s') ∈ (Machine.closeEval (((adaptiveRouter mode
      (countStepAdaptiveProto (fun c => (f c, c + 1)) mem) κ C).handle q).run s)).support) :
    s'.inner ≤ s.inner + 1 := by
  cases mode <;> rcases q with (⟨i, _⟩ | _) | (⟨i, _⟩ | i | _) <;>
    dsimp only [adaptiveRouter, countStepAdaptiveProto, StateT.run] at hm <;>
    (try split_ifs at hm) <;>
    simp only [pure_bind, AdaptiveProtocol.recordSnapshot, AdaptiveProtocol.corruptionReport,
      Machine.closeEval_pure, PMF.support_pure] at hm <;>
    exact le_of_eq_of_le (congrArg (fun p : _ × AdaptiveRouterState ℕ Unit 1 => p.2.inner) hm)
      (by dsimp only; omega)

/-- **Below-`k`-calls adaptive dummy indistinguishability (`0` error for `qZ < k`)**: against any
dummy-adversary adaptive environment making fewer than `k` calls (`AdaptiveEnvWithin κ qZ` with
`qZ < k`), `thresholdAdaptiveProto k mem` is identically distributed (`0` error) to
`falseCountAdaptiveProto mem` for every `mode`, `C₀`, and `mem`. -/
theorem thresholdAdaptiveProto_dummy_indistinguishableWithin (mode : CorruptionMode)
    (C₀ : ℕ → Finset (Fin 1)) (k : ℕ) (mem : PartyMemory) :
    Game.IndistinguishableWithin
      (adaptiveWorld mode (thresholdAdaptiveProto k mem) (adaptiveDummyAdversary C₀ _ _))
      (adaptiveWorld mode (falseCountAdaptiveProto mem) (adaptiveDummyAdversary C₀ _ _))
      AdaptiveEnvWithin (fun _ qZ => if qZ < k then 0 else 1) := by
  intro κ qZ test hZ
  by_cases hlt : qZ < k
  · simp only [hlt, ↓reduceIte, nonpos_iff_eq_zero, adaptiveWorld, adaptiveExec_dummyAdversary]
    have hinit (step : ℕ → Bool × ℕ) :
        (adaptiveRouter mode (countStepAdaptiveProto step mem) κ (C₀ κ)).init.eval =
          PMF.pure (AdaptiveRouterState.mk 0 (C₀ κ) fun _ => [()]) := by
      simp [adaptiveRouter, countStepAdaptiveProto, AdaptiveProtocol.applyInitialCorruptions,
        ProbComp.eval_pure]
    rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval,
      thresholdAdaptiveProto, falseCountAdaptiveProto, hinit, hinit]
    uc_norm! [Machine.closeEval_runFrom]
    have hq : ProbOracleComp.IsQueryBounded (test.env κ test.aux) qZ :=
      hZ.of_le fun q => by cases q <;> simp
    let mkO : (ℕ → Bool) → (q : AdaptivePartyQ 1 Unit ⊕ AdaptiveNetQ 1 Unit Unit) →
        AdaptiveRouterState ℕ Unit 1 →
        PMF (adaptiveExecSpec 1 Unit Bool (AdaptiveNetQ 1 Unit Unit)
            (AdaptiveNetR Bool Unit Unit) q × AdaptiveRouterState ℕ Unit 1) :=
      fun f q s => Machine.closeEval
        (((adaptiveRouter mode (countStepAdaptiveProto (fun c => (f c, c + 1)) mem) κ
          (C₀ κ)).handle q).run s)
    let o₁ := mkO (fun c => decide (k ≤ c + 1))
    let o₂ := mkO (fun _ => false)
    have hcomm :=
      (ProbOracleComp.IsQueryBounded.run_interpret_bind_comm_of_invariant
        o₁ (fun _ : Unit => o₂) (fun _ => PMF.pure ()) id (fun rem s => s.inner + rem < k)
        (fun _ _ h => by omega)
        (fun rem q s hinv => by
          have heq : o₁ q s = o₂ q s := countStepRouter_handle_eq mode (fun c => decide (k ≤ c + 1))
            (fun _ => false) mem κ (C₀ κ) q s (decide_eq_false (by omega))
          refine ⟨by simp [heq, PMF.map, Function.comp_def], fun ans s' hm' => ?_⟩
          rw [heq] at hm'
          have hle := countStepRouter_handle_le mode (fun _ => false) mem κ (C₀ κ) q s hm'
          omega)
        hq (show (⟨0, C₀ κ, fun _ => [()]⟩ :
          AdaptiveRouterState ℕ Unit 1).inner + qZ < k by simp; omega)).1
    have hrun : ProbOracleComp.runWith o₁ (test.env κ test.aux)
          { inner := 0, corrupted := C₀ κ, trace := fun _ => [()] } =
        ProbOracleComp.runWith o₂ (test.env κ test.aux)
          { inner := 0, corrupted := C₀ κ, trace := fun _ => [()] } := by
      rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
      have hmap := congrArg (PMF.map Prod.snd) hcomm
      simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.mk.eta,
        PMF.bind_pure, id] using hmap
    change Game.advantage ((ProbOracleComp.runWith o₁ (test.env κ test.aux) _).map Prod.fst)
      ((ProbOracleComp.runWith o₂ (test.env κ test.aux) _).map Prod.fst) = 0
    rw [hrun]
    exact Game.advantage_self _
  · simp only [hlt, ↓reduceIte]
    exact Game.advantage_le_one _ _

private theorem foldlM_pmf_countStep {k : ℕ} (step : ℕ → Bool × ℕ)
    (l : List (Fin k)) (acc : Bool) (c : ℕ) :
    ((l.foldlM (m := PMF) (fun (p : Bool × ℕ) _ =>
        PMF.map (fun (r : Bool × ℕ) => (p.1 || r.1, r.2)) (PMF.pure (step p.2))) (acc, c)).map
      Prod.fst) =
      PMF.pure
        (l.foldl (fun (p : Bool × ℕ) _ => (p.1 || (step p.2).1, (step p.2).2)) (acc, c)).1 := by
  induction l generalizing acc c with
  | nil => simp [List.foldlM_nil]
  | cons _ js ih =>
    rw [List.foldlM_cons, List.foldl_cons, PMF.pure_map]
    simp only [bind, PMF.pure_bind]
    exact ih (acc || (step c).1) (step c).2

private theorem eval_adaptiveExec_compose_orRepeat_countStep
    (mode : CorruptionMode) {k : ℕ} (step : ℕ → Bool × ℕ) (memρ memσ : PartyMemory)
    (S : AdaptiveAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (AdaptiveHybridView Unit Unit)
      (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)))
    (κ : ℕ) (h0 : 0 ∉ S.initial κ) :
    (adaptiveExec mode (composeAdaptive (orRepeatAdaptiveHybrid k memρ)
        (countStepAdaptiveProto step memσ)) S askOnceEnv.toAdaptive κ []).eval =
      PMF.pure
        ((List.finRange k).foldl
          (fun (p : Bool × ℕ) _ => (p.1 || (step p.2).1, (step p.2).2)) (false, 0)).1 := by
  rw [eval_adaptiveExec_compose_orRepeat_foldlM mode memρ (countStepAdaptiveProto step memσ)
      (countStepAdaptiveProto_viewStable step memσ) S κ h0
      (fun (s : AdaptiveRouterState _ Unit 1) => s.inner)
      ⟨0, S.initial κ, fun _ => [()]⟩ rfl
      (by
        simp [adaptiveRouter, countStepAdaptiveProto, AdaptiveProtocol.applyInitialCorruptions,
          ProbComp.eval_pure])
      (fun c => PMF.pure (step c))
      (fun s hs => by
        dsimp only [adaptiveRouter, countStepAdaptiveProto, StateT.run]
        simp only [hs, h0, ↓reduceIte, Machine.closeEval_bind, Machine.closeEval_pure,
          PMF.pure_bind, PMF.pure_map, Option.getD_some]
        rfl)]
  exact foldlM_pmf_countStep step (List.finRange k) false 0

private theorem eval_adaptiveExec_compose_orRepeat_falseCount
    (mode : CorruptionMode) {k : ℕ} (memρ memσ : PartyMemory)
    (S : AdaptiveAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (AdaptiveHybridView Unit Unit)
      (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)))
    (κ : ℕ) :
    (adaptiveExec mode (composeAdaptive (orRepeatAdaptiveHybrid k memρ)
        (falseCountAdaptiveProto memσ)) S askOnceEnv.toAdaptive κ []).eval =
      PMF.pure false := by
  by_cases h0 : 0 ∈ S.initial κ
  · exact eval_adaptiveExec_compose_orRepeat_of_mem mode memρ (falseCountAdaptiveProto memσ)
      (falseCountAdaptiveProto_viewStable memσ) S κ h0
  · rw [falseCountAdaptiveProto, eval_adaptiveExec_compose_orRepeat_countStep mode _ memρ memσ
        S κ h0, foldl_falseCount_fst]

/-- **Exact adaptive absorbed-budget break (`= 1`)**: for `1 ≤ k`, `mode`, `memρ`, `memσ`, and
ANY (possibly unbounded) adaptive simulator `S`, `1`-call `askOnceEnv.toAdaptive` distinguishes
`composeAdaptive (orRepeatAdaptiveHybrid k memρ) (thresholdAdaptiveProto k memσ)` from
`composeAdaptive (orRepeatAdaptiveHybrid k memρ) (falseCountAdaptiveProto memσ)` with exact
advantage `= 1`. -/
theorem adaptiveAdvantage_compose_threshold_eq_one (mode : CorruptionMode) {k : ℕ} (hk : 1 ≤ k)
    (memρ memσ : PartyMemory)
    (S : AdaptiveAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (AdaptiveHybridView Unit Unit)
      (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit)))
    (κ : ℕ) :
    Game.advantage
        (adaptiveWorld mode
          (composeAdaptive (orRepeatAdaptiveHybrid k memρ) (thresholdAdaptiveProto k memσ))
          (adaptiveDummyAdversary (fun _ => ∅) _ _) ⟨askOnceEnv.toAdaptive, []⟩ κ)
        (adaptiveWorld mode
          (composeAdaptive (orRepeatAdaptiveHybrid k memρ) (falseCountAdaptiveProto memσ))
          S ⟨askOnceEnv.toAdaptive, []⟩ κ) =
      1 := by
  have hreal :
      adaptiveWorld mode
          (composeAdaptive (orRepeatAdaptiveHybrid k memρ) (thresholdAdaptiveProto k memσ))
          (adaptiveDummyAdversary (fun _ => ∅) _ _) ⟨askOnceEnv.toAdaptive, []⟩ κ =
        PMF.pure true := by
    rw [adaptiveWorld, thresholdAdaptiveProto,
      eval_adaptiveExec_compose_orRepeat_countStep mode _ memρ memσ
        (adaptiveDummyAdversary (fun _ => ∅) _ _) κ (Finset.notMem_empty 0),
      foldl_threshold_fst, Bool.false_or, List.length_finRange, Nat.zero_add]
    have hne : (List.finRange k).isEmpty = false := by
      cases k with
      | zero => omega
      | succ k' => simp [List.finRange_succ]
    simp [hne]
  have hideal :
      adaptiveWorld mode
          (composeAdaptive (orRepeatAdaptiveHybrid k memρ) (falseCountAdaptiveProto memσ))
          S ⟨askOnceEnv.toAdaptive, []⟩ κ =
        PMF.pure false :=
    eval_adaptiveExec_compose_orRepeat_falseCount mode memρ memσ S κ
  rw [hreal, hideal, Game.advantage_pure_false]
  simp [Game.succProbability]

/-- **Linear `≥ k` lower bound on the absorbed budget at `qZ = 1`**: by
`thresholdAdaptiveProto_dummy_indistinguishableWithin`, `thresholdAdaptiveProto k memσ` has error
`0` against `falseCountAdaptiveProto memσ` below `k` calls, while `orRepeatAdaptiveHybrid k memρ`
makes `k` subroutine calls per activation. A composed bound charging this error at an absorbed
budget `qSub qZ k` with `qSub 1 k < k` would claim error `0` for `1`-call `askOnceEnv.toAdaptive`,
contradicting `adaptiveAdvantage_compose_threshold_eq_one` across every `mode`, `memρ`, `memσ`, and
(possibly unbounded) adaptive simulator `S`.

The hypothesis `qSub 1 k < k` forces `1 ≤ k`; because `askOnceEnv.toAdaptive` makes `1` outer
call, this bounds the absorbed budget linearly at `qZ = 1` (`≥ k`) and does not separate the mixed
term `qZ * qρ` of `adaptiveAbsorbBound` from linear `qρ` (compare
`CompositionConcrete.not_compose_threshold_of_budget_lt`). -/
theorem not_composeAdaptive_threshold_of_budget_lt (mode : CorruptionMode)
    {k : ℕ} {qSub : ℕ → ℕ → ℕ} (hlt : qSub 1 k < k)
    (memρ memσ : PartyMemory)
    (S : AdaptiveAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (AdaptiveHybridView Unit Unit)
      (AdaptiveNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (AdaptiveNetR Bool (Unit ⊕ RoutedNetR Bool Unit) (AdaptiveHybridView Unit Unit))) :
    ¬ Game.IndistinguishableWithin
        (adaptiveWorld mode
          (composeAdaptive (orRepeatAdaptiveHybrid k memρ) (thresholdAdaptiveProto k memσ))
          (adaptiveDummyAdversary (fun _ => ∅) _ _))
        (adaptiveWorld mode
          (composeAdaptive (orRepeatAdaptiveHybrid k memρ) (falseCountAdaptiveProto memσ))
          S)
        AdaptiveEnvWithin (fun _ qZ => if qSub qZ k < k then 0 else 1) :=
  Game.IndistinguishableWithin.not_of_lt 0 1 ⟨askOnceEnv.toAdaptive, []⟩
    (askOnceEnv_toAdaptive_withinCalls 0 []) (by
      rw [adaptiveAdvantage_compose_threshold_eq_one mode (Nat.one_le_of_lt hlt) memρ memσ S 0]
      simp [hlt])

end Cslib.Crypto.Protocols.UC
