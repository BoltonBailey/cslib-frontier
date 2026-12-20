/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition.Internal
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Single-session adaptive UC composition: simulator check-step internals

Internal subroutine-network simulation (`SubNetRel`, `closeEval_checkStatusStep_le`), composed
simulator step equations (`adaptiveExecMachine_compose_inl_party`,
`adaptiveExecMachine_hybridSim_*`), `CheckSimRel` outer step (`checkSim_outer_step`), and
`initCheckEnv` under `Cslib.Crypto.Protocols.UC.AdaptiveCompositionInternal`. Privately imported by
`AdaptiveComposition.Regroup` and never re-exported on the public `AdaptiveComposition` surface.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AdaptiveCompositionInternal

open OracleComp (sumHandler)
open Machine (closeEval closeEval_bind_le)
open scoped ENNReal NNReal

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ : Type}
  {NQ NR NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ AdvQ AdvR α β : Type}

/-! ### Subroutine network simulation (`SubNetRel` and `closeEval_checkStatusStep_le`) -/

private abbrev CompProtoSpec (n : ℕ) (In Out NetQ NetR SubIn SubOut NQ NR Viewρ View : Type) :=
  adaptiveProtocolSpec n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ)
    (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View)

private def simSubHandler (expectedC : Finset (Fin n)) :
    (q : AdaptiveNetQ n SubIn NQ₂) →
      ProbOracleComp (CompProtoSpec n In Out NetQ NetR SubIn SubOut NQ₂ NR₂ Viewρ View₂)
        (AdaptiveNetR SubOut NR₂ View₂)
  | .party j subX => toSubPartyReply <$> ProbOracleComp.query
      (spec := CompProtoSpec n In Out NetQ NetR SubIn SubOut NQ₂ NR₂ Viewρ View₂)
      (.inr (.net (.inr (.inl (j, subX)))))
  | .net nq => toSubNetReply <$> ProbOracleComp.query
      (spec := CompProtoSpec n In Out NetQ NetR SubIn SubOut NQ₂ NR₂ Viewρ View₂)
      (.inr (.net (.inr (.inr nq))))
  | .corrupt j =>
      if j ∈ expectedC then toSubCorruptReply <$> ProbOracleComp.query
        (spec := CompProtoSpec n In Out NetQ NetR SubIn SubOut NQ₂ NR₂ Viewρ View₂)
        (.inr (.corrupt j))
      else pure (.corrupt none)

private theorem liftAdaptiveNet_liftSimSubNet (expectedC : Finset (Fin n)) {γ : Type}
    (prog : ProbOracleComp (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂)) γ) :
    liftAdaptiveNet (n := n) (In := In) (Out := Out)
        (liftSimSubNet (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ) expectedC prog) =
      OracleComp.interpret
        (sumHandler (fun k => OracleComp.query
            (spec := probOracleSpec
              (CompProtoSpec n In Out NetQ NetR SubIn SubOut NQ₂ NR₂ Viewρ View₂))
            (.inl k))
          (simSubHandler (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
            (Viewρ := Viewρ) expectedC)) prog := by
  dsimp only [liftAdaptiveNet, Machine.liftRightProgram, liftSimSubNet]
  refine (OracleComp.interpret_interpret _ _ prog).trans ?_
  congr 1 with q
  rcases q with k | (⟨j, subX⟩ | j | nq)
  · rfl
  · simp [sumHandler, simSubHandler]
  · dsimp only [sumHandler, simSubHandler]
    split_ifs <;> simp
  · simp [sumHandler, simSubHandler]

/-- Preservation of `OuterRel` when corrupting a fresh party `j ∈ targetC \ C`. -/
abbrev OuterCorruptPreserved (ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ) (κ : ℕ)
    (expectedC targetC : Finset (Fin n)) (OuterRel : Finset (Fin n) → OuterRouterSt ρ κ → Prop) :
    Prop :=
  ∀ C rO j, expectedC ⊆ C → C ⊆ targetC → j ∈ targetC → j ∉ C → OuterRel C rO →
    OuterRel (insert j C)
      { inner := ρ.onCorrupt κ j rO.inner, corrupted := insert j rO.corrupted, trace := rO.trace }

/-- State invariant relating a subroutine router `r₁` with a composed router `r₂` during a
subroutine-network simulator activation targeting corruption set `targetC`. -/
structure SubNetRel (ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ)
    (φ : SubP n SubIn SubOut NQ₂ NR₂ View₂) (κ : ℕ) (expectedC targetC : Finset (Fin n))
    (OuterRel : Finset (Fin n) → OuterRouterSt ρ κ → Prop)
    (r₁ : SubRouterSt φ κ) (r₂ : CompRouterSt ρ φ κ) : Prop where
  /-- Subroutine router state agrees with `r₂.inner.sub` up to `RouterStateRel`. -/
  sub : RouterStateRel φ.memory r₁ r₂.inner.sub
  /-- Corruption sets of the subroutine and composed routers match. -/
  corEq : r₁.corrupted = r₂.corrupted
  /-- Outer router's corruption set matches the composed router's corruption set. -/
  outerCor : r₂.inner.outer.corrupted = r₂.corrupted
  /-- Corruption set has not shrunk below `expectedC`. -/
  expSub : expectedC ⊆ r₁.corrupted
  /-- Corruption set stays contained in `targetC`. -/
  subTarget : r₁.corrupted ⊆ targetC
  /-- Outer router state satisfies `OuterRel` at the current corruption set. -/
  outer : OuterRel r₁.corrupted r₂.inner.outer

section SubNetSim
variable (mode : CorruptionMode) (ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ)
  (φ : SubP n SubIn SubOut NQ₂ NR₂ View₂) (κ : ℕ)

private theorem closeEval_runSubNet_corrupt_step (C₀ expectedC targetC : Finset (Fin n))
    (hstat : mode = .static → targetC = expectedC)
    (OuterRel : Finset (Fin n) → OuterRouterSt ρ κ → Prop)
    (hOuter_corrupt : OuterCorruptPreserved ρ κ expectedC targetC OuterRel)
    (j : Fin n) (r₁ : SubRouterSt φ κ) (r₂ : CompRouterSt ρ φ κ)
    (hR : SubNetRel ρ φ κ expectedC targetC OuterRel r₁ r₂)
    (k₁ : AdaptiveNetR SubOut NR₂ View₂ × SubRouterSt φ κ → ProbOracleComp OracleSpec.empty β)
    (k₂ : AdaptiveNetR SubOut NR₂ View₂ × CompRouterSt ρ φ κ → ProbOracleComp OracleSpec.empty β)
    (y : β)
    (hcont : ∀ r r₁' r₂', SubNetRel ρ φ κ expectedC targetC OuterRel r₁' r₂' →
      closeEval (k₁ (r, r₁')) y ≤ closeEval (k₂ (r, r₂')) y)
    (htrap : ∀ r r₁', ¬ (r₁'.corrupted ⊆ targetC) → closeEval (k₁ (r, r₁')) y = 0) :
    closeEval ((adaptiveRouter mode φ κ C₀).runFrom
        (ProbOracleComp.query (spec := adaptiveProtocolSpec n SubIn SubOut NQ₂ NR₂ View₂)
          (.inr (.corrupt j))) r₁ >>= k₁) y ≤
      closeEval ((adaptiveRouter mode (composeAdaptive ρ φ) κ C₀).runFrom
        (simSubHandler targetC (.corrupt j)) r₂ >>= k₂) y := by
  have hcS : r₂.inner.sub.corrupted = r₂.corrupted := hR.sub.2.1.symm.trans hR.corEq
  dsimp only [simSubHandler]
  by_cases hjT : j ∈ targetC <;> simp only [hjT, ↓reduceIte]
  · by_cases hj₁ : j ∈ r₁.corrupted
    · cases mode <;>
        · uc_norm [adaptiveRouter, composeAdaptive, StateT.run, hj₁, hR.corEq ▸ hj₁, ↓reduceIte,
            toSubCorruptReply, AdaptiveProtocol.corruptionReport,
            hR.sub.corruptionReport (φ.view κ j) j]
          exact hcont _ r₁ r₂ hR
    · cases mode
      · exact absurd (hR.expSub (hstat rfl ▸ hjT)) hj₁
      · have hS' := hR.sub.onCorrupt (φ.onCorrupt κ j) j
        uc_norm [adaptiveRouter, composeAdaptive, StateT.run, hj₁, hR.corEq ▸ hj₁,
          hR.outerCor ▸ hR.corEq ▸ hj₁, hcS ▸ hR.corEq ▸ hj₁, ↓reduceIte,
          toSubCorruptReply, AdaptiveProtocol.corruptionReport,
          hS'.corruptionReport (φ.view κ j) j]
        exact hcont _ _ _ ⟨hS', congrArg (insert j) hR.corEq, congrArg (insert j) hR.outerCor,
          hR.expSub.trans (Finset.subset_insert _ _), Finset.insert_subset hjT hR.subTarget,
          hOuter_corrupt _ _ j hR.expSub hR.subTarget hjT hj₁ hR.outer⟩
  · have hj₁ : j ∉ r₁.corrupted := fun h => hjT (hR.subTarget h)
    cases mode <;> uc_norm [adaptiveRouter, StateT.run, hj₁, ↓reduceIte]
    · exact hcont (.corrupt none) r₁ r₂ hR
    · refine (htrap _ _ ?_).symm ▸ zero_le
      exact fun hsub' => hjT (hsub' (Finset.mem_insert_self j r₁.corrupted))

private theorem closeEval_runSubNet_le {γ : Type} (C₀ expectedC targetC : Finset (Fin n))
    (hstat : mode = .static → targetC = expectedC)
    (OuterRel : Finset (Fin n) → OuterRouterSt ρ κ → Prop)
    (hOuter_corrupt : OuterCorruptPreserved ρ κ expectedC targetC OuterRel)
    (prog : ProbOracleComp (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂)) γ)
    (rφ : SubRouterSt φ κ) (rComp : CompRouterSt ρ φ κ)
    (hinit : SubNetRel ρ φ κ expectedC targetC OuterRel rφ rComp)
    (f : γ × SubRouterSt φ κ → ProbOracleComp OracleSpec.empty β)
    (g : γ × CompRouterSt ρ φ κ → ProbOracleComp OracleSpec.empty β) (y : β)
    (hfg : ∀ a rφ' rComp', SubNetRel ρ φ κ expectedC targetC OuterRel rφ' rComp' →
      rφ'.corrupted = targetC → closeEval (f (a, rφ')) y ≤ closeEval (g (a, rComp')) y)
    (hf_bad : ∀ a rφ', rφ'.corrupted ≠ targetC → closeEval (f (a, rφ')) y = 0) :
    closeEval ((adaptiveRouter mode φ κ C₀).runFrom (liftAdaptiveNet prog) rφ >>= f) y ≤
      closeEval ((adaptiveRouter mode (composeAdaptive ρ φ) κ C₀).runFrom
        (liftAdaptiveNet (liftSimSubNet targetC prog)) rComp >>= g) y := by
  rw [liftAdaptiveNet_liftSimSubNet]
  refine Machine.closeEval_runFrom_interpret_le_intertwine
    (adaptiveRouter mode φ κ C₀) (adaptiveRouter mode (composeAdaptive ρ φ) κ C₀)
    (fun q => ProbOracleComp.query (spec := adaptiveProtocolSpec n SubIn SubOut NQ₂ NR₂ View₂)
      (.inr q))
    (simSubHandler targetC) (fun _ => True) (SubNetRel ρ φ κ expectedC targetC OuterRel)
    (fun r₁ => ¬ r₁.corrupted ⊆ targetC) prog (.of_forall (fun q => by cases q <;> trivial) _)
    rφ rComp hinit f g y
    (fun a r₁ r₂ hR => if heq : r₁.corrupted = targetC then hfg a r₁ r₂ hR heq
      else (hf_bad a r₁ heq).symm ▸ zero_le)
    (fun a r₁ hT => hf_bad a r₁ fun heq => hT (heq ▸ Finset.Subset.rfl))
    (fun q r₁ z _ hT hz => by
      have hcor := corrupted_of_mem_support_adaptiveRouter_handle mode φ κ C₀ (.inr q) r₁
        (Machine.runFrom_query .. ▸ hz)
      cases q with
      | corrupt j =>
        cases mode <;> dsimp only [reduceCtorEq, ↓reduceIte] at hcor
        · exact hcor.symm ▸ hT
        · exact fun hsub' => hT ((Finset.subset_insert _ _).trans (hcor ▸ hsub'))
      | _ => exact hcor.symm ▸ hT)
    fun q r₁ r₂ k₁ k₂ _ hR hcont htrap => ?_
  rcases q with ⟨j, subX⟩ | j | nq
  · uc_norm [simSubHandler, adaptiveRouter, composeAdaptive, StateT.run]
    by_cases hj : j ∈ r₁.corrupted <;>
      simp only [hj, (hR.sub.2.1.symm.trans hR.corEq) ▸ hR.corEq ▸ hj, ↓reduceIte]
    · uc_norm [hR.sub.1]
      exact Probability.PMF.bind_apply_mono_on_support _ y fun ⟨_, s'⟩ _ =>
        hcont _ _ _ { hR with sub := hR.sub.recordSnapshot s' (fun j => φ.view κ j s') }
    · uc_norm
      exact hcont (.party none) r₁ _ { hR with sub := hR.sub }
  · exact closeEval_runSubNet_corrupt_step mode ρ φ κ C₀ expectedC targetC hstat OuterRel
      hOuter_corrupt j r₁ r₂ hR k₁ k₂ y hcont htrap
  · uc_norm [simSubHandler, adaptiveRouter, composeAdaptive, StateT.run, hR.sub.1]
    exact Probability.PMF.bind_apply_mono_on_support _ y fun ⟨_, s'⟩ _ =>
      hcont _ _ _ { hR with sub := hR.sub.recordSnapshot s' (fun j => φ.view κ j s') }

end SubNetSim

open Classical in
/-- Once `absorbAdaptiveCheckMachine` sets `desynced = true`, every subsequent composed step
preserves `desynced = true`. -/
theorem absorbAdaptiveCheckMachine_desynced_preserved {NQ NR View₁ : Type}
    (B : Machine OracleSpec.empty (SubExecSpec n SubIn SubOut NQ NR View₁))
    (mode : CorruptionMode) (C₀ : Finset (Fin n))
    (ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ) (κ : ℕ)
    (q : AdaptivePartyQ n In ⊕ CompNetQ n In NetQ SubIn NQ)
    (s₁ : AbsorbCheckState (ρ.machine κ).State Viewρ n × B.State) (hT : s₁.1.desynced = true)
    {res : CompExecSpec n In Out NetQ NetR SubIn SubOut NQ NR Viewρ View₁ q}
    {sA' : AbsorbCheckState (ρ.machine κ).State Viewρ n} {sB' : B.State}
    (hz : (res, sA', sB') ∈ (closeEval ((((absorbAdaptiveCheckMachine (NQ := NQ) (NR := NR)
      (View₁ := View₁) mode C₀ ρ κ).comp B).handle q).run s₁)).support) :
    sA'.desynced = true := by
  uc_norm [Machine.comp, StateT.run] at hz
  supp_cases hz with ⟨⟨⟨res', sA''⟩, sB''⟩, hrun, hEq⟩
  cases hEq
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | (q | q)) <;>
    dsimp only [absorbAdaptiveCheckMachine, checkOuterStep, checkStatusStep, StateT.run] at hrun <;>
    · try split_ifs at hrun
      all_goals
        uc_norm at hrun
        supp_cases hrun
        simp [hT]

private theorem liftAdaptiveNet_stateT_lift_map_query {Q R γ : Type}
    (q : Q) (f : R → γ) (s : α) :
    liftAdaptiveNet (n := n) (In := In) (Out := Out)
      ((StateT.lift (f <$> ProbOracleComp.query (spec := netSpec Q R) q)).run s) =
      (fun r => (f r, s)) <$> ProbOracleComp.query
        (spec := adaptivePartySpec n In Out ⊕ₒ netSpec Q R) (.inr q) := by
  rw [StateT.run_lift_map]
  simp only [liftAdaptiveNet, Machine.liftRightProgram_map, Machine.liftRightProgram_query]

private theorem adaptiveExecMachine_handle_inr_forward {Q R AdvQ AdvR View : Type}
    (mode : CorruptionMode) (P : AdaptiveProtocol n In Out Q R View)
    (A : AdaptiveAdversary n In Out Q R View AdvQ AdvR) (κ : ℕ)
    (qa : AdvQ) (q : AdaptiveNetQ n In Q) (f : AdaptiveNetR Out R View → AdvR)
    (sA : (A.machine κ).State) (rs : AdaptiveRouterState (P.machine κ).State View n)
    (hA : (A.machine κ).handle qa =
      StateT.lift (f <$> ProbOracleComp.query (spec := netSpec _ _) q)) :
    ((adaptiveExecMachine mode P A κ).handle (.inr qa)).run (sA, rs) =
      (fun x => (f x.1, sA, x.2)) <$>
        ((adaptiveRouter mode P κ (A.initial κ)).handle (.inr q)).run rs := by
  change Equiv.prodAssoc _ _ _ <$> (adaptiveRouter mode P κ (A.initial κ)).runFrom
    (liftAdaptiveNet (((A.machine κ).handle qa).run sA)) rs = _
  rw [hA, liftAdaptiveNet_stateT_lift_map_query]
  uc_norm [Equiv.prodAssoc_apply]

/-! ### Composed simulator step equations and `CheckSimRel` -/

section CheckSim
variable (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
  (ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ) (φ : SubP n SubIn SubOut NQ₂ NR₂ View₂)
  (S_D : SubSim n SubIn SubOut NQ₂ NR₂ View₂ NQ₁ NR₁ View₁) (κ : ℕ)

open Classical in
/-- Composed status-checked absorbed execution machine. -/
noncomputable abbrev CheckCompMachine :=
  (absorbAdaptiveCheckMachine (NQ := NQ₁) (NR := NR₁) (View₁ := View₁) mode (C₀ κ) ρ κ).comp
    (adaptiveExecMachine mode φ S_D κ)

/-- Composed simulator execution machine `adaptiveExecMachine mode (composeAdaptive ρ φ)
(adaptiveHybridSim mode C₀ S_D) κ`. -/
abbrev CompSimMachine :=
  adaptiveExecMachine mode (composeAdaptive ρ φ) (adaptiveHybridSim mode C₀ S_D) κ

/-- Shared post-activation expression for an outer `ρ` activation inside `CompSimMachine`. -/
abbrev composeOuterStep {α' γ' : Type}
    (prog : ProbOracleComp (partySpec n SubIn SubOut) (α' × (ρ.machine κ).State))
    (wrap : α' → γ') (sS : (S_D.machine κ).State) (expC : Finset (Fin n))
    (rComp : CompRouterSt ρ φ κ) :
    ProbOracleComp OracleSpec.empty (γ' × ((S_D.machine κ).State × Finset (Fin n)) ×
      CompRouterSt ρ φ κ) :=
  (subPartyMachine φ κ).runFrom prog rComp.inner.sub >>= fun ⟨⟨out, sρ'⟩, sub'⟩ =>
    pure (wrap out, (sS, expC), (composeAdaptive ρ φ).recordSnapshot κ
      { outer := ρ.recordSnapshot κ sρ' rComp.inner.outer.corrupted rComp.inner.outer.trace
        sub := sub' } rComp.corrupted rComp.trace)

/-- Handler equation for `CompSimMachine` on environment party queries `.inl (.party i x)`. -/
theorem adaptiveExecMachine_compose_inl_party (i : Fin n) (x : In) (sS : (S_D.machine κ).State)
    (expC : Finset (Fin n)) (rComp : CompRouterSt ρ φ κ) :
    ((CompSimMachine mode C₀ ρ φ S_D κ).handle (.inl (.party i x))).run ((sS, expC), rComp) =
      if i ∈ rComp.corrupted then pure (none, (sS, expC), rComp)
      else composeOuterStep ρ φ S_D κ (((ρ.machine κ).handle (.inl (i, x))).run
        rComp.inner.outer.inner) id sS expC rComp := by
  refine (adaptiveExecMachine_handle_inl_party mode (composeAdaptive ρ φ)
    (adaptiveHybridSim mode C₀ S_D) κ i x (sS, expC) rComp).trans ?_
  by_cases hi : i ∈ rComp.corrupted <;> uc_norm [composeAdaptive, hi, ↓reduceIte, StateT.run]

/-- Handler equation for `CompSimMachine` on adversary `.inr (.party i x)` queries. -/
theorem adaptiveExecMachine_hybridSim_party (i : Fin n) (x : In) (sS : (S_D.machine κ).State)
    (expC : Finset (Fin n)) (rComp : CompRouterSt ρ φ κ) :
    ((CompSimMachine mode C₀ ρ φ S_D κ).handle (.inr (.party i x))).run ((sS, expC), rComp) =
      if i ∈ rComp.corrupted then
        composeOuterStep ρ φ S_D κ (((ρ.machine κ).handle (.inl (i, x))).run
          rComp.inner.outer.inner) AdaptiveNetR.party sS expC rComp
      else pure (.party none, (sS, expC), rComp) := by
  rw [adaptiveExecMachine_handle_inr_forward mode (composeAdaptive ρ φ)
    (adaptiveHybridSim mode C₀ S_D) κ (.party i x) (.party i x) toOuterPartyReply (sS, expC) rComp
    rfl]
  by_cases hi : i ∈ rComp.corrupted <;>
    uc_norm [adaptiveRouter, composeAdaptive, hi, ↓reduceIte, StateT.run, toOuterPartyReply]

/-- Handler equation for `CompSimMachine` on outer network queries `.inr (.net (.inl q))`. -/
theorem adaptiveExecMachine_hybridSim_net_inl (q : NetQ) (sS : (S_D.machine κ).State)
    (expC : Finset (Fin n)) (rComp : CompRouterSt ρ φ κ) :
    ((CompSimMachine mode C₀ ρ φ S_D κ).handle (.inr (.net (.inl q)))).run ((sS, expC), rComp) =
      composeOuterStep ρ φ S_D κ (((ρ.machine κ).handle (.inr q)).run rComp.inner.outer.inner)
        (fun r => .net (.inl r)) sS expC rComp := by
  rw [adaptiveExecMachine_handle_inr_forward mode (composeAdaptive ρ φ)
    (adaptiveHybridSim mode C₀ S_D) κ (.net (.inl q)) (.net (.inl q)) toOuterNetReply (sS, expC)
    rComp rfl]
  uc_norm [adaptiveRouter, composeAdaptive, StateT.run, toOuterNetReply]

open Classical in
/-- Monotone intertwining for a status-checked simulator query `checkStatusStep` against the
corresponding lifted `liftSimSubNet` step on the composed router. -/
theorem closeEval_checkStatusStep_le {γ : Type} (C₀' : Finset (Fin n))
    (hinit : S_D.initial κ = C₀')
    (qSub : AdaptiveNetQ n SubIn NQ₁) (sS₁ : (S_D.machine κ).State)
    (rρ rρ' : OuterRouterSt ρ κ) (rφ : SubRouterSt φ κ) (rComp : CompRouterSt ρ φ κ)
    (targetC : Finset (Fin n)) (hcor_rρ' : rρ'.corrupted = targetC)
    (hstat : mode = .static → targetC = rρ.corrupted)
    (OuterRel : Finset (Fin n) → OuterRouterSt ρ κ → Prop)
    (hOuter_corrupt : OuterCorruptPreserved ρ κ rρ.corrupted targetC OuterRel)
    (hinitRel : SubNetRel ρ φ κ rρ.corrupted targetC OuterRel rφ rComp)
    (wrapRes : AdaptiveNetR SubOut NR₁ View₁ → γ)
    (rhsCont : AdaptiveNetR SubOut NR₁ View₁ × (S_D.machine κ).State →
      ProbOracleComp
        (netSpec (CompNetQ n In NetQ SubIn NQ₂) (CompNetR Out NetR SubOut NR₂ Viewρ View₂))
        (γ × (S_D.machine κ).State × Finset (Fin n)))
    (k₁ : γ × AbsorbCheckState (ρ.machine κ).State Viewρ n ×
        (adaptiveExecMachine mode φ S_D κ).State → ProbOracleComp OracleSpec.empty Bool)
    (k₂ : γ × ((S_D.machine κ).State × Finset (Fin n)) × CompRouterSt ρ φ κ →
      ProbOracleComp OracleSpec.empty Bool)
    (hpost : ∀ rSub sS' rφ' rComp', SubNetRel ρ φ κ rρ.corrupted targetC OuterRel rφ' rComp' →
      rφ'.corrupted = targetC →
      closeEval (k₁ (wrapRes rSub, ({ outer := rρ', desynced := false }, sS', rφ'))) true ≤
        closeEval ((adaptiveRouter mode (composeAdaptive ρ φ) κ C₀').runFrom
          (liftAdaptiveNet (rhsCont (rSub, sS'))) rComp' >>=
            fun x => k₂ (Equiv.prodAssoc _ _ _ x)) true)
    (htrap : ∀ r s₁'', s₁''.1.desynced = true → closeEval (k₁ (r, s₁'')) true = 0) :
    closeEval (Equiv.prodAssoc _ _ _ <$> (adaptiveExecMachine mode φ S_D κ).runFrom
        (checkStatusStep qSub false rρ' wrapRes) (sS₁, rφ) >>= k₁) true ≤
      closeEval (Equiv.prodAssoc _ _ _ <$>
        (adaptiveRouter mode (composeAdaptive ρ φ) κ C₀').runFrom
          (liftAdaptiveNet (liftSimSubNet targetC (((S_D.machine κ).handle qSub).run sS₁) >>=
            rhsCont)) rComp >>= k₂) true := by
  subst hinit
  conv_lhs =>
    enter [1, 1]
    tactic => uc_norm [checkStatusStep, Bool.false_or, Equiv.prodAssoc_apply]
    change (Equiv.prodAssoc _ _ _ <$> (adaptiveRouter mode φ κ (S_D.initial κ)).runFrom
      (liftAdaptiveNet (((S_D.machine κ).handle qSub).run sS₁)) rφ) >>= _
    tactic => uc_norm [adaptiveExecMachine, Machine.comp, liftAdaptiveAdversary, Machine.liftRight,
      adaptiveRouter, StateT.run, StateT.lift, Equiv.prodAssoc_apply]
    change (adaptiveRouter mode φ κ (S_D.initial κ)).runFrom
        (liftAdaptiveNet (((S_D.machine κ).handle qSub).run sS₁)) rφ >>= fun ⟨⟨rSub, sS'⟩, rφ'⟩ =>
      k₁ (wrapRes rSub, { outer := rρ', desynced := decide (rφ'.corrupted ≠ rρ'.corrupted) },
        sS', rφ')
  conv_rhs =>
    enter [1, 1]
    rw [show liftAdaptiveNet (liftSimSubNet targetC (((S_D.machine κ).handle qSub).run sS₁) >>=
      rhsCont) = _ from Machine.liftRightProgram_bind ..]
    tactic => uc_norm
  refine closeEval_runSubNet_le mode ρ φ κ (S_D.initial κ) rρ.corrupted targetC
    hstat OuterRel hOuter_corrupt (((S_D.machine κ).handle qSub).run sS₁) rφ rComp hinitRel _ _ true
    (fun ⟨rSub, sS'⟩ rφ' rComp' hR' hcφ' => by
      simp only [hcφ', hcor_rρ', ne_eq, not_true_eq_false, decide_false]
      exact hpost rSub sS' rφ' rComp' hR' hcφ')
    fun ⟨_, _⟩ rφ' hne =>
      htrap _ _ (decide_eq_true fun (h : rφ'.corrupted = rρ'.corrupted) => hne (h.trans hcor_rρ'))

/-- State invariant relating `CheckCompMachine` with `CompSimMachine`. -/
@[expose] def CheckSimRel :
    AbsorbCheckState (ρ.machine κ).State Viewρ n × (S_D.machine κ).State × SubRouterSt φ κ →
    ((S_D.machine κ).State × Finset (Fin n)) × CompRouterSt ρ φ κ → Prop
  | (sA, sS₁, rφ), ((sS₂, expC), rComp) =>
    sA.desynced = false ∧ RouterStateRel ρ.memory sA.outer rComp.inner.outer ∧
      RouterStateRel φ.memory rφ rComp.inner.sub ∧ sS₁ = sS₂ ∧
      expC = sA.outer.corrupted ∧ rComp.corrupted = sA.outer.corrupted ∧
      rφ.corrupted = sA.outer.corrupted

open Classical in
/-- Outer-activation monotone step for `closeEval_absorbAdaptiveHybridCheck_le`. -/
theorem checkSim_outer_step {α' : Type} (q : AdaptivePartyQ n In ⊕ CompNetQ n In NetQ SubIn NQ₁)
    (rρ : OuterRouterSt ρ κ) (sS : (S_D.machine κ).State) (expC : Finset (Fin n))
    (rφ : SubRouterSt φ κ) (rComp : CompRouterSt ρ φ κ)
    (hRel : CheckSimRel ρ φ S_D κ ({ outer := rρ, desynced := false }, sS, rφ) ((sS, expC), rComp))
    (k₁ : CompExecSpec n In Out NetQ NetR SubIn SubOut NQ₁ NR₁ Viewρ View₁ q ×
        (CheckCompMachine mode C₀ ρ φ S_D κ).State → ProbOracleComp OracleSpec.empty Bool)
    (k₂ : CompExecSpec n In Out NetQ NetR SubIn SubOut NQ₁ NR₁ Viewρ View₁ q ×
        (CompSimMachine mode C₀ ρ φ S_D κ).State → ProbOracleComp OracleSpec.empty Bool)
    (hcont : ∀ r s₁' s₂', CheckSimRel ρ φ S_D κ s₁' s₂' →
      closeEval (k₁ (r, s₁')) true ≤ closeEval (k₂ (r, s₂')) true)
    (prog : ProbOracleComp (partySpec n SubIn SubOut) (α' × (ρ.machine κ).State))
    (wrap : α' → CompExecSpec n In Out NetQ NetR SubIn SubOut NQ₁ NR₁ Viewρ View₁ q)
    (hL : ((absorbAdaptiveCheckMachine (NQ := NQ₁) (NR := NR₁) (View₁ := View₁) mode (C₀ κ) ρ
        κ).handle q).run { outer := rρ, desynced := false } =
      checkOuterStep ρ κ prog wrap { outer := rρ, desynced := false })
    (hR : ((CompSimMachine mode C₀ ρ φ S_D κ).handle q).run ((sS, expC), rComp) =
      composeOuterStep ρ φ S_D κ prog wrap sS expC rComp) :
    closeEval (((CheckCompMachine mode C₀ ρ φ S_D κ).handle q).run
        ({ outer := rρ, desynced := false }, sS, rφ) >>= k₁) true ≤
      closeEval (((CompSimMachine mode C₀ ρ φ S_D κ).handle q).run
        ((sS, expC), rComp) >>= k₂) true := by
  obtain ⟨_, hO, hS, _, hexp, hcComp, hcφ⟩ := hRel
  conv_lhs =>
    enter [1, 1, 1]
    rw [machine_comp_handle_run, hL]
    tactic =>
      exact runFrom_adaptiveExecMachine_checkOuterStep mode ρ φ S_D κ prog wrap
        { outer := rρ, desynced := false } sS rφ
  conv_lhs =>
    enter [1, 1]
    tactic => uc_norm
  conv_rhs =>
    enter [1, 1]
    rw [hR]
    tactic => uc_norm
  refine runFrom_subParty_liftSubParty_rel (fun p q => closeEval q true ≤ closeEval p true)
    (fun p f g h => closeEval_bind_le p g f true h) φ mode κ (S_D.initial κ) prog
    rComp.inner.sub rφ hS.symm _ _ fun ⟨out, sρ'⟩ _ _ hSub' _ hCφ =>
    hcont (wrap out) _ _ ⟨rfl, hO.recordSnapshot sρ' (fun j => ρ.view κ j sρ'), hSub'.symm, rfl,
      hexp, hcComp, hCφ.trans hcφ⟩

end CheckSim

/-! ### Initial corruption-set check environment -/

open Classical in
/-- Single-query environment checking whether the initial `.status` equals `C₀ κ`. -/
@[expose] noncomputable def initCheckEnv (C₀ : ℕ → Finset (Fin n)) :
    AdaptiveEnvironment n SubIn SubOut (AdaptiveNetQ n SubIn NQ₁)
      (AdaptiveNetR SubOut NR₁ View₁) :=
  fun κ _ =>
    ProbOracleComp.query (spec := SubExecSpec n SubIn SubOut NQ₁ NR₁ View₁) (.inl .status) >>=
      fun C => pure (decide (C = C₀ κ))

open Classical in
/-- Executing `initCheckEnv C₀` always returns `decide (A.initial κ = C₀ κ)`. -/
theorem eval_exec_initCheckEnv {View : Type} (mode : CorruptionMode)
    (σ : SubP n SubIn SubOut NQ NR View)
    (A : AdaptiveAdversary n SubIn SubOut NQ NR View (AdaptiveNetQ n SubIn NQ₁)
      (AdaptiveNetR SubOut NR₁ View₁))
    (C₀ : ℕ → Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode σ A (initCheckEnv C₀) κ z).eval =
      PMF.pure (decide (A.initial κ = C₀ κ)) := by
  change closeEval ((adaptiveExecMachine mode σ A κ).link (initCheckEnv C₀ κ z)) = _
  uc_norm! [adaptiveExecMachine_link, initCheckEnv, adaptiveExecMachine_handle_inl_status]
  drop_uniform with _s₀
  drop_uniform with _sA
  exact congrArg PMF.pure (decide_eq_decide.mpr Iff.rfl)

end Cslib.Crypto.Protocols.UC.AdaptiveCompositionInternal
