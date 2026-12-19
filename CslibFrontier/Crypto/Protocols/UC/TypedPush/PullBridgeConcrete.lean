/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridge
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Sampling Budgets and Completion for `UC.TypedPush.PullBridge`

This module equips the statically typed pull-to-push bridge
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`) with its first concrete
non-asymptotic layer: reachable-run sampling-call budgets (`isQueryBounded_run_ucTypedPushSystem`)
and zero-timeout completion at a sufficient scheduler step budget
(`ucPullBridgeFuel`, `eval_run_ucTypedPushSystem_none_eq_zero`) (toward `#11047`; original library
infrastructure, no cited theorem).

Timeout-game transfers, single-session composition, and fuel/fractional sharpness separations are
deferred to follow-up layers under `#11047` so game and timeout constructors can be reconciled with
`#13235` under one shared interface.

## Model and scope

* **Sufficient scheduler step budget (`ucPullBridgeFuel`):**
  `ucPullBridgeFuel bZ tA := 2 * bZ * (tA + 1) + 1` packages a sufficient scheduler step budget
  for `eval_run_ucTypedPushSystem` when the environment makes at most `bZ` external queries and
  each adversary activation makes at most `tA` external queries. This is a sufficient budget rather
  than a per-instance minimum (for example, a pure deciding environment finishes in `1` step even
  when admissible `bZ = 1, tA = 1` gives `5`). Private coin draws happen inside a single
  activation and do not consume additional scheduler steps (`ProbOracleComp.IsQueryBounded`).
* **Reachable-run sampling budgets:** `ucEnvComp` and `ucAdvComp` store arbitrary continuations in
  their state types, so `TypedPush.isQueryBounded_run` cannot apply directly. Instead, via
  `UC.isCostBounded_advance`, `UC.mem_support_advance_wait_isCostBounded`
  (`CslibFrontier/Crypto/Protocols/UC/PullAdvance.lean`), and
  `OracleComp.IsCostBounded.bind_on_support`
  (`CslibFrontier/Languages/Probabilistic/QueryCount/Support.lean`), `isBounded_ucProtoComp`
  preserves protocol sampling budgets with zero overhead, `isQueryBounded_ucEnvComp_handle` and
  `isQueryBounded_ucAdvComp_handle` bound one step and preserve continuation budgets, and
  `isQueryBounded_run_ucTypedPushSystem` bounds the total sampling calls of any `fuel`-step run.
* **Completion at sufficient fuel:** `eval_run_ucTypedPushSystem_none_eq_zero` certifies zero
  timeout probability `(run (ucTypedPushSystem π A C Z κ) z fuel).eval none = 0` once
  `ucPullBridgeFuel bZ tA ≤ fuel`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.ucPullBridgeFuel`: sufficient pull-to-push scheduler step
  budget `2 * bZ * (tA + 1) + 1`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.isBounded_ucProtoComp`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_ucEnvComp_handle`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_ucAdvComp_handle`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_step_ucTypedPushSystem`,
  `Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_ucTypedPushSystem`: component-level and
  single-step preservation, plus reachable-run sampling budget for `ucTypedPushSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_ucTypedPushSystem_none_eq_zero`: zero timeout
  probability once `fuel` meets the sufficient scheduler budget `ucPullBridgeFuel bZ tA`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

section Budgets

/-- Sufficient scheduler step budget `2 * bZ * (tA + 1) + 1` guaranteeing zero timeout probability
in `eval_run_ucTypedPushSystem` when the environment makes at most `bZ` external queries and each
adversary activation makes at most `tA` external queries (private draws inside an activation do
not consume extra scheduler steps). -/
@[expose] def ucPullBridgeFuel (bZ tA : ℕ) : ℕ :=
  2 * bZ * (tA + 1) + 1

/-- Wrapping a `tP`-call-bounded protocol in `ucProtoComp` preserves the sampling budget `tP` with
zero overhead for every static corruption set `C`. -/
theorem isBounded_ucProtoComp {n : ℕ} {In Out NetQ NetR : Type}
    {π : UC.Protocol n In Out NetQ NetR} {κ tP : ℕ} {C : Finset (Fin n)}
    (hπ : (π κ C).IsBounded tP) :
    (ucProtoComp π κ C).IsBounded tP := by
  refine ⟨hπ.1, fun ⟨p, q⟩ sP => ?_⟩
  cases p
  · rcases q with ⟨i, x⟩
    simp only [ucProtoComp, bind_pure_comp, OracleComp.isCostBounded_map_iff]
    refine Machine.isQueryBounded_closeProgram ?_
    by_cases hi : i ∈ C
    · rw [UC.corruptRouter_handle_inl_of_mem _ _ hi]
      exact .pure _ tP
    · rw [UC.corruptRouter_handle_inl_of_notMem _ _ hi]
      exact hπ.2 (.inl (i, x)) sP
  · simp only [ucProtoComp, bind_pure_comp, OracleComp.isCostBounded_map_iff]
    refine Machine.isQueryBounded_closeProgram ?_
    rcases q with ⟨i, x⟩ | q
    · by_cases hi : i ∈ C
      · rw [UC.corruptRouter_handle_inr_inl_of_mem _ _ hi]
        uc_norm
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hπ.2 (.inl (i, x)) sP)
      · rw [UC.corruptRouter_handle_inr_inl_of_notMem _ _ hi]
        exact .pure _ tP
    · rw [UC.corruptRouter_handle_inr_inr]
      uc_norm
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hπ.2 (.inr q) sP)

/-- Single-activation sampling bound and continuation-budget preservation for `ucEnvComp Z κ`:
whenever a `.start` delivery supplies a `tZ`-bounded environment run and any saved continuation is
`tZ`-bounded, handling `d` makes at most `tZ` sampling calls and every reachable next continuation
remains `tZ`-bounded. -/
theorem isQueryBounded_ucEnvComp_handle {n : ℕ} {In Out AdvQ AdvR : Type}
    {Z : UC.Environment n In Out AdvQ AdvR} {κ tZ : ℕ}
    {d : EnvDelivery (ucEnvSig n In Out AdvQ AdvR)}
    {sE : Option (UCEnvCont n In Out AdvQ AdvR)}
    (hstart : ∀ z, d = .start z → OracleComp.IsQueryBounded (Z κ z) tZ)
    (hsE : ∀ q cont, sE = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ) :
    ((ucEnvComp Z κ).handle d sE).IsQueryBounded tZ ∧
      ∀ y ∈ ((ucEnvComp Z κ).handle d sE).eval.support,
        ∀ q cont, y.2 = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ := by
  have h_adv {prog : ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool}
      (hp : OracleComp.IsQueryBounded prog tZ) :
      (ucEnvAction <$> UC.advance prog).IsQueryBounded tZ ∧
        ∀ y ∈ (ucEnvAction <$> UC.advance prog).eval.support,
          ∀ q cont, y.2 = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ := by
    refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (UC.isCostBounded_advance hp),
      fun y hy q cont hcont => ?_⟩
    supp_cases hy with ⟨cs, hcs, rfl⟩
    cases cs with
    | done b => simp [ucEnvAction] at hcont
    | wait q' k =>
      have ⟨rfl, hk⟩ : q' = q ∧ HEq k cont := by
        rcases q' with p | q' <;>
          simpa only [ucEnvAction, Option.some.injEq, Sigma.mk.injEq] using hcont
      cases eq_of_heq hk
      exact fun r => ((UC.mem_support_advance_wait_isCostBounded hp hcs).2 r).mono (Nat.sub_le _ 1)
  have h_pure :
      (pure (EnvOutcome.decide false, sE) :
        ProbComp (EnvOutcome (ucEnvSig n In Out AdvQ AdvR) ×
          Option (UCEnvCont n In Out AdvQ AdvR))).IsQueryBounded tZ ∧
      ∀ y ∈ (pure (EnvOutcome.decide false, sE) :
        ProbComp (EnvOutcome (ucEnvSig n In Out AdvQ AdvR) ×
          Option (UCEnvCont n In Out AdvQ AdvR))).eval.support,
        ∀ q cont, y.2 = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ :=
    ⟨.pure _ tZ, fun y hy q cont hcont => by
      supp_cases hy
      exact hsE q cont hcont⟩
  rcases d with z | ⟨p, m⟩ | _
  · exact h_adv (hstart z rfl)
  · cases p <;> rcases sE with _ | ⟨_ | _, cont⟩ <;>
      first | exact h_adv (hsE _ _ rfl m) | exact h_pure
  · exact h_pure

/-- Single-activation sampling bound and continuation-budget preservation for `ucAdvComp A κ C`:
when `(A κ C).IsBounded tA` and any suspended continuation is `tA`-bounded, handling `inp` makes
at most `tA` sampling calls and every reachable next continuation remains `tA`-bounded. -/
theorem isQueryBounded_ucAdvComp_handle {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR} {κ tA : ℕ} {C : Finset (Fin n)}
    (hA : (A κ C).IsBounded tA)
    (inp : PortInput (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State)
    (hsA : ∀ cont, sA = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA) :
    ((ucAdvComp A κ C).handle inp sA).IsQueryBounded tA ∧
      ∀ y ∈ ((ucAdvComp A κ C).handle inp sA).eval.support,
        ∀ cont, y.2 = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA := by
  have h_adv {sub : ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ)
      (UC.RoutedNetR Out NetR)) (AdvR × (A κ C).State)}
      (hsub : OracleComp.IsQueryBounded sub tA) :
      (ucAdvAction (AdvQ := AdvQ) <$> UC.advance sub).IsQueryBounded tA ∧
        ∀ y ∈ (ucAdvAction (AdvQ := AdvQ) <$> UC.advance sub).eval.support,
          ∀ cont, y.2 = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA := by
    refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (UC.isCostBounded_advance hsub),
      fun y hy cont hcont => ?_⟩
    supp_cases hy with ⟨cs, hcs, rfl⟩
    cases cs with
    | done res =>
      cases res
      simp [ucAdvAction] at hcont
    | wait rq k =>
      simp only [ucAdvAction, UCAdvState.waiting.injEq] at hcont
      subst hcont
      exact fun rr =>
        ((UC.mem_support_advance_wait_isCostBounded hsub hcs).2 rr).mono (Nat.sub_le _ 1)
  have h_pure :
      (pure (PushOutcome.yield, sA) :
        ProbComp (PushOutcome (ucAdvSig n In Out NetQ NetR AdvQ AdvR) ×
          UCAdvState n In Out NetQ NetR AdvR (A κ C).State)).IsQueryBounded tA ∧
      ∀ y ∈ (pure (PushOutcome.yield, sA) :
        ProbComp (PushOutcome (ucAdvSig n In Out NetQ NetR AdvQ AdvR) ×
          UCAdvState n In Out NetQ NetR AdvR (A κ C).State)).eval.support,
        ∀ cont, y.2 = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA :=
    ⟨.pure _ tA, fun y hy cont hcont => by
      supp_cases hy
      exact hsA cont hcont⟩
  rcases inp with ⟨p, m⟩
  cases p <;> cases sA
  · exact h_adv (hA.2 m _)
  · exact h_pure
  · exact h_pure
  · exact h_adv (hsA _ rfl m)

/-- Single-step sampling bound and reachable-state invariant preservation for
`ucTypedPushSystem π A C Z κ`: from any reachable `(ts, st)` whose saved continuations are bounded
by `tZ` and `tA`, one scheduler step makes at most `max tZ (max tA tP)` sampling calls and
preserves the reachability invariant on every supported successor. -/
theorem isQueryBounded_step_ucTypedPushSystem {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {π : UC.Protocol n In Out NetQ NetR} {A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {C : Finset (Fin n)} {Z : UC.Environment n In Out AdvQ AdvR} {κ tP tA tZ : ℕ}
    {z : List Bool} (hπ : (π κ C).IsBounded tP) (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ)
    (x : SchedulerState (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR) ×
      SystemState (ucTypedPushSystem π A C Z κ))
    (hx : (∀ z', x.1.token = .env (.start z') → z' = z) ∧
      (∀ q cont, x.2.env = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ) ∧
      (∀ cont, x.2.node .adv = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA)) :
    (step (ucTypedPushSystem π A C Z κ) x.1 x.2).IsQueryBounded (max tZ (max tA tP)) ∧
      ∀ y ∈ (step (ucTypedPushSystem π A C Z κ) x.1 x.2).eval.support,
        (∀ z', y.1.token = .env (.start z') → z' = z) ∧
        (∀ q cont, y.2.env = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ) ∧
        (∀ cont, y.2.node .adv = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA) := by
  rcases x with ⟨ts, st⟩
  rcases hx with ⟨hts, hE, hAdv⟩
  cases ho : ts.output with
  | some b =>
    simp only [step, ho]
    exact ⟨.pure _ _, fun y hy => by
      supp_cases hy
      exact ⟨hts, hE, hAdv⟩⟩
  | none =>
    cases ht : ts.token with
    | env d =>
      have he := isQueryBounded_ucEnvComp_handle (Z := Z) (κ := κ) (tZ := tZ)
        (fun z' hd => (hts z' (ht.trans (congrArg ActiveToken.env hd))) ▸ hZ) hE
      simp only [step, ho, ht, bind_pure_comp]
      refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (he.1.mono (by omega)), fun y hy => ?_⟩
      supp_cases hy with ⟨⟨o, e'⟩, hsup, rfl⟩
      refine ⟨fun z' hz => ?_, he.2 _ hsup, hAdv⟩
      cases o with
      | decide _ => exact hts z' hz
      | emit p _ =>
        cases p <;> simp [ucTypedPushSystem, execSystem, typed_push_simps, pushWiring,
          ActiveToken.ofDest] at hz
    | node i inp =>
      by_cases hhal : i ∈ ts.halted
      · simp only [step, ho, ht, hhal, ↓reduceIte]
        exact ⟨.pure _ _, fun y hy => by
          supp_cases hy
          exact ⟨fun _ hz => by simp at hz, hE, hAdv⟩⟩
      · have hns : ∀ (j : PushRole) (o : PushOutcome (ucNodeSig n In Out NetQ NetR AdvQ AdvR j))
            (z' : List Bool), (ts.stepNode (ucWiring n In Out NetQ NetR AdvQ AdvR) j o).token ≠
              .env (.start z') := fun j o z' => by
          cases o with
          | yield | halt => simp [typed_push_simps]
          | emit p _ => cases j <;> cases p <;> simp [typed_push_simps, ucWiring, pushWiring,
              ActiveToken.ofDest]
        simp only [step, ho, ht, hhal, ↓reduceIte, bind_pure_comp]
        cases i with
        | proto =>
          refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr
            (((isBounded_ucProtoComp hπ).2 inp (st.node .proto)).mono (by omega)), fun y hy => ?_⟩
          supp_cases hy with ⟨⟨o, sP'⟩, _, rfl⟩
          exact ⟨fun z' hz => absurd hz (hns .proto o z'), hE, hAdv⟩
        | adv =>
          have ha := isQueryBounded_ucAdvComp_handle hA inp (st.node .adv) hAdv
          refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (ha.1.mono (by omega)),
            fun y hy => ?_⟩
          supp_cases hy with ⟨⟨o, sA'⟩, hsup, rfl⟩
          exact ⟨fun z' hz => absurd hz (hns .adv o z'), hE, ha.2 _ hsup⟩

/-- **Reachable-run sampling budget for `ucTypedPushSystem`:** when `π κ C`, `A κ C`, and `Z κ z`
are call-bounded by `tP`, `tA`, and `tZ`, every `fuel`-step run of `ucTypedPushSystem π A C Z κ`
makes at most `tA + tP + fuel * max tZ (max tA tP)` sampling calls, for every `fuel : ℕ`
(including partial fuel below `ucPullBridgeFuel`). -/
theorem isQueryBounded_run_ucTypedPushSystem {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {π : UC.Protocol n In Out NetQ NetR} {A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {C : Finset (Fin n)} {Z : UC.Environment n In Out AdvQ AdvR} {κ tP tA tZ : ℕ}
    {z : List Bool} (hπ : (π κ C).IsBounded tP) (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).IsQueryBounded
      (tA + tP + fuel * max tZ (max tA tP)) := by
  let S := ucTypedPushSystem π A C Z κ
  have hinit : (initSystem S).IsQueryBounded (tA + tP) := by
    unfold initSystem
    dsimp only [FinEnum.card, FinEnum.equiv]
    refine ((OracleComp.IsCostBounded.pure _ 0).bind fun _ => ?_).mono (Nat.zero_add _).le
    rw [OracleComp.pi_succ, OracleComp.pi_succ, OracleComp.pi_zero]
    have ha : ((S.comp (pushRoleEquivFin2.symm 0)).init).IsQueryBounded tA :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr hA.1
    have hp : ((S.comp (pushRoleEquivFin2.symm (Fin.succ 0))).init).IsQueryBounded tP := hπ.1
    simpa only [Nat.add_zero] using (ha.bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (hp.bind fun _ =>
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ 0))).bind fun _ => .pure _ 0
  have hiter : ∀ (f : ℕ) (x : SchedulerState _ _ × SystemState S),
      (∀ z', x.1.token = .env (.start z') → z' = z) ∧
      (∀ q cont, x.2.env = some ⟨q, cont⟩ → ∀ r, OracleComp.IsQueryBounded (cont r) tZ) ∧
      (∀ cont, x.2.node .adv = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) tA) →
      (runFrom S f x.1 x.2).IsQueryBounded (f * max tZ (max tA tP)) := by
    intro f
    induction f with
    | zero => exact fun _ _ => by simpa only [typed_push_simps, Nat.zero_mul] using .pure _ 0
    | succ f ih =>
      intro x hx
      rw [runFrom_succ]
      have hst := isQueryBounded_step_ucTypedPushSystem hπ hA hZ x hx
      exact (hst.1.bind_on_support fun y hy =>
        ih y (hst.2 y (by rwa [ProbComp.support_eval]))).mono (by rw [Nat.succ_mul, Nat.add_comm])
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (hinit.bind_on_support fun st₀ hst₀ => hiter fuel (SchedulerState.initial z, st₀) ?_)
  rw [← ProbComp.support_eval, eval_init_ucTypedPushSystem] at hst₀
  supp_cases hst₀ with ⟨sA, _, sP, _, rfl⟩
  exact ⟨fun _ h => (EnvDelivery.start.inj (ActiveToken.env.inj h)).symm,
    fun _ _ h => (by cases h), fun _ h => (by cases h)⟩

/-- Once `fuel` meets `ucPullBridgeFuel bZ tA`, the timeout probability of `ucTypedPushSystem`
is exactly zero. -/
theorem eval_run_ucTypedPushSystem_none_eq_zero {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).eval none = 0 := by
  rw [eval_run_ucTypedPushSystem π A C Z κ z hZ hA hfuel, PMF.map_apply]
  simp

end Budgets

end Cslib.Crypto.Protocols.UC.TypedPush
