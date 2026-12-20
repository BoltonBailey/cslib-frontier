/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Adaptive
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Static emulation from adaptive emulation (`AdaptiveToStatic`)

Derives `.static`-mode emulation inside the snapshot router (`AdaptiveEmulatesWithin .static`,
`AdaptiveEmulates .static`) from `.adaptive`-mode emulation by clamping adversaries
(`AdaptiveAdversary.clampStatic`) and inspecting post-execution corruption sets via `.status`
(`AdaptiveEmulatesWithin.static_of_adaptive`, `AdaptiveEmulates.static_of_adaptive`).

These reductions are a sanity bridge checking consistency between the `.adaptive` and `.static`
modes inside the snapshot corruption router (`UC.Adaptive`), rather than a theorem stated in
[Canetti2020]: checking whether the simulator corrupted any party outside `A.initial κ` costs one
environment query, shifting the environment-budget argument in `AdaptiveEmulatesWithin` from `pZ`
to `pZ + 1`. Note that `.static` inside the snapshot router is distinct from ordinary static UC
execution (`UC.Emulates` / `UC.exec`): in snapshot `.static` mode, queries `.corrupt i` for
already-corrupted parties `i ∈ A.initial κ` still return corruption reports (and environments may
query `.status`), whereas `Adaptive.lean`'s static specialization (`adaptiveExec_static_ofStatic`)
relates only an explicitly lifted, report-free static adversary (`AdaptiveAdversary.ofStatic`) and
a status-free static environment (`Environment.toAdaptive`) and does not translate an arbitrary
snapshot simulator into an ordinary static one.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open OracleComp (sumHandler)
open Machine (closeEval closeEval_pure closeEval_bind_le mem_support_closeEval_runFrom_invariant)
open scoped ENNReal NNReal

section AdaptiveToStatic

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
variable {NetQ₁ NetR₁ View₁ NetQ₂ NetR₂ View₂ : Type}

/-- Lifting a private uniform-choice query past `adaptivePartySpec n In Out` yields the
corresponding `ProbOracleComp.sample`. -/
theorem liftAdaptiveNet_unifFin {Q R : Type} (k : ℕ) :
    Machine.liftRightProgram (adaptivePartySpec n In Out)
        (OracleComp.query (spec := probOracleSpec (netSpec Q R)) (Sum.inl k)) =
      ProbOracleComp.sample (ProbComp.unifFin k) := by
  simp only [Machine.liftRightProgram, ProbOracleComp.sample, ProbComp.unifFin,
    OracleComp.interpret_query, sumHandler, OracleComp.substitute_query]

/-- Rewrite an adaptive network program to drop `.corrupt i` queries for `i ∉ C₀` (returning
`pure (.corrupt none)`), matching `.static` router behavior. -/
@[expose] def clampNetProgram (C₀ : Finset (Fin n)) {α : Type}
    (program : ProbOracleComp
      (netSpec (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)) α) :
    ProbOracleComp (netSpec (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query (spec := probOracleSpec
        (netSpec (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View))) (Sum.inl k))
      fun q => match q with
        | .party i x => ProbOracleComp.query (.party i x)
        | .corrupt i =>
            if i ∈ C₀ then ProbOracleComp.query (.corrupt i) else pure (.corrupt none)
        | .net nq => ProbOracleComp.query (.net nq))
    program

private abbrev NetProg (n : ℕ) (In Out NetQ NetR View α : Type) :=
  ProbOracleComp (netSpec (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)) α

private abbrev RouterSt (P : AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ) :=
  AdaptiveRouterState (P.machine κ).State View n

private theorem isQueryBounded_clampNetProgram (C₀ : Finset (Fin n)) {α : Type}
    {program : NetProg n In Out NetQ NetR View α} {m : ℕ} (h : program.IsQueryBounded m) :
    (clampNetProgram (n := n) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (View := View) C₀ program).IsQueryBounded m :=
  OracleComp.IsCostBounded.interpret (fun
    | .inr (.corrupt i) => by
      dsimp only [sumHandler, Sum.elim_inr]
      split_ifs
      exacts [OracleComp.IsCostBounded.query _, OracleComp.IsCostBounded.pure _ 1]
    | .inl _ | .inr (.party _ _) | .inr (.net _) => .query _) h

private theorem noNewCorrupt_clampNetProgram (C₀ : Finset (Fin n)) {α : Type}
    (program : NetProg n In Out NetQ NetR View α) :
    NoNewCorruptProgram C₀ (clampNetProgram C₀ program) := by
  induction program using OracleComp.induction with
  | pure _ => exact .pure _
  | query_bind q _ ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    match q with
    | .inr (.corrupt i) =>
      rw [clampNetProgram, OracleComp.interpret_bind, OracleComp.interpret_query]
      dsimp only [sumHandler]
      by_cases hi : i ∈ C₀ <;> simp only [hi, ↓reduceIte, pure_bind]
      exacts [.bind (.query hi) ih, ih (.corrupt none)]
    | .inl _ | .inr (.party _ _) | .inr (.net _) => exact .bind (.query trivial) ih

/-- Clamp an adaptive adversary so it drops any `.corrupt i` query for `i ∉ A.initial κ`. -/
@[expose] def AdaptiveAdversary.clampStatic
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) :
    AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR where
  initial := A.initial
  machine κ := {
    State := (A.machine κ).State
    init := (A.machine κ).init
    handle q s := clampNetProgram (A.initial κ) (((A.machine κ).handle q).run s) }

/-- A clamped adaptive adversary never queries `.corrupt i` for `i ∉ A.initial κ`. -/
theorem AdaptiveAdversary.noNewCorrupt_clampStatic
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) :
    A.clampStatic.NoNewCorrupt :=
  fun κ q s => noNewCorrupt_clampNetProgram (A.initial κ) (((A.machine κ).handle q).run s)

/-- Clamping an adaptive adversary preserves its call budget. -/
theorem AdaptiveAdversary.PolyBounded.clampStatic
    {A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR} {pA : Polynomial ℕ}
    (hA : A.PolyBounded pA) : A.clampStatic.PolyBounded pA := fun κ =>
  ⟨(hA κ).1, fun q s => isQueryBounded_clampNetProgram (A.initial κ) ((hA κ).2 q s)⟩

private def clampRouterHandler (C₀ : Finset (Fin n)) :
    AdaptiveNetQ n In NetQ →
      ProbOracleComp (adaptiveProtocolSpec n In Out NetQ NetR View)
        (AdaptiveNetR Out NetR View)
  | .corrupt i =>
      if i ∈ C₀ then
        ProbOracleComp.query (spec := adaptiveProtocolSpec n In Out NetQ NetR View)
          (.inr (.corrupt i))
      else pure (.corrupt none)
  | q => ProbOracleComp.query (spec := adaptiveProtocolSpec n In Out NetQ NetR View) (.inr q)

private theorem liftAdaptiveNet_clampNetProgram (C₀ : Finset (Fin n)) {α : Type}
    (netProg : NetProg n In Out NetQ NetR View α) :
    liftAdaptiveNet (n := n) (In := In) (Out := Out) (clampNetProgram C₀ netProg) =
      OracleComp.interpret
        (sumHandler
          (fun k => OracleComp.query
            (spec := probOracleSpec (adaptiveProtocolSpec n In Out NetQ NetR View)) (.inl k))
          (clampRouterHandler C₀))
        netProg := by
  dsimp only [liftAdaptiveNet, Machine.liftRightProgram, clampNetProgram]
  refine (OracleComp.interpret_interpret _ _ _).trans <|
    congrArg₂ OracleComp.interpret (funext fun
      | .inl _ => rfl
      | .inr (.party _ _) | .inr (.net _) => ProbOracleComp.interpret_query _ _ _
      | .inr (.corrupt i) => by
        dsimp only [sumHandler, clampRouterHandler]
        split_ifs
        exacts [ProbOracleComp.interpret_query _ _ _, rfl]) rfl

private theorem adaptiveRouter_clamp_step_rel {β : Type}
    (Rel : ProbOracleComp OracleSpec.empty β → ProbOracleComp OracleSpec.empty β → Prop)
    (hbind : ∀ {γ : Type} (p : ProbOracleComp OracleSpec.empty γ) (f g : γ → _),
      (∀ a, Rel (f a) (g a)) → Rel (p >>= f) (p >>= g))
    (mode : CorruptionMode) (P : AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ)
    (C₀ : Finset (Fin n)) (q : AdaptiveNetQ n In NetQ) (rs : RouterSt P κ)
    (hrs : rs.corrupted = C₀) (hq : ∀ i, q = .corrupt i → mode = .adaptive → i ∈ C₀)
    (k₁ k₂ : AdaptiveNetR Out NetR View × RouterSt P κ → ProbOracleComp OracleSpec.empty β)
    (hcont : ∀ r rs', rs'.corrupted = C₀ → Rel (k₁ (r, rs')) (k₂ (r, rs'))) :
    Rel ((adaptiveRouter mode P κ C₀).runFrom (clampRouterHandler C₀ q) rs >>= k₁)
        ((adaptiveRouter mode P κ C₀).runFrom (ProbOracleComp.query (.inr q)) rs >>= k₂) := by
  cases q with
  | party i x =>
    by_cases hi : i ∈ rs.corrupted
    · uc_norm [clampRouterHandler, adaptiveRouter, StateT.run, hi, ↓reduceIte]
      exact hbind _ _ _ fun ⟨out, _⟩ => hcont (.party out) _ hrs
    · uc_norm [clampRouterHandler, adaptiveRouter, StateT.run, hi, ↓reduceIte]
      exact hcont (.party none) rs hrs
  | net nq =>
    uc_norm [clampRouterHandler, adaptiveRouter, StateT.run]
    exact hbind _ _ _ fun ⟨r, _⟩ => hcont (.net r) _ hrs
  | corrupt i =>
    dsimp only [clampRouterHandler]
    by_cases hi : i ∈ C₀ <;> simp only [hi, ↓reduceIte]
    · cases mode <;>
        · uc_norm [adaptiveRouter, StateT.run, show i ∈ rs.corrupted from hrs ▸ hi, ↓reduceIte]
          exact hcont (.corrupt (some (P.corruptionReport κ i rs))) rs hrs
    · cases mode
      · uc_norm [adaptiveRouter, StateT.run, show i ∉ rs.corrupted from hrs ▸ hi, ↓reduceIte]
        exact hcont (.corrupt none) rs hrs
      · exact absurd (hq i rfl rfl) hi

private theorem runFrom_adaptiveRouter_clampNetProgram_static {α β : Type}
    (P : AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ) (C₀ : Finset (Fin n))
    (netProg : NetProg n In Out NetQ NetR View α) (rs : RouterSt P κ) (hrs : rs.corrupted = C₀)
    (f g : α × RouterSt P κ → ProbOracleComp OracleSpec.empty β)
    (hfg : ∀ a rs', rs'.corrupted = C₀ → f (a, rs') = g (a, rs')) :
    ((adaptiveRouter .static P κ C₀).runFrom (liftAdaptiveNet (clampNetProgram C₀ netProg)) rs >>=
        f) =
      ((adaptiveRouter .static P κ C₀).runFrom (liftAdaptiveNet netProg) rs >>= g) := by
  rw [liftAdaptiveNet_clampNetProgram]
  exact Machine.runFrom_interpret_intertwine
    (adaptiveRouter .static P κ C₀) (adaptiveRouter .static P κ C₀)
    (clampRouterHandler C₀)
    (fun q =>
      ProbOracleComp.query (spec := adaptiveProtocolSpec n In Out NetQ NetR View) (.inr q))
    (fun _ => True) (fun rs₁ rs₂ => rs₁ = rs₂ ∧ rs₁.corrupted = C₀)
    netProg (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    rs rs ⟨rfl, hrs⟩ f g (fun a rs₁ _ hR => hR.1 ▸ hfg a rs₁ hR.2)
    fun q rs₁ _ k₁ k₂ _ ⟨rfl, hrs₁⟩ hcont =>
      adaptiveRouter_clamp_step_rel Eq (fun _ _ _ => bind_congr) .static P κ C₀ q rs₁ hrs₁
        (fun _ _ h => by cases h) k₁ k₂ fun r rs' h => hcont r rs' rs' ⟨rfl, h⟩

/-- Clamping `A` does not change `.static` execution. -/
theorem adaptiveExec_static_clampStatic
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    adaptiveExec .static P A.clampStatic Z κ z = adaptiveExec .static P A Z κ z := by
  simp only [adaptiveExec, Machine.run, Machine.link]
  refine congrArg Machine.closeProgram ?_
  uc_norm! [sample_adaptiveExecMachine_init]
  refine bind_congr fun s₀ => bind_congr fun sA =>
    runFrom_adaptiveExecMachine_intertwine .static .static P A.clampStatic A κ Eq
      (fun a sA₁ _ rs _ _ hA hrs hcont => by
        subst hA
        exact runFrom_adaptiveRouter_clampNetProgram_static P κ (A.initial κ)
          (((A.machine κ).handle a).run sA₁) rs hrs _ _ fun res rs' hrs' =>
          hcont res.1 res.2 res.2 rs' rfl hrs')
      (Z κ z) sA sA rfl _ rfl

/-- In `.static` mode, any adversary `A` executes identically to `A.clampStatic` in `.adaptive`
mode. -/
theorem adaptiveExec_static_eq_adaptive_clampStatic
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    adaptiveExec .static P A Z κ z = adaptiveExec .adaptive P A.clampStatic Z κ z :=
  (adaptiveExec_static_clampStatic P A Z κ z).symm.trans
    (adaptiveExec_static_eq_adaptive_of_noCorrupt P A.clampStatic A.noNewCorrupt_clampStatic
      Z κ z)

/-! #### Closing and evaluating joint router states for `static_of_adaptive` -/

private noncomputable def execState (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    {α : Type} (program : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α) (κ : ℕ) :
    PMF (α × ((A.machine κ).State × RouterSt P κ)) :=
  closeEval (ProbOracleComp.sample (adaptiveExecMachine mode P A κ).init >>=
    fun s => (adaptiveExecMachine mode P A κ).runFrom program s)

private def queryStatus : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) (Finset (Fin n)) :=
  ProbOracleComp.query (spec := adaptiveExecSpec n In Out AdvQ AdvR) (.inl .status)

private abbrev statusPostEnv (Z : AdaptiveEnvironment n In Out AdvQ AdvR)
    (C₀ : Finset (Fin n)) (target : Bool) : AdaptiveEnvironment n In Out AdvQ AdvR :=
  fun κ' z' => do
    let b ← Z κ' z'
    let C ← queryStatus
    pure ((b == target) && decide (C = C₀))

private theorem eval_adaptiveExec_eq_execState_map (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode P A Z κ z).eval = (execState mode P A (Z κ z) κ).map Prod.fst := by
  change closeEval _ = (closeEval _).map Prod.fst
  uc_norm [Machine.link]

private theorem eval_adaptiveExec_status_post (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (f : Bool → Finset (Fin n) → Bool)
    (κ : ℕ) (z : List Bool) :
    (adaptiveExec mode P A (fun κ z => do
        let b ← Z κ z
        let C ← queryStatus
        pure (f b C)) κ z).eval =
      (execState mode P A (Z κ z) κ).map fun x => f x.1 x.2.2.corrupted := by
  change closeEval _ = (closeEval _).map _
  have hrun (s : (adaptiveExecMachine mode P A κ).State) :
      Prod.fst <$> (adaptiveExecMachine mode P A κ).runFrom
          (Z κ z >>= fun b => queryStatus >>= fun C => pure (f b C)) s =
        (fun x => f x.1 x.2.2.corrupted) <$>
          (adaptiveExecMachine mode P A κ).runFrom (Z κ z) s := by
    rcases s with ⟨sA, rs⟩
    refine (congrArg (Prod.fst <$> ·) (Machine.runFrom_bind _ _ _ _)).trans <|
      (map_bind _ _ _).trans <|
        (bind_congr fun ⟨b, sA', rs'⟩ => ?_).trans (map_eq_pure_bind _ _).symm
    uc_norm [queryStatus, adaptiveExecMachine_handle_inl_status]
  uc_norm [Machine.link, hrun]

private theorem queriesSatisfy_liftAdaptiveNet {C₀ : Finset (Fin n)} {α : Type}
    {netProg : NetProg n In Out NetQ NetR View α} (hno : NoNewCorruptProgram C₀ netProg) :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun q => match q with | .inr (.corrupt i) => i ∈ C₀ | _ => True)
      (liftAdaptiveNet (n := n) (In := In) (Out := Out) netProg) := by
  induction netProg using OracleComp.induction with
  | pure _ => exact .pure _
  | query_bind q _ ih =>
    simp only [PFunctor.FreeM.bind_eq_bind] at hno ⊢
    have hq := OracleComp.QueriesSatisfy.liftBind_iff.mp hno
    dsimp only [liftAdaptiveNet]
    rcases q with k | q
    · rw [Machine.liftRightProgram_bind, liftAdaptiveNet_unifFin]
      exact .bind (.query trivial) fun a => ih a (hq.2 a)
    · change OracleComp.QueriesSatisfy _
        (Machine.liftRightProgram _ (ProbOracleComp.query q >>= _))
      uc_norm
      refine .bind (.query ?_) fun a => ih a (hq.2 a)
      cases q <;> exact hq.1

private theorem corrupted_rel_of_mem_support_router {α : Type}
    (P : AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ) (C₀ : Finset (Fin n))
    (netProg : NetProg n In Out NetQ NetR View α)
    (InvC : Fin n → Prop) (R : Finset (Fin n) → Finset (Fin n) → Prop)
    (hR_refl : ∀ C, R C C) (hR_trans : ∀ {a b c}, R a b → R b c → R a c)
    (hinv : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun q => match q with | .inr (.corrupt i) => InvC i | _ => True)
      (liftAdaptiveNet (n := n) (In := In) (Out := Out) netProg))
    (hcor : ∀ C i, InvC i → R C (if i ∈ C then C else insert i C))
    (rs : RouterSt P κ) {x : α × RouterSt P κ}
    (hx : x ∈ (closeEval ((adaptiveRouter .adaptive P κ C₀).runFrom
      (liftAdaptiveNet netProg) rs)).support) :
    R rs.corrupted x.2.corrupted := by
  refine mem_support_closeEval_runFrom_invariant (adaptiveRouter .adaptive P κ C₀)
    (fun q => match q with | .inr (.corrupt i) => InvC i | _ => True)
    (fun s₁ s₂ => R s₁.corrupted s₂.corrupted)
    (fun _ => hR_refl _) hR_trans (liftAdaptiveNet netProg) hinv rs hx
    fun q s' y hq hy => ?_
  dsimp only [adaptiveRouter, adaptiveProtocolSpec, adaptivePartySpec, netSpec,
    StateT.run] at s' y hy ⊢
  rcases q with (⟨i, u⟩ | _) | (⟨i, u⟩ | i | nq)
  · by_cases hi : i ∈ s'.corrupted <;> uc_norm [hi, ↓reduceIte] at hy <;> supp_cases hy
    all_goals exact hR_refl _
  · uc_norm at hy
    supp_cases hy
    exact hR_refl _
  · by_cases hi : i ∈ s'.corrupted <;> uc_norm [hi, ↓reduceIte] at hy <;> supp_cases hy
    all_goals exact hR_refl _
  · uc_norm at hy
    supp_cases hy
    by_cases hi : i ∈ s'.corrupted <;> simpa [hi] using hcor s'.corrupted i hq
  · uc_norm at hy
    supp_cases hy
    exact hR_refl _

private theorem corrupted_rel_of_mem_support_execMachine {α : Type}
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) (κ : ℕ)
    (program : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α)
    (InvC : Fin n → Prop) (R : Finset (Fin n) → Finset (Fin n) → Prop)
    (hR_refl : ∀ C, R C C) (hR_trans : ∀ {a b c}, R a b → R b c → R a c)
    (hadv : ∀ a sA', OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun q => match q with | .inr (.corrupt i) => InvC i | _ => True)
      (liftAdaptiveNet (n := n) (In := In) (Out := Out) (((A.machine κ).handle a).run sA')))
    (hcor : ∀ C i, InvC i → R C (if i ∈ C then C else insert i C))
    (sA : (A.machine κ).State) (rs : RouterSt P κ)
    {x : α × ((A.machine κ).State × RouterSt P κ)}
    (hx : x ∈
      (closeEval ((adaptiveExecMachine .adaptive P A κ).runFrom program (sA, rs))).support) :
    R rs.corrupted x.2.2.corrupted := by
  refine mem_support_closeEval_runFrom_invariant (adaptiveExecMachine .adaptive P A κ)
    (fun _ => True) (fun s₁ s₂ => R s₁.2.corrupted s₂.2.corrupted)
    (fun _ => hR_refl _) hR_trans program
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _) (sA, rs) hx
    fun q ⟨sA', rs'⟩ ⟨r, sA'', rs''⟩ _ hy => ?_
  rcases q with (⟨i, u⟩ | _) | a
  · by_cases hi : i ∈ rs'.corrupted <;>
      uc_norm! [adaptiveExecMachine_handle_inl_party, hi, ↓reduceIte] at hy
    · dsimp only [adaptiveExecSpec] at hy
      supp_cases hy
      exact hR_refl _
    · change (r, sA'', rs'') ∈ ((closeEval _).bind fun (a : Option Out × (P.machine κ).State) =>
        PMF.pure (a.1, sA', P.recordSnapshot κ a.2 rs'.corrupted rs'.trace)).support at hy
      supp_cases hy
      exact hR_refl _
  · uc_norm! [adaptiveExecMachine_handle_inl_status] at hy
    dsimp only [adaptiveExecSpec] at hy
    supp_cases hy
    exact hR_refl _
  · uc_norm [adaptiveExecMachine, Machine.comp, liftAdaptiveAdversary, Machine.liftRight,
      adaptiveRouter, StateT.run] at hy
    supp_cases hy with ⟨⟨⟨_, _⟩, _⟩, hz, _, _, rfl⟩
    exact corrupted_rel_of_mem_support_router P κ (A.initial κ) _ InvC R hR_refl hR_trans
      (hadv a sA') hcor rs' hz

/-- Any support state of `adaptiveRouter .adaptive P κ C₀` run on `liftAdaptiveNet netProg`
contains the starting corruption set `rs.corrupted`. -/
theorem corrupted_subset_of_mem_support_router {α : Type}
    (P : AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ) (C₀ : Finset (Fin n))
    (netProg : ProbOracleComp (netSpec (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)) α)
    (rs : AdaptiveRouterState (P.machine κ).State View n)
    {x : α × AdaptiveRouterState (P.machine κ).State View n}
    (hx : x ∈ (closeEval ((adaptiveRouter .adaptive P κ C₀).runFrom
      (liftAdaptiveNet netProg) rs)).support) :
    rs.corrupted ⊆ x.2.corrupted :=
  corrupted_rel_of_mem_support_router P κ C₀ netProg (fun _ => True) (· ⊆ ·)
    (fun _ => Finset.Subset.rfl) Finset.Subset.trans
    (OracleComp.QueriesSatisfy.of_forall (fun q => by rcases q with _ | (_ | _ | _) <;> trivial) _)
    (fun C i _ => by split_ifs <;> simp [Finset.subset_insert]) rs hx

private theorem corrupted_eq_of_mem_support_execState_noNewCorrupt
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) (hno : A.NoNewCorrupt) {α : Type}
    (program : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α) (κ : ℕ)
    {x : α × ((A.machine κ).State × RouterSt P κ)}
    (hx : x ∈ (execState .adaptive P A program κ).support) :
    x.2.2.corrupted = A.initial κ := by
  uc_norm! [execState, sample_adaptiveExecMachine_init] at hx
  supp_cases hx with ⟨s₀, _, sA, _, hx⟩
  exact corrupted_rel_of_mem_support_execMachine P A κ program (· ∈ A.initial κ)
    (fun C₁ C₂ => C₁ = A.initial κ → C₂ = A.initial κ)
    (fun _ h => h) (fun h₁ h₂ hc => h₂ (h₁ hc))
    (fun a sA' => queriesSatisfy_liftAdaptiveNet (hno κ a sA'))
    (fun C i hi hC => by
      subst C
      simp [hi]) sA _ hx rfl

private theorem closeEval_router_adaptive_le_clamp {α β : Type}
    (P : AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ) (C₀ : Finset (Fin n))
    (netProg : NetProg n In Out NetQ NetR View α) (rs : RouterSt P κ) (hrs : rs.corrupted = C₀)
    (f g : α × RouterSt P κ → ProbOracleComp OracleSpec.empty β) (y : β)
    (hfg : ∀ a rs₁, rs₁.corrupted = C₀ → closeEval (f (a, rs₁)) y ≤ closeEval (g (a, rs₁)) y)
    (hzero : ∀ a rs₁, ¬ (rs₁.corrupted ⊆ C₀) → closeEval (f (a, rs₁)) y = 0) :
    closeEval ((adaptiveRouter .adaptive P κ C₀).runFrom (liftAdaptiveNet netProg) rs >>= f) y ≤
      closeEval ((adaptiveRouter .adaptive P κ C₀).runFrom
        (liftAdaptiveNet (clampNetProgram C₀ netProg)) rs >>= g) y := by
  rw [liftAdaptiveNet_clampNetProgram]
  refine Machine.closeEval_runFrom_interpret_le_intertwine
    (adaptiveRouter .adaptive P κ C₀) (adaptiveRouter .adaptive P κ C₀)
    (fun q => ProbOracleComp.query (spec := adaptiveProtocolSpec n In Out NetQ NetR View) (.inr q))
    (clampRouterHandler C₀)
    (fun _ => True) (fun rs₁ rs₂ => rs₁ = rs₂ ∧ rs₁.corrupted = C₀)
    (fun rs₁ => ¬ rs₁.corrupted ⊆ C₀)
    netProg (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    rs rs ⟨rfl, hrs⟩ f g y
    (fun a rs₁ _ hR => hR.1 ▸ hfg a rs₁ hR.2) hzero
    (fun q s₁' z _ hT hz hsub => hT ((corrupted_subset_of_mem_support_router P κ C₀
      (ProbOracleComp.query q) s₁' (x := z) (by
        rw [liftAdaptiveNet, Machine.liftRightProgram_query]
        exact hz)).trans hsub))
    fun q rs₁ _ k₁ k₂ _ ⟨rfl, hrs₁⟩ hcont htrap => ?_
  by_cases hcor : ∀ i, q = .corrupt i → i ∈ C₀
  · exact adaptiveRouter_clamp_step_rel (fun a b => closeEval b y ≤ closeEval a y)
      (fun p f g h => closeEval_bind_le p g f y h) .adaptive P κ C₀ q rs₁ hrs₁
      (fun i hq _ => hcor i hq) k₂ k₁ fun r rs' h => hcont r rs' rs' ⟨rfl, h⟩
  · push Not at hcor
    rcases hcor with ⟨i, rfl, hi⟩
    uc_norm [clampRouterHandler, adaptiveRouter, StateT.run, hi, hrs₁ ▸ hi, ↓reduceIte]
    exact (htrap _ ⟨P.onCorrupt κ i rs₁.inner, insert i rs₁.corrupted, rs₁.trace⟩
      fun hsub => hi (hsub (Finset.mem_insert_self i rs₁.corrupted))).symm ▸ zero_le

private theorem closeEval_execMachine_adaptive_le_clampStatic {α : Type}
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) (κ : ℕ)
    (program : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α)
    (sA : (A.machine κ).State) (rs : RouterSt P κ) (hrs : rs.corrupted = A.initial κ)
    (y : α × ((A.machine κ).State × RouterSt P κ)) (hy : y.2.2.corrupted = A.initial κ) :
    closeEval ((adaptiveExecMachine .adaptive P A κ).runFrom program (sA, rs)) y ≤
      closeEval ((adaptiveExecMachine .adaptive P A.clampStatic κ).runFrom program (sA, rs)) y := by
  rw [← bind_pure ((adaptiveExecMachine .adaptive P A κ).runFrom program (sA, rs)),
    ← bind_pure ((adaptiveExecMachine .adaptive P A.clampStatic κ).runFrom program (sA, rs))]
  refine Machine.closeEval_runFrom_le_intertwine
    (adaptiveExecMachine .adaptive P A κ) (adaptiveExecMachine .adaptive P A.clampStatic κ)
    (fun _ => True) (fun x₁ x₂ => x₁ = x₂ ∧ x₁.2.corrupted = A.initial κ)
    (fun x₁ => ¬ x₁.2.corrupted ⊆ A.initial κ)
    program (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    (sA, rs) (sA, rs) ⟨rfl, hrs⟩ pure pure y
    (fun _ _ _ hR => hR.1 ▸ le_rfl)
    (fun _ _ hT => closeEval_pure _ ▸ PMF.pure_apply_of_ne _ _ fun heq =>
      hT ((congrArg (fun z => z.2.2.corrupted) heq).symm.trans hy ▸ Finset.Subset.rfl))
    (fun q ⟨sA', rs'⟩ z _ hT hz hsub => hT ((corrupted_rel_of_mem_support_execMachine P A κ
      (ProbOracleComp.query q) (fun _ => True) (· ⊆ ·) (fun _ => Finset.Subset.rfl)
      Finset.Subset.trans
      (fun _ _ => OracleComp.QueriesSatisfy.of_forall
        (fun r => by rcases r with _ | (_ | _ | _) <;> trivial) _)
      (fun C i _ => by split_ifs <;> simp [Finset.subset_insert]) sA' rs'
      (by
        uc_norm
        exact hz)).trans hsub))
    fun q ⟨sA₁, rs₁⟩ _ k₁ k₂ _ ⟨hEq, hrs₁⟩ hcont htrap => ?_
  cases hEq
  rcases q with (⟨i, u⟩ | _) | a
  · by_cases hi : i ∈ rs₁.corrupted <;>
      uc_norm! [adaptiveExecMachine_handle_inl_party, hi, ↓reduceIte]
    · exact hcont none _ _ ⟨rfl, hrs₁⟩
    · exact Probability.PMF.bind_apply_mono_on_support _ y fun ⟨out, _⟩ _ =>
        hcont out _ _ ⟨rfl, hrs₁⟩
  · uc_norm! [adaptiveExecMachine_handle_inl_status]
    exact hcont rs₁.corrupted _ _ ⟨rfl, hrs₁⟩
  · dsimp only [adaptiveExecMachine, AdaptiveAdversary.clampStatic, Machine.comp,
      liftAdaptiveAdversary, Machine.liftRight, StateT.run]
    conv_lhs =>
      enter [1, 1]
      tactic => uc_norm
    conv_rhs =>
      enter [1, 1]
      tactic => uc_norm
    exact closeEval_router_adaptive_le_clamp P κ (A.initial κ)
      (((A.machine κ).handle a).run sA₁) rs₁ hrs₁
      (fun p => k₁ (Equiv.prodAssoc _ _ _ p)) (fun p => k₂ (Equiv.prodAssoc _ _ _ p)) y
      (fun res rs' hrs' => hcont res.1 (res.2, rs') (res.2, rs') ⟨rfl, hrs'⟩)
      fun res rs' hnot => htrap res.1 (res.2, rs') hnot

private theorem execState_adaptive_le_clampStatic {α : Type}
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (program : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α) (κ : ℕ)
    (y : α × ((A.machine κ).State × RouterSt P κ)) (hy : y.2.2.corrupted = A.initial κ) :
    execState .adaptive P A program κ y ≤ execState .adaptive P A.clampStatic program κ y := by
  uc_norm! [execState, sample_adaptiveExecMachine_init]
  exact Probability.PMF.bind_apply_mono_on_support _ y fun s₀ _ =>
    Probability.PMF.bind_apply_mono_on_support _ y fun sA _ =>
      closeEval_execMachine_adaptive_le_clampStatic P A κ program sA _ rfl y hy

private theorem apply_true_status_post_le
    (Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂)
    (S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (target : Bool) :
    (adaptiveExec .adaptive Q S (statusPostEnv Z (S.initial κ) target) κ z).eval true ≤
      (adaptiveExec .adaptive Q S.clampStatic Z κ z).eval target := by
  rw [eval_adaptiveExec_status_post, eval_adaptiveExec_eq_execState_map,
    PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun x => ?_
  by_cases h1 : x.1 = target <;> by_cases h2 : x.2.2.corrupted = S.initial κ
  · simp only [h1, h2, beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte]
    exact execState_adaptive_le_clampStatic Q S (Z κ z) κ x h2
  all_goals simp [h1, h2, Ne.symm]

private theorem apply_true_status_post_eq_noNewCorrupt
    (P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁)
    (A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR) (hno : A.NoNewCorrupt)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) (target : Bool) :
    (adaptiveExec .adaptive P A (statusPostEnv Z (A.initial κ) target) κ z).eval true =
      (adaptiveExec .adaptive P A Z κ z).eval target := by
  rw [eval_adaptiveExec_status_post, eval_adaptiveExec_eq_execState_map,
    PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun x => ?_
  rcases eq_or_ne (execState .adaptive P A (Z κ z) κ x) 0 with h0 | hne
  · simp [h0]
  · cases target <;> cases x.1 <;>
      simp [corrupted_eq_of_mem_support_execState_noNewCorrupt P A hno (Z κ z) κ hne]

private theorem eval_Z_status_eq_pure
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (C₀ : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive P A (fun _ _ => queryStatus >>= fun C => pure (decide (C = C₀)))
        κ z).eval =
      PMF.pure (decide (A.initial κ = C₀)) := by
  change closeEval (_ >>= _) = _
  uc_norm! [sample_adaptiveExecMachine_init, queryStatus, adaptiveExecMachine_handle_inl_status]
  drop_uniform with _s₀
  drop_uniform with _sA

private theorem static_advantage_le_of_adaptive_clampStatic
    (P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁)
    (Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂)
    (A : AdaptiveAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR)
    (S : AdaptiveAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR)
    {pZ : Polynomial ℕ} {ν : ℕ → ℝ≥0}
    (hadv : ∀ (Z' : AdaptiveEnvironment n In Out AdvQ AdvR), Z'.PolyBounded (pZ + 1) →
      ∀ κ z, adaptiveAdvantage .adaptive P Q A.clampStatic S Z' κ z ≤ ν κ)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (hZ : Z.PolyBounded pZ)
    (κ : ℕ) (z : List Bool) :
    adaptiveAdvantage .static P Q A S.clampStatic Z κ z ≤ ν κ := by
  rw [adaptiveAdvantage, adaptiveExec_static_eq_adaptive_clampStatic,
    adaptiveExec_static_eq_adaptive_of_noCorrupt Q S.clampStatic S.noNewCorrupt_clampStatic]
  by_cases hinit : S.initial κ = A.initial κ
  · have hZ_post (target : Bool) :
        (statusPostEnv Z (A.initial κ) target).PolyBounded (pZ + 1) := fun κ' z' =>
      ((hZ κ' z').bind fun _ =>
        (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ => .pure _ 0).mono
        (by simp)
    have hbound (target : Bool) :
        ((adaptiveExec .adaptive P A.clampStatic Z κ z).eval target).toReal -
          ((adaptiveExec .adaptive Q S.clampStatic Z κ z).eval target).toReal ≤ (ν κ : ℝ) := by
      have hQS := hinit ▸ apply_true_status_post_le Q S Z κ z target
      have hadv_real := NNReal.coe_le_coe.mpr
        (hadv (statusPostEnv Z (A.initial κ) target) (hZ_post target) κ z)
      have heq := apply_true_status_post_eq_noNewCorrupt P A.clampStatic
        A.noNewCorrupt_clampStatic Z κ z target
      simp only [adaptiveAdvantage, Game.coe_advantage, Game.coe_succProbability] at hadv_real
      rw [show (adaptiveExec .adaptive P A.clampStatic
          (statusPostEnv Z (A.initial κ) target) κ z).eval true = _ from heq] at hadv_real
      linarith [(abs_sub_le_iff.mp hadv_real).1,
        ENNReal.toReal_mono (PMF.apply_ne_top _ _) hQS]
    rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability,
      Game.coe_succProbability, abs_sub_le_iff]
    exact ⟨hbound true, by
      linarith [hbound false,
        Probability.PMF.toReal_true_add_toReal_false
          (adaptiveExec .adaptive P A.clampStatic Z κ z).eval,
        Probability.PMF.toReal_true_add_toReal_false
          (adaptiveExec .adaptive Q S.clampStatic Z κ z).eval]⟩
  · let Z_status : AdaptiveEnvironment n In Out AdvQ AdvR :=
      fun _ _ => queryStatus >>= fun C => pure (decide (C = A.initial κ))
    have hadv_st := hadv Z_status (fun _ _ =>
      ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ => .pure _ 0).mono
        (by simp)) κ z
    rw [adaptiveAdvantage, eval_Z_status_eq_pure, eval_Z_status_eq_pure] at hadv_st
    exact (Game.advantage_le_one _ _).trans
      (by simpa [AdaptiveAdversary.clampStatic, hinit, Game.succProbability] using hadv_st)

/-- Adaptive emulation implies `.static`-mode emulation inside the snapshot router (sanity bridge,
not a theorem of `[Canetti2020]`; distinct from ordinary static `UC.Emulates`, since snapshot
`.static` mode still answers `.corrupt i` for already-corrupted `i ∈ A.initial κ` with corruption
reports). Checking whether the simulator corrupted any party outside `A.initial κ` via `.status`
costs one environment query, shifting the error's environment-budget argument from `pZ` to
`pZ + 1`. -/
theorem AdaptiveEmulatesWithin.static_of_adaptive
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : AdaptiveEmulatesWithin .adaptive P Q g ε) :
    AdaptiveEmulatesWithin .static P Q g (fun pA pZ => ε pA (pZ + 1)) := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, pS, hS, hpS, hadv⟩ := h AdvQ AdvR A.clampStatic pA hA.clampStatic
  refine ⟨S.clampStatic, pS, hS.clampStatic, hpS, fun Z pZ hZ κ z =>
    static_advantage_le_of_adaptive_clampStatic P Q A S (hadv · (pZ + 1) ·) Z hZ κ z⟩

/-- Asymptotic adaptive emulation implies asymptotic `.static`-mode emulation inside the snapshot
router (sanity bridge, not a theorem of `[Canetti2020]`; distinct from ordinary static
`UC.Emulates`, since snapshot `.static` mode still returns corruption reports for already-corrupted
parties and does not translate arbitrary snapshot simulators to ordinary static ones). -/
theorem AdaptiveEmulates.static_of_adaptive
    {P : AdaptiveProtocol n In Out NetQ₁ NetR₁ View₁}
    {Q : AdaptiveProtocol n In Out NetQ₂ NetR₂ View₂}
    (h : AdaptiveEmulates .adaptive P Q) : AdaptiveEmulates .static P Q := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, pS, hS, hper_Z⟩ := h AdvQ AdvR A.clampStatic pA hA.clampStatic
  exact ⟨S.clampStatic, pS, hS.clampStatic, fun pZ =>
    let ⟨ν, hν, hadv⟩ := hper_Z (pZ + 1)
    ⟨ν, hν, fun Z hZ κ z => static_advantage_le_of_adaptive_clampStatic P Q A S hadv Z hZ κ z⟩⟩

end AdaptiveToStatic

end Cslib.Crypto.Protocols.UC
