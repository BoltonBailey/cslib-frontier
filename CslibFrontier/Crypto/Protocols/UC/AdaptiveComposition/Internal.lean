/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition.Defs
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases

/-!
# Single-session adaptive UC composition: internal router and check-machine helpers

Internal router-state relations, dummy-adversary regrouping step lemmas, status-checked absorbed
environment (`absorbAdaptiveCheckMachine`, `absorbAdaptiveHybridCheck`), and synchronization
helpers under `Cslib.Crypto.Protocols.UC.AdaptiveCompositionInternal`. Privately imported by
`AdaptiveComposition.CheckInternal` and `AdaptiveComposition.Regroup` and never re-exported on
the public `AdaptiveComposition` surface.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AdaptiveCompositionInternal

open OracleComp (sumHandler)
open Machine (closeEval closeEval_pure closeEval_bind closeEval_sample
  mem_support_closeEval_runFrom_invariant)
open scoped ENNReal NNReal

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ : Type}
  {NQ NR NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ AdvQ AdvR α β : Type}

/-! ### Internal type abbreviations -/

/-- Composed network query type for `composeAdaptive ρ σ`. -/
abbrev CompNetQ (n : ℕ) (In NetQ SubIn NQ : Type) :=
  AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ)

/-- Composed network response type for `composeAdaptive ρ σ`. -/
abbrev CompNetR (Out NetR SubOut NR Viewρ View : Type) :=
  AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View)

/-- Composed execution oracle spec for `composeAdaptive ρ σ`. -/
abbrev CompExecSpec (n : ℕ) (In Out NetQ NetR SubIn SubOut NQ NR Viewρ View : Type) :=
  adaptiveExecSpec n In Out (CompNetQ n In NetQ SubIn NQ) (CompNetR Out NetR SubOut NR Viewρ View)

/-- Subroutine execution oracle spec with dummy network interface. -/
abbrev SubExecSpec (n : ℕ) (SubIn SubOut NQ NR View : Type) :=
  adaptiveExecSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View)

/-- Shorthand for an `n`-party adaptive hybrid protocol. -/
abbrev HybridP (n : ℕ) (In Out NetQ NetR SubIn SubOut Viewρ : Type) :=
  AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ

/-- Shorthand for an `n`-party adaptive subroutine protocol. -/
abbrev SubP (n : ℕ) (SubIn SubOut NQ NR View : Type) :=
  AdaptiveProtocol n SubIn SubOut NQ NR View

/-- Shorthand for an adaptive subroutine dummy simulator `S_D`. -/
abbrev SubSim (n : ℕ) (SubIn SubOut NQ₂ NR₂ View₂ NQ₁ NR₁ View₁ : Type) :=
  AdaptiveAdversary n SubIn SubOut NQ₂ NR₂ View₂
    (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁)

/-- Shorthand for an environment distinguishing composed adaptive protocols. -/
abbrev CompEnv (n : ℕ) (In Out NetQ NetR SubIn SubOut NQ NR Viewρ View : Type) :=
  AdaptiveEnvironment n In Out (CompNetQ n In NetQ SubIn NQ)
    (CompNetR Out NetR SubOut NR Viewρ View)

/-- Router state of `composeAdaptive ρ σ` at security parameter `κ`. -/
abbrev CompRouterSt (ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ)
    (σ : SubP n SubIn SubOut NQ NR View₁) (κ : ℕ) :=
  AdaptiveRouterState ((composeAdaptive ρ σ).machine κ).State
    (AdaptiveHybridView Viewρ View₁) n

/-- Router state of outer hybrid protocol `ρ` at security parameter `κ`. -/
abbrev OuterRouterSt (ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ) (κ : ℕ) :=
  AdaptiveRouterState (ρ.machine κ).State Viewρ n

/-- Router state of subroutine protocol `σ` at security parameter `κ`. -/
abbrev SubRouterSt (σ : SubP n SubIn SubOut NQ NR View₁) (κ : ℕ) :=
  AdaptiveRouterState (σ.machine κ).State View₁ n

/-! ### Initial corruptions and router-state relations -/

private theorem foldl_corruptRouterState {S View : Type} (C₀ : Finset (Fin n))
    (step : Fin n → S → S) (l : List (Fin n)) (hl : l.Nodup)
    (s : AdaptiveRouterState S View n) (hdisj : ∀ x ∈ l, x ∉ s.corrupted) :
    l.foldl (fun acc i => if i ∈ C₀ then
        if i ∈ acc.corrupted then acc
        else { inner := step i acc.inner, corrupted := insert i acc.corrupted, trace := acc.trace }
      else acc) s =
      { inner := l.foldl (fun acc i => if i ∈ C₀ then step i acc else acc) s.inner
        corrupted := s.corrupted ∪ C₀.filter (· ∈ l)
        trace := s.trace } := by
  induction l generalizing s with
  | nil =>
    rcases s with ⟨_, _, _⟩
    simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨hat, ht⟩
    have hfil : C₀.filter (· ∈ a :: t) =
        if a ∈ C₀ then insert a (C₀.filter (· ∈ t)) else C₀.filter (· ∈ t) := by
      ext x
      by_cases ha : a ∈ C₀ <;> simp [ha] <;> grind
    rw [List.foldl_cons, List.foldl_cons]
    by_cases ha : a ∈ C₀
    · have haS : a ∉ s.corrupted := hdisj a List.mem_cons_self
      simp only [ha, haS, ↓reduceIte]
      refine (ih ht _ fun x hx => by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hat (h ▸ hx), hdisj x (List.mem_cons_of_mem a hx)⟩).trans ?_
      simp only [hfil, ha, ↓reduceIte, Finset.insert_union, Finset.union_insert]
    · simp only [ha, ↓reduceIte]
      refine (ih ht s fun x hx => hdisj x (List.mem_cons_of_mem a hx)).trans ?_
      simp only [hfil, ha, ↓reduceIte]

/-- Equivalence of two `AdaptiveRouterState`s modulo erased snapshot histories. -/
@[expose] def RouterStateRel {S View : Type} {n : ℕ} (mem : PartyMemory)
    (r₁ r₂ : AdaptiveRouterState S View n) : Prop :=
  r₁.inner = r₂.inner ∧ r₁.corrupted = r₂.corrupted ∧ (mem = .nonErasing → r₁.trace = r₂.trace)

section RouterStateRelLemmas
variable {S View : Type} {mem : PartyMemory} {r₁ r₂ : AdaptiveRouterState S View n}

/-- Symmetry of `RouterStateRel`. -/
theorem RouterStateRel.symm (h : RouterStateRel mem r₁ r₂) : RouterStateRel mem r₂ r₁ :=
  ⟨h.1.symm, h.2.1.symm, fun hne => (h.2.2 hne).symm⟩

/-- `RouterStateRel` is preserved by applying an identical update `f` and inserting `i`. -/
theorem RouterStateRel.onCorrupt (h : RouterStateRel mem r₁ r₂) (f : S → S) (i : Fin n) :
    RouterStateRel mem
      { inner := f r₁.inner, corrupted := insert i r₁.corrupted, trace := r₁.trace }
      { inner := f r₂.inner, corrupted := insert i r₂.corrupted, trace := r₂.trace } :=
  ⟨by rw [h.1], by rw [h.2.1], h.2.2⟩

/-- `RouterStateRel` is preserved by recording identical post-activation state `s'` and view `v`. -/
theorem RouterStateRel.recordSnapshot (h : RouterStateRel mem r₁ r₂) (s' : S) (v : Fin n → View) :
    RouterStateRel mem
      { inner := s', corrupted := r₁.corrupted, trace := fun j => r₁.trace j ++ [v j] }
      { inner := s', corrupted := r₂.corrupted, trace := fun j => r₂.trace j ++ [v j] } :=
  ⟨rfl, h.2.1, fun hne => by rw [h.2.2 hne]⟩

/-- Related router states produce identical corruption reports for any view projection `v`. -/
theorem RouterStateRel.corruptionReport (v : S → View) (i : Fin n)
    (h : RouterStateRel mem r₁ r₂) :
    ({ current := v r₁.inner
       history := if mem = .nonErasing then some (r₁.trace i) else none } :
      CorruptionReport View) =
      { current := v r₂.inner
        history := if mem = .nonErasing then some (r₂.trace i) else none } := by
  rw [h.1]
  congr 1
  split_ifs with hne
  · rw [h.2.2 hne]
  · rfl

end RouterStateRelLemmas

private theorem foldl_ite_invariant {S View : Type} (C₀ : Finset (Fin n))
    (step : Fin n → S → S) (v : S → View) (hstep : ∀ j s, v (step j s) = v s)
    (l : List (Fin n)) (s : S) :
    v (l.foldl (fun acc i => if i ∈ C₀ then step i acc else acc) s) = v s := by
  induction l generalizing s with
  | nil => rfl
  | cons a t ih =>
    rw [List.foldl_cons]
    by_cases ha : a ∈ C₀ <;> simp only [ha, ↓reduceIte]
    · exact (ih _).trans (hstep a s)
    · exact ih s

/-- Initial router state of `P` after applying initial corruptions `C`. -/
@[expose] def routerInit {View : Type} (P : AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ)
    (C : Finset (Fin n)) (s₀ : (P.machine κ).State) :
    AdaptiveRouterState (P.machine κ).State View n :=
  { inner := P.applyInitialCorruptions κ C s₀
    corrupted := C
    trace := fun i => [P.view κ i (P.applyInitialCorruptions κ C s₀)] }

section ComposeInit
variable (ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ)
  (σ : SubP n SubIn SubOut NQ NR View₁) (κ : ℕ)

private theorem applyInitialCorruptions_composeAdaptive (C₀ : Finset (Fin n))
    (sρ₀ : (ρ.machine κ).State) (sσ₀ : (σ.machine κ).State)
    (trρ : Fin n → List Viewρ) (trσ : Fin n → List View₁) :
    (composeAdaptive ρ σ).applyInitialCorruptions κ C₀
        { outer := { inner := sρ₀, corrupted := ∅, trace := trρ }
          sub := { inner := sσ₀, corrupted := ∅, trace := trσ } } =
      { outer := { inner := ρ.applyInitialCorruptions κ C₀ sρ₀, corrupted := C₀, trace := trρ }
        sub :=
          { inner := σ.applyInitialCorruptions κ C₀ sσ₀, corrupted := C₀, trace := trσ } } := by
  have hC : C₀.filter (· ∈ List.finRange n) = C₀ := by
    ext x
    simp [List.mem_finRange]
  have hproj {S View : Type}
      (proj : ((composeAdaptive ρ σ).machine κ).State → AdaptiveRouterState S View n)
      (onC : Fin n → S → S)
      (hstep : ∀ s i, proj ((composeAdaptive ρ σ).onCorrupt κ i s) =
        if i ∈ (proj s).corrupted then proj s
        else { inner := onC i (proj s).inner, corrupted := insert i (proj s).corrupted,
               trace := (proj s).trace })
      (s₀ : ((composeAdaptive ρ σ).machine κ).State) (h0 : (proj s₀).corrupted = ∅) :
      proj ((composeAdaptive ρ σ).applyInitialCorruptions κ C₀ s₀) =
        { inner := (List.finRange n).foldl (fun acc i => if i ∈ C₀ then onC i acc else acc)
            (proj s₀).inner
          corrupted := C₀, trace := (proj s₀).trace } := by
    dsimp only [AdaptiveProtocol.applyInitialCorruptions]
    rw [← List.foldl_hom proj (g₂ := fun acc i =>
      if i ∈ C₀ then if i ∈ acc.corrupted then acc
        else { inner := onC i acc.inner, corrupted := insert i acc.corrupted, trace := acc.trace }
      else acc) (fun s i => by by_cases h : i ∈ C₀ <;> simp [h, hstep])]
    simpa [hC, h0] using foldl_corruptRouterState C₀ onC (List.finRange n) (List.nodup_finRange n)
      (proj s₀) (by simp [h0])
  exact congrArg₂ AdaptiveComposeState.mk
    (hproj AdaptiveComposeState.outer (ρ.onCorrupt κ) (fun _ _ => rfl) _ rfl)
    (hproj AdaptiveComposeState.sub (σ.onCorrupt κ) (fun _ _ => rfl) _ rfl)

/-- Initial inner composed state of `composeAdaptive ρ σ` after applying initial corruptions `C`. -/
@[expose] def composeInit (C : Finset (Fin n)) (sρ : (ρ.machine κ).State)
    (sσ : (σ.machine κ).State) : ((composeAdaptive ρ σ).machine κ).State :=
  { outer := { inner := ρ.applyInitialCorruptions κ C sρ, corrupted := C
               trace := fun i => [ρ.view κ i sρ] }
    sub := { inner := σ.applyInitialCorruptions κ C sσ, corrupted := C
             trace := fun i => [σ.view κ i sσ] } }

/-- Initial router state of `composeAdaptive ρ σ` after applying initial corruptions `C`. -/
@[expose] def composeRouterInit (C : Finset (Fin n)) (sρ : (ρ.machine κ).State)
    (sσ : (σ.machine κ).State) : CompRouterSt ρ σ κ :=
  { inner := composeInit ρ σ κ C sρ sσ
    corrupted := C
    trace := fun i => [(composeAdaptive ρ σ).view κ i (composeInit ρ σ κ C sρ sσ)] }

/-- Initialization distribution of `adaptiveRouter mode (composeAdaptive ρ σ) κ C`. -/
theorem adaptiveRouter_composeAdaptive_init (mode : CorruptionMode) (C : Finset (Fin n)) :
    (adaptiveRouter mode (composeAdaptive ρ σ) κ C).init =
      (σ.machine κ).init >>= fun sσ => (ρ.machine κ).init >>= fun sρ =>
        pure (f := ProbComp) (α := (adaptiveRouter mode (composeAdaptive ρ σ) κ C).State)
          (composeRouterInit ρ σ κ C sρ sσ) := by
  dsimp only [adaptiveRouter, composeAdaptive]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun sσ => bind_congr fun sρ => congrArg pure ?_
  have happly := applyInitialCorruptions_composeAdaptive ρ σ κ C sρ sσ
    (fun i => [ρ.view κ i sρ]) (fun i => [σ.view κ i sσ])
  dsimp only [composeAdaptive] at happly
  rw [happly]
  rfl

/-- Unfolding `(adaptiveExecMachine mode (composeAdaptive ρ σ) A κ).link prog` into initial samples
and `runFrom`. -/
theorem adaptiveExecMachine_composeAdaptive_link (mode : CorruptionMode)
    (A : AdaptiveAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      (AdaptiveHybridView Viewρ View₁) AdvQ AdvR)
    (prog : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α) :
    (adaptiveExecMachine mode (composeAdaptive ρ σ) A κ).link prog =
      ProbOracleComp.sample (σ.machine κ).init >>= fun sσ =>
        ProbOracleComp.sample (ρ.machine κ).init >>= fun sρ =>
          ProbOracleComp.sample (A.machine κ).init >>= fun sA =>
            Prod.fst <$> (adaptiveExecMachine mode (composeAdaptive ρ σ) A κ).runFrom prog
              (sA, composeRouterInit ρ σ κ (A.initial κ) sρ sσ) := by
  uc_norm! [Machine.link, Machine.sample_comp_init, adaptiveRouter_composeAdaptive_init]

end ComposeInit

/-- Running a linked program `A.link prog` on machine `P` factors through `(A.comp P).runFrom`. -/
theorem runFrom_link {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type}
    {E : ιE → Type} (A : Machine J E) (P : Machine I J) (prog : ProbOracleComp E α)
    (sP : P.State) :
    P.runFrom (A.link prog) sP = ProbOracleComp.sample A.init >>= fun sA =>
      (fun ⟨a, _, sP'⟩ => (a, sP')) <$> (A.comp P).runFrom prog (sA, sP) := by
  uc_norm [Machine.link, Machine.runFrom_comp]

/-- Unfolding `(adaptiveExecMachine mode P A κ).link prog` into initial samples and `runFrom`. -/
theorem adaptiveExecMachine_link {View : Type} (mode : CorruptionMode)
    (P : AdaptiveProtocol n In Out NetQ NetR View)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) (κ : ℕ)
    (prog : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α) :
    (adaptiveExecMachine mode P A κ).link prog =
      ProbOracleComp.sample (P.machine κ).init >>= fun s₀ =>
        ProbOracleComp.sample (A.machine κ).init >>= fun sA =>
          Prod.fst <$> (adaptiveExecMachine mode P A κ).runFrom prog
            (sA, routerInit P κ (A.initial κ) s₀) :=
  sample_adaptiveExecMachine_init mode P A κ _

/-- Under `ViewStableOnCorrupt`, `composeInit` matches `hybridRouterInit` and `routerInit` up to
`RouterStateRel`. -/
theorem routerStateRel_composeInit
    {ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ} {σ : SubP n SubIn SubOut NQ NR View₁}
    (hρ : ρ.ViewStableOnCorrupt) (hσ : σ.ViewStableOnCorrupt) (κ : ℕ) (C : Finset (Fin n))
    (sρ : (ρ.machine κ).State) (sσ : (σ.machine κ).State) :
    RouterStateRel ρ.memory (composeInit ρ σ κ C sρ sσ).outer (hybridRouterInit ρ κ C sρ) ∧
      RouterStateRel σ.memory (composeInit ρ σ κ C sρ sσ).sub (routerInit σ κ C sσ) :=
  ⟨⟨rfl, rfl, fun hne => funext fun i => by
      simp [composeInit, hybridRouterInit, AdaptiveHybridProtocol.applyInitialCorruptions,
        foldl_ite_invariant C (ρ.onCorrupt κ) (ρ.view κ i) (hρ hne κ i)]⟩,
   ⟨rfl, rfl, fun hne => funext fun i => by
      simp [composeInit, routerInit, AdaptiveProtocol.applyInitialCorruptions,
        foldl_ite_invariant C (σ.onCorrupt κ) (σ.view κ i) (hσ hne κ i)]⟩⟩

/-- Express `closeEval p b` as `closeEval (p >>= fun a => pure (a == b)) true`. -/
theorem closeEval_apply_eq_beq (p : ProbOracleComp OracleSpec.empty Bool) (b : Bool) :
    closeEval p b = closeEval (p >>= fun a => pure (a == b)) true := by
  rw [closeEval_bind, PMF.bind_apply]
  have h : (fun a : Bool => closeEval p a * closeEval (pure (a == b)) true) =
      fun a => if a = b then closeEval p b else 0 := by
    ext a
    cases a <;> cases b <;> simp [closeEval_pure]
  rw [h, tsum_ite_eq]

/-- Swap two independent `ProbOracleComp.sample` draws under `closeEval`. -/
theorem closeEval_sample_comm {γ : Type} (p : ProbComp α) (q : ProbComp β)
    (f : α → β → ProbOracleComp OracleSpec.empty γ) :
    closeEval (ProbOracleComp.sample p >>= fun a => ProbOracleComp.sample q >>= f a) =
      closeEval (ProbOracleComp.sample q >>= fun b =>
        ProbOracleComp.sample p >>= fun a => f a b) := by
  simp only [closeEval_bind, closeEval_sample]
  exact PMF.bind_comm _ _ _

/-- Parametric relation lifting `subPartyMachine` runs to `adaptiveRouter` runs on `liftSubParty`
for any bind-compatible relation `R` (instantiated with `Eq` and `closeEval · true ≤ ·`). -/
theorem runFrom_subParty_liftSubParty_rel {γ : Type}
    (R : ProbOracleComp OracleSpec.empty β → ProbOracleComp OracleSpec.empty β → Prop)
    (hbind : ∀ {δ : Type} (p : ProbOracleComp OracleSpec.empty δ)
      (f g : δ → ProbOracleComp OracleSpec.empty β), (∀ a, R (f a) (g a)) →
      R (p >>= f) (p >>= g))
    (σ : SubP n SubIn SubOut NQ NR View₁) (mode : CorruptionMode) (κ : ℕ) (C₀ : Finset (Fin n))
    (prog : ProbOracleComp (partySpec n SubIn SubOut) γ)
    (sSub rσ : SubRouterSt σ κ) (hSub : RouterStateRel σ.memory sSub rσ)
    (f g : γ × SubRouterSt σ κ → ProbOracleComp OracleSpec.empty β)
    (hfg : ∀ a r₁ r₂, RouterStateRel σ.memory r₁ r₂ →
      r₁.corrupted = sSub.corrupted → r₂.corrupted = rσ.corrupted → R (f (a, r₁)) (g (a, r₂))) :
    R ((subPartyMachine σ κ).runFrom prog sSub >>= f)
      ((adaptiveRouter mode σ κ C₀).runFrom (liftSubParty prog) rσ >>= g) := by
  induction prog using OracleComp.induction generalizing sSub rσ with
  | pure a =>
    uc_norm [liftSubParty, OracleComp.interpret_pure]
    exact hfg a sSub rσ hSub rfl rfl
  | query_bind q _ ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rcases q with k | ⟨j, subX⟩
    · uc_norm! [liftSubParty, OracleComp.interpret_bind, OracleComp.interpret_query,
        runFrom_query_sample]
      exact hbind _ _ _ fun k' => ih k' sSub rσ hSub hfg
    · uc_norm! [liftSubParty, OracleComp.interpret_bind, OracleComp.interpret_query,
        subPartyMachine, adaptiveRouter, StateT.run]
      by_cases hj : j ∈ sSub.corrupted
      · uc_norm [hj, hSub.2.1 ▸ hj, ↓reduceIte]
        exact ih none sSub rσ hSub hfg
      · uc_norm [hj, hSub.2.1 ▸ hj, ↓reduceIte, hSub.1]
        exact hbind _ _ _ fun ⟨out, s'⟩ =>
          ih out _ _ (hSub.recordSnapshot s' (fun j => σ.view κ j s')) hfg

/-! ### Dummy-adversary regrouping helpers -/

section DummyCompose
variable (mode : CorruptionMode) (C₀ : Finset (Fin n))
  (ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ)
  (π : SubP n SubIn SubOut NQ NR View₁) (κ : ℕ)

/-- State invariant relating `adaptiveRouter mode (composeAdaptive ρ π)` with
`(absorbAdaptiveMachine mode C₀ ρ).comp (adaptiveRouter mode π)`. -/
@[expose] def DummyComposeRel
    (s₁ : CompRouterSt ρ π κ) (s₂ : OuterRouterSt ρ κ × SubRouterSt π κ) : Prop :=
  RouterStateRel ρ.memory s₁.inner.outer s₂.1 ∧ RouterStateRel π.memory s₁.inner.sub s₂.2 ∧
    s₁.corrupted = s₁.inner.outer.corrupted ∧ s₁.inner.sub.corrupted = s₁.inner.outer.corrupted

/-- Outer-activation step for `adaptiveExec_compose_dummy`. -/
theorem dummyCompose_outer_step {α' β' γ' : Type}
    (s₁ : CompRouterSt ρ π κ) (rρ : OuterRouterSt ρ κ) (rπ : SubRouterSt π κ)
    (hRel : DummyComposeRel ρ π κ s₁ (rρ, rπ))
    (k₁ : γ' × CompRouterSt ρ π κ → ProbOracleComp OracleSpec.empty Bool)
    (k₂ : γ' × OuterRouterSt ρ κ × SubRouterSt π κ → ProbOracleComp OracleSpec.empty Bool)
    (hcont : ∀ r s₁' s₂', DummyComposeRel ρ π κ s₁' s₂' → k₁ (r, s₁') = k₂ (r, s₂'))
    (prog : ProbOracleComp (partySpec n SubIn SubOut) (α' × (ρ.machine κ).State))
    (wrap₁ : α' → β') (wrap₂ : β' → γ') :
    (((subPartyMachine π κ).runFrom prog s₁.inner.sub >>= fun ⟨⟨out, sρ'⟩, sub'⟩ =>
        pure (wrap₁ out, { outer := ρ.recordSnapshot κ sρ' s₁.inner.outer.corrupted
                             s₁.inner.outer.trace, sub := sub' })) >>= fun ⟨res, inner'⟩ =>
        pure (wrap₂ res, (composeAdaptive ρ π).recordSnapshot κ inner' s₁.corrupted s₁.trace)) >>=
        k₁ =
    (Equiv.prodAssoc _ _ _ <$> (adaptiveRouter mode π κ C₀).runFrom
      (liftSubParty prog >>= fun x =>
        pure (wrap₂ (wrap₁ x.1), ρ.recordSnapshot κ x.2 rρ.corrupted rρ.trace)) rπ) >>= k₂ := by
  obtain ⟨hO, hS, hcO, hcS⟩ := hRel
  uc_norm
  refine runFrom_subParty_liftSubParty_rel Eq (fun _ _ _ => bind_congr) π mode κ C₀ prog
    s₁.inner.sub rπ hS _ _ fun ⟨out, sρ'⟩ sSub' rπ' hSub' hC₁ _ => ?_
  uc_norm [Equiv.prodAssoc_apply]
  exact hcont (wrap₂ (wrap₁ out)) _ _
    ⟨hO.recordSnapshot sρ' (fun j => ρ.view κ j sρ'), hSub', hcO, hC₁.trans hcS⟩

end DummyCompose

/-! ### Status-checked absorbed environment and synchronization helpers -/

/-- State of `absorbAdaptiveCheckMachine`: tracks `ρ`'s router state plus a sticky `desynced`
flag latched if the subroutine's `.status` diverges from `outer.corrupted`. -/
structure AbsorbCheckState (Sρ Viewρ : Type) (n : ℕ) : Type where
  /-- Outer hybrid protocol router state. -/
  outer : AdaptiveRouterState Sρ Viewρ n
  /-- Sticky desynchronization latch. -/
  desynced : Bool

/-- Outer protocol activation step for `absorbAdaptiveCheckMachine`. -/
@[expose] def checkOuterStep {α' γ' : Type} (ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ)
    (κ : ℕ) (prog : ProbOracleComp (partySpec n SubIn SubOut) (α' × (ρ.machine κ).State))
    (wrap : α' → γ') (s : AbsorbCheckState (ρ.machine κ).State Viewρ n) :
    ProbOracleComp (SubExecSpec n SubIn SubOut NQ NR View₁)
      (γ' × AbsorbCheckState (ρ.machine κ).State Viewρ n) := do
  let (out, s') ← liftSubParty prog
  pure (wrap out,
    { outer := ρ.recordSnapshot κ s' s.outer.corrupted s.outer.trace, desynced := s.desynced })

open Classical in
/-- Forward a subroutine network query `q`, query `.status`, and latch `desynced` on mismatch. -/
@[expose] noncomputable def checkStatusStep {Sρ Res : Type}
    (q : AdaptiveNetQ n SubIn NQ) (desynced : Bool) (outer : AdaptiveRouterState Sρ Viewρ n)
    (wrap : AdaptiveNetR SubOut NR View₁ → Res) :
    ProbOracleComp (SubExecSpec n SubIn SubOut NQ NR View₁)
      (Res × AbsorbCheckState Sρ Viewρ n) := do
  let r ← ProbOracleComp.query (spec := SubExecSpec n SubIn SubOut NQ NR View₁) (.inr q)
  let st : Finset (Fin n) ←
    ProbOracleComp.query (spec := SubExecSpec n SubIn SubOut NQ NR View₁) (.inl .status)
  pure (wrap r, { outer := outer, desynced := desynced || decide (st ≠ outer.corrupted) })

section CheckMachine
variable (mode : CorruptionMode)

open Classical in
/-- Status-checked variant of `absorbAdaptiveMachine` verifying `.status` after every forwarded
subroutine network or corruption query. -/
@[expose] noncomputable def absorbAdaptiveCheckMachine (C₀ : Finset (Fin n))
    (ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ) (κ : ℕ) :
    Machine (SubExecSpec n SubIn SubOut NQ NR View₁)
      (CompExecSpec n In Out NetQ NetR SubIn SubOut NQ NR Viewρ View₁) where
  State := AbsorbCheckState (ρ.machine κ).State Viewρ n
  init := do
    let s₀ ← (ρ.machine κ).init
    return { outer := hybridRouterInit ρ κ C₀ s₀, desynced := false }
  handle
    | .inl (.party i x) => fun s =>
        if i ∈ s.outer.corrupted then pure (none, s)
        else checkOuterStep ρ κ (((ρ.machine κ).handle (.inl (i, x))).run s.outer.inner) id s
    | .inl .status => fun s => pure (s.outer.corrupted, s)
    | .inr (.party i x) => fun s =>
        if i ∈ s.outer.corrupted then
          checkOuterStep ρ κ (((ρ.machine κ).handle (.inl (i, x))).run s.outer.inner)
            AdaptiveNetR.party s
        else pure (.party none, s)
    | .inr (.net (.inl q)) => fun s =>
        checkOuterStep ρ κ (((ρ.machine κ).handle (.inr q)).run s.outer.inner)
          (fun r => .net (.inl r)) s
    | .inr (.net (.inr q)) => fun s =>
        checkStatusStep (routedToAdaptiveNetQ q) s.desynced s.outer
          (fun r => .net (.inr (AdaptiveNetR.toRoutedNetR r)))
    | .inr (.corrupt i) => fun s =>
        if mode = .static ∧ i ∉ s.outer.corrupted then pure (.corrupt none, s)
        else
          let s' := corruptHybridState ρ κ i s.outer
          checkStatusStep (.corrupt i) s.desynced s'
            (fun rep => .corrupt (combineHybridCorruptRep (ρ.corruptionReport κ i s') rep))

open Classical in
/-- Status-checked absorbed environment returning `!desynced && (b == target)` after checking the
initial `.status = C₀ κ`. -/
noncomputable def absorbAdaptiveHybridCheck (C₀ : ℕ → Finset (Fin n))
    (ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ)
    (Z : CompEnv n In Out NetQ NetR SubIn SubOut NQ NR Viewρ View₁) (target : Bool) :
    AdaptiveEnvironment n SubIn SubOut (AdaptiveNetQ n SubIn NQ)
      (AdaptiveNetR SubOut NR View₁) :=
  fun κ z => do
    let st₀ ← ProbOracleComp.query (spec := SubExecSpec n SubIn SubOut NQ NR View₁) (.inl .status)
    if st₀ ≠ C₀ κ then pure false
    else do
      let sInit ← ProbOracleComp.sample (absorbAdaptiveCheckMachine mode (C₀ κ) ρ κ).init
      let res ← (absorbAdaptiveCheckMachine mode (C₀ κ) ρ κ).runFrom (Z κ z) sInit
      pure (!res.2.desynced && (res.1 == target))

open Classical in
/-- Unfolding `P.runFrom (absorbAdaptiveHybridCheck ...)` when `P`'s initial `.status` is `C₀ κ`. -/
theorem runFrom_absorbAdaptiveHybridCheck (C₀ : ℕ → Finset (Fin n))
    (ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ)
    (Z : CompEnv n In Out NetQ NetR SubIn SubOut NQ NR Viewρ View₁)
    (target : Bool) (κ : ℕ) (z : List Bool)
    (P : Machine OracleSpec.empty (SubExecSpec n SubIn SubOut NQ NR View₁))
    (s : P.State) (hstatus : (P.handle (.inl .status)).run s = pure (C₀ κ, s)) :
    Prod.fst <$> P.runFrom (absorbAdaptiveHybridCheck mode C₀ ρ Z target κ z) s =
      ProbOracleComp.sample (ρ.machine κ).init >>= fun sρ =>
        ((absorbAdaptiveCheckMachine mode (C₀ κ) ρ κ).comp P).runFrom (Z κ z)
          ({ outer := hybridRouterInit ρ κ (C₀ κ) sρ, desynced := false }, s) >>=
          fun ⟨res, sA', _⟩ => pure (!sA'.desynced && (res == target)) := by
  uc_norm [absorbAdaptiveHybridCheck]
  uc_norm [hstatus]
  refine (congrArg (fun p => Prod.fst <$> P.runFrom p s) (ite_eq_right (not_not.mpr rfl))).trans ?_
  conv_rhs => tactic => uc_norm! [Machine.runFrom_comp]
  uc_norm [absorbAdaptiveCheckMachine, Equiv.prodAssoc_apply]

private theorem isBounded_absorbAdaptiveCheckMachine (C₀ : Finset (Fin n))
    (ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ) {κ t : ℕ}
    (hρ : (ρ.machine κ).IsBounded t) :
    (absorbAdaptiveCheckMachine (NQ := NQ) (NR := NR) (View₁ := View₁) mode C₀ ρ κ).IsBounded
      (t + 2) := by
  refine ⟨(hρ.1.bind fun _ => .pure _ 0).mono (by omega), fun q s => ?_⟩
  have houter {α' γ' : Type} (prog : ProbOracleComp (partySpec n SubIn SubOut)
      (α' × (ρ.machine κ).State)) (hp : prog.IsQueryBounded t) (wrap : α' → γ') :
      (checkOuterStep (NQ := NQ) (NR := NR) (View₁ := View₁) ρ κ prog wrap s).IsQueryBounded
        (t + 2) :=
    ((isQueryBounded_liftSubParty hp).bind fun _ => .pure _ 0).mono (by omega)
  have hcheck {Res : Type} (qSub : AdaptiveNetQ n SubIn NQ)
      (outer : OuterRouterSt ρ κ) (wrap : AdaptiveNetR SubOut NR View₁ → Res) :
      (checkStatusStep (SubOut := SubOut) (NR := NR) (View₁ := View₁) qSub s.desynced outer
        wrap).IsQueryBounded (t + 2) :=
    ((OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by omega)
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | (q | q)) <;>
    dsimp only [absorbAdaptiveCheckMachine, StateT.run]
  · split_ifs
    exacts [.pure _ _, houter _ (hρ.2 (.inl (i, x)) s.outer.inner) id]
  · exact .pure _ _
  · split_ifs
    exacts [houter _ (hρ.2 (.inl (i, x)) s.outer.inner) AdaptiveNetR.party, .pure _ _]
  · split_ifs
    exacts [.pure _ _, hcheck (.corrupt i) _ _]
  · exact houter _ (hρ.2 (.inr q) s.outer.inner) _
  · exact hcheck (routedToAdaptiveNetQ q) _ _

open Classical in
/-- Pointwise call-count bound for `absorbAdaptiveHybridCheck`. -/
theorem absorbAdaptiveHybridCheck_isQueryBounded_at (C₀ : ℕ → Finset (Fin n))
    {ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ}
    {Z : CompEnv n In Out NetQ NetR SubIn SubOut NQ NR Viewρ View₁}
    {qρ qZ κ : ℕ} {z : List Bool}
    (hρ : (ρ.machine κ).IsBounded qρ) (hZ : OracleComp.IsQueryBounded (Z κ z) qZ)
    (target : Bool) :
    OracleComp.IsQueryBounded (absorbAdaptiveHybridCheck mode C₀ ρ Z target κ z)
      (qρ + 1 + qZ * (qρ + 3)) := by
  have hM := isBounded_absorbAdaptiveCheckMachine (NQ := NQ) (NR := NR) (View₁ := View₁)
    mode (C₀ κ) ρ hρ
  have hInit : (absorbAdaptiveCheckMachine (NQ := NQ) (NR := NR) (View₁ := View₁) mode (C₀ κ)
      ρ κ).init.IsQueryBounded qρ := hρ.1.bind fun _ => .pure _ 0
  dsimp only [absorbAdaptiveHybridCheck, ProbOracleComp.query]
  refine ((OracleComp.IsCostBounded.query _).bind
    (m := qρ + qZ * (qρ + 3)) fun st₀ => ?_).mono (by omega)
  split_ifs
  · exact (OracleComp.IsCostBounded.pure false 0).mono (by omega)
  · exact ((Machine.isQueryBounded_sample hInit).bind fun sInit =>
      (Machine.isQueryBounded_runFrom hM hZ sInit).bind fun res =>
        .pure (!res.2.desynced && (res.1 == target)) 0).mono
      (by simp only [add_assoc, Nat.reduceAdd]; omega)

open Classical in
/-- Polynomial call-count bound for `absorbAdaptiveHybridCheck`. -/
theorem absorbAdaptiveHybridCheck_polyBounded (C₀ : ℕ → Finset (Fin n))
    {ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ}
    {Z : CompEnv n In Out NetQ NetR SubIn SubOut NQ NR Viewρ View₁}
    {pρ pZ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (hZ : Z.PolyBounded pZ) (target : Bool) :
    (absorbAdaptiveHybridCheck mode C₀ ρ Z target).PolyBounded
      (absorbAdaptiveCheckPoly pZ pρ) := fun κ z => by
  rw [eval_absorbAdaptiveCheckPoly]
  exact absorbAdaptiveHybridCheck_isQueryBounded_at mode C₀ (hρ κ) (hZ κ z) target

end CheckMachine

open Classical in
/-- A single `.status` check environment is bounded by `absorbAdaptiveCheckPoly pZ pρ`. -/
theorem query_status_polyBounded (pZ pρ : Polynomial ℕ) {AdvQ AdvR : Type}
    (C₀ : ℕ → Finset (Fin n)) :
    AdaptiveEnvironment.PolyBounded
      (fun (κ : ℕ) (_ : List Bool) =>
        ProbOracleComp.query
          (spec := adaptiveExecSpec n SubIn SubOut AdvQ AdvR) (.inl .status) >>= fun C =>
          pure (decide (C = C₀ κ)))
      (absorbAdaptiveCheckPoly pZ pρ) := fun κ _ => by
  rw [eval_absorbAdaptiveCheckPoly]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by omega)

/-! ### Generic machine and `closeEval` plumbing -/

private theorem runFrom_liftAdaptiveAdversary_liftSubParty {SubIn SubOut AdvQ₁ AdvR₁ Q₂ R₂ γ : Type}
    (M : Machine (netSpec Q₂ R₂) (netSpec AdvQ₁ AdvR₁))
    (prog : ProbOracleComp (partySpec n SubIn SubOut) γ) (s : M.State) :
    (liftAdaptiveAdversary (n := n) (In := SubIn) (Out := SubOut) M).runFrom
        (liftSubParty prog) s =
      (fun a => (a, s)) <$> liftSubParty prog := by
  refine Machine.runFrom_interpret_of_forward (liftAdaptiveAdversary M) _ _ (fun q s => ?_) prog s
  cases q with
  | inl k =>
    exact (Machine.runFrom_call ..).trans ((StateT.run_lift _ s).trans (bind_pure_comp _ _))
  | inr p =>
    exact (Machine.runFrom_query _ _ s).trans ((StateT.run_lift _ s).trans (bind_pure_comp _ _))

/-- Defining handler equation for `liftAdaptiveAdversary` on adversary `.inr` queries. -/
theorem liftAdaptiveAdversary_handle_inr {In Out Q R AdvQ AdvR : Type}
    (A : Machine (netSpec Q R) (netSpec AdvQ AdvR)) (q : AdvQ) (s : A.State) :
    ((liftAdaptiveAdversary (n := n) (In := In) (Out := Out) A).handle (.inr q)).run s =
      liftAdaptiveNet ((A.handle q).run s) := rfl

/-- Handler unfolding equation for `Machine.comp`. -/
theorem machine_comp_handle_run {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}
    (A : Machine J E) (P : Machine I J) (q : ιE) (s : A.State × P.State) :
    ((A.comp P).handle q).run s =
      Equiv.prodAssoc (E q) A.State P.State <$> P.runFrom ((A.handle q).run s.1) s.2 := rfl

/-- Pointwise congruence for `closeEval (p >>= f) y` restricted to `(closeEval p).support`. -/
theorem closeEval_bind_congr_of_mem_support {α β : Type} (p : ProbOracleComp OracleSpec.empty α)
    (f g : α → ProbOracleComp OracleSpec.empty β) (y : β)
    (h : ∀ a ∈ (closeEval p).support, closeEval (f a) y = closeEval (g a) y) :
    closeEval (p >>= f) y = closeEval (p >>= g) y := by
  rw [closeEval_bind, closeEval_bind, PMF.bind_apply, PMF.bind_apply]
  exact Probability.PMF.tsum_mul_congr_support (closeEval p) h

/-- Pointwise equality intertwining for `closeEval (M₁.runFrom prog s₁ >>= f) y`. -/
theorem closeEval_runFrom_eq_intertwine {ιE α β : Type} {E : ιE → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (R : M₁.State → M₂.State → Prop)
    (prog : ProbOracleComp E α) (s₁ : M₁.State) (s₂ : M₂.State) (hR : R s₁ s₂)
    (f : α × M₁.State → ProbOracleComp OracleSpec.empty β)
    (g : α × M₂.State → ProbOracleComp OracleSpec.empty β) (y : β)
    (hfg : ∀ a s₁' s₂', R s₁' s₂' → closeEval (f (a, s₁')) y = closeEval (g (a, s₂')) y)
    (hstep : ∀ (q : ιE) (s₁' : M₁.State) (s₂' : M₂.State)
      (k₁ : E q × M₁.State → ProbOracleComp OracleSpec.empty β)
      (k₂ : E q × M₂.State → ProbOracleComp OracleSpec.empty β),
      R s₁' s₂' →
      (∀ r s₁'' s₂'', R s₁'' s₂'' → closeEval (k₁ (r, s₁'')) y = closeEval (k₂ (r, s₂'')) y) →
      closeEval ((M₁.handle q).run s₁' >>= k₁) y = closeEval ((M₂.handle q).run s₂' >>= k₂) y) :
    closeEval (M₁.runFrom prog s₁ >>= f) y = closeEval (M₂.runFrom prog s₂ >>= g) y := by
  induction prog using OracleComp.induction generalizing s₁ s₂ with
  | pure a => exact hfg a s₁ s₂ hR
  | query_bind q _ ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, Machine.runFrom_bind, bind_assoc]
    rcases q with k | q
    · rw [runFrom_query_sample, runFrom_query_sample, bind_map_left, bind_map_left,
        closeEval_bind, closeEval_bind, PMF.bind_apply, PMF.bind_apply]
      exact tsum_congr fun a => congrArg _ (ih a s₁ s₂ hR)
    · rw [runFrom_query_inr, runFrom_query_inr]
      exact hstep q s₁ s₂ _ _ hR fun r s₁'' s₂'' hR' => ih r s₁'' s₂'' hR'

/-- Single-step corruption-set update invariant for `adaptiveRouter`. -/
theorem corrupted_of_mem_support_adaptiveRouter_handle {View : Type}
    (mode : CorruptionMode) (P : AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ)
    (C₀ : Finset (Fin n)) (q : AdaptivePartyQ n In ⊕ AdaptiveNetQ n In NetQ)
    (rs : AdaptiveRouterState (P.machine κ).State View n)
    {y : adaptiveProtocolSpec n In Out NetQ NetR View q ×
      AdaptiveRouterState (P.machine κ).State View n}
    (hy : y ∈ (closeEval (((adaptiveRouter mode P κ C₀).handle q).run rs)).support) :
    y.2.corrupted =
      (fun q' : AdaptivePartyQ n In ⊕ AdaptiveNetQ n In NetQ =>
        match q' with
        | .inr (.corrupt i) => if mode = .adaptive then insert i rs.corrupted else rs.corrupted
        | _ => rs.corrupted) q := by
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | nq) <;>
    dsimp only [adaptiveRouter, StateT.run] at hy
  on_goal 4 =>
    cases mode <;> split_ifs at hy with hi <;>
      · uc_norm at hy
        supp_cases hy
        simp [hi, Finset.insert_eq_of_mem]
  all_goals
    try split_ifs at hy
    all_goals
      uc_norm at hy
      supp_cases hy
      rfl

private theorem corrupted_eq_of_mem_support_adaptiveRouter_liftSubParty {γ : Type}
    (mode : CorruptionMode) (φ : SubP n SubIn SubOut NQ NR View₂) (κ : ℕ)
    (C₀ : Finset (Fin n)) (prog : ProbOracleComp (partySpec n SubIn SubOut) γ)
    (rφ : SubRouterSt φ κ) {x : γ × SubRouterSt φ κ}
    (hx : x ∈ (closeEval ((adaptiveRouter mode φ κ C₀).runFrom
      (liftSubParty (AdvQ := AdaptiveNetQ n SubIn NQ) (AdvR := AdaptiveNetR SubOut NR View₂)
        prog) rφ)).support) :
    x.2.corrupted = rφ.corrupted := by
  have hinv : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun q => match q with | .inl (.party _ _) => True | _ => False)
      (liftSubParty (AdvQ := AdaptiveNetQ n SubIn NQ) (AdvR := AdaptiveNetR SubOut NR View₂)
        prog) := by
    clear hx
    induction prog using OracleComp.induction with
    | pure _ => exact .pure _
    | query_bind q _ ih =>
      simp only [PFunctor.FreeM.bind_eq_bind]
      uc_norm [liftSubParty, OracleComp.interpret_bind, OracleComp.interpret_query]
      cases q <;> exact .bind (.query trivial) ih
  refine mem_support_closeEval_runFrom_invariant (adaptiveRouter mode φ κ C₀)
    (fun q => match q with | .inl (.party _ _) => True | _ => False)
    (fun r₁ r₂ => r₂.corrupted = r₁.corrupted) (fun _ => rfl) (fun h₁ h₂ => h₂.trans h₁)
    _ hinv rφ hx fun q r₁ y hq hy => ?_
  rcases q with (⟨_, _⟩ | _) | _
  · exact corrupted_of_mem_support_adaptiveRouter_handle mode φ κ C₀ _ r₁ hy
  all_goals exact False.elim hq

section SyncSteps
variable (mode : CorruptionMode) (ρ : HybridP n In Out NetQ NetR SubIn SubOut Viewρ)
  (φ : SubP n SubIn SubOut NQ₂ NR₂ View₂)
  (S_D : SubSim n SubIn SubOut NQ₂ NR₂ View₂ NQ₁ NR₁ View₁) (κ : ℕ)

/-- Running `checkOuterStep` on `adaptiveExecMachine` bypasses the simulator and runs
`liftSubParty prog` directly on `adaptiveRouter`. -/
theorem runFrom_adaptiveExecMachine_checkOuterStep {α' γ' : Type}
    (prog : ProbOracleComp (partySpec n SubIn SubOut) (α' × (ρ.machine κ).State))
    (wrap : α' → γ') (s : AbsorbCheckState (ρ.machine κ).State Viewρ n)
    (sS : (S_D.machine κ).State) (rφ : SubRouterSt φ κ) :
    Equiv.prodAssoc _ _ _ <$> (adaptiveExecMachine mode φ S_D κ).runFrom
        (checkOuterStep ρ κ prog wrap s) (sS, rφ) =
      (adaptiveRouter mode φ κ (S_D.initial κ)).runFrom (liftSubParty prog) rφ >>=
        fun ⟨⟨out, sρ'⟩, rφ'⟩ =>
        pure (wrap out,
          { outer := ρ.recordSnapshot κ sρ' s.outer.corrupted s.outer.trace
            desynced := s.desynced }, sS, rφ') := by
  uc_norm! [checkOuterStep, adaptiveExecMachine, Machine.runFrom_comp,
    runFrom_liftAdaptiveAdversary_liftSubParty, Equiv.prodAssoc_apply]

open Classical in
/-- Relate an unchecked forwarded query to `checkStatusStep` on every supported simulator step. -/
theorem closeEval_forward_eq_checkStatusStep {Sρ γ : Type}
    (q : AdaptiveNetQ n SubIn NQ₁) (sS : (S_D.machine κ).State) (rφ : SubRouterSt φ κ)
    (rρ' : AdaptiveRouterState Sρ Viewρ n) (wrap : AdaptiveNetR SubOut NR₁ View₁ → γ)
    (k₁ : γ × AdaptiveRouterState Sρ Viewρ n × (adaptiveExecMachine mode φ S_D κ).State →
      ProbOracleComp OracleSpec.empty β)
    (k₂ : γ × AbsorbCheckState Sρ Viewρ n × (adaptiveExecMachine mode φ S_D κ).State →
      ProbOracleComp OracleSpec.empty β)
    (y : β)
    (h : ∀ rSub sS' rφ', ((rSub, sS'), rφ') ∈ (closeEval
        ((adaptiveRouter mode φ κ (S_D.initial κ)).runFrom
          (liftAdaptiveNet (((S_D.machine κ).handle q).run sS)) rφ)).support →
      closeEval (k₁ (wrap rSub, rρ', sS', rφ')) y =
        closeEval (k₂ (wrap rSub,
          { outer := rρ', desynced := decide (rφ'.corrupted ≠ rρ'.corrupted) }, sS', rφ')) y) :
    closeEval (Equiv.prodAssoc _ _ _ <$> (adaptiveExecMachine mode φ S_D κ).runFrom
        (ProbOracleComp.query (spec := SubExecSpec n SubIn SubOut NQ₁ NR₁ View₁) (.inr q) >>=
          fun r => pure (wrap r, rρ'))
        (sS, rφ) >>= k₁) y =
      closeEval (Equiv.prodAssoc _ _ _ <$> (adaptiveExecMachine mode φ S_D κ).runFrom
        (checkStatusStep q false rρ' wrap) (sS, rφ) >>= k₂) y := by
  uc_norm [adaptiveExecMachine, checkStatusStep, Machine.comp, StateT.run, liftAdaptiveAdversary,
    Machine.liftRight]
  rw [PMF.bind_apply, PMF.bind_apply]
  refine Probability.PMF.tsum_mul_congr_support _ fun ⟨⟨rSub, sS'⟩, rφ'⟩ hmem => ?_
  uc_norm [Equiv.prodAssoc_apply, StateT.lift, adaptiveRouter, StateT.run, Bool.false_or]
  exact h rSub sS' rφ' hmem

/-- Synchronization state invariant relating `absorbAdaptiveMachine` and
`absorbAdaptiveCheckMachine` under `CorruptSync`. -/
@[expose] def AbsorbSyncRel (C₀ : Finset (Fin n)) :
    OuterRouterSt ρ κ × (S_D.machine κ).State × SubRouterSt φ κ →
    AbsorbCheckState (ρ.machine κ).State Viewρ n × (S_D.machine κ).State × SubRouterSt φ κ → Prop
  | (rρ, sS₁, rφ₁), (sA, sS₂, rφ₂) =>
    rρ = sA.outer ∧ sA.desynced = false ∧ (sS₁, rφ₁) = (sS₂, rφ₂) ∧
      rφ₁.corrupted = rρ.corrupted ∧ C₀ ⊆ rφ₁.corrupted

open Classical in
/-- Outer-activation step for `eval_absorbAdaptiveHybrid_eq_check`. -/
theorem absorbHybridCheck_outer_step {α' γ' : Type} (C₀ : Finset (Fin n))
    (rρ : OuterRouterSt ρ κ) (sS : (S_D.machine κ).State) (rφ : SubRouterSt φ κ)
    (hc : rφ.corrupted = rρ.corrupted) (hsub : C₀ ⊆ rφ.corrupted)
    (k₁ : γ' × OuterRouterSt ρ κ × (adaptiveExecMachine mode φ S_D κ).State →
      ProbOracleComp OracleSpec.empty Bool)
    (k₂ : γ' × AbsorbCheckState (ρ.machine κ).State Viewρ n ×
      (adaptiveExecMachine mode φ S_D κ).State → ProbOracleComp OracleSpec.empty Bool)
    (hcont : ∀ r s₁' s₂', AbsorbSyncRel ρ φ S_D κ C₀ s₁' s₂' →
      closeEval (k₁ (r, s₁')) true = closeEval (k₂ (r, s₂')) true)
    (prog : ProbOracleComp (partySpec n SubIn SubOut) (α' × (ρ.machine κ).State))
    (wrap : α' → γ') :
    closeEval (Equiv.prodAssoc _ _ _ <$> (adaptiveExecMachine mode φ S_D κ).runFrom
      (liftSubParty prog >>= fun x =>
        pure (wrap x.1, ρ.recordSnapshot κ x.2 rρ.corrupted rρ.trace)) (sS, rφ) >>= k₁)
      true =
    closeEval (Equiv.prodAssoc _ _ _ <$> (adaptiveExecMachine mode φ S_D κ).runFrom
      (checkOuterStep ρ κ prog wrap { outer := rρ, desynced := false }) (sS, rφ) >>= k₂)
      true := by
  conv_lhs =>
    enter [1, 1]
    tactic =>
      uc_norm! [adaptiveExecMachine, Machine.runFrom_comp,
        runFrom_liftAdaptiveAdversary_liftSubParty]
  conv_rhs =>
    enter [1, 1]
    tactic => uc_norm [runFrom_adaptiveExecMachine_checkOuterStep]
  refine closeEval_bind_congr_of_mem_support _ _ _ true fun ⟨⟨out, s'⟩, rφ'⟩ hmem => ?_
  have hC := corrupted_eq_of_mem_support_adaptiveRouter_liftSubParty mode φ κ (S_D.initial κ)
    prog rφ hmem
  uc_norm [Equiv.prodAssoc_apply]
  exact hcont (wrap out) _ _ ⟨rfl, rfl, rfl, hC.trans hc, hC ▸ hsub⟩

end SyncSteps

end Cslib.Crypto.Protocols.UC.AdaptiveCompositionInternal
