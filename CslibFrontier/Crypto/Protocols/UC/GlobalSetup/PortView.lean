/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount

/-!
# Binding views of a shared setup before classical UC composition

A view maps a client's requests into the shared backend. Each request retains the response
type of its image. Absorbing a hybrid protocol preserves the view of its direct global
calls, including after static corruption routing.

For example, a resource may take pairs of a caller and a request. The view `Prod.mk i`
lets a client send requests with caller `i` fixed by the wiring. The client never receives
the full interface. More generally the map need not be injective or surjective.

These results concern the classical, static-corruption, call-bounded model. They are
original laws of this library's wiring. Binding a view restricts the calls of the
connected client. The deployment chooses which views to grant.

## Main definitions

* `bindTarget` and `bindOuter` translate direct calls by a protocol and its parent.
* `bindAdv` and `bindEnv` translate direct calls by the adversary and the environment.

## Main results

The identities `gAbsorbAdversary_bind` and `gAbsorbHybrid_bind` move a common view outside
the absorbed context. The simulator laws move it in the opposite direction. All are
equalities of machines or programs, before linking a single stateful setup. Bounds
count oracle calls and private samples, with no time charge for computing a view.
-/

public section

namespace Cslib.Crypto.Protocols.UC.GlobalPort

variable {Q R : Type} {B : R → Type} {ι : Type} {L : ι → Type}

/-- Rebind only global calls and preserve the party, network, or execution port on the left. -/
@[expose] def onRight (L : ι → Type) (f : Q → R) :
    (i : ι ⊕ Q) → ProbOracleComp (L ⊕ₒ B) ((L ⊕ₒ (fun x => B (f x))) i)
  | .inl i => ProbOracleComp.query (spec := L ⊕ₒ B) (.inl i)
  | .inr q => ProbOracleComp.query (spec := L ⊕ₒ B) (.inr (f q))

/-- Translate the shared-setup calls of a program, preserving its other port and private samples. -/
@[expose] def rename (L : ι → Type) (f : Q → R) {α : Type}
    (p : ProbOracleComp (L ⊕ₒ (fun x => B (f x))) α) : ProbOracleComp (L ⊕ₒ B) α :=
  ProbOracleComp.simulate (onRight (B := B) L f) p

variable {n : Nat} {In Out NQ NR X Y U V : Type}

/-- Bind the global view of a hybrid protocol before composing it with a subroutine. -/
@[expose] def bindOuter (f : Q → R)
    (ρ : GlobalHybridProtocol n In Out NQ NR X Y (fun x => B (f x))) :
    GlobalHybridProtocol n In Out NQ NR X Y B := fun κ C => {
  State := (ρ κ C).State
  init := (ρ κ C).init
  handle q := fun s => rename (B := B) _ f (((ρ κ C).handle q).run s) }

/-- Bind the view used by the environment for its direct global calls. -/
@[expose] def bindEnv {AQ AR : Type} (f : Q → R)
    (Z : GlobalEnvironment n In Out AQ AR (fun x => B (f x))) :
    GlobalEnvironment n In Out AQ AR B := fun κ z => rename (B := B) _ f (Z κ z)

/-- Bind a protocol's direct calls to a view of the shared resource. -/
@[expose] def bindTarget (f : Q → R) (π : GlobalProtocol n X Y U V (fun x => B (f x))) :
    GlobalProtocol n X Y U V B := fun κ C => {
  State := (π κ C).State
  init := (π κ C).init
  handle q := fun s => ProbOracleComp.simulate (fun x => ProbOracleComp.query (f x))
    (((π κ C).handle q).run s) }

private theorem lift_rename (f : Q → R) {α : Type}
    (p : ProbOracleComp (partySpec n X Y ⊕ₒ (fun x => B (f x))) α) :
    liftPartyWithG (NetQ := U) (NetR := V) (rename (B := B) _ f p) =
      rename (B := B) _ f (liftPartyWithG (NetQ := U) (NetR := V) p) := by
  unfold liftPartyWithG rename ProbOracleComp.simulate
  simp only [OracleComp.substitute_eq_interpret, OracleComp.interpret_interpret]
  congr 1
  funext q
  rcases q with k | (l | q) <;>
    simp [OracleComp.sumHandler, ProbOracleComp.sample, ProbComp.unifFin, onRight,
      ProbOracleComp.query]

/-- Absorbing the outer protocol before binding its global port yields exactly the same
program as binding both its calls and the environment's calls before absorption. -/
theorem gAbsorbHybrid_bind (f : Q → R) (C : Finset (Fin n))
    (ρ : GlobalHybridProtocol n In Out NQ NR X Y (fun x => B (f x)))
    (Z : GlobalEnvironment n In Out (RoutedNetQ n In (NQ ⊕ RoutedNetQ n X U))
      (RoutedNetR Out (NR ⊕ RoutedNetR Y V)) (fun x => B (f x))) :
    gAbsorbHybrid C (bindOuter (B := B) f ρ) (bindEnv (B := B) f Z) =
      bindEnv (B := B) f (gAbsorbHybrid C ρ Z) := by
  funext κ z
  let small := passRight (routeCorrupt C (gHybridWrap (NQ := RoutedNetQ n X U)
    (NR := RoutedNetR Y V) (ρ κ C)))
  let big := passRight (routeCorrupt C (gHybridWrap (NQ := RoutedNetQ n X U)
    (NR := RoutedNetR Y V) (bindOuter (B := B) f ρ κ C)))
  have hstep : ∀ q (s : small.State), big.runFrom (onRight (B := B) _ f q) s =
      Prod.map id id <$>
        ProbOracleComp.simulate (onRight (B := B) _ f) ((small.handle q).run s) := by
    intro q s
    change (ρ κ C).State at s
    change _ = id <$> _
    erw [id_map]
    cases q with
    | inr q =>
      erw [onRight, Machine.runFrom_query]
      change (_ >>= fun a => pure (a, s)) = ProbOracleComp.simulate _ (_ >>= fun a => pure (a, s))
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure]
      rfl
    | inl q =>
      erw [onRight, Machine.runFrom_query]
      cases q with
      | inl p =>
        rcases p with ⟨i, x⟩
        by_cases h : i ∈ C
        · simp only [small, big, passRight, routeCorrupt, h, ite_true]
          exact (ProbOracleComp.simulate_pure ..).symm
        · simp only [small, big, passRight, routeCorrupt, h, ite_false]
          exact lift_rename (B := B) f _
      | inr q =>
        rcases q with ⟨i, x⟩ | (oq | sq)
        · by_cases h : i ∈ C
          · simp only [small, big, passRight, routeCorrupt, routeNet, h, ite_true]
            erw [StateT.run_map, StateT.run_map, ProbOracleComp.simulate_map]
            congr 1
            exact lift_rename (B := B) f _
          · simp only [small, big, passRight, routeCorrupt, routeNet, h, ite_false]
            exact (ProbOracleComp.simulate_pure ..).symm
        · simp only [small, big, passRight, routeCorrupt, routeNet, gHybridWrap, hybridWrapWith,
            bindOuter, StateT.run_map]
          simp only [ProbOracleComp.simulate_map]
          congr 1
          dsimp only [StateT.run]
          rw [show ∀ {α β : Type} (k : α → β)
              (x : ProbOracleComp (partySpec n X Y ⊕ₒ (fun x => B (f x))) α),
            k <$> rename (B := B) _ f x = rename (B := B) _ f (k <$> x) from
              fun k x => (ProbOracleComp.simulate_map ..).symm]
          exact lift_rename (B := B) f _
        · simp only [small, big, passRight, routeCorrupt, routeNet, gHybridWrap, hybridWrapWith]
          erw [StateT.run_map, StateT.run_map, StateT.run_lift, StateT.run_lift,
            ProbOracleComp.simulate_map, ProbOracleComp.simulate_bind,
            ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
          simp only [ProbOracleComp.simulate_pure]
          rfl
  exact Machine.link_simulate_left big small id (onRight (B := B) _ f)
    (onRight (B := B) _ f) (id_map _).symm hstep (Z κ z)

/-- Bind an adversary's or simulator's direct global calls while retaining its network port. -/
@[expose] def bindAdv {AQ AR BQ BR : Type} (f : Q → R)
    (A : GlobalAdversary n AQ AR BQ BR (fun q => B (f q))) :
    GlobalAdversary n AQ AR BQ BR B := fun κ C => {
  State := (A κ C).State
  init := (A κ C).init
  handle q := fun s => rename (B := B) _ f (((A κ C).handle q).run s) }

private theorem liftNet_rename (f : Q → R) {α : Type}
    (p : ProbOracleComp (netSpec U V ⊕ₒ (fun q => B (f q))) α) :
    liftNetWithG (n := n) (In := In) (Out := Out) (rename (B := B) _ f p) =
      rename (B := B) _ f (liftNetWithG (n := n) (In := In) (Out := Out) p) := by
  unfold liftNetWithG rename ProbOracleComp.simulate
  simp only [OracleComp.substitute_eq_interpret, OracleComp.interpret_interpret]
  congr 1
  funext q
  rcases q with k | (l | q) <;>
    simp [OracleComp.sumHandler, ProbOracleComp.sample, ProbComp.unifFin, onRight,
      ProbOracleComp.query]

/-- The environment obtained by absorbing a real adversary still has its original global view. -/
theorem gAbsorbAdversary_bind {AQ AR : Type} (f : Q → R) (C : Finset (Fin n))
    (A : GlobalAdversary n AQ AR U V (fun q => B (f q)))
    (Z : GlobalEnvironment n In Out AQ AR (fun q => B (f q))) :
    gAbsorbAdversary C (bindAdv (B := B) f A) (bindEnv (B := B) f Z) =
      bindEnv (B := B) f (gAbsorbAdversary C A Z) := by
  funext κ z
  let small := gLiftAdversary (n := n) (In := In) (Out := Out) (A κ C)
  let big := gLiftAdversary (n := n) (In := In) (Out := Out) (bindAdv (B := B) f A κ C)
  have hstep : ∀ q (s : small.State), big.runFrom (onRight (B := B) _ f q) s =
      Prod.map id id <$>
        ProbOracleComp.simulate (onRight (B := B) _ f) ((small.handle q).run s) := by
    intro q s
    change _ = id <$> _
    erw [id_map]
    rcases q with (p|q)|q
    · erw [onRight, Machine.runFrom_query]
      change (_ >>= fun a => pure (a, s)) = ProbOracleComp.simulate _ (_ >>= fun a => pure (a, s))
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure]
      rfl
    · erw [onRight, Machine.runFrom_query]
      exact liftNet_rename f _
    · erw [onRight, Machine.runFrom_query]
      change (_ >>= fun a => pure (a, s)) = ProbOracleComp.simulate _ (_ >>= fun a => pure (a, s))
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure]
      rfl
  exact Machine.link_simulate_left big small id (onRight (B := B) _ f)
    (onRight (B := B) _ f) (id_map _).symm hstep (Z κ z)

private theorem rename_comp {P α : Type} (L : ι → Type) (f : Q → R) (g : P → Q)
    (p : ProbOracleComp (L ⊕ₒ (fun x => B (f (g x)))) α) :
    rename (B := B) L f (rename (B := fun x => B (f x)) L g p) =
      rename (B := B) L (f ∘ g) p := by
  simp only [rename, ProbOracleComp.simulate_simulate]
  congr 1
  funext q
  cases q <;> simp [onRight]

/-- Nesting two environment views stamps requests with the composed map. -/
theorem bindEnv_comp {P AQ AR : Type} (f : Q → R) (g : P → Q)
    (Z : GlobalEnvironment n In Out AQ AR (fun p => B (f (g p)))) :
    bindEnv (B := B) f (bindEnv (B := fun x => B (f x)) g Z) =
      bindEnv (B := B) (f ∘ g) Z := by
  funext κ z
  exact rename_comp (B := B) _ f g (Z κ z)

/-- Binding an environment along `id` leaves it unchanged. -/
theorem bindEnv_id {AQ AR : Type} (Z : GlobalEnvironment n In Out AQ AR B) :
    bindEnv (B := B) id Z = Z := by
  funext κ z
  have hid : onRight (B := B) (execSpec n In Out AQ AR) id =
      fun q => ProbOracleComp.query (spec := execSpec n In Out AQ AR ⊕ₒ B) q := by
    funext q
    cases q <;> rfl
  simp only [bindEnv, rename, hid, ProbOracleComp.simulate_query_self]

private theorem rename_isBounded {α : Type} (f : Q → R)
    (p : ProbOracleComp (L ⊕ₒ (fun q => B (f q))) α)
    {k : Nat} (hp : OracleComp.IsQueryBounded p k) :
    OracleComp.IsQueryBounded (rename (B := B) L f p) k := by
  unfold rename
  refine ProbOracleComp.isQueryBounded_simulate_withSamples ?_ hp
  rintro (i | q) <;> exact .query _

/-- All global requests produced by the binding lie in the image of the view, even for
arbitrary client code and replies. Calls on the left port remain unrestricted. -/
theorem queriesSatisfy_rename {α : Type} (f : Q → R)
    (p : ProbOracleComp (L ⊕ₒ (fun q => B (f q))) α) :
    ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (fun r => r ∈ Set.range f))
      (rename (B := B) L f p) := by
  unfold rename
  apply ProbOracleComp.queriesSatisfy_simulate
  rintro (i | q)
  · exact ProbOracleComp.QueriesSatisfy.query trivial
  · exact ProbOracleComp.QueriesSatisfy.query ⟨q, rfl⟩

/-- A bound at one input to an environment survives the translation of its global calls. -/
theorem bindEnv_isQueryBounded {AQ AR : Type} (f : Q → R)
    {Z : GlobalEnvironment n In Out AQ AR (fun q => B (f q))}
    {κ k : ℕ} {z : List Bool} (h : OracleComp.IsQueryBounded (Z κ z) k) :
    OracleComp.IsQueryBounded (bindEnv (B := B) f Z κ z) k :=
  rename_isBounded f _ h

/-- A bound for a fixed outer protocol also holds after binding its global port. -/
theorem bindOuter_isBounded (f : Q → R)
    {ρ : GlobalHybridProtocol n In Out NQ NR X Y (fun q => B (f q))}
    {κ k : ℕ} {C : Finset (Fin n)} (h : (ρ κ C).IsBounded k) :
    (bindOuter (B := B) f ρ κ C).IsBounded k :=
  ⟨h.1, fun q s => rename_isBounded f _ (h.2 q s)⟩

/-- Binding a target preserves the activation bound for each corruption set. -/
theorem bindTarget_isBounded (f : Q → R)
    {π : GlobalProtocol n X Y U V (fun q => B (f q))}
    {κ k : ℕ} {C : Finset (Fin n)} (h : (π κ C).IsBounded k) :
    (bindTarget (B := B) f π κ C).IsBounded k :=
  ⟨h.1, fun q s => ProbOracleComp.isQueryBounded_simulate_withSamples
    (handler := fun x => ProbOracleComp.query (spec := B) (f x))
    (fun _ => .query _) (h.2 q s)⟩

/-- Binding an adversary preserves its activation bound for each corruption set. -/
theorem bindAdv_isBounded {AQ AR BQ BR : Type} (f : Q → R)
    {A : GlobalAdversary n AQ AR BQ BR (fun q => B (f q))}
    {κ k : ℕ} {C : Finset (Fin n)} (h : (A κ C).IsBounded k) :
    (bindAdv (B := B) f A κ C).IsBounded k :=
  ⟨h.1, fun q s => rename_isBounded f _ (h.2 q s)⟩

/-- Embedding the environment's direct calls preserves its budget. -/
theorem bindEnv_polyBounded {AQ AR : Type} (f : Q → R)
    {Z : GlobalEnvironment n In Out AQ AR (fun q => B (f q))}
    {p : Polynomial Nat} (hZ : Z.PolyBounded p) :
    (bindEnv (B := B) f Z).PolyBounded p :=
  fun κ z => bindEnv_isQueryBounded f (hZ κ z)

/-- The outer protocol's direct calls each cost one query after binding. -/
theorem bindOuter_polyBounded (f : Q → R)
    {ρ : GlobalHybridProtocol n In Out NQ NR X Y (fun q => B (f q))}
    {p : Polynomial Nat} (hρ : ρ.PolyBounded p) :
    (bindOuter (B := B) f ρ).PolyBounded p :=
  fun κ C => bindOuter_isBounded f (hρ κ C)

/-- Binding the direct global calls of a protocol preserves its activation budget. -/
theorem bindTarget_polyBounded (f : Q → R)
    {π : GlobalProtocol n X Y U V (fun q => B (f q))}
    {p : Polynomial Nat} (hπ : π.PolyBounded p) :
    (bindTarget (B := B) f π).PolyBounded p :=
  fun κ C => bindTarget_isBounded f (hπ κ C)

/-- Binding the caller's view preserves the adversary's initialization and activation
budgets. This counts private samples and imported calls, without charging for evaluation. -/
theorem bindAdv_polyBounded {AQ AR BQ BR : Type} (f : Q → R)
    {A : GlobalAdversary n AQ AR BQ BR (fun q => B (f q))}
    {p : Polynomial Nat} (hA : A.PolyBounded p) :
    (bindAdv (B := B) f A).PolyBounded p :=
  fun κ C => bindAdv_isBounded f (hA κ C)

/-- Two consecutive adversary bindings act by the composite request map. -/
theorem bindAdv_comp {AQ AR : Type} {I J K : Type} {D : K → Type} (f : J → K) (g : I → J)
    (A : GlobalAdversary n AQ AR U V (fun i => D (f (g i)))) :
    bindAdv (B := D) f (bindAdv (B := fun j => D (f j)) g A) =
      bindAdv (B := D) (f ∘ g) A := by
  funext κ C
  simp only [bindAdv, StateT.run]
  congr 1
  funext q s
  exact rename_comp (B := D) _ f g (((A κ C).handle q).run s)

/-- Two consecutive hybrid bindings act by the composite request map. -/
theorem bindOuter_comp {I J K : Type} {D : K → Type} (f : J → K) (g : I → J)
    (ρ : GlobalHybridProtocol n In Out NQ NR X Y (fun i => D (f (g i)))) :
    bindOuter (B := D) f (bindOuter (B := fun j => D (f j)) g ρ) =
      bindOuter (B := D) (f ∘ g) ρ := by
  funext κ C
  simp only [bindOuter, StateT.run]
  congr 1
  funext q s
  exact rename_comp (B := D) _ f g (((ρ κ C).handle q).run s)

/-- A dummy adversary only relays network calls, so any global binding has the same effect. -/
theorem bindAdv_dummy (f : Q → R) :
    bindAdv (B := B) f (gDummyAdversary n U V (fun q => B (f q))) =
      gDummyAdversary n U V B := by
  funext κ C
  simp only [bindAdv, gDummyAdversary, StateT.run_lift, rename,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query]
  rfl

/-- A black-box simulator can be assembled entirely in the client view. In particular, direct
calls made by the adversary pass through the same binding as calls by the simulator. -/
theorem bindAdv_gCompSim {AQ AR : Type} (f : Q → R)
    (D : GlobalAdversary n X Y U V (fun q => B (f q)))
    (A : GlobalAdversary n AQ AR X Y (fun q => B (f q))) :
    bindAdv (B := B) f (gCompSim D A) =
      gCompSim (bindAdv (B := B) f D) (bindAdv (B := B) f A) := by
  funext κ C
  let small := passRight (D κ C)
  let big := passRight (bindAdv (B := B) f D κ C)
  have h : ∀ q (s : small.State), big.runFrom (onRight (B := B) _ f q) s =
      Prod.map id id <$>
        ProbOracleComp.simulate (onRight (B := B) _ f) ((small.handle q).run s) := by
    intro q s
    change _ = id <$> _
    erw [id_map]
    cases q with
    | inl q => erw [onRight, Machine.runFrom_query]; rfl
    | inr q =>
      erw [onRight, Machine.runFrom_query]
      change (_ >>= fun a => pure (a, s)) = ProbOracleComp.simulate _ (_ >>= fun a => pure (a, s))
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure]
      rfl
  have hr := Machine.runFrom_simulate_left (α := AR × (A κ C).State) big small id
    (onRight (B := B) _ f) (onRight (B := B) _ f) h
  unfold bindAdv gCompSim Machine.comp
  congr 1
  funext q s
  dsimp only [StateT.run, rename]
  rw [ProbOracleComp.simulate_map]
  have he := hr (((A κ C).handle q).run s.1) s.2
  change _ = id <$> _ at he
  erw [id_map] at he
  exact congrArg (fun p => Equiv.prodAssoc _ _ _ <$> p) he.symm

private theorem liftSubNet_rename (f : Q → R) {α : Type}
    (p : ProbOracleComp (netSpec (RoutedNetQ n X U) (RoutedNetR Y V) ⊕ₒ (fun q => B (f q))) α) :
    gLiftSubNet (In := In) (Out := Out) (NetQ := NQ) (NetR := NR) (rename (B := B) _ f p) =
      rename (B := B) _ f (gLiftSubNet (In := In) (Out := Out) (NetQ := NQ) (NetR := NR) p) := by
  unfold gLiftSubNet rename ProbOracleComp.simulate
  simp only [OracleComp.substitute_eq_interpret, OracleComp.interpret_interpret]
  congr 1
  funext q
  rcases q with k | (l | q) <;>
    simp [OracleComp.sumHandler, ProbOracleComp.sample, ProbComp.unifFin, onRight,
      ProbOracleComp.query]

/-- Binding commutes with extending a subroutine simulator to the composite network. -/
theorem bindAdv_gHybridSim {U' V' : Type} (f : Q → R)
    (D : GlobalAdversary n (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') (fun q => B (f q))) :
    bindAdv (B := B) f (gHybridSim (In := In) (Out := Out) (NetQ := NQ) (NetR := NR) D) =
      gHybridSim (bindAdv (B := B) f D) := by
  funext κ C
  unfold bindAdv gHybridSim gHybridSimMachine
  congr 1
  funext q s
  rcases q with p | (u | q)
  · simp only [StateT.run_lift, rename, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    rfl
  · simp only [StateT.run_lift, rename, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    rfl
  · simp only [StateT.run_map]
    dsimp only [StateT.run]
    rw [← liftSubNet_rename]
    simp only [rename, ProbOracleComp.simulate_map]

/-- Restrict a protocol to a view and then install the view in a larger setup. -/
theorem bindTarget_comp {P : Type} (f : Q → R) (g : P → Q)
    (π : GlobalProtocol n X Y U V (fun p => B (f (g p)))) :
    bindTarget (B := B) f (bindTarget (B := fun q => B (f q)) g π) =
      bindTarget (B := B) (f ∘ g) π := by
  funext κ C
  simp only [bindTarget, StateT.run, ProbOracleComp.simulate_simulate,
    ProbOracleComp.simulate_query, Function.comp_def]

/-- Binding a protocol along `id` leaves it unchanged. -/
theorem bindTarget_id (π : GlobalProtocol n X Y U V B) :
    bindTarget (B := B) id π = π := by
  funext κ C
  simp only [bindTarget, id_eq, ProbOracleComp.simulate_query_self]
  rfl

/-- An ideal functionality makes no direct global setup calls, so binding its view leaves
`IdealFunctionality.toGlobalProtocol` unchanged. -/
theorem bindTarget_toGlobalProtocol (f : Q → R) (F : IdealFunctionality n X Y U V) :
    bindTarget (B := B) f (F.toGlobalProtocol (GSpec := fun x => B (f x))) =
      F.toGlobalProtocol (GSpec := B) := by
  funext κ C
  simp only [bindTarget, IdealFunctionality.toGlobalProtocol]
  congr 1
  funext q s
  rcases q with ⟨i, x⟩ | q <;> exact ProbOracleComp.simulate_sample _ _

private theorem routed_step (f : Q → R) (π : GlobalProtocol n X Y U V (fun q => B (f q)))
    (κ : ℕ) (C : Finset (Fin n)) :
    let small := shareRight (routeCorrupt C (π κ C))
    let big := shareRight (routeCorrupt C (bindTarget (B := B) f π κ C))
    let τ := fun q => ProbOracleComp.query (spec := B) (f q)
    ∀ q (s : small.State), big.runFrom (onRight (B := B) _ f q) s =
      Prod.map id id <$> ProbOracleComp.simulate τ ((small.handle q).run s) := by
  intro small big τ q s
  change (π κ C).State at s
  change _ = id <$> _
  erw [id_map]
  rcases q with (⟨i, x⟩ | (⟨i, x⟩ | u)) | g
  · erw [onRight, Machine.runFrom_query]
    by_cases h : i ∈ C <;>
      simp only [big, small, shareRight, routeCorrupt, h, ↓reduceIte, bindTarget, StateT.run, τ]
    rfl
  · erw [onRight, Machine.runFrom_query]
    by_cases h : i ∈ C <;>
      simp only [big, small, shareRight, routeCorrupt, routeNet, h, ↓reduceIte, bindTarget, τ]
    · erw [StateT.run_map, StateT.run_map, ProbOracleComp.simulate_map]
      rfl
    · exact (ProbOracleComp.simulate_pure ..).symm
  · erw [onRight, Machine.runFrom_query]
    simp only [big, small, shareRight, routeCorrupt, routeNet, bindTarget, τ]
    erw [StateT.run_map, StateT.run_map, ProbOracleComp.simulate_map]
    rfl
  · erw [onRight, Machine.runFrom_query]
    change (_ >>= fun a => pure (a, s)) = ProbOracleComp.simulate _ (_ >>= fun a => pure (a, s))
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_pure]
    rfl

/-- Bind the global calls of the routed protocol and of its caller together. Linking before
the translation preserves the full interaction tree for any static corruption set. -/
theorem link_bindTarget {α : Type} (f : Q → R)
    (π : GlobalProtocol n X Y U V (fun q => B (f q))) (C : Finset (Fin n)) (κ : ℕ)
    (z : ProbOracleComp (execSpec n X Y (RoutedNetQ n X U) (RoutedNetR Y V) ⊕ₒ
      (fun q => B (f q))) α) :
    (shareRight (routeCorrupt C (bindTarget (B := B) f π κ C))).link (rename (B := B) _ f z) =
      ProbOracleComp.simulate (fun q => ProbOracleComp.query (spec := B) (f q))
        ((shareRight (routeCorrupt C (π κ C))).link z) :=
  Machine.link_simulate_left (shareRight (routeCorrupt C (bindTarget (B := B) f π κ C)))
    (shareRight (routeCorrupt C (π κ C))) id (onRight (B := B) _ f)
    (fun q => ProbOracleComp.query (spec := B) (f q)) (id_map _).symm
    (routed_step (B := B) f π κ C) z

/-- A common view can be applied to a whole composite or separately to the outer machine
and the routed subroutine. Both components still access the same setup. -/
theorem bindTarget_gCompose (f : Q → R)
    (ρ : GlobalHybridProtocol n In Out NQ NR X Y (fun q => B (f q)))
    (π : GlobalProtocol n X Y U V (fun q => B (f q))) :
    bindTarget (B := B) f (gCompose ρ π) =
      gCompose (bindOuter (B := B) f ρ) (bindTarget (B := B) f π) := by
  funext κ C
  let small := shareRight (routeCorrupt C (π κ C))
  let big := shareRight (routeCorrupt C (bindTarget (B := B) f π κ C))
  let τ := fun q => ProbOracleComp.query (spec := B) (f q)
  have hstep := routed_step (B := B) f π κ C
  have wrap : ∀ q s,
      ((gHybridWrap (NQ := RoutedNetQ n X U) (NR := RoutedNetR Y V)
        (bindOuter (B := B) f ρ κ C)).handle q).run s =
        rename (B := B) _ f (((gHybridWrap (NQ := RoutedNetQ n X U) (NR := RoutedNetR Y V)
          (ρ κ C)).handle q).run s) := by
    rintro (p | u | v) s
    · exact lift_rename f _
    · simp only [gHybridWrap, hybridWrapWith, bindOuter, StateT.run_map]
      dsimp only [StateT.run]
      rw [← lift_rename]
      simp only [rename, ProbOracleComp.simulate_map]
    · change (_ >>= fun a => pure (a, s)) =
        ProbOracleComp.simulate _ (_ >>= fun a => pure (a, s))
      erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_query]
      simp only [ProbOracleComp.simulate_pure]
      rfl
  unfold bindTarget gCompose Machine.comp
  congr 1
  funext q s
  have hr := Machine.runFrom_simulate_left big small id (onRight (B := B) _ f) τ hstep
    (((gHybridWrap (NQ := RoutedNetQ n X U) (NR := RoutedNetR Y V)
      (ρ κ C)).handle q).run s.1) s.2
  dsimp only [StateT.run]
  rw [ProbOracleComp.simulate_map]
  have he := (congrArg (fun p => big.runFrom p s.2) (wrap q s.1)).trans hr
  change _ = id <$> _ at he
  erw [id_map] at he
  exact congrArg (fun p => Equiv.prodAssoc _ _ _ <$> p) he.symm

end Cslib.Crypto.Protocols.UC.GlobalPort
