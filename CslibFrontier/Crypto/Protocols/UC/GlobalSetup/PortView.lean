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

/-- Left-port queries pass through `onRight` unchanged. -/
@[simp] theorem onRight_inl (L : ι → Type) (f : Q → R) (i : ι) :
    onRight (B := B) L f (.inl i) = ProbOracleComp.query (spec := L ⊕ₒ B) (.inl i) := rfl

/-- Right-port global queries are translated along `f` by `onRight`. -/
@[simp] theorem onRight_inr (L : ι → Type) (f : Q → R) (q : Q) :
    onRight (B := B) L f (.inr q) = ProbOracleComp.query (spec := L ⊕ₒ B) (.inr (f q)) := rfl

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

private theorem simulate_query_pair {ι₁ ι₂ α : Type} {S₁ : ι₁ → Type} {S₂ : ι₂ → Type}
    (σ : (i : ι₁) → ProbOracleComp S₂ (S₁ i)) (q : ι₁) (s : α) :
    (σ q >>= fun a => pure (a, s)) =
      ProbOracleComp.simulate σ (ProbOracleComp.query q >>= fun a => pure (a, s)) := by
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure]

section OnRightSim

variable {ιE ιI ιI' α : Type} {E : ιE → Type} {I : ιI → Type} {I' : ιI' → Type} (f : Q → R)
  (big : Machine I' (E ⊕ₒ B)) (small : Machine I (E ⊕ₒ (fun x => B (f x))))
  (e : small.State → big.State) (τ : (i : ιI) → ProbOracleComp I' (I i))
  (hinl : ∀ i s, (big.handle (.inl i)).run (e s) =
    Prod.map id e <$> ProbOracleComp.simulate τ ((small.handle (.inl i)).run s))
  (hinr : ∀ q s, (big.handle (.inr (f q))).run (e s) =
    Prod.map id e <$> ProbOracleComp.simulate τ ((small.handle (.inr q)).run s))

include hinl hinr in
private theorem onRight_step :
    ∀ q s, big.runFrom (onRight (B := B) E f q) (e s) =
      Prod.map id e <$> ProbOracleComp.simulate τ ((small.handle q).run s) := by
  rintro (i | q) s
  · simpa only [onRight_inl, Machine.runFrom_query] using hinl i s
  · simpa only [onRight_inr, Machine.runFrom_query] using hinr q s

include hinl hinr in
private theorem runFrom_simulate_onRight
    (p : ProbOracleComp (E ⊕ₒ (fun x => B (f x))) α) (s : small.State) :
    big.runFrom (rename (B := B) E f p) (e s) =
      Prod.map id e <$> ProbOracleComp.simulate τ (small.runFrom p s) :=
  Machine.runFrom_simulate_left big small e _ τ (onRight_step f big small e τ hinl hinr) p s

include hinl hinr in
private theorem link_simulate_onRight (hinit : big.init = e <$> small.init)
    (z : ProbOracleComp (E ⊕ₒ (fun x => B (f x))) α) :
    big.link (rename (B := B) E f z) = ProbOracleComp.simulate τ (small.link z) :=
  Machine.link_simulate_left big small e _ τ hinit (onRight_step f big small e τ hinl hinr) z

end OnRightSim

private theorem rename_interpret_comm {ι₁ ι₂ α : Type} {L₁ : ι₁ → Type} {L₂ : ι₂ → Type}
    (f : Q → R)
    (h₁ : (q : ι₁ ⊕ Q) → ProbOracleComp (L₂ ⊕ₒ (fun x => B (f x))) ((L₁ ⊕ₒ (fun x => B (f x))) q))
    (h₂ : (q : ι₁ ⊕ R) → ProbOracleComp (L₂ ⊕ₒ B) ((L₁ ⊕ₒ B) q))
    (hinl : ∀ i, rename (B := B) L₂ f (h₁ (.inl i)) = h₂ (.inl i))
    (hinr₁ : ∀ q, h₁ (.inr q) = ProbOracleComp.query (Sum.inr q))
    (hinr₂ : ∀ r, h₂ (.inr r) = ProbOracleComp.query (Sum.inr r))
    (p : ProbOracleComp (L₁ ⊕ₒ (fun x => B (f x))) α) :
    OracleComp.interpret
        (OracleComp.sumHandler (fun k => OracleComp.query (Sum.inl k)) h₂)
        (rename (B := B) L₁ f p) =
      rename (B := B) L₂ f (OracleComp.interpret
        (OracleComp.sumHandler (fun k => OracleComp.query (Sum.inl k)) h₁) p) := by
  simp only [rename, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
    OracleComp.interpret_interpret]
  refine congrArg (OracleComp.interpret · p)
    (funext fun | .inl _ | .inr (.inl _) | .inr (.inr _) => ?_)
  · simp [OracleComp.sumHandler, ProbOracleComp.sample, ProbComp.unifFin]
  · simpa [OracleComp.sumHandler, onRight, ProbOracleComp.query, rename,
      ProbOracleComp.simulate, OracleComp.substitute_eq_interpret] using (hinl _).symm
  · simp [OracleComp.sumHandler, onRight, ProbOracleComp.query, hinr₁, hinr₂]

private theorem lift_rename (f : Q → R) {α : Type}
    (p : ProbOracleComp (partySpec n X Y ⊕ₒ (fun x => B (f x))) α) :
    liftPartyWithG (NetQ := U) (NetR := V) (rename (B := B) _ f p) =
      rename (B := B) _ f (liftPartyWithG (NetQ := U) (NetR := V) p) := by
  unfold liftPartyWithG
  apply rename_interpret_comm (B := B) f <;> intro <;> rfl

/-- Absorbing the outer protocol before binding its global port yields exactly the same
program as binding both its calls and the environment's calls before absorption. -/
theorem gAbsorbHybrid_bind (f : Q → R) (C : Finset (Fin n))
    (ρ : GlobalHybridProtocol n In Out NQ NR X Y (fun x => B (f x)))
    (Z : GlobalEnvironment n In Out (RoutedNetQ n In (NQ ⊕ RoutedNetQ n X U))
      (RoutedNetR Out (NR ⊕ RoutedNetR Y V)) (fun x => B (f x))) :
    gAbsorbHybrid C (bindOuter (B := B) f ρ) (bindEnv (B := B) f Z) =
      bindEnv (B := B) f (gAbsorbHybrid C ρ Z) := by
  funext κ z
  refine link_simulate_onRight (B := B) f _ _ id (onRight (B := B) _ f)
    (fun q s => ?_) (fun g s => ?_) (id_map _).symm (Z κ z)
  · dsimp only [passRight, routeCorrupt, routeNet, gHybridWrap, hybridWrapWith, bindOuter] at s ⊢
    rw [Prod.map_id, id_map]
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | oq | sq)
    · by_cases h : i ∈ C <;>
        simp only [h, ↓reduceIte, StateT.run_pure, ProbOracleComp.simulate_pure, id_eq]
      exact lift_rename (B := B) f _
    · by_cases h : i ∈ C <;>
        simp only [h, ↓reduceIte, StateT.run_map, StateT.run_pure, ProbOracleComp.simulate_map,
          ProbOracleComp.simulate_pure, id_eq]
      exact congrArg _ (lift_rename (B := B) f _)
    · simp only [StateT.run_map, ProbOracleComp.simulate_map, id_eq]
      dsimp only [StateT.run]
      rw [rename, ← ProbOracleComp.simulate_map]
      exact congrArg _ (lift_rename (B := B) f _)
    · simp only [StateT.run_map, StateT.run_lift, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
        id_eq]
      rfl
  · dsimp only [passRight, routeCorrupt, gHybridWrap, hybridWrapWith, bindOuter] at s ⊢
    rw [Prod.map_id, id_map]
    exact simulate_query_pair (onRight (B := B) _ f) (.inr g) s

/-- Bind an adversary's or simulator's direct global calls while retaining its network port. -/
@[expose] def bindAdv {AQ AR BQ BR : Type} (f : Q → R)
    (A : GlobalAdversary n AQ AR BQ BR (fun q => B (f q))) :
    GlobalAdversary n AQ AR BQ BR B := fun κ C => {
  State := (A κ C).State
  init := (A κ C).init
  handle q := fun s => rename (B := B) _ f (((A κ C).handle q).run s) }

/-- The environment obtained by absorbing a real adversary still has its original global view. -/
theorem gAbsorbAdversary_bind {AQ AR : Type} (f : Q → R) (C : Finset (Fin n))
    (A : GlobalAdversary n AQ AR U V (fun q => B (f q)))
    (Z : GlobalEnvironment n In Out AQ AR (fun q => B (f q))) :
    gAbsorbAdversary C (bindAdv (B := B) f A) (bindEnv (B := B) f Z) =
      bindEnv (B := B) f (gAbsorbAdversary C A Z) := by
  funext κ z
  refine link_simulate_onRight (B := B) f _ _ id (onRight (B := B) _ f)
    (fun q s => ?_) (fun g s => ?_) (id_map _).symm (Z κ z)
  · dsimp only [gLiftAdversary, bindAdv] at s ⊢
    rw [Prod.map_id, id_map]
    rcases q with p | q
    · exact simulate_query_pair (onRight (B := B) _ f) (Sum.inl (Sum.inl p)) s
    · apply rename_interpret_comm (B := B) f <;> intro <;> rfl
  · dsimp only [gLiftAdversary, bindAdv] at s ⊢
    rw [Prod.map_id, id_map]
    exact simulate_query_pair (onRight (B := B) _ f) (Sum.inr g) s

private theorem rename_comp {P α : Type} (L : ι → Type) (f : Q → R) (g : P → Q)
    (p : ProbOracleComp (L ⊕ₒ (fun x => B (f (g x)))) α) :
    rename (B := B) L f (rename (B := fun x => B (f x)) L g p) =
      rename (B := B) L (f ∘ g) p := by
  simp only [rename, ProbOracleComp.simulate_simulate]
  exact congrArg (ProbOracleComp.simulate · p) (funext fun | .inl _ | .inr _ => by simp)

/-- Nesting two environment views stamps requests with the composed map. -/
@[simp] theorem bindEnv_comp {P AQ AR : Type} (f : Q → R) (g : P → Q)
    (Z : GlobalEnvironment n In Out AQ AR (fun p => B (f (g p)))) :
    bindEnv (B := B) f (bindEnv (B := fun x => B (f x)) g Z) =
      bindEnv (B := B) (f ∘ g) Z :=
  funext fun κ => funext fun z => rename_comp (B := B) _ f g (Z κ z)

/-- Binding an environment along `id` leaves it unchanged. -/
@[simp] theorem bindEnv_id {AQ AR : Type}
    (Z : GlobalEnvironment n In Out AQ AR B) :
    bindEnv (B := B) id Z = Z :=
  funext fun κ => funext fun z => by
    have hid : onRight (B := B) (execSpec n In Out AQ AR) id = ProbOracleComp.query :=
      funext fun | .inl _ | .inr _ => rfl
    simp only [bindEnv, rename, hid, ProbOracleComp.simulate_query_self]

private theorem rename_isBounded {α : Type} (f : Q → R)
    (p : ProbOracleComp (L ⊕ₒ (fun q => B (f q))) α)
    {k : Nat} (hp : OracleComp.IsQueryBounded p k) :
    OracleComp.IsQueryBounded (rename (B := B) L f p) k :=
  ProbOracleComp.isQueryBounded_simulate_withSamples (fun | .inl _ | .inr _ => .query _) hp

/-- All global requests produced by the binding lie in the image of the view, even for
arbitrary client code and replies. Calls on the left port remain unrestricted. -/
theorem queriesSatisfy_rename {α : Type} (f : Q → R)
    (p : ProbOracleComp (L ⊕ₒ (fun q => B (f q))) α) :
    ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (fun r => r ∈ Set.range f))
      (rename (B := B) L f p) :=
  ProbOracleComp.queriesSatisfy_simulate
    (fun | .inl _ => .query trivial | .inr q => .query ⟨q, rfl⟩) p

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
@[simp] theorem bindAdv_comp {AQ AR : Type} {I J K : Type} {D : K → Type}
    (f : J → K) (g : I → J) (A : GlobalAdversary n AQ AR U V (fun i => D (f (g i)))) :
    bindAdv (B := D) f (bindAdv (B := fun j => D (f j)) g A) =
      bindAdv (B := D) (f ∘ g) A :=
  funext fun κ => funext fun C => congrArg (Machine.mk _ _) (funext fun q => funext fun s =>
    rename_comp (B := D) _ f g (((A κ C).handle q).run s))

/-- Two consecutive hybrid bindings act by the composite request map. -/
@[simp] theorem bindOuter_comp {I J K : Type} {D : K → Type}
    (f : J → K) (g : I → J)
    (ρ : GlobalHybridProtocol n In Out NQ NR X Y (fun i => D (f (g i)))) :
    bindOuter (B := D) f (bindOuter (B := fun j => D (f j)) g ρ) =
      bindOuter (B := D) (f ∘ g) ρ :=
  funext fun κ => funext fun C => congrArg (Machine.mk _ _) (funext fun q => funext fun s =>
    rename_comp (B := D) _ f g (((ρ κ C).handle q).run s))

/-- A dummy adversary only relays network calls, so any global binding has the same effect. -/
@[simp] theorem bindAdv_dummy (f : Q → R) :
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
  refine congrArg (Machine.mk _ _) (funext fun q => funext fun ⟨s₁, s₂⟩ => ?_)
  dsimp only [bindAdv, gCompSim, Machine.comp, StateT.run, rename]
  rw [ProbOracleComp.simulate_map]
  have he := runFrom_simulate_onRight (B := B) (α := AR × (A κ C).State) f
    (passRight (bindAdv (B := B) f D κ C)) (passRight (D κ C)) id (onRight (B := B) _ f)
    (fun _ _ => by
      dsimp only [passRight, bindAdv]
      rw [Prod.map_id, id_map]
      rfl)
    (fun g s => (simulate_query_pair (onRight (B := B) _ f) (.inr g) s).trans (id_map _).symm)
    (((A κ C).handle q).run s₁) s₂
  exact (Functor.map_map _ _ _).symm.trans (congrArg (Equiv.prodAssoc _ _ _ <$> ·) he.symm)

/-- Binding commutes with extending a subroutine simulator to the composite network. -/
theorem bindAdv_gHybridSim {U' V' : Type} (f : Q → R)
    (D : GlobalAdversary n (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') (fun q => B (f q))) :
    bindAdv (B := B) f (gHybridSim (In := In) (Out := Out) (NetQ := NQ) (NetR := NR) D) =
      gHybridSim (bindAdv (B := B) f D) := by
  funext κ C
  unfold bindAdv gHybridSim gHybridSimMachine
  refine congrArg (Machine.mk _ _) (funext fun q => funext fun s => ?_)
  match q with
  | .inl _ | .inr (.inl _) =>
      simp only [StateT.run_lift, rename, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_pure, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
      rfl
  | .inr (.inr _) =>
      simp only [StateT.run_map]
      dsimp only [StateT.run]
      refine Eq.trans ?_ (congrArg gLiftSubNet (ProbOracleComp.simulate_map _ _ _))
      symm
      unfold gLiftSubNet
      apply rename_interpret_comm (B := B) f <;>
        first | exact fun _ => ProbOracleComp.simulate_map .. | exact fun _ => rfl

/-- Restrict a protocol to a view and then install the view in a larger setup. -/
@[simp] theorem bindTarget_comp {P : Type} (f : Q → R) (g : P → Q)
    (π : GlobalProtocol n X Y U V (fun p => B (f (g p)))) :
    bindTarget (B := B) f (bindTarget (B := fun q => B (f q)) g π) =
      bindTarget (B := B) (f ∘ g) π := by
  funext κ C
  simp only [bindTarget, StateT.run, ProbOracleComp.simulate_simulate,
    ProbOracleComp.simulate_query, Function.comp_def]

/-- Binding a protocol along `id` leaves it unchanged. -/
@[simp] theorem bindTarget_id (π : GlobalProtocol n X Y U V B) :
    bindTarget (B := B) id π = π := by
  funext κ C
  simp only [bindTarget, id_eq, ProbOracleComp.simulate_query_self]
  rfl

/-- An ideal functionality makes no direct global setup calls, so binding its view leaves
`IdealFunctionality.toGlobalProtocol` unchanged. -/
@[simp] theorem bindTarget_toGlobalProtocol (f : Q → R)
    (F : IdealFunctionality n X Y U V) :
    bindTarget (B := B) f (F.toGlobalProtocol (GSpec := fun x => B (f x))) =
      F.toGlobalProtocol (GSpec := B) := by
  funext κ C
  simp only [bindTarget, IdealFunctionality.toGlobalProtocol]
  refine congrArg (Machine.mk _ _) (funext fun q => funext fun s => ?_)
  rcases q with ⟨i, x⟩ | q <;> exact ProbOracleComp.simulate_sample _ _

private theorem routed_step_inl (f : Q → R) (π : GlobalProtocol n X Y U V (fun q => B (f q)))
    (κ : ℕ) (C : Finset (Fin n)) (q : (Fin n × X) ⊕ RoutedNetQ n X U)
    (s : (shareRight (routeCorrupt C (π κ C))).State) :
    ((shareRight (routeCorrupt C (bindTarget (B := B) f π κ C))).handle (.inl q)).run s =
      Prod.map id id <$> ProbOracleComp.simulate (fun q => ProbOracleComp.query (spec := B) (f q))
        (((shareRight (routeCorrupt C (π κ C))).handle (.inl q)).run s) := by
  dsimp only [shareRight, routeCorrupt, routeNet, bindTarget] at s ⊢
  rw [Prod.map_id, id_map]
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | u)
  case inr.inr =>
    simp only [StateT.run_map, ProbOracleComp.simulate_map]
    rfl
  all_goals
    by_cases h : i ∈ C <;>
      simp only [h, ↓reduceIte, StateT.run_map, ProbOracleComp.simulate_map, StateT.run_pure,
        ProbOracleComp.simulate_pure]
    rfl

private theorem routed_step_inr (f : Q → R) (π : GlobalProtocol n X Y U V (fun q => B (f q)))
    (κ : ℕ) (C : Finset (Fin n)) (g : Q)
    (s : (shareRight (routeCorrupt C (π κ C))).State) :
    ((shareRight (routeCorrupt C (bindTarget (B := B) f π κ C))).handle (.inr (f g))).run s =
      Prod.map id id <$> ProbOracleComp.simulate (fun q => ProbOracleComp.query (spec := B) (f q))
        (((shareRight (routeCorrupt C (π κ C))).handle (.inr g)).run s) :=
  (simulate_query_pair (fun q => ProbOracleComp.query (spec := B) (f q)) g s).trans (id_map _).symm

/-- Bind the global calls of the routed protocol and of its caller together. Linking before
the translation preserves the full interaction tree for any static corruption set. -/
theorem link_bindTarget {α : Type} (f : Q → R)
    (π : GlobalProtocol n X Y U V (fun q => B (f q))) (C : Finset (Fin n)) (κ : ℕ)
    (z : ProbOracleComp (execSpec n X Y (RoutedNetQ n X U) (RoutedNetR Y V) ⊕ₒ
      (fun q => B (f q))) α) :
    (shareRight (routeCorrupt C (bindTarget (B := B) f π κ C))).link (rename (B := B) _ f z) =
      ProbOracleComp.simulate (fun q => ProbOracleComp.query (spec := B) (f q))
        ((shareRight (routeCorrupt C (π κ C))).link z) :=
  link_simulate_onRight (B := B) f (shareRight (routeCorrupt C (bindTarget (B := B) f π κ C)))
    (shareRight (routeCorrupt C (π κ C))) id
    (fun q => ProbOracleComp.query (spec := B) (f q))
    (routed_step_inl (B := B) f π κ C) (routed_step_inr (B := B) f π κ C) (id_map _).symm z

/-- A common view can be applied to a whole composite or separately to the outer machine
and the routed subroutine. Both components still access the same setup. -/
theorem bindTarget_gCompose (f : Q → R)
    (ρ : GlobalHybridProtocol n In Out NQ NR X Y (fun q => B (f q)))
    (π : GlobalProtocol n X Y U V (fun q => B (f q))) :
    bindTarget (B := B) f (gCompose ρ π) =
      gCompose (bindOuter (B := B) f ρ) (bindTarget (B := B) f π) := by
  funext κ C
  have wrap : ∀ q (s : (ρ κ C).State),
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
    · simp only [gHybridWrap, hybridWrapWith, bindOuter, rename, StateT.run_lift,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure]
      rfl
  unfold bindTarget gCompose Machine.comp
  refine congrArg (Machine.mk _ _) (funext fun q => funext fun ⟨s₁, s₂⟩ => ?_)
  dsimp only [StateT.run]
  rw [ProbOracleComp.simulate_map]
  have he := (congrArg (fun p => (shareRight (routeCorrupt C
      (bindTarget (B := B) f π κ C))).runFrom p s₂) (wrap q s₁)).trans
    (runFrom_simulate_onRight (B := B) f
      (shareRight (routeCorrupt C (bindTarget (B := B) f π κ C)))
      (shareRight (routeCorrupt C (π κ C))) id (fun q => ProbOracleComp.query (spec := B) (f q))
      (routed_step_inl (B := B) f π κ C) (routed_step_inr (B := B) f π κ C)
      (((gHybridWrap (NQ := RoutedNetQ n X U) (NR := RoutedNetR Y V)
        (ρ κ C)).handle q).run s₁) s₂)
  exact (Functor.map_map _ _ _).symm.trans (congrArg (Equiv.prodAssoc _ _ _ <$> ·) he.symm)

end Cslib.Crypto.Protocols.UC.GlobalPort
