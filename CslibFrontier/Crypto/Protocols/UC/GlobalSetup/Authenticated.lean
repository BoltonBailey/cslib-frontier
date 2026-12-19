/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Forwarding
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.PortView
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.SessionPath

/-!
# Authenticated views of a global setup

This is an opt-in variant of `GEmulatesWithin` in CSLib's classical, statically corrupted,
call-bounded execution. It uses `gAdvantage` and the same live setup on both sides. The
deployment assigns each component a set of positions, with the same reservation in both
worlds. A leaf with one position can use `bindTarget` to attach it to every request.
A composite may use several positions, with the bindings installed *before* composition.
A machine given several positions can choose among them. Use separate leaf bindings for
positions that must be isolated from each other. In particular, CSLib represents a protocol
for several parties as one machine. To authenticate each party separately, assign distinct
positions and check that each handler uses the right one. The view enforces the reservation
of the machine as a whole. Reserving an unowned position excludes outside callers.
When only the ideal protocol should use it, restrict the real machine to a smaller
view before binding it into the common reservation.

## Static corruption

In addition to the usual party input routing by `routeCorrupt`, a deployment can assign
positions to parties. The direct global port of the adversary and the simulator then admits
their own requests and those from reserved positions owned by parties in the execution's
corruption set. These calls bypass the network. The setup sees the selected position and receives
no corruption set. A position with no owner (for example a functionality) is never delegated.
Give the ownership map explicitly, using `fun _ => none` if all positions are nondelegable.
Changing this map changes the powers of both sides of the simulation. Other corruption
behavior, such as exposing private state, still belongs to the protocol.

The environment represents the whole surrounding computation. It may use every position
outside the reservation as well as all the adversary's origins, including the adversary
stamp. This is needed for absorption. At the application boundary,
`AuthEmulatesWithin.application` restricts the environment to the environment stamp.
The setup decides which requests to honor. A component remains responsible for validating
requests it forwards on behalf of others.

## Main definitions

* `access` describes the positions delegated to the adversary and simulator.
* `outside` describes the larger set of origins available to the surrounding computation.
* `AuthEmulatesWithin` compares protocols under these two restrictions.

## Main results

* `gAbsorbAdversary_install` preserves the caller when moving an adversary into the environment.
* `AuthEmulatesDummyWithin.emulates` absorbs the adversary without broadening its access.
* `AuthEmulatesWithin.compose` replaces a child under a disjoint reservation.
* `AuthEmulatesWithin.compose_children` obtains this separation from sibling session paths.
* `AuthEmulatesWithin.trans` chains replacements under one reservation.
* `AuthEmulatesWithin.application` restricts the final environment to its own origin.

These original results use the existing execution and static corruption model. Composition charges
the same call budgets as `GEmulatesWithin.compose`. No dynamic allocation or running-time
bound is implicit in these reservations.
-/

public section

namespace Cslib.Crypto.Protocols.UC.GlobalPort

open scoped NNReal

/-- Authenticated origin of a direct setup call. `I` is chosen by the deployment. -/
inductive Caller (I : Type) where
  | environment
  | adversary
  | component (i : I)
  deriving DecidableEq

variable {I Q : Type} {B : Q → Type} {D E : Set I}
  {n : ℕ} {In Out NQ NR X Y U V U' V' AQ AR : Type}

/-- The setup receives the caller and a request. The reply type depends on the request. -/
abbrev Stamped (I : Type) (B : Q → Type) (r : Caller I × Q) := B r.2

/-- Restrict the first field of a request to a set of positions or permitted caller origins. -/
abbrev Inside (D : Set I) (B : Q → Type) (r : D × Q) := B r.2

/-- Install a component's positions on the global interface. -/
@[expose] def inside (D : Set I) (r : D × Q) : Caller I × Q :=
  (.component r.1.val, r.2)

/-- A single deployed component uses its assigned position even on adversarial activations.
Use this for a single party or a functionality. If several parties share this binding,
delegating it grants the entire position. -/
@[expose] def atPosition (i : D) (π : GlobalProtocol n X Y U V B) :
    GlobalProtocol n X Y U V (Inside D B) :=
  bindTarget (B := Inside D B) (Prod.mk i) π

/-- Permitted direct origins for the adversary or simulator in a static deployment.
`none` designates a position that cannot be delegated under any party corruption. -/
@[expose] def access (D : Set I) (owner : I → Option (Fin n)) (C : Finset (Fin n)) :
    Set (Caller I) := {c | match c with
  | .adversary => True
  | .environment => False
  | .component i => i ∈ D ∧ ∃ p ∈ C, owner i = some p }

/-- In addition to its own origin and those outside the reservation, a replacement context
can use all the adversary's origins. This allows absorbing an arbitrary adversary. -/
@[expose] def outside (D : Set I) (owner : I → Option (Fin n)) (C : Finset (Fin n)) :
    Set (Caller I) := {c | match c with
  | .component i => i ∈ D → ∃ p ∈ C, owner i = some p
  | _ => True }

/-- The binding drops the evidence of permission. The backend receives just the requested
origin and query. -/
@[expose] def install (P : Set (Caller I)) (r : P × Q) : Caller I × Q := (r.1.val, r.2)

/-- An unowned position cannot be used directly even if every party is corrupt. -/
theorem no_access_of_unowned {owner : I → Option (Fin n)} {i : I} (h : owner i = none)
    (D : Set I) (C : Finset (Fin n)) : Caller.component i ∉ access D owner C :=
  fun ⟨_, _, _, hp⟩ => by simp [h] at hp

/-- A party position is available precisely when reserved and owned by a corrupt party. -/
theorem access_iff {owner : I → Option (Fin n)} {i : I} {p : Fin n}
    (h : owner i = some p) (D : Set I) (C : Finset (Fin n)) :
    Caller.component i ∈ access D owner C ↔ i ∈ D ∧ p ∈ C := by
  simp [access, h]

/-- Adversaries with direct access to the setup under the current corruption set. As in
`GlobalAdversary`, the family receives both `κ` and `C`. The query type depends on `C`. -/
abbrev ScopedAdv (D : Set I) (owner : I → Option (Fin n)) (AQ AR NQ NR : Type) (B : Q → Type) :=
  ℕ → (C : Finset (Fin n)) →
    Machine (netSpec NQ NR ⊕ₒ Inside (access D owner C) B) (netSpec AQ AR)

variable {owner : I → Option (Fin n)}

/-- Fix the static corruption set for the ordinary global execution and its combinators.
The view and the machine use the same set. -/
private def atCorruption (A : ScopedAdv D owner AQ AR NQ NR B) (C : Finset (Fin n)) :
    GlobalAdversary n AQ AR NQ NR (Inside (access D owner C) B) :=
  fun κ _ => A κ C

/-- A single polynomial bounds all the static choices of corrupted parties. -/
@[expose] def ScopedAdv.PolyBounded (A : ScopedAdv D owner AQ AR NQ NR B)
    (p : Polynomial ℕ) : Prop :=
  ∀ κ C, (A κ C).IsBounded (p.eval κ)

private theorem frozen_bound {A : ScopedAdv D owner AQ AR NQ NR B}
    {p : Polynomial ℕ} (h : A.PolyBounded p) (C : Finset (Fin n)) :
    (atCorruption A C).PolyBounded p := fun κ _ => h κ C

/-- Direct global calls go straight to the live setup, using only the origins authorized
by the same corruption set that controls the party inputs. -/
@[expose] def routeAccess (A : ScopedAdv D owner AQ AR NQ NR B) :
    GlobalAdversary n AQ AR NQ NR (Stamped I B) :=
  fun κ C => atSet C κ C
where
  /-- Freeze the corruption set when absorbing the caller into a larger machine. -/
  atSet (C : Finset (Fin n)) : GlobalAdversary n AQ AR NQ NR (Stamped I B) :=
    bindAdv (install (access D owner C)) (fun k _ => A k C)

/-- Binding a permitted origin preserves the budget of every adversary and simulator. -/
theorem routeAccess_polyBounded {A : ScopedAdv D owner AQ AR NQ NR B}
    {p : Polynomial ℕ} (h : A.PolyBounded p) : (routeAccess A).PolyBounded p :=
  fun κ C => bindAdv_polyBounded (B := Stamped I B)
    (install (access D owner C)) (frozen_bound h C) κ C

/-- Every direct setup request of the routed adversary or simulator has a permitted
origin. This holds at every state and for every possible sequence of replies. Network
requests are unrestricted here and are handled by the ordinary corruption router. -/
theorem routeAccess_queriesSatisfy (A : ScopedAdv D owner AQ AR NQ NR B)
    (κ : ℕ) (C : Finset (Fin n)) (q : AQ) (s : (A κ C).State) :
    ProbOracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (fun r => r.1 ∈ access D owner C))
      (((routeAccess A κ C).handle q).run s) :=
  (queriesSatisfy_rename (B := Stamped I B) (install (access D owner C))
    (((A κ C).handle q).run s)).mono fun
      | .inl _, _ => trivial
      | .inr _, ⟨⟨c, _⟩, rfl⟩ => c.property

/-- A reserved position is available to the context exactly when it can be delegated
to the adversary. This includes the case of an unowned functionality position. -/
theorem outside_iff_access {i : I} (hi : i ∈ D) (owner : I → Option (Fin n))
    (C : Finset (Fin n)) :
    Caller.component i ∈ outside D owner C ↔ Caller.component i ∈ access D owner C :=
  ⟨fun h => ⟨hi, h hi⟩, fun h _ => h.2⟩

/-- Concrete emulation for a shared setup with authenticated origins. One simulator family
works for every corruption set, environment, security parameter and auxiliary input.
Both the adversary and the simulator may depend on the set and use the same direct
corrupt-party access. The bound is uniform over the sets. -/
@[expose] def AuthEmulatesWithin (G : GlobalSetup (Stamped I B))
    (owner : I → Option (Fin n))
    (π : GlobalProtocol n X Y U V (Inside D B))
    (φ : GlobalProtocol n X Y U' V' (Inside D B))
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (Aq Ar : Type) (A : ScopedAdv D owner Aq Ar (RoutedNetQ n X U) (RoutedNetR Y V) B)
    (pA : Polynomial ℕ), A.PolyBounded pA →
    ∃ (S : ScopedAdv D owner Aq Ar (RoutedNetQ n X U') (RoutedNetR Y V') B) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
        ∀ (C : Finset (Fin n)) (Z : GlobalEnvironment n X Y Aq Ar (Inside (outside D owner C) B))
          (pZ : Polynomial ℕ), Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
            gAdvantage G (bindTarget (inside D) π) (bindTarget (inside D) φ)
              (routeAccess A) (routeAccess S) C
              (bindEnv (install (outside D owner C)) Z) κ z ≤ ε pA pZ κ

/-- The dummy-adversary test keeps the same set of context positions. -/
@[expose] def AuthEmulatesDummyWithin (G : GlobalSetup (Stamped I B))
    (owner : I → Option (Fin n))
    (π : GlobalProtocol n X Y U V (Inside D B))
    (φ : GlobalProtocol n X Y U' V' (Inside D B))
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∃ S : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') B,
    S.PolyBounded pD ∧
      ∀ (C : Finset (Fin n))
        (Z : GlobalEnvironment n X Y (RoutedNetQ n X U) (RoutedNetR Y V)
          (Inside (outside D owner C) B))
        (pZ : Polynomial ℕ), Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
          gAdvantage G (bindTarget (inside D) π) (bindTarget (inside D) φ)
            (gDummyAdversary n _ _ _) (routeAccess S) C
            (bindEnv (install (outside D owner C)) Z) κ z ≤ ε pZ κ

variable {G : GlobalSetup (Stamped I B)} {π : GlobalProtocol n X Y U V (Inside D B)}
  {φ : GlobalProtocol n X Y U' V' (Inside D B)}

/-- No advantage is incurred by leaving the protocol unchanged. -/
theorem AuthEmulatesWithin.refl (G : GlobalSetup (Stamped I B))
    (π : GlobalProtocol n X Y U V (Inside D B)) :
    AuthEmulatesWithin G owner π π Polynomial.X (fun _ _ _ => 0) :=
  fun _ _ A pA hA => ⟨A, pA, hA, SimPolyBound.refl pA, fun _ _ _ _ _ _ => by simp⟩

/-- At the application boundary, bind the external environment to its own position.
The adversary retains its direct access under the assigned corrupt positions. This
specializes the context restriction. It does not imply emulation with a raw setup port. -/
theorem AuthEmulatesWithin.application {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : AuthEmulatesWithin G owner π φ g ε)
    (A : ScopedAdv D owner AQ AR (RoutedNetQ n X U) (RoutedNetR Y V) B) {pA : Polynomial ℕ}
    (hA : A.PolyBounded pA) :
    ∃ (S : ScopedAdv D owner AQ AR (RoutedNetQ n X U') (RoutedNetR Y V') B) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
        ∀ (C : Finset (Fin n)) (Z : GlobalEnvironment n X Y AQ AR B)
          (pZ : Polynomial ℕ), Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
            gAdvantage G (bindTarget (inside D) π) (bindTarget (inside D) φ)
              (routeAccess A) (routeAccess S) C
              (bindEnv (Prod.mk .environment) Z) κ z ≤ ε pA pZ κ :=
  let ⟨S, pS, hs, hg, ha⟩ := h AQ AR A pA hA
  ⟨S, pS, hs, hg, fun C Z pZ hZ κ z =>
    bindEnv_comp (B := Stamped I B) (install (outside D owner C))
      (Prod.mk ⟨.environment, trivial⟩) Z ▸
      ha C _ pZ (bindEnv_polyBounded (B := Inside (outside D owner C) B)
        (Prod.mk ⟨.environment, trivial⟩) hZ) κ z⟩

/-- Chain two replacements under the same reservation, reusing the first simulator as the
adversary in the second step. The middle experiment has the same bindings in both bounds. -/
theorem AuthEmulatesWithin.trans {ψ : GlobalProtocol n X Y NQ NR (Inside D B)}
    {g₁ g₂ : Polynomial ℕ} {ε₁ ε₂ : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h₁ : AuthEmulatesWithin G owner π φ g₁ ε₁) (h₂ : AuthEmulatesWithin G owner φ ψ g₂ ε₂) :
    AuthEmulatesWithin G owner π ψ (g₂.comp (Polynomial.X + g₁))
      (fun pA pZ κ => ε₁ pA pZ κ + ε₂ (g₁.comp (Polynomial.X + pA)) pZ κ) := by
  intro Aq Ar A pA hA
  obtain ⟨S, pS, hs, hg, ha⟩ := h₁ Aq Ar A pA hA
  obtain ⟨T, pT, ht, hh, hb⟩ := h₂ Aq Ar S (g₁.comp (Polynomial.X + pA))
    (fun κ C => (hs κ C).mono (hg.le_eval_comp κ))
  exact ⟨T, pT, ht, SimPolyBound.trans (fun κ => by
      simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl]) hh,
    fun C Z pZ hZ κ z => (gAdvantage_triangle G _ _ _ _ _ _ C _ κ z).trans
      (add_le_add (ha C Z pZ hZ κ z) (hb C Z pZ hZ κ z))⟩

/-- Routing the dummy adversary through `routeAccess` leaves it unchanged, since the relay makes
no direct global setup calls. -/
theorem routeAccess_gDummyAdversary (D : Set I) (owner : I → Option (Fin n)) :
    routeAccess (D := D) (owner := owner) (B := B)
        (fun κ C => gDummyAdversary n U V (Inside (access D owner C) B) κ C) =
      gDummyAdversary n U V (Stamped I B) := by
  funext k c
  exact congrFun (congrFun (bindAdv_dummy (n := n) (U := U) (V := V)
    (B := Stamped I B) (install (access D owner c))) k) c

/-- Specialize to the one-call relay. No direct global call is introduced by the relay. -/
theorem AuthEmulatesWithin.dummy {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : AuthEmulatesWithin G owner π φ g ε) :
    ∃ pD, SimPolyBound g 1 pD ∧ AuthEmulatesDummyWithin G owner π φ pD (ε 1) := by
  obtain ⟨S, pD, hS, hg, hadv⟩ := h _ _
    (fun κ C => gDummyAdversary n _ _ (Inside (access D owner C) B) κ C) 1
    (fun κ C => gDummyAdversary_polyBounded n _ _ (Inside (access D owner C) B) κ C)
  exact ⟨pD, hg, S, hS, fun C Z pZ hZ κ z => by
    simpa only [routeAccess_gDummyAdversary] using hadv C Z pZ hZ κ z⟩

/-- Every origin permitted to the adversary or simulator is also available to the surrounding
computation. -/
theorem access_subset_outside (D : Set I) (owner : I → Option (Fin n))
    (C : Finset (Fin n)) : access D owner C ⊆ outside D owner C :=
  fun | .environment, h => False.elim h | .adversary, _ => trivial | .component _, h => fun _ => h.2

/-- Include an authorized adversary request in the environment's view without changing
its origin or payload. -/
@[expose] def accessOutsideMap (D : Set I) (owner : I → Option (Fin n)) (C : Finset (Fin n)) :
    ↥(access D owner C) × Q → ↥(outside D owner C) × Q :=
  Prod.map (Set.inclusion (access_subset_outside D owner C)) id

/-- Installing caller identities commutes with absorbing the adversary into the environment.
The environment has a larger set of permissions. The inclusion changes only the permission
proof, even when the adversary calls on behalf of a corrupted party. -/
theorem gAbsorbAdversary_install (A : ScopedAdv D owner AQ AR U V B)
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n X Y AQ AR (Inside (outside D owner C) B)) :
    gAbsorbAdversary C (routeAccess.atSet A C)
        (bindEnv (B := Stamped I B) (install (outside D owner C)) Z) =
      bindEnv (B := Stamped I B) (install (outside D owner C))
        (gAbsorbAdversary C
          (bindAdv (B := Inside (outside D owner C) B)
            (accessOutsideMap D owner C)
            (fun k _ => A k C)) Z) :=
  (congrArg (fun X => gAbsorbAdversary C X _)
    (bindAdv_comp (D := Stamped I B) (install (outside D owner C))
      (accessOutsideMap D owner C) (fun k _ => A k C)).symm).trans
    (gAbsorbAdversary_bind (B := Stamped I B) (install (outside D owner C)) C _ Z)

/-- `routeAccess` commutes with assembling `gCompSim` at a fixed corruption set `C`. -/
theorem routeAccess_atSet_gCompSim
    (S : ScopedAdv D owner X Y U V B)
    (A : ScopedAdv D owner AQ AR X Y B)
    (C : Finset (Fin n)) :
    routeAccess.atSet (fun κ C => gCompSim (fun k _ => S k C) (fun k _ => A k C) κ C) C =
      gCompSim (routeAccess.atSet S C) (routeAccess.atSet A C) :=
  bindAdv_gCompSim (B := Stamped I B) (install (access D owner C))
    (fun k _ => S k C) (fun k _ => A k C)

/-- Attach an adversary with any polynomial covering the private and forwarding branches
at each corruption set. The simulator retains precisely the adversary's caller permissions. -/
private theorem AuthEmulatesDummyWithin.attach {pD p : Polynomial ℕ}
    {ε : Polynomial ℕ → ℕ → ℝ≥0} (h : AuthEmulatesDummyWithin G owner π φ pD ε)
    (hp : ∀ κ C, Ambient.forwardBound (↥(access D owner C) × Q) (pD.eval κ) ≤ p.eval κ) :
    AuthEmulatesWithin G owner π φ (compSimPoly p)
      (fun pA pZ => ε (absorbPoly pZ pA)) := by
  obtain ⟨S, hS, hadv⟩ := h
  intro Aq Ar A pA hA
  refine ⟨fun κ C => gCompSim (atCorruption S C) (atCorruption A C) κ C, pA * (p + 1) + p,
    fun κ C => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
      exact (Ambient.gCompSim_bound (D := atCorruption S C) (A := atCorruption A C)
        (k := κ) (C := C) (hS κ C) (hA κ C)).mono (Ambient.simBound_le_of_le _ (hp κ C)),
    simPolyBound_compSim p pA, fun C Z pZ hZ κ z => ?_⟩
  change gAdvantage G _ _ (routeAccess.atSet A C) (routeAccess.atSet (fun k c =>
    gCompSim (fun k' _ => S k' c) (fun k' _ => A k' c) k c) C) C _ κ z ≤ _
  rw [routeAccess_atSet_gCompSim S A C, gAdvantage_gCompSim, gAbsorbAdversary_install]
  exact hadv C _ _ (gAbsorbAdversary_polyBounded C (bindAdv_polyBounded
    (B := Inside (outside D owner C) B) (accessOutsideMap (Q := Q) D owner C)
    (frozen_bound hA C)) hZ) κ z

/-- Absorption preserves every direct adversary call, including calls as corrupted parties. -/
theorem AuthEmulatesDummyWithin.emulates {pD : Polynomial ℕ}
    {ε : Polynomial ℕ → ℕ → ℝ≥0} (h : AuthEmulatesDummyWithin G owner π φ pD ε) :
    AuthEmulatesWithin G owner π φ (Polynomial.X * (pD + 2) + (pD + 1))
      (fun pA pZ => ε (absorbPoly pZ pA)) := by
  simpa only [compSimPoly, show pD + 1 + 1 = pD + 2 by ring] using h.attach (p := pD + 1)
    fun κ C => by
      rw [Polynomial.eval_add, Polynomial.eval_one]
      exact Ambient.forwardBound_le_succ _ _

/-- Install each component's view before `gCompose`. Security of the replacement additionally
requires disjointness, so that the outer component has no access to the child's positions. -/
@[expose] def compose (ρ : GlobalHybridProtocol n In Out NQ NR X Y (Inside E B))
    (π : GlobalProtocol n X Y U V (Inside D B)) :
    GlobalProtocol n In Out (NQ ⊕ RoutedNetQ n X U) (NR ⊕ RoutedNetR Y V) (Inside (D ∪ E) B) :=
  gCompose (bindOuter (B := Inside (D ∪ E) B)
      (fun r : E × Q => (⟨r.1, Or.inr r.1.property⟩, r.2)) ρ)
    (bindTarget (B := Inside (D ∪ E) B)
      (fun r : D × Q => (⟨r.1, Or.inl r.1.property⟩, r.2)) π)

/-- Route direct calls of a disjoint sibling component `E` into `outside D owner C`. -/
@[expose] def sibling (h : Disjoint D E) (owner : I → Option (Fin n)) (C : Finset (Fin n))
    (r : E × Q) : ↥(outside D owner C) × Q :=
  (⟨.component r.1, fun hd => False.elim (Set.disjoint_left.mp h hd r.1.property)⟩, r.2)

/-- Restricting a reservation from `D ∪ E` to `D` enlarges the surrounding `outside` set. -/
theorem outside_union_subset (D E : Set I) (owner : I → Option (Fin n)) (C : Finset (Fin n)) :
    outside (D ∪ E) owner C ⊆ outside D owner C :=
  fun | .environment, h => h | .adversary, h => h | .component _, h => fun hd => h (Or.inl hd)

/-- Expanding a reservation from `D` to `D ∪ E` enlarges the delegated `access` set. -/
theorem access_subset_union (D E : Set I) (owner : I → Option (Fin n)) (C : Finset (Fin n)) :
    access D owner C ⊆ access (D ∪ E) owner C :=
  fun | .environment, h => h | .adversary, h => h | .component _, h => ⟨Or.inl h.1, h.2⟩

/-- Lift direct calls from `Inside (access D owner C) B` to `Inside (access (D ∪ E) owner C) B`. -/
@[expose] def accessUnionMap (D E : Set I) (owner : I → Option (Fin n)) (C : Finset (Fin n)) :
    ↥(access D owner C) × Q → ↥(access (D ∪ E) owner C) × Q :=
  Prod.map (Set.inclusion (access_subset_union D E owner C)) id

/-- `routeAccess` commutes with extending a child simulator from `D` to `D ∪ E` via `gHybridSim`. -/
theorem routeAccess_atSet_gHybridSim (D E : Set I) (owner : I → Option (Fin n))
    (S : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') B)
    (C : Finset (Fin n)) :
    routeAccess.atSet
      (fun κ C => gHybridSim (In := In) (Out := Out) (NetQ := NQ) (NetR := NR)
        (bindAdv (B := Inside (access (D ∪ E) owner C) B)
          (accessUnionMap D E owner C) (fun k _ => S k C)) κ C) C =
      gHybridSim (In := In) (Out := Out) (NetQ := NQ) (NetR := NR) (routeAccess.atSet S C) :=
  (bindAdv_gHybridSim (B := Stamped I B) (install (access (D ∪ E) owner C)) _).trans
    (congrArg (gHybridSim (In := In) (Out := Out) (NetQ := NQ) (NetR := NR))
      (bindAdv_comp (D := Stamped I B) (install (access (D ∪ E) owner C))
        (accessUnionMap D E owner C) (fun k _ => S k C)))

variable {ρ : GlobalHybridProtocol n In Out NQ NR X Y (Inside E B)}

/-- Advantage reduction for authenticated single-subroutine composition: evaluating
`GlobalPort.compose ρ π` against `GlobalPort.compose ρ φ` with the lifted child simulator reduces
to evaluating `π` against `φ` with `ρ` absorbed into the child's environment. -/
theorem gAdvantage_authCompose (hd : Disjoint D E)
    (S : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') B) (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out (RoutedNetQ n In (NQ ⊕ RoutedNetQ n X U))
      (RoutedNetR Out (NR ⊕ RoutedNetR Y V)) (Inside (outside (D ∪ E) owner C) B))
    (κ : ℕ) (z : List Bool) :
    gAdvantage G (bindTarget (inside (D ∪ E)) (GlobalPort.compose ρ π))
      (bindTarget (inside (D ∪ E)) (GlobalPort.compose ρ φ))
      (gDummyAdversary n _ _ _)
      (routeAccess (fun κ C => gHybridSim (In := In) (Out := Out) (NetQ := NQ) (NetR := NR)
        (bindAdv (B := Inside (access (D ∪ E) owner C) B)
          (accessUnionMap D E owner C) (fun k _ => S k C)) κ C))
      C (bindEnv (install (outside (D ∪ E) owner C)) Z) κ z =
    gAdvantage G (bindTarget (inside D) π) (bindTarget (inside D) φ)
      (gDummyAdversary n _ _ _) (routeAccess S) C
      (bindEnv (install (outside D owner C))
        (gAbsorbHybrid C
          (bindOuter (B := Inside (outside D owner C) B) (sibling hd owner C) ρ)
          (bindEnv (B := Inside (outside D owner C) B)
            (Prod.map (Set.inclusion (outside_union_subset D E owner C)) id) Z))) κ z := by
  have hcomp {U₀ V₀ : Type} (ψ : GlobalProtocol n X Y U₀ V₀ (Inside D B)) :
      bindTarget (B := Stamped I B) (inside (D ∪ E)) (GlobalPort.compose ρ ψ) =
        gCompose (bindOuter (B := Stamped I B) (inside E) ρ)
          (bindTarget (B := Stamped I B) (inside D) ψ) :=
    (bindTarget_gCompose (B := Stamped I B) (inside (D ∪ E)) _ _).trans
      (congrArg₂ gCompose
        (bindOuter_comp (D := Stamped I B) (inside (D ∪ E))
          (fun r : E × Q => (⟨r.1, Or.inr r.1.property⟩, r.2)) ρ)
        (bindTarget_comp (B := Stamped I B) (inside (D ∪ E))
          (fun r : D × Q => (⟨r.1, Or.inl r.1.property⟩, r.2)) ψ))
  have hZ := (gAbsorbHybrid_bind (B := Stamped I B) (install (outside D owner C)) C
      (bindOuter (B := Inside (outside D owner C) B) (sibling hd owner C) ρ)
      (bindEnv (B := Inside (outside D owner C) B)
        (Prod.map (Set.inclusion (outside_union_subset D E owner C)) id) Z)).symm.trans
    (congrArg₂ (gAbsorbHybrid C)
      (bindOuter_comp (D := Stamped I B) (install (outside D owner C)) (sibling hd owner C) ρ)
      (bindEnv_comp (B := Stamped I B) (install (outside D owner C))
        (Prod.map (Set.inclusion (outside_union_subset D E owner C)) id) Z))
  change gAdvantage G _ _ _ (routeAccess.atSet (fun k c => gHybridSim (In := In) (Out := Out)
    (NetQ := NQ) (NetR := NR) (bindAdv (B := Inside (access (D ∪ E) owner c) B)
      (accessUnionMap D E owner c) (fun k' _ => S k' c)) k c) C) C _ κ z = _
  rw [hcomp π, hcomp φ, hZ, routeAccess_atSet_gHybridSim D E owner S C, gAdvantage_gCompose]
  rfl

/-- Extending the deployment adds no new authority to the child simulator. The outer
component can be absorbed because its entire reservation lies outside the child's. -/
theorem AuthEmulatesDummyWithin.compose {pρ pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : AuthEmulatesDummyWithin G owner π φ pD ε) (hρ : ρ.PolyBounded pρ) (hd : Disjoint D E) :
    AuthEmulatesDummyWithin G owner (GlobalPort.compose ρ π) (GlobalPort.compose ρ φ)
      (pD + 1) (fun pZ => ε (absorbPoly pZ pρ)) :=
  let ⟨S, hS, hadv⟩ := h
  ⟨fun κ C => gHybridSim (bindAdv (B := Inside (access (D ∪ E) owner C) B)
      (accessUnionMap D E owner C) (atCorruption S C)) κ C,
    fun κ C => gHybridSim_polyBounded (bindAdv_polyBounded (accessUnionMap D E owner C)
      (frozen_bound hS C)) κ C,
    fun C Z _ hZ κ z => (gAdvantage_authCompose (G := G) (ρ := ρ) (π := π) (φ := φ)
        hd S C Z κ z).trans_le
      (hadv C _ _ (gAbsorbHybrid_polyBounded C
        (bindOuter_polyBounded (B := Inside (outside D owner C) B) (sibling hd owner C) hρ)
        (bindEnv_polyBounded (B := Inside (outside D owner C) B)
          (Prod.map (Set.inclusion (outside_union_subset D E owner C)) id) hZ)) κ z)⟩

/-- Static authenticated single-subroutine replacement under a disjoint outer reservation.
The overhead matches the unscoped `GEmulatesWithin.compose` bound. -/
theorem AuthEmulatesWithin.compose {pρ g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : AuthEmulatesWithin G owner π φ g ε)
    (hρ : ρ.PolyBounded pρ) (hd : Disjoint D E) :
    AuthEmulatesWithin G owner (GlobalPort.compose ρ π) (GlobalPort.compose ρ φ)
      (compSimPoly (g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ => ε 1 (absorbPoly (absorbPoly pZ pA) pρ)) := by
  obtain ⟨pD, hg, S, hS, hadv⟩ := h.dummy
  have hD : AuthEmulatesDummyWithin G owner π φ (g.comp (Polynomial.X + 1)) (ε 1) :=
    ⟨S, fun k C => (hS k C).mono (hg.le_eval_comp k), hadv⟩
  exact (hD.compose hρ hd).attach fun κ C => by
    rw [Polynomial.eval_add, Polynomial.eval_one, Ambient.forwardBound_pos _ (Nat.le_add_left 1 _)]

/-- Replace a child when both reservations project into different branches of one session
tree. This preserves the `AuthEmulatesWithin.compose` overhead. Only the assigned positions
need paths. No allocation scheme is imposed on the setup. -/
theorem AuthEmulatesWithin.compose_children {Root Label : Type} {p : SessionPath Root Label}
    {i j : Label} {pρ g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : AuthEmulatesWithin G owner π φ g ε)
    (hρ : ρ.PolyBounded pρ) (path : I → SessionPath Root Label) (hne : i ≠ j)
    (hd : Set.MapsTo path D (p.child i).subtree)
    (he : Set.MapsTo path E (p.child j).subtree) :
    AuthEmulatesWithin G owner (GlobalPort.compose ρ π) (GlobalPort.compose ρ φ)
      (compSimPoly (g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ => ε 1 (absorbPoly (absorbPoly pZ pA) pρ)) :=
  h.compose hρ (((p.disjoint_children hne).preimage path).mono hd he)

end Cslib.Crypto.Protocols.UC.GlobalPort
