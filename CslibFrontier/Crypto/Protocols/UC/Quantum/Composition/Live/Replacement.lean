/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Pair
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Security
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Security
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Bounds
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Single-child replacement with authenticated quantum setup access

`GlobalPort.AuthEmulatesWithin.compose` gives the call bounds of local quantum
replacement when the outer protocol and the child have disjoint setup reservations.
We first choose a child simulator against the one-call dummy. We then link the outer
adversary to that simulator. In the child game the environment runs the adversary
and outer protocol internally, preserving their setup permissions.

The error is the child's error at the resulting call budgets. The theorem allows
adaptive calls and quantum advice under static corruption. It makes no running-time
claim.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Live

open Cslib.Quantum QMachine

open Cslib.Crypto.Protocols.UC.GlobalPort
open GlobalPort

variable {n : ℕ} {I Q : Type} {B : Q → Type} {LG : ℕ → Q → Type}
  {D E : Set I} {owner : I → Option (Fin n)}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LS : ℕ → Fin n × SubIn → Type}
  {L₁ : ℕ → NQ₁ → Type} {L₂ : ℕ → NQ₂ → Type} {O O₁ O₂ : ℕ → Type}

open scoped NNReal
attribute [local instance] finiteLendSum

variable {AQ AR : Type} {LA : ℕ → AQ → Type}
  [∀ k, Wires (O k)] [∀ k, Wires (O₁ k)] [∀ k, Wires (O₂ k)]
  {G : QGlobalSetup (fun k => Stamped I (LG k)) (Stamped I B)}
  {ρ : Hybrid E LG B LP LN LS O Out NetR SubOut}
  {π : QGlobalProtocol n SubIn SubOut NQ₁ NR₁ (fun k => Inside D (LG k)) (Inside D B) O₁ LS L₁}
  {φ : QGlobalProtocol n SubIn SubOut NQ₂ NR₂ (fun k => Inside D (LG k)) (Inside D B) O₂ LS L₂}
  {pρ g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}

/-- Charge the adversary first and then the outer protocol to the child environment. -/
theorem Live.absorbHybrid_polyBounded (hd : Disjoint D E)
    (hρ : ∀ k C, (ρ k C).IsBounded (pρ.eval k))
    {A : ScopedAdv n (D ∪ E) owner In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) AQ AR LG B LP
      (fun k => Sum.elim (LN k) (Sum.elim (LS k) (L₁ k))) LA}
    {pA pZ : Polynomial ℕ} (ha : A.PolyBounded pA)
    (C : Finset (Fin n)) {Z : QGlobalEnvironment n In Out AQ AR
      (fun k => Inside (outside (D ∪ E) owner C) (LG k)) (Inside (outside (D ∪ E) owner C) B)
      LP LA}
    (hz : Z.PolyBounded pZ) :
    (absorbHybrid hd ρ C (GlobalPort.absorbAdversary A C Z)).PolyBounded
      (absorbPoly (absorbPoly pZ pA) pρ) := by
  intro k z
  have hj : OracleComp.IsQueryBounded
      (GlobalPort.absorbAdversary A C Z k z) ((absorbPoly pZ pA).eval k) := by
    rw [eval_absorbPoly]
    have hb := GlobalPort.isBounded_bindRight (Inside (outside (D ∪ E) owner C) (LG k))
      (Inside (outside (D ∪ E) owner C) B) (accessOutsideMap (D ∪ E) owner C) (ha k C)
    exact isQueryBounded_host_link
      ((isBounded_gLiftAdversary (LP k) Out hb).mono (Ambient.forwardBound_le_succ _ _)) (hz k z)
  rw [eval_absorbPoly]
  have hw := isBounded_wrap (Sum.elim (LS k) (L₁ k)) NR₁ (Inside (outside D owner C) (LG k))
    (Inside (outside D owner C) B) (sibling hd owner C) (hρ k C)
  have hp := isBounded_passRight (QMachine.isBounded_routeCorrupt C hw)
  rw [Ambient.forwardBound_pos _ (le_max_right _ _)] at hp
  exact isQueryBounded_host_link (hp.mono (max_le (Nat.le_succ _) (Nat.le_add_left 1 _)))
    (GlobalPort.isQueryBounded_onRight (Inside (outside D owner C) (LG k))
      (Inside (outside D owner C) B)
      (Prod.map (Set.inclusion (outside_union_subset D E owner C)) id) hj)

variable [∀ k p, Finite (LP k p)] [∀ k q, Finite (LN k q)] [∀ k p, Finite (LS k p)]
  [∀ k q, Finite (L₁ k q)] [∀ k q, Finite (L₂ k q)] [∀ k q, Finite (LG k q)]

/-- Replace the child on `D` under an outer protocol on `E`. Disjointness lets the
child environment use the outer positions without gaining any honest child position. -/
theorem GlobalPort.AuthEmulatesWithin.compose (hd : Disjoint D E)
    (hρ : ∀ k C, (ρ k C).IsBounded (pρ.eval k))
    (h : GlobalPort.AuthEmulatesWithin D owner LG G π φ g ε) :
    GlobalPort.AuthEmulatesWithin (D ∪ E) owner LG G (deploy ρ π) (deploy ρ φ)
      (compSimPoly (g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ => ε 1 (absorbPoly (absorbPoly pZ pA) pρ)) := by
  have hdum :
      (dummy D owner LG B LS L₁ (Out := SubOut) (NR := NR₁)).PolyBounded 1 := by
    intro k C
    rw [Polynomial.eval_one]
    exact ⟨.pure () 1, fun _ s => ProbOracleComp.isQueryBounded_run_lift_query _ s⟩
  obtain ⟨S, pS, hs, hcost, hc⟩ := h _ _ _ _ _ hdum
  let d := g.comp (Polynomial.X + 1) + 1
  intro AQ AR LA _ A pA ha
  refine ⟨GlobalPort.compSim A (lifted E LP LN Out NetR S), pA * (d + 1) + d,
    ?_, simPolyBound_compSim d pA, ?_⟩
  · intro k C
    simp only [d, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
    have hb := isBounded_passRight
      (isBounded_controller (LP k) (LN k) Out NetR
        (Inside (access (D ∪ E) owner C) (LG k)) (Inside (access (D ∪ E) owner C) B)
        (accessUnionMap D E owner C) <|
        (hs k C).mono (hcost.le_eval_comp k))
    rw [Ambient.forwardBound_pos _ (le_max_right _ _)] at hb
    exact (ha k C).comp (hb.mono (max_le (Nat.le_succ _) (Nat.le_add_left 1 _)))
  intro C Z pZ hZ k z
  have hp := exec_pair_deploy hd G ρ π φ S A C Z k z
  refine (congrArg (fun v => Game.advantage v.1 v.2) hp).le.trans ?_
  exact hc C _ _ (Live.absorbHybrid_polyBounded hd hρ ha C hZ) k z

end Cslib.Crypto.Protocols.UC.Quantum
