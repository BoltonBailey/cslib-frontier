/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Multigraph
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Internal.Connectivity
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Internal.Flows
import CslibFrontier.Foundations.Data.ZMod.Two

/-!
# Orientation Invariance, Bridge Obstruction, and Veblen's Two-Flow Theorem

Establishes edge-orientation invariance of nowhere-zero group and integer flows, proves that any
multigraph admitting a nowhere-zero group flow is bridgeless, and characterizes nowhere-zero
`2`-flows and `ZMod 2`-flows by all-even vertex degrees (O. Veblen, 1912).

## Main results

* `nowhereZeroFlow_flip_and_not_bridge`: orientation invariance of group and integer flows, and
  bridgelessness of any multigraph admitting a nowhere-zero group flow.
* `veblen_two_flow_iff_even_degree`: Veblen's characterization of nowhere-zero `2`-flows and
  `ZMod 2`-flows by all-even vertex degrees.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors

open scoped BigOperators
open Internal

universe u

/-- Orientation independence of nowhere-zero `A`-flows and integer `k`-flows, plus the bridge
obstruction for every abelian group `A`. -/
theorem nowhereZeroFlow_flip_and_not_bridge {n m : ℕ} (G : FinLoopMultigraph n m)
    (R : Finset (Fin m)) (A : Type u) [AddCommGroup A] (k : ℕ) :
    (HasNowhereZeroGroupFlow (flipEdgeOrient G R) A ↔ HasNowhereZeroGroupFlow G A) ∧
      (HasNowhereZeroIntFlow (flipEdgeOrient G R) k ↔ HasNowhereZeroIntFlow G k) ∧
      (HasNowhereZeroGroupFlow G A → IsBridgelessMulti G) := by
  have hgrp : ∀ H : FinLoopMultigraph n m,
      HasNowhereZeroGroupFlow H A → HasNowhereZeroGroupFlow (flipEdgeOrient H R) A := by
    rintro H ⟨φ, hK, hnz⟩
    refine ⟨fun e => if e ∈ R then -φ e else φ e, isKirchhoffFlow_flipEdgeOrient hK, fun e => ?_⟩
    dsimp only
    split_ifs
    · exact neg_ne_zero.mpr (hnz e)
    · exact hnz e
  have hint : ∀ H : FinLoopMultigraph n m,
      HasNowhereZeroIntFlow H k → HasNowhereZeroIntFlow (flipEdgeOrient H R) k := by
    rintro H ⟨φ, hK, hbd⟩
    refine ⟨fun e => if e ∈ R then -φ e else φ e, isKirchhoffFlow_flipEdgeOrient hK, fun e => ?_⟩
    dsimp only
    split_ifs
    · simpa only [abs_neg] using hbd e
    · exact hbd e
  refine ⟨⟨fun h => flipEdgeOrient_involutive G R ▸ hgrp _ h, hgrp G⟩,
    ⟨fun h => flipEdgeOrient_involutive G R ▸ hint _ h, hint G⟩, ?_⟩
  rintro ⟨φ, hK, hnz⟩
  rw [isBridgelessMulti_iff_cut_ne_one]
  intro S hcard
  rcases Finset.card_eq_one.mp hcard with ⟨e₀, he₀⟩
  have hcut := kirchhoff_cut_sum hK S
  have hdir {P Q : Fin m → Prop} [DecidablePred P] [DecidablePred Q]
      (hP : Finset.univ.filter P ⊆ {e₀}) (hQ : Finset.univ.filter Q ⊆ {e₀})
      (hdisj : ∀ e, ¬ (P e ∧ Q e)) (hPe₀ : P e₀) :
      Finset.univ.filter P = {e₀} ∧ Finset.univ.filter Q = ∅ :=
    ⟨Finset.Subset.antisymm hP (Finset.singleton_subset_iff.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPe₀⟩)),
     Finset.eq_empty_of_forall_notMem fun e he => hdisj e
      ⟨(Finset.mem_singleton.mp (hQ he)) ▸ hPe₀, (Finset.mem_filter.mp he).right⟩⟩
  have hsub1 : Finset.univ.filter (fun e => G.tail e ∈ S ∧ G.head e ∉ S) ⊆ {e₀} := fun e he =>
    he₀ ▸ mem_cutMultiEdgeSet.mpr (Or.inl (Finset.mem_filter.mp he).right)
  have hsub2 : Finset.univ.filter (fun e => G.tail e ∉ S ∧ G.head e ∈ S) ⊆ {e₀} := fun e he =>
    he₀ ▸ mem_cutMultiEdgeSet.mpr (Or.inr (Finset.mem_filter.mp he).right)
  rcases mem_cutMultiEdgeSet.mp (he₀ ▸ Finset.mem_singleton_self e₀) with h | h
  · rcases hdir hsub1 hsub2 (fun _ ⟨h1, h2⟩ => h2.left h1.left) h with ⟨hL, hR⟩
    rw [hL, hR, Finset.sum_singleton, Finset.sum_empty] at hcut
    exact hnz e₀ hcut
  · rcases hdir hsub2 hsub1 (fun _ ⟨h1, h2⟩ => h1.left h2.left) h with ⟨hR, hL⟩
    rw [hL, hR, Finset.sum_empty, Finset.sum_singleton] at hcut
    exact hnz e₀ hcut.symm

/-- O. Veblen's two-flow theorem (1912): a multigraph has a nowhere-zero `2`-flow iff every vertex
has even degree. -/
theorem veblen_two_flow_iff_even_degree {n m : ℕ} (G : FinLoopMultigraph n m) :
    (HasNowhereZeroIntFlow G 2 ↔ ∀ v : Fin n, Even (multiVertDegree G v)) ∧
      (HasNowhereZeroIntFlow G 2 ↔ HasNowhereZeroGroupFlow G (ZMod 2)) := by
  have hint_to_z2 : HasNowhereZeroIntFlow G 2 → HasNowhereZeroGroupFlow G (ZMod 2) := by
    rintro ⟨φ, hK, hbd⟩
    refine ⟨fun e => (φ e : ZMod 2),
      isKirchhoffFlow_map (Int.castRingHom (ZMod 2)).toAddMonoidHom hK, fun e => ?_⟩
    dsimp only
    have h1 : |φ e| = 1 := by
      have := hbd e
      omega
    rcases abs_eq (by omega : (0 : ℤ) ≤ 1) |>.mp h1 with h | h <;> rw [h] <;> decide
  have hz2_to_even : HasNowhereZeroGroupFlow G (ZMod 2) →
      ∀ v : Fin n, Even (multiVertDegree G v) := by
    rintro ⟨ψ, hK, hnz⟩ v
    have hv := hK v
    simp only [fun e => ZMod.eq_one_of_ne_zero (hnz e), Finset.sum_const, nsmul_eq_mul,
      mul_one] at hv
    refine ZMod.natCast_eq_zero_iff_even.mp ?_
    unfold multiVertDegree
    rw [Nat.cast_add, hv, CharTwo.add_self_eq_zero]
  have heven_to_int : (∀ v : Fin n, Even (multiVertDegree G v)) → HasNowhereZeroIntFlow G 2 := by
    intro heven
    rcases exists_balanced_orient_of_even_degree G Finset.univ heven with ⟨φ, hK, _, hpm⟩
    refine ⟨φ, hK, fun e => ?_⟩
    rcases hpm e (Finset.mem_univ e) with h | h <;> rw [h] <;> decide
  exact ⟨⟨fun h => hz2_to_even (hint_to_z2 h), heven_to_int⟩,
    ⟨hint_to_z2, fun h => heven_to_int (hz2_to_even h)⟩⟩

end Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors
