/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.TamariRotationLatticeTeoSethuramanAndStableRoommates
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

assert_not_exists Real
assert_not_exists Complex

@[expose] public section


/-!
# Tests for Tamari Rotation Lattice, Teo–Sethuraman Quantiles, and Stable Roommates

Concrete binder-free kernel-checked witnesses exercising the Tamari rotation lattice,
Teo–Sethuraman quantiles, and stable roommates (including concrete negative counterexamples)
in `Cslib.Combinatorics.TamariLatticeAndStableRoommates`, strictly zero-`Real`, zero-`Complex`,
and zero-`noncomputable`.
-/

namespace Cslib.Combinatorics.TamariLatticeAndStableRoommates.Tests

open BinaryTree
open Cslib.Algorithms.Lean.StableMatching

/-! ### Part 1: Tamari trees on `BinaryTree Unit`, Catalan count, mirror, & Huang–Tamari `≃o` -/

def sampleTreeA : BinaryTree Unit :=
  .node () (.node () .nil (.node () .nil .nil)) .nil

def sampleTreeB : BinaryTree Unit :=
  .node () (.node () .nil .nil) (.node () .nil .nil)

def treeA3 : TamariTreeOfSize 3 :=
  ⟨sampleTreeA, rfl⟩

def treeB3 : TamariTreeOfSize 3 :=
  ⟨sampleTreeB, rfl⟩

def botTree3 : TamariTreeOfSize 3 :=
  ⟨leftCombTree 3, rfl⟩

def topTree3 : TamariTreeOfSize 3 :=
  ⟨rightCombTree 3, rfl⟩

def treeZero : TamariTreeOfSize 0 :=
  ⟨.nil, rfl⟩

/-- Concrete Catalan counts (`C_0 = 1`, `C_3 = 5`, `C_4 = 14`) via `card_tamariTreeOfSize`. -/
example :
    Fintype.card (TamariTreeOfSize 0) = 1 ∧
      Fintype.card (TamariTreeOfSize 3) = 5 ∧
      Fintype.card (TamariTreeOfSize 4) = 14 := by
  rw [card_tamariTreeOfSize 0, card_tamariTreeOfSize 3, card_tamariTreeOfSize 4]
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom]
  decide

/-- Concrete mirror properties on asymmetric `sampleTreeA`, symmetric `sampleTreeB`, and extremal
comb trees at `n = 3`. -/
example :
    (tamariMirror sampleTreeA).numNodes = 3 ∧
      tamariMirror (tamariMirror sampleTreeA) = sampleTreeA ∧
      tamariMirror sampleTreeA ≠ sampleTreeA ∧
      tamariMirror sampleTreeB = sampleTreeB ∧
      (OrderDual.ofDual (tamariMirrorOrderIso 3 treeA3)).val = tamariMirror sampleTreeA ∧
      TamariLe (tamariMirror (rightCombTree 3)) (tamariMirror (leftCombTree 3)) := by
  have h1 : TamariRotStep botTree3.val treeB3.val :=
    TamariRotStep.rotRoot (.node () .nil .nil) .nil .nil
  have h2 : TamariRotStep treeB3.val topTree3.val :=
    TamariRotStep.rotRoot .nil .nil (.node () .nil .nil)
  have hle : TamariLe (leftCombTree 3) (rightCombTree 3) :=
    Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)
  refine ⟨(tamariMirror_numNodes sampleTreeA).trans rfl, tamariMirror_involutive sampleTreeA,
    by decide, rfl, tamariMirrorOrderIso_apply treeA3,
    (tamariLe_mirror_iff (leftCombTree 3) (rightCombTree 3)).mp hle⟩

/-- Concrete Tamari bounded lattice bounds, incomparability, coordinatewise meet, and
Huang–Tamari `≃o` round-trip at `n = 3`. -/
example :
    botTree3 = ⊥ ∧
      topTree3 = ⊤ ∧
      botTree3 ≤ treeA3 ∧
      botTree3 ≤ treeB3 ∧
      treeA3 ≤ topTree3 ∧
      treeB3 ≤ topTree3 ∧
      ¬ (treeA3 ≤ treeB3) ∧
      ¬ (treeB3 ≤ treeA3) ∧
      treeA3 ⊓ treeB3 = botTree3 ∧
      huangTamariOrderIso 3 treeA3 = treeToBracketVec 3 treeA3 ∧
      (huangTamariOrderIso 3).symm (treeToBracketVec 3 treeA3) = bracketVecToTree 3
        (treeToBracketVec 3 treeA3) ∧
      bracketVecToTree 3 (treeToBracketVec 3 treeA3) = treeA3 := by
  have hbot : botTree3 = ⊥ := Subtype.ext (bot_tamariTreeOfSize_val 3).symm
  have htop : topTree3 = ⊤ := Subtype.ext (top_tamariTreeOfSize_val 3).symm
  have hA_le_B_iff : treeA3 ≤ treeB3 ↔
      ∀ i : Fin 3, (treeToBracketVec 3 treeA3).val i ≤ (treeToBracketVec 3 treeB3).val i := by
    rw [← (huangTamariOrderIso 3).le_iff_le, huangTamariOrderIso_apply,
      huangTamariOrderIso_apply, tamariBracketVec_le_iff]
  have hB_le_A_iff : treeB3 ≤ treeA3 ↔
      ∀ i : Fin 3, (treeToBracketVec 3 treeB3).val i ≤ (treeToBracketVec 3 treeA3).val i := by
    rw [← (huangTamariOrderIso 3).le_iff_le, huangTamariOrderIso_apply,
      huangTamariOrderIso_apply, tamariBracketVec_le_iff]
  have hnotAB : ¬ (treeA3 ≤ treeB3) := by
    rw [hA_le_B_iff]
    intro h
    have h0 := h 0
    rw [treeToBracketVec_val, treeToBracketVec_val] at h0
    revert h0
    decide
  have hnotBA : ¬ (treeB3 ≤ treeA3) := by
    rw [hB_le_A_iff]
    intro h
    have h1 := h 1
    rw [treeToBracketVec_val, treeToBracketVec_val] at h1
    revert h1
    decide
  have hinf : treeA3 ⊓ treeB3 = botTree3 := by
    apply (huangTamariOrderIso 3).injective
    rw [huangTamariOrderIso_apply, huangTamariOrderIso_apply]
    apply Subtype.ext
    funext i
    rw [treeToBracketVec_inf, treeToBracketVec_val, treeToBracketVec_val, treeToBracketVec_val]
    fin_cases i <;> decide
  have hround : bracketVecToTree 3 (treeToBracketVec 3 treeA3) = treeA3 := by
    rw [← huangTamariOrderIso_symm_apply, ← huangTamariOrderIso_apply]
    exact (huangTamariOrderIso 3).symm_apply_apply treeA3
  have hstep1 : TamariRotStep botTree3.val treeA3.val :=
    TamariRotStep.rotLeft .nil (TamariRotStep.rotRoot .nil .nil .nil)
  have hstep2 : TamariRotStep botTree3.val treeB3.val :=
    TamariRotStep.rotRoot (.node () .nil .nil) .nil .nil
  exact ⟨hbot, htop,
    (tamariTreeOfSize_le_iff botTree3 treeA3).mpr (Relation.ReflTransGen.single hstep1),
    (tamariTreeOfSize_le_iff botTree3 treeB3).mpr (Relation.ReflTransGen.single hstep2),
    htop ▸ le_top, htop ▸ le_top, hnotAB, hnotBA, hinf,
    huangTamariOrderIso_apply treeA3,
    huangTamariOrderIso_symm_apply (treeToBracketVec 3 treeA3), hround⟩

/-- Concrete Hasse cover (`⋖`) vs non-cover separation, neighbor membership, and Stasheff
`(n - 1)`-regularity & edge counts at `n = 0, 3, 4` (pentagon `|E_3| = 5`, `K_5` `|E_4| = 21`). -/
example :
    botTree3 ⋖ treeA3 ∧
      botTree3 ⋖ treeB3 ∧
      ¬ (botTree3 ⋖ topTree3) ∧
      treeA3 ∈ tamariOutNeighbors botTree3 ∧
      botTree3 ∈ tamariInNeighbors treeA3 ∧
      (botTree3, treeA3) ∈ tamariCoverEdges 3 ∧
      (tamariOutNeighbors treeZero).card + (tamariInNeighbors treeZero).card = 0 ∧
      (tamariOutNeighbors botTree3).card + (tamariInNeighbors botTree3).card = 2 ∧
      (tamariCoverEdges 0).card = 0 ∧
      (tamariCoverEdges 3).card = 5 ∧
      (tamariCoverEdges 4).card = 21 := by
  have hstepA : TamariRotStep botTree3.val treeA3.val :=
    TamariRotStep.rotLeft .nil (TamariRotStep.rotRoot .nil .nil .nil)
  have hstepB : TamariRotStep botTree3.val treeB3.val :=
    TamariRotStep.rotRoot (.node () .nil .nil) .nil .nil
  have hstepBTop : TamariRotStep treeB3.val topTree3.val :=
    TamariRotStep.rotRoot .nil .nil (.node () .nil .nil)
  have hcovA : botTree3 ⋖ treeA3 := (tamariRotStep_iff_covBy botTree3 treeA3).mp hstepA
  have hcovB : botTree3 ⋖ treeB3 := (tamariRotStep_iff_covBy botTree3 treeB3).mp hstepB
  have hcovBTop : treeB3 ⋖ topTree3 := (tamariRotStep_iff_covBy treeB3 topTree3).mp hstepBTop
  have hnotCovTop : ¬ (botTree3 ⋖ topTree3) := fun h => h.2 hcovB.1 hcovBTop.1
  have he0 : 2 * (tamariCoverEdges 0).card = 0 := by
    rw [two_mul_card_tamariCoverEdges 0]
    simp only [catalan_eq_centralBinom_div, Nat.centralBinom]
    decide
  have he3 : 2 * (tamariCoverEdges 3).card = 10 := by
    rw [two_mul_card_tamariCoverEdges 3]
    simp only [catalan_eq_centralBinom_div, Nat.centralBinom]
    decide
  have he4 : 2 * (tamariCoverEdges 4).card = 42 := by
    rw [two_mul_card_tamariCoverEdges 4]
    simp only [catalan_eq_centralBinom_div, Nat.centralBinom]
    decide
  exact ⟨hcovA, hcovB, hnotCovTop,
    (mem_tamariOutNeighbors_iff botTree3 treeA3).mpr hstepA,
    (mem_tamariInNeighbors_iff botTree3 treeA3).mpr hstepA,
    (mem_tamariCoverEdges_iff botTree3 treeA3).mpr hstepA,
    card_tamariOutNeighbors_add_inNeighbors treeZero,
    card_tamariOutNeighbors_add_inNeighbors botTree3,
    by omega, by omega, by omega⟩

/-- Sharp pentagon `N_5` dichotomy instantiated at `n = 2` (modular & distributive) and `n = 3`
(neither modular nor distributive), using all conjuncts of `tamari_modular_and_distributive_iff`. -/
example :
    (IsModularLattice (TamariTreeOfSize 2) ∧
      (∀ x y z : TamariTreeOfSize 2, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z))) ∧
    (¬ IsModularLattice (TamariTreeOfSize 3) ∧
      ¬ (∀ x y z : TamariTreeOfSize 3, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z))) := by
  have ⟨hmod2, hdist2⟩ := tamari_modular_and_distributive_iff 2
  have ⟨hmod3, hdist3⟩ := tamari_modular_and_distributive_iff 3
  exact ⟨⟨hmod2.mpr (by decide), hdist2.mpr (by decide)⟩,
    ⟨fun h => absurd (hmod3.mp h) (by decide), fun h => absurd (hdist3.mp h) (by decide)⟩⟩

/-! ### Part 2: Teo–Sethuraman quantiles on unequal incomplete `3 × 4` market & Roommates -/

/-- Unequal-size incomplete `3 × 4` market (`IncompleteInstance 3 4`): receiver `3` is mutually
unacceptable (unlisted by every proposer and with empty preference list), while
`(0, 1, 2) × (0, 1, 2)` forms a symmetric 3-cycle with 3 distinct stable matchings. -/
def sampleMarket34 : IncompleteInstance 3 4 where
  propPref := ![[0, 1, 2], [1, 2, 0], [2, 0, 1]]
  recvPref := ![[1, 2, 0], [2, 0, 1], [0, 1, 2], []]

def sampleM0 : sampleMarket34.Stable :=
  ⟨PartialMatching.ofInjOn ![some 0, some 1, some 2] (by decide), by decide⟩

def sampleM1 : sampleMarket34.Stable :=
  ⟨PartialMatching.ofInjOn ![some 1, some 2, some 0] (by decide), by decide⟩

def sampleM2 : sampleMarket34.Stable :=
  ⟨PartialMatching.ofInjOn ![some 2, some 0, some 1] (by decide), by decide⟩

def sampleTuple34 : Fin 3 → sampleMarket34.Stable :=
  ![sampleM0, sampleM2, sampleM1]

private theorem sort_middle_of_perm {α : Type*} [LinearOrder α] (f : Fin 3 → α)
    (σ : Equiv.Perm (Fin 3)) (hmono : Monotone (f ∘ σ)) :
    f (Tuple.sort f 1) = f (σ 1) :=
  (congrFun (Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono) 1).symm

/-- Concrete median stable matching witness on unequal incomplete `sampleMarket34` (`3 × 4`):
uses BOTH proposer and receiver conjuncts of `stableQuantile_rank_spec` to prove all three matchings
are distinct, `stableQuantile sampleMarket34 sampleTuple34 1 = sampleM1`, and every agent achieves
its exact middle rank (while unacceptable receiver `3` remains unmatched). -/
example :
    sampleM0 ≠ sampleM1 ∧
      sampleM1 ≠ sampleM2 ∧
      sampleM0 ≠ sampleM2 ∧
      stableQuantile sampleMarket34 sampleTuple34 1 = sampleM1 ∧
      (∀ p : Fin 3, sampleMarket34.propRank p
        ((stableQuantile sampleMarket34 sampleTuple34 1).val p) = 1) ∧
      (∀ r : Fin 4, sampleMarket34.recvRank r
        ((stableQuantile sampleMarket34 sampleTuple34 1).val.symm r) =
        if r = 3 then 0 else 1) := by
  have ⟨hprop, hrecv⟩ := stableQuantile_rank_spec sampleMarket34 sampleTuple34 1
  let σ12 : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], by decide +kernel, by decide +kernel⟩
  let σ01 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide +kernel, by decide +kernel⟩
  have hne01 : sampleM0 ≠ sampleM1 := fun h => by
    have h0 := congrArg (fun μ : sampleMarket34.Stable => μ.val 0) h
    revert h0; decide
  have hne12 : sampleM1 ≠ sampleM2 := fun h => by
    have h0 := congrArg (fun μ : sampleMarket34.Stable => μ.val 0) h
    revert h0; decide
  have hne02 : sampleM0 ≠ sampleM2 := fun h => by
    have h0 := congrArg (fun μ : sampleMarket34.Stable => μ.val 0) h
    revert h0; decide
  have hp_rk : ∀ p : Fin 3, sampleMarket34.propRank p
      ((stableQuantile sampleMarket34 sampleTuple34 1).val p) = 1 := by
    intro p
    fin_cases p
    · exact (hprop 0).trans <|
        (sort_middle_of_perm
          (fun i => sampleMarket34.propRank 0 ((sampleTuple34 i).val 0))
          σ12 (by decide +kernel)).trans
          (by decide +kernel)
    · exact (hprop 1).trans <|
        (sort_middle_of_perm
          (fun i => sampleMarket34.propRank 1 ((sampleTuple34 i).val 1))
          σ12 (by decide +kernel)).trans
          (by decide +kernel)
    · exact (hprop 2).trans <|
        (sort_middle_of_perm
          (fun i => sampleMarket34.propRank 2 ((sampleTuple34 i).val 2))
          σ12 (by decide +kernel)).trans
          (by decide +kernel)
  have hr_rk : ∀ r : Fin 4, sampleMarket34.recvRank r
      ((stableQuantile sampleMarket34 sampleTuple34 1).val.symm r) =
      if r = 3 then 0 else 1 := by
    intro r
    fin_cases r
    · exact (hrecv 0).trans <|
        (sort_middle_of_perm
          (fun i => sampleMarket34.recvRank 0 ((sampleTuple34 i).val.symm 0)) σ01
          (by decide +kernel)).trans (by decide +kernel)
    · exact (hrecv 1).trans <|
        (sort_middle_of_perm
          (fun i => sampleMarket34.recvRank 1 ((sampleTuple34 i).val.symm 1)) σ01
          (by decide +kernel)).trans (by decide +kernel)
    · exact (hrecv 2).trans <|
        (sort_middle_of_perm
          (fun i => sampleMarket34.recvRank 2 ((sampleTuple34 i).val.symm 2)) σ01
          (by decide +kernel)).trans (by decide +kernel)
    · exact (hrecv 3).trans <|
        (sort_middle_of_perm
          (fun i => sampleMarket34.recvRank 3 ((sampleTuple34 i).val.symm 3))
          (Equiv.refl _) (by decide +kernel)).trans (by decide +kernel)
  have hEq : stableQuantile sampleMarket34 sampleTuple34 1 = sampleM1 := by
    apply IncompleteInstance.Stable.propRanks_injective
    funext p
    apply OrderDual.toDual.injective
    change sampleMarket34.propRank p ((stableQuantile sampleMarket34 sampleTuple34 1).val p) =
      sampleMarket34.propRank p (sampleM1.val p)
    rw [hp_rk p]
    fin_cases p <;> decide
  exact ⟨hne01, hne12, hne02, hEq, hp_rk, hr_rk⟩

def sampleRoommates2 : RoommatesPref 2 where
  rank := ![
    ⟨![1, 0], ![1, 0], by decide, by decide⟩,
    ⟨![0, 1], ![0, 1], by decide, by decide⟩]
  rank_self := by decide

/-- Concrete Gale–Shapley Stable Roommates dichotomy witness using BOTH conjuncts of
`galeShapley_roommates_counterexample`: rules out concrete `Fin 4` pairings on
`galeShapleyRoommatesFour` and verifies unique stability of `![1, 0]` on `sampleRoommates2`. -/
example :
    ¬ IsStableRoommates galeShapleyRoommatesFour ![1, 0, 3, 2] ∧
      ¬ IsStableRoommates galeShapleyRoommatesFour ![2, 3, 0, 1] ∧
      IsStableRoommates sampleRoommates2 ![1, 0] ∧
      ∀ μ : Fin 2 → Fin 2, IsStableRoommates sampleRoommates2 μ → μ = ![1, 0] := by
  have ⟨hno4, hunique2⟩ := galeShapley_roommates_counterexample
  obtain ⟨μ₀, hμ₀, huniq⟩ := hunique2 sampleRoommates2
  have hμ₀_eq : μ₀ = ![1, 0] := by
    funext a
    fin_cases a
    · change μ₀ 0 = 1
      generalize h0 : μ₀ 0 = x0
      fin_cases x0
      · exact absurd h0 (hμ₀.1 0).2
      · rfl
    · change μ₀ 1 = 0
      generalize h1 : μ₀ 1 = x1
      fin_cases x1
      · rfl
      · exact absurd h1 (hμ₀.1 1).2
  exact ⟨hno4 ![1, 0, 3, 2], hno4 ![2, 3, 0, 1], hμ₀_eq ▸ hμ₀,
    fun μ hμ => (huniq μ hμ).trans hμ₀_eq⟩

end Cslib.Combinatorics.TamariLatticeAndStableRoommates.Tests
