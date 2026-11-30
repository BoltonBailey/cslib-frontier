/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

public import CslibFrontier.GameTheory.Congestion.WeightedAffine
public import CslibFrontier.GameTheory.Congestion.WeightedPolynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Checked instances and boundary witnesses for sink equilibria and weighted polynomial congestion

Concrete non-vacuous checks for `CslibFrontier.GameTheory.Strategic.SinkEquilibrium` and
`CslibFrontier.GameTheory.Congestion.WeightedPolynomial`:

1. **Goemans–Mirrokni–Vetta `gmvGame` (Example 18.7, p. 467) — sink equilibrium without pure Nash:**
   * Confirms `gmvGame` has NO pure Nash equilibrium (`not_exists_isPureNash_gmvGame`), HAS
     nonnegative degree-`2` polynomial latencies (`hasPolynomialLatencies_gmvGame`), and admits an
     explicit 4-state sink equilibrium `gmvCycle = {![3, 0], ![3, 1], ![2, 1], ![2, 0]}` cycling
     `![3, 0] → ![3, 1] → ![2, 1] → ![2, 0] → ![3, 0]`.
   * Instantiates `exists_sinkEquilibrium_and_stationary_socialCost_le_hasPolynomialLatencies` on
     `gmvGame`, yielding a sink equilibrium `Q`, a lazy best-response policy `pol`, and a
     stationary distribution `π` supported on `Q` satisfying the explicit degree-`2` bound
     `∑ s, π s * socialCost s ≤ 2 * 3 * 13 ^ 2 * socialCost s' = 1014 * socialCost s'`.
   * Instantiates `isSmooth_of_hasPolynomialLatencies` and
     `expected_socialCost_le_succ_pow_of_hasPolynomialLatencies` on `gmvGame` (`≤ 27 * socialCost`).
2. **Weighted affine potential games (`aaeTriangleGame 1 1`) — FIP forces singleton sink
   equilibria:**
   * Confirms that `{fun _ => false}` is a sink equilibrium of `aaeTriangleGame 1 1`, every sink
     equilibrium of `aaeTriangleGame 1 1` is a pure Nash singleton
     (`isSinkEquilibrium_singleton_of_hasFIP`), and `HasAffineLatencies.hasPolynomialLatencies_one`
     bridges affine games into `WeightedPolynomial`.
-/

public section

namespace CslibFrontierTests.GameTheory.SinkAndWeightedPolynomial

open Cslib.GameTheory Cslib.GameTheory.WeightedCongestionGame Finset

/-! ### 1. Goemans–Mirrokni–Vetta `gmvGame`: 4-state sink equilibrium and degree-2 PoA -/

private lemma gmvLoad_eval (s : Fin 2 → Fin 4) (e : Fin 6) :
    gmvGame.load s e =
      (if e ∈ gmvPaths (s 0) then 1 else 0) + (if e ∈ gmvPaths (s 1) then 2 else 0) := by
  have h1 : (univ.erase (0 : Fin 2)) = {1} := rfl
  rw [gmvGame.load_eq_ite_add_erase s 0 e, h1]
  simp [gmvGame]

/-- The 4-state best-response sink cycle of `gmvGame`:
`![3, 0] → ![3, 1] → ![2, 1] → ![2, 0] → ![3, 0]`. -/
def gmvCycle : Set (Fin 2 → Fin 4) :=
  {![3, 0], ![3, 1], ![2, 1], ![2, 0]}

/-- Explicit verification that `gmvCycle` is a **4-state sink equilibrium** of `gmvGame`
(while `gmvGame` has no pure Nash equilibrium). -/
theorem isSinkEquilibrium_gmvCycle : gmvGame.toCostGame.IsSinkEquilibrium gmvCycle := by
  have hstep : ∀ {u v : Fin 2 → Fin 4} (i : Fin 2) (a : Fin 4),
      v = Function.update u i a →
      (∀ b : Fin 4, gmvGame.toCostGame.cost i (Function.update u i a) ≤
        gmvGame.toCostGame.cost i (Function.update u i b)) →
      gmvGame.toCostGame.cost i (Function.update u i a) < gmvGame.toCostGame.cost i u →
      Relation.ReflTransGen gmvGame.toCostGame.BestResponseStep u v :=
    fun i a hv hbr hlt => .single ⟨i, a, hv, hbr, hv ▸ hlt⟩
  have h12 : Relation.ReflTransGen gmvGame.toCostGame.BestResponseStep ![3, 0] ![3, 1] :=
    hstep 1 1 (by decide)
      (fun b => by
        fin_cases b <;> simp only [toCostGame_cost, unitCost, gmvLoad_eval] <;>
          norm_num [gmvGame, gmvPaths, gmvLatency, Function.update, Fin.isValue])
      (by
        simp only [toCostGame_cost, unitCost, gmvLoad_eval]
        norm_num [gmvGame, gmvPaths, gmvLatency, Function.update, Fin.isValue])
  have h23 : Relation.ReflTransGen gmvGame.toCostGame.BestResponseStep ![3, 1] ![2, 1] :=
    hstep 0 2 (by decide)
      (fun b => by
        fin_cases b <;> simp only [toCostGame_cost, unitCost, gmvLoad_eval] <;>
          norm_num [gmvGame, gmvPaths, gmvLatency, Function.update, Fin.isValue])
      (by
        simp only [toCostGame_cost, unitCost, gmvLoad_eval]
        norm_num [gmvGame, gmvPaths, gmvLatency, Function.update, Fin.isValue])
  have h34 : Relation.ReflTransGen gmvGame.toCostGame.BestResponseStep ![2, 1] ![2, 0] :=
    hstep 1 0 (by decide)
      (fun b => by
        fin_cases b <;> simp only [toCostGame_cost, unitCost, gmvLoad_eval] <;>
          norm_num [gmvGame, gmvPaths, gmvLatency, Function.update, Fin.isValue])
      (by
        simp only [toCostGame_cost, unitCost, gmvLoad_eval]
        norm_num [gmvGame, gmvPaths, gmvLatency, Function.update, Fin.isValue])
  have h41 : Relation.ReflTransGen gmvGame.toCostGame.BestResponseStep ![2, 0] ![3, 0] :=
    hstep 0 3 (by decide)
      (fun b => by
        fin_cases b <;> simp only [toCostGame_cost, unitCost, gmvLoad_eval] <;>
          norm_num [gmvGame, gmvPaths, gmvLatency, Function.update, Fin.isValue])
      (by
        simp only [toCostGame_cost, unitCost, gmvLoad_eval]
        norm_num [gmvGame, gmvPaths, gmvLatency, Function.update, Fin.isValue])
  refine ⟨⟨![3, 0], by simp [gmvCycle]⟩, ?_, ?_⟩
  · intro u v hu ⟨i, a, hv, _, hlt⟩
    subst hv
    simp only [gmvCycle, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
    rcases hu with rfl | rfl | rfl | rfl <;> fin_cases i <;> fin_cases a <;>
      first
      | (left; decide)
      | (right; left; decide)
      | (right; right; left; decide)
      | (right; right; right; decide)
      | (exfalso
         simp only [toCostGame_cost, unitCost, gmvLoad_eval] at hlt
         norm_num [gmvGame, gmvPaths, gmvLatency, Function.update, Fin.isValue] at hlt)
  · intro u v hu hv
    simp only [gmvCycle, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    · exact .refl
    · exact h12
    · exact h12.trans h23
    · exact (h12.trans h23).trans h34
    · exact (h23.trans h34).trans h41
    · exact .refl
    · exact h23
    · exact h23.trans h34
    · exact h34.trans h41
    · exact (h34.trans h41).trans h12
    · exact .refl
    · exact h34
    · exact h41
    · exact h41.trans h12
    · exact (h41.trans h12).trans h23
    · exact .refl

/-- End-to-end instantiation of `WeightedPolynomial` on `gmvGame` (no pure Nash equilibrium,
degree-`2` polynomial latencies, guaranteed sink-equilibrium stationary distribution with bounded
expected social cost, and degree-`2` `(λ_2, μ_2)`-smoothness for CCE). -/
theorem gmvGame_weightedPolynomial_checked :
    (¬ ∃ s, gmvGame.toCostGame.IsPureNash s) ∧
    gmvGame.HasPolynomialLatencies 2 ∧
    (∃ (pol : gmvGame.toCostGame.BestResponsePolicy) (π : (Fin 2 → Fin 4) → ℝ),
      CostGame.IsBestResponseStationary pol.choose π ∧
      (∀ s, s ∉ gmvCycle → π s = 0) ∧
      ∀ s', ∑ s, π s * gmvGame.toCostGame.socialCost s ≤
        1014 * gmvGame.toCostGame.socialCost s') ∧
    (∀ (σ : Convexity.StdSimplex ℝ (Fin 2 → Fin 4)),
      gmvGame.toCostGame.IsCoarseCorrelatedEquilibrium σ →
      ∀ s', σ.weights.sum (fun s w => w * gmvGame.toCostGame.socialCost s) ≤
        27 * gmvGame.toCostGame.socialCost s') := by
  have hw : ∀ i : Fin 2, 0 ≤ gmvGame.weight i := fun i => (gmvGame_weight_pos i).le
  obtain ⟨pol⟩ := gmvGame.toCostGame.exists_bestResponsePolicy
  obtain ⟨π, hπ, hsupp⟩ :=
    gmvGame.toCostGame.exists_isBestResponseStationary_supported pol isSinkEquilibrium_gmvCycle
  refine ⟨not_exists_isPureNash_gmvGame, hasPolynomialLatencies_gmvGame,
    ⟨pol, π, hπ, hsupp, fun s' => ?_⟩, fun σ hσ s' => ?_⟩
  · have hb := expected_socialCost_le_of_isBestResponseStationary_hasPolynomialLatencies
      (d := 2) hw hasPolynomialLatencies_gmvGame pol.isBestResponse hπ s'
    norm_num at hb
    exact hb
  · have hb := expected_socialCost_le_succ_pow_of_hasPolynomialLatencies
      (d := 2) (by decide) hw hasPolynomialLatencies_gmvGame hσ s'
    norm_num at hb
    exact hb

/-! ### 2. Potential games (`aaeTriangleGame 1 1`): FIP implies singleton sink equilibria -/

/-- Under the FIP of `aaeTriangleGame 1 1`, `{fun _ => false}` is a sink equilibrium, every sink
equilibrium is a pure Nash singleton, and `HasAffineLatencies` embeds into
`HasPolynomialLatencies 1`. -/
theorem aaeTriangle_fip_sink_and_poly_checked :
    (aaeTriangleGame 1 1).HasPolynomialLatencies 1 ∧
    (aaeTriangleGame 1 1).toCostGame.IsSinkEquilibrium {fun _ => false} ∧
    (∀ Q, (aaeTriangleGame 1 1).toCostGame.IsSinkEquilibrium Q →
      ∃ s, Q = {s} ∧ (aaeTriangleGame 1 1).toCostGame.IsPureNash s) := by
  have hAff := hasAffineLatencies_aaeTriangleGame 1 1
  obtain ⟨_, hFalse, _, _⟩ := aaeTriangleGame_unweighted_five_halves
  refine ⟨hAff.hasPolynomialLatencies_one,
    ((aaeTriangleGame 1 1).toCostGame.isPureNash_iff_isSinkEquilibrium_singleton
      (fun _ => false)).1 hFalse,
    fun Q hQ => CostGame.isSinkEquilibrium_singleton_of_hasFIP hAff.hasFIP hQ⟩

end CslibFrontierTests.GameTheory.SinkAndWeightedPolynomial
