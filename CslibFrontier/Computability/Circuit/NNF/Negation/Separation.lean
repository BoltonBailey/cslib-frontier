/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.NNF.Negation.LowerBound
public import CslibFrontier.Computability.Circuit.NNF.Negation.UpperBound
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Per-graph d-DNNF negation separation and conditional expander step

This module packages the per-graph upper and lower bounds of
[ArenasBroadrickLiewVanDenBroeck2026, Section 5] (`CubicEdgeColoring.ddnnf_negation_separation`)
and derives an intermediate conditional step toward
[ArenasBroadrickLiewVanDenBroeck2026, Theorem 1.1]
(`Cslib.Circuits.NNF.exponential_separation_of_expanders`). It does **not** prove the
unconditional Theorem 1.1 itself: constructing an infinite family of cubic properly
`3`-edge-coloured balanced-cut expanders ([ArenasBroadrickLiewVanDenBroeck2026, Proposition 5.2])
is taken as a hypothesis and remains open under #4668.

For any cubic graph `G` with a proper `3`-edge-colouring on `n ≥ 2` vertices that is a
balanced-cut `γ`-edge expander, `CubicEdgeColoring.ddnnf_negation_separation` combines
Proposition 5.1 (upper bound) and Theorem 5.3 (through Theorem 3.1): `f_G`
(`Cslib.CubicEdgeColoring.someButNotAllColors`) has a d-DNNF with at most `150 n + 50` nodes,
while every DNNF for `¬f_G`, deterministic or not, has at least `(48/47)^(γ n / 126)` nodes.
Given a family of such expanders with fixed `γ > 0` on unboundedly many vertex counts,
`Cslib.Circuits.NNF.exponential_separation_of_expanders` packages the resulting `2^(c n)`
separation as a conditional step toward Theorem 1.1 (with `c = log₂(48/47) γ / 126`).

**Remaining gap (#4668).** The existence of an infinite family of such expanders is
[ArenasBroadrickLiewVanDenBroeck2026, Proposition 5.2] (explicit simple `3`-regular bipartite
edge expanders, cited there as \[KMPS24, Alo21\], with König's edge colouring). It is a
hypothesis of `exponential_separation_of_expanders`, not proved here; unconditional Theorem 1.1
remains open under #4668. Nothing about the function `f_G`, its d-DNNF or the lower bound is
assumed.

## Main results

* `Cslib.CubicEdgeColoring.ddnnf_negation_separation`: both bounds for one balanced-cut cubic
  `3`-edge-coloured expander (combining [ArenasBroadrickLiewVanDenBroeck2026, Proposition 5.1]
  and Theorem 5.3).
* `Cslib.Circuits.NNF.exponential_separation_of_expanders`: conditional intermediate step of
  [ArenasBroadrickLiewVanDenBroeck2026, Theorem 1.1] (not the unconditional theorem, which
  remains open under #4668): derives a `2^(c n)` lower bound with `c > 0` from a caller-supplied
  family of balanced-cut `γ`-edge expanders (`γ > 0`, Proposition 5.2).

## References

* [M. Arenas, O. Broadrick, V. Liew, G. Van den Broeck, *d-DNNF is not polynomially closed under
  negation*][ArenasBroadrickLiewVanDenBroeck2026]
-/

public section

namespace Cslib

namespace CubicEdgeColoring

variable {V : Type*} [Fintype V] [DecidableEq V] (M : CubicEdgeColoring V)

/-- **Per-graph d-DNNF negation separation**, combining
[ArenasBroadrickLiewVanDenBroeck2026, Proposition 5.1] (upper bound) and Theorem 5.3 (through
Theorem 3.1). If a cubic graph with a proper `3`-edge-colouring on `n ≥ 2` vertices is a
balanced-cut `γ`-edge expander, then `f_G` has a d-DNNF with at most `150 n + 50` nodes, while
every DNNF computing `¬f_G` has at least `(48/47)^(γ n / 126)` nodes. -/
theorem ddnnf_negation_separation {γ : ℝ} (hG : IsBalancedCutExpander M.toSimpleGraph γ)
    (hn : 2 ≤ Fintype.card V) :
    (∃ (N : Type) (_ : Fintype N) (D : Circuits.NNF V N), D.IsDecomposable ∧
      D.IsDeterministic ∧ (∀ x, D.toFun x = M.someButNotAllColors x) ∧
        D.size ≤ 150 * Fintype.card V + 50) ∧
    ∀ {N : Type*} [Fintype N] (D : Circuits.NNF V N), D.IsDecomposable →
      (∀ x, D.toFun x = !M.someButNotAllColors x) →
        (48 / 47 : ℝ) ^ (γ * Fintype.card V / 126) ≤ D.size :=
  ⟨M.exists_dDNNF, fun _ hD hf => M.le_size_of_isDecomposable hG hn hD hf⟩

end CubicEdgeColoring

namespace Circuits.NNF

/-- Conditional intermediate step of [ArenasBroadrickLiewVanDenBroeck2026, Theorem 1.1], not the
cited unconditional Theorem 1.1 itself (which remains open under #4668 because Proposition 5.2 is
assumed as the hypothesis `hfam` rather than proved here). Suppose that for some `γ > 0` there
are cubic graphs with proper `3`-edge-colourings on unboundedly many vertex counts that are
balanced-cut `γ`-edge expanders ([ArenasBroadrickLiewVanDenBroeck2026, Proposition 5.2]). Then
there is `c > 0` such that for infinitely many `n` there is `f : (Fin n → Bool) → Bool` with a
d-DNNF of at most `150 n + 50` nodes while every DNNF computing `¬f` has at least `2^(c n)` nodes.
Here `c = log₂(48/47) γ / 126`. -/
theorem exponential_separation_of_expanders {γ : ℝ} (hγ : 0 < γ)
    (hfam : ∀ m, ∃ n ≥ m, ∃ M : CubicEdgeColoring (Fin n),
      IsBalancedCutExpander M.toSimpleGraph γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∃ n ≥ m, ∃ f : (Fin n → Bool) → Bool,
      (∃ (N : Type) (_ : Fintype N) (D : NNF (Fin n) N), D.IsDecomposable ∧ D.IsDeterministic ∧
        (∀ x, D.toFun x = f x) ∧ D.size ≤ 150 * n + 50) ∧
      ∀ {N : Type*} [Fintype N] (D : NNF (Fin n) N), D.IsDecomposable → (∀ x, D.toFun x = !f x) →
        (2 : ℝ) ^ (c * n) ≤ D.size := by
  have hb : (1 : ℝ) < 48 / 47 := by norm_num
  refine ⟨Real.logb 2 (48 / 47) * γ / 126,
    div_pos (mul_pos (Real.logb_pos (by norm_num) hb) hγ) (by norm_num), fun m => ?_⟩
  obtain ⟨n, hn, M, hM⟩ := hfam (max m 2)
  have h2 : 2 ≤ Fintype.card (Fin n) := by simp only [Fintype.card_fin]; omega
  obtain ⟨hup, hlow⟩ := M.ddnnf_negation_separation hM h2
  simp only [Fintype.card_fin] at hup hlow
  refine ⟨n, le_of_max_le_left hn, M.someButNotAllColors, hup, fun D hD hf => ?_⟩
  have key : (2 : ℝ) ^ (Real.logb 2 (48 / 47) * γ / 126 * n) = (48 / 47) ^ (γ * n / 126) := by
    rw [show Real.logb 2 (48 / 47) * γ / 126 * n = Real.logb 2 (48 / 47) * (γ * n / 126) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  exact key ▸ hlow D hD hf

end Circuits.NNF

end Cslib
