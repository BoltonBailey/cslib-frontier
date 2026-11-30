/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.NormalizedAtomRows.Output
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.RowFunction

/-!
# The normalized atom output as a row function

The normalized output of the hierarchy is a `Cslib.RowCompression.RowFunction`, so the sharp
comparison of `RowCompression.RowFunction` applies to it.

## Main results

* `Matrix.FourthRootHierarchyParams.NormalizedRow.exists_rowFunction`: the normalized output is
  a row function.
* `Matrix.FourthRootHierarchyParams.NormalizedRow.exists_copyBin_rowFunction`: so are the outputs
  of the bins of the copies, with one set of constants.
* `Matrix.FourthRootHierarchyParams.NormalizedRow.fixed_shape`: a fixed shape of the row and a
  positive denominator encoding.
-/

public section
namespace Matrix.FourthRootHierarchyParams.NormalizedRow
open Finset Cslib Matrix Cslib.RowCompression
variable (HP : FourthRootHierarchyParams 16 1 16 32 8)

/-- The hierarchy scalar cap is strictly positive. -/
@[positivity_lemma]
lemma cap_pos : 0 < HP.toHierarchyParams.atomCap := by
  exact lt_trans (by positivity : (0 : ℝ) < (HP.k : ℝ) + 1)
    ((le_max_left _ _).trans_lt HP.toHierarchyParams.atomCap_gt)

/-- **Entry functions give row functions**, with the rank gate of the hierarchy and the clipped
denominator, when the entry threshold is separated from the gate. The Lipschitz constant is
explicit in those of the entry function; `Lρ` depends on the gate alone. -/
theorem exists_entryOutput_rowFunction : ∃ Lρ : ℝ, 0 ≤ Lρ ∧
    ∀ {φ : ℝ → ℝ} {e T R L : ℝ}, RowEntry φ e T R L → 3 * HP.η₂ < e → e ≤ T →
      ∀ {ζ : ℝ}, 0 < ζ →
      RowFunction (entryOutput HP φ ζ) e HP.η₂ HP.η T (2 * R)
        (2 * L + 4 * R / ζ + 2 * R * Lρ) := by
  obtain ⟨⟨Lr, hr⟩, _⟩ := HP.cutoff_roots HP.ρ (by simp)
  refine ⟨Lr, Lr.coe_nonneg, fun hφ hmargin he _ hζ => ?_⟩
  exact {
    flat_pos := HP.η_pos
    flat_lt := HP.η_lt_η₂
    margin := hmargin
    entry_le := he
    entry_zero := fun hx => by simp [entryOutput, hφ.zero _ hx]
    gate_zero := fun hq => by simp [entryOutput, HP.ρ_zero _ hq]
    gate_flat := fun hq hq' => by simp only [entryOutput, HP.ρ_one _ hq, HP.ρ_one _ hq']
    saturates := fun hx hx' => by simp only [entryOutput, hφ.saturates _ _ hx hx']
    root_dist := entryOutput_root_dist HP hφ hζ hr
    nonneg := entryOutput_nonneg HP hφ _
    root_le := fun x v q => (entryOutput_root_range HP hφ _ x v q).2 }

/-- **The normalized output is a row function**, with the thresholds of the hierarchy. -/
theorem exists_rowFunction {ζ : ℝ} (hζ : 0 < ζ) : ∃ L : ℝ,
    RowFunction (output HP ζ) HP.θ HP.η₂ HP.η HP.toHierarchyParams.atomCap
      (2 * HP.Q HP.toHierarchyParams.atomCap ^ (4⁻¹ : ℝ)) L := by
  obtain ⟨_, h⟩ := exists_rowEntry_atomCutoff HP
  obtain ⟨_, _, hr⟩ := exists_entryOutput_rowFunction HP
  refine ⟨_, hr h (threshold_margin HP) ?_ hζ⟩
  linarith [cap_pos HP, HP.toHierarchyParams.atomCap_gt, HP.θ_lt_θ₂,
    le_max_right ((HP.k : ℝ) + 1) HP.θ₂]

/-- **The bins of the copies give row functions with one set of constants**, which depend on
neither the bin, the copy, the scales nor the rate, on geometric scales `b i = q * b (i + 1)` and
for bins of scale at most `Λ` times the rate `f` of the copies. The constant depends on `q` and
`Λ`; schedules with repeated scales are not covered. -/
theorem exists_copyBin_rowFunction {χ : ℝ → ℝ} {cap q K Λ ζ : ℝ} (hζ : 0 < ζ)
    (hcap : 1 / 2 ≤ cap) (hq : 2 ≤ q) (hK : 0 ≤ K) (hΛ : 0 ≤ Λ)
    (h0 : ∀ t, 0 ≤ χ t) (h1 : ∀ t, χ t ≤ 1) (hχ0 : ∀ t, t ≤ 1 / 2 → χ t = 0)
    (hχ1 : ∀ t, 1 ≤ t → χ t = 1)
    (hroot : ∀ s t, |χ s ^ (4⁻¹ : ℝ) - χ t ^ (4⁻¹ : ℝ)| ≤ K * |s - t|)
    (hroot' : ∀ s t, |(1 - χ s) ^ (4⁻¹ : ℝ) - (1 - χ t) ^ (4⁻¹ : ℝ)| ≤ K * |s - t|)
    (hcroot : ∀ s t, |HP.χ s ^ (4⁻¹ : ℝ) - HP.χ t ^ (4⁻¹ : ℝ)| ≤ K * |s - t|) :
    ∃ L : ℝ, ∀ (b : ℕ → ℝ) (f : ℝ) (i : ℕ) (j : Fin (HP.m + 1)), 0 < f →
      (∀ i, 0 < b i) → (∀ i, b i = q * b (i + 1)) → b i ≤ Λ * f →
      RowFunction (entryOutput HP (boundedRoutedBinCutoff χ b cap i
        fun w => copyFraction (fun t => HP.χ (t / f)) HP.m w j) ζ) (1 / 2) HP.η₂ HP.η
        (max cap q) (2 * (1 + max cap q)) L := by
  obtain ⟨L, hL, h⟩ := exists_copyBin_rowEntry HP.m hcap hq hK hΛ h0 h1 hχ0 hχ1 hroot hroot'
    HP.χ_nonneg HP.χ_le_one hcroot
  have hmargin : 3 * HP.η₂ < 1 / 2 := by
    linarith [threshold_margin HP, HP.θ_lt_θ₂, HP.θ₂_lt]
  obtain ⟨_, _, hr⟩ := exists_entryOutput_rowFunction HP
  exact ⟨_, fun b f i j hf hb hbq hbf =>
    hr (h b f i j hf hb hbq hbf) hmargin (hcap.trans (le_max_left _ _)) hζ⟩

/-- A fixed shape and positive denominator encoding can be chosen before any later floor.
This is compatible with the actual preparation mean in [0,1] vanishing on light first input. -/
theorem fixed_shape :
    ∃ scale ζ : ℝ, 0 < scale ∧ scale ≤ HP.η ∧
      scale ≤ HP.toHierarchyParams.atomCap / 10000 ∧ 0 < ζ ∧
      ζ ≤ scale / 2 ∧ ζ ≤ HP.θ / 2 := by
  let scale := min (HP.η / 2) (HP.toHierarchyParams.atomCap / 20000)
  have hs : 0 < scale := by dsimp only [scale]; positivity
  exact ⟨scale, min (scale / 4) (HP.θ / 4), hs,
    (min_le_left _ _).trans (by linarith [HP.η_pos]),
    (min_le_right _ _).trans (by linarith [cap_pos HP]),
    by positivity, (min_le_left _ _).trans (by linarith),
    (min_le_right _ _).trans (by linarith [HP.θ_pos])⟩


end Matrix.FourthRootHierarchyParams.NormalizedRow
