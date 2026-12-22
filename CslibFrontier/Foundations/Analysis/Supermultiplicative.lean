/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate (Mathlib, next to `Submultiplicative.tendsto_lim`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Subadditive

/-!
# Fekete's lemma for supermultiplicative sequences

For a positive supermultiplicative sequence `q`, that is `q m * q n ≤ q (m + n)`, whose roots
`q n ^ (1 / n)` are bounded, the roots converge to their supremum over `n ≥ 1`. This is
Mathlib's `Submultiplicative.tendsto_lim` applied to the inverses `(q n)⁻¹`. Subranks of tensor
powers are such sequences, so it gives the asymptotic subrank as a limit.

## Main results

* `Cslib.ForMathlib.tendsto_rpow_inv_csSup_of_supermultiplicative`: Fekete's lemma.
-/

public section

namespace Cslib.ForMathlib

open Filter Topology

/-- **Fekete's lemma for supermultiplicative sequences.** If `q` is positive, supermultiplicative
and its roots `q n ^ (1 / n)` are bounded, the roots converge to their supremum over `n ≥ 1`. -/
theorem tendsto_rpow_inv_csSup_of_supermultiplicative {q : ℕ → ℝ} (hpos : ∀ n, 0 < q n)
    (hmul : ∀ m n, q m * q n ≤ q (m + n))
    (hbdd : BddAbove ((fun n : ℕ => q n ^ (n : ℝ)⁻¹) '' Set.Ici 1)) :
    Tendsto (fun n : ℕ => q n ^ (n : ℝ)⁻¹) atTop
      (𝓝 (sSup ((fun n : ℕ => q n ^ (n : ℝ)⁻¹) '' Set.Ici 1))) := by
  set A := (fun n : ℕ => q n ^ (n : ℝ)⁻¹) '' Set.Ici 1
  have hsub : Submultiplicative fun n => (q n)⁻¹ := fun m n => by
    dsimp only
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos (hpos m) (hpos n)) (hmul m n)
  have hnn (n : ℕ) : 0 ≤ (q n)⁻¹ := (inv_pos.2 (hpos n)).le
  have hroot (n : ℕ) : (q n)⁻¹ ^ (n : ℝ)⁻¹ = (q n ^ (n : ℝ)⁻¹)⁻¹ := Real.inv_rpow (hpos n).le _
  have hle (n : ℕ) (hn : 1 ≤ n) : q n ^ (n : ℝ)⁻¹ ≤ sSup A := le_csSup hbdd ⟨n, hn, rfl⟩
  have hlim := hsub.tendsto_lim hnn
  -- the limit of the inverse roots is positive, since every root is at most `sSup A`
  have hApos : 0 < sSup A := (Real.rpow_pos_of_pos (hpos 1) _).trans_le (hle 1 le_rfl)
  have hlim_pos : 0 < hsub.lim := by
    refine (inv_pos.2 hApos).trans_le (ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun n hn => ?_⟩))
    rw [hroot]
    exact inv_anti₀ (Real.rpow_pos_of_pos (hpos n) _) (hle n hn)
  have hconv : Tendsto (fun n : ℕ => q n ^ (n : ℝ)⁻¹) atTop (𝓝 hsub.lim⁻¹) :=
    (hlim.inv₀ hlim_pos.ne').congr fun n => by rw [hroot, inv_inv]
  convert hconv using 2
  refine le_antisymm (csSup_le ⟨_, 1, Set.mem_Ici.2 le_rfl, rfl⟩ ?_)
    (le_of_tendsto hconv (eventually_atTop.2 ⟨1, hle⟩))
  rintro _ ⟨n, hn, rfl⟩
  rw [le_inv_comm₀ (Real.rpow_pos_of_pos (hpos n) _) hlim_pos, ← hroot]
  exact hsub.lim_le_rpow hnn (by simp only [Set.mem_Ici] at hn; omega)

end Cslib.ForMathlib
