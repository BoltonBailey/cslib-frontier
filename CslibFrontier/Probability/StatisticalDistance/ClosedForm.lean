/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Probability/StatisticalDistance.lean`)

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformImage
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.TotalVariation

/-!
# Closed forms for statistical distance

Closed forms for cslib's statistical distance `dist` on finite PMFs. The distance from a point
mass `PMF.pure a` is the mass the other distribution places off `a` (`dist_pure_left`). On `Bool`,
the distance is the difference of the probabilities of `true` (`dist_bool`). Between uniform
distributions on finite sets `A` and `B` with `|A| ≤ |B|`, it is the fraction of `B` outside `A`
(`dist_uniformOfFinset_of_card_le`).

## Main results

* `Cslib.Probability.PMF.dist_pure_left`: distance from a point mass.
* `Cslib.Probability.PMF.dist_bool`: distance on `Bool`.
* `Cslib.Probability.PMF.dist_uniformOfFinset_of_card_le`,
  `Cslib.Probability.PMF.dist_uniformOfFinset_le`: distance between uniform distributions on
  finite sets.
* `Cslib.Probability.PMF.dist_uniformOfFintype_fin_map_add_le`: statistical smudging bound for
  shifting a uniform `Fin B` draw by a nonnegative offset `d`.
-/

public section

open scoped Cslib.Probability.PMF

namespace Cslib.Probability.PMF

variable {α : Type*}

/-- The statistical distance from a point mass is the mass the other distribution places
elsewhere. -/
theorem dist_pure_left [Fintype α] (a : α) (q : PMF α) :
    dist (PMF.pure a) q = 1 - (q a).toReal := by
  rw [dist_comm, ← ENNReal.toReal_ofReal dist_nonneg, ofReal_dist, tsum_tsub_pure,
    toOuterMeasure_toReal_compl, PMF.toOuterMeasure_apply_singleton]

/-- Statistical distance on `Bool` is the difference of the probabilities of `true`. -/
theorem dist_bool (p q : PMF Bool) :
    dist p q = |(p true).toReal - (q true).toReal| := by
  rw [dist_eq, Fintype.sum_bool,
    show (p false).toReal - (q false).toReal = -((p true).toReal - (q true).toReal) by
      linarith [toReal_true_add_toReal_false p, toReal_true_add_toReal_false q],
    abs_neg]
  ring

/-- The statistical distance between uniform distributions on finite sets `A` and `B` with
`|A| ≤ |B|` is the fraction of `B` outside `A`. -/
theorem dist_uniformOfFinset_of_card_le [Fintype α] [DecidableEq α] {A B : Finset α}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : A.card ≤ B.card) :
    dist (uniformOfFinset A hA) (uniformOfFinset B hB) = (B \ A).card / B.card := by
  have hinv : (B.card : ℝ)⁻¹ ≤ (A.card : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_le.mpr hAB)
  have hpt (a : α) :
      max ((uniformOfFinset B hB a).toReal - (uniformOfFinset A hA a).toReal) 0 =
        if a ∈ B \ A then (B.card : ℝ)⁻¹ else 0 := by
    simp only [uniformOfFinset_apply_toReal, Finset.mem_sdiff]
    by_cases haA : a ∈ A <;> by_cases haB : a ∈ B <;>
      simp [haA, haB, hinv, (inv_nonneg.mpr (Nat.cast_nonneg B.card) : (0 : ℝ) ≤ (B.card : ℝ)⁻¹)]
  simp only [dist_comm (uniformOfFinset A hA), dist_eq_sum_max_sub_zero, hpt, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Uniform distributions on finite sets of size at least `m > 0` that differ by at most `k`
elements on each side are within statistical distance `k / m`. -/
theorem dist_uniformOfFinset_le [Fintype α] [DecidableEq α] {A B : Finset α}
    (hA : A.Nonempty) (hB : B.Nonempty) {k m : ℕ} (hm : 0 < m) (hmA : m ≤ A.card)
    (hmB : m ≤ B.card) (hBA : (B \ A).card ≤ k) (hAB : (A \ B).card ≤ k) :
    dist (uniformOfFinset A hA) (uniformOfFinset B hB) ≤ k / m := by
  wlog hle : A.card ≤ B.card generalizing A B
  · rw [dist_comm]
    exact this hB hA hmB hmA hAB hBA (le_of_not_ge hle)
  rw [dist_uniformOfFinset_of_card_le hA hB hle]
  exact div_le_div₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hBA) (Nat.cast_pos.mpr hm)
    (Nat.cast_le.mpr hmB)

/-- Shifting a uniform draw `m ← U(Fin B)` by a nonnegative offset `d` before applying any map
`f : ℕ → α` changes the resulting distribution by statistical distance at most `d / B`. -/
theorem dist_uniformOfFintype_fin_map_add_le [Fintype α] (B d : ℕ) [NeZero B] (f : ℕ → α) :
    dist ((PMF.uniformOfFintype (Fin B)).map fun m => f (m.val + d))
      ((PMF.uniformOfFintype (Fin B)).map fun m => f m.val) ≤ (d : ℝ) / B := by
  classical
  let e₀ : Fin B ↪ Fin (B + d) := Fin.castAddEmb d
  let e₁ : Fin B ↪ Fin (B + d) := Fin.addNatEmb d
  have hmap (e : Fin B ↪ Fin (B + d)) :
      (PMF.uniformOfFintype (Fin B)).map e =
        PMF.uniformOfFinset (Finset.univ.image e) (Finset.univ_nonempty.image e) :=
    map_uniformOfFinset_of_injOn _ _ e.injective.injOn
  have hsdiff : (Finset.univ.image e₀ \ Finset.univ.image e₁).card ≤ d := by
    refine (Finset.card_le_card_of_injOn Fin.val (t := Finset.range d) ?_
      Fin.val_injective.injOn).trans_eq (Finset.card_range d)
    intro j hj
    obtain ⟨⟨i, -, rfl⟩, h1⟩ := And.imp_left Finset.mem_image.1 (Finset.mem_sdiff.1 hj)
    refine Finset.mem_range.2 (by_contra fun hge => h1 <| Finset.mem_image.2
      ⟨⟨i.val - d, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩)
    simp only [e₀, e₁, Fin.castAddEmb_apply, Fin.addNatEmb_apply, Fin.val_castAdd,
      Fin.val_addNat] at hge ⊢
    omega
  have h := dist_map_le ((PMF.uniformOfFintype (Fin B)).map e₁)
    ((PMF.uniformOfFintype (Fin B)).map e₀) (fun j : Fin (B + d) => f j.val)
  rw [PMF.map_comp, PMF.map_comp] at h
  refine h.trans ?_
  rw [hmap e₁, hmap e₀, dist_uniformOfFinset_of_card_le _ _ (by
      simp [Finset.card_image_of_injective, e₀.injective, e₁.injective]),
    Finset.card_image_of_injective _ e₀.injective, Finset.card_univ, Fintype.card_fin]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hsdiff) (Nat.cast_nonneg _)

end Cslib.Probability.PMF
