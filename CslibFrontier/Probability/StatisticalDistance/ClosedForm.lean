/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Probability/StatisticalDistance.lean`)

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformImage
import CslibFrontier.Probability.StatisticalDistance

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
  classical
  rw [dist_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    Finset.sum_congr rfl fun b hb => by
      rw [PMF.pure_apply_of_ne _ _ (Finset.ne_of_mem_erase hb), ENNReal.toReal_zero, zero_sub,
        abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]]
  have hsum : (q a).toReal + ∑ b ∈ Finset.univ.erase a, (q b).toReal = 1 := by
    rw [Finset.add_sum_erase _ (fun b => (q b).toReal) (Finset.mem_univ a)]
    exact sum_toReal q
  have := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ.erase a) =>
    (ENNReal.toReal_nonneg : 0 ≤ (q b).toReal)
  rw [PMF.pure_apply_self, ENNReal.toReal_one, abs_of_nonneg (by linarith)]
  linarith

/-- Statistical distance on `Bool` is the difference of the probabilities of `true`. -/
theorem dist_bool (p q : PMF Bool) :
    dist p q = |(p true).toReal - (q true).toReal| := by
  have hfalse (r : PMF Bool) : (r false).toReal = 1 - (r true).toReal := by
    have h := sum_toReal r
    rw [Fintype.sum_bool] at h
    linarith
  have hsub : 1 - (p true).toReal - (1 - (q true).toReal) = -((p true).toReal - (q true).toReal) :=
    by ring
  rw [dist_eq, Fintype.sum_bool, hfalse p, hfalse q, hsub, abs_neg]
  ring

/-- The statistical distance between uniform distributions on finite sets `A` and `B` with
`|A| ≤ |B|` is the fraction of `B` outside `A`. -/
theorem dist_uniformOfFinset_of_card_le [Fintype α] [DecidableEq α] {A B : Finset α}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : A.card ≤ B.card) :
    dist (uniformOfFinset A hA) (uniformOfFinset B hB) = (B \ A).card / B.card := by
  classical
  have hinv : (B.card : ℝ)⁻¹ ≤ (A.card : ℝ)⁻¹ :=
    inv_anti₀ (by exact_mod_cast hA.card_pos) (by exact_mod_cast hAB)
  have hfilter : (Finset.univ.filter fun a =>
      (uniformOfFinset A hA a).toReal < (uniformOfFinset B hB a).toReal) = B \ A := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      uniformOfFinset_apply_toReal]
    by_cases haA : a ∈ A <;> by_cases haB : a ∈ B <;>
      simp [haA, haB, not_lt.mpr hinv, hB.card_pos]
  rw [dist_comm, dist_eq_sum_filter_lt, hfilter,
    Finset.sum_congr rfl fun a ha => by
      rw [uniformOfFinset_apply_toReal, uniformOfFinset_apply_toReal,
        ite_eq_left (Finset.mem_sdiff.1 ha).1,
        ite_eq_right (Finset.mem_sdiff.1 ha).2, sub_zero],
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Uniform distributions on finite sets of size at least `m > 0` that differ by at most `k`
elements on each side are within statistical distance `k / m`. -/
theorem dist_uniformOfFinset_le [Fintype α] [DecidableEq α] {A B : Finset α}
    (hA : A.Nonempty) (hB : B.Nonempty) {k m : ℕ} (hm : 0 < m) (hmA : m ≤ A.card)
    (hmB : m ≤ B.card) (hBA : (B \ A).card ≤ k) (hAB : (A \ B).card ≤ k) :
    dist (uniformOfFinset A hA) (uniformOfFinset B hB) ≤ k / m := by
  have key {A B : Finset α} (hA : A.Nonempty) (hB : B.Nonempty) (hmB : m ≤ B.card)
      (hBA : (B \ A).card ≤ k) (hle : A.card ≤ B.card) :
      dist (uniformOfFinset A hA) (uniformOfFinset B hB) ≤ k / m := by
    rw [dist_uniformOfFinset_of_card_le hA hB hle]
    calc ((B \ A).card : ℝ) / B.card ≤ k / B.card :=
          div_le_div_of_nonneg_right (by exact_mod_cast hBA) (Nat.cast_nonneg _)
      _ ≤ k / m := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hm)
          (by exact_mod_cast hmB)
  rcases le_total A.card B.card with hle | hle
  · exact key hA hB hmB hBA hle
  · rw [dist_comm]
    exact key hB hA hmA hAB hle

/-- Shifting a uniform draw `m ← U(Fin B)` by a nonnegative offset `d` before applying any map
`f : ℕ → α` changes the resulting distribution by statistical distance at most `d / B`. -/
theorem dist_uniformOfFintype_fin_map_add_le [Fintype α] (B d : ℕ) [NeZero B] (f : ℕ → α) :
    dist ((PMF.uniformOfFintype (Fin B)).map fun m => f (m.val + d))
      ((PMF.uniformOfFintype (Fin B)).map fun m => f m.val) ≤ (d : ℝ) / B := by
  classical
  let e₀ : Fin B ↪ Fin (B + d) := Fin.castAddEmb d
  let e₁ : Fin B ↪ Fin (B + d) :=
    ⟨fun m => ⟨m.val + d, by omega⟩,
      fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))⟩
  let f' : Fin (B + d) → α := fun j => f j.val
  have hmap (e : Fin B ↪ Fin (B + d)) :
      (PMF.uniformOfFintype (Fin B)).map e =
        PMF.uniformOfFinset (Finset.univ.image e) (Finset.univ_nonempty.image e) :=
    map_uniformOfFinset_of_injOn _ _ e.injective.injOn
  have hsdiff : (Finset.univ.image e₀ \ Finset.univ.image e₁).card ≤ d := by
    refine (Finset.card_le_card
        (t := Finset.univ.image (Fin.castLEEmb (by omega : d ≤ B + d))) ?_).trans
      (Finset.card_image_le.trans_eq (Fintype.card_fin d))
    intro j hj
    obtain ⟨⟨i, -, hij⟩, h1⟩ := And.imp_left Finset.mem_image.1 (Finset.mem_sdiff.1 hj)
    have hlt : j.val < d := by_contra fun hge => h1 (Finset.mem_image.2
      ⟨⟨j.val - d, (Nat.sub_le _ _).trans_lt (hij ▸ i.isLt)⟩, Finset.mem_univ _,
        Fin.ext (Nat.sub_add_cancel (Nat.le_of_not_gt hge))⟩)
    exact Finset.mem_image.2 ⟨⟨j.val, hlt⟩, Finset.mem_univ _, rfl⟩
  have h1 : (PMF.uniformOfFintype (Fin B)).map (fun m => f (m.val + d)) =
      ((PMF.uniformOfFintype (Fin B)).map e₁).map f' := by
    rw [PMF.map_comp]
    rfl
  have h0 : (PMF.uniformOfFintype (Fin B)).map (fun m => f m.val) =
      ((PMF.uniformOfFintype (Fin B)).map e₀).map f' := by
    rw [PMF.map_comp]
    rfl
  rw [h1, h0]
  refine (dist_map_le _ _ f').trans ?_
  rw [hmap e₁, hmap e₀, dist_uniformOfFinset_of_card_le _ _
      ((Finset.card_image_of_injective _ e₁.injective).trans
        (Finset.card_image_of_injective _ e₀.injective).symm).le,
    Finset.card_image_of_injective _ e₀.injective, Finset.card_univ, Fintype.card_fin]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hsdiff) (Nat.cast_nonneg _)

end Cslib.Probability.PMF
