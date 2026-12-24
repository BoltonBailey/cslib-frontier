/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.FinDist
public import CslibFrontier.Probability.CountLaw

/-!
# The distance between two laws given by counts

`Cslib.Probability.lawCount f a` counts the outcomes `ω` with `f ω = a`. The law of `f` under the
uniform distribution is `(FinDist.uniform ℚ Ω).map f`, and the total variation distance
(`Cslib.Probability.FinDist.tvDist`) of two such laws is a sum of differences of counts
(`Cslib.Probability.tvDist_map_uniform`). A family has a secret-independent law
(`Cslib.Probability.LawIndep`) exactly when all these distances are `0`
(`Cslib.Probability.lawIndep_iff_tvDist_eq_zero`).

By `Cslib.Probability.FinDist.abs_prob_sub_le` the distance bounds the difference of the
probabilities of any event under the two laws.
-/

public section

namespace Cslib.Probability

open FinDist

variable {Ω α β : Type*} [Fintype Ω] [Nonempty Ω] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β]

/-- The probability of a value is its count over the number of outcomes. -/
theorem pmf_map_uniform (f : Ω → α) (a : α) :
    ((uniform ℚ Ω).map f).pmf a = lawCount f a / Fintype.card Ω := by
  simp [map_pmf, lawCount, div_eq_mul_inv]

/-- **The distance of two laws, by counts.** -/
theorem tvDist_map_uniform (f g : Ω → α) :
    tvDist ((uniform ℚ Ω).map f) ((uniform ℚ Ω).map g) =
      (∑ a, |(lawCount f a : ℚ) - lawCount g a|) / (2 * Fintype.card Ω) := by
  have hΩ : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  simp only [tvDist, pmf_map_uniform, ← sub_div, abs_div, abs_of_pos hΩ, ← Finset.sum_div]
  rw [div_div, mul_comm]

/-- **Laws that are one function of two others are no further apart.** If `f` has the law of
`φ ∘ f'` and `g` that of `φ ∘ g'`, then the distance of the laws of `f` and `g` is at most that of
`f'` and `g'`. -/
theorem tvDist_map_uniform_le {f g : Ω → α} {f' g' : Ω → β} (φ : β → α)
    (hf : ∀ a, lawCount f a = lawCount (fun ω => φ (f' ω)) a)
    (hg : ∀ a, lawCount g a = lawCount (fun ω => φ (g' ω)) a) :
    tvDist ((uniform ℚ Ω).map f) ((uniform ℚ Ω).map g) ≤
      tvDist ((uniform ℚ Ω).map f') ((uniform ℚ Ω).map g') := by
  have key : ∀ {h : Ω → α} {h' : Ω → β}, (∀ a, lawCount h a = lawCount (fun ω => φ (h' ω)) a) →
      (uniform ℚ Ω).map h = ((uniform ℚ Ω).map h').map φ := fun {h h'} e => by
    ext a
    rw [pmf_map_uniform, e, map_pmf]
    simp only [pmf_map_uniform, ← Finset.sum_div]
    rw [lawCount_comp_finset φ h' a Finset.univ fun _ => Finset.mem_univ _, ← Finset.sum_filter]
    push_cast
    rfl
  rw [key hf, key hg]
  exact tvDist_map_le _ _ φ

/-- **A secret-independent law is one at distance `0`** for every two secrets. -/
theorem lawIndep_iff_tvDist_eq_zero {σ : Type*} {V : σ → Ω → α} :
    LawIndep V ↔ ∀ s s', tvDist ((uniform ℚ Ω).map (V s)) ((uniform ℚ Ω).map (V s')) = 0 := by
  have hΩ : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine forall₂_congr fun s s' => ?_
  rw [tvDist_eq_zero_iff, FinDist.ext_iff, funext_iff]
  refine forall_congr' fun a => ?_
  rw [pmf_map_uniform, pmf_map_uniform, div_left_inj₀ hΩ, Nat.cast_inj]

end Cslib.Probability
