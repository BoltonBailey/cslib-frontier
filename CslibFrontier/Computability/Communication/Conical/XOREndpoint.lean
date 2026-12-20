/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.XORRelaxation
import Mathlib.Tactic.Linarith

/-!
# The factor-two endpoint for Max 3-XOR

One independent distribution over the two possible parities of each triple suffices.
On a real assignment the distribution is concentrated on the correct parity. Every
objective has value at most one, and one of the two constant assignments satisfies
at least half the equations. This gives a polynomial-size common linear program at
the boundary of the exponential lower bound.
-/

public section

namespace Cslib.Communication.Conical

open Finset Matrix
open scoped BigOperators

private theorem half_score {N M : ℕ} [NeZero M] (T : Fin M → Finset (Fin N))
    (hT : ∀ i, (T i).card = 3) (b : Fin M → Bool) :
    ∃ y, 1 ≤ 2 * score T b y := by
  have heq : score T b (fun _ => false) + score T b (fun _ => true) = 1 := by
    rw [score, score, ← expect_add_distrib, ← Fintype.expect_one (ι := Fin M)]
    refine expect_congr rfl fun i _ => ?_
    simp only [predictedParity, parityOn_eq_sum, sum_const, hT]
    cases b i <;> norm_num [show (3 : ℕ) • false = false by decide,
      show (3 : ℕ) • true = true by decide]
  by_cases h : 1 ≤ 2 * score T b (fun _ => false)
  · exact ⟨_, h⟩
  · exact ⟨fun _ => true, by linarith⟩

/-- At factor two a common LP needs only two inequalities per unordered triple.
The equality for each triple forces its two parity weights to sum to one. -/
theorem xor_relaxation_factor_two (N : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (P : Set (ι → ℝ)) (V : (Fin N → Bool) → ι → ℝ),
      IsXORRelaxation P V 2 ∧ HasExtendedFormulation P (2 * N.choose 3) := by
  let U := ↥(powersetCard 3 (univ : Finset (Fin N)))
  let I := Bool × U
  let P := {z : I → ℝ | 0 ≤ z ∧ ∀ S, z (false, S) + z (true, S) = 1}
  let V (y : Fin N → Bool) (j : I) : ℝ := if parityOn j.2.val y = j.1 then 1 else 0
  refine ⟨I, inferInstance, P, V, ⟨?_, ?_⟩, ?_⟩
  · intro y
    refine ⟨fun j => ite_nonneg zero_le_one le_rfl, fun S => ?_⟩
    cases h : parityOn S.val y <;> simp [V, h]
  · intro M hM T hT b
    let : NeZero M := ⟨hM.ne'⟩
    let j (i : Fin M) : I := (b i, ⟨T i, mem_powersetCard.mpr ⟨subset_univ _, hT i⟩⟩)
    let a : I → ℝ := (M : ℝ)⁻¹ • ∑ i, Pi.single (j i) (1 : ℝ)
    have ha (z : I → ℝ) : a ⬝ᵥ z + 0 = 𝔼 i, z (j i) := by
      simp only [a, add_zero, smul_dotProduct, sum_dotProduct, single_dotProduct,
        one_mul, smul_eq_mul, Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_eq_inv_mul]
    refine ⟨a, 0, fun y => ha (V y), ?_⟩
    intro z hz
    obtain ⟨y, hy⟩ := half_score T hT b
    refine ⟨y, le_trans (le_of_eq (ha z)) (le_trans (expect_le univ_nonempty ?_) hy)⟩
    intro i _
    obtain ⟨b', S⟩ := j i
    have h := hz.2 S
    cases b' <;> change z _ ≤ 1 <;> linarith [show 0 ≤ z (true, S) from hz.1 _,
      show 0 ≤ z (false, S) from hz.1 _]
  · let E : Matrix U I ℝ := of fun S : U => Pi.single (false, S) 1 + Pi.single (true, S) 1
    have h : IsExtendedFormulation P (-1 : Matrix I _ ℝ) (0 : Matrix _ (Fin 0) ℝ) 0 E 0 1 := by
      intro z
      simp only [neg_mulVec, one_mulVec, zero_mulVec, add_zero, neg_nonpos]
      have he (S : U) : (E *ᵥ z) S = z (false, S) + z (true, S) := by
        simp only [E, mulVec, of_apply, add_dotProduct, single_dotProduct, one_mul]
      exact ⟨fun hz => ⟨0, hz.1, funext fun S => (he S).trans (hz.2 S)⟩,
        fun ⟨_, hz, hh⟩ => ⟨hz, fun S => (he S).symm.trans (congrFun hh S)⟩⟩
    simpa only [I, U, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe,
      card_powersetCard, card_univ, Fintype.card_fin] using h.hasExtendedFormulation

end Cslib.Communication.Conical
