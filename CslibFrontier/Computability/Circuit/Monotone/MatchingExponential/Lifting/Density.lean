/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ExpectCalculus

/-! # Distributions of bounded density

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset Cslib.Probability

variable {X : Type} {K : ℝ} {μ ν : PMF X}

/-- The density of `μ` with respect to `ν` is at most `K`. -/
def DensityAtMost (K : ℝ) (μ ν : PMF X) : Prop := ∀ x, (μ x).toReal ≤ K * (ν x).toReal

namespace DensityAtMost

theorem of_eq (h : μ = ν) : DensityAtMost 1 μ ν := fun x => by rw [h, one_mul]

theorem mono {K' : ℝ} (h : DensityAtMost K μ ν) (hK : K ≤ K') : DensityAtMost K' μ ν := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right hK ENNReal.toReal_nonneg)

theorem expect_le [Fintype X] (h : DensityAtMost K μ ν) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    PMF.expect μ f ≤ K * PMF.expect ν f :=
  PMF.expect_le_mul_expect h fun x _ => hf x

theorem toOuterMeasure_toReal_le [Finite X] (h : DensityAtMost K μ ν) (s : Set X) :
    (μ.toOuterMeasure s).toReal ≤ K * (ν.toOuterMeasure s).toReal := by
  classical
  have := Fintype.ofFinite X
  rw [PMF.toOuterMeasure_toReal_eq_sum_ite, PMF.toOuterMeasure_toReal_eq_sum_ite]
  exact h.expect_le fun x => by split_ifs <;> norm_num

theorem pi {V : Type} [Fintype V] {X : V → Type} [∀ u, Finite (X u)] {K : V → ℝ}
    {μ ν : ∀ u, PMF (X u)} (h : ∀ u, DensityAtMost (K u) (μ u) (ν u)) :
    DensityAtMost (∏ u, K u) (PMF.pi μ) (PMF.pi ν) := fun x => by
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun u _ => ENNReal.toReal_nonneg) fun u _ => h u (x u)

/-- Functions of independent choices, one at each node. -/
theorem pi_map {V : Type} [Fintype V] {Ω X : V → Type} [∀ u, Finite (Ω u)] [∀ u, Finite (X u)]
    {ρ : ∀ u, PMF (Ω u)} {y : ∀ u, Ω u → X u} {ν : ∀ u, PMF (X u)}
    (h : ∀ u, DensityAtMost K ((ρ u).map (y u)) (ν u)) :
    DensityAtMost (K ^ Fintype.card V) ((PMF.pi ρ).map fun ω u => y u (ω u)) (PMF.pi ν) := by
  simpa only [prod_const, card_univ, PMF.pi_map] using pi h

end DensityAtMost

end MonotoneMatching

end Cslib.CryptoNotes
