/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Vandermonde

/-! Tests for Vandermonde minor tables from the incidence-graph 2-CNF, through an ordinary import:
a minor table off the selected pairs, the scalar specialization on and off the middle layer, scalars
for the selectors, and a caller of the cut theorem. -/

namespace CslibFrontierTests.IncidenceCNFVandermonde

open Cslib Cslib.Circuits Cslib.Circuits.IncidenceCNF

-- On two columns with one selected, no pair is marked and the minor is one.
theorem minorTable_one :
    (Matrix.rectVandermonde ![(0 : ℚ), 1] 1 1).transpose.minorTable ![true, false] = 1 := by
  rw [Matrix.minorTable_rectVandermonde _ _ (by decide)]
  refine Finset.prod_eq_one fun q _ => ?_
  rcases q with ⟨⟨a, b⟩, hab⟩
  fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp

-- The realization of two columns has five vertices.
example : Fintype.card (VdmV 2) = 5 := card_vdmV 2

-- The parameters `0, 1` are distinct.
local notation "v₀" => (![0, 1] : Fin 2 → ℚ)

theorem injective_v : Function.Injective v₀ := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

-- At `γ = ρ = 2` the specialization of `P` on the middle layer `|x| = 1` is nonzero.
example :
    MvPolynomial.eval (vdmPoint ℚ v₀ 2 2 (BitString.bitPoint ![true, false]))
      (P (VdmV 2) ℚ) ≠ 0 := by
  rw [eval_P_vdmPoint injective_v (by norm_num) (by norm_num)]
  refine mul_ne_zero (vdmConst_ne_zero injective_v (by norm_num) (by norm_num)
    fun i j _ _ h => Nat.pow_right_injective le_rfl (by exact_mod_cast h)) ?_
  rw [show Nat.succ 1 / 2 = 1 from rfl, minorTable_one]
  exact one_ne_zero

-- Off the middle layer, at `|x| = 2`, it vanishes.
example :
    MvPolynomial.eval (vdmPoint ℚ v₀ 2 2 (BitString.bitPoint ![true, true]))
      (P (VdmV 2) ℚ) = 0 := by
  rw [eval_P_vdmPoint injective_v (by norm_num) (by norm_num),
    Matrix.minorTable_of_card_ne _ (by decide), mul_zero]

-- The rationals have scalars for the selectors of four columns.
example : ∃ γ ρ : ℚ, γ ≠ 0 ∧ γ ≠ 1 ∧ ρ ≠ 0 ∧
    ∀ i j : ℕ, i ≤ 4 → j ≤ 4 → ρ ^ i = ρ ^ j → i = j :=
  exists_selector_scalars ℚ 4

-- A syntactically multilinear circuit for `P` on a vertex set containing the realization of four
-- columns gives a list of at most `2 s + 1` cuts of two columns each serving every Vandermonde
-- minor table.
example {F K W : Type} [Field F] [Field K] [Algebra F K] [Infinite K] [Fintype W]
    [DecidableEq W] {N : ℕ} (e : Fin N ≃ Var W) (c : Circuit (arithSignature F) N 1)
    (hc : c.IsSyntacticallyMultilinear) (hf : c.ComputesMultilinear fun z => H W (z ∘ e.symm))
    (g : VdmV 4 ↪ W) : ∃ L ≤ 2 * c.size + 1, VandermondeCutRepresentable K 4 2 2 L :=
  exists_vandermondeCutRepresentable e c hc hf g le_rfl (by norm_num) (by norm_num) (by norm_num)

end CslibFrontierTests.IncidenceCNFVandermonde
