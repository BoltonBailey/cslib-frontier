/-
Copyright (c) 2026 Aviv Bar Natan, Samuel Schlesinger, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger, Vincent Liew
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TwoCases.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeCuts.NoPorts
import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.Exterior
import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.NoPorts
import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.ParityCorrection
import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.RowIndex
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact

/-! Tests for Vandermonde cuts/dictionaries, exterior forms, row indexing, and priced
party-tensor spaces (support and two-site Euclidean prices). -/

set_option linter.privateModule false

namespace CslibFrontierTests.Vandermonde

section CutsAndDictionary

open Matrix Cslib Cslib.Circuits
open Cslib.ForMathlib.Matrix (exteriorForm exteriorForm_eq_neg_one_pow_mul_prod)

-- Minor tables vanish off the middle layer and equal the selected minor on it.
example : (!![(1 : ℚ), 2]).minorTable (fun _ => false) = 0 :=
  Matrix.minorTable_of_card_ne _ (by decide)

example : (!![(1 : ℚ), 2]).minorTable ![false, true] = 2 := by
  rw [Matrix.minorTable_eq_det _ ⟨⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩, by simp⟩
    (fun _ => rfl) (by decide)]
  simp only [Matrix.det_unique, Matrix.submatrix_apply, Matrix.of_apply]
  rfl

-- Exterior copy inversions across vs within sites, site indexing, and row-index unranking.
private abbrev evenBlocks : Fin (2 * 2) → Fin 2 → Bool :=
  fun l e => decide ((l.val < 2) = (e.val = 1))

private abbrev oddBlocks : Fin (2 * 2) → Fin 2 → Bool :=
  fun l e => decide ((l.val = 2 ∧ e.val = 0) ∨ (l.val = 0 ∧ e.val = 1))

private abbrev sameSite : Fin (2 * 2) → Fin 2 → Bool :=
  fun l e => decide ((l.val = 1 ∧ e.val = 0) ∨ (l.val = 0 ∧ e.val = 1))

example :
    (copyInversions (n := 2) (h := 2) fun l e => decide (l.val + e.val = 1)).card = 1 ∧
    (copyInversions (n := 2) (h := 2) fun l e => decide (l = e)).card = 0 ∧
    (copyInversions evenBlocks).card = 4 ∧ (copyInversions (siteParity evenBlocks)).card = 0 ∧
    (copyInversions oddBlocks).card = 1 ∧ (copyInversions (siteParity oddBlocks)).card = 1 ∧
    (copyInversions sameSite).card = 1 ∧ (copyInversions (siteWord sameSite 0)).card = 1 ∧
    (copyInversions (siteParity sameSite)).card = 0 ∧
    siteOf (d := 2) (a := 3) 4 = 1 ∧
    PartyTensor.RowIndex.count [0, 2] 0 = 2 ∧
    PartyTensor.RowIndex.unrank [0, 2] 0 0 = [false, false] ∧
    PartyTensor.RowIndex.unrank [0, 2] 0 1 = [true, false] := by decide

example {K : Type*} [Field K] {k n : ℕ} (C : Matrix (Fin k) (Fin n) K)
    (x : Fin n → Fin 1 → Bool) : exteriorForm C 1 x = C.minorTable fun l => x l 0 := by
  have : (copyInversions x).card = 0 := Finset.card_eq_zero.mpr <|
    Finset.filter_eq_empty_iff.mpr fun ⟨P, Q⟩ _ hPQ => (Subsingleton.elim P.2 Q.2 ▸ hPQ.2.2.1).false
  rw [exteriorForm_eq_neg_one_pow_mul_prod, this, Fin.prod_univ_one, pow_zero, one_mul]

end CutsAndDictionary

section PricedSpaces

open Cslib Cslib.PartyTensor

/-- Consistency of `PricedSpace`: the support point with scale `1` satisfies the axioms on every
pseudometric space. -/
private noncomputable def supportPricedSpace (K : Type) [Field K] (X : Type)
    [PseudoMetricSpace X] : PricedSpace K X where
  point {I} _ _ _ := SpectralPoint.support K I
  scale _ := 1
  scale_nonneg _ := zero_le_one
  price_push' {I J} _ _ _ _ z π t := by
    have := exists_push_entry_ne_zero_iff π t
    simp only [SpectralPoint.support_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (this.1 h1) h2
    · exact absurd (this.2 h2) h1
    · rfl
  wire_le {I} _ _ z a b := by
    rw [SpectralPoint.wireExponent_support, mul_zero]
    exact dist_nonneg

example : Nonempty (PricedSpace ℚ ℝ) := ⟨supportPricedSpace ℚ ℝ⟩

private def location : Bool → ℝ
  | false => 0
  | true => 3

local instance : MetricSpace Bool := MetricSpace.induced location (by
  intro a b h
  cases a <;> cases b <;> simp_all [location]) inferInstance

private noncomputable abbrev prices := PricedSpace.twoSite ℚ finTwoEquiv.symm

private def rectangular : PartyTensor ℚ (Fin 2) where
  Index i := Fin (i.val + 2)
  entry x := 10 * (x 0).val + (x 1).val

example : rectangular.toMatrix (1 : Fin 2) (2 : Fin 3) = 12 := by
  change 10 * (1 : ℚ) + 2 = 12
  norm_num

example :
    let F := SpectralPoint.matrixRank ℚ
    let t := (1 : PartyTensor ℚ (Fin 3)).directSum 1
    F.pull (![0, 0, 1] : Fin 3 → Fin 2) t = 2 ∧ F.pull (fun _ : Fin 3 => 0) t = 1 := by
  let F := SpectralPoint.matrixRank ℚ
  let cut : Fin 3 → Fin 2 := ![0, 0, 1]
  have hadd := (SpectralPoint.matrixRank_pull_isAdditive_iff (K := ℚ) cut).mpr (by decide)
  constructor
  · calc (F.pull cut) ((1 : PartyTensor ℚ (Fin 3)).directSum 1) = F.pull cut 1 + F.pull cut 1 :=
           hadd 1 1
         _ = 2 := by rw [(F.pull cut).map_one]; norm_num
  · refine le_antisymm (F.toUpperFunctional.push_const_le 0 _)
      ((F.pull (fun _ : Fin 3 => 0)).toUpperFunctional.one_le (y := fun _ => Sum.inl ()) ?_)
    rw [directSum_entry_inl]
    exact one_ne_zero

example : prices.priceBits id (wire ℚ 4 false true) = (6 : ℝ) ∧
    prices.priceBits (fun _ : Bool => false) (wire ℚ 4 false true) = 0 ∧
    prices.priceBits finTwoEquiv (PartyTensor.unit ℚ (Fin 2) 0) = ⊥ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(PricedSpace.twoSite_hasExactWirePrices (K := ℚ) finTwoEquiv.symm).priceBits_wire
      id false true (by decide : 0 < 4)]
    change (↑(dist (0 : ℝ) 3 * Real.logb 2 4) : WithBot ℝ) = _
    have hlog : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    norm_num [Real.dist_eq, hlog]
  · simpa using (PricedSpace.twoSite_hasExactWirePrices (K := ℚ) finTwoEquiv.symm).priceBits_wire
      (fun _ : Bool => false) false true (by decide : 0 < 4)
  · exact (PricedSpace.priceBits_eq_bot_iff ..).mpr fun x => (x 0).elim0

example {K : Type} [Field K] (P : ∀ n, PricedSpace K (EuclideanSpace ℝ (Fin n)))
    (h : ∀ n, (P n).HasExactWirePrices) : Circuits.Arithmetic.Separation.TwoCases.FlatCase K :=
  fun n _ _ E => (h n).isPrice_dist.comp E

end PricedSpaces

end CslibFrontierTests.Vandermonde
