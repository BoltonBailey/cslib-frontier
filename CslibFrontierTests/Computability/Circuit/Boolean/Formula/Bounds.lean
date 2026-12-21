/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth, Nissan Hajaj, Swarat Chaudhuri.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth, Nissan Hajaj, Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Formula.B2Equivalence
import CslibFrontier.Computability.Circuit.Boolean.Formula.FormulaApproxDegree
import CslibFrontier.Computability.Circuit.Boolean.Formula.KRW
import CslibFrontier.Computability.Circuit.Boolean.Formula.ParityComposition
import CslibFrontier.Computability.Circuit.Boolean.Formula.TalAndreev
import CslibFrontier.Computability.Circuit.Boolean.PartialKarchmerWigderson
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import Mathlib.Tactic.NormNum

/-!
# Consolidated tests for `Circuit.Boolean.Formula` bounds and equivalences

Concrete boundary and non-vacuity witnesses covering:
* `B2Equivalence`: De Morgan/`B₂` round-trip, `XOR` balancing, and `0 ∈ FormulaPolyB2`;
* `FormulaApproxDegree`: 3-leaf De Morgan formula Fourier approximator and `n = 0, r = 0` boundary;
* `KRW`: surjectivity boundary, exact parity composition, iterated `majority 3`, `krwSlice` &
  `tableFn`;
* `ParityComposition`: partial-assignment projection and pure-`ℕ` Paterson–Zwick witness;
* `TalAndreev`: `Cslib.ForMathlib.Fin.prodGraph`, read-once macro-tree decomposition, and finite
  Andreev bound.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.Formula.Bounds

open scoped NNReal BigOperators Cslib.Circuits
open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Formula
open Cslib.Circuits.Boolean.SemiCircuit Cslib.BooleanFunction Cslib.Circuits.Formula.Hastad Finset
open Cslib.ForMathlib.Fin (prodGraph mem_prodGraph_iff card_inter_prodGraph)

/-! ### `B2Equivalence` -/

private def xorOp : (fullSignature 2 Bool).Op := FullOp.fn fun v => v 0 ^^ v 1

private theorem arity_xorOp : (fullSignature 2 Bool).Arity xorOp = 2 := rfl

private def xorFormula : Formula (fullSignature 2 Bool) 2 :=
  Formula.gate₂ (σ := fullSignature 2 Bool) xorOp arity_xorOp (.input 0) (.input 1)

example :
    let F : Formula Boolean.signature 2 := (Formula.input 0).and (Formula.input 1).not
    (b2OfDeMorgan F).eval fullInterpretation ![true, false] = true ∧
      (b2OfDeMorgan F).eval fullInterpretation ![true, true] = false ∧
      (b2OfDeMorgan F).leafSize = 2 ∧
      (b2ToDeMorgan (b2OfDeMorgan F)).depthWith binaryCost ≤ 2 ∧
      (b2ToDeMorgan xorFormula).eval interpretation ![true, false] = true ∧
      (b2ToDeMorgan xorFormula).eval interpretation ![true, true] = false ∧
      ∃ G : Formula (fullSignature 2 Bool) 2,
        (∀ x, G.eval fullInterpretation x = xorFormula.eval fullInterpretation x) ∧
        G.depthWith binaryB2Cost ≤ 4 := by
  intro F
  have hls : xorFormula.leafSize = 2 := by rw [xorFormula, leafSize_gate₂]; decide
  refine ⟨by rw [eval_b2OfDeMorgan]; decide, by rw [eval_b2OfDeMorgan]; decide,
    by rw [leafSize_b2OfDeMorgan]; decide,
    (depthWith_b2ToDeMorgan_le _).trans (by rw [depthWith_b2OfDeMorgan]; decide),
    by rw [eval_b2ToDeMorgan, xorFormula, eval_gate₂]; decide,
    by rw [eval_b2ToDeMorgan, xorFormula, eval_gate₂]; decide, ?_⟩
  obtain ⟨G, hG, hGd⟩ := exists_b2Formula_depthWith_le_four_mul_clog xorFormula
  exact ⟨G, hG, hGd.trans (by rw [hls]; decide)⟩

example :
    (0 : Language Bool) ∈ FormulaPolyB2 ∧
      (0 : Language Bool) ∈ FormulaPoly ∧
      (0 : Language Bool) ∈ NC 1 := by
  have h0 : (0 : Language Bool) ∈ FormulaPolyB2 := by
    rw [mem_FormulaPolyB2_iff_exists_formulas_size]
    refine ⟨fun _ => b2OfDeMorgan (Formula.const false),
      fun _ => 2, PolynomiallyBounded.const 2, fun _ => ⟨?_, fun _ => ?_⟩⟩
    · exact (size_b2OfDeMorgan_le _).trans (by simp)
    · rw [eval_b2OfDeMorgan, eval_const, Language.slice_zero]
  exact ⟨h0, FormulaPolyB2_eq_FormulaPoly ▸ h0, FormulaPolyB2_eq_NC_one ▸ h0⟩

/-! ### `FormulaApproxDegree` -/

example :
    let F : Formula Boolean.signature 3 :=
      (Formula.input 0).and ((Formula.input 1).or (Formula.input 2).not)
    let f : BooleanFunction 3 := F.eval Boolean.interpretation
    QueryComplexity.approxDegree (1 / 3) f ≤ 40 ∧
    (∃ p : BitString 3 → ℝ,
      (∀ S : Finset (Fin 3), 200 < S.card → BitString.fourierCoeff p S = 0) ∧
      ∀ x : BitString 3, |p x - BitString.bitVal ℝ (f x)| ≤ (1 / 5 : ℝ) * (16 / 25 : ℝ) ^ 2) ∧
    QueryComplexity.approxDegree (1 / 3) (fun _ : BitString 0 => false) ≤ 20 := by
  intro F f
  have hL : formulaSize f ≤ 3 := by
    have h := formulaSize_le (F := F) (f := f) fun _ => rfl
    simpa [F, Formula.leafSize_and, Formula.leafSize_or, Formula.leafSize_not] using h
  have hsqrt : Nat.sqrt (formulaSize f) ≤ 1 :=
    Nat.le_of_lt_succ (Nat.sqrt_lt'.2 (hL.trans_lt (by norm_num)))
  have hdeg := (approxDegree_le_formulaSize f 2).trans (by omega :
    20 * (2 * 2 + 1) * (Nat.sqrt (formulaSize f) + 1) ≤ 200)
  obtain ⟨p, hp_mem, hp_approx⟩ :=
    QueryComplexity.exists_mem_lowDegree_approxDegree
      (ε := (1 / 5 : ℝ≥0) * (16 / 25 : ℝ≥0) ^ 2) (f := f)
  have h0 := approxDegree_one_third_le_formulaSize (fun _ : BitString 0 => false)
  simp only [formulaSize_const, Nat.sqrt_zero] at h0
  refine ⟨(approxDegree_one_third_le_formulaSize f).trans (by omega),
    ⟨p, fun S hS =>
      BitString.fourierCoeff_eq_zero_of_mem_lowDegree (BitString.lowDegree_mono hdeg hp_mem) hS,
      fun x => ?_⟩, h0⟩
  have hcoe : (((1 / 5 : ℝ≥0) * (16 / 25 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) =
      (1 / 5 : ℝ) * (16 / 25 : ℝ) ^ 2 := by
    push_cast; rfl
  exact hcoe ▸ hp_approx x

/-! ### `KRW` -/

example :
    ¬ Function.Surjective (fun _ : BitString 2 => false) ∧
    (krwBlockSize 2, krwDepthParam 2) = (0, 0) ∧
    (krwBlockSize 4, krwDepthParam 4) = (1, 1) ∧
    (krwBlockSize 64, krwDepthParam 64) = (5, 1) ∧
    krwSlice 1 ![true] = false ∧
    krwSlice 4 ![true, false, true, false] = false ∧
    krwSlice 4 ![true, false, false, false] = true ∧
    tableFn 3 (tableOfFn (majority 3)) ![true, false, true] = true ∧
    16 ≤ formulaSize (iterBlockCompose (majority 3) 2) ∧
    4 ≤ formulaDepth (iterBlockCompose (majority 3) 2) := by
  refine ⟨fun h => by obtain ⟨_, hx⟩ := h true; exact Bool.noConfusion hx,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by simpa using pow_sq_le_formulaSize_iterBlockCompose_majority 1 2, ?_⟩
  have h := clog_pow_sq_le_formulaDepth_iterBlockCompose_majority 1 2
  have hc : Nat.clog 2 (((1 + 1) ^ 2) ^ 2) = 4 := by decide
  rwa [hc] at h

/-! ### `ParityComposition` -/

section ParityComposition

/-- Non-trivial partial assignment fixing one bit per block to `true` still projects `formulaSize`
and `formulaDepth` from `(f ⋄ parity 2) ∘ ρ.fill` to `f`. -/
example (f : BooleanFunction 2) :
    let ρ : PartialAssignment (Fin (2 * 2)) :=
      fun u => if (finProdFinEquiv.symm u).2 = 0 then some true else none
    formulaSize f ≤ formulaSize ((f ⋄ parity 2) ∘ ρ.fill) ∧
      formulaDepth f ≤ formulaDepth ((f ⋄ parity 2) ∘ ρ.fill) := by
  intro ρ
  have hfree : ∀ j : Fin 2, (ρ.free ∩ BitString.blockBits 2 j).Nonempty := fun j =>
    ⟨finProdFinEquiv (j, 1), mem_inter.mpr
      ⟨PartialAssignment.mem_free.mpr (by simp [ρ]),
        BitString.mem_blockBits.mpr (by simp)⟩⟩
  exact ⟨formulaSize_le_of_parityBlock_nonempty hfree,
    formulaDepth_le_of_parityBlock_nonempty hfree⟩

/-- Concrete pure-`ℕ` Paterson–Zwick (`Γ = 25 / 16`) size and depth composition at `m = 2`, `r = 2`,
including the non-vacuous `s = 3` (`k = 8`) instance (`214 > 180`, forcing
`formulaDepth (parity 2 ⋄ parity 8) ≥ 2`) and the `k < r` (`k = 0, 1`) and `2 ^ s < r` (`s = 0`)
boundaries. -/
example :
    (175 * formulaSize (parity 2) - 126) ^ 16 * 8 ^ 25 ≤
        (400 * formulaSize (parity 2 ⋄ parity 8)) ^ 16 * 2 ^ 25 ∧
      32 * Nat.clog 2 (formulaSize (parity 2)) + 25 * formulaDepth (parity (2 ^ 3)) ≤
        32 * formulaDepth (parity 2 ⋄ parity (2 ^ 3)) + 50 * Nat.clog 2 2 + 130 ∧
      (175 * formulaSize (parity 2) - 126) ^ 16 * 0 ^ 25 ≤
        (400 * formulaSize (parity 2 ⋄ parity 0)) ^ 16 * 2 ^ 25 ∧
      (175 * formulaSize (parity 2) - 126) ^ 16 * 1 ^ 25 ≤
        (400 * formulaSize (parity 2 ⋄ parity 1)) ^ 16 * 2 ^ 25 ∧
      32 * Nat.clog 2 (formulaSize (parity 2)) + 25 * formulaDepth (parity (2 ^ 0)) ≤
        32 * formulaDepth (parity 2 ⋄ parity (2 ^ 0)) + 50 * Nat.clog 2 2 + 130 := by
  have hsurj : Function.Surjective (parity 2) := by
    rintro (_ | _)
    · exact ⟨![false, false], by decide⟩
    · exact ⟨![true, false], by decide⟩
  exact ⟨formulaSize_sub_pow_sixteen_mul_pow_le_blockCompose_parity (by decide) (parity 2),
    pz_depth_le_blockCompose_parity_two_pow (by decide) hsurj,
    formulaSize_sub_pow_sixteen_mul_pow_le_blockCompose_parity (k := 0) (by decide) (parity 2),
    formulaSize_sub_pow_sixteen_mul_pow_le_blockCompose_parity (k := 1) (by decide) (parity 2),
    pz_depth_le_blockCompose_parity_two_pow (by decide) hsurj⟩

end ParityComposition

/-! ### `TalAndreev` -/

example :
    let t : Fin 2 → Fin 3 := ![1, 2]
    let u : Fin 2 → Fin 3 := ![1, 0]
    let F : DMFormula 3 := .and (.lit 0 false) (.or (.lit 1 false) (.lit 2 true))
    finProdFinEquiv ((0 : Fin 2), (1 : Fin 3)) ∈ prodGraph t ∧
    finProdFinEquiv ((0 : Fin 2), (0 : Fin 3)) ∉ prodGraph t ∧
    #(prodGraph t ∩ prodGraph u) = 1 ∧
    (∃ (K : ℕ) (T : PosFormula K) (comp : Fin K → DMFormula 3),
      T.IsReadOnce ∧ (∀ i : Fin K, (comp i).leafSize ≤ 2) ∧
      (∀ x : BitString 3, T.eval (fun i => (comp i).eval x) = F.eval x) ∧ K ≤ 10) ∧
    1 ≤ formulaSize (andreev 4 12800) := by
  intro t u F
  refine ⟨by rw [mem_prodGraph_iff]; simp [t], by rw [mem_prodGraph_iff]; simp [t],
    by rw [card_inter_prodGraph]; decide, ?_, ?_⟩
  · obtain ⟨K, T, comp, hro, hsz, hev, hK⟩ :=
      exists_readOnce_macroTree_of_leafSize (s := 1) le_rfl F
    refine ⟨K, T, comp, hro, hsz, hev, ?_⟩
    simp only [F, DMFormula.leafSize_and, DMFormula.leafSize_or, DMFormula.leafSize_lit] at hK
    omega
  · have h := andreev_mul_le_formulaSize (b := 4) (m := 12800) (s := 1) (by decide)
      (by
        have hsq : Nat.sqrt 2 = 1 :=
          le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.2 (by decide))) (Nat.le_sqrt.2 (by decide))
        rw [show 2 * 1 = 2 by rfl, hsq]
        norm_num)
    norm_num at h
    omega

/-! ### Canonical `ℕ∞` infima, contradictory partial relations, and `.toNat` bridges -/

/-- Canonical `ℕ∞` boundary checks:
1. Overlapping sets `X ∩ Y ≠ ∅` evaluate to `⊤` under both `sepFormulaDepth` and `sepFormulaSize`
   (and agree with `Protocol.ecomplexity DiffersAt X Y = ⊤`).
2. `partialFormulaDepth` and `partialFormulaSize` agree with `formulaDepth` and `formulaSize` on
   total functions, and `natCast_formulaSize` / `natCast_b2FormulaSize` agree with
   `Formula.minLeafSize`. -/
example :
    let X : Set (BitString 1) := {![false]}
    let Y : Set (BitString 1) := {![false]}
    sepFormulaDepth X Y = ⊤ ∧
    sepFormulaSize X Y = ⊤ ∧
    sepFormulaDepth X Y =
      Cslib.Communication.Protocol.ecomplexity Cslib.Communication.DiffersAt X Y ∧
    (formulaSize (parity 2) : ℕ∞) = Formula.minLeafSize Boolean.interpretation (parity 2) ∧
    (b2FormulaSize (parity 2) : ℕ∞) = Formula.minLeafSize (fullInterpretation (k := 2)) (parity 2) ∧
    partialFormulaSize (fun x => some (parity 2 x)) = formulaSize (parity 2) ∧
    partialFormulaDepth (fun x => some (parity 2 x)) = formulaDepth (parity 2) := by
  intro X Y
  have hoverlap : ¬ Disjoint X Y := fun h =>
    Set.disjoint_left.1 h (Set.mem_singleton (![false] : BitString 1))
      (Set.mem_singleton (![false] : BitString 1))
  exact ⟨sepFormulaDepth_eq_top_iff.2 hoverlap, sepFormulaSize_eq_top_iff.2 hoverlap,
    sepFormulaDepth_eq_ecomplexity X Y, natCast_formulaSize (parity 2),
    natCast_b2FormulaSize (parity 2), partialFormulaSize_some (parity 2),
    partialFormulaDepth_some (parity 2)⟩

end CslibFrontierTests.Computability.Circuit.Boolean.Formula.Bounds
