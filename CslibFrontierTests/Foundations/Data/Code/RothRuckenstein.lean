/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Computability.PolyTime.FieldOps.RothRuckenstein
import CslibFrontier.Foundations.Data.Code.Sudan.Compute
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.ComputeDegree

/-!
# Tests: Roth–Ruckenstein root-finding and concatenated Sudan–Hadamard list decoding

Exercises `CslibFrontier.Foundations.Data.Code.RothRuckenstein` via ordinary `module` imports
(without `import all`) on concrete, non-vacuous instances:

1. **Characteristic-2 inseparable root multiplicity:** `Q = (Y - C (1 + X)) ^ 2` over `ZMod 2`
   verifies `natDegree_evalZeroPoly_stripX_shiftY_le`, inclusion of `[1, 1]`, exclusion of `[0, 1]`,
   and the `≤ 2` root-list bound.
2. **Multi-root recovery over `ZMod 5`:** `(Y - C (1 + 2 * X)) * (Y - C (3 + 4 * X))` recovers both
   `[1, 2]` and `[3, 4]`, excludes `[0, 0]`, and bounds frontier and root lengths by `2`.
3. **`k = 0` boundary:** verifies `[] ∈ rrRoots _ Y 0` and `(rrRoots _ 1 0).length = 0`.
4. **Sudan box interpolation + Roth–Ruckenstein with 1 error over `ZMod 5`:** exercises the sharp
   `A_X + d * (B_Y - 1)` root-containment threshold (`A_X = 3`, `B_Y = 2`, `d = 1`, 4 agreeing
   points out of 5) and recovers `[1, 2]` from `rrRoots`.
5. **Exact integer Parseval and Hadamard inner list bound on `BitString 2`:** checks the concrete
   2-bit bent function `β ↦ β 0 && β 1`.
6. **Non-vacuity of `mem_rsHadamardSudanRoots`:** instantiates the concatenated Reed–Solomon ∘
   Hadamard theorem on `GaloisField 2 8` (`w = 8`, `k_rs = 1`, `M = 2`).
7. **Executable `FieldOps` root-finding:** evaluates `Cslib.FieldOps.rrRoots` over `zmodBinOps`
   (`F_7`, `F_5`, `F_2`), instantiates `Lawful.eval_eq_zero_of_mem_rrRoots`,
   `Lawful.exists_mem_rrRoots_of_eval_eq_zero`, and `Lawful.mem_map_nodeEnum`, and shows each
   hypothesis (`hnodup`, `1 ≤ s`, `hQ`, `hfull`, primality) is needed on a concrete instance.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Data.Code.RothRuckenstein

open Cslib Cslib.BitString Cslib.Code.RothRuckenstein Finset Polynomial
open scoped Polynomial.Bivariate

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def enumZ2 : List (ZMod 2) := [0, 1]

private theorem enumZ2_nodup : enumZ2.Nodup := by decide

private theorem enumZ2_full : ∀ x : ZMod 2, x ∈ enumZ2 := by decide

private def enumZ5 : List (ZMod 5) := [0, 1, 2, 3, 4]

private theorem enumZ5_nodup : enumZ5.Nodup := by decide

private theorem enumZ5_full : ∀ x : ZMod 5, x ∈ enumZ5 := by decide

/-! ### 1. Characteristic-2 inseparable root multiplicity -/

example :
    let P : (ZMod 2)[X] := C 1 + X
    let Q : (ZMod 2)[X][Y] := (Y - C P) ^ 2
    ([1, 1] : List (ZMod 2)) ∈ rrRoots enumZ2 Q 2 ∧
    ([0, 1] : List (ZMod 2)) ∉ rrRoots enumZ2 Q 2 ∧
    (rrRoots enumZ2 Q 2).length ≤ 2 ∧
    (evalZeroPoly (stripX (shiftY Q 1))).natDegree ≤ (evalZeroPoly Q).rootMultiplicity 1 := by
  intro P Q
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hev := congrArg (fun R : (ZMod 2)[X][Y] => R.eval (P + 1)) h0
    simp [Q] at hev
  have hQ_deg : Q.natDegree ≤ 2 := by
    have hlin : (Y - C P : (ZMod 2)[X][Y]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    exact Polynomial.natDegree_pow_le.trans (by omega)
  have hq0_ne : evalZeroPoly Q ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (0 : ZMod 2)) h0
    rw [eval_evalZeroPoly, Polynomial.eval_zero] at hev
    simp [Q, P, Polynomial.evalEval] at hev
  have hpoly11 : polyOfCoeffs ([1, 1] : List (ZMod 2)) = P := by
    simp [P]
  have hpoly01 : polyOfCoeffs ([0, 1] : List (ZMod 2)) = X := by
    simp
  refine ⟨?_, ?_, ?_, (natDegree_evalZeroPoly_stripX_shiftY_le hq0_ne (β := 1)).2.2⟩
  · rw [mem_rrRoots_iff enumZ2_full hQ_ne]
    exact ⟨rfl, by simp [Q, hpoly11]⟩
  · rw [mem_rrRoots_iff enumZ2_full hQ_ne]
    rintro ⟨_, hev⟩
    rw [hpoly01] at hev
    have h0 := congrArg (Polynomial.eval (0 : ZMod 2)) hev
    simp [Q, P] at h0
  · exact (length_rrRoots_le enumZ2_nodup Q 2).trans hQ_deg

/-! ### 2. Multi-root recovery over `ZMod 5` -/

example :
    let P₁ : (ZMod 5)[X] := C 1 + C 2 * X
    let P₂ : (ZMod 5)[X] := C 3 + C 4 * X
    let Q : (ZMod 5)[X][Y] := (Y - C P₁) * (Y - C P₂)
    ([1, 2] : List (ZMod 5)) ∈ rrRoots enumZ5 Q 2 ∧
    ([3, 4] : List (ZMod 5)) ∈ rrRoots enumZ5 Q 2 ∧
    ([0, 0] : List (ZMod 5)) ∉ rrRoots enumZ5 Q 2 ∧
    (rrLevels enumZ5 Q 1).length ≤ 2 ∧
    (rrRoots enumZ5 Q 2).length ≤ 2 := by
  intro P₁ P₂ Q
  have hQ00 : (Q.eval 0).eval 0 ≠ 0 := by
    have hval : (Q.eval 0).eval 0 = (3 : ZMod 5) := by simp [Q, P₁, P₂]
    rw [hval]
    decide
  have hQ_ne : Q ≠ 0 := fun h0 => hQ00 (by simp [h0])
  have hQ_deg : Q.natDegree ≤ 2 := by
    have h1 : (Y - C P₁ : (ZMod 5)[X][Y]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have h2 : (Y - C P₂ : (ZMod 5)[X][Y]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hpoly12 : polyOfCoeffs ([1, 2] : List (ZMod 5)) = P₁ := by
    simp only [polyOfCoeffs_cons, polyOfCoeffs_nil, mul_zero, add_zero, P₁]
    ring
  have hpoly34 : polyOfCoeffs ([3, 4] : List (ZMod 5)) = P₂ := by
    simp only [polyOfCoeffs_cons, polyOfCoeffs_nil, mul_zero, add_zero, P₂]
    ring
  refine ⟨?_, ?_, ?_,
    (length_rrLevels_le enumZ5_nodup Q (le_refl 1)).trans hQ_deg,
    (length_rrRoots_le enumZ5_nodup Q 2).trans hQ_deg⟩
  · rw [mem_rrRoots_iff enumZ5_full hQ_ne]
    exact ⟨rfl, by simp [Q, hpoly12]⟩
  · rw [mem_rrRoots_iff enumZ5_full hQ_ne]
    exact ⟨rfl, by simp [Q, hpoly34]⟩
  · rw [mem_rrRoots_iff enumZ5_full hQ_ne]
    rintro ⟨_, hev⟩
    have h00 : polyOfCoeffs ([0, 0] : List (ZMod 5)) = 0 := by simp
    rw [h00] at hev
    exact hQ00 (by rw [hev, Polynomial.eval_zero])

/-! ### 3. `k = 0` boundary -/

example :
    ([] : List (ZMod 2)) ∈ rrRoots enumZ2 (Y : (ZMod 2)[X][Y]) 0 ∧
    (rrRoots enumZ2 (1 : (ZMod 2)[X][Y]) 0).length = 0 := by
  constructor
  · rw [mem_rrRoots_iff enumZ2_full Polynomial.X_ne_zero]
    exact ⟨rfl, by simp⟩
  · have hle := length_rrRoots_le enumZ2_nodup (1 : (ZMod 2)[X][Y]) 0
    simp only [Polynomial.natDegree_one] at hle
    exact Nat.eq_zero_of_le_zero hle

/-! ### 4. Rectangular Sudan box interpolation + Roth–Ruckenstein with 1 error over `ZMod 5` -/

example :
    let pts : List (ZMod 5 × ZMod 5) := [(0, 0), (1, 3), (2, 0), (3, 2), (4, 4)]
    let Q := sudanBoxInterpolant pts 3 2
    Q ≠ 0 ∧
    Q.natDegree < 2 ∧
    ([1, 2] : List (ZMod 5)) ∈ rrRoots enumZ5 Q 2 ∧
    (rrRoots enumZ5 Q 2).length < 2 := by
  intro pts Q
  have hQ_ne : Q ≠ 0 := sudanBoxInterpolant_ne_zero (by decide : pts.length < 3 * 2)
  have hQ_deg : Q.natDegree < 2 := natDegree_sudanBoxInterpolant_lt (by decide : 0 < 2)
  let P : (ZMod 5)[X] := C 1 + C 2 * X
  have hP_deg : P.natDegree ≤ 1 := by
    dsimp only [P]
    compute_degree!
  let good : Finset (ZMod 5) := {1, 2, 3, 4}
  have hgood : ∀ α ∈ good, (α, P.eval α) ∈ pts := by
    intro α hα
    simp only [good, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl <;>
      (simp only [pts, P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, List.mem_cons, List.not_mem_nil, or_false]; decide)
  have hcard : 3 + 1 * (2 - 1) ≤ #good := by decide
  have hQ_eval : Q.eval P = 0 := sudanBoxInterpolant_eval_eq_zero hP_deg hgood hcard
  have hpoly12 : polyOfCoeffs ([1, 2] : List (ZMod 5)) = P := by
    simp only [polyOfCoeffs_cons, polyOfCoeffs_nil, mul_zero, add_zero, P]
    ring
  refine ⟨hQ_ne, hQ_deg, ?_, (length_rrRoots_le enumZ5_nodup Q 2).trans_lt hQ_deg⟩
  rw [mem_rrRoots_iff enumZ5_full hQ_ne]
  exact ⟨rfl, by rw [hpoly12]; exact hQ_eval⟩

/-! ### 5. Exact integer Parseval and Hadamard inner list bound on `BitString 2` -/

example :
    let f : BitString 2 → Bool := fun β => β 0 && β 1
    hadamardAgreeCount f 0 = 3 ∧
    (∑ v : BitString 2, (2 * (hadamardAgreeCount f v : ℤ) - (2 ^ 2 : ℤ)) ^ 2 = 16) ∧
    #(Finset.univ.filter fun v : BitString 2 =>
      (2 + 1) * 2 ^ 2 ≤ 2 * 2 * hadamardAgreeCount f v) ≤ 4 := by
  intro f
  refine ⟨by decide, ?_, card_hadamardInnerList_le (M := 2) f⟩
  simpa using sum_sq_hadamardCorr_eq f

/-! ### 6. Non-vacuity of `mem_rsHadamardSudanRoots` on `GaloisField 2 8` -/

example :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (eBits : F ≃ BitString 8) (enumF : List F) (g : F → BitString 8 → Bool),
      let pts := rsHadamardInnerPoints eBits enumF 2 g
      let Q := sudanBoxInterpolant pts (2 ^ 8 / 4) (4 * 2 ^ 3)
      pts.length < (2 ^ 8 / 4) * (4 * 2 ^ 3) ∧
      Q ≠ 0 ∧
      Q.eval (0 : F[X]) = 0 ∧
      ([0] : List F) ∈ rrRoots enumF Q 1 ∧
      (rrRoots enumF Q 1).length < 4 * 2 ^ 3 := by
  classical
  let _ : Fintype (GaloisField 2 8) := Fintype.ofFinite _
  have hcardF : Fintype.card (GaloisField 2 8) = 2 ^ 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by decide)]
  have hcard : Fintype.card (GaloisField 2 8) = Fintype.card (BitString 8) := by
    rw [hcardF, BitString.card]
  let eBits : GaloisField 2 8 ≃ BitString 8 := Fintype.equivOfCardEq hcard
  let enumF : List (GaloisField 2 8) := Finset.univ.toList
  have hnodup : enumF.Nodup := Finset.nodup_toList _
  have hfull : ∀ β : GaloisField 2 8, β ∈ enumF := fun β =>
    Finset.mem_toList.mpr (Finset.mem_univ β)
  let g : GaloisField 2 8 → BitString 8 → Bool :=
    fun _ β => BitString.hadamardCode (eBits 0) β
  have hagree : (2 + 2) * (2 ^ 8) ^ 2 ≤
      2 * 2 * ∑ α : GaloisField 2 8,
        hadamardAgreeCount (g α) (eBits ((0 : (GaloisField 2 8)[X]).eval α)) := by
    have hcnt : ∀ α : GaloisField 2 8,
        hadamardAgreeCount (g α) (eBits ((0 : (GaloisField 2 8)[X]).eval α)) = 2 ^ 8 := fun α => by
      simp [hadamardAgreeCount, g, Fintype.card_bool, Fintype.card_fin]
    simp only [hcnt, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardF]
    omega
  have hres := mem_rsHadamardSudanRoots eBits hnodup hfull (k_rs := 1) (M := 2)
    (by decide : 16 * max 1 (1 - 1) * 2 ^ 4 ≤ 2 ^ 8) g
    (P := (0 : (GaloisField 2 8)[X])) (by simp) hagree
  refine ⟨GaloisField 2 8, inferInstance, inferInstance, inferInstance, eBits, enumF, g, ?_⟩
  simpa using hres

section SudanComputeTests

open Cslib.Code Finset Polynomial Polynomial.CoeffList

example :
    ∃ enumF : List (ZMod 5),
      enumF.Nodup ∧ (∀ a : ZMod 5, a ∈ enumF) ∧
        ([1, 1] : List (ZMod 5)) ∈
          RothRuckenstein.rrRootsCompute enumF ([[1, 1], [4]] : List (List (ZMod 5))) 2 := by
  let enumF : List (ZMod 5) := [0, 1, 2, 3, 4]
  have hnodup : enumF.Nodup := by decide
  have hfull : ∀ a : ZMod 5, a ∈ enumF := by decide
  let Q : List (List (ZMod 5)) := [[1, 1], [4]]
  have hQne : toBivPoly Q ≠ 0 := by
    intro h0
    have hc := congrArg (fun P : (ZMod 5)[X][Y] => (P.coeff 1).coeff 0) h0
    simp only [Q, toBivPoly, List.map_cons, List.map_nil, ofCoeffList_cons, ofCoeffList_nil,
      mul_zero, add_zero, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
      Polynomial.coeff_X_mul, Polynomial.coeff_C_zero, Polynomial.coeff_zero] at hc
    exact (by decide : (4 : ZMod 5) ≠ 0) hc
  have hroot : (toBivPoly Q).eval (RothRuckenstein.polyOfCoeffs ([1, 1] : List (ZMod 5))) = 0 := by
    simp only [Q, toBivPoly, List.map_cons, List.map_nil, ofCoeffList_cons, ofCoeffList_nil,
      RothRuckenstein.polyOfCoeffs_cons, RothRuckenstein.polyOfCoeffs_nil, mul_zero, add_zero,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, map_one]
    have h4 : (4 : ZMod 5) + 1 = 0 := by decide
    calc
      (1 : (ZMod 5)[X]) + X * 1 + (1 + X * 1) * C 4 = (1 + X) * C ((4 : ZMod 5) + 1) := by
        rw [map_add, map_one]
        ring
      _ = 0 := by rw [h4, map_zero, mul_zero]
  refine ⟨enumF, hnodup, hfull, ?_⟩
  rw [RothRuckenstein.rrRootsCompute_eq_rrRoots, RothRuckenstein.mem_rrRoots_iff hfull hQne]
  exact ⟨rfl, hroot⟩

example :
    let α : Fin 5 → ZMod 5 := fun i => (i.val : ZMod 5)
    let w : Fin 5 → ZMod 5 := fun i => if i.val < 3 then (i.val : ZMod 5) + 1 else 0
    let Q := toBivPoly (Sudan.interpolantCompute α w 1 2)
    Sudan.IsInterpolant α w 1 2 Q ∧
      Sudan.WeightedDegreeLE 1 2 Q ∧
      (∀ i, Q.evalEval (α i) (w i) = 0) ∧
      ∀ Q₀, Sudan.IsInterpolant α w 1 2 Q₀ → Q.natDegree ≤ Q₀.natDegree := by
  intro α w Q
  have hcard : 5 < #(Sudan.monomials 1 2) := by decide
  refine ⟨Sudan.isInterpolant_toBivPoly_interpolantCompute α w (by decide) hcard,
    Sudan.weightedDegreeLE_toBivPoly_interpolantCompute α w 1 2,
    Sudan.evalEval_toBivPoly_interpolantCompute α w 1 2,
    fun Q₀ hQ₀ => Sudan.natDegree_toBivPoly_interpolantCompute_le α w (by decide) hQ₀⟩

example :
    let enumF : List (ZMod 5) := [0, 1, 2, 3, 4]
    let α : Fin 5 → ZMod 5 := fun i => (i.val : ZMod 5)
    let c : Fin 5 → ZMod 5 := fun i => 1 + α i
    let w : Fin 5 → ZMod 5 := fun i => if i.val < 3 then c i else c i + 1
    let L := sudanDecodeCoeffs enumF α w 2 2
    ([1, 1] : List (ZMod 5)) ∈ L ∧
      (∀ cs ∈ L, CoeffList.IsTrimmed cs ∧ cs.length ≤ 2 ∧ (ofCoeffList cs).degree < 2 ∧
        2 < #{i : Fin 5 | (ofCoeffList cs).eval (α i) = w i}) ∧
      L.length * (2 - 1) ≤ 2 ∧
      (L.map ofCoeffList).toFinset = Cslib.Code.sudan α w 2 2 ∧
      c ∈ sudanDecodeEval enumF α w 2 2 := by
  intro enumF α c w L
  have hnodup : enumF.Nodup := by decide
  have hfull : ∀ a : ZMod 5, a ∈ enumF := by decide
  have hα : Function.Injective α := by decide
  have hlt : 2 * (2 - 1) * 5 < (2 + 1) * (2 + 2) := by decide
  have htrim : CoeffList.IsTrimmed ([1, 1] : List (ZMod 5)) :=
    CoeffList.isTrimmed_append_singleton [1] (by decide)
  have hev (i : Fin 5) : (ofCoeffList ([1, 1] : List (ZMod 5))).eval (α i) = 1 + α i := by
    simp [ofCoeffList_cons, ofCoeffList_nil]
  have hagree : 2 < #{i : Fin 5 | (ofCoeffList ([1, 1] : List (ZMod 5))).eval (α i) = w i} := by
    simp_rw [hev]
    decide
  have hc_rs : c ∈ Cslib.Code.reedSolomon α 2 := by
    have hc_eq : c = fun i => (C (1 : ZMod 5) + X).eval (α i) := funext fun i => by simp [c]
    rw [hc_eq]
    refine eval_mem_reedSolomon α (p := C (1 : ZMod 5) + X) ?_
    compute_degree!
  have hc_agree : 2 < #{i : Fin 5 | c i = w i} := by decide
  have hmem : ([1, 1] : List (ZMod 5)) ∈ L :=
    (mem_sudanDecodeCoeffs_iff_of_lt hfull hα (by decide) hlt [1, 1]).mpr
      ⟨htrim, by decide, hagree⟩
  exact ⟨hmem, fun _ hcs => sudanDecodeCoeffs_spec hcs,
    length_sudanDecodeCoeffs_mul_le hnodup α w 2 2,
    toFinset_map_sudanDecodeCoeffs_eq_sudan hfull hα (by decide),
    mem_sudanDecodeEval_of_mem_reedSolomon hfull hα (by decide) hlt hc_rs hc_agree⟩

example :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    let α : Fin 7 → ZMod 7 := fun i => (i.val : ZMod 7)
    let w : Fin 7 → ZMod 7 := fun i => if i.val < 3 then (i.val : ZMod 7) + 1 else 0
    let Q := toBivPoly (GuruswamiSudan.interpolantCompute α w 4 1 11)
    GuruswamiSudan.IsInterpolant α w 4 1 11 Q ∧
      Sudan.WeightedDegreeLE 1 11 Q ∧
      (∀ i, Polynomial.Bivariate.VanishesToOrder 4 (α i) (w i) Q) ∧
      ∀ Q₀, GuruswamiSudan.IsInterpolant α w 4 1 11 Q₀ → Q.natDegree ≤ Q₀.natDegree := by
  intro α w Q
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcard : 7 * (4 * (4 + 1) / 2) < #(Sudan.monomials 1 11) := by decide
  refine ⟨GuruswamiSudan.isInterpolant_toBivPoly_interpolantCompute α w (by decide) hcard,
    GuruswamiSudan.weightedDegreeLE_toBivPoly_interpolantCompute α w 4 1 11,
    GuruswamiSudan.vanishes_toBivPoly_interpolantCompute α w 4 1 11,
    fun Q₀ hQ₀ => GuruswamiSudan.natDegree_toBivPoly_interpolantCompute_le α w (by decide) hQ₀⟩

example :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    let enumF : List (ZMod 7) := [0, 1, 2, 3, 4, 5, 6]
    let α : Fin 7 → ZMod 7 := fun i => (i.val : ZMod 7)
    let c : Fin 7 → ZMod 7 := fun i => 1 + α i
    let w : Fin 7 → ZMod 7 := fun i => if i.val < 3 then c i else c i + 1
    let L := guruswamiSudanDecodeCoeffs enumF α w 4 2 11
    ([1, 1] : List (ZMod 7)) ∈ L ∧
      (∀ cs ∈ L, CoeffList.IsTrimmed cs ∧ cs.length ≤ 2 ∧ (ofCoeffList cs).degree < 2 ∧
        11 < 4 * #{i : Fin 7 | (ofCoeffList cs).eval (α i) = w i}) ∧
      L.length * (2 - 1) ≤ 11 ∧
      (L.map ofCoeffList).toFinset = Cslib.Code.guruswamiSudan α w 4 2 11 ∧
      c ∈ guruswamiSudanDecodeEval enumF α w 4 2 11 ∧
      ([1, 1] : List (ZMod 7)) ∈ L ∧
      c ∈ guruswamiSudanDecodeEval enumF α w 4 2 11 := by
  intro enumF α c w L
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hnodup : enumF.Nodup := by decide
  have hfull : ∀ a : ZMod 7, a ∈ enumF := by decide
  have hα : Function.Injective α := by decide
  have he : 7 * (2 - 1) < (7 - 4) ^ 2 := by decide
  have hlt : 7 * (2 - 1) * 4 * (4 + 1) < (11 + 1) * (11 + 2) := by decide
  have htrim : CoeffList.IsTrimmed ([1, 1] : List (ZMod 7)) :=
    CoeffList.isTrimmed_append_singleton [1] (by decide)
  have hev (i : Fin 7) : (ofCoeffList ([1, 1] : List (ZMod 7))).eval (α i) = 1 + α i := by
    simp [ofCoeffList_cons, ofCoeffList_nil]
  have hdist : hammingDist (fun i => (ofCoeffList ([1, 1] : List (ZMod 7))).eval (α i)) w ≤ 4 := by
    simp_rw [hev]
    decide
  have hagree_p :
      11 < 4 * #{i : Fin 7 | (ofCoeffList ([1, 1] : List (ZMod 7))).eval (α i) = w i} := by
    simp_rw [hev]
    decide
  have hc_rs : c ∈ Cslib.Code.reedSolomon α 2 := by
    have hc_eq : c = fun i => (C (1 : ZMod 7) + X).eval (α i) := funext fun i => by simp [c]
    rw [hc_eq]
    refine eval_mem_reedSolomon α (p := C (1 : ZMod 7) + X) ?_
    compute_degree!
  have hagree : 11 < 4 * #{i : Fin 7 | c i = w i} := by decide
  have hcdist : hammingDist c w ≤ 4 := by decide
  have hmem1 := (mem_guruswamiSudanDecodeCoeffs_johnson_iff hfull hα (by decide) he [1, 1]).mpr
    ⟨htrim, by decide, hdist⟩
  have hmem2 := (mem_guruswamiSudanDecodeCoeffs_iff_of_lt hfull hα (by decide) hlt [1, 1]).mpr
    ⟨htrim, by decide, hagree_p⟩
  have hc1 : c ∈ guruswamiSudanDecodeEval enumF α w 4 2 11 :=
    mem_guruswamiSudanDecodeEval_johnson_of_mem_reedSolomon hfull hα (by decide) he hc_rs hcdist
  have hc2 : c ∈ guruswamiSudanDecodeEval enumF α w 4 2 11 :=
    mem_guruswamiSudanDecodeEval_of_mem_reedSolomon hfull hα (by decide) hlt hc_rs hagree
  exact ⟨hmem1, fun _ hcs => guruswamiSudanDecodeCoeffs_spec hcs,
    length_guruswamiSudanDecodeCoeffs_mul_le hnodup α w 4 2 11,
    toFinset_map_guruswamiSudanDecodeCoeffs_eq_guruswamiSudan (w := w) hfull hα (by decide),
    hc1, hmem2, hc2⟩

example :
    let enumF : List (ZMod 5) := [0, 1, 2, 3, 4]
    let α : Fin 5 → ZMod 5 := fun i => (i.val : ZMod 5)
    let w : Fin 5 → ZMod 5 := fun _ => 0
    (∀ cs ∈ sudanDecodeCoeffs enumF α w 0 2, cs = [] ∧ 2 < #{i : Fin 5 | w i = 0}) ∧
      guruswamiSudanDecodeCoeffs enumF α w 0 2 0 = [] := by
  intro enumF α w
  have hnodup : enumF.Nodup := by decide
  constructor
  · intro cs hcs
    have hs := sudanDecodeCoeffs_spec hcs
    have hnil : cs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hs.2.1)
    subst hnil
    simp only [ofCoeffList_nil, Polynomial.eval_zero] at hs
    refine ⟨rfl, ?_⟩
    simpa [eq_comm] using hs.2.2.2
  · have hlen := length_guruswamiSudanDecodeCoeffs_mul_le hnodup α w 0 2 0
    exact List.eq_nil_of_length_eq_zero (by simpa using hlen)

end SudanComputeTests

/-! ### 7. Executable `FieldOps` Roth–Ruckenstein over `zmodBinOps` -/

section FieldOpsTests

open Cslib.FieldOps

-- Over `F_7`: `Y - (1 + 2X)` has the unique root `[1, 2]`, non-normalized coefficients agree,
-- `(Y - (1 + 2X))(Y - (3 + 4X))` has both roots, a repeated root is listed once, and a table
-- representing `0` yields `[]`.
example :
    (zmodBinOps 7).rrRoots (List.range 7) [[6, 5], [1]] 2 = [[1, 2]] ∧
    (zmodBinOps 7).rrRoots (List.range 7) [[13, 12], [8]] 2 = [[1, 2]] ∧
    (zmodBinOps 7).rrRoots (List.range 7) [[3, 3, 1], [3, 1], [1]] 2 = [[1, 2], [3, 4]] ∧
    (zmodBinOps 7).rrRoots (List.range 7) [[1, 4, 4], [5, 3], [1]] 2 = [[1, 2]] ∧
    (zmodBinOps 7).rrRoots (List.range 7) [[0, 7], [7, 0]] 2 = [] := by
  decide

-- Over `F_5`: `X(Y - (2 + 3X))(Y - (4 + X))` exercises initial `xVal = 1` stripping, the `k = 0`
-- boundary returns `[[]]` exactly for `Y`, and `p = 2` exercises characteristic 2.
example :
    (zmodBinOps 5).rrRoots (List.range 5) [[0, 3, 4, 3], [0, 4, 1], [0, 1]] 2 = [[2, 3], [4, 1]] ∧
    (zmodBinOps 5).rrRoots (List.range 5) [[1, 2], [3, 4]] 0 = [] ∧
    (zmodBinOps 5).rrRoots (List.range 5) [[0], [1]] 0 = [[]] ∧
    (zmodBinOps 2).rrRoots (List.range 2) [[1, 1], [1]] 2 = [[1, 1]] := by
  decide

-- Unconditional soundness and `nodeEnum` completeness on `Q = Y - (1 + 2X)` over `F_5`.
example :
    (bivariateOfCoeffs (Nat.cast : ℕ → ZMod 5) [[4, 3], [1]]).eval
      (ofCoeffList ([1, 2].map (Nat.cast : ℕ → ZMod 5))) = 0 ∧
    ∃ cs ∈ (zmodBinOps 5).rrRoots ((zmodBinOps 5).nodeEnum 5) [[4, 3], [1]] 2,
      cs.length = 2 ∧
        ofCoeffList (cs.map (Nat.cast : ℕ → ZMod 5)) =
          ofCoeffList ([1, 2].map (Nat.cast : ℕ → ZMod 5)) := by
  have hL := zmodBinOps_lawful (p := 5)
  have hQ : bivariateOfCoeffs (Nat.cast : ℕ → ZMod 5) [[4, 3], [1]] ≠ 0 := fun h0 => by
    have h1 : ((bivariateOfCoeffs (Nat.cast : ℕ → ZMod 5) [[4, 3], [1]]).coeff 1).coeff 0 = 0 := by
      rw [h0, coeff_zero, coeff_zero]
    rw [coeff_coeff_bivariateOfCoeffs (Nat.cast : ℕ → ZMod 5) 0 Nat.cast_zero] at h1
    revert h1
    decide
  obtain ⟨-, hdeg, heval⟩ := hL.eval_eq_zero_of_mem_rrRoots (enum := List.range 5)
    (Q := [[4, 3], [1]]) (k := 2) (cs := [1, 2]) (by decide)
  exact ⟨heval,
    hL.exists_mem_rrRoots_of_eval_eq_zero (hL.mem_map_nodeEnum (ZMod.card 5)) hQ hdeg heval⟩

-- Dropping `hnodup` from `Lawful.length_rrLevels_le`: the duplicated candidate list `[0, 0]` gives
-- two frontier nodes for `Q = Y`, whose `Y`-degree is at most `1`.
example : (bivariateOfCoeffs (Nat.cast : ℕ → ZMod 5) [[], [1]]).natDegree <
    ((zmodBinOps 5).rrLevels [0, 0] [[], [1]] 1).length :=
  (natDegree_bivariateOfCoeffs_le _ _).trans_lt (by decide)

-- Dropping `1 ≤ s` from `Lawful.length_rrLevels_le`: the constant `Q = 1` has `Y`-degree `0` but
-- a one-node frontier at `s = 0`.
example : (bivariateOfCoeffs (Nat.cast : ℕ → ZMod 5) [[1]]).natDegree <
    ((zmodBinOps 5).rrLevels (List.range 5) [[1]] 0).length :=
  (natDegree_bivariateOfCoeffs_le _ _).trans_lt (by decide)

-- Dropping `hQ` from `Lawful.mem_rrRoots_iff`: tables representing `0` (here `[[5]]` over `F_5`)
-- vanish at every `P` but return no roots; dropping `hfull`: the candidate list `[0]` misses the
-- root `[1, 2]` of `Y - (1 + 2X)`.
example :
    (zmodBinOps 5).rrRoots (List.range 5) [[5]] 1 = [] ∧
    (zmodBinOps 5).rrRoots [0] [[4, 3], [1]] 2 = [] := by
  decide

-- Dropping primality (`hLaw` / `hp_prime`): over `ZMod 4`, `Q = 2Y` doubles its frontier at every
-- level, so the frontier is not bounded by the `Y`-degree.
example : ((zmodBinOps 4).rrLevels (List.range 4) [[], [2]] 3).length = 8 := by
  decide

end FieldOpsTests

end CslibFrontierTests.Foundations.Data.Code.RothRuckenstein
