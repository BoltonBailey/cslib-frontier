/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding.Points
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Foundations.Data.Code.LocalListDecoding
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField

import CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding.HintDecode
import CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding.Internal
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Executable Reed–Muller Local Line List Decoding over `BinaryField w`

Implements the executable Reed–Muller local line list decoder (`Cslib.Complexity.bfLineListDecode`)
over `Cslib.BinaryField w`, proves its expected error bound over random advice points `z`
(`Cslib.Complexity.sum_card_filter_bfLineListDecode_ne_le`), and certifies uniform polynomial-time
computability (`Cslib.Complexity.computableInPolyTime_bfLineListDecode`).

## Main definitions

* `Cslib.Complexity.bfLineListDecode`: executable Reed–Muller local line list decoder over
  `BinaryField w`.

## Main results

* `Cslib.Complexity.sum_card_filter_bfLineListDecode_ne_le`: expected error bound over random
  advice points `z`.
* `Cslib.Complexity.computableInPolyTime_bfLineListDecode`: uniform polynomial-time certificate.

## References

* [R. Impagliazzo, A. Wigderson, *Randomness vs. Time: De-randomization under a Uniform
  Assumption*][ImpagliazzoWigderson2001]
* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR lemma*]
  [SudanTrevisanVadhan2001]
-/

public section

open Turing Turing.MultiTapeTM Finset Polynomial

namespace Cslib.Complexity

open Cslib Cslib.BitString Cslib.BinaryField Cslib.HardnessEncoding Cslib.Code
open Cslib.LinearAlgebra BinaryFieldDecoding.Internal

local notation "𝔅" => BinaryField.basis

/-- First nonzero coordinate entry of a vector of field elements, or `bfZero w`. -/
private def bfFirstNonzero (w : ℕ) (u : List (List Bool)) : List Bool :=
  (u.find? fun x => !bfIsZero w x).getD (bfZero w)

private theorem fieldOfBits_bfFirstNonzero {w m : ℕ} (hw : w ≠ 0) {u : List (List Bool)}
    (hu : u.length = m) :
    fieldOfBits (𝔅 hw) (bfFirstNonzero w u) =
      firstNonzero (fun i : Fin m => fieldOfBits (𝔅 hw) (u.getD i [])) := by
  set uf : Fin m → BinaryField w := fun i => fieldOfBits (𝔅 hw) (u.getD i [])
  unfold bfFirstNonzero
  cases hfind : u.find? fun x => !bfIsZero w x with
  | none =>
    have h0 : uf = 0 := funext fun i => by
      have hi : (i : ℕ) < u.length := hu.symm ▸ i.isLt
      have hnot := List.find?_eq_none.1 hfind (u[i.val]'hi) (List.getElem_mem hi)
      rw [Bool.not_eq_true', Bool.eq_false_iff, not_not, bfIsZero_eq_true_iff hw] at hnot
      simpa only [uf, Pi.zero_apply, List.getD_eq_getElem u [] hi] using hnot
    rw [Option.getD_none, fieldOfBits_bfZero hw, h0, firstNonzero, firstFlags_of_eq_zero rfl]
    simp
  | some x =>
    rw [Option.getD_some]
    obtain ⟨hx_nz, idx, hidx, hx_eq, hprev⟩ := List.find?_eq_some_iff_getElem.1 hfind
    have hidx_m : idx < m := hu ▸ hidx
    have hfl := firstFlags_eq_single_of_min_ne_zero (b := uf) (j := ⟨idx, hidx_m⟩)
      (by
        simp only [uf, List.getD_eq_getElem u [] hidx, hx_eq]
        exact (not_bfIsZero_eq_true_iff hw _).1 hx_nz)
      (fun i hi => by
        have hi_u : i.val < u.length := hu.symm ▸ i.isLt
        have hpi := hprev i.val hi
        rw [Bool.not_not, bfIsZero_eq_true_iff hw] at hpi
        simpa only [uf, List.getD_eq_getElem u [] hi_u] using hpi)
    simp only [firstNonzero, hfl, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, uf, List.getD_eq_getElem u [] hidx, hx_eq]

/-- **Executable Reed–Muller local line list decoder over `BinaryField w`**: queries `evalG` at
all `2 ^ w` points on the normalized line through `pt` and advice point `z`, and runs
`bfHintDecode` with hint `a` at `c = firstNonzero (z - pt)`. -/
def bfLineListDecode (tab : List (List (List Bool))) (w m d D : ℕ)
    (evalG : List (List Bool) → List Bool) (z : List (List Bool)) (a : List Bool)
    (pt : List (List Bool)) : List Bool :=
  let diff := (List.range m).map fun i => bfAdd w (z.getD i []) (pt.getD i [])
  let c := bfFirstNonzero w diff
  let cInv := fieldInv tab w c
  let v := diff.map fun x => fieldMul tab cInv x
  let wVals := (BitString.enumList w).map fun t =>
    evalG ((List.range m).map fun i => bfAdd w (pt.getD i []) (fieldMul tab t (v.getD i [])))
  bfHintDecode tab w d D wVals c a

private theorem fieldOfBits_bfLineListDecode_eq_bfHintDecode {w m d D : ℕ} (hw : 2 ≤ w)
    (p : (Fin m → BinaryField w) → BinaryField w) (evalG : List (List Bool) → List Bool)
    (hevalG_ext : ∀ xs ys : List (List Bool),
      listsToPoint m (by omega : w ≠ 0) xs = listsToPoint m (by omega) ys → evalG xs = evalG ys)
    (x z : Fin m → BinaryField w) :
    let hw0 : w ≠ 0 := by omega
    let c := firstNonzero (z - x)
    let v := c⁻¹ • (z - x)
    let wVals := (BitString.enumList w).map fun t =>
      evalG (pointToLists hw0 (x + fieldOfBits (𝔅 hw0) t • v))
    fieldOfBits (𝔅 hw0) (bfLineListDecode (fieldTable w) w m d D evalG
        (pointToLists hw0 z) (List.ofFn (BinaryField.equivBits hw0 (p z)))
        (pointToLists hw0 x)) =
      fieldOfBits (𝔅 hw0) (bfHintDecode (fieldTable w) w d D wVals
        (List.ofFn (BinaryField.equivBits hw0 c))
        (List.ofFn (BinaryField.equivBits hw0 (p (x + c • v))))) := by
  intro hw0 c v wVals
  set diff := (List.range m).map fun i =>
    bfAdd w ((pointToLists hw0 z).getD i []) ((pointToLists hw0 x).getD i [])
  have hpt (y : Fin m → BinaryField w) (i : Fin m) :
      fieldOfBits (𝔅 hw0) ((pointToLists hw0 y).getD i []) = y i :=
    congrFun (listsToPoint_pointToLists hw0 y) i
  have hc_eq : fieldOfBits (𝔅 hw0) (bfFirstNonzero w diff) = c := by
    rw [fieldOfBits_bfFirstNonzero (m := m) hw0 (by simp [diff])]
    congr 1
    funext i
    simp only [diff, List.getD_map_range _ [] i.isLt, fieldOfBits_bfAdd hw0, hpt,
      Pi.sub_apply, CharTwo.sub_eq_add]
  have hlen_c : (bfFirstNonzero w diff).length = w := by
    unfold bfFirstNonzero
    cases hfn : diff.find? fun u => !bfIsZero w u with
    | none => exact length_bfZero w
    | some u =>
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hfn)
      exact length_bfAdd w _ _
  have hc_word : bfFirstNonzero w diff = List.ofFn (BinaryField.equivBits hw0 c) :=
    hc_eq ▸ (fieldBits_fieldOfBits_of_length (𝔅 hw0) hlen_c).symm
  have hwVals_eq :
      ((BitString.enumList w).map fun t =>
        evalG ((List.range m).map fun i =>
          bfAdd w ((pointToLists hw0 x).getD i [])
            (fieldMul (fieldTable w) t
              ((diff.map fun u =>
                fieldMul (fieldTable w) (fieldInv (fieldTable w) w (bfFirstNonzero w diff)) u).getD
                i [])))) = wVals := by
    refine List.map_congr_left fun t _ => hevalG_ext _ _ (funext fun i => ?_)
    rw [listsToPoint_pointToLists hw0, listsToPoint, List.getD_map_range _ [] i.isLt,
      List.getD_eq_getElem (diff.map _) [] (by simp [diff, i.isLt]), List.getElem_map]
    simp only [diff, List.getElem_map, List.getElem_range, fieldOfBits_bfAdd hw0,
      fieldOfBits_fieldMul (isMulTable_fieldTable hw0),
      fieldOfBits_fieldInv hw (isMulTable_fieldTable hw0),
      hc_eq, hpt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, CharTwo.sub_eq_add, v]
  have hxcv : x + c • v = z := by simp only [c, v, firstNonzero_smul_inv_smul, add_sub_cancel]
  unfold bfLineListDecode
  dsimp only
  change fieldOfBits (𝔅 hw0) (bfHintDecode (fieldTable w) w d D _ (bfFirstNonzero w diff) _) = _
  rw [hwVals_eq, hc_word, hxcv]

/-- **Expected error of `bfLineListDecode` over random advice points `z`**: exact analogue of
`LocalListDecoding.sum_card_filter_bad_le_of_hint_bound` specialized to the executable decoder. -/
theorem sum_card_filter_bfLineListDecode_ne_le {w m d D : ℕ} (hw : 2 ≤ w) (hd : 1 ≤ d)
    (hn : 2 ^ w < #(Sudan.monomials d D)) (hDq : D < 2 ^ w)
    {p : (Fin m → BinaryField w) → BinaryField w} (hp : p ∈ reedMuller (BinaryField w) m d)
    (evalG : List (List Bool) → List Bool)
    (hevalG_ext : ∀ xs ys : List (List Bool),
      listsToPoint m (by omega : w ≠ 0) xs = listsToPoint m (by omega) ys → evalG xs = evalG ys) :
    let hw0 : w ≠ 0 := by omega
    let g : (Fin m → BinaryField w) → BinaryField w :=
      fun x => fieldOfBits (𝔅 hw0) (evalG (pointToLists hw0 x))
    (∑ z : Fin m → BinaryField w,
      #{x : Fin m → BinaryField w |
        fieldOfBits (𝔅 hw0) (bfLineListDecode (fieldTable w) w m d D evalG
          (pointToLists hw0 z) (List.ofFn (BinaryField.equivBits hw0 (p z)))
          (pointToLists hw0 x)) ≠ p x} : ℝ) ≤
      (2 ^ w : ℝ) ^ m +
        #{xu : (Fin m → BinaryField w) × (Fin m → BinaryField w) |
          xu.2 ≠ 0 ∧ (lineAgree {y | g y = p y} xu.1 xu.2 : ℝ) ≤ (D : ℝ)} +
        (2 ^ w : ℝ) ^ m * (((2 ^ w : ℝ) ^ m - 1) / ((2 ^ w : ℝ) - 1) * (D - d : ℕ)) := by
  classical
  have hw0 : w ≠ 0 := by omega
  let g (x : Fin m → BinaryField w) := fieldOfBits (𝔅 hw0) (evalG (pointToLists hw0 x))
  let lineVals (x v : Fin m → BinaryField w) := (BitString.enumList w).map fun t =>
    evalG (pointToLists hw0 (x + fieldOfBits (𝔅 hw0) t • v))
  have hbound := sum_card_filter_bad_le_of_hint_bound (B := D - d) {y | g y = p y}
    (fun x z => fieldOfBits (𝔅 hw0) (bfLineListDecode (fieldTable w) w m d D evalG
      (pointToLists hw0 z) (List.ofFn (BinaryField.equivBits hw0 (p z)))
      (pointToLists hw0 x)) ≠ p x)
    (fun x v => {τ | fieldOfBits (𝔅 hw0) (bfHintDecode (fieldTable w) w d D (lineVals x v)
      (List.ofFn (BinaryField.equivBits hw0 τ))
      (List.ofFn (BinaryField.equivBits hw0 (p (x + τ • v))))) ≠ p x})
    (fun x z _ hz => mem_filter.2 ⟨mem_univ _, by
      rwa [← fieldOfBits_bfLineListDecode_eq_bfHintDecode hw p evalG hevalG_ext x z]⟩)
    fun x v _ hv => by
      obtain ⟨P, hPdeg, hPeval⟩ := exists_natDegree_le_eval_eq_of_mem_reedMuller hp x v
      have hpx : p x = P.eval 0 := by rw [hPeval, zero_smul, add_zero]
      have heq_set : #{t : BinaryField w | P.eval t = fieldOfBits (𝔅 hw0) ((lineVals x v).getD
          (BitString.equivFin w (BinaryField.equivBits hw0 t)) [])} =
          lineAgree {y | g y = p y} x v :=
        congrArg Finset.card (Finset.ext fun t => by
          have hlt : (BitString.equivFin w (BinaryField.equivBits hw0 t) : ℕ) <
              (BitString.enumList w).length := by
            rw [BitString.length_enumList]
            exact Fin.isLt _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, lineVals]
          rw [List.getD_eq_getElem _ [] (by simp), List.getElem_map,
            ← List.getD_eq_getElem (BitString.enumList w) [] hlt,
            fieldOfBits_enumList_equivFin hw0 t, hPeval, eq_comm])
      simpa only [hPeval, hpx] using
        card_bfHintDecode_ne_le hw hd hn hDq _ hPdeg (heq_set.symm ▸ hv)
  simpa only [BinaryField.card hw0, Nat.cast_pow, Nat.cast_ofNat] using hbound

section PolyTime

open ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

@[local fun_prop]
private theorem computableInPolyTime_bfFirstNonzero {w : α → ℕ} {u : α → List (List Bool)}
    (hw : ComputableInPolyTime w input encUnary)
    (hu : ComputableInPolyTime u input (encList encBits)) :
    ComputableInPolyTime (fun x => bfFirstNonzero (w x) (u x)) input encBits := by
  polytime [bfFirstNonzero]

/-- **Executable Reed–Muller line list decoder is polynomial-time**, uniformly in any oracle
`evalG` certified jointly with the input, when `2 ^ w` is polynomially bounded. -/
theorem computableInPolyTime_bfLineListDecode {tab : α → List (List (List Bool))}
    {w m d D : α → ℕ} {evalG : α → List (List Bool) → List Bool}
    {z pt : α → List (List Bool)} {a : α → List Bool}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (h2w : PolyBounded (fun x => (input x).length) (fun x => 2 ^ w x))
    (hm : ComputableInPolyTime m input encUnary)
    (hd : ComputableInPolyTime d input encUnary)
    (hD : ComputableInPolyTime D input encUnary)
    (hevalG : ComputableInPolyTime (fun p : α × List (List Bool) => evalG p.1 p.2)
      (encInputPoint input) encBits)
    (hz : ComputableInPolyTime z input (encList encBits))
    (ha : ComputableInPolyTime a input encBits)
    (hpt : ComputableInPolyTime pt input (encList encBits)) :
    ComputableInPolyTime
      (fun x => bfLineListDecode (tab x) (w x) (m x) (d x) (D x) (evalG x) (z x) (a x) (pt x))
      input encBits := by
  unfold bfLineListDecode
  have _ := bitsEnumList_of_polyBounded hw h2w
  exact computableInPolyTime_bfHintDecode htab hw h2w hd hD (by polytime) (by polytime) ha

end PolyTime

end Cslib.Complexity
