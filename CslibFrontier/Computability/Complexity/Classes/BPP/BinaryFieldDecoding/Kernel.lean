/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField

import CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding.Internal
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Complexity.HardnessEncoding.Program
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.ZipSum
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
import CslibFrontier.Foundations.LinearAlgebra.KernelVector
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Coordinate Gaussian Elimination over `BinaryField w`

Implements branch-free Gaussian elimination (`Cslib.Complexity.bfKernelVec`) over
`Cslib.BinaryField w` using `Cslib.BinaryField.fieldTable w`, computing a nonzero kernel vector
whenever the homogeneous linear system has nontrivial kernel, certified in polynomial time.

## Main definitions

* `Cslib.Complexity.bfKernelVec`: polynomial-time kernel vector finder over `BinaryField w`.

## Main results

* `Cslib.Complexity.bfKernelVec_spec`: kernel soundness, coordinate widths, and nonzeroness.
* `Cslib.Complexity.computableInPolyTime_bfKernelVec`: uniform polynomial-time computability.

## References

* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR lemma*]
  [SudanTrevisanVadhan2001]
-/

public section

open Turing Turing.MultiTapeTM Finset Matrix

namespace Cslib.Complexity

open Cslib Cslib.BitString Cslib.BinaryField Cslib.HardnessEncoding Cslib.LinearAlgebra
open BinaryFieldDecoding.Internal

local notation "𝔅" => BinaryField.basis

/-- Unit word `1` of width `w` (for `w ≥ 1`). -/
private def bfOne (w : ℕ) : List Bool := (true :: List.replicate w false).take w

/-- Dot product of two coordinate vectors of field elements. -/
private def bfDot (tab : List (List (List Bool))) (w : ℕ) (u v : List (List Bool)) :
    List Bool :=
  BitString.listXor w ((u.zip v).map fun p => fieldMul tab p.1 p.2)

/-- One row-elimination step on a coordinate basis `basis` over `BinaryField w`. -/
private def bfKernelStep (tab : List (List (List Bool))) (w n : ℕ)
    (basis : List (List (List Bool))) (a : List (List Bool)) : List (List (List Bool)) :=
  let rowVals := basis.map (bfDot tab w a)
  ((List.range n).find? fun i => !bfIsZero w (rowVals.getD i [])).elim basis fun j =>
    let piv := basis.getD j []
    let betaInv := fieldInv tab w (rowVals.getD j [])
    (List.range n).map fun i =>
      let coeff := fieldMul tab (rowVals.getD i []) betaInv
      let vi := basis.getD i []
      (List.range n).map fun col =>
        bfAdd w (vi.getD col []) (fieldMul tab coeff (piv.getD col []))

/-- Standard unit basis of `n` vectors of length `n` over `BinaryField w`. -/
private def bfIdentityBasis (w n : ℕ) : List (List (List Bool)) :=
  (List.range n).map fun i => (List.range n).map fun j => if i = j then bfOne w else bfZero w

/-- Process all rows of a homogeneous linear system to obtain a spanning kernel basis. -/
private def bfKernelBasis (tab : List (List (List Bool))) (w n : ℕ)
    (rows : List (List (List Bool))) : List (List (List Bool)) :=
  rows.foldl (bfKernelStep tab w n) (bfIdentityBasis w n)

/-- **Executable kernel vector finder over `BinaryField w`**: returns the first nonzero vector in
the Gaussian-eliminated kernel basis, or the zero vector of length `n` if the kernel is trivial. -/
def bfKernelVec (tab : List (List (List Bool))) (w n : ℕ)
    (rows : List (List (List Bool))) : List (List Bool) :=
  ((bfKernelBasis tab w n rows).find? fun v => !v.all (bfIsZero w)).getD
    (List.replicate n (bfZero w))

private def BasisShape (w n : ℕ) (B : List (List (List Bool))) : Prop :=
  B.length = n ∧ ∀ v ∈ B, v.length = n ∧ ∀ x ∈ v, x.length = w

private theorem basisShape_bfIdentityBasis (w n : ℕ) : BasisShape w n (bfIdentityBasis w n) := by
  refine ⟨by simp [bfIdentityBasis], fun v hv => ?_⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hv
  refine ⟨by simp, fun x hx => ?_⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
  split_ifs <;> simp [bfOne, length_bfZero]

private theorem basisShape_bfKernelStep {tab : List (List (List Bool))} {w n : ℕ}
    {B : List (List (List Bool))} (hB : BasisShape w n B) (a : List (List Bool)) :
    BasisShape w n (bfKernelStep tab w n B a) := by
  unfold bfKernelStep
  dsimp only
  cases ((List.range n).find? fun i => !bfIsZero w ((B.map (bfDot tab w a)).getD i [])) with
  | none => exact hB
  | some j =>
    refine ⟨by simp, fun v hv => ?_⟩
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hv
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    exact length_bfAdd w _ _

private theorem basisShape_bfKernelBasis (tab : List (List (List Bool))) (w n : ℕ)
    (rows : List (List (List Bool))) : BasisShape w n (bfKernelBasis tab w n rows) :=
  List.foldlRecOn rows (bfKernelStep tab w n) (basisShape_bfIdentityBasis w n)
    fun _ hB a _ => basisShape_bfKernelStep hB a

private noncomputable def basisOfLists {w : ℕ} (hw : w ≠ 0) (n : ℕ)
    (B : List (List (List Bool))) : Fin n → Fin n → BinaryField w :=
  fun i col => fieldOfBits (𝔅 hw) ((B.getD i []).getD col [])

private theorem fieldOfBits_bfOne {w : ℕ} (hw : w ≠ 0) : fieldOfBits (𝔅 hw) (bfOne w) = 1 := by
  rw [← fieldOfBits_one hw, fieldOfBits_basis, fieldOfBits_basis]
  congr 1
  funext ⟨j, hj⟩
  cases j with
  | zero => simp [bfOne, List.getD_eq_getElem?_getD, Nat.pos_of_ne_zero hw]
  | succ m => simp [bfOne, List.getD_eq_getElem?_getD, hj]

private theorem basisOfLists_bfIdentityBasis {w : ℕ} (hw : w ≠ 0) (n : ℕ) :
    basisOfLists hw n (bfIdentityBasis w n) = fun i => Pi.single i 1 := by
  funext i col
  simp only [basisOfLists, bfIdentityBasis, List.getD_map_range _ [] i.isLt,
    List.getD_map_range _ [] col.isLt, Pi.single_apply]
  by_cases h : col = i
  · subst h
    simp [fieldOfBits_bfOne hw]
  · simp [h, Fin.val_ne_of_ne (Ne.symm h), fieldOfBits_bfZero hw]

private theorem basisOfLists_bfKernelStep {w n : ℕ} (hw : 2 ≤ w) {a : List (List Bool)}
    (ha : a.length = n) {B : List (List (List Bool))} (hB : BasisShape w n B) :
    basisOfLists (by omega : w ≠ 0) n (bfKernelStep (fieldTable w) w n B a) =
      kernelStep (fun col : Fin n => fieldOfBits (𝔅 (by omega)) (a.getD col []))
        (basisOfLists (by omega) n B) := by
  have hw0 : w ≠ 0 := by omega
  set af : Fin n → BinaryField w := fun col => fieldOfBits (𝔅 hw0) (a.getD col [])
  set Nf : Fin n → Fin n → BinaryField w := basisOfLists hw0 n B
  have hrow (i : Fin n) :
      fieldOfBits (𝔅 hw0) ((B.map (bfDot (fieldTable w) w a)).getD i []) =
        rowValues af Nf i := by
    have hi : (i : ℕ) < B.length := hB.1.symm ▸ i.isLt
    have hvi : (B.getD i []).length = n := by
      rw [List.getD_eq_getElem B [] hi]
      exact (hB.2 _ (List.getElem_mem hi)).1
    rw [List.getD_eq_getElem _ [] (by simpa using hi), List.getElem_map,
      ← List.getD_eq_getElem B [] hi, bfDot, fieldOfBits_listXor, List.map_map,
      List.sum_map_zip_eq_sum_fin [] [] ha hvi]
    exact Finset.sum_congr rfl fun _ _ => fieldOfBits_fieldMul (isMulTable_fieldTable hw0) _ _
  unfold bfKernelStep
  dsimp only
  cases hfind : ((List.range n).find? fun i =>
      !bfIsZero w ((B.map (bfDot (fieldTable w) w a)).getD i [])) with
  | none =>
    have hall0 : rowValues af Nf = 0 := funext fun i => by
      have hnot := List.find?_eq_none.1 hfind i.val (List.mem_range.2 i.isLt)
      rw [Bool.not_eq_true', Bool.eq_false_iff, not_not, bfIsZero_eq_true_iff hw0] at hnot
      exact (hrow i).symm.trans hnot
    funext i col
    simp only [Option.elim_none, kernelStep, pivotVec, hall0, firstFlags_of_eq_zero rfl,
      Pi.zero_apply, zero_smul, Finset.sum_const_zero, dotProduct_zero, div_zero, sub_zero, Nf]
  | some j =>
    obtain ⟨hj_ok, idx, _, hidx_eq, hprev⟩ := List.find?_eq_some_iff_getElem.1 hfind
    have hj_lt : j < n := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
    have hj_idx : idx = j := by simpa [List.getElem_range] using hidx_eq
    have hflags : firstFlags (rowValues af Nf) = Pi.single ⟨j, hj_lt⟩ 1 :=
      firstFlags_eq_single_of_min_ne_zero
        (hrow ⟨j, hj_lt⟩ ▸ (not_bfIsZero_eq_true_iff hw0 _).1 hj_ok) fun i hi => by
          have hpi := hprev i.val (hj_idx.symm ▸ hi)
          rw [List.getElem_range, Bool.not_not, bfIsZero_eq_true_iff hw0] at hpi
          exact (hrow i).symm.trans hpi
    have hpiv : pivotVec af Nf = Nf ⟨j, hj_lt⟩ := by simp [pivotVec, hflags, Pi.single_apply]
    funext i col
    simp only [Option.elim_some, basisOfLists, List.getD_map_range _ [] i.isLt,
      List.getD_map_range _ [] col.isLt, fieldOfBits_bfAdd hw0,
      fieldOfBits_fieldMul (isMulTable_fieldTable hw0),
      fieldOfBits_fieldInv hw (isMulTable_fieldTable hw0), hrow i, kernelStep, hpiv,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, CharTwo.sub_eq_add]
    exact congrArg (fun x => Nf i col + rowValues af Nf i * x⁻¹ * Nf ⟨j, hj_lt⟩ col)
      (hrow ⟨j, hj_lt⟩)

private theorem basisOfLists_bfKernelBasis {w n : ℕ} (hw : 2 ≤ w) {rows : List (List (List Bool))}
    (hrows : ∀ a ∈ rows, a.length = n) :
    let hw0 : w ≠ 0 := by omega
    basisOfLists hw0 n (bfKernelBasis (fieldTable w) w n rows) =
      kernelBasis (fun (r : Fin rows.length) (col : Fin n) =>
        fieldOfBits (𝔅 hw0) ((rows[r.val]'r.isLt).getD col [])) := by
  have hw0 : w ≠ 0 := by omega
  let A : Matrix (Fin rows.length) (Fin n) (BinaryField w) :=
    fun r col => fieldOfBits (𝔅 hw0) ((rows[r.val]'r.isLt).getD col [])
  have hfold : ∀ (k : ℕ) (hk : k ≤ rows.length),
      basisOfLists hw0 n ((rows.take k).foldl (bfKernelStep (fieldTable w) w n)
        (bfIdentityBasis w n)) = kernelBasisUpTo A k := by
    intro k
    induction k with
    | zero => exact fun _ => basisOfLists_bfIdentityBasis hw0 n
    | succ k ih =>
      intro hk
      have hklt : k < rows.length := by omega
      have hsh : BasisShape w n ((rows.take k).foldl (bfKernelStep (fieldTable w) w n)
          (bfIdentityBasis w n)) := basisShape_bfKernelBasis _ _ _ _
      rw [List.take_succ_eq_append_getElem hklt, List.foldl_append, List.foldl_cons,
        List.foldl_nil, kernelBasisUpTo, dite_eq_left hklt,
        basisOfLists_bfKernelStep hw (hrows _ (List.getElem_mem hklt)) hsh, ih (by omega)]
  simpa only [bfKernelBasis, List.take_length, kernelBasis] using hfold rows.length le_rfl

/-- **Soundness and nonzeroness of `bfKernelVec`**: for any matrix `rows` of `n`-element rows over
`BinaryField w` (`w ≥ 2`), `bfKernelVec` computes a vector of length `n` in the kernel of `rows`,
and is nonzero whenever the kernel is nontrivial. -/
theorem bfKernelVec_spec {w n : ℕ} (hw : 2 ≤ w) {rows : List (List (List Bool))}
    (hrows : ∀ a ∈ rows, a.length = n) :
    let v := bfKernelVec (fieldTable w) w n rows
    let vf : Fin n → BinaryField w := fun col => fieldOfBits (𝔅 (by omega : w ≠ 0)) (v.getD col [])
    v.length = n ∧
    (∀ x ∈ v, x.length = w) ∧
    (∀ a ∈ rows, (fun col : Fin n => fieldOfBits (𝔅 (by omega)) (a.getD col [])) ⬝ᵥ vf = 0) ∧
    ((∃ u : Fin n → BinaryField w, u ≠ 0 ∧
        ∀ a ∈ rows, (fun col : Fin n => fieldOfBits (𝔅 (by omega)) (a.getD col [])) ⬝ᵥ u = 0) →
      vf ≠ 0) := by
  have hw0 : w ≠ 0 := by omega
  let A : Matrix (Fin rows.length) (Fin n) (BinaryField w) :=
    fun r col => fieldOfBits (𝔅 hw0) ((rows[r.val]'r.isLt).getD col [])
  have hbasis_eq : basisOfLists hw0 n (bfKernelBasis (fieldTable w) w n rows) = kernelBasis A :=
    basisOfLists_bfKernelBasis hw hrows
  have hshape := basisShape_bfKernelBasis (fieldTable w) w n rows
  set B := bfKernelBasis (fieldTable w) w n rows with hB_def
  dsimp only [bfKernelVec]
  rw [← hB_def]
  cases hfind : B.find? fun v => !v.all (bfIsZero w) with
  | none =>
    have hall0 : ∀ i : Fin n, basisOfLists hw0 n B i = 0 := fun i => by
      have hi : i.val < B.length := hshape.1.symm ▸ i.isLt
      have hnot := List.find?_eq_none.1 hfind (B[i.val]'hi) (List.getElem_mem hi)
      rw [Bool.not_eq_true', Bool.eq_false_iff, not_not] at hnot
      have h0 := (all_bfIsZero_iff_vec_eq_zero hw0 (hshape.2 _ (List.getElem_mem hi)).1).1 hnot
      funext col
      simpa only [basisOfLists, List.getD_eq_getElem B [] hi] using congrFun h0 col
    refine ⟨by simp, fun x hx => by rw [(List.mem_replicate.1 hx).2, length_bfZero],
      fun _ _ => by simp [fieldOfBits_bfZero hw0], fun ⟨u, hu0, huA⟩ => ?_⟩
    have hAu : A.mulVec u = 0 := funext fun r => huA _ (List.getElem_mem r.isLt)
    have hkv := kernelVec_ne_zero A ⟨u, hu0, hAu⟩
    exact absurd (by simp [kernelVec, hbasis_eq ▸ hall0]) hkv
  | some v =>
    obtain ⟨hv_len, hv_bits⟩ := hshape.2 v (List.mem_of_find?_eq_some hfind)
    obtain ⟨i, hi, hv_eq⟩ := List.mem_iff_getElem.1 (List.mem_of_find?_eq_some hfind)
    have hveq : (fun col : Fin n => fieldOfBits (𝔅 hw0) (v.getD col [])) =
        basisOfLists hw0 n B ⟨i, hshape.1 ▸ hi⟩ := funext fun col => by
      simp only [basisOfLists, List.getD_eq_getElem B [] hi, hv_eq]
    refine ⟨hv_len, hv_bits, fun a ha => ?_, fun _ => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 ha
      rw [Option.getD_some, hveq, hbasis_eq]
      exact congrFun (mulVec_kernelBasis A ⟨i, hshape.1 ▸ hi⟩) ⟨r, hr⟩
    · have hv_ok := List.find?_some hfind
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        all_bfIsZero_iff_vec_eq_zero hw0 hv_len] at hv_ok
      simpa only [Option.getD_some] using hv_ok

section PolyTime

open ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

private theorem length_encTable_of_basisShape {w n : ℕ} {B : List (List (List Bool))}
    (hB : BasisShape w n B) :
    (encTable B).length ≤ n * (2 * (n * (2 * w + 1)) + 1) := by
  refine (length_encList_le (encList encBits) B (b := n * (2 * w + 1)) fun v hv => ?_).trans
    (Nat.mul_le_mul_right _ hB.1.le)
  have hvB := hB.2 v hv
  exact (length_encList_le encBits v (b := w) fun u hu => by
    simpa only [encBits_apply] using (hvB.2 u hu).le).trans (Nat.mul_le_mul_right _ hvB.1.le)

/-- Parameters for the Gaussian elimination kernel fold: multiplication table, field width,
and ambient dimension. -/
private structure KernelPar where
  tab : List (List (List Bool))
  width : ℕ
  dim : ℕ

private enc_structure encKernelPar : KernelPar where
  tab : encTable,
  width : encUnary,
  dim : encUnary

@[local fun_prop]
private theorem computableInPolyTime_bfKernelBasis {tab : α → List (List (List Bool))}
    {w n : α → ℕ} {rows : α → List (List (List Bool))}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hrows : ComputableInPolyTime rows input encTable) :
    ComputableInPolyTime (fun x => bfKernelBasis (tab x) (w x) (n x) (rows x)) input encTable := by
  unfold bfKernelBasis
  have hstep : ComputableInPolyTime
      (fun q : (KernelPar × List (List (List Bool))) × List (List Bool) =>
        bfKernelStep q.1.1.tab q.1.1.width q.1.1.dim q.1.2 q.2)
      (encProd (encProd encKernelPar encTable) (encList encBits)) encTable := by
    unfold bfKernelStep
    exact optionElimWithInput (encB := encUnary)
      (by polytime [bfDot]) (by polytime) (by polytime [bfDot])
  exact (foldlWith_spec (encA := encList encBits) (encL := encTable)
    (par := fun x => KernelPar.mk (tab x) (w x) (n x)) (list := rows)
    (init := fun x => bfIdentityBasis (w x) (n x))
    (step := fun p basis a => bfKernelStep p.tab p.width p.dim basis a)
    (by fun_prop) hrows (by polytime [bfIdentityBasis, bfOne]) hstep
    (fun x _ state => BasisShape (w x) (n x) state)
    (fun x => basisShape_bfIdentityBasis (w x) (n x))
    (fun _ _ _ _ _ h => basisShape_bfKernelStep h _)
    (size := fun x => n x * (2 * (n x * (2 * w x + 1)) + 1)) (by growth_poly)
    (fun _ _ _ _ h => length_encTable_of_basisShape h)).1

/-- Kernel vector finder is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bfKernelVec {tab : α → List (List (List Bool))} {w n : α → ℕ}
    {rows : α → List (List (List Bool))}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hrows : ComputableInPolyTime rows input encTable) :
    ComputableInPolyTime (fun x => bfKernelVec (tab x) (w x) (n x) (rows x))
      input (encList encBits) := by
  polytime [bfKernelVec]

end PolyTime

end Cslib.Complexity
