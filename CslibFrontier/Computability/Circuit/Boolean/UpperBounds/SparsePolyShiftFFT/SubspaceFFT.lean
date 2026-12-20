/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT.Basic
public import CslibFrontier.Foundations.FieldTheory.Finite.LinearizedPolynomial
import CslibFrontier.Computability.Circuit.ReplicationDepth
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Ring

/-!
# Binary-tree subspace-vanishing additive FFT and interpolation in `B₂` over `BinaryField w`

Constructs pure-XOR Boolean circuits over `B₂` (`Cslib.Circuits.fullSignature 2 Bool`,
`Cslib.Circuits.fullInterpretation`) for univariate multipoint evaluation and exact inverse
interpolation over `Cslib.BinaryField w` (`𝔽_{2^w}`, `w ≠ 0`) in the normalized subspace-vanishing
polynomial basis:

* **Subspace-vanishing basis (`normSubspacePoly`, `subspaceBasisPoly`, `subspacePoint`):** for
  any `𝔽₂`-linearly independent `β : Fin k → BinaryField w` and affine coset shift `ω`, defines
  `s̄_j(X) = s_j(X) / s_j(β_j)` via `Cslib.subspacePoly`, the degree-`< 2 ^ k` basis
  `B_i(X) = ∏_{bit_j(i) = 1} s̄_j(X)`, and the `2 ^ k` evaluation points `ω + span β`.
* **Forward additive FFT (`subspaceAdditiveFftB2`) and inverse IFFT (`subspaceAdditiveIfftB2`):**
  binary-tree butterfly circuits using purely binary XOR gates (`binaryB2Cost = size`), with size
  `≤ w * (w + 1) * (k * 2 ^ (k - 1))` and depth `≤ k * (Nat.clog 2 w + 2)`, forming exact
  two-sided inverses.
* **Full-field specialization (`fullFieldAdditiveFftB2`):** evaluates on all `2 ^ w` points of
  `BinaryField w` in canonical `BinaryField.equivFin` order using `BinaryField.basis hw`.

## Main definitions

* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.basisPrefix`: prefix `β₀, …, β_{j-1}` of a basis
  family.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.normSubspacePoly`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.subspaceBasisPoly`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.subspacePoint`: normalized subspace-vanishing basis
  and affine evaluation domain in `BinaryField w`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.subspaceAdditiveFftB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.subspaceAdditiveIfftB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.fullFieldAdditiveFftB2`: forward additive FFT, exact
  inverse interpolation, and full-field `B₂` circuits.

## Main results

* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.subspacePoint_injective`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_normSubspacePoly_self`: injectivity of the
  affine evaluation domain and normalization `s̄_j(β_j) = 1`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_subspaceAdditiveFftB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.size_subspaceAdditiveFftB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.depth_subspaceAdditiveFftB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cost_binaryB2Cost_subspaceAdditiveFftB2`:
  correctness, size bound, depth bound, and pure-XOR cost of `subspaceAdditiveFftB2`
  ([GaoMateer2010], [LinChungHan2014]).
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_subspaceAdditiveIfftB2_fft`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_subspaceAdditiveFftB2_ifft`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.size_subspaceAdditiveIfftB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.depth_subspaceAdditiveIfftB2_le`: exact two-sided
  inverses and matching complexity bounds ([LinChungHan2014]).
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_fullFieldAdditiveFftB2`: full-field multipoint
  evaluation on all `2 ^ w` points of `BinaryField w`.

## Implementation notes

* Scalar multiplication by a nonzero `lam : BinaryField w` has full rank over `𝔽₂`, so every row
  of its `w × w` matrix in `BinaryField.basis hw` is nonzero and compiles directly through
  `xorLinearMapCircuit` with `≤ w * (w - 1)` XOR gates and depth `≤ Nat.clog 2 w`.
* When `lam = 0`, both `singleButterflyB2` and `singleInvButterflyB2` degenerate to a single
  `w`-gate XOR layer (`butterflyXorRightB2`), keeping all gates strictly pure binary XORs without
  constant-zero gadgets.
* The butterfly primitives (`constMulBinaryFieldB2`, `singleButterflyB2`, `singleInvButterflyB2`,
  `pairLayerB2`) stay `private` to this module so the public API exposes only the subspace basis
  and FFT/IFFT circuits.

## References

* [GaoMateer2010]
* [LinChungHan2014]
-/

public section

namespace Cslib.Circuits.Boolean.SparsePolyShiftFFT

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean.SemiCircuit
open Polynomial Finset

/-! ### 1. Normalized subspace-vanishing basis and affine coset points -/

section SubspaceBasis

variable {w k : ℕ}

/-- Prefix `β₀, …, β_{j-1}` of a basis family `β : Fin k → BinaryField w`. -/
abbrev basisPrefix (β : Fin k → BinaryField w) (j : Fin k) : Fin j.val → BinaryField w :=
  fun r => β ⟨r.val, lt_trans r.isLt j.isLt⟩

/-- Normalized subspace-vanishing polynomial `s̄_j(X) = s_j(X) / s_j(β_j)` over `BinaryField w`,
reusing `Cslib.subspacePoly`. When `β` is `𝔽₂`-linearly independent, `s̄_j` is linearized,
vanishes on `span (β₀, …, β_{j-1})`, and satisfies `s̄_j(β_j) = 1`. -/
@[expose] noncomputable def normSubspacePoly (β : Fin k → BinaryField w) (j : Fin k) :
    (BinaryField w)[X] :=
  let P := subspacePoly (basisPrefix β j)
  Polynomial.C ((P.eval (β j))⁻¹) * P

/-- The subspace-vanishing polynomial basis
`B_i(X) = ∏_{j < k, bit_j(i) = 1} normSubspacePoly β j` of degree `< 2 ^ k` over
`BinaryField w`. -/
@[expose] noncomputable def subspaceBasisPoly (β : Fin k → BinaryField w)
    (i : Fin (2 ^ k)) : (BinaryField w)[X] :=
  ∏ j : Fin k, if i.val.testBit j.val then normSubspacePoly β j else 1

/-- The `u`-th point of the affine `𝔽₂`-subspace `ω + span (β₀, …, β_{k-1})` in `BinaryField w`. -/
@[expose] noncomputable def subspacePoint (β : Fin k → BinaryField w)
    (ω : BinaryField w) (u : Fin (2 ^ k)) : BinaryField w :=
  ω + ∑ j : Fin k, if u.val.testBit j.val then β j else 0

/-- When `β : Fin k → BinaryField w` is `𝔽₂`-linearly independent, `subspacePoint β ω`
injectively enumerates the `2 ^ k` points of the affine coset `ω + span β`. -/
theorem subspacePoint_injective {β : Fin k → BinaryField w}
    (hβ : LinearIndependent (ZMod 2) β) (ω : BinaryField w) :
    Function.Injective (subspacePoint β ω) := by
  intro u₁ u₂ h
  have hsmul (u : Fin (2 ^ k)) (j : Fin k) :
      (if u.val.testBit j.val then β j else 0) = bitEquiv.symm (u.val.testBit j.val) • β j := by
    cases u.val.testBit j.val <;> simp
  have hcoeff := Fintype.linearIndependent_iff.mp hβ
    (fun j => bitEquiv.symm (u₁.val.testBit j.val) - bitEquiv.symm (u₂.val.testBit j.val))
    (by simpa only [sub_smul, Finset.sum_sub_distrib, ← hsmul, sub_eq_zero] using add_left_cancel h)
  exact (BitString.equivFin k).symm.injective <| funext fun j => by
    simpa only [BitString.equivFin_symm_apply] using
      bitEquiv.symm.injective (sub_eq_zero.mp (hcoeff j))

private theorem isLinearized_normSubspacePoly (β : Fin k → BinaryField w) (j : Fin k) :
    IsLinearized (normSubspacePoly β j) :=
  (isLinearized_subspacePoly (basisPrefix β j)).C_mul _

/-- For any `𝔽₂`-linearly independent family `β`, the normalized subspace-vanishing polynomial
`normSubspacePoly β j` evaluates to `1` at `β j`. -/
theorem eval_normSubspacePoly_self (β : Fin k → BinaryField w)
    (hβ : LinearIndependent (ZMod 2) β) (j : Fin k) :
    (normSubspacePoly β j).eval (β j) = 1 := by
  simp only [normSubspacePoly, Polynomial.eval_mul, Polynomial.eval_C]
  refine inv_mul_cancel₀ fun h => hβ.notMem_span_image (s := {j}ᶜ) (by simp) (Submodule.span_mono ?_
    ((eval_subspacePoly_eq_zero_iff (basisPrefix β j) (β j)).mp h))
  rintro _ ⟨r, rfl⟩
  exact ⟨⟨r.val, lt_trans r.isLt j.isLt⟩, fun heq => ne_of_lt r.isLt (congrArg Fin.val heq), rfl⟩

private theorem eval_normSubspacePoly_last_subspacePoint
    (β : Fin (k + 1) → BinaryField w) (ω : BinaryField w) (u : Fin (2 ^ k)) :
    (normSubspacePoly β (Fin.last k)).eval (subspacePoint (Fin.init β) ω u) =
      (normSubspacePoly β (Fin.last k)).eval ω := by
  rw [subspacePoint, (isLinearized_normSubspacePoly β (Fin.last k)).eval_add]
  suffices (subspacePoly (basisPrefix β (Fin.last k))).eval
      (∑ j : Fin k, if u.val.testBit j.val then Fin.init β j else 0) = 0 by
    simp only [normSubspacePoly, Polynomial.eval_mul, this, mul_zero, add_zero]
  rw [eval_subspacePoly_eq_zero_iff]
  refine Submodule.sum_mem _ fun j _ => ?_
  split_ifs
  · exact Submodule.subset_span ⟨j, rfl⟩
  · exact Submodule.zero_mem _

private theorem subspaceBasisPoly_sum_split (β : Fin (k + 1) → BinaryField w)
    (c : Fin (2 ^ (k + 1)) → BinaryField w) :
    (∑ i : Fin (2 ^ (k + 1)), Polynomial.C (c i) * subspaceBasisPoly β i) =
      (∑ i : Fin (2 ^ k), Polynomial.C (c (finLo i)) * subspaceBasisPoly (Fin.init β) i) +
      (∑ i : Fin (2 ^ k), Polynomial.C (c (finHi i)) * subspaceBasisPoly (Fin.init β) i) *
        normSubspacePoly β (Fin.last k) := by
  rw [← Fin.sum_congr' _ (two_pow_succ_eq k).symm, Fin.sum_univ_add, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
  · simp only [subspaceBasisPoly, Fin.prod_univ_castSucc, Fin.val_last, Fin.val_cast,
      Fin.val_castAdd, testBit_self_of_lt i.isLt, Bool.false_eq_true, ↓reduceIte, mul_one]
    rfl
  · simp only [subspaceBasisPoly, Fin.prod_univ_castSucc, Fin.val_last, Fin.val_cast,
      Fin.val_natAdd, testBit_self_two_pow_add i.isLt, ↓reduceIte, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Fin.val_castSucc, testBit_two_pow_add j.isLt]
    rfl

end SubspaceBasis

/-! ### 2. Pure-XOR `BinaryField w` scalar multiplication and butterfly gadgets -/

section FieldButterfly

variable {w : ℕ}

/-- Boolean `w × w` matrix representing left multiplication by `lam : BinaryField w` in the power
basis `BinaryField.basis hw`. -/
private noncomputable def mulMatrixBinaryField (hw : w ≠ 0) (lam : BinaryField w) :
    Fin w → Fin w → Bool :=
  fun j i => BinaryField.equivBits hw (lam * BinaryField.basis hw i) j

private theorem equivBits_mul (hw : w ≠ 0) (lam v : BinaryField w) (j : Fin w) :
    BinaryField.equivBits hw (lam * v) j =
      bitEquiv (∑ i : Fin w,
        if mulMatrixBinaryField hw lam j i then bitEquiv.symm (BinaryField.equivBits hw v i)
        else 0) := by
  have hexp : lam * v = ∑ i : Fin w,
      bitEquiv.symm (BinaryField.equivBits hw v i) • (lam * BinaryField.basis hw i) := by
    conv_lhs =>
      rw [← (BinaryField.equivBits hw).symm_apply_apply v, BinaryField.equivBits_symm_apply,
        Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Algebra.mul_smul_comm _ _ _
  rw [hexp, BinaryField.equivBits_apply, ← Module.Basis.equivFun_apply, map_sum, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mulMatrixBinaryField, Module.Basis.equivFun_apply,
    BinaryField.equivBits_apply (x := lam * BinaryField.basis hw i)]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1)
      (((BinaryField.basis hw).repr (lam * BinaryField.basis hw i)) j) with h | h <;> simp [h]

private theorem mulMatrixBinaryField_row_nonempty (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) (j : Fin w) :
    ∃ i : Fin w, mulMatrixBinaryField hw lam j i = true := by
  by_contra hall
  have h := equivBits_mul hw lam (lam⁻¹ * BinaryField.basis hw j) j
  rw [← mul_assoc, mul_inv_cancel₀ hlam, one_mul, BinaryField.equivBits_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same] at h
  simp only [show ∀ i, mulMatrixBinaryField hw lam j i = false from
    fun i => Bool.eq_false_iff.mpr fun hi => hall ⟨i, hi⟩,
    Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero] at h
  exact Bool.noConfusion h

/-- Pure-XOR `B₂` circuit for scalar multiplication `x ↦ lam * x` (`lam ≠ 0`) in `BinaryField w`,
using at most `w * (w - 1)` XOR gates and depth at most `Nat.clog 2 w`. -/
private noncomputable def constMulBinaryFieldB2 (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) : Circuit (fullSignature 2 Bool) w w :=
  xorLinearMapCircuit (mulMatrixBinaryField hw lam) (mulMatrixBinaryField_row_nonempty hw hlam)

private theorem eval_constMulBinaryFieldB2 (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) (v : BinaryField w) :
    (constMulBinaryFieldB2 hw hlam).eval fullInterpretation (BinaryField.equivBits hw v) =
      BinaryField.equivBits hw (lam * v) :=
  funext fun j => by rw [constMulBinaryFieldB2, eval_xorLinearMapCircuit, equivBits_mul]

/-- Shared butterfly stage `(u, v) ↦ (u, u ⊕ v)`. -/
private def butterflyXorRightB2 (w : ℕ) : Circuit (fullSignature 2 Bool) (w + w) (w + w) :=
  (Circuit.wiring (fullSignature 2 Bool) (Fin.castAdd w)).append
    (Circuit.pi fun j : Fin w => xorGate (Fin.castAdd w j) (Fin.natAdd w j))

/-- Shared butterfly stage `(u, v) ↦ ((u, lam * v), v)`. -/
private noncomputable def butterflyMulStageB2 (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) : Circuit (fullSignature 2 Bool) (w + w) ((w + w) + w) :=
  let copyLeft := Circuit.wiring (fullSignature 2 Bool) (Fin.castAdd w)
  let copyRight := Circuit.wiring (fullSignature 2 Bool) (Fin.natAdd w)
  (copyLeft.append ((constMulBinaryFieldB2 hw hlam).comp copyRight)).append copyRight

/-- Shared butterfly stage `((u, z), v) ↦ (u ⊕ z, v)`. -/
private def butterflyXorLeftB2 (w : ℕ) : Circuit (fullSignature 2 Bool) ((w + w) + w) (w + w) :=
  (Circuit.pi fun j : Fin w =>
    xorGate (Fin.castAdd w (Fin.castAdd w j)) (Fin.castAdd w (Fin.natAdd w j))).append
    (Circuit.wiring (fullSignature 2 Bool) (Fin.natAdd (w + w)))

/-- Single `BinaryField w` additive-FFT butterfly `(u, v) ↦ (u + lam * v, u + lam * v + v)` in
pure XOR `B₂` gates (`size ≤ w * (w + 1)`, `depth ≤ Nat.clog 2 w + 2`). -/
private noncomputable def singleButterflyB2 (hw : w ≠ 0) (lam : BinaryField w) :
    Circuit (fullSignature 2 Bool) (w + w) (w + w) :=
  if hlam : lam = 0 then
    butterflyXorRightB2 w
  else
    (butterflyXorRightB2 w).comp ((butterflyXorLeftB2 w).comp (butterflyMulStageB2 hw hlam))

/-- Single `BinaryField w` inverse additive-FFT butterfly
`(h₀, h₁) ↦ (h₀ + lam * (h₀ + h₁), h₀ + h₁)` in pure XOR `B₂` gates
(`size ≤ w * (w + 1)`, `depth ≤ Nat.clog 2 w + 2`). -/
private noncomputable def singleInvButterflyB2 (hw : w ≠ 0) (lam : BinaryField w) :
    Circuit (fullSignature 2 Bool) (w + w) (w + w) :=
  if hlam : lam = 0 then
    butterflyXorRightB2 w
  else
    (butterflyXorLeftB2 w).comp ((butterflyMulStageB2 hw hlam).comp (butterflyXorRightB2 w))

private theorem equivBits_add_apply (hw : w ≠ 0) (u v : BinaryField w) (j : Fin w) :
    BinaryField.equivBits hw (u + v) j =
      (BinaryField.equivBits hw u j ^^ BinaryField.equivBits hw v j) := by
  rw [map_add, Pi.add_apply, Bool.add_eq_xor]

private theorem eval_butterflyXorRightB2 (hw : w ≠ 0) (u v : BinaryField w) :
    (butterflyXorRightB2 w).eval fullInterpretation
      (Fin.append (BinaryField.equivBits hw u) (BinaryField.equivBits hw v)) =
      Fin.append (BinaryField.equivBits hw u) (BinaryField.equivBits hw (u + v)) :=
  funext fun p => by
    induction p using Fin.addCases <;>
      simp only [butterflyXorRightB2, circuit_simps, eval_xorGate, equivBits_add_apply]

private theorem eval_butterflyXorLeft_mulStageB2 (hw : w ≠ 0) {lam : BinaryField w}
    (hlam : lam ≠ 0) (u v : BinaryField w) :
    ((butterflyXorLeftB2 w).comp (butterflyMulStageB2 hw hlam)).eval fullInterpretation
      (Fin.append (BinaryField.equivBits hw u) (BinaryField.equivBits hw v)) =
      Fin.append (BinaryField.equivBits hw (u + lam * v)) (BinaryField.equivBits hw v) :=
  funext fun p => by
    induction p using Fin.addCases <;>
      simp only [butterflyXorLeftB2, butterflyMulStageB2, circuit_simps, eval_xorGate,
        Fin.append_comp_natAdd, eval_constMulBinaryFieldB2, equivBits_add_apply]

private theorem eval_singleButterflyB2 (hw : w ≠ 0) (lam u v : BinaryField w) :
    (singleButterflyB2 hw lam).eval fullInterpretation
      (Fin.append (BinaryField.equivBits hw u) (BinaryField.equivBits hw v)) =
      Fin.append (BinaryField.equivBits hw (u + lam * v))
        (BinaryField.equivBits hw (u + lam * v + v)) := by
  unfold singleButterflyB2
  split_ifs with hlam
  · simpa only [hlam, zero_mul, add_zero] using eval_butterflyXorRightB2 hw u v
  · rw [Circuit.eval_comp, eval_butterflyXorLeft_mulStageB2 hw hlam, eval_butterflyXorRightB2]

private theorem eval_singleInvButterflyB2 (hw : w ≠ 0) (lam h0 h1 : BinaryField w) :
    (singleInvButterflyB2 hw lam).eval fullInterpretation
      (Fin.append (BinaryField.equivBits hw h0) (BinaryField.equivBits hw h1)) =
      Fin.append (BinaryField.equivBits hw (h0 + lam * (h0 + h1)))
        (BinaryField.equivBits hw (h0 + h1)) := by
  unfold singleInvButterflyB2
  split_ifs with hlam
  · simpa only [hlam, zero_mul, add_zero] using eval_butterflyXorRightB2 hw h0 h1
  · rw [Circuit.eval_comp, Circuit.eval_comp, eval_butterflyXorRightB2, ← Circuit.eval_comp,
      eval_butterflyXorLeft_mulStageB2 hw hlam]

private theorem size_singleButterflyB2_le (hw : w ≠ 0) (lam : BinaryField w) :
    (singleButterflyB2 hw lam).size ≤ w * (w + 1) := by
  unfold singleButterflyB2
  split_ifs with hlam
  · simp only [butterflyXorRightB2, circuit_simps, size_xorGate]
    nlinarith
  · have := size_xorLinearMapCircuit_le (mulMatrixBinaryField hw lam)
      (mulMatrixBinaryField_row_nonempty hw hlam)
    simp only [butterflyXorRightB2, butterflyXorLeftB2, butterflyMulStageB2,
      constMulBinaryFieldB2, circuit_simps, size_xorGate]
    obtain ⟨w', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw
    simp only [Nat.succ_sub_one] at this
    nlinarith

private theorem size_singleInvButterflyB2_eq (hw : w ≠ 0) (lam : BinaryField w) :
    (singleInvButterflyB2 hw lam).size = (singleButterflyB2 hw lam).size := by
  unfold singleInvButterflyB2 singleButterflyB2
  split_ifs
  · rfl
  · simp only [circuit_simps]
    omega

private theorem depth_singleButterflyB2_both_le (hw : w ≠ 0) (lam : BinaryField w) :
    (singleButterflyB2 hw lam).depth ≤ Nat.clog 2 w + 2 ∧
    (singleInvButterflyB2 hw lam).depth ≤ Nat.clog 2 w + 2 := by
  unfold singleButterflyB2 singleInvButterflyB2
  split_ifs with hlam
  · constructor <;> circuit_bound [butterflyXorRightB2, depth_xorGate]
  · have := depth_xorLinearMapCircuit_le (mulMatrixBinaryField hw lam)
      (mulMatrixBinaryField_row_nonempty hw hlam)
    constructor <;> circuit_bound [butterflyXorRightB2, butterflyXorLeftB2, butterflyMulStageB2,
      constMulBinaryFieldB2, depth_xorGate]

private theorem cost_binaryB2Cost_singleButterflyB2 (hw : w ≠ 0) (lam : BinaryField w) :
    (singleButterflyB2 hw lam).program.cost binaryB2Cost = (singleButterflyB2 hw lam).size := by
  fun_cases singleButterflyB2 hw lam <;>
    simp only [butterflyXorRightB2, butterflyXorLeftB2, butterflyMulStageB2,
      constMulBinaryFieldB2, circuit_simps, cost_binaryB2Cost_xorLinearMapCircuit,
      cost_binaryB2Cost_xorGate, size_xorGate]

private theorem eval_singleButterflyB2_both_inv (hw : w ≠ 0) (lam : BinaryField w)
    (x : BitString (w + w)) :
    (singleInvButterflyB2 hw lam).eval fullInterpretation
      ((singleButterflyB2 hw lam).eval fullInterpretation x) = x ∧
    (singleButterflyB2 hw lam).eval fullInterpretation
      ((singleInvButterflyB2 hw lam).eval fullInterpretation x) = x := by
  obtain ⟨u, v, rfl⟩ : ∃ u v, x = Fin.append (BinaryField.equivBits hw u)
      (BinaryField.equivBits hw v) :=
    ⟨(BinaryField.equivBits hw).symm (x ∘ Fin.castAdd w),
     (BinaryField.equivBits hw).symm (x ∘ Fin.natAdd w),
     funext fun p => by
       induction p using Fin.addCases <;>
         simp only [Fin.append_left, Fin.append_right, AddEquiv.apply_symm_apply,
           Function.comp_apply]⟩
  have h1 : ∀ a b : BinaryField w, a + (a + b) = b := fun a b => by
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have h2 : ∀ a b : BinaryField w, a + b + b = a := fun a b => by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  simp only [eval_singleButterflyB2, eval_singleInvButterflyB2, h1, h2, and_self]

end FieldButterfly

/-! ### 3. Replicated pair-butterfly layer across `2 ^ k` field-element pairs -/

section PairLayer

variable {w : ℕ}

/-- Input-packing index map for `pairLayerB2`: pairs coordinates `i` and `2 ^ k + i`. -/
private def packInIdx (k : ℕ) (p : Fin (2 ^ k * (w + w))) : Fin (2 ^ (k + 1) * w) :=
  let iq := finProdFinEquiv.symm p
  if hq : iq.2.val < w then
    finProdFinEquiv (finLo iq.1, ⟨iq.2.val, hq⟩)
  else
    finProdFinEquiv (finHi iq.1, ⟨iq.2.val - w, by omega⟩)

/-- Apply a two-element `BinaryField w` butterfly across `2 ^ k` pairs of `w`-bit blocks. -/
private def pairLayerB2 (k : ℕ)
    (bf : Circuit (fullSignature 2 Bool) (w + w) (w + w)) :
    Circuit (fullSignature 2 Bool) (2 ^ (k + 1) * w) (2 ^ (k + 1) * w) :=
  let packIn : Circuit (fullSignature 2 Bool) (2 ^ (k + 1) * w) (2 ^ k * (w + w)) :=
    Circuit.wiring (fullSignature 2 Bool) (packInIdx k)
  let unpackOut : Circuit (fullSignature 2 Bool) (2 ^ k * (w + w)) (2 ^ (k + 1) * w) :=
    Circuit.wiring (fullSignature 2 Bool) fun p : Fin (2 ^ (k + 1) * w) =>
      let ij := finProdFinEquiv.symm p
      let i : Fin (2 ^ (k + 1)) := ij.1
      let j : Fin w := ij.2
      if hi : i.val < 2 ^ k then
        finProdFinEquiv (⟨i.val, hi⟩, Fin.castAdd w j)
      else
        finProdFinEquiv
          (⟨i.val - 2 ^ k, by
            have := i.isLt
            have := two_pow_succ_eq k
            omega⟩,
            Fin.natAdd w j)
  unpackOut.comp ((bf.replicate (2 ^ k)).comp packIn)

private theorem size_pairLayerB2 (k : ℕ)
    (bf : Circuit (fullSignature 2 Bool) (w + w) (w + w)) :
    (pairLayerB2 k bf).size = 2 ^ k * bf.size := by
  simp only [pairLayerB2, circuit_simps, Circuit.size_replicate, Nat.zero_add, Nat.add_zero]

private theorem depth_pairLayerB2_le (k : ℕ)
    (bf : Circuit (fullSignature 2 Bool) (w + w) (w + w)) :
    (pairLayerB2 k bf).depth ≤ bf.depth := by
  circuit_bound [pairLayerB2]

private theorem cost_binaryB2Cost_pairLayerB2 (k : ℕ)
    (bf : Circuit (fullSignature 2 Bool) (w + w) (w + w)) :
    (pairLayerB2 k bf).program.cost binaryB2Cost = 2 ^ k * bf.program.cost binaryB2Cost := by
  simp only [pairLayerB2, circuit_simps, Circuit.cost_program_replicate, Nat.zero_add,
    Nat.add_zero]

private abbrev pairBlock {k : ℕ} (x : BitString (2 ^ (k + 1) * w)) (i : Fin (2 ^ k)) :
    BitString (w + w) :=
  Fin.append
    (fun b : Fin w => x (finProdFinEquiv (finLo i, b)))
    (fun b : Fin w => x (finProdFinEquiv (finHi i, b)))

private theorem packIn_block_eq (k : ℕ) (x : BitString (2 ^ (k + 1) * w)) (i : Fin (2 ^ k)) :
    BitString.block (x ∘ packInIdx k) i = pairBlock x i :=
  funext fun q => by
    simp only [BitString.block_apply, Function.comp_apply, packInIdx, Equiv.symm_apply_apply]
    induction q using Fin.addCases <;>
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.isLt, Nat.not_lt.mpr (Nat.le_add_right w _),
        ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, pairBlock, Fin.append_left,
        Fin.append_right]

private theorem eval_pairLayerB2_lo (k : ℕ)
    (bf : Circuit (fullSignature 2 Bool) (w + w) (w + w))
    (x : BitString (2 ^ (k + 1) * w)) (i : Fin (2 ^ k)) (j : Fin w) :
    (pairLayerB2 k bf).eval fullInterpretation x (finProdFinEquiv (finLo i, j)) =
      bf.eval fullInterpretation (pairBlock x i) (Fin.castAdd w j) := by
  simp only [pairLayerB2, circuit_simps, Equiv.symm_apply_apply, i.isLt, ↓reduceDIte]
  rw [Circuit.eval_replicate_apply, packIn_block_eq]

private theorem eval_pairLayerB2_hi (k : ℕ)
    (bf : Circuit (fullSignature 2 Bool) (w + w) (w + w))
    (x : BitString (2 ^ (k + 1) * w)) (i : Fin (2 ^ k)) (j : Fin w) :
    (pairLayerB2 k bf).eval fullInterpretation x (finProdFinEquiv (finHi i, j)) =
      bf.eval fullInterpretation (pairBlock x i) (Fin.natAdd w j) := by
  simp only [pairLayerB2, circuit_simps, Equiv.symm_apply_apply,
    Nat.not_lt.mpr (Nat.le_add_right (2 ^ k) i.val), ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  rw [Circuit.eval_replicate_apply, packIn_block_eq]

private theorem eval_pairLayerB2_inv (k : ℕ)
    (bf bfInv : Circuit (fullSignature 2 Bool) (w + w) (w + w))
    (hinv : ∀ y, bfInv.eval fullInterpretation (bf.eval fullInterpretation y) = y)
    (x : BitString (2 ^ (k + 1) * w)) :
    (pairLayerB2 k bfInv).eval fullInterpretation
      ((pairLayerB2 k bf).eval fullInterpretation x) = x := by
  have hpair (i' : Fin (2 ^ k)) :
      pairBlock ((pairLayerB2 k bf).eval fullInterpretation x) i' =
        bf.eval fullInterpretation (pairBlock x i') :=
    funext fun q => by
      induction q using Fin.addCases <;>
        simp only [pairBlock, Fin.append_left, Fin.append_right, eval_pairLayerB2_lo,
          eval_pairLayerB2_hi]
  funext p
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  by_cases hi : i.val < 2 ^ k
  · exact (eval_pairLayerB2_lo k bfInv _ ⟨i.val, hi⟩ j).trans
      (by rw [hpair, hinv, pairBlock, Fin.append_left])
  · obtain ⟨i', rfl⟩ : ∃ i' : Fin (2 ^ k), i = finHi i' :=
      ⟨⟨i.val - 2 ^ k,
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) (two_pow_succ_eq k ▸ i.isLt)⟩,
        Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hi)).symm⟩
    rw [eval_pairLayerB2_hi, hpair, hinv, pairBlock, Fin.append_right]

end PairLayer

/-! ### 4. Forward and inverse binary-tree subspace-vanishing additive FFT circuits -/

/-- Binary-tree subspace-vanishing multipoint evaluation (additive FFT) `B₂` circuit over
`BinaryField w`: evaluates `∑_{i < 2^k} c_i * subspaceBasisPoly β i` at all `2 ^ k` points of
`ω + span β`, using purely XOR `B₂` gates. -/
noncomputable def subspaceAdditiveFftB2 {w : ℕ} (hw : w ≠ 0) :
    {k : ℕ} → (β : Fin k → BinaryField w) → BinaryField w →
      Circuit (fullSignature 2 Bool) (2 ^ k * w) (2 ^ k * w)
  | 0, _, _ => Circuit.wiring (fullSignature 2 Bool) id
  | k + 1, β, ω =>
    have hsplit : 2 ^ k * w + 2 ^ k * w = 2 ^ (k + 1) * w := by ring
    let lam := (normSubspacePoly β (Fin.last k)).eval ω
    let layer := pairLayerB2 k (singleButterflyB2 hw lam)
    let leftRec := subspaceAdditiveFftB2 hw (Fin.init β) ω
    let rightRec := subspaceAdditiveFftB2 hw (Fin.init β) (ω + β (Fin.last k))
    let splitIn := Circuit.wiring (fullSignature 2 Bool) (Fin.cast hsplit)
    let mergeOut := Circuit.wiring (fullSignature 2 Bool) (Fin.cast hsplit.symm)
    mergeOut.comp (((leftRec.parallel rightRec).comp splitIn).comp layer)

/-- Binary-tree subspace-vanishing interpolation (inverse additive FFT) `B₂` circuit over
`BinaryField w`: exact two-sided inverse of `subspaceAdditiveFftB2 hw β ω`. -/
noncomputable def subspaceAdditiveIfftB2 {w : ℕ} (hw : w ≠ 0) :
    {k : ℕ} → (β : Fin k → BinaryField w) → BinaryField w →
      Circuit (fullSignature 2 Bool) (2 ^ k * w) (2 ^ k * w)
  | 0, _, _ => Circuit.wiring (fullSignature 2 Bool) id
  | k + 1, β, ω =>
    have hsplit : 2 ^ k * w + 2 ^ k * w = 2 ^ (k + 1) * w := by ring
    let lam := (normSubspacePoly β (Fin.last k)).eval ω
    let invLayer := pairLayerB2 k (singleInvButterflyB2 hw lam)
    let leftRec := subspaceAdditiveIfftB2 hw (Fin.init β) ω
    let rightRec := subspaceAdditiveIfftB2 hw (Fin.init β) (ω + β (Fin.last k))
    let splitIn := Circuit.wiring (fullSignature 2 Bool) (Fin.cast hsplit)
    let mergeOut := Circuit.wiring (fullSignature 2 Bool) (Fin.cast hsplit.symm)
    invLayer.comp (mergeOut.comp ((leftRec.parallel rightRec).comp splitIn))

/-- Canonical full-field additive FFT `B₂` circuit evaluating a polynomial in the
subspace-vanishing basis of `BinaryField.basis hw` at all `2 ^ w` points of `BinaryField w`. -/
@[expose] noncomputable def fullFieldAdditiveFftB2 {w : ℕ} (hw : w ≠ 0) :
    Circuit (fullSignature 2 Bool) (2 ^ w * w) (2 ^ w * w) :=
  subspaceAdditiveFftB2 hw (BinaryField.basis hw) 0

section AdditiveFftProofs

variable {w k : ℕ}

/-- **Correctness of `subspaceAdditiveFftB2`:** for every `𝔽₂`-linearly independent subspace basis
`β : Fin k → BinaryField w` and coset shift `ω`, `subspaceAdditiveFftB2 hw β ω` evaluates
`∑ i, C (c i) * subspaceBasisPoly β i` at all `2 ^ k` points `subspacePoint β ω u`
([GaoMateer2010], [LinChungHan2014]). -/
theorem eval_subspaceAdditiveFftB2 (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (hβ : LinearIndependent (ZMod 2) β) (ω : BinaryField w)
    (c : Fin (2 ^ k) → BinaryField w) (u : Fin (2 ^ k)) :
    decodeFieldVec hw
      ((subspaceAdditiveFftB2 hw β ω).eval fullInterpretation (encodeFieldVec hw c)) u =
      (∑ i : Fin (2 ^ k), Polynomial.C (c i) * subspaceBasisPoly β i).eval
        (subspacePoint β ω u) := by
  induction k generalizing ω with
  | zero =>
    obtain rfl : u = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp u.isLt)
    simp [subspaceAdditiveFftB2, subspaceBasisPoly]
  | succ k ih =>
    have hsplit : 2 ^ k * w + 2 ^ k * w = 2 ^ (k + 1) * w := by ring
    let lam := (normSubspacePoly β (Fin.last k)).eval ω
    have harg (i' : Fin (2 ^ k)) : pairBlock (encodeFieldVec hw c) i' =
        Fin.append (BinaryField.equivBits hw (c (finLo i')))
          (BinaryField.equivBits hw (c (finHi i'))) :=
      funext fun q => by induction q using Fin.addCases <;> simp [pairBlock, encodeFieldVec]
    suffices ∃ (t ω' : BinaryField w) (u' : Fin (2 ^ k)),
        decodeFieldVec hw ((subspaceAdditiveFftB2 hw β ω).eval fullInterpretation
          (encodeFieldVec hw c)) u = decodeFieldVec hw
          ((subspaceAdditiveFftB2 hw (Fin.init β) ω').eval fullInterpretation
            (encodeFieldVec hw fun i => c (finLo i) + t * c (finHi i))) u' ∧
        subspacePoint β ω u = subspacePoint (Fin.init β) ω' u' ∧
        (normSubspacePoly β (Fin.last k)).eval (subspacePoint (Fin.init β) ω' u') = t by
      obtain ⟨t, ω', u', hdec, hpt, ht⟩ := this
      rw [hdec, ih (Fin.init β) (hβ.comp Fin.castSucc (Fin.castSucc_injective k)) ω' _ u', hpt,
        subspaceBasisPoly_sum_split, Polynomial.eval_add, Polynomial.eval_mul, ht,
        ← Polynomial.coe_evalRingHom, map_sum, map_sum, map_sum]
      sum_ring [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
    by_cases hu : u.val < 2 ^ k
    · obtain ⟨u', rfl⟩ : ∃ u' : Fin (2 ^ k), u = finLo u' := ⟨⟨u.val, hu⟩, rfl⟩
      have hlo (i : Fin (2 ^ k)) (b : Fin w) :
          Fin.cast hsplit (Fin.castAdd (2 ^ k * w) (finProdFinEquiv (i, b))) =
            finProdFinEquiv (finLo i, b) := Fin.ext (by simp [finProdFinEquiv])
      refine ⟨lam, ω, u', ?_, by simp [subspacePoint, Fin.sum_univ_castSucc,
        testBit_self_of_lt u'.isLt, Fin.init_def], eval_normSubspacePoly_last_subspacePoint _ _ _⟩
      simp only [decodeFieldVec, subspaceAdditiveFftB2, circuit_simps, Circuit.eval_parallel]
      refine congrArg _ (funext fun j => ?_)
      simp only [← hlo u' j, Fin.cast_cast, Fin.cast_refl, id_eq, Fin.append_left]
      refine congrFun
        (congrArg _ (funext (finProdFinEquiv.surjective.forall.mpr fun ⟨i, b⟩ => ?_))) _
      simp only [Function.comp_apply, hlo, eval_pairLayerB2_lo, harg, eval_singleButterflyB2,
        Fin.append_left, encodeFieldVec, Equiv.symm_apply_apply, lam]
    · obtain ⟨u', rfl⟩ : ∃ u' : Fin (2 ^ k), u = finHi u' :=
        ⟨⟨u.val - 2 ^ k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hu)
          (two_pow_succ_eq k ▸ u.isLt)⟩, Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hu)).symm⟩
      have hhi (i : Fin (2 ^ k)) (b : Fin w) :
          Fin.cast hsplit (Fin.natAdd (2 ^ k * w) (finProdFinEquiv (i, b))) =
            finProdFinEquiv (finHi i, b) := Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd,
          finProdFinEquiv, Equiv.coe_fn_mk, Nat.mul_add, Nat.mul_comm (2 ^ k), Nat.add_left_comm])
      refine ⟨lam + 1, ω + β (Fin.last k), u', ?_, ?_, by
        rw [eval_normSubspacePoly_last_subspacePoint,
          (isLinearized_normSubspacePoly β (Fin.last k)).eval_add,
          eval_normSubspacePoly_self β hβ (Fin.last k)]⟩
      · simp only [decodeFieldVec, subspaceAdditiveFftB2, circuit_simps, Circuit.eval_parallel]
        refine congrArg _ (funext fun j => ?_)
        simp only [← hhi u' j, Fin.cast_cast, Fin.cast_refl, id_eq, Fin.append_right]
        refine congrFun
          (congrArg _ (funext (finProdFinEquiv.surjective.forall.mpr fun ⟨i, b⟩ => ?_))) _
        simp only [Function.comp_apply, hhi, eval_pairLayerB2_hi, harg, eval_singleButterflyB2,
          Fin.append_right, encodeFieldVec, Equiv.symm_apply_apply]
        rw [show c (finLo i) + lam * c (finHi i) + c (finHi i) =
          c (finLo i) + (lam + 1) * c (finHi i) by ring]
      · simp only [subspacePoint, Fin.sum_univ_castSucc, Fin.val_last,
          testBit_self_two_pow_add u'.isLt, ↓reduceIte, Fin.val_castSucc,
          show ∀ j : Fin k, (2 ^ k + u'.val).testBit j.val = u'.val.testBit j.val from
            fun j => testBit_two_pow_add j.isLt, Fin.init_def]
        ring

/-- **Gate count of `subspaceAdditiveFftB2`:** at most `w * (w + 1) * (k * 2 ^ (k - 1))` XOR
gates. -/
theorem size_subspaceAdditiveFftB2_le (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (ω : BinaryField w) :
    (subspaceAdditiveFftB2 hw β ω).size ≤ w * (w + 1) * (k * 2 ^ (k - 1)) := by
  fun_induction subspaceAdditiveFftB2 hw β ω with
  | case1 => simp
  | case2 k _ _ splitIn mergeOut _ lam layer leftRec rightRec ihL ihR =>
    have hbf := Nat.mul_le_mul_left (2 ^ k) (size_singleButterflyB2_le hw lam)
    simp only [layer, leftRec, rightRec, splitIn, mergeOut, circuit_simps, Circuit.size_parallel,
      size_pairLayerB2, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    cases k with
    | zero => omega
    | succ k' =>
      simp only [Nat.add_sub_cancel] at ihL ihR
      have : 2 ^ (k' + 1) * (w * (w + 1)) + (w * (w + 1) * ((k' + 1) * 2 ^ k') +
          w * (w + 1) * ((k' + 1) * 2 ^ k')) =
          w * (w + 1) * ((k' + 1 + 1) * 2 ^ (k' + 1)) := by ring
      omega

/-- **Depth bound of `subspaceAdditiveFftB2`:** at most `k * (Nat.clog 2 w + 2)`. -/
theorem depth_subspaceAdditiveFftB2_le (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (ω : BinaryField w) :
    (subspaceAdditiveFftB2 hw β ω).depth ≤ k * (Nat.clog 2 w + 2) := by
  fun_induction subspaceAdditiveFftB2 hw β ω with
  | case1 => simp
  | case2 k _ _ splitIn mergeOut _ lam _ _ _ ihL ihR =>
    have hlay := (depth_pairLayerB2_le k _).trans (depth_singleButterflyB2_both_le hw lam).1
    circuit_bound [Circuit.parallel, splitIn, mergeOut]

/-- **Pure binary-XOR cost of `subspaceAdditiveFftB2`:** every gate has `binaryB2Cost = 1`. -/
theorem cost_binaryB2Cost_subspaceAdditiveFftB2 (hw : w ≠ 0)
    (β : Fin k → BinaryField w) (ω : BinaryField w) :
    (subspaceAdditiveFftB2 hw β ω).program.cost binaryB2Cost =
      (subspaceAdditiveFftB2 hw β ω).size := by
  fun_induction subspaceAdditiveFftB2 hw β ω with
  | case1 => simp [circuit_simps]
  | case2 k _ _ splitIn mergeOut _ _ layer leftRec rightRec ihL ihR =>
    simp only [layer, leftRec, rightRec, splitIn, mergeOut, circuit_simps,
      Circuit.cost_program_parallel, Circuit.size_parallel, cost_binaryB2Cost_pairLayerB2,
      cost_binaryB2Cost_singleButterflyB2, size_pairLayerB2, ihL, ihR]

private theorem eval_subspaceAdditive_both_inv (hw : w ≠ 0)
    (β : Fin k → BinaryField w) (ω : BinaryField w) :
    (∀ x, (subspaceAdditiveIfftB2 hw β ω).eval fullInterpretation
        ((subspaceAdditiveFftB2 hw β ω).eval fullInterpretation x) = x) ∧
      (∀ x, (subspaceAdditiveFftB2 hw β ω).eval fullInterpretation
        ((subspaceAdditiveIfftB2 hw β ω).eval fullInterpretation x) = x) := by
  fun_induction subspaceAdditiveFftB2 hw β ω with
  | case1 => simp [subspaceAdditiveIfftB2]
  | case2 k _ hsplit splitIn mergeOut _ lam _ _ _ ihL ihR =>
    have hpar {c₁ d₁ c₂ d₂ : Circuit (fullSignature 2 Bool) (2 ^ k * w) (2 ^ k * w)}
        (h1 : ∀ z, c₁.eval fullInterpretation (d₁.eval fullInterpretation z) = z)
        (h2 : ∀ z, c₂.eval fullInterpretation (d₂.eval fullInterpretation z) = z) (y) :
        mergeOut.eval fullInterpretation ((c₁.parallel c₂).eval fullInterpretation
          (splitIn.eval fullInterpretation (mergeOut.eval fullInterpretation
            ((d₁.parallel d₂).eval fullInterpretation
              (splitIn.eval fullInterpretation y))))) = y := by
      funext p
      obtain ⟨q, rfl⟩ : ∃ q, p = Fin.cast hsplit q := ⟨Fin.cast hsplit.symm p, Fin.ext rfl⟩
      simp only [splitIn, mergeOut, circuit_simps, Circuit.eval_parallel,
        show ∀ f : BitString _, (f ∘ Fin.cast hsplit.symm) ∘ Fin.cast hsplit = f from
          fun _ => funext fun _ => rfl,
        Fin.append_comp_castAdd, Fin.append_comp_natAdd, h1, h2, Fin.cast_cast, Fin.cast_refl,
        id_eq]
      induction q using Fin.addCases <;>
        simp only [Fin.append_left, Fin.append_right, Function.comp_apply]
    refine ⟨fun x => ?_, fun x => ?_⟩
    · simp only [subspaceAdditiveIfftB2, Circuit.eval_comp]
      rw [hpar ihL.1 ihR.1]
      exact eval_pairLayerB2_inv k _ _ (fun y => (eval_singleButterflyB2_both_inv hw lam y).1) x
    · simp only [subspaceAdditiveIfftB2, Circuit.eval_comp]
      rw [eval_pairLayerB2_inv k _ _ (fun y => (eval_singleButterflyB2_both_inv hw lam y).2)]
      exact hpar ihL.2 ihR.2 x

/-- **Left inverse (interpolation):** `subspaceAdditiveIfftB2` recovers the coefficients from the
evaluation vector of `subspaceAdditiveFftB2` ([LinChungHan2014]). -/
theorem eval_subspaceAdditiveIfftB2_fft (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (ω : BinaryField w) (x : BitString (2 ^ k * w)) :
    (subspaceAdditiveIfftB2 hw β ω).eval fullInterpretation
      ((subspaceAdditiveFftB2 hw β ω).eval fullInterpretation x) = x :=
  (eval_subspaceAdditive_both_inv hw β ω).1 x

/-- **Right inverse:** `subspaceAdditiveFftB2` evaluates the interpolated coefficients back to the
given values ([LinChungHan2014]). -/
theorem eval_subspaceAdditiveFftB2_ifft (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (ω : BinaryField w) (x : BitString (2 ^ k * w)) :
    (subspaceAdditiveFftB2 hw β ω).eval fullInterpretation
      ((subspaceAdditiveIfftB2 hw β ω).eval fullInterpretation x) = x :=
  (eval_subspaceAdditive_both_inv hw β ω).2 x

/-- **Gate count of `subspaceAdditiveIfftB2`:** at most `w * (w + 1) * (k * 2 ^ (k - 1))`. -/
theorem size_subspaceAdditiveIfftB2_le (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (ω : BinaryField w) :
    (subspaceAdditiveIfftB2 hw β ω).size ≤ w * (w + 1) * (k * 2 ^ (k - 1)) := by
  refine le_trans (le_of_eq ?_) (size_subspaceAdditiveFftB2_le hw β ω)
  fun_induction subspaceAdditiveIfftB2 hw β ω with
  | case1 => rfl
  | case2 k _ _ splitIn mergeOut _ lam invLayer leftRec rightRec ihL ihR =>
    simp only [subspaceAdditiveFftB2, lam, invLayer, leftRec, rightRec, splitIn, mergeOut,
      circuit_simps, Circuit.size_parallel, size_pairLayerB2, size_singleInvButterflyB2_eq,
      ihL, ihR]
    omega

/-- **Depth bound of `subspaceAdditiveIfftB2`:** at most `k * (Nat.clog 2 w + 2)`. -/
theorem depth_subspaceAdditiveIfftB2_le (hw : w ≠ 0) (β : Fin k → BinaryField w)
    (ω : BinaryField w) :
    (subspaceAdditiveIfftB2 hw β ω).depth ≤ k * (Nat.clog 2 w + 2) := by
  fun_induction subspaceAdditiveIfftB2 hw β ω with
  | case1 => simp
  | case2 k _ _ splitIn mergeOut _ lam _ _ _ ihL ihR =>
    have hlay := (depth_pairLayerB2_le k _).trans (depth_singleButterflyB2_both_le hw lam).2
    circuit_bound [Circuit.parallel, splitIn, mergeOut]

/-- **Full-field additive FFT correctness:** `fullFieldAdditiveFftB2 hw` evaluates at every element
`(BinaryField.equivFin hw).symm u` of `BinaryField w`. -/
theorem eval_fullFieldAdditiveFftB2 (hw : w ≠ 0)
    (c : Fin (2 ^ w) → BinaryField w) (u : Fin (2 ^ w)) :
    decodeFieldVec hw
      ((fullFieldAdditiveFftB2 hw).eval fullInterpretation (encodeFieldVec hw c)) u =
      (∑ i : Fin (2 ^ w), Polynomial.C (c i) * subspaceBasisPoly (BinaryField.basis hw) i).eval
        ((BinaryField.equivFin hw).symm u) := by
  suffices subspacePoint (BinaryField.basis hw) 0 u = (BinaryField.equivFin hw).symm u by
    rw [← this]
    exact eval_subspaceAdditiveFftB2 hw _ (BinaryField.basis hw).linearIndependent 0 c u
  change 0 + _ = (BinaryField.equivBits hw).symm ((BitString.equivFin w).symm u)
  rw [zero_add, BinaryField.equivBits_symm_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases h : u.val.testBit j.val <;> simp [BitString.equivFin_symm_apply, h]

end AdditiveFftProofs

end Cslib.Circuits.Boolean.SparsePolyShiftFFT
