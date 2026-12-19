/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.HQC.ByteField
public import CslibFrontier.Foundations.Data.Code.SystematicCyclic
public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ForneyDecoding
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.List.GetD
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Foundations.FieldTheory.Finite.CodeArithmetic
import CslibFrontier.Foundations.Data.Code.ShortenedReedSolomon

/-!
# The three HQC Reed–Solomon generators

[HQC2026] lists, for each security level, a shortened Reed–Solomon code over the HQC byte field
and the coefficients of its generator in the polynomial basis. Here each coefficient below the
leading one is a register tap, starting with the constant term.

The checks evaluate the published bytes at consecutive powers of byte `0x03` modulo `0x11b`.
Because these powers are distinct and the polynomial is monic, the evaluations determine it.

## Main definitions

* `Cslib.Crypto.HQC.HQCReedSolomonInstance.generatorBytes`: the published generator bytes.
* `Cslib.Crypto.HQC.HQCReedSolomonInstance.encode`: systematic register encoding, parity first
  and message last.

## Main results

* `Cslib.Crypto.HQC.HQCReedSolomonInstance.generator_eq_nodal`: each published generator is
  `(X - α) ⋯ (X - α ^ (2 t₁))` for `α` the byte `0x03`.
* `Cslib.Crypto.HQC.HQCReedSolomonInstance.minDist_range`: the codes have minimum distance
  exactly `2 t₁ + 1`, that is 31, 33 and 59.
* `Cslib.Crypto.HQC.HQCReedSolomonInstance.bmForneyDecode_encode`: the library's
  Berlekamp–Massey–Forney decoder corrects up to `t₁` symbol errors.

## References

* [HQC specification, version 5.1][HQC2026], §3.5.2, pp. 23–25: Definition 3.5.2, Table 6, the
  generator polynomials `g₁, g₃, g₅`, and systematic encoding.
-/

public section

namespace Cslib.Crypto.HQC

open Polynomial Finset Lagrange Code Code.SystematicCyclic Code.BerlekampMasseyBCHForney

/-- HQC parameter sets in [HQC2026, Table 6]. -/
inductive HQCReedSolomonInstance
  | hqc1
  | hqc3
  | hqc5

namespace HQCReedSolomonInstance

/-- Symbol error correction capacity `t₁`. -/
@[expose] def capacity : HQCReedSolomonInstance → ℕ
  | .hqc1 => 15
  | .hqc3 => 16
  | .hqc5 => 29

/-- Number of message bytes `k₁`. The block length is `k₁ + 2t₁`. -/
@[expose] def messageLength : HQCReedSolomonInstance → ℕ
  | .hqc1 => 16
  | .hqc3 => 24
  | .hqc5 => 32

/-- Low coefficients of `g₁, g₃, g₅` in [HQC2026, pp. 24–25], constant first.
The monic leading coefficient is implicit. -/
@[expose] def generatorBytes : HQCReedSolomonInstance → List GF256.Byte
  | .hqc1 =>
    [74, 81, 224, 114, 221, 115, 110, 88, 91, 151, 139, 151, 84, 184, 21, 242,
      97, 199, 87, 113, 104, 184, 197, 111, 89, 81, 156, 71, 128, 217]
  | .hqc3 =>
    [56, 180, 145, 30, 131, 105, 28, 60, 107, 33, 206, 184, 155, 249, 153, 231,
      112, 11, 231, 1, 144, 201, 71, 62, 8, 150, 142, 246, 33, 214, 26, 150]
  | .hqc5 =>
    [35, 203, 35, 52, 165, 121, 125, 73, 136, 42, 235, 82, 232, 122, 67, 98,
      51, 188, 230, 82, 164, 117, 103, 184, 209, 218, 244, 181, 122, 10, 25, 138,
      216, 182, 225, 145, 100, 244, 5, 142, 213, 238, 15, 150, 59, 28, 244, 222,
      252, 85, 125, 59, 52, 215, 180, 34, 173, 208]

/-- Horner evaluation of a low-degree-first list of coded field elements modulo `q`. -/
private def evalModCoeffs (l : List ℕ) (x q : ℕ) : ℕ :=
  l.foldr (fun a b => a ^^^ modCode (mulCode b x) q) 0

private theorem mk_polyOfCode_evalModCoeffs (l : List ℕ) (x q : ℕ) :
    AdjoinRoot.mk (polyOfCode q) (polyOfCode (evalModCoeffs l x q)) =
      eval (AdjoinRoot.mk (polyOfCode q) (polyOfCode x))
        (ofCoeffList (l.map fun a => AdjoinRoot.mk (polyOfCode q) (polyOfCode a))) := by
  unfold evalModCoeffs
  induction l with
  | nil => simp [polyOfCode_zero]
  | cons a l ih =>
    rw [List.foldr_cons, polyOfCode_xor, map_add, mk_polyOfCode_modCode, polyOfCode_mulCode,
      map_mul, ih, List.map_cons, ofCoeffList_cons, eval_add, eval_C, eval_mul, eval_X, mul_comm]

variable (p : HQCReedSolomonInstance)

private theorem length_bytes : p.generatorBytes.length = 2 * p.capacity := by
  cases p <;> decide

private theorem checks : ∀ i : Fin (2 * p.capacity),
    evalModCoeffs (p.generatorBytes.map Fin.val ++ [1])
      (powModCode 3 (1 + i.val) 0x11b) 0x11b = 0 := by
  cases p <;> decide +kernel

private theorem root (j : ℕ) (hj : j < 2 * p.capacity) :
    eval (hqcAlpha ^ (1 + j)) (ofCoeffList (p.generatorBytes.map GF256.field ++ [1])) = 0 := by
  have h := mk_polyOfCode_evalModCoeffs (p.generatorBytes.map Fin.val ++ [1])
    (powModCode 3 (1 + j) 0x11b) 0x11b
  rw [checks p ⟨j, hj⟩, polyOfCode_zero, map_zero, mk_polyOfCode_powModCode,
    ← leastIrreducible_eight, ← hqcAlpha_eq_mk,
    List.map_append, List.map_map, List.map_cons, List.map_nil, polyOfCode_one, map_one] at h
  have eq : GF256.field = (fun a => AdjoinRoot.mk (leastIrreducible 8) (polyOfCode a)) ∘
      (Fin.val : GF256.Byte → ℕ) := by
    funext a
    rw [GF256.field, GF256.equivBinaryField, BinaryField.equivFin_symm_eq_mk_polyOfCode]
    rfl
  rw [eq]
  exact h.symm

/-- Each published byte array, completed by the leading one, is exactly the product of the
linear factors with roots `α, …, α^(2t₁)`. The specification writes the factors `X + α^i`, which
in characteristic two are the `X - α^i` of `Lagrange.nodal`. -/
theorem generator_eq_nodal :
    ofCoeffList (p.generatorBytes.map GF256.field ++ [1]) =
      nodal (range (2 * p.capacity)) (fun j => hqcAlpha ^ (1 + j)) := by
  obtain ⟨hm, hd⟩ := monic_ofCoeffList_append_one (p.generatorBytes.map GF256.field)
  refine ForMathlib.Lagrange.eq_nodal_of_monic ?_ hm ?_ (fun j hj => p.root j (mem_range.mp hj))
  · have hr : 2 * p.capacity ≤ 255 := by cases p <;> decide
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have := pow_injOn_Iio_orderOf (x₁ := 1 + i) (x₂ := 1 + j)
      (Set.mem_Iio.mpr (by rw [orderOf_hqcAlpha]; omega))
      (Set.mem_Iio.mpr (by rw [orderOf_hqcAlpha]; omega)) he
    omega
  · rw [hd, List.length_map, length_bytes, card_range]

/-- Register encoding with the published bytes, parity first and message last. The register
subtracts the top cell from the incoming byte, which over the byte field is the specification's
XOR. -/
@[expose] noncomputable def encode (m : Fin p.messageLength → BinaryField 8) :
    Fin (p.messageLength + 2 * p.capacity) → BinaryField 8 :=
  SystematicCyclic.encode (p.messageLength + 2 * p.capacity)
    (fun i : Fin (2 * p.capacity) => GF256.field (p.generatorBytes.getD i.val 0)) m

private theorem taps :
    (fun i : Fin (2 * p.capacity) => GF256.field (p.generatorBytes.getD i.val 0)) =
      fun i : Fin (2 * p.capacity) =>
        (nodal (range (2 * p.capacity)) (fun j => hqcAlpha ^ (1 + j))).coeff i := by
  funext i
  have hi : i.val < p.generatorBytes.length := by rw [length_bytes]; exact i.isLt
  rw [← generator_eq_nodal, coeff_ofCoeffList, List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using hi),
    List.getElem_map]

private theorem roots (j : ℕ) (hj : j < 2 * p.capacity) :
    eval (hqcAlpha ^ (1 + j)) (nodal (range (2 * p.capacity)) (fun j => hqcAlpha ^ (1 + j))) = 0 :=
  eval_nodal_at_node (v := fun j => hqcAlpha ^ (1 + j)) (mem_range.mpr hj)

/-- Exact minimum distance of the shortened register code, including the parity positions. -/
theorem minDist_range :
    minDist (Set.range p.encode) = ((2 * p.capacity + 1 : ℕ) : ℕ∞) := by
  unfold encode
  rw [p.taps]
  exact minDist_range_encode nodal_monic (by rw [degree_nodal, card_range]) p.roots
    (by cases p <;> decide) le_rfl (by rw [orderOf_hqcAlpha]; cases p <;> decide)

/-- The library decoder recovers this register word with up to `t₁` symbol errors,
in arbitrary message and parity positions. -/
theorem bmForneyDecode_encode (m : Fin p.messageLength → BinaryField 8)
    (rx : Fin (p.messageLength + 2 * p.capacity) → BinaryField 8)
    (h : hammingDist rx (p.encode m) ≤ p.capacity) :
    bmForneyDecode (fun i => hqcAlpha ^ i.val) 1 p.capacity rx = p.encode m := by
  unfold encode at *
  rw [p.taps] at h ⊢
  exact SystematicCyclic.bmForneyDecode_encode nodal_monic (by rw [degree_nodal, card_range])
    p.roots le_rfl m le_rfl (by rw [orderOf_hqcAlpha]; cases p <;> decide) h

end HQCReedSolomonInstance
end Cslib.Crypto.HQC
