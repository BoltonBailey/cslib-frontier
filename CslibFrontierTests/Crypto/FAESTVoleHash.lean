/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.FAEST.VoleHash
public import CslibFrontier.Crypto.Protocols.FAEST.VoleHashExt
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity and Boundary Tests for FAEST `voleHash`

External-module tests for `CslibFrontier.Crypto.Protocols.FAEST.VoleHash`:

1. **Joint satisfiability of the 6-map hypothesis bundle `(enc₁, enc₂, emb, hemb, trunc, hsurj)`**:
   - Toy computable `ZMod 2` instantiation (`w₁ = 1, w₂ = 1, B = 1`) exercising both
     `voleHashCore_isDeltaUniversalHash_exact` (`lHat = 2`, bound `1 / 2 < 1`, plus concrete
     `decide`-verified key separation) and `voleHashCore_isDeltaUniversalHash_singleBlock`
     (`lHat = 1`, bound `1 / 4 < 1`).
   - Small asymmetric binary-field instantiation (`BinaryField 4`, `BinaryField 2`, `BitString 2`,
     `lHat = 8`) with distinct field sizes and proper truncation (`m₁ = 2, m₂ = 4`, bound
     `1 / 16 < 1`).
   - Concrete `faest128sVoleHashParams` (`λ = 128, B = 16, lHat = 1536`) instantiating
     `voleHashCore_isDeltaUniversalHash_exact`, `voleHashCore_isDeltaUniversalHash_spec`, and
     `voleHashCore_isDeltaUniversalHash_scaled` with positive collision probability strictly below
     the bound `< 1`.
   - Concrete `faest256sVoleHashParams` (`λ = 256, B = 16, lHat = 3616`) instantiating
     `voleHashCore_isDeltaUniversalHash_spec` with positive collision probability strictly below
     the bound `< 1`.
2. **Negative and boundary vacuity-guard tests**:
   - `BitString 0` is a subsingleton, causing unguarded `IsDeltaUniversalHash` on `lHat = 0` to
     hold vacuously even for `ε = 0`; `VoleHashParams.Valid` rejects `lHat = 0`.
   - `p.lambdaBits < p.tailBitsB` contradicts `hcardB : Fintype.card G_B = 2 ^ p.tailBitsB` and
     `Function.Surjective trunc`; `VoleHashParams.Valid` rejects every `p.lambdaBits < p.tailBitsB`
     as well as the sharp boundary violations `tailBitsB = 51` and `lHat = 8193`.
-/

public section

namespace CslibFrontierTests.Crypto.FAESTVoleHash

open Cslib Cslib.Probability Cslib.Crypto.FAEST
open scoped ENNReal

/-! ### 1. Toy Computable `ZMod 2` Witnesses (`w₁ = w₂ = B = 1`) -/

/-- Additive equivalence `BitString 1 ≃+ ZMod 2` for small computable `voleHashCore` tests. -/
def zmod2Enc : BitString 1 ≃+ ZMod 2 :=
  (AddEquiv.funUnique (Fin 1) Bool).trans BitString.bitEquiv.symm.toAddEquiv

/-- Concrete 2-block `ZMod 2` instantiation of `voleHashCore_isDeltaUniversalHash_exact`
(`lHat = 2, w₁ = w₂ = B = 1`): achieves exact bound `1 / 2 < 1`, positive collision probability,
and a decidably separating key. -/
theorem zmod2_twoBlock_voleHashCore_exact_nonvacuous :
    IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey (ZMod 2) (ZMod 2)))
      (voleHashCore (lHat := 2) zmod2Enc zmod2Enc
        (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)))
      ((2 : ℝ≥0∞)⁻¹) ∧
    ∃ x y : BitString 2, x ≠ y ∧
      0 < (PMF.uniformOfFintype (VoleHashKey (ZMod 2) (ZMod 2))).toOuterMeasure
        {k | voleHashCore (lHat := 2) zmod2Enc zmod2Enc
              (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)) k x -
            voleHashCore (lHat := 2) zmod2Enc zmod2Enc
              (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)) k y = 0} ∧
      ∃ k : VoleHashKey (ZMod 2) (ZMod 2),
        voleHashCore (lHat := 2) zmod2Enc zmod2Enc
          (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)) k x ≠
        voleHashCore (lHat := 2) zmod2Enc zmod2Enc
          (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)) k y := by
  classical
  have haxu := voleHashCore_isDeltaUniversalHash_exact (lHat := 2) (by decide)
    zmod2Enc zmod2Enc (AddMonoidHom.id (ZMod 2)) Function.injective_id
    (AddMonoidHom.id (ZMod 2)) Function.surjective_id
  have hbound :
      ((((ceilDiv 2 1 - 1) * (ceilDiv 2 1 - 1) : ℕ) : ℝ≥0∞) /
          ((Fintype.card (ZMod 2) : ℝ≥0∞) * (Fintype.card (ZMod 2) : ℝ≥0∞)) +
        ((Fintype.card (ZMod 2) : ℝ≥0∞) * (Fintype.card (ZMod 2) : ℝ≥0∞))⁻¹) =
        (2 : ℝ≥0∞)⁻¹ := by
    have hceil : (ceilDiv 2 1 - 1) * (ceilDiv 2 1 - 1) = 1 := by decide
    rw [hceil, ZMod.card, Nat.cast_one, one_div, Nat.cast_ofNat]
    have h4 : (2 : ℝ≥0∞) * 2 = 4 := by norm_num
    rw [h4, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]
  rw [hbound] at haxu
  let x : BitString 2 := fun _ => false
  let y : BitString 2 := fun _ => true
  have hxy : x ≠ y := fun h => Bool.false_ne_true (congrFun h 0)
  let k0 : VoleHashKey (ZMod 2) (ZMod 2) := ⟨0, 0, 0, 0, 0, 0⟩
  have hpos :
      0 < (PMF.uniformOfFintype (VoleHashKey (ZMod 2) (ZMod 2))).toOuterMeasure
        {k | voleHashCore (lHat := 2) zmod2Enc zmod2Enc
              (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)) k x -
            voleHashCore (lHat := 2) zmod2Enc zmod2Enc
              (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)) k y = 0} := by
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono (s := {k0}) fun k hk => ?_)
    · rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
      exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    · rw [Set.mem_singleton_iff.mp hk]
      simp only [Set.mem_ofPred_eq, voleHashCore, k0, zero_mul, add_zero, map_zero, sub_self]
  refine ⟨haxu, x, y, hxy, hpos, ⟨1, 0, 1, 0, 0, 0⟩, fun h => ?_⟩
  have h1 := congrArg Prod.fst h
  simp only [voleHashCore, splitBlocks, ceilDiv, coeffPolyHash, Fin.foldl_succ, Fin.foldl_zero,
    AddMonoidHom.id_apply, zmod2Enc, AddEquiv.trans_apply, AddEquiv.funUnique_apply,
    BitString.bitEquiv, x, y] at h1
  revert h1
  decide

/-- Concrete single-block `ZMod 2` instantiation of `voleHashCore_isDeltaUniversalHash_singleBlock`
(`lHat = 1, secBits = 1, tailB = 1`): achieves exact bound `1 / 4 < 1` with positive collision
probability on distinct `BitString 1` inputs. -/
theorem zmod2_singleBlock_voleHashCore_nonvacuous :
    IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey (ZMod 2) (ZMod 2)))
      (voleHashCore (lHat := 1) zmod2Enc zmod2Enc
        (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)))
      (((2 : ℝ≥0∞) ^ (1 + 1))⁻¹) ∧
    ∃ x y : BitString 1, x ≠ y ∧
      0 < (PMF.uniformOfFintype (VoleHashKey (ZMod 2) (ZMod 2))).toOuterMeasure
        {k | voleHashCore (lHat := 1) zmod2Enc zmod2Enc
              (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)) k x -
            voleHashCore (lHat := 1) zmod2Enc zmod2Enc
              (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)) k y = 0} ∧
      (((2 : ℝ≥0∞) ^ (1 + 1))⁻¹) < 1 := by
  classical
  have haxu := voleHashCore_isDeltaUniversalHash_singleBlock (secBits := 1) (tailB := 1)
    (lHat := 1) (w₂ := 1) le_rfl le_rfl le_rfl (by decide) zmod2Enc zmod2Enc
    (AddMonoidHom.id (ZMod 2)) Function.injective_id
    (AddMonoidHom.id (ZMod 2)) Function.surjective_id
  let x : BitString 1 := fun _ => false
  let y : BitString 1 := fun _ => true
  have hxy : x ≠ y := fun h => Bool.false_ne_true (congrFun h 0)
  let k0 : VoleHashKey (ZMod 2) (ZMod 2) := ⟨0, 0, 0, 0, 0, 0⟩
  have hpos :
      0 < (PMF.uniformOfFintype (VoleHashKey (ZMod 2) (ZMod 2))).toOuterMeasure
        {k | voleHashCore (lHat := 1) zmod2Enc zmod2Enc
              (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)) k x -
            voleHashCore (lHat := 1) zmod2Enc zmod2Enc
              (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)) k y = 0} := by
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono (s := {k0}) fun k hk => ?_)
    · rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
      exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    · rw [Set.mem_singleton_iff.mp hk]
      simp only [Set.mem_ofPred_eq, voleHashCore, k0, zero_mul, add_zero, map_zero, sub_self]
  have hlt1 : ((2 : ℝ≥0∞) ^ (1 + 1))⁻¹ < 1 := by
    rw [ENNReal.inv_lt_one]
    norm_num
  exact ⟨haxu, x, y, hxy, hpos, hlt1⟩

/-! ### 2. Asymmetric Binary-Field Witness (`BinaryField 4`, `BinaryField 2`, `BitString 2`) -/

/-- Additive equivalence `BitString 4 ≃+ BinaryField 4` for the small asymmetric witness. -/
noncomputable def smallEnc1 : BitString 4 ≃+ BinaryField 4 :=
  (BinaryField.equivBits (w := 4) (by decide)).symm

/-- Additive equivalence `BitString 2 ≃+ BinaryField 2` for the small asymmetric witness. -/
noncomputable def smallEnc2 : BitString 2 ≃+ BinaryField 2 :=
  (BinaryField.equivBits (w := 2) (by decide)).symm

/-- Injective zero-extension embedding `BinaryField 2 →+ BinaryField 4`. -/
noncomputable def smallEmb : BinaryField 2 →+ BinaryField 4 where
  toFun y := smallEnc1 (BitString.zeroExtend (d := 2) (d' := 4) (smallEnc2.symm y))
  map_zero' := by
    have hz : BitString.zeroExtend (d := 2) (d' := 4) (0 : BitString 2) = 0 := by
      funext i
      dsimp only [BitString.zeroExtend]
      split_ifs <;> rfl
    rw [map_zero, hz, map_zero]
  map_add' y₁ y₂ := by
    have hze : ∀ a b : BitString 2,
        BitString.zeroExtend (d := 2) (d' := 4) (a + b) =
          BitString.zeroExtend (d := 2) (d' := 4) a +
          BitString.zeroExtend (d := 2) (d' := 4) b := by
      intro a b
      funext i
      dsimp only [BitString.zeroExtend, Pi.add_apply]
      split_ifs <;> rfl
    rw [map_add, hze, map_add]

/-- Injectivity of `smallEmb`. -/
theorem smallEmb_injective : Function.Injective smallEmb :=
  smallEnc1.injective.comp
    ((BitString.zeroExtend_injective (by omega : 2 ≤ 4)).comp smallEnc2.symm.injective)

/-- Surjective 2-bit truncation `BinaryField 4 →+ BitString 2`. -/
noncomputable def smallTrunc : BinaryField 4 →+ BitString 2 where
  toFun x i := smallEnc1.symm x (Fin.castLE (by omega) i)
  map_zero' := by
    funext i
    rw [map_zero]
    rfl
  map_add' x y := by
    funext i
    rw [map_add]
    rfl

/-- Surjectivity of `smallTrunc`. -/
theorem smallTrunc_surjective : Function.Surjective smallTrunc := by
  intro g
  refine ⟨smallEnc1 (BitString.zeroExtend (d := 2) (d' := 4) g), funext fun i => ?_⟩
  simp only [smallTrunc, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.symm_apply_apply]
  dsimp only [BitString.zeroExtend]
  have hlt : (Fin.castLE (by omega : 2 ≤ 4) i).val < 2 := i.isLt
  simp only [hlt, ↓reduceDIte]
  rfl

/-- Concrete asymmetric instantiation of `voleHashCore_isDeltaUniversalHash_exact` over
`BinaryField 4`, `BinaryField 2`, and `BitString 2` at `lHat = 8` (`m₁ = 2, m₂ = 4`): achieves
exact bound `(1 * 3) / (16 * 4) + (16 * 4)⁻¹ = 1 / 16 < 1` with positive collision probability. -/
theorem smallBinaryField_voleHashCore_exact_nonvacuous :
    IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey (BinaryField 4) (BinaryField 2)))
      (voleHashCore (lHat := 8) smallEnc1 smallEnc2 smallEmb smallTrunc)
      ((16 : ℝ≥0∞)⁻¹) ∧
    ∃ x y : BitString 8, x ≠ y ∧
      0 < (PMF.uniformOfFintype (VoleHashKey (BinaryField 4) (BinaryField 2))).toOuterMeasure
        {k | voleHashCore (lHat := 8) smallEnc1 smallEnc2 smallEmb smallTrunc k x -
            voleHashCore (lHat := 8) smallEnc1 smallEnc2 smallEmb smallTrunc k y = 0} ∧
      (16 : ℝ≥0∞)⁻¹ < 1 := by
  classical
  have haxu := voleHashCore_isDeltaUniversalHash_exact (lHat := 8) (by decide)
    smallEnc1 smallEnc2 smallEmb smallEmb_injective smallTrunc smallTrunc_surjective
  have hbound :
      ((((ceilDiv 8 4 - 1) * (ceilDiv 8 2 - 1) : ℕ) : ℝ≥0∞) /
          ((Fintype.card (BinaryField 4) : ℝ≥0∞) * (Fintype.card (BinaryField 2) : ℝ≥0∞)) +
        ((Fintype.card (BinaryField 4) : ℝ≥0∞) * (Fintype.card (BitString 2) : ℝ≥0∞))⁻¹) =
        (16 : ℝ≥0∞)⁻¹ := by
    have hnum : (ceilDiv 8 4 - 1) * (ceilDiv 8 2 - 1) = 3 := by decide
    rw [hnum, BinaryField.card (w := 4) (by decide), BinaryField.card (w := 2) (by decide),
      BitString.card]
    have h64 : (((2 ^ 4 : ℕ) : ℝ≥0∞) * ((2 ^ 2 : ℕ) : ℝ≥0∞)) = 64 := by norm_num
    rw [h64, div_eq_mul_inv, show (64 : ℝ≥0∞) = 4 * 16 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
    have hsum : ((3 : ℕ) : ℝ≥0∞) * ((4 : ℝ≥0∞)⁻¹ * (16 : ℝ≥0∞)⁻¹) +
        (4 : ℝ≥0∞)⁻¹ * (16 : ℝ≥0∞)⁻¹ =
        (4 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ * (16 : ℝ≥0∞)⁻¹ := by
      have h3 : ((3 : ℕ) : ℝ≥0∞) + 1 = 4 := by norm_num
      rw [← h3, add_mul, one_mul, add_mul, mul_assoc]
    rw [hsum, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]
  rw [hbound] at haxu
  let x : BitString 8 := 0
  let y : BitString 8 := fun _ => true
  have hxy : x ≠ y := fun h => Bool.false_ne_true (congrFun h ⟨0, by decide⟩)
  let k0 : VoleHashKey (BinaryField 4) (BinaryField 2) := ⟨0, 0, 0, 0, 0, 0⟩
  have hpos :
      0 < (PMF.uniformOfFintype (VoleHashKey (BinaryField 4) (BinaryField 2))).toOuterMeasure
        {k | voleHashCore (lHat := 8) smallEnc1 smallEnc2 smallEmb smallTrunc k x -
            voleHashCore (lHat := 8) smallEnc1 smallEnc2 smallEmb smallTrunc k y = 0} := by
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono (s := {k0}) fun k hk => ?_)
    · rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
      exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    · rw [Set.mem_singleton_iff.mp hk]
      simp only [Set.mem_ofPred_eq, voleHashCore, k0, zero_mul, add_zero, map_zero, sub_self]
  have hlt1 : (16 : ℝ≥0∞)⁻¹ < 1 := by
    rw [ENNReal.inv_lt_one]
    norm_num
  exact ⟨haxu, x, y, hxy, hpos, hlt1⟩

/-! ### 3. Concrete FAEST-128s and FAEST-256s Witnesses -/

private theorem inv_two_pow_lt_inv_two {k : ℕ} (hk : 1 < k) :
    ((2 : ℝ≥0∞) ^ k)⁻¹ < (2 : ℝ≥0∞)⁻¹ :=
  ENNReal.inv_lt_inv.mpr <| by
    have hnat : 2 < 2 ^ k := by
      simpa only [pow_one] using Nat.pow_lt_pow_right (by decide : 1 < 2) hk
    exact_mod_cast hnat

/-- Concrete FAEST-128s instantiation of `voleHashCore_isDeltaUniversalHash_exact`,
`voleHashCore_isDeltaUniversalHash_spec`, and `voleHashCore_isDeltaUniversalHash_scaled` on
`faest128sVoleHashParams` (`λ = 128, B = 16, lHat = 1536`), with a non-vacuous pair of distinct
inputs satisfying `0 < collisionProb ≤ 2 ^ (-144) + 2 ^ (-179) < 1`. -/
theorem faest128s_voleHashCore_exact_spec_scaled_nonvacuous :
    IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey (BinaryField 128) (BinaryField 64)))
      (voleHashCore (lHat := faest128sVoleHashParams.lHat)
        faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc)
      (((253 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 192) + ((2 : ℝ≥0∞) ^ 144)⁻¹) ∧
    IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey (BinaryField 128) (BinaryField 64)))
      (voleHashCore (lHat := faest128sVoleHashParams.lHat)
        faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc)
      (((2 : ℝ≥0∞) ^ (128 + 16))⁻¹ + ((2 : ℝ≥0∞) ^ (128 + 51))⁻¹) ∧
    IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey (BinaryField 128) (BinaryField 64)))
      (voleHashCore (lHat := faest128sVoleHashParams.lHat)
        faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc)
      (((12 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (128 + 16))⁻¹) ∧
    ∃ x y : BitString faest128sVoleHashParams.lHat, x ≠ y ∧
      0 < (PMF.uniformOfFintype (VoleHashKey (BinaryField 128) (BinaryField 64))).toOuterMeasure
        {k | voleHashCore (lHat := faest128sVoleHashParams.lHat)
              faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k x -
            voleHashCore (lHat := faest128sVoleHashParams.lHat)
              faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k y = 0} ∧
      ((2 : ℝ≥0∞) ^ (128 + 16))⁻¹ + ((2 : ℝ≥0∞) ^ (128 + 51))⁻¹ < 1 := by
  classical
  have hexact := voleHashCore_isDeltaUniversalHash_exact
    (lHat := faest128sVoleHashParams.lHat) (by decide)
    faest128sEnc1 faest128sEnc2 faest128sEmb faest128sEmb_injective
    faest128sTrunc faest128sTrunc_surjective
  have hexact_eq :
      ((((ceilDiv faest128sVoleHashParams.lHat 128 - 1) *
            (ceilDiv faest128sVoleHashParams.lHat 64 - 1) : ℕ) : ℝ≥0∞) /
          ((Fintype.card (BinaryField 128) : ℝ≥0∞) * (Fintype.card (BinaryField 64) : ℝ≥0∞)) +
        ((Fintype.card (BinaryField 128) : ℝ≥0∞) * (Fintype.card (BitString 16) : ℝ≥0∞))⁻¹) =
        (((253 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 192) + ((2 : ℝ≥0∞) ^ 144)⁻¹) := by
    have hnum : (ceilDiv faest128sVoleHashParams.lHat 128 - 1) *
        (ceilDiv faest128sVoleHashParams.lHat 64 - 1) = 253 := by decide
    rw [hnum, BinaryField.card (w := 128) (by decide), BinaryField.card (w := 64) (by decide),
      BitString.card, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, ← pow_add, ← pow_add]
    simp only [Nat.cast_ofNat]
  rw [hexact_eq] at hexact
  have hspec := voleHashCore_isDeltaUniversalHash_spec (F₁ := BinaryField 128)
    (F₂ := BinaryField 64) (G_B := BitString 16) (p := faest128sVoleHashParams)
    faest128sVoleHashParams_valid BitString.card faest128sEnc1 faest128sEnc2
    faest128sEmb faest128sEmb_injective faest128sTrunc faest128sTrunc_surjective
  have hscaled := voleHashCore_isDeltaUniversalHash_scaled (F₁ := BinaryField 128)
    (F₂ := BinaryField 64) (G_B := BitString 16) (p := faest128sVoleHashParams)
    faest128sVoleHashParams_valid BitString.card faest128sEnc1 faest128sEnc2
    faest128sEmb faest128sEmb_injective faest128sTrunc faest128sTrunc_surjective
  have hceil12 : ceilDiv faest128sVoleHashParams.lHat faest128sVoleHashParams.lambdaBits = 12 := by
    decide
  rw [hceil12] at hscaled
  let x : BitString faest128sVoleHashParams.lHat := 0
  let y : BitString faest128sVoleHashParams.lHat := fun _ => true
  have hxy : x ≠ y := fun h => Bool.false_ne_true (congrFun h ⟨0, by decide⟩)
  let k0 : VoleHashKey (BinaryField 128) (BinaryField 64) := ⟨0, 0, 0, 0, 0, 0⟩
  have hpos :
      0 < (PMF.uniformOfFintype (VoleHashKey (BinaryField 128) (BinaryField 64))).toOuterMeasure
        {k | voleHashCore (lHat := faest128sVoleHashParams.lHat)
              faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k x -
            voleHashCore (lHat := faest128sVoleHashParams.lHat)
              faest128sEnc1 faest128sEnc2 faest128sEmb faest128sTrunc k y = 0} := by
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono (s := {k0}) fun k hk => ?_)
    · rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
      exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    · rw [Set.mem_singleton_iff.mp hk]
      simp only [Set.mem_ofPred_eq, voleHashCore, k0, zero_mul, add_zero, map_zero, sub_self]
  have hlt1 : ((2 : ℝ≥0∞) ^ (128 + 16))⁻¹ + ((2 : ℝ≥0∞) ^ (128 + 51))⁻¹ < 1 :=
    (ENNReal.add_lt_add (inv_two_pow_lt_inv_two (by decide))
      (inv_two_pow_lt_inv_two (by decide))).trans_eq ENNReal.inv_two_add_inv_two
  exact ⟨hexact, hspec, hscaled, x, y, hxy, hpos, hlt1⟩

/-- Injective zero-extension embedding `BinaryField 64 →+ BinaryField 256` for FAEST-256s. -/
noncomputable def faest256sEmb : BinaryField 64 →+ BinaryField 256 where
  toFun y := faest256sEnc1 (BitString.zeroExtend (d := 64) (d' := 256) (faest128sEnc2.symm y))
  map_zero' := by
    have hz : BitString.zeroExtend (d := 64) (d' := 256) (0 : BitString 64) = 0 := by
      funext i
      dsimp only [BitString.zeroExtend]
      split_ifs <;> rfl
    rw [map_zero, hz, map_zero]
  map_add' y₁ y₂ := by
    have hze : ∀ a b : BitString 64,
        BitString.zeroExtend (d := 64) (d' := 256) (a + b) =
          BitString.zeroExtend (d := 64) (d' := 256) a +
          BitString.zeroExtend (d := 64) (d' := 256) b := by
      intro a b
      funext i
      dsimp only [BitString.zeroExtend, Pi.add_apply]
      split_ifs <;> rfl
    rw [map_add, hze, map_add]

/-- Injectivity of `faest256sEmb`. -/
theorem faest256sEmb_injective : Function.Injective faest256sEmb :=
  faest256sEnc1.injective.comp
    ((BitString.zeroExtend_injective (by omega : 64 ≤ 256)).comp faest128sEnc2.symm.injective)

/-- Surjective 16-bit tail truncation `BinaryField 256 →+ BitString 16` for FAEST-256s. -/
noncomputable def faest256sTrunc : BinaryField 256 →+ BitString 16 where
  toFun x i := faest256sEnc1.symm x (Fin.castLE (by omega) i)
  map_zero' := by
    funext i
    rw [map_zero]
    rfl
  map_add' x y := by
    funext i
    rw [map_add]
    rfl

/-- Surjectivity of `faest256sTrunc`. -/
theorem faest256sTrunc_surjective : Function.Surjective faest256sTrunc := by
  intro g
  refine ⟨faest256sEnc1 (BitString.zeroExtend (d := 16) (d' := 256) g), funext fun i => ?_⟩
  simp only [faest256sTrunc, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.symm_apply_apply]
  dsimp only [BitString.zeroExtend]
  have hlt : (Fin.castLE (by omega : 16 ≤ 256) i).val < 16 := i.isLt
  simp only [hlt, ↓reduceDIte]
  rfl

/-- Concrete FAEST-256s instantiation of `voleHashCore_isDeltaUniversalHash_spec` on
`faest256sVoleHashParams` (`λ = 256, B = 16, lHat = 3616`), with positive collision probability
strictly below `2 ^ (-272) + 2 ^ (-307) < 1`. -/
theorem faest256s_voleHashCore_spec_nonvacuous :
    IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey (BinaryField 256) (BinaryField 64)))
      (voleHashCore (lHat := faest256sVoleHashParams.lHat)
        faest256sEnc1 faest128sEnc2 faest256sEmb faest256sTrunc)
      (((2 : ℝ≥0∞) ^ (256 + 16))⁻¹ + ((2 : ℝ≥0∞) ^ (256 + 51))⁻¹) ∧
    ∃ x y : BitString faest256sVoleHashParams.lHat, x ≠ y ∧
      0 < (PMF.uniformOfFintype (VoleHashKey (BinaryField 256) (BinaryField 64))).toOuterMeasure
        {k | voleHashCore (lHat := faest256sVoleHashParams.lHat)
              faest256sEnc1 faest128sEnc2 faest256sEmb faest256sTrunc k x -
            voleHashCore (lHat := faest256sVoleHashParams.lHat)
              faest256sEnc1 faest128sEnc2 faest256sEmb faest256sTrunc k y = 0} ∧
      ((2 : ℝ≥0∞) ^ (256 + 16))⁻¹ + ((2 : ℝ≥0∞) ^ (256 + 51))⁻¹ < 1 := by
  classical
  have hspec := voleHashCore_isDeltaUniversalHash_spec (F₁ := BinaryField 256)
    (F₂ := BinaryField 64) (G_B := BitString 16) (p := faest256sVoleHashParams)
    faest256sVoleHashParams_valid BitString.card faest256sEnc1 faest128sEnc2
    faest256sEmb faest256sEmb_injective faest256sTrunc faest256sTrunc_surjective
  let x : BitString faest256sVoleHashParams.lHat := 0
  let y : BitString faest256sVoleHashParams.lHat := fun _ => true
  have hxy : x ≠ y := fun h => Bool.false_ne_true (congrFun h ⟨0, by decide⟩)
  let k0 : VoleHashKey (BinaryField 256) (BinaryField 64) := ⟨0, 0, 0, 0, 0, 0⟩
  have hpos :
      0 < (PMF.uniformOfFintype (VoleHashKey (BinaryField 256) (BinaryField 64))).toOuterMeasure
        {k | voleHashCore (lHat := faest256sVoleHashParams.lHat)
              faest256sEnc1 faest128sEnc2 faest256sEmb faest256sTrunc k x -
            voleHashCore (lHat := faest256sVoleHashParams.lHat)
              faest256sEnc1 faest128sEnc2 faest256sEmb faest256sTrunc k y = 0} := by
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono (s := {k0}) fun k hk => ?_)
    · rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
      exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    · rw [Set.mem_singleton_iff.mp hk]
      simp only [Set.mem_ofPred_eq, voleHashCore, k0, zero_mul, add_zero, map_zero, sub_self]
  have hlt1 : ((2 : ℝ≥0∞) ^ (256 + 16))⁻¹ + ((2 : ℝ≥0∞) ^ (256 + 51))⁻¹ < 1 :=
    (ENNReal.add_lt_add (inv_two_pow_lt_inv_two (by decide))
      (inv_two_pow_lt_inv_two (by decide))).trans_eq ENNReal.inv_two_add_inv_two
  exact ⟨hspec, x, y, hxy, hpos, hlt1⟩

/-! ### 4. Negative and Boundary Tests for Vacuity Guards -/

/-- `BitString 0` is a subsingleton, so `IsDeltaUniversalHash` on `lHat = 0` holds vacuously even
with `ε = 0`; this demonstrates why `1 ≤ lHat` is required on `voleHashCore` AXU theorems. -/
theorem bitString_zero_subsingleton_vacuous_axu :
    (∀ x y : BitString 0, x = y) ∧
    IsDeltaUniversalHash (PMF.uniformOfFintype (VoleHashKey (ZMod 2) (ZMod 2)))
      (voleHashCore (lHat := 0) zmod2Enc zmod2Enc
        (AddMonoidHom.id (ZMod 2)) (AddMonoidHom.id (ZMod 2)))
      0 :=
  ⟨fun _ _ => funext fun i => Fin.elim0 i, fun _ _ hxy => (hxy (funext fun i => Fin.elim0 i)).elim⟩

/-- Any parameter record with `lHat = 0` is rejected by `VoleHashParams.Valid`. -/
theorem not_valid_of_lHat_eq_zero (p : VoleHashParams) (h0 : p.lHat = 0) : ¬ p.Valid := by
  intro hv
  rcases hv with ⟨_, _, _, hl1, _⟩
  omega

/-- Concrete rejection of `lHat = 0` on otherwise FAEST-128s parameters. -/
theorem invalid_lHat_zero_concrete :
    ¬ ({ lambdaBits := 128, tailBitsB := 16, subFieldBits := 64, lHat := 0 } :
      VoleHashParams).Valid :=
  not_valid_of_lHat_eq_zero _ rfl

/-- When `p.lambdaBits < p.tailBitsB`, `Fintype.card G_B = 2 ^ p.tailBitsB` contradicts
`Function.Surjective trunc` because `|G_B| > |F₁|`. -/
theorem not_surjective_trunc_of_lambdaBits_lt_tailBitsB
    {F₁ G_B : Type} [AddCommGroup F₁] [AddCommGroup G_B] [Fintype G_B]
    {p : VoleHashParams} (hlt : p.lambdaBits < p.tailBitsB)
    (hcardB : Fintype.card G_B = 2 ^ p.tailBitsB)
    (enc₁ : BitString p.lambdaBits ≃+ F₁) (trunc : F₁ →+ G_B) :
    ¬ Function.Surjective trunc := by
  intro hsurj
  let : Fintype F₁ := Fintype.ofEquiv (BitString p.lambdaBits) enc₁.toEquiv
  have hle : Fintype.card G_B ≤ Fintype.card F₁ := Fintype.card_le_of_surjective trunc hsurj
  have hcard1 : Fintype.card F₁ = 2 ^ p.lambdaBits := by
    rw [← Fintype.card_congr enc₁.toEquiv, BitString.card]
  rw [hcardB, hcard1] at hle
  exact Nat.not_lt.mpr hle (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt)

/-- Any parameter record with `p.lambdaBits < p.tailBitsB` is rejected by `VoleHashParams.Valid`. -/
theorem not_valid_of_lambdaBits_lt_tailBitsB (p : VoleHashParams)
    (hlt : p.lambdaBits < p.tailBitsB) : ¬ p.Valid := fun hv =>
  Nat.not_le.mpr hlt hv.tailBitsB_le_lambdaBits

/-- Concrete rejection of `tailBitsB = 129 > lambdaBits = 128` by `VoleHashParams.Valid`. -/
theorem invalid_tailBitsB_gt_lambdaBits_concrete :
    ¬ ({ lambdaBits := 128, tailBitsB := 129, subFieldBits := 64, lHat := 1536 } :
      VoleHashParams).Valid :=
  not_valid_of_lambdaBits_lt_tailBitsB _ (by decide)

/-- Concrete rejection of `tailBitsB = 51` (just above the `tailBitsB ≤ 50` cap). -/
theorem invalid_tailBitsB_51_concrete :
    ¬ ({ lambdaBits := 128, tailBitsB := 51, subFieldBits := 64, lHat := 1536 } :
      VoleHashParams).Valid := by
  dsimp only [VoleHashParams.Valid, maxVoleHashBits]
  omega

/-- Concrete rejection of `lHat = 8193` (just above `maxVoleHashBits = 2 ^ 13 = 8192`). -/
theorem invalid_lHat_8193_concrete :
    ¬ ({ lambdaBits := 128, tailBitsB := 16, subFieldBits := 64, lHat := 8193 } :
      VoleHashParams).Valid := by
  dsimp only [VoleHashParams.Valid, maxVoleHashBits]
  omega

end CslibFrontierTests.Crypto.FAESTVoleHash

end
