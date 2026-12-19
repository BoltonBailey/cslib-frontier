/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.GaloisRingArithmetic
public import CslibFrontier.Crypto.Computational.LWE.KeyGen
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Regularity
public import CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA
public import CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA.Word.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.PolyTime.GaloisRingUnits
import CslibFrontier.Foundations.Data.Fin.Prod
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.List.GetD

/-!
# Internal binary codecs, Galois-ring FRD arithmetic, PK builder, and decryption core

Private implementation substrate shared by `MicciancioPeikertCCA.Word.Internal.Bridge` and
`MicciancioPeikertCCA.Word` (imported privately so none of these helpers leak into the public API).
-/

public section

namespace Cslib.Crypto.Protocols.MP12.WordInternal

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.MP12
  Cslib.Crypto.LWE.Trapdoor Cslib.Probability Cslib.BitString Polynomial Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix

/-! ### Bit-lifted polynomials and typed parameter family -/

/-- Lift lower `𝔽₂` polynomial coefficients to `2 ^ w - 1` or `0` modulo `2 ^ w`. -/
@[expose] def flLift (w : ℕ) (bits : List Bool) : List ℕ :=
  bits.map fun b => if b then 2 ^ w - 1 else 0

/-- Lifting preserves coefficient list length. -/
theorem length_flLift (w : ℕ) (bits : List Bool) :
    (flLift w bits).length = bits.length := by
  simp [flLift]

private theorem getD_flLift (w : ℕ) (bits : List Bool) (i : ℕ) :
    (flLift w bits).getD i 0 = if bits.getD i false then 2 ^ w - 1 else 0 := by
  rw [flLift, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bits[i]? <;> simp

private theorem map_monicOf_flLift_mod2 {w : ℕ} (hw : 1 ≤ w) (bits : List Bool) :
    (GaloisRingArith.monicOf (flLift w bits)).map (Int.castRingHom (ZMod 2)) =
      polyOfBits bits := by
  rw [GaloisRingArith.map_monicOf, polyOfBits, length_flLift]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [getD_flLift]
  cases bits.getD i false
  · simp
  · have h2 : ((2 ^ w - 1 : ℕ) : ZMod 2) = 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, ZMod.natCast_self 2, zero_pow (by omega)]
      decide
    simp [h2]

/-- `polyOfBits bits` has degree `bits.length`. -/
theorem polyOfBits_natDegree (bits : List Bool) : (polyOfBits bits).natDegree = bits.length := by
  rw [← map_monicOf_flLift_mod2 (w := 1) le_rfl bits,
    (GaloisRingArith.monic_monicOf _).natDegree_map, GaloisRingArith.natDegree_monicOf,
    length_flLift]

/-- An irreducible `polyOfBits bits` has positive bit length. -/
theorem pos_length_of_irreducible_polyOfBits {bits : List Bool}
    (hirr : Irreducible (polyOfBits bits)) : 0 < bits.length := by
  rw [← polyOfBits_natDegree bits]
  exact natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr)

private theorem polyOfBits_coeff_lt (bits : List Bool) {i : ℕ} (hi : i < bits.length) :
    (polyOfBits bits).coeff i = if bits.getD i false then 1 else 0 := by
  simp only [polyOfBits, coeff_add, coeff_X_pow, ite_eq_right (Nat.ne_of_lt hi), zero_add,
    finsetSum_coeff, coeff_C_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range, hi, ↓reduceIte]

/-- The MP12 inversion margin forces bit-width `w ≥ 1`. -/
theorem one_le_of_margin {b1 mbar η w : ℕ} (h : 4 * (2 ^ b1 + mbar * η) < 2 ^ w) : 1 ≤ w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have : 1 ≤ 2 ^ b1 := Nat.one_le_two_pow
    omega
  · exact hw

/-- Typed `MP12Params` family realized by the word-level MP12 scheme. -/
@[expose] noncomputable def wordParams (n mbar w η b1 : ℕ → ℕ) (fCoeffs : ℕ → List Bool)
    (κ : ℕ) : MP12Params (n κ) (mbar κ) (w κ) where
  f := polyOfBits (fCoeffs κ)
  Be := η κ
  B1 := 2 ^ b1 κ
  trapS := sampleBinaryTrapdoor (mbar κ) (n κ) (w κ)
  ebarS := OracleComp.replicateFin (mbar κ) (ProbComp.sampleCenteredBinomial (η κ))
  e0S := ProbComp.sampleCenteredBinomial (η κ)
  e1S := sampleDyadicBox (Fin (n κ) × Fin (w κ)) (b1 κ)

/-- Parameter validity witness for `wordParams`. -/
theorem wordParams_valid {n mbar w η b1 : ℕ → ℕ} {fCoeffs : ℕ → List Bool} {κ : ℕ}
    (hdeg : (fCoeffs κ).length = n κ) (hirr : Irreducible (polyOfBits (fCoeffs κ)))
    (hmargin : 4 * (2 ^ b1 κ + mbar κ * η κ) < 2 ^ w κ) (hmargin_e : 4 * η κ < 2 ^ w κ) :
    (wordParams n mbar w η b1 fCoeffs κ).Valid 1 where
  hw := one_le_of_margin hmargin
  irreducible := hirr
  natDegree := (polyOfBits_natDegree (fCoeffs κ)).trans hdeg
  trap_le _ hR := natAbs_le_one_of_mem_support_sampleBinaryTrapdoor hR
  ebar_le _ he j := (ProbComp.mem_support_sampleCenteredBinomial_iff (η κ) _).mp
    ((ProbComp.mem_support_replicateFin_iff _ _ _).mp he j)
  e0_le _ he := (ProbComp.mem_support_sampleCenteredBinomial_iff (η κ) _).mp he
  e1_le _ he p := natAbs_le_of_mem_support_sampleDyadicBox he p
  margin := by simpa only [wordParams, mul_one] using hmargin
  margin_e := hmargin_e

/-! ### Canonical binary serialization and total decoding -/

/-- Column count `1 + mbar + n * w` of packed public keys and ciphertexts. -/
@[expose] def pkCols (n mbar w : ℕ) : ℕ := 1 + mbar + n * w

/-- Decode a tag word into `Fin n → ZMod 2`. -/
@[expose] def decodeTag (n : ℕ) (tagWord : List Bool) : Fin n → ZMod 2 :=
  fun i => if tagWord.getD i.val false then 1 else 0

/-- Valid tag words decode to nonzero vectors in `Fin n → ZMod 2`. -/
theorem decodeTag_ne_zero_of_isValidTagWord {n : ℕ} {tagWord : List Bool}
    (h : isValidTagWord n tagWord = true) : decodeTag n tagWord ≠ 0 := by
  simp only [isValidTagWord, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, id_eq] at h
  obtain ⟨hlen, _, hb, rfl⟩ := h
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hb
  intro h0
  have hval := congrFun h0 ⟨i, hlen ▸ hi⟩
  simp only [decodeTag, Pi.zero_apply, List.getD_eq_getElem _ _ hi, hget, ↓reduceIte] at hval
  exact one_ne_zero hval

/-- `decodeTag` is injective on valid tag words. -/
theorem decodeTag_inj_of_isValidTagWord {n : ℕ} {t₁ t₂ : List Bool}
    (h₁ : isValidTagWord n t₁ = true) (h₂ : isValidTagWord n t₂ = true)
    (heq : decodeTag n t₁ = decodeTag n t₂) : t₁ = t₂ := by
  simp only [isValidTagWord, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
  refine List.ext_getElem (h₁.1.trans h₂.1.symm) fun i hi₁ hi₂ => ?_
  have hval := congrFun heq ⟨i, h₁.1 ▸ hi₁⟩
  simp only [decodeTag, List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at hval
  cases ht₁ : t₁[i] <;> cases ht₂ : t₂[i] <;> simp [ht₁, ht₂] at hval ⊢

private theorem finProdFinEquiv_val {n w : ℕ} (p : Fin n × Fin w) :
    (finProdFinEquiv p).val = p.1.val * w + p.2.val := by
  dsimp [finProdFinEquiv]
  ring

/-- Pack a leading scalar and a `Fin mbar ⊕ (Fin n × Fin w)` row into `pkCols n mbar w` columns. -/
@[expose] def packRow {n mbar w : ℕ} (head : ZMod (2 ^ w))
    (vec : Fin mbar ⊕ (Fin n × Fin w) → ZMod (2 ^ w)) : Fin (pkCols n mbar w) → ZMod (2 ^ w) :=
  fun k =>
    if hk0 : k.val = 0 then head
    else if hk1 : k.val - 1 < mbar then vec (Sum.inl ⟨k.val - 1, hk1⟩)
    else vec (Sum.inr (finProdFinEquiv.symm ⟨k.val - 1 - mbar, by
      have hk := k.isLt
      dsimp only [pkCols] at hk
      omega⟩))

/-- Unpack the `Fin mbar ⊕ (Fin n × Fin w)` suffix from a `pkCols n mbar w` row. -/
@[expose] def unpackRowVec {n mbar w : ℕ} (row : Fin (pkCols n mbar w) → ZMod (2 ^ w)) :
    Fin mbar ⊕ (Fin n × Fin w) → ZMod (2 ^ w)
  | Sum.inl j => row ⟨1 + j.val, by dsimp [pkCols]; omega⟩
  | Sum.inr p => row ⟨1 + mbar + (finProdFinEquiv p).val, by
      have := (finProdFinEquiv p).isLt; dsimp [pkCols]; omega⟩

private theorem unpackRowVec_packRow {n mbar w : ℕ} (head : ZMod (2 ^ w))
    (vec : Fin mbar ⊕ (Fin n × Fin w) → ZMod (2 ^ w)) :
    unpackRowVec (packRow head vec) = vec := by
  funext k
  rcases k with j | p
  · simp [unpackRowVec, packRow]
  · simp only [unpackRowVec, packRow, show ¬ (1 + mbar + (finProdFinEquiv p).val = 0) by omega,
      show ¬ (1 + mbar + (finProdFinEquiv p).val - 1 < mbar) by omega, ↓reduceDIte,
      show (⟨1 + mbar + (finProdFinEquiv p).val - 1 - mbar, _⟩ : Fin (n * w)) = finProdFinEquiv p
        from Fin.ext (by dsimp only; omega), Equiv.symm_apply_apply]

/-- Canonical binary serialization of a `PublicKey`. -/
@[expose] def serializePublicKey {n mbar w : ℕ} (pk : PublicKey n mbar w) : List Bool :=
  Cslib.Matrix.toBinary (_root_.Matrix.of fun i => packRow (pk.uvec i) (pk.A i))

/-- Total binary decoder for `PublicKey`. -/
@[expose] def decodePublicKey (n mbar w : ℕ) (word : List Bool) : PublicKey n mbar w :=
  let M := Cslib.Matrix.ofBinary n (pkCols n mbar w) w word
  { A := fun i => unpackRowVec (M i), uvec := fun i => M i ⟨0, by dsimp [pkCols]; omega⟩ }

/-- Round-trip decoding of a serialized public key. -/
theorem decodePublicKey_serializePublicKey {n mbar w : ℕ} (pk : PublicKey n mbar w) :
    decodePublicKey n mbar w (serializePublicKey pk) = pk := by
  rcases pk with ⟨A, uvec⟩
  dsimp only [decodePublicKey, serializePublicKey]
  rw [Cslib.Matrix.ofBinary_toBinary]
  exact congrArg (PublicKey.mk · uvec) (funext fun i => unpackRowVec_packRow (uvec i) (A i))

/-- Canonical binary serialization of a `CtBody`. -/
@[expose] def serializeCtBody {n mbar w : ℕ} (ct : CtBody n mbar w) : List Bool :=
  Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => packRow ct.payload ct.vec)

/-- Total binary decoder for `CtBody`. -/
@[expose] def decodeCtBody (n mbar w : ℕ) (word : List Bool) : CtBody n mbar w :=
  let row := Cslib.Matrix.ofBinary 1 (pkCols n mbar w) w word 0
  { vec := unpackRowVec row, payload := row ⟨0, by dsimp [pkCols]; omega⟩ }

/-- Round-trip decoding of a serialized ciphertext body. -/
theorem decodeCtBody_serializeCtBody {n mbar w : ℕ} (ct : CtBody n mbar w) :
    decodeCtBody n mbar w (serializeCtBody ct) = ct := by
  rcases ct with ⟨vec, payload⟩
  dsimp only [decodeCtBody, serializeCtBody]
  rw [Cslib.Matrix.ofBinary_toBinary]
  exact CtBody.ext (unpackRowVec_packRow payload vec) (by simp [packRow])

/-- Bit length of a serialized ciphertext body. -/
theorem length_serializeCtBody {n mbar w : ℕ} (ct : CtBody n mbar w) :
    (serializeCtBody ct).length = pkCols n mbar w * w := by
  dsimp only [serializeCtBody]
  rw [Cslib.Matrix.length_toBinary, Nat.one_mul]

/-- Total binary decoder for `{0, 1}` trapdoor matrices. -/
@[expose] def decodeTrapdoor (mbar n w : ℕ) (rWord : List Bool) :
    _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ :=
  fun j p => ((rWord.getD (j.val * (n * w) + (finProdFinEquiv p).val) false).toNat : ℤ)

private def trapdoorIdxEquiv (mbar n w : ℕ) :
    Fin mbar × (Fin n × Fin w) ≃ Fin (mbar * (n * w)) :=
  (Equiv.prodCongr (Equiv.refl (Fin mbar)) (finProdFinEquiv (m := n) (n := w))).trans
    (finProdFinEquiv (m := mbar) (n := n * w))

private def trapdoorBoolEquiv (mbar n w : ℕ) :
    _root_.Matrix (Fin mbar) (Fin n × Fin w) Bool ≃ (Fin (mbar * (n * w)) → Bool) :=
  _root_.Matrix.of.symm.trans <|
    (Equiv.curry (Fin mbar) (Fin n × Fin w) Bool).symm.trans
      (Equiv.arrowCongr (trapdoorIdxEquiv mbar n w) (Equiv.refl Bool))

/-- Canonical flat row-major bit-string serialization of a Boolean trapdoor matrix. -/
def serializeTrapdoorBool {mbar n w : ℕ}
    (M : _root_.Matrix (Fin mbar) (Fin n × Fin w) Bool) : List Bool :=
  List.ofFn (trapdoorBoolEquiv mbar n w M)

/-- Decoding a serialized Boolean trapdoor recovers its `ℤ`-valued entries. -/
theorem decodeTrapdoor_serializeTrapdoorBool {mbar n w : ℕ}
    (M : _root_.Matrix (Fin mbar) (Fin n × Fin w) Bool) :
    decodeTrapdoor mbar n w (serializeTrapdoorBool M) = M.map fun b => (b.toNat : ℤ) := by
  ext j p
  have hidx : (trapdoorIdxEquiv mbar n w (j, p)).val =
      j.val * (n * w) + (finProdFinEquiv p).val := finProdFinEquiv_val (j, finProdFinEquiv p)
  simp only [decodeTrapdoor, serializeTrapdoorBool, ← hidx, List.getD_ofFn, trapdoorBoolEquiv,
    Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
    Equiv.symm_apply_apply, Equiv.curry_symm_apply, Function.uncurry_apply_pair,
    _root_.Matrix.of_symm_apply, _root_.Matrix.map_apply]

/-- Sampling `mbar * (n * w)` uniform bits equals serializing a uniform Boolean trapdoor matrix. -/
theorem eval_sampleList_trapdoor (mbar n w : ℕ) :
    ProbComp.eval (BitString.sampleList (mbar * (n * w))) =
      (PMF.uniformOfFintype (_root_.Matrix (Fin mbar) (Fin n × Fin w) Bool)).map
        serializeTrapdoorBool := by
  rw [BitString.eval_sampleList, BitString.uniformList]
  relabel_uniform ← (trapdoorBoolEquiv mbar n w)

/-- Sampling `rows * cols * w` uniform bits equals serializing a uniform residue matrix. -/
theorem eval_sampleList_matrix (rows cols w : ℕ) :
    ProbComp.eval (BitString.sampleList (rows * cols * w)) =
      (PMF.uniformOfFintype (_root_.Matrix (Fin rows) (Fin cols) (ZMod (2 ^ w)))).map
        Cslib.Matrix.toBinary := by
  rw [BitString.eval_sampleList, LWE.map_toBinary_matrix_uniform]

/-- Sampling `n * w` uniform bits equals serializing a uniform row vector. -/
theorem eval_sampleList_vec (n w : ℕ) :
    ProbComp.eval (BitString.sampleList (n * w)) =
      (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map
        (fun v => Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => v)) := by
  rw [BitString.eval_sampleList, ← LWE.map_toBinary_rowVec_uniform]
  rfl

/-- Decode `n * w` raw `(b1 + 1)`-bit naturals into centered dyadic-box integers. -/
@[expose] def decodeDyadicBox (n w b1 : ℕ) (raw : List ℕ) : Fin n × Fin w → ℤ :=
  fun p => ((raw.getD (finProdFinEquiv p).val 0 : ℕ) : ℤ) - (2 ^ b1 : ℕ)

/-- Decoding `n * w` i.i.d. `(b1 + 1)`-bit naturals yields `sampleDyadicBox`. -/
theorem eval_decodeDyadicBox (n w b1 : ℕ) :
    (ProbComp.eval (OracleComp.replicate (n * w) (ProbComp.sampleBinaryNat (b1 + 1)))).map
        (decodeDyadicBox n w b1) =
      ProbComp.eval (sampleDyadicBox (Fin n × Fin w) b1) := by
  rw [ProbComp.eval_replicate_of_uniform (n * w) _ Fin.val (ProbComp.eval_sampleBinaryNat (b1 + 1)),
    sampleDyadicBox, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
  relabel_uniform (Equiv.arrowCongr (finProdFinEquiv (m := n) (n := w)).symm
    (ZMod.finEquiv (2 ^ (b1 + 1))).toEquiv) with v
  funext p
  simp only [Function.comp_apply, decodeDyadicBox, Equiv.arrowCongr_apply, Equiv.symm_symm,
    RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, List.getD_ofFn, ZMod.val_finEquiv]

/-! ### Galois-ring computation of `frdMatrix` and its inverse -/

/-- Convert a tag word to its `{0, 1}` coefficient list of length `n`. -/
@[expose] def tagBitsToNat (n : ℕ) (tagWord : List Bool) : List ℕ :=
  (List.range n).map fun i => if tagWord.getD i false then 1 else 0

/-- Columns of the left-multiplication matrix of `c` in `GaloisRingArith.Ring w fl`. -/
@[expose] def frdCols (w : ℕ) (fl c : List ℕ) : List (List ℕ) :=
  (List.range fl.length).map fun j =>
    GaloisRingArith.mul w fl c ((List.range fl.length).map fun i => if i == j then 1 else 0)

/-- Read entry `(i, j)` of a column-major list of columns. -/
@[expose] def frdEntry (cols : List (List ℕ)) (i j : ℕ) : ℕ :=
  (cols.getD j []).getD i 0

/-- Interpret a column-major list as an `n × n` matrix over `ZMod (2 ^ w)`. -/
@[expose] def frdMatrixOfCols (w n : ℕ) (cols : List (List ℕ)) :
    _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w)) :=
  fun i j => (frdEntry cols i.val j.val : ZMod (2 ^ w))

private theorem val_basisVec (w : ℕ) (fl : List ℕ) {j : ℕ} (hj : j < fl.length) :
    GaloisRingArith.val w fl ((List.range fl.length).map fun i => if i == j then 1 else 0) =
      AdjoinRoot.root _ ^ j := by
  simp only [GaloisRingArith.val, GaloisRingArith.modVal]
  rw [Finset.sum_eq_single j]
  · rw [List.getD_map_range _ _ hj]
    simp
  · intro i hi hij
    rw [List.getD_map_range _ _ (Finset.mem_range.mp hi)]
    simp [hij]
  · exact fun h => (h (Finset.mem_range.mpr hj)).elim

private theorem nontrivial_zmod_two_pow {w : ℕ} (hw : 1 ≤ w) : Nontrivial (ZMod (2 ^ w)) :=
  ZMod.nontrivial_iff.mpr (by have : 2 ≤ 2 ^ w := Nat.le_self_pow (by omega) 2; omega)

private theorem monic_map_monicOf (w : ℕ) (fl : List ℕ) :
    ((GaloisRingArith.monicOf fl).map (Int.castRingHom (ZMod (2 ^ w)))).Monic :=
  (GaloisRingArith.monic_monicOf fl).map _

private theorem powerBasis'_dim_fl {w : ℕ} (hw : 1 ≤ w) (fl : List ℕ) :
    haveI : Nontrivial (ZMod (2 ^ w)) := nontrivial_zmod_two_pow hw
    (AdjoinRoot.powerBasis' (monic_map_monicOf w fl)).dim = fl.length := by
  have : Nontrivial (ZMod (2 ^ w)) := nontrivial_zmod_two_pow hw
  rw [AdjoinRoot.powerBasis'_dim, (GaloisRingArith.monic_monicOf fl).natDegree_map,
    GaloisRingArith.natDegree_monicOf]

private noncomputable def galoisLeftMulAlgHom (w : ℕ) (fl : List ℕ) (hw : 1 ≤ w) :
    GaloisRingArith.Ring w fl →ₐ[ZMod (2 ^ w)]
      _root_.Matrix (Fin fl.length) (Fin fl.length) (ZMod (2 ^ w)) :=
  haveI : Nontrivial (ZMod (2 ^ w)) := nontrivial_zmod_two_pow hw
  (Matrix.reindexAlgEquiv (ZMod (2 ^ w)) (ZMod (2 ^ w))
    (finCongr (powerBasis'_dim_fl hw fl))).toAlgHom.comp
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' (monic_map_monicOf w fl)).basis)

private theorem galoisLeftMulAlgHom_apply {w : ℕ} (hw : 1 ≤ w) (fl : List ℕ)
    (x : GaloisRingArith.Ring w fl) (i j : Fin fl.length) :
    haveI : Nontrivial (ZMod (2 ^ w)) := nontrivial_zmod_two_pow hw
    galoisLeftMulAlgHom w fl hw x i j =
      Algebra.leftMulMatrix (AdjoinRoot.powerBasis' (monic_map_monicOf w fl)).basis x
        (finCongr (powerBasis'_dim_fl hw fl).symm i)
        (finCongr (powerBasis'_dim_fl hw fl).symm j) := by
  rfl

private theorem frdMatrixOfCols_eq_galoisLeftMul {w : ℕ} (hw : 1 ≤ w) (fl c : List ℕ) :
    frdMatrixOfCols w fl.length (frdCols w fl c) =
      galoisLeftMulAlgHom w fl hw (GaloisRingArith.val w fl c) := by
  have : Nontrivial (ZMod (2 ^ w)) := nontrivial_zmod_two_pow hw
  ext i j
  rw [galoisLeftMulAlgHom_apply hw fl, Algebra.leftMulMatrix_eq_repr_mul]
  dsimp only [frdMatrixOfCols, frdEntry, frdCols]
  rw [List.getD_map_range _ _ j.isLt]
  have hcoeff := GaloisRingArith.coeff_modByMonicHom_modVal (n := 2 ^ w) (fl := fl)
    (GaloisRingArith.mul w fl c ((List.range fl.length).map fun k => if k == j.val then 1 else 0))
    i.val
  rw [ite_eq_left i.isLt] at hcoeff
  rw [← hcoeff]
  change (AdjoinRoot.modByMonicHom (monic_map_monicOf w fl) (GaloisRingArith.val w fl _)).coeff
    i.val = _
  rw [GaloisRingArith.val_mul, val_basisVec w fl j.isLt]
  have hbj : (AdjoinRoot.powerBasis' (monic_map_monicOf w fl)).basis
      (finCongr (powerBasis'_dim_fl hw fl).symm j) = AdjoinRoot.root _ ^ j.val := by
    rw [(AdjoinRoot.powerBasis' _).basis_eq_pow, AdjoinRoot.powerBasis'_gen]
    rfl
  rw [hbj]
  rfl

private theorem galoisLeftMul_root_flLift {w : ℕ} (hw : 1 ≤ w) (bits : List Bool) :
    galoisLeftMulAlgHom w (flLift w bits) hw (AdjoinRoot.root _) =
      _root_.Matrix.of fun r c : Fin (flLift w bits).length =>
        if c.val + 1 = (flLift w bits).length then
          (((polyOfBits bits).coeff r.val).val : ZMod (2 ^ w))
        else if r.val = c.val + 1 then 1 else 0 := by
  have : Nontrivial (ZMod (2 ^ w)) := nontrivial_zmod_two_pow hw
  ext r c
  rw [galoisLeftMulAlgHom_apply hw, leftMulMatrix_adjoinRoot_root (monic_map_monicOf w _)]
  simp only [_root_.Matrix.of_apply, finCongr_apply, Fin.val_cast, powerBasis'_dim_fl hw]
  split_ifs with hlast
  · rw [GaloisRingArith.map_monicOf, coeff_add, coeff_X_pow,
      ite_eq_right (Nat.ne_of_lt r.isLt), zero_add, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_range, r.isLt, ↓reduceIte,
      polyOfBits_coeff_lt bits (by simpa only [length_flLift] using r.isLt), getD_flLift]
    cases bits.getD r.val false
    · simp
    · simp only [↓reduceIte, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_one, ZMod.natCast_self,
        zero_sub, neg_neg, ZMod.val_one]
  · rfl
  · rfl

/-- `frdCols` on `tagBitsToNat` computes `frdMatrix w (polyOfBits bits) (decodeTag n tagWord)`. -/
theorem frdMatrixOfCols_tagBits {w n : ℕ} (hw : 1 ≤ w) {bits : List Bool}
    (hdeg : bits.length = n) (tagWord : List Bool) :
    frdMatrixOfCols w n (frdCols w (flLift w bits) (tagBitsToNat n tagWord)) =
      frdMatrix w (polyOfBits bits) (decodeTag n tagWord) := by
  subst hdeg
  have hlen : (flLift w bits).length = bits.length := length_flLift w bits
  rw [← hlen, frdMatrixOfCols_eq_galoisLeftMul hw, GaloisRingArith.val, GaloisRingArith.modVal,
    map_sum, frdMatrix_eq_sum_pow ((polyOfBits_natDegree bits).trans hlen.symm),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_natCast, galoisLeftMul_root_flLift hw bits]
  have htag : ((tagBitsToNat (flLift w bits).length tagWord).getD i.val 0 : ZMod (2 ^ w)) =
      ((decodeTag (flLift w bits).length tagWord i).val : ZMod (2 ^ w)) := by
    rw [tagBitsToNat, List.getD_map_range _ _ i.isLt, decodeTag]
    cases tagWord.getD i.val false <;> simp [ZMod.val_one]
  rw [← nsmul_one, ← Nat.cast_smul_eq_nsmul (ZMod (2 ^ w)), smul_mul_assoc, one_mul, htag]

private theorem frdMatrixOfCols_inv {w n : ℕ} (hw : 1 ≤ w) {bits : List Bool}
    (hdeg : bits.length = n) (hirr : Irreducible (polyOfBits bits)) (cH : List ℕ)
    (hunit : IsUnit (frdMatrixOfCols w n (frdCols w (flLift w bits) cH))) :
    frdMatrixOfCols w n (frdCols w (flLift w bits) (GaloisRingArith.inv w (flLift w bits) cH)) =
      (frdMatrixOfCols w n (frdCols w (flLift w bits) cH))⁻¹ := by
  subst hdeg
  have hlen : (flLift w bits).length = bits.length := length_flLift w bits
  rw [← hlen, frdMatrixOfCols_eq_galoisLeftMul hw] at hunit ⊢
  rw [frdMatrixOfCols_eq_galoisLeftMul hw]
  have : NeZero w := ⟨by omega⟩
  have hirr' : Irreducible ((GaloisRingArith.monicOf (flLift w bits)).map
      (Int.castRingHom (ZMod 2))) := by rwa [map_monicOf_flLift_mod2 hw bits]
  have hxunit : IsUnit (GaloisRingArith.val w (flLift w bits) cH) := by
    rw [GaloisRing.isUnit_iff (GaloisRingArith.monic_monicOf _) hirr']
    intro hres0
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
      (GaloisRing.ker_residue (p := 2) (n := w) (GaloisRingArith.monic_monicOf _) ▸
        RingHom.mem_ker.mpr hres0)
    have hpow : (galoisLeftMulAlgHom w (flLift w bits) hw
        (GaloisRingArith.val w (flLift w bits) cH)) ^ w = 0 := by
      rw [← map_pow, hq, mul_pow, map_mul, map_pow, map_natCast, ← Nat.cast_pow,
        ← map_natCast (algebraMap (ZMod (2 ^ w)) _), ZMod.natCast_self, map_zero, zero_mul]
    have : Nontrivial (ZMod (2 ^ w)) := nontrivial_zmod_two_pow hw
    have : Nonempty (Fin (flLift w bits).length) :=
      ⟨⟨0, hlen ▸ pos_length_of_irreducible_polyOfBits hirr⟩⟩
    exact not_isUnit_zero (hpow ▸ hunit.pow w)
  exact (Matrix.inv_eq_right_inv (by
    rw [← map_mul, GaloisRingArith.val_mul_inv_of_isUnit hirr' hxunit, map_one])).symm

private theorem frdMatrixOfCols_add {w n : ℕ} (hw : 1 ≤ w) {fl : List ℕ} (hlen : fl.length = n)
    (c d : List ℕ) :
    frdMatrixOfCols w n (frdCols w fl (GaloisRingArith.add w fl c d)) =
      frdMatrixOfCols w n (frdCols w fl c) + frdMatrixOfCols w n (frdCols w fl d) := by
  subst hlen
  simp only [frdMatrixOfCols_eq_galoisLeftMul hw, GaloisRingArith.val_add, map_add]

/-- `frdCols` respects Galois-ring negation. -/
theorem frdMatrixOfCols_neg {w n : ℕ} (hw : 1 ≤ w) {fl : List ℕ} (hlen : fl.length = n)
    (c : List ℕ) :
    frdMatrixOfCols w n (frdCols w fl (GaloisRingArith.neg w fl c)) =
      -frdMatrixOfCols w n (frdCols w fl c) := by
  subst hlen
  simp only [frdMatrixOfCols_eq_galoisLeftMul hw, GaloisRingArith.val_neg, map_neg]

/-- `frdCols` maps `GaloisRingArith.zero` to the zero matrix. -/
theorem frdMatrixOfCols_zero {w n : ℕ} (hw : 1 ≤ w) {fl : List ℕ} (hlen : fl.length = n) :
    frdMatrixOfCols w n (frdCols w fl (GaloisRingArith.zero fl)) = 0 := by
  subst hlen
  simp only [frdMatrixOfCols_eq_galoisLeftMul hw, GaloisRingArith.val_zero, map_zero]

/-- The empty column list decodes to the zero matrix. -/
theorem frdMatrixOfCols_nil (w n : ℕ) : frdMatrixOfCols w n [] = 0 := by
  ext i j
  simp [frdMatrixOfCols, frdEntry]

/-! ### Modular word helpers, binary matrix builders, and shared PK builder -/

/-- Subtraction modulo `2 ^ w` on natural representatives. -/
@[expose] def modSub (w a b : ℕ) : ℕ :=
  (a % 2 ^ w + (2 ^ w - b % 2 ^ w)) % 2 ^ w

/-- Casting `modSub w a b` to `ZMod (2 ^ w)` equals `(a : ZMod (2 ^ w)) - b`. -/
theorem natCast_modSub (w a b : ℕ) :
    (modSub w a b : ZMod (2 ^ w)) = (a : ZMod (2 ^ w)) - (b : ZMod (2 ^ w)) := by
  have hle : b % 2 ^ w ≤ 2 ^ w := (Nat.mod_lt b (Nat.two_pow_pos w)).le
  simp only [modSub, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self]
  ring

private theorem modSub_eq_val (w a b : ℕ) :
    modSub w a b = ((a : ZMod (2 ^ w)) - (b : ZMod (2 ^ w))).val := by
  have hlt : modSub w a b < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  rw [← natCast_modSub, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- Canonical nonnegative representative of an integer modulo `2 ^ w`. -/
@[expose] def signedMod (w : ℕ) (z : ℤ) : ℕ :=
  (z % (2 ^ w : ℤ)).toNat

/-- Casting `signedMod w z` to `ZMod (2 ^ w)` equals `(z : ZMod (2 ^ w))`. -/
theorem natCast_signedMod (w : ℕ) (z : ℤ) :
    (signedMod w z : ZMod (2 ^ w)) = (z : ZMod (2 ^ w)) := by
  rw [signedMod, show (2 : ℤ) ^ w = ((2 ^ w : ℕ) : ℤ) by norm_cast,
    ZMod.toNat_emod_eq_val, ZMod.natCast_zmod_val]

/-- A `Cslib.Matrix.buildBinary` word equals `Cslib.Matrix.toBinary M` when entry casts agree. -/
theorem buildBinary_eq_toBinary {rows cols w : ℕ} (f : ℕ → ℕ → ℕ)
    (M : _root_.Matrix (Fin rows) (Fin cols) (ZMod (2 ^ w)))
    (hf : ∀ i : Fin rows, ∀ j : Fin cols, (f i.val j.val : ZMod (2 ^ w)) = M i j) :
    Cslib.Matrix.buildBinary rows cols w f = Cslib.Matrix.toBinary M := by
  rw [← Cslib.Matrix.toBinary_ofBinary (Cslib.Matrix.length_buildBinary rows cols w f),
    Cslib.Matrix.ofBinary_buildBinary]
  exact congrArg Cslib.Matrix.toBinary (Matrix.ext hf)

/-- Reading entry `(0, i)` of a serialized `1 × n` row vector recovers `v i`. -/
theorem binaryEntry_toBinary_vec {n w : ℕ} (v : Fin n → ZMod (2 ^ w)) (i : Fin n) :
    (Cslib.Matrix.binaryEntry n w
        (Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => v)) 0 i.val :
      ZMod (2 ^ w)) = v i := by
  simpa only [Fin.val_zero, _root_.Matrix.of_apply] using
    Cslib.Matrix.binaryEntry_toBinary (_root_.Matrix.of fun _ : Fin 1 => v) 0 i

/-- A `buildBinary` word matches `toBinary` of `packRow`-formatted rows when its leading scalar
(`col = 0`), left block (`col = 1 + j`), and right block (`col = 1 + mbar + finProdFinEquiv p`)
agree modulo `2 ^ w`. -/
theorem buildBinary_eq_toBinary_packRow {rows n mbar w : ℕ} (f : ℕ → ℕ → ℕ)
    (head : Fin rows → ZMod (2 ^ w))
    (vec : Fin rows → Fin mbar ⊕ (Fin n × Fin w) → ZMod (2 ^ w))
    (h0 : ∀ i : Fin rows, (f i.val 0 : ZMod (2 ^ w)) = head i)
    (hL : ∀ i : Fin rows, ∀ j : Fin mbar, (f i.val (1 + j.val) : ZMod (2 ^ w)) = vec i (Sum.inl j))
    (hR : ∀ i : Fin rows, ∀ p : Fin n × Fin w,
      (f i.val (1 + mbar + (finProdFinEquiv p).val) : ZMod (2 ^ w)) = vec i (Sum.inr p)) :
    Cslib.Matrix.buildBinary rows (pkCols n mbar w) w f =
      Cslib.Matrix.toBinary (_root_.Matrix.of fun i => packRow (head i) (vec i)) := by
  refine buildBinary_eq_toBinary _ _ fun i k => ?_
  simp only [_root_.Matrix.of_apply]
  unfold packRow
  split_ifs with hk0 hk1
  · exact hk0 ▸ h0 i
  · simpa only [show 1 + (k.val - 1) = k.val by omega] using hL i ⟨k.val - 1, hk1⟩
  · set p := (finProdFinEquiv (m := n) (n := w)).symm ⟨k.val - 1 - mbar, by
      have hk := k.isLt
      dsimp only [pkCols] at hk
      omega⟩
    have hp : (finProdFinEquiv p).val = k.val - 1 - mbar := by rw [Equiv.apply_symm_apply]
    simpa only [show 1 + mbar + (finProdFinEquiv p).val = k.val by omega] using hR i p

/-- Casting a range dot-product sum to `ZMod (2 ^ w)` yields the finite `Fin n` sum. -/
theorem natCast_sum_range_mul (n w : ℕ) (a b : ℕ → ℕ) :
    ((((List.range n).map fun i => a i * b i).sum : ℕ) : ZMod (2 ^ w)) =
      ∑ i : Fin n, (a i.val : ZMod (2 ^ w)) * (b i.val : ZMod (2 ^ w)) := by
  simp [List.map_range_eq_ofFn, List.sum_ofFn]

/-- Masked inner product of `val` with column `off` of the `{0, 1}` trapdoor bit-string `rWord`. -/
@[expose] def trapdoorMaskSum (mbar nw off : ℕ) (rWord : List Bool) (val : ℕ → ℕ) : ℕ :=
  ((List.range mbar).map fun j =>
    if rWord.getD (j * nw + off) false then val j else 0).sum

/-- Casting `trapdoorMaskSum` to `ZMod (2 ^ w)` equals the inner product with `decodeTrapdoor`. -/
theorem natCast_trapdoorMaskSum {mbar n w : ℕ} (rWord : List Bool)
    (p : Fin n × Fin w) (val : ℕ → ℕ) (g : Fin mbar → ZMod (2 ^ w))
    (hg : ∀ j : Fin mbar, (val j.val : ZMod (2 ^ w)) = g j) :
    (trapdoorMaskSum mbar (n * w) (finProdFinEquiv p).val rWord val : ZMod (2 ^ w)) =
      ∑ j : Fin mbar, g j * ((decodeTrapdoor mbar n w rWord).map Int.cast) j p := by
  simp only [trapdoorMaskSum, List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [_root_.Matrix.map_apply, decodeTrapdoor]
  cases rWord.getD (j.val * (n * w) + (finProdFinEquiv p).val) false <;> simp [hg j]

/-- Right-block product formula for `s ᵥ* tagMatrix f pk u`. -/
theorem vecMul_tagMatrix_inr {n mbar w : ℕ} (f : (ZMod 2)[X]) (pk : PublicKey n mbar w)
    (u : Fin n → ZMod 2) (s : Fin n → ZMod (2 ^ w)) (r : Fin n) (c : Fin w) :
    (s ᵥ* tagMatrix f pk u) (Sum.inr (r, c)) =
      (s ᵥ* pk.A.toCols₂) (r, c) + (2 : ZMod (2 ^ w)) ^ c.val * (s ᵥ* frdMatrix w f u) r := by
  rw [tagMatrix, _root_.Matrix.vecMul_fromCols, Sum.elim_inr, _root_.Matrix.vecMul_add,
    Pi.add_apply, ← _root_.Matrix.vecMul_vecMul, vecMul_gadgetMatrix]
  simp only [Homomorphic.GSW.powersOfTwo]

/-- Build a packed MP12 public-key word `[uvec | Abar | H₀ G - Abar R]` from binary inputs. -/
def pkBuildWord (n mbar w : ℕ) (h0Cols : List (List ℕ))
    (uvecWord aBarWord rWord : List Bool) : List Bool :=
  Cslib.Matrix.buildBinary n (pkCols n mbar w) w fun i k =>
    if k = 0 then Cslib.Matrix.binaryEntry n w uvecWord 0 i
    else if k - 1 < mbar then Cslib.Matrix.binaryEntry mbar w aBarWord i (k - 1)
    else
      let off := k - 1 - mbar
      modSub w (2 ^ (off % w) * frdEntry h0Cols i (off / w))
        (trapdoorMaskSum mbar (n * w) off rWord
          (fun j => Cslib.Matrix.binaryEntry mbar w aBarWord i j))

/-- `pkBuildWord` produces `serializePublicKey` of the corresponding tagged matrix and `uvec`. -/
theorem pkBuildWord_eq {n mbar w : ℕ} (h0Cols : List (List ℕ)) (uvec : Fin n → ZMod (2 ^ w))
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))) (rWord : List Bool) :
    pkBuildWord n mbar w h0Cols (Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => uvec))
        (Cslib.Matrix.toBinary Abar) rWord =
      serializePublicKey ⟨taggedMatrix w Abar (decodeTrapdoor mbar n w rWord)
        (frdMatrixOfCols w n h0Cols), uvec⟩ := by
  refine buildBinary_eq_toBinary_packRow _ _ _ (fun i => ?_) (fun i j => ?_) (fun i p => ?_)
  · simpa only [↓reduceIte] using binaryEntry_toBinary_vec uvec i
  · simpa only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte,
      Nat.add_sub_cancel_left, j.isLt, taggedMatrix, _root_.Matrix.fromCols_apply_inl] using
      Cslib.Matrix.binaryEntry_toBinary Abar i j
  · simp only [show ¬(1 + mbar + (finProdFinEquiv p).val = 0) by omega,
      show ¬(1 + mbar + (finProdFinEquiv p).val - 1 < mbar) by omega, ↓reduceIte,
      show 1 + mbar + (finProdFinEquiv p).val - 1 - mbar = (finProdFinEquiv p).val by omega,
      natCast_modSub, taggedMatrix, _root_.Matrix.fromCols_apply_inr, taggedRightBlock,
      _root_.Matrix.sub_apply, _root_.Matrix.mul_apply, gadgetMatrix_apply, mul_ite, mul_zero,
      Finset.mem_univ, Finset.sum_ite_eq', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      finProdFinEquiv_val_div, finProdFinEquiv_val_mod]
    congr 1
    · rw [mul_comm, frdMatrixOfCols]
    · exact natCast_trapdoorMaskSum rWord p _ (Abar i) (Cslib.Matrix.binaryEntry_toBinary Abar i)

/-! ### Gadget inversion and word-level trapdoor decryption core -/

private def isShortResidue (w B v : ℕ) : Bool :=
  decide (v ≤ B ∨ 2 ^ w - v ≤ B)

private theorem isShortResidue_iff (w B : ℕ) (x : ZMod (2 ^ w)) :
    isShortResidue w B x.val = true ↔ x.valMinAbs.natAbs ≤ B := by
  simp only [isShortResidue, decide_eq_true_eq]
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have : Subsingleton (ZMod (2 ^ 0)) := inferInstanceAs (Subsingleton (ZMod 1))
    rw [Subsingleton.elim x 0]
    simp
  · have hlt := ZMod.val_lt x
    have hhalf : 2 * (2 ^ w / 2) = 2 ^ w := Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
    rw [ZMod.valMinAbs_def_pos]
    split_ifs <;> omega

private def listVecMat (n m w : ℕ) (s : List ℕ) (entry : ℕ → ℕ → ℕ) : List ℕ :=
  (List.range m).map fun k => ((List.range n).map fun i => s.getD i 0 * entry i k).sum % 2 ^ w

private theorem getD_listVecMat {n m w : ℕ} (s : List ℕ) (entry : ℕ → ℕ → ℕ)
    (M : _root_.Matrix (Fin n) (Fin m) (ZMod (2 ^ w)))
    (hM : ∀ i : Fin n, ∀ k : Fin m, (entry i.val k.val : ZMod (2 ^ w)) = M i k) (k : Fin m) :
    ((listVecMat n m w s entry).getD k.val 0 : ZMod (2 ^ w)) =
      ((fun i : Fin n => (s.getD i.val 0 : ZMod (2 ^ w))) ᵥ* M) k := by
  rw [listVecMat, List.getD_map_range _ _ k.isLt, ZMod.natCast_mod, natCast_sum_range_mul,
    _root_.Matrix.vecMul, dotProduct]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (hM i k)

private def invertScalarStep (w : ℕ) (bBlock : List ℕ) (acc l : ℕ) : ℕ :=
  let idx := w - 1 - l
  acc + (LWE.decodeResidue w (modSub w (bBlock.getD idx 0) (2 ^ idx * acc))).toNat * 2 ^ l

private def invertScalarWord (w : ℕ) (bBlock : List ℕ) : ℕ :=
  (List.range w).foldl (invertScalarStep w bBlock) 0

private theorem foldl_invertScalarStep_eq (w : ℕ) (bBlock : List ℕ) :
    ∀ l ≤ w,
      (List.range l).foldl (invertScalarStep w bBlock) 0 =
        invertScalarAux w (fun j : Fin w => (bBlock.getD j.val 0 : ZMod (2 ^ w))) l
  | 0, _ => rfl
  | l + 1, hl => by
    have hlt : l < w := Nat.lt_of_succ_le hl
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_invertScalarStep_eq w bBlock l hlt.le]
    simp only [invertScalarStep, invertScalarAux, hlt, ↓reduceDIte, modSub_eq_val]
    push_cast
    rfl

private theorem foldl_invertScalarStep_lt (w : ℕ) (bBlock : List ℕ) :
    ∀ l, (List.range l).foldl (invertScalarStep w bBlock) 0 < 2 ^ l
  | 0 => by simp
  | l + 1 => by
    have ih := foldl_invertScalarStep_lt w bBlock l
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, invertScalarStep]
    have hbit := Bool.toNat_le
      (LWE.decodeResidue w (modSub w (bBlock.getD (w - 1 - l) 0)
        (2 ^ (w - 1 - l) * (List.range l).foldl (invertScalarStep w bBlock) 0)))
    rw [pow_succ, mul_two]
    nlinarith

private def bhatBlock (n mbar w : ℕ) (rWord ctWord : List Bool) (r : ℕ) : List ℕ :=
  (List.range w).map fun c =>
    (trapdoorMaskSum mbar (n * w) (r * w + c) rWord
        (fun j => Cslib.Matrix.binaryEntry (pkCols n mbar w) w ctWord 0 (1 + j)) +
      Cslib.Matrix.binaryEntry (pkCols n mbar w) w ctWord 0 (1 + mbar + r * w + c)) % 2 ^ w

private def recoverSecretWord (n mbar w : ℕ) (hInvCols : List (List ℕ))
    (rWord ctWord : List Bool) : List ℕ :=
  listVecMat n n w
    ((List.range n).map fun r => invertScalarWord w (bhatBlock n mbar w rWord ctWord r))
    (frdEntry hInvCols)

private def decryptCheckLeft (n mbar w Be : ℕ) (sAbar : List ℕ) (ctWord : List Bool) : Bool :=
  (List.range mbar).all fun j =>
    isShortResidue w Be
      (modSub w (Cslib.Matrix.binaryEntry (pkCols n mbar w) w ctWord 0 (1 + j)) (sAbar.getD j 0))

private def decryptCheckRight (n mbar w B1 : ℕ) (s sAbar sH sHu : List ℕ)
    (rWord pkWord ctWord : List Bool) : Bool :=
  (List.range (n * w)).all fun off =>
    let r := off / w
    let c := off % w
    let sTagged := modSub w (2 ^ c * sH.getD r 0)
      (trapdoorMaskSum mbar (n * w) off rWord (fun j => sAbar.getD j 0))
    let sTagMat := (((List.range n).map fun i =>
      s.getD i 0 * Cslib.Matrix.binaryEntry (pkCols n mbar w) w pkWord i (1 + mbar + off)).sum +
      2 ^ c * sHu.getD r 0) % 2 ^ w
    (sTagMat == sTagged) &&
      isShortResidue w B1
        (modSub w (Cslib.Matrix.binaryEntry (pkCols n mbar w) w ctWord 0 (1 + mbar + off)) sTagged)

private def decryptPayload (n mbar w : ℕ) (s : List ℕ) (pkWord ctWord : List Bool) : Bool :=
  let sUvec := ((List.range n).map fun i =>
    s.getD i 0 * Cslib.Matrix.binaryEntry (pkCols n mbar w) w pkWord i 0).sum
  LWE.decodeResidue w (modSub w (Cslib.Matrix.binaryEntry (pkCols n mbar w) w ctWord 0 0) sUvec)

/-- Word-level MP12 trapdoor decryption with an arbitrary Galois-ring tag shift `h0Coeffs`. -/
def wordDecryptWithCore (n mbar w Be B1 : ℕ) (fl h0Coeffs : List ℕ)
    (rWord pkWord tagWord ctWord : List Bool) : Option Bool :=
  if !isValidTagWord n tagWord || ctWord.length != pkCols n mbar w * w then none
  else
    let cU := tagBitsToNat n tagWord
    let cH := GaloisRingArith.add w fl h0Coeffs cU
    let s := recoverSecretWord n mbar w (frdCols w fl (GaloisRingArith.inv w fl cH)) rWord ctWord
    let sAbar := listVecMat n mbar w s
      (fun i j => Cslib.Matrix.binaryEntry (pkCols n mbar w) w pkWord i (1 + j))
    let sH := listVecMat n n w s (frdEntry (frdCols w fl cH))
    let sHu := listVecMat n n w s (frdEntry (frdCols w fl cU))
    if decryptCheckLeft n mbar w Be sAbar ctWord &&
        decryptCheckRight n mbar w B1 s sAbar sH sHu rWord pkWord ctWord then
      some (decryptPayload n mbar w s pkWord ctWord)
    else none

/-- Invalid tags or wrong-length ciphertexts are rejected by `wordDecryptWithCore`. -/
theorem wordDecryptWithCore_of_invalid (n mbar w Be B1 : ℕ) (fl h0Coeffs : List ℕ)
    (rWord pkWord tagWord ctWord : List Bool)
    (hbad : isValidTagWord n tagWord = false ∨ ctWord.length ≠ pkCols n mbar w * w) :
    wordDecryptWithCore n mbar w Be B1 fl h0Coeffs rWord pkWord tagWord ctWord = none := by
  rcases hbad with htag | hct
  · simp [wordDecryptWithCore, htag]
  · simp [wordDecryptWithCore, hct]

private theorem recoverSecretWord_eq {n mbar w : ℕ} (hInvCols : List (List ℕ))
    (rWord ctWord : List Bool) (j : Fin n) :
    ((recoverSecretWord n mbar w hInvCols rWord ctWord).getD j.val 0 : ZMod (2 ^ w)) =
      invertLWESecret w (frdMatrixOfCols w n hInvCols) (decodeTrapdoor mbar n w rWord)
        (decodeCtBody n mbar w ctWord).vec j := by
  rw [recoverSecretWord, getD_listVecMat _ _ (frdMatrixOfCols w n hInvCols) (fun _ _ => rfl),
    invertLWESecret, _root_.Matrix.vecMul, _root_.Matrix.vecMul, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getD_map_range _ _ i.isLt, invertScalarWord, foldl_invertScalarStep_eq w _ w le_rfl,
    ← invertScalar]
  refine congrArg (· * _) (congrArg (invertScalar w) (funext fun c => ?_))
  rw [bhatBlock, List.getD_map_range _ _ c.isLt, trapdoorTransform_map_intCast,
    _root_.Matrix.vecMul_fromRows, _root_.Matrix.vecMul_one]
  simp only [ZMod.natCast_mod, Nat.cast_add, Pi.add_apply, _root_.Matrix.vecMul, dotProduct,
    decodeCtBody, Function.comp_apply, unpackRowVec, Cslib.Matrix.ofBinary_apply, Fin.val_zero,
    finProdFinEquiv_val, Nat.add_assoc]
  rw [← finProdFinEquiv_val (i, c)]
  exact congrArg (· + _) (natCast_trapdoorMaskSum rWord (i, c)
    (fun idx => Cslib.Matrix.binaryEntry (pkCols n mbar w) w ctWord 0 (1 + idx)) _ fun _ => rfl)

private theorem decryptCheckLeft_eq_true_iff {n mbar w Be : ℕ}
    (s : Fin n → ZMod (2 ^ w)) (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (sAbar : List ℕ) (ctWord : List Bool)
    (hsAbar : ∀ j : Fin mbar, (sAbar.getD j.val 0 : ZMod (2 ^ w)) = (s ᵥ* Abar) j) :
    decryptCheckLeft n mbar w Be sAbar ctWord = true ↔
      ∀ j : Fin mbar,
        (((decodeCtBody n mbar w ctWord).vec (Sum.inl j) - (s ᵥ* Abar) j).valMinAbs).natAbs ≤
          Be := by
  simp only [decryptCheckLeft, List.all_eq_true, List.mem_range]
  rw [Fin.forall_iff]
  refine forall₂_congr fun j hj => ?_
  rw [← isShortResidue_iff, modSub_eq_val, hsAbar ⟨j, hj⟩]
  simp [decodeCtBody, unpackRowVec, Cslib.Matrix.ofBinary_apply]

private theorem forall_mem_range_mul {n w : ℕ} {P : ℕ → Prop} :
    (∀ x ∈ List.range (n * w), P x) ↔ ∀ p : Fin n × Fin w, P (finProdFinEquiv p).val :=
  ⟨fun h p => h _ (List.mem_range.mpr (finProdFinEquiv p).isLt), fun h x hx => by
    have hx' : (finProdFinEquiv (finProdFinEquiv.symm ⟨x, List.mem_range.mp hx⟩)).val = x :=
      congrArg Fin.val (Equiv.apply_symm_apply _ _)
    exact hx' ▸ h _⟩

private theorem decryptCheckRight_eq_true_iff {n mbar w B1 : ℕ}
    (f : (ZMod 2)[X]) (u : Fin n → ZMod 2) (s : Fin n → ZMod (2 ^ w))
    (sList sAbar sH sHu : List ℕ) (rWord pkWord ctWord : List Bool)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w)))
    (hs : ∀ i : Fin n, (sList.getD i.val 0 : ZMod (2 ^ w)) = s i)
    (hsAbar : ∀ j : Fin mbar,
      (sAbar.getD j.val 0 : ZMod (2 ^ w)) = (s ᵥ* (decodePublicKey n mbar w pkWord).A.toCols₁) j)
    (hsH : ∀ r : Fin n, (sH.getD r.val 0 : ZMod (2 ^ w)) = (s ᵥ* H) r)
    (hsHu : ∀ r : Fin n, (sHu.getD r.val 0 : ZMod (2 ^ w)) = (s ᵥ* frdMatrix w f u) r) :
    decryptCheckRight n mbar w B1 sList sAbar sH sHu rWord pkWord ctWord = true ↔
      (∀ p : Fin n × Fin w,
        (s ᵥ* tagMatrix f (decodePublicKey n mbar w pkWord) u) (Sum.inr p) =
          (s ᵥ* taggedMatrix w (decodePublicKey n mbar w pkWord).A.toCols₁
            (decodeTrapdoor mbar n w rWord) H) (Sum.inr p)) ∧
      (∀ p : Fin n × Fin w,
        (((decodeCtBody n mbar w ctWord).vec (Sum.inr p) -
          (s ᵥ* taggedMatrix w (decodePublicKey n mbar w pkWord).A.toCols₁
            (decodeTrapdoor mbar n w rWord) H) (Sum.inr p)).valMinAbs).natAbs ≤ B1) := by
  rw [decryptCheckRight, List.all_eq_true, ← forall_and, forall_mem_range_mul]
  refine forall_congr' fun ⟨r, c⟩ => ?_
  have h1 : modSub w (2 ^ c.val * sH.getD r.val 0)
        (trapdoorMaskSum mbar (n * w) (finProdFinEquiv (r, c)).val rWord
          (fun j => sAbar.getD j 0)) =
      ((s ᵥ* taggedMatrix w (decodePublicKey n mbar w pkWord).A.toCols₁
        (decodeTrapdoor mbar n w rWord) H) (Sum.inr (r, c))).val := by
    rw [modSub_eq_val]
    congr 1
    rw [taggedMatrix, _root_.Matrix.vecMul_fromCols, Sum.elim_inr, taggedRightBlock,
      _root_.Matrix.vecMul_sub, Pi.sub_apply, ← _root_.Matrix.vecMul_vecMul,
      ← _root_.Matrix.vecMul_vecMul, vecMul_gadgetMatrix]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hsH r, Homomorphic.GSW.powersOfTwo,
      _root_.Matrix.vecMul, dotProduct]
    exact congrArg₂ (· - ·) rfl
      (natCast_trapdoorMaskSum rWord (r, c) (fun j => sAbar.getD j 0) _ hsAbar)
  have h2 : (((List.range n).map fun i =>
        sList.getD i 0 * Cslib.Matrix.binaryEntry (pkCols n mbar w) w pkWord i
          (1 + mbar + (finProdFinEquiv (r, c)).val)).sum + 2 ^ c.val * sHu.getD r.val 0) % 2 ^ w =
      ((s ᵥ* tagMatrix f (decodePublicKey n mbar w pkWord) u) (Sum.inr (r, c))).val := by
    rw [← Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos w)), ← ZMod.val_natCast (n := 2 ^ w),
      vecMul_tagMatrix_inr]
    congr 1
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      natCast_sum_range_mul, hs, hsHu r, _root_.Matrix.vecMul, dotProduct, _root_.Matrix.toCols₂,
      _root_.Matrix.of_apply, decodePublicKey, unpackRowVec, Cslib.Matrix.ofBinary_apply]
  simp only [finProdFinEquiv_val_div, finProdFinEquiv_val_mod, Bool.and_eq_true, beq_iff_eq, h1, h2,
    (ZMod.val_injective (2 ^ w)).eq_iff, ← isShortResidue_iff, modSub_eq_val, ZMod.natCast_zmod_val,
    decodeCtBody, unpackRowVec, Cslib.Matrix.ofBinary_apply, Fin.val_zero]

/-- On valid tags and canonical-length ciphertexts with invertible tag sum `H₀ + H_u`,
`wordDecryptWithCore` agrees identically with typed `mp12DecryptWith`. -/
theorem wordDecryptWithCore_eq {n mbar w : ℕ} (P : MP12Params n mbar w)
    (hw : 1 ≤ w) {fBits : List Bool} (hdeg : fBits.length = n)
    (hf : P.f = polyOfBits fBits) (hirr : Irreducible (polyOfBits fBits))
    (h0Coeffs : List ℕ) (rWord pkWord tagWord ctWord : List Bool)
    (htag : isValidTagWord n tagWord = true) (hct : ctWord.length = pkCols n mbar w * w)
    (hunit : IsUnit (frdMatrixOfCols w n (frdCols w (flLift w fBits) h0Coeffs) +
      frdMatrix w (polyOfBits fBits) (decodeTag n tagWord))) :
    wordDecryptWithCore n mbar w P.Be P.B1 (flLift w fBits) h0Coeffs rWord pkWord tagWord ctWord =
      mp12DecryptWith P (frdMatrixOfCols w n (frdCols w (flLift w fBits) h0Coeffs))
        (decodeTrapdoor mbar n w rWord) (decodePublicKey n mbar w pkWord)
        (decodeTag n tagWord) (decodeCtBody n mbar w ctWord) := by
  unfold wordDecryptWithCore mp12DecryptWith
  dsimp only
  rw [hf]
  simp only [htag, hct, Bool.not_true, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, decodeTag_ne_zero_of_isValidTagWord htag]
  set fl := flLift w fBits
  set cH := GaloisRingArith.add w fl h0Coeffs (tagBitsToNat n tagWord)
  set pk := decodePublicKey n mbar w pkWord
  set R := decodeTrapdoor mbar n w rWord
  set ct := decodeCtBody n mbar w ctWord
  set H := frdMatrixOfCols w n (frdCols w fl h0Coeffs) +
    frdMatrix w (polyOfBits fBits) (decodeTag n tagWord)
  have hH : frdMatrixOfCols w n (frdCols w fl cH) = H :=
    (frdMatrixOfCols_add hw ((length_flLift w fBits).trans hdeg) h0Coeffs _).trans
      (congrArg (_ + ·) (frdMatrixOfCols_tagBits hw hdeg tagWord))
  have hHinv : frdMatrixOfCols w n (frdCols w fl (GaloisRingArith.inv w fl cH)) = H⁻¹ :=
    hH ▸ frdMatrixOfCols_inv hw hdeg hirr cH (hH ▸ hunit)
  set sList := recoverSecretWord n mbar w (frdCols w fl (GaloisRingArith.inv w fl cH)) rWord ctWord
  have hs : (fun i : Fin n => (sList.getD i.val 0 : ZMod (2 ^ w))) =
      invertLWESecret w H⁻¹ R ct.vec :=
    funext fun j => hHinv ▸ recoverSecretWord_eq _ rWord ctWord j
  set sAbar := listVecMat n mbar w sList
    (fun i j => Cslib.Matrix.binaryEntry (pkCols n mbar w) w pkWord i (1 + j))
  have hsAbar : ∀ j : Fin mbar, (sAbar.getD j.val 0 : ZMod (2 ^ w)) =
      (invertLWESecret w H⁻¹ R ct.vec ᵥ* pk.A.toCols₁) j :=
    fun j => hs ▸ getD_listVecMat sList _ pk.A.toCols₁ (fun i j => by
      simp only [pk, decodePublicKey, unpackRowVec, Cslib.Matrix.ofBinary_apply,
        _root_.Matrix.toCols₁, _root_.Matrix.of_apply]) j
  classical
  apply ite_congr
  · apply propext
    rw [Bool.and_eq_true, decryptCheckLeft_eq_true_iff _ _ _ ctWord hsAbar,
      decryptCheckRight_eq_true_iff (polyOfBits fBits) (decodeTag n tagWord) _ sList _ _ _
        rWord pkWord ctWord H (fun i => congrFun hs i) hsAbar
        (fun r => hs ▸ getD_listVecMat sList _ H (fun i j => congrFun (congrFun hH i) j) r)
        (fun r => hs ▸ getD_listVecMat sList _ _
          (fun i j => congrFun (congrFun (frdMatrixOfCols_tagBits hw hdeg tagWord) i) j) r)]
    simp only [invertLWE, trapdoorLWE, IsShortErr, funext_iff, Pi.add_apply, Function.comp_apply,
      ZMod.coe_valMinAbs, Sum.forall, taggedMatrix, _root_.Matrix.vecMul_fromCols, Sum.elim_inl,
      pk, R, ct]
    refine ⟨fun ⟨hL, hR_eq, hR_short⟩ => ⟨⟨fun j => by
        simp [tagMatrix, _root_.Matrix.vecMul_fromCols],
      fun p => by linear_combination -hR_eq p⟩, hL, hR_short⟩,
      fun ⟨⟨_, hR⟩, hL, hR_short⟩ =>
        ⟨hL, fun p => eq_of_sub_eq_zero (by linear_combination -(hR p)), hR_short⟩⟩
  · intro _
    congr 1
    dsimp only [decryptPayload, LWE.decode, invertLWE]
    rw [← hs]
    simp only [modSub_eq_val, natCast_sum_range_mul, ct, decodeCtBody, pk, decodePublicKey,
      Cslib.Matrix.ofBinary_apply, Fin.val_zero, dotProduct]
  · intro _
    rfl

/-! ### Shared polynomial-time certificates -/

section PolyTime

variable {α : Type} {encIn : α ↪ List Bool}

/-- `isValidTagWord` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_isValidTagWord {n : α → ℕ} {tagWord : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (htag : ComputableInPolyTime tagWord encIn encBits) :
    ComputableInPolyTime (fun a => isValidTagWord (n a) (tagWord a)) encIn encBool := by
  have hlen : ComputableInPolyTime (fun a => (tagWord a).length) encIn encUnary :=
    ComputableInPolyTime.length_bits.comp htag
  have hany : ComputableInPolyTime (fun a => (tagWord a).any id) encIn encBool := by
    rw [show (fun a => (tagWord a).any id) = fun a => decide (true ∈ tagWord a) from
      funext fun a => Bool.eq_iff_iff.mpr (by simp [List.any_eq_true])]
    fun_prop
  unfold isValidTagWord
  realize_ppt

/-- `signedMod` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_signedMod {w : α → ℕ} {z : α → ℤ}
    (hw : ComputableInPolyTime w encIn encUnary) (hz : ComputableInPolyTime z encIn encIntBin) :
    ComputableInPolyTime (fun x => signedMod (w x) (z x)) encIn encNat := by
  have _ := ComputableInPolyTime.intBin_natCast
  unfold signedMod
  simp only [show ∀ k : ℕ, (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) from fun k => by norm_cast]
  realize_ppt

/-- `frdEntry` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_frdEntry {cols : α → List (List ℕ)} {i j : α → ℕ}
    (hcols : ComputableInPolyTime cols encIn (encList (encList encNat)))
    (hi : ComputableInPolyTime i encIn encUnary) (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a => frdEntry (cols a) (i a) (j a)) encIn encNat := by
  realize_ppt [frdEntry]

/-- `frdCols` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_frdCols {w : α → ℕ} {fl c : α → List ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn (encList encNat)) :
    ComputableInPolyTime (fun a => frdCols (w a) (fl a) (c a))
      encIn (encList (encList encNat)) := by
  realize_ppt [frdCols]

/-- `modSub` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_modSub {w a b : α → ℕ} (hw : ComputableInPolyTime w encIn encUnary)
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => modSub (w x) (a x) (b x)) encIn encNat := by
  realize_ppt [modSub]

@[local fun_prop]
private theorem computableInPolyTime_isShortResidue {w B v : α → ℕ}
    (hw : ComputableInPolyTime w encIn encUnary) (hB : ComputableInPolyTime B encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => isShortResidue (w x) (B x) (v x)) encIn encBool := by
  realize_ppt [isShortResidue]

/-- `pkBuildWord` is computable in polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_pkBuildWord {n mbar w : α → ℕ} {h0Cols : α → List (List ℕ)}
    {uvecWord aBarWord rWord : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary) (hmbar : ComputableInPolyTime mbar encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hh0 : ComputableInPolyTime h0Cols encIn (encList (encList encNat)))
    (huvec : ComputableInPolyTime uvecWord encIn encBits)
    (haBar : ComputableInPolyTime aBarWord encIn encBits)
    (hr : ComputableInPolyTime rWord encIn encBits) :
    ComputableInPolyTime
      (fun a => pkBuildWord (n a) (mbar a) (w a) (h0Cols a) (uvecWord a) (aBarWord a) (rWord a))
      encIn encBits := by
  realize_ppt [pkBuildWord, trapdoorMaskSum, pkCols]

@[local fun_prop]
private theorem computableInPolyTime_invertScalarWord {w : α → ℕ} {bBlock : α → List ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hb : ComputableInPolyTime bBlock encIn (encList encNat)) :
    ComputableInPolyTime (fun x => invertScalarWord (w x) (bBlock x)) encIn encNat := by
  have hstep : ComputableInPolyTime
      (fun (((w, bBlock), acc), l) => invertScalarStep w bBlock acc l)
      (encProd (encProd (encProd encUnary (encList encNat)) encNat) encUnary) encNat := by
    realize_ppt [invertScalarStep]
  exact ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encNat)
    (encL := encList encUnary) (encP := encProd encUnary (encList encNat))
    (par := fun x => (w x, bBlock x)) (list := fun x => List.range (w x)) (init := fun _ => 0)
    (step := fun par acc l => invertScalarStep par.1 par.2 acc l)
    (hw.prod hb) (ComputableInPolyTime.range.comp hw) (ComputableInPolyTime.const 0) hstep
    (B := w) hw.polyBounded fun x i hi => by
      have hiw : i ≤ w x := by simpa using hi
      rw [List.take_range, Nat.min_eq_left hiw, encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le.mpr (foldl_invertScalarStep_lt (w x) (bBlock x) i)).trans hiw

/-- `wordDecryptWithCore` is computable in deterministic polynomial time. -/
@[scoped fun_prop]
theorem computableInPolyTime_wordDecryptWithCore {n mbar w Be B1 : α → ℕ}
    {fl h0Coeffs : α → List ℕ} {rWord pkWord tagWord ctWord : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary) (hmbar : ComputableInPolyTime mbar encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary) (hBe : ComputableInPolyTime Be encIn encNat)
    (hB1 : ComputableInPolyTime B1 encIn encNat)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hh0 : ComputableInPolyTime h0Coeffs encIn (encList encNat))
    (hr : ComputableInPolyTime rWord encIn encBits)
    (hpk : ComputableInPolyTime pkWord encIn encBits)
    (htag : ComputableInPolyTime tagWord encIn encBits)
    (hct : ComputableInPolyTime ctWord encIn encBits) :
    ComputableInPolyTime
      (fun a => wordDecryptWithCore (n a) (mbar a) (w a) (Be a) (B1 a) (fl a) (h0Coeffs a)
        (rWord a) (pkWord a) (tagWord a) (ctWord a))
      encIn (encSilentOption encBool) := by
  have hbhat : ComputableInPolyTime
      (fun p : α × ℕ => bhatBlock (n p.1) (mbar p.1) (w p.1) (rWord p.1) (ctWord p.1) p.2)
      (encProd encIn encUnary) (encList encNat) := by
    realize_ppt [bhatBlock, trapdoorMaskSum, pkCols]
  have hlenCt : ComputableInPolyTime (fun a => (ctWord a).length) encIn encUnary :=
    ComputableInPolyTime.length_bits.comp hct
  realize_ppt [wordDecryptWithCore, tagBitsToNat, recoverSecretWord, listVecMat,
    decryptCheckLeft, decryptCheckRight, decryptPayload, trapdoorMaskSum, pkCols]

end PolyTime

end Cslib.Crypto.Protocols.MP12.WordInternal
