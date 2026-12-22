/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.Int.Table
public import CslibFrontier.Computability.Probabilistic.CenteredBinomial
public import CslibFrontier.Crypto.Computational.LWE.Decoding
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Basic
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Regularity.Concrete
public import CslibFrontier.Crypto.Computational.SIS.Native
public import CslibFrontier.Foundations.Data.Matrix.Binary
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Foundations.Data.Fin.Prod
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict-PPT Certificates for Micciancio–Peikert Trapdoor Algorithms

This module provides word-level computable realizations and uniform strict-PPT /
`ComputableInPolyTime` complexity certificates for centered-binomial trapdoor generation and
deterministic inversion algorithms in
`CslibFrontier.Crypto.Computational.LWE.Trapdoor.Basic`.

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.modSub`, `Cslib.Crypto.LWE.Trapdoor.signedMod`:
  shared modular-subtraction and signed-residue helpers over `2 ^ w`, reused by
  `CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA.Word.Internal.Arithmetic`.
* `Cslib.Crypto.LWE.Trapdoor.GenTrapWord`, `Cslib.Crypto.LWE.Trapdoor.InvertLWEWord`:
  bit-level output records with `enc_structure` encodings (`encGenTrapWord`, `encInvertLWEWord`).
* `Cslib.Crypto.LWE.Trapdoor.sampleTrapdoorMatrixWord`,
  `Cslib.Crypto.LWE.Trapdoor.taggedMatrixWord`, `Cslib.Crypto.LWE.Trapdoor.genTrapWord`:
  word-level Micciancio–Peikert trapdoor sampling and parity-check matrix assembly.
* `Cslib.Crypto.LWE.Trapdoor.invertSyndromeWord`:
  word-level deterministic syndrome inversion `invertSyndrome`.
* `Cslib.Crypto.LWE.Trapdoor.bhatWord`, `Cslib.Crypto.LWE.Trapdoor.invertScalarWord`,
  `Cslib.Crypto.LWE.Trapdoor.invertGadgetWord`, `Cslib.Crypto.LWE.Trapdoor.invertLWESecretWord`,
  `Cslib.Crypto.LWE.Trapdoor.invertLWEWord`:
  word-level gadget inversion (`invertScalarWord` shared with
  `MicciancioPeikertCCA.Word.Internal.Arithmetic`), secret recovery `invertLWESecret`, and LWE
  recovery `invertLWE`.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.natCast_modSub`, `Cslib.Crypto.LWE.Trapdoor.modSub_eq_val`,
  `Cslib.Crypto.LWE.Trapdoor.natCast_signedMod`,
  `Cslib.Crypto.LWE.Trapdoor.buildBinary_eq_toBinary`,
  `Cslib.Crypto.LWE.Trapdoor.invertScalarWord_eq`,
  `Cslib.Crypto.LWE.Trapdoor.computableInPolyTime_modSub`,
  `Cslib.Crypto.LWE.Trapdoor.computableInPolyTime_signedMod`,
  `Cslib.Crypto.LWE.Trapdoor.computableInPolyTime_invertScalarWord`:
  shared modular arithmetic, binary matrix builder, and scalar-inversion specifications and
  polynomial-time certificates consumed by both this module and
  `MicciancioPeikertCCA.Word.Internal.Arithmetic`.
* `Cslib.Crypto.LWE.Trapdoor.eval_genTrapWord`,
  `Cslib.Crypto.LWE.Trapdoor.eval_genTrapWord_publicMatrix`,
  `Cslib.Crypto.LWE.Trapdoor.mem_support_genTrapWord`,
  `Cslib.Crypto.LWE.Trapdoor.isPPTOn_genTrapWord`:
  exact distribution pushforward, support invariant, and uniform strict-PPT realization for
  `genTrap`.
* `Cslib.Crypto.LWE.Trapdoor.invertSyndromeWord_eq`,
  `Cslib.Crypto.LWE.Trapdoor.computableInPolyTime_invertSyndromeWord`:
  exact semantic agreement with `invertSyndrome` and polynomial-time certificate.
* `Cslib.Crypto.LWE.Trapdoor.invertLWESecretWord_eq`,
  `Cslib.Crypto.LWE.Trapdoor.invertLWEWord_eq`,
  `Cslib.Crypto.LWE.Trapdoor.computableInPolyTime_invertLWESecretWord`,
  `Cslib.Crypto.LWE.Trapdoor.computableInPolyTime_invertLWEWord`:
  exact semantic agreement with `invertLWESecret` / `invertLWE` and polynomial-time certificates.

## Scope

* All algorithms operate over `ZMod (2 ^ w)` via `Cslib.Matrix.toBinary` / `ofBinary` and signed
  integer lists via `Cslib.encIntTable`, matching `trapdoorPublicWord` from
  `CslibFrontier.Crypto.Computational.LWE.Trapdoor.Regularity.Concrete` and `LWE.decodeResidue` /
  `Cslib.Crypto.valMinAbsResidue`.
* `genTrapWord` realizes the library's centered-binomial `genTrap` over `ZMod (2 ^ w)`, not
  discrete-Gaussian trapdoor sampling.
* `invertSyndromeWord`, `invertLWESecretWord`, and `invertLWEWord` take the tag inverse `Hinv`
  (`hInvWord`) as an explicit input; inverting the tag matrix `H` is not computed in this module.
* Both exact word-level agreement (`=`) and uniform complexity (`IsPPTOn` /
  `ComputableInPolyTime`) are proved without modifying `Trapdoor.Basic`.

## References

* [MicciancioPeikert2012] Daniele Micciancio and Chris Peikert, "Trapdoors for Lattices: Simpler,
  Tighter, Faster, Smaller", EUROCRYPT 2012.
-/

public section

open _root_.Matrix

namespace Cslib.Crypto.LWE.Trapdoor

open Cslib.Probability Turing.MultiTapeTM

/-! ### Shared modular word helpers and binary matrix bridge -/

/-- Subtraction modulo `2 ^ w` on natural representatives. -/
@[expose] def modSub (w a b : ℕ) : ℕ :=
  (a % 2 ^ w + (2 ^ w - b % 2 ^ w)) % 2 ^ w

/-- Casting `modSub w a b` to `ZMod (2 ^ w)` equals `(a : ZMod (2 ^ w)) - b`. -/
theorem natCast_modSub (w a b : ℕ) :
    (modSub w a b : ZMod (2 ^ w)) = (a : ZMod (2 ^ w)) - (b : ZMod (2 ^ w)) := by
  have hle : b % 2 ^ w ≤ 2 ^ w := (Nat.mod_lt b (Nat.two_pow_pos w)).le
  simp only [modSub, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self]
  ring

/-- `modSub w a b` equals the canonical `ZMod (2 ^ w)` residue of `(a : ZMod (2 ^ w)) - b`. -/
theorem modSub_eq_val (w a b : ℕ) :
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

/-! ### Encodings, structures, serializers, and total decoders -/

/-- Bit-level output of word trapdoor generation `(A, R)`. -/
@[ext]
structure GenTrapWord where
  /-- Row-major `n × (mbar + n * w)` binary encoding of `A` matching `trapdoorPublicWord`. -/
  publicMatrix : List Bool
  /-- Row-major `mbar × (n * w)` signed integer table representing `R`. -/
  trapdoor : List (List ℤ)

/-- Binary-list encoding of `GenTrapWord`. -/
enc_structure encGenTrapWord : GenTrapWord where
  publicMatrix : encBits,
  trapdoor : Cslib.encIntTable

attribute [fun_prop] encGenTrapWord_publicMatrix_polyTime encGenTrapWord_trapdoor_polyTime
  encGenTrapWord_mk_polyTime

/-- Bit-level output of word LWE inversion `(s, e)`. -/
@[ext]
structure InvertLWEWord where
  /-- Binary vector encoding of the recovered secret `s : Fin n → ZMod (2 ^ w)`. -/
  secret : List Bool
  /-- Partitioned integer list representing the recovered error `e`. -/
  error : List ℤ

/-- Binary-list encoding of `InvertLWEWord`. -/
enc_structure encInvertLWEWord : InvertLWEWord where
  secret : encBits,
  error : (encList encIntBin)

attribute [fun_prop] encInvertLWEWord_secret_polyTime encInvertLWEWord_error_polyTime
  encInvertLWEWord_mk_polyTime

/-- Serialize an integer trapdoor matrix `R : Matrix (Fin mbar) (Fin n × Fin w) ℤ` into a
row-major `mbar × (n * w)` list of rows. -/
@[expose] def serializeTrapdoorIntMatrix {mbar n w : ℕ}
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) : List (List ℤ) :=
  List.ofFn fun i : Fin mbar =>
    List.ofFn fun off : Fin (n * w) => R i (finProdFinEquiv.symm off)

/-- Total decoder from a row-major integer table into a trapdoor matrix
`Matrix (Fin mbar) (Fin n × Fin w) ℤ`, zero-padding missing rows or columns. -/
@[expose] def decodeTrapdoorIntMatrix (mbar n w : ℕ) (rMat : List (List ℤ)) :
    _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ :=
  _root_.Matrix.of fun i p => Cslib.rowEntry rMat i.val (finProdFinEquiv p).val

/-- Total decoder from a row-major binary matrix word matching `trapdoorPublicWord` into a
partitioned parity-check matrix `Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w))`. -/
@[expose] def decodeTrapdoorPublic (n mbar w : ℕ) (word : List Bool) :
    _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) :=
  _root_.Matrix.of fun i x =>
    match x with
    | Sum.inl j =>
        (Cslib.Matrix.binaryEntry (mbar + n * w) w word i.val j.val : ZMod (2 ^ w))
    | Sum.inr p =>
        (Cslib.Matrix.binaryEntry (mbar + n * w) w word i.val
          (mbar + (finProdFinEquiv p).val) : ZMod (2 ^ w))

/-- Canonical serializer for a `genTrap` output `(A, R)` into `GenTrapWord`. -/
@[expose] def serializeGenTrapOut {n mbar w : ℕ}
    (out : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) ×
      _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) : GenTrapWord :=
  ⟨trapdoorPublicWord out.1, serializeTrapdoorIntMatrix out.2⟩

/-- Total decoder from `GenTrapWord` to `(A, R)`. -/
@[expose] def decodeGenTrapOut (n mbar w : ℕ) (out : GenTrapWord) :
    _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) ×
      _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ :=
  (decodeTrapdoorPublic n mbar w out.publicMatrix,
    decodeTrapdoorIntMatrix mbar n w out.trapdoor)

/-- Canonical serializer for a partitioned integer vector `Fin mbar ⊕ (Fin n × Fin w) → ℤ`. -/
@[expose] def serializePartitionedIntVec {mbar n w : ℕ}
    (z : Fin mbar ⊕ (Fin n × Fin w) → ℤ) : List ℤ :=
  List.ofFn (fun j : Fin mbar => z (Sum.inl j)) ++
    List.ofFn (fun off : Fin (n * w) => z (Sum.inr (finProdFinEquiv.symm off)))

/-- Total decoder from an integer list to a partitioned vector
`Fin mbar ⊕ (Fin n × Fin w) → ℤ`, zero-padding out-of-range entries. -/
@[expose] def decodePartitionedIntVec (mbar n w : ℕ) (vec : List ℤ) :
    Fin mbar ⊕ (Fin n × Fin w) → ℤ
  | Sum.inl j => vec.getD j.val 0
  | Sum.inr p => vec.getD (mbar + (finProdFinEquiv p).val) 0

/-- Canonical serializer for a partitioned modular vector
`Fin mbar ⊕ (Fin n × Fin w) → ZMod (2 ^ w)`. -/
@[expose] def serializePartitionedZModVec {mbar n w : ℕ}
    (b : Fin mbar ⊕ (Fin n × Fin w) → ZMod (2 ^ w)) : List Bool :=
  LWE.serializeSecret fun k : Fin (mbar + n * w) =>
    (finSumFinEquiv.symm k).elim (fun j => b (Sum.inl j))
      (fun off => b (Sum.inr (finProdFinEquiv.symm off)))

/-- Total decoder from a binary word to a partitioned modular vector
`Fin mbar ⊕ (Fin n × Fin w) → ZMod (2 ^ w)`. -/
@[expose] def decodePartitionedZModVec (mbar n w : ℕ) (word : List Bool) :
    Fin mbar ⊕ (Fin n × Fin w) → ZMod (2 ^ w)
  | Sum.inl j => (Cslib.Matrix.binaryEntry (mbar + n * w) w word 0 j.val : ZMod (2 ^ w))
  | Sum.inr p =>
      (Cslib.Matrix.binaryEntry (mbar + n * w) w word 0
        (mbar + (finProdFinEquiv p).val) : ZMod (2 ^ w))

/-- Canonical serializer for an `invertLWE` output `(s, e)` into `InvertLWEWord`. -/
@[expose] def serializeInvertLWEOut {n mbar w : ℕ}
    (out : (Fin n → ZMod (2 ^ w)) × (Fin mbar ⊕ (Fin n × Fin w) → ℤ)) : InvertLWEWord :=
  ⟨LWE.serializeSecret out.1, serializePartitionedIntVec out.2⟩

/-- Total decoder from `InvertLWEWord` to `(s, e)`. -/
@[expose] def decodeInvertLWEOut (mbar n w : ℕ) (out : InvertLWEWord) :
    (Fin n → ZMod (2 ^ w)) × (Fin mbar ⊕ (Fin n × Fin w) → ℤ) :=
  (LWE.decodeSecret n w out.secret, decodePartitionedIntVec mbar n w out.error)

/-- Round-trip identity for `decodeTrapdoorIntMatrix` and `serializeTrapdoorIntMatrix`. -/
@[simp] theorem decode_serializeTrapdoorIntMatrix {mbar n w : ℕ}
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) :
    decodeTrapdoorIntMatrix mbar n w (serializeTrapdoorIntMatrix R) = R := by
  ext i p
  unfold decodeTrapdoorIntMatrix Cslib.rowEntry serializeTrapdoorIntMatrix
  rw [_root_.Matrix.of_apply, List.getD_ofFn_of_lt _ i.isLt,
    List.getD_ofFn_of_lt _ (finProdFinEquiv p).isLt, Fin.eta, Equiv.symm_apply_apply]

/-- Round-trip identity for `decodeTrapdoorPublic` and `trapdoorPublicWord`. -/
@[simp] theorem decodeTrapdoorPublic_trapdoorPublicWord {n mbar w : ℕ}
    (A : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w))) :
    decodeTrapdoorPublic n mbar w (trapdoorPublicWord A) = A := by
  ext i x
  rcases x with j | ⟨r, c⟩
  · exact binaryEntry_trapdoorPublicWord_inl A i j
  · simpa [decodeTrapdoorPublic, finProdFinEquiv] using binaryEntry_trapdoorPublicWord_inr A i r c

/-- Round-trip identity for `decodeGenTrapOut` and `serializeGenTrapOut`. -/
@[simp] theorem decode_serializeGenTrapOut {n mbar w : ℕ}
    (out : _root_.Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)) ×
      _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ) :
    decodeGenTrapOut n mbar w (serializeGenTrapOut out) = out := by
  ext <;> simp [decodeGenTrapOut, serializeGenTrapOut]

/-- Round-trip identity for `decodePartitionedIntVec` and `serializePartitionedIntVec`. -/
@[simp] theorem decode_serializePartitionedIntVec {mbar n w : ℕ}
    (z : Fin mbar ⊕ (Fin n × Fin w) → ℤ) :
    decodePartitionedIntVec mbar n w (serializePartitionedIntVec z) = z := by
  ext x
  rcases x with j | p <;>
    simp only [decodePartitionedIntVec, serializePartitionedIntVec, List.getD_ofFn_append]
  · simp
  · have hp : mbar + (finProdFinEquiv p).val - mbar < n * w := by
      rw [Nat.add_sub_cancel_left]
      exact (finProdFinEquiv p).isLt
    split_ifs
    · omega
    · simp only [Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]

/-- Round-trip identity for `decodePartitionedZModVec` and `serializePartitionedZModVec`. -/
@[simp] theorem decode_serializePartitionedZModVec {mbar n w : ℕ}
    (b : Fin mbar ⊕ (Fin n × Fin w) → ZMod (2 ^ w)) :
    decodePartitionedZModVec mbar n w (serializePartitionedZModVec b) = b := by
  let v : Fin (mbar + n * w) → ZMod (2 ^ w) := fun k =>
    (finSumFinEquiv.symm k).elim (fun j' => b (Sum.inl j'))
      (fun off => b (Sum.inr (finProdFinEquiv.symm off)))
  ext x
  rcases x with j | p
  · have h := congrArg (fun f => f (Fin.castAdd (n * w) j)) (LWE.decode_serializeSecret v)
    have heq : (finSumFinEquiv.symm (Fin.castAdd (n * w) j) : Fin mbar ⊕ Fin (n * w)) =
        Sum.inl j := (Equiv.symm_apply_eq _).mpr rfl
    rw [LWE.decodeSecret, Cslib.Matrix.ofBinary_apply, Fin.val_zero] at h
    dsimp only [v] at h
    rw [heq, Sum.elim_inl] at h
    exact h
  · have h := congrArg (fun f => f (Fin.natAdd mbar (finProdFinEquiv p)))
      (LWE.decode_serializeSecret v)
    have heq : (finSumFinEquiv.symm (Fin.natAdd mbar (finProdFinEquiv p)) :
        Fin mbar ⊕ Fin (n * w)) = Sum.inr (finProdFinEquiv p) :=
      (Equiv.symm_apply_eq _).mpr rfl
    rw [LWE.decodeSecret, Cslib.Matrix.ofBinary_apply, Fin.val_zero] at h
    dsimp only [v] at h
    rw [heq, Sum.elim_inr, Equiv.symm_apply_apply] at h
    exact h

/-- Round-trip identity for `decodeInvertLWEOut` and `serializeInvertLWEOut`. -/
@[simp] theorem decode_serializeInvertLWEOut {n mbar w : ℕ}
    (out : (Fin n → ZMod (2 ^ w)) × (Fin mbar ⊕ (Fin n × Fin w) → ℤ)) :
    decodeInvertLWEOut mbar n w (serializeInvertLWEOut out) = out := by
  ext <;> simp [decodeInvertLWEOut, serializeInvertLWEOut]

/-! ### Word-level trapdoor sampling and `taggedMatrix` realization -/

/-- Sample an `mbar × (n * w)` row-major integer trapdoor matrix word with independent
centered-binomial entries of parameter `η`. -/
@[expose] noncomputable def sampleTrapdoorMatrixWord (mbar n w η : ℕ) :
    ProbComp (List (List ℤ)) :=
  OracleComp.replicate mbar (OracleComp.replicate (n * w) (ProbComp.sampleCenteredBinomial η))

/-- Word-level implementation of `taggedMatrix w Abar R H`, producing the row-major binary matrix
word `[Abar | H * G - Abar * R]` matching `trapdoorPublicWord`. -/
@[expose] def taggedMatrixWord (n mbar w : ℕ) (aBarWord : List Bool)
    (rMat : List (List ℤ)) (hWord : List Bool) : List Bool :=
  Cslib.Matrix.buildBinary n (mbar + n * w) w fun i k =>
    if decide (k < mbar) then
      Cslib.Matrix.binaryEntry mbar w aBarWord i k
    else
      let off := k - mbar
      let hTerm : ℤ :=
        (Cslib.Matrix.binaryEntry n w hWord i (off / w) : ℤ) * ((2 ^ (off % w) : ℕ) : ℤ)
      let arDot : ℤ :=
        ((List.range mbar).map fun j =>
          (Cslib.Matrix.binaryEntry mbar w aBarWord i j : ℤ) * Cslib.rowEntry rMat j off).sum
      signedMod w (hTerm - arDot)

/-- Word-level Micciancio–Peikert trapdoor generator `genTrap n mbar w η H` operating directly on
binary matrix words and centered-binomial integer tables. -/
@[expose] noncomputable def genTrapWord (n mbar w η : ℕ) (hWord : List Bool) :
    ProbComp GenTrapWord := do
  let aBarWord ← Cslib.BitString.sampleList (n * mbar * w)
  let rMat ← sampleTrapdoorMatrixWord mbar n w η
  return ⟨taggedMatrixWord n mbar w aBarWord rMat hWord, rMat⟩

private theorem replicate_mul_eq_flatten (n w : ℕ) (p : ProbComp ℤ) :
    OracleComp.replicate (n * w) p =
      List.flatten <$> OracleComp.replicate n (OracleComp.replicate w p) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.succ_mul, Nat.add_comm (n * w) w, OracleComp.replicate_add, ih,
        OracleComp.replicate_succ]
      simp only [bind_map_left, map_bind, Functor.map_map, List.flatten_cons]
      congr 1
      ext front
      exact bind_pure_comp (m := ProbComp) (fun a_1 => front ++ a_1.flatten)
        (OracleComp.replicate n (OracleComp.replicate w p))

private theorem eval_sampleTrapdoorRowWord (n w η : ℕ) :
    ProbComp.eval (OracleComp.replicate (n * w) (ProbComp.sampleCenteredBinomial η)) =
      (ProbComp.eval (sampleTrapdoorRow n w η)).map
        (fun row => List.ofFn fun off : Fin (n * w) => row (finProdFinEquiv.symm off)) := by
  have hrow : ProbComp.eval (OracleComp.replicate w (ProbComp.sampleCenteredBinomial η)) =
      (ProbComp.eval (OracleComp.replicateFin w (ProbComp.sampleCenteredBinomial η))).map
        List.ofFn := by
    rw [← OracleComp.map_ofFn_replicateFin, ProbComp.eval_map]
  have houter := ProbComp.eval_replicateFin_map hrow n
  rw [replicate_mul_eq_flatten, sampleTrapdoorRow, ProbComp.eval_map, houter, ProbComp.eval_map,
    PMF.map_comp, PMF.map_comp]
  congr 1
  funext blocks
  exact (Cslib.BitString.ofFn_blocksEquiv_symm blocks).symm

private theorem eval_sampleTrapdoorMatrixWord (mbar n w η : ℕ) :
    ProbComp.eval (sampleTrapdoorMatrixWord mbar n w η) =
      (ProbComp.eval (sampleTrapdoorMatrix mbar n w η)).map serializeTrapdoorIntMatrix := by
  rw [sampleTrapdoorMatrixWord, sampleTrapdoorMatrix,
    ProbComp.eval_replicateFin_map (eval_sampleTrapdoorRowWord n w η) mbar]
  rfl

/-- Word-level `taggedMatrixWord` matches `trapdoorPublicWord` of `taggedMatrix` on the decoded
blocks `Abar`, `R`, and `H`. -/
theorem taggedMatrixWord_eq (n mbar w : ℕ) (aBarWord : List Bool)
    (rMat : List (List ℤ)) (hWord : List Bool) :
    taggedMatrixWord n mbar w aBarWord rMat hWord =
      trapdoorPublicWord
        (taggedMatrix w
          (Cslib.Matrix.ofBinary n mbar w aBarWord)
          (decodeTrapdoorIntMatrix mbar n w rMat)
          (Cslib.Matrix.ofBinary n n w hWord)) := by
  rw [taggedMatrixWord, trapdoorPublicWord]
  refine buildBinary_eq_toBinary _ _ fun i k => ?_
  rcases hsum : finSumFinEquiv.symm k with j | q
  · have hk : k = Fin.castAdd (n * w) j := (Equiv.symm_apply_eq _).mp hsum
    subst hk
    simp [taggedMatrix, Cslib.Matrix.ofBinary_apply]
  · have hk : k = Fin.natAdd mbar q := (Equiv.symm_apply_eq _).mp hsum
    subst hk
    have hge : ¬ (mbar + q.val < mbar) := Nat.not_lt.mpr (Nat.le_add_right mbar q.val)
    have hq_div : (finProdFinEquiv.symm q).1.val = q.val / w := by
      simpa only [Equiv.apply_symm_apply] using
        (finProdFinEquiv_val_div (finProdFinEquiv.symm q)).symm
    have hq_mod : (finProdFinEquiv.symm q).2.val = q.val % w := by
      simpa only [Equiv.apply_symm_apply] using
        (finProdFinEquiv_val_mod (finProdFinEquiv.symm q)).symm
    simp only [Fin.val_natAdd, hge, decide_false, Bool.false_eq_true, ↓reduceIte,
      Nat.add_sub_cancel_left, Sum.elim_inr, taggedMatrix, _root_.Matrix.fromCols_apply_inr,
      taggedRightBlock, _root_.Matrix.sub_apply, _root_.Matrix.mul_apply, gadgetMatrix_apply,
      natCast_signedMod, List.map_range_eq_ofFn, List.sum_ofFn]
    push_cast
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Cslib.Matrix.ofBinary_apply, _root_.Matrix.map_apply, decodeTrapdoorIntMatrix, Cslib.rowEntry,
      _root_.Matrix.of_apply, hq_div, hq_mod, finProdFinEquiv.apply_symm_apply]

/-- Canonical-input specialization of `taggedMatrixWord_eq`. -/
@[simp] theorem taggedMatrixWord_canonical {n mbar w : ℕ}
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    taggedMatrixWord n mbar w (Cslib.Matrix.toBinary Abar) (serializeTrapdoorIntMatrix R)
        (Cslib.Matrix.toBinary H) =
      trapdoorPublicWord (taggedMatrix w Abar R H) := by
  rw [taggedMatrixWord_eq, Cslib.Matrix.ofBinary_toBinary, decode_serializeTrapdoorIntMatrix,
    Cslib.Matrix.ofBinary_toBinary]

/-- Word trapdoor generation has the exact serialized output distribution of `genTrap`. -/
theorem eval_genTrapWord (n mbar w η : ℕ) (hWord : List Bool) :
    ProbComp.eval (genTrapWord n mbar w η hWord) =
      (ProbComp.eval (genTrap n mbar w η (Cslib.Matrix.ofBinary n n w hWord))).map
        serializeGenTrapOut := by
  rw [genTrapWord, genTrap]
  have haBar : BitString.uniformList (n * mbar * w) =
      (ProbComp.eval (LWE.sampleMatrix n mbar w)).map Cslib.Matrix.toBinary := by
    rw [LWE.eval_sampleMatrix, LWE.map_toBinary_matrix_uniform]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, haBar,
    eval_sampleTrapdoorMatrixWord, PMF.bind_map, PMF.map_bind]
  congr 1
  ext Abar
  congr 1
  ext R
  simp [serializeGenTrapOut, taggedMatrixWord_eq, Cslib.Matrix.ofBinary_toBinary,
    decode_serializeTrapdoorIntMatrix]

/-- The public-matrix projection of `genTrapWord` equals `genTrapPublicWordLaw`. -/
theorem eval_genTrapWord_publicMatrix (n mbar w η : ℕ)
    (H : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    (ProbComp.eval (genTrapWord n mbar w η (Cslib.Matrix.toBinary H))).map
        GenTrapWord.publicMatrix =
      genTrapPublicWordLaw n mbar w η H := by
  rw [eval_genTrapWord, Cslib.Matrix.ofBinary_toBinary, PMF.map_comp, genTrapPublicWordLaw]
  rfl

/-- Support invariant for `genTrapWord`: every sampled `GenTrapWord` decodes to a valid `H`-tag
trapdoor pair for `taggedMatrix` with trapdoor magnitudes bounded by `η` and exact dimensions. -/
theorem mem_support_genTrapWord {n mbar w η : ℕ} {hWord : List Bool}
    (hH : IsUnit (Cslib.Matrix.ofBinary n n w hWord)) {out : GenTrapWord}
    (hout : out ∈ (ProbComp.eval (genTrapWord n mbar w η hWord)).support) :
    IsHTagTrapdoor w (decodeTrapdoorPublic n mbar w out.publicMatrix)
        (decodeTrapdoorIntMatrix mbar n w out.trapdoor) (Cslib.Matrix.ofBinary n n w hWord) ∧
      out.publicMatrix.length = n * (mbar + n * w) * w ∧
      out.trapdoor.length = mbar ∧
      (∀ row ∈ out.trapdoor, row.length = n * w ∧ ∀ z ∈ row, z.natAbs ≤ η) := by
  rw [eval_genTrapWord, PMF.mem_support_map_iff] at hout
  rcases hout with ⟨⟨A, R⟩, hmem, rfl⟩
  obtain ⟨hTag, hR, _⟩ := mem_support_genTrap n mbar w η hH hmem
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [serializeGenTrapOut] using hTag
  · simp [serializeGenTrapOut]
  · simp [serializeGenTrapOut, serializeTrapdoorIntMatrix]
  · intro row hrow
    simp only [serializeGenTrapOut, serializeTrapdoorIntMatrix, List.mem_ofFn] at hrow
    rcases hrow with ⟨i, rfl⟩
    refine ⟨by simp, fun z hz => ?_⟩
    simp only [List.mem_ofFn] at hz
    rcases hz with ⟨off, rfl⟩
    exact hR i (finProdFinEquiv.symm off)

/-! ### Word-level syndrome inversion and LWE inversion -/

private theorem binaryEntry_colVec_eq_decodeSecret (n w : ℕ) (uWord : List Bool)
    (k : Fin n) :
    Cslib.Matrix.ofBinary n 1 w uWord k 0 = LWE.decodeSecret n w uWord k := by
  rw [Cslib.Matrix.ofBinary_apply, LWE.decodeSecret, Cslib.Matrix.ofBinary_apply]
  congr 1
  simp [Cslib.Matrix.binaryEntry]

private theorem getD_mulBinary_eq_gadgetDecomp {n w : ℕ} (hinvU : List Bool)
    (u : Fin n → ZMod (2 ^ w))
    (hmatch : ∀ i : Fin n, Cslib.Matrix.ofBinary n 1 w hinvU i 0 = u i)
    {off : ℕ} (hoff : off < n * w) :
    (if hinvU.getD off false then (1 : ℤ) else 0) =
      gadgetDecomp w u (finProdFinEquiv.symm ⟨off, hoff⟩) := by
  let p := finProdFinEquiv.symm ⟨off, hoff⟩
  have hp1 : p.1.val = off / w := by
    simpa only [p, Equiv.apply_symm_apply, Fin.val_mk] using (finProdFinEquiv_val_div p).symm
  have hp2 : p.2.val = off % w := by
    simpa only [p, Equiv.apply_symm_apply, Fin.val_mk] using (finProdFinEquiv_val_mod p).symm
  have hval : (u p.1).val = Cslib.Matrix.binaryEntry 1 w hinvU p.1.val 0 := by
    rw [← hmatch p.1, Cslib.Matrix.ofBinary_apply, Fin.val_zero,
      ZMod.val_natCast_of_lt (Cslib.Matrix.binaryEntry_lt 1 w hinvU p.1.val 0)]
  have hbit : (u p.1).val.testBit p.2.val = hinvU.getD off false := by
    rw [hval, Cslib.Matrix.binaryEntry, mul_one, Nat.add_zero,
      ← Cslib.BitString.lsbValue_eq_foldr_bit, Cslib.BitString.testBit_lsbValue]
    have hget : (Cslib.BitString.listRow w p.1.val hinvU).getD p.2.val false =
        (Cslib.BitString.listRow w p.1.val hinvU)[p.2.val]'(by simp) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some]
    rw [hget, Cslib.BitString.getElem_listRow p.2.isLt, hp1, hp2, Nat.div_add_mod']
  change _ = gadgetDecomp w u p
  simp only [gadgetDecomp, Cslib.Crypto.Homomorphic.GSW.bitDecomp, hbit]
  cases hinvU.getD off false <;> simp

/-- Word-level implementation of `invertSyndrome w Hinv R u` returning the partitioned signed
integer vector `Fin mbar ⊕ (Fin n × Fin w) → ℤ` in list form. -/
@[expose] def invertSyndromeWord (n mbar w : ℕ) (hInvWord : List Bool) (rMat : List (List ℤ))
    (uWord : List Bool) : List ℤ :=
  let hinvU := Cslib.Matrix.mulBinary n n 1 w hInvWord uWord
  let top := (List.range mbar).map fun j =>
    ((List.range (n * w)).map fun off =>
      if hinvU.getD off false then Cslib.rowEntry rMat j off else 0).sum
  let bot := (List.range (n * w)).map fun off =>
    if hinvU.getD off false then (1 : ℤ) else 0
  top ++ bot

/-- Word-level `invertSyndromeWord` agrees identically with `serializePartitionedIntVec` of
`invertSyndrome` on the decoded inputs `Hinv`, `R`, and `u`. -/
theorem invertSyndromeWord_eq (n mbar w : ℕ) (hInvWord : List Bool) (rMat : List (List ℤ))
    (uWord : List Bool) :
    invertSyndromeWord n mbar w hInvWord rMat uWord =
      serializePartitionedIntVec
        (invertSyndrome w
          (Cslib.Matrix.ofBinary n n w hInvWord)
          (decodeTrapdoorIntMatrix mbar n w rMat)
          (LWE.decodeSecret n w uWord)) := by
  let Hinv := Cslib.Matrix.ofBinary n n w hInvWord
  let R := decodeTrapdoorIntMatrix mbar n w rMat
  let u := LWE.decodeSecret n w uWord
  let hinvU := Cslib.Matrix.mulBinary n n 1 w hInvWord uWord
  have hmatch : ∀ i : Fin n, Cslib.Matrix.ofBinary n 1 w hinvU i 0 = (Hinv *ᵥ u) i := by
    intro i
    simp only [hinvU, Cslib.Matrix.ofBinary_mulBinary, _root_.Matrix.mul_apply,
      _root_.Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [binaryEntry_colVec_eq_decodeSecret]
  dsimp only [invertSyndromeWord, serializePartitionedIntVec]
  congr 1
  · rw [List.map_range_eq_ofFn]
    refine List.ofFn_inj.mpr (funext fun j => ?_)
    rw [List.map_range_eq_ofFn, List.sum_ofFn, invertSyndrome, liftPreimage_inl,
      _root_.Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv.symm]
    refine Finset.sum_congr rfl fun off _ => ?_
    rw [← getD_mulBinary_eq_gadgetDecomp hinvU (Hinv *ᵥ u) hmatch off.isLt]
    split_ifs <;> simp [decodeTrapdoorIntMatrix, Cslib.rowEntry, Nat.mod_add_div]
  · rw [List.map_range_eq_ofFn]
    refine List.ofFn_inj.mpr (funext fun off => ?_)
    exact getD_mulBinary_eq_gadgetDecomp hinvU (Hinv *ᵥ u) hmatch off.isLt

/-- Canonical-input specialization of `invertSyndromeWord_eq`. -/
@[simp] theorem invertSyndromeWord_canonical {n mbar w : ℕ}
    (Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w)))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (u : Fin n → ZMod (2 ^ w)) :
    invertSyndromeWord n mbar w (Cslib.Matrix.toBinary Hinv) (serializeTrapdoorIntMatrix R)
        (LWE.serializeSecret u) =
      serializePartitionedIntVec (invertSyndrome w Hinv R u) := by
  rw [invertSyndromeWord_eq, Cslib.Matrix.ofBinary_toBinary, decode_serializeTrapdoorIntMatrix,
    LWE.decode_serializeSecret]

/-- Word-level `b ᵥ* (trapdoorTransform R).map Int.cast` as an `n × w` binary matrix word. -/
@[expose] def bhatWord (mbar n w : ℕ) (rMat : List (List ℤ)) (bWord : List Bool) : List Bool :=
  Cslib.Matrix.buildBinary n w w fun i j =>
    let off := i * w + j
    let rSum : ℤ :=
      ((List.range mbar).map fun k =>
        (Cslib.Matrix.binaryEntry (mbar + n * w) w bWord 0 k : ℤ) *
          Cslib.rowEntry rMat k off).sum
    let bRight : ℤ :=
      (Cslib.Matrix.binaryEntry (mbar + n * w) w bWord 0 (mbar + off) : ℤ)
    signedMod w (rSum + bRight)

private def invertScalarStep (w : ℕ) (bBlock : List ℕ) (acc l : ℕ) : ℕ :=
  let idx := w - 1 - l
  acc + (LWE.decodeResidue w (modSub w (bBlock.getD idx 0) (2 ^ idx * acc))).toNat * 2 ^ l

/-- Word-level `invertScalarAux w b w` on a `w`-entry residue block `bBlock : List ℕ`, shared with
`MicciancioPeikertCCA.Word.Internal.Arithmetic`. -/
@[expose] def invertScalarWord (w : ℕ) (bBlock : List ℕ) : ℕ :=
  (List.range w).foldl
    (fun acc l =>
      let idx := w - 1 - l
      acc + (LWE.decodeResidue w (modSub w (bBlock.getD idx 0) (2 ^ idx * acc))).toNat * 2 ^ l)
    0

/-- Word-level gadget inversion `invertGadget w b` producing `LWE.serializeSecret` bits. -/
@[expose] def invertGadgetWord (n w : ℕ) (bhatWord : List Bool) : List Bool :=
  Cslib.Matrix.buildBinary 1 n w fun _ i =>
    invertScalarWord w ((List.range w).map fun j => Cslib.Matrix.binaryEntry w w bhatWord i j)

/-- Word-level LWE secret recovery `invertLWESecret w Hinv R b`, returning `LWE.serializeSecret`
bits of `s : Fin n → ZMod (2 ^ w)`. -/
@[expose] def invertLWESecretWord (n mbar w : ℕ) (hInvWord : List Bool) (rMat : List (List ℤ))
    (bWord : List Bool) : List Bool :=
  Cslib.Matrix.mulBinary 1 n n w (invertGadgetWord n w (bhatWord mbar n w rMat bWord)) hInvWord

/-- Word-level full LWE inversion `invertLWE w Abar R H Hinv b`, returning `InvertLWEWord` `(s, e)`
over `LWE.serializeSecret` and partitioned integer error list. -/
@[expose] def invertLWEWord (n mbar w : ℕ) (aBarWord : List Bool) (rMat : List (List ℤ))
    (hWord hInvWord bWord : List Bool) : InvertLWEWord :=
  let sWord := invertLWESecretWord n mbar w hInvWord rMat bWord
  let aWord := taggedMatrixWord n mbar w aBarWord rMat hWord
  let saWord := Cslib.Matrix.mulBinary 1 n (mbar + n * w) w sWord aWord
  let eList := (List.range (mbar + n * w)).map fun k =>
    let bEntry := Cslib.Matrix.binaryEntry (mbar + n * w) w bWord 0 k
    let saEntry := Cslib.Matrix.binaryEntry (mbar + n * w) w saWord 0 k
    Cslib.Crypto.valMinAbsResidue (2 ^ w) (modSub w bEntry saEntry)
  ⟨sWord, eList⟩

private theorem ofBinary_bhatWord (mbar n w : ℕ) (rMat : List (List ℤ)) (bWord : List Bool)
    (i : Fin n) (j : Fin w) :
    Cslib.Matrix.ofBinary n w w (bhatWord mbar n w rMat bWord) i j =
      ((decodePartitionedZModVec mbar n w bWord ᵥ*
        (trapdoorTransform (decodeTrapdoorIntMatrix mbar n w rMat)).map Int.cast) (i, j)) := by
  rw [bhatWord, Cslib.Matrix.ofBinary_buildBinary, _root_.Matrix.of_apply, natCast_signedMod,
    List.map_range_eq_ofFn, List.sum_ofFn]
  push_cast
  rw [_root_.Matrix.vecMul, dotProduct, Fintype.sum_sum_type, trapdoorTransform]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [decodePartitionedZModVec, decodeTrapdoorIntMatrix, Cslib.rowEntry, finProdFinEquiv,
      Nat.add_comm, Nat.mul_comm]
  · simp [decodePartitionedZModVec, _root_.Matrix.one_apply, Nat.add_comm, Nat.mul_comm]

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

/-- `invertScalarWord` equals `invertScalarAux w _ w` on the decoded residue block. -/
theorem invertScalarWord_eq (w : ℕ) (bBlock : List ℕ) :
    invertScalarWord w bBlock =
      invertScalarAux w (fun j : Fin w => (bBlock.getD j.val 0 : ZMod (2 ^ w))) w :=
  foldl_invertScalarStep_eq w bBlock w le_rfl

/-- Decoded `invertGadgetWord` agrees with `invertGadget` on `ofBinary n w w bhatWord`. -/
theorem decode_invertGadgetWord (n w : ℕ) (bhatWord : List Bool) :
    LWE.decodeSecret n w (invertGadgetWord n w bhatWord) =
      invertGadget w (fun p => Cslib.Matrix.ofBinary n w w bhatWord p.1 p.2) := by
  ext i
  simp only [LWE.decodeSecret, invertGadgetWord, Cslib.Matrix.ofBinary_buildBinary,
    _root_.Matrix.of_apply, invertGadget, invertScalar, invertScalarWord_eq]
  refine congrArg (Nat.cast : ℕ → ZMod (2 ^ w))
    (congrArg (invertScalarAux w · w) (funext fun j => ?_))
  rw [List.getD_map_range _ _ j.isLt, Cslib.Matrix.ofBinary_apply]

/-- Word-level `invertLWESecretWord` agrees with `LWE.serializeSecret` of `invertLWESecret` on the
decoded inputs `Hinv`, `R`, and `b`. -/
theorem invertLWESecretWord_eq (n mbar w : ℕ) (hInvWord : List Bool) (rMat : List (List ℤ))
    (bWord : List Bool) :
    invertLWESecretWord n mbar w hInvWord rMat bWord =
      LWE.serializeSecret
        (invertLWESecret w
          (Cslib.Matrix.ofBinary n n w hInvWord)
          (decodeTrapdoorIntMatrix mbar n w rMat)
          (decodePartitionedZModVec mbar n w bWord)) := by
  have hdec : LWE.decodeSecret n w (invertLWESecretWord n mbar w hInvWord rMat bWord) =
      invertLWESecret w
        (Cslib.Matrix.ofBinary n n w hInvWord)
        (decodeTrapdoorIntMatrix mbar n w rMat)
        (decodePartitionedZModVec mbar n w bWord) := by
    ext j
    simp only [LWE.decodeSecret, invertLWESecretWord, Cslib.Matrix.ofBinary_mulBinary,
      _root_.Matrix.mul_apply, invertLWESecret, _root_.Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hg := congrArg (fun f => f i)
      (decode_invertGadgetWord n w (bhatWord mbar n w rMat bWord))
    simp only [LWE.decodeSecret] at hg
    rw [hg]
    congr 1
    exact congrArg (invertGadget w · i)
      (funext fun ⟨r, c⟩ => ofBinary_bhatWord mbar n w rMat bWord r c)
  rw [← hdec, LWE.serializeSecret, LWE.decodeSecret]
  have hlen : (invertLWESecretWord n mbar w hInvWord rMat bWord).length = 1 * n * w := by
    rw [invertLWESecretWord, Cslib.Matrix.mulBinary]
    exact Cslib.Matrix.length_buildBinary 1 n w _
  have hm : (fun _ : Fin 1 => Cslib.Matrix.ofBinary 1 n w
      (invertLWESecretWord n mbar w hInvWord rMat bWord) 0) =
      Cslib.Matrix.ofBinary 1 n w (invertLWESecretWord n mbar w hInvWord rMat bWord) := by
    ext x j
    rw [Fin.eq_zero x]
  rw [hm]
  exact (Cslib.Matrix.toBinary_ofBinary hlen).symm

private theorem invertLWEWord_error_entry (n mbar w : ℕ) (aBarWord : List Bool)
    (rMat : List (List ℤ)) (hWord hInvWord bWord : List Bool) {k : ℕ} (hk : k < mbar + n * w) :
    let Abar := Cslib.Matrix.ofBinary n mbar w aBarWord
    let R := decodeTrapdoorIntMatrix mbar n w rMat
    let H := Cslib.Matrix.ofBinary n n w hWord
    let Hinv := Cslib.Matrix.ofBinary n n w hInvWord
    let b := decodePartitionedZModVec mbar n w bWord
    let saWord := Cslib.Matrix.mulBinary 1 n (mbar + n * w) w
      (invertLWESecretWord n mbar w hInvWord rMat bWord)
      (taggedMatrixWord n mbar w aBarWord rMat hWord)
    Cslib.Crypto.valMinAbsResidue (2 ^ w)
      (modSub w (Cslib.Matrix.binaryEntry (mbar + n * w) w bWord 0 k)
        (Cslib.Matrix.binaryEntry (mbar + n * w) w saWord 0 k)) =
      (invertLWE w Abar R H Hinv b).2
        ((finSumFinEquiv.symm ⟨k, hk⟩).elim Sum.inl
          (fun q => Sum.inr (finProdFinEquiv.symm q))) := by
  let Abar := Cslib.Matrix.ofBinary n mbar w aBarWord
  let R := decodeTrapdoorIntMatrix mbar n w rMat
  let H := Cslib.Matrix.ofBinary n n w hWord
  let Hinv := Cslib.Matrix.ofBinary n n w hInvWord
  let b := decodePartitionedZModVec mbar n w bWord
  let sWord := invertLWESecretWord n mbar w hInvWord rMat bWord
  let aWord := taggedMatrixWord n mbar w aBarWord rMat hWord
  let saWord := Cslib.Matrix.mulBinary 1 n (mbar + n * w) w sWord aWord
  have hsWord : sWord = LWE.serializeSecret (invertLWESecret w Hinv R b) :=
    invertLWESecretWord_eq n mbar w hInvWord rMat bWord
  have haWord : aWord = trapdoorPublicWord (taggedMatrix w Abar R H) :=
    taggedMatrixWord_eq n mbar w aBarWord rMat hWord
  have hb : (Cslib.Matrix.binaryEntry (mbar + n * w) w bWord 0 k : ZMod (2 ^ w)) =
      b ((finSumFinEquiv.symm ⟨k, hk⟩).elim Sum.inl
        (fun q => Sum.inr (finProdFinEquiv.symm q))) := by
    rcases hsum : finSumFinEquiv.symm ⟨k, hk⟩ with j | q
    · have hkj : k = j.val := by
        simpa using congrArg (fun x => (finSumFinEquiv x : ℕ)) hsum
      simp [b, decodePartitionedZModVec, hkj]
    · have hkq : k = mbar + q.val := by
        simpa using congrArg (fun x => (finSumFinEquiv x : ℕ)) hsum
      simp [b, decodePartitionedZModVec, hkq, Nat.mod_add_div]
  have hsa : (Cslib.Matrix.binaryEntry (mbar + n * w) w saWord 0 k : ZMod (2 ^ w)) =
      (invertLWESecret w Hinv R b ᵥ* taggedMatrix w Abar R H)
        ((finSumFinEquiv.symm ⟨k, hk⟩).elim Sum.inl
          (fun q => Sum.inr (finProdFinEquiv.symm q))) := by
    have hbin : (Cslib.Matrix.binaryEntry (mbar + n * w) w saWord 0 k : ZMod (2 ^ w)) =
        Cslib.Matrix.ofBinary 1 (mbar + n * w) w saWord 0 ⟨k, hk⟩ :=
      (Cslib.Matrix.ofBinary_apply 1 (mbar + n * w) w saWord 0 ⟨k, hk⟩).symm
    rw [hbin]
    simp only [saWord, Cslib.Matrix.ofBinary_mulBinary, _root_.Matrix.mul_apply,
      _root_.Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : Cslib.Matrix.ofBinary 1 n w sWord 0 i = invertLWESecret w Hinv R b i := by
      rw [hsWord]
      exact congrArg (fun f => f i) (LWE.decode_serializeSecret _)
    have ha : Cslib.Matrix.ofBinary n (mbar + n * w) w aWord i ⟨k, hk⟩ =
        taggedMatrix w Abar R H i
          ((finSumFinEquiv.symm ⟨k, hk⟩).elim Sum.inl
            (fun q => Sum.inr (finProdFinEquiv.symm q))) := by
      rw [haWord, Cslib.Matrix.ofBinary_apply]
      rcases hsum : finSumFinEquiv.symm ⟨k, hk⟩ with j | q
      · have hkj : k = j.val := by
          simpa using congrArg (fun x => (finSumFinEquiv x : ℕ)) hsum
        simpa [hkj] using binaryEntry_trapdoorPublicWord_inl (taggedMatrix w Abar R H) i j
      · have hkq : k = mbar + q.val := by
          simpa using congrArg (fun x => (finSumFinEquiv x : ℕ)) hsum
        rcases hp : finProdFinEquiv.symm q with ⟨r, c⟩
        have hq : q.val = c.val + w * r.val := by
          simpa [finProdFinEquiv] using congrArg Fin.val ((Equiv.symm_apply_eq _).mp hp)
        simp only [Sum.elim_inr, hkq, hq, hp]
        exact binaryEntry_trapdoorPublicWord_inr (taggedMatrix w Abar R H) i r c
    rw [hi, ha]
  have : NeZero (2 ^ w) := ⟨(Nat.two_pow_pos w).ne'⟩
  dsimp only
  rw [modSub_eq_val, hb, hsa, Cslib.Crypto.valMinAbsResidue_val]
  rfl

/-- Word-level `invertLWEWord` agrees identically with `serializeInvertLWEOut` of `invertLWE` on the
decoded inputs `Abar`, `R`, `H`, `Hinv`, and `b`. -/
theorem invertLWEWord_eq (n mbar w : ℕ) (aBarWord : List Bool) (rMat : List (List ℤ))
    (hWord hInvWord bWord : List Bool) :
    invertLWEWord n mbar w aBarWord rMat hWord hInvWord bWord =
      serializeInvertLWEOut
        (invertLWE w
          (Cslib.Matrix.ofBinary n mbar w aBarWord)
          (decodeTrapdoorIntMatrix mbar n w rMat)
          (Cslib.Matrix.ofBinary n n w hWord)
          (Cslib.Matrix.ofBinary n n w hInvWord)
          (decodePartitionedZModVec mbar n w bWord)) := by
  refine InvertLWEWord.ext ?_ ?_
  · simp [invertLWEWord, serializeInvertLWEOut, invertLWESecretWord_eq, invertLWE]
  · simp only [invertLWEWord, serializeInvertLWEOut, serializePartitionedIntVec,
      List.range_add, List.map_append, List.map_range_eq_ofFn, List.map_ofFn, Function.comp_def]
    congr 1
    · refine List.ofFn_inj.mpr (funext fun j => ?_)
      have h0 : j.val < mbar + n * w := by omega
      have heq : (finSumFinEquiv.symm ⟨j.val, h0⟩ : Fin mbar ⊕ Fin (n * w)) = Sum.inl j :=
        (Equiv.symm_apply_eq _).mpr rfl
      have h := invertLWEWord_error_entry n mbar w aBarWord rMat hWord hInvWord bWord h0
      simpa [heq] using h
    · refine List.ofFn_inj.mpr (funext fun off => ?_)
      have h0 : mbar + off.val < mbar + n * w := by omega
      have heq : (finSumFinEquiv.symm ⟨mbar + off.val, h0⟩ : Fin mbar ⊕ Fin (n * w)) =
          Sum.inr off := (Equiv.symm_apply_eq _).mpr rfl
      have h := invertLWEWord_error_entry n mbar w aBarWord rMat hWord hInvWord bWord h0
      simpa [heq] using h

/-- Canonical-input specialization of `invertLWEWord_eq`. -/
@[simp] theorem invertLWEWord_canonical {n mbar w : ℕ}
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (H Hinv : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w)))
    (b : Fin mbar ⊕ (Fin n × Fin w) → ZMod (2 ^ w)) :
    invertLWEWord n mbar w (Cslib.Matrix.toBinary Abar) (serializeTrapdoorIntMatrix R)
        (Cslib.Matrix.toBinary H) (Cslib.Matrix.toBinary Hinv)
        (serializePartitionedZModVec b) =
      serializeInvertLWEOut (invertLWE w Abar R H Hinv b) := by
  rw [invertLWEWord_eq, Cslib.Matrix.ofBinary_toBinary, decode_serializeTrapdoorIntMatrix,
    Cslib.Matrix.ofBinary_toBinary, Cslib.Matrix.ofBinary_toBinary,
    decode_serializePartitionedZModVec]

/-! ### Uniform strict-PPT and polynomial-time complexity certificates -/

/-- `modSub` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_modSub {α : Type} {input : α ↪ List Bool}
    {w a b : α → ℕ} (hw : ComputableInPolyTime w input encUnary)
    (ha : ComputableInPolyTime a input encNat) (hb : ComputableInPolyTime b input encNat) :
    ComputableInPolyTime (fun x => modSub (w x) (a x) (b x)) input encNat := by
  realize_ppt [modSub]

/-- `signedMod` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_signedMod {α : Type} {input : α ↪ List Bool}
    {w : α → ℕ} {z : α → ℤ}
    (hw : ComputableInPolyTime w input encUnary) (hz : ComputableInPolyTime z input encIntBin) :
    ComputableInPolyTime (fun x => signedMod (w x) (z x)) input encNat := by
  have _ := ComputableInPolyTime.intBin_natCast
  unfold signedMod
  simp only [show ∀ k : ℕ, (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) from fun k => by norm_cast]
  realize_ppt

private theorem computableInPolyTime_trapdoorColDot {β : Type} {input : β ↪ List Bool}
    {m c : β → ℕ} {f : β → ℕ → ℕ} {r : β → List (List ℤ)}
    (hm : ComputableInPolyTime m input encUnary)
    (hf : ComputableInPolyTime (fun p : β × ℕ => f p.1 p.2) (encProd input encUnary) encNat)
    (hr : ComputableInPolyTime r input Cslib.encIntTable)
    (hc : ComputableInPolyTime c input encUnary) :
    ComputableInPolyTime
      (fun x =>
        ((List.range (m x)).map fun k => (f x k : ℤ) * Cslib.rowEntry (r x) k (c x)).sum)
      input encIntBin :=
  ComputableInPolyTime.intBin_sum.comp <|
    ComputableInPolyTime.listTabulate hm <|
      ComputableInPolyTime.intBin_mul'
        (ComputableInPolyTime.intBin_natCast.comp hf)
        (Cslib.computableInPolyTime_rowEntry (hr.comp <| by polytime) (by polytime)
          (hc.comp <| by polytime))

/-- `taggedMatrixWord` is computable in polynomial time for unary `(n, mbar, w)`, bit-string
`aBarWord`, integer matrix `rMat`, and bit-string `hWord`. -/
@[fun_prop]
theorem computableInPolyTime_taggedMatrixWord {α : Type} {input : α ↪ List Bool}
    {n mbar w : α → ℕ} {aBarWord hWord : α → List Bool} {rMat : α → List (List ℤ)}
    (hn : ComputableInPolyTime n input encUnary)
    (hmbar : ComputableInPolyTime mbar input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (haBar : ComputableInPolyTime aBarWord input encBits)
    (hrMat : ComputableInPolyTime rMat input Cslib.encIntTable)
    (hh : ComputableInPolyTime hWord input encBits) :
    ComputableInPolyTime
      (fun a => taggedMatrixWord (n a) (mbar a) (w a) (aBarWord a) (rMat a) (hWord a))
      input encBits := by
  unfold taggedMatrixWord
  refine ComputableInPolyTime.matrixBuildBinary hn (by polytime) hw ?_
  have hh_term : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ =>
        (Cslib.Matrix.binaryEntry (n p.1.1) (w p.1.1) (hWord p.1.1) p.1.2
            ((p.2 - mbar p.1.1) / w p.1.1) : ℤ) *
          ((2 ^ ((p.2 - mbar p.1.1) % w p.1.1) : ℕ) : ℤ))
      (encProd (encProd input encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.intBin_mul'
      (ComputableInPolyTime.intBin_natCast.comp <| by polytime)
      (ComputableInPolyTime.intBin_natCast.comp <|
        ComputableInPolyTime.binary_two_pow.comp <| by polytime)
  have har_dot : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ =>
        ((List.range (mbar p.1.1)).map fun j =>
          (Cslib.Matrix.binaryEntry (mbar p.1.1) (w p.1.1) (aBarWord p.1.1) p.1.2 j : ℤ) *
            Cslib.rowEntry (rMat p.1.1) j (p.2 - mbar p.1.1)).sum)
      (encProd (encProd input encUnary) encUnary) encIntBin :=
    computableInPolyTime_trapdoorColDot (by polytime) (by polytime) (by polytime) (by polytime)
  have helse := computableInPolyTime_signedMod
    (by polytime : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => w p.1.1)
      (encProd (encProd input encUnary) encUnary) encUnary)
    (ComputableInPolyTime.intBin_sub' hh_term har_dot)
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_lt' (by polytime) (by polytime)) (by polytime) helse

private theorem isPPTOn_sampleTrapdoorMatrixWord {α : Type} {input : α ↪ List Bool}
    {mbar n w η : α → ℕ}
    (hmbar : ComputableInPolyTime mbar input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hη : ComputableInPolyTime η input encUnary) :
    IsPPTOn input Cslib.encIntTable
      (fun a => sampleTrapdoorMatrixWord (mbar a) (n a) (w a) (η a)) := by
  have hcb : IsPPTOn input encIntBin (fun a => ProbComp.sampleCenteredBinomial (η a)) :=
    Cslib.Probability.isPPTOn_sampleCenteredBinomial.preprocess hη
  have hrow : IsPPTOn input (encList encIntBin)
      (fun a => OracleComp.replicate (n a * w a) (ProbComp.sampleCenteredBinomial (η a))) :=
    hcb.replicate (ComputableInPolyTime.unary_mul' hn hw)
  exact hrow.replicate hmbar

/-- `genTrapWord` is uniform strict PPT for unary `(n, mbar, w, η)` and bit-string `hWord`. -/
theorem isPPTOn_genTrapWord {α : Type} {input : α ↪ List Bool}
    {n mbar w η : α → ℕ} {hWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hmbar : ComputableInPolyTime mbar input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hη : ComputableInPolyTime η input encUnary)
    (hh : ComputableInPolyTime hWord input encBits) :
    IsPPTOn input encGenTrapWord
      (fun a => genTrapWord (n a) (mbar a) (w a) (η a) (hWord a)) := by
  have haBar : IsPPTOn input encBits (fun a => Cslib.BitString.sampleList (n a * mbar a * w a)) :=
    Cslib.Probability.isPPTOn_sampleList.preprocess (by polytime)
  have hrMat := isPPTOn_sampleTrapdoorMatrixWord hmbar hn hw hη
  realize_ppt [genTrapWord]

/-- `invertSyndromeWord` is computable in polynomial time for unary `(n, mbar, w)`, bit-string
`hInvWord`, integer table `rMat`, and bit-string `uWord`. -/
@[fun_prop]
theorem computableInPolyTime_invertSyndromeWord {α : Type} {input : α ↪ List Bool}
    {n mbar w : α → ℕ} {hInvWord uWord : α → List Bool} {rMat : α → List (List ℤ)}
    (hn : ComputableInPolyTime n input encUnary)
    (hmbar : ComputableInPolyTime mbar input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hhInv : ComputableInPolyTime hInvWord input encBits)
    (hrMat : ComputableInPolyTime rMat input Cslib.encIntTable)
    (hu : ComputableInPolyTime uWord input encBits) :
    ComputableInPolyTime
      (fun a => invertSyndromeWord (n a) (mbar a) (w a) (hInvWord a) (rMat a) (uWord a))
      input (encList encIntBin) := by
  unfold invertSyndromeWord
  have hhinvU : ComputableInPolyTime
      (fun a => Cslib.Matrix.mulBinary (n a) (n a) 1 (w a) (hInvWord a) (uWord a))
      input encBits := by
    polytime
  let encS := encProd input encBits
  have hS : ComputableInPolyTime
      (fun a => (a, Cslib.Matrix.mulBinary (n a) (n a) 1 (w a) (hInvWord a) (uWord a)))
      input encS := by
    polytime
  have htop : ComputableInPolyTime
      (fun s : α × List Bool =>
        (List.range (mbar s.1)).map fun j =>
          ((List.range (n s.1 * w s.1)).map fun off =>
            if s.2.getD off false then Cslib.rowEntry (rMat s.1) j off else 0).sum)
      encS (encList encIntBin) :=
    ComputableInPolyTime.listTabulate (by polytime) <|
      ComputableInPolyTime.intBin_sum.comp <|
        ComputableInPolyTime.listTabulate (by polytime) <|
          ComputableInPolyTime.ite'
            (ComputableInPolyTime.bitsGetDWithInput (by polytime) (by polytime) false)
            (Cslib.computableInPolyTime_rowEntry (by polytime) (by polytime) (by polytime))
            (by polytime)
  have hbot : ComputableInPolyTime
      (fun s : α × List Bool =>
        (List.range (n s.1 * w s.1)).map fun off =>
          if s.2.getD off false then (1 : ℤ) else 0)
      encS (encList encIntBin) :=
    ComputableInPolyTime.listTabulate (by polytime) (by polytime)
  exact ((ComputableInPolyTime.listAppend encIntBin).comp (htop.prod hbot)).comp hS

/-- `bhatWord` is computable in polynomial time for unary `(mbar, n, w)`, integer table `rMat`, and
bit-string `bWord`. -/
@[fun_prop]
theorem computableInPolyTime_bhatWord {α : Type} {input : α ↪ List Bool}
    {mbar n w : α → ℕ} {rMat : α → List (List ℤ)} {bWord : α → List Bool}
    (hmbar : ComputableInPolyTime mbar input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hrMat : ComputableInPolyTime rMat input Cslib.encIntTable)
    (hb : ComputableInPolyTime bWord input encBits) :
    ComputableInPolyTime
      (fun a => bhatWord (mbar a) (n a) (w a) (rMat a) (bWord a)) input encBits := by
  unfold bhatWord
  refine ComputableInPolyTime.matrixBuildBinary hn hw hw ?_
  have hrSum : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ =>
        ((List.range (mbar p.1.1)).map fun k =>
          (Cslib.Matrix.binaryEntry (mbar p.1.1 + n p.1.1 * w p.1.1) (w p.1.1)
              (bWord p.1.1) 0 k : ℤ) *
            Cslib.rowEntry (rMat p.1.1) k (p.1.2 * w p.1.1 + p.2)).sum)
      (encProd (encProd input encUnary) encUnary) encIntBin :=
    computableInPolyTime_trapdoorColDot (by polytime) (by polytime) (by polytime) (by polytime)
  have hbRight : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ =>
        (Cslib.Matrix.binaryEntry (mbar p.1.1 + n p.1.1 * w p.1.1) (w p.1.1)
          (bWord p.1.1) 0 (mbar p.1.1 + (p.1.2 * w p.1.1 + p.2)) : ℤ))
      (encProd (encProd input encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp <| by polytime
  exact computableInPolyTime_signedMod (by polytime)
    (ComputableInPolyTime.intBin_add' hrSum hbRight)

/-- `invertScalarWord` is computable in polynomial time for unary `w` and residue list `bBlock`. -/
@[fun_prop]
theorem computableInPolyTime_invertScalarWord {α : Type} {input : α ↪ List Bool}
    {w : α → ℕ} {bBlock : α → List ℕ}
    (hw : ComputableInPolyTime w input encUnary)
    (hb : ComputableInPolyTime bBlock input (encList encNat)) :
    ComputableInPolyTime (fun x => invertScalarWord (w x) (bBlock x)) input encNat := by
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

/-- `invertGadgetWord` is computable in polynomial time for unary `(n, w)` and bit-string
`bhatWord`. -/
@[fun_prop]
theorem computableInPolyTime_invertGadgetWord {α : Type} {input : α ↪ List Bool}
    {n w : α → ℕ} {bhatWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hbhat : ComputableInPolyTime bhatWord input encBits) :
    ComputableInPolyTime
      (fun a => invertGadgetWord (n a) (w a) (bhatWord a)) input encBits := by
  unfold invertGadgetWord
  refine ComputableInPolyTime.matrixBuildBinary (ComputableInPolyTime.const 1) hn hw ?_
  exact computableInPolyTime_invertScalarWord (by polytime)
    (ComputableInPolyTime.listTabulate (by polytime) (by polytime))

/-- `invertLWESecretWord` is computable in polynomial time for unary `(n, mbar, w)`, bit-string
`hInvWord`, integer table `rMat`, and bit-string `bWord`. -/
@[fun_prop]
theorem computableInPolyTime_invertLWESecretWord {α : Type} {input : α ↪ List Bool}
    {n mbar w : α → ℕ} {hInvWord bWord : α → List Bool} {rMat : α → List (List ℤ)}
    (hn : ComputableInPolyTime n input encUnary)
    (hmbar : ComputableInPolyTime mbar input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hhInv : ComputableInPolyTime hInvWord input encBits)
    (hrMat : ComputableInPolyTime rMat input Cslib.encIntTable)
    (hb : ComputableInPolyTime bWord input encBits) :
    ComputableInPolyTime
      (fun a => invertLWESecretWord (n a) (mbar a) (w a) (hInvWord a) (rMat a) (bWord a))
      input encBits := by
  unfold invertLWESecretWord
  exact ComputableInPolyTime.matrixMulBinary (ComputableInPolyTime.const 1) hn hn hw
    (by fun_prop) hhInv

/-- `invertLWEWord` is computable in polynomial time for unary `(n, mbar, w)`, bit-strings
`(aBarWord, hWord, hInvWord, bWord)`, and integer table `rMat`. -/
@[fun_prop]
theorem computableInPolyTime_invertLWEWord {α : Type} {input : α ↪ List Bool}
    {n mbar w : α → ℕ} {aBarWord hWord hInvWord bWord : α → List Bool}
    {rMat : α → List (List ℤ)}
    (hn : ComputableInPolyTime n input encUnary)
    (hmbar : ComputableInPolyTime mbar input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (haBar : ComputableInPolyTime aBarWord input encBits)
    (hrMat : ComputableInPolyTime rMat input Cslib.encIntTable)
    (hh : ComputableInPolyTime hWord input encBits)
    (hhInv : ComputableInPolyTime hInvWord input encBits)
    (hb : ComputableInPolyTime bWord input encBits) :
    ComputableInPolyTime
      (fun a =>
        invertLWEWord (n a) (mbar a) (w a) (aBarWord a) (rMat a)
          (hWord a) (hInvWord a) (bWord a))
      input encInvertLWEWord := by
  unfold invertLWEWord
  have hs : ComputableInPolyTime
      (fun a => invertLWESecretWord (n a) (mbar a) (w a) (hInvWord a) (rMat a) (bWord a))
      input encBits := by
    polytime
  let encSt := encProd input encBits
  have hst : ComputableInPolyTime
      (fun a =>
        (a, Cslib.Matrix.mulBinary 1 (n a) (mbar a + n a * w a) (w a)
          (invertLWESecretWord (n a) (mbar a) (w a) (hInvWord a) (rMat a) (bWord a))
          (taggedMatrixWord (n a) (mbar a) (w a) (aBarWord a) (rMat a) (hWord a))))
      input encSt := by
    polytime
  have he : ComputableInPolyTime
      (fun st : α × List Bool =>
        (List.range (mbar st.1 + n st.1 * w st.1)).map fun k =>
          Cslib.Crypto.valMinAbsResidue (2 ^ w st.1)
            (modSub (w st.1)
              (Cslib.Matrix.binaryEntry (mbar st.1 + n st.1 * w st.1) (w st.1) (bWord st.1) 0 k)
              (Cslib.Matrix.binaryEntry (mbar st.1 + n st.1 * w st.1) (w st.1) st.2 0 k)))
      encSt (encList encIntBin) := by
    refine ComputableInPolyTime.listTabulate (by polytime) ?_
    have hq : ComputableInPolyTime (fun q : (α × List Bool) × ℕ => 2 ^ w q.1.1)
        (encProd encSt encUnary) encNat :=
      ComputableInPolyTime.binary_two_pow.comp <| by polytime
    exact ComputableInPolyTime.valMinAbsResidue hq
      (computableInPolyTime_modSub (by polytime) (by polytime) (by polytime))
  exact encInvertLWEWord_mk_polyTime hs (he.comp hst)

end Cslib.Crypto.LWE.Trapdoor
