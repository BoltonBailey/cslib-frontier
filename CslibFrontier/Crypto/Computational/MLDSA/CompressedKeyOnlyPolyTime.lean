/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.MLDSA.CompressedKeyOnly
public import CslibFrontier.Crypto.Computational.MLDSA.KeyOnlyPolyTime
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime

/-!
# Strict-PPT certificates for compressed ML-DSA key-only reductions

This module gives total residue-list implementations and uniform classical strict polynomial-time
(`IsPPT`) certificates for the two semantic reductions in
`CslibFrontier.Crypto.Computational.MLDSA.CompressedKeyOnly`:

* `Cslib.Crypto.MLDSA.compressedForgeryDistinguisher`, the decision Module-LWE distinguisher
  induced by a compressed key-only forger (`isPPT_compressedForgeryDistinguisher`), and
* `Cslib.Crypto.MLDSA.compressedSelfTargetReduction`, the fixed-hash self-target Module-SIS solver
  induced by a compressed key-only forger (`isPPT_compressedSelfTargetReduction`).

Together with `succProbability_compressedKoaGame_le`, these certificates yield:

* the asymptotic Module-LWE key-switch bound
  `negligible_compressedKoaGame_advantage_of_decisionModuleLWEWith` under the standard short-secret
  assumption `DecisionModuleLWEWith`, and
* the combined asymptotic key-only security step
  `negligible_compressedKoaGame_of_decisionModuleLWEWith_fixedHashSelfTargetMSIS` under
  `DecisionModuleLWEWith` and the novel fixed-hash assumption `FixedHashSelfTargetMSIS`.

Parameter, commitment-hash, and self-target solver encodings (`encParams`, `encIntVecLists`,
`HashInput`, `encHashInput`, `HashFamily.IsPolyTime`, `SelfTargetSolver`,
`SelfTargetSolver.IsPPT`) and shared native residue checks (`valMinAbsResidue`, `decomposeResidue`,
`responseShortResidues`, `inBallResidues`) are reused from
`CslibFrontier.Crypto.Computational.MLDSA.KeyOnlyPolyTime`; the `Power2Round` bit width `d` is
given in unary so `2 ^ d` is polynomial-time computable in binary.

## Main definitions

* `Cslib.Crypto.MLDSA.encCompressedHintVec`, `Cslib.Crypto.MLDSA.hintVecBits`: hint-vector bit-list
  encoding and conversion.
* `Cslib.Crypto.MLDSA.CompressedForgeryResidues`,
  `Cslib.Crypto.MLDSA.encCompressedForgeryResidues`,
  `Cslib.Crypto.MLDSA.CompressedForgeryResidues.ofTyped`: residue-list layout and encoding for
  compressed forgeries.
* `Cslib.Crypto.MLDSA.CompressedForger`, `Cslib.Crypto.MLDSA.CompressedForger.IsPPT`: uniform
  strict-PPT interface for compressed key-only forgers.
* `Cslib.Crypto.MLDSA.FixedHashSelfTargetMSIS`: uniform strict-PPT fixed-hash self-target
  Module-SIS hardness assumption (novel to this library).

## Main results

* `Cslib.Crypto.MLDSA.isPPT_compressedForgeryDistinguisher`: uniform strict-PPT certificate for
  `compressedForgeryDistinguisher` as a `ModuleLWE.Distinguisher`.
* `Cslib.Crypto.MLDSA.isPPT_compressedSelfTargetReduction`: uniform strict-PPT certificate for
  `compressedSelfTargetReduction` as a `SelfTargetSolver`.
* `Cslib.Crypto.MLDSA.negligible_compressedKoaGame_advantage_of_decisionModuleLWEWith`: asymptotic
  honest-to-uniform key-switch bound under `DecisionModuleLWEWith`.
* `Cslib.Crypto.MLDSA.negligible_compressedKoaGame_of_decisionModuleLWEWith_fixedHashSelfTargetMSIS`
  (asymptotic compressed key-only security step under `DecisionModuleLWEWith` and
  `FixedHashSelfTargetMSIS`).

## References

* [S. Bai et al., *CRYSTALS-Dilithium: Algorithm Specifications and Supporting
  Documentation*, Version 3.1][BaiEtAl2021Dilithium]
* [National Institute of Standards and Technology, *Module-Lattice-Based Digital Signature
  Standard*][NISTFIPS204]
-/

public section

namespace Cslib.Crypto.MLDSA

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Compressed-forgery encodings and interface -/

/-- Framed list of Boolean hint-bit polynomial lists. -/
abbrev encCompressedHintVec : List (List Bool) ↪ List Bool :=
  encList (encList encBool)

/-- Residue-list representation of a compressed key-only forgery `(msg, (z, h, c))`. -/
@[ext] structure CompressedForgeryResidues where
  /-- Forged message bit string. -/
  msg : List Bool
  /-- Canonical residue lists of the response vector `z`. -/
  z : List (List ℕ)
  /-- Coefficientwise hint-bit lists `h`. -/
  h : List (List Bool)
  /-- Canonical residue list of the challenge polynomial `c`. -/
  c : List ℕ

/-- Encoding of `CompressedForgeryResidues`. -/
enc_structure encCompressedForgeryResidues : CompressedForgeryResidues where
  msg : encBits, z : encPolyVecResidues, h : encCompressedHintVec, c : (encList encNat)

/-- Read a nested integer list back into `Fin k → Fin n → ℤ`, padding missing entries with `0`. -/
private def ofIntVecList (k n : ℕ) (rows : List (List ℤ)) : Fin k → Fin n → ℤ :=
  fun i j => (rows.getD i.val []).getD j.val 0

/-- Convert a coefficientwise Boolean hint vector `Fin k → Fin n → Bool` to nested lists. -/
@[expose] def hintVecBits {k n : ℕ} (h : Fin k → Fin n → Bool) : List (List Bool) :=
  List.ofFn fun i => List.ofFn fun j => h i j

/-- Convert a module matrix `Fin k → Fin ℓ → Fin n → ZMod q` to row-major residue lists. -/
private abbrev compressedMatrixResidues {k ℓ n q : ℕ}
    (A : Matrix (Fin k) (Fin ℓ) (Fin n → ZMod q)) : List (List (List ℕ)) :=
  List.ofFn fun i => polyVecResidues (A i)

/-- Residue-list image of a typed compressed forgery `(msg, σ)`. -/
@[expose] def CompressedForgeryResidues.ofTyped {P : Params}
    (out : List Bool × CompressedSignature P) : CompressedForgeryResidues where
  msg := out.1
  z := polyVecResidues out.2.z
  h := hintVecBits out.2.h
  c := polyResidues out.2.c

/-- A family of compressed key-only forgers indexed by the security parameter `κ`. -/
abbrev CompressedForger (P : ℕ → Params) : Type :=
  (κ : ℕ) → PublicKey (P κ) → ProbComp (List Bool × CompressedSignature (P κ))

/-- Uniform classical strict-PPT efficiency of a compressed key-only forger on
`ModuleLWE.encInput`. -/
@[expose] def CompressedForger.IsPPT {P : ℕ → Params} [∀ κ, NeZero (P κ).q]
    (adv : CompressedForger P) : Prop :=
  IsPPTOn
    (ModuleLWE.encInput (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
      (fun κ => (P κ).q))
    encCompressedForgeryResidues
    fun x => CompressedForgeryResidues.ofTyped <$> adv x.secParam ⟨x.matrix, x.target⟩

/-! ### Total residue-list algorithms for compressed keys and hints -/

/-- Native `Power2Round` on a canonical residue `r : ℕ` at width `d`. -/
def power2RoundResidue (d r : ℕ) : ℤ × ℤ :=
  let r₀ := valMinAbsResidue (2 ^ d) r
  (((r : ℤ) - r₀) / ((2 ^ d : ℕ) : ℤ), r₀)

/-- Native `publicKeyHighTerm` (`t₁ · 2^d mod q`) on a vector of residue lists. -/
private def publicKeyHighTermResidues (q d : ℕ) (t : List (List ℕ)) : List (List ℕ) :=
  t.map fun poly => poly.map fun r =>
    (((power2RoundResidue d r).1 * ((2 ^ d : ℕ) : ℤ)) % (q : ℤ)).toNat

/-- Native `publicKeyLowPart` (`t₀ mod q`) on a vector of residue lists. -/
def publicKeyLowPartResidues (q d : ℕ) (t : List (List ℕ)) : List (List ℕ) :=
  t.map fun poly => poly.map fun r => ((power2RoundResidue d r).2 % (q : ℤ)).toNat

/-- Native `UseHint` on a hint bit `h` and canonical residue `r : ℕ`. -/
private def useHintResidue (q γ₂ : ℕ) (h : Bool) (r : ℕ) : ℤ :=
  let m := (q - 1) / (2 * γ₂)
  let p := decomposeResidue q γ₂ r
  if h then
    if 0 < p.2 then (p.1 + 1) % (m : ℤ) else (p.1 - 1) % (m : ℤ)
  else p.1

/-- Native `hintResidual` (`(2 * γ₂ * UseHint(h, r) - r) mod q`) on a canonical residue `r : ℕ`. -/
private def hintResidualResidue (q γ₂ : ℕ) (h : Bool) (r : ℕ) : ℕ :=
  ((useHintResidue q γ₂ h r * ((2 * γ₂ : ℕ) : ℤ) - (r : ℤ)) % (q : ℤ)).toNat

/-- Native compressed verifier commitment `A z - c (t₁ 2^d)` on residue lists. -/
private def compressedVerifierCommitmentResidues (P : Params) (d : ℕ) (A : List (List (List ℕ)))
    (t z : List (List ℕ)) (c : List ℕ) : List (List ℕ) :=
  let tHigh := publicKeyHighTermResidues P.q d t
  (List.range P.k).map fun i =>
    subResidues P.q (negacyclicInnerResidues P.n P.q (A.getD i []) z)
      (negacyclicMulResidues P.n P.q c (tHigh.getD i []))

/-- Native recovered high-bits vector `UseHint(h, A z - c t₁ 2^d)` on residue lists, padded to
exact shape `P.k × P.n`. -/
private def useHintVecResidues (P : Params) (d : ℕ) (A : List (List (List ℕ)))
    (t : List (List ℕ)) (f : CompressedForgeryResidues) : List (List ℤ) :=
  let w := compressedVerifierCommitmentResidues P d A t f.z f.c
  (List.range P.k).map fun i =>
    (List.range P.n).map fun j =>
      useHintResidue P.q P.γ₂ ((f.h.getD i []).getD j false) ((w.getD i []).getD j 0)

/-- Native low component `u' = hintResidual(h, r) + c t₀` of a compressed forgery. -/
private def compressedForgeryLowPartResidues (P : Params) (d : ℕ) (A : List (List (List ℕ)))
    (t : List (List ℕ)) (f : CompressedForgeryResidues) : List (List ℕ) :=
  let w := compressedVerifierCommitmentResidues P d A t f.z f.c
  let tLow := publicKeyLowPartResidues P.q d t
  (List.range P.k).map fun i =>
    let hRes := (List.range P.n).map fun j =>
      hintResidualResidue P.q P.γ₂ ((f.h.getD i []).getD j false) ((w.getD i []).getD j 0)
    addResidues P.q hRes (negacyclicMulResidues P.n P.q f.c (tLow.getD i []))

/-- Native word-level `SelfTargetCandidate.ofCompressedForgery` encoded with
`encSelfTargetCandidateWords`. -/
def ofCompressedForgeryWord (P : Params) (d : ℕ) (A : List (List (List ℕ)))
    (t : List (List ℕ)) (f : CompressedForgeryResidues) : List Bool :=
  encSelfTargetCandidateWords (f.msg, (compressedForgeryLowPartResidues P d A t f, (f.z, f.c)))

/-! ### Exact agreement with the typed operations -/

section Agreement

/-- `power2RoundResidue` agrees with `power2Round` on canonical residues. -/
theorem power2RoundResidue_val {q : ℕ} (d : ℕ) (x : ZMod q) :
    power2RoundResidue d x.val = power2Round q d x := by
  simp only [power2RoundResidue, power2Round, valMinAbsResidue_eq]

/-- `publicKeyHighTermResidues` computes `publicKeyHighTerm`. -/
private theorem publicKeyHighTermResidues_eq (P : Params) [NeZero P.q] (d : ℕ) (pk : PublicKey P) :
    publicKeyHighTermResidues P.q d (polyVecResidues pk.t) =
      polyVecResidues (publicKeyHighTerm P d pk) := by
  refine List.ext_getElem (by simp [publicKeyHighTermResidues, polyVecResidues]) fun i _ _ =>
    List.ext_getElem (by simp [publicKeyHighTermResidues, polyVecResidues, polyResidues])
      fun j _ _ => ?_
  simp only [publicKeyHighTermResidues, polyVecResidues, polyResidues, publicKeyHighTerm,
    power2RoundVec, List.getElem_map, List.getElem_ofFn, power2RoundResidue_val,
    ZMod.toNat_emod_eq_val]

/-- `publicKeyLowPartResidues` computes `publicKeyLowPart`. -/
theorem publicKeyLowPartResidues_eq (P : Params) [NeZero P.q] (d : ℕ) (pk : PublicKey P) :
    publicKeyLowPartResidues P.q d (polyVecResidues pk.t) =
      polyVecResidues (publicKeyLowPart P d pk) := by
  refine List.ext_getElem (by simp [publicKeyLowPartResidues, polyVecResidues]) fun i _ _ =>
    List.ext_getElem (by simp [publicKeyLowPartResidues, polyVecResidues, polyResidues])
      fun j _ _ => ?_
  simp only [publicKeyLowPartResidues, polyVecResidues, polyResidues, publicKeyLowPart,
    power2RoundVec, List.getElem_map, List.getElem_ofFn, power2RoundResidue_val,
    ZMod.toNat_emod_eq_val]

/-- `useHintResidue` agrees with `useHint` on canonical residues. -/
private theorem useHintResidue_val (q γ₂ : ℕ) (h : Bool) (x : ZMod q) :
    useHintResidue q γ₂ h x.val = useHint q γ₂ h x := by
  cases h <;> simp only [useHintResidue, useHint, highBits, lowBits, decomposeResidue_eq,
    Bool.false_eq_true, ↓reduceIte]
  rfl

/-- `hintResidualResidue` agrees with `(hintResidual q γ₂ h x).val` on canonical residues. -/
private theorem hintResidualResidue_val (q γ₂ : ℕ) [NeZero q] (h : Bool) (x : ZMod q) :
    hintResidualResidue q γ₂ h x.val = (hintResidual q γ₂ h x).val := by
  simp only [hintResidualResidue, hintResidual, useHintResidue_val, ZMod.toNat_emod_eq_val,
    Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- `compressedVerifierCommitmentResidues` computes `compressedVerifierCommitment`. -/
private theorem compressedVerifierCommitmentResidues_eq (P : Params) [NeZero P.q] (d : ℕ)
    (pk : PublicKey P) (z : Fin P.ℓ → Fin P.n → ZMod P.q) (c : Fin P.n → ZMod P.q) :
    compressedVerifierCommitmentResidues P d (compressedMatrixResidues pk.A)
        (polyVecResidues pk.t) (polyVecResidues z) (polyResidues c) =
      polyVecResidues (compressedVerifierCommitment P d pk z c) := by
  rw [compressedVerifierCommitmentResidues, publicKeyHighTermResidues_eq]
  refine List.ext_getElem (by simp [polyVecResidues]) fun i hi _ => ?_
  have hik : i < P.k := by simpa using hi
  have hA : (compressedMatrixResidues pk.A).getD i [] = polyVecResidues (pk.A ⟨i, hik⟩) := by
    simp [compressedMatrixResidues, hik]
  have ht : (polyVecResidues (publicKeyHighTerm P d pk)).getD i [] =
      polyResidues (publicKeyHighTerm P d pk ⟨i, hik⟩) := by
    simp [polyVecResidues, hik]
  simp only [List.getElem_map, List.getElem_range]
  rw [hA, ht, negacyclicInnerResidues_polyVecResidues,
    show negacyclicMulResidues P.n P.q (polyResidues c)
        (polyResidues (publicKeyHighTerm P d pk ⟨i, hik⟩)) =
      polyResidues (negacyclicMul c (publicKeyHighTerm P d pk ⟨i, hik⟩)) from
      negacyclicMulResidues_ofFn (NeZero.pos P.q) _ _,
    subResidues_polyResidues]
  simp only [polyVecResidues, List.getElem_ofFn]
  rfl

/-- `useHintVecResidues` always produces `P.k` rows of length `P.n`. -/
private theorem length_useHintVecResidues (P : Params) (d : ℕ) (A : List (List (List ℕ)))
    (t : List (List ℕ)) (f : CompressedForgeryResidues) :
    (useHintVecResidues P d A t f).length = P.k ∧
      ∀ row ∈ useHintVecResidues P d A t f, row.length = P.n := by
  refine ⟨by simp [useHintVecResidues], fun row hrow => ?_⟩
  simp only [useHintVecResidues, List.mem_map, List.mem_range] at hrow
  obtain ⟨_, _, rfl⟩ := hrow
  simp

/-- `ofIntVecList` recovers the exact typed `useHintVec` from `useHintVecResidues`. -/
private theorem ofIntVecList_useHintVecResidues_eq (P : Params) [NeZero P.q] (d : ℕ)
    (pk : PublicKey P) (msg : List Bool) (σ : CompressedSignature P) :
    ofIntVecList P.k P.n
        (useHintVecResidues P d (compressedMatrixResidues pk.A) (polyVecResidues pk.t)
          (CompressedForgeryResidues.ofTyped (msg, σ))) =
      fun i => useHintVec P.q P.γ₂ (σ.h i) (compressedVerifierCommitment P d pk σ.z σ.c i) := by
  funext i j
  rw [ofIntVecList, useHintVecResidues, CompressedForgeryResidues.ofTyped,
    compressedVerifierCommitmentResidues_eq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, i.isLt, j.isLt,
    Option.map_some, Option.getD_some, hintVecBits, polyVecResidues, polyResidues,
    List.getElem?_ofFn, ↓reduceDIte, useHintVec, useHintResidue_val]

/-- `compressedForgeryLowPartResidues` computes `compressedForgeryLowPart`. -/
private theorem compressedForgeryLowPartResidues_eq (P : Params) [NeZero P.q] (d : ℕ)
    (pk : PublicKey P) (msg : List Bool) (σ : CompressedSignature P) :
    compressedForgeryLowPartResidues P d (List.ofFn fun i => polyVecResidues (pk.A i))
        (polyVecResidues pk.t) (CompressedForgeryResidues.ofTyped (msg, σ)) =
      polyVecResidues (compressedForgeryLowPart P d pk σ) := by
  rw [compressedForgeryLowPartResidues, CompressedForgeryResidues.ofTyped,
    compressedVerifierCommitmentResidues_eq, publicKeyLowPartResidues_eq]
  refine List.ext_getElem (by simp [polyVecResidues]) fun i hi _ => ?_
  have hik : i < P.k := by simpa using hi
  have hhRes :
      (List.range P.n).map (fun j => hintResidualResidue P.q P.γ₂
        (((hintVecBits σ.h).getD i []).getD j false)
        (((polyVecResidues (compressedVerifierCommitment P d pk σ.z σ.c)).getD i []).getD j 0)) =
      polyResidues fun j => hintResidual P.q P.γ₂ (σ.h ⟨i, hik⟩ j)
        (compressedVerifierCommitment P d pk σ.z σ.c ⟨i, hik⟩ j) := by
    refine List.ext_getElem (by simp [polyResidues]) fun j hj _ => ?_
    have hjn : j < P.n := by simpa using hj
    simp [hintVecBits, polyVecResidues, polyResidues, hik, hjn, hintResidualResidue_val]
  have ht : (polyVecResidues (publicKeyLowPart P d pk)).getD i [] =
      polyResidues (publicKeyLowPart P d pk ⟨i, hik⟩) := by
    simp [polyVecResidues, hik]
  simp only [List.getElem_map, List.getElem_range]
  rw [hhRes, ht,
    show negacyclicMulResidues P.n P.q (polyResidues σ.c)
        (polyResidues (publicKeyLowPart P d pk ⟨i, hik⟩)) =
      polyResidues (negacyclicMul σ.c (publicKeyLowPart P d pk ⟨i, hik⟩)) from
      negacyclicMulResidues_ofFn (NeZero.pos P.q) _ _,
    addResidues_polyResidues]
  simp only [polyVecResidues, List.getElem_ofFn]
  rfl

/-- `ofCompressedForgeryWord` computes `encodeSelfTargetCandidate` of
`SelfTargetCandidate.ofCompressedForgery`. -/
theorem ofCompressedForgeryWord_eq (P : Params) [NeZero P.q] (d : ℕ) (pk : PublicKey P)
    (msg : List Bool) (σ : CompressedSignature P) :
    ofCompressedForgeryWord P d (List.ofFn fun i => polyVecResidues (pk.A i)) (polyVecResidues pk.t)
        (CompressedForgeryResidues.ofTyped (msg, σ)) =
      encodeSelfTargetCandidate P
        (SelfTargetCandidate.ofCompressedForgery P d pk msg σ) := by
  rw [ofCompressedForgeryWord, compressedForgeryLowPartResidues_eq]
  rfl

end Agreement

/-! ### Polynomial-time certificates for the compressed-key helpers -/

section PolyTimeHelpers

variable {α : Type} {input : α ↪ List Bool}

/-- Computing `power2RoundResidue` on canonical residues is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_power2RoundResidue {d r : α → ℕ}
    (hd : ComputableInPolyTime d input encUnary) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => power2RoundResidue (d x) (r x)) input
      (encProd encIntBin encIntBin) := by
  have _ : ComputableInPolyTime (fun x => ((2 ^ d x : ℕ) : ℤ)) input encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (by polytime)
  polytime [power2RoundResidue]

@[local fun_prop]
private theorem computable_publicKeyHighTermResidues {q d : α → ℕ} {t : α → List (List ℕ)}
    (hq : ComputableInPolyTime q input encNat) (hd : ComputableInPolyTime d input encUnary)
    (ht : ComputableInPolyTime t input encPolyVecResidues) :
    ComputableInPolyTime (fun x => publicKeyHighTermResidues (q x) (d x) (t x)) input
      encPolyVecResidues := by
  polytime [publicKeyHighTermResidues]

/-- Computing `publicKeyLowPartResidues` on residue lists is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_publicKeyLowPartResidues {q d : α → ℕ} {t : α → List (List ℕ)}
    (hq : ComputableInPolyTime q input encNat) (hd : ComputableInPolyTime d input encUnary)
    (ht : ComputableInPolyTime t input encPolyVecResidues) :
    ComputableInPolyTime (fun x => publicKeyLowPartResidues (q x) (d x) (t x)) input
      encPolyVecResidues := by
  polytime [publicKeyLowPartResidues]

@[local fun_prop]
private theorem computable_useHintResidue {q γ₂ : α → ℕ} {h : α → Bool} {r : α → ℕ}
    (hq : ComputableInPolyTime q input encNat) (hγ₂ : ComputableInPolyTime γ₂ input encNat)
    (hh : ComputableInPolyTime h input encBool) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => useHintResidue (q x) (γ₂ x) (h x) (r x)) input encIntBin := by
  polytime [useHintResidue]

@[local fun_prop]
private theorem computable_hintResidualResidue {q γ₂ : α → ℕ} {h : α → Bool} {r : α → ℕ}
    (hq : ComputableInPolyTime q input encNat) (hγ₂ : ComputableInPolyTime γ₂ input encNat)
    (hh : ComputableInPolyTime h input encBool) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => hintResidualResidue (q x) (γ₂ x) (h x) (r x)) input encNat := by
  polytime [hintResidualResidue]

@[local fun_prop]
private theorem computable_compressedVerifierCommitmentResidues {P : α → Params} {d : α → ℕ}
    {A : α → List (List (List ℕ))} {t z : α → List (List ℕ)} {c : α → List ℕ}
    (hP : ComputableInPolyTime P input encParams)
    (hd : ComputableInPolyTime d input encUnary)
    (hA : ComputableInPolyTime A input encMatrixResidues)
    (ht : ComputableInPolyTime t input encPolyVecResidues)
    (hz : ComputableInPolyTime z input encPolyVecResidues)
    (hc : ComputableInPolyTime c input (encList encNat)) :
    ComputableInPolyTime
      (fun x => compressedVerifierCommitmentResidues (P x) (d x) (A x) (t x) (z x) (c x))
      input encPolyVecResidues := by
  polytime [compressedVerifierCommitmentResidues]

@[local fun_prop]
private theorem computable_useHintVecResidues {P : α → Params} {d : α → ℕ}
    {A : α → List (List (List ℕ))} {t : α → List (List ℕ)}
    {f : α → CompressedForgeryResidues}
    (hP : ComputableInPolyTime P input encParams)
    (hd : ComputableInPolyTime d input encUnary)
    (hA : ComputableInPolyTime A input encMatrixResidues)
    (ht : ComputableInPolyTime t input encPolyVecResidues)
    (hf : ComputableInPolyTime f input encCompressedForgeryResidues) :
    ComputableInPolyTime
      (fun x => useHintVecResidues (P x) (d x) (A x) (t x) (f x))
      input encIntVecLists := by
  polytime [useHintVecResidues]

/-- Computing `ofCompressedForgeryWord` on residue lists is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_ofCompressedForgeryWord {P : α → Params} {d : α → ℕ}
    {A : α → List (List (List ℕ))} {t : α → List (List ℕ)}
    {f : α → CompressedForgeryResidues}
    (hP : ComputableInPolyTime P input encParams)
    (hd : ComputableInPolyTime d input encUnary)
    (hA : ComputableInPolyTime A input encMatrixResidues)
    (ht : ComputableInPolyTime t input encPolyVecResidues)
    (hf : ComputableInPolyTime f input encCompressedForgeryResidues) :
    ComputableInPolyTime
      (fun x => ofCompressedForgeryWord (P x) (d x) (A x) (t x) (f x))
      input encBits := by
  polytime [ofCompressedForgeryWord, compressedForgeryLowPartResidues]

end PolyTimeHelpers

/-! ### Direct strict-PPT certificates for both reductions -/

section Certificates

variable {P : ℕ → Params} [∀ κ, NeZero (P κ).q]

attribute [local fun_prop]
  computable_useHintVecResidues

private def compressedVerifyPost (d : ℕ → ℕ) (H : (κ : ℕ) → Hash (P κ))
    (x : ModuleLWE.Input (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
      (fun κ => (P κ).q))
    (f : CompressedForgeryResidues) : Bool :=
  let w₁ := ofIntVecList (P x.secParam).k (P x.secParam).n
    (useHintVecResidues (P x.secParam) (d x.secParam)
      (compressedMatrixResidues x.matrix) (polyVecResidues x.target) f)
  responseShortResidues (P x.secParam) f.z &&
    inBallResidues (P x.secParam) f.c &&
    (polyResidues (H x.secParam (w₁, f.msg)) == f.c)

private theorem computable_compressedVerifyPost {d : ℕ → ℕ} {H : (κ : ℕ) → Hash (P κ)}
    (hP : ComputableInPolyTime P encUnary encParams)
    (hd : ComputableInPolyTime d encUnary encUnary) (hH : HashFamily.IsPolyTime P H) :
    ComputableInPolyTime (fun p => compressedVerifyPost d H p.1 p.2)
      (encProd (ModuleLWE.encInput (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
        (fun κ => (P κ).q)) encCompressedForgeryResidues) encBool := by
  let In := ModuleLWE.Input (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
    (fun κ => (P κ).q)
  let encIn := ModuleLWE.encInput (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
    (fun κ => (P κ).q)
  have _ : ComputableInPolyTime
      (fun p : In × CompressedForgeryResidues =>
        useHintVecResidues (P p.1.secParam) (d p.1.secParam)
          (compressedMatrixResidues p.1.matrix) (polyVecResidues p.1.target) p.2)
      (encProd encIn encCompressedForgeryResidues) encIntVecLists :=
    computable_useHintVecResidues (by polytime) (by polytime)
      (ModuleLWE.Input.computableInPolyTime_matrixResidues
        (ComputableInPolyTime.fst encIn encCompressedForgeryResidues)
        (by polytime) (by polytime) (by polytime))
      (by polytime) (by polytime)
  have hraw : ComputableInPolyTime
      (fun p : In × CompressedForgeryResidues =>
        (p.1.secParam, encHashInputWords
          (useHintVecResidues (P p.1.secParam) (d p.1.secParam)
            (compressedMatrixResidues p.1.matrix) (polyVecResidues p.1.target) p.2,
           p.2.msg)))
      (encProd encIn encCompressedForgeryResidues) (encProd encUnary encBits) := by
    polytime
  let hIn : In × CompressedForgeryResidues → HashInput P := fun p =>
    ⟨p.1.secParam,
      ofIntVecList (P p.1.secParam).k (P p.1.secParam).n
        (useHintVecResidues (P p.1.secParam) (d p.1.secParam)
          (compressedMatrixResidues p.1.matrix) (polyVecResidues p.1.target) p.2),
      p.2.msg⟩
  have hhIn : ComputableInPolyTime hIn (encProd encIn encCompressedForgeryResidues)
      (encHashInput P) :=
    hraw.of_enc_eq fun p => by
      have hsh := length_useHintVecResidues (P p.1.secParam) (d p.1.secParam)
        (compressedMatrixResidues p.1.matrix) (polyVecResidues p.1.target) p.2
      simp only [hIn, encHashInput_apply, encodeHashInput, encProd, coe_encBits, id_eq,
        Function.Embedding.coeFn_mk]
      rw [show intVecLists (ofIntVecList _ _ _) = _ from intVecLists_of_shape hsh.1 hsh.2]
  have _ := hH.comp hhIn
  polytime [compressedVerifyPost]

/-- **Uniform strict-PPT certificate for `compressedForgeryDistinguisher`.** When the parameter
family `P` is polynomial-time computable in `encParams`, the rounding width `d` is unary
polynomial-time, the hash family `H` is uniform polynomial-time (`HashFamily.IsPolyTime`), and the
compressed forger `adv` is uniform strict PPT, `compressedForgeryDistinguisher` is a uniform
strict-PPT `ModuleLWE.Distinguisher`. -/
theorem isPPT_compressedForgeryDistinguisher {d : ℕ → ℕ} {H : (κ : ℕ) → Hash (P κ)}
    {adv : CompressedForger P} (hP : ComputableInPolyTime P encUnary encParams)
    (hd : ComputableInPolyTime d encUnary encUnary) (hH : HashFamily.IsPolyTime P H)
    (hadv : adv.IsPPT) :
    ModuleLWE.Distinguisher.IsPPT fun κ =>
      compressedForgeryDistinguisher (P κ) (d κ) (H κ) (adv κ) := by
  refine (hadv.map_with (computable_compressedVerifyPost hP hd hH)).congr fun x => ?_
  simp only [compressedForgeryDistinguisher, compressedKoaExperiment, Functor.map_map,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map]
  congr 1 with ⟨msg, σ⟩
  simp only [Function.comp_apply]
  congr 1
  dsimp only [compressedVerifyPost]
  rw [ofIntVecList_useHintVecResidues_eq (pk := ⟨x.matrix, x.target⟩)]
  simp only [compressedVerify, CompressedForgeryResidues.ofTyped, responseShortResidues_eq,
    inBallResidues_eq]
  apply congrArg fun b => PMF.pure (decide (ResponseShort (P x.secParam) σ.z) &&
    decide (InBall (P x.secParam).τ σ.c) && b)
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, polyResidues_injective.eq_iff]

/-- **Uniform strict-PPT certificate for `compressedSelfTargetReduction`.** When the parameter
family `P` is polynomial-time computable in `encParams`, the rounding width `d` is unary
polynomial-time, and the compressed forger `adv` is uniform strict PPT,
`compressedSelfTargetReduction` is a uniform strict-PPT `SelfTargetSolver`. -/
theorem isPPT_compressedSelfTargetReduction {d : ℕ → ℕ} {adv : CompressedForger P}
    (hP : ComputableInPolyTime P encUnary encParams)
    (hd : ComputableInPolyTime d encUnary encUnary) (hadv : adv.IsPPT) :
    SelfTargetSolver.IsPPT P fun κ =>
      compressedSelfTargetReduction (P κ) (d κ) (adv κ) := by
  let In := ModuleLWE.Input (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
    (fun κ => (P κ).q)
  let encIn := ModuleLWE.encInput (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n)
    (fun κ => (P κ).q)
  let post (x : In) (f : CompressedForgeryResidues) : List Bool :=
    ofCompressedForgeryWord (P x.secParam) (d x.secParam)
      (compressedMatrixResidues x.matrix) (polyVecResidues x.target) f
  have hpost : ComputableInPolyTime (fun p : In × CompressedForgeryResidues => post p.1 p.2)
      (encProd encIn encCompressedForgeryResidues) encBits :=
    computableInPolyTime_ofCompressedForgeryWord (by polytime) (by polytime)
      (ModuleLWE.Input.computableInPolyTime_matrixResidues
        (ComputableInPolyTime.fst encIn encCompressedForgeryResidues)
        (by polytime) (by polytime) (by polytime))
      (by polytime) (by polytime)
  have hprep : ComputableInPolyTime
      (fun x : PublicKeyInput P => (⟨x.secParam, x.pk.A, x.pk.t⟩ : In))
      (encPublicKeyInput P) encIn :=
    ComputableInPolyTime.of_eq fun _ => rfl
  refine ((hadv.map_with hpost).preprocess hprep).congr fun x => ?_
  simp only [compressedSelfTargetReduction, post, Functor.map_map, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind]
  congr 1 with ⟨msg, σ⟩
  simp only [Function.comp_apply, ofCompressedForgeryWord_eq (pk := x.pk)]

end Certificates

/-! ### Fixed-hash self-target assumption and asymptotic bounds -/

/-- Uniform classical strict-PPT hardness of the fixed-hash self-target Module-SIS game
`selfTargetGame` over uniform public keys `uniformKeyLaw (P κ)` for the induced high-bits hash
`selfTargetHash (P κ) (H κ)` and radius schedule `ζ`: every uniform strict-PPT `SelfTargetSolver`
succeeds with negligible probability.

This assumption is novel to this library. The closest source is `SelfTargetMSIS` in
[BaiEtAl2021Dilithium], §6.1, which gives the solver oracle access to a random oracle `H`
(reduced to `ModuleSIS` by forking in `CslibFrontier.Crypto.Computational.SIS.SelfTargetFork`).
Here `H κ` is a fixed deterministic commitment hash family without oracle access (matching the
simplified fixed-hash model of `CslibFrontier.Crypto.Computational.MLDSA.KeyOnly`), so neither an
implication from `ModuleSIS` nor an implication to random-oracle `SelfTargetMSIS` is proved here.
For growing parameter families and cryptographic hash instantiations, plausibility reflects
heuristic standard-model hardness against uniform strict-PPT solvers given a fresh uniform pair
`(A, t)`. At trivial instances (for example `τ = 0` with the constant-zero hash), the assumption
fails (`not_fixedHashSelfTargetMSIS_constZero`). -/
@[expose] def FixedHashSelfTargetMSIS (P : ℕ → Params) [∀ κ, NeZero (P κ).q]
    (H : (κ : ℕ) → Hash (P κ)) (ζ : ℕ → ℕ) : Prop :=
  ∀ B : SelfTargetSolver P, SelfTargetSolver.IsPPT P B →
    Negligible fun κ =>
      (selfTargetGame (P κ) (uniformKeyLaw (P κ)) (selfTargetHash (P κ) (H κ)) (ζ κ)
        (B κ)).succProbability

/-- **Asymptotic Module-LWE key-switch bound for compressed key-only ML-DSA.** Under short-secret
decision Module-LWE (`DecisionModuleLWEWith`), the honest-key and uniform-key compressed key-only
forgery games are negligibly close for every uniform strict-PPT forger `adv`, parameter family `P`,
unary rounding-width schedule `d`, and polynomial-time commitment hash family `H`. -/
theorem negligible_compressedKoaGame_advantage_of_decisionModuleLWEWith
    {P : ℕ → Params} [∀ κ, NeZero (P κ).q] {d : ℕ → ℕ}
    {secret : (κ : ℕ) → PMF (ZMod (P κ).q)}
    {H : (κ : ℕ) → Hash (P κ)} {adv : CompressedForger P}
    (hP : ComputableInPolyTime P encUnary encParams)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hH : HashFamily.IsPolyTime P H) (hadv : adv.IsPPT)
    (hmlwe : DecisionModuleLWEWith
      (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n) (fun κ => (P κ).q)
      (fun κ => PMF.pi fun _ : Fin (P κ).ℓ => PMF.pi fun _ : Fin (P κ).n => secret κ)
      (fun κ => PMF.pi fun _ : Fin (P κ).k => PMF.pi fun _ : Fin (P κ).n => secret κ)) :
    Negligible fun κ =>
      Game.advantage
        (compressedKoaGame (P κ) (d κ) (keyLaw (P κ) (secret κ)) (H κ) (adv κ))
        (compressedKoaGame (P κ) (d κ) (uniformKeyLaw (P κ)) (H κ) (adv κ)) := by
  have h := hmlwe _ (isPPT_compressedForgeryDistinguisher hP hd hH hadv)
  simpa only [compressedKoaGame_keyLaw, compressedKoaGame_uniformKeyLaw] using h

/-- Asymptotic security step for compressed key-only ML-DSA forgery: under short-secret decision
Module-LWE (`DecisionModuleLWEWith`) and the novel fixed-hash assumption `FixedHashSelfTargetMSIS`
for `H` at `compressedSelfTargetRadius (P κ) (d κ)`, every uniform strict-PPT compressed key-only
forger succeeds with negligible probability.

This lifts the finite inequality `succProbability_compressedKoaGame_le` to uniform strict-PPT
families via `isPPT_compressedForgeryDistinguisher` and `isPPT_compressedSelfTargetReduction`.
It remains a step in the simplified fixed-hash, full-pair, no-signing-query model rather than full
FIPS 204 EUF-CMA security (tracked in #5293). -/
theorem negligible_compressedKoaGame_of_decisionModuleLWEWith_fixedHashSelfTargetMSIS
    {P : ℕ → Params} [∀ κ, NeZero (P κ).q] {d : ℕ → ℕ}
    (hvalid : ∀ κ, (P κ).Valid) (hγq : ∀ κ, 4 * (P κ).γ₂ < (P κ).q) (hdpos : ∀ κ, 0 < d κ)
    {secret : (κ : ℕ) → PMF (ZMod (P κ).q)}
    {H : (κ : ℕ) → Hash (P κ)} {adv : CompressedForger P}
    (hP : ComputableInPolyTime P encUnary encParams)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hH : HashFamily.IsPolyTime P H) (hadv : adv.IsPPT)
    (hmlwe : DecisionModuleLWEWith
      (fun κ => (P κ).k) (fun κ => (P κ).ℓ) (fun κ => (P κ).n) (fun κ => (P κ).q)
      (fun κ => PMF.pi fun _ : Fin (P κ).ℓ => PMF.pi fun _ : Fin (P κ).n => secret κ)
      (fun κ => PMF.pi fun _ : Fin (P κ).k => PMF.pi fun _ : Fin (P κ).n => secret κ))
    (hst : FixedHashSelfTargetMSIS P H (fun κ => compressedSelfTargetRadius (P κ) (d κ))) :
    Negligible fun κ =>
      (compressedKoaGame (P κ) (d κ) (keyLaw (P κ) (secret κ)) (H κ) (adv κ)).succProbability := by
  have h1 := hmlwe _ (isPPT_compressedForgeryDistinguisher hP hd hH hadv)
  have h2 := hst _ (isPPT_compressedSelfTargetReduction hP hd hadv)
  negligible [ModuleLWE.advantage, Game.succProbability] using
    fun κ => succProbability_compressedKoaGame_le (hvalid κ) (hγq κ) (hdpos κ) (secret κ)
      (H κ) (adv κ)

end Cslib.Crypto.MLDSA
