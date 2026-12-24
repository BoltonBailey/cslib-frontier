/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Crypto.Computational.RLWE.TFHE
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime

/-!
# Scalar LWE Embeddings and Evaluation-Key Encodings for TFHE

Embeddings, canonical residue encodings, key laws, and finite-precision word simulation for scalar
TFHE LWE ciphertexts and `(bk, ksk)` evaluation keys
(`CslibFrontier.Crypto.Computational.RLWE.TFHE`):

1. **Scalar LWE embedding**: embeds `TFHE.LWECiphertext n q` into rank-`n`, degree-`1` `ModuleLWE`
   (`lwePairToCtEquiv`, `lweCtLaw_eq_moduleLWE_map`, `encodeLWECt`, `shiftWord_encodeLWECt`).
2. **TFHE evaluation-key encodings and simulator**: packages `TFHEEvalKey d n q ℓ ℓ_ks` (`bk`,
   `ksk`) with flat row-major residue encodings (`encodeTFHEEvalKey`, `encodeEvalAndWord`),
   distribution laws (`tfheEvalKeyLaw`, `uniformTFHEEvalKeyLaw`), and the `ProbComp.sampleModNat`
   word simulator `sampleApproxEvalKeyWord` (`isPPTOn_sampleApproxEvalKeyWord`,
   `closeTo_uniformTFHEEvalKey_sampleApproxEvalKeyWord`).

## Scope

Purely structural definitions, canonical encodings, distribution identities, and finite-precision
sampler bounds supporting `TFHE.Noise` and `TFHE.Concrete`. No security claims or primary-source
locators are stated here.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.lweEncrypt`, `Cslib.Crypto.RLWE.TFHE.shiftLWECt`,
  `Cslib.Crypto.RLWE.TFHE.lwePairToCtEquiv`, `Cslib.Crypto.RLWE.TFHE.lweCtLaw`,
  `Cslib.Crypto.RLWE.TFHE.encodeLWECt`: scalar LWE encryption and rank-`n`, degree-`1` `ModuleLWE`
  correspondence.
* `Cslib.Crypto.RLWE.TFHE.TFHEEvalKey`, `Cslib.Crypto.RLWE.TFHE.encodeTFHEEvalKey`,
  `Cslib.Crypto.RLWE.TFHE.rgswVecLaw`, `Cslib.Crypto.RLWE.TFHE.tfheEvalKeyLaw`,
  `Cslib.Crypto.RLWE.TFHE.uniformTFHEEvalKeyLaw`,
  `Cslib.Crypto.RLWE.TFHE.sampleApproxEvalKeyWord`: evaluation-key structure, canonical residue
  encoding, sampling laws, and bounded-error word simulator.

## Main results

* `Cslib.Crypto.RLWE.TFHE.lweCtLaw_eq_moduleLWE_map`: equates `lweCtLaw` with shifted rank-`n`,
  degree-`1` `ModuleLWE.sampleLaw`.
* `Cslib.Crypto.RLWE.TFHE.shiftWord_encodeLWECt`: equates `RLWE.shiftWord` with `shiftLWECt`.
* `Cslib.Crypto.RLWE.TFHE.isPPTOn_sampleApproxEvalKeyWord`,
  `Cslib.Crypto.RLWE.TFHE.closeTo_uniformTFHEEvalKey_sampleApproxEvalKeyWord`: strict-PPT and
  `evalKeyResidueCount * 2^(-prec)` statistical closeness certificates for
  `sampleApproxEvalKeyWord`.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Scalar LWE Embedding -/

/-- Scalar TFHE LWE encryption of phase noise `e` under mask `a` and secret `s`:
`(a, a ⬝ᵥ s + e)`. -/
@[expose] def lweEncrypt {n q : ℕ} (s a : Fin n → ZMod q) (e : ZMod q) : LWECiphertext n q :=
  ⟨a, a ⬝ᵥ s + e⟩

@[simp] theorem lweEncrypt_mask {n q : ℕ} (s a : Fin n → ZMod q) (e : ZMod q) :
    (lweEncrypt s a e).mask = a := rfl

@[simp] theorem lweEncrypt_body {n q : ℕ} (s a : Fin n → ZMod q) (e : ZMod q) :
    (lweEncrypt s a e).body = a ⬝ᵥ s + e := rfl

/-- The phase of `lweEncrypt s a e` under `s` is `e`. -/
@[simp] theorem phase_lweEncrypt {n q : ℕ} (s a : Fin n → ZMod q) (e : ZMod q) :
    (lweEncrypt s a e).phase s = e := by
  simp [LWECiphertext.phase, lweEncrypt]

/-- Homomorphic plaintext-domain shift on a scalar TFHE LWE ciphertext: add `m` to the body. -/
@[expose] def shiftLWECt {n q : ℕ} (m : ZMod q) (ct : LWECiphertext n q) : LWECiphertext n q :=
  ⟨ct.mask, ct.body + m⟩

@[simp] theorem shiftLWECt_mask {n q : ℕ} (m : ZMod q) (ct : LWECiphertext n q) :
    (shiftLWECt m ct).mask = ct.mask := rfl

@[simp] theorem shiftLWECt_body {n q : ℕ} (m : ZMod q) (ct : LWECiphertext n q) :
    (shiftLWECt m ct).body = ct.body + m := rfl

/-- Shifting a scalar LWE ciphertext adds `m` to its decryption phase. -/
@[simp] theorem phase_shiftLWECt {n q : ℕ} (m : ZMod q) (s : Fin n → ZMod q)
    (ct : LWECiphertext n q) :
    (shiftLWECt m ct).phase s = ct.phase s + m := by
  simp [LWECiphertext.phase, shiftLWECt, add_sub_right_comm]

/-- Equivalence between rank-`n`, degree-`1` `ModuleLWE` sample pairs `(A, b)` (`m = 1`) and
scalar `LWECiphertext n q`. -/
@[expose] def lwePairToCtEquiv (n q : ℕ) :
    Matrix (Fin 1) (Fin n) (Fin 1 → ZMod q) × (Fin 1 → Fin 1 → ZMod q) ≃ LWECiphertext n q where
  toFun p := ⟨fun j => p.1 0 j 0, p.2 0 0⟩
  invFun ct := (fun _ j _ => ct.mask j, fun _ _ => ct.body)
  left_inv p := by
    rcases p with ⟨A, b⟩
    ext <;> simp [Fin.eq_zero]
  right_inv ct := by cases ct; rfl

/-- Embed a scalar secret law `Fin n → ZMod q` into a rank-`n`, degree-`1` `ModuleLWE` secret
law. -/
@[expose] noncomputable def lweSecretLaw {n q : ℕ} (sLaw : PMF (Fin n → ZMod q)) :
    PMF (Fin n → Fin 1 → ZMod q) :=
  sLaw.map fun s j _ => s j

/-- Embed a scalar error law `ZMod q` into a single-sample, degree-`1` `ModuleLWE` error law. -/
@[expose] noncomputable def lweErrorLaw {q : ℕ} (eLaw : PMF (ZMod q)) :
    PMF (Fin 1 → Fin 1 → ZMod q) :=
  eLaw.map fun e _ _ => e

/-- Uniform binary secret law `TFHE.binarySecret q s_in` for `s_in ← Boolⁿ`. -/
@[expose] noncomputable def uniformBinarySecretLaw (n q : ℕ) : PMF (Fin n → ZMod q) :=
  (PMF.uniformOfFintype (Fin n → Bool)).map (binarySecret q)

/-- Distribution of scalar TFHE LWE encryptions of `m : ZMod q`. -/
@[expose] noncomputable def lweCtLaw {n q : ℕ} [NeZero q] (sLaw : PMF (Fin n → ZMod q))
    (eLaw : PMF (ZMod q)) (m : ZMod q) : PMF (LWECiphertext n q) := do
  let s ← sLaw
  let a ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e ← eLaw
  pure (shiftLWECt m (lweEncrypt s a e))

/-- Uniform distribution on `LWECiphertext n q`, transported from uniform rank-`n`, degree-`1`
`ModuleLWE` pairs. -/
@[expose] noncomputable def uniformLWECtLaw (n q : ℕ) [NeZero q] : PMF (LWECiphertext n q) :=
  (PMF.uniformOfFintype
    (Matrix (Fin 1) (Fin n) (Fin 1 → ZMod q) × (Fin 1 → Fin 1 → ZMod q))).map
      (lwePairToCtEquiv n q)

/-- Degree-`1` `ModuleLWE.sample` computes the standard scalar dot product plus noise. -/
theorem lwePairToCtEquiv_sample {n q : ℕ} (A : Matrix (Fin 1) (Fin n) (Fin 1 → ZMod q))
    (s : Fin n → Fin 1 → ZMod q) (e : Fin 1 → Fin 1 → ZMod q) :
    lwePairToCtEquiv n q (A, ModuleLWE.sample A s e) =
      lweEncrypt (fun j => s j 0) (fun j => A 0 j 0) (e 0 0) := by
  ext
  · rfl
  · simp [lwePairToCtEquiv, ModuleLWE.sample, moduleSISMap, dotProduct, negacyclicMul,
      Matrix.mulVec, rotMatrix]

private def maskColEquiv (n q : ℕ) :
    Matrix (Fin 1) (Fin n) (Fin 1 → ZMod q) ≃ (Fin n → ZMod q) where
  toFun A j := A 0 j 0
  invFun a _ j _ := a j
  left_inv A := by ext; simp [Fin.eq_zero]
  right_inv a := by funext j; rfl

/-- Scalar `lweCtLaw` equals `shiftLWECt m ∘ lwePairToCtEquiv n q` pushed forward from
`ModuleLWE.sampleLaw`. -/
theorem lweCtLaw_eq_moduleLWE_map {n q : ℕ} [NeZero q] (sLaw : PMF (Fin n → ZMod q))
    (eLaw : PMF (ZMod q)) (m : ZMod q) :
    lweCtLaw sLaw eLaw m =
      (ModuleLWE.sampleLaw (lweSecretLaw sLaw) (lweErrorLaw eLaw)).map
        fun p => shiftLWECt m (lwePairToCtEquiv n q p) := by
  unfold lweCtLaw ModuleLWE.sampleLaw lweSecretLaw lweErrorLaw
  simp only [pmf_norm]
  refine congrArg sLaw.bind (funext fun s => ?_)
  rw [← PMF.uniformOfFintype_map_equiv (maskColEquiv n q), PMF.bind_map]
  simp only [lwePairToCtEquiv_sample, maskColEquiv, Function.comp_def]
  rfl

/-- Canonical bitstring encoding of a scalar `LWECiphertext n q` as a rank-`n`, degree-`1`
`ModuleLWE` sample word `(A, b)` (matching `ModuleLWE.encodeSample`). -/
@[expose] def encodeLWECt {n q : ℕ} (ct : LWECiphertext n q) : List Bool :=
  ModuleLWE.encodeSample ((lwePairToCtEquiv n q).symm ct)

/-- `encodeLWECt` is injective for `[NeZero q]`. -/
theorem encodeLWECt_injective {n q : ℕ} [NeZero q] :
    Function.Injective (encodeLWECt (n := n) (q := q)) :=
  fun _ _ h => (lwePairToCtEquiv n q).symm.injective (ModuleLWE.encodeSample_injective h)

/-- Shifting a scalar `LWECiphertext` corresponds on words to `RLWE.shiftWord q [m.val]`. -/
theorem shiftWord_encodeLWECt {n q : ℕ} [NeZero q] (m : ZMod q) (ct : LWECiphertext n q) :
    shiftWord q [m.val] (encodeLWECt ct) = encodeLWECt (shiftLWECt m ct) := by
  unfold encodeLWECt ModuleLWE.encodeSample shiftWord
  simp only [Decoder.decode_enc]
  simp [List.ofFn_succ, lwePairToCtEquiv, flattenPolyVec, Function.uncurry, ZMod.val_add]

/-! ### TFHE Evaluation Keys and Word Simulation -/

/-- Packaged TFHE evaluation keys `(bk, ksk)`: bootstrapping key `bk` and LWE key-switching key
`ksk`. -/
@[ext]
structure TFHEEvalKey (d n q ℓ ℓ_ks : ℕ) where
  /-- Bootstrapping key encrypting binary LWE secret bits as RGSW ciphertexts under RLWE `S`. -/
  bk : Fin n → RGSWCiphertext d q ℓ
  /-- Key-switching key encrypting RLWE secret coefficients under output LWE secret `s_in`. -/
  ksk : LWEKeySwitchKey d n q ℓ_ks

/-- Total number of `ZMod q` coefficients in a TFHE bootstrapping key
`Fin n → RGSWCiphertext d q ℓ`. -/
@[expose] def bkResidueCount (d n ℓ : ℕ) : ℕ := n * (2 * (ℓ * (2 * d)))

/-- Total number of `ZMod q` entries in a TFHE LWE key-switching key
`LWEKeySwitchKey d n q ℓ_ks`. -/
@[expose] def kskResidueCount (d n ℓ_ks : ℕ) : ℕ := d * (ℓ_ks * (n + 1))

/-- Total number of `ZMod q` residues across a `TFHEEvalKey d n q ℓ ℓ_ks`. -/
@[expose] def evalKeyResidueCount (d n ℓ ℓ_ks : ℕ) : ℕ :=
  bkResidueCount d n ℓ + kskResidueCount d n ℓ_ks

/-- Row-major coordinate index equivalence for TFHE bootstrapping keys. -/
@[expose] def bkIdxEquiv (d n ℓ : ℕ) :
    Fin n × Fin 2 × Fin ℓ × Fin 2 × Fin d ≃ Fin (bkResidueCount d n ℓ) :=
  ((Equiv.refl (Fin n)).prodCongr
    (((Equiv.refl (Fin 2)).prodCongr
      (((Equiv.refl (Fin ℓ)).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans
      finProdFinEquiv)).trans finProdFinEquiv

/-- Row-major coordinate index equivalence for TFHE LWE key-switching keys. -/
@[expose] def kskIdxEquiv (d n ℓ_ks : ℕ) :
    Fin d × Fin ℓ_ks × Fin (n + 1) ≃ Fin (kskResidueCount d n ℓ_ks) :=
  ((Equiv.refl (Fin d)).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- Flatten `Fin n → RGSWCiphertext d q ℓ` to `Fin (bkResidueCount d n ℓ) → ZMod q`. -/
@[expose] def bkVectorEquiv (d n q ℓ : ℕ) :
    (Fin n → RGSWCiphertext d q ℓ) ≃ (Fin (bkResidueCount d n ℓ) → ZMod q) where
  toFun bk t :=
    let ⟨i, s, j, mb, c⟩ := (bkIdxEquiv d n ℓ).symm t
    let rgsw := bk i
    let ct := if s = 0 then rgsw.maskPart j else rgsw.bodyPart j
    if mb = 0 then ct.mask.coeffs c else ct.body.coeffs c
  invFun f i :=
    { maskPart := fun j =>
        { mask := Negacyclic.ofCoeffs fun c => f (bkIdxEquiv d n ℓ (i, 0, j, 0, c))
          body := Negacyclic.ofCoeffs fun c => f (bkIdxEquiv d n ℓ (i, 0, j, 1, c)) }
      bodyPart := fun j =>
        { mask := Negacyclic.ofCoeffs fun c => f (bkIdxEquiv d n ℓ (i, 1, j, 0, c))
          body := Negacyclic.ofCoeffs fun c => f (bkIdxEquiv d n ℓ (i, 1, j, 1, c)) } }
  left_inv bk := by
    funext i
    rcases hbk : bk i with ⟨mp, bp⟩
    refine congrArg₂ RGSWCiphertext.mk (funext fun j => ?_) (funext fun j => ?_) <;>
      exact Ciphertext.ext (Negacyclic.ext (funext fun c => by simp [hbk]))
        (Negacyclic.ext (funext fun c => by simp [hbk]))
  right_inv f := by
    funext t
    rcases hp : (bkIdxEquiv d n ℓ).symm t with ⟨i, s, j, mb, c⟩
    have ht : t = bkIdxEquiv d n ℓ (i, s, j, mb, c) := by
      rw [← hp, Equiv.apply_symm_apply]
    subst ht
    fin_cases s <;> fin_cases mb <;> simp

/-- Flatten `LWEKeySwitchKey d n q ℓ_ks` to `Fin (kskResidueCount d n ℓ_ks) → ZMod q`. -/
@[expose] def kskVectorEquiv (d n q ℓ_ks : ℕ) :
    LWEKeySwitchKey d n q ℓ_ks ≃ (Fin (kskResidueCount d n ℓ_ks) → ZMod q) where
  toFun ksk t :=
    let ⟨j, r, k⟩ := (kskIdxEquiv d n ℓ_ks).symm t
    let ct := ksk.entries j r
    Fin.lastCases ct.body ct.mask k
  invFun f :=
    { entries := fun j r =>
        { mask := fun k => f (kskIdxEquiv d n ℓ_ks (j, r, k.castSucc))
          body := f (kskIdxEquiv d n ℓ_ks (j, r, Fin.last n)) } }
  left_inv ksk := by
    rcases ksk with ⟨entries⟩
    refine congrArg LWEKeySwitchKey.mk (funext fun j => funext fun r => ?_)
    rcases hct : entries j r with ⟨m, b⟩
    simp [hct]
  right_inv f := by
    funext t
    rcases hp : (kskIdxEquiv d n ℓ_ks).symm t with ⟨j, r, k⟩
    have ht : t = kskIdxEquiv d n ℓ_ks (j, r, k) := by
      rw [← hp, Equiv.apply_symm_apply]
    subst ht
    refine Fin.lastCases ?_ (fun _ => ?_) k <;> simp

/-- Equivalence between `TFHEEvalKey d n q ℓ ℓ_ks` and flat `ZMod q` residue vectors
`(bk, ksk)` of sizes `bkResidueCount d n ℓ` and `kskResidueCount d n ℓ_ks`. -/
@[expose] def evalKeyEquiv (d n q ℓ ℓ_ks : ℕ) :
    TFHEEvalKey d n q ℓ ℓ_ks ≃
      (Fin (bkResidueCount d n ℓ) → ZMod q) × (Fin (kskResidueCount d n ℓ_ks) → ZMod q) where
  toFun ek := (bkVectorEquiv d n q ℓ ek.bk, kskVectorEquiv d n q ℓ_ks ek.ksk)
  invFun p := ⟨(bkVectorEquiv d n q ℓ).symm p.1, (kskVectorEquiv d n q ℓ_ks).symm p.2⟩
  left_inv ek := by cases ek; simp
  right_inv p := by cases p; simp

/-- Canonical flat residue list of a TFHE bootstrapping key `Fin n → RGSWCiphertext d q ℓ`
in row-major `bkIdxEquiv` order `((i, side), digit, polyPart, coeff)` with each `ZMod q`
residue converted to a natural via `ZMod.val`. -/
abbrev encBkResidues {d n q ℓ : ℕ} (bk : Fin n → RGSWCiphertext d q ℓ) : List ℕ :=
  List.ofFn fun idx : Fin (bkResidueCount d n ℓ) => (bkVectorEquiv d n q ℓ bk idx).val

/-- Canonical flat residue list of a TFHE LWE key-switching key `LWEKeySwitchKey d n q ℓ_ks`
in row-major `kskIdxEquiv` order `((j, digit), entry)` (`Fin.castSucc` for mask entries,
`Fin.last n` for body) with each `ZMod q` residue converted to a natural via `ZMod.val`. -/
abbrev encKskResidues {d n q ℓ_ks : ℕ} (ksk : LWEKeySwitchKey d n q ℓ_ks) : List ℕ :=
  List.ofFn fun idx : Fin (kskResidueCount d n ℓ_ks) => (kskVectorEquiv d n q ℓ_ks ksk idx).val

/-- Paired residue lists `(encBkResidues ek.bk, encKskResidues ek.ksk)` of a TFHE evaluation key,
before `encProd (encList encNat) (encList encNat)` framing. -/
abbrev encTFHEEvalKeyResidues (d n q ℓ ℓ_ks : ℕ) (ek : TFHEEvalKey d n q ℓ ℓ_ks) :
    List ℕ × List ℕ :=
  (encBkResidues ek.bk, encKskResidues ek.ksk)

/-- Canonical self-delimiting bitstring encoding of `TFHEEvalKey d n q ℓ ℓ_ks`: encodes the pair
`(encBkResidues ek.bk, encKskResidues ek.ksk)` with `encProd (encList encNat) (encList encNat)`. -/
@[expose] def encodeTFHEEvalKey {d n q ℓ ℓ_ks : ℕ} (ek : TFHEEvalKey d n q ℓ ℓ_ks) : List Bool :=
  encProd (encList encNat) (encList encNat) (encTFHEEvalKeyResidues d n q ℓ ℓ_ks ek)

/-- Joint bitstring encoding of a TFHE evaluation key paired with an already-encoded ciphertext
word: `encProd encBits encBits (encodeTFHEEvalKey ek, ctWord)`. -/
abbrev encodeEvalAndWord {d n q ℓ ℓ_ks : ℕ} (ek : TFHEEvalKey d n q ℓ ℓ_ks)
    (ctWord : List Bool) : List Bool :=
  encProd encBits encBits (encodeTFHEEvalKey ek, ctWord)

/-- `encodeTFHEEvalKey` is injective for `[NeZero q]`. -/
theorem encodeTFHEEvalKey_injective {d n q ℓ ℓ_ks : ℕ} [NeZero q] :
    Function.Injective (encodeTFHEEvalKey (d := d) (n := n) (q := q) (ℓ := ℓ) (ℓ_ks := ℓ_ks)) := by
  intro ek₁ ek₂ h
  simp only [encodeTFHEEvalKey, encTFHEEvalKeyResidues, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq] at h
  exact (evalKeyEquiv d n q ℓ ℓ_ks).injective <| Prod.ext
    (funext fun i => ZMod.val_injective q (congrFun (List.ofFn_injective h.1) i))
    (funext fun i => ZMod.val_injective q (congrFun (List.ofFn_injective h.2) i))

/-- Vector RGSW encryption distribution under RLWE secret `S`, plaintexts `msgs`, uniform masks
`(a₀, a₁)`, and RGSW error `(e₀, e₁)` drawn from `bkErrLaw`. -/
@[expose] noncomputable def rgswVecLaw {d q ℓ n : ℕ} [NeZero q] (b_g : ℕ)
    (S : Negacyclic (ZMod q) d) (msgs : Fin n → Negacyclic (ZMod q) d)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d))) :
    PMF (Fin n → RGSWCiphertext d q ℓ) := do
  let a₀ ← PMF.uniformOfFintype (Fin n → Fin ℓ → Negacyclic (ZMod q) d)
  let a₁ ← PMF.uniformOfFintype (Fin n → Fin ℓ → Negacyclic (ZMod q) d)
  let err ← bkErrLaw
  pure fun i => rgswEncrypt b_g S (msgs i) (a₀ i) (a₁ i) (err.1 i) (err.2 i)

/-- Bootstrapping-key sampling distribution under RLWE secret `S` and binary LWE secret `s_in`,
drawing uniform masks `(a₀, a₁)` and RGSW error `(e₀, e₁)` from `bkErrLaw`. -/
@[expose] noncomputable def bkLaw {d q ℓ n : ℕ} [NeZero q] (b_g : ℕ)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d))) :
    PMF (Fin n → RGSWCiphertext d q ℓ) :=
  rgswVecLaw b_g S (fun i => if s_in i then 1 else 0) bkErrLaw

/-- LWE key-switching-key sampling distribution encrypting `S.coeffs` under `s_out`, drawing
uniform masks `a` and scalar errors from `kskErrLaw`. -/
@[expose] noncomputable def lweKskLaw {d n q ℓ_ks : ℕ} [NeZero q] (b_ks : ℕ)
    (s_out : Fin n → ZMod q) (S_in : Fin d → ZMod q)
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) :
    PMF (LWEKeySwitchKey d n q ℓ_ks) := do
  let a ← PMF.uniformOfFintype (Fin d → Fin ℓ_ks → Fin n → ZMod q)
  let e ← kskErrLaw
  pure { entries := fun j r =>
    lweEncrypt s_out (a j r) (2 ^ (r.val * b_ks) * S_in j + (e j r : ZMod q)) }

/-- Joint TFHE evaluation-key sampling distribution given fixed `(s_in, S)`. -/
@[expose] noncomputable def tfheEvalKeyLaw {d q ℓ ℓ_ks n : ℕ} [NeZero q] (b_g b_ks : ℕ)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ)) :
    PMF (TFHEEvalKey d n q ℓ ℓ_ks) := do
  let bk ← bkLaw b_g S s_in bkErrLaw
  let ksk ← lweKskLaw b_ks (binarySecret q s_in) S.coeffs kskErrLaw
  pure ⟨bk, ksk⟩

/-- Exact uniform distribution over `TFHEEvalKey d n q ℓ ℓ_ks`, realized via independent uniform
`bk` and `ksk` residue vectors. -/
@[expose] noncomputable def uniformTFHEEvalKeyLaw (d n q ℓ ℓ_ks : ℕ) [NeZero q] :
    PMF (TFHEEvalKey d n q ℓ ℓ_ks) :=
  (PMF.uniformOfFintype
    ((Fin (bkResidueCount d n ℓ) → ZMod q) × (Fin (kskResidueCount d n ℓ_ks) → ZMod q))).map
      (evalKeyEquiv d n q ℓ ℓ_ks).symm

/-- Finite-precision PPT simulator for `uniformTFHEEvalKeyLaw d n q ℓ ℓ_ks` mapped through
`encodeTFHEEvalKey`, sampling each `ZMod q` residue with `(q.size + prec)` fair bits via
`ProbComp.sampleModNat`. -/
noncomputable def sampleApproxEvalKeyWord (q prec d n ℓ ℓ_ks : ℕ) : ProbComp (List Bool) := do
  let bkRes ← OracleComp.replicate (bkResidueCount d n ℓ)
    (ProbComp.sampleModNat (q.size + prec) q)
  let kskRes ← OracleComp.replicate (kskResidueCount d n ℓ_ks)
    (ProbComp.sampleModNat (q.size + prec) q)
  pure (encProd (encList encNat) (encList encNat) (bkRes, kskRes))

/-- `sampleApproxEvalKeyWord` is uniformly strict PPT whenever `(q, prec, d, n, ℓ, ℓ_ks)` are
efficiently computable in the parameter `κ` (`q` in binary, dimensions and `prec` in unary). -/
theorem isPPTOn_sampleApproxEvalKeyWord {q prec d n ℓ ℓ_ks : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hℓks : ComputableInPolyTime ℓ_ks encUnary encUnary) :
    IsPPTOn encUnary encBits (fun κ =>
      sampleApproxEvalKeyWord (q κ) (prec κ) (d κ) (n κ) (ℓ κ) (ℓ_ks κ)) := by
  have hqsize : ComputableInPolyTime (fun κ => (q κ).size) encUnary encUnary := by
    simpa only [Function.comp_def, Encoding.encNat_apply, Nat.size_eq_bits_len] using
      ComputableInPolyTime.length_bits.comp hq.encoding_comp
  have hmod : IsPPTOn encUnary encNat (fun κ =>
      ProbComp.sampleModNat ((q κ).size + prec κ) (q κ)) :=
    isPPTOn_sampleModNat (ComputableInPolyTime.unary_add.comp (hqsize.prod hprec)) hq
  have hbk := hmod.replicate (count := fun κ => bkResidueCount (d κ) (n κ) (ℓ κ)) (by
    unfold bkResidueCount
    polytime)
  have hksk : IsPPTOn (encProd encUnary (encList encNat)) (encList encNat) _ :=
    (hmod.replicate (count := fun κ => kskResidueCount (d κ) (n κ) (ℓ_ks κ)) (by
      unfold kskResidueCount
      polytime)).preprocess (prepare := (Prod.fst : ℕ × List ℕ → ℕ)) (by polytime)
  exact hbk.bind_pair (hksk.map_pair (show ComputableInPolyTime
    (fun p : (ℕ × List ℕ) × List ℕ => encProd (encList encNat) (encList encNat) (p.1.2, p.2))
    (encProd (encProd encUnary (encList encNat)) (encList encNat)) encBits by polytime))

/-- Statistical distance between `encodeTFHEEvalKey` under `uniformTFHEEvalKeyLaw` and its
finite-precision `ProbComp.sampleModNat` simulator is at most `evalKeyResidueCount * 2^(-prec)`. -/
theorem closeTo_uniformTFHEEvalKey_sampleApproxEvalKeyWord (d n q ℓ ℓ_ks prec : ℕ) [NeZero q] :
    CloseTo
      ((uniformTFHEEvalKeyLaw d n q ℓ ℓ_ks).map encodeTFHEEvalKey)
      (ProbComp.eval (sampleApproxEvalKeyWord q prec d n ℓ ℓ_ks))
      ((evalKeyResidueCount d n ℓ ℓ_ks : ℕ) * ((1 : ENNReal) / 2 ^ prec)) := by
  have hrep (k : ℕ) :
      CloseTo
        ((PMF.uniformOfFintype (Fin k → ZMod q)).map fun v => List.ofFn fun i => (v i).val)
        (ProbComp.eval (OracleComp.replicate k (ProbComp.sampleModNat (q.size + prec) q)))
        ((k : ℕ) * ((1 : ENNReal) / 2 ^ prec)) := by
    refine (ProbComp.sampleModIndex_eq_sampleModNat (q.size + prec) (NeZero.pos q) ▸
      ProbComp.closeTo_replicate_sampleModIndex k (q.size + prec) q).mono ?_
    calc (k : ENNReal) * q / 2 ^ (q.size + prec)
        ≤ (k * 2 ^ q.size) / (2 ^ prec * 2 ^ q.size) := by
          rw [pow_add, mul_comm (2 ^ q.size)]
          exact ENNReal.div_le_div_right
            (by exact_mod_cast Nat.mul_le_mul_left k (Nat.lt_size_self q).le) _
      _ = k * (1 / 2 ^ prec) := by
          rw [ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness), ← mul_div_assoc,
            mul_one]
  unfold uniformTFHEEvalKeyLaw encodeTFHEEvalKey encTFHEEvalKeyResidues evalKeyEquiv
    sampleApproxEvalKeyWord
  rw [← Probability.PMF.uniformOfFintype_prod, PMF.map_comp]
  simp only [pmf_norm, ProbComp.eval_bind, ProbComp.eval_pure, Function.comp_def, encBkResidues,
    encKskResidues, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
  have hpair := (hrep (bkResidueCount d n ℓ)).bind fun bkRes _ =>
    (hrep (kskResidueCount d n ℓ_ks)).map fun kskRes =>
      encProd (encList encNat) (encList encNat) (bkRes, kskRes)
  simp only [PMF.bind_map, PMF.map_comp, Function.comp_def] at hpair
  exact hpair.mono (by simp only [evalKeyResidueCount, Nat.cast_add, add_mul, le_rfl])

end Cslib.Crypto.RLWE.TFHE
