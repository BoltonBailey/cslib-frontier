/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.KeyOnly
public import CslibFrontier.Crypto.Computational.SIS.Native
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Uniform strict-PPT certificates for ML-DSA key-only reductions

This module is an intermediate asymptotic step toward the uncompressed-key, fixed-hash key-only
reduction of [DucasEtAl2018] (not the full chosen-message or random-oracle security theorem of
[DucasEtAl2018] or [NISTFIPS204]). It certifies the two explicit reductions in
`CslibFrontier.Crypto.Computational.MLDSA.KeyOnly`—`forgeryDistinguisher` and
`selfTargetReduction`—as uniform classical strict PPT programs (`IsPPTOn`) whenever the parameter
family `P : ℕ → Params`, the forger family `adv`, and (for `forgeryDistinguisher`) the hash family
`H` are uniformly efficient, and applies `DecisionModuleLWEWith` to `forgeryDistinguisher`.

Internally, verification and low-part extraction are implemented as total functions on canonical
residue lists and signed binary integer lists, reusing `ModuleLWE.entryResidues`,
`ModuleLWE.chunkResidues`, `negacyclicInnerResidues`, `negacyclicMulResidues`, and `subResidues`:

* **Encodings.** `encParams` encodes `Params` with unary dimensions `(n, k, ℓ)` and binary integer
  bounds `(q, η, γ₁, γ₂, τ, β)`. `encodePublicKey` reuses `ModuleLWE.encodeSample` directly so
  `encPublicKeyInput` agrees word-for-word with `ModuleLWE.encInput`. Signatures, forgeries, hash
  inputs, and self-target candidates are encoded as framed residue- and integer-list tuples.
* **Direct reduction certificates.** `isPPT_forgeryDistinguisher` and `isPPT_selfTargetReduction`
  certify `forgeryDistinguisher` and `selfTargetReduction` directly without assuming anything about
  either constructed reduction.
* **Asymptotic Module-LWE step.** `negligible_advantage_koaGame_keyLaw_uniformKeyLaw` shows that
  honest and uniform key distributions yield negligible distinguishing gap in `koaGame` under
  `DecisionModuleLWEWith`. `negligible_sub_selfTarget_koaGame_of_decisionModuleLWEWith` bounds the
  truncated excess `succProbability (koaGame keyLaw) - succProbability (selfTargetGame uniformKeyLaw
  (selfTargetReduction adv))` as negligible, leaving the self-target MSIS term explicit as in
  `Cslib.Crypto.MLDSA.succProbability_koaGame_le`. Simulating signing queries, public-key
  compression, seeded matrix expansion, and random-oracle self-target MSIS hardness are outside
  this module (#5293).

## Main definitions

* `Cslib.Crypto.MLDSA.encParams`, `Cslib.Crypto.MLDSA.encodePublicKey`,
  `Cslib.Crypto.MLDSA.encIntVecLists`, `Cslib.Crypto.MLDSA.encHashInputWords`,
  `Cslib.Crypto.MLDSA.intVecLists`, `Cslib.Crypto.MLDSA.encodeHashInput`,
  `Cslib.Crypto.MLDSA.encSignatureResidues`, `Cslib.Crypto.MLDSA.encForgeryWords`,
  `Cslib.Crypto.MLDSA.encodeForgery`, `Cslib.Crypto.MLDSA.encSelfTargetCandidateWords`,
  `Cslib.Crypto.MLDSA.encodeSelfTargetCandidate`: parameter and message/object encodings.
* `Cslib.Crypto.MLDSA.PublicKeyInput`, `Cslib.Crypto.MLDSA.encPublicKeyInput`,
  `Cslib.Crypto.MLDSA.HashInput`, `Cslib.Crypto.MLDSA.encHashInput`: dependent input records and
  their encodings.
* `Cslib.Crypto.MLDSA.HashFamily.IsPolyTime`, `Cslib.Crypto.MLDSA.Forger`,
  `Cslib.Crypto.MLDSA.Forger.IsPPT`, `Cslib.Crypto.MLDSA.SelfTargetSolver`,
  `Cslib.Crypto.MLDSA.SelfTargetSolver.IsPPT`: uniform efficiency interfaces.

## Main results

* `Cslib.Crypto.MLDSA.isPPT_forgeryDistinguisher`: direct uniform strict-PPT certificate for
  `forgeryDistinguisher`.
* `Cslib.Crypto.MLDSA.isPPT_selfTargetReduction`: direct uniform strict-PPT certificate for
  `selfTargetReduction`.
* `Cslib.Crypto.MLDSA.negligible_advantage_koaGame_keyLaw_uniformKeyLaw`: asymptotic key-switching
  step under `DecisionModuleLWEWith`.
* `Cslib.Crypto.MLDSA.negligible_sub_selfTarget_koaGame_of_decisionModuleLWEWith`: asymptotic
  key-only excess bound under `DecisionModuleLWEWith`, leaving the self-target MSIS term explicit.

## References

* [L. Ducas et al., *CRYSTALS-Dilithium: A Lattice-Based Digital Signature
  Scheme*][DucasEtAl2018]
* [National Institute of Standards and Technology, *Module-Lattice-Based Digital Signature
  Standard*][NISTFIPS204]
-/

public section

namespace Cslib.Crypto.MLDSA

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Encodings and uniform efficiency interfaces -/

/-- Encoding of ML-DSA parameters: ring degree `n` and module ranks `k`, `ℓ` in unary; modulus `q`,
secret bound `η`, masking range `γ₁`, rounding range `γ₂`, challenge weight `τ`, and rejection
margin `β` in binary, in declaration order with every field but the last framed. -/
enc_structure encParams : Params where
  n : encUnary, q : encNat, k : encUnary, ℓ : encUnary, η : encNat,
  γ₁ : encNat, γ₂ : encNat, τ : encNat, β : encNat

/-- Framed list of matrix rows, each a polynomial vector in `encPolyVecResidues`. -/
abbrev encMatrixResidues : List (List (List ℕ)) ↪ List Bool :=
  encList encPolyVecResidues

/-- Framed pair of matrix residues and public-vector residues decoded from `encodePublicKey`. -/
abbrev encKeyResidues : List (List (List ℕ)) × List (List ℕ) ↪ List Bool :=
  encProd encMatrixResidues encPolyVecResidues

/-- Framed list of framed lists of signed binary integers, representing a vector in `ℤ^{k × n}`. -/
abbrev encIntVecLists : List (List ℤ) ↪ List Bool :=
  encList (encList encIntBin)

/-- Layout of encoded hash inputs: the framed integer-vector lists `w₁` followed by the message bit
string `msg`. -/
abbrev encHashInputWords : List (List ℤ) × List Bool ↪ List Bool :=
  encProd encIntVecLists encBits

/-- Layout of encoded signature residue lists: the framed response vector `z` (in
`encPolyVecResidues`) followed by the challenge residue list `c` (in `encList encNat`). -/
abbrev encSignatureResidues : List (List ℕ) × List ℕ ↪ List Bool :=
  encProd encPolyVecResidues (encList encNat)

/-- Layout of encoded forgeries: the framed message bit string `msg` followed by the encoded
signature residue lists `(z, c)`. -/
abbrev encForgeryWords : List Bool × (List (List ℕ) × List ℕ) ↪ List Bool :=
  encProd encBits encSignatureResidues

/-- Layout of encoded self-target candidates: the framed message `msg`, then the framed low part
`u` (in `encPolyVecResidues`), then the signature residue lists `(z, c)` (in
`encSignatureResidues`). -/
abbrev encSelfTargetCandidateWords :
    List Bool × (List (List ℕ) × (List (List ℕ) × List ℕ)) ↪ List Bool :=
  encProd encBits (encProd encPolyVecResidues encSignatureResidues)

private theorem polyVecResidues_injective {k n q : ℕ} [NeZero q] :
    Function.Injective (polyVecResidues (k := k) (n := n) (m := q)) :=
  fun _ _ h => funext fun i => polyResidues_injective (congrFun (List.ofFn_inj.mp h) i)

/-- Convert an integer polynomial vector `v : Fin k → Fin n → ℤ` to nested lists in index order. -/
@[expose] def intVecLists {k n : ℕ} (v : Fin k → Fin n → ℤ) : List (List ℤ) :=
  List.ofFn fun i => List.ofFn fun j => v i j

private theorem intVecLists_injective {k n : ℕ} :
    Function.Injective (intVecLists (k := k) (n := n)) :=
  fun _ _ h => funext fun i => funext fun j =>
    congrFun (List.ofFn_inj.mp (congrFun (List.ofFn_inj.mp h) i)) j

/-- Encode an ML-DSA public key `(A, t)` using `ModuleLWE.encodeSample` directly. -/
@[expose] def encodePublicKey {P : Params} (pk : PublicKey P) : List Bool :=
  ModuleLWE.encodeSample (pk.A, pk.t)

/-- Public keys of fixed shape are determined by `encodePublicKey` when `q ≠ 0`. -/
theorem encodePublicKey_injective {P : Params} [NeZero P.q] :
    Function.Injective (encodePublicKey (P := P)) := by
  rintro ⟨A, t⟩ ⟨A', t'⟩ h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ModuleLWE.encodeSample_injective h)
  rfl

/-- Encode a commitment hash input `(w₁, msg)` using `encHashInputWords`. -/
@[expose] def encodeHashInput (P : Params) (w₁ : Fin P.k → Fin P.n → ℤ) (msg : List Bool) :
    List Bool :=
  encHashInputWords (intVecLists w₁, msg)

/-- Hash inputs of fixed shape are determined by `encodeHashInput`. -/
theorem encodeHashInput_injective {P : Params} :
    Function.Injective fun x : (Fin P.k → Fin P.n → ℤ) × List Bool =>
      encodeHashInput P x.1 x.2 := by
  rintro ⟨w₁, m⟩ ⟨w₁', m'⟩ h
  simp only [encodeHashInput, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact Prod.ext (intVecLists_injective h.1) h.2

/-- Encode a forgery pair `(msg, σ)` using `encForgeryWords`. -/
@[expose] def encodeForgery (P : Params) (f : List Bool × Signature P) : List Bool :=
  encForgeryWords (f.1, (polyVecResidues f.2.z, polyResidues f.2.c))

/-- Forgeries of fixed shape are determined by `encodeForgery` when `q ≠ 0`. -/
theorem encodeForgery_injective {P : Params} [NeZero P.q] :
    Function.Injective (encodeForgery P) := by
  rintro ⟨m, z, c⟩ ⟨m', z', c'⟩ h
  simp only [encodeForgery, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, hz, hc⟩ := h
  exact Prod.ext rfl (Signature.ext (polyVecResidues_injective hz) (polyResidues_injective hc))

/-- Encode a self-target MSIS candidate `(msg, u, z, c)` using `encSelfTargetCandidateWords`. -/
@[expose] def encodeSelfTargetCandidate (P : Params) (s : SelfTargetCandidate P) : List Bool :=
  encSelfTargetCandidateWords
    (s.msg, (polyVecResidues s.u, (polyVecResidues s.z, polyResidues s.c)))

/-- Self-target candidates of fixed shape are determined by `encodeSelfTargetCandidate` when
`q ≠ 0`. -/
theorem encodeSelfTargetCandidate_injective {P : Params} [NeZero P.q] :
    Function.Injective (encodeSelfTargetCandidate P) := by
  rintro ⟨m, u, z, c⟩ ⟨m', u', z', c'⟩ h
  simp only [encodeSelfTargetCandidate, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, hu, hz, hc⟩ := h
  rw [polyVecResidues_injective hu, polyVecResidues_injective hz, polyResidues_injective hc]

section Interfaces

variable (P : ℕ → Params)

/-- Input to a key-only ML-DSA forger or self-target MSIS solver for a parameter family `P`. -/
structure PublicKeyInput where
  /-- The security parameter, encoded in unary. -/
  secParam : ℕ
  /-- The public key `(A, t)` at `secParam`. -/
  pk : PublicKey (P secParam)

/-- The word pair `(κ, encodePublicKey pk)` read by a machine on `PublicKeyInput`. -/
@[expose] def PublicKeyInput.words {P : ℕ → Params} (x : PublicKeyInput P) : ℕ × List Bool :=
  (x.secParam, encodePublicKey x.pk)

/-- A `PublicKeyInput` is determined by its words when every `q κ ≠ 0`. -/
theorem PublicKeyInput.words_injective {P : ℕ → Params} [∀ κ, NeZero (P κ).q] :
    Function.Injective (PublicKeyInput.words (P := P)) := by
  rintro ⟨κ, pk⟩ ⟨κ', pk'⟩ h
  simp only [PublicKeyInput.words, Prod.mk.injEq] at h
  obtain ⟨rfl, hpk⟩ := h
  rw [encodePublicKey_injective hpk]

/-- Encoding of `PublicKeyInput`: framed unary `κ` followed by `encodePublicKey pk`, matching
`ModuleLWE.encInput` definitionally on `(κ, pk.A, pk.t)`. -/
@[expose] def encPublicKeyInput [∀ κ, NeZero (P κ).q] : PublicKeyInput P ↪ List Bool :=
  (⟨PublicKeyInput.words, PublicKeyInput.words_injective⟩ : PublicKeyInput P ↪ _).trans
    (encProd encUnary encBits)

/-- Layout of `encPublicKeyInput`. -/
theorem encPublicKeyInput_apply [∀ κ, NeZero (P κ).q] (x : PublicKeyInput P) :
    encPublicKeyInput P x = delimit (encUnary x.secParam) ++ encodePublicKey x.pk := by
  simp [encPublicKeyInput, PublicKeyInput.words, encProd, encBits]

/-- Input to an ML-DSA commitment hash family `H` for a parameter family `P`. -/
structure HashInput where
  /-- The security parameter, encoded in unary. -/
  secParam : ℕ
  /-- High-bits vector `w₁ ∈ ℤ^{k × n}` at `secParam`. -/
  highBits : Fin (P secParam).k → Fin (P secParam).n → ℤ
  /-- Message bit string. -/
  msg : List Bool

/-- The word pair `(κ, encodeHashInput (P κ) w₁ msg)` read by a machine on `HashInput`. -/
@[expose] def HashInput.words {P : ℕ → Params} (x : HashInput P) : ℕ × List Bool :=
  (x.secParam, encodeHashInput (P x.secParam) x.highBits x.msg)

/-- A `HashInput` is determined by its words. -/
theorem HashInput.words_injective {P : ℕ → Params} :
    Function.Injective (HashInput.words (P := P)) := by
  rintro ⟨κ, w₁, m⟩ ⟨κ', w₁', m'⟩ h
  simp only [HashInput.words, Prod.mk.injEq] at h
  obtain ⟨rfl, hwm⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (@encodeHashInput_injective (P κ) (w₁, m) (w₁', m') hwm)
  rfl

/-- Encoding of `HashInput`: framed unary `κ` followed by `encodeHashInput (P κ) w₁ msg`. -/
@[expose] def encHashInput : HashInput P ↪ List Bool :=
  (⟨HashInput.words, HashInput.words_injective⟩ : HashInput P ↪ _).trans
    (encProd encUnary encBits)

/-- Layout of `encHashInput`. -/
theorem encHashInput_apply (x : HashInput P) :
    encHashInput P x =
      delimit (encUnary x.secParam) ++ encodeHashInput (P x.secParam) x.highBits x.msg := by
  simp [encHashInput, HashInput.words, encProd, encBits]

/-- Uniform polynomial-time computability of a commitment hash family `H`: one deterministic
polynomial-time machine reads `encHashInput` and writes the canonical residue list of `H`. -/
@[expose] def HashFamily.IsPolyTime (H : (κ : ℕ) → Hash (P κ)) : Prop :=
  ComputableInPolyTime
    (fun x : HashInput P => polyResidues (H x.secParam (x.highBits, x.msg)))
    (encHashInput P) (encList encNat)

/-- A key-only ML-DSA forger family for parameters `P`. -/
abbrev Forger : Type :=
  (κ : ℕ) → PublicKey (P κ) → ProbComp (List Bool × Signature (P κ))

/-- A key-only forger family is uniform strict PPT when one clocked machine reads
`encPublicKeyInput` and outputs the encoded forgery `encodeForgery`. -/
@[expose] def Forger.IsPPT [∀ κ, NeZero (P κ).q] (adv : Forger P) : Prop :=
  IsPPTOn (encPublicKeyInput P) encBits fun x =>
    encodeForgery (P x.secParam) <$> adv x.secParam x.pk

/-- A self-target MSIS solver family for parameters `P`. -/
abbrev SelfTargetSolver : Type :=
  (κ : ℕ) → PublicKey (P κ) → ProbComp (SelfTargetCandidate (P κ))

/-- A self-target MSIS solver family is uniform strict PPT when one clocked machine reads
`encPublicKeyInput` and outputs the encoded candidate `encodeSelfTargetCandidate`. -/
@[expose] def SelfTargetSolver.IsPPT [∀ κ, NeZero (P κ).q] (B : SelfTargetSolver P) : Prop :=
  IsPPTOn (encPublicKeyInput P) encBits fun x =>
    encodeSelfTargetCandidate (P x.secParam) <$> B x.secParam x.pk

end Interfaces

/-! ### Total native operations on residue lists -/

/-- Native `Decompose` on a canonical natural residue `r` modulo `q` with rounding parameter `γ₂`.
Matches `decompose` for every `q, γ₂ : ℕ` (`decomposeResidue_eq`). -/
def decomposeResidue (q γ₂ r : ℕ) : ℤ × ℤ :=
  let r₀ := valMinAbsResidue (2 * γ₂) r
  if (r : ℤ) - r₀ = (q : ℤ) - 1 then (0, r₀ - 1)
  else (((r : ℤ) - r₀) / ((2 * γ₂ : ℕ) : ℤ), r₀)

/-- Native `HighBits` on a natural residue `r`: the first component of `decomposeResidue`. -/
private def highBitsResidue (q γ₂ r : ℕ) : ℤ :=
  (decomposeResidue q γ₂ r).1

/-- Native `LowBits` on a natural residue `r`: the second component of `decomposeResidue`. -/
private def lowBitsResidue (q γ₂ r : ℕ) : ℤ :=
  (decomposeResidue q γ₂ r).2

/-- Native verifier commitment `A z - c t` on residue lists. Always produces `P.k` lists of length
`P.n`. -/
def verifierCommitmentResidues (P : Params) (A : List (List (List ℕ)))
    (t z : List (List ℕ)) (c : List ℕ) : List (List ℕ) :=
  (List.range P.k).map fun i =>
    subResidues P.q (negacyclicInnerResidues P.n P.q (A.getD i []) z)
      (negacyclicMulResidues P.n P.q c (t.getD i []))

/-- Coefficientwise `highBitsResidue` over a vector of residue lists. -/
def highBitsVecResidues (P : Params) (w : List (List ℕ)) : List (List ℤ) :=
  w.map (List.map (highBitsResidue P.q P.γ₂))

/-- Coefficientwise `-LowBits(r) mod q` on a vector of residue lists. -/
private def forgeryLowPartResidues (P : Params) (w : List (List ℕ)) : List (List ℕ) :=
  w.map (List.map fun r => ((-lowBitsResidue P.q P.γ₂ r) % (P.q : ℤ)).toNat)

/-- Native response-shortness check `‖z‖_∞ < γ₁ - β` on residue lists. -/
def responseShortResidues (P : Params) (z : List (List ℕ)) : Bool :=
  z.all fun poly => poly.all fun r => decide (|valMinAbsResidue P.q r| < (P.γ₁ : ℤ) - P.β)

/-- Native challenge-ball check `c ∈ B_τ` on a residue list. -/
def inBallResidues (P : Params) (c : List ℕ) : Bool :=
  (c.all fun r => decide (|valMinAbsResidue P.q r| ≤ 1)) &&
    ((c.map fun r => if r == 0 then 0 else 1).sum == P.τ)

private def forgeryDecoder : Decoder encForgeryWords :=
  Decoder.pair Decoder.bits (Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
    (Decoder.list Decoder.nat))

/-- Decode an `encodePublicKey` word into row-major matrix and public-vector residue lists. -/
def sampleKeyResidues (P : Params) (pkWord : List Bool) :
    List (List (List ℕ)) × List (List ℕ) :=
  let (matWord, vecFlat) := ModuleLWE.sampleDecoder.decode pkWord
  (ModuleLWE.entryResidues P.k P.ℓ P.n
      ((Decoder.list (Decoder.list Decoder.nat)).decode matWord),
    ModuleLWE.chunkResidues P.k P.n vecFlat)

/-- Word-level forgery-to-self-target map: decodes a public-key word and forgery word, computes
`u = -LowBits(A z - c t)`, and encodes `(msg, u, z, c)` with `encSelfTargetCandidateWords`. -/
private def ofForgeryWord (P : Params) (pkWord forgeryWord : List Bool) : List Bool :=
  let (A, t) := sampleKeyResidues P pkWord
  let (msg, sig) := forgeryDecoder.decode forgeryWord
  let (z, c) := sig
  let w := verifierCommitmentResidues P A t z c
  encSelfTargetCandidateWords (msg, (forgeryLowPartResidues P w, (z, c)))

/-- Word-level verifier parameterized by a residue-level hash function `hWord`: decodes a
public-key word and forgery word, checks response shortness and `c ∈ B_τ`, and compares
`hWord (HighBits(A z - c t), msg)` against `c`. -/
private def verifyWord (P : Params) (hWord : List (List ℤ) × List Bool → List ℕ)
    (pkWord forgeryWord : List Bool) : Bool :=
  let (A, t) := sampleKeyResidues P pkWord
  let (msg, sig) := forgeryDecoder.decode forgeryWord
  let (z, c) := sig
  let w₁ := highBitsVecResidues P (verifierCommitmentResidues P A t z c)
  responseShortResidues P z && inBallResidues P c && (hWord (w₁, msg) == c)

/-! ### Exact agreement with typed operations -/

/-- `decomposeResidue` computes `decompose` for every `q, γ₂ : ℕ`. -/
theorem decomposeResidue_eq (q γ₂ : ℕ) (r : ZMod q) :
    decomposeResidue q γ₂ r.val = decompose q γ₂ r := by
  simp only [decomposeResidue, decompose, valMinAbsResidue_eq]

/-- `highBitsResidue` computes `highBits` for every `q, γ₂ : ℕ`. -/
private theorem highBitsResidue_eq (q γ₂ : ℕ) (r : ZMod q) :
    highBitsResidue q γ₂ r.val = highBits q γ₂ r :=
  congrArg Prod.fst (decomposeResidue_eq q γ₂ r)

/-- `lowBitsResidue` computes `lowBits` for every `q, γ₂ : ℕ`. -/
private theorem lowBitsResidue_eq (q γ₂ : ℕ) (r : ZMod q) :
    lowBitsResidue q γ₂ r.val = lowBits q γ₂ r :=
  congrArg Prod.snd (decomposeResidue_eq q γ₂ r)

/-- `sampleKeyResidues` recovers the exact matrix and vector residue lists of `encodePublicKey`. -/
theorem sampleKeyResidues_encodePublicKey {P : Params} (pk : PublicKey P) :
    sampleKeyResidues P (encodePublicKey pk) =
      (List.ofFn fun i => polyVecResidues (pk.A i), polyVecResidues pk.t) := by
  simp only [sampleKeyResidues, encodePublicKey, ModuleLWE.encodeSample,
    Decoder.decode_enc, ModuleLWE.entryResidues_encodeMatrix,
    ModuleLWE.chunkResidues_flattenPolyVec]

/-- `verifierCommitmentResidues` computes `verifierCommitment` on residue lists. -/
theorem verifierCommitmentResidues_eq {P : Params} [NeZero P.q] (pk : PublicKey P)
    (z : Fin P.ℓ → Fin P.n → ZMod P.q) (c : Fin P.n → ZMod P.q) :
    verifierCommitmentResidues P (List.ofFn fun i => polyVecResidues (pk.A i))
        (polyVecResidues pk.t) (polyVecResidues z) (polyResidues c) =
      polyVecResidues (verifierCommitment P pk z c) := by
  refine List.ext_getElem (by simp only [verifierCommitmentResidues, polyVecResidues,
    List.length_map, List.length_range, List.length_ofFn]) fun i h₁ _ => ?_
  have hi : i < P.k := by
    simpa only [verifierCommitmentResidues, List.length_map, List.length_range] using h₁
  simp only [verifierCommitmentResidues, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, dite_true, Option.getD_some,
    negacyclicInnerResidues_polyVecResidues]
  conv_rhs => simp only [polyVecResidues, List.getElem_ofFn]
  simp only [polyVecResidues, List.getElem?_ofFn, hi, dite_true, Option.getD_some]
  exact (congrArg (subResidues P.q _) (negacyclicMulResidues_ofFn (NeZero.pos P.q) c
    (pk.t ⟨i, hi⟩))).trans (subResidues_polyResidues _ _)

/-- `highBitsVecResidues` computes `highBitsVec` on residue lists. -/
theorem highBitsVecResidues_eq {P : Params} (w : Fin P.k → Fin P.n → ZMod P.q) :
    highBitsVecResidues P (polyVecResidues w) = intVecLists (highBitsVec P w) := by
  simp only [highBitsVecResidues, polyVecResidues, polyResidues, intVecLists, highBitsVec,
    List.map_ofFn, Function.comp_def, highBitsResidue_eq]

/-- `forgeryLowPartResidues` computes `forgeryLowPart` on the commitment residue lists. -/
private theorem forgeryLowPartResidues_eq {P : Params} [NeZero P.q] (pk : PublicKey P)
    (σ : Signature P) :
    forgeryLowPartResidues P (polyVecResidues (verifierCommitment P pk σ.z σ.c)) =
      polyVecResidues (forgeryLowPart P pk σ) := by
  simp only [forgeryLowPartResidues, polyVecResidues, polyResidues, forgeryLowPart,
    List.map_ofFn, Function.comp_def, lowBitsResidue_eq]
  refine congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => ?_))
  rw [← ZMod.val_intCast, Int.toNat_natCast, Int.cast_neg]

/-- `responseShortResidues` decides `ResponseShort` on residue lists. -/
theorem responseShortResidues_eq {P : Params} [NeZero P.q]
    (z : Fin P.ℓ → Fin P.n → ZMod P.q) :
    responseShortResidues P (polyVecResidues z) = decide (ResponseShort P z) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [responseShortResidues, polyVecResidues, polyResidues, ResponseShort,
    List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    decide_eq_true_eq, valMinAbsResidue_val]

/-- `inBallResidues` decides `InBall` on a residue list. -/
theorem inBallResidues_eq {P : Params} [NeZero P.q] (c : Fin P.n → ZMod P.q) :
    inBallResidues P (polyResidues c) = decide (InBall P.τ c) := by
  have hcnt : ((polyResidues c).map fun r => if r == 0 then 0 else 1).sum =
      (Finset.univ.filter fun i => c i ≠ 0).card := by
    simp only [polyResidues, List.map_ofFn, Function.comp_def, List.sum_ofFn, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : c i = 0 <;> simp [h, ZMod.val_eq_zero]
  rw [Bool.eq_iff_iff, inBallResidues, hcnt, decide_eq_true_eq]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, InBall, polyResidues,
    List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    valMinAbsResidue_val]

/-- `ofForgeryWord` computes `SelfTargetCandidate.ofForgery` on encoded public keys and forgeries.
-/
private theorem ofForgeryWord_encode {P : Params} [NeZero P.q] (pk : PublicKey P) (msg : List Bool)
    (σ : Signature P) :
    ofForgeryWord P (encodePublicKey pk) (encodeForgery P (msg, σ)) =
      encodeSelfTargetCandidate P (SelfTargetCandidate.ofForgery P pk msg σ) := by
  simp only [ofForgeryWord, sampleKeyResidues_encodePublicKey, encodeForgery, forgeryDecoder,
    Decoder.decode_enc, verifierCommitmentResidues_eq, forgeryLowPartResidues_eq,
    encodeSelfTargetCandidate, SelfTargetCandidate.ofForgery]

/-- `verifyWord` computes `verify` on encoded inputs whenever `hWord` matches `H` on encoded
high-bits vectors. -/
private theorem verifyWord_encode {P : Params} [NeZero P.q] (H : Hash P)
    (hWord : List (List ℤ) × List Bool → List ℕ)
    (hagree : ∀ w₁ msg, hWord (intVecLists w₁, msg) = polyResidues (H (w₁, msg)))
    (pk : PublicKey P) (msg : List Bool) (σ : Signature P) :
    verifyWord P hWord (encodePublicKey pk) (encodeForgery P (msg, σ)) =
      verify P H pk msg σ := by
  simp only [verifyWord, sampleKeyResidues_encodePublicKey, encodeForgery, forgeryDecoder,
    Decoder.decode_enc, verifierCommitmentResidues_eq, highBitsVecResidues_eq,
    responseShortResidues_eq, inBallResidues_eq, hagree, verify]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simp [polyResidues_injective.eq_iff])

/-- Reading back a nested integer list of exact shape `k × n` via `intVecLists` recovers the list
verbatim. -/
theorem intVecLists_of_shape {k n : ℕ} {w : List (List ℤ)} (hk : w.length = k)
    (hn : ∀ row ∈ w, row.length = n) :
    intVecLists (fun (i : Fin k) (j : Fin n) => (w.getD i.val []).getD j.val 0) = w :=
  List.ext_getElem (by simp only [intVecLists, List.length_ofFn, hk]) fun i hi _ => by
    have hiw : i < w.length := by simpa only [intVecLists, List.length_ofFn, ← hk] using hi
    have hrow : w[i].length = n := hn _ (List.getElem_mem hiw)
    refine List.ext_getElem (by simp only [intVecLists, List.getElem_ofFn, List.length_ofFn, hrow])
      fun j hj _ => ?_
    have hjw : j < w[i].length := by
      simpa only [intVecLists, List.getElem_ofFn, List.length_ofFn, ← hrow] using hj
    simp only [intVecLists, List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hiw, Option.getD_some, List.getElem?_eq_getElem hjw]

private theorem length_highBitsVec_commitment (P : Params) (A : List (List (List ℕ)))
    (t z : List (List ℕ)) (c : List ℕ) :
    let w₁ := highBitsVecResidues P (verifierCommitmentResidues P A t z c)
    w₁.length = P.k ∧ ∀ row ∈ w₁, row.length = P.n :=
  ⟨by simp only [highBitsVecResidues, verifierCommitmentResidues, List.length_map,
      List.length_range], fun _ hrow => by
    simp only [highBitsVecResidues, verifierCommitmentResidues, List.mem_map,
      List.mem_range] at hrow
    obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hrow
    simp [subResidues, negacyclicInnerResidues, length_negacyclicMulResidues]⟩

/-! ### Polynomial-time certificates for the native operations -/

section PolyTime

open ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- Native `Decompose` on computed binary residues is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_decomposeResidue {q γ₂ r : α → ℕ}
    (hq : ComputableInPolyTime q input encNat) (hγ : ComputableInPolyTime γ₂ input encNat)
    (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => decomposeResidue (q x) (γ₂ x) (r x)) input
      (encProd encIntBin encIntBin) :=
  let h2γ := binary_mul' (const 2) hγ
  let hr₀ := ComputableInPolyTime.valMinAbsResidue h2γ hr
  let hdiff := intBin_sub' (intBin_natCast.comp hr) hr₀
  let hcond : ComputableInPolyTime (fun x =>
      decide ((r x : ℤ) - valMinAbsResidue (2 * γ₂ x) (r x) = (q x : ℤ) - 1)) input encBool :=
    (intBin_isZero.comp (intBin_sub' hdiff
      (intBin_sub' (intBin_natCast.comp hq) (const 1)))).of_enc_eq fun _ =>
      congrArg encBool (by simp only [Function.comp_apply, sub_eq_zero])
  (hcond.ite' ((const (encOut := encIntBin) (0 : ℤ)).prod (intBin_sub' hr₀ (const 1)))
    ((intBin_div' hdiff (intBin_natCast.comp h2γ)).prod hr₀)).of_enc_eq fun _ =>
    congrArg (encProd encIntBin encIntBin) (by
      simp only [decomposeResidue, Function.comp_apply, decide_eq_true_eq])

/-- Decoding a public-key word to matrix and public-vector residue lists is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_sampleKeyResidues {P : α → Params} {pk : α → List Bool}
    (hP : ComputableInPolyTime P input encParams)
    (hpk : ComputableInPolyTime pk input encBits) :
    ComputableInPolyTime (fun x => sampleKeyResidues (P x) (pk x)) input encKeyResidues :=
  let hs := ModuleLWE.sampleDecoder.computableInPolyTime.comp hpk
  (ComputableInPolyTime.entryResidues (encParams_k_polyTime hP) (encParams_ℓ_polyTime hP)
    (encParams_n_polyTime hP)
    ((Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp hs.fst')).prod
    (ComputableInPolyTime.chunkResidues (encParams_k_polyTime hP) (encParams_n_polyTime hP) hs.snd')

/-- Computing `verifierCommitmentResidues` on residue lists is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_verifierCommitmentResidues {P : α → Params}
    {A : α → List (List (List ℕ))} {t z : α → List (List ℕ)} {c : α → List ℕ}
    (hP : ComputableInPolyTime P input encParams)
    (hA : ComputableInPolyTime A input encMatrixResidues)
    (ht : ComputableInPolyTime t input encPolyVecResidues)
    (hz : ComputableInPolyTime z input encPolyVecResidues)
    (hc : ComputableInPolyTime c input (encList encNat)) :
    ComputableInPolyTime
      (fun x => verifierCommitmentResidues (P x) (A x) (t x) (z x) (c x))
      input encPolyVecResidues :=
  let hf := fst input encUnary
  let hs := snd input encUnary
  let hPf := hP.comp hf
  listTabulate (encParams_k_polyTime hP) <|
    ComputableInPolyTime.subResidues (encParams_q_polyTime hPf)
      (ComputableInPolyTime.negacyclicInnerResidues (encParams_n_polyTime hPf)
        (encParams_q_polyTime hPf) (listGetDWithInput (hA.comp hf) hs []) (hz.comp hf))
      (Cslib.computableInPolyTime_negacyclicMulResidues' (encParams_n_polyTime hPf)
        (encParams_q_polyTime hPf) (hc.comp hf) (listGetDWithInput (ht.comp hf) hs []))

/-- Computing `highBitsVecResidues` on residue lists is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_highBitsVecResidues {P : α → Params} {w : α → List (List ℕ)}
    (hP : ComputableInPolyTime P input encParams)
    (hw : ComputableInPolyTime w input encPolyVecResidues) :
    ComputableInPolyTime (fun x => highBitsVecResidues (P x) (w x)) input encIntVecLists :=
  mapWith (mapWith
    (computableInPolyTime_decomposeResidue
      (encParams_q_polyTime (fst encParams encNat))
      (encParams_γ₂_polyTime (fst encParams encNat)) (snd encParams encNat)).fst'
    (fst encParams (encList encNat)) (snd encParams (encList encNat))) hP hw

private theorem cpt_forgeryLowPartResidues {P : α → Params} {w : α → List (List ℕ)}
    (hP : ComputableInPolyTime P input encParams)
    (hw : ComputableInPolyTime w input encPolyVecResidues) :
    ComputableInPolyTime (fun x => forgeryLowPartResidues (P x) (w x))
      input encPolyVecResidues :=
  let hpf := fst encParams encNat
  let hq := encParams_q_polyTime hpf
  mapWith (mapWith (intBin_toNat.comp (intBin_mod' (intBin_neg.comp
      (computableInPolyTime_decomposeResidue hq (encParams_γ₂_polyTime hpf)
        (snd encParams encNat)).snd') (intBin_natCast.comp hq)))
    (fst encParams (encList encNat)) (snd encParams (encList encNat))) hP hw

/-- Native response-shortness check on computed parameters and residue lists is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_responseShortResidues {P : α → Params} {z : α → List (List ℕ)}
    (hP : ComputableInPolyTime P input encParams)
    (hz : ComputableInPolyTime z input encPolyVecResidues) :
    ComputableInPolyTime (fun x => responseShortResidues (P x) (z x)) input encBool := by
  have hpf := fst encParams encNat
  have htest : ComputableInPolyTime
      (fun p : Params × ℕ => decide (|valMinAbsResidue p.1.q p.2| < (p.1.γ₁ : ℤ) - p.1.β))
      (encProd encParams encNat) encBool :=
    (intBin_lt' (intBin_natCast.comp (intBin_natAbs.comp
        (ComputableInPolyTime.valMinAbsResidue (encParams_q_polyTime hpf) (snd encParams encNat))))
      (intBin_sub' (intBin_natCast.comp (encParams_γ₁_polyTime hpf))
        (intBin_natCast.comp (encParams_β_polyTime hpf)))).of_enc_eq fun _ =>
      congrArg encBool (by simp only [Function.comp_apply, Int.abs_eq_natAbs])
  exact allWith (allWith htest (fst encParams (encList encNat)) (snd encParams (encList encNat)))
    hP hz

/-- Native challenge-ball check on computed parameters and residue lists is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_inBallResidues {P : α → Params} {c : α → List ℕ}
    (hP : ComputableInPolyTime P input encParams)
    (hc : ComputableInPolyTime c input (encList encNat)) :
    ComputableInPolyTime (fun x => inBallResidues (P x) (c x)) input encBool := by
  have hpf := fst encParams encNat
  have hbound : ComputableInPolyTime
      (fun p : Params × ℕ => decide (|valMinAbsResidue p.1.q p.2| ≤ 1))
      (encProd encParams encNat) encBool :=
    (intBin_le' (intBin_natCast.comp (intBin_natAbs.comp
        (ComputableInPolyTime.valMinAbsResidue (encParams_q_polyTime hpf) (snd encParams encNat))))
      (const 1)).of_enc_eq fun _ =>
      congrArg encBool (by simp only [Function.comp_apply, Int.abs_eq_natAbs])
  have hwt := binary_sum.comp (mapWith
    (((snd encUnit encNat).beq (const 0)).ite' (const 0) (const 1)) (const ()) hc)
  exact bool_and.comp ((allWith hbound hP hc).prod (hwt.beq (encParams_τ_polyTime hP)))

private theorem cpt_ofForgeryWord {P : α → Params} {pk f : α → List Bool}
    (hP : ComputableInPolyTime P input encParams)
    (hpk : ComputableInPolyTime pk input encBits)
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun x => ofForgeryWord (P x) (pk x) (f x)) input encBits :=
  let hk := computableInPolyTime_sampleKeyResidues hP hpk
  let hfg := forgeryDecoder.computableInPolyTime.comp hf
  let hw := computableInPolyTime_verifierCommitmentResidues hP hk.fst' hk.snd'
    hfg.snd'.fst' hfg.snd'.snd'
  (hfg.fst'.prod ((cpt_forgeryLowPartResidues hP hw).prod hfg.snd')).of_enc_eq fun _ => rfl

end PolyTime

/-! ### Direct uniform strict-PPT certificates for the reductions -/

section Certificates

open ComputableInPolyTime

variable {P : ℕ → Params}

private def hashWordOf {Q : Params} (H : Hash Q) (q : List (List ℤ) × List Bool) : List ℕ :=
  polyResidues (H (fun i j => (q.1.getD i.val []).getD j.val 0, q.2))

private theorem hashWordOf_intVecLists {Q : Params} (H : Hash Q)
    (w₁ : Fin Q.k → Fin Q.n → ℤ) (msg : List Bool) :
    hashWordOf H (intVecLists w₁, msg) = polyResidues (H (w₁, msg)) :=
  congrArg (polyResidues ∘ H) (Prod.ext (funext fun i => funext fun j => by
    simp only [intVecLists, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, j.isLt,
      dite_true, Option.getD_some]) rfl)

private theorem enc_hashInput_shape (κ : ℕ) (w₁ : List (List ℤ)) (msg : List Bool)
    (hk : w₁.length = (P κ).k) (hn : ∀ row ∈ w₁, row.length = (P κ).n) :
    encHashInput P ⟨κ, fun i j => (w₁.getD i.val []).getD j.val 0, msg⟩ =
      encProd encUnary encBits (κ, encHashInputWords (w₁, msg)) := by
  simp only [encHashInput_apply, encodeHashInput, encProd, coe_encBits, id_eq,
    Function.Embedding.coeFn_mk, intVecLists_of_shape hk hn]

private theorem cpt_verifyWordOf {α : Type} {input : α ↪ List Bool}
    (hP : ComputableInPolyTime P encUnary encParams)
    {H : (κ : ℕ) → Hash (P κ)} (hH : HashFamily.IsPolyTime P H)
    {κ : α → ℕ} {pk f : α → List Bool}
    (hκ : ComputableInPolyTime κ input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime
      (fun y => verifyWord (P (κ y)) (hashWordOf (H (κ y))) (pk y) (f y)) input encBool :=
  let hPκ := hP.comp hκ
  let hk := computableInPolyTime_sampleKeyResidues hPκ hpk
  let hfg := forgeryDecoder.computableInPolyTime.comp hf
  let hw₁ := computableInPolyTime_highBitsVecResidues hPκ
    (computableInPolyTime_verifierCommitmentResidues hPκ hk.fst' hk.snd'
      hfg.snd'.fst' hfg.snd'.snd')
  let hhIn : ComputableInPolyTime (fun y =>
      let (A, t) := sampleKeyResidues (P (κ y)) (pk y)
      let (msg, sig) := forgeryDecoder.decode (f y)
      let w₁ := highBitsVecResidues (P (κ y)) (verifierCommitmentResidues (P (κ y)) A t sig.1 sig.2)
      (⟨κ y, fun i j => (w₁.getD i.val []).getD j.val 0, msg⟩ : HashInput P))
      input (encHashInput P) :=
    (hκ.prod ((hw₁.prod hfg.fst').of_enc_eq fun _ => rfl)).of_enc_eq fun y =>
      let hsh := length_highBitsVec_commitment (P (κ y)) _ _ _ _
      enc_hashInput_shape (κ y) _ _ hsh.1 hsh.2
  bool_and.comp ((bool_and.comp ((computableInPolyTime_responseShortResidues hPκ hfg.snd'.fst').prod
    (computableInPolyTime_inBallResidues hPκ hfg.snd'.snd'))).prod
      ((hH.comp hhIn).beq hfg.snd'.snd'))

/-- **Direct PPT certificate for `forgeryDistinguisher`.** When the parameter family `P`,
commitment hash family `H`, and key-only forger family `adv` are uniformly efficient, the explicit
Module-LWE distinguisher `forgeryDistinguisher` of `KeyOnly.lean` is uniform strict PPT. -/
theorem isPPT_forgeryDistinguisher [∀ κ, NeZero (P κ).q]
    (hP : ComputableInPolyTime P encUnary encParams)
    {H : (κ : ℕ) → Hash (P κ)} (hH : HashFamily.IsPolyTime P H)
    {adv : Forger P} (hadv : Forger.IsPPT P adv) :
    ModuleLWE.Distinguisher.IsPPT (fun κ => forgeryDistinguisher (P κ) (H κ) (adv κ)) := by
  let LweIn := ModuleLWE.Input (fun κ => (P κ).k) (fun κ => (P κ).ℓ)
    (fun κ => (P κ).n) (fun κ => (P κ).q)
  let Inp := ModuleLWE.encInput (fun κ => (P κ).k) (fun κ => (P κ).ℓ)
    (fun κ => (P κ).n) (fun κ => (P κ).q)
  have hwords : ComputableInPolyTime (fun x : LweIn => x.words) Inp (encProd encUnary encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hadv' : IsPPTOn Inp encBits
      (fun x : LweIn => encodeForgery (P x.secParam) <$> adv x.secParam ⟨x.matrix, x.target⟩) :=
    hadv.preprocess (ComputableInPolyTime.of_eq
      (f := fun x : LweIn => (⟨x.secParam, ⟨x.matrix, x.target⟩⟩ : PublicKeyInput P)) fun _ => rfl)
  refine (hadv'.map_with
    (f := fun (x : LweIn) w => verifyWord (P x.secParam) (hashWordOf (H x.secParam))
      (ModuleLWE.encodeSample (x.matrix, x.target)) w)
    (cpt_verifyWordOf hP hH (hwords.fst'.comp (fst Inp encBits))
      (hwords.snd'.comp (fst Inp encBits)) (snd Inp encBits))).congr fun x => ?_
  simp only [forgeryDistinguisher, koaExperiment, pmf_norm, Function.comp_def]
  exact congrArg (PMF.map · _) (funext fun f => verifyWord_encode (H x.secParam)
    (hashWordOf (H x.secParam)) (hashWordOf_intVecLists (H x.secParam))
    ⟨x.matrix, x.target⟩ f.1 f.2)

/-- **Direct PPT certificate for `selfTargetReduction`.** When the parameter family `P` and
key-only forger family `adv` are uniformly efficient, the explicit self-target MSIS reduction
`selfTargetReduction` of `KeyOnly.lean` is uniform strict PPT. -/
theorem isPPT_selfTargetReduction [∀ κ, NeZero (P κ).q]
    (hP : ComputableInPolyTime P encUnary encParams)
    {adv : Forger P} (hadv : Forger.IsPPT P adv) :
    SelfTargetSolver.IsPPT P (fun κ => selfTargetReduction (P κ) (adv κ)) := by
  have hwords : ComputableInPolyTime (PublicKeyInput.words (P := P))
      (encPublicKeyInput P) (encProd encUnary encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  refine (IsPPTOn.map_with
    (f := fun (x : PublicKeyInput P) w => ofForgeryWord (P x.secParam) (encodePublicKey x.pk) w)
    hadv (cpt_ofForgeryWord
      (hP.comp (hwords.fst'.comp (fst (encPublicKeyInput P) encBits)))
      (hwords.snd'.comp (fst (encPublicKeyInput P) encBits))
      (snd (encPublicKeyInput P) encBits))).congr fun x => ?_
  simp only [selfTargetReduction, pmf_norm, Function.comp_def]
  exact congrArg (PMF.map · _) (funext fun f => ofForgeryWord_encode x.pk f.1 f.2)

/-! ### Asymptotic Module-LWE key-only steps -/

/-- **Asymptotic key-switching step for uncompressed ML-DSA.** Under `DecisionModuleLWEWith` with
coefficientwise secret and error distribution `secret`, replacing honest keys `keyLaw` by uniform
keys `uniformKeyLaw` changes the acceptance probability of any uniform strict-PPT key-only forger
by at most a negligible amount. This is an intermediate step toward the key-only reduction of
[DucasEtAl2018], not a full signature security theorem; simulating signing queries, public-key
compression, seeded matrix expansion, and random-oracle self-target MSIS hardness remain open
(#5293). -/
theorem negligible_advantage_koaGame_keyLaw_uniformKeyLaw [∀ κ, NeZero (P κ).q]
    (hP : ComputableInPolyTime P encUnary encParams)
    {secret : (κ : ℕ) → PMF (ZMod (P κ).q)}
    (hmlwe : DecisionModuleLWEWith (fun κ => (P κ).k) (fun κ => (P κ).ℓ)
      (fun κ => (P κ).n) (fun κ => (P κ).q)
      (fun κ => PMF.pi fun _ : Fin (P κ).ℓ => PMF.pi fun _ : Fin (P κ).n => secret κ)
      (fun κ => PMF.pi fun _ : Fin (P κ).k => PMF.pi fun _ : Fin (P κ).n => secret κ))
    {H : (κ : ℕ) → Hash (P κ)} (hH : HashFamily.IsPolyTime P H)
    {adv : Forger P} (hadv : Forger.IsPPT P adv) :
    Negligible fun κ =>
      Game.advantage (koaGame (P κ) (keyLaw (P κ) (secret κ)) (H κ) (adv κ))
        (koaGame (P κ) (uniformKeyLaw (P κ)) (H κ) (adv κ)) := by
  simpa only [koaGame_keyLaw, koaGame_uniformKeyLaw] using
    hmlwe (fun κ => forgeryDistinguisher (P κ) (H κ) (adv κ))
      (isPPT_forgeryDistinguisher hP hH hadv)

/-- **Asymptotic key-only excess bound in the uncompressed, fixed-hash model.** Under
`DecisionModuleLWEWith` with coefficientwise `secret`, the truncated excess of a uniform strict-PPT
forger's success probability on honest keys over `selfTargetReduction`'s success probability on
uniform keys (with `selfTargetReduction` itself uniform strict PPT by `isPPT_selfTargetReduction`)
is negligible. This is an intermediate step after [DucasEtAl2018], leaving the self-target MSIS
term explicit rather than assuming an unverified fixed-hash self-target hardness predicate;
simulating signing queries, public-key compression, seeded matrix expansion, and random-oracle
self-target MSIS hardness remain open (#5293). -/
theorem negligible_sub_selfTarget_koaGame_of_decisionModuleLWEWith [∀ κ, NeZero (P κ).q]
    (hP : ComputableInPolyTime P encUnary encParams) (hvalid : ∀ κ, (P κ).Valid)
    {secret : (κ : ℕ) → PMF (ZMod (P κ).q)}
    (hmlwe : DecisionModuleLWEWith (fun κ => (P κ).k) (fun κ => (P κ).ℓ)
      (fun κ => (P κ).n) (fun κ => (P κ).q)
      (fun κ => PMF.pi fun _ : Fin (P κ).ℓ => PMF.pi fun _ : Fin (P κ).n => secret κ)
      (fun κ => PMF.pi fun _ : Fin (P κ).k => PMF.pi fun _ : Fin (P κ).n => secret κ))
    {H : (κ : ℕ) → Hash (P κ)} (hH : HashFamily.IsPolyTime P H)
    {adv : Forger P} (hadv : Forger.IsPPT P adv) :
    Negligible fun κ =>
      (koaGame (P κ) (keyLaw (P κ) (secret κ)) (H κ) (adv κ)).succProbability -
        (selfTargetGame (P κ) (uniformKeyLaw (P κ)) (selfTargetHash (P κ) (H κ))
          (max (P κ).γ₁ (P κ).γ₂) (selfTargetReduction (P κ) (adv κ))).succProbability :=
  negligible_of_le (hmlwe _ (isPPT_forgeryDistinguisher hP hH hadv)) fun κ =>
    tsub_le_iff_right.mpr (succProbability_koaGame_le (hvalid κ) (secret κ) (H κ) (adv κ))

end Certificates

end Cslib.Crypto.MLDSA
