/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.CramerShoup.ProjectiveHash
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Computational.Encryption.Hybrid
public import CslibFrontier.Crypto.Computational.Encryption.KEM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Probability.Uniform.Translate
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Kurosawa–Desmedt KEM: certified PPT IND-CPA reductions and word-level scheme

This module formalizes the **Kurosawa–Desmedt key encapsulation mechanism**
(`[KurosawaDesmedt2004]`, primary-source locator not verified) in its single-base-distribution,
fixed-tag IND-CPA variant over a `PrimeOrderGroupFamily` with generator `g = F.generator d` and the
$\text{universal}_2$ projective hash family of
`CslibFrontier.Crypto.Computational.CramerShoup.ProjectiveHash` (`[BonehShoup2023]`, Section 12.5.2,
printed pp. 487–488):

* A secret key is `(x₁, x₂, y₁, y₂)` (`SecretKey`, with natural-number wire representation
  `SecretKeyNat`), and the public key is `(u, c, e) = (u, x₁ • g + x₂ • u, y₁ • g + y₂ • u)`
  (`publicKey`, via `projHashAux`). Both `kdKEM.keyGen` (exact uniform) and `kdKeyGenProb`
  (uniform strict PPT via `F.sampleExp`) draw `α` over all of `ZMod (F.order d)` for `u = α • g`,
  so the degenerate cases `u = 0` (`α = 0`) and `u = g` (`α = 1`) each occur with probability
  `≈ 1 / q`, whereas `[KurosawaDesmedt2004]` draws two distinct random generators.
* Encapsulation draws `r` modulo `q`, outputs ciphertext `(u₁, u₂) = (r • g, r • u)` (`encapsCt`),
  and derives the session key from the raw group element `v = r • (c + t • e)` (`encapsKey`) at a
  fixed external tag map `t = tagFn u₁ u₂` — either keeping `v` directly (`extract = Prod.snd`) or
  applying a key-derivation function `extract = H` (`kdEncapsProb`, `kdDecaps`), omitting the random
  hash key index for a target-collision-resistant hash family.
* Decapsulation evaluates `(x₁ + t * y₁) • u₁ + (x₂ + t * y₂) • u₂` (`decaps`, via `projHash2`),
  recovering `v` (`decaps_encaps`, `kdKEM_correct`). At the word level over a
  `DecodablePrimeOrderGroupFamily`, `encodeDecaps` checks canonical subgroup membership `F.isElem`
  on both ciphertext components and `kdDecaps` additionally checks canonical `encCiphertextWords`
  wire framing, returning `Option (List Bool)` (`none` on malformed ciphertexts, `some k` on
  honest ciphertexts; `kdDecaps_eq_some_iff`, `kdDecaps_kdEncapsProb`).

## Certified PPT Reductions and Asymptotic IND-CPA Steps (`#5293`)

Both DDH distinguishers `kdCPAToDDH` and `kdCPAToDDHRand` are uniform strict-PPT
`PrimeOrderGroupFamily.DDHDistinguisher`s sampling approximate exponents via `F.sampleExp n d`
(`isPPT_kdCPAToDDH`, `isPPT_kdCPAToDDHRand`), and `kdRandToKDF` is a uniform strict-PPT
`PrimeOrderGroupFamily.KDFDistinguisher` (`isPPT_kdRandToKDF`). Combining them with the
`universal₂` smoothness hop yields two **unregistered asymptotic IND-CPA steps** (not full
Kurosawa–Desmedt IND-CCA2 security; no `CslibFrontierResults/` registration is claimed):

* `DDH.kdRawKEM_indcpa`: IND-CPA indistinguishability of the strict-PPT raw group-key KEM
  `(kdKeyGenProb F d, kdEncapsProb F tagNat Prod.snd d)` against `F.sampleExp`-sampled uniform group
  elements under `F.DDH (fun n => PMF.pure (d n))`.
* `DDH.kemINDCPA_kdEncapsProb`: canonical `Encryption.KEMINDCPA keyLen` security of the strict-PPT
  KDF-derived KEM `(kdKeyGenProb F d, kdEncapsProb F tagNat H d)` under
  `F.DDH (fun n => PMF.pure (d n))` and `F.SecureKDF (fun n => PMF.pure (d n)) H keyLen`.

Remaining Kurosawa–Desmedt follow-ups tracked under `#5293`:
1. sampling two distinct non-identity generators (`u ≠ 0`, `u ≠ g`) rather than `α` over `ZMod q`;
2. sampling and publishing a random key index for a target-collision-resistant hash family `tagFn`;
3. proving full adaptive IND-CCA2 security and composition with an authenticated DEM.

## Main definitions

* `Cslib.Crypto.KurosawaDesmedt.SecretKey`, `PublicKey`, `Ciphertext`, `SecretKeyNat`,
  `PublicKeyWords`, `CiphertextWords`, `ChallengeInput`, `ChallengeAdversary`,
  `ChallengeAdversary.IsPPT`: typed and word-level domain records, `dec_structure` / `enc_structure`
  codecs (`encSecretKeyNat`, `decSecretKeyNat`, `encPublicKeyWords`, `decPublicKeyWords`,
  `encCiphertextWords`, `decCiphertextWords`, `encChallengeInput`, `encTagInput`), and adversary
  efficiency.
* `Cslib.Crypto.KurosawaDesmedt.publicKey`, `encapsCt`, `encapsKey`, `decaps`, `encodePublicKey`,
  `encodeDecaps`, `sampleSecretKey`, `sampleSecretKeyNatProb`, `sampleSecretKeyProb`, `kdKEM`,
  `kdKeyGenProb`, `kdEncapsProb`, `kdDecaps`, `kdRawIdealGame`: algebraic and strict-PPT word-level
  KEM operations.
* `Cslib.Crypto.KurosawaDesmedt.kdCPAToDDH`, `kdCPAToDDHRand`, `kdRandToKDF`,
  `wordToChallengeAdv`: uniform strict-PPT DDH and KDF reductions.

## Main results

* `Cslib.Crypto.KurosawaDesmedt.kdKEM_correct`, `kdDecaps_eq_some_iff`, `kdDecaps_kdEncapsProb`:
  algebraic and word-level decapsulation correctness and canonical ciphertext validation.
* `Cslib.Crypto.KurosawaDesmedt.isPPTOn_kdKeyGenProb`, `isPPTOn_kdEncapsProb`,
  `computableInPolyTime_kdDecaps`, `computableInPolyTime_pk_of_ddh`,
  `computableInPolyTime_ct_of_ddh`, `computableInPolyTime_key_of_ddh`,
  `isPPT_wordToChallengeAdv`, `isPPT_kdCPAToDDH`, `isPPT_kdCPAToDDHRand`, `isPPT_kdRandToKDF`:
  uniform strict-PPT certificates for the scheme and every reduction.
* `Cslib.Crypto.KurosawaDesmedt.advantage_kdKEM_cpaExperiment_le`,
  `advantage_kdRawEncapsProb_le`, `advantage_kemGame_kdEncapsProb_le`: concrete CPA advantage
  bounds.
* `Cslib.Crypto.KurosawaDesmedt.DDH.kdRawKEM_indcpa`,
  `Cslib.Crypto.KurosawaDesmedt.DDH.kemINDCPA_kdEncapsProb`: unregistered asymptotic IND-CPA steps
  for the raw group-key and KDF-derived Kurosawa–Desmedt KEMs.

## References

* `[KurosawaDesmedt2004]` K. Kurosawa and Y. Desmedt, *A New Paradigm of Hybrid Encryption Scheme*,
  CRYPTO 2004 (primary-source locator not verified).
* `[BonehShoup2023]` D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6, Attack Game 10.6 (pp. 409–410), Attack Game 11.3 / Definition 11.5 (pp. 448–449),
  and Sections 12.5.1–12.5.2 (pp. 484–488).
-/

public section

namespace Cslib.Crypto.KurosawaDesmedt

open Cslib.Crypto.ProjectiveHash PrimeOrderGroupFamily Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily) (d : F.Desc)

/-! ### Typed domain records and algebraic operations -/

/-- A Kurosawa–Desmedt secret key `(x₁, x₂, y₁, y₂)`. -/
structure SecretKey where
  /-- The coefficient of `g` in `c`. -/
  x₁ : ZMod (F.order d)
  /-- The coefficient of `u` in `c`. -/
  x₂ : ZMod (F.order d)
  /-- The coefficient of `g` in `e`. -/
  y₁ : ZMod (F.order d)
  /-- The coefficient of `u` in `e`. -/
  y₂ : ZMod (F.order d)

/-- Public key `(u, c, e)` for the fixed-tag KD variant (`[KurosawaDesmedt2004]`, primary-source
locator not verified): `u = α • g` is drawn over all of `ZMod (F.order d)` (so `u = 0` and `u = g`
each occur with probability `≈ 1 / q`, unlike drawing two distinct random generators), and no
random TCR hash key index is stored. -/
structure PublicKey where
  /-- The secondary base element `u = α • g` (may equal `0` or `g`). -/
  u : F.Carrier d
  /-- `c = x₁ • g + x₂ • u`. -/
  c : F.Carrier d
  /-- `e = y₁ • g + y₂ • u`. -/
  e : F.Carrier d

/-- A Kurosawa–Desmedt ciphertext `(u₁, u₂)`. -/
structure Ciphertext where
  /-- `u₁ = r • g` for an honest ciphertext. -/
  u₁ : F.Carrier d
  /-- `u₂ = r • u` for an honest ciphertext. -/
  u₂ : F.Carrier d

variable {F d}

/-- Public key `(u, projHashAux sk.x₁ sk.x₂ u, projHashAux sk.y₁ sk.y₂ u)` for the fixed-tag KD
variant (without a random hash index as in `[KurosawaDesmedt2004]`, primary-source locator not
verified). -/
@[expose] def publicKey (sk : SecretKey F d) (u : F.Carrier d) : PublicKey F d where
  u := u
  c := projHashAux F d sk.x₁ sk.x₂ u
  e := projHashAux F d sk.y₁ sk.y₂ u

/-- Ciphertext `(r • g, r • pk.u)` generated with encapsulation randomness `r`. -/
@[expose] def encapsCt (pk : PublicKey F d) (r : ZMod (F.order d)) : Ciphertext F d where
  u₁ := r • F.generator d
  u₂ := r • pk.u

/-- Raw group-element session key `v = r • (c + t • e)` for the fixed-tag KD variant, before any
external key derivation `K = H(v)` (`[KurosawaDesmedt2004]`, locator not verified). -/
@[expose] def encapsKey (tagFn : F.Carrier d → F.Carrier d → ZMod (F.order d))
    (pk : PublicKey F d) (r : ZMod (F.order d)) : F.Carrier d :=
  r • (pk.c + tagFn (r • F.generator d) (r • pk.u) • pk.e)

/-- Decapsulation for the fixed-tag KD variant: evaluates the $\text{universal}_2$ projective hash
`(x₁ + t * y₁) • u₁ + (x₂ + t * y₂) • u₂` at fixed `t = tagFn ct.u₁ ct.u₂`, outputting the raw group
element `v` (`[KurosawaDesmedt2004]`, primary-source locator not verified). -/
@[expose] def decaps (tagFn : F.Carrier d → F.Carrier d → ZMod (F.order d)) (sk : SecretKey F d)
    (ct : Ciphertext F d) : F.Carrier d :=
  projHash2 F d sk.x₁ sk.x₂ sk.y₁ sk.y₂ (tagFn ct.u₁ ct.u₂) ct.u₁ ct.u₂

variable (tagFn : F.Carrier d → F.Carrier d → ZMod (F.order d))

/-- Decapsulating an honestly generated ciphertext recovers the raw encapsulated group key `v`. -/
@[simp] theorem decaps_encaps (sk : SecretKey F d) (u : F.Carrier d) (r : ZMod (F.order d)) :
    decaps tagFn sk (encapsCt (publicKey sk u) r) = encapsKey tagFn (publicKey sk u) r := by
  simp only [decaps, encapsCt, encapsKey, publicKey, projHash2_smul_generator, projHash2Aux]

/-! ### Word-level records, encodings, and total decoders -/

/-- Natural-number exponents `(x₁, x₂, y₁, y₂)` for word-level Kurosawa–Desmedt key generation and
decapsulation. -/
structure SecretKeyNat where
  /-- Natural exponent for `g` in `c`. -/
  x₁ : ℕ
  /-- Natural exponent for `u` in `c`. -/
  x₂ : ℕ
  /-- Natural exponent for `g` in `e`. -/
  y₁ : ℕ
  /-- Natural exponent for `u` in `e`. -/
  y₂ : ℕ
  deriving DecidableEq, Repr

/-- Encoding and total polynomial-time decoder for `SecretKeyNat`: framed binary `x₁`, `x₂`, `y₁`
followed by unframed binary `y₂`. -/
dec_structure encSecretKeyNat decSecretKeyNat : SecretKeyNat where
  x₁ : Decoder.nat, x₂ : Decoder.nat, y₁ : Decoder.nat, y₂ : Decoder.nat

/-- Cast natural-number exponents `SecretKeyNat` into `SecretKey F d`. -/
@[expose] def SecretKeyNat.toSecretKey {F : PrimeOrderGroupFamily} (d : F.Desc)
    (sk : SecretKeyNat) : SecretKey F d where
  x₁ := sk.x₁
  x₂ := sk.x₂
  y₁ := sk.y₁
  y₂ := sk.y₂

/-- Word-level public key `(u, c, e)` as encoded group elements. -/
structure PublicKeyWords where
  /-- Encoded secondary base `u`. -/
  u : List Bool
  /-- Encoded `c = x₁ • g + x₂ • u`. -/
  c : List Bool
  /-- Encoded `e = y₁ • g + y₂ • u`. -/
  e : List Bool
  deriving DecidableEq, Repr

/-- Encoding and total polynomial-time decoder for `PublicKeyWords`: framed `u` and `c`, followed
by unframed `e`. -/
dec_structure encPublicKeyWords decPublicKeyWords : PublicKeyWords where
  u : Decoder.bits, c : Decoder.bits, e : Decoder.bits

/-- Encode a typed `PublicKey F d` componentwise into `PublicKeyWords`. -/
@[expose] def PublicKey.toWords {F : PrimeOrderGroupFamily} {d : F.Desc}
    (pk : PublicKey F d) : PublicKeyWords where
  u := F.encode d pk.u
  c := F.encode d pk.c
  e := F.encode d pk.e

/-- Word-level ciphertext `(u₁, u₂)` as encoded group elements. -/
structure CiphertextWords where
  /-- Encoded `u₁`. -/
  u₁ : List Bool
  /-- Encoded `u₂`. -/
  u₂ : List Bool
  deriving DecidableEq, Repr

/-- Encoding and total polynomial-time decoder for `CiphertextWords`: framed `u₁`, unframed `u₂`. -/
dec_structure encCiphertextWords decCiphertextWords : CiphertextWords where
  u₁ : Decoder.bits, u₂ : Decoder.bits

/-- Encode a typed `Ciphertext F d` componentwise into `CiphertextWords`. -/
@[expose] def Ciphertext.toWords {F : PrimeOrderGroupFamily} {d : F.Desc}
    (ct : Ciphertext F d) : CiphertextWords where
  u₁ := F.encode d ct.u₁
  u₂ := F.encode d ct.u₂

/-- Encoding of a tag-function input `(d, u₁, u₂)`: framed `F.encDesc`, framed encoded `u₁`, and
unframed encoded `u₂`. -/
abbrev encTagInput (F : PrimeOrderGroupFamily) : (F.Desc × List Bool × List Bool) ↪ List Bool :=
  encProd F.encDesc (encProd encBits encBits)

/-- Injectivity of encoding `PublicKey F d` via `encPublicKeyWords ∘ PublicKey.toWords`. -/
theorem encPublicKeyWords_toWords_injective (F : PrimeOrderGroupFamily) (d : F.Desc) :
    Function.Injective fun pk : PublicKey F d => encPublicKeyWords pk.toWords := by
  intro a b hab
  have hw := encPublicKeyWords.injective hab
  cases a
  cases b
  simp only [PublicKey.toWords, PublicKeyWords.mk.injEq] at hw
  rw [F.encode_injective d hw.1, F.encode_injective d hw.2.1, F.encode_injective d hw.2.2]

/-- Injectivity of encoding `Ciphertext F d` via `encCiphertextWords ∘ Ciphertext.toWords`. -/
theorem encCiphertextWords_toWords_injective (F : PrimeOrderGroupFamily) (d : F.Desc) :
    Function.Injective fun ct : Ciphertext F d => encCiphertextWords ct.toWords := by
  intro a b hab
  have hw := encCiphertextWords.injective hab
  cases a
  cases b
  simp only [Ciphertext.toWords, CiphertextWords.mk.injEq] at hw
  exact congrArg₂ Ciphertext.mk (F.encode_injective d hw.1) (F.encode_injective d hw.2)

/-- Typed input to a Kurosawa–Desmedt KEM distinguisher: unary security parameter, group description
`d`, public key, ciphertext, and candidate raw group-element session key. -/
structure ChallengeInput (F : PrimeOrderGroupFamily) where
  /-- The security parameter, given to machines in unary. -/
  secParam : ℕ
  /-- Public parameters selecting the prime-order group within the family. -/
  groupParameters : F.Desc
  /-- The Kurosawa–Desmedt public key `(u, c, e)`. -/
  pk : PublicKey F groupParameters
  /-- The Kurosawa–Desmedt ciphertext `(u₁, u₂)`. -/
  ct : Ciphertext F groupParameters
  /-- The candidate raw group-element session key. -/
  key : F.Carrier groupParameters

/-- Encoding of `ChallengeInput F`: unary security parameter, `F.encDesc`, `encPublicKeyWords`,
`encCiphertextWords`, and encoded raw key, each framed except the last. -/
enc_structure encChallengeInput (F : PrimeOrderGroupFamily) : ChallengeInput F where
  secParam : encUnary, groupParameters : F.encDesc,
  pk : (fun pk => encPublicKeyWords (PublicKey.toWords pk))
    using (encPublicKeyWords_toWords_injective F groupParameters),
  ct : (fun ct => encCiphertextWords (Ciphertext.toWords ct))
    using (encCiphertextWords_toWords_injective F groupParameters),
  key : (F.encode groupParameters) using (F.encode_injective groupParameters)

/-- A typed Kurosawa–Desmedt KEM distinguisher family over `F`. -/
abbrev ChallengeAdversary (F : PrimeOrderGroupFamily) : Type :=
  (n : ℕ) → (d : F.Desc) →
    KEM.Challenge (PublicKey F d) (Ciphertext F d) (F.Carrier d) → ProbComp Bool

/-- A `ChallengeAdversary F` is uniform strict PPT when one machine reads `encChallengeInput F` and
writes the output bit. -/
@[expose] def ChallengeAdversary.IsPPT {F : PrimeOrderGroupFamily}
    (A : ChallengeAdversary F) : Prop :=
  IsPPTOn (encChallengeInput F) encBool fun x =>
    A x.secParam x.groupParameters ⟨x.pk, x.ct, x.key⟩

/-- Algebraic tag map induced by a word-level natural-valued tag function `tagNat`. -/
@[expose] def tagOfNat (F : PrimeOrderGroupFamily)
    (tagNat : F.Desc × List Bool × List Bool → ℕ) (d : F.Desc)
    (u₁ u₂ : F.Carrier d) : ZMod (F.order d) :=
  (tagNat (d, F.encode d u₁, F.encode d u₂) : ZMod (F.order d))

/-! ### Internal fiber coordinates and smoothness -/

private def fiberKey (α ρ δ₁ δ₂ ξ τ₂ : ZMod (F.order d)) : SecretKey F d :=
  let ((x₁, x₂), (y₁, y₂)) := projHash2FiberChangeEquiv F d α ρ ((δ₁, δ₂), (ξ, τ₂))
  { x₁ := x₁, x₂ := x₂, y₁ := y₁, y₂ := y₂ }

private theorem publicKey_fiberKey (α ρ δ₁ δ₂ ξ τ₂ : ZMod (F.order d)) :
    publicKey (fiberKey α ρ δ₁ δ₂ ξ τ₂) (α • F.generator d) =
      ⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩ := by
  simp only [publicKey, fiberKey, projHash2FiberChangeEquiv_apply, projHashAux_fiber_eq]

private theorem decaps_fiberKey_challenge_eq (α β γ δ₁ δ₂ ξ τ₂ : ZMod (F.order d)) :
    decaps tagFn (fiberKey α (tagFn (β • F.generator d) (γ • F.generator d)) δ₁ δ₂ ξ τ₂)
      ⟨β • F.generator d, γ • F.generator d⟩ =
      (β * (δ₁ + tagFn (β • F.generator d) (γ • F.generator d) * δ₂) +
        (γ - α * β) * ξ) • F.generator d := by
  simp only [decaps, fiberKey, projHash2FiberChangeEquiv_apply]
  exact projHash2_fiber_challenge_eq F d α β γ δ₁ δ₂ ξ τ₂
    (tagFn (β • F.generator d) (γ • F.generator d))

private theorem uniform_decaps_fiberKey_of_ne {α β γ : ZMod (F.order d)} (hγ : γ ≠ α * β)
    (δ₁ δ₂ τ₂ : ZMod (F.order d)) {β₀ : Type} (f : F.Carrier d → PMF β₀) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun ξ =>
      f (decaps tagFn (fiberKey α (tagFn (β • F.generator d) (γ • F.generator d)) δ₁ δ₂ ξ τ₂)
        ⟨β • F.generator d, γ • F.generator d⟩)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun ζ => f (ζ • F.generator d) := by
  simp only [decaps_fiberKey_challenge_eq, ← projHash_fiber_eq]
  exact uniform_projHash_fiber F d hγ
    (δ₁ + tagFn (β • F.generator d) (γ • F.generator d) * δ₂) f

/-! ### Typed `Cslib.Crypto.KEM` instantiation, approximate sampling, and word-level KEM -/

variable (F d)

/-- Sample an exact uniform Kurosawa–Desmedt secret key `(x₁, x₂, y₁, y₂)` on `ZMod (F.order d)`. -/
@[expose] noncomputable def sampleSecretKey : ProbComp (SecretKey F d) := do
  let x₁ ← $ᵗ ZMod (F.order d)
  let x₂ ← $ᵗ ZMod (F.order d)
  let y₁ ← $ᵗ ZMod (F.order d)
  let y₂ ← $ᵗ ZMod (F.order d)
  return { x₁ := x₁, x₂ := x₂, y₁ := y₁, y₂ := y₂ }

/-- Sample four approximate Kurosawa–Desmedt secret exponents via `F.sampleExp n d` (statistical
distance at most `4 / 2 ^ n` from exact uniform on `(ZMod (F.order d))⁴`). -/
@[expose] noncomputable def sampleSecretKeyNatProb (n : ℕ) (d : F.Desc) :
    ProbComp SecretKeyNat := do
  let x₁ ← F.sampleExp n d
  let x₂ ← F.sampleExp n d
  let y₁ ← F.sampleExp n d
  let y₂ ← F.sampleExp n d
  return { x₁ := x₁, x₂ := x₂, y₁ := y₁, y₂ := y₂ }

/-- Sample an approximate Kurosawa–Desmedt `SecretKey F d` via `sampleSecretKeyNatProb`. -/
@[expose] noncomputable def sampleSecretKeyProb (n : ℕ) (d : F.Desc) :
    ProbComp (SecretKey F d) :=
  (SecretKeyNat.toSecretKey d) <$> sampleSecretKeyNatProb F n d

/-- Fixed-group raw group-key variant (`[KurosawaDesmedt2004]`, primary-source locator not
verified) as a `Cslib.Crypto.KEM`: draws `α ← $ᵗ ZMod (F.order d)` for `u = α • g`, fixes external
`tagFn`, and outputs the raw group element `v`. -/
@[expose] noncomputable def kdKEM :
    KEM (PublicKey F d) (SecretKey F d) (Ciphertext F d) (F.Carrier d) where
  keyGen := do
    let α ← $ᵗ ZMod (F.order d)
    let sk ← sampleSecretKey F d
    return (publicKey sk (α • F.generator d), sk)
  encaps pk := do
    let r ← $ᵗ ZMod (F.order d)
    return (encapsCt pk r, encapsKey tagFn pk r)
  decaps sk ct := some (decaps tagFn sk ct)

/-- **Correctness** of `kdKEM`: decapsulation always recovers the raw encapsulated group key `v`. -/
theorem kdKEM_correct : (kdKEM F d tagFn).Correct := by
  intro keys hkeys ck hck
  simp only [kdKEM, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hkeys hck
  rcases hkeys with ⟨α, -, sk, -, rfl⟩
  rcases hck with ⟨r, -, rfl⟩
  simp only [kdKEM, decaps_encaps]

variable {d}

/-- Word-level public-key computation from encoded secondary base `uWord` and `SecretKeyNat`. -/
@[expose] def encodePublicKey (d : F.Desc) (uWord : List Bool) (sk : SecretKeyNat) : List Bool :=
  let g := F.encode d (F.generator d)
  let c := F.add (d, F.smul (d, sk.x₁, g), F.smul (d, sk.x₂, uWord))
  let e := F.add (d, F.smul (d, sk.y₁, g), F.smul (d, sk.y₂, uWord))
  encPublicKeyWords ⟨uWord, c, e⟩

/-- Word-level raw decapsulation of encoded ciphertext `(u₁, u₂)` under `sk : SecretKeyNat` over a
`DecodablePrimeOrderGroupFamily`: validates canonical subgroup membership
`F.isElem (d, u₁) && F.isElem (d, u₂)` before computing
`(x₁ + t * y₁) • u₁ + (x₂ + t * y₂) • u₂`, returning `none` if either component fails `F.isElem`.
Canonical identity encodings `F.encode d 0` lie in `F.Carrier d` and remain accepted. -/
@[expose] def encodeDecaps (F : DecodablePrimeOrderGroupFamily)
    (tagNat : F.Desc × List Bool × List Bool → ℕ) (d : F.Desc)
    (sk : SecretKeyNat) (u₁ u₂ : List Bool) : Option (List Bool) :=
  if F.isElem (d, u₁) && F.isElem (d, u₂) then
    let t := tagNat (d, u₁, u₂)
    some (F.add (d, F.smul (d, sk.x₁ + t * sk.y₁, u₁), F.smul (d, sk.x₂ + t * sk.y₂, u₂)))
  else
    none

private theorem encodePublicKey_eq_encode (d : F.Desc) (u : F.Carrier d) (sk : SecretKeyNat) :
    encodePublicKey F d (F.encode d u) sk =
      encPublicKeyWords (publicKey (sk.toSecretKey d) u).toWords := by
  simp only [encodePublicKey, publicKey, PublicKey.toWords, SecretKeyNat.toSecretKey,
    projHashAux, projHash, F.smul_encode, F.add_encode]

/-- `encodeDecaps` agrees with `some ∘ F.encode d ∘ decaps` on encoded ciphertext elements. -/
theorem encodeDecaps_eq_encode (F : DecodablePrimeOrderGroupFamily)
    (tagNat : F.Desc × List Bool × List Bool → ℕ) (d : F.Desc)
    (sk : SecretKeyNat) (u₁ u₂ : F.Carrier d) :
    encodeDecaps F tagNat d sk (F.encode d u₁) (F.encode d u₂) =
      some (F.encode d (decaps (tagOfNat F.toPrimeOrderGroupFamily tagNat d)
        (sk.toSecretKey d) ⟨u₁, u₂⟩)) := by
  simp only [encodeDecaps, F.isElem_encode, Bool.and_self, ↓reduceIte, decaps, tagOfNat,
    SecretKeyNat.toSecretKey, projHash2, F.smul_encode, F.add_encode, Nat.cast_add, Nat.cast_mul]

/-- Uniform strict-PPT Kurosawa–Desmedt word-level key generation for a deterministic group
schedule `d : ℕ → F.Desc`: draws `α` and `(x₁, x₂, y₁, y₂)` via `F.sampleExp n (d n)`. -/
@[expose] noncomputable def kdKeyGenProb (d : ℕ → F.Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let α ← F.sampleExp n (d n)
  let sk ← sampleSecretKeyNatProb F n (d n)
  return (encodePublicKey F (d n) (F.smul (d n, α, F.encode (d n) (F.generator (d n)))) sk,
    encSecretKeyNat sk)

/-- Uniform strict-PPT Kurosawa–Desmedt word-level encapsulation parameterized by a key-extraction
map `extract` (`Prod.snd` for raw group-element keys, or a KDF `H` for bit-string keys). -/
@[expose] noncomputable def kdEncapsProb (tagNat : F.Desc × List Bool × List Bool → ℕ)
    (extract : F.Desc × List Bool → List Bool) (d : ℕ → F.Desc)
    (n : ℕ) (pkWord : List Bool) : ProbComp (List Bool × List Bool) := do
  let r ← F.sampleExp n (d n)
  let pk := decPublicKeyWords.decode pkWord
  let u₁ := F.smul (d n, r, F.encode (d n) (F.generator (d n)))
  let u₂ := F.smul (d n, r, pk.u)
  let t := tagNat (d n, u₁, u₂)
  let v := F.smul (d n, r, F.add (d n, pk.c, F.smul (d n, t, pk.e)))
  return (extract (d n, v), encCiphertextWords ⟨u₁, u₂⟩)

/-- Deterministic polynomial-time Kurosawa-Desmedt word-level decapsulation matching `kdEncapsProb`
over a `DecodablePrimeOrderGroupFamily`: validates canonical `encCiphertextWords` wire framing and
canonical subgroup membership (`F.isElem`) via `encodeDecaps`, returning `none` on any malformed
ciphertext word. -/
@[expose] def kdDecaps (F : DecodablePrimeOrderGroupFamily)
    (tagNat : F.Desc × List Bool × List Bool → ℕ)
    (extract : F.Desc × List Bool → List Bool) (d : ℕ → F.Desc)
    (n : ℕ) (skWord ctWord : List Bool) : Option (List Bool) :=
  let ct := decCiphertextWords.decode ctWord
  if encCiphertextWords ct == ctWord then
    let sk := decSecretKeyNat.decode skWord
    (encodeDecaps F tagNat (d n) sk ct.u₁ ct.u₂).map fun v => extract (d n, v)
  else
    none

/-- `kdKeyGenProb` is uniform strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_kdKeyGenProb {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (kdKeyGenProb F d) := by
  realize_ppt [kdKeyGenProb, sampleSecretKeyNatProb, encodePublicKey]

/-- `kdEncapsProb` is uniform strict PPT whenever `tagNat`, `extract`, and `d` are computable in
polynomial time. -/
theorem isPPTOn_kdEncapsProb {tagNat : F.Desc × List Bool × List Bool → ℕ}
    {extract : F.Desc × List Bool → List Bool} {d : ℕ → F.Desc}
    (htag : ComputableInPolyTime tagNat (encTagInput F) encNat)
    (hextract : ComputableInPolyTime extract (encProd F.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => kdEncapsProb F tagNat extract d p.1 p.2) := by
  have _ := decPublicKeyWords.computableInPolyTime
  realize_ppt [kdEncapsProb]

/-- `kdDecaps` is computable in polynomial time whenever `tagNat`, `extract`, and `d` are. -/
theorem computableInPolyTime_kdDecaps (F : DecodablePrimeOrderGroupFamily)
    {tagNat : F.Desc × List Bool × List Bool → ℕ}
    {extract : F.Desc × List Bool → List Bool} {d : ℕ → F.Desc}
    (htag : ComputableInPolyTime tagNat (encTagInput F.toPrimeOrderGroupFamily) encNat)
    (hextract : ComputableInPolyTime extract (encProd F.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime (fun ⟨n, sk, ct⟩ => kdDecaps F tagNat extract d n sk ct)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  have _ := decSecretKeyNat.computableInPolyTime
  have _ := decCiphertextWords.computableInPolyTime
  let raw : ℕ × List Bool × List Bool → Option (List Bool) := fun ⟨n, skWord, ctWord⟩ =>
    let ct := decCiphertextWords.decode ctWord
    if (encCiphertextWords ct == ctWord) &&
        F.isElem (d n, ct.u₁) && F.isElem (d n, ct.u₂) then
      let sk := decSecretKeyNat.decode skWord
      let t := tagNat (d n, ct.u₁, ct.u₂)
      some (extract (d n, F.add (d n, F.smul (d n, sk.x₁ + t * sk.y₁, ct.u₁),
        F.smul (d n, sk.x₂ + t * sk.y₂, ct.u₂))))
    else
      none
  have hraw : ComputableInPolyTime raw (encKeyedInput encBits) (encSilentOption encBits) := by
    have _ : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          encCiphertextWords (decCiphertextWords.decode p.2.2))
        (encKeyedInput encBits) encBits :=
      ComputableInPolyTime.encoding_comp (by realize_ppt)
    realize_ppt [raw]
  exact hraw.of_enc_eq fun ⟨n, skWord, ctWord⟩ => congrArg (encSilentOption encBits) (by
    dsimp only [raw, kdDecaps, encodeDecaps]
    cases (encCiphertextWords (decCiphertextWords.decode ctWord) == ctWord)
    · rfl
    · cases F.isElem (d n, (decCiphertextWords.decode ctWord).u₁) <;>
      cases F.isElem (d n, (decCiphertextWords.decode ctWord).u₂) <;> rfl)

/-- `kdDecaps` accepts `ctWord` iff `ctWord` is the canonical `encCiphertextWords` encoding of some
typed ciphertext `ct : Ciphertext F.toPrimeOrderGroupFamily (d n)`, in which case it returns
`extract (d n, F.encode (d n) (decaps ...))`. -/
theorem kdDecaps_eq_some_iff (F : DecodablePrimeOrderGroupFamily)
    (tagNat : F.Desc × List Bool × List Bool → ℕ)
    (extract : F.Desc × List Bool → List Bool) (d : ℕ → F.Desc)
    (n : ℕ) (skWord ctWord key : List Bool) :
    kdDecaps F tagNat extract d n skWord ctWord = some key ↔
      ∃ ct : Ciphertext F.toPrimeOrderGroupFamily (d n),
        ctWord = encCiphertextWords ct.toWords ∧
        key = extract (d n, F.encode (d n)
          (decaps (tagOfNat F.toPrimeOrderGroupFamily tagNat (d n))
            ((decSecretKeyNat.decode skWord).toSecretKey (d n)) ct)) := by
  constructor
  · intro h
    simp only [kdDecaps, encodeDecaps] at h
    split_ifs at h with hframe helem
    · simp only [Bool.and_eq_true] at helem
      obtain ⟨u₁, -, hu₁⟩ := F.exists_decode_eq_some_of_isElem helem.1
      obtain ⟨u₂, -, hu₂⟩ := F.exists_decode_eq_some_of_isElem helem.2
      refine ⟨⟨u₁, u₂⟩, ?_, ?_⟩
      · have hf := beq_iff_eq.mp hframe
        rw [← hf]
        cases hct : decCiphertextWords.decode ctWord
        simp only [hct, Ciphertext.toWords, hu₁, hu₂] at *
      · simp only [Option.map_some, Option.some.injEq] at h
        rw [← h, ← hu₁, ← hu₂]
        simp only [decaps, tagOfNat, SecretKeyNat.toSecretKey, projHash2,
          F.smul_encode, F.add_encode, Nat.cast_add, Nat.cast_mul]
    · simp at h
  · rintro ⟨ct, rfl, rfl⟩
    simp only [kdDecaps, decCiphertextWords.decode_enc, beq_self_eq_true, ↓reduceIte,
      Ciphertext.toWords, encodeDecaps_eq_encode, Option.map_some]

/-- **Word-level decapsulation correctness**: on every `(pk, sk)` in the support of
`kdKeyGenProb F.toPrimeOrderGroupFamily d n` and every `(k, ct)` in the support of
`kdEncapsProb F.toPrimeOrderGroupFamily tagNat extract d n pk`,
`kdDecaps F tagNat extract d n sk ct = some k`. -/
theorem kdDecaps_kdEncapsProb (F : DecodablePrimeOrderGroupFamily)
    (tagNat : F.Desc × List Bool × List Bool → ℕ)
    (extract : F.Desc × List Bool → List Bool) (d : ℕ → F.Desc) (n : ℕ)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (kdKeyGenProb F.toPrimeOrderGroupFamily d n)).support)
    {encapsulated : List Bool × List Bool}
    (hencaps : encapsulated ∈
      (ProbComp.eval (kdEncapsProb F.toPrimeOrderGroupFamily tagNat extract d n keys.1)).support) :
    kdDecaps F tagNat extract d n keys.2 encapsulated.2 = some encapsulated.1 := by
  supp_cases hkeys [kdKeyGenProb] with ⟨α, _, sk, _, rfl⟩
  supp_cases hencaps [kdEncapsProb] with ⟨r, _, rfl⟩
  rw [kdDecaps_eq_some_iff]
  refine ⟨⟨(r : ZMod (F.order (d n))) • F.generator (d n),
      (r : ZMod (F.order (d n))) • ((α : ZMod (F.order (d n))) • F.generator (d n))⟩, ?_, ?_⟩
  · simp only [Ciphertext.toWords, F.smul_encode, encodePublicKey_eq_encode,
      decPublicKeyWords.decode_enc, PublicKey.toWords, publicKey]
  · simp only [decSecretKeyNat.decode_enc, F.smul_encode, encodePublicKey_eq_encode,
      decPublicKeyWords.decode_enc, PublicKey.toWords, F.add_encode]
    congr 3
    have hcor := decaps_encaps (tagOfNat F.toPrimeOrderGroupFamily tagNat (d n))
      (sk.toSecretKey (d n)) ((α : ZMod (F.order (d n))) • F.generator (d n))
      (r : ZMod (F.order (d n)))
    simpa only [encapsCt, encapsKey, tagOfNat, publicKey] using hcor.symm

/-! ### Measure-preserving fiber reparametrization and approximate-sampling bounds -/

variable {F}

private theorem eval_sampleSecretKey_bind_fiber {d : F.Desc} (α ρ : ZMod (F.order d))
    {β : Type} (f : SecretKey F d → PMF β) :
    (ProbComp.eval (sampleSecretKey F d)).bind f =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun δ₁ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun δ₂ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun ξ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₂ =>
        f (fiberKey α ρ δ₁ δ₂ ξ τ₂) := by
  simp only [sampleSecretKey, ProbComp.eval_uniform, pmf_norm,
    fiberKey, projHash2FiberChangeEquiv_apply]
  rw [← Cslib.Probability.PMF.uniformOfFintype_bind_bind_sub_right _ (fun x₂ => α * x₂)]
  conv_lhs =>
    enter [2, δ₁, 2, x₂]
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_bind_sub_right _ (fun τ₂ => α * τ₂)]
  trans (PMF.uniformOfFintype (ZMod (F.order d))).bind fun δ₁ =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun δ₂ =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₂ =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₂ =>
      f { x₁ := δ₁ - α * x₂, x₂ := x₂, y₁ := δ₂ - α * τ₂, y₂ := τ₂ }
  · pmf_swap
  · pmf_swap with δ₁ δ₂
    exact (Cslib.Probability.PMF.uniformOfFintype_bind_bind_sub_right
      (PMF.uniformOfFintype (ZMod (F.order d))) (fun τ₂ => ρ * τ₂)
      fun a y => f { x₁ := δ₁ - α * a, x₂ := a, y₁ := δ₂ - α * y, y₂ := y }).symm

private theorem advantage_bind_sampleSecretKeyProb_le (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (k : SecretKey F d → Game) :
    Game.advantage
      ((ProbComp.eval (sampleSecretKeyProb F n d)).bind k)
      ((ProbComp.eval (sampleSecretKey F d)).bind k) ≤
      4 / 2 ^ n := by
  have hL : (ProbComp.eval (sampleSecretKeyProb F n d)).bind k =
      (ProbComp.eval (F.sampleExp n d)).bind fun x₁ =>
      (ProbComp.eval (F.sampleExp n d)).bind fun x₂ =>
      (ProbComp.eval (F.sampleExp n d)).bind fun y₁ =>
      (ProbComp.eval (F.sampleExp n d)).bind fun y₂ =>
        k ⟨x₁, x₂, y₁, y₂⟩ := by
    simp only [sampleSecretKeyProb, sampleSecretKeyNatProb, SecretKeyNat.toSecretKey, pmf_norm]
  have hR : (ProbComp.eval (sampleSecretKey F d)).bind k =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₁ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₂ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y₁ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y₂ =>
        k ⟨x₁, x₂, y₁, y₂⟩ := by
    simp only [sampleSecretKey, ProbComp.eval_uniform, pmf_norm]
  rw [hL, hR]
  let u := PMF.uniformOfFintype (ZMod (F.order d))
  let mid (x₁ x₂ : ZMod (F.order d)) : Game :=
    (ProbComp.eval (F.sampleExp n d)).bind fun y₁ =>
    (ProbComp.eval (F.sampleExp n d)).bind fun y₂ => k ⟨x₁, x₂, y₁, y₂⟩
  calc Game.advantage _ _
      ≤ Game.advantage _ (u.bind fun x₁ => u.bind fun x₂ => mid x₁ x₂) +
        Game.advantage (u.bind fun x₁ => u.bind fun x₂ => mid x₁ x₂) _ :=
        Game.advantage_triangle _ _ _
    _ ≤ (2 : ℝ≥0) / 2 ^ n + 2 / 2 ^ n :=
        add_le_add (F.advantage_bind_sampleExp_pair_le n d mid) (by
          dsimp only [u, mid]
          peel_binds x₁ x₂
          exact F.advantage_bind_sampleExp_pair_le n d fun y₁ y₂ => k ⟨x₁, x₂, y₁, y₂⟩)
    _ = 4 / 2 ^ n := by
      rw [← add_div]
      norm_num

private theorem advantage_bind_sampleSecretKeyProb_key_le (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (k : SecretKey F d → ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (sampleSecretKeyProb F n d)).bind fun sk =>
        (ProbComp.eval (F.sampleExp n d)).bind fun ζ => k sk (ζ : ZMod (F.order d)))
      ((ProbComp.eval (sampleSecretKey F d)).bind fun sk =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun ζ => k sk ζ) ≤
      5 / 2 ^ n := by
  let mid : Game := (ProbComp.eval (sampleSecretKey F d)).bind fun sk =>
    (ProbComp.eval (F.sampleExp n d)).bind fun ζ => k sk (ζ : ZMod (F.order d))
  calc Game.advantage _ _
      ≤ Game.advantage _ mid + Game.advantage mid _ := Game.advantage_triangle _ _ _
    _ ≤ (4 : ℝ≥0) / 2 ^ n + 1 / 2 ^ n :=
        add_le_add (advantage_bind_sampleSecretKeyProb_le F n d fun sk =>
          (ProbComp.eval (F.sampleExp n d)).bind fun ζ => k sk (ζ : ZMod (F.order d))) (by
          dsimp only [mid]
          peel_binds sk
          exact F.advantage_bind_sampleExp_le n d (k sk))
    _ = 5 / 2 ^ n := by
      rw [← add_div]
      norm_num

/-! ### Uniform strict-PPT DDH and KDF reductions -/

variable (F)

/-- Lift a word-level KEM distinguisher `D` through key-extraction map `extract` to a typed
`ChallengeAdversary F`. -/
@[expose] def wordToChallengeAdv (extract : F.Desc × List Bool → List Bool)
    (D : Distinguisher) : ChallengeAdversary F :=
  fun n d ch =>
    D n (Encryption.encKEMChallenge
      (encPublicKeyWords ch.pk.toWords,
        (extract (d, F.encode d ch.key), encCiphertextWords ch.ct.toWords)))

/-- `wordToChallengeAdv` preserves uniform strict PPT whenever `extract` is computable in
polynomial time. -/
theorem isPPT_wordToChallengeAdv {extract : F.Desc × List Bool → List Bool}
    (hextract : ComputableInPolyTime extract (encProd F.encDesc encBits) encBits)
    {D : Distinguisher} (hD : IsPPT encBool D) :
    (wordToChallengeAdv F extract D).IsPPT := by
  refine hD.preprocess (by fun_prop) ?_
  realize_ppt [Encryption.encKEMChallenge]

/-- Uniform strict-PPT DDH distinguisher induced by a KEM adversary `A`: given `(n, d, u, u₁, u₂)`,
samples an approximate secret key `sk ← sampleSecretKeyProb F n d`, forms `pk = publicKey sk u`
and `ct = ⟨u₁, u₂⟩`, and passes `decaps (tagFn d) sk ct` to `A n d`. -/
@[expose] noncomputable def kdCPAToDDH
    (tagFn : ∀ d : F.Desc, F.Carrier d → F.Carrier d → ZMod (F.order d))
    (A : ChallengeAdversary F) : F.DDHDistinguisher :=
  fun n d u u₁ u₂ => do
    let sk ← sampleSecretKeyProb F n d
    let pk := publicKey sk u
    let ct : Ciphertext F d := ⟨u₁, u₂⟩
    A n d { pk := pk, ct := ct, key := decaps (tagFn d) sk ct }

/-- Second uniform strict-PPT DDH distinguisher induced by a KEM adversary `A`: given
`(n, d, u, u₁, u₂)`, samples `sk ← sampleSecretKeyProb F n d` and `ζ ← F.sampleExp n d`, and passes
`{ pk := publicKey sk u, ct := ⟨u₁, u₂⟩, key := (ζ : ZMod (F.order d)) • F.generator d }` to
`A n d`. -/
@[expose] noncomputable def kdCPAToDDHRand (A : ChallengeAdversary F) : F.DDHDistinguisher :=
  fun n d u u₁ u₂ => do
    let sk ← sampleSecretKeyProb F n d
    let ζ ← F.sampleExp n d
    A n d { pk := publicKey sk u, ct := ⟨u₁, u₂⟩, key := (ζ : ZMod (F.order d)) • F.generator d }

/-- Uniform strict-PPT KDF distinguisher connecting the random-group-key KD KEM experiment to
`Encryption.kemIdealGame`: given `(n, d, u, _, key)`, samples `sk ← sampleSecretKeyNatProb F n d`
and `r ← F.sampleExp n d`, forms `pk = encodePublicKey F d (F.encode d u) sk` and
`ct = (r • g, r • u)`, and passes `(pk, (key, ct))` to `D n`. -/
@[expose] noncomputable def kdRandToKDF (D : Distinguisher) : F.KDFDistinguisher :=
  fun n d u _ key => do
    let sk ← sampleSecretKeyNatProb F n d
    let r ← F.sampleExp n d
    let pk := encodePublicKey F d (F.encode d u) sk
    let u₁ := F.smul (d, r, F.encode d (F.generator d))
    let u₂ := F.smul (d, r, F.encode d u)
    D n (Encryption.encKEMChallenge (pk, (key, encCiphertextWords ⟨u₁, u₂⟩)))

/-- `sampleSecretKeyNatProb` on a `DDHInput` is uniform strict PPT. -/
theorem isPPTOn_sampleSecretKeyNatProb_ddh :
    IsPPTOn F.encDDHInput encSecretKeyNat fun x =>
      sampleSecretKeyNatProb F x.secParam x.groupParameters := by
  realize_ppt [sampleSecretKeyNatProb]

/-- Word-level encoding of `publicKey (sk.toSecretKey d) u` from `DDHInput` and `SecretKeyNat`
is polynomial-time computable. -/
theorem computableInPolyTime_pk_of_ddh {γ : Type} {encIn : γ ↪ List Bool}
    {x : γ → F.DDHInput} {sk : γ → SecretKeyNat}
    (hx : ComputableInPolyTime x encIn F.encDDHInput)
    (hsk : ComputableInPolyTime sk encIn encSecretKeyNat) :
    ComputableInPolyTime
      (fun a => encPublicKeyWords (publicKey ((sk a).toSecretKey (x a).groupParameters)
        (x a).leftPublic).toWords)
      encIn encBits :=
  (by realize_ppt [encodePublicKey] : ComputableInPolyTime
    (fun a => encodePublicKey F (x a).groupParameters
      (F.encode (x a).groupParameters (x a).leftPublic) (sk a))
    encIn encBits).of_enc_eq fun a => (encodePublicKey_eq_encode F _ _ _).symm

/-- Word-level encoding of a `DDHInput` ciphertext pair `(rightPublic, candidateShared)` is
polynomial-time computable. -/
theorem computableInPolyTime_ct_of_ddh {γ : Type} {encIn : γ ↪ List Bool}
    {x : γ → F.DDHInput} (hx : ComputableInPolyTime x encIn F.encDDHInput) :
    ComputableInPolyTime
      (fun a => encCiphertextWords (⟨(x a).rightPublic, (x a).candidateShared⟩ :
        Ciphertext F (x a).groupParameters).toWords)
      encIn encBits := by
  realize_ppt [Ciphertext.toWords]

/-- Word-level encoding of `decaps (tagOfNat F tagNat d) (sk.toSecretKey d) ⟨u₁, u₂⟩` from
`DDHInput` and `SecretKeyNat` is polynomial-time computable. -/
theorem computableInPolyTime_key_of_ddh {γ : Type} {encIn : γ ↪ List Bool}
    {tagNat : F.Desc × List Bool × List Bool → ℕ}
    (htag : ComputableInPolyTime tagNat (encTagInput F) encNat)
    {x : γ → F.DDHInput} {sk : γ → SecretKeyNat}
    (hx : ComputableInPolyTime x encIn F.encDDHInput)
    (hsk : ComputableInPolyTime sk encIn encSecretKeyNat) :
    ComputableInPolyTime
      (fun a => F.encode (x a).groupParameters
        (decaps (tagOfNat F tagNat (x a).groupParameters)
          ((sk a).toSecretKey (x a).groupParameters)
          ⟨(x a).rightPublic, (x a).candidateShared⟩))
      encIn encBits :=
  (by realize_ppt : ComputableInPolyTime
    (fun a =>
      let t := tagNat ((x a).groupParameters,
        F.encode (x a).groupParameters (x a).rightPublic,
        F.encode (x a).groupParameters (x a).candidateShared)
      F.add ((x a).groupParameters,
        F.smul ((x a).groupParameters, (sk a).x₁ + t * (sk a).y₁,
          F.encode (x a).groupParameters (x a).rightPublic),
        F.smul ((x a).groupParameters, (sk a).x₂ + t * (sk a).y₂,
          F.encode (x a).groupParameters (x a).candidateShared)))
    encIn encBits).of_enc_eq fun a => by
    simp only [decaps, tagOfNat, SecretKeyNat.toSecretKey, projHash2,
      F.smul_encode, F.add_encode, Nat.cast_add, Nat.cast_mul]

/-- `kdCPAToDDH` is uniform strict PPT whenever `tagNat` is computable in polynomial time and `A` is
uniform strict PPT. -/
theorem isPPT_kdCPAToDDH {tagNat : F.Desc × List Bool × List Bool → ℕ}
    (htag : ComputableInPolyTime tagNat (encTagInput F) encNat)
    {A : ChallengeAdversary F} (hA : A.IsPPT) :
    (kdCPAToDDH F (tagOfNat F tagNat) A).IsPPT := by
  let g (x : F.DDHInput) (sk : SecretKeyNat) : ProbComp Bool :=
    A x.secParam x.groupParameters
      ⟨publicKey (sk.toSecretKey x.groupParameters) x.leftPublic,
        ⟨x.rightPublic, x.candidateShared⟩,
        decaps (tagOfNat F tagNat x.groupParameters) (sk.toSecretKey x.groupParameters)
          ⟨x.rightPublic, x.candidateShared⟩⟩
  have hstep : IsPPTOn (encProd F.encDDHInput encSecretKeyNat) encBool fun p => g p.1 p.2 := by
    have hx := ComputableInPolyTime.fst F.encDDHInput encSecretKeyNat
    have hsk := ComputableInPolyTime.snd F.encDDHInput encSecretKeyNat
    exact hA.preprocess (encChallengeInput_mk_polyTime F (by fun_prop) (by fun_prop)
      (computableInPolyTime_pk_of_ddh F hx hsk) (computableInPolyTime_ct_of_ddh F hx)
      (computableInPolyTime_key_of_ddh F htag hx hsk))
  exact ((isPPTOn_sampleSecretKeyNatProb_ddh F).bind_with (second := g) hstep).congr fun x => by
    simp only [kdCPAToDDH, sampleSecretKeyProb, g, pmf_norm]

/-- `kdCPAToDDHRand` is uniform strict PPT whenever `A` is uniform strict PPT. -/
theorem isPPT_kdCPAToDDHRand {A : ChallengeAdversary F} (hA : A.IsPPT) :
    (kdCPAToDDHRand F A).IsPPT := by
  let g₂ (p : F.DDHInput × SecretKeyNat) (ζ : ℕ) : ProbComp Bool :=
    A p.1.secParam p.1.groupParameters
      ⟨publicKey (p.2.toSecretKey p.1.groupParameters) p.1.leftPublic,
        ⟨p.1.rightPublic, p.1.candidateShared⟩,
        (ζ : ZMod (F.order p.1.groupParameters)) • F.generator p.1.groupParameters⟩
  let g₁ (x : F.DDHInput) (sk : SecretKeyNat) : ProbComp Bool := do
    let ζ ← F.sampleExp x.secParam x.groupParameters
    g₂ (x, sk) ζ
  have hζ : IsPPTOn (encProd F.encDDHInput encSecretKeyNat) encNat fun p =>
      F.sampleExp p.1.secParam p.1.groupParameters := by
    realize_ppt
  let encQ := encProd (encProd F.encDDHInput encSecretKeyNat) encNat
  have hstep : IsPPTOn encQ encBool fun q => g₂ q.1 q.2 := by
    have hx : ComputableInPolyTime (fun q : (F.DDHInput × SecretKeyNat) × ℕ => q.fst.fst)
        encQ F.encDDHInput :=
      (ComputableInPolyTime.fst F.encDDHInput encSecretKeyNat).comp
        (ComputableInPolyTime.fst (encProd F.encDDHInput encSecretKeyNat) encNat)
    have hsk : ComputableInPolyTime (fun q : (F.DDHInput × SecretKeyNat) × ℕ => q.fst.snd)
        encQ encSecretKeyNat :=
      (ComputableInPolyTime.snd F.encDDHInput encSecretKeyNat).comp
        (ComputableInPolyTime.fst (encProd F.encDDHInput encSecretKeyNat) encNat)
    have hsec : ComputableInPolyTime (fun q : (F.DDHInput × SecretKeyNat) × ℕ => q.fst.fst.secParam)
        encQ encUnary :=
      (by fun_prop : ComputableInPolyTime (fun x : F.DDHInput => x.secParam)
        F.encDDHInput encUnary).comp hx
    have hdesc : ComputableInPolyTime
        (fun q : (F.DDHInput × SecretKeyNat) × ℕ => q.fst.fst.groupParameters)
        encQ F.encDesc :=
      (by fun_prop : ComputableInPolyTime (fun x : F.DDHInput => x.groupParameters)
        F.encDDHInput F.encDesc).comp hx
    have hpk := computableInPolyTime_pk_of_ddh F hx hsk
    have hct := computableInPolyTime_ct_of_ddh F hx
    have hkey : ComputableInPolyTime
        (fun q : (F.DDHInput × SecretKeyNat) × ℕ =>
          F.encode q.fst.fst.groupParameters
            ((q.snd : ZMod (F.order q.fst.fst.groupParameters)) •
              F.generator q.fst.fst.groupParameters))
        encQ encBits :=
      (by realize_ppt : ComputableInPolyTime
        (fun q : (F.DDHInput × SecretKeyNat) × ℕ =>
          F.smul (q.fst.fst.groupParameters, q.snd,
            F.encode q.fst.fst.groupParameters (F.generator q.fst.fst.groupParameters)))
        encQ encBits).of_enc_eq fun q => (F.smul_encode _ _ _).symm
    exact hA.preprocess (encChallengeInput_mk_polyTime F hsec hdesc hpk hct hkey)
  have hinner : IsPPTOn (encProd F.encDDHInput encSecretKeyNat) encBool fun p => g₁ p.1 p.2 :=
    hζ.bind_with (second := g₂) hstep
  exact ((isPPTOn_sampleSecretKeyNatProb_ddh F).bind_with (second := g₁) hinner).congr fun x => by
    simp only [kdCPAToDDHRand, sampleSecretKeyProb, g₁, g₂, pmf_norm]

/-- `kdRandToKDF` is uniform strict PPT whenever `D` is uniform strict PPT. -/
theorem isPPT_kdRandToKDF {D : Distinguisher} (hD : IsPPT encBool D) :
    (kdRandToKDF F D).IsPPT := by
  realize_ppt [KDFDistinguisher.IsPPT, kdRandToKDF, sampleSecretKeyNatProb, encodePublicKey,
    Encryption.encKEMChallenge]

/-! ### Concrete CPA bounds and smoothness hop -/

variable {F}

private theorem encapsCt_publicKey_smul {d : F.Desc} (sk : SecretKey F d)
    (α β : ZMod (F.order d)) :
    encapsCt (publicKey sk (α • F.generator d)) β =
      ⟨β • F.generator d, (α * β) • F.generator d⟩ := by
  simp only [encapsCt, publicKey, smul_smul, mul_comm β α]

private theorem advantage_exactRand_le {d : F.Desc}
    (tagFn : F.Carrier d → F.Carrier d → ZMod (F.order d))
    (A : KEM.Challenge (PublicKey F d) (Ciphertext F d) (F.Carrier d) → ProbComp Bool) :
    Game.advantage
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
              (ProbComp.eval (sampleSecretKey F d)).bind fun sk =>
                ProbComp.eval (A ⟨publicKey sk (α • F.generator d),
                  ⟨β • F.generator d, γ • F.generator d⟩,
                  decaps tagFn sk ⟨β • F.generator d, γ • F.generator d⟩⟩))
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
              (ProbComp.eval (sampleSecretKey F d)).bind fun sk =>
                (PMF.uniformOfFintype (ZMod (F.order d))).bind fun ζ =>
                  ProbComp.eval (A ⟨publicKey sk (α • F.generator d),
                    ⟨β • F.generator d, γ • F.generator d⟩, ζ • F.generator d⟩)) ≤
      (F.order d : ℝ≥0)⁻¹ := by
  peel_binds α β
  refine (Game.advantage_uniform_bind_of_eq_of_ne (α * β)
    (fun γ => (ProbComp.eval (sampleSecretKey F d)).bind fun sk =>
      ProbComp.eval (A ⟨publicKey sk (α • F.generator d),
        ⟨β • F.generator d, γ • F.generator d⟩,
        decaps tagFn sk ⟨β • F.generator d, γ • F.generator d⟩⟩))
    (fun γ => (ProbComp.eval (sampleSecretKey F d)).bind fun sk =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun ζ =>
        ProbComp.eval (A ⟨publicKey sk (α • F.generator d),
          ⟨β • F.generator d, γ • F.generator d⟩, ζ • F.generator d⟩))
    fun γ hγ => ?_).trans_eq (one_div _)
  set ρ := tagFn (β • F.generator d) (γ • F.generator d)
  rw [eval_sampleSecretKey_bind_fiber α ρ, eval_sampleSecretKey_bind_fiber α 0]
  have hfiber (δ₁ δ₂ : ZMod (F.order d)) :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun ξ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₂ =>
          ProbComp.eval (A ⟨⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩,
            ⟨β • F.generator d, γ • F.generator d⟩,
            decaps tagFn (fiberKey α ρ δ₁ δ₂ ξ τ₂) ⟨β • F.generator d, γ • F.generator d⟩⟩)) =
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun ζ =>
          ProbComp.eval (A ⟨⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩,
            ⟨β • F.generator d, γ • F.generator d⟩, ζ • F.generator d⟩) := by
    trans (PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₂ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun ξ =>
        ProbComp.eval (A ⟨⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩,
          ⟨β • F.generator d, γ • F.generator d⟩,
          decaps tagFn (fiberKey α ρ δ₁ δ₂ ξ τ₂) ⟨β • F.generator d, γ • F.generator d⟩⟩)
    · pmf_swap
    · have hinner (τ₂ : ZMod (F.order d)) :
          ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun ξ =>
            ProbComp.eval (A ⟨⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩,
              ⟨β • F.generator d, γ • F.generator d⟩,
              decaps tagFn (fiberKey α ρ δ₁ δ₂ ξ τ₂) ⟨β • F.generator d, γ • F.generator d⟩⟩)) =
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun ζ =>
              ProbComp.eval (A ⟨⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩,
                ⟨β • F.generator d, γ • F.generator d⟩, ζ • F.generator d⟩) :=
        uniform_decaps_fiberKey_of_ne tagFn hγ δ₁ δ₂ τ₂ fun k =>
          ProbComp.eval (A ⟨⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩,
            ⟨β • F.generator d, γ • F.generator d⟩, k⟩)
      simp only [hinner, PMF.bind_const]
  simp only [publicKey_fiberKey, PMF.bind_const, hfiber]

private theorem advantage_ddhRandom_kdCPAToDDH_rand_le
    (tagFn : ∀ d : F.Desc, F.Carrier d → F.Carrier d → ZMod (F.order d))
    (A : ChallengeAdversary F) (n : ℕ) (d : F.Desc) :
    Game.advantage
        (ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d) (kdCPAToDDH F tagFn A n d)))
        (ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d) (kdCPAToDDHRand F A n d)))
      ≤ (F.order d : ℝ≥0)⁻¹ + 9 / 2 ^ n := by
  let u := PMF.uniformOfFintype (ZMod (F.order d))
  let g₁ : Game := u.bind fun α => u.bind fun β => u.bind fun γ =>
    (ProbComp.eval (sampleSecretKey F d)).bind fun sk =>
      ProbComp.eval (A n d ⟨publicKey sk (α • F.generator d),
        ⟨β • F.generator d, γ • F.generator d⟩,
        decaps (tagFn d) sk ⟨β • F.generator d, γ • F.generator d⟩⟩)
  let g₂ : Game := u.bind fun α => u.bind fun β => u.bind fun γ =>
    (ProbComp.eval (sampleSecretKey F d)).bind fun sk =>
      u.bind fun ζ => ProbComp.eval (A n d ⟨publicKey sk (α • F.generator d),
        ⟨β • F.generator d, γ • F.generator d⟩, ζ • F.generator d⟩)
  have h₁ : Game.advantage
      (ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d) (kdCPAToDDH F tagFn A n d)))
      g₁ ≤ 4 / 2 ^ n := by
    simp only [ddhRandomExperiment, kdCPAToDDH, ProbComp.eval_bind, ProbComp.eval_uniform, g₁, u]
    peel_binds α β γ
    exact advantage_bind_sampleSecretKeyProb_le F n d fun sk =>
      ProbComp.eval (A n d ⟨publicKey sk (α • F.generator d),
        ⟨β • F.generator d, γ • F.generator d⟩,
        decaps (tagFn d) sk ⟨β • F.generator d, γ • F.generator d⟩⟩)
  have h₃ : Game.advantage g₂
      (ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d) (kdCPAToDDHRand F A n d))) ≤
      5 / 2 ^ n := by
    rw [Game.advantage_comm]
    simp only [ddhRandomExperiment, kdCPAToDDHRand, ProbComp.eval_bind, ProbComp.eval_uniform,
      g₂, u]
    peel_binds α β γ
    exact advantage_bind_sampleSecretKeyProb_key_le F n d fun sk ζ =>
      ProbComp.eval (A n d ⟨publicKey sk (α • F.generator d),
        ⟨β • F.generator d, γ • F.generator d⟩, ζ • F.generator d⟩)
  game_trans [g₁, g₂] using [h₁, advantage_exactRand_le (tagFn d) (A n d), h₃]

/-- Concrete fixed-group CPA-to-DDH bound for the typed raw group-key KD KEM `kdKEM`, using the
certified uniform strict-PPT reductions `kdCPAToDDH` and `kdCPAToDDHRand` at `sampleExp` precision
`n`: the advantage of `A n d` in `kdKEM.cpaExperiment` is bounded by the DDH advantages of
`kdCPAToDDH` and `kdCPAToDDHRand` plus `1 / q + 18 / 2 ^ n`. -/
theorem advantage_kdKEM_cpaExperiment_le
    (tagFn : ∀ d : F.Desc, F.Carrier d → F.Carrier d → ZMod (F.order d))
    (A : ChallengeAdversary F) (n : ℕ) (d : F.Desc) :
    Experiment.advantage
        ((kdKEM F d (tagFn d)).cpaExperiment
          ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d))) (A n d) false)
        ((kdKEM F d (tagFn d)).cpaExperiment
          ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d))) (A n d) true)
      ≤ ddhAdvantage (F.order d) (F.generator d) (kdCPAToDDH F tagFn A n d) +
          ddhAdvantage (F.order d) (F.generator d) (kdCPAToDDHRand F A n d) +
          (F.order d : ℝ≥0)⁻¹ + 18 / 2 ^ n := by
  let u := PMF.uniformOfFintype (ZMod (F.order d))
  have hL : Game.advantage
      (ProbComp.eval ((kdKEM F d (tagFn d)).cpaExperiment
        ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d))) (A n d) false))
      (ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d) (kdCPAToDDH F tagFn A n d)))
      ≤ 4 / 2 ^ n := by
    let exactL : Game := u.bind fun α => u.bind fun β =>
      (ProbComp.eval (sampleSecretKey F d)).bind fun sk =>
        ProbComp.eval (A n d ⟨publicKey sk (α • F.generator d),
          ⟨β • F.generator d, (α * β) • F.generator d⟩,
          decaps (tagFn d) sk ⟨β • F.generator d, (α * β) • F.generator d⟩⟩)
    have hEqL : ProbComp.eval ((kdKEM F d (tagFn d)).cpaExperiment
        ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d)))
        (A n d) false) = exactL := by
      simp only [KEM.cpaExperiment, kdKEM, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_uniform,
        pmf_norm, exactL, u]
      pmf_swap with α β sk
      rw [← decaps_encaps (tagFn d) sk (α • F.generator d) β, encapsCt_publicKey_smul]
    rw [hEqL, Game.advantage_comm]
    simp only [ddhRealExperiment, kdCPAToDDH, ProbComp.eval_bind, ProbComp.eval_uniform, exactL, u]
    peel_binds α β
    exact advantage_bind_sampleSecretKeyProb_le F n d fun sk =>
      ProbComp.eval (A n d ⟨publicKey sk (α • F.generator d),
        ⟨β • F.generator d, (α * β) • F.generator d⟩,
        decaps (tagFn d) sk ⟨β • F.generator d, (α * β) • F.generator d⟩⟩)
  have hR : Game.advantage
      (ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d) (kdCPAToDDHRand F A n d)))
      (ProbComp.eval ((kdKEM F d (tagFn d)).cpaExperiment
        ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d))) (A n d) true))
      ≤ 5 / 2 ^ n := by
    let exactR : Game := u.bind fun α => u.bind fun β =>
      (ProbComp.eval (sampleSecretKey F d)).bind fun sk =>
        u.bind fun ζ => ProbComp.eval (A n d ⟨publicKey sk (α • F.generator d),
          ⟨β • F.generator d, (α * β) • F.generator d⟩, ζ • F.generator d⟩)
    have hEqR : ProbComp.eval ((kdKEM F d (tagFn d)).cpaExperiment
        ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d)))
        (A n d) true) = exactR := by
      simp only [KEM.cpaExperiment, kdKEM, ↓reduceIte, ProbComp.eval_uniform, pmf_norm, exactR, u]
      pmf_swap with α sk r ζ
      rw [encapsCt_publicKey_smul]
    rw [hEqR]
    simp only [ddhRealExperiment, kdCPAToDDHRand, ProbComp.eval_bind, ProbComp.eval_uniform,
      exactR, u]
    peel_binds α β
    exact advantage_bind_sampleSecretKeyProb_key_le F n d fun sk ζ =>
      ProbComp.eval (A n d ⟨publicKey sk (α • F.generator d),
        ⟨β • F.generator d, (α * β) • F.generator d⟩, ζ • F.generator d⟩)
  rw [Experiment.advantage]
  dsimp only [ddhAdvantage]
  game_trans
    [ ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d) (kdCPAToDDH F tagFn A n d))
    , ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d) (kdCPAToDDH F tagFn A n d))
    , ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d) (kdCPAToDDHRand F A n d))
    , ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d) (kdCPAToDDHRand F A n d)) ]
    using [hL, le_rfl, advantage_ddhRandom_kdCPAToDDH_rand_le tagFn A n d, le_rfl, hR]

/-! ### Word-level strict-PPT KEM games and asymptotic IND-CPA steps -/

variable (F)

/-- Ideal raw-group-key KEM experiment for `(kdKeyGenProb F d, kdEncapsProb F tagNat extract d)`:
replaces the encapsulated key `extract (d n, v)` with `extract (d n, encode (ζ • g))` for an
independent approximate uniform exponent `ζ ← F.sampleExp n (d n)`. -/
@[expose] noncomputable def kdRawIdealGame (tagNat : F.Desc × List Bool × List Bool → ℕ)
    (extract : F.Desc × List Bool → List Bool) (d : ℕ → F.Desc)
    (D : Distinguisher) (n : ℕ) : ProbComp Bool := do
  let keys ← kdKeyGenProb F d n
  let encapsulated ← kdEncapsProb F tagNat extract d n keys.1
  let ζ ← F.sampleExp n (d n)
  D n (Encryption.encKEMChallenge
    (keys.1, (extract (d n, F.smul (d n, ζ, F.encode (d n) (F.generator (d n)))), encapsulated.2)))

private theorem advantage_eval_kdKemReal_ddhReal_le
    (tagNat : F.Desc × List Bool × List Bool → ℕ)
    (extract : F.Desc × List Bool → List Bool) (d : ℕ → F.Desc)
    (D : Distinguisher) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb F d)
        (kdEncapsProb F tagNat extract d) D n))
      (F.ddhRealGame (fun m => PMF.pure (d m))
        (kdCPAToDDH F (tagOfNat F tagNat) (wordToChallengeAdv F extract D)) n) ≤
      2 / 2 ^ n := by
  let k (α β : ZMod (F.order (d n))) : Game :=
    (ProbComp.eval (sampleSecretKeyProb F n (d n))).bind fun sk =>
      ProbComp.eval (wordToChallengeAdv F extract D n (d n)
        ⟨publicKey sk (α • F.generator (d n)),
          ⟨β • F.generator (d n), (α * β) • F.generator (d n)⟩,
          decaps (tagOfNat F tagNat (d n)) sk
            ⟨β • F.generator (d n), (α * β) • F.generator (d n)⟩⟩)
  refine le_of_eq_of_le (congrArg₂ Game.advantage ?_ ?_)
    (F.advantage_bind_sampleExp_pair_le n (d n) k)
  · simp only [Encryption.kemRealGame, Encryption.kemRealGameWith, kdKeyGenProb, kdEncapsProb,
      k, sampleSecretKeyProb, wordToChallengeAdv, pmf_norm]
    pmf_swap with α r sk
    simp only [F.smul_encode, encodePublicKey_eq_encode, decPublicKeyWords.decode_enc,
      PublicKey.toWords, F.add_encode, smul_smul, mul_comm (r : ZMod (F.order (d n))),
      Ciphertext.toWords, publicKey]
    have hkey := (decaps_encaps (tagOfNat F tagNat (d n)) (sk.toSecretKey (d n))
      ((α : ZMod (F.order (d n))) • F.generator (d n)) (r : ZMod (F.order (d n)))).symm
    simp only [encapsCt, encapsKey, publicKey, smul_smul, mul_comm (r : ZMod (F.order (d n))),
      tagOfNat] at hkey
    rw [hkey]
  · simp only [PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup, eval_ddhRealExperiment,
      kdCPAToDDH, PMF.pure_bind, ProbComp.eval_bind, k]

private theorem advantage_ddhReal_eval_kdRawIdeal_le
    (tagNat : F.Desc × List Bool × List Bool → ℕ)
    (extract : F.Desc × List Bool → List Bool) (d : ℕ → F.Desc)
    (D : Distinguisher) (n : ℕ) :
    Game.advantage
      (F.ddhRealGame (fun m => PMF.pure (d m))
        (kdCPAToDDHRand F (wordToChallengeAdv F extract D)) n)
      (ProbComp.eval (kdRawIdealGame F tagNat extract d D n)) ≤
      2 / 2 ^ n := by
  let k (α β : ZMod (F.order (d n))) : Game :=
    (ProbComp.eval (sampleSecretKeyProb F n (d n))).bind fun sk =>
      (ProbComp.eval (F.sampleExp n (d n))).bind fun ζ =>
        ProbComp.eval (wordToChallengeAdv F extract D n (d n)
          ⟨publicKey sk (α • F.generator (d n)),
            ⟨β • F.generator (d n), (α * β) • F.generator (d n)⟩,
            (ζ : ZMod (F.order (d n))) • F.generator (d n)⟩)
  rw [Game.advantage_comm]
  refine le_of_eq_of_le (congrArg₂ Game.advantage ?_ ?_)
    (F.advantage_bind_sampleExp_pair_le n (d n) k)
  · simp only [kdRawIdealGame, kdKeyGenProb, kdEncapsProb, sampleSecretKeyProb, wordToChallengeAdv,
      k, pmf_norm]
    pmf_swap with α r sk ζ
    simp only [F.smul_encode, encodePublicKey_eq_encode, decPublicKeyWords.decode_enc,
      PublicKey.toWords, Ciphertext.toWords, publicKey, smul_smul,
      mul_comm (r : ZMod (F.order (d n)))]
  · simp only [PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup, eval_ddhRealExperiment,
      kdCPAToDDHRand, PMF.pure_bind, ProbComp.eval_bind, k]

/-- Concrete word-level IND-CPA bound for `(kdKeyGenProb F d, kdEncapsProb F tagNat extract d)`
against `kdRawIdealGame`, losing at most `(F.order (d n))⁻¹ + 13 / 2 ^ n` beyond the two certified
DDH reductions `kdCPAToDDH` and `kdCPAToDDHRand`. -/
theorem advantage_kdRawEncapsProb_le (tagNat : F.Desc × List Bool × List Bool → ℕ)
    (extract : F.Desc × List Bool → List Bool) (d : ℕ → F.Desc)
    (D : Distinguisher) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb F d)
          (kdEncapsProb F tagNat extract d) D n))
        (ProbComp.eval (kdRawIdealGame F tagNat extract d D n)) ≤
      Game.advantage
        (F.ddhRealGame (fun m => PMF.pure (d m))
          (kdCPAToDDH F (tagOfNat F tagNat) (wordToChallengeAdv F extract D)) n)
        (F.ddhRandomGame (fun m => PMF.pure (d m))
          (kdCPAToDDH F (tagOfNat F tagNat) (wordToChallengeAdv F extract D)) n) +
      Game.advantage
        (F.ddhRealGame (fun m => PMF.pure (d m))
          (kdCPAToDDHRand F (wordToChallengeAdv F extract D)) n)
        (F.ddhRandomGame (fun m => PMF.pure (d m))
          (kdCPAToDDHRand F (wordToChallengeAdv F extract D)) n) +
      (F.order (d n) : ℝ≥0)⁻¹ + 13 / 2 ^ n := by
  have hmid : Game.advantage
      (F.ddhRandomGame (fun m => PMF.pure (d m))
        (kdCPAToDDH F (tagOfNat F tagNat) (wordToChallengeAdv F extract D)) n)
      (F.ddhRandomGame (fun m => PMF.pure (d m))
        (kdCPAToDDHRand F (wordToChallengeAdv F extract D)) n) ≤
      (F.order (d n) : ℝ≥0)⁻¹ + 9 / 2 ^ n := by
    simp only [PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup, PMF.pure_bind]
    exact advantage_ddhRandom_kdCPAToDDH_rand_le (tagOfNat F tagNat)
      (wordToChallengeAdv F extract D) n (d n)
  game_trans
    [ F.ddhRealGame (fun m => PMF.pure (d m))
        (kdCPAToDDH F (tagOfNat F tagNat) (wordToChallengeAdv F extract D)) n
    , F.ddhRandomGame (fun m => PMF.pure (d m))
        (kdCPAToDDH F (tagOfNat F tagNat) (wordToChallengeAdv F extract D)) n
    , F.ddhRandomGame (fun m => PMF.pure (d m))
        (kdCPAToDDHRand F (wordToChallengeAdv F extract D)) n
    , F.ddhRealGame (fun m => PMF.pure (d m))
        (kdCPAToDDHRand F (wordToChallengeAdv F extract D)) n ]
    using [advantage_eval_kdKemReal_ddhReal_le F tagNat extract d D n, le_rfl, hmid, le_rfl,
      advantage_ddhReal_eval_kdRawIdeal_le F tagNat extract d D n]

private theorem advantage_eval_kdRawIdeal_kdfReal_le
    (tagNat : F.Desc × List Bool × List Bool → ℕ)
    (H : F.Desc × List Bool → List Bool) (d : ℕ → F.Desc)
    (D : Distinguisher) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (kdRawIdealGame F tagNat H d D n))
      (F.kdfRealGame (fun m => PMF.pure (d m)) H (kdRandToKDF F D) n) ≤
      2 / 2 ^ n := by
  let k (α ζ : ZMod (F.order (d n))) : Game :=
    (ProbComp.eval (sampleSecretKeyNatProb F n (d n))).bind fun sk =>
      (ProbComp.eval (F.sampleExp n (d n))).bind fun r =>
        ProbComp.eval (D n (Encryption.encKEMChallenge
          (encodePublicKey F (d n) (F.encode (d n) (α • F.generator (d n))) sk,
            (H (d n, F.encode (d n) (ζ • F.generator (d n))),
              encCiphertextWords ⟨F.smul (d n, r, F.encode (d n) (F.generator (d n))),
                F.smul (d n, r, F.encode (d n) (α • F.generator (d n)))⟩))))
  refine le_of_eq_of_le (congrArg₂ Game.advantage ?_ ?_)
    (F.advantage_bind_sampleExp_pair_le n (d n) k)
  · simp only [kdRawIdealGame, kdKeyGenProb, kdEncapsProb, k, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun α => ?_)
    conv_lhs =>
      enter [2, sk]
      rw [PMF.bind_comm]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun ζ =>
      congrArg (PMF.bind _) (funext fun sk =>
        congrArg (PMF.bind _) (funext fun r => ?_)))
    simp only [F.smul_encode, encodePublicKey_eq_encode, decPublicKeyWords.decode_enc,
      PublicKey.toWords, publicKey]
  · simp only [PrimeOrderGroupFamily.kdfRealGame, kdRandToKDF, PMF.monad_bind_eq_bind,
      PMF.pure_bind, PMF.bind_const, ProbComp.eval_bind, k]

private theorem advantage_kdfIdeal_eval_kemIdeal_le (keyLen : ℕ → ℕ)
    (tagNat : F.Desc × List Bool × List Bool → ℕ)
    (H : F.Desc × List Bool → List Bool) (d : ℕ → F.Desc)
    (D : Distinguisher) (n : ℕ) :
    Game.advantage
      (F.kdfIdealGame (fun m => PMF.pure (d m)) keyLen (kdRandToKDF F D) n)
      (ProbComp.eval (Encryption.kemIdealGame keyLen (kdKeyGenProb F d)
        (kdEncapsProb F tagNat H d) D n)) ≤
      1 / 2 ^ n := by
  let k (α : ZMod (F.order (d n))) : Game :=
    (Cslib.BitString.uniformList (keyLen n)).bind fun pad =>
      (ProbComp.eval (sampleSecretKeyNatProb F n (d n))).bind fun sk =>
        (ProbComp.eval (F.sampleExp n (d n))).bind fun r =>
          ProbComp.eval (D n (Encryption.encKEMChallenge
            (encodePublicKey F (d n) (F.encode (d n) (α • F.generator (d n))) sk,
              (pad, encCiphertextWords ⟨F.smul (d n, r, F.encode (d n) (F.generator (d n))),
                F.smul (d n, r, F.encode (d n) (α • F.generator (d n)))⟩))))
  rw [Game.advantage_comm]
  refine le_of_eq_of_le (congrArg₂ Game.advantage ?_ ?_)
    (F.advantage_bind_sampleExp_le n (d n) k)
  · simp only [Encryption.kemIdealGame, Encryption.kemIdealGameWith, Encryption.kemRealGameWith,
      kdKeyGenProb, kdEncapsProb, Cslib.BitString.eval_sampleList, k, pmf_norm]
    pmf_swap with α pad sk r
    simp only [F.smul_encode, encodePublicKey_eq_encode, decPublicKeyWords.decode_enc,
      PublicKey.toWords, publicKey]
  · simp only [PrimeOrderGroupFamily.kdfIdealGame, kdRandToKDF, PMF.monad_bind_eq_bind,
      PMF.pure_bind, PMF.bind_const, ProbComp.eval_bind, k]

/-- Concrete `Encryption.KEMINDCPA` advantage bound for `(kdKeyGenProb F d,
kdEncapsProb F tagNat H d)` via the certified reductions `kdCPAToDDH`, `kdCPAToDDHRand`, and
`kdRandToKDF`, with statistical error `(F.order (d n))⁻¹ + 16 / 2 ^ n`. -/
theorem advantage_kemGame_kdEncapsProb_le (keyLen : ℕ → ℕ)
    (tagNat : F.Desc × List Bool × List Bool → ℕ)
    (H : F.Desc × List Bool → List Bool) (d : ℕ → F.Desc)
    (D : Distinguisher) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb F d)
          (kdEncapsProb F tagNat H d) D n))
        (ProbComp.eval (Encryption.kemIdealGame keyLen (kdKeyGenProb F d)
          (kdEncapsProb F tagNat H d) D n)) ≤
      Game.advantage
        (F.ddhRealGame (fun m => PMF.pure (d m))
          (kdCPAToDDH F (tagOfNat F tagNat) (wordToChallengeAdv F H D)) n)
        (F.ddhRandomGame (fun m => PMF.pure (d m))
          (kdCPAToDDH F (tagOfNat F tagNat) (wordToChallengeAdv F H D)) n) +
      Game.advantage
        (F.ddhRealGame (fun m => PMF.pure (d m))
          (kdCPAToDDHRand F (wordToChallengeAdv F H D)) n)
        (F.ddhRandomGame (fun m => PMF.pure (d m))
          (kdCPAToDDHRand F (wordToChallengeAdv F H D)) n) +
      Game.advantage
        (F.kdfRealGame (fun m => PMF.pure (d m)) H (kdRandToKDF F D) n)
        (F.kdfIdealGame (fun m => PMF.pure (d m)) keyLen (kdRandToKDF F D) n) +
      (F.order (d n) : ℝ≥0)⁻¹ + 16 / 2 ^ n := by
  game_trans
    [ ProbComp.eval (kdRawIdealGame F tagNat H d D n)
    , F.kdfRealGame (fun m => PMF.pure (d m)) H (kdRandToKDF F D) n
    , F.kdfIdealGame (fun m => PMF.pure (d m)) keyLen (kdRandToKDF F D) n ]
    using [advantage_kdRawEncapsProb_le F tagNat H d D n,
      advantage_eval_kdRawIdeal_kdfReal_le F tagNat H d D n, le_rfl,
      advantage_kdfIdeal_eval_kemIdeal_le F keyLen tagNat H d D n]

variable {F}

/-- Unregistered IND-CPA step toward Kurosawa–Desmedt (`[KurosawaDesmedt2004]`, primary-source
locator not verified; not IND-CCA2): over a deterministic group schedule `d : ℕ → F.Desc`, the
strict-PPT raw group-key KEM `(kdKeyGenProb F d, kdEncapsProb F tagNat Prod.snd d)` is IND-CPA
indistinguishable from `kdRawIdealGame` under `F.DDH (fun n => PMF.pure (d n))` (which implies
negligible `(F.order (d n))⁻¹` via `DDH.negligible_inv_order`).

Deviations from full `[KurosawaDesmedt2004]`: IND-CPA only (no decapsulation oracle or authenticated
DEM), single base distribution `u = α • g` over all of `ZMod q`, fixed external `tagNat`, and raw
group-element keys (see `DDH.kemINDCPA_kdEncapsProb` for KDF-derived bit-string keys). -/
theorem DDH.kdRawKEM_indcpa {F : PrimeOrderGroupFamily}
    {tagNat : F.Desc × List Bool × List Bool → ℕ} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (htag : ComputableInPolyTime tagNat (encTagInput F) encNat) :
    ∀ D : Distinguisher, IsPPT encBool D →
      Negligible fun n =>
        Game.advantage
          (ProbComp.eval (Encryption.kemRealGame (kdKeyGenProb F d)
            (kdEncapsProb F tagNat Prod.snd d) D n))
          (ProbComp.eval (kdRawIdealGame F tagNat Prod.snd d D n)) := by
  intro D hD
  have hA : (wordToChallengeAdv F Prod.snd D).IsPPT :=
    isPPT_wordToChallengeAdv F (ComputableInPolyTime.snd F.encDesc encBits) hD
  have hddh₁ := hDDH _ (isPPT_kdCPAToDDH F htag hA)
  have hddh₂ := hDDH _ (isPPT_kdCPAToDDHRand F hA)
  have hord := hDDH.negligible_inv_order
  negligible using advantage_kdRawEncapsProb_le F tagNat Prod.snd d D

/-- Unregistered `Encryption.KEMINDCPA` step toward Kurosawa–Desmedt (`[KurosawaDesmedt2004]`,
primary-source locator not verified; not IND-CCA2): over a deterministic group schedule
`d : ℕ → F.Desc`, the strict-PPT KDF-derived KEM `(kdKeyGenProb F d, kdEncapsProb F tagNat H d)`
satisfies `Encryption.KEMINDCPA keyLen` under `F.DDH (fun n => PMF.pure (d n))` and
`F.SecureKDF (fun n => PMF.pure (d n)) H keyLen`.

Deviations from full `[KurosawaDesmedt2004]`: IND-CPA only (no adaptive decapsulation oracle or
authenticated DEM), single base distribution `u = α • g` over all of `ZMod q` (allowing `u = 0` or
`u = g` with probability `≈ 1 / q`), and fixed external `tagNat` without a random TCR hash key
index. -/
theorem DDH.kemINDCPA_kdEncapsProb {F : PrimeOrderGroupFamily} {keyLen : ℕ → ℕ}
    {tagNat : F.Desc × List Bool × List Bool → ℕ}
    {H : F.Desc × List Bool → List Bool} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hKDF : F.SecureKDF (fun n => PMF.pure (d n)) H keyLen)
    (htag : ComputableInPolyTime tagNat (encTagInput F) encNat)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits) :
    Encryption.KEMINDCPA keyLen (kdKeyGenProb F d) (kdEncapsProb F tagNat H d) := by
  intro D hD
  have hA : (wordToChallengeAdv F H D).IsPPT := isPPT_wordToChallengeAdv F hH hD
  have hddh₁ := hDDH _ (isPPT_kdCPAToDDH F htag hA)
  have hddh₂ := hDDH _ (isPPT_kdCPAToDDHRand F hA)
  have hkdf := hKDF _ (isPPT_kdRandToKDF F hD)
  have hord := hDDH.negligible_inv_order
  negligible using advantage_kemGame_kdEncapsProb_le F keyLen tagNat H d D

/-! ### Checked codec boundary witnesses -/

/-- Round-trip boundary checks for the `dec_structure` secret-key, public-key, and ciphertext
codecs, including empty words and zero exponents. -/
private example :
    decSecretKeyNat.decode (encSecretKeyNat ⟨0, 1, 2, 3⟩) = ⟨0, 1, 2, 3⟩ ∧
    decPublicKeyWords.decode (encPublicKeyWords ⟨[], [true], [false, true]⟩) =
      ⟨[], [true], [false, true]⟩ ∧
    decCiphertextWords.decode (encCiphertextWords ⟨[true, false], []⟩) = ⟨[true, false], []⟩ :=
  ⟨decSecretKeyNat.decode_enc _, decPublicKeyWords.decode_enc _, decCiphertextWords.decode_enc _⟩

end Cslib.Crypto.KurosawaDesmedt
