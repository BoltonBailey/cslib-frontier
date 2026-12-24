/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Decrypt
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Smudging

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Key Ring-LWE FHE: Extension, Relinearization, and Partial Decryption

Defines and analyzes `n`-party multi-key Ring-LWE homomorphic encryption over
`Negacyclic (ZMod q) d` for parties holding independent secret keys
`s : Fin n → Negacyclic (ZMod q) d`, unified over a noise scale `η : ℕ` (`η = 1` for BFV/CKKS,
`η = t` for BGV). Background: multi-key and threshold FHE decryption via noise smudging
[AsharovJainLopezAltTromerVaikuntanathanWichs2012,
BonehGennaroGoldfederJainKimRasmussenSahai2018], leveled BGV [BrakerskiGentryVaikuntanathan2014],
and scale-invariant BFV [FanVercauteren2012].

## Scope

* Deterministic worst-case `ℓ_∞` bounds unified over `η : ℕ` (`η = 1` for BFV/CKKS, `η = t` for
  BGV). Non-interactive CRS-based relinearization (`MKRelinKey`, `IsMKRelinKey`, `mkRelin`) lets
  each party generate its relinearization key independently from shared CRS vectors `(a, a')` and
  supports arbitrary `n` without pre-setup interaction.
* Ciphertext multiplication is stated for BGV (`bgvMul`, `bgvMul_phase_and_noise_le`). BFV rescaled
  multi-key tensor multiplication, modulus switching, RNS representations, computational RLWE or
  IND-CPA security, and simulation for two or more honest parties are outside scope; unconditional
  statistical simulation (`mkPartialReal`, `mkPartialSim`, `mkPartial_closeTo_singleHonest`) covers
  `n - 1` corrupt parties (one honest party `h`).
* Contrast with related library modules:
  - `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Decrypt` and `Simulation` treat a single
    shared secret `∑ i, s_i` with single-mask ciphertexts and additive `n`-of-`n` or replicated
    setup, whereas here each party keeps an independent secret key and ciphertexts carry one mask
    per party.
  - `CslibFrontier.Crypto.Computational.RLWE.Tensor` provides single-key `QuadCiphertext` and
    `relin`.
* No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.MKCiphertext`, `Cslib.Crypto.RLWE.MultiKey.MKCiphertext.phase`,
  `Cslib.Crypto.RLWE.MultiKey.MKCiphertext.add`,
  `Cslib.Crypto.RLWE.MultiKey.MKCiphertext.mulConst`,
  `Cslib.Crypto.RLWE.MultiKey.MKCiphertext.ofSingle`,
  `Cslib.Crypto.RLWE.MultiKey.MKCiphertext.expand`: `n`-party RLWE ciphertext, decryption phase,
  homomorphic addition, plaintext-polynomial scaling, single-key lifting, and party-set expansion.
* `Cslib.Crypto.RLWE.MultiKey.MKQuadCiphertext`,
  `Cslib.Crypto.RLWE.MultiKey.MKQuadCiphertext.phase`, `Cslib.Crypto.RLWE.MultiKey.tensorMul`,
  `Cslib.Crypto.RLWE.MultiKey.tensorMulImpl`: quadratic multi-key ciphertext, its phase, tensor
  product, and materialized `Vector`-backed `@[csimp]` compiler implementation.
* `Cslib.Crypto.RLWE.MultiKey.MKRelinKey`, `Cslib.Crypto.RLWE.MultiKey.IsMKRelinKey`,
  `Cslib.Crypto.RLWE.MultiKey.mkRelin`, `Cslib.Crypto.RLWE.MultiKey.mkRelinImpl`,
  `Cslib.Crypto.RLWE.MultiKey.mkRelinNoiseBound`, `Cslib.Crypto.RLWE.MultiKey.bgvMul`,
  `Cslib.Crypto.RLWE.MultiKey.bgvMulImpl`: non-interactive CRS-based relinearization key and its
  `IsKSK`-based validity predicate, relinearization, its `ℓ_∞` noise bound, BGV multiplication,
  and their materialized `Vector`-backed `@[csimp]` compiler implementations.
* `Cslib.Crypto.RLWE.MultiKey.mkPartial`, `Cslib.Crypto.RLWE.MultiKey.mkCombine`,
  `Cslib.Crypto.RLWE.MultiKey.bfvDecrypt`, `Cslib.Crypto.RLWE.MultiKey.bgvDecrypt`,
  `Cslib.Crypto.RLWE.MultiKey.mkPartialReal`, `Cslib.Crypto.RLWE.MultiKey.mkPartialSim`: 1-round
  smudged partial decryption, combination, BFV/BGV final decryption, and real/simulated single
  honest-party transcript distributions.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.MKCiphertext.phase_add`,
  `Cslib.Crypto.RLWE.MultiKey.MKCiphertext.phase_mulConst`,
  `Cslib.Crypto.RLWE.MultiKey.MKCiphertext.phase_ofSingle`,
  `Cslib.Crypto.RLWE.MultiKey.MKCiphertext.phase_expand`,
  `Cslib.Crypto.RLWE.MultiKey.phase_tensorMul`: exact phase identities for addition, constant
  multiplication, single-key lifting, expansion, and tensor product.
* `Cslib.Crypto.RLWE.MultiKey.mkRelin_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.MultiKey.bgvMul_phase_and_noise_le`: phase and `ℓ_∞` noise bounds for
  multi-key relinearization and BGV multiplication under `q ≤ 2 ^ (ℓ * b)`.
* `Cslib.Crypto.RLWE.MultiKey.mkCombine_eq`, `Cslib.Crypto.RLWE.MultiKey.bfvDecrypt_correct`,
  `Cslib.Crypto.RLWE.MultiKey.bgvDecrypt_correct`,
  `Cslib.Crypto.RLWE.MultiKey.mkPartial_closeTo_singleHonest`: combined phase identity, BFV and BGV
  partial-decryption correctness, and unconditional single-honest-party smudging simulation bound.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), 2014, pp. 1–36.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto.RLWE Cslib.Probability
open scoped Matrix NNReal

/-! ### 1. Multi-Key Ciphertexts and Embedding -/

/-- An `n`-party multi-key RLWE ciphertext over `Negacyclic (ZMod q) d`, storing one mask
polynomial per party together with a shared body polynomial. -/
@[ext]
structure MKCiphertext (n d q : ℕ) where
  /-- Per-party mask polynomials `a_i ∈ Negacyclic (ZMod q) d`. -/
  masks : Fin n → Negacyclic (ZMod q) d
  /-- The shared ciphertext body `b ∈ Negacyclic (ZMod q) d`. -/
  body : Negacyclic (ZMod q) d

namespace MKCiphertext

/-- Decryption phase `ct.body - ∑ i, ct.masks i * s i` under independent secrets `s`. -/
@[expose] def phase {n d q : ℕ} (s : Fin n → Negacyclic (ZMod q) d) (ct : MKCiphertext n d q) :
    Negacyclic (ZMod q) d :=
  ct.body - ∑ i, ct.masks i * s i

/-- Componentwise homomorphic addition of two `n`-party multi-key ciphertexts. -/
@[expose] def add {n d q : ℕ} (ct₁ ct₂ : MKCiphertext n d q) : MKCiphertext n d q where
  masks := fun i => ct₁.masks i + ct₂.masks i
  body := ct₁.body + ct₂.body

/-- Componentwise multiplication of a multi-key ciphertext by a ring polynomial `c`. -/
@[expose] def mulConst {n d q : ℕ} (c : Negacyclic (ZMod q) d) (ct : MKCiphertext n d q) :
    MKCiphertext n d q where
  masks := fun i => c * ct.masks i
  body := c * ct.body

/-- Lift a single-key `Ciphertext` under party `i` to an `n`-party `MKCiphertext` by placing its
mask at slot `i` and `0` elsewhere. -/
@[expose] def ofSingle {n d q : ℕ} (i : Fin n) (ct : Ciphertext d q) : MKCiphertext n d q where
  masks := Pi.single i ct.mask
  body := ct.body

/-- Expand an `m`-party `MKCiphertext` to `n` parties along an injective map `f : Fin m ↪ Fin n`,
placing `ct.masks j` at `f j` and `0` outside the range of `f`. -/
@[expose] def expand {m n d q : ℕ} (f : Fin m ↪ Fin n) (ct : MKCiphertext m d q) :
    MKCiphertext n d q where
  masks := fun i => ∑ j : Fin m, if f j = i then ct.masks j else 0
  body := ct.body

/-- `phase` is additive under `MKCiphertext.add`. -/
theorem phase_add {n d q : ℕ} (s : Fin n → Negacyclic (ZMod q) d)
    (ct₁ ct₂ : MKCiphertext n d q) :
    (ct₁.add ct₂).phase s = ct₁.phase s + ct₂.phase s := by
  simp only [phase, add, add_mul, Finset.sum_add_distrib]
  abel

/-- `phase` is linear under `MKCiphertext.mulConst`. -/
theorem phase_mulConst {n d q : ℕ} (s : Fin n → Negacyclic (ZMod q) d)
    (c : Negacyclic (ZMod q) d) (ct : MKCiphertext n d q) :
    (ct.mulConst c).phase s = c * ct.phase s := by
  simp only [phase, mulConst, mul_assoc, ← Finset.mul_sum, mul_sub]

/-- Lifting a single-key ciphertext to slot `i` preserves its phase under `s i`. -/
theorem phase_ofSingle {n d q : ℕ} (s : Fin n → Negacyclic (ZMod q) d)
    (i : Fin n) (ct : Ciphertext d q) :
    (ofSingle i ct).phase s = ct.phase (s i) := by
  simp only [phase, ofSingle, Ciphertext.phase, Pi.single_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Expanding along an injective map `f : Fin m ↪ Fin n` pulls back the secret vector to `s ∘ f`. -/
theorem phase_expand {m n d q : ℕ} (s : Fin n → Negacyclic (ZMod q) d)
    (f : Fin m ↪ Fin n) (ct : MKCiphertext m d q) :
    (ct.expand f).phase s = ct.phase (s ∘ f) := by
  simp only [phase, expand, Finset.sum_mul, Function.comp_apply]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end MKCiphertext

/-! ### 2. Quadratic Multi-Key Ciphertexts and Tensor Multiplication -/

/-- A quadratic `n`-party multi-key RLWE ciphertext with constant term `c0`, linear coefficients
`c1 i`, and quadratic coefficients `c2 i j`. -/
@[ext]
structure MKQuadCiphertext (n d q : ℕ) where
  /-- Constant polynomial term `c0`. -/
  c0 : Negacyclic (ZMod q) d
  /-- Linear terms `c1 i` multiplying `s i`. -/
  c1 : Fin n → Negacyclic (ZMod q) d
  /-- Quadratic terms `c2 i j` multiplying `s i * s j`. -/
  c2 : Fin n → Fin n → Negacyclic (ZMod q) d

/-- Quadratic decryption phase `c0 + ∑ i, c1 i * s i + ∑ i, ∑ j, c2 i j * (s i * s j)`. -/
@[expose] def MKQuadCiphertext.phase {n d q : ℕ} (s : Fin n → Negacyclic (ZMod q) d)
    (qct : MKQuadCiphertext n d q) : Negacyclic (ZMod q) d :=
  qct.c0 + ∑ i, qct.c1 i * s i + ∑ i, ∑ j, qct.c2 i j * (s i * s j)

/-- Tensor product of two `n`-party multi-key ciphertexts. -/
@[expose] def tensorMul {n d q : ℕ} (ct₁ ct₂ : MKCiphertext n d q) : MKQuadCiphertext n d q where
  c0 := ct₁.body * ct₂.body
  c1 := fun i => -(ct₁.masks i * ct₂.body + ct₂.masks i * ct₁.body)
  c2 := fun i j => ct₁.masks i * ct₂.masks j

private def polyToVec {R : Type*} {d : ℕ} (p : Negacyclic R d) : Vector R d :=
  Vector.ofFn p.coeffs

private def vecToPoly {R : Type*} {d : ℕ} (v : Vector R d) : Negacyclic R d :=
  Negacyclic.ofCoeffs fun r => v[r.val]

private theorem vecToPoly_polyToVec {R : Type*} {d : ℕ} (p : Negacyclic R d) :
    vecToPoly (polyToVec p) = p := by
  ext r
  exact Vector.getElem_ofFn r.isLt

/-- Materialized `Vector`-backed compiler implementation of `tensorMul`, tabulating the input
masks and bodies together with `c0`, `c1 i`, and `c2 i j` into `Vector (ZMod q) d` tables once so
downstream coefficient reads do not re-evaluate negacyclic products. -/
def tensorMulImpl {n d q : ℕ} (ct₁ ct₂ : MKCiphertext n d q) : MKQuadCiphertext n d q :=
  let m₁ : Vector (Vector (ZMod q) d) n := Vector.ofFn fun i => polyToVec (ct₁.masks i)
  let b₁ : Vector (ZMod q) d := polyToVec ct₁.body
  let m₂ : Vector (Vector (ZMod q) d) n := Vector.ofFn fun i => polyToVec (ct₂.masks i)
  let b₂ : Vector (ZMod q) d := polyToVec ct₂.body
  let c0Vec : Vector (ZMod q) d := polyToVec (vecToPoly b₁ * vecToPoly b₂)
  let c1Tbl : Vector (Vector (ZMod q) d) n := Vector.ofFn fun i =>
    polyToVec (-(vecToPoly m₁[i.val] * vecToPoly b₂ + vecToPoly m₂[i.val] * vecToPoly b₁))
  let c2Tbl : Vector (Vector (Vector (ZMod q) d) n) n := Vector.ofFn fun i =>
    Vector.ofFn fun j => polyToVec (vecToPoly m₁[i.val] * vecToPoly m₂[j.val])
  { c0 := vecToPoly c0Vec
    c1 := fun i => vecToPoly c1Tbl[i.val]
    c2 := fun i j => vecToPoly c2Tbl[i.val][j.val] }

/-- Compiled code replaces `tensorMul` with `tensorMulImpl`. -/
@[csimp] theorem tensorMul_eq_tensorMulImpl : @tensorMul = @tensorMulImpl := by
  funext n d q ct₁ ct₂
  simp only [tensorMul, tensorMulImpl, Vector.getElem_ofFn, Fin.eta, vecToPoly_polyToVec]

/-- The quadratic phase of `tensorMul ct₁ ct₂` equals the product of the input phases. -/
theorem phase_tensorMul {n d q : ℕ} (s : Fin n → Negacyclic (ZMod q) d)
    (ct₁ ct₂ : MKCiphertext n d q) :
    (tensorMul ct₁ ct₂).phase s = ct₁.phase s * ct₂.phase s := by
  simp only [MKQuadCiphertext.phase, MKCiphertext.phase, tensorMul, sub_mul, mul_sub,
    Finset.sum_mul, Finset.mul_sum, neg_mul, add_mul, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∀ i, ct₁.masks i * ct₂.body * s i = ct₁.masks i * s i * ct₂.body := fun _ => by ring
  have h2 : ∀ i, ct₂.masks i * ct₁.body * s i = ct₁.body * (ct₂.masks i * s i) := fun _ => by ring
  have h3 : ∀ i j, ct₁.masks i * ct₂.masks j * (s i * s j) =
      ct₁.masks i * s i * (ct₂.masks j * s j) := fun _ _ => by ring
  simp_rw [h1, h2, h3]
  rw [Finset.sum_comm (f := fun x i => ct₁.masks i * s i * (ct₂.masks x * s x))]
  abel

/-! ### 3. Non-Interactive CRS-Based Multi-Key Relinearization -/

/-- A single party's non-interactive multi-key relinearization key of gadget length `ℓ`, generated
independently from shared CRS vectors `(a, a')`. -/
@[ext]
structure MKRelinKey (d q ℓ : ℕ) where
  /-- Public-key-like vector `bVec k = a k * s + η • eb k`. -/
  bVec : Fin ℓ → Negacyclic (ZMod q) d
  /-- Gadget-shifted secret encryption `dVec k = a k * r + 2^(k * b) • s + η • ed k`. -/
  dVec : Fin ℓ → Negacyclic (ZMod q) d
  /-- Re-encryption of the auxiliary randomness `fVec k = a' k * s + 2^(k * b) • r + η • ef k`. -/
  fVec : Fin ℓ → Negacyclic (ZMod q) d

/-- Validity of party relinearization key `rk` under shared CRS vectors `(a, a')`, secret `s`,
auxiliary randomness `r`, noise scale `η`, gadget base `b`, and integer errors `(eb, ed, ef)`,
stated directly via `IsKSK`. -/
@[expose] def IsMKRelinKey {d q ℓ : ℕ} (η b : ℕ)
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (s r : Negacyclic (ZMod q) d)
    (rk : MKRelinKey d q ℓ) (eb ed ef : Fin ℓ → Negacyclic ℤ d) : Prop :=
  IsKSK b s 0 ⟨fun k => ⟨a k, rk.bVec k⟩⟩ (fun k => (η : ℤ) • eb k) ∧
  IsKSK b r s ⟨fun k => ⟨a k, rk.dVec k⟩⟩ (fun k => (η : ℤ) • ed k) ∧
  IsKSK b s r ⟨fun k => ⟨a' k, rk.fVec k⟩⟩ (fun k => (η : ℤ) • ef k)

/-- Non-interactive CRS-based multi-key relinearization of a quadratic ciphertext `qct` using the
second CRS vector `a'` and each party's independently generated `MKRelinKey`. -/
@[expose] def mkRelin {n d q ℓ : ℕ} (b : ℕ) (a' : Fin ℓ → Negacyclic (ZMod q) d)
    (rks : Fin n → MKRelinKey d q ℓ) (qct : MKQuadCiphertext n d q) : MKCiphertext n d q :=
  let z (i j : Fin n) := ∑ k : Fin ℓ, castPoly (polyDecomp b ℓ (qct.c2 i j) k) * (rks i).dVec k
  let x (i j : Fin n) := ∑ k : Fin ℓ, castPoly (polyDecomp b ℓ (qct.c2 i j) k) * (rks j).bVec k
  let yBody (i j : Fin n) := ∑ m : Fin ℓ, castPoly (polyDecomp b ℓ (x i j) m) * (rks i).fVec m
  let yMask (i j : Fin n) := ∑ m : Fin ℓ, castPoly (polyDecomp b ℓ (x i j) m) * a' m
  { masks := fun t => -qct.c1 t - ∑ i, z i t - ∑ j, yMask t j
    body := qct.c0 - ∑ i, ∑ j, yBody i j }

private structure PairRelinVec (q d : ℕ) where
  z : Vector (ZMod q) d
  yBody : Vector (ZMod q) d
  yMask : Vector (ZMod q) d

/-- Materialized `Vector`-backed compiler implementation of `mkRelin`, tabulating the CRS/key
polynomials together with `qct.c2 i j`, `polyDecomp b ℓ (qct.c2 i j)`, `x i j`,
`polyDecomp b ℓ (x i j)`, and the output masks and body into `Vector (ZMod q) d` and `Vector ℤ d`
tables once per `(i, j)` pair instead of nested `Fin d → ZMod q` closures. -/
def mkRelinImpl {n d q ℓ : ℕ} (b : ℕ) (a' : Fin ℓ → Negacyclic (ZMod q) d)
    (rks : Fin n → MKRelinKey d q ℓ) (qct : MKQuadCiphertext n d q) : MKCiphertext n d q :=
  let a'Tbl : Vector (Vector (ZMod q) d) ℓ := Vector.ofFn fun m => polyToVec (a' m)
  let rkVec : Vector (MKRelinKey d q ℓ) n := Vector.ofFn rks
  let bTbl : Vector (Vector (Vector (ZMod q) d) ℓ) n :=
    Vector.ofFn fun i => Vector.ofFn fun k => polyToVec (rkVec[i.val].bVec k)
  let dTbl : Vector (Vector (Vector (ZMod q) d) ℓ) n :=
    Vector.ofFn fun i => Vector.ofFn fun k => polyToVec (rkVec[i.val].dVec k)
  let fTbl : Vector (Vector (Vector (ZMod q) d) ℓ) n :=
    Vector.ofFn fun i => Vector.ofFn fun k => polyToVec (rkVec[i.val].fVec k)
  let pairs : Vector (Vector (PairRelinVec q d) n) n :=
    Vector.ofFn fun i => Vector.ofFn fun j =>
      let c2Vec : Vector (ZMod q) d := polyToVec (qct.c2 i j)
      let uIntTbl : Vector (Vector ℤ d) ℓ :=
        Vector.ofFn fun k => polyToVec (polyDecomp b ℓ (vecToPoly c2Vec) k)
      let uModTbl : Vector (Vector (ZMod q) d) ℓ :=
        Vector.ofFn fun k => polyToVec (castPoly (vecToPoly uIntTbl[k.val]))
      let zVec : Vector (ZMod q) d :=
        polyToVec (∑ k : Fin ℓ, vecToPoly uModTbl[k.val] * vecToPoly dTbl[i.val][k.val])
      let xVec : Vector (ZMod q) d :=
        polyToVec (∑ k : Fin ℓ, vecToPoly uModTbl[k.val] * vecToPoly bTbl[j.val][k.val])
      let vIntTbl : Vector (Vector ℤ d) ℓ :=
        Vector.ofFn fun m => polyToVec (polyDecomp b ℓ (vecToPoly xVec) m)
      let vModTbl : Vector (Vector (ZMod q) d) ℓ :=
        Vector.ofFn fun m => polyToVec (castPoly (vecToPoly vIntTbl[m.val]))
      let yBodyVec : Vector (ZMod q) d :=
        polyToVec (∑ m : Fin ℓ, vecToPoly vModTbl[m.val] * vecToPoly fTbl[i.val][m.val])
      let yMaskVec : Vector (ZMod q) d :=
        polyToVec (∑ m : Fin ℓ, vecToPoly vModTbl[m.val] * vecToPoly a'Tbl[m.val])
      ⟨zVec, yBodyVec, yMaskVec⟩
  let masksTbl : Vector (Vector (ZMod q) d) n :=
    Vector.ofFn fun t =>
      polyToVec (-qct.c1 t - ∑ i : Fin n, vecToPoly pairs[i.val][t.val].z -
        ∑ j : Fin n, vecToPoly pairs[t.val][j.val].yMask)
  let bodyVec : Vector (ZMod q) d :=
    polyToVec (qct.c0 - ∑ i : Fin n, ∑ j : Fin n, vecToPoly pairs[i.val][j.val].yBody)
  { masks := fun t => vecToPoly masksTbl[t.val]
    body := vecToPoly bodyVec }

/-- Compiled code replaces `mkRelin` with `mkRelinImpl`. -/
@[csimp] theorem mkRelin_eq_mkRelinImpl : @mkRelin = @mkRelinImpl := by
  funext n d q ℓ b a' rks qct
  simp only [mkRelin, mkRelinImpl, Vector.getElem_ofFn, Fin.eta, vecToPoly_polyToVec]

/-- Worst-case unscaled `ℓ_∞` noise bound for `mkRelin`. -/
@[expose] def mkRelinNoiseBound (n d b ℓ B_s B_r B_b B_d B_f : ℕ) : ℕ :=
  n ^ 2 * (ℓ * d * (2 ^ b - 1) * (d * B_s * B_d + d * B_r * B_b + B_f))

private theorem mkRelin_pair {d q ℓ η b B_s B_r B_b B_d B_f : ℕ} [NeZero q]
    (hq : q ≤ 2 ^ (ℓ * b)) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (s_i s_j r_i r_j : Negacyclic ℤ d) (rk_i rk_j : MKRelinKey d q ℓ)
    (eb_i ed_i ef_i eb_j ed_j ef_j : Fin ℓ → Negacyclic ℤ d)
    (hi : IsMKRelinKey η b a a' (castPoly s_i) (castPoly r_i) rk_i eb_i ed_i ef_i)
    (hj : IsMKRelinKey η b a a' (castPoly s_j) (castPoly r_j) rk_j eb_j ed_j ef_j)
    (hs : ∀ p, |s_j.coeffs p| ≤ B_s) (hr : ∀ p, |r_i.coeffs p| ≤ B_r)
    (heb : ∀ k p, |(eb_j k).coeffs p| ≤ B_b) (hed : ∀ k p, |(ed_i k).coeffs p| ≤ B_d)
    (hef : ∀ k p, |(ef_i k).coeffs p| ≤ B_f) (c : Negacyclic (ZMod q) d) :
    let u := polyDecomp b ℓ c
    let x := ∑ k : Fin ℓ, castPoly (u k) * rk_j.bVec k
    let v := polyDecomp b ℓ x
    ∃ e : Negacyclic ℤ d,
      (∑ k : Fin ℓ, castPoly (u k) * rk_i.dVec k) * castPoly s_j +
        (∑ m : Fin ℓ, castPoly (v m) * a' m) * castPoly s_i -
        (∑ m : Fin ℓ, castPoly (v m) * rk_i.fVec m) =
        c * (castPoly s_i * castPoly s_j) + castPoly ((η : ℤ) • e) ∧
      ∀ p, |e.coeffs p| ≤
        ((ℓ * d * (2 ^ b - 1) * (d * B_s * B_d + d * B_r * B_b + B_f) : ℕ) : ℤ) := by
  intro u x v
  refine ⟨s_j * (u ⬝ᵥ ed_i) - r_i * (u ⬝ᵥ eb_j) - (v ⬝ᵥ ef_i), ?_, fun p => ?_⟩
  · have hx : x = (∑ k, castPoly (u k) * a k) * castPoly s_j +
        castPoly ((η : ℤ) • (u ⬝ᵥ eb_j)) := by
      have h := IsKSK.sum_decomp_body hq (s' := 0) (ksk := ⟨fun k => ⟨a k, rk_j.bVec k⟩⟩)
        (fun k => by simpa only [smul_zero, zero_add] using hj.1 k) c
      simpa only [mul_zero, add_zero, ← Pi.smul_def, dotProduct_smul] using h
    have hz := IsKSK.sum_decomp_body hq (ksk := ⟨fun k => ⟨a k, rk_i.dVec k⟩⟩) hi.2.1 c
    have hy := IsKSK.sum_decomp_body hq (ksk := ⟨fun m => ⟨a' m, rk_i.fVec m⟩⟩) hi.2.2 x
    dsimp only at hz hy
    simp only [← Pi.smul_def, dotProduct_smul] at hz hy
    rw [hz, hy, show x * castPoly r_i =
        ((∑ k, castPoly (u k) * a k) * castPoly s_j + castPoly ((η : ℤ) • (u ⬝ᵥ eb_j))) *
          castPoly r_i from congrArg (· * castPoly r_i) hx]
    simp only [smul_sub, map_sub, map_mul, zsmul_eq_mul]
    ring
  · have h1 := abs_negacyclicMul_le hs (abs_dotProduct_le (abs_polyDecomp_le b ℓ c) hed) p
    have h2 := abs_negacyclicMul_le hr (abs_dotProduct_le (abs_polyDecomp_le b ℓ c) heb) p
    have h3 := abs_dotProduct_le (abs_polyDecomp_le b ℓ x) hef p
    rw [← Negacyclic.coeffs_mul] at h1 h2
    simp only [Negacyclic.coeffs_sub, Pi.sub_apply, u, v]
    push_cast at h1 h2 h3 ⊢
    have hbd : (d : ℤ) * B_s * (ℓ * d * (2 ^ b - 1 : ℕ) * B_d) +
        d * B_r * (ℓ * d * (2 ^ b - 1 : ℕ) * B_b) + ℓ * d * (2 ^ b - 1 : ℕ) * B_f =
        ℓ * d * (2 ^ b - 1 : ℕ) * (d * B_s * B_d + d * B_r * B_b + B_f) := by ring
    linarith [abs_sub ((s_j * (polyDecomp b ℓ c ⬝ᵥ ed_i)).coeffs p -
        (r_i * (polyDecomp b ℓ c ⬝ᵥ eb_j)).coeffs p) ((polyDecomp b ℓ x ⬝ᵥ ef_i).coeffs p),
      abs_sub ((s_j * (polyDecomp b ℓ c ⬝ᵥ ed_i)).coeffs p)
        ((r_i * (polyDecomp b ℓ c ⬝ᵥ eb_j)).coeffs p)]

/-- Phase and `ℓ_∞` noise bound for `mkRelin`: under `[NeZero q]` and `q ≤ 2 ^ (ℓ * b)`, with valid
per-party relinearization keys for integer secrets `s` and randomness `r` bounded by `B_s, B_r` and
errors bounded by `B_b, B_d, B_f`, the relinearized phase equals `qct.phase` plus `η • e_ks` where
every coefficient of `e_ks` has magnitude at most `mkRelinNoiseBound`. -/
theorem mkRelin_phase_and_noise_le {n d q ℓ η b B_s B_r B_b B_d B_f : ℕ} [NeZero q]
    (hq : q ≤ 2 ^ (ℓ * b)) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (s r : Fin n → Negacyclic ℤ d) (rks : Fin n → MKRelinKey d q ℓ)
    (eb ed ef : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hrk : ∀ i, IsMKRelinKey η b a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (eb i) (ed i) (ef i))
    (hs : ∀ i p, |(s i).coeffs p| ≤ B_s) (hr : ∀ i p, |(r i).coeffs p| ≤ B_r)
    (heb : ∀ i k p, |(eb i k).coeffs p| ≤ B_b) (hed : ∀ i k p, |(ed i k).coeffs p| ≤ B_d)
    (hef : ∀ i k p, |(ef i k).coeffs p| ≤ B_f) (qct : MKQuadCiphertext n d q) :
    ∃ e_ks : Negacyclic ℤ d,
      (mkRelin b a' rks qct).phase (fun i => castPoly (s i)) =
        qct.phase (fun i => castPoly (s i)) + castPoly ((η : ℤ) • e_ks) ∧
      ∀ p, |e_ks.coeffs p| ≤ mkRelinNoiseBound n d b ℓ B_s B_r B_b B_d B_f := by
  choose e he_eq he_bd using fun i j => mkRelin_pair hq a a' (s i) (s j) (r i) (r j) (rks i)
    (rks j) (eb i) (ed i) (ef i) (eb j) (ed j) (ef j) (hrk i) (hrk j) (hs j) (hr i)
    (heb j) (hed i) (hef i) (qct.c2 i j)
  refine ⟨∑ i, ∑ j, e i j, ?_, fun p => ?_⟩
  · simp only [MKCiphertext.phase, MKQuadCiphertext.phase, mkRelin, sub_mul, neg_mul,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_mul, Finset.smul_sum, map_sum]
    have hswap : ∑ t, ∑ i,
        (∑ k, castPoly (polyDecomp b ℓ (qct.c2 i t) k) * (rks i).dVec k) * castPoly (s t) =
        ∑ i, ∑ j,
          (∑ k, castPoly (polyDecomp b ℓ (qct.c2 i j) k) * (rks i).dVec k) * castPoly (s j) :=
      Finset.sum_comm
    have hpair : ∑ i, ∑ j,
        ((∑ k, castPoly (polyDecomp b ℓ (qct.c2 i j) k) * (rks i).dVec k) * castPoly (s j) +
          (∑ m, castPoly (polyDecomp b ℓ (∑ k, castPoly (polyDecomp b ℓ (qct.c2 i j) k) *
            (rks j).bVec k) m) * a' m) * castPoly (s i) -
          (∑ m, castPoly (polyDecomp b ℓ (∑ k, castPoly (polyDecomp b ℓ (qct.c2 i j) k) *
            (rks j).bVec k) m) * (rks i).fVec m)) =
        (∑ i, ∑ j, qct.c2 i j * (castPoly (s i) * castPoly (s j))) +
          ∑ i, ∑ j, castPoly ((η : ℤ) • e i j) := by
      simp only [he_eq, Finset.sum_add_distrib]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul] at hswap hpair
    linear_combination hswap + hpair
  · simp only [Negacyclic.coeffs_sum, Finset.sum_apply, mkRelinNoiseBound]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ i : Fin n, |∑ j : Fin n, (e i j).coeffs p| ≤
          ∑ _i : Fin n, (n : ℤ) *
            ((ℓ * d * (2 ^ b - 1) * (d * B_s * B_d + d * B_r * B_b + B_f) : ℕ) : ℤ) :=
        Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun j _ => he_bd i j p).trans_eq (by simp)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
        push_cast
        ring

/-- Multi-key BGV multiplication: tensor product followed by non-interactive relinearization. -/
@[expose] def bgvMul {n d q ℓ : ℕ} (b : ℕ) (a' : Fin ℓ → Negacyclic (ZMod q) d)
    (rks : Fin n → MKRelinKey d q ℓ) (ct₁ ct₂ : MKCiphertext n d q) : MKCiphertext n d q :=
  mkRelin b a' rks (tensorMul ct₁ ct₂)

/-- Materialized `Vector`-backed compiler implementation of `bgvMul`, composing `tensorMulImpl`
with `mkRelinImpl` so quadratic tensor terms and two-stage gadget decompositions are evaluated once
per party pair. -/
def bgvMulImpl {n d q ℓ : ℕ} (b : ℕ) (a' : Fin ℓ → Negacyclic (ZMod q) d)
    (rks : Fin n → MKRelinKey d q ℓ) (ct₁ ct₂ : MKCiphertext n d q) : MKCiphertext n d q :=
  mkRelinImpl b a' rks (tensorMulImpl ct₁ ct₂)

/-- Compiled code replaces `bgvMul` with `bgvMulImpl`. -/
@[csimp] theorem bgvMul_eq_bgvMulImpl : @bgvMul = @bgvMulImpl := by
  funext n d q ℓ b a' rks ct₁ ct₂
  rw [bgvMul, mkRelin_eq_mkRelinImpl, tensorMul_eq_tensorMulImpl, bgvMulImpl]

/-- Phase and `ℓ_∞` noise bound for `bgvMul` (`η = t`): under `[NeZero q]` and `q ≤ 2 ^ (ℓ * b)`,
given valid relinearization keys and input phases `castPoly vᵣ` reducing to `mᵣ` modulo `t` with
`‖vᵣ‖_∞ ≤ Bᵣ`, `bgvMul` yields a phase `castPoly v` reducing to `m₁ * m₂` modulo `t` with
`‖v‖_∞` at most `d * B₁ * B₂ + t * mkRelinNoiseBound n d b ℓ B_s B_r B_b B_d B_f`. -/
theorem bgvMul_phase_and_noise_le {n d q t ℓ b B_s B_r B_b B_d B_f B₁ B₂ : ℕ} [NeZero q]
    (hq : q ≤ 2 ^ (ℓ * b)) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (s r : Fin n → Negacyclic ℤ d) (rks : Fin n → MKRelinKey d q ℓ)
    (eb ed ef : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hrk : ∀ i, IsMKRelinKey t b a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (eb i) (ed i) (ef i))
    (hs : ∀ i p, |(s i).coeffs p| ≤ B_s) (hr : ∀ i p, |(r i).coeffs p| ≤ B_r)
    (heb : ∀ i k p, |(eb i k).coeffs p| ≤ B_b) (hed : ∀ i k p, |(ed i k).coeffs p| ≤ B_d)
    (hef : ∀ i k p, |(ef i k).coeffs p| ≤ B_f) (ct₁ ct₂ : MKCiphertext n d q)
    (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : ct₁.phase (fun i => castPoly (s i)) = castPoly v₁)
    (hph₂ : ct₂.phase (fun i => castPoly (s i)) = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ p, |v₁.coeffs p| ≤ B₁) (hv₂ : ∀ p, |v₂.coeffs p| ≤ B₂) :
    ∃ v : Negacyclic ℤ d,
      (bgvMul b a' rks ct₁ ct₂).phase (fun i => castPoly (s i)) = castPoly v ∧
      castPoly (q := t) v = m₁ * m₂ ∧
      ∀ p, |v.coeffs p| ≤
        (d * B₁ * B₂ + t * mkRelinNoiseBound n d b ℓ B_s B_r B_b B_d B_f : ℕ) := by
  obtain ⟨e_ks, hks, hksb⟩ := mkRelin_phase_and_noise_le hq a a' s r rks eb ed ef hrk hs hr
    heb hed hef (tensorMul ct₁ ct₂)
  refine ⟨v₁ * v₂ + (t : ℤ) • e_ks, ?_, ?_, fun p => ?_⟩
  · rw [bgvMul, hks, phase_tensorMul, hph₁, hph₂, map_add, map_mul]
  · rw [map_add, map_mul, hm₁, hm₂, castPoly_smul_self, add_zero]
  · have hmul := abs_negacyclicMul_le hv₁ hv₂ p
    rw [← Negacyclic.coeffs_mul] at hmul
    have htri := abs_add_le ((v₁ * v₂).coeffs p) ((t : ℤ) * e_ks.coeffs p)
    rw [abs_mul, Int.abs_natCast] at htri
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    push_cast at hmul hksb ⊢
    linarith [mul_le_mul_of_nonneg_left (hksb p) (Int.natCast_nonneg t)]

/-! ### 4. 1-Round Partial Decryption and Single-Honest-Party Simulation -/

/-- Party `i`'s 1-round smudged multi-key partial decryption share
`ct.masks i * s_i + castPoly (η • e_sm_i)`, reusing `ThresholdFHE.partialScaled`. -/
@[expose] def mkPartial {n d q : ℕ} (η : ℕ) (ct : MKCiphertext n d q) (i : Fin n)
    (s_i : Negacyclic (ZMod q) d) (e_sm_i : Negacyclic ℤ d) : Negacyclic (ZMod q) d :=
  ThresholdFHE.partialScaled (η : ℤ) ⟨ct.masks i, ct.body⟩ s_i e_sm_i

/-- Combine all `n` multi-key partial decryption shares: `ct.body - ∑ i, shares i`. -/
@[expose] def mkCombine {n d q : ℕ} (ct : MKCiphertext n d q)
    (shares : Fin n → Negacyclic (ZMod q) d) : Negacyclic (ZMod q) d :=
  ct.body - ∑ i, shares i

/-- Final multi-key BFV decryption from combined partial decryption shares. -/
@[expose] def bfvDecrypt (t : ℕ) {n d q : ℕ} (ct : MKCiphertext n d q)
    (shares : Fin n → Negacyclic (ZMod q) d) : Negacyclic (ZMod t) d :=
  BFV.decrypt t 0 ⟨0, mkCombine ct shares⟩

/-- Final multi-key BGV decryption from combined partial decryption shares. -/
@[expose] def bgvDecrypt (t : ℕ) {n d q : ℕ} (ct : MKCiphertext n d q)
    (shares : Fin n → Negacyclic (ZMod q) d) : Negacyclic (ZMod t) d :=
  BGV.decrypt t 0 ⟨0, mkCombine ct shares⟩

/-- Exact combined phase identity: combining `mkPartial` shares yields
`ct.phase s - castPoly (η • ∑ i, e_sm i)`. -/
theorem mkCombine_eq {n d q : ℕ} (η : ℕ) (ct : MKCiphertext n d q)
    (s : Fin n → Negacyclic (ZMod q) d) (e_sm : Fin n → Negacyclic ℤ d) :
    mkCombine ct (fun i => mkPartial η ct i (s i) (e_sm i)) =
      ct.phase s - castPoly ((η : ℤ) • ∑ i, e_sm i) := by
  simp only [mkCombine, mkPartial, ThresholdFHE.partialScaled, MKCiphertext.phase,
    Finset.sum_add_distrib, Finset.smul_sum, map_sum]
  abel

/-- Multi-key BFV decryption correctness (`η = 1`): recovers `m` whenever
`2 * (t * (B_v + n * B_sm) + (q % t) * (t - 1)) < q`. -/
theorem bfvDecrypt_correct {n d t q B_v B_sm : ℕ} [NeZero t]
    (s : Fin n → Negacyclic (ZMod q) d) (ct : MKCiphertext n d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d) (e_sm : Fin n → Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + v))
    (hv : ∀ p, |v.coeffs p| ≤ B_v) (hsm : ∀ i p, |(e_sm i).coeffs p| ≤ B_sm)
    (hq : 2 * (t * (B_v + n * B_sm) + (q % t) * (t - 1)) < q) :
    bfvDecrypt t ct (fun i => mkPartial 1 ct i (s i) (e_sm i)) = m := by
  refine BFV.decrypt_correct_of_nat_bound (B := B_v + n * B_sm) 0 _ m (v - ∑ i, e_sm i) ?_ ?_ hq
  · rw [Ciphertext.phase, mul_zero, sub_zero, mkCombine_eq, hphase, Nat.cast_one, one_smul,
      ← map_sub, add_sub_assoc]
  · intro p
    have hsum : |(∑ i, e_sm i).coeffs p| ≤ (n : ℤ) * B_sm := by
      simpa [Finset.sum_const] using
        Negacyclic.abs_sum_coeffs_le Finset.univ e_sm p (fun i _ => hsm i p)
    simpa only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add, Nat.cast_mul] using
      (abs_sub _ _).trans (add_le_add (hv p) hsum)

/-- Multi-key BGV decryption correctness (`η = t`): recovers `m` whenever `ct.phase s = castPoly v`
with `castPoly (q := t) v = m`, `‖v‖_∞ ≤ B_v`, `‖e_sm i‖_∞ ≤ B_sm`, and
`2 * (B_v + t * n * B_sm) < q`. -/
theorem bgvDecrypt_correct {n d t q B_v B_sm : ℕ}
    (s : Fin n → Negacyclic (ZMod q) d) (ct : MKCiphertext n d q)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly v) (hmod : castPoly (q := t) v = m)
    (hv : ∀ p, |v.coeffs p| ≤ B_v) (hsm : ∀ i p, |(e_sm i).coeffs p| ≤ B_sm)
    (hq : 2 * (B_v + t * n * B_sm) < q) :
    bgvDecrypt t ct (fun i => mkPartial t ct i (s i) (e_sm i)) = m := by
  refine BGV.decrypt_of_phase 0 _ (v - (t : ℤ) • ∑ i, e_sm i) m ?_ ?_ fun p => ?_
  · rw [Ciphertext.phase, mul_zero, sub_zero, mkCombine_eq, hphase, ← map_sub]
  · rw [map_sub, hmod, castPoly_smul_self, sub_zero]
  · have hsum : |(∑ i, e_sm i).coeffs p| ≤ (n : ℤ) * B_sm := by
      simpa [Finset.sum_const] using
        Negacyclic.abs_sum_coeffs_le Finset.univ e_sm p (fun i _ => hsm i p)
    have htri := abs_sub (v.coeffs p) ((t : ℤ) * (∑ i, e_sm i).coeffs p)
    rw [abs_mul, Int.abs_natCast] at htri
    have hq' : (2 : ℤ) * (B_v + t * n * B_sm) < q := by exact_mod_cast hq
    rw [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hv p, Int.natCast_nonneg t]

/-- Real distribution of party `i`'s smudged partial decryption share with uniform box smudging
noise in `[-B_sm, B_sm]^d`. -/
@[expose] noncomputable def mkPartialReal {n d q : ℕ} (η B_sm : ℕ) (ct : MKCiphertext n d q)
    (i : Fin n) (s_i : Negacyclic (ZMod q) d) : PMF (Negacyclic (ZMod q) d) :=
  (ThresholdFHE.polyUniformPMF d B_sm).map (mkPartial η ct i s_i)

/-- Simulated distribution of honest party `h`'s smudged partial decryption share given only the
ciphertext `ct`, the target phase `msg`, and the `n - 1` corrupt secrets `s_corrupt` (syntactically
independent of `s h` and the ciphertext noise). -/
@[expose] noncomputable def mkPartialSim {n d q : ℕ} (η B_sm : ℕ) (ct : MKCiphertext n d q)
    (msg : Negacyclic (ZMod q) d) (h : Fin n)
    (s_corrupt : ∀ i : Fin n, i ≠ h → Negacyclic (ZMod q) d) : PMF (Negacyclic (ZMod q) d) :=
  (ThresholdFHE.polyUniformPMF d B_sm).map fun u =>
    ct.body - msg - ∑ i ∈ (Finset.univ.erase h).attach,
      ct.masks i.val * s_corrupt i.val (Finset.mem_erase.mp i.property).1 + castPoly ((η : ℤ) • u)

/-- Unconditional single-honest-party smudging simulation: against `n - 1` corrupt parties, if
`ct.phase s = msg + castPoly (η • v)` with `‖v‖_∞ ≤ B_v`, the statistical distance between
`mkPartialReal` and `mkPartialSim` is at most `(d * B_v : ℝ≥0) / (2 * B_sm + 1)`. -/
theorem mkPartial_closeTo_singleHonest {n d q B_v : ℕ} (η B_sm : ℕ)
    (ct : MKCiphertext n d q) (s : Fin n → Negacyclic (ZMod q) d)
    (msg : Negacyclic (ZMod q) d) (v : Negacyclic ℤ d) (h : Fin n)
    (hphase : ct.phase s = msg + castPoly ((η : ℤ) • v))
    (hv : ∀ p, |v.coeffs p| ≤ B_v) :
    CloseTo (mkPartialReal η B_sm ct h (s h))
      (mkPartialSim η B_sm ct msg h fun i _ => s i)
      ((((d * B_v : ℕ) : ℝ≥0) / ((2 * B_sm + 1 : ℕ) : ℝ≥0) : ℝ≥0)) := by
  let simFn (u : Negacyclic ℤ d) : Negacyclic (ZMod q) d :=
    ct.body - msg - ∑ i ∈ (Finset.univ.erase h).attach, ct.masks i.val * s i.val +
      castPoly ((η : ℤ) • u)
  have hreal : mkPartialReal η B_sm ct h (s h) =
      ((ThresholdFHE.polyUniformPMF d B_sm).map (· - v)).map simFn := by
    rw [mkPartialReal, _root_.PMF.map_comp]
    refine congrArg (fun f => (ThresholdFHE.polyUniformPMF d B_sm).map f) (funext fun u => ?_)
    have hsplit : ∑ i : Fin n, ct.masks i * s i =
        ct.masks h * s h + ∑ i ∈ Finset.univ.erase h, ct.masks i * s i :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h)).symm
    have hmask : ct.masks h * s h = ct.body - msg -
        ∑ i ∈ Finset.univ.erase h, ct.masks i * s i - castPoly ((η : ℤ) • v) := by
      rw [MKCiphertext.phase, hsplit] at hphase
      linear_combination -hphase
    simp only [Function.comp_apply, mkPartial, ThresholdFHE.partialScaled, simFn,
      Finset.sum_attach (Finset.univ.erase h) (fun x => ct.masks x * s x), smul_sub, map_sub,
      hmask]
    abel
  rw [hreal]
  refine ((ThresholdFHE.polySmudging_sub_closeTo v hv).symm.map simFn).mono ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  exact le_of_eq (congrArg ENNReal.ofReal (by push_cast; rfl))

/-! ### 5. Boundary and Non-Vacuity Witnesses -/

-- Concrete independent evaluation at `n = 2, d = 1, q = 8191, t = 3, b = 2, ℓ = 7`
-- (`B_s = B_r = 2, B_b = B_d = B_f = 1, B₁ = B₂ = 2, B_sm = 1`): nonzero secrets `s = ![1, 2]`,
-- randomness `r = ![2, 1]`, CRS vectors `(a, a')`, and key/smudging errors. Lifts BGV ciphertexts
-- of `m₁ = 2` (party 0) and `m₂ = 2` (party 1) via `ofSingle`, multiplies via `bgvMul`, and
-- decrypts via `mkPartial` + `bgvDecrypt` to `1` (`2 * 2 ≡ 1 mod 3`), verifying the worst-case
-- gadget and decryption noise guards as well as `bfvDecrypt` at `η = 1`.
private example :
    let q := 8191
    let t : ℕ := 3
    let b := 2
    let ℓ := 7
    let s : Fin 2 → Negacyclic (ZMod q) 1 := ![Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![2]]
    let r : Fin 2 → Negacyclic (ZMod q) 1 := ![Negacyclic.ofCoeffs ![2], Negacyclic.ofCoeffs ![1]]
    let a : Fin ℓ → Negacyclic (ZMod q) 1 :=
      fun k => Negacyclic.ofCoeffs ![((k.val + 1 : ℕ) : ZMod q)]
    let a' : Fin ℓ → Negacyclic (ZMod q) 1 :=
      fun k => Negacyclic.ofCoeffs ![((k.val + 3 : ℕ) : ZMod q)]
    let e : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![1]
    let rks : Fin 2 → MKRelinKey 1 q ℓ := fun i =>
      { bVec := fun k => a k * s i + castPoly ((t : ℤ) • e)
        dVec := fun k => a k * r i + (2 ^ (k.val * b) : ZMod q) • s i + castPoly ((t : ℤ) • e)
        fVec := fun k => a' k * s i + (2 ^ (k.val * b) : ZMod q) • r i + castPoly ((t : ℤ) • e) }
    let ct₁ : MKCiphertext 2 1 q :=
      MKCiphertext.ofSingle 0 (BGV.encrypt t (s 0) (Negacyclic.ofCoeffs ![5]) e
        (Negacyclic.ofCoeffs ![2]))
    let ct₂ : MKCiphertext 2 1 q :=
      MKCiphertext.ofSingle 1 (BGV.encrypt t (s 1) (Negacyclic.ofCoeffs ![7]) e
        (Negacyclic.ofCoeffs ![2]))
    let prod := bgvMul b a' rks ct₁ ct₂
    let ctBfv : MKCiphertext 2 1 q :=
      MKCiphertext.ofSingle 0 (BFV.encrypt t (s 0) (Negacyclic.ofCoeffs ![5]) e
        (Negacyclic.ofCoeffs ![2]))
    q ≤ 2 ^ (ℓ * b) ∧
      2 * (1 * 2 * 2 + t * mkRelinNoiseBound 2 1 b ℓ 2 2 1 1 1 + t * 2 * 1) < q ∧
      bgvDecrypt t prod (fun i => mkPartial t prod i (s i) e) = Negacyclic.ofCoeffs ![1] ∧
      bfvDecrypt t ctBfv (fun i => mkPartial 1 ctBfv i (s i) e) = Negacyclic.ofCoeffs ![2] := by
  decide +kernel

-- Joint-satisfiability instantiation and numeric bound for `mkPartial_closeTo_singleHonest` at
-- `n = 2, d = 2, q = 257, η = 3, B_v = 1, B_sm = 10` (not an independent PMF evaluation).
private example :
    let s : Fin 2 → Negacyclic (ZMod 257) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 4]]
    let masks : Fin 2 → Negacyclic (ZMod 257) 2 :=
      ![Negacyclic.ofCoeffs ![5, 6], Negacyclic.ofCoeffs ![7, 8]]
    let msg : Negacyclic (ZMod 257) 2 := Negacyclic.ofCoeffs ![9, 10]
    let v : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let ct : MKCiphertext 2 2 257 :=
      ⟨masks, msg + castPoly ((3 : ℤ) • v) + ∑ i, masks i * s i⟩
    (((2 * 1 : ℕ) : ℝ≥0) / ((2 * 10 + 1 : ℕ) : ℝ≥0) : ℝ≥0) < 1 ∧
      CloseTo (mkPartialReal 3 10 ct 0 (s 0))
        (mkPartialSim 3 10 ct msg 0 fun i _ => s i)
        ((((2 * 1 : ℕ) : ℝ≥0) / ((2 * 10 + 1 : ℕ) : ℝ≥0) : ℝ≥0)) := by
  refine ⟨by norm_num,
    mkPartial_closeTo_singleHonest 3 10 _ _ _ (Negacyclic.ofCoeffs ![1, -1]) 0 ?_ ?_⟩
  · simp only [MKCiphertext.phase, add_sub_cancel_right, Nat.cast_ofNat]
  · intro p
    fin_cases p <;> decide

-- Boundary and necessity witnesses: (a) `q = 257, b = 4, ℓ = 2` violates `q ≤ 2 ^ (ℓ * b)` and
-- fails `polyDecomp` recomposition on `![256]`; (b) omitting party `1`'s partial decryption share
-- breaks `bgvDecrypt` when `ct.masks 1 * s 1 ≠ 0`.
private example :
    let s : Fin 2 → Negacyclic (ZMod 257) 1 := ![Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![2]]
    let ct : MKCiphertext 2 1 257 :=
      MKCiphertext.ofSingle 1 ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![2]⟩
    ¬ (257 ≤ 2 ^ (2 * 4)) ∧
      (∑ j : Fin 2, (2 ^ (j.val * 4) : ZMod 257) •
        castPoly (q := 257)
          (polyDecomp 4 2 (Negacyclic.ofCoeffs ![256] : Negacyclic (ZMod 257) 1) j)) ≠
        Negacyclic.ofCoeffs ![256] ∧
      ct.masks 1 * s 1 ≠ 0 ∧
      bgvDecrypt 3 ct ![mkPartial 3 ct 0 (s 0) 0, 0] ≠ Negacyclic.ofCoeffs ![0] := by
  decide +kernel

-- Non-scalar degree `d = 2` positive and negative gadget-boundary witness for the materialized
-- `tensorMulImpl`, `mkRelinImpl`, and `bgvMulImpl` implementations (`n = 2, q = 262139, t = 3,
-- b = 9`): multiplying `m₁ = X` (party `0`) by `m₂ = 1 + X` (party `1`) in `(ZMod 3)[X]/(X^2 + 1)`
-- exercises negacyclic wrap-around `X^2 = -1 ≡ 2` (`m₁ * m₂ = ![2, 1]`) under `ℓ = 2`
-- (`q ≤ 2 ^ 18`), agrees with `bgvMul`, handles the `n = 0, ℓ = 0` empty-party boundary, and fails
-- decryption when truncated to `ℓ_bad = 1` (`q > 2 ^ 9 = 512`).
private example :
    let q := 262139
    let t : ℕ := 3
    let b := 9
    let s : Fin 2 → Negacyclic (ZMod q) 2 :=
      ![Negacyclic.ofCoeffs ![1, 1], Negacyclic.ofCoeffs ![1, -1]]
    let r : Fin 2 → Negacyclic (ZMod q) 2 :=
      ![Negacyclic.ofCoeffs ![-1, 1], Negacyclic.ofCoeffs ![1, 0]]
    let a : Fin 2 → Negacyclic (ZMod q) 2 :=
      fun k => Negacyclic.ofCoeffs ![((k.val + 2 : ℕ) : ZMod q), 5]
    let a' : Fin 2 → Negacyclic (ZMod q) 2 :=
      fun k => Negacyclic.ofCoeffs ![7, ((k.val + 3 : ℕ) : ZMod q)]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let rks (ℓ : ℕ) (aL a'L : Fin ℓ → Negacyclic (ZMod q) 2) : Fin 2 → MKRelinKey 2 q ℓ :=
      fun i =>
        { bVec := fun k => aL k * s i + castPoly ((t : ℤ) • e)
          dVec := fun k => aL k * r i + (2 ^ (k.val * b) : ZMod q) • s i + castPoly ((t : ℤ) • e)
          fVec := fun k => a'L k * s i + (2 ^ (k.val * b) : ZMod q) • r i + castPoly ((t : ℤ) • e) }
    let m₁ : Negacyclic (ZMod t) 2 := Negacyclic.ofCoeffs ![0, 1]
    let m₂ : Negacyclic (ZMod t) 2 := Negacyclic.ofCoeffs ![1, 1]
    let v₁ : Negacyclic ℤ 2 := centerLiftPoly m₁ + (t : ℤ) • e
    let v₂ : Negacyclic ℤ 2 := centerLiftPoly m₂ + (t : ℤ) • e
    let ct₁ : MKCiphertext 2 2 q :=
      MKCiphertext.ofSingle 0 (BGV.encrypt t (s 0) (Negacyclic.ofCoeffs ![1200, 750]) e m₁)
    let ct₂ : MKCiphertext 2 2 q :=
      MKCiphertext.ofSingle 1 (BGV.encrypt t (s 1) (Negacyclic.ofCoeffs ![900, 1100]) e m₂)
    let prodOk := bgvMulImpl b a' (rks 2 a a') ct₁ ct₂
    let prodBad := bgvMulImpl b (fun k : Fin 1 => a' ⟨k.val, by omega⟩)
      (rks 1 (fun k : Fin 1 => a ⟨k.val, by omega⟩) (fun k : Fin 1 => a' ⟨k.val, by omega⟩)) ct₁ ct₂
    let emptyProd := bgvMulImpl b (Fin.elim0 : Fin 0 → Negacyclic (ZMod 17) 2) Fin.elim0
      ⟨Fin.elim0, Negacyclic.ofCoeffs ![3, 4]⟩ ⟨Fin.elim0, Negacyclic.ofCoeffs ![5, 6]⟩
    q ≤ 2 ^ (2 * b) ∧
      (∀ p, |v₁.coeffs p| ≤ 3) ∧
      (∀ p, |v₂.coeffs p| ≤ 4) ∧
      2 * (2 * 3 * 4 + t * mkRelinNoiseBound 2 2 b 2 1 1 1 1 1 + t * 2 * 1) < q ∧
      (∀ i, prodOk.masks i = (bgvMul b a' (rks 2 a a') ct₁ ct₂).masks i) ∧
      prodOk.body = (bgvMul b a' (rks 2 a a') ct₁ ct₂).body ∧
      bgvDecrypt t prodOk (fun i => mkPartial t prodOk i (s i) e) = Negacyclic.ofCoeffs ![2, 1] ∧
      emptyProd.body = Negacyclic.ofCoeffs ![3, 4] * Negacyclic.ofCoeffs ![5, 6] ∧
      ¬ (q ≤ 2 ^ (1 * b)) ∧
      bgvDecrypt t prodBad (fun i => mkPartial t prodBad i (s i) e) ≠
        Negacyclic.ofCoeffs ![2, 1] := by
  decide +kernel

end Cslib.Crypto.RLWE.MultiKey
