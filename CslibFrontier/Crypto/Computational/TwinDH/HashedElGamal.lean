/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.TwinDH.Strong
public import Mathlib.Data.FinEnum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.RandomOracle.SinglePoint
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level Twin-DH KEM and ROM IND-CCA reduction step (toward #11843)

Over a `DecodablePrimeOrderGroupFamily`, this module defines an unregistered intermediate
word-level step toward #11843: the Twin Diffie–Hellman key-encapsulation mechanism
(`pk = (X₁, X₂)`, `ct = Y`, `K = H(Y, y • X₁, y • X₂)`) with subgroup-validating decapsulation
(`F.isElem`), and proves its uniform strict-(oracle-)PPT certificates, concrete `Q`-query bounds,
and asymptotic ROM IND-CCA reduction (`twinDHKEMToStrongTwinDHWord`, querying the external Twin-DH
decision oracle `twinDHFunctionOracle`) to the unregistered intermediate `StrongTwinDH` notion and
hence to the registered assumptions `WordCDH` and `CDH`
(`CslibFrontier/Crypto/Computational/TwinDH/Strong.lean`).

## Construction and security game

* **Algorithms:** `twinDHKEMKeyGenWordProb` (`x₁, x₂ ← F.sampleExp n d`),
  `twinDHKEMEncapsWordProb` (`y ← F.sampleExp n d`, `Y = y • g`, `K = H(Y, y • X₁, y • X₂)`),
  and `twinDHKEMDecapsFunctionOracle` / `twinDHKEMDecapsWord` (validating `F.isElem`, returning
  `none` outside `Set.range (F.encode d)`).
* **ROM IND-CCA (`twinDHKEMCCAWordGame`, `TwinDHKEMROMINDCCA`):** samples `H`, keys, challenge
  encapsulation, and uniform `keyLen n`-bit random key; `.hash` queries `twinDHKEMROAnswer` (`[]`
  on malformed/out-of-group queries) and `.decaps c` returns `[]` on `c = c⋆` or invalid `c` and
  `encSilentOption encBits (some k)` otherwise.

## Reduction and concrete / asymptotic bounds

`twinDHKEMToStrongTwinDHWord` simulates `.hash` and `.decaps` consistently from a single
simulation table using `≤ 1` `queryTwinDHWord` query per valid `.hash` query (`0` on `.decaps`
and `0` during extraction):
* `isOraclePPTOn_twinDHKEMToStrongTwinDHWord`, `isQueryBounded_twinDHKEMToStrongTwinDHWord`:
  uniform strict oracle-PPT and total `Q`-query preservation.
* `advantage_twinDHKEMCCAWordGame_le`, `advantage_twinDHKEMCCAWordGame_le_expected_inv_order`,
  `advantage_twinDHKEMCCAWordGame_le_cdhWordGame`, `advantage_twinDHKEMCCAWordGame_le_cdhGame`:
  concrete `Q`-query reductions to `StrongTwinDH`, `WordCDH`, and `CDH` (trapdoor simulation from
  `StrongTwinDH` to `CDH` is factored through `strongTwinDHToCDHWord` in
  `CslibFrontier/Crypto/Computational/TwinDH/Strong.lean`).
* `WordCDH.twinDHKEMROMINDCCA`, `CDH.twinDHKEMROMINDCCA`: asymptotic ROM IND-CCA corollaries (the
  intermediate `StrongTwinDH` asymptotic step stays `private` while `StrongTwinDH` remains
  unregistered in `manual/programs-crypto-and-probability/assumptions.md`).

## Scope

This module is an unregistered intermediate step toward #11843, not a registered cited result:
primary-source Cash–Kiltz–Shoup bibliographic/locator verification (`references.bib`),
registration of `StrongTwinDH` in `manual/programs-crypto-and-probability/assumptions.md`, a
checked `CslibFrontierResults/` entry (with separate non-author primary-source review), and
concrete DEM / Hashed ElGamal PKE integration are all deferred to #11843. Material model choices
and deviations here:

* **KEM-only construction:** formalizes the key-encapsulation mechanism alone over canonical
  framed group-element words (`DecodablePrimeOrderGroupFamily`), with no DEM or message-encrypting
  PKE.
* **Single-challenge, single-stage ROM IND-CCA:** `TwinDHKEMROMINDCCA` uses the two-world
  distinguishing advantage `Game.advantage` (twice the hidden-bit guessing bias) with a single
  challenge ciphertext/key pair.
* **Uniform strict PPT adversaries and key-length schedule:** requires `IsOraclePPT encBool`
  adversaries and `ComputableInPolyTime keyLen encUnary encUnary` (`keyLen` unary-computable in
  `n`), rather than non-uniform circuits or concrete `O(Q log q)` runtime bounds.
* **Fair-coin exponent sampling loss:** uses `F.sampleExp n d`, incurring an additive `+ 6 / 2 ^ n`
  loss in `advantage_twinDHKEMCCAWordGame_le` (and `+ 8 / 2 ^ n` total in the `WordCDH`/`CDH`
  bounds when combined with `CslibFrontier/Crypto/Computational/TwinDH/Strong.lean`'s
  `+ 2 / 2 ^ n` reduction loss).
* **Arbitrary setup with polynomial description-length bound:** quantifies over arbitrary
  `setup : ℕ → PMF F.Desc` subject to `(F.encDesc d).length ≤ L n` (`hL`, `hDesc` in
  `WordCDH.twinDHKEMROMINDCCA` and `CDH.twinDHKEMROMINDCCA`, inherited from
  `CslibFrontier/Crypto/Computational/TwinDH/Strong.lean`).
* **Canonical `G³` random oracle and total query budget:** `twinDHKEMROAnswer` returns `[]` on
  malformed or out-of-group `.hash` queries identically across the game and reduction, `.decaps`
  rejects `c = c⋆` or non-group elements with `[]`, and concrete bounds take a single `Q`-query
  budget bounding total `.hash` + `.decaps` queries rather than `.hash` queries separately.

## Main definitions

* `Cslib.Crypto.TwinDHKEMOp`, `Cslib.Crypto.TwinDHKEMChallenge`,
  `Cslib.Crypto.encTwinDHKEMChallenge`
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.TwinDHKEMKeyPair`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.encTwinDHKEMKeyPair`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.TwinDHKEMEncapsOutput`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.encTwinDHKEMEncapsOutput`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.twinDHKEMEncapsWord`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.twinDHKEMDecapsWord`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.twinDHKEMKeyGenWordProb`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.twinDHKEMEncapsWordProb`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.twinDHKEMDecapsFunctionOracle`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.twinDHKEMROAnswer`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.twinDHKEMCCAWordAnswer`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.twinDHKEMCCAWordGameAt`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.twinDHKEMCCAWordGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.TwinDHKEMROMINDCCA`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.twinDHKEMToStrongTwinDHWord`

## Main results

* Correctness and interface equations: `twinDHKEMEncapsWord_ciphertext`,
  `twinDHKEMEncapsWord_key`, `twinDHKEMDecapsWord_encode`, `twinDHKEMDecapsWord_encapsWord`,
  `twinDHKEMDecapsWord_of_not_isElem`, `run_twinDHKEMEncapsWordProb`,
  `run_twinDHKEMDecapsFunctionOracle`, `run_twinDHKEMDecapsFunctionOracle_of_mem_support`,
  `twinDHKEMCCAWordGameAt_eq`, `twinDHKEMCCAWordGame_pure`
* PPT and query certificates: `isPPTOn_twinDHKEMKeyGenWordProb`,
  `isOraclePPTOn_twinDHKEMEncapsWordProb`, `isOraclePPTOn_twinDHKEMDecapsFunctionOracle`,
  `isOraclePPTOn_twinDHKEMToStrongTwinDHWord`, `isQueryBounded_twinDHKEMToStrongTwinDHWord`
* Security reductions: `advantage_twinDHKEMCCAWordGame_le`,
  `advantage_twinDHKEMCCAWordGame_le_expected_inv_order`,
  `advantage_twinDHKEMCCAWordGame_le_cdhWordGame`, `advantage_twinDHKEMCCAWordGame_le_cdhGame`,
  `WordCDH.twinDHKEMROMINDCCA`, `CDH.twinDHKEMROMINDCCA`

## References

* Mathematical background context (primary-source version, locator verification, and registration
  deferred to #11843): D. Cash, E. Kiltz, and V. Shoup, *The Twin Diffie–Hellman Problem and
  Applications*, EUROCRYPT 2008 / *J. Cryptology* 2009.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-- Oracle operations of a word-level ROM IND-CCA adversary against the Twin-DH KEM:
random-oracle hash queries (`hash`) on framed `(Y, Z₁, Z₂)` triples and decapsulation queries
(`decaps`) on candidate ciphertext words. -/
inductive TwinDHKEMOp where
  /-- Evaluate the random oracle `H` at a framed triple `(Y, Z₁, Z₂)`. -/
  | hash
  /-- Decapsulate a candidate ciphertext word `Y`. -/
  | decaps
  deriving DecidableEq

instance : FinEnum TwinDHKEMOp :=
  FinEnum.ofList [.hash, .decaps] (by
    intro x
    cases x <;> simp)

instance : Finite TwinDHKEMOp :=
  Finite.of_injective (fun | .hash => false | .decaps => true) (by
    rintro (_ | _) (_ | _) <;> simp)

/-- Challenge input `(d, X₁, X₂, c⋆, k̂)` of a word-level ROM IND-CCA adversary against the Twin-DH
KEM. -/
structure TwinDHKEMChallenge (F : PrimeOrderGroupFamily) where
  /-- Public parameters selecting the group, its prime order, and its generator. -/
  groupParameters : F.Desc
  /-- Encoded first public key element `X₁`. -/
  leftPublic : List Bool
  /-- Encoded second public key element `X₂`. -/
  rightPublic : List Bool
  /-- Encoded challenge ciphertext `c⋆ = Y⋆`. -/
  ciphertext : List Bool
  /-- Challenge symmetric key word (`kReal` or uniform `kRand` of length `keyLen n`). -/
  key : List Bool

/-- Encoding of `TwinDHKEMChallenge F` via nested `encProd` as the delimited-framed tuple
`(groupParameters, leftPublic, rightPublic, ciphertext, key)` using
`(F.encDesc, encBits, encBits, encBits, encBits)`. -/
enc_structure encTwinDHKEMChallenge (F : PrimeOrderGroupFamily) : TwinDHKEMChallenge F where
  groupParameters : F.encDesc, leftPublic : encBits, rightPublic : encBits,
  ciphertext : encBits, key : encBits

end Cslib.Crypto

end

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Key-pair and encapsulation records -/

/-- Output of fair-coin word-level Twin-DH KEM key generation: encoded public keys `(X₁, X₂)`
paired with sampled secret exponent residues `(x₁, x₂) < F.order d`. -/
structure TwinDHKEMKeyPair where
  /-- Encoded first public key `F.encode d (leftSecret • g)`. -/
  leftPublic : List Bool
  /-- Encoded second public key `F.encode d (rightSecret • g)`. -/
  rightPublic : List Bool
  /-- First secret exponent residue sampled by `PrimeOrderGroupFamily.sampleExp`. -/
  leftSecret : ℕ
  /-- Second secret exponent residue sampled by `PrimeOrderGroupFamily.sampleExp`. -/
  rightSecret : ℕ
  deriving DecidableEq

/-- Encoding of `TwinDHKEMKeyPair` via nested `encProd` as the delimited-framed tuple
`(leftPublic, rightPublic, leftSecret, rightSecret)` using
`(encBits, encBits, encNat, encNat)`, with binary `encNat` secret exponents. -/
enc_structure encTwinDHKEMKeyPair : TwinDHKEMKeyPair where
  leftPublic : encBits, rightPublic : encBits, leftSecret : encNat, rightSecret : encNat

/-- Output of word-level Twin-DH KEM encapsulation: encoded group-element ciphertext `Y` and key
word `H (Y, y • X₁, y • X₂)`. -/
structure TwinDHKEMEncapsOutput where
  /-- Encoded ciphertext `F.encode d (y • g)`. -/
  ciphertext : List Bool
  /-- Encapsulated symmetric key word `List.ofFn (H ⟨y • g, y • X₁, y • X₂⟩)`. -/
  key : List Bool
  deriving DecidableEq

/-- Encoding of `TwinDHKEMEncapsOutput` via `encProd` as the delimited-framed pair
`(ciphertext, key)` using `(encBits, encBits)`. -/
enc_structure encTwinDHKEMEncapsOutput : TwinDHKEMEncapsOutput where
  ciphertext : encBits, key : encBits

variable (F : DecodablePrimeOrderGroupFamily)

@[instance_reducible]
private noncomputable def fintypeCarrier (d : F.Desc) : Fintype (F.Carrier d) :=
  Fintype.ofBijective _ (F.toPrimeOrderGroupFamily.smul_generator_bijective d)

@[instance_reducible]
private noncomputable def fintypeTwinQuery (d : F.Desc) :
    Fintype (TwinDH.TwinQuery (F.Carrier d)) :=
  letI : Fintype (F.Carrier d) := F.fintypeCarrier d
  Fintype.ofEquiv (F.Carrier d × F.Carrier d × F.Carrier d)
    ⟨fun (Y, Z₁, Z₂) => ⟨Y, Z₁, Z₂⟩, fun q => (q.Y, q.Z₁, q.Z₂),
      fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩

/-! ### Honest algorithms, correctness, and PPT certificates -/

/-- Word-level Twin-DH KEM encapsulation for random oracle `H`, public keys `(X₁, X₂)`, and
ephemeral exponent `y`: outputs `F.encode d (y • g)` and `List.ofFn (H ⟨y • g, y • X₁, y • X₂⟩)`.
-/
def twinDHKEMEncapsWord (d : F.Desc) {m : ℕ}
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString m) (X₁ X₂ : F.Carrier d)
    (y : ZMod (F.order d)) : TwinDHKEMEncapsOutput :=
  ⟨F.encode d (y • F.generator d), List.ofFn (H ⟨y • F.generator d, y • X₁, y • X₂⟩)⟩

@[simp] theorem twinDHKEMEncapsWord_ciphertext (d : F.Desc) {m : ℕ}
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString m) (X₁ X₂ : F.Carrier d)
    (y : ZMod (F.order d)) :
    (F.twinDHKEMEncapsWord d H X₁ X₂ y).ciphertext = F.encode d (y • F.generator d) := by
  simp only [twinDHKEMEncapsWord]

@[simp] theorem twinDHKEMEncapsWord_key (d : F.Desc) {m : ℕ}
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString m) (X₁ X₂ : F.Carrier d)
    (y : ZMod (F.order d)) :
    (F.twinDHKEMEncapsWord d H X₁ X₂ y).key =
      List.ofFn (H ⟨y • F.generator d, y • X₁, y • X₂⟩) := by
  simp only [twinDHKEMEncapsWord]

/-- Word-level Twin-DH KEM decapsulation with subgroup validation: decodes `ciphertext` via
`F.decode d`, returning `some (List.ofFn (H ⟨Y, x₁ • Y, x₂ • Y⟩))` on valid group encodings or
`none` when `¬ F.isElem (d, ciphertext)`. -/
def twinDHKEMDecapsWord (d : F.Desc) {m : ℕ}
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString m) (x₁ x₂ : ZMod (F.order d))
    (ciphertext : List Bool) : Option (List Bool) :=
  (F.decode d ciphertext).map fun Y => List.ofFn (H ⟨Y, x₁ • Y, x₂ • Y⟩)

@[simp] theorem twinDHKEMDecapsWord_encode (d : F.Desc) {m : ℕ}
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString m) (x₁ x₂ : ZMod (F.order d))
    (Y : F.Carrier d) :
    F.twinDHKEMDecapsWord d H x₁ x₂ (F.encode d Y) =
      some (List.ofFn (H ⟨Y, x₁ • Y, x₂ • Y⟩)) := by
  simp only [twinDHKEMDecapsWord, F.decode_encode, Option.map_some]

/-- Decapsulating an honestly generated encapsulation under the matching secret keys recovers its
symmetric key word. -/
theorem twinDHKEMDecapsWord_encapsWord (d : F.Desc) {m : ℕ}
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString m) (x₁ x₂ y : ZMod (F.order d)) :
    F.twinDHKEMDecapsWord d H x₁ x₂
        (F.twinDHKEMEncapsWord d H (x₁ • F.generator d) (x₂ • F.generator d) y).ciphertext =
      some (F.twinDHKEMEncapsWord d H (x₁ • F.generator d) (x₂ • F.generator d) y).key := by
  simp only [twinDHKEMDecapsWord, twinDHKEMEncapsWord, F.decode_encode, Option.map_some,
    smul_smul, mul_comm x₁ y, mul_comm x₂ y]

/-- Decapsulation rejects any candidate ciphertext word outside `Set.range (F.encode d)`. -/
theorem twinDHKEMDecapsWord_of_not_isElem (d : F.Desc) {m : ℕ}
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString m) (x₁ x₂ : ZMod (F.order d))
    {ciphertext : List Bool} (hc : F.isElem (d, ciphertext) = false) :
    F.twinDHKEMDecapsWord d H x₁ x₂ ciphertext = none := by
  simp only [twinDHKEMDecapsWord,
    F.decode_eq_none_iff.mpr ((F.isElem_eq_false_iff d ciphertext).mp hc), Option.map_none]

/-- Fair-coin Twin-DH KEM key generation at `(n, d)`: samples `x₁, x₂ ← F.sampleExp n d`. -/
@[expose] noncomputable def twinDHKEMKeyGenWordProb (n : ℕ) (d : F.Desc) :
    ProbComp TwinDHKEMKeyPair := do
  let x₁ ← F.toPrimeOrderGroupFamily.sampleExp n d
  let x₂ ← F.toPrimeOrderGroupFamily.sampleExp n d
  let gWord := F.encode d (F.generator d)
  return ⟨F.smul (d, x₁, gWord), F.smul (d, x₂, gWord), x₁, x₂⟩

/-- Fair-coin Twin-DH KEM encapsulation at `(n, d)`: samples `y ← F.sampleExp n d` and queries
`H` at `encTwinOracleQuery ⟨y • g, y • X₁, y • X₂⟩` for `keyLen n` bits. -/
noncomputable def twinDHKEMEncapsWordProb (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (leftPublic rightPublic : List Bool) : FunctionOracleComp Unit TwinDHKEMEncapsOutput := do
  let y ← ProbOracleComp.sample (F.toPrimeOrderGroupFamily.sampleExp n d)
  let ciphertext := F.smul (d, y, F.encode d (F.generator d))
  let z₁ := F.smul (d, y, leftPublic)
  let z₂ := F.smul (d, y, rightPublic)
  let key ← List.take (keyLen n) <$>
    ProbOracleComp.query ((), encTwinOracleQuery ⟨ciphertext, z₁, z₂⟩)
  return ⟨ciphertext, key⟩

/-- Word-level ROM decapsulation: rejects words failing `F.isElem`, otherwise queries `H` at
`encTwinOracleQuery ⟨ciphertext, x₁ • ciphertext, x₂ • ciphertext⟩` for `keyLen n` bits. -/
def twinDHKEMDecapsFunctionOracle (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (leftSecret rightSecret : ℕ) (ciphertext : List Bool) :
    FunctionOracleComp Unit (Option (List Bool)) :=
  if F.isElem (d, ciphertext) then do
    let z₁ := F.smul (d, leftSecret, ciphertext)
    let z₂ := F.smul (d, rightSecret, ciphertext)
    let key ← List.take (keyLen n) <$>
      ProbOracleComp.query ((), encTwinOracleQuery ⟨ciphertext, z₁, z₂⟩)
    return some key
  else
    return none

/-- Random-oracle reply for `H`: evaluates `H` on canonical framed in-group triples and returns
`[]` on malformed or out-of-group queries. -/
def twinDHKEMROAnswer (d : F.Desc) {m : ℕ}
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString m) (w : List Bool) : List Bool :=
  let q := twinOracleQueryDecoder.decode w
  if encTwinOracleQuery q == w then
    match F.decode d q.base, F.decode d q.first, F.decode d q.second with
    | some Y, some Z₁, some Z₂ => List.ofFn (H ⟨Y, Z₁, Z₂⟩)
    | _, _, _ => []
  else []

theorem twinDHKEMROAnswer_encTwinOracleQuery (d : F.Desc) {m : ℕ}
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString m) (Y Z₁ Z₂ : F.Carrier d) :
    F.twinDHKEMROAnswer d H
        (encTwinOracleQuery ⟨F.encode d Y, F.encode d Z₁, F.encode d Z₂⟩) =
      List.ofFn (H ⟨Y, Z₁, Z₂⟩) := by
  simp only [twinDHKEMROAnswer, twinOracleQueryDecoder.decode_enc, beq_self_eq_true, ↓reduceIte,
    F.decode_encode]

/-- Unframed words failing the `twinOracleQueryDecoder` round-trip check receive `[]`. -/
theorem twinDHKEMROAnswer_of_ne (d : F.Desc) {m : ℕ}
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString m) {w : List Bool}
    (hw : encTwinOracleQuery (twinOracleQueryDecoder.decode w) ≠ w) :
    F.twinDHKEMROAnswer d H w = [] := by
  simp only [twinDHKEMROAnswer, beq_false_of_ne hw, Bool.false_eq_true, ↓reduceIte]

/-- Framed triples with any out-of-group coordinate receive `[]`. -/
theorem twinDHKEMROAnswer_of_decode_eq_none (d : F.Desc) {m : ℕ}
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString m) {w : List Bool}
    (hw : F.decode d (twinOracleQueryDecoder.decode w).base = none ∨
      F.decode d (twinOracleQueryDecoder.decode w).first = none ∨
      F.decode d (twinOracleQueryDecoder.decode w).second = none) :
    F.twinDHKEMROAnswer d H w = [] := by
  rcases hw with h | h | h <;> simp [twinDHKEMROAnswer, h]

/-- `twinDHKEMEncapsWordProb` against `twinDHKEMROAnswer d H` evaluates `twinDHKEMEncapsWord`. -/
theorem run_twinDHKEMEncapsWordProb (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString (keyLen n)) (X₁ X₂ : F.Carrier d) :
    (F.twinDHKEMEncapsWordProb keyLen n d (F.encode d X₁) (F.encode d X₂)).run
        (fun req => pure (F.twinDHKEMROAnswer d H req.2)) =
      (fun y : ℕ =>
        F.twinDHKEMEncapsWord d H X₁ X₂ (y : ZMod (F.order d))) <$>
        F.toPrimeOrderGroupFamily.sampleExp n d := by
  simp only [twinDHKEMEncapsWordProb, twinDHKEMEncapsWord, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure,
    bind_pure_comp, F.smul_encode, twinDHKEMROAnswer_encTwinOracleQuery,
    List.take_of_length_le (by simp only [List.length_ofFn, le_refl] :
      (List.ofFn (H _)).length ≤ keyLen n)]

/-- `twinDHKEMDecapsFunctionOracle` under `twinDHKEMROAnswer` computes `twinDHKEMDecapsWord`. -/
@[simp] theorem run_twinDHKEMDecapsFunctionOracle (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString (keyLen n))
    (leftSecret rightSecret : ℕ) (ciphertext : List Bool) :
    (F.twinDHKEMDecapsFunctionOracle keyLen n d leftSecret rightSecret ciphertext).run
        (fun req => pure (F.twinDHKEMROAnswer d H req.2)) =
      pure (F.twinDHKEMDecapsWord d H
        (leftSecret : ZMod (F.order d)) (rightSecret : ZMod (F.order d)) ciphertext) := by
  cases hdec : F.decode d ciphertext with
  | none =>
    simp only [twinDHKEMDecapsFunctionOracle, isElem, hdec, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, ProbOracleComp.run_pure, twinDHKEMDecapsWord, Option.map_none]
  | some Y =>
    obtain rfl := F.encode_eq_of_decode_eq_some hdec
    simp only [twinDHKEMDecapsFunctionOracle, F.isElem_encode, ↓reduceIte,
      ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure,
      F.smul_encode, twinDHKEMROAnswer_encTwinOracleQuery, ProbOracleComp.run_pure, pure_bind,
      twinDHKEMDecapsWord, F.decode_encode, Option.map_some,
      List.take_of_length_le (by simp only [List.length_ofFn, le_refl] :
        (List.ofFn (H _)).length ≤ keyLen n)]

/-- **Decapsulation correctness**: every supported output of `twinDHKEMKeyGenWordProb` and
`twinDHKEMEncapsWordProb` decapsulates to `some out.key`. -/
theorem run_twinDHKEMDecapsFunctionOracle_of_mem_support (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString (keyLen n)) {keys : TwinDHKEMKeyPair}
    (hkeys : keys ∈ (ProbComp.eval (F.twinDHKEMKeyGenWordProb n d)).support)
    {out : TwinDHKEMEncapsOutput}
    (hout : out ∈ (ProbComp.eval ((F.twinDHKEMEncapsWordProb keyLen n d
      keys.leftPublic keys.rightPublic).run
        fun req => pure (F.twinDHKEMROAnswer d H req.2))).support) :
    (F.twinDHKEMDecapsFunctionOracle keyLen n d keys.leftSecret keys.rightSecret
        out.ciphertext).run (fun req => pure (F.twinDHKEMROAnswer d H req.2)) =
      pure (some out.key) := by
  supp_cases hkeys [twinDHKEMKeyGenWordProb, F.smul_encode] with ⟨x₁, -, x₂, -, rfl⟩
  supp_cases hout [F.run_twinDHKEMEncapsWordProb] with ⟨y, -, rfl⟩
  simp only [run_twinDHKEMDecapsFunctionOracle, twinDHKEMDecapsWord_encapsWord]

/-- `twinDHKEMKeyGenWordProb` is uniform strict PPT in poly-time `(n, d)`. -/
theorem isPPTOn_twinDHKEMKeyGenWordProb {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc) :
    IsPPTOn encIn encTwinDHKEMKeyPair (fun a => F.twinDHKEMKeyGenWordProb (n a) (d a)) := by
  realize_ppt [twinDHKEMKeyGenWordProb]

/-- `twinDHKEMEncapsWordProb` is uniform strict oracle-PPT in poly-time inputs. -/
theorem isOraclePPTOn_twinDHKEMEncapsWordProb {γ : Type} {encIn : γ ↪ List Bool}
    {keyLen : ℕ → ℕ} {n : γ → ℕ} {d : γ → F.Desc} {pk₁ pk₂ : γ → List Bool}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk₁ : ComputableInPolyTime pk₁ encIn encBits)
    (hpk₂ : ComputableInPolyTime pk₂ encIn encBits) :
    IsOraclePPTOn encIn encTwinDHKEMEncapsOutput
      (fun a => F.twinDHKEMEncapsWordProb keyLen (n a) (d a) (pk₁ a) (pk₂ a)) := by
  have _ := encTwinOracleQuery_mk_polyTime
    (by polytime : ComputableInPolyTime (fun p : ℕ × F.Desc × List Bool × List Bool × ℕ =>
      F.smul (p.2.1, p.2.2.2.2, F.encode p.2.1 (F.generator p.2.1)))
      (encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encNat)))) encBits)
    (by polytime : ComputableInPolyTime (fun p : ℕ × F.Desc × List Bool × List Bool × ℕ =>
      F.smul (p.2.1, p.2.2.2.2, p.2.2.1))
      (encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encNat)))) encBits)
    (by polytime : ComputableInPolyTime (fun p : ℕ × F.Desc × List Bool × List Bool × ℕ =>
      F.smul (p.2.1, p.2.2.2.2, p.2.2.2.1))
      (encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encNat)))) encBits)
  realize_ppt [twinDHKEMEncapsWordProb]

/-- `twinDHKEMDecapsFunctionOracle` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_twinDHKEMDecapsFunctionOracle {γ : Type} {encIn : γ ↪ List Bool}
    {keyLen : ℕ → ℕ} {n : γ → ℕ} {d : γ → F.Desc}
    {sk₁ sk₂ : γ → ℕ} {ciphertext : γ → List Bool}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hn : ComputableInPolyTime n encIn encUnary) (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk₁ : ComputableInPolyTime sk₁ encIn encNat) (hsk₂ : ComputableInPolyTime sk₂ encIn encNat)
    (hct : ComputableInPolyTime ciphertext encIn encBits) :
    IsOraclePPTOn encIn (encSilentOption encBits)
      (fun a => F.twinDHKEMDecapsFunctionOracle keyLen (n a) (d a) (sk₁ a) (sk₂ a)
        (ciphertext a)) := by
  have _ := encTwinOracleQuery_mk_polyTime hct
    (by polytime : ComputableInPolyTime (fun a => F.smul (d a, sk₁ a, ciphertext a)) encIn encBits)
    (by polytime : ComputableInPolyTime (fun a => F.smul (d a, sk₂ a, ciphertext a)) encIn encBits)
  realize_ppt [twinDHKEMDecapsFunctionOracle]

/-! ### Word-level ROM IND-CCA game and security definition -/

/-- Word-level ROM IND-CCA oracle answer for the Twin-DH KEM: `.hash w` replies via
`twinDHKEMROAnswer d H w`; `.decaps c` refuses `c = cStar` with `[]` and otherwise encodes
`twinDHKEMDecapsWord d H x₁ x₂ c` via `encSilentOption encBits`. -/
def twinDHKEMCCAWordAnswer (d : F.Desc) {m : ℕ}
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString m)
    (x₁ x₂ : ZMod (F.order d)) (cStar : List Bool) : TwinDHKEMOp × List Bool → List Bool
  | (.hash, w) => F.twinDHKEMROAnswer d H w
  | (.decaps, c) =>
    if c = cStar then []
    else encSilentOption encBits (F.twinDHKEMDecapsWord d H x₁ x₂ c)

@[simp] theorem twinDHKEMCCAWordAnswer_hash (d : F.Desc) {m : ℕ}
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString m)
    (x₁ x₂ : ZMod (F.order d)) (cStar w : List Bool) :
    F.twinDHKEMCCAWordAnswer d H x₁ x₂ cStar (.hash, w) = F.twinDHKEMROAnswer d H w := by
  simp only [twinDHKEMCCAWordAnswer]

@[simp] theorem twinDHKEMCCAWordAnswer_decaps_self (d : F.Desc) {m : ℕ}
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString m)
    (x₁ x₂ : ZMod (F.order d)) (cStar : List Bool) :
    F.twinDHKEMCCAWordAnswer d H x₁ x₂ cStar (.decaps, cStar) = [] := by
  simp only [twinDHKEMCCAWordAnswer, ↓reduceIte]

theorem twinDHKEMCCAWordAnswer_decaps_of_ne (d : F.Desc) {m : ℕ}
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString m)
    (x₁ x₂ : ZMod (F.order d)) {cStar c : List Bool} (hc : c ≠ cStar) :
    F.twinDHKEMCCAWordAnswer d H x₁ x₂ cStar (.decaps, c) =
      encSilentOption encBits (F.twinDHKEMDecapsWord d H x₁ x₂ c) := by
  simp only [twinDHKEMCCAWordAnswer, hc, ↓reduceIte]

/-- Fixed-group fair-coin word-level ROM IND-CCA game for the Twin-DH KEM at parameter `n` and
group `d`. -/
noncomputable def twinDHKEMCCAWordGameAt (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool) (bit : Bool) (n : ℕ)
    (d : F.Desc) : Game :=
  letI : Fintype (F.Carrier d) := F.fintypeCarrier d
  letI : Fintype (TwinDH.TwinQuery (F.Carrier d)) := F.fintypeTwinQuery d
  do
    let H ← Probability.PMF.pi fun _ : TwinDH.TwinQuery (F.Carrier d) =>
      ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))
    let keys ← ProbComp.eval (F.twinDHKEMKeyGenWordProb n d)
    let ⟨cStar, kReal⟩ ← ProbComp.eval
      ((F.twinDHKEMEncapsWordProb keyLen n d keys.leftPublic keys.rightPublic).run
        fun req => pure (F.twinDHKEMROAnswer d H req.2))
    let random ← ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))
    let challenge := encTwinDHKEMChallenge F.toPrimeOrderGroupFamily
      ⟨d, keys.leftPublic, keys.rightPublic, cStar, if bit then kReal else List.ofFn random⟩
    ProbComp.eval ((adversary n challenge).run fun
      | (.hash, w) => pure (F.twinDHKEMROAnswer d H w)
      | (.decaps, c) =>
        if c = cStar then pure []
        else encSilentOption encBits <$>
          (F.twinDHKEMDecapsFunctionOracle keyLen n d keys.leftSecret keys.rightSecret c).run
            fun req => pure (F.twinDHKEMROAnswer d H req.2))

/-- **Fair-coin word-level ROM IND-CCA game** for the Twin-DH KEM over `setup` and symmetric key
length `keyLen`. -/
@[expose] noncomputable def twinDHKEMCCAWordGame (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool) (bit : Bool) (n : ℕ) :
    Game :=
  (setup n).bind (F.twinDHKEMCCAWordGameAt keyLen adversary bit n)

@[simp] theorem twinDHKEMCCAWordGame_pure (d : F.Desc) (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool) (bit : Bool) (n : ℕ) :
    F.twinDHKEMCCAWordGame (fun _ => PMF.pure d) keyLen adversary bit n =
      F.twinDHKEMCCAWordGameAt keyLen adversary bit n d :=
  PMF.pure_bind _ _

/-- **Random-oracle IND-CCA security** of the fair-coin word-level Twin-DH KEM with subgroup
validation and key length `keyLen`: every uniform strict oracle-PPT adversary has negligible
distinguishing advantage between the real-key (`bit = true`) and random-key (`bit = false`) worlds
of `twinDHKEMCCAWordGame`. -/
@[expose] def TwinDHKEMROMINDCCA (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun A n => F.twinDHKEMCCAWordGame setup keyLen A true n)
    (fun A n => F.twinDHKEMCCAWordGame setup keyLen A false n)
    (IsOraclePPT encBool)

/-! ### Strong Twin-DH reduction and efficiency / query certificates -/

private structure TwinDHKEMSimEntry where
  isTwin : Bool
  base : List Bool
  first : List Bool
  second : List Bool
  key : List Bool
  deriving DecidableEq

private enc_structure encTwinDHKEMSimEntry : TwinDHKEMSimEntry where
  isTwin : encBool, base : encBits, first : encBits, second : encBits, key : encBits

private def entryMatch (isTwin : Bool) (base first second : List Bool)
    (e : TwinDHKEMSimEntry) : Bool :=
  e.isTwin == isTwin && e.base == base && (isTwin || (e.first == first && e.second == second))

private noncomputable def simLookup (m : ℕ) (pred : TwinDHKEMSimEntry → Bool)
    (mkEntry : List Bool → TwinDHKEMSimEntry) (wrap : List Bool → List Bool)
    (table : List TwinDHKEMSimEntry) : ProbComp (List Bool × List TwinDHKEMSimEntry) :=
  (table.find? pred).elim
    (do
      let key ← BitString.sampleList m
      return (wrap key, mkEntry key :: table))
    fun e => pure (wrap e.key, table)

private def decodeTwinQuery (d : F.Desc) (w : List Bool) :
    Option (TwinDH.TwinQuery (F.Carrier d)) :=
  let q := twinOracleQueryDecoder.decode w
  if encTwinOracleQuery q == w then
    match F.decode d q.base, F.decode d q.first, F.decode d q.second with
    | some Y, some Z₁, some Z₂ => some ⟨Y, Z₁, Z₂⟩
    | _, _, _ => none
  else none

private theorem decodeTwinQuery_isSome (d : F.Desc) (w : List Bool) :
    (F.decodeTwinQuery d w).isSome =
      ((encTwinOracleQuery (twinOracleQueryDecoder.decode w) == w) &&
        F.isElem (d, (twinOracleQueryDecoder.decode w).base) &&
        F.isElem (d, (twinOracleQueryDecoder.decode w).first) &&
        F.isElem (d, (twinOracleQueryDecoder.decode w).second)) := by
  dsimp only [decodeTwinQuery, isElem]
  cases (encTwinOracleQuery (twinOracleQueryDecoder.decode w) == w)
  · rfl
  · cases F.decode d (twinOracleQueryDecoder.decode w).base <;>
      cases F.decode d (twinOracleQueryDecoder.decode w).first <;>
      cases F.decode d (twinOracleQueryDecoder.decode w).second <;> rfl

private theorem decodeTwinQuery_eq_some {d : F.Desc} {w : List Bool}
    {q : TwinDH.TwinQuery (F.Carrier d)} (h : F.decodeTwinQuery d w = some q) :
    let u := twinOracleQueryDecoder.decode w
    encTwinOracleQuery u = w ∧
      u.base = F.encode d q.Y ∧ u.first = F.encode d q.Z₁ ∧ u.second = F.encode d q.Z₂ := by
  dsimp only [decodeTwinQuery] at h
  split_ifs at h with hfr
  cases hb : F.decode d (twinOracleQueryDecoder.decode w).base <;>
    cases hf : F.decode d (twinOracleQueryDecoder.decode w).first <;>
    cases hs : F.decode d (twinOracleQueryDecoder.decode w).second <;>
    simp_all only [Option.some.injEq, reduceCtorEq]
  subst h
  exact ⟨beq_iff_eq.mp hfr, F.encode_eq_of_decode_eq_some hb,
    F.encode_eq_of_decode_eq_some hf, F.encode_eq_of_decode_eq_some hs⟩

private noncomputable def simWordHandler (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (yStar : List Bool) (req : TwinDHKEMOp × List Bool) (table : List TwinDHKEMSimEntry) :
    FunctionOracleComp Unit (List Bool × List TwinDHKEMSimEntry) :=
  match req with
  | (.hash, w) =>
    let q := twinOracleQueryDecoder.decode w
    if (encTwinOracleQuery q == w) && F.isElem (d, q.base) &&
        F.isElem (d, q.first) && F.isElem (d, q.second) then do
      let isTwin ← queryTwinDHWord q.base q.first q.second
      ProbOracleComp.sample <| simLookup (keyLen n)
        (entryMatch isTwin q.base q.first q.second)
        (fun key => ⟨isTwin, q.base, q.first, q.second, key⟩) id table
    else
      pure ([], table)
  | (.decaps, c) =>
    if !F.isElem (d, c) || c == yStar then
      pure ([], table)
    else
      ProbOracleComp.sample <| simLookup (keyLen n)
        (entryMatch true c [] [])
        (fun key => ⟨true, c, [], [], key⟩)
        (fun key => encSilentOption encBits (some key)) table

private def extractTwinDHWord (d : F.Desc) (yStar : List Bool)
    (table : List TwinDHKEMSimEntry) : List Bool :=
  match table.find? (entryMatch true yStar [] []) with
  | some e => encTwinDHResponse ⟨e.first, e.second⟩
  | none => encTwinDHResponse ⟨F.encode d 0, F.encode d 0⟩

/-- **Strong Twin-DH reduction** from a word-level Twin-DH KEM IND-CCA adversary: on
`input = ⟨n, d, X₁, X₂, Y⋆⟩`, samples a uniform `keyLen n`-bit challenge key, simulates `.hash`
using at most one external `queryTwinDHWord` query per valid `.hash` query, simulates `.decaps`
from the shared table with zero Twin-DH queries, and
extracts the recorded `(Z₁, Z₂)` entry at `Y⋆` (or `(encode 0, encode 0)` if none matched). -/
noncomputable def twinDHKEMToStrongTwinDHWord (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool) :
    F.StrongTwinDHAdversary :=
  fun input => do
    let key ← ProbOracleComp.sample (BitString.sampleList (keyLen input.secParam))
    let challenge := encTwinDHKEMChallenge F.toPrimeOrderGroupFamily
      ⟨input.groupParameters, input.leftPublic, input.rightPublic, input.challengePublic, key⟩
    let (_, finalTable) ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (F.simWordHandler keyLen input.secParam input.groupParameters input.challengePublic))
      (adversary input.secParam challenge)).run []
    return F.extractTwinDHWord input.groupParameters input.challengePublic finalTable

private structure SimCall (F : DecodablePrimeOrderGroupFamily) where
  input : StrongTwinDHInput F.toPrimeOrderGroupFamily
  op : TwinDHKEMOp
  arg : List Bool
  table : List TwinDHKEMSimEntry

private enc_structure encSimCall (G : DecodablePrimeOrderGroupFamily) : SimCall G where
  input : (encStrongTwinDHInput G.toPrimeOrderGroupFamily), op : (encFinEnum TwinDHKEMOp),
  arg : encBits, table : (encList encTwinDHKEMSimEntry)

private theorem isOraclePPTOn_simWordHandler {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    IsOraclePPTOn (encSimCall F) (encProd encBits (encList encTwinDHKEMSimEntry))
      (fun call => F.simWordHandler keyLen call.input.secParam
        call.input.groupParameters call.input.challengePublic (call.op, call.arg) call.table) := by
  have _ : ComputableInPolyTime
      (fun call : SimCall F => encTwinOracleQuery (twinOracleQueryDecoder.decode call.arg))
      (encSimCall F) encBits :=
    (ComputableInPolyTime.id'.encoding_comp (output := encTwinOracleQuery)).comp
      (twinOracleQueryDecoder.computableInPolyTime.comp
        (by polytime : ComputableInPolyTime (fun call : SimCall F => call.arg)
          (encSimCall F) encBits))
  refine IsOraclePPTOn.finite_cases (tag := fun call : SimCall F => call.op)
    (tagEncoding := encFinEnum TwinDHKEMOp)
    (branch := fun op call => F.simWordHandler keyLen call.input.secParam
      call.input.groupParameters call.input.challengePublic (op, call.arg) call.table)
    (by polytime) ?_
  rintro (_ | _) <;> realize_ppt [simWordHandler, simLookup, entryMatch]

private theorem mem_support_simLookup {m : ℕ} {pred : TwinDHKEMSimEntry → Bool}
    {mkEntry : List Bool → TwinDHKEMSimEntry} {wrap : List Bool → List Bool}
    {table : List TwinDHKEMSimEntry} {res : List Bool × List TwinDHKEMSimEntry}
    (h : res ∈ (ProbComp.eval (simLookup m pred mkEntry wrap table)).support) :
    res.2 = table ∨ ∃ k : List Bool, k.length = m ∧ res.2 = mkEntry k :: table := by
  dsimp only [simLookup] at h
  cases hf : table.find? pred with
  | some e =>
    simp only [hf, Option.elim_some, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
    exact Or.inl (congrArg Prod.snd h)
  | none =>
    simp only [hf, Option.elim_none] at h
    supp_cases h [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] with
      ⟨k, hk, rfl⟩
    exact Or.inr ⟨k, hk, rfl⟩

private theorem simWordHandler_step_length_le {keyLen : ℕ → ℕ} {n : ℕ} {d : F.Desc}
    {yStar : List Bool} {req : TwinDHKEMOp × List Bool} {table : List TwinDHKEMSimEntry}
    {res : List Bool × List TwinDHKEMSimEntry}
    (hmem : res ∈ OracleComp.support (F.simWordHandler keyLen n d yStar req table)) :
    res.2 = table ∨ ∃ e, res.2 = e :: table ∧
      (encTwinDHKEMSimEntry e).length ≤ 6 * req.2.length + keyLen n + 14 := by
  rcases req with ⟨_ | _, w⟩ <;> dsimp only [simWordHandler] at hmem
  · rw [← F.decodeTwinQuery_isSome d w] at hmem
    cases hq : F.decodeTwinQuery d w with
    | none =>
      simp only [hq, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hmem
      exact Or.inl (congrArg Prod.snd hmem)
    | some qry =>
      have hlen_q : (twinOracleQueryDecoder.decode w).base.length +
          (twinOracleQueryDecoder.decode w).first.length +
          (twinOracleQueryDecoder.decode w).second.length ≤ w.length :=
        (by enc_len [encTwinOracleQuery_apply] :
          _ ≤ (encTwinOracleQuery (twinOracleQueryDecoder.decode w)).length).trans_eq
          (congrArg List.length (F.decodeTwinQuery_eq_some hq).1)
      simp only [hq, Option.isSome_some, ↓reduceIte] at hmem
      rcases OracleComp.mem_supportWith_bind_iff.mp hmem with ⟨_, _, hb⟩
      change res ∈ OracleComp.support _ at hb
      rw [ProbOracleComp.support_sample] at hb
      exact (mem_support_simLookup hb).imp id fun ⟨k, hk, htab⟩ =>
        ⟨_, htab, by enc_len [encTwinDHKEMSimEntry_apply, hk]⟩
  · split_ifs at hmem
    · exact Or.inl (congrArg Prod.snd hmem)
    · rw [ProbOracleComp.support_sample] at hmem
      exact (mem_support_simLookup hmem).imp id fun ⟨k, hk, htab⟩ =>
        ⟨_, htab, by enc_len [encTwinDHKEMSimEntry_apply, hk]⟩

/-- Uniform strict oracle-PPT certificate for `twinDHKEMToStrongTwinDHWord`. -/
theorem isOraclePPTOn_twinDHKEMToStrongTwinDHWord {keyLen : ℕ → ℕ}
    {adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool}
    (hA : IsOraclePPT encBool adversary)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    IsOraclePPTOn (encStrongTwinDHInput F.toPrimeOrderGroupFamily) encBits
      (F.twinDHKEMToStrongTwinDHWord keyLen adversary) := by
  have hrun := hA.run_interpret_preprocess_open_of_cons_le
    (input := encProd (encStrongTwinDHInput F.toPrimeOrderGroupFamily) encBits)
    (handler := fun c req table => F.simWordHandler keyLen c.1.secParam
      c.1.groupParameters c.1.challengePublic req table)
    (prepare := fun c : StrongTwinDHInput F.toPrimeOrderGroupFamily × List Bool =>
      (c.1.secParam, encTwinDHKEMChallenge F.toPrimeOrderGroupFamily
        ⟨c.1.groupParameters, c.1.leftPublic, c.1.rightPublic, c.1.challengePublic, c.2⟩))
    (entryBound := fun c w => 6 * w.length + keyLen c.1.secParam + 14)
    (entryEncoding := encTwinDHKEMSimEntry)
    (by realize_ppt)
    ((F.isOraclePPTOn_simWordHandler hkeyLen).preprocess
      (prepare := fun (((inp, _), (op, w), tab) :
          (StrongTwinDHInput F.toPrimeOrderGroupFamily × List Bool) ×
            ((TwinDHKEMOp × List Bool) × List TwinDHKEMSimEntry)) =>
        (⟨inp, op, w, tab⟩ : SimCall F))
      (by realize_ppt [encHandlerCall]))
    (initial := fun _ => ([] : List TwinDHKEMSimEntry)) (by realize_ppt)
    (by growth_poly)
    (fun _ _ _ _ hmem => F.simWordHandler_step_length_le hmem)
  have hzero := F.toPrimeOrderGroupFamily.computableInPolyTime_encode_zero
    (enc := encProd (encProd (encStrongTwinDHInput F.toPrimeOrderGroupFamily) encBits)
      (encProd encBool (encList encTwinDHKEMSimEntry)))
    (d := fun p => p.1.1.groupParameters) (by fun_prop)
  realize_ppt [twinDHKEMToStrongTwinDHWord, extractTwinDHWord, entryMatch]

/-- Query preservation for `twinDHKEMToStrongTwinDHWord` (`≤ Q` Twin-DH queries). -/
theorem isQueryBounded_twinDHKEMToStrongTwinDHWord (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool)
    (input : StrongTwinDHInput F.toPrimeOrderGroupFamily) {Q : ℕ}
    (hQ : ∀ key : List Bool, key.length = keyLen input.secParam →
      (adversary input.secParam (encTwinDHKEMChallenge F.toPrimeOrderGroupFamily
        ⟨input.groupParameters, input.leftPublic, input.rightPublic,
          input.challengePublic, key⟩)).IsQueryBounded Q) :
    (F.twinDHKEMToStrongTwinDHWord keyLen adversary input).IsQueryBounded Q := by
  have hhandler : ∀ req table,
      (F.simWordHandler keyLen input.secParam input.groupParameters input.challengePublic req
        table).IsQueryBounded 1 := by
    rintro ⟨_ | _, w⟩ table <;> dsimp only [simWordHandler] <;> split_ifs
    · exact ProbOracleComp.isCostBounded_query_map_bind fun _ =>
        ProbOracleComp.IsQueryBounded.sample _
    · exact .pure _ 1
    · exact .pure _ 1
    · exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 1)
  refine (OracleComp.IsCostBounded.bind_on_support
    (ProbOracleComp.IsQueryBounded.sample (BitString.sampleList (keyLen input.secParam)))
    fun key hkey => ?_).mono (Nat.le_of_eq (Nat.zero_add Q))
  rw [ProbOracleComp.support_sample, BitString.eval_sampleList,
    BitString.mem_support_uniformList_iff] at hkey
  exact (ProbOracleComp.IsCostBounded.run_interpret
    (handler := F.simWordHandler keyLen input.secParam input.groupParameters input.challengePublic)
    (cost := fun _ => 1) (cost' := fun _ => 1) hhandler (hQ key hkey) []).bind_pure

/-! ### Lazy random oracle, programming hop, and table representation -/

private noncomputable def routeToTwinRO (d : F.Desc) {m : ℕ}
    (x₁ x₂ : ZMod (F.order d)) (cStar : F.Carrier d) :
    TwinDHKEMOp × List Bool →
      ProbOracleComp (fun _ : TwinDH.TwinQuery (F.Carrier d) => BitString m) (List Bool)
  | (.hash, w) =>
    match F.decodeTwinQuery d w with
    | some q => List.ofFn <$> ProbOracleComp.query q
    | none => pure []
  | (.decaps, c) =>
    match F.decode d c with
    | some C =>
      if C = cStar then pure []
      else (fun k => encSilentOption encBits (some (List.ofFn k))) <$>
        ProbOracleComp.query ⟨C, x₁ • C, x₂ • C⟩
    | none => pure []

private theorem run_routeToTwinRO (d : F.Desc) {m : ℕ}
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString m)
    (x₁ x₂ : ZMod (F.order d)) (cStar : F.Carrier d) (req : TwinDHKEMOp × List Bool) :
    (F.routeToTwinRO d x₁ x₂ cStar req).run (fun q => pure (H q)) =
      pure (F.twinDHKEMCCAWordAnswer d H x₁ x₂ (F.encode d cStar) req) := by
  rcases req with ⟨_ | _, w⟩
  · dsimp only [routeToTwinRO, twinDHKEMCCAWordAnswer, twinDHKEMROAnswer, decodeTwinQuery]
    split_ifs
    · cases F.decode d (twinOracleQueryDecoder.decode w).base <;>
        cases F.decode d (twinOracleQueryDecoder.decode w).first <;>
        cases F.decode d (twinOracleQueryDecoder.decode w).second <;>
        simp only [ProbOracleComp.run_map, ProbOracleComp.run_query, ProbOracleComp.run_pure,
          map_pure]
    · simp only [ProbOracleComp.run_pure]
  · dsimp only [routeToTwinRO, twinDHKEMCCAWordAnswer, twinDHKEMDecapsWord]
    cases hdec : F.decode d w with
    | none =>
      have hne : w ≠ F.encode d cStar := fun h => by
        simp only [h, F.decode_encode, reduceCtorEq] at hdec
      simp only [ProbOracleComp.run_pure, hne, ↓reduceIte, Option.map_none, encSilentOption_none]
    | some C =>
      obtain rfl := F.encode_eq_of_decode_eq_some hdec
      by_cases hc : C = cStar <;>
        simp [hc, (F.encode_injective d).eq_iff]

private noncomputable def roAdversary (d : F.Desc) (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool)
    (n : ℕ) (x₁ x₂ y : ZMod (F.order d)) (key : BitString (keyLen n)) :
    ProbOracleComp (fun _ : TwinDH.TwinQuery (F.Carrier d) => BitString (keyLen n)) Bool :=
  let g := F.generator d
  let challenge := encTwinDHKEMChallenge F.toPrimeOrderGroupFamily
    ⟨d, F.encode d (x₁ • g), F.encode d (x₂ • g), F.encode d (y • g), List.ofFn key⟩
  ProbOracleComp.simulate (F.routeToTwinRO d x₁ x₂ (y • g)) (adversary n challenge)

private noncomputable def twinDHKEMCCAWordGameGivenExps (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool) (bit : Bool) (n : ℕ)
    (d : F.Desc) (x₁ x₂ y : ZMod (F.order d)) : Game :=
  letI : Fintype (F.Carrier d) := F.fintypeCarrier d
  letI : Fintype (TwinDH.TwinQuery (F.Carrier d)) := F.fintypeTwinQuery d
  let g := F.generator d
  (Probability.PMF.pi fun _ : TwinDH.TwinQuery (F.Carrier d) =>
    ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun H =>
    (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun random =>
      let ⟨cStar, kReal⟩ := F.twinDHKEMEncapsWord d H (x₁ • g) (x₂ • g) y
      let challenge := encTwinDHKEMChallenge F.toPrimeOrderGroupFamily
        ⟨d, F.encode d (x₁ • g), F.encode d (x₂ • g), cStar,
          if bit then kReal else List.ofFn random⟩
      ProbComp.eval ((adversary n challenge).run
        fun req => pure (F.twinDHKEMCCAWordAnswer d H x₁ x₂ cStar req))

private noncomputable def twinDHKEMCCAWordIdealGame (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool) (bit : Bool) (n : ℕ) :
    Game :=
  (setup n).bind fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₁ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₂ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
          F.twinDHKEMCCAWordGameGivenExps keyLen adversary bit n d x₁ x₂ y

/-! ### Table representation invariant and `bad_le_extract` -/

private noncomputable def entryPoint (d : F.Desc) (x₁ x₂ : ZMod (F.order d))
    (e : TwinDHKEMSimEntry) : Option (TwinDH.TwinQuery (F.Carrier d)) :=
  if e.isTwin then
    (F.decode d e.base).map fun C => ⟨C, x₁ • C, x₂ • C⟩
  else
    match F.decode d e.base, F.decode d e.first, F.decode d e.second with
    | some Y, some Z₁, some Z₂ => some ⟨Y, Z₁, Z₂⟩
    | _, _, _ => none

private noncomputable def tableCache (d : F.Desc) (m : ℕ) (x₁ x₂ : ZMod (F.order d))
    (table : List TwinDHKEMSimEntry) (q : TwinDH.TwinQuery (F.Carrier d)) :
    Option (BitString m) :=
  (table.find? fun e => decide (F.entryPoint d x₁ x₂ e = some q)).map
    fun e => BitString.ofList m e.key

private def EntryInv (d : F.Desc) (m : ℕ) (x₁ x₂ : ZMod (F.order d)) (cStar : F.Carrier d)
    (e : TwinDHKEMSimEntry) : Prop :=
  e.key.length = m ∧
  if e.isTwin then
    ∃ Y : F.Carrier d, e.base = F.encode d Y ∧
      (Y = cStar → e.first = F.encode d (x₁ • Y) ∧ e.second = F.encode d (x₂ • Y))
  else
    ∃ Y Z₁ Z₂ : F.Carrier d,
      e.base = F.encode d Y ∧ e.first = F.encode d Z₁ ∧ e.second = F.encode d Z₂ ∧
      ¬ TwinDH.isTwinDH (F.order d) (F.generator d)
        (x₁ • F.generator d) (x₂ • F.generator d) ⟨Y, Z₁, Z₂⟩

private theorem isTwinDH_iff_smul (d : F.Desc) (x₁ x₂ : ZMod (F.order d))
    (qry : TwinDH.TwinQuery (F.Carrier d)) :
    TwinDH.isTwinDH (F.order d) (F.generator d) (x₁ • F.generator d) (x₂ • F.generator d) qry ↔
      qry.Z₁ = x₁ • qry.Y ∧ qry.Z₂ = x₂ • qry.Y := by
  constructor
  · rintro ⟨y, hy, hz₁, hz₂⟩
    simp only [hy, hz₁, hz₂, smul_smul, mul_comm, and_self]
  · rintro ⟨hz₁, hz₂⟩
    obtain ⟨y, hy⟩ := F.smul_generator_surjective d qry.Y
    refine ⟨y, hy.symm, by rw [hz₁, ← hy, smul_smul, smul_smul, mul_comm],
      by rw [hz₂, ← hy, smul_smul, smul_smul, mul_comm]⟩

private theorem find?_entryMatch_eq (d : F.Desc) (m : ℕ) (x₁ x₂ : ZMod (F.order d))
    (cStar : F.Carrier d) (table : List TwinDHKEMSimEntry)
    (hinv : ∀ e ∈ table, F.EntryInv d m x₁ x₂ cStar e)
    (q : TwinDH.TwinQuery (F.Carrier d)) (isTwin : Bool) (first second : List Bool)
    (his : TwinDH.realTwinDHOracle (F.order d) (F.generator d)
      (x₁ • F.generator d) (x₂ • F.generator d) q = isTwin)
    (hfs : isTwin = false → first = F.encode d q.Z₁ ∧ second = F.encode d q.Z₂) :
    table.find? (entryMatch isTwin (F.encode d q.Y) first second) =
      table.find? (fun e => decide (F.entryPoint d x₁ x₂ e = some q)) := by
  refine List.find?_congr rfl fun e he => ?_
  have hent := (hinv e he).2
  cases isTwin <;> cases ht : e.isTwin <;>
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hent
  · obtain ⟨Y', Z₁', Z₂', hb, hf, hs, -⟩ := hent
    obtain ⟨rfl, rfl⟩ := hfs rfl
    cases q
    rw [Bool.eq_iff_iff]
    simp [entryMatch, entryPoint, ht, hb, hf, hs, F.decode_encode, (F.encode_injective d).eq_iff]
  · obtain ⟨Y', hb, -⟩ := hent
    have hne : (⟨Y', x₁ • Y', x₂ • Y'⟩ : TwinDH.TwinQuery (F.Carrier d)) ≠ q := by
      rintro rfl
      have htr := (TwinDH.realTwinDHOracle_eq_true_iff _ _ _ _).mpr
        ((F.isTwinDH_iff_smul d x₁ x₂ ⟨Y', x₁ • Y', x₂ • Y'⟩).mpr ⟨rfl, rfl⟩)
      simp only [htr, Bool.true_eq_false] at his
    simp [entryMatch, entryPoint, ht, hb, F.decode_encode, hne]
  · obtain ⟨Y', Z₁', Z₂', hb, hf, hs, hnt⟩ := hent
    have hne : (⟨Y', Z₁', Z₂'⟩ : TwinDH.TwinQuery (F.Carrier d)) ≠ q :=
      fun h => hnt (h ▸ (TwinDH.realTwinDHOracle_eq_true_iff _ _ _ _).mp his)
    simp [entryMatch, entryPoint, ht, hb, hf, hs, F.decode_encode, hne]
  · obtain ⟨Y', hb, -⟩ := hent
    have hqsmul := (F.isTwinDH_iff_smul d x₁ x₂ q).mp
      ((TwinDH.realTwinDHOracle_eq_true_iff _ _ _ _).mp his)
    cases q
    simp only at hqsmul
    rw [Bool.eq_iff_iff]
    simp only [entryMatch, entryPoint, ht, hb, F.decode_encode, ↓reduceIte, Option.map_some,
      Option.some.injEq, TwinDH.TwinQuery.mk.injEq, Bool.and_eq_true, beq_iff_eq, Bool.true_or,
      and_true, true_and, (F.encode_injective d).eq_iff, hqsmul.1, hqsmul.2, decide_eq_true_eq]
    exact ⟨fun h => h ▸ ⟨rfl, rfl, rfl⟩, And.left⟩

private theorem simWordHandler_invariant (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (x₁ x₂ y : ZMod (F.order d)) (req : TwinDHKEMOp × List Bool)
    (table : List TwinDHKEMSimEntry)
    (hinv : ∀ e ∈ table, F.EntryInv d (keyLen n) x₁ x₂ (y • F.generator d) e)
    (a : List Bool) (table' : List TwinDHKEMSimEntry)
    (hmem : (a, table') ∈ (ProbComp.eval ((F.simWordHandler keyLen n d
      (F.encode d (y • F.generator d)) req table).run
        fun r => pure (F.twinDHFunctionOracle d
          (x₁ • F.generator d) (x₂ • F.generator d) r.2))).support) :
    ∀ e ∈ table', F.EntryInv d (keyLen n) x₁ x₂ (y • F.generator d) e := by
  rcases req with ⟨_ | _, w⟩ <;> dsimp only [simWordHandler] at hmem
  · rw [← F.decodeTwinQuery_isSome d w] at hmem
    cases hq : F.decodeTwinQuery d w with
    | none =>
      exact (by simpa [hq] using hmem : a = [] ∧ table' = table).2 ▸ hinv
    | some q =>
      obtain ⟨-, hb, hf, hs⟩ := F.decodeTwinQuery_eq_some hq
      simp only [hq, Option.isSome_some, ↓reduceIte, hb, hf, hs, ProbOracleComp.run_bind,
        run_queryTwinDHWord_real, twinDHOraclePred_encode, ProbOracleComp.run_sample,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at hmem
      rcases mem_support_simLookup hmem with rfl | ⟨k, hk, rfl⟩
      · exact hinv
      · refine List.forall_mem_cons.mpr ⟨⟨hk, ?_⟩, hinv⟩
        cases hro : TwinDH.realTwinDHOracle (F.order d) (F.generator d)
            (x₁ • F.generator d) (x₂ • F.generator d) q with
        | true =>
          have hsmul := (F.isTwinDH_iff_smul d x₁ x₂ q).mp
            ((TwinDH.realTwinDHOracle_eq_true_iff _ _ _ _).mp hro)
          exact ⟨q.Y, rfl, fun _ => ⟨congrArg (F.encode d) hsmul.1, congrArg (F.encode d) hsmul.2⟩⟩
        | false =>
          exact ⟨q.Y, q.Z₁, q.Z₂, rfl, rfl, rfl, fun h => by
            simp only [(TwinDH.realTwinDHOracle_eq_true_iff _ _ _ _).mpr h,
              Bool.true_eq_false] at hro⟩
  · cases hdec : F.decode d w with
    | none =>
      exact (by simpa [isElem, hdec] using hmem : a = [] ∧ table' = table).2 ▸ hinv
    | some C =>
      obtain rfl := F.encode_eq_of_decode_eq_some hdec
      by_cases hc : C = y • F.generator d
      · exact (by simpa [hc] using hmem : a = [] ∧ table' = table).2 ▸ hinv
      · simp only [F.isElem_encode, Bool.not_true, Bool.false_or, beq_iff_eq,
          (F.encode_injective d).eq_iff, hc, ↓reduceIte, ProbOracleComp.run_sample] at hmem
        rcases mem_support_simLookup hmem with rfl | ⟨k, hk, rfl⟩
        · exact hinv
        · exact List.forall_mem_cons.mpr ⟨⟨hk, ⟨C, rfl, fun h => absurd h hc⟩⟩, hinv⟩

private theorem simWordHandler_step (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (x₁ x₂ y : ZMod (F.order d)) (req : TwinDHKEMOp × List Bool)
    (table : List TwinDHKEMSimEntry)
    (hinv : ∀ e ∈ table, F.EntryInv d (keyLen n) x₁ x₂ (y • F.generator d) e) :
    (ProbComp.eval ((F.simWordHandler keyLen n d (F.encode d (y • F.generator d)) req table).run
      fun r => pure (F.twinDHFunctionOracle d (x₁ • F.generator d) (x₂ • F.generator d) r.2))).map
        (fun p => (p.1, F.tableCache d (keyLen n) x₁ x₂ p.2)) =
      ProbOracleComp.runWith
        (RandomOracle.answer fun _ => PMF.uniformOfFintype (BitString (keyLen n)))
        (F.routeToTwinRO d x₁ x₂ (y • F.generator d) req)
        (F.tableCache d (keyLen n) x₁ x₂ table) := by
  have hlookup {isTwin : Bool} {first second : List Bool} {wrap : List Bool → List Bool}
      {q : TwinDH.TwinQuery (F.Carrier d)}
      (his : TwinDH.realTwinDHOracle (F.order d) (F.generator d)
        (x₁ • F.generator d) (x₂ • F.generator d) q = isTwin)
      (hfs : isTwin = false → first = F.encode d q.Z₁ ∧ second = F.encode d q.Z₂)
      (hpt : ∀ k, F.entryPoint d x₁ x₂ ⟨isTwin, F.encode d q.Y, first, second, k⟩ = some q) :
      (ProbComp.eval (simLookup (keyLen n) (entryMatch isTwin (F.encode d q.Y) first second)
          (fun k => ⟨isTwin, F.encode d q.Y, first, second, k⟩) wrap table)).map
          (fun p => (p.1, F.tableCache d (keyLen n) x₁ x₂ p.2)) =
        (RandomOracle.answer (fun _ => PMF.uniformOfFintype (BitString (keyLen n))) q
          (F.tableCache d (keyLen n) x₁ x₂ table)).map fun p => (wrap (List.ofFn p.1), p.2) := by
    dsimp only [simLookup]
    rw [F.find?_entryMatch_eq d (keyLen n) x₁ x₂ _ table hinv q isTwin first second his hfs]
    cases hf : table.find? (fun e => decide (F.entryPoint d x₁ x₂ e = some q)) with
    | some e =>
      rw [RandomOracle.answer_of_some _ (F.tableCache d (keyLen n) x₁ x₂ table) q
        (BitString.ofList (keyLen n) e.key) (by simp only [tableCache, hf, Option.map_some])]
      simp only [Option.elim_some, ProbComp.eval_pure, PMF.pure_map,
        BitString.ofFn_ofList (hinv e (List.mem_of_find?_eq_some hf)).1]
    | none =>
      rw [RandomOracle.answer_of_none _ _ _ (by simp only [tableCache, hf, Option.map_none])]
      simp only [Option.elim_none, BitString.eval_sampleList, BitString.uniformList, BitString,
        pmf_norm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun k _ => congrArg (PMF.pure ∘ _) ?_
      funext q'
      by_cases hq : q' = q <;> simp [tableCache, hpt, hq, Ne.symm]
  rcases req with ⟨_ | _, w⟩ <;> dsimp only [simWordHandler, routeToTwinRO]
  · rw [← F.decodeTwinQuery_isSome d w]
    cases hq : F.decodeTwinQuery d w with
    | none => simp [ProbOracleComp.runWith_pure]
    | some q =>
      obtain ⟨-, hb, hf, hs⟩ := F.decodeTwinQuery_eq_some hq
      simp only [Option.isSome_some, ↓reduceIte, hb, hf, hs, ProbOracleComp.run_bind,
        run_queryTwinDHWord_real, twinDHOraclePred_encode, ProbOracleComp.run_sample,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query]
      refine hlookup rfl (fun _ => ⟨rfl, rfl⟩) fun _ => ?_
      cases hro : TwinDH.realTwinDHOracle (F.order d) (F.generator d)
          (x₁ • F.generator d) (x₂ • F.generator d) q with
      | true =>
        have hsmul := (F.isTwinDH_iff_smul d x₁ x₂ q).mp
          ((TwinDH.realTwinDHOracle_eq_true_iff _ _ _ _).mp hro)
        simp [entryPoint, F.decode_encode, ← hsmul.1, ← hsmul.2]
      | false => simp [entryPoint, F.decode_encode]
  · cases hdec : F.decode d w with
    | none => simp [isElem, hdec, ProbOracleComp.runWith_pure]
    | some C =>
      obtain rfl := F.encode_eq_of_decode_eq_some hdec
      by_cases hc : C = y • F.generator d
      · simp [hc, ProbOracleComp.runWith_pure]
      · simp only [F.isElem_encode, Bool.not_true, Bool.false_or, beq_iff_eq,
          (F.encode_injective d).eq_iff, hc, ↓reduceIte, ProbOracleComp.run_sample,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
        exact hlookup (q := ⟨C, x₁ • C, x₂ • C⟩)
          ((TwinDH.realTwinDHOracle_eq_true_iff _ _ _ _).mpr
            ((F.isTwinDH_iff_smul d x₁ x₂ _).mpr ⟨rfl, rfl⟩))
          nofun (fun _ => by simp [entryPoint, F.decode_encode])

private theorem extractTwinDHWord_eq_of_bad (d : F.Desc) (m : ℕ) (x₁ x₂ y : ZMod (F.order d))
    (finalTable : List TwinDHKEMSimEntry)
    (hinv : ∀ e ∈ finalTable, F.EntryInv d m x₁ x₂ (y • F.generator d) e)
    (hbad : F.tableCache d m x₁ x₂ finalTable
      ⟨y • F.generator d, x₁ • (y • F.generator d), x₂ • (y • F.generator d)⟩ ≠ none) :
    F.extractTwinDHWord d (F.encode d (y • F.generator d)) finalTable =
      encTwinDHResponse ⟨F.encode d ((x₁ * y) • F.generator d),
        F.encode d ((x₂ * y) • F.generator d)⟩ := by
  let g := F.generator d
  have hfind := F.find?_entryMatch_eq d m x₁ x₂ (y • g) finalTable hinv
    ⟨y • g, x₁ • (y • g), x₂ • (y • g)⟩ true [] []
    ((TwinDH.realTwinDHOracle_eq_true_iff _ _ _ _).mpr
      ((F.isTwinDH_iff_smul d x₁ x₂ _).mpr ⟨rfl, rfl⟩)) nofun
  have hne : finalTable.find? (entryMatch true (F.encode d (y • g)) [] []) ≠ none := by
    rw [hfind]
    simpa only [tableCache, ne_eq, Option.map_eq_none_iff] using hbad
  obtain ⟨e₀, he₀⟩ := Option.ne_none_iff_exists'.mp hne
  have hp := List.find?_some he₀
  simp only [entryMatch, Bool.and_eq_true, beq_iff_eq, Bool.true_or, and_true] at hp
  have hent := (hinv e₀ (List.mem_of_find?_eq_some he₀)).2
  simp only [hp.1, ↓reduceIte] at hent
  obtain ⟨Y, hYb, hstar⟩ := hent
  obtain rfl : Y = y • g := F.encode_injective d (hYb.symm.trans hp.2)
  obtain ⟨hf, hs⟩ := hstar rfl
  simp only [extractTwinDHWord, he₀, hf, hs, smul_smul, g]

private theorem bad_le_extract (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool)
    (n : ℕ) (d : F.Desc) (x₁ x₂ y : ZMod (F.order d)) (key : BitString (keyLen n)) :
    let g := F.generator d
    let challenge := encTwinDHKEMChallenge F.toPrimeOrderGroupFamily
      ⟨d, F.encode d (x₁ • g), F.encode d (x₂ • g), F.encode d (y • g), List.ofFn key⟩
    ((ProbOracleComp.runWith
      (RandomOracle.answer fun _ => PMF.uniformOfFintype (BitString (keyLen n)))
      (F.roAdversary d keyLen adversary n x₁ x₂ y key) (fun _ => none)).toOuterMeasure
        {r | r.2 ⟨y • g, x₁ • (y • g), x₂ • (y • g)⟩ ≠ none}) ≤
      ((ProbComp.eval (((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (F.simWordHandler keyLen n d (F.encode d (y • g)))) (adversary n challenge)).run []).run
          fun req => pure (F.twinDHFunctionOracle d (x₁ • g) (x₂ • g) req.2))).bind
        fun res => PMF.pure (decide (F.extractTwinDHWord d (F.encode d (y • g)) res.2 =
          encTwinDHResponse ⟨F.encode d ((x₁ * y) • g), F.encode d ((x₂ * y) • g)⟩))) true := by
  intro g challenge
  let hSim := fun req table => ProbComp.eval
    ((F.simWordHandler keyLen n d (F.encode d (y • g)) req table).run
      fun r => pure (F.twinDHFunctionOracle d (x₁ • g) (x₂ • g) r.2))
  let inv := fun tab : List TwinDHKEMSimEntry =>
    ∀ e ∈ tab, F.EntryInv d (keyLen n) x₁ x₂ (y • g) e
  have hinv0 : inv [] := by simp [inv]
  have hmap := ProbOracleComp.runWith_map_state_of_invariant hSim
    (fun req => ProbOracleComp.runWith
      (RandomOracle.answer fun _ => PMF.uniformOfFintype (BitString (keyLen n)))
      (F.routeToTwinRO d x₁ x₂ (y • g) req))
    (F.tableCache d (keyLen n) x₁ x₂) inv
    (fun req s hs a s' => F.simWordHandler_invariant keyLen n d x₁ x₂ y req s hs a s')
    (fun req s hs => F.simWordHandler_step keyLen n d x₁ x₂ y req s hs)
    (adversary n challenge) [] hinv0
  rw [roAdversary, ProbOracleComp.runWith_simulate,
    ← show F.tableCache d (keyLen n) x₁ x₂ [] = fun _ => none from rfl, ← hmap,
    PMF.toOuterMeasure_map_apply]
  rw [show ProbComp.eval (((OracleComp.interpret (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (F.simWordHandler keyLen n d (F.encode d (y • g)))) (adversary n challenge)).run []).run
        fun req => pure (F.twinDHFunctionOracle d (x₁ • g) (x₂ • g) req.2)) =
      ProbOracleComp.runWith hSim (adversary n challenge) [] from by
    simp only [hSim, ProbOracleComp.eval_run_eq_evalWith, ProbComp.eval_pure,
      ProbOracleComp.evalWith_run_interpret]
    rfl, ← PMF.toOuterMeasure_apply_singleton]
  refine (le_of_eq (mul_one _).symm).trans
    (Probability.PMF.toOuterMeasure_bind_ge_mul_ennreal _ _ _ _ le_rfl
      fun ⟨a, finalTable⟩ hmem hbad => ?_)
  have hinv := ProbOracleComp.runWith_invariant hSim inv
    (fun req s hs a' s' => F.simWordHandler_invariant keyLen n d x₁ x₂ y req s hs a' s')
    (adversary n challenge) [] hinv0 a finalTable hmem
  simp only [g, PMF.toOuterMeasure_apply_singleton,
    F.extractTwinDHWord_eq_of_bad d (keyLen n) x₁ x₂ y finalTable hinv hbad, decide_true,
    PMF.pure_apply, ↓reduceIte, le_rfl]

/-! ### Concrete and asymptotic ROM IND-CCA security theorems -/

private theorem advantage_twinDHKEMCCAWordIdealGame_le (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool) (n : ℕ) :
    Game.advantage (F.twinDHKEMCCAWordIdealGame setup keyLen adversary true n)
        (F.twinDHKEMCCAWordIdealGame setup keyLen adversary false n) ≤
      Game.succProbability
        (F.strongTwinDHWordGame setup (F.twinDHKEMToStrongTwinDHWord keyLen adversary) n) := by
  simp only [twinDHKEMCCAWordIdealGame, strongTwinDHWordGame, strongTwinDHWordExperiment,
    twinDHKEMToStrongTwinDHWord, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_pure, BitString.eval_sampleList, ProbComp.eval_uniform,
    BitString.uniformList, pmf_norm]
  refine Game.advantage_bind_le_succProbability_bind (setup n) _ _ _ fun d =>
    Game.bind_apply_le_add_bind_apply _ _ _ _ true fun x₁ =>
      Game.bind_apply_le_add_bind_apply _ _ _ _ true fun x₂ =>
        Game.bind_apply_le_add_bind_apply _ _ _ _ true fun y => ?_
  let _ : Fintype (F.Carrier d) := F.fintypeCarrier d
  let _ : Fintype (TwinDH.TwinQuery (F.Carrier d)) := F.fintypeTwinQuery d
  let law := PMF.uniformOfFintype (BitString (keyLen n))
  let g := F.generator d
  let point : TwinDH.TwinQuery (F.Carrier d) := ⟨y • g, x₁ • (y • g), x₂ • (y • g)⟩
  have hrun (H : TwinDH.TwinQuery (F.Carrier d) → BitString (keyLen n))
      (key : BitString (keyLen n)) :
      ProbComp.eval ((adversary n (encTwinDHKEMChallenge F.toPrimeOrderGroupFamily
        ⟨d, F.encode d (x₁ • g), F.encode d (x₂ • g), F.encode d (y • g), List.ofFn key⟩)).run
        fun req => pure (F.twinDHKEMCCAWordAnswer d H x₁ x₂ (F.encode d (y • g)) req)) =
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (H q))
        (F.roAdversary d keyLen adversary n x₁ x₂ y key) := by
    rw [ProbOracleComp.interpret_pure_eq_eval_run]
    simp only [roAdversary, ProbOracleComp.run_simulate, F.run_routeToTwinRO, g]
  have hgame (bit : Bool) : F.twinDHKEMCCAWordGameGivenExps keyLen adversary bit n d x₁ x₂ y =
      law.bind fun key => (ProbOracleComp.runWith (RandomOracle.answer fun _ => law)
        (F.roAdversary d keyLen adversary n x₁ x₂ y key)
        (if bit then Function.update (fun _ => none) point (some key) else fun _ => none)).map
          Prod.fst := by
    cases bit with
    | false =>
      simp only [twinDHKEMCCAWordGameGivenExps, twinDHKEMEncapsWord, Bool.false_eq_true,
        ↓reduceIte, g, hrun, ProbComp.eval_uniform]
      rw [PMF.bind_comm]
      exact congrArg law.bind (funext fun key => by
        simpa only [Probability.PMF.monad_bind_eq_bind, law] using
          RandomOracle.interpret_prob_eq_lazy (fun _ => law)
            (F.roAdversary d keyLen adversary n x₁ x₂ y key))
    | true =>
      let prog := ProbOracleComp.query
        (spec := fun _ : TwinDH.TwinQuery (F.Carrier d) => BitString (keyLen n)) point >>=
        F.roAdversary d keyLen adversary n x₁ x₂ y
      have hpt : (⟨y • g, y • (x₁ • g), y • (x₂ • g)⟩ : TwinDH.TwinQuery (F.Carrier d)) = point :=
        by simp only [point, smul_smul, mul_comm y x₁, mul_comm y x₂]
      simp only [twinDHKEMCCAWordGameGivenExps, twinDHKEMEncapsWord, ↓reduceIte, PMF.bind_const, g,
        hpt, hrun, ProbComp.eval_uniform]
      simpa only [Probability.PMF.monad_bind_eq_bind, law, prog, OracleComp.interpret_bind,
        ProbOracleComp.interpret_query, PMF.pure_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, RandomOracle.answer_of_none _ (fun _ => none) point rfl,
        PMF.map_bind, PMF.bind_map, Function.comp_def] using
        RandomOracle.interpret_prob_eq_lazy (fun _ => law) prog
  rw [hgame true, hgame false]
  simp only [↓reduceIte, Bool.false_eq_true]
  refine Game.bind_apply_le_add_bind_apply _ _ _ _ true fun key => ?_
  obtain ⟨h1, h2⟩ := RandomOracle.programmed_bounds_prob law
    (F.roAdversary d keyLen adversary n x₁ x₂ y key) point key true
  have hbad := F.bad_le_extract keyLen adversary n d x₁ x₂ y key
  exact ⟨h1.trans (add_le_add le_rfl hbad), h2.trans (add_le_add le_rfl hbad)⟩

/-- Unfold `twinDHKEMCCAWordGameAt` into exponent draws and `twinDHKEMCCAWordAnswer`. -/
theorem twinDHKEMCCAWordGameAt_eq (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool)
    (bit : Bool) (n : ℕ) (d : F.Desc) [instQ : Fintype (TwinDH.TwinQuery (F.Carrier d))] :
    F.twinDHKEMCCAWordGameAt keyLen adversary bit n d =
      (ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).bind fun x₁ =>
        (ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).bind fun x₂ =>
          (ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).bind fun y =>
            (Probability.PMF.pi fun _ : TwinDH.TwinQuery (F.Carrier d) =>
              ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun H =>
                (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun random =>
                  let g := F.generator d
                  let out := F.twinDHKEMEncapsWord d H
                    ((x₁ : ZMod (F.order d)) • g) ((x₂ : ZMod (F.order d)) • g)
                    (y : ZMod (F.order d))
                  let challenge := encTwinDHKEMChallenge F.toPrimeOrderGroupFamily
                    ⟨d, F.encode d ((x₁ : ZMod (F.order d)) • g),
                      F.encode d ((x₂ : ZMod (F.order d)) • g), out.ciphertext,
                      if bit then out.key else List.ofFn random⟩
                  ProbComp.eval ((adversary n challenge).run fun req =>
                    pure (F.twinDHKEMCCAWordAnswer d H
                      (x₁ : ZMod (F.order d)) (x₂ : ZMod (F.order d)) out.ciphertext req)) := by
  have hsub : instQ = F.fintypeTwinQuery d := Subsingleton.elim _ _
  subst hsub
  simp only [twinDHKEMCCAWordGameAt, twinDHKEMKeyGenWordProb, F.smul_encode,
    F.run_twinDHKEMEncapsWordProb, twinDHKEMEncapsWord, pmf_norm]
  pmf_swap
  congr 2
  funext ⟨op, w⟩
  cases op with
  | hash => rfl
  | decaps =>
    dsimp only [twinDHKEMCCAWordAnswer]
    rw [F.run_twinDHKEMDecapsFunctionOracle, map_pure]
    split_ifs <;> rfl

private theorem advantage_twinDHKEMCCAWordGame_ideal_le (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool) (bit : Bool) (n : ℕ) :
    Game.advantage (F.twinDHKEMCCAWordGame setup keyLen adversary bit n)
        (F.twinDHKEMCCAWordIdealGame setup keyLen adversary bit n) ≤
      3 / 2 ^ n := by
  simp only [twinDHKEMCCAWordGame, twinDHKEMCCAWordIdealGame]
  peel_binds d
  let _ : Fintype (F.Carrier d) := F.fintypeCarrier d
  let _ : Fintype (TwinDH.TwinQuery (F.Carrier d)) := F.fintypeTwinQuery d
  rw [F.twinDHKEMCCAWordGameAt_eq keyLen adversary bit n d]
  exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_triple_le n d
    (F.twinDHKEMCCAWordGameGivenExps keyLen adversary bit n d)

/-- Unregistered intermediate reduction step toward #11843, not a registered cited result:
bounds the single-challenge word-level Twin-DH KEM ROM IND-CCA distinguishing advantage
(`Game.advantage`, unbudgeted in query count) by `strongTwinDHWordGame` success probability plus
`6 / 2 ^ n` fair-coin `sampleExp` loss (Cash–Kiltz–Shoup registration and PKE/DEM deferred to
#11843). -/
theorem advantage_twinDHKEMCCAWordGame_le (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool) (n : ℕ) :
    Game.advantage (F.twinDHKEMCCAWordGame setup keyLen adversary true n)
        (F.twinDHKEMCCAWordGame setup keyLen adversary false n) ≤
      Game.succProbability
        (F.strongTwinDHWordGame setup (F.twinDHKEMToStrongTwinDHWord keyLen adversary) n) +
      6 / 2 ^ n := by
  game_trans using [F.advantage_twinDHKEMCCAWordGame_ideal_le setup keyLen adversary true n,
    F.advantage_twinDHKEMCCAWordIdealGame_le setup keyLen adversary n,
    F.advantage_twinDHKEMCCAWordGame_ideal_le setup keyLen adversary false n]

/-- Unregistered intermediate step toward #11843: concrete expected-inverse-order word-CDH
(`cdhWordGame`) bound under a total `.hash`/`.decaps` query budget `Q` (`+ 8 / 2 ^ n` fair-coin
`sampleExp` loss). -/
theorem advantage_twinDHKEMCCAWordGame_le_expected_inv_order (setup : ℕ → PMF F.Desc)
    (keyLen : ℕ → ℕ) (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool) {n Q : ℕ}
    (hQ : ∀ d ∈ (setup n).support, ∀ x₁ x₂ y : ZMod (F.order d), ∀ key : List Bool,
      key.length = keyLen n → (adversary n (encTwinDHKEMChallenge F.toPrimeOrderGroupFamily
        ⟨d, F.encode d (x₁ • F.generator d), F.encode d (x₂ • F.generator d),
          F.encode d (y • F.generator d), key⟩)).IsQueryBounded Q) :
    Game.advantage (F.twinDHKEMCCAWordGame setup keyLen adversary true n)
        (F.twinDHKEMCCAWordGame setup keyLen adversary false n) ≤
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
        (F.strongTwinDHToCDHWord (F.twinDHKEMToStrongTwinDHWord keyLen adversary)) n) +
      (Q : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 8 / 2 ^ n :=
  (F.advantage_twinDHKEMCCAWordGame_le setup keyLen adversary n).trans ((add_le_add
    (F.succProbability_strongTwinDHWordGame_le_expected_inv_order setup _ fun d hd x₁ x₂ y =>
      F.isQueryBounded_twinDHKEMToStrongTwinDHWord keyLen adversary _ (hQ d hd x₁ x₂ y))
    le_rfl).trans_eq (by ring_nf))

/-- Unregistered intermediate step toward #11843: concrete word-CDH (`cdhWordGame`) bound over any
positive lower bound `m ≤ F.order d` on `setup n`, with total query budget `Q` (`+ 8 / 2 ^ n`
fair-coin `sampleExp` loss). -/
theorem advantage_twinDHKEMCCAWordGame_le_cdhWordGame (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool) {n m Q : ℕ} (hm0 : 0 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ F.order d)
    (hQ : ∀ d ∈ (setup n).support, ∀ x₁ x₂ y : ZMod (F.order d), ∀ key : List Bool,
      key.length = keyLen n → (adversary n (encTwinDHKEMChallenge F.toPrimeOrderGroupFamily
        ⟨d, F.encode d (x₁ • F.generator d), F.encode d (x₂ • F.generator d),
          F.encode d (y • F.generator d), key⟩)).IsQueryBounded Q) :
    Game.advantage (F.twinDHKEMCCAWordGame setup keyLen adversary true n)
        (F.twinDHKEMCCAWordGame setup keyLen adversary false n) ≤
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
        (F.strongTwinDHToCDHWord (F.twinDHKEMToStrongTwinDHWord keyLen adversary)) n) +
      (Q : ℝ≥0) / (m : ℝ≥0) + 8 / 2 ^ n :=
  (F.advantage_twinDHKEMCCAWordGame_le setup keyLen adversary n).trans ((add_le_add
    (F.succProbability_strongTwinDHWordGame_le setup _ hm0 hm fun d hd x₁ x₂ y =>
      F.isQueryBounded_twinDHKEMToStrongTwinDHWord keyLen adversary _ (hQ d hd x₁ x₂ y))
    le_rfl).trans_eq (by ring_nf))

/-- Unregistered intermediate step toward #11843: concrete typed-CDH (`cdhGame`) bound over any
positive lower bound `m ≤ F.order d` on `setup n`, with total query budget `Q` (`+ 8 / 2 ^ n`
fair-coin `sampleExp` loss). -/
theorem advantage_twinDHKEMCCAWordGame_le_cdhGame (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool) {n m Q : ℕ} (hm0 : 0 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ F.order d)
    (hQ : ∀ d ∈ (setup n).support, ∀ x₁ x₂ y : ZMod (F.order d), ∀ key : List Bool,
      key.length = keyLen n → (adversary n (encTwinDHKEMChallenge F.toPrimeOrderGroupFamily
        ⟨d, F.encode d (x₁ • F.generator d), F.encode d (x₂ • F.generator d),
          F.encode d (y • F.generator d), key⟩)).IsQueryBounded Q) :
    Game.advantage (F.twinDHKEMCCAWordGame setup keyLen adversary true n)
        (F.twinDHKEMCCAWordGame setup keyLen adversary false n) ≤
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhGame setup
        (F.strongTwinDHToTypedCDH (F.twinDHKEMToStrongTwinDHWord keyLen adversary)) n) +
      (Q : ℝ≥0) / (m : ℝ≥0) + 8 / 2 ^ n :=
  (F.advantage_twinDHKEMCCAWordGame_le setup keyLen adversary n).trans ((add_le_add
    (F.succProbability_strongTwinDHWordGame_le_cdhGame setup _ hm0 hm fun d hd x₁ x₂ y =>
      F.isQueryBounded_twinDHKEMToStrongTwinDHWord keyLen adversary _ (hQ d hd x₁ x₂ y))
    le_rfl).trans_eq (by ring_nf))

/-- Asymptotic ROM IND-CCA step from the unregistered intermediate `StrongTwinDH` notion. -/
private theorem twinDHKEMROMINDCCA_of_strongTwinDH {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {keyLen : ℕ → ℕ} (hStrong : F.StrongTwinDH setup)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    F.TwinDHKEMROMINDCCA setup keyLen := by
  intro adversary hA
  have hred := hStrong (F.twinDHKEMToStrongTwinDHWord keyLen adversary)
    (F.isOraclePPTOn_twinDHKEMToStrongTwinDHWord hA hkeyLen)
  negligible using F.advantage_twinDHKEMCCAWordGame_le setup keyLen adversary

/-- Unregistered intermediate step toward #11843, not a registered cited result:
from the registered assumption `WordCDH setup`, derives `F.TwinDHKEMROMINDCCA setup keyLen`
whenever `setup n` produces group descriptions of polynomially bounded bit-length `≤ L n` (`hL`,
`hDesc`) and `keyLen` is unary-polytime, in the KEM-only single-challenge ROM IND-CCA model with
uniform strict oracle-PPT adversaries, canonical `G³` RO answers, and fair-coin `sampleExp` draws
(`+ 8 / 2 ^ n` concrete loss; Cash–Kiltz–Shoup citation/locators, `StrongTwinDH` registration, and
PKE/DEM deferred to #11843). -/
theorem WordCDH.twinDHKEMROMINDCCA {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {keyLen : ℕ → ℕ}
    (hWordCDH : F.toPrimeOrderGroupFamily.WordCDH setup)
    {L : ℕ → ℕ} (hL : PolynomiallyBounded L)
    (hDesc : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ L n)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    F.TwinDHKEMROMINDCCA setup keyLen :=
  twinDHKEMROMINDCCA_of_strongTwinDH (WordCDH.strongTwinDH hWordCDH hL hDesc) hkeyLen

/-- Unregistered intermediate step toward #11843, not a registered cited result:
from the registered assumption `CDH setup`, derives `F.TwinDHKEMROMINDCCA setup keyLen` under
polynomially bounded group descriptions (`hL`, `hDesc`) and unary-polytime `keyLen` via
`CDH.strongTwinDH` (KEM-only single-challenge ROM IND-CCA model, uniform strict oracle-PPT,
canonical `G³` RO answers, fair-coin `sampleExp` draws with `+ 8 / 2 ^ n` concrete loss;
Cash–Kiltz–Shoup citation/locators, registration, and PKE/DEM deferred to #11843). -/
theorem CDH.twinDHKEMROMINDCCA {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {keyLen : ℕ → ℕ} (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    {L : ℕ → ℕ} (hL : PolynomiallyBounded L)
    (hDesc : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ L n)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    F.TwinDHKEMROMINDCCA setup keyLen :=
  twinDHKEMROMINDCCA_of_strongTwinDH (CDH.strongTwinDH hCDH hL hDesc) hkeyLen

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
