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
  have hnone : F.decode d ciphertext = none :=
    F.decode_eq_none_iff.mpr ((F.isElem_eq_false_iff d ciphertext).mp hc)
  simp only [twinDHKEMDecapsWord, hnone, Option.map_none]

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
  unfold twinDHKEMROAnswer
  rw [twinOracleQueryDecoder.decode_enc]
  simp only [beq_self_eq_true, ↓reduceIte, F.decode_encode]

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
  unfold twinDHKEMROAnswer
  dsimp only
  split_ifs
  · rcases hw with h | h | h
    · simp only [h]
    · cases F.decode d (twinOracleQueryDecoder.decode w).base <;> simp only [h]
    · cases F.decode d (twinOracleQueryDecoder.decode w).base <;>
        cases F.decode d (twinOracleQueryDecoder.decode w).first <;> simp only [h]
  · rfl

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
    bind_pure_comp, F.smul_encode, twinDHKEMROAnswer_encTwinOracleQuery]
  refine congrArg (· <$> _) (funext fun y => ?_)
  simp only [List.take_of_length_le (by simp only [List.length_ofFn, le_refl] :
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
    have his : F.isElem (d, ciphertext) = false := by
      simp only [isElem, hdec, Option.isSome_none]
    simp only [twinDHKEMDecapsFunctionOracle, his, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.run_pure, twinDHKEMDecapsWord, hdec, Option.map_none]
  | some Y =>
    have hw : ciphertext = F.encode d Y := F.encode_eq_of_decode_eq_some hdec
    subst hw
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
  isDecaps : Bool
  isTwin : Bool
  base : List Bool
  first : List Bool
  second : List Bool
  key : List Bool
  deriving DecidableEq

private enc_structure encTwinDHKEMSimEntry : TwinDHKEMSimEntry where
  isDecaps : encBool, isTwin : encBool, base : encBits, first : encBits,
  second : encBits, key : encBits

private noncomputable def simHashStep (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (w : List Bool) (table : List TwinDHKEMSimEntry) :
    FunctionOracleComp Unit (List Bool × List TwinDHKEMSimEntry) :=
  let q := twinOracleQueryDecoder.decode w
  if (encTwinOracleQuery q == w) && F.isElem (d, q.base) &&
      F.isElem (d, q.first) && F.isElem (d, q.second) then
    match table.find? fun e =>
        !e.isDecaps && e.base == q.base && e.first == q.first && e.second == q.second with
    | some e => pure (e.key, table)
    | none => do
      let isTwin ← queryTwinDHWord q.base q.first q.second
      if isTwin then
        match table.find? fun e => e.isTwin && e.base == q.base with
        | some e => pure (e.key, table)
        | none => do
          let key ← ProbOracleComp.sample (BitString.sampleList (keyLen n))
          return (key, ⟨false, true, q.base, q.first, q.second, key⟩ :: table)
      else do
        let key ← ProbOracleComp.sample (BitString.sampleList (keyLen n))
        return (key, ⟨false, false, q.base, q.first, q.second, key⟩ :: table)
  else
    pure ([], table)

private noncomputable def simDecapsStep (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (yStar c : List Bool) (table : List TwinDHKEMSimEntry) :
    FunctionOracleComp Unit (List Bool × List TwinDHKEMSimEntry) :=
  if !F.isElem (d, c) || c == yStar then
    pure ([], table)
  else
    match table.find? fun e => e.isTwin && e.base == c with
    | some e => pure (encSilentOption encBits (some e.key), table)
    | none => do
      let key ← ProbOracleComp.sample (BitString.sampleList (keyLen n))
      return (encSilentOption encBits (some key), ⟨true, true, c, [], [], key⟩ :: table)

private noncomputable def simWordHandler (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (yStar : List Bool) (req : TwinDHKEMOp × List Bool) (table : List TwinDHKEMSimEntry) :
    FunctionOracleComp Unit (List Bool × List TwinDHKEMSimEntry) :=
  match req with
  | (.hash, w) => F.simHashStep keyLen n d w table
  | (.decaps, c) => F.simDecapsStep keyLen n d yStar c table

private def extractTwinDHWord (d : F.Desc) (yStar : List Bool)
    (table : List TwinDHKEMSimEntry) : List Bool :=
  match table.find? fun e => !e.isDecaps && e.isTwin && e.base == yStar with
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

private theorem computableInPolyTime_twinOracleQuery_decode_and_enc
    {γ : Type} {enc : γ ↪ List Bool} {w : γ → List Bool}
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => (twinOracleQueryDecoder.decode (w a)).base) enc encBits ∧
    ComputableInPolyTime (fun a => (twinOracleQueryDecoder.decode (w a)).first) enc encBits ∧
    ComputableInPolyTime (fun a => (twinOracleQueryDecoder.decode (w a)).second) enc encBits ∧
    ComputableInPolyTime
      (fun a => encTwinOracleQuery (twinOracleQueryDecoder.decode (w a))) enc encBits := by
  have hdec := twinOracleQueryDecoder.computableInPolyTime.comp hw
  have henc : ComputableInPolyTime encTwinOracleQuery (dec_enc% twinOracleQueryDecoder) encBits :=
    ComputableInPolyTime.id'.encoding_comp
  refine ⟨by polytime, by polytime, by polytime, henc.comp hdec⟩

private theorem isOraclePPTOn_simHashStep {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    IsOraclePPTOn (encSimCall F) (encProd encBits (encList encTwinDHKEMSimEntry))
      (fun call => F.simHashStep keyLen call.input.secParam
        call.input.groupParameters call.arg call.table) := by
  obtain ⟨hbase, hfirst, hsecond, henc⟩ := computableInPolyTime_twinOracleQuery_decode_and_enc
    (enc := encSimCall F) (w := fun call => call.arg) (by polytime)
  have hgrp : ComputableInPolyTime (fun call : SimCall F => call.input.groupParameters)
      (encSimCall F) F.encDesc := by polytime
  have _ := F.computableInPolyTime_isElem_app hgrp hbase
  have _ := F.computableInPolyTime_isElem_app hgrp hfirst
  have _ := F.computableInPolyTime_isElem_app hgrp hsecond
  realize_ppt [simHashStep]

private theorem isOraclePPTOn_simWordHandler {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    IsOraclePPTOn (encSimCall F) (encProd encBits (encList encTwinDHKEMSimEntry))
      (fun call => F.simWordHandler keyLen call.input.secParam
        call.input.groupParameters call.input.challengePublic (call.op, call.arg) call.table) := by
  have _ := F.isOraclePPTOn_simHashStep hkeyLen
  refine IsOraclePPTOn.finite_cases (Operation := Unit) (input := encSimCall F)
    (tagEncoding := encFinEnum TwinDHKEMOp) (tag := fun call => call.op)
    (branch := fun choice call => F.simWordHandler keyLen call.input.secParam
      call.input.groupParameters call.input.challengePublic (choice, call.arg) call.table)
    (by realize_ppt) fun choice => ?_
  cases choice
  · realize_ppt [simWordHandler]
  · have _ := F.computableInPolyTime_isElem_app
      (by polytime : ComputableInPolyTime (fun call : SimCall F => call.input.groupParameters)
        (encSimCall F) F.encDesc)
      (by polytime : ComputableInPolyTime (fun call : SimCall F => call.arg)
        (encSimCall F) encBits)
    realize_ppt [simWordHandler, simDecapsStep]

private theorem simSampleInsert_length_le {m bound : ℕ}
    {mkEntry : List Bool → TwinDHKEMSimEntry} {mkResp : List Bool → List Bool}
    {table : List TwinDHKEMSimEntry} {res : List Bool × List TwinDHKEMSimEntry}
    (hmem : res ∈ OracleComp.support (do
      let key ← ProbOracleComp.sample (BitString.sampleList m)
      return (mkResp key, mkEntry key :: table) :
      FunctionOracleComp Unit (List Bool × List TwinDHKEMSimEntry)))
    (hle : ∀ key : List Bool, key.length = m →
      (encTwinDHKEMSimEntry (mkEntry key)).length ≤ bound) :
    res.2 = table ∨ ∃ e, res.2 = e :: table ∧ (encTwinDHKEMSimEntry e).length ≤ bound := by
  supp_cases hmem with ⟨k, hk, _, rfl⟩
  have hklen : k.length = m := by
    simpa only [ProbOracleComp.support_sample, BitString.eval_sampleList,
      BitString.mem_support_uniformList_iff] using hk
  exact Or.inr ⟨_, rfl, hle k hklen⟩

private theorem simWordHandler_step_length_le {keyLen : ℕ → ℕ} {n : ℕ} {d : F.Desc}
    {yStar : List Bool} {req : TwinDHKEMOp × List Bool} {table : List TwinDHKEMSimEntry}
    {res : List Bool × List TwinDHKEMSimEntry}
    (hmem : res ∈ OracleComp.support (F.simWordHandler keyLen n d yStar req table)) :
    res.2 = table ∨ ∃ e, res.2 = e :: table ∧
      (encTwinDHKEMSimEntry e).length ≤ 6 * req.2.length + keyLen n + 14 := by
  rcases req with ⟨op, w⟩
  cases op with
  | hash =>
    dsimp only [simWordHandler, simHashStep] at hmem
    split_ifs at hmem with hvalid
    · have hweq : encTwinOracleQuery (twinOracleQueryDecoder.decode w) = w := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
        exact hvalid.1.1.1
      have hlen_w : (twinOracleQueryDecoder.decode w).base.length +
          (twinOracleQueryDecoder.decode w).first.length +
          (twinOracleQueryDecoder.decode w).second.length ≤
          (encTwinOracleQuery (twinOracleQueryDecoder.decode w)).length := by
        enc_len [encTwinOracleQuery_apply]
      have hlen_q := hlen_w.trans_eq (congrArg List.length hweq)
      cases hfind : table.find? (fun e => !e.isDecaps &&
          e.base == (twinOracleQueryDecoder.decode w).base &&
          e.first == (twinOracleQueryDecoder.decode w).first &&
          e.second == (twinOracleQueryDecoder.decode w).second) with
      | some e => exact Or.inl (congrArg Prod.snd (hfind ▸ hmem))
      | none =>
        simp only [hfind] at hmem
        rcases OracleComp.mem_supportWith_bind_iff.mp hmem with ⟨b, _, hb⟩
        have hlen_entry : ∀ {isTwin} {k : List Bool}, k.length = keyLen n →
            (encTwinDHKEMSimEntry ⟨false, isTwin, (twinOracleQueryDecoder.decode w).base,
              (twinOracleQueryDecoder.decode w).first, (twinOracleQueryDecoder.decode w).second,
              k⟩).length ≤ 6 * w.length + keyLen n + 14 := fun hk => by
          enc_len [encTwinDHKEMSimEntry_apply, hk]
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hb
          exact simSampleInsert_length_le hb fun _ hk => hlen_entry hk
        | true =>
          simp only [↓reduceIte] at hb
          cases hfind2 : table.find?
              (fun e => e.isTwin && e.base == (twinOracleQueryDecoder.decode w).base) with
          | some e => exact Or.inl (congrArg Prod.snd (hfind2 ▸ hb))
          | none =>
            simp only [hfind2] at hb
            exact simSampleInsert_length_le hb fun _ hk => hlen_entry hk
    · exact Or.inl (congrArg Prod.snd hmem)
  | decaps =>
    dsimp only [simWordHandler, simDecapsStep] at hmem
    split_ifs at hmem
    · exact Or.inl (congrArg Prod.snd hmem)
    · cases hfind : table.find? (fun e => e.isTwin && e.base == w) with
      | some e => exact Or.inl (congrArg Prod.snd (hfind ▸ hmem))
      | none =>
        simp only [hfind] at hmem
        exact simSampleInsert_length_le hmem fun k hk => by
          enc_len [encTwinDHKEMSimEntry_apply, hk]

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
  realize_ppt [twinDHKEMToStrongTwinDHWord, extractTwinDHWord]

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
    rintro ⟨op, w⟩ table
    cases op with
    | hash =>
      dsimp only [simWordHandler, simHashStep]
      split_ifs
      · cases table.find? _
        case some e => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
        case none =>
          refine (OracleComp.IsCostBounded.bind
            ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
              fun isTwin => ?_).mono (Nat.le_of_eq (Nat.add_zero 1))
          cases isTwin
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0
          · simp only [↓reduceIte]
            cases table.find? _
            case some e => exact OracleComp.IsCostBounded.pure _ 0
            case none =>
              exact (ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
    | decaps =>
      dsimp only [simWordHandler, simDecapsStep]
      split_ifs
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
      · cases table.find? _
        case some e => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
        case none =>
          exact ((ProbOracleComp.IsQueryBounded.sample _).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
  refine (OracleComp.IsCostBounded.bind_on_support
    (ProbOracleComp.IsQueryBounded.sample (BitString.sampleList (keyLen input.secParam)))
    fun key hkey => ?_).mono (Nat.le_of_eq (Nat.zero_add Q))
  rw [ProbOracleComp.support_sample, BitString.eval_sampleList,
    BitString.mem_support_uniformList_iff] at hkey
  have hrun := ProbOracleComp.IsCostBounded.run_interpret
    (handler := F.simWordHandler keyLen input.secParam input.groupParameters input.challengePublic)
    (cost := fun _ => 1) (cost' := fun _ => 1) hhandler (hQ key hkey) []
  exact (hrun.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono
    (Nat.le_of_eq (Nat.add_zero Q))

/-! ### Lazy random oracle, programming hop, and table representation -/

private noncomputable def routeToTwinRO (d : F.Desc) {m : ℕ}
    (x₁ x₂ : ZMod (F.order d)) (cStar : F.Carrier d) :
    TwinDHKEMOp × List Bool →
      ProbOracleComp (fun _ : TwinDH.TwinQuery (F.Carrier d) => BitString m) (List Bool)
  | (.hash, w) =>
    let q := twinOracleQueryDecoder.decode w
    if encTwinOracleQuery q == w then
      match F.decode d q.base, F.decode d q.first, F.decode d q.second with
      | some Y, some Z₁, some Z₂ => List.ofFn <$> ProbOracleComp.query ⟨Y, Z₁, Z₂⟩
      | _, _, _ => pure []
    else pure []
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
  · dsimp only [routeToTwinRO, twinDHKEMCCAWordAnswer, twinDHKEMROAnswer]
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
      have hne : w ≠ F.encode d cStar := by
        rintro rfl
        simp only [F.decode_encode, reduceCtorEq] at hdec
      simp only [ProbOracleComp.run_pure, hne, ↓reduceIte, Option.map_none]
      rfl
    | some C =>
      obtain rfl : w = F.encode d C := F.encode_eq_of_decode_eq_some hdec
      by_cases hc : C = cStar
      · subst hc
        simp only [ProbOracleComp.run_pure, ↓reduceIte]
      · have hne : F.encode d C ≠ F.encode d cStar := fun h => hc (F.encode_injective d h)
        simp only [hc, hne, ↓reduceIte, ProbOracleComp.run_map, ProbOracleComp.run_query,
          map_pure, Option.map_some]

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

private noncomputable def twinDHKEMCCAWordIdealGameAt (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool) (bit : Bool) (n : ℕ)
    (d : F.Desc) : Game :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₁ =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₂ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
        F.twinDHKEMCCAWordGameGivenExps keyLen adversary bit n d x₁ x₂ y

private noncomputable def twinDHKEMCCAWordIdealGame (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool) (bit : Bool) (n : ℕ) :
    Game :=
  (setup n).bind (F.twinDHKEMCCAWordIdealGameAt keyLen adversary bit n)

private theorem real_eq_lazy (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool)
    (n : ℕ) (d : F.Desc) (x₁ x₂ y : ZMod (F.order d)) :
    F.twinDHKEMCCAWordGameGivenExps keyLen adversary true n d x₁ x₂ y =
      (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun key =>
        (ProbOracleComp.runWith
          (RandomOracle.answer fun _ => ProbComp.eval (ProbComp.uniform (BitString (keyLen n))))
          (F.roAdversary d keyLen adversary n x₁ x₂ y key)
          (Function.update (fun _ => none)
            ⟨y • F.generator d, x₁ • (y • F.generator d), x₂ • (y • F.generator d)⟩
            (some key))).map Prod.fst := by
  let _ : Fintype (F.Carrier d) := F.fintypeCarrier d
  let _ : Fintype (TwinDH.TwinQuery (F.Carrier d)) := F.fintypeTwinQuery d
  let law := ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))
  let g := F.generator d
  let point : TwinDH.TwinQuery (F.Carrier d) := ⟨y • g, x₁ • (y • g), x₂ • (y • g)⟩
  let prog := ProbOracleComp.query
    (spec := fun _ : TwinDH.TwinQuery (F.Carrier d) => BitString (keyLen n)) point >>=
    F.roAdversary d keyLen adversary n x₁ x₂ y
  have hrun (H : TwinDH.TwinQuery (F.Carrier d) → BitString (keyLen n)) :
      ProbComp.eval ((adversary n (encTwinDHKEMChallenge F.toPrimeOrderGroupFamily
        ⟨d, F.encode d (x₁ • g), F.encode d (x₂ • g), F.encode d (y • g),
          List.ofFn (H ⟨y • g, y • (x₁ • g), y • (x₂ • g)⟩)⟩)).run
        fun req => pure (F.twinDHKEMCCAWordAnswer d H x₁ x₂ (F.encode d (y • g)) req)) =
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (H q)) prog := by
    rw [ProbOracleComp.interpret_pure_eq_eval_run]
    simp only [prog, ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, roAdversary, ProbOracleComp.run_simulate,
      F.run_routeToTwinRO, smul_smul, mul_comm y x₁, mul_comm y x₂, point, g]
  have hlazy := RandomOracle.interpret_prob_eq_lazy (fun _ => law) prog
  simp only [Probability.PMF.monad_bind_eq_bind, law] at hlazy
  simp only [twinDHKEMCCAWordGameGivenExps, twinDHKEMEncapsWord, ↓reduceIte, PMF.bind_const,
    g, hrun]
  rw [hlazy]
  simp only [prog, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    RandomOracle.answer_of_none _ (fun _ => none) point rfl, PMF.map_bind, PMF.bind_map]
  rfl

private theorem ideal_eq_lazy (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool)
    (n : ℕ) (d : F.Desc) (x₁ x₂ y : ZMod (F.order d)) :
    F.twinDHKEMCCAWordGameGivenExps keyLen adversary false n d x₁ x₂ y =
      (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun key =>
        (ProbOracleComp.runWith
          (RandomOracle.answer fun _ => ProbComp.eval (ProbComp.uniform (BitString (keyLen n))))
          (F.roAdversary d keyLen adversary n x₁ x₂ y key) (fun _ => none)).map Prod.fst := by
  let _ : Fintype (F.Carrier d) := F.fintypeCarrier d
  let _ : Fintype (TwinDH.TwinQuery (F.Carrier d)) := F.fintypeTwinQuery d
  let law := ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))
  let g := F.generator d
  simp only [twinDHKEMCCAWordGameGivenExps, twinDHKEMEncapsWord, Bool.false_eq_true, ↓reduceIte]
  rw [PMF.bind_comm]
  refine congrArg law.bind (funext fun key => ?_)
  have hrun (H : TwinDH.TwinQuery (F.Carrier d) → BitString (keyLen n)) :
      ProbComp.eval ((adversary n (encTwinDHKEMChallenge F.toPrimeOrderGroupFamily
        ⟨d, F.encode d (x₁ • g), F.encode d (x₂ • g), F.encode d (y • g),
          List.ofFn key⟩)).run
        fun req => pure (F.twinDHKEMCCAWordAnswer d H x₁ x₂ (F.encode d (y • g)) req)) =
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (H q))
        (F.roAdversary d keyLen adversary n x₁ x₂ y key) := by
    rw [ProbOracleComp.interpret_pure_eq_eval_run]
    simp only [roAdversary, ProbOracleComp.run_simulate, F.run_routeToTwinRO, g]
  have hlazy := RandomOracle.interpret_prob_eq_lazy (fun _ => law)
    (F.roAdversary d keyLen adversary n x₁ x₂ y key)
  simp only [Probability.PMF.monad_bind_eq_bind, law] at hlazy
  simp only [g, hrun]
  exact hlazy

/-! ### Table representation invariant and `bad_le_extract` -/

private noncomputable def entryPoint (d : F.Desc) (x₁ x₂ : ZMod (F.order d))
    (e : TwinDHKEMSimEntry) : Option (TwinDH.TwinQuery (F.Carrier d)) :=
  if e.isDecaps then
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

private def TableInv (d : F.Desc) (m : ℕ) (x₁ x₂ : ZMod (F.order d)) (cStar : F.Carrier d)
    (table : List TwinDHKEMSimEntry) : Prop :=
  (∀ e ∈ table,
    e.key.length = m ∧
    (if e.isDecaps then
      e.isTwin = true ∧ ∃ C : F.Carrier d, e.base = F.encode d C ∧ C ≠ cStar
    else
      ∃ Y Z₁ Z₂ : F.Carrier d,
        e.base = F.encode d Y ∧ e.first = F.encode d Z₁ ∧ e.second = F.encode d Z₂ ∧
        e.isTwin = TwinDH.realTwinDHOracle (F.order d) (F.generator d)
          (x₁ • F.generator d) (x₂ • F.generator d) ⟨Y, Z₁, Z₂⟩)) ∧
  (∀ e ∈ table, e.isDecaps = false → e.isTwin = true →
    ∀ e' ∈ table, e'.isDecaps = true → e'.base ≠ e.base)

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

private theorem entryPoint_eq_some_iff (d : F.Desc) (m : ℕ) (x₁ x₂ : ZMod (F.order d))
    (cStar : F.Carrier d) (table : List TwinDHKEMSimEntry)
    (hinv : F.TableInv d m x₁ x₂ cStar table)
    (e : TwinDHKEMSimEntry) (he : e ∈ table) (q : TwinDH.TwinQuery (F.Carrier d)) :
    F.entryPoint d x₁ x₂ e = some q ↔
      if e.isDecaps then
        e.base = F.encode d q.Y ∧ q.Z₁ = x₁ • q.Y ∧ q.Z₂ = x₂ • q.Y
      else
        e.base = F.encode d q.Y ∧ e.first = F.encode d q.Z₁ ∧ e.second = F.encode d q.Z₂ := by
  have hent := (hinv.1 e he).2
  dsimp only [entryPoint]
  cases hdec : e.isDecaps with
  | true =>
    simp only [hdec, ↓reduceIte] at hent ⊢
    rcases hent with ⟨_, C, hbase, _⟩
    rw [hbase, F.decode_encode, Option.map_some, Option.some.injEq]
    refine ⟨?_, fun ⟨hb, hz₁, hz₂⟩ => ?_⟩
    · rintro rfl
      simp only [and_self]
    obtain rfl := F.encode_injective d hb
    cases q
    simp only at hz₁ hz₂
    simp only [hz₁, hz₂]
  | false =>
    simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hent ⊢
    rcases hent with ⟨Y, Z₁, Z₂, hb, hf, hs, _⟩
    rw [hb, hf, hs, F.decode_encode, F.decode_encode, F.decode_encode]
    cases q
    simp only [Option.some.injEq, TwinDH.TwinQuery.mk.injEq, (F.encode_injective d).eq_iff]

private theorem find?_hash_eq (d : F.Desc) (m : ℕ) (x₁ x₂ : ZMod (F.order d))
    (cStar : F.Carrier d) (table : List TwinDHKEMSimEntry)
    (hinv : F.TableInv d m x₁ x₂ cStar table) (q : TwinDH.TwinQuery (F.Carrier d)) :
    table.find? (fun e => !e.isDecaps && e.base == F.encode d q.Y &&
        e.first == F.encode d q.Z₁ && e.second == F.encode d q.Z₂) =
      if ∃ e ∈ table, e.isDecaps = false ∧
          e.base = F.encode d q.Y ∧ e.first = F.encode d q.Z₁ ∧ e.second = F.encode d q.Z₂ then
        table.find? (fun e => decide (F.entryPoint d x₁ x₂ e = some q))
      else none := by
  split_ifs with hex
  · refine List.find?_congr rfl fun e he => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq,
      F.entryPoint_eq_some_iff d m x₁ x₂ cStar table hinv e he]
    cases hdec : e.isDecaps with
    | false =>
      simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
        Bool.false_eq_true, ↓reduceIte, and_assoc]
    | true =>
      simp only [Bool.not_true, Bool.false_and, ↓reduceIte, Bool.false_eq_true, false_iff]
      rintro ⟨hbase, hz₁, hz₂⟩
      obtain ⟨e₀, he₀, hdec₀, hb₀, hf₀, hs₀⟩ := hex
      have hent₀ := (hinv.1 e₀ he₀).2
      simp only [hdec₀, Bool.false_eq_true, ↓reduceIte] at hent₀
      obtain ⟨Y₀, Z₁₀, Z₂₀, hb', hf', hs', htw'⟩ := hent₀
      have htwin₀ : e₀.isTwin = true := by
        rw [htw', TwinDH.realTwinDHOracle_eq_true_iff, F.encode_injective d (hb'.symm.trans hb₀),
          F.encode_injective d (hf'.symm.trans hf₀), F.encode_injective d (hs'.symm.trans hs₀)]
        exact (F.isTwinDH_iff_smul d x₁ x₂ q).mpr ⟨hz₁, hz₂⟩
      exact hinv.2 e₀ he₀ hdec₀ htwin₀ e he hdec (hbase.trans hb₀.symm)
  · rw [List.find?_eq_none]
    intro e he
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
    rintro ⟨⟨⟨hdec, hb⟩, hf⟩, hs⟩
    exact hex ⟨e, he, hdec, hb, hf, hs⟩

private theorem find?_twin_eq (d : F.Desc) (m : ℕ) (x₁ x₂ : ZMod (F.order d))
    (cStar : F.Carrier d) (table : List TwinDHKEMSimEntry)
    (hinv : F.TableInv d m x₁ x₂ cStar table) (Y : F.Carrier d) :
    table.find? (fun e => e.isTwin && e.base == F.encode d Y) =
      table.find? (fun e =>
        decide (F.entryPoint d x₁ x₂ e = some ⟨Y, x₁ • Y, x₂ • Y⟩)) := by
  refine List.find?_congr rfl fun e he => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, F.entryPoint_eq_some_iff d m x₁ x₂ cStar table hinv e he]
  have hent := (hinv.1 e he).2
  cases hdec : e.isDecaps with
  | true =>
    simp only [hdec, ↓reduceIte] at hent ⊢
    simp only [hent.1, Bool.true_and, beq_iff_eq, and_true]
  | false =>
    simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hent ⊢
    obtain ⟨Y', Z₁', Z₂', hb, hf, hs, htw⟩ := hent
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨ht, hby⟩
      have hY : Y' = Y := F.encode_injective d (hb.symm.trans hby)
      subst hY
      rw [htw, TwinDH.realTwinDHOracle_eq_true_iff, F.isTwinDH_iff_smul] at ht
      dsimp only at ht
      exact ⟨hby, by rw [hf, ht.1], by rw [hs, ht.2]⟩
    · rintro ⟨hby, hfz₁, hsz₂⟩
      have hY : Y' = Y := F.encode_injective d (hb.symm.trans hby)
      have hZ₁ : Z₁' = x₁ • Y := F.encode_injective d (hf.symm.trans hfz₁)
      have hZ₂ : Z₂' = x₂ • Y := F.encode_injective d (hs.symm.trans hsz₂)
      subst hY hZ₁ hZ₂
      refine ⟨?_, hby⟩
      rw [htw, TwinDH.realTwinDHOracle_eq_true_iff, F.isTwinDH_iff_smul]
      exact ⟨rfl, rfl⟩

private theorem tableCache_cons (d : F.Desc) (m : ℕ) (x₁ x₂ : ZMod (F.order d))
    (e : TwinDHKEMSimEntry) (table : List TwinDHKEMSimEntry)
    (q₀ : TwinDH.TwinQuery (F.Carrier d)) (k : BitString m)
    (heq_pt : F.entryPoint d x₁ x₂ e = some q₀) (hek : e.key = List.ofFn k) :
    F.tableCache d m x₁ x₂ (e :: table) =
      Function.update (F.tableCache d m x₁ x₂ table) q₀ (some k) := by
  funext q
  by_cases hq : q = q₀
  · subst hq
    simp only [tableCache, List.find?_cons, heq_pt, decide_true, Option.map_some, hek,
      BitString.ofList_ofFn, Function.update_self]
  · simp only [tableCache, List.find?_cons, heq_pt, Option.some.injEq,
      decide_eq_false (Ne.symm hq), Function.update_of_ne hq]

private theorem mem_support_simSampleInsert {α : Type} {m : ℕ}
    {mk : List Bool → α × List TwinDHKEMSimEntry} {a : α} {table' : List TwinDHKEMSimEntry}
    {oracle : Unit × List Bool → ProbComp (List Bool)}
    (hmem : (a, table') ∈ (ProbComp.eval ((do
        let key ← ProbOracleComp.sample (BitString.sampleList m)
        return mk key :
      FunctionOracleComp Unit (α × List TwinDHKEMSimEntry)).run oracle)).support) :
    ∃ k : List Bool, k.length = m ∧ mk k = (a, table') := by
  supp_cases hmem [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
    BitString.eval_sampleList, BitString.mem_support_uniformList_iff] with ⟨k, hk, h⟩
  exact ⟨k, hk, h.symm⟩

private theorem tableInv_cons_hash (d : F.Desc) (m : ℕ) (x₁ x₂ : ZMod (F.order d))
    (cStar : F.Carrier d) (table : List TwinDHKEMSimEntry)
    (hinv : F.TableInv d m x₁ x₂ cStar table) (Y Z₁ Z₂ : F.Carrier d)
    (isTwin : Bool) (htw : TwinDH.realTwinDHOracle (F.order d) (F.generator d)
      (x₁ • F.generator d) (x₂ • F.generator d) ⟨Y, Z₁, Z₂⟩ = isTwin)
    (hnone : isTwin = true →
      table.find? (fun e => e.isTwin && e.base == F.encode d Y) = none)
    {k : List Bool} (hklen : k.length = m) :
    F.TableInv d m x₁ x₂ cStar
      (⟨false, isTwin, F.encode d Y, F.encode d Z₁, F.encode d Z₂, k⟩ :: table) := by
  refine ⟨fun e he => ?_, fun e he hdec htw' e' he' hdec' hbe => ?_⟩
  · rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hklen, ⟨Y, Z₁, Z₂, rfl, rfl, rfl, htw.symm⟩⟩
    · exact hinv.1 e he
  · rcases List.mem_cons.mp he with rfl | he <;> rcases List.mem_cons.mp he' with rfl | he'
    · exact absurd hdec' (by simp only [Bool.false_eq_true, not_false_eq_true])
    · have he'_tw : e'.isTwin = true := by
        have h' := (hinv.1 e' he').2
        simp only [hdec', ↓reduceIte] at h'
        exact h'.1
      exact absurd (by simp only [he'_tw, hbe, beq_self_eq_true, Bool.true_and])
        (List.find?_eq_none.mp (hnone htw') e' he')
    · exact absurd hdec' (by simp only [Bool.false_eq_true, not_false_eq_true])
    · exact hinv.2 e he hdec htw' e' he' hdec' hbe

private theorem simHashStep_invariant (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (x₁ x₂ y : ZMod (F.order d)) (w : List Bool) (table : List TwinDHKEMSimEntry)
    (hinv : F.TableInv d (keyLen n) x₁ x₂ (y • F.generator d) table)
    (a : List Bool) (table' : List TwinDHKEMSimEntry)
    (hmem : (a, table') ∈ (ProbComp.eval ((F.simHashStep keyLen n d w table).run
      fun r => pure (F.twinDHFunctionOracle d
        (x₁ • F.generator d) (x₂ • F.generator d) r.2))).support) :
    F.TableInv d (keyLen n) x₁ x₂ (y • F.generator d) table' := by
  dsimp only [simHashStep] at hmem
  by_cases hvalid :
      ((encTwinOracleQuery (twinOracleQueryDecoder.decode w) == w) &&
        F.isElem (d, (twinOracleQueryDecoder.decode w).base) &&
        F.isElem (d, (twinOracleQueryDecoder.decode w).first) &&
        F.isElem (d, (twinOracleQueryDecoder.decode w).second)) = true
  · simp only [hvalid, ↓reduceIte] at hmem
    simp only [Bool.and_eq_true] at hvalid
    obtain ⟨Y, _, hYe⟩ := F.exists_decode_eq_some_of_isElem hvalid.1.1.2
    obtain ⟨Z₁, _, hZ₁e⟩ := F.exists_decode_eq_some_of_isElem hvalid.1.2
    obtain ⟨Z₂, _, hZ₂e⟩ := F.exists_decode_eq_some_of_isElem hvalid.2
    rw [← hYe, ← hZ₁e, ← hZ₂e] at hmem
    cases hfind : table.find? (fun e => !e.isDecaps && e.base == F.encode d Y &&
        e.first == F.encode d Z₁ && e.second == F.encode d Z₂) with
    | some e =>
      simp only [hfind, ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem
      exact hmem.2 ▸ hinv
    | none =>
      simp only [hfind, ProbOracleComp.run_bind, run_queryTwinDHWord_real,
        twinDHOraclePred_encode, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at hmem
      by_cases htw : TwinDH.realTwinDHOracle (F.order d) (F.generator d)
          (x₁ • F.generator d) (x₂ • F.generator d) ⟨Y, Z₁, Z₂⟩ = true
      · simp only [htw, ↓reduceIte] at hmem
        cases hfind2 : table.find? (fun e => e.isTwin && e.base == F.encode d Y) with
        | some e =>
          simp only [hfind2, ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hmem
          exact hmem.2 ▸ hinv
        | none =>
          simp only [hfind2] at hmem
          obtain ⟨k, hklen, hmk⟩ := mem_support_simSampleInsert hmem
          exact (Prod.mk.inj hmk).2 ▸ F.tableInv_cons_hash d (keyLen n) x₁ x₂ _ table hinv
            Y Z₁ Z₂ true htw (fun _ => hfind2) hklen
      · simp only [htw, Bool.false_eq_true, ↓reduceIte] at hmem
        obtain ⟨k, hklen, hmk⟩ := mem_support_simSampleInsert hmem
        exact (Prod.mk.inj hmk).2 ▸ F.tableInv_cons_hash d (keyLen n) x₁ x₂ _ table hinv
          Y Z₁ Z₂ false (Bool.eq_false_iff.mpr htw) (fun h => absurd h Bool.false_ne_true) hklen
  · simp only [hvalid, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    exact hmem.2 ▸ hinv

private theorem simDecapsStep_invariant (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (x₁ x₂ y : ZMod (F.order d)) (w : List Bool) (table : List TwinDHKEMSimEntry)
    (hinv : F.TableInv d (keyLen n) x₁ x₂ (y • F.generator d) table)
    (a : List Bool) (table' : List TwinDHKEMSimEntry)
    (hmem : (a, table') ∈ (ProbComp.eval ((F.simDecapsStep keyLen n d
      (F.encode d (y • F.generator d)) w table).run
        fun r => pure (F.twinDHFunctionOracle d
          (x₁ • F.generator d) (x₂ • F.generator d) r.2))).support) :
    F.TableInv d (keyLen n) x₁ x₂ (y • F.generator d) table' := by
  dsimp only [simDecapsStep] at hmem
  by_cases hbad : (!F.isElem (d, w) || w == F.encode d (y • F.generator d)) = true
  · simp only [hbad, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    exact hmem.2 ▸ hinv
  · have hbad' : (!F.isElem (d, w) || w == F.encode d (y • F.generator d)) = false :=
      Bool.eq_false_iff.mpr hbad
    simp only [hbad', Bool.false_eq_true, ↓reduceIte] at hmem
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad'
    obtain ⟨C, _, rfl⟩ := F.exists_decode_eq_some_of_isElem hbad'.1
    have hCne : C ≠ y • F.generator d := fun h => by
      simp only [h, beq_self_eq_true, Bool.true_eq_false] at hbad'
      exact hbad'.2
    cases hfind : table.find? (fun e => e.isTwin && e.base == F.encode d C) with
    | some e =>
      simp only [hfind, ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem
      exact hmem.2 ▸ hinv
    | none =>
      simp only [hfind] at hmem
      obtain ⟨k, hklen, hmk⟩ := mem_support_simSampleInsert hmem
      rw [← (Prod.mk.inj hmk).2]
      refine ⟨fun e he => ?_, fun e he hdec htw e' he' hdec' hbe => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he
        · simp only [hklen, ↓reduceIte, true_and]
          exact ⟨C, rfl, hCne⟩
        · exact hinv.1 e he
      rcases List.mem_cons.mp he with rfl | he <;> rcases List.mem_cons.mp he' with rfl | he'
      · exact absurd hdec (by simp only [Bool.true_eq_false, not_false_eq_true])
      · exact absurd hdec (by simp only [Bool.true_eq_false, not_false_eq_true])
      · exact absurd (by simp only [htw, ← hbe, beq_self_eq_true, Bool.and_self])
          (List.find?_eq_none.mp hfind e he)
      · exact hinv.2 e he hdec htw e' he' hdec' hbe

private theorem simWordHandler_invariant (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (x₁ x₂ y : ZMod (F.order d)) (req : TwinDHKEMOp × List Bool)
    (table : List TwinDHKEMSimEntry)
    (hinv : F.TableInv d (keyLen n) x₁ x₂ (y • F.generator d) table)
    (a : List Bool) (table' : List TwinDHKEMSimEntry)
    (hmem : (a, table') ∈ (ProbComp.eval ((F.simWordHandler keyLen n d
      (F.encode d (y • F.generator d)) req table).run
        fun r => pure (F.twinDHFunctionOracle d
          (x₁ • F.generator d) (x₂ • F.generator d) r.2))).support) :
    F.TableInv d (keyLen n) x₁ x₂ (y • F.generator d) table' := by
  rcases req with ⟨op, w⟩
  cases op with
  | hash => exact F.simHashStep_invariant keyLen n d x₁ x₂ y w table hinv a table' hmem
  | decaps => exact F.simDecapsStep_invariant keyLen n d x₁ x₂ y w table hinv a table' hmem

private theorem simCacheHit_step (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (x₁ x₂ y : ZMod (F.order d)) (table : List TwinDHKEMSimEntry)
    (hinv : F.TableInv d (keyLen n) x₁ x₂ (y • F.generator d) table)
    (q : TwinDH.TwinQuery (F.Carrier d)) (e : TwinDHKEMSimEntry)
    (hfind : table.find? (fun e => decide (F.entryPoint d x₁ x₂ e = some q)) = some e)
    (wrap : List Bool → List Bool) :
    (ProbComp.eval ((pure (wrap e.key, table) :
      FunctionOracleComp Unit (List Bool × List TwinDHKEMSimEntry)).run
        fun r => pure
          (F.twinDHFunctionOracle d (x₁ • F.generator d) (x₂ • F.generator d) r.2))).map
      (fun p => (p.1, F.tableCache d (keyLen n) x₁ x₂ p.2)) =
    (RandomOracle.answer (fun _ => ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))) q
      (F.tableCache d (keyLen n) x₁ x₂ table)).map fun p => (wrap (List.ofFn p.1), p.2) := by
  simp only [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_map,
    RandomOracle.answer_of_some _ _ _ _ (show F.tableCache d (keyLen n) x₁ x₂ table q =
      some (BitString.ofList (keyLen n) e.key) by simp only [tableCache, hfind, Option.map_some]),
    BitString.ofFn_ofList (hinv.1 e (List.mem_of_find?_eq_some hfind)).1]

private theorem simSampleInsert_step (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (x₁ x₂ : ZMod (F.order d)) (table : List TwinDHKEMSimEntry)
    (q : TwinDH.TwinQuery (F.Carrier d))
    (hcache : F.tableCache d (keyLen n) x₁ x₂ table q = none)
    (mkEntry : List Bool → TwinDHKEMSimEntry)
    (hpt : ∀ k : BitString (keyLen n), F.entryPoint d x₁ x₂ (mkEntry (List.ofFn k)) = some q)
    (hkey : ∀ k : BitString (keyLen n), (mkEntry (List.ofFn k)).key = List.ofFn k)
    (wrap : List Bool → List Bool) :
    (ProbComp.eval (((do
        let key ← ProbOracleComp.sample (BitString.sampleList (keyLen n))
        return (wrap key, mkEntry key :: table) :
      FunctionOracleComp Unit (List Bool × List TwinDHKEMSimEntry))).run
        fun r => pure (F.twinDHFunctionOracle d (x₁ • F.generator d) (x₂ • F.generator d) r.2))).map
      (fun p => (p.1, F.tableCache d (keyLen n) x₁ x₂ p.2)) =
    (RandomOracle.answer (fun _ => ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))) q
      (F.tableCache d (keyLen n) x₁ x₂ table)).map fun p => (wrap (List.ofFn p.1), p.2) := by
  rw [RandomOracle.answer_of_none _ _ _ hcache]
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
    ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, BitString.uniformList,
    BitString, ProbComp.eval_uniform, PMF.map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun k _ => ?_
  exact congrArg (fun tc => PMF.pure (wrap (List.ofFn k), tc))
    (F.tableCache_cons d (keyLen n) x₁ x₂ _ table q k (hpt k) (hkey k))

private theorem simHashStep_step_invalid (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (x₁ x₂ y : ZMod (F.order d)) (w : List Bool) (table : List TwinDHKEMSimEntry)
    (hvalid : ¬((encTwinOracleQuery (twinOracleQueryDecoder.decode w) == w) &&
        F.isElem (d, (twinOracleQueryDecoder.decode w).base) &&
        F.isElem (d, (twinOracleQueryDecoder.decode w).first) &&
        F.isElem (d, (twinOracleQueryDecoder.decode w).second)) = true) :
    (ProbComp.eval ((F.simHashStep keyLen n d w table).run
      fun r => pure (F.twinDHFunctionOracle d (x₁ • F.generator d) (x₂ • F.generator d) r.2))).map
        (fun p => (p.1, F.tableCache d (keyLen n) x₁ x₂ p.2)) =
      ProbOracleComp.runWith
        (RandomOracle.answer fun _ => ProbComp.eval (ProbComp.uniform (BitString (keyLen n))))
        (F.routeToTwinRO d x₁ x₂ (y • F.generator d) (.hash, w))
        (F.tableCache d (keyLen n) x₁ x₂ table) := by
  dsimp only [simHashStep, routeToTwinRO]
  simp only [hvalid, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure,
    PMF.pure_map]
  simp only [Bool.and_eq_true, beq_iff_eq, F.isElem_eq_true_iff, not_and] at hvalid
  by_cases h1 : encTwinOracleQuery (twinOracleQueryDecoder.decode w) = w
  · simp only [h1, beq_self_eq_true, ↓reduceIte]
    cases h2 : F.decode d (twinOracleQueryDecoder.decode w).base
    · simp only [ProbOracleComp.runWith_pure]
    · cases h3 : F.decode d (twinOracleQueryDecoder.decode w).first
      · simp only [ProbOracleComp.runWith_pure]
      · have h4 : F.decode d (twinOracleQueryDecoder.decode w).second = none :=
          F.decode_eq_none_iff.mpr fun hmem =>
            hvalid ⟨⟨h1, ⟨_, (F.encode_eq_of_decode_eq_some h2).symm⟩⟩,
              ⟨_, (F.encode_eq_of_decode_eq_some h3).symm⟩⟩
              (by simpa only [Set.mem_range] using hmem)
        simp only [h4, ProbOracleComp.runWith_pure]
  · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure]

private theorem simHashInsert_step (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (x₁ x₂ : ZMod (F.order d)) (table : List TwinDHKEMSimEntry) (Y Z₁ Z₂ : F.Carrier d)
    (isTwin : Bool)
    (hcache : F.tableCache d (keyLen n) x₁ x₂ table ⟨Y, Z₁, Z₂⟩ = none) :
    (ProbComp.eval (((do
        let key ← ProbOracleComp.sample (BitString.sampleList (keyLen n))
        return (key, ⟨false, isTwin, F.encode d Y, F.encode d Z₁, F.encode d Z₂, key⟩ :: table) :
      FunctionOracleComp Unit (List Bool × List TwinDHKEMSimEntry))).run
        fun r => pure (F.twinDHFunctionOracle d (x₁ • F.generator d) (x₂ • F.generator d) r.2))).map
      (fun p => (p.1, F.tableCache d (keyLen n) x₁ x₂ p.2)) =
    (RandomOracle.answer (fun _ => ProbComp.eval (ProbComp.uniform (BitString (keyLen n))))
      ⟨Y, Z₁, Z₂⟩ (F.tableCache d (keyLen n) x₁ x₂ table)).map fun p => (List.ofFn p.1, p.2) :=
  F.simSampleInsert_step keyLen n d x₁ x₂ table ⟨Y, Z₁, Z₂⟩ hcache
    (fun key => ⟨false, isTwin, F.encode d Y, F.encode d Z₁, F.encode d Z₂, key⟩)
    (fun _ => by simp only [entryPoint, Bool.false_eq_true, ↓reduceIte, F.decode_encode])
    (fun _ => rfl) id

private theorem simHashStep_step (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (x₁ x₂ y : ZMod (F.order d)) (w : List Bool) (table : List TwinDHKEMSimEntry)
    (hinv : F.TableInv d (keyLen n) x₁ x₂ (y • F.generator d) table) :
    (ProbComp.eval ((F.simHashStep keyLen n d w table).run
      fun r => pure (F.twinDHFunctionOracle d (x₁ • F.generator d) (x₂ • F.generator d) r.2))).map
        (fun p => (p.1, F.tableCache d (keyLen n) x₁ x₂ p.2)) =
      ProbOracleComp.runWith
        (RandomOracle.answer fun _ => ProbComp.eval (ProbComp.uniform (BitString (keyLen n))))
        (F.routeToTwinRO d x₁ x₂ (y • F.generator d) (.hash, w))
        (F.tableCache d (keyLen n) x₁ x₂ table) := by
  by_cases hvalid :
      ((encTwinOracleQuery (twinOracleQueryDecoder.decode w) == w) &&
        F.isElem (d, (twinOracleQueryDecoder.decode w).base) &&
        F.isElem (d, (twinOracleQueryDecoder.decode w).first) &&
        F.isElem (d, (twinOracleQueryDecoder.decode w).second)) = true
  · simp only [simHashStep, routeToTwinRO, hvalid, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
    obtain ⟨⟨⟨hf, hby⟩, hfz₁⟩, hsz₂⟩ := hvalid
    obtain ⟨Y, _, hYe⟩ := F.exists_decode_eq_some_of_isElem hby
    obtain ⟨Z₁, _, hZ₁e⟩ := F.exists_decode_eq_some_of_isElem hfz₁
    obtain ⟨Z₂, _, hZ₂e⟩ := F.exists_decode_eq_some_of_isElem hsz₂
    rw [← hYe, ← hZ₁e, ← hZ₂e, hf]
    simp only [beq_self_eq_true, ↓reduceIte, F.decode_encode, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query,
      F.find?_hash_eq d (keyLen n) x₁ x₂ (y • F.generator d) table hinv ⟨Y, Z₁, Z₂⟩]
    by_cases hex : ∃ e ∈ table, e.isDecaps = false ∧
        e.base = F.encode d Y ∧ e.first = F.encode d Z₁ ∧ e.second = F.encode d Z₂
    · have ⟨e₀, he₀, hdec₀, hb₀, hf₀, hs₀⟩ := hex
      have hfind₀ : (table.find? fun e => decide (F.entryPoint d x₁ x₂ e = some ⟨Y, Z₁, Z₂⟩)) ≠
          none := List.find?_eq_none.not.mpr fun hno =>
        absurd ((F.entryPoint_eq_some_iff d (keyLen n) x₁ x₂ (y • F.generator d) table hinv e₀
          he₀ ⟨Y, Z₁, Z₂⟩).mpr (by simp only [hdec₀, Bool.false_eq_true, ↓reduceIte, hb₀, hf₀,
            hs₀, and_self])) (by simpa only [decide_eq_true_eq] using hno e₀ he₀)
      obtain ⟨e, hefind⟩ := Option.ne_none_iff_exists'.mp hfind₀
      simp only [hex, ↓reduceIte, hefind]
      exact F.simCacheHit_step keyLen n d x₁ x₂ y table hinv ⟨Y, Z₁, Z₂⟩ e hefind id
    · simp only [hex, ↓reduceIte, ProbOracleComp.run_bind, run_queryTwinDHWord_real,
        twinDHOraclePred_encode, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      by_cases htw : TwinDH.realTwinDHOracle (F.order d) (F.generator d)
          (x₁ • F.generator d) (x₂ • F.generator d) ⟨Y, Z₁, Z₂⟩ = true
      · have hsmul := (F.isTwinDH_iff_smul d x₁ x₂ ⟨Y, Z₁, Z₂⟩).mp
          ((TwinDH.realTwinDHOracle_eq_true_iff _ _ _ _).mp htw)
        rw [F.find?_twin_eq d (keyLen n) x₁ x₂ (y • F.generator d) table hinv Y]
        simp only [htw, ↓reduceIte]
        dsimp only at hsmul
        rw [show (⟨Y, x₁ • Y, x₂ • Y⟩ : TwinDH.TwinQuery (F.Carrier d)) = ⟨Y, Z₁, Z₂⟩ from
          by simp only [hsmul.1, hsmul.2]]
        cases hfind : table.find? (fun e => decide (F.entryPoint d x₁ x₂ e = some ⟨Y, Z₁, Z₂⟩)) with
        | some e =>
          exact F.simCacheHit_step keyLen n d x₁ x₂ y table hinv ⟨Y, Z₁, Z₂⟩ e hfind id
        | none =>
          exact F.simHashInsert_step keyLen n d x₁ x₂ table Y Z₁ Z₂ true
            (by simp only [tableCache, hfind, Option.map_none])
      · have hnone : F.tableCache d (keyLen n) x₁ x₂ table ⟨Y, Z₁, Z₂⟩ = none := by
          simp only [tableCache, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
          intro e he heq
          rw [F.entryPoint_eq_some_iff d (keyLen n) x₁ x₂ (y • F.generator d) table hinv e he]
            at heq
          cases hdec : e.isDecaps with
          | false =>
            simp only [hdec, Bool.false_eq_true, ↓reduceIte] at heq
            exact hex ⟨e, he, hdec, heq⟩
          | true =>
            simp only [hdec, ↓reduceIte] at heq
            exact absurd ((TwinDH.realTwinDHOracle_eq_true_iff _ _ _ _).mpr
              ((F.isTwinDH_iff_smul d x₁ x₂ ⟨Y, Z₁, Z₂⟩).mpr heq.2)) htw
        simp only [htw, Bool.false_eq_true, ↓reduceIte]
        exact F.simHashInsert_step keyLen n d x₁ x₂ table Y Z₁ Z₂ false hnone
  · exact F.simHashStep_step_invalid keyLen n d x₁ x₂ y w table hvalid

private theorem simDecapsStep_step (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (x₁ x₂ y : ZMod (F.order d)) (w : List Bool) (table : List TwinDHKEMSimEntry)
    (hinv : F.TableInv d (keyLen n) x₁ x₂ (y • F.generator d) table) :
    (ProbComp.eval ((F.simDecapsStep keyLen n d (F.encode d (y • F.generator d)) w table).run
      fun r => pure (F.twinDHFunctionOracle d (x₁ • F.generator d) (x₂ • F.generator d) r.2))).map
        (fun p => (p.1, F.tableCache d (keyLen n) x₁ x₂ p.2)) =
      ProbOracleComp.runWith
        (RandomOracle.answer fun _ => ProbComp.eval (ProbComp.uniform (BitString (keyLen n))))
        (F.routeToTwinRO d x₁ x₂ (y • F.generator d) (.decaps, w))
        (F.tableCache d (keyLen n) x₁ x₂ table) := by
  dsimp only [simDecapsStep, routeToTwinRO]
  cases hdec : F.decode d w with
  | none =>
    simp only [show F.isElem (d, w) = false by simp only [isElem, hdec, Option.isSome_none],
      Bool.not_false, Bool.true_or, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure,
      PMF.pure_map, ProbOracleComp.runWith_pure]
  | some C =>
    obtain rfl : w = F.encode d C := F.encode_eq_of_decode_eq_some hdec
    simp only [F.isElem_encode, Bool.not_true, Bool.false_or, beq_iff_eq,
      (F.encode_injective d).eq_iff]
    by_cases hc : C = y • F.generator d
    · subst hc
      simp only [↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_map,
        ProbOracleComp.runWith_pure]
    · simp only [hc, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        F.find?_twin_eq d (keyLen n) x₁ x₂ (y • F.generator d) table hinv C]
      cases hfind : table.find?
          (fun e => decide (F.entryPoint d x₁ x₂ e = some ⟨C, x₁ • C, x₂ • C⟩)) with
      | some e =>
        exact F.simCacheHit_step keyLen n d x₁ x₂ y table hinv ⟨C, x₁ • C, x₂ • C⟩ e hfind
          (fun k => encSilentOption encBits (some k))
      | none =>
        exact F.simSampleInsert_step keyLen n d x₁ x₂ table ⟨C, x₁ • C, x₂ • C⟩
          (by simp only [tableCache, hfind, Option.map_none])
          (fun key => ⟨true, true, F.encode d C, [], [], key⟩)
          (fun _ => by simp only [entryPoint, ↓reduceIte, F.decode_encode, Option.map_some])
          (fun _ => rfl) (fun k => encSilentOption encBits (some k))

private theorem simWordHandler_step (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (x₁ x₂ y : ZMod (F.order d)) (req : TwinDHKEMOp × List Bool)
    (table : List TwinDHKEMSimEntry)
    (hinv : F.TableInv d (keyLen n) x₁ x₂ (y • F.generator d) table) :
    (ProbComp.eval ((F.simWordHandler keyLen n d (F.encode d (y • F.generator d)) req table).run
      fun r => pure (F.twinDHFunctionOracle d (x₁ • F.generator d) (x₂ • F.generator d) r.2))).map
        (fun p => (p.1, F.tableCache d (keyLen n) x₁ x₂ p.2)) =
      ProbOracleComp.runWith
        (RandomOracle.answer fun _ => ProbComp.eval (ProbComp.uniform (BitString (keyLen n))))
        (F.routeToTwinRO d x₁ x₂ (y • F.generator d) req)
        (F.tableCache d (keyLen n) x₁ x₂ table) := by
  rcases req with ⟨op, w⟩
  cases op with
  | hash => exact F.simHashStep_step keyLen n d x₁ x₂ y w table hinv
  | decaps => exact F.simDecapsStep_step keyLen n d x₁ x₂ y w table hinv

private theorem extractTwinDHWord_eq_of_bad (d : F.Desc) (m : ℕ) (x₁ x₂ y : ZMod (F.order d))
    (finalTable : List TwinDHKEMSimEntry)
    (hinv : F.TableInv d m x₁ x₂ (y • F.generator d) finalTable)
    (hbad : F.tableCache d m x₁ x₂ finalTable
      ⟨y • F.generator d, x₁ • (y • F.generator d), x₂ • (y • F.generator d)⟩ ≠ none) :
    F.extractTwinDHWord d (F.encode d (y • F.generator d)) finalTable =
      encTwinDHResponse ⟨F.encode d ((x₁ * y) • F.generator d),
        F.encode d ((x₂ * y) • F.generator d)⟩ := by
  let g := F.generator d
  let point : TwinDH.TwinQuery (F.Carrier d) := ⟨y • g, x₁ • (y • g), x₂ • (y • g)⟩
  have hex_entry : ∃ e ∈ finalTable, !e.isDecaps && e.isTwin && e.base == F.encode d (y • g) := by
    simp only [tableCache, ne_eq, Option.map_eq_none_iff, List.find?_eq_none,
      decide_eq_true_eq, not_forall, not_not] at hbad
    obtain ⟨e, hemem, heq⟩ := hbad
    rw [F.entryPoint_eq_some_iff d m x₁ x₂ (y • g) finalTable hinv e hemem point] at heq
    cases hdec : e.isDecaps with
    | true =>
      have hc := (hinv.1 e hemem).2
      simp only [hdec, ↓reduceIte] at hc heq
      obtain ⟨_, C, hbase, hne⟩ := hc
      exact absurd (F.encode_injective d (hbase.symm.trans heq.1)) hne
    | false =>
      have hc := (hinv.1 e hemem).2
      simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hc heq
      obtain ⟨Y, Z₁, Z₂, hb, hf, hs, htw⟩ := hc
      have hY : Y = y • g := F.encode_injective d (hb.symm.trans heq.1)
      have hZ₁ : Z₁ = x₁ • (y • g) := F.encode_injective d (hf.symm.trans heq.2.1)
      have hZ₂ : Z₂ = x₂ • (y • g) := F.encode_injective d (hs.symm.trans heq.2.2)
      subst hY hZ₁ hZ₂
      have htrue : TwinDH.isTwinDH (F.order d) g (x₁ • g) (x₂ • g)
          ⟨y • g, x₁ • (y • g), x₂ • (y • g)⟩ :=
        (F.isTwinDH_iff_smul d x₁ x₂ _).mpr ⟨rfl, rfl⟩
      dsimp only [g, point] at heq htw htrue ⊢
      rw [← TwinDH.realTwinDHOracle_eq_true_iff] at htrue
      exact ⟨e, hemem, by
        simp only [hdec, Bool.not_false, Bool.true_and, htw, htrue, heq.1, beq_self_eq_true]⟩
  have hnotnone : (finalTable.find? fun e =>
      !e.isDecaps && e.isTwin && e.base == F.encode d (y • g)) ≠ none :=
    List.find?_eq_none.not.mpr fun hno =>
      let ⟨e, hemem, hp⟩ := hex_entry
      absurd hp (by simp only [hno e hemem, Bool.false_eq_true, not_false_eq_true])
  obtain ⟨e₀, he₀⟩ := Option.ne_none_iff_exists'.mp hnotnone
  have he₀_pred := List.find?_some he₀
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at he₀_pred
  have hc₀ := (hinv.1 e₀ (List.mem_of_find?_eq_some he₀)).2
  simp only [he₀_pred.1.1, Bool.false_eq_true, ↓reduceIte] at hc₀
  obtain ⟨Y₀, Z₁₀, Z₂₀, hb₀, hf₀, hs₀, htw_eq⟩ := hc₀
  obtain rfl := F.encode_injective d (hb₀.symm.trans he₀_pred.2)
  have hsmul₀ := (F.isTwinDH_iff_smul d x₁ x₂ ⟨y • g, Z₁₀, Z₂₀⟩).mp
    ((TwinDH.realTwinDHOracle_eq_true_iff _ _ _ _).mp (htw_eq.symm.trans he₀_pred.1.2))
  dsimp only [g] at he₀ hf₀ hs₀ hsmul₀
  simp only [extractTwinDHWord, he₀, hf₀, hs₀, hsmul₀.1, hsmul₀.2, smul_smul]

private theorem bad_le_extract (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool)
    (n : ℕ) (d : F.Desc) (x₁ x₂ y : ZMod (F.order d)) (key : BitString (keyLen n)) :
    let g := F.generator d
    let point : TwinDH.TwinQuery (F.Carrier d) := ⟨y • g, x₁ • (y • g), x₂ • (y • g)⟩
    let challenge := encTwinDHKEMChallenge F.toPrimeOrderGroupFamily
      ⟨d, F.encode d (x₁ • g), F.encode d (x₂ • g), F.encode d (y • g), List.ofFn key⟩
    ((ProbOracleComp.runWith
      (RandomOracle.answer fun _ => ProbComp.eval (ProbComp.uniform (BitString (keyLen n))))
      (F.roAdversary d keyLen adversary n x₁ x₂ y key) (fun _ => none)).toOuterMeasure
        {r | r.2 point ≠ none}) ≤
      (ProbComp.eval (((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (F.simWordHandler keyLen n d (F.encode d (y • g)))) (adversary n challenge)).run []).run
          fun req => pure (F.twinDHFunctionOracle d (x₁ • g) (x₂ • g) req.2))).bind
        (fun res => PMF.pure (decide (F.extractTwinDHWord d (F.encode d (y • g)) res.2 =
          encTwinDHResponse ⟨F.encode d ((x₁ * y) • g), F.encode d ((x₂ * y) • g)⟩))) true := by
  intro g point challenge
  let hSim := fun req table => ProbComp.eval
    (((F.simWordHandler keyLen n d (F.encode d (y • g)) req table).run
      fun r => pure (F.twinDHFunctionOracle d (x₁ • g) (x₂ • g) r.2)))
  have hinv0 : F.TableInv d (keyLen n) x₁ x₂ (y • g) [] := by
    simp only [TableInv, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_self]
  have hmap := ProbOracleComp.runWith_map_state_of_invariant hSim
    (fun req => ProbOracleComp.runWith
      (RandomOracle.answer fun _ => ProbComp.eval (ProbComp.uniform (BitString (keyLen n))))
      (F.routeToTwinRO d x₁ x₂ (y • g) req))
    (F.tableCache d (keyLen n) x₁ x₂) (F.TableInv d (keyLen n) x₁ x₂ (y • g))
    (fun req s hs a s' => F.simWordHandler_invariant keyLen n d x₁ x₂ y req s hs a s')
    (fun req s hs => F.simWordHandler_step keyLen n d x₁ x₂ y req s hs)
    (adversary n challenge) [] hinv0
  have hro :
      ProbOracleComp.runWith
        (RandomOracle.answer fun _ => ProbComp.eval (ProbComp.uniform (BitString (keyLen n))))
        (F.roAdversary d keyLen adversary n x₁ x₂ y key) (fun _ => none) =
      (ProbOracleComp.runWith hSim (adversary n challenge) []).map
        (fun p => (p.1, F.tableCache d (keyLen n) x₁ x₂ p.2)) := by
    dsimp only [g, challenge] at hmap
    rw [roAdversary, ProbOracleComp.runWith_simulate,
      ← show F.tableCache d (keyLen n) x₁ x₂ [] = fun _ => none from rfl, ← hmap]
  have heval :
      ProbComp.eval (((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (F.simWordHandler keyLen n d (F.encode d (y • g)))) (adversary n challenge)).run []).run
          fun req => pure (F.twinDHFunctionOracle d (x₁ • g) (x₂ • g) req.2)) =
        ProbOracleComp.runWith hSim (adversary n challenge) [] := by
    simp only [hSim, ProbOracleComp.eval_run_eq_evalWith, ProbComp.eval_pure,
      ProbOracleComp.evalWith_run_interpret]
    rfl
  rw [hro, PMF.toOuterMeasure_map_apply, heval, ← PMF.toOuterMeasure_apply_singleton]
  refine (le_of_eq (mul_one _).symm).trans
    (Probability.PMF.toOuterMeasure_bind_ge_mul_ennreal _ _ _ _ le_rfl
      fun ⟨a, finalTable⟩ hmem hbad => ?_)
  rw [PMF.toOuterMeasure_apply_singleton]
  have hinv := ProbOracleComp.runWith_invariant hSim (F.TableInv d (keyLen n) x₁ x₂ (y • g))
    (fun req s hs a' s' => F.simWordHandler_invariant keyLen n d x₁ x₂ y req s hs a' s')
    (adversary n challenge) [] hinv0 a finalTable hmem
  dsimp only [g]
  simp only [F.extractTwinDHWord_eq_of_bad d (keyLen n) x₁ x₂ y finalTable hinv hbad, decide_true,
    PMF.pure_apply, ↓reduceIte, le_rfl]

/-! ### Concrete and asymptotic ROM IND-CCA security theorems -/

private noncomputable def strongTwinDHWordAt (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool)
    (n : ℕ) (d : F.Desc) (x₁ x₂ y : ZMod (F.order d)) : Game :=
  let g := F.generator d
  (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun key =>
    let challenge := encTwinDHKEMChallenge F.toPrimeOrderGroupFamily
      ⟨d, F.encode d (x₁ • g), F.encode d (x₂ • g), F.encode d (y • g), List.ofFn key⟩
    (ProbComp.eval (((OracleComp.interpret (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (F.simWordHandler keyLen n d (F.encode d (y • g)))) (adversary n challenge)).run []).run
        fun req => pure (F.twinDHFunctionOracle d (x₁ • g) (x₂ • g) req.2))).bind
      fun res => PMF.pure (decide (F.extractTwinDHWord d (F.encode d (y • g)) res.2 =
        encTwinDHResponse ⟨F.encode d ((x₁ * y) • g), F.encode d ((x₂ * y) • g)⟩))

private theorem strongTwinDHWordExperiment_eq_bind (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool)
    (n : ℕ) (d : F.Desc) :
    F.strongTwinDHWordExperiment n d (F.twinDHKEMToStrongTwinDHWord keyLen adversary) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₁ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₂ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
            F.strongTwinDHWordAt keyLen adversary n d x₁ x₂ y := by
  simp only [strongTwinDHWordExperiment, twinDHKEMToStrongTwinDHWord, strongTwinDHWordAt,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
    BitString.eval_sampleList, ProbComp.eval_uniform, BitString.uniformList, BitString, pmf_norm]

private theorem advantage_twinDHKEMCCAWordIdealGame_le (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool) (n : ℕ) :
    Game.advantage (F.twinDHKEMCCAWordIdealGame setup keyLen adversary true n)
        (F.twinDHKEMCCAWordIdealGame setup keyLen adversary false n) ≤
      Game.succProbability
        (F.strongTwinDHWordGame setup (F.twinDHKEMToStrongTwinDHWord keyLen adversary) n) := by
  simp only [twinDHKEMCCAWordIdealGame, strongTwinDHWordGame,
    strongTwinDHWordExperiment_eq_bind]
  refine Game.advantage_bind_le_succProbability_bind (setup n) _ _ _ fun d =>
    Game.bind_apply_le_add_bind_apply _ _ _ _ true fun x₁ =>
      Game.bind_apply_le_add_bind_apply _ _ _ _ true fun x₂ =>
        Game.bind_apply_le_add_bind_apply _ _ _ _ true fun y => ?_
  rw [F.real_eq_lazy keyLen adversary n d x₁ x₂ y,
    F.ideal_eq_lazy keyLen adversary n d x₁ x₂ y]
  refine Game.bind_apply_le_add_bind_apply _ _ _ _ true fun key => ?_
  obtain ⟨h1, h2⟩ := RandomOracle.programmed_bounds_prob
    (ProbComp.eval (ProbComp.uniform (BitString (keyLen n))))
    (F.roAdversary d keyLen adversary n x₁ x₂ y key)
    ⟨y • F.generator d, x₁ • (y • F.generator d), x₂ • (y • F.generator d)⟩ key true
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
