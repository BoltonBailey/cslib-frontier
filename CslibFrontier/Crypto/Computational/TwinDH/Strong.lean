/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.TwinDH
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizeOraclePPT

/-!
# Word-level Strong Twin Diffie–Hellman to CDH reduction step (toward #11843)

Over a `DecodablePrimeOrderGroupFamily`, this module defines an unregistered intermediate word-level
step toward #11843: the framed word-level Strong Twin Diffie–Hellman (`StrongTwinDH`) game and
hardness notion, explicit trapdoor-simulation CDH reductions (`strongTwinDHToCDHWord` and
`strongTwinDHToTypedCDH`), uniform strict-PPT certificates, concrete `Q`-query bounds, and
asymptotic reductions from the registered assumptions `WordCDH` and `CDH`. Specifically:

1. **Direct efficiency certificates (`isPPTOn_strongTwinDHToCDHWord`,
   `isPPT_strongTwinDHToTypedCDH`):** whenever the word-level Strong Twin-DH adversary is uniform
   strict oracle-PPT on `encStrongTwinDHInput`, the CDH reduction `strongTwinDHToCDHWord` is
   uniform strict PPT (`IsPPTOn`), implementing the finite-group Trapdoor Test oracle from
   `CslibFrontier.Crypto.Computational.TwinDH` via `F.add`, `F.smul`, `F.wordSub`, `F.isElem`,
   and `F.sampleExp`.
2. **Concrete `Q`-query bounds (`succProbability_strongTwinDHWordExp_le`,
   `succProbability_strongTwinDHWordGame_le`, `succProbability_strongTwinDHWordGame_le_cdhGame`,
   `succProbability_strongTwinDHWordGame_le_expected_inv_order`):** for any `Q`-query-bounded
   adversary on a group of order `q` (or setup with minimum supported order `m`), the Strong
   Twin-DH success probability exceeds the reduction's CDH success probability by at most
   `Q / q + 2 / 2 ^ n` (or `Q / m + 2 / 2 ^ n`, or `Q * E[1 / q] + 2 / 2 ^ n`).
3. **Asymptotic transfers from `WordCDH` / `CDH` (`WordCDH.strongTwinDH`, `CDH.strongTwinDH`):**
   when setup group descriptions have polynomially bounded bit-length `≤ L n`, `F.WordCDH setup`
   (and `F.CDH setup`) implies `F.StrongTwinDH setup` with no explicit minimum-order assumption,
   via `CDH.negligible_expected_inv_order`
   (`CslibFrontier.Crypto.Computational.DiffieHellman.Order`).
4. **Zero-query guessing lower bound (`succProbability_strongTwinDHWordExp_zeroGuesser`,
   `inv_le_succProbability_strongTwinDHWordGame_zeroGuesser`):** a concrete `0`-query oracle-PPT
   guesser succeeds with probability `(q ^ 2 + q - 1) / q ^ 3 ≥ (M : ℝ≥0)⁻¹` when supported group
   orders are at most `M`.

## Scope

This module is an unregistered intermediate step toward #11843, not a registered cited result:
primary-source Cash–Kiltz–Shoup bibliographic/locator verification (`references.bib`), registration
of `StrongTwinDH` in `manual/programs-crypto-and-probability/assumptions.md`, a checked
`CslibFrontierResults/` entry (with separate non-author primary-source review), and concrete Twin-DH
PKE/KEM constructions are all deferred to #11843. Material model choices and deviations here:

* Formalizes framed word-level `StrongTwinDHAdversary` to word-level and typed `CDH` over a
  `DecodablePrimeOrderGroupFamily`, rather than an abstract typed oracle game over an arbitrary
  `PrimeOrderGroupFamily`.
* Uses uniform strict oracle-PPT (`IsOraclePPTOn`) and uniform strict PPT (`IsPPTOn`,
  `CDHAdversary.IsPPT`) adversaries rather than non-uniform circuits or concrete `O(Q log q)`
  runtime bounds (asymptotic PPT only).
* Uses fair-coin finite-precision exponent sampling `F.sampleExp n d`, incurring an additive
  `+ 2 / 2 ^ n` statistical-distance loss alongside `Q / q`.
* Quantifies over an arbitrary `setup : ℕ → PMF F.Desc` subject to an efficient-setup polynomial
  description-length bound `(F.encDesc d).length ≤ L n` (`hL`, `hDesc`), rather than assuming a
  fixed parameter generator.
* Frames oracle queries, responses, and inputs canonically (`encTwinOracleQuery`,
  `encTwinDHResponse`, `encStrongTwinDHInput`) and answers malformed or out-of-group queries
  (`F.decode` / `F.isElem`) with `encBool false` identically in both worlds.
* Proves only the `CDH → StrongTwinDH` direction (no converse or KEM/PKE application).

## Main definitions

* `Cslib.Crypto.TwinOracleQuery`, `Cslib.Crypto.encTwinOracleQuery`,
  `Cslib.Crypto.twinOracleQueryDecoder`: framed `(Y, Z₁, Z₂)` word-level Twin-DH query wire
  layout and total decoder.
* `Cslib.Crypto.TwinDHResponse`, `Cslib.Crypto.encTwinDHResponse`,
  `Cslib.Crypto.twinDHResponseDecoder`: framed `(Z₁, Z₂)` answer pair and total decoder.
* `Cslib.Crypto.StrongTwinDHInput`, `Cslib.Crypto.encStrongTwinDHInput`: word-level Strong
  Twin-DH challenge `(1^n, d, encode X₁, encode X₂, encode Y)`.
* `Cslib.Crypto.queryTwinDHWord`: query helper for the word-level Twin-DH decision oracle.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.twinDHOraclePred`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.twinDHFunctionOracle`: word-level real Twin-DH
  predicate and oracle.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.StrongTwinDHAdversary`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.strongTwinDHWordExperiment`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.strongTwinDHWordGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.StrongTwinDH`: word-level Strong Twin-DH adversary,
  experiment, game, and asymptotic hardness property.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.strongTwinDHToCDHWord`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.strongTwinDHToTypedCDH`: certified word-level and
  typed CDH reductions from Strong Twin-DH.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.strongTwinDHZeroGuesser`: deterministic `0`-query
  Strong Twin-DH guesser.

## Main results

* `Cslib.Crypto.isOraclePPTOn_queryTwinDHWord`: `queryTwinDHWord` preserves `IsOraclePPTOn`.
* Under `Cslib.Crypto.DecodablePrimeOrderGroupFamily`:
  * `twinDHOraclePred_encode`, `twinDHOraclePred_of_decode_eq_none`,
    `twinDHFunctionOracle_encTwinOracleQuery`, `twinDHFunctionOracle_of_ne`,
    `run_queryTwinDHWord_real`: real word-level oracle interface equations.
  * `strongTwinDHWordGame_pure`: pure-setup specialization of `strongTwinDHWordGame`.
  * `isPPTOn_strongTwinDHToCDHWord`, `isPPT_strongTwinDHToTypedCDH`: direct uniform strict-PPT
    reduction certificates.
  * `succProbability_strongTwinDHWordExp_le`, `succProbability_strongTwinDHWordGame_le`,
    `succProbability_strongTwinDHWordGame_le_cdhGame`,
    `succProbability_strongTwinDHWordGame_le_expected_inv_order`: concrete `Q`-query Strong
    Twin-DH to CDH reduction bounds.
  * `WordCDH.strongTwinDH`, `CDH.strongTwinDH`: intermediate asymptotic transfers from `WordCDH`
    and `CDH` toward #11843.
  * `isOraclePPTOn_strongTwinDHZeroGuesser`, `succProbability_strongTwinDHWordExp_zeroGuesser`,
    `inv_le_succProbability_strongTwinDHWordGame_zeroGuesser`: PPT certificate, exact probability,
    and `0`-query lower bound.

## References

* Mathematical background context (primary-source version, locator verification, and registration
  deferred to #11843): D. Cash, E. Kiltz, and V. Shoup, *The Twin Diffie–Hellman Problem and
  Applications*, EUROCRYPT 2008 / *J. Cryptology* 2009.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- A word-level Twin Diffie–Hellman oracle query `(Y, Z₁, Z₂)`. -/
structure TwinOracleQuery where
  /-- Encoded candidate challenge element `Y`. -/
  base : List Bool
  /-- Encoded first candidate Diffie–Hellman element `Z₁`. -/
  first : List Bool
  /-- Encoded second candidate Diffie–Hellman element `Z₂`. -/
  second : List Bool
  deriving DecidableEq

/-- Framed word encoding and total decoder for `TwinOracleQuery`. -/
dec_structure encTwinOracleQuery twinOracleQueryDecoder : TwinOracleQuery where
  base : Decoder.bits, first : Decoder.bits, second : Decoder.bits

/-- A word-level Strong Twin Diffie–Hellman response `(Z₁, Z₂)`. -/
structure TwinDHResponse where
  /-- Encoded first response element `Z₁`. -/
  first : List Bool
  /-- Encoded second response element `Z₂`. -/
  second : List Bool
  deriving DecidableEq

/-- Framed word encoding and total decoder for `TwinDHResponse`. -/
dec_structure encTwinDHResponse twinDHResponseDecoder : TwinDHResponse where
  first : Decoder.bits, second : Decoder.bits

/-- Input `(1^n, d, X₁, X₂, Y)` of a word-level Strong Twin-DH adversary over `F`. -/
structure StrongTwinDHInput (F : PrimeOrderGroupFamily) where
  /-- The security parameter, passed in unary. -/
  secParam : ℕ
  /-- Public group description selecting carrier, prime order, and generator. -/
  groupParameters : F.Desc
  /-- Encoded first public key `X₁`. -/
  leftPublic : List Bool
  /-- Encoded second public key `X₂`. -/
  rightPublic : List Bool
  /-- Encoded challenge element `Y`. -/
  challengePublic : List Bool

/-- Encoding of `StrongTwinDHInput F` with unary `secParam`, `F.encDesc`, and `encBits`. -/
enc_structure encStrongTwinDHInput (F : PrimeOrderGroupFamily) : StrongTwinDHInput F where
  secParam : encUnary,
  groupParameters : F.encDesc,
  leftPublic : encBits,
  rightPublic : encBits,
  challengePublic : encBits

end Cslib.Crypto

end

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Query the external Twin-DH decision function oracle on `(y, z₁, z₂)` and decode its Boolean
reply bit via `Decoder.bool`. -/
@[expose] def queryTwinDHWord (y z₁ z₂ : List Bool) : FunctionOracleComp Unit Bool :=
  Decoder.bool.decode <$> ProbOracleComp.query ((), encTwinOracleQuery ⟨y, z₁, z₂⟩)

/-- `queryTwinDHWord` is uniform strict oracle-PPT whenever its three word arguments are
computable in polynomial time. -/
@[fun_prop]
theorem isOraclePPTOn_queryTwinDHWord {α : Type} {input : α ↪ List Bool}
    {y z₁ z₂ : α → List Bool}
    (hy : ComputableInPolyTime y input encBits)
    (hz₁ : ComputableInPolyTime z₁ input encBits)
    (hz₂ : ComputableInPolyTime z₂ input encBits) :
    IsOraclePPTOn input encBool (fun a => queryTwinDHWord (y a) (z₁ a) (z₂ a)) := by
  have hreq := (encTwinOracleQuery_mk_polyTime hy hz₁ hz₂).encoding_comp
  have htake : IsOraclePPTOn input encBits (fun a =>
      List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encTwinOracleQuery ⟨y a, z₁ a, z₂ a⟩)) :=
    IsOraclePPTOn.query_take () hreq (ComputableInPolyTime.const 1)
  refine (IsOraclePPTOn.map htake Decoder.bool.computableInPolyTime).congr
    fun a State oracle s => ?_
  have hhead : ∀ w : List Bool, Decoder.bool.decode (List.take 1 w) = Decoder.bool.decode w := by
    intro w
    cases w <;> rfl
  simp only [queryTwinDHWord, Functor.map_map, hhead]

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Word-level Twin-DH and Trapdoor Oracles -/

/-- Word-level Twin-DH predicate on `(yWord, z₁Word, z₂Word)` relative to `(X₁, X₂)`.
Returns `false` whenever any argument fails canonical group-element decoding. -/
noncomputable def twinDHOraclePred (d : F.Desc) (X₁ X₂ : F.Carrier d)
    (yWord z₁Word z₂Word : List Bool) : Bool :=
  match F.decode d yWord, F.decode d z₁Word, F.decode d z₂Word with
  | some Y, some Z₁, some Z₂ =>
      TwinDH.realTwinDHOracle (F.order d) (F.generator d) X₁ X₂ ⟨Y, Z₁, Z₂⟩
  | _, _, _ => false

/-- On canonical encodings, `twinDHOraclePred` agrees with `TwinDH.realTwinDHOracle`. -/
@[simp] theorem twinDHOraclePred_encode (d : F.Desc) (X₁ X₂ Y Z₁ Z₂ : F.Carrier d) :
    F.twinDHOraclePred d X₁ X₂ (F.encode d Y) (F.encode d Z₁) (F.encode d Z₂) =
      TwinDH.realTwinDHOracle (F.order d) (F.generator d) X₁ X₂ ⟨Y, Z₁, Z₂⟩ := by
  simp [twinDHOraclePred, F.decode_encode]

/-- When any argument fails canonical group decoding, `twinDHOraclePred` returns `false`. -/
theorem twinDHOraclePred_of_decode_eq_none (d : F.Desc) (X₁ X₂ : F.Carrier d)
    {y z₁ z₂ : List Bool}
    (h : F.decode d y = none ∨ F.decode d z₁ = none ∨ F.decode d z₂ = none) :
    F.twinDHOraclePred d X₁ X₂ y z₁ z₂ = false := by
  rcases h with h | h | h <;> simp [twinDHOraclePred, h]

/-- Word-level real Twin-DH oracle: on framed `encTwinOracleQuery ⟨y, z₁, z₂⟩`, decides whether
`(y, z₁, z₂)` decodes to a valid `TwinDH.isTwinDH` tuple relative to `(X₁, X₂)`; all malformed or
out-of-group queries return `encBool false`. -/
noncomputable def twinDHFunctionOracle (d : F.Desc) (X₁ X₂ : F.Carrier d)
    (w : List Bool) : List Bool :=
  let q := twinOracleQueryDecoder.decode w
  encBool (encTwinOracleQuery q == w && F.twinDHOraclePred d X₁ X₂ q.base q.first q.second)

/-- On a framed `TwinOracleQuery`, `twinDHFunctionOracle` decides `twinDHOraclePred`. -/
theorem twinDHFunctionOracle_encTwinOracleQuery (d : F.Desc) (X₁ X₂ : F.Carrier d)
    (y z₁ z₂ : List Bool) :
    F.twinDHFunctionOracle d X₁ X₂ (encTwinOracleQuery ⟨y, z₁, z₂⟩) =
      encBool (F.twinDHOraclePred d X₁ X₂ y z₁ z₂) := by
  unfold twinDHFunctionOracle
  rw [twinOracleQueryDecoder.decode_enc]
  simp only [beq_self_eq_true, Bool.true_and]

/-- On an unframed word `w` failing the round-trip check, `twinDHFunctionOracle` returns
`encBool false`. -/
theorem twinDHFunctionOracle_of_ne (d : F.Desc) (X₁ X₂ : F.Carrier d) {w : List Bool}
    (hw : encTwinOracleQuery (twinOracleQueryDecoder.decode w) ≠ w) :
    F.twinDHFunctionOracle d X₁ X₂ w = encBool false := by
  simp only [twinDHFunctionOracle, beq_false_of_ne hw, Bool.false_and]

@[simp] theorem run_queryTwinDHWord_real (d : F.Desc) (X₁ X₂ : F.Carrier d)
    (y z₁ z₂ : List Bool) :
    (queryTwinDHWord y z₁ z₂).run
        (fun req => pure (F.twinDHFunctionOracle d X₁ X₂ req.2)) =
      pure (F.twinDHOraclePred d X₁ X₂ y z₁ z₂) := by
  simp only [queryTwinDHWord, ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure,
    twinDHFunctionOracle_encTwinOracleQuery, Decoder.bool.decode_enc]

/-- Polynomial-time word-level computation of the trapdoor second public key
`X₂ = s • g - r • X₁`. -/
private def trapdoorSecondWord (d : F.Desc) (x₁Word : List Bool) (rNat sNat : ℕ) : List Bool :=
  F.toPrimeOrderGroupFamily.wordSub d
    (F.smul (d, sNat, F.encode d (F.generator d))) (F.smul (d, rNat, x₁Word))

/-- On canonical encodings, `trapdoorSecondWord` computes `TwinDH.trapdoorSecond`. -/
private theorem trapdoorSecondWord_encode (d : F.Desc) (X₁ : F.Carrier d) (rNat sNat : ℕ) :
    F.trapdoorSecondWord d (F.encode d X₁) rNat sNat =
      F.encode d (TwinDH.trapdoorSecond (F.generator d) X₁
        (rNat : ZMod (F.order d)) (sNat : ZMod (F.order d))) := by
  simp only [trapdoorSecondWord, F.smul_encode, F.toPrimeOrderGroupFamily.wordSub_encode,
    TwinDH.trapdoorSecond]

/-- Word-level Trapdoor Test predicate checking canonical group membership of all three query
words via `F.isElem` and verifying `Z₂ + r • Z₁ = s • Y` on words via `F.add` and `F.smul`. -/
private def trapdoorOraclePred (d : F.Desc) (rNat sNat : ℕ)
    (yWord z₁Word z₂Word : List Bool) : Bool :=
  F.isElem (d, yWord) && F.isElem (d, z₁Word) && F.isElem (d, z₂Word) &&
    (F.add (d, z₂Word, F.smul (d, rNat, z₁Word)) == F.smul (d, sNat, yWord))

/-- On canonical encodings, `trapdoorOraclePred` agrees with `TwinDH.trapdoorTestBool`. -/
private theorem trapdoorOraclePred_encode (d : F.Desc) (rNat sNat : ℕ)
    (Y Z₁ Z₂ : F.Carrier d) :
    F.trapdoorOraclePred d rNat sNat (F.encode d Y) (F.encode d Z₁) (F.encode d Z₂) =
      TwinDH.trapdoorTestBool (rNat : ZMod (F.order d)) (sNat : ZMod (F.order d))
        ⟨Y, Z₁, Z₂⟩ := by
  simp only [trapdoorOraclePred, F.isElem_encode, Bool.true_and, F.add_encode, F.smul_encode,
    TwinDH.trapdoorTestBool]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, (F.encode_injective d).eq_iff]

/-- When any argument fails `F.isElem`, `trapdoorOraclePred` returns `false`. -/
private theorem trapdoorOraclePred_of_not_isElem (d : F.Desc) (rNat sNat : ℕ)
    {y z₁ z₂ : List Bool}
    (h : F.isElem (d, y) = false ∨ F.isElem (d, z₁) = false ∨ F.isElem (d, z₂) = false) :
    F.trapdoorOraclePred d rNat sNat y z₁ z₂ = false := by
  rcases h with h | h | h <;> simp [trapdoorOraclePred, h]

/-- Word-level Trapdoor Test oracle matching `twinDHFunctionOracle`'s framing and `F.isElem`
validation. -/
private def trapdoorFunctionOracle (d : F.Desc) (rNat sNat : ℕ) (w : List Bool) : List Bool :=
  let q := twinOracleQueryDecoder.decode w
  encBool (encTwinOracleQuery q == w && F.trapdoorOraclePred d rNat sNat q.base q.first q.second)

/-! ### Strong Twin-DH experiment, assumption, and CDH reductions -/

/-- A word-level Strong Twin-DH adversary over `F` receives `StrongTwinDHInput` and queries a
single `Unit` channel representing the Twin-DH decision oracle. -/
abbrev StrongTwinDHAdversary : Type :=
  StrongTwinDHInput F.toPrimeOrderGroupFamily → FunctionOracleComp Unit (List Bool)

/-- Fixed-group word-level Strong Twin-DH experiment at `(n, d)`. -/
@[expose] noncomputable def strongTwinDHWordExperiment (n : ℕ) (d : F.Desc)
    (adversary : F.StrongTwinDHAdversary) : Game := ProbComp.eval do
  let x₁ ← $ᵗ ZMod (F.order d)
  let x₂ ← $ᵗ ZMod (F.order d)
  let y ← $ᵗ ZMod (F.order d)
  let g := F.generator d
  let guess ← (adversary ⟨n, d, F.encode d (x₁ • g), F.encode d (x₂ • g), F.encode d (y • g)⟩).run
    fun req => pure (F.twinDHFunctionOracle d (x₁ • g) (x₂ • g) req.2)
  return decide
    (guess = encTwinDHResponse ⟨F.encode d ((x₁ * y) • g), F.encode d ((x₂ * y) • g)⟩)

/-- Word-level Strong Twin Diffie–Hellman game over `(F, setup)`: draw `d ← setup n`, sample
uniform exponents `(x₁, x₂, y)`, answer Twin-DH oracle queries via `twinDHFunctionOracle`, and
accept when the adversary outputs
`encTwinDHResponse ⟨encode ((x₁ * y) • g), encode ((x₂ * y) • g)⟩`.
-/
@[expose] noncomputable def strongTwinDHWordGame (setup : ℕ → PMF F.Desc)
    (adversary : F.StrongTwinDHAdversary) (n : ℕ) : Game :=
  (setup n).bind (F.strongTwinDHWordExperiment n · adversary)

@[simp] theorem strongTwinDHWordGame_pure (d : F.Desc) (adversary : F.StrongTwinDHAdversary)
    (n : ℕ) :
    F.strongTwinDHWordGame (fun _ => PMF.pure d) adversary n =
      F.strongTwinDHWordExperiment n d adversary :=
  PMF.pure_bind _ _

/-- Framed word-level Strong Twin Diffie–Hellman notion over `(F, setup)`: an unregistered
intermediate step toward #11843 requiring every uniform strict oracle-PPT adversary on
`encStrongTwinDHInput` (receiving malformed/out-of-group oracle answers as `encBool false` and
checked against canonical `encTwinDHResponse` outputs) to win `strongTwinDHWordGame` with
negligible probability. -/
@[expose] def StrongTwinDH (setup : ℕ → PMF F.Desc) : Prop :=
  ∀ adversary : F.StrongTwinDHAdversary,
    IsOraclePPTOn (encStrongTwinDHInput F.toPrimeOrderGroupFamily) encBits adversary →
      Negligible fun n => Game.succProbability (F.strongTwinDHWordGame setup adversary n)

/-- Word-level CDH reduction from Strong Twin-DH: given `(n, d, X₁Word, YWord)`, sample trapdoor
scalars `(r, s)` via `F.sampleExp n d`, synthesize the trapdoor second public key for
`s • g - r • X₁`, run `adversary` against the framed Trapdoor Test oracle, and return the decoded
first component `Z₁Word`. -/
noncomputable def strongTwinDHToCDHWord (adversary : F.StrongTwinDHAdversary)
    (n : ℕ) (input : F.Desc × List Bool × List Bool) : ProbComp (List Bool) := do
  let (d, X₁Word, YWord) := input
  let r ← F.sampleExp n d
  let s ← F.sampleExp n d
  let x₂Word := F.trapdoorSecondWord d X₁Word r s
  let out ← (adversary ⟨n, d, X₁Word, x₂Word, YWord⟩).run
    fun req => pure (F.trapdoorFunctionOracle d r s req.2)
  return (twinDHResponseDecoder.decode out).first

/-- Typed CDH reduction obtained by decoding `strongTwinDHToCDHWord`'s output into `F.Carrier d`.
-/
noncomputable def strongTwinDHToTypedCDH (adversary : F.StrongTwinDHAdversary) :
    F.toPrimeOrderGroupFamily.CDHAdversary :=
  F.wordToTypedCDHAdversary (F.strongTwinDHToCDHWord adversary)

/-! ### Direct efficiency certificates (`IsPPTOn` / `CDHAdversary.IsPPT`) -/

@[local fun_prop]
private theorem computableInPolyTime_trapdoorSecondWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {x₁Word : α → List Bool} {rNat sNat : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hx₁ : ComputableInPolyTime x₁Word enc encBits)
    (hr : ComputableInPolyTime rNat enc encNat)
    (hs : ComputableInPolyTime sNat enc encNat) :
    ComputableInPolyTime (fun a => F.trapdoorSecondWord (d a) (x₁Word a) (rNat a) (sNat a))
      enc encBits := by
  polytime [trapdoorSecondWord]

@[local fun_prop]
private theorem computableInPolyTime_trapdoorOraclePred {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {rNat sNat : α → ℕ} {yWord z₁Word z₂Word : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hr : ComputableInPolyTime rNat enc encNat)
    (hs : ComputableInPolyTime sNat enc encNat)
    (hy : ComputableInPolyTime yWord enc encBits)
    (hz₁ : ComputableInPolyTime z₁Word enc encBits)
    (hz₂ : ComputableInPolyTime z₂Word enc encBits) :
    ComputableInPolyTime
      (fun a => F.trapdoorOraclePred (d a) (rNat a) (sNat a) (yWord a) (z₁Word a) (z₂Word a))
      enc encBool := by
  have hiy := F.computableInPolyTime_isElem_app hd hy
  have hiz₁ := F.computableInPolyTime_isElem_app hd hz₁
  have hiz₂ := F.computableInPolyTime_isElem_app hd hz₂
  polytime [trapdoorOraclePred]

@[local fun_prop]
private theorem computableInPolyTime_trapdoorFunctionOracle {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {rNat sNat : α → ℕ} {w : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hr : ComputableInPolyTime rNat enc encNat)
    (hs : ComputableInPolyTime sNat enc encNat)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => F.trapdoorFunctionOracle (d a) (rNat a) (sNat a) (w a))
      enc encBits := by
  have hdec := twinOracleQueryDecoder.computableInPolyTime
  have henc : ComputableInPolyTime encTwinOracleQuery (dec_enc% twinOracleQueryDecoder) encBits :=
    ComputableInPolyTime.id'.encoding_comp
  have hbase : ComputableInPolyTime (fun q : TwinOracleQuery => q.base)
      (encTwinOracleQuery) encBits := by
    polytime
  have hfirst : ComputableInPolyTime (fun q : TwinOracleQuery => q.first)
      (encTwinOracleQuery) encBits := by
    polytime
  have hsecond : ComputableInPolyTime (fun q : TwinOracleQuery => q.second)
      (encTwinOracleQuery) encBits := by
    polytime
  polytime [trapdoorFunctionOracle]

/-- **Direct efficiency certificate for `strongTwinDHToCDHWord`**: if `adversary` is uniform
strict oracle-PPT on `encStrongTwinDHInput`, then `strongTwinDHToCDHWord adversary` is uniform
strict PPT on `F.toPrimeOrderGroupFamily.encWordCDHInput`. -/
theorem isPPTOn_strongTwinDHToCDHWord {adversary : F.StrongTwinDHAdversary}
    (hA : IsOraclePPTOn (encStrongTwinDHInput F.toPrimeOrderGroupFamily) encBits adversary) :
    IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits
      (fun x => F.strongTwinDHToCDHWord adversary x.1 x.2) := by
  have _ := twinDHResponseDecoder.computableInPolyTime
  realize_oracle_ppt [strongTwinDHToCDHWord]

/-- **Direct efficiency certificate for `strongTwinDHToTypedCDH`**: `strongTwinDHToTypedCDH` is
uniform strict PPT (`CDHAdversary.IsPPT`) whenever `adversary` is uniform strict oracle-PPT. -/
theorem isPPT_strongTwinDHToTypedCDH {adversary : F.StrongTwinDHAdversary}
    (hA : IsOraclePPTOn (encStrongTwinDHInput F.toPrimeOrderGroupFamily) encBits adversary) :
    (F.strongTwinDHToTypedCDH adversary).IsPPT :=
  F.isPPT_wordToTypedCDHAdversary (F.isPPTOn_strongTwinDHToCDHWord hA)

/-! ### Query translation and concrete `Q`-query Strong 2DH → CDH reduction -/

/-- Translate a word-level Twin-DH oracle computation to a typed `TwinQuery (F.Carrier d)`
oracle computation by decoding canonical framed triples via `F.decode d` and answering
malformed or out-of-group queries immediately with `encBool false`. -/
private noncomputable def liftToTypedTwinOracle (d : F.Desc) :
    FunctionOracleComp Unit (List Bool) →
      ProbOracleComp (fun _ : TwinDH.TwinQuery (F.Carrier d) => Bool) (List Bool) :=
  ProbOracleComp.simulate fun req =>
    let q := twinOracleQueryDecoder.decode req.2
    if encTwinOracleQuery q == req.2 then
      match F.decode d q.base, F.decode d q.first, F.decode d q.second with
      | some Y, some Z₁, some Z₂ => encBool <$> ProbOracleComp.query ⟨Y, Z₁, Z₂⟩
      | _, _, _ => pure (encBool false)
    else pure (encBool false)

private theorem isQueryBounded_liftToTypedTwinOracle (d : F.Desc)
    {prog : FunctionOracleComp Unit (List Bool)} {Q : ℕ} (hQ : prog.IsQueryBounded Q) :
    (F.liftToTypedTwinOracle d prog).IsQueryBounded Q := by
  refine ProbOracleComp.IsQueryBounded.simulate (fun req => ?_) hQ
  dsimp only
  split_ifs
  · cases F.decode d (twinOracleQueryDecoder.decode req.2).base <;>
      cases F.decode d (twinOracleQueryDecoder.decode req.2).first <;>
      cases F.decode d (twinOracleQueryDecoder.decode req.2).second
    case some.some.some Y Z₁ Z₂ =>
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query
          (spec := fun _ : TwinDH.TwinQuery (F.Carrier d) => Bool) ⟨Y, Z₁, Z₂⟩)
    all_goals exact .pure _ 1
  · exact .pure _ 1

private theorem eval_run_liftToTypedTwinOracle_eq (d : F.Desc)
    (typedOracle : TwinDH.TwinQuery (F.Carrier d) → Bool)
    (wordPred : List Bool → List Bool → List Bool → Bool)
    (oracle : List Bool → List Bool)
    (hdef : ∀ w, oracle w =
      let q := twinOracleQueryDecoder.decode w
      encBool (encTwinOracleQuery q == w && wordPred q.base q.first q.second))
    (henc : ∀ Y Z₁ Z₂, wordPred (F.encode d Y) (F.encode d Z₁) (F.encode d Z₂) =
      typedOracle ⟨Y, Z₁, Z₂⟩)
    (hnone : ∀ y z₁ z₂,
      (F.decode d y = none ∨ F.decode d z₁ = none ∨ F.decode d z₂ = none) →
        wordPred y z₁ z₂ = false)
    (prog : FunctionOracleComp Unit (List Bool)) :
    ProbComp.eval ((F.liftToTypedTwinOracle d prog).run fun qry => pure (typedOracle qry)) =
      ProbComp.eval (prog.run fun req => pure (oracle req.2)) := by
  rw [liftToTypedTwinOracle, ProbOracleComp.run_simulate]
  congr 2
  funext req
  rw [hdef]
  dsimp only
  split_ifs with hcanon
  · cases h1 : F.decode d (twinOracleQueryDecoder.decode req.2).base <;>
      cases h2 : F.decode d (twinOracleQueryDecoder.decode req.2).first <;>
      cases h3 : F.decode d (twinOracleQueryDecoder.decode req.2).second
    case some.some.some Y Z₁ Z₂ =>
      rw [F.encode_eq_of_decode_eq_some h1, F.encode_eq_of_decode_eq_some h2,
        F.encode_eq_of_decode_eq_some h3]
      simp only [ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, hcanon,
        Bool.true_and, henc]
    all_goals
      have hwp := hnone (twinOracleQueryDecoder.decode req.2).base
        (twinOracleQueryDecoder.decode req.2).first
        (twinOracleQueryDecoder.decode req.2).second (by simp [h1, h2, h3])
      simp [hwp]
  · have hfalse : (encTwinOracleQuery (twinOracleQueryDecoder.decode req.2) == req.2) = false :=
      Bool.eq_false_iff.mpr hcanon
    simp only [hfalse, Bool.false_and, ProbOracleComp.run_pure]

private theorem eval_run_liftToTypedTwinOracle_real (d : F.Desc) (X₁ X₂ : F.Carrier d)
    (prog : FunctionOracleComp Unit (List Bool)) :
    ProbComp.eval ((F.liftToTypedTwinOracle d prog).run fun qry =>
        pure (TwinDH.realTwinDHOracle (F.order d) (F.generator d) X₁ X₂ qry)) =
      ProbComp.eval (prog.run fun req => pure (F.twinDHFunctionOracle d X₁ X₂ req.2)) :=
  F.eval_run_liftToTypedTwinOracle_eq d _ (F.twinDHOraclePred d X₁ X₂)
    (F.twinDHFunctionOracle d X₁ X₂) (fun _ => rfl) (F.twinDHOraclePred_encode d X₁ X₂)
    (fun _ _ _ => F.twinDHOraclePred_of_decode_eq_none d X₁ X₂) prog

private theorem eval_run_liftToTypedTwinOracle_trapdoor (d : F.Desc) (rNat sNat : ℕ)
    (prog : FunctionOracleComp Unit (List Bool)) :
    ProbComp.eval ((F.liftToTypedTwinOracle d prog).run fun qry =>
        pure (TwinDH.trapdoorTestBool (rNat : ZMod (F.order d)) (sNat : ZMod (F.order d)) qry)) =
      ProbComp.eval (prog.run fun req => pure (F.trapdoorFunctionOracle d rNat sNat req.2)) := by
  classical
  exact F.eval_run_liftToTypedTwinOracle_eq d _ (F.trapdoorOraclePred d rNat sNat)
    (F.trapdoorFunctionOracle d rNat sNat) (fun _ => rfl) (F.trapdoorOraclePred_encode d rNat sNat)
    (fun _ _ _ h => F.trapdoorOraclePred_of_not_isElem d rNat sNat
      (by simpa only [F.decode_eq_none_iff, ← F.isElem_eq_false_iff] using h))
    prog

private noncomputable def firstCoordTypedProg (n : ℕ) (d : F.Desc)
    (adversary : F.StrongTwinDHAdversary) (x₁ y : ZMod (F.order d)) (X₁ X₂ : F.Carrier d) :
    ProbOracleComp (fun _ : TwinDH.TwinQuery (F.Carrier d) => Bool) Bool := do
  let out ← F.liftToTypedTwinOracle d
    (adversary ⟨n, d, F.encode d X₁, F.encode d X₂, F.encode d (y • F.generator d)⟩)
  return decide ((twinDHResponseDecoder.decode out).first =
    F.encode d ((x₁ * y) • F.generator d))

/-- **Fixed-group concrete `Q`-query Strong Twin-DH → CDH reduction bound**: for any fixed
`(n, d)` and any word-level Strong Twin-DH adversary making at most `Q` oracle queries on valid
challenges, the fixed-group Strong Twin-DH success probability is at most the CDH success
probability of `F.strongTwinDHToCDHWord adversary` at `d` plus `Q / F.order d + 2 / 2 ^ n`. -/
theorem succProbability_strongTwinDHWordExp_le (n : ℕ) (d : F.Desc)
    (adversary : F.StrongTwinDHAdversary) {Q : ℕ}
    (hQ : ∀ x₁ x₂ y : ZMod (F.order d),
      (adversary ⟨n, d, F.encode d (x₁ • F.generator d), F.encode d (x₂ • F.generator d),
        F.encode d (y • F.generator d)⟩).IsQueryBounded Q) :
    Game.succProbability (F.strongTwinDHWordExperiment n d adversary) ≤
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (F.strongTwinDHToCDHWord adversary) n) +
      (Q : ℝ≥0) / (F.order d : ℝ≥0) + 2 / 2 ^ n := by
  classical
  let u := PMF.uniformOfFintype (ZMod (F.order d))
  let GReal : Game := u.bind fun x₁ => u.bind fun y => u.bind fun x₂ => ProbComp.eval
    ((F.firstCoordTypedProg n d adversary x₁ y (x₁ • F.generator d) (x₂ • F.generator d)).run
      fun qry => pure (TwinDH.realTwinDHOracle (F.order d) (F.generator d)
        (x₁ • F.generator d) (x₂ • F.generator d) qry))
  let trapGame (x₁ y r s : ZMod (F.order d)) : Game :=
    ProbComp.eval ((F.firstCoordTypedProg n d adversary x₁ y (x₁ • F.generator d)
      (TwinDH.trapdoorSecond (F.generator d) (x₁ • F.generator d) r s)).run fun qry =>
        pure (TwinDH.trapdoorTestBool r s qry))
  let GTrap : Game :=
    u.bind fun x₁ => u.bind fun y => u.bind fun r => u.bind fun s => trapGame x₁ y r s
  let GCDH : Game := F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
    (F.strongTwinDHToCDHWord adversary) n
  have hreal : Game.succProbability (F.strongTwinDHWordExperiment n d adversary) ≤
      Game.succProbability GReal := by
    refine Game.succProbability_mono ?_
    simp only [strongTwinDHWordExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    refine PMF.bind_apply_mono_on_support _ _ fun x₁ _ => ?_
    conv_lhs => rw [PMF.bind_comm]
    refine PMF.bind_apply_mono_on_support _ _ fun y _ =>
      PMF.bind_apply_mono_on_support _ _ fun x₂ _ => ?_
    simp only [firstCoordTypedProg, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, eval_run_liftToTypedTwinOracle_real]
    refine PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
    by_cases heq : out = encTwinDHResponse
        ⟨F.encode d ((x₁ * y) • F.generator d), F.encode d ((x₂ * y) • F.generator d)⟩
    · rw [heq, twinDHResponseDecoder.decode_enc]
      simp
    · rw [decide_eq_false heq]
      simp
  have hideal : Game.advantage GReal GTrap ≤ (Q : ℝ≥0) / (F.order d : ℝ≥0) := by
    let instFin : Fintype (F.Carrier d) :=
      Fintype.ofBijective _ (F.toPrimeOrderGroupFamily.smul_generator_bijective d)
    have hcard : Fintype.card (F.Carrier d) = F.order d := by
      simpa only [Nat.card_eq_fintype_card] using F.card_carrier d
    refine Game.advantage_bind_le_nnreal u _ _ fun x₁ =>
      Game.advantage_bind_le_nnreal u _ _ fun y => ?_
    refine TwinDH.advantage_adaptive_fullKey_le hcard (F.generator_ne_zero d) x₁
      (F.firstCoordTypedProg n d adversary x₁ y) fun X₂ => ?_
    obtain ⟨x₂, rfl⟩ := F.smul_generator_surjective d X₂
    exact (F.isQueryBounded_liftToTypedTwinOracle d (hQ x₁ x₂ y)).bind fun _ => .pure _ 0
  have hsamp : Game.advantage GTrap GCDH ≤ 2 / 2 ^ n := by
    have hcdh_eq : GCDH = u.bind fun x₁ => u.bind fun y => (F.sampleExp n d).eval.bind fun r =>
        (F.sampleExp n d).eval.bind fun s =>
          trapGame x₁ y (r : ZMod (F.order d)) (s : ZMod (F.order d)) := by
      simp only [GCDH, u, PrimeOrderGroupFamily.cdhWordGame, Game.withSetup_pure,
        strongTwinDHToCDHWord, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        PMF.pure_bind, bind_assoc, trapGame, firstCoordTypedProg, ProbOracleComp.run_bind,
        ProbOracleComp.run_pure, F.trapdoorSecondWord_encode,
        eval_run_liftToTypedTwinOracle_trapdoor]
    rw [hcdh_eq, Game.advantage_comm]
    refine Game.advantage_bind_le_nnreal u _ _ fun x₁ =>
      Game.advantage_bind_le_nnreal u _ _ fun y =>
        F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d (trapGame x₁ y)
  have hadv : Game.advantage GReal GCDH ≤ (Q : ℝ≥0) / (F.order d : ℝ≥0) + 2 / 2 ^ n := by
    game_trans [GTrap] using [hideal, hsamp]
  exact hreal.trans ((Game.succProbability_le_add_of_advantage_le hadv).trans_eq (by ring))

/-- **Setup-averaged concrete `Q`-query Strong Twin-DH → expected-`1/order` Word-CDH bound**: for
every setup distribution `setup`, adversary making at most `Q` oracle queries on valid challenges,
`strongTwinDHWordGame` success exceeds `cdhWordGame` success by at most
`Q * (∑' d, setup n d * (F.order d)⁻¹).toNNReal + 2 / 2 ^ n`. -/
theorem succProbability_strongTwinDHWordGame_le_expected_inv_order
    (setup : ℕ → PMF F.Desc) (adversary : F.StrongTwinDHAdversary) {n Q : ℕ}
    (hQ : ∀ d ∈ (setup n).support, ∀ x₁ x₂ y : ZMod (F.order d),
      (adversary ⟨n, d, F.encode d (x₁ • F.generator d), F.encode d (x₂ • F.generator d),
        F.encode d (y • F.generator d)⟩).IsQueryBounded Q) :
    Game.succProbability (F.strongTwinDHWordGame setup adversary n) ≤
      Game.succProbability
        (F.toPrimeOrderGroupFamily.cdhWordGame setup (F.strongTwinDHToCDHWord adversary) n) +
      (Q : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 2 / 2 ^ n := by
  have hinv_ne : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top <|
      Probability.PMF.tsum_mul_le_of_support (setup n) fun d _ =>
        ENNReal.inv_le_one.mpr (by exact_mod_cast (F.prime_order d).one_le)
  have hcdh_bind :
      (F.toPrimeOrderGroupFamily.cdhWordGame setup (F.strongTwinDHToCDHWord adversary) n) true =
        ∑' d, setup n d * (F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
          (F.strongTwinDHToCDHWord adversary) n) true := by
    simp only [PrimeOrderGroupFamily.cdhWordGame, Game.withSetup, PMF.pure_bind, PMF.bind_apply]
  rw [← ENNReal.coe_le_coe]
  simp only [Game.coe_succProbability_ennreal, ENNReal.coe_add, ENNReal.coe_mul,
    ENNReal.coe_natCast, ENNReal.coe_toNNReal hinv_ne, strongTwinDHWordGame, PMF.bind_apply,
    hcdh_bind]
  have hmono :
      ∑' d, setup n d * F.strongTwinDHWordExperiment n d adversary true ≤
        ∑' d, setup n d * ((F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
            (F.strongTwinDHToCDHWord adversary) n) true +
          ((Q : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ + ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞))) := by
    refine Probability.PMF.tsum_mul_mono_support (setup n) fun d hd => ?_
    have hq_nn : (F.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
    have h1 := ENNReal.coe_le_coe.mpr
      (F.succProbability_strongTwinDHWordExp_le n d adversary (hQ d hd))
    simp only [Game.coe_succProbability_ennreal, ENNReal.coe_add, ENNReal.coe_div hq_nn,
      ENNReal.coe_natCast] at h1
    simpa only [div_eq_mul_inv, add_assoc] using h1
  refine hmono.trans_eq ?_
  rw [tsum_congr fun d => mul_add ((setup n) d) _ _, tsum_add,
    Probability.PMF.tsum_mul_affine (setup n) (fun d => (F.order d : ℝ≥0∞)⁻¹) Q, add_assoc]

/-- **Setup-averaged concrete `Q`-query Strong Twin-DH → Word-CDH bound**: when every supported
group at parameter `n` has order at least `m > 0` and `adversary` makes at most `Q` oracle queries
on valid challenges, `strongTwinDHWordGame` success is at most `cdhWordGame` success of
`F.strongTwinDHToCDHWord adversary` plus `Q / m + 2 / 2 ^ n`. -/
theorem succProbability_strongTwinDHWordGame_le (setup : ℕ → PMF F.Desc)
    (adversary : F.StrongTwinDHAdversary) {n m Q : ℕ}
    (hm0 : 0 < m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d)
    (hQ : ∀ d ∈ (setup n).support, ∀ x₁ x₂ y : ZMod (F.order d),
      (adversary ⟨n, d, F.encode d (x₁ • F.generator d), F.encode d (x₂ • F.generator d),
        F.encode d (y • F.generator d)⟩).IsQueryBounded Q) :
    Game.succProbability (F.strongTwinDHWordGame setup adversary n) ≤
      Game.succProbability
        (F.toPrimeOrderGroupFamily.cdhWordGame setup (F.strongTwinDHToCDHWord adversary) n) +
      (Q : ℝ≥0) / (m : ℝ≥0) + 2 / 2 ^ n := by
  have hexp := F.succProbability_strongTwinDHWordGame_le_expected_inv_order setup adversary hQ
  have hm_ne : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hsum_le : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≤ (m : ℝ≥0∞)⁻¹ :=
    Probability.PMF.tsum_mul_le_of_support (setup n) fun d hd =>
      ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hm d hd))
  rw [← ENNReal.coe_natCast m, ← ENNReal.coe_inv hm_ne] at hsum_le
  have hinv_le : (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤ (m : ℝ≥0)⁻¹ := by
    simpa only [ENNReal.toNNReal_coe] using ENNReal.toNNReal_mono ENNReal.coe_ne_top hsum_le
  rw [div_eq_mul_inv]
  exact hexp.trans (by gcongr)

/-- **Setup-averaged concrete `Q`-query Strong Twin-DH → typed CDH bound** using
`F.strongTwinDHToTypedCDH adversary`. -/
theorem succProbability_strongTwinDHWordGame_le_cdhGame (setup : ℕ → PMF F.Desc)
    (adversary : F.StrongTwinDHAdversary) {n m Q : ℕ}
    (hm0 : 0 < m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d)
    (hQ : ∀ d ∈ (setup n).support, ∀ x₁ x₂ y : ZMod (F.order d),
      (adversary ⟨n, d, F.encode d (x₁ • F.generator d), F.encode d (x₂ • F.generator d),
        F.encode d (y • F.generator d)⟩).IsQueryBounded Q) :
    Game.succProbability (F.strongTwinDHWordGame setup adversary n) ≤
      Game.succProbability
        (F.toPrimeOrderGroupFamily.cdhGame setup (F.strongTwinDHToTypedCDH adversary) n) +
      (Q : ℝ≥0) / (m : ℝ≥0) + 2 / 2 ^ n := by
  have h1 := F.succProbability_strongTwinDHWordGame_le setup adversary hm0 hm hQ
  have h2 := F.succProbability_cdhWordGame_le_cdhGame setup (F.strongTwinDHToCDHWord adversary) n
  refine h1.trans ?_
  gcongr
  exact h2

/-! ### Asymptotic Strong Twin-DH transfers from `WordCDH` and `CDH` (toward #11843) -/

private theorem length_encStrongTwinDHInput_le (setup : ℕ → PMF F.Desc) {L : ℕ → ℕ}
    (hDesc : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ L n) :
    ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, ∀ x₁ x₂ y : ZMod (F.order d),
      (encStrongTwinDHInput F.toPrimeOrderGroupFamily
        ⟨n, d, F.encode d (x₁ • F.generator d), F.encode d (x₂ • F.generator d),
          F.encode d (y • F.generator d)⟩).length ≤ c * (L n + n + 1) ^ k := by
  obtain ⟨ce, ke, hlen⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  let bound (M : ℕ) : ℕ :=
    2 * M + 2 * M + 4 * (ce * (M + 1) ^ ke) + 4 * (ce * (M + 1) ^ ke) +
      ce * (M + 1) ^ ke + 8
  have hpoly : PolynomiallyBounded bound := by
    dsimp only [bound]
    fun_prop
  obtain ⟨c, k, hck⟩ := polynomiallyBounded_iff_le.mp hpoly
  refine ⟨c, k, fun n d hd x₁ x₂ y => ?_⟩
  let M := L n + n
  have hdn : (F.encDesc d).length ≤ M := (hDesc n d hd).trans (Nat.le_add_right _ _)
  have he (e : ZMod (F.order d)) : (F.encode d (e • F.generator d)).length ≤ ce * (M + 1) ^ ke :=
    (hlen d _).trans (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (Nat.add_le_add_right hdn 1) ke))
  have hx₁ := he x₁
  have hx₂ := he x₂
  have hy := he y
  have htotal :
      (encStrongTwinDHInput F.toPrimeOrderGroupFamily
        ⟨n, d, F.encode d (x₁ • F.generator d), F.encode d (x₂ • F.generator d),
          F.encode d (y • F.generator d)⟩).length ≤ bound M := by
    dsimp only [bound]
    enc_len [encStrongTwinDHInput_apply]
  exact htotal.trans (hck M)

/-- Unregistered intermediate step toward #11843, not a registered cited result:
from the registered assumption `WordCDH setup`, derives `F.StrongTwinDH setup` whenever `setup n`
produces group descriptions of polynomially bounded bit-length `≤ L n` (`hL`, `hDesc`), in the
framed word-level `StrongTwinDHAdversary` model with uniform strict-PPT adversaries and fair-coin
`sampleExp` draws (`+ 2 / 2 ^ n`), via `CDH.negligible_expected_inv_order` (`CDH → StrongTwinDH`
direction only; Cash–Kiltz–Shoup citation/locators and registration deferred to #11843). -/
theorem WordCDH.strongTwinDH {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc}
    (hWordCDH : F.toPrimeOrderGroupFamily.WordCDH setup)
    {L : ℕ → ℕ} (hL : PolynomiallyBounded L)
    (hDesc : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ L n) :
    F.StrongTwinDH setup := by
  intro adversary hA
  obtain ⟨cQ, kQ, hqb⟩ := hA.query_bounds
  obtain ⟨cI, kI, hlen⟩ := F.length_encStrongTwinDHInput_le setup hDesc
  let Q (n : ℕ) : ℕ := cQ * (cI * (L n + n + 1) ^ kI + 1) ^ kQ
  have hQpoly : PolynomiallyBounded Q := by
    dsimp only [Q]
    fun_prop
  have hQ_bound (n : ℕ) (d : F.Desc) (hd : d ∈ (setup n).support)
      (x₁ x₂ y : ZMod (F.order d)) :
      (adversary ⟨n, d, F.encode d (x₁ • F.generator d), F.encode d (x₂ • F.generator d),
        F.encode d (y • F.generator d)⟩).IsQueryBounded (Q n) :=
    (hqb _).1.mono (Nat.mul_le_mul_left cQ
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hlen n d hd x₁ x₂ y) 1) kQ))
  have hcdh : Negligible fun n => Game.succProbability
      (F.toPrimeOrderGroupFamily.cdhWordGame setup (F.strongTwinDHToCDHWord adversary) n) :=
    hWordCDH _ (F.isPPTOn_strongTwinDHToCDHWord hA)
  have hinv := hWordCDH.cdh.negligible_expected_inv_order
  have htrap : Negligible fun n =>
      (Q n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
    hinv.polynomiallyBounded_mul hQpoly
  negligible using fun n =>
    F.succProbability_strongTwinDHWordGame_le_expected_inv_order setup adversary (hQ_bound n)

/-- Unregistered intermediate step toward #11843, not a registered cited result:
from the registered assumption `CDH setup`, derives `F.StrongTwinDH setup` under polynomially
bounded group descriptions (`hL`, `hDesc`) via `cdh_iff_encoded` and `WordCDH.strongTwinDH`
(framed word-level model, uniform strict PPT, fair-coin `sampleExp` draws, `CDH → StrongTwinDH`
direction only; Cash–Kiltz–Shoup citation/locators and registration deferred to #11843). -/
theorem CDH.strongTwinDH {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc}
    (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    {L : ℕ → ℕ} (hL : PolynomiallyBounded L)
    (hDesc : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ L n) :
    F.StrongTwinDH setup :=
  WordCDH.strongTwinDH ((F.cdh_iff_encoded setup).mp hCDH) hL hDesc

/-! ### Zero-query guessing bound and refutation helper -/

/-- Deterministic `0`-query Strong Twin-DH adversary guessing `(0, 0) = (encode 0, encode 0)`. -/
@[expose] def strongTwinDHZeroGuesser : F.StrongTwinDHAdversary := fun x =>
  pure (encTwinDHResponse
    ⟨F.encode x.groupParameters 0, F.encode x.groupParameters 0⟩)

/-- `F.strongTwinDHZeroGuesser` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_strongTwinDHZeroGuesser :
    IsOraclePPTOn (encStrongTwinDHInput F.toPrimeOrderGroupFamily) encBits
      F.strongTwinDHZeroGuesser := by
  have hzero := F.toPrimeOrderGroupFamily.computableInPolyTime_encode_zero
    (enc := encStrongTwinDHInput F.toPrimeOrderGroupFamily)
    (d := fun x => x.groupParameters) (by fun_prop)
  have hdet : ComputableInPolyTime
      (fun x : StrongTwinDHInput F.toPrimeOrderGroupFamily =>
        encTwinDHResponse ⟨F.encode x.groupParameters 0, F.encode x.groupParameters 0⟩)
      (encStrongTwinDHInput F.toPrimeOrderGroupFamily) encBits := by
    polytime
  exact hdet.isPPTOn.isOraclePPTOn

/-- Exact acceptance probability of `F.strongTwinDHZeroGuesser` in `strongTwinDHWordExperiment`:
`(q ^ 2 + q - 1) / q ^ 3` where `q = F.order d` (winning iff `y = 0` or `x₁ = x₂ = 0`). -/
theorem succProbability_strongTwinDHWordExp_zeroGuesser (n : ℕ) (d : F.Desc) :
    Game.succProbability (F.strongTwinDHWordExperiment n d F.strongTwinDHZeroGuesser) =
      (((F.order d : ℝ≥0) ^ 2 + F.order d - 1) / (F.order d : ℝ≥0) ^ 3) := by
  classical
  let q := F.order d
  have : Fact q.Prime := ⟨F.prime_order d⟩
  let u := PMF.uniformOfFintype (ZMod q)
  have hq : 1 ≤ q := (F.prime_order d).one_le
  have hzero_enc : F.encode d (0 : F.Carrier d) = F.encode d ((0 : ZMod q) • F.generator d) := by
    rw [zero_smul]
  have hinner (y : ZMod q) :
      (u.bind fun x₁ => u.bind fun x₂ =>
        PMF.pure (decide (0 = x₁ * y) && decide (0 = x₂ * y))) true =
        if y = 0 then (1 : ℝ≥0∞) else ((q : ℝ≥0∞) ^ 2)⁻¹ := by
    by_cases hy : y = 0
    · simp [hy, PMF.bind_const]
    · simp only [hy, ↓reduceIte, eq_comm, mul_eq_zero, or_false]
      rw [Cslib.Probability.PMF.bind_bind_pure_decide_eq_and_decide_eq_apply_true]
      simp [u, PMF.uniformOfFintype_apply, ZMod.card, ENNReal.mul_inv, pow_two]
  have hcomm :
      (F.strongTwinDHWordExperiment n d F.strongTwinDHZeroGuesser) true =
        (u.bind fun y => u.bind fun x₁ => u.bind fun x₂ =>
          PMF.pure (decide (0 = x₁ * y) && decide (0 = x₂ * y))) true := by
    simp only [strongTwinDHWordExperiment, strongTwinDHZeroGuesser, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind,
      encTwinDHResponse.injective.eq_iff, TwinDHResponse.mk.injEq, hzero_enc,
      (F.encode_injective d).eq_iff,
      (F.toPrimeOrderGroupFamily.smul_generator_injective d).eq_iff, Bool.decide_and]
    congr 1
    pmf_swap
  have hsum :
      (F.strongTwinDHWordExperiment n d F.strongTwinDHZeroGuesser) true =
        (q : ℝ≥0∞)⁻¹ * (1 + ((q - 1 : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) ^ 2)⁻¹) := by
    rw [hcomm, PMF.bind_apply, tsum_fintype]
    simp only [u, PMF.uniformOfFintype_apply, ZMod.card, hinner, ← Finset.mul_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), ↓reduceIte]
    rw [Finset.sum_congr rfl fun _ hy => ite_eq_right_iff.mpr fun h0 =>
          ((Finset.mem_erase.mp hy).1 h0).elim,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    ring
  apply NNReal.eq
  dsimp only [q] at hsum ⊢
  rw [Game.coe_succProbability, hsum]
  ennreal_to_real
  rw [Nat.cast_sub hq, Nat.cast_one, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_sub (show (1 : ℝ≥0) ≤ (F.order d : ℝ≥0) ^ 2 + F.order d from
      by exact_mod_cast (show 1 ≤ F.order d ^ 2 + F.order d by nlinarith))]
  push_cast
  have hqr : (F.order d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  field_simp
  ring

/-- When every group in `(setup n).support` has order at most `M`, `F.strongTwinDHZeroGuesser`
wins `F.strongTwinDHWordGame setup` with probability at least `(M : ℝ≥0)⁻¹`. -/
theorem inv_le_succProbability_strongTwinDHWordGame_zeroGuesser (setup : ℕ → PMF F.Desc)
    {n M : ℕ} (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ ≤
      Game.succProbability (F.strongTwinDHWordGame setup F.strongTwinDHZeroGuesser n) := by
  refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
  refine Probability.PMF.le_bind_apply_on_support _ fun d hd => ?_
  have hM0_nn : (M : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((F.prime_order d).pos.trans_le (hM d hd)).ne'
  rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top _ true), ← ENNReal.coe_inv hM0_nn,
    ENNReal.coe_le_coe]
  change _ ≤ Game.succProbability (F.strongTwinDHWordExperiment n d F.strongTwinDHZeroGuesser)
  rw [F.succProbability_strongTwinDHWordExp_zeroGuesser]
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (F.prime_order d).pos.trans_le (hM d hd)
  have hq1 : 1 ≤ F.order d := (F.prime_order d).one_le
  have hq0 : (0 : ℝ) < F.order d := by exact_mod_cast hq1
  have hq1r : (1 : ℝ) ≤ F.order d := by exact_mod_cast hq1
  have hle : (F.order d : ℝ) ≤ M := by exact_mod_cast hM d hd
  rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_sub (show (1 : ℝ≥0) ≤ (F.order d : ℝ≥0) ^ 2 + F.order d from
      by exact_mod_cast Nat.le_add_left_of_le hq1)]
  push_cast
  rw [inv_eq_one_div, div_le_div_iff₀ hM0 (pow_pos hq0 3)]
  have hpos : (0 : ℝ) ≤ (F.order d : ℝ) ^ 2 + F.order d - 1 := by nlinarith
  calc (1 : ℝ) * (F.order d : ℝ) ^ 3 ≤ ((F.order d : ℝ) ^ 2 + F.order d - 1) * F.order d := by
        nlinarith
    _ ≤ ((F.order d : ℝ) ^ 2 + F.order d - 1) * M := mul_le_mul_of_nonneg_left hle hpos

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
