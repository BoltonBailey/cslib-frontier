/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.GapCDH.Assumption
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.NominalGroup
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.RealizePPT

/-!
# Encoded Strong / Gap Diffie–Hellman and the `k`-Preimage Reduction

This module formalizes the Strong / Gap Diffie–Hellman problem over shared-secret encodings
(`ElementToSharedSecret`) specified in [ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3
(commit `f66e61012992`), together with the lossless `k`-preimage reduction from standard
`DecodablePrimeOrderGroupFamily.GapCDH`
(`CslibFrontier/Crypto/Computational/DiffieHellman/GapCDH/Assumption.lean`):

* **Typed `NominalGroup` Encoded-SDH**: `nominalGroupEncodedDDHOracle` and
  `nominalGroupEncodedSDHExperiment` directly over `NominalGroup.dhSharedSecret` and
  `NominalGroup.elementToSharedSecret`.
* **Family-level `SharedSecretEncoding` and `EncodedGapDH`**: lifts `elementToSharedSecret`
  (`SharedSecretEncoding.ofNominalGroup`) onto any `DecodablePrimeOrderGroupFamily` `F`, defines
  the encoded fixed-base DDH oracle `encodedDDHFunctionOracle` (reusing `DDHOracleQuery` and
  `encDDHOracleQuery` from
  `CslibFrontier/Crypto/Computational/DiffieHellman/GapCDH/Assumption.lean`) and
  `encodedGapDHWordGame` (reusing `GapCDHInput` and `F.GapCDHAdversary`), and proves exact
  coincidence with `F.GapCDH` on canonical encodings (`encodedGapDH_canonical_iff_gapCDH`).
* **Lossless `k`-preimage reduction (`PR #130` §6.1.3)**: whenever `E : SharedSecretEncoding F`
  admits a uniform polynomial-time bounded-preimage enumerator `P : E.PreimageSpec` returning at
  most `k = P.maxPreimages` candidates (covering `k = 1` via `PreimageSpec.ofPartialInverse` for
  Curve25519 u-coordinates and `k = 2` via `PreimageSpec.ofNegPair` for P-256 / P-384
  x-coordinates), `encodedGapDHToGapCDH` simulates every encoded DDH query using at most `k` calls
  to the standard DDH oracle and extracts `F.encode d ((a * b) • g)` from the adversary's output
  using at most `k` calls:
  * **Uniform strict oracle-PPT certificate** (`isOraclePPTOn_encodedGapDHToGapCDH`),
  * **Exact query overhead** `≤ k * q + k` (`isQueryBounded_encodedGapDHToGapCDH`),
  * **Lossless concrete bound** `Succ_EncodedGapDH(A) ≤ Succ_GapCDH(R A)`
    (`succProbability_encodedGapDHWordGame_le`), and
  * **Asymptotic theorem** `GapCDH.encodedGapDH : F.GapCDH setup → E.PreimageSpec → EncodedGapDH`.
* **Checked negative witnesses & `k = 1, 2` non-vacuity**: constant `elementToSharedSecret` breaks
  both `encodedGapDHWordGame` (`not_encodedGapDH_const`, success probability `1`) and
  `nominalGroupEncodedSDHExperiment`
  (`succProbability_nominalGroupEncodedSDHExperiment_const_eq_one`), and a concrete `ZMod 7`
  `DecodablePrimeOrderGroupFamily` inhabits both `k = 1` (zero-rejecting identity) and `k = 2`
  (negation-invariant `{P, -P}` compression) `PreimageSpec` instances.

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.nominalGroupEncodedDDHOracle`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.nominalGroupEncodedSDHExperiment`: typed
  `NominalGroup` Encoded-SDH oracle and experiment.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.SharedSecretEncoding`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.SharedSecretEncoding.ofNominalGroup`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.SharedSecretEncoding.canonical`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.SharedSecretEncoding.const`: fallible shared-secret
  encoding interface over a `DecodablePrimeOrderGroupFamily`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.encodedDDHOraclePred`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.encodedDDHFunctionOracle`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.encodedGapDHWordGame`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.EncodedGapDH`: word-level encoded DDH oracle,
  Encoded-Gap-DH game, and asymptotic assumption.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.SharedSecretEncoding.PreimageSpec`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.SharedSecretEncoding.PreimageSpec.ofPartialInverse`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.SharedSecretEncoding.PreimageSpec.ofNegPair`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.encodedDDHSimHandler`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.extractPreimageDH`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.encodedGapDHToGapCDH`: `k`-preimage specification and
  explicit reduction to `DecodablePrimeOrderGroupFamily.GapCDH`.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.nominalGroupEncodedDDHOracle_eq_encodedDDHOraclePred`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.encodedDDHFunctionOracle_ofNominalGroup`: exact
  bridge between typed `nominalGroupEncodedDDHOracle` and word-level `encodedDDHOraclePred` /
  `encodedDDHFunctionOracle` via `SharedSecretEncoding.ofNominalGroup`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.encodedGapDH_canonical_iff_gapCDH`: canonical
  encodings recover `DecodablePrimeOrderGroupFamily.GapCDH` identically.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.isOraclePPTOn_encodedGapDHToGapCDH`: uniform strict
  oracle-PPT certificate for `encodedGapDHToGapCDH`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.isQueryBounded_encodedGapDHToGapCDH`: exact `k * q + k`
  oracle-query overhead bound.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.succProbability_encodedGapDHWordGame_le`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.GapCDH.encodedGapDH`: concrete lossless reduction bound
  and asymptotic `GapCDH → EncodedGapDH` security theorem.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.succProbability_encodedGapDHWordGame_const_eq_one`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.not_encodedGapDH_const`, and the typed `NominalGroup`
  constant-encoding witness `succProbability_nominalGroupEncodedSDHExperiment_const_eq_one`:
  checked negative witnesses for constant shared-secret encodings.

## References

* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3 (commit `f66e61012992`).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], 3rd edition,
  §12.4.4, p. 434.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Section 1: Typed `NominalGroup` Encoded Strong Diffie–Hellman (`EncodedSDH`) -/

section TypedNominalGroupSDH

variable {Elem Scalar WireElem Seed SS : Type}

/-- Encoded Strong Diffie–Hellman verification oracle `DH_x(Y, z)` for a `NominalGroup`
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3): returns `true` iff `Y` deserializes and
`ElementToSharedSecret(Exp(Y, x)) = some z`. -/
def nominalGroupEncodedDDHOracle [DecidableEq SS]
    (G : NominalGroup Elem Scalar WireElem Seed SS) (x : Scalar) (q : WireElem × SS) :
    ProbComp Bool :=
  pure (decide (G.dhSharedSecret q.1 x = some q.2))

/-- Typed Encoded Strong Diffie–Hellman (`EncodedSDH`) experiment over a `NominalGroup`
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3): sample `x, y ← G.sampleScalar`, run `A` on
`(G.publicKey x, G.publicKey y)` with verification oracle `DH_x(Y, z)`, and accept iff `A` outputs
`z` satisfying `ElementToSharedSecret(Exp(Exp(g, y), x)) = some z`. -/
def nominalGroupEncodedSDHExperiment [DecidableEq SS]
    (G : NominalGroup Elem Scalar WireElem Seed SS)
    (A : WireElem × WireElem → ProbOracleComp (fun _ : WireElem × SS => Bool) SS) :
    Experiment := do
  let x ← G.sampleScalar
  let y ← G.sampleScalar
  let guess ← (A (G.publicKey x, G.publicKey y)).run (nominalGroupEncodedDDHOracle G x)
  return decide (G.dhSharedSecret (G.publicKey y) x = some guess)

end TypedNominalGroupSDH

/-! ### Section 2: Family-Level `SharedSecretEncoding` and `EncodedGapDH` -/

/-- A fallible shared-secret encoding `ElementToSharedSecret` over a
`DecodablePrimeOrderGroupFamily` `F` ([ConnollyBarnesGrubbs2026], PR `#130` Sections 4.2 and
6.1.3): maps each group element `P ∈ F.Carrier d` to an optional shared-secret bit string (returning
`none` on rejected elements such as the identity or all-zero X25519 output). -/
structure SharedSecretEncoding (F : DecodablePrimeOrderGroupFamily) where
  /-- Fallible shared-secret extraction `ElementToSharedSecret(P)` at group description `d`. -/
  toSharedSecret : (d : F.Desc) → F.Carrier d → Option (List Bool)

namespace SharedSecretEncoding

/-- Lift a family of `NominalGroup`s backed by `F.Carrier d` into a `SharedSecretEncoding F` via
a bit-string serialization `toBits` of `SS` (e.g., `id` for `List Bool` or `bytesToBitsBE` for
`List Byte`). -/
def ofNominalGroup {F : DecodablePrimeOrderGroupFamily} {WireElem Seed SS : Type}
    (G : (d : F.Desc) → NominalGroup (F.Carrier d) (ZMod (F.order d)) WireElem Seed SS)
    (toBits : SS → List Bool) : SharedSecretEncoding F where
  toSharedSecret d e := ((G d).elementToSharedSecret e).map toBits

/-- The canonical encoding `P ↦ some (F.encode d P)` (`k = 1`, recovering standard `GapCDH`). -/
def canonical (F : DecodablePrimeOrderGroupFamily) : SharedSecretEncoding F where
  toSharedSecret d e := some (F.encode d e)

/-- The degenerate constant encoding `P ↦ some w`, used as a negative witness. -/
def const (F : DecodablePrimeOrderGroupFamily) (w : List Bool) : SharedSecretEncoding F where
  toSharedSecret _ _ := some w

end SharedSecretEncoding

/-- Word-level fixed-base encoded DDH predicate `DH_y(u, z)` ([ConnollyBarnesGrubbs2026], PR `#130`
Section 6.1.3): `true` iff `u` decodes canonically to `U : F.Carrier d` and
`E.toSharedSecret d (y • U) = some z`. -/
def encodedDDHOraclePred (F : DecodablePrimeOrderGroupFamily) (E : SharedSecretEncoding F)
    (d : F.Desc) (y : ZMod (F.order d)) (u z : List Bool) : Bool :=
  match F.decode d u with
  | some U => E.toSharedSecret d (y • U) == some z
  | none => false

/-- On canonical group encodings `F.encode d U`, `encodedDDHOraclePred` decides
`E.toSharedSecret d (y • U) = some z`. -/
@[simp, scoped grind =] theorem encodedDDHOraclePred_encode (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (d : F.Desc) (y : ZMod (F.order d)) (U : F.Carrier d)
    (z : List Bool) :
    encodedDDHOraclePred F E d y (F.encode d U) z =
      decide (E.toSharedSecret d (y • U) = some z) := by
  simp only [encodedDDHOraclePred, F.decode_encode, beq_eq_decide]

/-- Characterization of `encodedDDHOraclePred F E d y u z = true`. -/
theorem encodedDDHOraclePred_eq_true_iff (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (d : F.Desc) (y : ZMod (F.order d)) (u z : List Bool) :
    encodedDDHOraclePred F E d y u z = true ↔
      ∃ U : F.Carrier d, u = F.encode d U ∧ E.toSharedSecret d (y • U) = some z := by
  constructor
  · intro h
    cases hdec : F.decode d u with
    | none => simp only [encodedDDHOraclePred, hdec, Bool.false_eq_true] at h
    | some U =>
      simp only [encodedDDHOraclePred, hdec, beq_iff_eq] at h
      exact ⟨U, F.encode_eq_of_decode_eq_some hdec, h⟩
  · rintro ⟨U, rfl, hss⟩
    grind

/-- On `SharedSecretEncoding.canonical F`, `encodedDDHOraclePred` agrees identically with
`F.ddhOraclePred`. -/
@[simp, scoped grind =] theorem encodedDDHOraclePred_canonical (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (y : ZMod (F.order d)) (u v : List Bool) :
    encodedDDHOraclePred F (.canonical F) d y u v = F.ddhOraclePred d y u v := by
  apply Bool.eq_iff_iff.mpr
  rw [encodedDDHOraclePred_eq_true_iff, F.ddhOraclePred_eq_true_iff]
  simp only [SharedSecretEncoding.canonical, Option.some.injEq, eq_comm]

/-- Word-level fixed-base encoded DDH oracle `O_{E, y}` ([ConnollyBarnesGrubbs2026], PR `#130`
Section 6.1.3): on a canonical framed query `encDDHOracleQuery ⟨u, z⟩`, returns
`encBool (encodedDDHOraclePred F E d y u z)`, and `encBool false` on non-canonical words. -/
def encodedDDHFunctionOracle (F : DecodablePrimeOrderGroupFamily) (E : SharedSecretEncoding F)
    (d : F.Desc) (y : ZMod (F.order d)) (w : List Bool) : List Bool :=
  let q := ddhOracleQueryDecoder.decode w
  encBool (encDDHOracleQuery q == w && encodedDDHOraclePred F E d y q.base q.target)

/-- Evaluating `encodedDDHFunctionOracle` on a canonical `encDDHOracleQuery ⟨u, z⟩`. -/
@[scoped grind =] theorem encodedDDHFunctionOracle_encDDHOracleQuery
    (F : DecodablePrimeOrderGroupFamily) (E : SharedSecretEncoding F) (d : F.Desc)
    (y : ZMod (F.order d)) (u z : List Bool) :
    encodedDDHFunctionOracle F E d y (encDDHOracleQuery ⟨u, z⟩) =
      encBool (encodedDDHOraclePred F E d y u z) := by
  simp only [encodedDDHFunctionOracle, ddhOracleQueryDecoder.decode_enc, beq_self_eq_true,
    Bool.true_and]

/-- Querying `queryDDHWord u z` against `encodedDDHFunctionOracle` evaluates `encodedDDHOraclePred`.
-/
@[simp] theorem run_queryDDHWord_encoded (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (d : F.Desc) (y : ZMod (F.order d)) (u z : List Bool) :
    (queryDDHWord u z).run (fun req => pure (encodedDDHFunctionOracle F E d y req.2)) =
      pure (encodedDDHOraclePred F E d y u z) := by
  simp only [queryDDHWord, ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure]
  grind [Decoder.bool.decode_enc]

/-- **Bridge between typed `nominalGroupEncodedDDHOracle` and word-level `encodedDDHOraclePred`**
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3): whenever `G d` agrees with `F` on element
deserialization and scalar multiplication and `toBits` is injective, `nominalGroupEncodedDDHOracle`
on `(u, ss)` coincides with `encodedDDHOraclePred F (.ofNominalGroup G toBits)` on `(u, toBits ss)`
across valid wire elements, invalid wire elements (`decode = none`), and rejected shared secrets
(`elementToSharedSecret = none`). -/
theorem nominalGroupEncodedDDHOracle_eq_encodedDDHOraclePred
    {F : DecodablePrimeOrderGroupFamily} {Seed SS : Type} [DecidableEq SS]
    (G : (d : F.Desc) → NominalGroup (F.Carrier d) (ZMod (F.order d)) (List Bool) Seed SS)
    {toBits : SS → List Bool} (hinj : Function.Injective toBits) (d : F.Desc)
    (hdes : ∀ u, (G d).deserializeElement u = F.decode d u)
    (hexp : ∀ (e : F.Carrier d) (y : ZMod (F.order d)), (G d).expElem e y = y • e)
    (y : ZMod (F.order d)) (u : List Bool) (ss : SS) :
    nominalGroupEncodedDDHOracle (G d) y (u, ss) =
      pure (encodedDDHOraclePred F (.ofNominalGroup G toBits) d y u (toBits ss)) := by
  simp only [nominalGroupEncodedDDHOracle, NominalGroup.dhSharedSecret, NominalGroup.expToElem,
    encodedDDHOraclePred, SharedSecretEncoding.ofNominalGroup, hdes]
  cases F.decode d u with
  | none => rfl
  | some U =>
    simp only [Option.map_some, Option.bind_some, hexp]
    cases (G d).elementToSharedSecret (y • U) with
    | none => rfl
    | some ss' =>
      simp only [Option.map_some, Option.some.injEq, beq_eq_decide, hinj.eq_iff]

/-- **Word-level `encodedDDHFunctionOracle` bridge for `SharedSecretEncoding.ofNominalGroup`**: on
any canonical query `encDDHOracleQuery ⟨u, toBits ss⟩`, `encodedDDHFunctionOracle` evaluates
`encBool (decide ((G d).dhSharedSecret u y = some ss))`. -/
theorem encodedDDHFunctionOracle_ofNominalGroup
    {F : DecodablePrimeOrderGroupFamily} {Seed SS : Type} [DecidableEq SS]
    (G : (d : F.Desc) → NominalGroup (F.Carrier d) (ZMod (F.order d)) (List Bool) Seed SS)
    {toBits : SS → List Bool} (hinj : Function.Injective toBits) (d : F.Desc)
    (hdes : ∀ u, (G d).deserializeElement u = F.decode d u)
    (hexp : ∀ (e : F.Carrier d) (y : ZMod (F.order d)), (G d).expElem e y = y • e)
    (y : ZMod (F.order d)) (u : List Bool) (ss : SS) :
    encodedDDHFunctionOracle F (.ofNominalGroup G toBits) d y (encDDHOracleQuery ⟨u, toBits ss⟩) =
      encBool (decide ((G d).dhSharedSecret u y = some ss)) := by
  have h := nominalGroupEncodedDDHOracle_eq_encodedDDHOraclePred G hinj d hdes hexp y u ss
  simp only [nominalGroupEncodedDDHOracle] at h
  injection h with hEq
  rw [encodedDDHFunctionOracle_encDDHOracleQuery, ← hEq]

/-- Word-level Encoded Gap Diffie–Hellman (`EncodedGapDH` / `EncodedSDH`) game
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3; [KatzLindell2020], §12.4.4, p. 434):
draw `d ← setup n` and independent uniform `a, b : ZMod (F.order d)`, run `adversary` on
`⟨n, d, F.encode d (a • g), F.encode d (b • g)⟩` with oracle `encodedDDHFunctionOracle F E d b`,
and accept iff `E.toSharedSecret d ((a * b) • g) = some guess`. -/
noncomputable def encodedGapDHWordGame (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (setup : ℕ → PMF F.Desc) (adversary : F.GapCDHAdversary)
    (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let a ← $ᵗ ZMod (F.order d)
    let b ← $ᵗ ZMod (F.order d)
    let guess ← (adversary
      ⟨n, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩).run
      fun req => pure (encodedDDHFunctionOracle F E d b req.2)
    return decide (E.toSharedSecret d ((a * b) • F.generator d) = some guess)

/-- On `SharedSecretEncoding.canonical F`, `encodedGapDHWordGame` equals `F.gapCDHWordGame`
identically. -/
theorem encodedGapDHWordGame_canonical (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (adversary : F.GapCDHAdversary) (n : ℕ) :
    encodedGapDHWordGame F (.canonical F) setup adversary n =
      F.gapCDHWordGame setup adversary n := by
  simp only [encodedGapDHWordGame, DecodablePrimeOrderGroupFamily.gapCDHWordGame,
    encodedDDHFunctionOracle, DecodablePrimeOrderGroupFamily.ddhFunctionOracle,
    encodedDDHOraclePred_canonical]
  refine congrArg (Game.withSetup (setup n)) (funext fun d =>
    congrArg (Bind.bind _) (funext fun a =>
      congrArg (Bind.bind _) (funext fun b =>
        congrArg (Bind.bind _) (funext fun guess => ?_))))
  simp only [SharedSecretEncoding.canonical, Option.some.injEq]
  exact congrArg pure (decide_eq_decide.mpr eq_comm)

/-- **The asymptotic Encoded Gap Diffie–Hellman (`EncodedGapDH` / `EncodedSDH`) assumption**
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3; [KatzLindell2020], §12.4.4, p. 434): every
uniform strict oracle-PPT adversary on `encGapCDHInput` wins `encodedGapDHWordGame F E setup` with
negligible probability.

Deviations from [ConnollyBarnesGrubbs2026] PR `#130` Section 6.1.3:
* Group parameters are drawn from an arbitrary `setup : ℕ → PMF F.Desc` and exponents `a, b` are
  uniform on `ZMod (F.order d)` (including `0`, matching `DecodablePrimeOrderGroupFamily.GapCDH`).
* Inputs, oracle queries, and outputs are bit strings; `encodedDDHFunctionOracle` returns
  `encBool false` on non-canonical framing or out-of-group queries. -/
def EncodedGapDH (F : DecodablePrimeOrderGroupFamily) (E : SharedSecretEncoding F)
    (setup : ℕ → PMF F.Desc) : Prop :=
  ∀ adversary : F.GapCDHAdversary,
    IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits adversary →
      Negligible fun n => Game.succProbability (encodedGapDHWordGame F E setup adversary n)

/-- On `SharedSecretEncoding.canonical F`, `EncodedGapDH` is equivalent to `F.GapCDH`. -/
theorem encodedGapDH_canonical_iff_gapCDH (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) :
    EncodedGapDH F (.canonical F) setup ↔ F.GapCDH setup := by
  simp only [EncodedGapDH, DecodablePrimeOrderGroupFamily.GapCDH, encodedGapDHWordGame_canonical]

/-! ### Section 3: The `k`-Preimage Reduction from `GapCDH` to `EncodedGapDH` -/

/-- Efficient bounded-preimage inverter for a `SharedSecretEncoding` `E` over `F`
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3): given `(d, z)`, enumerates at most
`maxPreimages` candidate encoded elements containing every `F.encode d P` with
`E.toSharedSecret d P = some z`, and containing no encoded element mapping elsewhere. -/
structure SharedSecretEncoding.PreimageSpec {F : DecodablePrimeOrderGroupFamily}
    (E : SharedSecretEncoding F) where
  /-- Deterministic preimage enumeration algorithm mapping `(d, z)` to candidate element words. -/
  preimages : F.Desc × List Bool → List (List Bool)
  /-- Uniform strict polynomial-time computability of `preimages`. -/
  preimages_poly : ComputableInPolyTime preimages (encProd F.encDesc encBits) (encList encBits)
  /-- Upper bound `k` on the number of preimages returned (`k = 1` for Curve25519 u-coordinates,
  `k = 2` for P-256 and P-384 x-coordinates). -/
  maxPreimages : ℕ
  /-- Every returned candidate list has length at most `maxPreimages`. -/
  length_le : ∀ d z, (preimages (d, z)).length ≤ maxPreimages
  /-- Completeness: every element `P` with `E.toSharedSecret d P = some z` appears in
  `preimages (d, z)`. -/
  complete : ∀ d (P : F.Carrier d) z,
    E.toSharedSecret d P = some z → F.encode d P ∈ preimages (d, z)
  /-- Soundness: every encoded group element in `preimages (d, z)` maps to `some z`. -/
  sound : ∀ d (P : F.Carrier d) z,
    F.encode d P ∈ preimages (d, z) → E.toSharedSecret d P = some z

/-- Construct a `k = 1` `PreimageSpec` from a polynomial-time partial inverse `inv` (modeling
injective shared-secret encodings such as Curve25519 u-coordinates with all-zero rejection). -/
def SharedSecretEncoding.PreimageSpec.ofPartialInverse {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} (inv : F.Desc × List Bool → Option (List Bool))
    (hinv : ComputableInPolyTime inv (encProd F.encDesc encBits) (encSilentOption encBits))
    (hiff : ∀ d (P : F.Carrier d) z,
      E.toSharedSecret d P = some z ↔ inv (d, z) = some (F.encode d P)) :
    E.PreimageSpec where
  preimages p := (inv p).elim [] fun w => [w]
  preimages_poly := by realize_ppt
  maxPreimages := 1
  length_le d z := by cases inv (d, z) <;> simp only [Option.elim_none, Option.elim_some,
    List.length_nil, List.length_singleton, Nat.zero_le, le_rfl]
  complete d P z h := by
    rw [(hiff d P z).mp h]
    exact List.mem_singleton_self _
  sound d P z h := by
    cases hinv' : inv (d, z) with
    | none => simp only [hinv', Option.elim_none, List.not_mem_nil] at h
    | some w =>
      simp only [hinv', Option.elim_some, List.mem_singleton] at h
      exact (hiff d P z).mpr (h ▸ hinv')

/-- Construct a `k = 2` `PreimageSpec` from a polynomial-time partial representative lifter `lift`
when `E.toSharedSecret d` identifies `{P, -P}` (modeling elliptic-curve x-coordinate compression
such as NIST P-256 and P-384). Computes the negated point via `F.smul (d, F.order d - 1, w)`. -/
def SharedSecretEncoding.PreimageSpec.ofNegPair {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} (lift : F.Desc × List Bool → Option (List Bool))
    (hlift : ComputableInPolyTime lift (encProd F.encDesc encBits) (encSilentOption encBits))
    (hvalid : ∀ d z w, lift (d, z) = some w → F.isElem (d, w) = true)
    (hcomplete : ∀ d (P : F.Carrier d) z, E.toSharedSecret d P = some z →
      ∃ Q : F.Carrier d, lift (d, z) = some (F.encode d Q) ∧ (P = Q ∨ P = -Q))
    (hsound : ∀ d (Q : F.Carrier d) z, lift (d, z) = some (F.encode d Q) →
      E.toSharedSecret d Q = some z ∧ E.toSharedSecret d (-Q) = some z) :
    E.PreimageSpec where
  preimages p := (lift p).elim [] fun w => [w, F.smul (p.1, F.order p.1 - 1, w)]
  preimages_poly := by
    have _ := F.computableInPolyTime_order
    have _ := F.computableInPolyTime_smul
    realize_ppt
  maxPreimages := 2
  length_le d z := by
    cases lift (d, z) <;> simp only [Option.elim_none, Option.elim_some, List.length_nil,
      List.length_cons, Nat.zero_le, le_rfl]
  complete d P z h := by
    obtain ⟨Q, hQ, hPQ⟩ := hcomplete d P z h
    have hneg : F.smul (d, F.order d - 1, F.encode d Q) = F.encode d (-Q) := by
      have hpos : 1 ≤ F.order d := (F.prime_order d).one_le
      have hcast : ((F.order d - 1 : ℕ) : ZMod (F.order d)) = -1 := by
        rw [Nat.cast_sub hpos, ZMod.natCast_self, Nat.cast_one, zero_sub]
      rw [F.smul_encode, hcast, neg_one_smul]
    simp only [hQ, Option.elim_some, hneg, List.mem_cons, List.not_mem_nil, or_false]
    rcases hPQ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  sound d P z h := by
    cases hL : lift (d, z) with
    | none => simp only [hL, Option.elim_none, List.not_mem_nil] at h
    | some w =>
      obtain ⟨Q, _, rfl⟩ := F.exists_decode_eq_some_of_isElem (hvalid d z w hL)
      have hneg : F.smul (d, F.order d - 1, F.encode d Q) = F.encode d (-Q) := by
        have hpos : 1 ≤ F.order d := (F.prime_order d).one_le
        have hcast : ((F.order d - 1 : ℕ) : ZMod (F.order d)) = -1 := by
          rw [Nat.cast_sub hpos, ZMod.natCast_self, Nat.cast_one, zero_sub]
        rw [F.smul_encode, hcast, neg_one_smul]
      simp only [hL, Option.elim_some, hneg, List.mem_cons, List.not_mem_nil, or_false,
        (F.encode_injective d).eq_iff] at h
      rcases h with rfl | rfl
      · exact (hsound d P z hL).1
      · exact (hsound d Q z hL).2

/-- Stateless handler simulating one encoded DDH query `DH(u, z)` via at most `k` queries to the
standard DDH oracle `queryDDHWord u w` over `preimages (d, z)`. -/
def encodedDDHSimHandler (F : DecodablePrimeOrderGroupFamily)
    (preimages : F.Desc × List Bool → List (List Bool)) (d : F.Desc) (req : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  let q := ddhOracleQueryDecoder.decode req.2
  if encDDHOracleQuery q == req.2 then do
    let answers ← (preimages (d, q.target)).mapM fun w => queryDDHWord q.base w
    return encBool (answers.any id)
  else
    pure (encBool false)

/-- Given `cStar = F.encode d (a • g)` and candidate shared secret `z`, test each preimage
`w ∈ preimages (d, z)` against `queryDDHWord cStar w` and return the first accepted preimage
(falling back to `F.encode d 0`). -/
def extractPreimageDH (F : DecodablePrimeOrderGroupFamily)
    (preimages : F.Desc × List Bool → List (List Bool)) (d : F.Desc) (cStar z : List Bool) :
    FunctionOracleComp Unit (List Bool) := do
  let cands := preimages (d, z)
  let flags ← cands.mapM fun w => queryDDHWord cStar w
  return ((cands.zip flags).find? Prod.snd).elim (F.encode d 0) Prod.fst

/-- **Explicit `k`-preimage reduction from `EncodedGapDH` to `GapCDH`** ([ConnollyBarnesGrubbs2026],
PR `#130` Section 6.1.3): simulates every encoded DDH query `DH(Y, z)` with `encodedDDHSimHandler`
and lifts the adversary's shared-secret output `z` to `F.encode d ((a * b) • g)` via
`extractPreimageDH`. -/
def encodedGapDHToGapCDH (F : DecodablePrimeOrderGroupFamily)
    (preimages : F.Desc × List Bool → List (List Bool)) (adversary : F.GapCDHAdversary) :
    F.GapCDHAdversary :=
  fun input => do
    let z ← ProbOracleComp.simulate (encodedDDHSimHandler F preimages input.groupParameters)
      (adversary input)
    extractPreimageDH F preimages input.groupParameters input.leftPublic z

/-! #### Uniform Strict Oracle-PPT Certificate and Exact Query Bound -/

private theorem isOraclePPTOn_encodedDDHSimHandler {F : DecodablePrimeOrderGroupFamily}
    {preimages : F.Desc × List Bool → List (List Bool)}
    (hpre : ComputableInPolyTime preimages (encProd F.encDesc encBits) (encList encBits)) :
    IsOraclePPTOn
      (encStatelessHandlerCall (encGapCDHInput F.toPrimeOrderGroupFamily) (encFinEnum Unit))
      encBits
      (fun pair => encodedDDHSimHandler F preimages pair.1.groupParameters pair.2) := by
  have _ := ddhOracleQueryDecoder.computableInPolyTime
  have hmap : IsOraclePPTOn
      (encStatelessHandlerCall (encGapCDHInput F.toPrimeOrderGroupFamily) (encFinEnum Unit))
      (encList encBool)
      (fun pair =>
        (preimages (pair.1.groupParameters, (ddhOracleQueryDecoder.decode pair.2.2).target)).mapM
          fun w => queryDDHWord (ddhOracleQueryDecoder.decode pair.2.2).base w) :=
    IsOraclePPTOn.mapMWith
      (hlist := by realize_ppt)
      (hprogram := isOraclePPTOn_queryDDHWord (by realize_ppt) (by realize_ppt))
  realize_oracle_ppt [encodedDDHSimHandler]

private theorem isOraclePPTOn_extractPreimageDH {F : DecodablePrimeOrderGroupFamily}
    {preimages : F.Desc × List Bool → List (List Bool)}
    (hpre : ComputableInPolyTime preimages (encProd F.encDesc encBits) (encList encBits)) :
    IsOraclePPTOn (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits) encBits
      (fun p => extractPreimageDH F preimages p.1.groupParameters p.1.leftPublic p.2) := by
  have hmap : IsOraclePPTOn (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits)
      (encList encBool)
      (fun p => (preimages (p.1.groupParameters, p.2)).mapM fun w =>
        queryDDHWord p.1.leftPublic w) :=
    IsOraclePPTOn.mapMWith (hlist := by realize_ppt)
      (hprogram := isOraclePPTOn_queryDDHWord (by realize_ppt) (by realize_ppt))
  have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero
    (F := F.toPrimeOrderGroupFamily)
    (enc := encProd (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits) (encList encBool))
    (d := fun p => p.1.1.groupParameters)
    (by realize_ppt)
  realize_oracle_ppt [extractPreimageDH]

/-- **Uniform strict oracle-PPT certificate** for `encodedGapDHToGapCDH`, derived directly from
`hpre` and the adversary certificate `hA`. -/
theorem isOraclePPTOn_encodedGapDHToGapCDH {F : DecodablePrimeOrderGroupFamily}
    {preimages : F.Desc × List Bool → List (List Bool)}
    (hpre : ComputableInPolyTime preimages (encProd F.encDesc encBits) (encList encBits))
    {adversary : F.GapCDHAdversary}
    (hA : IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits adversary) :
    IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits
      (encodedGapDHToGapCDH F preimages adversary) := by
  have hsim := hA.isOraclePPTOn_simulate (operationEncoding := encFinEnum Unit)
    (handler := fun input req => encodedDDHSimHandler F preimages input.groupParameters req)
    ComputableInPolyTime.id'
    (isOraclePPTOn_encodedDDHSimHandler hpre)
  have hext := isOraclePPTOn_extractPreimageDH hpre
  exact hsim.bind_with hext

private theorem isQueryBounded_mapM_queryDDHWord (u : List Bool) (ws : List (List Bool)) :
    (ws.mapM fun w => queryDDHWord u w).IsQueryBounded ws.length := by
  induction ws with
  | nil => exact OracleComp.IsCostBounded.pure [] 0
  | cons w rest ih =>
    simp only [List.mapM_cons, List.length_cons]
    have hq : (queryDDHWord u w).IsQueryBounded 1 := by
      simp only [queryDDHWord, ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
      exact OracleComp.IsCostBounded.query (Sum.inr ((), encDDHOracleQuery ⟨u, w⟩))
    rw [show rest.length + 1 = 1 + (rest.length + 0) by omega]
    refine OracleComp.IsCostBounded.bind hq fun b => ?_
    refine OracleComp.IsCostBounded.bind ih fun bs => ?_
    exact OracleComp.IsCostBounded.pure (b :: bs) 0

/-- **Exact `k`-preimage query overhead** ([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3):
if `preimages` returns at most `k` candidates on every `z` at `input.groupParameters` and
`adversary input` makes at most `q` encoded-DDH queries, then
`encodedGapDHToGapCDH F preimages adversary input` makes at most `k * q + k` standard DDH queries.
-/
theorem isQueryBounded_encodedGapDHToGapCDH {F : DecodablePrimeOrderGroupFamily}
    {preimages : F.Desc × List Bool → List (List Bool)} {k q : ℕ}
    (adversary : F.GapCDHAdversary) (input : GapCDHInput F.toPrimeOrderGroupFamily)
    (hlen : ∀ z, (preimages (input.groupParameters, z)).length ≤ k)
    (hq : (adversary input).IsQueryBounded q) :
    (encodedGapDHToGapCDH F preimages adversary input).IsQueryBounded (k * q + k) := by
  have hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => k))
      (adversary input) (q * k) :=
    hq.mul_of_le (c := k) fun
      | Sum.inl _ => Nat.zero_le _
      | Sum.inr _ => by simp only [Sum.elim_inr, one_mul, le_rfl]
  have hsim : (ProbOracleComp.simulate (encodedDDHSimHandler F preimages input.groupParameters)
      (adversary input)).IsQueryBounded (k * q) := by
    rw [Nat.mul_comm]
    refine ProbOracleComp.isCostBounded_simulate (fun req => ?_) hcost
    simp only [encodedDDHSimHandler]
    split_ifs
    · refine ((isQueryBounded_mapM_queryDDHWord _ _).mono (hlen _)).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
    · exact OracleComp.IsCostBounded.pure _ k
  refine hsim.bind fun z => ?_
  simp only [extractPreimageDH]
  exact ((isQueryBounded_mapM_queryDDHWord _ _).mono (hlen _)).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0

/-! #### Exact Oracle Simulation and Lossless Concrete / Asymptotic Reductions -/

private theorem run_mapM_queryDDHWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (y : ZMod (F.order d)) (u : List Bool) (ws : List (List Bool)) :
    (ws.mapM fun w => queryDDHWord u w).run (fun req => pure (F.ddhFunctionOracle d y req.2)) =
      pure (ws.map (F.ddhOraclePred d y u)) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.mapM_cons, List.map_cons, ProbOracleComp.run_bind, F.run_queryDDHWord,
      pure_bind, ih, ProbOracleComp.run_pure]

private theorem run_encodedDDHSimHandler {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} (P : E.PreimageSpec) (d : F.Desc) (y : ZMod (F.order d))
    (req : Unit × List Bool) :
    (encodedDDHSimHandler F P.preimages d req).run
        (fun r => pure (F.ddhFunctionOracle d y r.2)) =
      pure (encodedDDHFunctionOracle F E d y req.2) := by
  simp only [encodedDDHSimHandler, encodedDDHFunctionOracle]
  split_ifs with hcan
  · simp only [ProbOracleComp.run_bind, run_mapM_queryDDHWord, pure_bind, ProbOracleComp.run_pure,
      hcan, Bool.true_and, List.any_map]
    congr 2
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Function.comp_apply, id_eq, F.ddhOraclePred_eq_true_iff,
      encodedDDHOraclePred_eq_true_iff]
    constructor
    · rintro ⟨w, hw, U, hbase, htarget⟩
      exact ⟨U, hbase, P.sound d (y • U) _ (htarget ▸ hw)⟩
    · rintro ⟨U, hbase, hss⟩
      exact ⟨F.encode d (y • U), P.complete d (y • U) _ hss, U, hbase, rfl⟩
  · simp only [ProbOracleComp.run_pure, Bool.eq_false_iff.mpr hcan, Bool.false_and]

/-- **Lossless concrete `k`-preimage reduction bound** ([ConnollyBarnesGrubbs2026], PR `#130`
Section 6.1.3): for every `P : E.PreimageSpec`, `setup`, `adversary`, and `n`, the `EncodedGapDH`
success probability of `adversary` is at most the `GapCDH` success probability of
`encodedGapDHToGapCDH F P.preimages adversary`. -/
theorem succProbability_encodedGapDHWordGame_le {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} (P : E.PreimageSpec) (setup : ℕ → PMF F.Desc)
    (adversary : F.GapCDHAdversary) (n : ℕ) :
    Game.succProbability (encodedGapDHWordGame F E setup adversary n) ≤
      Game.succProbability
        (F.gapCDHWordGame setup (encodedGapDHToGapCDH F P.preimages adversary) n) := by
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [encodedGapDHWordGame, DecodablePrimeOrderGroupFamily.gapCDHWordGame, Game.withSetup,
    encodedGapDHToGapCDH, ProbOracleComp.run_bind, ProbOracleComp.run_simulate,
    run_encodedDDHSimHandler P, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun d _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun a _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun b _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun z _ => ?_
  by_cases hwin : E.toSharedSecret d ((a * b) • F.generator d) = some z
  · have hmem : F.encode d ((a * b) • F.generator d) ∈ P.preimages (d, z) :=
      P.complete d ((a * b) • F.generator d) z hwin
    have hpred : ∀ w ∈ P.preimages (d, z),
        F.ddhOraclePred d b (F.encode d (a • F.generator d)) w = true ↔
          w = F.encode d ((a * b) • F.generator d) := by
      intro w _
      rw [F.ddhOraclePred_eq_true_iff]
      constructor
      · rintro ⟨U, hU, rfl⟩
        rw [F.encode_injective d hU.symm, smul_smul, mul_comm]
      · rintro rfl
        exact ⟨a • F.generator d, rfl, by rw [smul_smul, mul_comm]⟩
    have hfind : ((P.preimages (d, z)).zip ((P.preimages (d, z)).map
        (F.ddhOraclePred d b (F.encode d (a • F.generator d))))).find? Prod.snd =
        some (F.encode d ((a * b) • F.generator d), true) := by
      let ws := P.preimages (d, z)
      let p := F.ddhOraclePred d b (F.encode d (a • F.generator d))
      cases hf : (ws.zip (ws.map p)).find? Prod.snd with
      | none =>
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
        have hlt : i < (ws.zip (ws.map p)).length := by
          simp only [List.length_zip, List.length_map, min_self]
          exact hi
        have hfa := List.find?_eq_none.mp hf _ (List.getElem_mem hlt)
        simp only [List.getElem_zip, List.getElem_map] at hfa
        exact absurd ((hpred _ hmem).mpr rfl) (by simpa only [ws, p, hget] using hfa)
      | some kv =>
        have hkv := List.find?_some hf
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hf)
        simp only [List.length_zip, List.length_map, min_self] at hi
        simp only [List.getElem_zip, List.getElem_map] at hget
        rw [← hget] at hkv ⊢
        dsimp only at hkv
        have hw : ws[i] = F.encode d ((a * b) • F.generator d) :=
          (hpred _ (List.getElem_mem hi)).mp hkv
        rw [hkv, hw]
    simp only [extractPreimageDH, ProbOracleComp.run_bind, run_mapM_queryDDHWord, pure_bind,
      ProbOracleComp.run_pure, hfind, Option.elim_some, hwin, decide_true, ProbComp.eval_pure,
      PMF.pure_bind, le_rfl]
  · simp only [hwin, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]

/-- **Asymptotic `k`-preimage reduction (`GapCDH → EncodedGapDH`)** ([ConnollyBarnesGrubbs2026],
PR `#130` Section 6.1.3): standard `DecodablePrimeOrderGroupFamily.GapCDH` implies `EncodedGapDH`
for every `SharedSecretEncoding` admitting an efficient bounded-preimage specification
`P : E.PreimageSpec`. -/
theorem GapCDH.encodedGapDH {F : DecodablePrimeOrderGroupFamily} {E : SharedSecretEncoding F}
    {setup : ℕ → PMF F.Desc} (hGap : F.GapCDH setup) (P : E.PreimageSpec) :
    EncodedGapDH F E setup :=
  fun adversary hA =>
    negligible_of_le
      (hGap (encodedGapDHToGapCDH F P.preimages adversary)
        (isOraclePPTOn_encodedGapDHToGapCDH P.preimages_poly hA))
      (succProbability_encodedGapDHWordGame_le P setup adversary)

/-! ### Section 4: Checked Negative Witnesses and `k = 1`, `k = 2` Non-Vacuity -/

section NegativeWitnesses

/-- Constant-output zero-query adversary returning `w` on every `GapCDHInput`. -/
def constSharedSecretAttack (F : DecodablePrimeOrderGroupFamily) (w : List Bool) :
    F.GapCDHAdversary :=
  fun _ => pure w

/-- **Uniform strict oracle-PPT certificate** for `constSharedSecretAttack`. -/
theorem isOraclePPTOn_constSharedSecretAttack (F : DecodablePrimeOrderGroupFamily)
    (w : List Bool) :
    IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits
      (constSharedSecretAttack F w) :=
  (ComputableInPolyTime.const w).isOraclePPTOn

/-- **Checked negative witness for `encodedGapDHWordGame` (success probability = 1)**: on a
constant `elementToSharedSecret` encoding `SharedSecretEncoding.const F w`, the zero-query attacker
`constSharedSecretAttack F w` wins with exact probability `1` for every `F` and `setup`. -/
theorem succProbability_encodedGapDHWordGame_const_eq_one (F : DecodablePrimeOrderGroupFamily)
    (w : List Bool) (setup : ℕ → PMF F.Desc) (n : ℕ) :
    Game.succProbability
        (encodedGapDHWordGame F (.const F w) setup (constSharedSecretAttack F w) n) = 1 := by
  have hGame : encodedGapDHWordGame F (.const F w) setup (constSharedSecretAttack F w) n =
      PMF.pure true := by
    simp only [encodedGapDHWordGame, SharedSecretEncoding.const, constSharedSecretAttack,
      Game.withSetup, ProbOracleComp.run_pure, pure_bind, decide_true, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_const]
  simp only [hGame, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- **Checked refutation of `EncodedGapDH`**: a constant shared-secret encoding never satisfies
`EncodedGapDH` for any group family `F` or setup distribution `setup`. -/
theorem not_encodedGapDH_const (F : DecodablePrimeOrderGroupFamily) (w : List Bool)
    (setup : ℕ → PMF F.Desc) :
    ¬ EncodedGapDH F (.const F w) setup := by
  intro hSec
  have hneg := hSec (constSharedSecretAttack F w) (isOraclePPTOn_constSharedSecretAttack F w)
  simp only [succProbability_encodedGapDHWordGame_const_eq_one] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- **Checked negative witness for `nominalGroupEncodedSDHExperiment` (success probability = 1)**:
whenever a lawful `NominalGroup`'s `elementToSharedSecret` returns a constant `some ss₀` on every
group element, outputting `ss₀` wins `nominalGroupEncodedSDHExperiment` with exact probability `1`.
-/
theorem succProbability_nominalGroupEncodedSDHExperiment_const_eq_one
    {Elem Scalar WireElem Seed SS : Type} [DecidableEq SS]
    (G : NominalGroup Elem Scalar WireElem Seed SS) (hL : G.Lawful) (ss₀ : SS)
    (hconst : ∀ e, G.elementToSharedSecret e = some ss₀) :
    Experiment.succProbability
        (nominalGroupEncodedSDHExperiment G fun _ => pure ss₀) = 1 := by
  have hEval : ProbComp.eval (nominalGroupEncodedSDHExperiment G fun _ => pure ss₀) =
      PMF.pure true := by
    simp only [nominalGroupEncodedSDHExperiment, ProbOracleComp.run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun y hy => ?_).trans
      (PMF.bind_const _ _)
    simp only [hL.dhSharedSecret_publicKey (hL.sampleScalar_valid y hy), hconst, decide_true]
  simp only [Experiment.succProbability, hEval, Game.succProbability, PMF.pure_apply, ↓reduceIte,
    ENNReal.toNNReal_one]

end NegativeWitnesses

/-! ### Section 5: Concrete `k = 1` and `k = 2` `PreimageSpec` Non-Vacuity Witnesses -/

section ConcretePreimageWitnesses

private abbrev zmod7DecodableFamily : DecodablePrimeOrderGroupFamily where
  Desc := Unit
  encDesc := encFinEnum Unit
  order _ := 7
  prime_order _ := by decide
  Carrier _ := ZMod 7
  generator _ := 1
  card_carrier _ := by simp only [Nat.card_eq_fintype_card, ZMod.card]
  generator_ne_zero _ := by decide
  encode _ x := Nat.bits x.val
  encode_injective _ x y h := by
    have hv : x.val = y.val := encNat.injective h
    exact (ZMod.val_injective 7) hv
  add p := Nat.bits ((ofBits p.2.1 + ofBits p.2.2) % 7)
  add_encode _ x y := by
    simp only [ofBits_bits, ZMod.val_add]
  smul p := Nat.bits ((p.2.1 * ofBits p.2.2) % 7)
  smul_encode _ a x := by
    simp only [ofBits_bits, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  computableInPolyTime_order := ComputableInPolyTime.const 7
  computableInPolyTime_generator := ComputableInPolyTime.const (Nat.bits 1)
  computableInPolyTime_add := by realize_ppt
  computableInPolyTime_smul := by realize_ppt
  decode _ w :=
    if Nat.bits (ofBits w) == w && ofBits w < 7 then some (ofBits w : ZMod 7) else none
  decode_encode _ x := by
    have hlt : x.val < 7 := x.val_lt
    simp only [ofBits_bits, beq_self_eq_true, Bool.true_and, decide_eq_true hlt, ↓reduceIte,
      ZMod.natCast_zmod_val]
  encode_eq_of_decode_eq_some {d w x} h := by
    split_ifs at h with hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    cases h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hc.2, hc.1]
  computableInPolyTime_isElem := by
    have hEq : (fun p : Unit × List Bool =>
        (if Nat.bits (ofBits p.2) == p.2 && ofBits p.2 < 7 then
          some (ofBits p.2 : ZMod 7) else none).isSome) =
        fun p : Unit × List Bool => Nat.bits (ofBits p.2) == p.2 && decide (ofBits p.2 < 7) := by
      funext p
      split_ifs with h <;> simp only [h, Option.isSome_some, Option.isSome_none]
    rw [hEq]
    realize_ppt

/-- Concrete `k = 1` shared-secret encoding on `ZMod 7`: rejects `0` and returns canonical
`Nat.bits e.val` for `e ≠ 0` (modeling Curve25519 u-coordinate with all-zero rejection). -/
private noncomputable abbrev zmod7EncodingK1 : SharedSecretEncoding zmod7DecodableFamily where
  toSharedSecret _ (e : ZMod 7) := if e = 0 then none else some (Nat.bits e.val)

private noncomputable def zmod7PreimageSpecK1 : zmod7EncodingK1.PreimageSpec :=
  SharedSecretEncoding.PreimageSpec.ofPartialInverse
    (inv := fun p =>
      if Nat.bits (ofBits p.2) == p.2 && 0 < ofBits p.2 && ofBits p.2 < 7 then some p.2 else none)
    (by realize_ppt)
    (fun _ (P : ZMod 7) z => by
      change (if P = 0 then none else some (Nat.bits P.val)) = some z ↔
        (if Nat.bits (ofBits z) == z && 0 < ofBits z && ofBits z < 7 then some z else none) =
          some (Nat.bits P.val)
      constructor
      · intro h
        split_ifs at h with h0
        have hz : Nat.bits P.val = z := Option.some.inj h
        rw [← hz]
        have hpos : 0 < P.val := Nat.pos_of_ne_zero fun hv => h0 ((ZMod.val_eq_zero P).mp hv)
        have hlt : P.val < 7 := P.val_lt
        simp only [ofBits_bits, beq_self_eq_true, Bool.true_and, decide_eq_true hpos,
          decide_eq_true hlt, ↓reduceIte]
      · intro h
        split_ifs at h with hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        have hz : z = Nat.bits P.val := Option.some.inj h
        rw [hz] at hc
        have hne : P ≠ 0 := fun h0 => by
          rw [h0, ZMod.val_zero, ofBits_bits] at hc
          omega
        simp only [hne, ↓reduceIte, hz])

/-- Concrete `k = 2` shared-secret encoding on `ZMod 7`: rejects `0` and maps each nonzero pair
`{P, -P}` to `Nat.bits (min P.val (-P).val)` (modeling P-256 / P-384 x-coordinate compression). -/
private noncomputable abbrev zmod7EncodingK2 : SharedSecretEncoding zmod7DecodableFamily where
  toSharedSecret _ (e : ZMod 7) := if e = 0 then none else some (Nat.bits (min e.val (-e).val))

private def zmod7LiftK2 (p : Unit × List Bool) : Option (List Bool) :=
  if Nat.bits (ofBits p.2) == p.2 && 0 < ofBits p.2 && ofBits p.2 ≤ 3 then some p.2 else none

private theorem zmod7LiftK2_valid (d : Unit) (z w : List Bool)
    (h : zmod7LiftK2 (d, z) = some w) : zmod7DecodableFamily.isElem (d, w) = true := by
  simp only [zmod7LiftK2] at h
  split_ifs at h with hc
  have hzw : z = w := Option.some.inj h
  rw [← hzw]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  have hlt : ofBits z < 7 := by omega
  simp only [DecodablePrimeOrderGroupFamily.isElem, hc.1.1, beq_self_eq_true, Bool.true_and,
    decide_eq_true hlt, ↓reduceIte, Option.isSome_some]

private theorem zmod7LiftK2_complete (d : Unit) (P : ZMod 7) (z : List Bool)
    (h : zmod7EncodingK2.toSharedSecret d P = some z) :
    ∃ Q : ZMod 7, zmod7LiftK2 (d, z) = some (zmod7DecodableFamily.encode d Q) ∧
      (P = Q ∨ P = -Q) := by
  change (if P = 0 then none else some (Nat.bits (min P.val (-P).val))) = some z at h
  split_ifs at h with h0
  have hz : Nat.bits (min P.val (-P).val) = z := Option.some.inj h
  have hP : ∀ e : ZMod 7, e ≠ 0 →
      let m := min e.val (-e).val
      0 < m ∧ m ≤ 3 ∧ (e = (m : ZMod 7) ∨ e = -(m : ZMod 7)) := by decide
  obtain ⟨hpos, hle, hor⟩ := hP P h0
  let m : ℕ := min P.val (-P).val
  refine ⟨(m : ZMod 7), ?_, hor⟩
  have hval : (m : ZMod 7).val = m := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  change zmod7LiftK2 (d, z) = some (Nat.bits (m : ZMod 7).val)
  rw [← hz, hval]
  simp only [zmod7LiftK2, ofBits_bits, beq_self_eq_true, Bool.true_and,
    decide_eq_true hpos, decide_eq_true hle, ↓reduceIte]
  rfl

private theorem zmod7LiftK2_sound (d : Unit) (Q : ZMod 7) (z : List Bool)
    (h : zmod7LiftK2 (d, z) = some (zmod7DecodableFamily.encode d Q)) :
    zmod7EncodingK2.toSharedSecret d Q = some z ∧
      zmod7EncodingK2.toSharedSecret d (-Q) = some z := by
  change zmod7LiftK2 (d, z) = some (Nat.bits Q.val) at h
  simp only [zmod7LiftK2] at h
  split_ifs at h with hc
  have hz : z = Nat.bits Q.val := Option.some.inj h
  rw [hz] at hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ofBits_bits] at hc
  have hQ : ∀ e : ZMod 7, 0 < e.val → e.val ≤ 3 →
      e ≠ 0 ∧ -e ≠ 0 ∧ min e.val (-e).val = e.val ∧ min (-e).val (-(-e)).val = e.val := by decide
  obtain ⟨hne, hnegne, hm1, hm2⟩ := hQ Q hc.1.2 hc.2
  change (if Q = 0 then none else some (Nat.bits (min Q.val (-Q).val))) = some z ∧
    (if -Q = 0 then none else some (Nat.bits (min (-Q).val (-(-Q)).val))) = some z
  simp only [hne, hnegne, ↓reduceIte, hm1, hm2, hz, and_self]

private noncomputable def zmod7PreimageSpecK2 : zmod7EncodingK2.PreimageSpec :=
  SharedSecretEncoding.PreimageSpec.ofNegPair zmod7LiftK2 (by realize_ppt [zmod7LiftK2])
    zmod7LiftK2_valid zmod7LiftK2_complete zmod7LiftK2_sound

private def zmod7NominalGroup : NominalGroup (ZMod 7) (ZMod 7) (List Bool) Unit (List Bool) where
  generator := 1
  validScalar x := x ≠ 0
  expElem e x := x • e
  serializeElement e := Nat.bits e.val
  deserializeElement w :=
    if Nat.bits (ofBits w) == w && ofBits w < 7 then some (ofBits w : ZMod 7) else none
  elementToSharedSecret e := if e = 0 then none else some (Nat.bits e.val)
  sampleSeed := pure ()
  sampleScalar := pure 1
  randomScalar _ := some 1

private example :
    -- `k = 1` witness: maxPreimages = 1, identity rejected, query overhead `q + 1`
    zmod7PreimageSpecK1.maxPreimages = 1 ∧
    zmod7EncodingK1.toSharedSecret () (0 : ZMod 7) = none ∧
    -- `k = 2` witness: maxPreimages = 2, genuine 2-to-1 collision `{2, 5}`, identity rejected
    zmod7PreimageSpecK2.maxPreimages = 2 ∧
    zmod7EncodingK2.toSharedSecret () (0 : ZMod 7) = none ∧
    zmod7EncodingK2.toSharedSecret () (2 : ZMod 7) =
      zmod7EncodingK2.toSharedSecret () (5 : ZMod 7) ∧
    (2 : ZMod 7) ≠ 5 ∧
    -- `nominalGroupEncodedDDHOracle` & `ofNominalGroup` boundary checks:
    -- valid DH tuple (`2 • 3 = 6`), wrong target, invalid wire element (`7`), rejected secret (`0`)
    nominalGroupEncodedDDHOracle zmod7NominalGroup (2 : ZMod 7) (Nat.bits 3, Nat.bits 6) =
      pure true ∧
    nominalGroupEncodedDDHOracle zmod7NominalGroup (2 : ZMod 7) (Nat.bits 3, Nat.bits 5) =
      pure false ∧
    nominalGroupEncodedDDHOracle zmod7NominalGroup (2 : ZMod 7) (Nat.bits 7, Nat.bits 0) =
      pure false ∧
    nominalGroupEncodedDDHOracle zmod7NominalGroup (2 : ZMod 7) (Nat.bits 0, Nat.bits 0) =
      pure false ∧
    encodedDDHOraclePred zmod7DecodableFamily
        (.ofNominalGroup (fun _ => zmod7NominalGroup) id) () (2 : ZMod 7)
        (Nat.bits 3) (Nat.bits 6) = true ∧
    encodedDDHOraclePred zmod7DecodableFamily
        (.ofNominalGroup (fun _ => zmod7NominalGroup) id) () (2 : ZMod 7)
        (Nat.bits 7) (Nat.bits 0) = false ∧
    encodedDDHOraclePred zmod7DecodableFamily
        (.ofNominalGroup (fun _ => zmod7NominalGroup) id) () (2 : ZMod 7)
        (Nat.bits 0) (Nat.bits 0) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide,
    congrArg pure (by decide), congrArg pure (by decide),
    congrArg pure (by decide), congrArg pure (by decide),
    by decide, by decide, by decide⟩

end ConcretePreimageWitnesses

end Cslib.Crypto.Protocols.KEM.HybridCombiner
