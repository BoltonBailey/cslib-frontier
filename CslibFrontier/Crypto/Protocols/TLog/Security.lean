/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.TLog.PolyTime.Core
import CslibFrontier.Crypto.Protocols.TLog.PolyTime
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Probabilistic Security Games and CRHF Reductions for RFC 6962 / Tiled Transparency Logs

This module lifts the deterministic collision extractors of
`CslibFrontier.Crypto.Protocols.TLog.MerkleLog` and
`CslibFrontier.Crypto.Protocols.TLog.MerkleLog.Tree` to canonical probabilistic security games
(`Cslib.Crypto.Game`) with certified uniform strict-PPT reductions to setup-parameterized
collision resistance (`Cslib.Crypto.collisionGameFor`, `Cslib.Crypto.CollisionResistantForOn` in
`CslibFrontier.Crypto.Computational.CollisionResistant`).

Given a public setup distribution `setup : ℕ → PMF Param`, a parameterized bit-string hash family
`H : Param → List Bool → D` evaluated on byte strings via canonical 8-bit big-endian serialization
`byteHash H d xs := H d (encUInt8List xs)`, and an injective-pair digest serializer
`toBytes : D → List UInt8`, we formalize three standard transparency-log security games and prove
exact zero-loss reductions to `collisionGameFor`:

1. **Inclusion-forgery security (`tlogInclusionForgeryGame`, `TLogInclusionUnforgeable`):** the
   adversary outputs `(leaves, index, forgedLeaf, proof)` and wins iff `index < leaves.length`,
   `forgedLeaf ≠ leaves[index]`, and `verifyInclusion` accepts `forgedLeaf` against `mth leaves`.
   The explicit reduction `inclusionForgerToCollisionFinder` invokes `extractInclusionCollision`,
   achieves zero probability loss (`succProbability_tlogInclusionForgeryGame_le_collisionGameFor`),
   is certified uniform strict PPT (`isPPTOn_inclusionForgerToCollisionFinder`), and transfers
   `CollisionResistantForOn` to `TLogInclusionUnforgeable`
   (`inclusionUnforgeable_of_collisionResistantForOn`).
2. **Append-only consistency equivocation (`tlogConsistencyEquivocationGame`,
   `TLogConsistencySound`):** the adversary outputs `(firstLeaves, secondLeaves, proof)` and wins
   iff `0 < firstLeaves.length ≤ secondLeaves.length`, `firstLeaves` is not a prefix of
   `secondLeaves`, and `verifyConsistency` accepts `proof` between `mth firstLeaves` and
   `mth secondLeaves`. The explicit reduction `consistencyEquivocatorToCollisionFinder` invokes
   `extractConsistencyCollision`, achieves zero loss
   (`succProbability_tlogConsistencyEquivocationGame_le_collisionGameFor`), is certified uniform
   strict PPT (`isPPTOn_consistencyEquivocatorToCollisionFinder`), and transfers
   `CollisionResistantForOn` to `TLogConsistencySound`
   (`consistencySound_of_collisionResistantForOn`).
3. **Tiled-log root collision resistance (`tlogTiledCollisionGame`,
   `TLogTiledRootCollisionResistant`):** for any tile height `1 ≤ tileHeight`, the adversary outputs
   two distinct leaf sequences with equal `c2sp.org/tlog-tiles` multi-level `tiledMth` roots.
   Combining `tiledMth_eq_mth` with `extractMthCollision` yields the zero-loss, strict-PPT reduction
   `tiledCollisionFinderToHashCollision`
   (`succProbability_tlogTiledCollisionGame_le_collisionGameFor`,
   `isPPTOn_tiledCollisionFinderToHashCollision`, and
   `tiledRootCollisionResistant_of_collisionResistantForOn`).

**Model scope.** Adversaries are uniform strict PPT (`IsPPTOn`) over `encProd encUnary encParam`
with byte strings serialized via `encUInt8List` and indices in unary (`encUnary`), matching
`CollisionResistantForOn` and `MerklePositionBinding`. The reductions assume only the standard
assumption `CollisionResistantForOn`, polynomial-time computability of `H` and `toBytes`, a
polynomial bound on `H`'s encoded digest length in `(encParam d).length`, per-parameter
`DigestPairInjective (byteHash H d) toBytes`, and membership of byte-aligned inputs in `valid`.
Because `DigestPairInjective.of_fixed_length` only requires `Function.Injective toBytes` and a
parameter-dependent fixed digest length `∀ d, ∃ ℓ, ∀ x, (toBytes (H d x)).length = ℓ`, all three
asymptotic theorems directly instantiate exact RFC 6962 `0x01 || l || r` node hashing
(`D = List UInt8`, `toBytes = id`) over standard keyed CRHFs (while also subsuming globally
injective serializers via `DigestPairInjective.of_injective_append`).

## Main definitions

* `Cslib.Crypto.Protocols.TLog.InclusionForgeryOutput`,
  `Cslib.Crypto.Protocols.TLog.encInclusionForgeryOutput`,
  `Cslib.Crypto.Protocols.TLog.InclusionForger`,
  `Cslib.Crypto.Protocols.TLog.isInclusionForgery`,
  `Cslib.Crypto.Protocols.TLog.tlogInclusionForgeryGame`,
  `Cslib.Crypto.Protocols.TLog.TLogInclusionUnforgeable`,
  `Cslib.Crypto.Protocols.TLog.inclusionForgerToCollisionFinder`: inclusion-forgery game, security
  notion, and explicit collision reduction.
* `Cslib.Crypto.Protocols.TLog.ConsistencyEquivocationOutput`,
  `Cslib.Crypto.Protocols.TLog.encConsistencyEquivocationOutput`,
  `Cslib.Crypto.Protocols.TLog.ConsistencyEquivocator`,
  `Cslib.Crypto.Protocols.TLog.isConsistencyEquivocation`,
  `Cslib.Crypto.Protocols.TLog.tlogConsistencyEquivocationGame`,
  `Cslib.Crypto.Protocols.TLog.TLogConsistencySound`,
  `Cslib.Crypto.Protocols.TLog.consistencyEquivocatorToCollisionFinder`: append-only split-view
  consistency game, security notion, and explicit collision reduction.
* `Cslib.Crypto.Protocols.TLog.TiledCollisionOutput`,
  `Cslib.Crypto.Protocols.TLog.encTiledCollisionOutput`,
  `Cslib.Crypto.Protocols.TLog.TiledCollisionFinder`,
  `Cslib.Crypto.Protocols.TLog.isTiledCollision`,
  `Cslib.Crypto.Protocols.TLog.tlogTiledCollisionGame`,
  `Cslib.Crypto.Protocols.TLog.TLogTiledRootCollisionResistant`,
  `Cslib.Crypto.Protocols.TLog.tiledCollisionFinderToHashCollision`: tiled-log root collision game,
  security notion, and explicit collision reduction.

## Main results

* `Cslib.Crypto.Protocols.TLog.TLogInclusionUnforgeable.negligible`,
  `Cslib.Crypto.Protocols.TLog.TLogInclusionUnforgeable.of_negligible`,
  `Cslib.Crypto.Protocols.TLog.succProbability_tlogInclusionForgeryGame_le_collisionGameFor`,
  `Cslib.Crypto.Protocols.TLog.isPPTOn_inclusionForgerToCollisionFinder`,
  `Cslib.Crypto.Protocols.TLog.inclusionUnforgeable_of_collisionResistantForOn`: inclusion-forgery
  API and zero-loss, certified PPT reduction to `CollisionResistantForOn`.
* `Cslib.Crypto.Protocols.TLog.TLogConsistencySound.negligible`,
  `Cslib.Crypto.Protocols.TLog.TLogConsistencySound.of_negligible`,
  `Cslib.Crypto.Protocols.TLog.succProbability_tlogConsistencyEquivocationGame_le_collisionGameFor`,
  `Cslib.Crypto.Protocols.TLog.isPPTOn_consistencyEquivocatorToCollisionFinder`,
  `Cslib.Crypto.Protocols.TLog.consistencySound_of_collisionResistantForOn`: append-only consistency
  API and zero-loss, certified PPT reduction to `CollisionResistantForOn`.
* `Cslib.Crypto.Protocols.TLog.TLogTiledRootCollisionResistant.negligible`,
  `Cslib.Crypto.Protocols.TLog.TLogTiledRootCollisionResistant.of_negligible`,
  `Cslib.Crypto.Protocols.TLog.succProbability_tlogTiledCollisionGame_le_collisionGameFor`,
  `Cslib.Crypto.Protocols.TLog.isPPTOn_tiledCollisionFinderToHashCollision`,
  `Cslib.Crypto.Protocols.TLog.tiledRootCollisionResistant_of_collisionResistantForOn`: tiled-log
  root-collision API and zero-loss, certified PPT reduction (`1 ≤ tileHeight`) to
  `CollisionResistantForOn`.

## References

* [B. Laurie, A. Langley, E. Kasper, *Certificate Transparency*, RFC 6962][RFC6962],
  Sections 2.1, 2.1.1, and 2.1.2.
* [B. Laurie, E. Messeri, R. Stradling, *Certificate Transparency Version 2.0*,
  RFC 9162][RFC9162], Sections 2.1.3.2 and 2.1.4.2.
* [Community Cryptography Specification Project, *Transparency Log Proofs*][C2SPTLogProof],
  "Format" and "Verifying a tlog proof".
* [Community Cryptography Specification Project, *Tiled Transparency Logs*][C2SPTLogTiles],
  "Merkle Tree" and "Partial Tiles".
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 8.1.1 (Attack Game 8.1 and Definitions 8.1–8.2).
-/

public section

namespace Cslib.Crypto.Protocols.TLog

open Cslib.Crypto Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Shared option-to-collision-pair helper -/

private def unwrapCollisionPair (opt : Option (List UInt8 × List UInt8)) :
    List Bool × List Bool :=
  opt.elim ([], []) fun uv => (encUInt8List uv.1, encUInt8List uv.2)

private theorem computableInPolyTime_unwrapCollisionPair :
    ComputableInPolyTime unwrapCollisionPair
      encByteCollisionOption (encProd encBits encBits) := by
  have _ : ComputableInPolyTime (fun xs : List UInt8 => encUInt8List xs) encUInt8List encBits :=
    ComputableInPolyTime.encoding_comp .id'
  realize_ppt [unwrapCollisionPair]

private theorem isCollisionFor_unwrapCollisionPair {Param D : Type} [DecidableEq D]
    {H : Param → List Bool → D} {valid : ℕ → Param → List Bool → Bool}
    {n : ℕ} {d : Param} {opt : Option (List UInt8 × List UInt8)}
    (hvalid : ∀ xs : List UInt8, valid n d (encUInt8List xs) = true)
    (hex : ∃ u v, opt = some (u, v) ∧ u ≠ v ∧ byteHash H d u = byteHash H d v) :
    isCollisionFor (Digest := fun _ => D) H valid n d
      (unwrapCollisionPair opt).1 (unwrapCollisionPair opt).2 = true := by
  obtain ⟨u, v, rfl, hne, heq⟩ := hex
  rw [isCollisionFor_eq_true_iff]
  exact ⟨hvalid u, hvalid v, encUInt8List.injective.ne hne, heq⟩

/-! ### Game 1: Log inclusion-forgery security -/

/-- Output of a transparency-log inclusion-forgery adversary: a committed leaf list `leaves`, a
zero-based target leaf position `index`, a claimed forged leaf `forgedLeaf`, and a claimed
RFC 6962 / `c2sp.org/tlog-proof` inclusion audit path `proof`. -/
@[ext]
structure InclusionForgeryOutput (D : Type) where
  /-- The committed log leaf sequence. -/
  leaves : List (List UInt8)
  /-- Zero-based target leaf index (encoded in unary). -/
  index : ℕ
  /-- Claimed forged leaf byte string at `index`. -/
  forgedLeaf : List UInt8
  /-- Claimed inclusion proof digests. -/
  proof : List D
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `InclusionForgeryOutput D`: framed byte-string leaves, unary index, forged leaf
bytes, and framed digest proof list. -/
enc_structure encInclusionForgeryOutput (D : Type) (encD : D ↪ List Bool) :
    InclusionForgeryOutput D where
  leaves : (encList encUInt8List), index : encUnary,
  forgedLeaf : encUInt8List, proof : (encList encD)

/-- A transparency-log inclusion-forgery adversary receives the unary security parameter `n` and
public parameter `d : Param` and outputs an `InclusionForgeryOutput D`. -/
abbrev InclusionForger (Param D : Type) :=
  ℕ → Param → ProbComp (InclusionForgeryOutput D)

/-- Winning condition for the inclusion-forgery game: `out.index < out.leaves.length`,
`out.forgedLeaf ≠ out.leaves[out.index]`, and `verifyInclusion` accepts `out.forgedLeaf` against
`mth out.leaves`. -/
@[expose] def isInclusionForgery {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (out : InclusionForgeryOutput D) : Bool :=
  if hi : out.index < out.leaves.length then
    (out.forgedLeaf != out.leaves[out.index]) &&
      verifyInclusion H toBytes out.index out.leaves.length out.forgedLeaf out.proof
        (mth H toBytes out.leaves)
  else false

/-- Propositional characterization of `isInclusionForgery`. -/
@[simp]
theorem isInclusionForgery_eq_true_iff {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {out : InclusionForgeryOutput D} :
    isInclusionForgery H toBytes out = true ↔
      ∃ hi : out.index < out.leaves.length,
        out.forgedLeaf ≠ out.leaves[out.index] ∧
        verifyInclusion H toBytes out.index out.leaves.length out.forgedLeaf out.proof
          (mth H toBytes out.leaves) = true := by
  unfold isInclusionForgery
  split_ifs with hi
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨fun h => ⟨hi, h⟩, fun ⟨_, h⟩ => h⟩
  · simp [hi]

/-- **Log inclusion-forgery security game**: draw `d ← setup n`, run `adversary n d`, and accept
when its output satisfies `isInclusionForgery` under `byteHash H d`. -/
@[expose] noncomputable def tlogInclusionForgeryGame {Param D : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (adversary : InclusionForger Param D) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let out ← adversary n d
    return isInclusionForgery (byteHash H d) toBytes out

/-- Asymptotic inclusion unforgeability of RFC 6962 transparency logs under `H` and `setup`,
a notion novel to this library: every uniform strict-PPT `InclusionForger` wins
`tlogInclusionForgeryGame` with negligible probability. Follows from `CollisionResistantForOn` via
`inclusionUnforgeable_of_collisionResistantForOn`. -/
@[expose] def TLogInclusionUnforgeable {Param D : Type} [DecidableEq D]
    (encParam : Param ↪ List Bool) (encD : D ↪ List Bool)
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8) : Prop :=
  Game.Indistinguishable
    (tlogInclusionForgeryGame setup H toBytes)
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encProd encUnary encParam) (encInclusionForgeryOutput D encD)
        (fun p => adversary p.1 p.2))

section InclusionUnforgeableAPI

variable {Param D : Type} [DecidableEq D] {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
  {setup : ℕ → PMF Param} {H : Param → List Bool → D} {toBytes : D → List UInt8}

/-- Inclusion unforgeability yields negligible winning probability for every strict PPT forger. -/
theorem TLogInclusionUnforgeable.negligible
    (h : TLogInclusionUnforgeable encParam encD setup H toBytes)
    (adversary : InclusionForger Param D)
    (hAdv : IsPPTOn (encProd encUnary encParam) (encInclusionForgeryOutput D encD)
      (fun p => adversary p.1 p.2)) :
    Negligible (fun n =>
      Game.succProbability (tlogInclusionForgeryGame setup H toBytes adversary n)) :=
  Game.Indistinguishable.negligible_succProbability h adversary hAdv

/-- Establish inclusion unforgeability by bounding every strict PPT forger's winning probability. -/
theorem TLogInclusionUnforgeable.of_negligible
    (h : ∀ adversary : InclusionForger Param D,
      IsPPTOn (encProd encUnary encParam) (encInclusionForgeryOutput D encD)
        (fun p => adversary p.1 p.2) →
      Negligible (fun n =>
        Game.succProbability (tlogInclusionForgeryGame setup H toBytes adversary n))) :
    TLogInclusionUnforgeable encParam encD setup H toBytes :=
  Game.Indistinguishable.of_negligible_succProbability h

end InclusionUnforgeableAPI

/-- Explicit collision-finding reduction from an `InclusionForger`: run `adversary n d` and invoke
`extractInclusionCollision`, serializing any extracted byte collision via `encUInt8List`. -/
def inclusionForgerToCollisionFinder {Param D : Type} [DecidableEq D]
    (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (adversary : InclusionForger Param D) : CollisionFinderFor Param :=
  fun n d => do
    let out ← adversary n d
    return unwrapCollisionPair (extractInclusionCollision (byteHash H d) toBytes
      out.leaves out.index out.forgedLeaf out.proof)

/-- **Zero-loss inclusion-forgery reduction**: for every security parameter `n` and every
`InclusionForger`, the inclusion-forgery winning probability is at most the `collisionGameFor`
winning probability of `inclusionForgerToCollisionFinder`. -/
theorem succProbability_tlogInclusionForgeryGame_le_collisionGameFor
    {Param D : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (valid : ℕ → Param → List Bool → Bool)
    (hpair : ∀ d, DigestPairInjective (byteHash H d) toBytes)
    (adversary : InclusionForger Param D) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, ∀ xs : List UInt8, valid n d (encUInt8List xs) = true) :
    Game.succProbability (tlogInclusionForgeryGame setup H toBytes adversary n) ≤
      Game.succProbability (collisionGameFor (Digest := fun _ => D) setup H valid
        (inclusionForgerToCollisionFinder H toBytes adversary) n) := by
  apply Game.succProbability_mono
  simp only [tlogInclusionForgeryGame, collisionGameFor, Game.withSetup, collisionExperiment,
    inclusionForgerToCollisionFinder, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun d hd =>
    PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases hwin : isInclusionForgery (byteHash H d) toBytes out
  · simp
  · obtain ⟨hi, hne, hver⟩ := isInclusionForgery_eq_true_iff.mp hwin
    have hcol := isCollisionFor_unwrapCollisionPair (H := H) (valid := valid) (n := n) (d := d)
      (hvalid d hd) (extractInclusionCollision_spec (hpair d) hi hver hne)
    simp [hcol]

/-- **PPT efficiency witness for `inclusionForgerToCollisionFinder`**: if `H` and `toBytes` are
computable in polynomial time, `H`'s encoded digests are polynomially bounded in `encParam d`, and
`adversary` is uniform strict PPT, then `inclusionForgerToCollisionFinder H toBytes adversary` is
uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_inclusionForgerToCollisionFinder {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {adversary : InclusionForger Param D}
    (hAdv : IsPPTOn (encProd encUnary encParam) (encInclusionForgeryOutput D encD)
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => inclusionForgerToCollisionFinder H toBytes adversary p.1 p.2) := by
  refine hAdv.map_pair (computableInPolyTime_unwrapCollisionPair.comp
    (g := fun p : (ℕ × Param) × InclusionForgeryOutput D =>
      extractInclusionCollision (byteHash H p.1.2) toBytes
        p.2.leaves p.2.index p.2.forgedLeaf p.2.proof) ?_)
  exact computableInPolyTime_extractInclusionCollision hH hDlen htoBytes
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)

/-- **Asymptotic inclusion unforgeability from collision resistance**: if `H` is
`CollisionResistantForOn` under `setup` on a domain `valid` eventually containing all byte-aligned
inputs, `H` and `toBytes` are polynomial-time with polynomially bounded encoded digests, and
`DigestPairInjective (byteHash H d) toBytes` holds at every parameter `d` (covering exact RFC 6962
fixed-length-per-parameter `0x01 || l || r` hashes), then RFC 6962 inclusion proofs are unforgeable
(`TLogInclusionUnforgeable`). -/
theorem inclusionUnforgeable_of_collisionResistantForOn {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {setup : ℕ → PMF Param} {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {valid : ℕ → Param → List Bool → Bool}
    (hCR : CollisionResistantForOn (Digest := fun _ => D) encParam setup H valid)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    (hpair : ∀ d, DigestPairInjective (byteHash H d) toBytes)
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, ∀ xs : List UInt8,
      valid n d (encUInt8List xs) = true) :
    TLogInclusionUnforgeable encParam encD setup H toBytes :=
  hCR.of_eventually_succProbability_reduction
    (inclusionForgerToCollisionFinder H toBytes)
    (fun _ hAdv => isPPTOn_inclusionForgerToCollisionFinder hH hDlen htoBytes hAdv)
    fun adversary _ => hvalid.mono fun n hn =>
      succProbability_tlogInclusionForgeryGame_le_collisionGameFor setup H toBytes valid hpair
        adversary n hn

/-! ### Game 2: Log append-only consistency equivocation (split-view) security -/

/-- Output of a transparency-log consistency-equivocation adversary: an earlier log `firstLeaves`,
a later log `secondLeaves`, and a claimed RFC 6962 / RFC 9162 consistency proof `proof`. -/
@[ext]
structure ConsistencyEquivocationOutput (D : Type) where
  /-- Claimed earlier log sequence `L₁`. -/
  firstLeaves : List (List UInt8)
  /-- Claimed later log sequence `L₂`. -/
  secondLeaves : List (List UInt8)
  /-- Claimed consistency proof digests. -/
  proof : List D
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `ConsistencyEquivocationOutput D`: framed `L₁`, framed `L₂`, and framed proof
digests. -/
enc_structure encConsistencyEquivocationOutput (D : Type) (encD : D ↪ List Bool) :
    ConsistencyEquivocationOutput D where
  firstLeaves : (encList encUInt8List), secondLeaves : (encList encUInt8List),
  proof : (encList encD)

/-- A transparency-log consistency-equivocation adversary receives `(n, d)` and outputs a
`ConsistencyEquivocationOutput D`. -/
abbrev ConsistencyEquivocator (Param D : Type) :=
  ℕ → Param → ProbComp (ConsistencyEquivocationOutput D)

/-- Winning condition for the append-only consistency-equivocation game:
`0 < firstLeaves.length ≤ secondLeaves.length`, `firstLeaves` is not a prefix of `secondLeaves`,
and `verifyConsistency` accepts `proof` between `mth firstLeaves` and `mth secondLeaves`. -/
@[expose] def isConsistencyEquivocation {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (out : ConsistencyEquivocationOutput D) : Bool :=
  decide (0 < out.firstLeaves.length ∧ out.firstLeaves.length ≤ out.secondLeaves.length ∧
    out.firstLeaves ≠ out.secondLeaves.take out.firstLeaves.length) &&
    verifyConsistency H toBytes out.firstLeaves.length out.secondLeaves.length
      (mth H toBytes out.firstLeaves) (mth H toBytes out.secondLeaves) out.proof

/-- Propositional characterization of `isConsistencyEquivocation`. -/
@[simp]
theorem isConsistencyEquivocation_eq_true_iff {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {out : ConsistencyEquivocationOutput D} :
    isConsistencyEquivocation H toBytes out = true ↔
      0 < out.firstLeaves.length ∧ out.firstLeaves.length ≤ out.secondLeaves.length ∧
      out.firstLeaves ≠ out.secondLeaves.take out.firstLeaves.length ∧
      verifyConsistency H toBytes out.firstLeaves.length out.secondLeaves.length
        (mth H toBytes out.firstLeaves) (mth H toBytes out.secondLeaves) out.proof = true := by
  simp only [isConsistencyEquivocation, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- **Log append-only consistency equivocation game**: draw `d ← setup n`, run `adversary n d`,
and accept when its output satisfies `isConsistencyEquivocation` under `byteHash H d`. -/
@[expose] noncomputable def tlogConsistencyEquivocationGame {Param D : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (adversary : ConsistencyEquivocator Param D) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let out ← adversary n d
    return isConsistencyEquivocation (byteHash H d) toBytes out

/-- Asymptotic append-only consistency soundness of RFC 6962 transparency logs under `H` and
`setup`, a notion novel to this library: every uniform strict-PPT `ConsistencyEquivocator` wins
`tlogConsistencyEquivocationGame` with negligible probability. Follows from
`CollisionResistantForOn` via `consistencySound_of_collisionResistantForOn`. -/
@[expose] def TLogConsistencySound {Param D : Type} [DecidableEq D]
    (encParam : Param ↪ List Bool) (encD : D ↪ List Bool)
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8) : Prop :=
  Game.Indistinguishable
    (tlogConsistencyEquivocationGame setup H toBytes)
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encProd encUnary encParam) (encConsistencyEquivocationOutput D encD)
        (fun p => adversary p.1 p.2))

section ConsistencySoundAPI

variable {Param D : Type} [DecidableEq D] {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
  {setup : ℕ → PMF Param} {H : Param → List Bool → D} {toBytes : D → List UInt8}

/-- Append-only consistency soundness yields negligible winning probability for every strict PPT
equivocator. -/
theorem TLogConsistencySound.negligible
    (h : TLogConsistencySound encParam encD setup H toBytes)
    (adversary : ConsistencyEquivocator Param D)
    (hAdv : IsPPTOn (encProd encUnary encParam) (encConsistencyEquivocationOutput D encD)
      (fun p => adversary p.1 p.2)) :
    Negligible (fun n =>
      Game.succProbability (tlogConsistencyEquivocationGame setup H toBytes adversary n)) :=
  Game.Indistinguishable.negligible_succProbability h adversary hAdv

/-- Establish append-only consistency soundness by bounding every strict PPT equivocator's winning
probability. -/
theorem TLogConsistencySound.of_negligible
    (h : ∀ adversary : ConsistencyEquivocator Param D,
      IsPPTOn (encProd encUnary encParam) (encConsistencyEquivocationOutput D encD)
        (fun p => adversary p.1 p.2) →
      Negligible (fun n =>
        Game.succProbability (tlogConsistencyEquivocationGame setup H toBytes adversary n))) :
    TLogConsistencySound encParam encD setup H toBytes :=
  Game.Indistinguishable.of_negligible_succProbability h

end ConsistencySoundAPI

/-- Explicit collision-finding reduction from a `ConsistencyEquivocator`: run `adversary n d` and
invoke `extractConsistencyCollision`, serializing any extracted byte collision via
`encUInt8List`. -/
def consistencyEquivocatorToCollisionFinder {Param D : Type} [DecidableEq D]
    (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (adversary : ConsistencyEquivocator Param D) : CollisionFinderFor Param :=
  fun n d => do
    let out ← adversary n d
    return unwrapCollisionPair (extractConsistencyCollision (byteHash H d) toBytes
      out.firstLeaves out.secondLeaves out.proof)

/-- **Zero-loss consistency-equivocation reduction**: for every security parameter `n` and every
`ConsistencyEquivocator`, the split-view equivocation probability is at most the
`collisionGameFor` winning probability of `consistencyEquivocatorToCollisionFinder`. -/
theorem succProbability_tlogConsistencyEquivocationGame_le_collisionGameFor
    {Param D : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (valid : ℕ → Param → List Bool → Bool)
    (hpair : ∀ d, DigestPairInjective (byteHash H d) toBytes)
    (adversary : ConsistencyEquivocator Param D) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, ∀ xs : List UInt8, valid n d (encUInt8List xs) = true) :
    Game.succProbability (tlogConsistencyEquivocationGame setup H toBytes adversary n) ≤
      Game.succProbability (collisionGameFor (Digest := fun _ => D) setup H valid
        (consistencyEquivocatorToCollisionFinder H toBytes adversary) n) := by
  apply Game.succProbability_mono
  simp only [tlogConsistencyEquivocationGame, collisionGameFor, Game.withSetup,
    collisionExperiment, consistencyEquivocatorToCollisionFinder, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun d hd =>
    PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases hwin : isConsistencyEquivocation (byteHash H d) toBytes out
  · simp
  · obtain ⟨_, _, hne, hver⟩ := isConsistencyEquivocation_eq_true_iff.mp hwin
    have hcol := isCollisionFor_unwrapCollisionPair (H := H) (valid := valid) (n := n) (d := d)
      (hvalid d hd) (extractConsistencyCollision_spec (hpair d) hver hne)
    simp [hcol]

/-- **PPT efficiency witness for `consistencyEquivocatorToCollisionFinder`**: if `H` and `toBytes`
are computable in polynomial time, `H`'s encoded digests are polynomially bounded in `encParam d`,
and `adversary` is uniform strict PPT, then `consistencyEquivocatorToCollisionFinder` is uniform
strict PPT. -/
@[program_certificate]
theorem isPPTOn_consistencyEquivocatorToCollisionFinder {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {adversary : ConsistencyEquivocator Param D}
    (hAdv : IsPPTOn (encProd encUnary encParam) (encConsistencyEquivocationOutput D encD)
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => consistencyEquivocatorToCollisionFinder H toBytes adversary p.1 p.2) := by
  refine hAdv.map_pair (computableInPolyTime_unwrapCollisionPair.comp
    (g := fun p : (ℕ × Param) × ConsistencyEquivocationOutput D =>
      extractConsistencyCollision (byteHash H p.1.2) toBytes
        p.2.firstLeaves p.2.secondLeaves p.2.proof) ?_)
  exact computableInPolyTime_extractConsistencyCollision hH hDlen htoBytes
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)

/-- **Asymptotic append-only consistency soundness from collision resistance**: if `H` is
`CollisionResistantForOn` under `setup` on a domain `valid` eventually containing all byte-aligned
inputs, `H` and `toBytes` are polynomial-time with polynomially bounded encoded digests, and
`DigestPairInjective (byteHash H d) toBytes` holds at every parameter `d` (covering exact RFC 6962
fixed-length-per-parameter `0x01 || l || r` hashes), then RFC 6962 / RFC 9162 consistency proofs
are split-view sound (`TLogConsistencySound`). -/
theorem consistencySound_of_collisionResistantForOn {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {setup : ℕ → PMF Param} {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {valid : ℕ → Param → List Bool → Bool}
    (hCR : CollisionResistantForOn (Digest := fun _ => D) encParam setup H valid)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    (hpair : ∀ d, DigestPairInjective (byteHash H d) toBytes)
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, ∀ xs : List UInt8,
      valid n d (encUInt8List xs) = true) :
    TLogConsistencySound encParam encD setup H toBytes :=
  hCR.of_eventually_succProbability_reduction
    (consistencyEquivocatorToCollisionFinder H toBytes)
    (fun _ hAdv => isPPTOn_consistencyEquivocatorToCollisionFinder hH hDlen htoBytes hAdv)
    fun adversary _ => hvalid.mono fun n hn =>
      succProbability_tlogConsistencyEquivocationGame_le_collisionGameFor setup H toBytes valid
        hpair adversary n hn

/-! ### Game 3: Tiled-log root collision security (`c2sp.org/tlog-tiles`) -/

/-- Output of a tiled-log root-collision adversary: two candidate byte-string leaf lists. -/
@[ext]
structure TiledCollisionOutput where
  /-- First candidate log `L₁`. -/
  firstLeaves : List (List UInt8)
  /-- Second candidate log `L₂`. -/
  secondLeaves : List (List UInt8)
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `TiledCollisionOutput`: framed `L₁` followed by framed `L₂`. -/
enc_structure encTiledCollisionOutput : TiledCollisionOutput where
  firstLeaves : (encList encUInt8List), secondLeaves : (encList encUInt8List)

/-- A tiled-log root-collision finder receives `(n, d)` and outputs a `TiledCollisionOutput`. -/
abbrev TiledCollisionFinder (Param : Type) :=
  ℕ → Param → ProbComp TiledCollisionOutput

/-- Winning condition for the tiled-log root-collision game: `firstLeaves ≠ secondLeaves` while
their `c2sp.org/tlog-tiles` height-`tileHeight` tiled roots agree. -/
@[expose] def isTiledCollision {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (tileHeight : ℕ) (out : TiledCollisionOutput) : Bool :=
  decide (out.firstLeaves ≠ out.secondLeaves ∧
    tiledMth H toBytes tileHeight out.firstLeaves =
      tiledMth H toBytes tileHeight out.secondLeaves)

/-- Propositional characterization of `isTiledCollision`. -/
@[simp]
theorem isTiledCollision_eq_true_iff {D : Type*} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {tileHeight : ℕ} {out : TiledCollisionOutput} :
    isTiledCollision H toBytes tileHeight out = true ↔
      out.firstLeaves ≠ out.secondLeaves ∧
      tiledMth H toBytes tileHeight out.firstLeaves =
        tiledMth H toBytes tileHeight out.secondLeaves := by
  simp only [isTiledCollision, decide_eq_true_eq]

/-- **Tiled-log root-collision game**: draw `d ← setup n`, run `adversary n d`, and accept when
its two distinct logs yield the same height-`tileHeight` `tiledMth` root under `byteHash H d`. -/
@[expose] noncomputable def tlogTiledCollisionGame {Param D : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (tileHeight : ℕ) (adversary : TiledCollisionFinder Param) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let out ← adversary n d
    return isTiledCollision (byteHash H d) toBytes tileHeight out

/-- Asymptotic root collision resistance of `c2sp.org/tlog-tiles` height-`tileHeight` tiled logs
under `H` and `setup`, a notion novel to this library: every uniform strict-PPT
`TiledCollisionFinder` wins `tlogTiledCollisionGame` with negligible probability. Follows from
`CollisionResistantForOn` (for `1 ≤ tileHeight`) via
`tiledRootCollisionResistant_of_collisionResistantForOn`. -/
@[expose] def TLogTiledRootCollisionResistant {Param D : Type} [DecidableEq D]
    (encParam : Param ↪ List Bool) (setup : ℕ → PMF Param)
    (H : Param → List Bool → D) (toBytes : D → List UInt8) (tileHeight : ℕ) : Prop :=
  Game.Indistinguishable
    (tlogTiledCollisionGame setup H toBytes tileHeight)
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encProd encUnary encParam) encTiledCollisionOutput
        (fun p => adversary p.1 p.2))

section TiledCollisionAPI

variable {Param D : Type} [DecidableEq D] {encParam : Param ↪ List Bool}
  {setup : ℕ → PMF Param} {H : Param → List Bool → D} {toBytes : D → List UInt8} {tileHeight : ℕ}

/-- Tiled-log root collision resistance yields negligible winning probability for every strict PPT
collision finder. -/
theorem TLogTiledRootCollisionResistant.negligible
    (h : TLogTiledRootCollisionResistant encParam setup H toBytes tileHeight)
    (adversary : TiledCollisionFinder Param)
    (hAdv : IsPPTOn (encProd encUnary encParam) encTiledCollisionOutput
      (fun p => adversary p.1 p.2)) :
    Negligible (fun n =>
      Game.succProbability (tlogTiledCollisionGame setup H toBytes tileHeight adversary n)) :=
  Game.Indistinguishable.negligible_succProbability h adversary hAdv

/-- Establish tiled-log root collision resistance by bounding every strict PPT finder's winning
probability. -/
theorem TLogTiledRootCollisionResistant.of_negligible
    (h : ∀ adversary : TiledCollisionFinder Param,
      IsPPTOn (encProd encUnary encParam) encTiledCollisionOutput
        (fun p => adversary p.1 p.2) →
      Negligible (fun n =>
        Game.succProbability (tlogTiledCollisionGame setup H toBytes tileHeight adversary n))) :
    TLogTiledRootCollisionResistant encParam setup H toBytes tileHeight :=
  Game.Indistinguishable.of_negligible_succProbability h

end TiledCollisionAPI

/-- Explicit collision-finding reduction from a `TiledCollisionFinder`: run `adversary n d` and
invoke `extractMthCollision`, serializing any extracted byte collision via `encUInt8List`. -/
def tiledCollisionFinderToHashCollision {Param D : Type} [DecidableEq D]
    (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (adversary : TiledCollisionFinder Param) : CollisionFinderFor Param :=
  fun n d => do
    let out ← adversary n d
    return unwrapCollisionPair (extractMthCollision (byteHash H d) toBytes
      out.firstLeaves out.secondLeaves)

/-- **Zero-loss tiled-log root-collision reduction**: for every `1 ≤ tileHeight`, security
parameter `n`, and `TiledCollisionFinder`, combining `tiledMth_eq_mth` with
`extractMthCollision_spec` bounds the tiled-log root-collision probability by the
`collisionGameFor` winning probability of `tiledCollisionFinderToHashCollision`. -/
theorem succProbability_tlogTiledCollisionGame_le_collisionGameFor
    {Param D : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (valid : ℕ → Param → List Bool → Bool) {tileHeight : ℕ} (hTile : 1 ≤ tileHeight)
    (hpair : ∀ d, DigestPairInjective (byteHash H d) toBytes)
    (adversary : TiledCollisionFinder Param) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, ∀ xs : List UInt8, valid n d (encUInt8List xs) = true) :
    Game.succProbability (tlogTiledCollisionGame setup H toBytes tileHeight adversary n) ≤
      Game.succProbability (collisionGameFor (Digest := fun _ => D) setup H valid
        (tiledCollisionFinderToHashCollision H toBytes adversary) n) := by
  apply Game.succProbability_mono
  simp only [tlogTiledCollisionGame, collisionGameFor, Game.withSetup, collisionExperiment,
    tiledCollisionFinderToHashCollision, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun d hd =>
    PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases hwin : isTiledCollision (byteHash H d) toBytes tileHeight out
  · simp
  · obtain ⟨hne, htiled⟩ := isTiledCollision_eq_true_iff.mp hwin
    rw [tiledMth_eq_mth _ _ hTile, tiledMth_eq_mth _ _ hTile] at htiled
    have hcol := isCollisionFor_unwrapCollisionPair (H := H) (valid := valid) (n := n) (d := d)
      (hvalid d hd) (extractMthCollision_spec (hpair d) hne htiled)
    simp [hcol]

/-- **PPT efficiency witness for `tiledCollisionFinderToHashCollision`**: if `H` and `toBytes` are
computable in polynomial time, `H`'s encoded digests are polynomially bounded in `encParam d`, and
`adversary` is uniform strict PPT, then `tiledCollisionFinderToHashCollision` is uniform strict PPT.
-/
@[program_certificate]
theorem isPPTOn_tiledCollisionFinderToHashCollision {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {adversary : TiledCollisionFinder Param}
    (hAdv : IsPPTOn (encProd encUnary encParam) encTiledCollisionOutput
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => tiledCollisionFinderToHashCollision H toBytes adversary p.1 p.2) := by
  refine hAdv.map_pair (computableInPolyTime_unwrapCollisionPair.comp
    (g := fun p : (ℕ × Param) × TiledCollisionOutput =>
      extractMthCollision (byteHash H p.1.2) toBytes p.2.firstLeaves p.2.secondLeaves) ?_)
  exact computableInPolyTime_extractMthCollision hH hDlen htoBytes
    (by realize_ppt) (by realize_ppt) (by realize_ppt)

/-- **Asymptotic tiled-log root collision resistance from hash collision resistance**: for every
tile height `1 ≤ tileHeight`, if `H` is `CollisionResistantForOn` under `setup` on a domain `valid`
eventually containing all byte-aligned inputs, `H` and `toBytes` are polynomial-time with
polynomially bounded encoded digests, and `DigestPairInjective (byteHash H d) toBytes` holds at
every parameter `d` (covering exact RFC 6962 fixed-length-per-parameter `0x01 || l || r` hashes),
then `c2sp.org/tlog-tiles` height-`tileHeight` tiled roots are collision-resistant
(`TLogTiledRootCollisionResistant`). -/
theorem tiledRootCollisionResistant_of_collisionResistantForOn {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {setup : ℕ → PMF Param} {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {valid : ℕ → Param → List Bool → Bool} {tileHeight : ℕ} (hTile : 1 ≤ tileHeight)
    (hCR : CollisionResistantForOn (Digest := fun _ => D) encParam setup H valid)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    (hpair : ∀ d, DigestPairInjective (byteHash H d) toBytes)
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, ∀ xs : List UInt8,
      valid n d (encUInt8List xs) = true) :
    TLogTiledRootCollisionResistant encParam setup H toBytes tileHeight :=
  hCR.of_eventually_succProbability_reduction
    (tiledCollisionFinderToHashCollision H toBytes)
    (fun _ hAdv => isPPTOn_tiledCollisionFinderToHashCollision hH hDlen htoBytes hAdv)
    fun adversary _ => hvalid.mono fun n hn =>
      succProbability_tlogTiledCollisionGame_le_collisionGameFor setup H toBytes valid hTile hpair
        adversary n hn

/-! ### Checked non-vacuity and satisfiability witnesses -/

section SecurityWitnesses

-- Prefix-free byte encoding of bit strings (`false ↦ 0x02`, `true ↦ 0x03`, terminated by `0x04`)
-- so `toBytes l ++ toBytes r` is injective even for an injective hash `H () w = w`.
private def delimitedToBytes (w : List Bool) : List UInt8 :=
  w.map (fun b => if b then 0x03 else 0x02) ++ [0x04]

private theorem delimitedToBytes_pair_injective :
    Function.Injective (fun p : List Bool × List Bool =>
      delimitedToBytes p.1 ++ delimitedToBytes p.2) := by
  have hprefix : ∀ (a₁ a₂ : List Bool) (r₁ r₂ : List UInt8),
      delimitedToBytes a₁ ++ r₁ = delimitedToBytes a₂ ++ r₂ → a₁ = a₂ ∧ r₁ = r₂ := by
    intro a₁
    induction a₁ with
    | nil =>
      intro a₂ r₁ r₂ h
      cases a₂ with
      | nil =>
        simp only [delimitedToBytes, List.map_nil, List.nil_append, List.singleton_append,
          List.cons.injEq, true_and] at h
        exact ⟨rfl, h⟩
      | cons b bs =>
        simp only [delimitedToBytes, List.map_nil, List.nil_append, List.map_cons,
          List.cons_append, List.cons.injEq] at h
        cases b <;> exact absurd h.1 (by decide)
    | cons b₁ bs₁ ih =>
      intro a₂ r₁ r₂ h
      cases a₂ with
      | nil =>
        simp only [delimitedToBytes, List.map_nil, List.nil_append, List.map_cons,
          List.cons_append, List.cons.injEq] at h
        cases b₁ <;> exact absurd h.1 (by decide)
      | cons b₂ bs₂ =>
        simp only [delimitedToBytes, List.map_cons, List.cons_append, List.cons.injEq] at h
        have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> first | rfl | exact absurd h.1 (by decide)
        obtain ⟨hbs, hr⟩ := ih bs₂ r₁ r₂ h.2
        exact ⟨congrArg₂ List.cons hb hbs, hr⟩
  rintro ⟨l₁, r₁⟩ ⟨l₂, r₂⟩ h
  obtain ⟨hl, hr⟩ := hprefix l₁ l₂ (delimitedToBytes r₁) (delimitedToBytes r₂) h
  obtain ⟨hr', _⟩ := hprefix r₁ r₂ [] [] (by simpa using hr)
  exact Prod.ext hl hr'

-- Non-vacuity witness (injective hash): on `H () w = w` with `delimitedToBytes`, every adversary
-- in all three games (and every collision finder produced by the three reductions) achieves exact
-- winning probability `0 < 1` at every security parameter.
private example (A₁ : InclusionForger Unit (List Bool))
    (A₂ : ConsistencyEquivocator Unit (List Bool))
    (A₃ : TiledCollisionFinder Unit) (n : ℕ) :
    let setup : ℕ → PMF Unit := fun _ => PMF.pure ()
    let H : Unit → List Bool → List Bool := fun _ w => w
    let valid : ℕ → Unit → List Bool → Bool := fun _ _ _ => true
    Game.succProbability (tlogInclusionForgeryGame setup H delimitedToBytes A₁ n) = 0 ∧
    Game.succProbability (tlogConsistencyEquivocationGame setup H delimitedToBytes A₂ n) = 0 ∧
    Game.succProbability (tlogTiledCollisionGame setup H delimitedToBytes 8 A₃ n) = 0 ∧
    Game.succProbability (collisionGameFor (Digest := fun _ => List Bool) setup H valid
      (inclusionForgerToCollisionFinder H delimitedToBytes A₁) n) < 1 ∧
    Game.succProbability (collisionGameFor (Digest := fun _ => List Bool) setup H valid
      (consistencyEquivocatorToCollisionFinder H delimitedToBytes A₂) n) < 1 ∧
    Game.succProbability (collisionGameFor (Digest := fun _ => List Bool) setup H valid
      (tiledCollisionFinderToHashCollision H delimitedToBytes A₃) n) < 1 := by
  intro setup H valid
  have hcol0 : ∀ F : CollisionFinderFor Unit,
      Game.succProbability (collisionGameFor (Digest := fun _ => List Bool) setup H valid F n) =
        0 := by
    intro F
    have hzero : ∀ p : List Bool × List Bool,
        isCollisionFor (Digest := fun _ => List Bool) H valid n () p.1 p.2 = false := fun p => by
      rw [Bool.eq_false_iff]
      intro hc
      obtain ⟨_, _, hne, heq⟩ := isCollisionFor_eq_true_iff.mp hc
      exact hne heq
    simp [collisionGameFor, Game.withSetup, collisionExperiment, setup, Game.succProbability,
      hzero, pmf_norm]
  have hpair : ∀ d : Unit, DigestPairInjective (byteHash H d) delimitedToBytes :=
    fun _ => DigestPairInjective.of_injective_append delimitedToBytes_pair_injective
  have h1 : Game.succProbability (tlogInclusionForgeryGame setup H delimitedToBytes A₁ n) = 0 :=
    le_antisymm
      ((succProbability_tlogInclusionForgeryGame_le_collisionGameFor setup H delimitedToBytes valid
        hpair A₁ n (fun _ _ _ => rfl)).trans (hcol0 _).le)
      bot_le
  have h2 : Game.succProbability
      (tlogConsistencyEquivocationGame setup H delimitedToBytes A₂ n) = 0 :=
    le_antisymm
      ((succProbability_tlogConsistencyEquivocationGame_le_collisionGameFor setup H delimitedToBytes
        valid hpair A₂ n (fun _ _ _ => rfl)).trans (hcol0 _).le)
      bot_le
  have h3 : Game.succProbability (tlogTiledCollisionGame setup H delimitedToBytes 8 A₃ n) = 0 :=
    le_antisymm
      ((succProbability_tlogTiledCollisionGame_le_collisionGameFor setup H delimitedToBytes valid
        (by decide) hpair A₃ n (fun _ _ _ => rfl)).trans (hcol0 _).le)
      bot_le
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩ <;> (rw [hcol0]; exact zero_lt_one)

-- Satisfiability and predicate-refutation witness (constant byte-string hash): on
-- `H _ _ = [0x00]` with `toBytes = id` (`D = List UInt8`, exact RFC 6962 `0x01 || l || r`),
-- constant strict-PPT adversaries win all three games with probability `1`, all three reductions
-- extract valid collisions with probability `1`, and all three security predicates are refuted.
private example :
    let setup : ℕ → PMF (List Bool) := fun _ => PMF.pure []
    let H : List Bool → List Bool → List UInt8 := fun _ _ => [0x00]
    let valid : ℕ → List Bool → List Bool → Bool := fun _ _ _ => true
    let L₁ : List (List UInt8) := [[0x10], [0x20]]
    let L₂ : List (List UInt8) := [[0x99], [0x20]]
    let A₁ : InclusionForger (List Bool) (List UInt8) := fun _ _ =>
      pure ⟨L₁, 0, [0x99], inclusionProof (byteHash H []) id L₁ 0⟩
    let A₂ : ConsistencyEquivocator (List Bool) (List UInt8) := fun _ _ =>
      pure ⟨[[0x10]], L₂, consistencyProof (byteHash H []) id L₂ 1⟩
    let A₃ : TiledCollisionFinder (List Bool) := fun _ _ => pure ⟨L₁, L₂⟩
    (∀ n,
      Game.succProbability (tlogInclusionForgeryGame setup H id A₁ n) = 1 ∧
      Game.succProbability (tlogConsistencyEquivocationGame setup H id A₂ n) = 1 ∧
      Game.succProbability (tlogTiledCollisionGame setup H id 8 A₃ n) = 1 ∧
      Game.succProbability (collisionGameFor (Digest := fun _ => List UInt8) setup H valid
        (inclusionForgerToCollisionFinder H id A₁) n) = 1 ∧
      Game.succProbability (collisionGameFor (Digest := fun _ => List UInt8) setup H valid
        (consistencyEquivocatorToCollisionFinder H id A₂) n) = 1 ∧
      Game.succProbability (collisionGameFor (Digest := fun _ => List UInt8) setup H valid
        (tiledCollisionFinderToHashCollision H id A₃) n) = 1) ∧
    ¬ TLogInclusionUnforgeable encBits encUInt8List setup H id ∧
    ¬ TLogConsistencySound encBits encUInt8List setup H id ∧
    ¬ TLogTiledRootCollisionResistant encBits setup H id 8 := by
  intro setup H valid L₁ L₂ A₁ A₂ A₃
  have hpair : ∀ d : List Bool, DigestPairInjective (byteHash H d) id :=
    fun _ => DigestPairInjective.of_fixed_length Function.injective_id ⟨1, fun _ => rfl⟩
  have hwin1 : isInclusionForgery (byteHash H []) id
      ⟨L₁, 0, [0x99], inclusionProof (byteHash H []) id L₁ 0⟩ = true := by decide
  have hwin2 : isConsistencyEquivocation (byteHash H []) id
      ⟨[[0x10]], L₂, consistencyProof (byteHash H []) id L₂ 1⟩ = true := by decide
  have hwin3 : isTiledCollision (byteHash H []) id 8 ⟨L₁, L₂⟩ = true := by decide
  have hg1 : ∀ n, Game.succProbability (tlogInclusionForgeryGame setup H id A₁ n) = 1 := fun n => by
    simp [tlogInclusionForgeryGame, Game.withSetup, setup, A₁, hwin1, Game.succProbability,
      pmf_norm]
  have hg2 : ∀ n, Game.succProbability (tlogConsistencyEquivocationGame setup H id A₂ n) = 1 :=
    fun n => by
      simp [tlogConsistencyEquivocationGame, Game.withSetup, setup, A₂, hwin2,
        Game.succProbability, pmf_norm]
  have hg3 : ∀ n, Game.succProbability (tlogTiledCollisionGame setup H id 8 A₃ n) = 1 := fun n => by
    simp [tlogTiledCollisionGame, Game.withSetup, setup, A₃, hwin3, Game.succProbability, pmf_norm]
  have hA1 : IsPPTOn (encProd encUnary encBits)
      (encInclusionForgeryOutput (List UInt8) encUInt8List)
      (fun p => A₁ p.1 p.2) := (ComputableInPolyTime.const _).isPPTOn
  have hA2 : IsPPTOn (encProd encUnary encBits)
      (encConsistencyEquivocationOutput (List UInt8) encUInt8List) (fun p => A₂ p.1 p.2) :=
    (ComputableInPolyTime.const _).isPPTOn
  have hA3 : IsPPTOn (encProd encUnary encBits) encTiledCollisionOutput (fun p => A₃ p.1 p.2) :=
    (ComputableInPolyTime.const _).isPPTOn
  refine ⟨fun n => ⟨hg1 n, hg2 n, hg3 n, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact le_antisymm (Game.succProbability_le_one _)
      (hg1 n ▸ succProbability_tlogInclusionForgeryGame_le_collisionGameFor setup H id valid
        hpair A₁ n (fun _ _ _ => rfl))
  · exact le_antisymm (Game.succProbability_le_one _)
      (hg2 n ▸ succProbability_tlogConsistencyEquivocationGame_le_collisionGameFor setup H id
        valid hpair A₂ n (fun _ _ _ => rfl))
  · exact le_antisymm (Game.succProbability_le_one _)
      (hg3 n ▸ succProbability_tlogTiledCollisionGame_le_collisionGameFor setup H id valid
        (by decide) hpair A₃ n (fun _ _ _ => rfl))
  · exact fun h => not_negligible_const one_ne_zero
      (negligible_of_le (h.negligible A₁ hA1) fun n => (hg1 n).ge)
  · exact fun h => not_negligible_const one_ne_zero
      (negligible_of_le (h.negligible A₂ hA2) fun n => (hg2 n).ge)
  · exact fun h => not_negligible_const one_ne_zero
      (negligible_of_le (h.negligible A₃ hA3) fun n => (hg3 n).ge)

-- Asymptotic RFC 6962 `0x01 || l || r` instantiation witness: any keyed polynomial-time CRHF
-- `H : List Bool → List Bool → List UInt8` whose digest byte length equals its key length
-- (`D = List UInt8`, `toBytes = id`) directly instantiates all three asymptotic security theorems.
private example (setup : ℕ → PMF (List Bool)) (H : List Bool → List Bool → List UInt8)
    (hCR : CollisionResistantForOn (Digest := fun _ => List UInt8) encBits setup H
      (fun _ _ _ => true))
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encUInt8List)
    (hlen : ∀ k x, (H k x).length = k.length) :
    TLogInclusionUnforgeable encBits encUInt8List setup H id ∧
    TLogConsistencySound encBits encUInt8List setup H id ∧
    TLogTiledRootCollisionResistant encBits setup H id 8 := by
  have hDlen : ∃ poly : Polynomial ℕ,
      ∀ k x, (encUInt8List (H k x)).length ≤ poly.eval (encBits k).length :=
    ⟨Polynomial.C 8 * Polynomial.X, fun k x => by
      simp [length_encUInt8List, hlen k x, encBits_apply]⟩
  have hpair : ∀ k, DigestPairInjective (byteHash H k) id :=
    fun k => DigestPairInjective.of_fixed_length Function.injective_id
      ⟨k.length, fun xs => hlen k (encUInt8List xs)⟩
  have hvalid : ∀ᶠ n in Filter.atTop, ∀ k ∈ (setup n).support, ∀ xs : List UInt8,
      (fun _ _ _ => true) n k (encUInt8List xs) = true :=
    Filter.Eventually.of_forall fun _ _ _ _ => rfl
  exact ⟨inclusionUnforgeable_of_collisionResistantForOn hCR hH hDlen .id' hpair hvalid,
    consistencySound_of_collisionResistantForOn hCR hH hDlen .id' hpair hvalid,
    tiledRootCollisionResistant_of_collisionResistantForOn (by decide) hCR hH hDlen .id' hpair
      hvalid⟩

end SecurityWitnesses

end Cslib.Crypto.Protocols.TLog
