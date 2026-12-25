/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.Transparency.SCITTPolyTimeCore
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.TLog.Security
import CslibFrontier.Crypto.Protocols.Transparency.SCITTPolyTime
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Probabilistic Security Games and CRHF Reductions for RFC 9942 SCITT MMR Receipts

This module lifts the deterministic collision extractors of
`CslibFrontier.Crypto.Protocols.Transparency.SCITT` (with their polynomial-time certificates from
`CslibFrontier.Crypto.Protocols.Transparency.SCITTPolyTime`) to canonical probabilistic security
games (`Cslib.Crypto.Game`) with zero-loss, uniform strict-PPT reductions to setup-parameterized
collision resistance (`Cslib.Crypto.CollisionResistantForOn`):

1. **SCITT MMR inclusion receipt soundness (`mmrInclusionForgeryGame`, `MMRInclusionSound`):**
   the adversary outputs `(leaves, index, forgedLeaf, receipt)` and wins iff
   `index < leaves.length`, `forgedLeaf ≠ leaves[index]`, and `verifyMMRInclusion` accepts
   `forgedLeaf` against `mmrRoot`.
   The explicit reduction `mmrInclusionForgerToCollisionFinder` invokes
   `extractMMRInclusionCollision`, achieves zero probability loss
   (`succProbability_mmrInclusionForgeryGame_le_collisionGameFor`), is certified uniform strict PPT
   (`isPPTOn_mmrInclusionForgerToCollisionFinder`), and transfers `CollisionResistantForOn` to
   `MMRInclusionSound` (`mmrInclusionSound_of_collisionResistantForOn`).
2. **SCITT MMR consistency receipt soundness (`mmrConsistencyEquivocationGame`,
   `MMRConsistencySound`):** the adversary outputs `(firstLeaves, secondLeaves, receipt)` and wins
   iff `firstLeaves ≠ secondLeaves.take firstLeaves.length` and `verifyMMRConsistency` accepts
   `receipt` between `mmrRoot firstLeaves` and `mmrRoot secondLeaves`. The explicit reduction
   `mmrConsistencyEquivocatorToCollisionFinder` invokes `extractMMRConsistencyCollision`, achieves
   zero probability loss (`succProbability_mmrConsistencyEquivocationGame_le_collisionGameFor`), is
   certified uniform strict PPT (`isPPTOn_mmrConsistencyEquivocatorToCollisionFinder`), and
   transfers `CollisionResistantForOn` to `MMRConsistencySound`
   (`mmrConsistencySound_of_collisionResistantForOn`).

## Main definitions

* `Cslib.Crypto.Protocols.Transparency.MMRInclusionForgeryOutput`,
  `Cslib.Crypto.Protocols.Transparency.encMMRInclusionForgeryOutput`,
  `Cslib.Crypto.Protocols.Transparency.MMRInclusionForger`,
  `Cslib.Crypto.Protocols.Transparency.isMMRInclusionForgery`,
  `Cslib.Crypto.Protocols.Transparency.mmrInclusionForgeryGame`,
  `Cslib.Crypto.Protocols.Transparency.MMRInclusionSound`,
  `Cslib.Crypto.Protocols.Transparency.mmrInclusionForgerToCollisionFinder`: SCITT MMR inclusion
  receipt security game and explicit collision reduction.
* `Cslib.Crypto.Protocols.Transparency.MMRConsistencyEquivocationOutput`,
  `Cslib.Crypto.Protocols.Transparency.encMMRConsistencyEquivocationOutput`,
  `Cslib.Crypto.Protocols.Transparency.MMRConsistencyEquivocator`,
  `Cslib.Crypto.Protocols.Transparency.isMMRConsistencyEquivocation`,
  `Cslib.Crypto.Protocols.Transparency.mmrConsistencyEquivocationGame`,
  `Cslib.Crypto.Protocols.Transparency.MMRConsistencySound`,
  `Cslib.Crypto.Protocols.Transparency.mmrConsistencyEquivocatorToCollisionFinder`: SCITT MMR
  consistency receipt security game and explicit collision reduction.

## Main results

* `Cslib.Crypto.Protocols.Transparency.succProbability_mmrInclusionForgeryGame_le_collisionGameFor`,
  `Cslib.Crypto.Protocols.Transparency.isPPTOn_mmrInclusionForgerToCollisionFinder`,
  `Cslib.Crypto.Protocols.Transparency.mmrInclusionSound_of_collisionResistantForOn`: zero-loss,
  certified strict-PPT inclusion soundness reduction from `CollisionResistantForOn`.
* `succProbability_mmrConsistencyEquivocationGame_le_collisionGameFor`,
  `Cslib.Crypto.Protocols.Transparency.isPPTOn_mmrConsistencyEquivocatorToCollisionFinder`,
  `Cslib.Crypto.Protocols.Transparency.mmrConsistencySound_of_collisionResistantForOn`: zero-loss,
  certified strict-PPT consistency soundness reduction from `CollisionResistantForOn`.

## References

* H. Birkholz, A. Delignat-Lavaud, C. Fournet, A. Deshpande, S. Lasker, *An Architecture for
  Trustworthy and Transparent Digital Supply Chains* / *COSE Receipts* (IETF SCITT / RFC 9942,
  locator not verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 8.1-8.1.1 (Attack Game 8.1 and Definitions 8.1-8.2,
  printed pp. 290-291).
-/

public section

namespace Cslib.Crypto.Protocols.Transparency

open Cslib.Crypto Cslib.Crypto.Protocols.TLog Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### SCITT MMR inclusion receipt soundness game and reduction -/

/-- Output of a SCITT MMR inclusion-forgery adversary. -/
@[ext]
structure MMRInclusionForgeryOutput (D : Type) where
  /-- Honest MMR leaf sequence. -/
  leaves : List (List UInt8)
  /-- Target leaf index (encoded in unary). -/
  index : ℕ
  /-- Claimed forged leaf payload differing from `leaves[index]`. -/
  forgedLeaf : List UInt8
  /-- Claimed SCITT MMR inclusion receipt. -/
  receipt : MMRInclusionReceipt D
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `MMRInclusionForgeryOutput D`. -/
enc_structure encMMRInclusionForgeryOutput (D : Type) (encD : D ↪ List Bool) :
    MMRInclusionForgeryOutput D where
  leaves : (encList encUInt8List), index : encUnary, forgedLeaf : encUInt8List,
  receipt : (encMMRInclusionReceipt D encD)

/-- A SCITT MMR inclusion-forgery adversary receives `(n, d)` and outputs an
`MMRInclusionForgeryOutput D`. -/
abbrev MMRInclusionForger (Param D : Type) :=
  ℕ → Param → ProbComp (MMRInclusionForgeryOutput D)

/-- Winning condition for the SCITT MMR inclusion-forgery game. -/
@[expose] def isMMRInclusionForgery {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (out : MMRInclusionForgeryOutput D) : Bool :=
  if h : out.index < out.leaves.length then
    decide (out.forgedLeaf ≠ out.leaves[out.index]) &&
      verifyMMRInclusion H toBytes out.index out.leaves.length out.forgedLeaf out.receipt
        (mmrRoot H toBytes out.leaves)
  else false

/-- Propositional characterization of `isMMRInclusionForgery`. -/
@[simp, scoped grind =]
theorem isMMRInclusionForgery_eq_true_iff {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {out : MMRInclusionForgeryOutput D} :
    isMMRInclusionForgery H toBytes out = true ↔
      ∃ hi : out.index < out.leaves.length,
        out.forgedLeaf ≠ out.leaves[out.index] ∧
        verifyMMRInclusion H toBytes out.index out.leaves.length out.forgedLeaf out.receipt
          (mmrRoot H toBytes out.leaves) = true := by
  unfold isMMRInclusionForgery
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨hne, hv⟩ => ⟨h, hne, hv⟩, fun ⟨_, hne, hv⟩ => ⟨hne, hv⟩⟩
  · simp [h]

/-- **SCITT MMR inclusion-forgery game**: draw `d ← setup n`, run `adversary n d`, and accept when
its output satisfies `isMMRInclusionForgery` under `byteHash H d`. -/
@[expose] noncomputable def mmrInclusionForgeryGame {Param D : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (adversary : MMRInclusionForger Param D) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let out ← adversary n d
    return isMMRInclusionForgery (byteHash H d) toBytes out

/-- Asymptotic soundness of SCITT MMR inclusion receipts: every uniform strict PPT
`MMRInclusionForger` wins `mmrInclusionForgeryGame` with negligible probability. -/
abbrev MMRInclusionSound {Param D : Type} [DecidableEq D]
    (encParam : Param ↪ List Bool) (encD : D ↪ List Bool)
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8) : Prop :=
  Game.Indistinguishable
    (mmrInclusionForgeryGame setup H toBytes)
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encProd encUnary encParam) (encMMRInclusionForgeryOutput D encD)
        (fun p => adversary p.1 p.2))

/-- Explicit collision-finding reduction from an `MMRInclusionForger`: run `adversary n d` and
invoke `extractMMRInclusionCollision`. -/
def mmrInclusionForgerToCollisionFinder {Param D : Type} [DecidableEq D] [Inhabited D]
    (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (adversary : MMRInclusionForger Param D) : CollisionFinderFor Param :=
  fun n d => do
    let out ← adversary n d
    return unwrapCollisionPair (extractMMRInclusionCollision (byteHash H d) toBytes
      out.leaves out.index out.forgedLeaf out.receipt)

/-- **Zero-loss SCITT MMR inclusion-soundness reduction**: for every security parameter `n` and
adversary, the MMR inclusion-forgery probability is at most the `collisionGameFor` probability of
`mmrInclusionForgerToCollisionFinder`. -/
theorem succProbability_mmrInclusionForgeryGame_le_collisionGameFor
    {Param D : Type} [DecidableEq D] [Inhabited D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (valid : ℕ → Param → List Bool → Bool)
    (hpair : ∀ d, DigestPairInjective (byteHash H d) toBytes)
    (adversary : MMRInclusionForger Param D) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, ∀ xs : List UInt8, valid n d (encUInt8List xs) = true) :
    Game.succProbability (mmrInclusionForgeryGame setup H toBytes adversary n) ≤
      Game.succProbability (collisionGameFor (Digest := fun _ => D) setup H valid
        (mmrInclusionForgerToCollisionFinder H toBytes adversary) n) := by
  apply Game.succProbability_mono
  simp only [mmrInclusionForgeryGame, collisionGameFor, Game.withSetup, collisionExperiment,
    mmrInclusionForgerToCollisionFinder, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun d hd =>
    PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases hwin : isMMRInclusionForgery (byteHash H d) toBytes out
  · simp
  · obtain ⟨hi, hne, hver⟩ := isMMRInclusionForgery_eq_true_iff.mp hwin
    have hcol := isCollisionFor_unwrapCollisionPair (H := H) (valid := valid) (n := n) (d := d)
      (hvalid d hd) (extractMMRInclusionCollision_spec (hpair d) hi hver hne)
    simp [hcol]

/-- **PPT efficiency witness for `mmrInclusionForgerToCollisionFinder`**: uniform strict PPT
whenever `H` and `toBytes` are polynomial-time with polynomially bounded encoded digests and
`adversary` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_mmrInclusionForgerToCollisionFinder {Param D : Type} [DecidableEq D] [Inhabited D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {adversary : MMRInclusionForger Param D}
    (hAdv : IsPPTOn (encProd encUnary encParam) (encMMRInclusionForgeryOutput D encD)
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => mmrInclusionForgerToCollisionFinder H toBytes adversary p.1 p.2) :=
  hAdv.map_pair (computableInPolyTime_unwrapCollisionPair.comp
    (computableInPolyTime_extractMMRInclusionCollision
      (encIn := encProd (encProd encUnary encParam) (encMMRInclusionForgeryOutput D encD))
      hH hDlen htoBytes (d := fun p => p.1.2) (leaves := fun p => p.2.leaves)
      (index := fun p => p.2.index) (forgedLeaf := fun p => p.2.forgedLeaf)
      (receipt := fun p => p.2.receipt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)))

/-- **Asymptotic SCITT MMR inclusion receipt soundness from collision resistance**: if `H` is
`CollisionResistantForOn` under `setup` on a domain eventually containing all byte-aligned inputs,
`H` and `toBytes` are polynomial-time with polynomially bounded encoded digests, and
`DigestPairInjective (byteHash H d) toBytes` holds for all `d`, then SCITT MMR inclusion receipts
satisfy `MMRInclusionSound`. -/
theorem mmrInclusionSound_of_collisionResistantForOn {Param D : Type} [DecidableEq D] [Inhabited D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {setup : ℕ → PMF Param} {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {valid : ℕ → Param → List Bool → Bool}
    (hCR : CollisionResistantForOn (Digest := fun _ => D) encParam setup H valid)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    (hpair : ∀ d, DigestPairInjective (byteHash H d) toBytes)
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support,
      ∀ xs : List UInt8, valid n d (encUInt8List xs) = true) :
    MMRInclusionSound encParam encD setup H toBytes :=
  hCR.of_eventually_succProbability_reduction
    (mmrInclusionForgerToCollisionFinder H toBytes)
    (fun _ hAdv => isPPTOn_mmrInclusionForgerToCollisionFinder hH hDlen htoBytes hAdv)
    fun adversary _ => hvalid.mono fun n hn =>
      succProbability_mmrInclusionForgeryGame_le_collisionGameFor
        setup H toBytes valid hpair adversary n hn

/-! ### SCITT MMR consistency receipt soundness game and reduction -/

/-- Output of a SCITT MMR consistency-equivocation adversary. -/
@[ext]
structure MMRConsistencyEquivocationOutput (D : Type) where
  /-- Earlier MMR leaf sequence `L₁`. -/
  firstLeaves : List (List UInt8)
  /-- Later MMR leaf sequence `L₂`. -/
  secondLeaves : List (List UInt8)
  /-- Claimed SCITT MMR consistency receipt between `L₁` and `L₂`. -/
  receipt : MMRConsistencyReceipt D
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `MMRConsistencyEquivocationOutput D`. -/
enc_structure encMMRConsistencyEquivocationOutput (D : Type) (encD : D ↪ List Bool) :
    MMRConsistencyEquivocationOutput D where
  firstLeaves : (encList encUInt8List), secondLeaves : (encList encUInt8List),
  receipt : (encMMRConsistencyReceipt D encD)

/-- A SCITT MMR consistency-equivocation adversary receives `(n, d)` and outputs an
`MMRConsistencyEquivocationOutput D`. -/
abbrev MMRConsistencyEquivocator (Param D : Type) :=
  ℕ → Param → ProbComp (MMRConsistencyEquivocationOutput D)

/-- Winning condition for the SCITT MMR consistency-equivocation game: `firstLeaves` is not a
prefix of `secondLeaves`, yet `verifyMMRConsistency` accepts `receipt` between `mmrRoot firstLeaves`
and `mmrRoot secondLeaves`. -/
@[expose] def isMMRConsistencyEquivocation {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (out : MMRConsistencyEquivocationOutput D) : Bool :=
  decide (out.firstLeaves ≠ out.secondLeaves.take out.firstLeaves.length) &&
    verifyMMRConsistency H toBytes out.firstLeaves.length out.secondLeaves.length
      (mmrRoot H toBytes out.firstLeaves) (mmrRoot H toBytes out.secondLeaves) out.receipt

/-- Propositional characterization of `isMMRConsistencyEquivocation`. -/
@[simp, scoped grind =]
theorem isMMRConsistencyEquivocation_eq_true_iff {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {out : MMRConsistencyEquivocationOutput D} :
    isMMRConsistencyEquivocation H toBytes out = true ↔
      out.firstLeaves ≠ out.secondLeaves.take out.firstLeaves.length ∧
      verifyMMRConsistency H toBytes out.firstLeaves.length out.secondLeaves.length
        (mmrRoot H toBytes out.firstLeaves) (mmrRoot H toBytes out.secondLeaves) out.receipt =
        true := by
  simp only [isMMRConsistencyEquivocation, Bool.and_eq_true, decide_eq_true_eq]

/-- **SCITT MMR consistency-equivocation game**: draw `d ← setup n`, run `adversary n d`, and accept
when its output satisfies `isMMRConsistencyEquivocation` under `byteHash H d`. -/
@[expose] noncomputable def mmrConsistencyEquivocationGame {Param D : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (adversary : MMRConsistencyEquivocator Param D) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let out ← adversary n d
    return isMMRConsistencyEquivocation (byteHash H d) toBytes out

/-- Asymptotic soundness of SCITT MMR consistency receipts: every uniform strict PPT
`MMRConsistencyEquivocator` wins `mmrConsistencyEquivocationGame` with negligible probability. -/
abbrev MMRConsistencySound {Param D : Type} [DecidableEq D]
    (encParam : Param ↪ List Bool) (encD : D ↪ List Bool)
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8) : Prop :=
  Game.Indistinguishable
    (mmrConsistencyEquivocationGame setup H toBytes)
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encProd encUnary encParam) (encMMRConsistencyEquivocationOutput D encD)
        (fun p => adversary p.1 p.2))

/-- Explicit collision-finding reduction from an `MMRConsistencyEquivocator`: run `adversary n d`
and invoke `extractMMRConsistencyCollision`. -/
def mmrConsistencyEquivocatorToCollisionFinder {Param D : Type} [DecidableEq D] [Inhabited D]
    (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (adversary : MMRConsistencyEquivocator Param D) : CollisionFinderFor Param :=
  fun n d => do
    let out ← adversary n d
    return unwrapCollisionPair (extractMMRConsistencyCollision (byteHash H d) toBytes
      out.firstLeaves out.secondLeaves out.receipt)

/-- **Zero-loss SCITT MMR consistency-soundness reduction**: for every security parameter `n` and
adversary, the MMR consistency-equivocation probability is at most the `collisionGameFor`
probability of `mmrConsistencyEquivocatorToCollisionFinder`. -/
theorem succProbability_mmrConsistencyEquivocationGame_le_collisionGameFor
    {Param D : Type} [DecidableEq D] [Inhabited D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (valid : ℕ → Param → List Bool → Bool)
    (hpair : ∀ d, DigestPairInjective (byteHash H d) toBytes)
    (adversary : MMRConsistencyEquivocator Param D) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, ∀ xs : List UInt8, valid n d (encUInt8List xs) = true) :
    Game.succProbability (mmrConsistencyEquivocationGame setup H toBytes adversary n) ≤
      Game.succProbability (collisionGameFor (Digest := fun _ => D) setup H valid
        (mmrConsistencyEquivocatorToCollisionFinder H toBytes adversary) n) := by
  apply Game.succProbability_mono
  simp only [mmrConsistencyEquivocationGame, collisionGameFor, Game.withSetup, collisionExperiment,
    mmrConsistencyEquivocatorToCollisionFinder, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun d hd =>
    PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases hwin : isMMRConsistencyEquivocation (byteHash H d) toBytes out
  · simp
  · obtain ⟨hne, hver⟩ := isMMRConsistencyEquivocation_eq_true_iff.mp hwin
    have hcol := isCollisionFor_unwrapCollisionPair (H := H) (valid := valid) (n := n) (d := d)
      (hvalid d hd) (extractMMRConsistencyCollision_spec (hpair d) hver hne)
    simp [hcol]

/-- **PPT efficiency witness for `mmrConsistencyEquivocatorToCollisionFinder`**: uniform strict PPT
whenever `H` and `toBytes` are polynomial-time with polynomially bounded encoded digests and
`adversary` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_mmrConsistencyEquivocatorToCollisionFinder {Param D : Type}
    [DecidableEq D] [Inhabited D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {adversary : MMRConsistencyEquivocator Param D}
    (hAdv : IsPPTOn (encProd encUnary encParam) (encMMRConsistencyEquivocationOutput D encD)
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => mmrConsistencyEquivocatorToCollisionFinder H toBytes adversary p.1 p.2) :=
  hAdv.map_pair (computableInPolyTime_unwrapCollisionPair.comp
    (computableInPolyTime_extractMMRConsistencyCollision
      (encIn := encProd (encProd encUnary encParam) (encMMRConsistencyEquivocationOutput D encD))
      hH hDlen htoBytes (d := fun p => p.1.2) (L₁ := fun p => p.2.firstLeaves)
      (L₂ := fun p => p.2.secondLeaves) (receipt := fun p => p.2.receipt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)))

/-- **Asymptotic SCITT MMR consistency receipt soundness from collision resistance**: if `H` is
`CollisionResistantForOn` under `setup` on a domain eventually containing all byte-aligned inputs,
`H` and `toBytes` are polynomial-time with polynomially bounded encoded digests, and
`DigestPairInjective (byteHash H d) toBytes` holds for all `d`, then SCITT MMR consistency
receipts satisfy `MMRConsistencySound`. -/
theorem mmrConsistencySound_of_collisionResistantForOn {Param D : Type}
    [DecidableEq D] [Inhabited D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {setup : ℕ → PMF Param} {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {valid : ℕ → Param → List Bool → Bool}
    (hCR : CollisionResistantForOn (Digest := fun _ => D) encParam setup H valid)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    (hpair : ∀ d, DigestPairInjective (byteHash H d) toBytes)
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support,
      ∀ xs : List UInt8, valid n d (encUInt8List xs) = true) :
    MMRConsistencySound encParam encD setup H toBytes :=
  hCR.of_eventually_succProbability_reduction
    (mmrConsistencyEquivocatorToCollisionFinder H toBytes)
    (fun _ hAdv => isPPTOn_mmrConsistencyEquivocatorToCollisionFinder hH hDlen htoBytes hAdv)
    fun adversary _ => hvalid.mono fun n hn =>
      succProbability_mmrConsistencyEquivocationGame_le_collisionGameFor
        setup H toBytes valid hpair adversary n hn

end Cslib.Crypto.Protocols.Transparency
