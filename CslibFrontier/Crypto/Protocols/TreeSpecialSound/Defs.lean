/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Defs

/-!
# Multi-Round Public-Coin Round Specifications and Transcript Trees

Core data types for multi-round public-coin interactive protocols (`RoundSpec`, `AllMsgs`,
`AllChals`) and generic `(k₁, ..., k_μ)` transcript trees (`TranscriptTree`,
`TranscriptTree.AllAccept`), consumed by the recursive without-replacement tree-finder and
presampling coupling in `CslibFrontier/Crypto/Protocols/TreeSpecialSound/Extractor.lean` (step
toward #12979).

## Main definitions

* `Cslib.Crypto.Protocols.TreeSpecialSound.RoundSpec`: specification of one public-coin round
  (prover message type `Msg` and finite nonempty challenge space `Chal` with decidable equality).
* `Cslib.Crypto.Protocols.TreeSpecialSound.AllMsgs`, `.AllChals`: nested prover-message and
  verifier-challenge tuples across a list of protocol rounds.
* `Cslib.Crypto.Protocols.TreeSpecialSound.TranscriptTree`: generic `(k₁, ..., k_μ)` transcript
  tree with pairwise-distinct challenges at each internal node.
* `Cslib.Crypto.Protocols.TreeSpecialSound.TranscriptTree.AllAccept`: predicate asserting that
  every root-to-leaf transcript in a `TranscriptTree` satisfies a verification predicate.

## References

* [T. Attema, S. Fehr, M. Klooß, *Fiat-Shamir Transformation of Multi-Round Interactive
  Proofs*][AFK2022], *J. Cryptol.* 36:36 (2023) open-access extended version of TCC 2022 (LNCS
  13747, pp. 113-142), Section 2.1 (printed/PDF pp. 7-8: Definition 1 on p. 7 and Definition 3 on
  p. 8) and Section 2.2 (printed/PDF pp. 8-10: Definition 6 and Figure 1 on pp. 8-9, and
  Definition 7 on p. 9).
* J. Bootle, A. Cerulli, P. Chaidos, J. Groth, C. Petit, *Efficient Zero-Knowledge Arguments for
  Arithmetic Circuits in the Discrete Log Setting*, EUROCRYPT 2016 (background motivation for tree
  special soundness).
-/

public section

namespace Cslib.Crypto.Protocols.TreeSpecialSound

/-- Specification of one public-coin round: prover message type `Msg` and finite nonempty
challenge space `Chal` with decidable equality. -/
structure RoundSpec where
  /-- Prover message type emitted before the verifier challenge. -/
  Msg : Type
  /-- Verifier challenge type for this round. -/
  Chal : Type
  /-- Finiteness of the round challenge space. -/
  [chalFintype : Fintype Chal]
  /-- Nonemptiness of the round challenge space. -/
  [chalNonempty : Nonempty Chal]
  /-- Decidable equality on challenges (for distinctness and without-replacement scanning). -/
  [chalDecidableEq : DecidableEq Chal]

attribute [instance] RoundSpec.chalFintype RoundSpec.chalNonempty RoundSpec.chalDecidableEq

/-- Tuple of prover messages across a list of protocol rounds. -/
@[expose] def AllMsgs : List RoundSpec → Type
  | [] => PUnit
  | r :: rs => r.Msg × AllMsgs rs

/-- Tuple of verifier challenges across a list of protocol rounds. -/
@[expose] def AllChals : List RoundSpec → Type
  | [] => PUnit
  | r :: rs => r.Chal × AllChals rs

/-- Generic `(k₁, ..., k_μ)` transcript tree whose internal nodes store one prover message and
`k_i` pairwise-distinct challenges, each branching to a subtree for the remaining rounds. -/
inductive TranscriptTree (Resp : Type) : List RoundSpec → List ℕ → Type 1 where
  /-- Leaf storing the final prover response after all rounds. -/
  | leaf (resp : Resp) : TranscriptTree Resp [] []
  /-- Internal round node with `k` pairwise-distinct challenges and child subtrees. -/
  | node {hd : RoundSpec} {tl : List RoundSpec} {k : ℕ} {rest : List ℕ}
      (msg : hd.Msg)
      (chal : Fin k → hd.Chal)
      (inj : Function.Injective chal)
      (children : Fin k → TranscriptTree Resp tl rest) :
      TranscriptTree Resp (hd :: tl) (k :: rest)

/-- Prop-level predicate asserting that every root-to-leaf transcript in `t` satisfies `P`. -/
@[expose] def TranscriptTree.AllAccept {Resp : Type} :
    {rs : List RoundSpec} → {ks : List ℕ} →
      (AllMsgs rs → AllChals rs → Resp → Bool) → TranscriptTree Resp rs ks → Prop
  | _, _, P, .leaf resp => P PUnit.unit PUnit.unit resp = true
  | _, _, P, .node msg chal _ children =>
    ∀ i, (children i).AllAccept (fun ms cs r => P (msg, ms) (chal i, cs) r)

end Cslib.Crypto.Protocols.TreeSpecialSound
