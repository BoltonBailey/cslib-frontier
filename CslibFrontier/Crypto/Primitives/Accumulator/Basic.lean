/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.Int.ZPowMod
public import CslibFrontier.Crypto.Computational.GUOAccumulator
public import CslibFrontier.Crypto.Computational.MerkleTree
public import CslibFrontier.Crypto.Computational.StrongRSA
public import CslibFrontier.Crypto.Game.WitnessSearch
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD

/-!
# Dynamic and universal cryptographic accumulators

This module formalizes **dynamic cryptographic accumulators** ([BenalohDeMare1993],
[CamenischLysyanskaya2002], [BonehBunzFisch2019]) and **universal cryptographic accumulators**
with non-membership witnesses ([LiLiXue2007], [BonehBunzFisch2019], [BonehShoup2023], §10.9),
their dynamic witness-update invariants, canonical `Cslib.Crypto.Game`-based soundness games,
and concrete GUO / RSA and Merkle-tree instantiations.

## Main definitions

* `DynamicAccumulator`, `UniversalAccumulator`: interfaces with `setup`, `eval`, `add`, `delete`,
  `proveMem`, `verifyMem`, `updateMemOnAdd`, `updateMemOnDelete`, and non-membership counterparts.
* `MemForgery`, `DynamicAccumulator.memSoundnessGame`, `UniversalForgery`,
  `UniversalAccumulator.universalSoundnessGame`: canonical `Game` experiments.
* `GUONonMemProof`, `guoAdd`, `guoUpdateMemOnAdd`, `guoUpdateMemOnDelete`, `guoUpdateNonMemOnAdd`,
  `guoUpdateNonMemOnDelete`, `guoUniversalAccumulator`, `GUORootWitness`, `guoExtractRoot`:
  GUO / RSA universal accumulator with set-oblivious dynamic witness updates.
* `MerkleAcc`, `MerkleMemWitness`, `merkleTaggedLeaf`, `merkleDynamicAccumulator`,
  `merkleExtractCollision`: domain-separated Merkle-tree dynamic accumulator.

## Main results

* `UniversalAccumulator.succProbability_memSoundnessGame_le_universalSoundnessGame`: universal
  contradiction-freeness tightly implies membership soundness for non-membership-complete schemes.
* `guoAdd_guoCommit`, `guoVerifySubset_updateMemOnAdd`, `guoVerifySubset_updateMemOnDelete`,
  `guoVerifyNonMem_updateNonMemOnAdd`, `guoVerifyNonMem_updateNonMemOnDelete`,
  `guoUniversalAccumulator_dynamicCorrect`: set-oblivious GUO/RSA dynamic update laws.
* `succProbability_guoUniversalAccumulator_universalSoundnessGame_le`,
  `succProbability_guoUniversalAccumulator_le_strongRSAGame`: concrete Strong-RSA root extraction.
* `merkleDynamicAccumulator_memCorrect`, `merkleDynamicAccumulator_dynamicCorrect`,
  `isCollision_merkleExtractCollision`,
  `succProbability_merkleDynamicAccumulator_memSoundnessGame_le`: Merkle completeness and
  deterministic collision extraction.

## Scope

The concrete reductions in this module are exact algebraic / deterministic game-probability bounds
(`Game.succProbability` in `ℝ≥0`, `Pr[e]` in `ℝ`) holding for arbitrary adversaries; uniform
strict-PPT computational security lives in
`CslibFrontier/Crypto/Computational/GUOAccumulator/Security.lean` and
`CslibFrontier/Crypto/Computational/MerkleTree/Binding.lean`.

## References

* [J. Benaloh, M. de Mare, *One-Way Accumulators: A Decentralized Alternative to Digital
  Signatures*][BenalohDeMare1993].
* [J. Camenisch, A. Lysyanskaya, *Dynamic Accumulators and Application to Efficient Revocation of
  Anonymous Credentials*][CamenischLysyanskaya2002].
* [J. Li, N. Li, R. Xue, *Universal Accumulators with Efficient Nonmembership
  Proofs*][LiLiXue2007].
* [D. Boneh, B. Bünz, B. Fisch, *Batching Techniques for Accumulators with Applications to IOPs
  and Stateless Blockchains*][BonehBunzFisch2019].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §8.9 and §10.9.
-/

public section

namespace Cslib.Crypto.Primitives.Accumulator

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Dynamic and universal accumulator interfaces -/

/-- A dynamic cryptographic accumulator ([BenalohDeMare1993], [CamenischLysyanskaya2002],
[BonehBunzFisch2019]) over public parameter type `Params`, element type `Elem`, digest type `Acc`,
and membership witness type `MemWit`. -/
structure DynamicAccumulator (Params Elem Acc MemWit : Type) where
  /-- Probabilistic setup producing public parameters. -/
  setup : PMF Params
  /-- Deterministically accumulate a finite set `S` into a digest. -/
  eval : Params → Finset Elem → Acc
  /-- Dynamically add `y` to the accumulator for `S` with current digest `acc`. -/
  add : Params → Finset Elem → Acc → Elem → Acc
  /-- Dynamically delete `y` from the accumulator for `S` with current digest `acc`. -/
  delete : Params → Finset Elem → Acc → Elem → Acc
  /-- Compute a membership witness for `x` in `S`. -/
  proveMem : Params → Finset Elem → Elem → MemWit
  /-- Publicly verify a membership witness `w` for `x` against digest `acc`. -/
  verifyMem : Params → Acc → Elem → MemWit → Bool
  /-- Update a membership witness `w` for `x` after adding `y` to `S`. -/
  updateMemOnAdd : Params → Finset Elem → Acc → MemWit → Elem → Elem → MemWit
  /-- Update a membership witness `w` for `x` after deleting `y` from `S` (producing `acc'`). -/
  updateMemOnDelete : Params → Finset Elem → Acc → Acc → MemWit → Elem → Elem → MemWit

/-- A universal dynamic cryptographic accumulator ([LiLiXue2007], [BonehBunzFisch2019]) extending
`DynamicAccumulator` with non-membership witnesses `NonMemWit` and their dynamic updates. -/
structure UniversalAccumulator (Params Elem Acc MemWit NonMemWit : Type)
    extends DynamicAccumulator Params Elem Acc MemWit where
  /-- Compute a non-membership witness for `x ∉ S`. -/
  proveNonMem : Params → Finset Elem → Elem → NonMemWit
  /-- Publicly verify a non-membership witness `w` for `x` against digest `acc`. -/
  verifyNonMem : Params → Acc → Elem → NonMemWit → Bool
  /-- Update a non-membership witness `w` for `x` after adding `y` to `S`. -/
  updateNonMemOnAdd : Params → Finset Elem → Acc → NonMemWit → Elem → Elem → NonMemWit
  /-- Update a non-membership witness `w` for `x` after deleting `y` from `S` (producing `acc'`). -/
  updateNonMemOnDelete :
    Params → Finset Elem → Acc → Acc → NonMemWit → Elem → Elem → NonMemWit

namespace DynamicAccumulator

variable {Params Elem Acc MemWit : Type} (A : DynamicAccumulator Params Elem Acc MemWit)

/-- Membership correctness on parameters satisfying `ValidP` and sets of elements satisfying
`ValidE`: every honest membership witness for `x ∈ S` verifies against `eval pp S`. -/
@[expose] def MemCorrectOn (ValidP : Params → Prop) (ValidE : Elem → Prop) : Prop :=
  ∀ pp, ValidP pp → ∀ S : Finset Elem, (∀ z ∈ S, ValidE z) → ∀ x ∈ S,
    A.verifyMem pp (A.eval pp S) x (A.proveMem pp S x) = true

/-- Dynamic addition evaluation correctness: `add pp S (eval pp S) y = eval pp (insert y S)` for
`y ∉ S`. -/
@[expose] def AddEvalCorrectOn [DecidableEq Elem] (ValidP : Params → Prop)
    (ValidE : Elem → Prop) : Prop :=
  ∀ pp, ValidP pp → ∀ S : Finset Elem, (∀ z ∈ S, ValidE z) → ∀ y, ValidE y → y ∉ S →
    A.add pp S (A.eval pp S) y = A.eval pp (insert y S)

/-- Dynamic deletion evaluation correctness: `delete pp S (eval pp S) y = eval pp (S.erase y)` for
`y ∈ S`. -/
@[expose] def DeleteEvalCorrectOn [DecidableEq Elem] (ValidP : Params → Prop)
    (ValidE : Elem → Prop) : Prop :=
  ∀ pp, ValidP pp → ∀ S : Finset Elem, (∀ z ∈ S, ValidE z) → ∀ y ∈ S,
    A.delete pp S (A.eval pp S) y = A.eval pp (S.erase y)

/-- Dynamic membership witness update on addition: any verifying witness `w` for `x ∈ S` against
`eval pp S` updates via `updateMemOnAdd` to a verifying witness for `x` against
`add pp S (eval pp S) y`. -/
@[expose] def UpdateMemOnAddCorrectOn (ValidP : Params → Prop) (ValidE : Elem → Prop) : Prop :=
  ∀ pp, ValidP pp → ∀ S : Finset Elem, (∀ z ∈ S, ValidE z) →
    ∀ y, ValidE y → y ∉ S → ∀ x ∈ S, ∀ w,
      A.verifyMem pp (A.eval pp S) x w = true →
      A.verifyMem pp (A.add pp S (A.eval pp S) y) x
        (A.updateMemOnAdd pp S (A.eval pp S) w x y) = true

/-- Dynamic membership witness update on deletion: any verifying witness `w` for `x ∈ S.erase y`
against `eval pp S` updates via `updateMemOnDelete` to a verifying witness for `x` against
`delete pp S (eval pp S) y`. -/
@[expose] def UpdateMemOnDeleteCorrectOn [DecidableEq Elem] (ValidP : Params → Prop)
    (ValidE : Elem → Prop) : Prop :=
  ∀ pp, ValidP pp → ∀ S : Finset Elem, (∀ z ∈ S, ValidE z) →
    ∀ y ∈ S, ∀ x ∈ S.erase y, ∀ w,
      A.verifyMem pp (A.eval pp S) x w = true →
      A.verifyMem pp (A.delete pp S (A.eval pp S) y) x
        (A.updateMemOnDelete pp S (A.eval pp S) (A.delete pp S (A.eval pp S) y) w x y) = true

end DynamicAccumulator

namespace UniversalAccumulator

variable {Params Elem Acc MemWit NonMemWit : Type}
  (A : UniversalAccumulator Params Elem Acc MemWit NonMemWit)

/-- Non-membership correctness on parameters satisfying `ValidP` and sets/elements satisfying
`ValidE`: every honest non-membership witness for `x ∉ S` verifies against `eval pp S`. -/
@[expose] def NonMemCorrectOn (ValidP : Params → Prop) (ValidE : Elem → Prop) : Prop :=
  ∀ pp, ValidP pp → ∀ S : Finset Elem, (∀ z ∈ S, ValidE z) → ∀ x, ValidE x → x ∉ S →
    A.verifyNonMem pp (A.eval pp S) x (A.proveNonMem pp S x) = true

/-- Dynamic non-membership witness update on addition: any verifying non-membership witness `w` for
`x ∉ insert y S` against `eval pp S` updates via `updateNonMemOnAdd` to verify against
`add pp S (eval pp S) y`. -/
@[expose] def UpdateNonMemOnAddCorrectOn [DecidableEq Elem] (ValidP : Params → Prop)
    (ValidE : Elem → Prop) : Prop :=
  ∀ pp, ValidP pp → ∀ S : Finset Elem, (∀ z ∈ S, ValidE z) →
    ∀ y, ValidE y → y ∉ S → ∀ x, ValidE x → x ∉ insert y S → ∀ w,
      A.verifyNonMem pp (A.eval pp S) x w = true →
      A.verifyNonMem pp (A.add pp S (A.eval pp S) y) x
        (A.updateNonMemOnAdd pp S (A.eval pp S) w x y) = true

/-- Dynamic non-membership witness update on deletion: any verifying non-membership witness `w` for
`x ∉ S` against `eval pp S` updates via `updateNonMemOnDelete` to verify against
`delete pp S (eval pp S) y`. -/
@[expose] def UpdateNonMemOnDeleteCorrectOn (ValidP : Params → Prop)
    (ValidE : Elem → Prop) : Prop :=
  ∀ pp, ValidP pp → ∀ S : Finset Elem, (∀ z ∈ S, ValidE z) →
    ∀ y ∈ S, ∀ x, ValidE x → x ∉ S → ∀ w,
      A.verifyNonMem pp (A.eval pp S) x w = true →
      A.verifyNonMem pp (A.delete pp S (A.eval pp S) y) x
        (A.updateNonMemOnDelete pp S (A.eval pp S) (A.delete pp S (A.eval pp S) y) w x y) = true

end UniversalAccumulator

/-! ### Canonical security games and generic reductions -/

/-- Candidate membership forgery output by an adversary in `DynamicAccumulator.memSoundnessGame`:
a finite set `set`, a non-member `element ∉ set`, and a claimed membership `witness`. -/
@[ext] structure MemForgery (Elem MemWit : Type) where
  /-- Accumulated finite set `S`. -/
  set : Finset Elem
  /-- Claimed non-member element `x`. -/
  element : Elem
  /-- Forged membership witness `w` for `x` against `eval pp S`. -/
  witness : MemWit

/-- Candidate contradiction output by an adversary in `UniversalAccumulator.universalSoundnessGame`:
an accumulator digest `acc`, an element `element`, and simultaneous membership and non-membership
witnesses `memWitness` and `nonMemWitness`. -/
@[ext] structure UniversalForgery (Elem Acc MemWit NonMemWit : Type) where
  /-- Target accumulator digest `acc`. -/
  acc : Acc
  /-- Target element `x`. -/
  element : Elem
  /-- Claimed membership witness for `x` against `acc`. -/
  memWitness : MemWit
  /-- Claimed non-membership witness for `x` against `acc`. -/
  nonMemWitness : NonMemWit

namespace DynamicAccumulator

variable {Params Elem Acc MemWit : Type} (A : DynamicAccumulator Params Elem Acc MemWit)

/-- Proposition that `f` is a valid membership forgery for `A` under public parameters `pp`:
`f.element ∉ f.set` and `f.witness` passes `verifyMem` against `eval pp f.set`. -/
@[expose] def IsMemForgery (pp : Params) (f : MemForgery Elem MemWit) : Prop :=
  f.element ∉ f.set ∧ A.verifyMem pp (A.eval pp f.set) f.element f.witness = true

instance [DecidableEq Elem] (pp : Params) (f : MemForgery Elem MemWit) :
    Decidable (A.IsMemForgery pp f) :=
  inferInstanceAs
    (Decidable (f.element ∉ f.set ∧ A.verifyMem pp (A.eval pp f.set) f.element f.witness = true))

/-- Computable Boolean check for `IsMemForgery`. -/
@[expose] def isMemForgery [DecidableEq Elem] (pp : Params) (f : MemForgery Elem MemWit) : Bool :=
  decide (A.IsMemForgery pp f)

/-- `isMemForgery` accepts iff `IsMemForgery` holds. -/
@[simp, scoped grind =]
theorem isMemForgery_eq_true_iff [DecidableEq Elem] (pp : Params) (f : MemForgery Elem MemWit) :
    A.isMemForgery pp f = true ↔ A.IsMemForgery pp f :=
  decide_eq_true_iff

/-- **Membership collision-freeness / soundness game**: draw public parameters `pp ← A.setup`,
run `adversary pp` to obtain `(S, x, w)`, and accept iff `x ∉ S` and `verifyMem pp (eval pp S) x w`
returns `true`. -/
@[expose] noncomputable def memSoundnessGame [DecidableEq Elem]
    (adversary : Params → ProbComp (MemForgery Elem MemWit)) : Game :=
  Game.witnessSearch A.setup id A.isMemForgery adversary

/-- Perfect membership soundness on `A.setup.support`: no valid membership forgery exists for any
supported parameter `pp`. -/
@[expose] def PerfectMemSound : Prop :=
  ∀ pp ∈ A.setup.support, ∀ f : MemForgery Elem MemWit, ¬ A.IsMemForgery pp f

/-- Perfect membership soundness forces zero success probability in `memSoundnessGame` against
every (even unbounded) adversary. -/
theorem succProbability_memSoundnessGame_eq_zero [DecidableEq Elem]
    {A : DynamicAccumulator Params Elem Acc MemWit} (hsound : A.PerfectMemSound)
    (adversary : Params → ProbComp (MemForgery Elem MemWit)) :
    Game.succProbability (A.memSoundnessGame adversary) = 0 :=
  Game.succProbability_witnessSearch_eq_zero
    (fun pp hpp f => Bool.eq_false_iff.mpr fun ht =>
      hsound pp hpp f ((A.isMemForgery_eq_true_iff pp f).mp ht))
    adversary

/-- Concrete membership-soundness reduction via a deterministic extractor `extract`. -/
theorem succProbability_memSoundnessGame_le [DecidableEq Elem] {Witness : Type}
    (Hard : Params → Witness → Bool) (extract : Params → MemForgery Elem MemWit → Witness)
    (hextract : ∀ pp ∈ A.setup.support, ∀ f, A.IsMemForgery pp f → Hard pp (extract pp f) = true)
    (adversary : Params → ProbComp (MemForgery Elem MemWit)) :
    Game.succProbability (A.memSoundnessGame adversary) ≤
      Game.succProbability
        (Game.witnessSearch A.setup id Hard (fun pp => extract pp <$> adversary pp)) :=
  Game.succProbability_witnessSearch_le extract
    (fun pp hpp f hf => hextract pp hpp f ((A.isMemForgery_eq_true_iff pp f).mp hf)) adversary

end DynamicAccumulator

namespace UniversalAccumulator

variable {Params Elem Acc MemWit NonMemWit : Type}
  (A : UniversalAccumulator Params Elem Acc MemWit NonMemWit)

/-- Proposition that `f` is a valid universal contradiction forgery for `A` under `pp`: both
`verifyMem` and `verifyNonMem` accept for the same `(f.acc, f.element)`. -/
@[expose] def IsUniversalForgery (pp : Params)
    (f : UniversalForgery Elem Acc MemWit NonMemWit) : Prop :=
  A.verifyMem pp f.acc f.element f.memWitness = true ∧
    A.verifyNonMem pp f.acc f.element f.nonMemWitness = true

instance (pp : Params) (f : UniversalForgery Elem Acc MemWit NonMemWit) :
    Decidable (A.IsUniversalForgery pp f) :=
  inferInstanceAs
    (Decidable (A.verifyMem pp f.acc f.element f.memWitness = true ∧
      A.verifyNonMem pp f.acc f.element f.nonMemWitness = true))

/-- Computable Boolean check for `IsUniversalForgery`. -/
@[expose] def isUniversalForgery (pp : Params)
    (f : UniversalForgery Elem Acc MemWit NonMemWit) : Bool :=
  A.verifyMem pp f.acc f.element f.memWitness && A.verifyNonMem pp f.acc f.element f.nonMemWitness

/-- `isUniversalForgery` accepts iff `IsUniversalForgery` holds. -/
@[simp, scoped grind =]
theorem isUniversalForgery_eq_true_iff (pp : Params)
    (f : UniversalForgery Elem Acc MemWit NonMemWit) :
    A.isUniversalForgery pp f = true ↔ A.IsUniversalForgery pp f := by
  simp [isUniversalForgery, IsUniversalForgery]

/-- **Universal contradiction-freeness game**: draw public parameters `pp ← A.setup`, run
`adversary pp` to obtain `(acc, x, w_mem, w_nonmem)`, and accept iff both `verifyMem` and
`verifyNonMem` accept simultaneously. -/
@[expose] noncomputable def universalSoundnessGame
    (adversary : Params → ProbComp (UniversalForgery Elem Acc MemWit NonMemWit)) : Game :=
  Game.witnessSearch A.setup id A.isUniversalForgery adversary

/-- Perfect universal soundness on `A.setup.support`: no accumulator digest and element admit both
an accepting membership witness and an accepting non-membership witness. -/
@[expose] def PerfectUniversalSound : Prop :=
  ∀ pp ∈ A.setup.support, ∀ f : UniversalForgery Elem Acc MemWit NonMemWit,
    ¬ A.IsUniversalForgery pp f

/-- Perfect universal soundness forces zero success probability in `universalSoundnessGame` against
every (even unbounded) adversary. -/
theorem succProbability_universalSoundnessGame_eq_zero
    {A : UniversalAccumulator Params Elem Acc MemWit NonMemWit} (hsound : A.PerfectUniversalSound)
    (adversary : Params → ProbComp (UniversalForgery Elem Acc MemWit NonMemWit)) :
    Game.succProbability (A.universalSoundnessGame adversary) = 0 :=
  Game.succProbability_witnessSearch_eq_zero
    (fun pp hpp f => Bool.eq_false_iff.mpr fun ht =>
      hsound pp hpp f ((A.isUniversalForgery_eq_true_iff pp f).mp ht))
    adversary

/-- Concrete universal-soundness reduction via a deterministic extractor `extract`. -/
theorem succProbability_universalSoundnessGame_le {Witness : Type}
    (Hard : Params → Witness → Bool)
    (extract : Params → UniversalForgery Elem Acc MemWit NonMemWit → Witness)
    (hextract : ∀ pp ∈ A.setup.support, ∀ f,
      A.IsUniversalForgery pp f → Hard pp (extract pp f) = true)
    (adversary : Params → ProbComp (UniversalForgery Elem Acc MemWit NonMemWit)) :
    Game.succProbability (A.universalSoundnessGame adversary) ≤
      Game.succProbability
        (Game.witnessSearch A.setup id Hard (fun pp => extract pp <$> adversary pp)) :=
  Game.succProbability_witnessSearch_le extract
    (fun pp hpp f hf => hextract pp hpp f ((A.isUniversalForgery_eq_true_iff pp f).mp hf)) adversary

/-- Deterministic lift from a membership forgery `(S, x, w)` to a universal contradiction forgery
`(eval pp S, x, w, proveNonMem pp S x)`. -/
@[expose] def memToUniversalForgery (pp : Params) (f : MemForgery Elem MemWit) :
    UniversalForgery Elem Acc MemWit NonMemWit where
  acc := A.eval pp f.set
  element := f.element
  memWitness := f.witness
  nonMemWitness := A.proveNonMem pp f.set f.element

/-- **Universal soundness implies membership soundness**: whenever `A` is non-membership-complete
on `A.setup.support`, any adversary's `memSoundnessGame` success probability is bounded by the
lifted adversary's `universalSoundnessGame` success probability. -/
theorem succProbability_memSoundnessGame_le_universalSoundnessGame [DecidableEq Elem]
    (hnon : A.NonMemCorrectOn (fun pp => pp ∈ A.setup.support) (fun _ => True))
    (adversary : Params → ProbComp (MemForgery Elem MemWit)) :
    Game.succProbability (A.toDynamicAccumulator.memSoundnessGame adversary) ≤
      Game.succProbability
        (A.universalSoundnessGame (fun pp => A.memToUniversalForgery pp <$> adversary pp)) :=
  A.toDynamicAccumulator.succProbability_memSoundnessGame_le
    A.isUniversalForgery A.memToUniversalForgery
    (fun pp hpp f ⟨hnotmem, hmem⟩ =>
      (A.isUniversalForgery_eq_true_iff pp _).mpr
        ⟨hmem, hnon pp hpp f.set (fun _ _ => trivial) f.element trivial hnotmem⟩)
    adversary

end UniversalAccumulator

/-! ### GUO / RSA universal accumulator instantiation -/

section GUO

/-- Structured non-membership proof `(b, γ)` for the GUO / RSA universal accumulator
([BonehShoup2023], §10.9; [LiLiXue2007]). -/
@[ext] structure GUONonMemProof where
  /-- Group element `b = g ^ β mod N`. -/
  witness : ℕ
  /-- Integer Bézout coefficient `γ` satisfying `b ^ H(x) * c ^ γ ≡ g [MOD N]`. -/
  coeff : ℤ

/-- Root-exponent witness extracted from a universal contradiction in the GUO accumulator. -/
@[ext] structure GUORootWitness where
  /-- Extracted `exponent`-th root of `base` modulo `modulus`. -/
  root : ℕ
  /-- Non-unit exponent `H(x)`. -/
  exponent : ℕ

/-- Set-oblivious dynamic addition in the GUO / RSA accumulator: `c' = c ^ H(y) mod N`
([BonehShoup2023], §10.9, p. 421). -/
@[expose] def guoAdd {Elem : Type} (p : GUOParams) (H : Elem → ℕ) (acc : ℕ) (y : Elem) : ℕ :=
  powMod p.modulus acc (H y)

/-- Set-oblivious membership witness update on addition in the GUO / RSA accumulator:
`w' = w ^ H(y) mod N` ([CamenischLysyanskaya2002], [BonehShoup2023], §10.9). -/
@[expose] def guoUpdateMemOnAdd {Elem : Type} (p : GUOParams) (H : Elem → ℕ)
    (w : ℕ) (y : Elem) : ℕ :=
  powMod p.modulus w (H y)

/-- Set-oblivious membership witness update on deletion in the GUO / RSA accumulator via Shamir's
trick `commonRoot` ([CamenischLysyanskaya2002]): given old witness `w` for `x` and updated
accumulator `acc'` after deleting `y`, returns `commonRoot N (H x) (H y) w acc'`. -/
@[expose] def guoUpdateMemOnDelete {Elem : Type} (p : GUOParams) (H : Elem → ℕ)
    (acc' w : ℕ) (x y : Elem) : ℕ :=
  commonRoot p.modulus (H x) (H y) w acc'

/-- Set-oblivious non-membership witness update on addition in the GUO / RSA accumulator
([LiLiXue2007]): for `u * H(x) + v * H(y) = 1`, updates `(b, γ)` to
`(b * c ^ (γ * u) mod N, γ * v)`. -/
@[expose] def guoUpdateNonMemOnAdd {Elem : Type} (p : GUOParams) (H : Elem → ℕ)
    (acc : ℕ) (w : GUONonMemProof) (x y : Elem) : GUONonMemProof where
  witness := w.witness * zpowMod p.modulus acc (w.coeff * Int.gcdA (H x) (H y)) % p.modulus
  coeff := w.coeff * Int.gcdB (H x) (H y)

/-- Set-oblivious non-membership witness update on deletion in the GUO / RSA accumulator
([LiLiXue2007]): updates `(b, γ)` to `(b, γ * H(y))`. -/
@[expose] def guoUpdateNonMemOnDelete {Elem : Type} (H : Elem → ℕ)
    (w : GUONonMemProof) (y : Elem) : GUONonMemProof where
  witness := w.witness
  coeff := w.coeff * (H y : ℤ)

/-- Dynamic addition on `guoCommit` equals `guoCommit` on `insert y S` when `y ∉ S`. -/
theorem guoAdd_guoCommit {Elem : Type} [DecidableEq Elem] (p : GUOParams) (H : Elem → ℕ)
    {S : Finset Elem} {y : Elem} (hy : y ∉ S) :
    guoAdd p H (guoCommit p.modulus p.base H S) y = guoCommit p.modulus p.base H (insert y S) :=
  (guoCommit_insert p.modulus p.base H hy).symm

/-- Removing `y ∈ S` gives `guoCommit (S.erase y)` whose `H y`-th power modulo `N` recovers
`guoCommit S`. -/
theorem powMod_guoCommit_erase {Elem : Type} [DecidableEq Elem] (p : GUOParams) (H : Elem → ℕ)
    {S : Finset Elem} {y : Elem} (hy : y ∈ S) :
    powMod p.modulus (guoCommit p.modulus p.base H (S.erase y)) (H y) =
      guoCommit p.modulus p.base H S := by
  have h := guoCommit_insert p.modulus p.base H (S := S.erase y) (Finset.notMem_erase y S)
  rw [Finset.insert_erase hy] at h
  exact h.symm

/-- **Set-oblivious GUO membership witness update on addition**: if `w` verifies for `x` against
`acc`, then `guoUpdateMemOnAdd p H w y` verifies for `x` against `guoAdd p H acc y`. -/
theorem guoVerifySubset_updateMemOnAdd {Elem : Type} (p : GUOParams) (H : Elem → ℕ)
    {acc w : ℕ} {x y : Elem} (hver : guoVerifySubset p.modulus acc (H x) w = true) :
    guoVerifySubset p.modulus (guoAdd p H acc y) (H x) (guoUpdateMemOnAdd p H w y) = true := by
  simp only [guoVerifySubset, beq_iff_eq] at hver ⊢
  rw [guoUpdateMemOnAdd, guoAdd, powMod_powMod, mul_comm, ← powMod_powMod, hver]

/-- **Set-oblivious GUO membership witness update on deletion** ([CamenischLysyanskaya2002]):
if `acc' < N`, `w` verifies for `x` against `acc`, `acc' ^ H(y) ≡ acc [MOD N]`,
`w` is a unit modulo `N`, and `Nat.Coprime (H x) (H y)`, then `guoUpdateMemOnDelete p H acc' w x y`
verifies for `x` against `acc'`. -/
theorem guoVerifySubset_updateMemOnDelete {Elem : Type} {p : GUOParams} {H : Elem → ℕ}
    {acc acc' w : ℕ} {x y : Elem} (hacc' : acc' < p.modulus)
    (hw : Nat.Coprime w p.modulus) (hcop : Nat.Coprime (H x) (H y))
    (hver : guoVerifySubset p.modulus acc (H x) w = true)
    (hdel : powMod p.modulus acc' (H y) = acc) :
    guoVerifySubset p.modulus acc' (H x) (guoUpdateMemOnDelete p H acc' w x y) = true := by
  have hN : 0 < p.modulus := Nat.zero_lt_of_lt hacc'
  simp only [guoVerifySubset, beq_iff_eq] at hver ⊢
  have hmod : w ^ H x ≡ acc' ^ H y [MOD p.modulus] := by
    rw [Nat.ModEq, ← powMod_of_ne_zero hN.ne', ← powMod_of_ne_zero hN.ne', hver, hdel]
  have hcr := commonRoot_pow_modEq_right hN hcop hw hmod
  rw [guoUpdateMemOnDelete, powMod_of_ne_zero hN.ne']
  exact Eq.trans hcr (Nat.mod_eq_of_lt hacc')

/-- Signed unit-power reduction to natural-number powers. -/
private theorem zpow_unit_of_lt_zero {G : Type*} [Group G] (u : G) {γ : ℤ} (hγ : γ < 0) :
    u ^ γ = (u ^ γ.natAbs)⁻¹ := by
  have hneg : γ = -(γ.natAbs : ℤ) := by omega
  conv_lhs => rw [hneg]
  rw [zpow_neg, zpow_natCast]

private theorem zpow_unit_of_not_lt_zero {G : Type*} [Group G] (u : G) {γ : ℤ} (hγ : ¬ γ < 0) :
    u ^ γ = u ^ γ.natAbs := by
  have hpos : γ = (γ.natAbs : ℤ) := by omega
  conv_lhs => rw [hpos]
  rw [zpow_natCast]

/-- Characterization of `guoVerifyNonMem` in `ZMod N` for `0 < N`. -/
private theorem guoVerifyNonMem_eq_true_iff_zmod {N g c h b : ℕ} {γ : ℤ} (hN : 0 < N) :
    guoVerifyNonMem N g c h b γ = true ↔
      ∃ hc : Nat.Coprime c N,
        (b : ZMod N) ^ h * ((ZMod.unitOfCoprime c hc ^ γ : (ZMod N)ˣ) : ZMod N) = (g : ZMod N) := by
  by_cases hγ : γ < 0
  · simp only [guoVerifyNonMem, ite_eq_left hγ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨hc, hbr⟩
      refine ⟨hc, ?_⟩
      set u := ZMod.unitOfCoprime c hc
      have hcast : (b : ZMod N) ^ h = (g : ZMod N) * (u : ZMod N) ^ γ.natAbs := by
        simpa [natCast_powMod hN.ne', ZMod.natCast_mod, u, ZMod.coe_unitOfCoprime] using
          congrArg (Nat.cast : ℕ → ZMod N) hbr
      rw [hcast, zpow_unit_of_lt_zero u hγ, mul_assoc, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    · rintro ⟨hc, heq⟩
      refine ⟨hc, ?_⟩
      set u := ZMod.unitOfCoprime c hc
      have hcast : (b : ZMod N) ^ h = (g : ZMod N) * (u : ZMod N) ^ γ.natAbs := by
        have h1 := congrArg (· * ((u ^ γ.natAbs : (ZMod N)ˣ) : ZMod N)) heq
        rw [zpow_unit_of_lt_zero u hγ, mul_assoc, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, mul_one, Units.val_pow_eq_pow_val] at h1
        exact h1
      rw [powMod_of_ne_zero hN.ne', ← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow,
        Nat.cast_mul, natCast_powMod hN.ne']
      simpa [u, ZMod.coe_unitOfCoprime] using hcast
  · simp only [guoVerifyNonMem, ite_eq_right hγ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨hc, hbr⟩
      refine ⟨hc, ?_⟩
      set u := ZMod.unitOfCoprime c hc
      have hcast : (b : ZMod N) ^ h * (u : ZMod N) ^ γ.natAbs = (g : ZMod N) := by
        simpa [natCast_powMod hN.ne', ZMod.natCast_mod, u, ZMod.coe_unitOfCoprime] using
          congrArg (Nat.cast : ℕ → ZMod N) hbr
      rwa [zpow_unit_of_not_lt_zero u hγ, Units.val_pow_eq_pow_val]
    · rintro ⟨hc, heq⟩
      refine ⟨hc, ?_⟩
      set u := ZMod.unitOfCoprime c hc
      rw [zpow_unit_of_not_lt_zero u hγ, Units.val_pow_eq_pow_val] at heq
      rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, natCast_powMod hN.ne',
        natCast_powMod hN.ne']
      simpa [u, ZMod.coe_unitOfCoprime] using heq

private theorem guoVerifyNonMem_zero_iff {g c h b : ℕ} {γ : ℤ} :
    guoVerifyNonMem 0 g c h b γ = true ↔ c = 1 ∧ g = 1 := by
  simp only [guoVerifyNonMem, powMod, Bool.and_eq_true, decide_eq_true_eq, Nat.coprime_zero_right]
  split_ifs
  · simp [eq_comm (a := (1 : ℕ))]
  · simp [eq_comm (a := (1 : ℕ))]

/-- **Set-oblivious GUO non-membership witness update on addition** ([LiLiXue2007]):
if `w` verifies non-membership of `x` against `acc`, and `Nat.Coprime (H x) (H y)`, then
`guoUpdateNonMemOnAdd p H acc w x y` verifies non-membership of `x` against `guoAdd p H acc y`. -/
theorem guoVerifyNonMem_updateNonMemOnAdd {Elem : Type} {p : GUOParams} {H : Elem → ℕ}
    {acc : ℕ} {w : GUONonMemProof} {x y : Elem}
    (hcop : Nat.Coprime (H x) (H y))
    (hver : guoVerifyNonMem p.modulus p.base acc (H x) w.witness w.coeff = true) :
    guoVerifyNonMem p.modulus p.base (guoAdd p H acc y) (H x)
      (guoUpdateNonMemOnAdd p H acc w x y).witness
      (guoUpdateNonMemOnAdd p H acc w x y).coeff = true := by
  rcases Nat.eq_zero_or_pos p.modulus with hN0 | hN
  · rw [hN0, guoVerifyNonMem_zero_iff] at hver ⊢
    exact ⟨by simp [guoAdd, hN0, powMod], hver.2⟩
  obtain ⟨hc, heq⟩ := (guoVerifyNonMem_eq_true_iff_zmod hN).mp hver
  rw [guoVerifyNonMem_eq_true_iff_zmod hN]
  have hc' : Nat.Coprime (guoAdd p H acc y) p.modulus := coprime_powMod hc (H y)
  refine ⟨hc', ?_⟩
  set u := ZMod.unitOfCoprime acc hc
  have hu' : ZMod.unitOfCoprime (guoAdd p H acc y) hc' = u ^ H y := Units.ext <| by
    rw [ZMod.coe_unitOfCoprime, guoAdd, natCast_powMod hN.ne', Units.val_pow_eq_pow_val,
      ZMod.coe_unitOfCoprime]
  have hbez : (H x : ℤ) * Int.gcdA (H x) (H y) + (H y : ℤ) * Int.gcdB (H x) (H y) = 1 := by
    have hg := Int.gcd_eq_gcd_ab (H x : ℤ) (H y : ℤ)
    have h1 : (H x : ℤ).gcd (H y : ℤ) = 1 := hcop
    rw [h1, Nat.cast_one] at hg
    exact hg.symm
  have hexp : u ^ ((w.coeff * Int.gcdA (H x) (H y)) * (H x : ℤ)) *
      (u ^ H y) ^ (w.coeff * Int.gcdB (H x) (H y)) = u ^ w.coeff := by
    rw [← zpow_natCast u (H y), ← zpow_mul, ← zpow_add]
    congr 1
    calc (w.coeff * Int.gcdA (H x) (H y)) * (H x : ℤ) +
          (H y : ℤ) * (w.coeff * Int.gcdB (H x) (H y))
        = w.coeff * ((H x : ℤ) * Int.gcdA (H x) (H y) + (H y : ℤ) * Int.gcdB (H x) (H y)) := by
            ring
      _ = w.coeff := by rw [hbez, mul_one]
  dsimp only [guoUpdateNonMemOnAdd]
  rw [ZMod.natCast_mod, Nat.cast_mul, natCast_zpowMod hc, mul_pow, hu', mul_assoc,
    ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← Units.val_mul, hexp]
  exact heq

/-- **Set-oblivious GUO non-membership witness update on deletion** ([LiLiXue2007]):
if `w` verifies non-membership of `x` against `acc`, `acc'` is a unit modulo `N`, and
`acc' ^ H(y) ≡ acc [MOD N]`, then `guoUpdateNonMemOnDelete H w y` verifies non-membership of `x`
against `acc'`. -/
theorem guoVerifyNonMem_updateNonMemOnDelete {Elem : Type} {p : GUOParams} {H : Elem → ℕ}
    {acc acc' : ℕ} {w : GUONonMemProof} {x y : Elem}
    (hc' : Nat.Coprime acc' p.modulus)
    (hver : guoVerifyNonMem p.modulus p.base acc (H x) w.witness w.coeff = true)
    (hdel : powMod p.modulus acc' (H y) = acc) :
    guoVerifyNonMem p.modulus p.base acc' (H x)
      (guoUpdateNonMemOnDelete H w y).witness
      (guoUpdateNonMemOnDelete H w y).coeff = true := by
  rcases Nat.eq_zero_or_pos p.modulus with hN0 | hN
  · rw [hN0, guoVerifyNonMem_zero_iff] at hver ⊢
    exact ⟨(Nat.coprime_zero_right _).mp (hN0 ▸ hc'), hver.2⟩
  obtain ⟨hc, heq⟩ := (guoVerifyNonMem_eq_true_iff_zmod hN).mp hver
  rw [guoVerifyNonMem_eq_true_iff_zmod hN]
  refine ⟨hc', ?_⟩
  have hu : ZMod.unitOfCoprime acc hc = ZMod.unitOfCoprime acc' hc' ^ H y := Units.ext <| by
    rw [ZMod.coe_unitOfCoprime, ← hdel, natCast_powMod hN.ne', Units.val_pow_eq_pow_val,
      ZMod.coe_unitOfCoprime]
  dsimp only [guoUpdateNonMemOnDelete]
  rw [mul_comm w.coeff (H y : ℤ), zpow_mul, zpow_natCast, ← hu]
  exact heq

/-- The GUO / RSA universal accumulator ([BonehShoup2023], §10.9; [CamenischLysyanskaya2002];
[LiLiXue2007]) packaged as a `UniversalAccumulator`. Addition and all four witness-update maps
(`add`, `updateMemOnAdd`, `updateMemOnDelete`, `updateNonMemOnAdd`, `updateNonMemOnDelete`) are
set-oblivious and use only the digest / witnesses; `delete` computes the new digest on `S.erase y`
without requiring the RSA totient trapdoor. -/
@[expose] def guoUniversalAccumulator {Elem : Type} [DecidableEq Elem]
    (setup : PMF GUOParams) (H : Elem → ℕ) :
    UniversalAccumulator GUOParams Elem ℕ ℕ GUONonMemProof where
  setup := setup
  eval p S := guoCommit p.modulus p.base H S
  add p _ acc y := guoAdd p H acc y
  delete p S _ y := guoCommit p.modulus p.base H (S.erase y)
  proveMem p S x := guoSubsetWitness p.modulus p.base H S {x}
  verifyMem p acc x w := guoVerifySubset p.modulus acc (H x) w
  updateMemOnAdd p _ _ w _ y := guoUpdateMemOnAdd p H w y
  updateMemOnDelete p _ _ acc' w x y := guoUpdateMemOnDelete p H acc' w x y
  proveNonMem p S x :=
    { witness := guoNonMemWitness p.modulus p.base (H x) (guoExponent H S)
      coeff := -(guoNonMemCoeff (H x) (guoExponent H S) : ℤ) }
  verifyNonMem p acc x w := guoVerifyNonMem p.modulus p.base acc (H x) w.witness w.coeff
  updateNonMemOnAdd p _ acc w x y := guoUpdateNonMemOnAdd p H acc w x y
  updateNonMemOnDelete _ _ _ _ w _ y := guoUpdateNonMemOnDelete H w y

/-- The setup distribution of `guoUniversalAccumulator setup H` is `setup`. -/
@[simp, scoped grind =]
theorem guoUniversalAccumulator_setup {Elem : Type} [DecidableEq Elem]
    (setup : PMF GUOParams) (H : Elem → ℕ) :
    (guoUniversalAccumulator setup H).setup = setup := rfl

/-- **Dynamic universal correctness of `guoUniversalAccumulator`**: under prime-valued injective
`H` and unit base `Nat.Coprime p.base p.modulus`, membership/non-membership proving, dynamic
add/delete evaluation, and all four set-oblivious witness updates satisfy their invariants. -/
theorem guoUniversalAccumulator_dynamicCorrect {Elem : Type} [DecidableEq Elem]
    (setup : PMF GUOParams) {H : Elem → ℕ} (hHinj : Function.Injective H) :
    let validP := fun p : GUOParams => Nat.Coprime p.base p.modulus
    let validE := fun x : Elem => (H x).Prime
    (guoUniversalAccumulator setup H).toDynamicAccumulator.MemCorrectOn validP validE ∧
      (guoUniversalAccumulator setup H).toDynamicAccumulator.AddEvalCorrectOn validP validE ∧
      (guoUniversalAccumulator setup H).toDynamicAccumulator.DeleteEvalCorrectOn validP validE ∧
      (guoUniversalAccumulator setup H).toDynamicAccumulator.UpdateMemOnAddCorrectOn
        validP validE ∧
      (guoUniversalAccumulator setup H).toDynamicAccumulator.UpdateMemOnDeleteCorrectOn
        validP validE ∧
      (guoUniversalAccumulator setup H).NonMemCorrectOn validP validE ∧
      (guoUniversalAccumulator setup H).UpdateNonMemOnAddCorrectOn validP validE ∧
      (guoUniversalAccumulator setup H).UpdateNonMemOnDeleteCorrectOn validP validE := by
  refine ⟨fun p _ _ _ _ hx => guoVerifySubset_singleton p.modulus p.base H hx,
    fun p _ _ _ _ _ hy => guoAdd_guoCommit p H hy,
    fun _ _ _ _ _ _ => rfl,
    fun p _ _ _ _ _ _ _ _ _ hver => guoVerifySubset_updateMemOnAdd p H hver,
    ?_,
    fun p hg _ hS _ hx hxS =>
      guoVerifyNonMem_guoCommit p.modulus p.base hg hx hS fun _ hz h => hxS (hHinj h ▸ hz),
    ?_,
    fun p hg _ _ _ hy _ _ _ _ hver =>
      guoVerifyNonMem_updateNonMemOnDelete (coprime_powMod hg _) hver
        (powMod_guoCommit_erase p H hy)⟩
  · intro p hg S hS y hy x hx w hver
    rcases Nat.eq_zero_or_pos p.modulus with hN0 | hN
    · simp [guoUniversalAccumulator, guoVerifySubset, guoCommit, hN0, powMod]
    have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
    have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
    have hcop : Nat.Coprime (H x) (H y) :=
      (Nat.coprime_primes (hS x hxS) (hS y hy)).mpr fun h => hxy (hHinj h)
    have hacc' : guoCommit p.modulus p.base H (S.erase y) < p.modulus := by
      rw [guoCommit, powMod_of_ne_zero hN.ne']
      exact Nat.mod_lt _ hN
    have hunitAcc : Nat.Coprime (guoCommit p.modulus p.base H S) p.modulus := coprime_powMod hg _
    have hw : Nat.Coprime w p.modulus := by
      simp only [guoUniversalAccumulator, guoVerifySubset, beq_iff_eq] at hver
      rw [← hver, powMod_of_ne_zero hN.ne', Nat.Coprime,
        (Nat.mod_modEq (w ^ H x) p.modulus).gcd_eq] at hunitAcc
      exact (Nat.coprime_pow_left_iff (hS x hxS).pos w p.modulus).mp hunitAcc
    exact guoVerifySubset_updateMemOnDelete hacc' hw hcop hver (powMod_guoCommit_erase p H hy)
  · intro p _ S _ y hy _ x hx hxIns w hver
    have hxy : x ≠ y := fun h => hxIns (h ▸ Finset.mem_insert_self y S)
    have hcop : Nat.Coprime (H x) (H y) :=
      (Nat.coprime_primes hx hy).mpr fun h => hxy (hHinj h)
    exact guoVerifyNonMem_updateNonMemOnAdd hcop hver

/-- Deterministic Strong-RSA root extractor from a `UniversalForgery` of
`guoUniversalAccumulator` ([BonehShoup2023], §10.9, p. 422). -/
@[expose] def guoExtractRoot {Elem : Type} (p : GUOParams) (H : Elem → ℕ)
    (f : UniversalForgery Elem ℕ ℕ GUONonMemProof) : GUORootWitness where
  root := guoForgeryRoot p.modulus f.memWitness f.nonMemWitness.witness f.nonMemWitness.coeff
  exponent := H f.element

/-- Any valid universal contradiction forgery for `guoUniversalAccumulator` yields an `H x`-th root
of `p.base` modulo `p.modulus` via `guoExtractRoot`. -/
theorem powMod_guoExtractRoot {Elem : Type} [DecidableEq Elem]
    (setup : PMF GUOParams) (H : Elem → ℕ) (p : GUOParams)
    (f : UniversalForgery Elem ℕ ℕ GUONonMemProof)
    (hf : (guoUniversalAccumulator setup H).IsUniversalForgery p f) :
    powMod p.modulus (guoExtractRoot p H f).root (guoExtractRoot p H f).exponent =
      p.base % p.modulus :=
  powMod_guoForgeryRoot hf.1 hf.2

/-- **Concrete Strong-RSA root-extraction bound for `guoUniversalAccumulator`**: when `H` never
outputs `1`, any adversary's success probability in `universalSoundnessGame` is at most the
probability that `guoExtractRoot` extracts a nontrivial `e`-th root (`e ≠ 1`) of `p.base` modulo
`p.modulus`. -/
theorem succProbability_guoUniversalAccumulator_universalSoundnessGame_le {Elem : Type}
    [DecidableEq Elem] (setup : PMF GUOParams) {H : Elem → ℕ} (hH : ∀ x, H x ≠ 1)
    (adversary : GUOParams → ProbComp (UniversalForgery Elem ℕ ℕ GUONonMemProof)) :
    Game.succProbability ((guoUniversalAccumulator setup H).universalSoundnessGame adversary) ≤
      Game.succProbability
        (Game.witnessSearch setup id
          (fun p w => isStrongRSASolution p (w.root, w.exponent))
          (fun p => guoExtractRoot p H <$> adversary p)) := by
  have h := (guoUniversalAccumulator setup H).succProbability_universalSoundnessGame_le
    (fun p w => isStrongRSASolution p (w.root, w.exponent)) (fun p f => guoExtractRoot p H f)
    (fun p _ f hf => by
      simp only [isStrongRSASolution, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact ⟨powMod_guoExtractRoot setup H p f hf, hH f.element⟩)
    adversary
  rwa [guoUniversalAccumulator_setup] at h

/-- Direct concrete bound linking `guoUniversalAccumulator.universalSoundnessGame` at security
parameter `n` to `Cslib.Crypto.strongRSAGame`. -/
theorem succProbability_guoUniversalAccumulator_le_strongRSAGame {Elem : Type} [DecidableEq Elem]
    (setup : ℕ → PMF GUOParams) {H : Elem → ℕ} (hH : ∀ x, H x ≠ 1)
    (adversary : ℕ → GUOParams → ProbComp (UniversalForgery Elem ℕ ℕ GUONonMemProof)) (n : ℕ) :
    Game.succProbability
        ((guoUniversalAccumulator (setup n) H).universalSoundnessGame (adversary n)) ≤
      Game.succProbability
        (strongRSAGame setup
          (fun m p => (fun f =>
            let r := guoExtractRoot p H f
            (r.root, r.exponent)) <$> adversary m p) n) := by
  have hle := succProbability_guoUniversalAccumulator_universalSoundnessGame_le (setup n) hH
    (adversary n)
  refine hle.trans (le_of_eq ?_)
  congr 1
  simp only [Game.witnessSearch, strongRSAGame, Game.withSetup, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_map, PMF.bind_map, Function.comp_def, id_eq]

end GUO

/-! ### Merkle-tree dynamic accumulator instantiation -/

section Merkle

/-- Digest of a Merkle-tree dynamic accumulator, pairing the tree depth `depth` with the Merkle
`root` so verifiers enforce fixed-depth path checks ([BonehShoup2023], §8.9). -/
@[ext] structure MerkleAcc where
  /-- Tree depth `Nat.clog 2 leaves.length`. -/
  depth : ℕ
  /-- Merkle root digest `merkleRoot H k leaves`. -/
  root : List Bool

/-- Membership witness for a Merkle-tree dynamic accumulator: leaf position `index` and sibling
authentication `path`. -/
@[ext] structure MerkleMemWitness where
  /-- Leaf position `index < 2 ^ depth`. -/
  index : ℕ
  /-- Authentication path of length `depth`. -/
  path : List (List Bool)

/-- Domain-separated leaf encoding `true :: enc x`, separating genuine accumulated elements from
the empty padding word `[]` used by `merkleLeafLevel`. -/
@[expose] def merkleTaggedLeaf {Elem : Type} (enc : Elem ↪ List Bool) (x : Elem) : List Bool :=
  true :: enc x

/-- Every domain-separated Merkle leaf is nonempty (distinct from padding `[]`). -/
@[simp]
theorem merkleTaggedLeaf_ne_nil {Elem : Type} (enc : Elem ↪ List Bool) (x : Elem) :
    merkleTaggedLeaf enc x ≠ [] :=
  List.cons_ne_nil true (enc x)

/-- `merkleTaggedLeaf enc` is injective. -/
theorem merkleTaggedLeaf_injective {Elem : Type} (enc : Elem ↪ List Bool) :
    Function.Injective (merkleTaggedLeaf enc) := by
  intro x y h
  exact enc.injective (List.cons.inj h).2

/-- Canonical sorted list of domain-separated leaves for a finite set `S`. -/
@[expose] def merkleSortedLeaves {Elem : Type} [LinearOrder Elem] (enc : Elem ↪ List Bool)
    (S : Finset Elem) : List (List Bool) :=
  (S.sort (· ≤ ·)).map (merkleTaggedLeaf enc)

/-- The sorted leaf list for `S` has length `S.card`. -/
@[simp, scoped grind =]
theorem length_merkleSortedLeaves {Elem : Type} [LinearOrder Elem] (enc : Elem ↪ List Bool)
    (S : Finset Elem) : (merkleSortedLeaves enc S).length = S.card := by
  simp [merkleSortedLeaves]

/-- Membership of a tagged leaf in `merkleSortedLeaves enc S` is equivalent to set membership. -/
theorem mem_merkleSortedLeaves_iff {Elem : Type} [LinearOrder Elem] (enc : Elem ↪ List Bool)
    (S : Finset Elem) (x : Elem) :
    merkleTaggedLeaf enc x ∈ merkleSortedLeaves enc S ↔ x ∈ S := by
  simp only [merkleSortedLeaves, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact merkleTaggedLeaf_injective enc hxy ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Merkle-tree dynamic accumulator over a keyed hash `H`, key distribution `keyDist`, and
injective element encoding `enc`. -/
@[expose] def merkleDynamicAccumulator {Elem : Type} [LinearOrder Elem]
    (keyDist : PMF (List Bool)) (H : List Bool → List Bool → List Bool)
    (enc : Elem ↪ List Bool) :
    DynamicAccumulator (List Bool) Elem MerkleAcc MerkleMemWitness where
  setup := keyDist
  eval k S :=
    let ls := merkleSortedLeaves enc S
    { depth := Nat.clog 2 ls.length, root := merkleRoot H k ls }
  add k S _ y :=
    let ls := merkleSortedLeaves enc (insert y S)
    { depth := Nat.clog 2 ls.length, root := merkleRoot H k ls }
  delete k S _ y :=
    let ls := merkleSortedLeaves enc (S.erase y)
    { depth := Nat.clog 2 ls.length, root := merkleRoot H k ls }
  proveMem k S x :=
    let ls := merkleSortedLeaves enc S
    let idx := ls.idxOf (merkleTaggedLeaf enc x)
    { index := idx, path := merklePath H k ls idx }
  verifyMem k acc x w :=
    decide (w.index < 2 ^ acc.depth ∧ w.path.length = acc.depth ∧
      merkleRootOfPath H k (merkleTaggedLeaf enc x) w.index w.path = acc.root)
  updateMemOnAdd k S _ _ x y :=
    let ls := merkleSortedLeaves enc (insert y S)
    let idx := ls.idxOf (merkleTaggedLeaf enc x)
    { index := idx, path := merklePath H k ls idx }
  updateMemOnDelete k S _ _ _ x y :=
    let ls := merkleSortedLeaves enc (S.erase y)
    let idx := ls.idxOf (merkleTaggedLeaf enc x)
    { index := idx, path := merklePath H k ls idx }

/-- The setup distribution of `merkleDynamicAccumulator keyDist H enc` is `keyDist`. -/
@[simp, scoped grind =]
theorem merkleDynamicAccumulator_setup {Elem : Type} [LinearOrder Elem]
    (keyDist : PMF (List Bool)) (H : List Bool → List Bool → List Bool)
    (enc : Elem ↪ List Bool) :
    (merkleDynamicAccumulator keyDist H enc).setup = keyDist := rfl

/-- **Membership correctness of `merkleDynamicAccumulator`**: every honest membership path for
`x ∈ S` verifies against `eval k S`. -/
theorem merkleDynamicAccumulator_memCorrect {Elem : Type} [LinearOrder Elem]
    (keyDist : PMF (List Bool)) (H : List Bool → List Bool → List Bool) (enc : Elem ↪ List Bool) :
    (merkleDynamicAccumulator keyDist H enc).MemCorrectOn (fun _ => True) (fun _ => True) := by
  intro k _ S _ x hx
  set ls := merkleSortedLeaves enc S
  have hmem : merkleTaggedLeaf enc x ∈ ls := (mem_merkleSortedLeaves_iff enc S x).mpr hx
  have hlt : ls.idxOf (merkleTaggedLeaf enc x) < ls.length := List.idxOf_lt_length_of_mem hmem
  have hpow : ls.idxOf (merkleTaggedLeaf enc x) < 2 ^ Nat.clog 2 ls.length :=
    lt_of_lt_of_le hlt (Nat.le_pow_clog (by norm_num) ls.length)
  have hget : ls.getD (ls.idxOf (merkleTaggedLeaf enc x)) [] = merkleTaggedLeaf enc x := by
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
  simp only [merkleDynamicAccumulator, decide_eq_true_eq]
  refine ⟨hpow, length_merklePath ls _, ?_⟩
  exact (congrArg (fun leaf => merkleRootOfPath H k leaf _ _) hget.symm).trans
    (merkleRootOfPath_merklePath ls hpow)

/-- Dynamic evaluation and witness-update correctness of `merkleDynamicAccumulator`. -/
theorem merkleDynamicAccumulator_dynamicCorrect {Elem : Type} [LinearOrder Elem]
    (keyDist : PMF (List Bool)) (H : List Bool → List Bool → List Bool) (enc : Elem ↪ List Bool) :
    (merkleDynamicAccumulator keyDist H enc).AddEvalCorrectOn (fun _ => True) (fun _ => True) ∧
      (merkleDynamicAccumulator keyDist H enc).DeleteEvalCorrectOn
        (fun _ => True) (fun _ => True) ∧
      (merkleDynamicAccumulator keyDist H enc).UpdateMemOnAddCorrectOn
        (fun _ => True) (fun _ => True) ∧
      (merkleDynamicAccumulator keyDist H enc).UpdateMemOnDeleteCorrectOn
        (fun _ => True) (fun _ => True) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
   fun k _ S _ y _ _ x hx _ _ =>
     merkleDynamicAccumulator_memCorrect keyDist H enc k trivial (insert y S) (fun _ _ => trivial)
       x (Finset.mem_insert_of_mem hx),
   fun k _ S _ y _ x hx _ _ =>
     merkleDynamicAccumulator_memCorrect keyDist H enc k trivial (S.erase y) (fun _ _ => trivial)
       x hx⟩

/-- Deterministic hash-collision extractor for `merkleDynamicAccumulator`: compares the forged
opening for `x ∉ S` at `w.index` against the honest opening of `ls.getD w.index []` at `w.index`
using `Cslib.Crypto.extractMerkleCollision`. -/
@[expose] def merkleExtractCollision {Elem : Type} [LinearOrder Elem]
    (H : List Bool → List Bool → List Bool) (enc : Elem ↪ List Bool) (k : List Bool)
    (f : MemForgery Elem MerkleMemWitness) : List Bool × List Bool :=
  let ls := merkleSortedLeaves enc f.set
  extractMerkleCollision H k (merkleTaggedLeaf enc f.element) (ls.getD f.witness.index [])
    f.witness.index f.witness.path (merklePath H k ls f.witness.index)

/-- **Deterministic collision extraction for `merkleDynamicAccumulator`**: every valid membership
forgery `(S, x, w)` (`x ∉ S`) yields a genuine hash collision of `H k` via
`merkleExtractCollision`. Domain separation of `merkleTaggedLeaf` rules out empty padding-slot
forgeries. -/
theorem isCollision_merkleExtractCollision {Elem : Type} [LinearOrder Elem]
    (keyDist : PMF (List Bool)) (H : List Bool → List Bool → List Bool) (enc : Elem ↪ List Bool)
    (n : ℕ) (k : List Bool) (f : MemForgery Elem MerkleMemWitness)
    (hf : (merkleDynamicAccumulator keyDist H enc).IsMemForgery k f) :
    isCollision H (fun _ _ => true) n k
      (merkleExtractCollision H enc k f).1 (merkleExtractCollision H enc k f).2 = true := by
  obtain ⟨hnotmem, hver⟩ := hf
  simp only [merkleDynamicAccumulator, decide_eq_true_eq] at hver
  obtain ⟨hidx, hlen, hroot⟩ := hver
  set ls := merkleSortedLeaves enc f.set
  have hne : merkleTaggedLeaf enc f.element ≠ ls.getD f.witness.index [] := by
    intro heq
    by_cases hlt : f.witness.index < ls.length
    · rw [List.getD_eq_getElem _ _ hlt] at heq
      exact hnotmem ((mem_merkleSortedLeaves_iff enc f.set f.element).mp
        (heq ▸ List.getElem_mem hlt))
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at heq
      exact merkleTaggedLeaf_ne_nil enc f.element heq
  have hhonest := merkleRootOfPath_merklePath (H := H) (k := k) ls hidx
  exact isCollision_extractMerkleCollision n (hlen.trans (length_merklePath ls _).symm) hne
    (hroot.trans hhonest.symm)

/-- **Concrete collision-extraction bound for `merkleDynamicAccumulator`**: for any key distribution
`keyDist` and any adversary `adversary`, the `memSoundnessGame` success probability is at most the
hash collision-finding probability of `fun k => merkleExtractCollision H enc k <$> adversary k`. -/
theorem succProbability_merkleDynamicAccumulator_memSoundnessGame_le {Elem : Type}
    [LinearOrder Elem] (keyDist : PMF (List Bool)) (H : List Bool → List Bool → List Bool)
    (enc : Elem ↪ List Bool) (n : ℕ)
    (adversary : List Bool → ProbComp (MemForgery Elem MerkleMemWitness)) :
    Game.succProbability ((merkleDynamicAccumulator keyDist H enc).memSoundnessGame adversary) ≤
      Game.succProbability
        (Game.witnessSearch keyDist id
          (fun k pair => isCollision H (fun _ _ => true) n k pair.1 pair.2)
          (fun k => merkleExtractCollision H enc k <$> adversary k)) := by
  have h := DynamicAccumulator.succProbability_memSoundnessGame_le
    (A := merkleDynamicAccumulator keyDist H enc)
    (fun k pair => isCollision H (fun _ _ => true) n k pair.1 pair.2)
    (fun k f => merkleExtractCollision H enc k f)
    (fun k _ f hf => isCollision_merkleExtractCollision keyDist H enc n k f hf)
    adversary
  rwa [merkleDynamicAccumulator_setup] at h

end Merkle

/-! ### Checked negative-attack and non-vacuity witnesses -/

section Witnesses

/-- Broken constant-digest universal accumulator accepting every membership and non-membership
claim: satisfies all correctness and dynamic-update invariants yet fails both security games with
probability `1`. -/
private noncomputable def constUniversalAccumulator :
    UniversalAccumulator Unit ℕ Unit Unit Unit where
  setup := PMF.pure ()
  eval _ _ := ()
  add _ _ _ _ := ()
  delete _ _ _ _ := ()
  proveMem _ _ _ := ()
  verifyMem _ _ _ _ := true
  updateMemOnAdd _ _ _ _ _ _ := ()
  updateMemOnDelete _ _ _ _ _ _ _ := ()
  proveNonMem _ _ _ := ()
  verifyNonMem _ _ _ _ := true
  updateNonMemOnAdd _ _ _ _ _ _ := ()
  updateNonMemOnDelete _ _ _ _ _ _ _ := ()

private example :
    constUniversalAccumulator.toDynamicAccumulator.MemCorrectOn (fun _ => True) (fun _ => True) ∧
      constUniversalAccumulator.NonMemCorrectOn (fun _ => True) (fun _ => True) ∧
      constUniversalAccumulator.toDynamicAccumulator.AddEvalCorrectOn
        (fun _ => True) (fun _ => True) ∧
      constUniversalAccumulator.toDynamicAccumulator.DeleteEvalCorrectOn
        (fun _ => True) (fun _ => True) ∧
      constUniversalAccumulator.toDynamicAccumulator.UpdateMemOnAddCorrectOn
        (fun _ => True) (fun _ => True) ∧
      constUniversalAccumulator.toDynamicAccumulator.UpdateMemOnDeleteCorrectOn
        (fun _ => True) (fun _ => True) ∧
      constUniversalAccumulator.UpdateNonMemOnAddCorrectOn (fun _ => True) (fun _ => True) ∧
      constUniversalAccumulator.UpdateNonMemOnDeleteCorrectOn (fun _ => True) (fun _ => True) :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
   fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl,
   fun _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
   fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

private def constMemForger : Unit → ProbComp (MemForgery ℕ Unit) :=
  fun _ => pure { set := ∅, element := 0, witness := () }

private def constUniversalForger : Unit → ProbComp (UniversalForgery ℕ Unit Unit Unit) :=
  fun _ => pure { acc := (), element := 0, memWitness := (), nonMemWitness := () }

private example :
    let g := constUniversalAccumulator.toDynamicAccumulator.memSoundnessGame constMemForger
    Game.succProbability g = 1 ∧ Game.advantage g (PMF.pure false) = 1 ∧ Pr[g] = 1 := by
  have hg : constUniversalAccumulator.toDynamicAccumulator.memSoundnessGame constMemForger =
      PMF.pure true :=
    Game.witnessSearch_eq_pure_true (fun _ => ⟨∅, 0, ()⟩)
      (fun _ _ => by
        simp [constUniversalAccumulator, DynamicAccumulator.isMemForgery,
          DynamicAccumulator.IsMemForgery])
      (fun _ _ => ProbComp.eval_pure _)
  simp [hg, Game.advantage_pure_false, Game.succProbability]

private example :
    let g := constUniversalAccumulator.universalSoundnessGame constUniversalForger
    Game.succProbability g = 1 ∧ Game.advantage g (PMF.pure false) = 1 ∧ Pr[g] = 1 := by
  have hg : constUniversalAccumulator.universalSoundnessGame constUniversalForger =
      PMF.pure true :=
    Game.witnessSearch_eq_pure_true (fun _ => ⟨(), 0, (), ()⟩)
      (fun _ _ => by simp [constUniversalAccumulator, UniversalAccumulator.isUniversalForgery])
      (fun _ _ => ProbComp.eval_pure _)
  simp [hg, Game.advantage_pure_false, Game.succProbability]

/-- Ideal transparent universal accumulator storing the accumulated `Finset Elem` verbatim:
non-vacuity witness satisfying all correctness, dynamic-update, and perfect-soundness
properties. -/
private noncomputable def exactUniversalAccumulator (Elem : Type) [DecidableEq Elem] :
    UniversalAccumulator Unit Elem (Finset Elem) Unit Unit where
  setup := PMF.pure ()
  eval _ S := S
  add _ _ acc y := insert y acc
  delete _ _ acc y := acc.erase y
  proveMem _ _ _ := ()
  verifyMem _ acc x _ := decide (x ∈ acc)
  updateMemOnAdd _ _ _ _ _ _ := ()
  updateMemOnDelete _ _ _ _ _ _ _ := ()
  proveNonMem _ _ _ := ()
  verifyNonMem _ acc x _ := decide (x ∉ acc)
  updateNonMemOnAdd _ _ _ _ _ _ := ()
  updateNonMemOnDelete _ _ _ _ _ _ _ := ()

private example (Elem : Type) [DecidableEq Elem] :
    let A := exactUniversalAccumulator Elem
    A.toDynamicAccumulator.MemCorrectOn (fun _ => True) (fun _ => True) ∧
      A.NonMemCorrectOn (fun _ => True) (fun _ => True) ∧
      A.toDynamicAccumulator.AddEvalCorrectOn (fun _ => True) (fun _ => True) ∧
      A.toDynamicAccumulator.DeleteEvalCorrectOn (fun _ => True) (fun _ => True) ∧
      A.toDynamicAccumulator.UpdateMemOnAddCorrectOn (fun _ => True) (fun _ => True) ∧
      A.toDynamicAccumulator.UpdateMemOnDeleteCorrectOn (fun _ => True) (fun _ => True) ∧
      A.UpdateNonMemOnAddCorrectOn (fun _ => True) (fun _ => True) ∧
      A.UpdateNonMemOnDeleteCorrectOn (fun _ => True) (fun _ => True) := by
  refine ⟨fun _ _ _ _ _ hx => by simp [exactUniversalAccumulator, hx],
    fun _ _ _ _ _ _ hx => by simp [exactUniversalAccumulator, hx],
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ hx _ _ => by simp [exactUniversalAccumulator, Finset.mem_insert_of_mem hx],
    fun _ _ _ _ _ _ _ hx _ _ => by simp [exactUniversalAccumulator, hx],
    fun _ _ _ _ _ _ _ _ _ hx _ _ => by simp [exactUniversalAccumulator, hx],
    fun _ _ _ _ _ _ _ _ hx _ _ => by simp [exactUniversalAccumulator, Finset.mem_erase, hx]⟩

private example (Elem : Type) [DecidableEq Elem]
    (adversary : Unit → ProbComp (MemForgery Elem Unit)) :
    let g := (exactUniversalAccumulator Elem).toDynamicAccumulator.memSoundnessGame adversary
    Game.succProbability g = 0 ∧ Game.succProbability g < 1 := by
  have hsound : (exactUniversalAccumulator Elem).toDynamicAccumulator.PerfectMemSound := by
    intro _ _ f ⟨hnotmem, hmem⟩
    simp only [exactUniversalAccumulator, decide_eq_true_eq] at hmem
    exact hnotmem hmem
  have h0 := DynamicAccumulator.succProbability_memSoundnessGame_eq_zero hsound adversary
  exact ⟨h0, h0.symm ▸ zero_lt_one⟩

private example (Elem : Type) [DecidableEq Elem]
    (adversary : Unit → ProbComp (UniversalForgery Elem (Finset Elem) Unit Unit)) :
    let g := (exactUniversalAccumulator Elem).universalSoundnessGame adversary
    Game.succProbability g = 0 ∧ Game.succProbability g < 1 := by
  have hsound : (exactUniversalAccumulator Elem).PerfectUniversalSound := by
    intro _ _ f ⟨hmem, hnon⟩
    simp only [exactUniversalAccumulator, decide_eq_true_eq] at hmem hnon
    exact hnon hmem
  have h0 := UniversalAccumulator.succProbability_universalSoundnessGame_eq_zero hsound adversary
  exact ⟨h0, h0.symm ▸ zero_lt_one⟩

end Witnesses

end Cslib.Crypto.Primitives.Accumulator
