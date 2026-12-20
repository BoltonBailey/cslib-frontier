/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PuncturablePRF.Scheme
public import CslibFrontier.Crypto.Protocols.OT.BaseOT.Uniform
public import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE.UniformBase
public import CslibFrontier.Crypto.Protocols.VOLE.SPVOLE
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Word-Level SPVOLE Records and GGM Operations

Provides the shared uniform-complexity infrastructure for
`CslibFrontier/Crypto/Protocols/VOLE/SPVOLE/Uniform.lean`, lifting the typed GGM level-sum,
co-path peeling, and sender mask operations of
`CslibFrontier/Crypto/Protocols/VOLE/SPVOLE.lean` to polynomial-time word algorithms:

* **Named word records and framed encodings:** `WordSPVOLEReceiverView`, `WordSPVOLESenderView`,
  `WordLevelSumOTSenderChal`, and `WordLevelSumOTRecvChal` with `enc_structure` encodings and
  named compound input `abbrev`s (`encSPVOLERecvInput`, `encSPVOLESenderInput`,
  `encLevelSumOTSenderChalInput`, `encLevelSumOTRecvChalInput`, `encSPVOLERecvSimInput`,
  `encSPVOLESenderSimInput`).
* **Uniform `SPVOLEFamily` and GGM bridges:** reuses `F.otFam : BaseOTFamily` directly for tree
  depth (`F.d := F.otFam.d`), Base-OT execution/simulators, and word message canonicalization;
  `SPVOLEFamily.fixedGen` links fixed-width `GGM.evalBits`, `ggmPuncture`, and `ggmEvalPunc` to
  `GGM.eval`, `GGM.ggmPunctureWord`, and `GGM.ggmEvalPuncWord`, backing exact typed-agreement
  proofs and `ComputableInPolyTime` certificates for `wordLevelSums`, `wordSibSums`,
  `wordSibSumsOfCopath`, `wordTreeLeaves`, `wordPuncLeavesAt`, and `wordSenderOut` whenever
  `2 ^ F.d n` is polynomially bounded.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.WordSPVOLEReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.WordSPVOLESenderView`,
  `Cslib.Crypto.Protocols.VOLE.WordLevelSumOTSenderChal`,
  `Cslib.Crypto.Protocols.VOLE.WordLevelSumOTRecvChal`,
  `Cslib.Crypto.Protocols.VOLE.encWordSPVOLEReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.encWordSPVOLESenderView`,
  `Cslib.Crypto.Protocols.VOLE.encWordLevelSumOTSenderChal`,
  `Cslib.Crypto.Protocols.VOLE.encWordLevelSumOTRecvChal`,
  `Cslib.Crypto.Protocols.VOLE.encSPVOLERecvInput`,
  `Cslib.Crypto.Protocols.VOLE.encSPVOLESenderInput`,
  `Cslib.Crypto.Protocols.VOLE.encLevelSumOTSenderChalInput`,
  `Cslib.Crypto.Protocols.VOLE.encLevelSumOTRecvChalInput`,
  `Cslib.Crypto.Protocols.VOLE.encSPVOLERecvSimInput`,
  `Cslib.Crypto.Protocols.VOLE.encSPVOLESenderSimInput`: word-level SPVOLE records and encodings.
* `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.d`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.IsEfficient`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.leafEquiv`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.fixedGen`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.typedAlpha`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.wordLevelSums`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.wordSibSums`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.wordSibSumsOfCopath`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.wordTreeLeaves`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.wordTreeMsgSum`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.wordPuncLeavesAt`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.wordSenderOut`: uniform family and word operations.

## Main results

* `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.ofFn_evalBits_fixedGen`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.ggmPunctureWord_ofFn_fixedGen`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.ggmEvalPuncWord_ofFn_fixedGen`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.wordLevelSums_eq`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.wordSibSums_eq`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.wordSibSumsOfCopath_eq`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.wordTreeLeaves_eq`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.wordTreeMsgSum_eq`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.wordPuncLeavesAt_eq`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.wordSenderOut_eq`: GGM and word-operation bridges.
* `Cslib.Crypto.Protocols.VOLE.poly_bitsEnumList_le`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.poly_wordLevelSums`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.poly_wordSibSums`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.poly_wordSibSumsOfCopath`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.poly_wordTreeLeaves`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.poly_wordTreeMsgSum`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.poly_wordPuncLeavesAt`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.poly_wordSenderOut`: polynomial-time certificates.
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.OT Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ## 1. Word-Level SPVOLE Records and Framed Encodings -/

section WordRecords

/-- Word-encoded corrupted VOLE-Receiver view for interactive SPVOLE. -/
@[ext] structure WordSPVOLEReceiverView where
  /-- Receiver's GGM tree root seed `s`. -/
  rootSeed : List Bool
  /-- Receiver's scalar base-VOLE tag `wBase`. -/
  wBase : List Bool
  /-- Base-OT OT-Sender transcript. -/
  trOT : List Bool
  deriving DecidableEq

/-- Word-encoded corrupted VOLE-Sender view for interactive SPVOLE. -/
@[ext] structure WordSPVOLESenderView where
  /-- Sender's punctured index `α`. -/
  alpha : List Bool
  /-- Sender's scalar base-VOLE value `uBase`. -/
  uBase : List Bool
  /-- Sender's scalar base-VOLE mask `vBase`. -/
  vBase : List Bool
  /-- OT-received sibling level sums `sibSums`. -/
  sibSums : List (List Bool)
  /-- Base-OT OT-Receiver transcript. -/
  trOT : List Bool
  /-- Receiver's sum-correction message `msgSum`. -/
  msgSum : List Bool
  /-- Sender's output mask vector `v`. -/
  v : List (List Bool)
  deriving DecidableEq

/-- Word-encoded randomized-root level-sum OT-Sender challenge `(rootSeed, m, trS, chosen)` for
SPVOLE. -/
@[ext] structure WordLevelSumOTSenderChal where
  /-- Sampled GGM root seed `s`. -/
  rootSeed : List Bool
  /-- OT-Sender message pairs `m`. -/
  m : List WordMsgPair
  /-- OT-Sender transcript `trS`. -/
  trS : List Bool
  /-- Receiver's chosen messages. -/
  chosen : List (List Bool)
  deriving DecidableEq

/-- Word-encoded randomized-root level-sum OT-Receiver challenge `(rootSeed, m, chosen, trR)` for
SPVOLE. -/
@[ext] structure WordLevelSumOTRecvChal where
  /-- Sampled GGM root seed `s`. -/
  rootSeed : List Bool
  /-- OT-Sender message pairs `m`. -/
  m : List WordMsgPair
  /-- Receiver's chosen messages. -/
  chosen : List (List Bool)
  /-- OT-Receiver transcript `trR`. -/
  trR : List Bool
  deriving DecidableEq

/-- Framed encoding of `WordSPVOLEReceiverView` in field order `rootSeed, wBase, trOT`: `rootSeed`
and `wBase` (`encBits`) are length-framed via `encProd`, and `trOT` (`encBits`) is trailing. -/
enc_structure encWordSPVOLEReceiverView : WordSPVOLEReceiverView where
  rootSeed : encBits, wBase : encBits, trOT : encBits

/-- Framed encoding of `WordSPVOLESenderView` in field order `alpha, uBase, vBase, sibSums, trOT,
msgSum, v`: the first six fields are length-framed via `encProd`, and `v` (`encList encBits`) is
trailing. -/
enc_structure encWordSPVOLESenderView : WordSPVOLESenderView where
  alpha : encBits, uBase : encBits, vBase : encBits, sibSums : (encList encBits),
  trOT : encBits, msgSum : encBits, v : (encList encBits)

/-- Framed encoding of `WordLevelSumOTSenderChal` in field order `rootSeed, m, trS, chosen`:
`rootSeed` (`encBits`), `m` (`encList encWordMsgPair`), and `trS` (`encBits`) are length-framed
via `encProd`, and `chosen` (`encList encBits`) is trailing. -/
enc_structure encWordLevelSumOTSenderChal : WordLevelSumOTSenderChal where
  rootSeed : encBits, m : (encList encWordMsgPair), trS : encBits, chosen : (encList encBits)

/-- Framed encoding of `WordLevelSumOTRecvChal` in field order `rootSeed, m, chosen, trR`:
`rootSeed` (`encBits`), `m` (`encList encWordMsgPair`), and `chosen` (`encList encBits`) are
length-framed via `encProd`, and `trR` (`encBits`) is trailing. -/
enc_structure encWordLevelSumOTRecvChal : WordLevelSumOTRecvChal where
  rootSeed : encBits, m : (encList encWordMsgPair), chosen : (encList encBits), trR : encBits

/-- Framed encoding of `(1ⁿ, (WordSPVOLEReceiverView, v))`: `n` (`encUnary`) and the receiver view
(`encWordSPVOLEReceiverView`) are length-framed via nested `encProd`, and `v` (`encList encBits`)
is trailing. -/
abbrev encSPVOLERecvInput : ℕ × (WordSPVOLEReceiverView × List (List Bool)) ↪ List Bool :=
  encProd encUnary (encProd encWordSPVOLEReceiverView (encList encBits))

/-- Framed encoding of `(1ⁿ, (WordSPVOLESenderView, w))`: `n` (`encUnary`) and the sender view
(`encWordSPVOLESenderView`) are length-framed via nested `encProd`, and `w` (`encList encBits`) is
trailing. -/
abbrev encSPVOLESenderInput : ℕ × (WordSPVOLESenderView × List (List Bool)) ↪ List Bool :=
  encProd encUnary (encProd encWordSPVOLESenderView (encList encBits))

/-- Framed encoding of `(1ⁿ, chal)` for randomized-root level-sum OT-Sender challenges: `n`
(`encUnary`) is length-framed via `encProd`, and `chal` (`encWordLevelSumOTSenderChal`) is
trailing. -/
abbrev encLevelSumOTSenderChalInput : ℕ × WordLevelSumOTSenderChal ↪ List Bool :=
  encProd encUnary encWordLevelSumOTSenderChal

/-- Framed encoding of `(1ⁿ, chal)` for randomized-root level-sum OT-Receiver challenges: `n`
(`encUnary`) is length-framed via `encProd`, and `chal` (`encWordLevelSumOTRecvChal`) is
trailing. -/
abbrev encLevelSumOTRecvChalInput : ℕ × WordLevelSumOTRecvChal ↪ List Bool :=
  encProd encUnary encWordLevelSumOTRecvChal

/-- Framed encoding of `(1ⁿ, wBase)` for `wordSimSPVOLEReceiver`: `n` (`encUnary`) is
length-framed via `encProd`, and `wBase` (`encBits`) is trailing. -/
abbrev encSPVOLERecvSimInput : ℕ × List Bool ↪ List Bool :=
  encProd encUnary encBits

/-- Framed encoding of `(1ⁿ, (α, uBase, vBase))` for `wordSimSPVOLESender`: `n` (`encUnary`),
`α` (`encBits`), and `uBase` (`encBits`) are length-framed via nested `encProd`, and `vBase`
(`encBits`) is trailing. -/
abbrev encSPVOLESenderSimInput : ℕ × List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBits encBits))

end WordRecords

/-! ## 2. Uniform `SPVOLEFamily`, GGM Bridges, and Word Operations -/

/-- Uniform asymptotic interactive SPVOLE family over an arbitrary dyadic finite commutative ring
family `R` with `R.bitLen n = n` (no `CharP _ 2` restriction), a word-level length-doubling
generator `generator`, and a growing-batch `BaseOTFamily` over `BitString n` whose batch size
`otFam.d n` sets the GGM tree depth (producing length-`2 ^ otFam.d n` SPVOLE correlations). -/
structure SPVOLEFamily where
  /-- Growing dyadic commutative ring family. -/
  R : BitRingFamily
  /-- Exact bit-width alignment `R.bitLen n = n` with `n`-bit GGM leaves. -/
  hbitLen : ∀ n, R.bitLen n = n
  /-- Word-level length-doubling generator. -/
  generator : List Bool → List Bool
  /-- Output length schedule of `generator`. -/
  genLen : ℕ → ℕ
  /-- `generator` outputs exact length `genLen s.length`. -/
  hgenLen : ∀ s, (generator s).length = genLen s.length
  /-- `generator` produces at least `2 * n` output bits on `n`-bit seeds. -/
  hdouble : ∀ n, 2 * n ≤ genLen n
  /-- Growing-batch Base-OT family over `BitString n` (batch size `otFam.d n` = GGM depth). -/
  otFam : BaseOTFamily (fun n => BitString n) id (fun _ => Equiv.refl _)

namespace SPVOLEFamily

/-- GGM tree depth schedule `F.otFam.d` (producing length-`2 ^ F.d n` SPVOLE correlations). -/
abbrev d (F : SPVOLEFamily) : ℕ → ℕ := F.otFam.d

/-- Uniform strict-PPT efficiency bundle for an `SPVOLEFamily` (note `ComputableInPolyTime F.d
encUnary encUnary` is supplied directly by `ot.d`). -/
structure IsEfficient (F : SPVOLEFamily) : Prop where
  /-- Ring arithmetic is polynomial-time. -/
  ring : F.R.IsEfficient
  /-- Domain size `2 ^ F.d n` is polynomially bounded in `n`. -/
  twoPowD : PolynomiallyBounded fun n => 2 ^ F.d n
  /-- Word generator is deterministic polynomial-time. -/
  generator : ComputableInPolyTime F.generator encBits encBits
  /-- Underlying Base-OT family is uniform strict-PPT (including unary-polytime `F.d`). -/
  ot : F.otFam.IsEfficient

section Core

variable (F : SPVOLEFamily)

/-- Canonical bijection `BitString n ≃ F.R.Carrier n` induced by `F.R.equiv n` and `F.hbitLen n`.
-/
@[expose] def leafEquiv (n : ℕ) : BitString n ≃ F.R.Carrier n :=
  (Equiv.arrowCongr (finCongr (F.hbitLen n).symm) (Equiv.refl Bool)).trans (F.R.equiv n).symm

/-- Encoding `F.leafEquiv n z` into bits yields `List.ofFn z` identically. -/
theorem encodeElem_leafEquiv (n : ℕ) (z : BitString n) :
    F.R.encodeElem n (F.leafEquiv n z) = List.ofFn z := by
  apply List.ext_getElem (by simp [BitRingFamily.encodeElem, F.hbitLen n])
  intro i _ _
  simp only [BitRingFamily.encodeElem, leafEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    List.getElem_ofFn, Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
  exact congrArg z (Fin.ext rfl)

/-- Fixed-width length-doubling generator at parameter `n`, truncating `F.generator` to `2 * n`. -/
@[expose] def fixedGen (n : ℕ) : PRG.Generator (BitString n) (BitString (2 * n)) :=
  ⟨fun s => BitString.ofList (2 * n) (F.generator (List.ofFn s))⟩

/-- Canonical word encoding of `f : BitString (F.d n) → F.R.Carrier n` in `enumList` order. -/
@[expose] def encodeFieldVec (n : ℕ) (f : BitString (F.d n) → F.R.Carrier n) : List (List Bool) :=
  F.R.encodeVec n fun i : Fin (2 ^ F.d n) => f ((BitString.equivFin (F.d n)).symm i)

/-- Encode a typed `SPVOLEReceiverView` into `WordSPVOLEReceiverView`. -/
@[expose] def encodeReceiverView (n : ℕ)
    (v : SPVOLEReceiverView n (F.R.Carrier n) (List Bool)) : WordSPVOLEReceiverView :=
  ⟨List.ofFn v.rootSeed, F.R.encodeElem n v.wBase, v.trOT⟩

/-- Encode a typed `SPVOLESenderView` into `WordSPVOLESenderView`. -/
@[expose] def encodeSenderView (n : ℕ)
    (v : SPVOLESenderView n (F.d n) (F.R.Carrier n) (List Bool)) : WordSPVOLESenderView :=
  ⟨List.ofFn v.alpha, F.R.encodeElem n v.uBase, F.R.encodeElem n v.vBase,
    List.ofFn fun l => List.ofFn (v.sibSums l), v.trOT, F.R.encodeElem n v.msgSum,
    F.encodeFieldVec n v.v⟩

/-- Typed ring element decoded from a word schedule `sched : ℕ → List Bool`. -/
@[expose] def typedElem (sched : ℕ → List Bool) (n : ℕ) : F.R.Carrier n :=
  F.R.decodeElem n (sched n)

/-- Honest base-VOLE receiver tag `wBase = uBase * Δ + vBase`. -/
@[expose] def typedWBase (delta uBase vBase : ℕ → List Bool) (n : ℕ) : F.R.Carrier n :=
  F.typedElem uBase n * F.typedElem delta n + F.typedElem vBase n

/-- Typed punctured index `α : BitString (F.d n)` decoded from `α : ℕ → List Bool` via
`BitString.ofList`. -/
abbrev typedAlpha (α : ℕ → List Bool) (n : ℕ) : BitString (F.d n) :=
  BitString.ofList (F.d n) (α n)

/-- Decode a word-level `GGM.PuncturedKeyWord` into a fixed-width `PuncturedKey n (F.d n)`. -/
@[expose] def decodePuncturedKey (n : ℕ) (pk : GGM.PuncturedKeyWord) :
    PuncturedKey n (F.d n) where
  puncturedPoint := BitString.ofList (F.d n) pk.puncturedPoint
  copath := F.otFam.decodeMsgs n pk.copath

/-- Bridge from a word-level SPVOLE corrupted-Receiver distinguisher to a typed distinguisher. -/
@[expose] def typedRecvDist
    (D : ℕ → WordSPVOLEReceiverView × List (List Bool) → ProbComp Bool) (n : ℕ) :
    SPVOLEReceiverView n (F.R.Carrier n) (List Bool) × (BitString (F.d n) → F.R.Carrier n) →
      ProbComp Bool :=
  fun p => D n (F.encodeReceiverView n p.1, F.encodeFieldVec n p.2)

/-- Bridge from a word-level SPVOLE corrupted-Sender distinguisher to a typed distinguisher. -/
@[expose] def typedSenderDist
    (D : ℕ → WordSPVOLESenderView × List (List Bool) → ProbComp Bool) (n : ℕ) :
    SPVOLESenderView n (F.d n) (F.R.Carrier n) (List Bool) × (BitString (F.d n) → F.R.Carrier n) →
      ProbComp Bool :=
  fun p => D n (F.encodeSenderView n p.1, F.encodeFieldVec n p.2)

/-- Decoding `PuncturedKeyWord.ofFinite pk` recovers `pk`. -/
theorem decodePuncturedKey_ofFinite (n : ℕ) (pk : PuncturedKey n (F.d n)) :
    F.decodePuncturedKey n (.ofFinite pk) = pk := by
  ext i
  · simp [decodePuncturedKey, GGM.PuncturedKeyWord.ofFinite, BitString.ofList_ofFn]
  · simp [decodePuncturedKey, GGM.PuncturedKeyWord.ofFinite, BaseOTFamily.decodeMsgs,
      List.getD_eq_getElem?_getD, BitString.ofList_ofFn]

private theorem child_listGenerator_fixedGen {n : ℕ} {seed : List Bool}
    (hseed : seed.length = n) (bit : Bool) :
    GGM.child (GGM.listGenerator (F.fixedGen n)) seed bit = GGM.child F.generator seed bit := by
  have htake : GGM.listGenerator (F.fixedGen n) seed = (F.generator seed).take (2 * n) := by
    have hfn : List.ofFn (fun i : Fin n => seed.getD i.val false) = seed :=
      List.ext_getElem (by simp [hseed]) fun i _ hi2 => by simp [List.getD_eq_getElem?_getD, hi2]
    have hlen : 2 * n ≤ (F.generator seed).length := by rw [F.hgenLen, hseed]; exact F.hdouble n
    apply List.ext_getElem (by simp [GGM.listGenerator, fixedGen, hlen])
    intro i hi _
    have hi2n : i < 2 * n := by simpa only [GGM.listGenerator, List.length_ofFn] using hi
    have hi' : i < (F.generator seed).length := lt_of_lt_of_le hi2n hlen
    simp only [GGM.listGenerator, fixedGen, List.getElem_ofFn, List.getElem_take]
    change BitString.ofList (2 * n) (F.generator (List.ofFn fun j : Fin n => seed.getD j.val false))
        ⟨i, hi2n⟩ = (F.generator seed)[i]
    rw [hfn]
    simp [BitString.ofList, List.getD_eq_getElem?_getD, hi']
  simp only [GGM.child, hseed, htake, GGM.selectChild_take]

private theorem eval_listGenerator_fixedGen {n : ℕ} {seed : List Bool}
    (hseed : seed.length = n) (q : List Bool) :
    GGM.eval (GGM.listGenerator (F.fixedGen n)) seed q = GGM.eval F.generator seed q := by
  induction q generalizing seed with
  | nil => rfl
  | cons b q ih =>
    rw [GGM.eval_cons, GGM.eval_cons, child_listGenerator_fixedGen F hseed b]
    exact ih (by
      rw [GGM.length_child (fun w => by rw [F.hgenLen]; exact F.hdouble w.length), hseed])

private theorem ggmPunctureWord_listGenerator_fixedGen {n : ℕ} {seed : List Bool}
    (hseed : seed.length = n) (q : List Bool) :
    GGM.ggmPunctureWord (GGM.listGenerator (F.fixedGen n)) seed q =
      GGM.ggmPunctureWord F.generator seed q := by
  induction q generalizing seed with
  | nil => rfl
  | cons b q ih =>
    ext
    · rfl
    · rw [GGM.ggmPunctureWord_cons, GGM.ggmPunctureWord_cons,
        child_listGenerator_fixedGen F hseed (!b), child_listGenerator_fixedGen F hseed b]
      have hsub := ih (seed := GGM.child F.generator seed b) (by
        rw [GGM.length_child (fun w => by rw [F.hgenLen]; exact F.hdouble w.length), hseed])
      rw [hsub]

private theorem ofFn_block_fixedGen (n : ℕ) (s : BitString n) (b : Bool) :
    List.ofFn (BitString.block (F.fixedGen n s) (finTwoEquiv.symm b)) =
      GGM.child F.generator (List.ofFn s) b := by
  have h := GGM.ofFn_evalBits (F.fixedGen n) s (fun _ : Fin 1 => b)
  simp only [GGM.evalBits_succ, GGM.evalBits_zero, List.ofFn_succ, List.ofFn_zero,
    GGM.eval_cons, GGM.eval_nil] at h
  rw [h, child_listGenerator_fixedGen F (List.length_ofFn (f := s)) b]

/-- `GGM.evalBits (F.fixedGen n)` agrees with `GGM.eval F.generator` under `List.ofFn`. -/
theorem ofFn_evalBits_fixedGen (n m : ℕ) (s : BitString n) (x : BitString m) :
    List.ofFn (GGM.evalBits (F.fixedGen n) s x) =
      GGM.eval F.generator (List.ofFn s) (List.ofFn x) := by
  rw [GGM.ofFn_evalBits, eval_listGenerator_fixedGen F (List.length_ofFn (f := s))]

/-- `GGM.ggmPunctureWord F.generator` agrees with `ggmPuncture (F.fixedGen n)` under `List.ofFn`.
-/
theorem ggmPunctureWord_ofFn_fixedGen (n m : ℕ) (s : BitString n) (α : BitString m) :
    GGM.ggmPunctureWord F.generator (List.ofFn s) (List.ofFn α) =
      GGM.PuncturedKeyWord.ofFinite (ggmPuncture (F.fixedGen n) s α) := by
  rw [← ggmPunctureWord_listGenerator_fixedGen F (List.length_ofFn (f := s)),
    GGM.ggmPunctureWord_ofFn]

/-- `GGM.ggmEvalPuncWord F.generator` agrees with `ggmEvalPunc (F.fixedGen n)` on
`PuncturedKeyWord.ofFinite pk` (completing the `fixedGen` bridge suite alongside
`ofFn_evalBits_fixedGen` and `ggmPunctureWord_ofFn_fixedGen`). -/
theorem ggmEvalPuncWord_ofFn_fixedGen (n m : ℕ) (pk : PuncturedKey n m) (x : BitString m) :
    GGM.ggmEvalPuncWord F.generator (.ofFinite pk) (List.ofFn x) =
      (ggmEvalPunc (F.fixedGen n) pk x).map List.ofFn := by
  rw [← GGM.ggmEvalPuncWord_ofFn (F.fixedGen n) pk x]
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [GGM.PuncturedKeyWord.ofFinite, List.ofFn_succ]
    rw [GGM.ggmEvalPuncWord_cons _ _ _ _ _ _ _ (by simp) (by simp),
      GGM.ggmEvalPuncWord_cons _ _ _ _ _ _ _ (by simp) (by simp)]
    by_cases h0 : x 0 = pk.puncturedPoint 0
    · simp only [h0, ↓reduceIte]
      exact ih ⟨Fin.tail pk.puncturedPoint, Fin.tail pk.copath⟩ (Fin.tail x)
    · simp only [h0, ↓reduceIte]
      exact congrArg some (eval_listGenerator_fixedGen F
        (List.length_ofFn (f := pk.copath 0)) _).symm

/-! ### Word-level SPVOLE operations and exact typed agreement -/

private def wordSubtreeLevelSum (n : ℕ) (seed : List Bool) (k : ℕ) (b : Bool) : List Bool :=
  BitString.listXor n ((BitString.enumList (min k (F.d n))).map fun p =>
    GGM.child F.generator (GGM.eval F.generator seed p) b)

/-- Word-level `d n` per-level left/right XOR sums matching `spvoleLevelSums`. -/
def wordLevelSums (n : ℕ) (seed : List Bool) : List WordMsgPair :=
  (List.range (F.d n)).map fun l =>
    ⟨F.wordSubtreeLevelSum n seed l false, F.wordSubtreeLevelSum n seed l true⟩

/-- Word-level off-path sibling level sums along `α`, matching `spvoleSibSums`. -/
def wordSibSums (n : ℕ) (seed α : List Bool) : List (List Bool) :=
  (List.range (F.d n)).map fun l => F.wordSubtreeLevelSum n seed l (!(α.getD l false))

/-- Word-level inverse of co-path peeling, matching `spvoleSibSumsOfCopath`. -/
def wordSibSumsOfCopath (n : ℕ) (pk : GGM.PuncturedKeyWord) : List (List Bool) :=
  (List.range (F.d n)).map fun l =>
    let bit := !(pk.puncturedPoint.getD l false)
    let contribs := (List.range l).map fun j =>
      F.wordSubtreeLevelSum n (pk.copath.getD j []) (l - 1 - j) bit
    BitString.listXor n (pk.copath.getD l [] :: contribs)

private def wordPeelStep (n : ℕ) (α : List Bool) (sibSums acc : List (List Bool)) (l : ℕ) :
    List (List Bool) :=
  let bit := !(α.getD l false)
  let contribs := (List.range l).map fun j =>
    F.wordSubtreeLevelSum n (acc.getD j []) (l - 1 - j) bit
  acc ++ [BitString.listXor n (sibSums.getD l [] :: contribs)]

private def wordPeelCopath (n : ℕ) (α : List Bool) (sibSums : List (List Bool)) :
    GGM.PuncturedKeyWord :=
  ⟨BitString.listRow (F.d n) 0 α, (List.range (F.d n)).foldl (F.wordPeelStep n α sibSums) []⟩

/-- Word-level full GGM leaf vector in `BitString.enumList` order. -/
def wordTreeLeaves (n : ℕ) (seed : List Bool) : List (List Bool) :=
  (BitString.enumList (F.d n)).map fun x => GGM.eval F.generator seed x

/-- Word-level SPVOLE sum-correction message `wBase - ∑ x, treeLeaf(sC, x)`. -/
def wordTreeMsgSum (n : ℕ) (wBase sC : List Bool) : List Bool :=
  F.R.wordSub n wBase (F.R.wordSum n (F.wordTreeLeaves n sC))

/-- Word-level punctured leaf vector substituting `atVal` at `x == αC` in `enumList` order. -/
def wordPuncLeavesAt (n : ℕ) (pk : GGM.PuncturedKeyWord) (αC atVal : List Bool) :
    List (List Bool) :=
  (BitString.enumList (F.d n)).map fun x =>
    if x == αC then atVal else (GGM.ggmEvalPuncWord F.generator pk x).getD (F.R.wordZero n)

/-- Word-level SPVOLE sender mask vector matching `spvoleSenderOut`. -/
def wordSenderOut (n : ℕ) (vBase α : List Bool) (sibSums : List (List Bool))
    (msgSum : List Bool) : List (List Bool) :=
  let αC := BitString.listRow (F.d n) 0 α
  let pk := F.wordPeelCopath n αC sibSums
  let eraseTerms := F.wordPuncLeavesAt n pk αC (F.R.wordZero n)
  let vAlpha := F.R.wordSub n (F.R.wordSub n vBase msgSum) (F.R.wordSum n eraseTerms)
  F.wordPuncLeavesAt n pk αC vAlpha

private theorem map_enumList_eq_encodeFieldVec (n : ℕ) (g : List Bool → List Bool)
    (f : BitString (F.d n) → F.R.Carrier n)
    (h : ∀ x : BitString (F.d n), g (List.ofFn x) = F.R.encodeElem n (f x)) :
    (BitString.enumList (F.d n)).map g = F.encodeFieldVec n f := by
  rw [BitString.enumList_eq_ofFn, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => h ((BitString.equivFin (F.d n)).symm i))

/-- Summing `F.encodeFieldVec n f` encodes `∑ x : BitString (F.d n), f x`. -/
theorem wordSum_encodeFieldVec (n : ℕ) (f : BitString (F.d n) → F.R.Carrier n) :
    F.R.wordSum n (F.encodeFieldVec n f) = F.R.encodeElem n (∑ x : BitString (F.d n), f x) := by
  rw [encodeFieldVec, F.R.wordSum_encodeVec, Equiv.sum_comp (BitString.equivFin (F.d n)).symm f]

private theorem listXor_cons_ofFn {n m : ℕ} (head : BitString n) (rest : Fin m → BitString n) :
    BitString.listXor n (List.ofFn head :: List.ofFn fun j => List.ofFn (rest j)) =
      List.ofFn (head + ∑ j : Fin m, rest j) := by
  have hcons : List.ofFn head :: (List.ofFn fun j : Fin m => List.ofFn (rest j)) =
      List.ofFn (Fin.cons (List.ofFn head) fun j => List.ofFn (rest j)) := by
    rw [List.ofFn_succ]
    simp
  rw [hcons, BitString.listXor_eq_ofFn_sum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, BitString.ofList_ofFn]

private theorem ggmEvalPuncWord_ofFinite_getD (n : ℕ) (pk : PuncturedKey n (F.d n))
    (x : BitString (F.d n)) :
    (GGM.ggmEvalPuncWord F.generator (.ofFinite pk) (List.ofFn x)).getD (F.R.wordZero n) =
      F.R.encodeElem n (spvoleEvalPunc (F.fixedGen n) (F.leafEquiv n) pk x) := by
  rw [ggmEvalPuncWord_ofFn_fixedGen]
  unfold spvoleEvalPunc
  cases ggmEvalPunc (F.fixedGen n) pk x with
  | none => exact F.R.wordZero_eq n
  | some z => simp [F.encodeElem_leafEquiv]

private theorem wordSubtreeLevelSum_eq (n : ℕ) (s : BitString n) {k : ℕ} (hk : k ≤ F.d n)
    (b : Bool) :
    F.wordSubtreeLevelSum n (List.ofFn s) k b =
      List.ofFn (spvoleSubtreeLevelSum (F.fixedGen n) s k b) := by
  simp only [wordSubtreeLevelSum, Nat.min_eq_left hk, BitString.enumList_eq_ofFn, List.map_ofFn]
  have hfn :
      ((fun p => GGM.child F.generator (GGM.eval F.generator (List.ofFn s) p) b) ∘
          fun i : Fin (2 ^ k) => List.ofFn ((BitString.equivFin k).symm i)) =
      fun i : Fin (2 ^ k) =>
        List.ofFn (BitString.block (F.fixedGen n (GGM.evalBits (F.fixedGen n) s
          ((BitString.equivFin k).symm i))) (finTwoEquiv.symm b)) :=
    funext fun i => by
      simp only [Function.comp_apply, ← ofFn_evalBits_fixedGen, ← ofFn_block_fixedGen]
  rw [hfn, BitString.listXor_eq_ofFn_sum]
  simp only [BitString.ofList_ofFn]
  exact congrArg List.ofFn (Equiv.sum_comp (BitString.equivFin k).symm
    fun p => BitString.block (F.fixedGen n (GGM.evalBits (F.fixedGen n) s p)) (finTwoEquiv.symm b))

/-- `F.wordLevelSums` agrees with `F.otFam.encodePairs` applied to `spvoleLevelSums`. -/
theorem wordLevelSums_eq (n : ℕ) (s : BitString n) :
    F.wordLevelSums n (List.ofFn s) =
      F.otFam.encodePairs n (spvoleLevelSums (F.fixedGen n) (F.d n) s) := by
  apply List.ext_getElem (by simp [wordLevelSums, BaseOTFamily.encodePairs])
  intro l hl _
  simp only [wordLevelSums, List.length_map, List.length_range] at hl
  simp only [wordLevelSums, BaseOTFamily.encodePairs, Equiv.refl_apply, List.getElem_map,
    List.getElem_range, List.getElem_ofFn, wordSubtreeLevelSum_eq F n s (Nat.le_of_lt hl),
    spvoleLevelSums_eq_sum]

/-- `F.wordSibSums` agrees with `spvoleSibSums` on canonical root seeds and punctured points. -/
theorem wordSibSums_eq (n : ℕ) (s : BitString n) (α : BitString (F.d n)) :
    F.wordSibSums n (List.ofFn s) (List.ofFn α) =
      List.ofFn fun l => List.ofFn (spvoleSibSums (F.fixedGen n) s α l) := by
  apply List.ext_getElem (by simp [wordSibSums])
  intro l hl _
  simp only [wordSibSums, List.length_map, List.length_range] at hl
  simp only [wordSibSums, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hl, ↓reduceDIte, Option.getD_some,
    wordSubtreeLevelSum_eq F n s (Nat.le_of_lt hl), spvoleSibSums, spvoleLevelSums_eq_sum]

private theorem map_range_wordSubtreeLevelSum_eq (n l m : ℕ) (hlm : l ≤ m) (hmd : m ≤ F.d n)
    (seeds : Fin m → BitString n) (b : Bool) :
    ((List.range l).map fun j =>
        F.wordSubtreeLevelSum n ((List.ofFn fun i => List.ofFn (seeds i)).getD j [])
          (l - 1 - j) b) =
      List.ofFn fun j : Fin l =>
        List.ofFn (spvoleSubtreeLevelSum (F.fixedGen n)
          (seeds ⟨j.val, lt_of_lt_of_le j.isLt hlm⟩) (l - 1 - j.val) b) := by
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [List.length_map, List.length_range] at hj
  have hjm : j < m := lt_of_lt_of_le hj hlm
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, hjm, ↓reduceDIte, Option.getD_some,
    wordSubtreeLevelSum_eq F n _ (show l - 1 - j ≤ F.d n by omega)]

/-- `F.wordSibSumsOfCopath` agrees with `spvoleSibSumsOfCopath` on `PuncturedKeyWord.ofFinite`.
-/
theorem wordSibSumsOfCopath_eq (n : ℕ) (pk : PuncturedKey n (F.d n)) :
    F.wordSibSumsOfCopath n (.ofFinite pk) =
      List.ofFn fun l => List.ofFn (spvoleSibSumsOfCopath (F.fixedGen n) pk l) := by
  apply List.ext_getElem (by simp [wordSibSumsOfCopath])
  intro l hl _
  simp only [wordSibSumsOfCopath, List.length_map, List.length_range] at hl
  simp only [wordSibSumsOfCopath, GGM.PuncturedKeyWord.ofFinite, List.getElem_map,
    List.getElem_range, List.getElem_ofFn]
  have hbit : (List.ofFn pk.puncturedPoint).getD l false = pk.puncturedPoint ⟨l, hl⟩ := by
    simp [List.getD_eq_getElem?_getD, hl]
  have hhead : (List.ofFn fun i => List.ofFn (pk.copath i)).getD l [] =
      List.ofFn (pk.copath ⟨l, hl⟩) := by simp [List.getD_eq_getElem?_getD, hl]
  rw [hbit, hhead, map_range_wordSubtreeLevelSum_eq F n l (F.d n) (Nat.le_of_lt hl) le_rfl
    pk.copath, listXor_cons_ofFn, ← spvoleSibSumsOfCopath_eq_sum (F.fixedGen n) pk ⟨l, hl⟩]

private theorem wordPeelCopath_eq (n : ℕ) (α : BitString (F.d n))
    (sibSums : Fin (F.d n) → BitString n) :
    F.wordPeelCopath n (List.ofFn α) (List.ofFn fun l => List.ofFn (sibSums l)) =
      .ofFinite (spvolePeelCopath (F.fixedGen n) α sibSums) := by
  let pk := spvolePeelCopath (F.fixedGen n) α sibSums
  have hfold : ∀ k (hk : k ≤ F.d n),
      (List.range k).foldl
          (F.wordPeelStep n (List.ofFn α) (List.ofFn fun l => List.ofFn (sibSums l))) [] =
        List.ofFn fun i : Fin k => List.ofFn (pk.copath ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hklt : k < F.d n := hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_lt hklt)]
      dsimp only [wordPeelStep]
      have hbit : (List.ofFn α).getD k false = α ⟨k, hklt⟩ := by
        simp [List.getD_eq_getElem?_getD, hklt]
      have hsib : (List.ofFn fun l => List.ofFn (sibSums l)).getD k [] =
          List.ofFn (sibSums ⟨k, hklt⟩) := by simp [List.getD_eq_getElem?_getD, hklt]
      rw [hbit, hsib, map_range_wordSubtreeLevelSum_eq F n k k le_rfl (Nat.le_of_lt hklt)
        (fun i => pk.copath ⟨i.val, lt_trans i.isLt hklt⟩), listXor_cons_ofFn,
        ← spvolePeelCopath_copath_eq_sum (F.fixedGen n) α sibSums ⟨k, hklt⟩]
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.length_append, List.length_ofFn, List.length_singleton] at hi
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp [hik]), List.getElem_ofFn, List.getElem_ofFn]
      · have hieq : i = k := by omega
        subst hieq
        rw [List.getElem_append_right (by simp), List.getElem_ofFn]
        simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
        rfl
  ext
  · simp [wordPeelCopath, GGM.PuncturedKeyWord.ofFinite, BitString.listRow_zero]
  · simp only [wordPeelCopath, GGM.PuncturedKeyWord.ofFinite, hfold (F.d n) le_rfl]
    rfl

/-- `F.wordTreeLeaves` agrees with `F.encodeFieldVec` on `fun x => F.leafEquiv n (GGM.evalBits …)`.
-/
theorem wordTreeLeaves_eq (n : ℕ) (s : BitString n) :
    F.wordTreeLeaves n (List.ofFn s) =
      F.encodeFieldVec n (fun x => F.leafEquiv n (GGM.evalBits (F.fixedGen n) s x)) :=
  map_enumList_eq_encodeFieldVec F n _ _ fun x => by
    rw [F.encodeElem_leafEquiv, ofFn_evalBits_fixedGen]

/-- `F.wordTreeMsgSum` agrees with `wBase - ∑ x, F.leafEquiv n (GGM.evalBits …)`. -/
theorem wordTreeMsgSum_eq (n : ℕ) (wBase : F.R.Carrier n) (s : BitString n) :
    F.wordTreeMsgSum n (F.R.encodeElem n wBase) (List.ofFn s) =
      F.R.encodeElem n (wBase - ∑ x : BitString (F.d n),
        F.leafEquiv n (GGM.evalBits (F.fixedGen n) s x)) := by
  rw [wordTreeMsgSum, F.wordTreeLeaves_eq n s, F.wordSum_encodeFieldVec n, F.R.wordSub_eq]

/-- `F.wordPuncLeavesAt` agrees with `F.encodeFieldVec` substituting `atVal` at `α`. -/
theorem wordPuncLeavesAt_eq (n : ℕ) (pk : PuncturedKey n (F.d n)) (α : BitString (F.d n))
    (atVal : F.R.Carrier n) :
    F.wordPuncLeavesAt n (.ofFinite pk) (List.ofFn α) (F.R.encodeElem n atVal) =
      F.encodeFieldVec n (fun x =>
        if x = α then atVal else spvoleEvalPunc (F.fixedGen n) (F.leafEquiv n) pk x) :=
  map_enumList_eq_encodeFieldVec F n _ _ fun x => by
    by_cases hx : x = α
    · subst hx; simp
    · have hne : (List.ofFn x == List.ofFn α) = false := by
        simp [List.ofFn_injective.eq_iff, hx]
      simp [hx, hne, ggmEvalPuncWord_ofFinite_getD]

/-- Summing `F.wordPuncLeavesAt … (F.R.wordZero n)` encodes the punctured sum off `α`. -/
theorem wordSum_puncLeavesAt_zero (n : ℕ) (pk : PuncturedKey n (F.d n))
    (α : BitString (F.d n)) :
    F.R.wordSum n (F.wordPuncLeavesAt n (.ofFinite pk) (List.ofFn α) (F.R.wordZero n)) =
      F.R.encodeElem n (∑ y ∈ Finset.univ.erase α,
        spvoleEvalPunc (F.fixedGen n) (F.leafEquiv n) pk y) := by
  rw [F.R.wordZero_eq n]
  change F.R.wordSum n (F.wordPuncLeavesAt n (.ofFinite pk) (List.ofFn α) (F.R.encodeElem n 0)) = _
  rw [wordPuncLeavesAt_eq, wordSum_encodeFieldVec]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ (fun x => if x = α then 0 else
      spvoleEvalPunc (F.fixedGen n) (F.leafEquiv n) pk x) (Finset.mem_univ α)]
  simp only [↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun y hy => by simp [(Finset.mem_erase.mp hy).1]

/-- `F.wordSenderOut` agrees with `F.encodeFieldVec` on `spvoleSenderOut`. -/
theorem wordSenderOut_eq (n : ℕ) (vBase : F.R.Carrier n) (α : BitString (F.d n))
    (sibSums : Fin (F.d n) → BitString n) (msgSum : F.R.Carrier n) :
    F.wordSenderOut n (F.R.encodeElem n vBase) (List.ofFn α)
        (List.ofFn fun l => List.ofFn (sibSums l)) (F.R.encodeElem n msgSum) =
      F.encodeFieldVec n
        (spvoleSenderOut (F.fixedGen n) (F.leafEquiv n) vBase α sibSums msgSum) := by
  unfold wordSenderOut spvoleSenderOut
  dsimp only
  rw [BitString.listRow_zero, BitString.ofList_ofFn, wordPeelCopath_eq, wordSum_puncLeavesAt_zero,
    F.R.wordSub_eq, F.R.wordSub_eq, wordPuncLeavesAt_eq]

end Core

/-! ### Polynomial-time certificates for word-level SPVOLE operations -/

/-- `BitString.enumList ∘ k` is polynomial-time computable whenever `k a ≤ d (param a)` and
`2 ^ d n` is polynomially bounded in `n`. -/
theorem _root_.Cslib.Crypto.Protocols.VOLE.poly_bitsEnumList_le {α : Type} {encIn : α ↪ List Bool}
    {d : ℕ → ℕ} (htwo : PolynomiallyBounded fun n => 2 ^ d n) {param k : α → ℕ}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) (hle : ∀ a, k a ≤ d (param a)) :
    ComputableInPolyTime (fun a => BitString.enumList (k a)) encIn (encList encBits) := by
  have hp : PolyBounded (fun a => (encIn a).length) param := by
    simpa only [encUnary_apply, List.length_replicate] using hparam.polyBounded_length
  exact ComputableInPolyTime.bitsEnumList_of_polyBounded hk
    ((PolyBounded.of_polynomiallyBounded_comp htwo hp).mono
      fun a => Nat.pow_le_pow_right two_pos (hle a))

section PolyTime

variable {F : SPVOLEFamily} {α : Type} {encIn : α ↪ List Bool}

private theorem poly_wordSubtreeLevelSum (hF : F.IsEfficient) {param k : α → ℕ}
    {seed : α → List Bool} {b : α → Bool} (hparam : ComputableInPolyTime param encIn encUnary)
    (hseed : ComputableInPolyTime seed encIn encBits)
    (hk : ComputableInPolyTime k encIn encUnary) (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun a => F.wordSubtreeLevelSum (param a) (seed a) (k a) (b a))
      encIn encBits := by
  have _ := hF.ot.d
  have _ := GGM.computableInPolyTime_eval hF.generator
  have _ := GGM.computableInPolyTime_child hF.generator
  have henum := poly_bitsEnumList_le hF.twoPowD hparam
    (k := fun a => min (k a) (F.d (param a))) (by polytime) (fun a => Nat.min_le_right _ _)
  have hstep : ComputableInPolyTime (fun ⟨a, p⟩ =>
      GGM.child F.generator (GGM.eval F.generator (seed a) p) (b a))
      (encProd encIn encBits) encBits := by polytime
  exact ComputableInPolyTime.bitsXorWithInput hparam (ComputableInPolyTime.mapWithInput henum hstep)

/-- `F.wordLevelSums` is polynomial-time computable when `F` is efficient. -/
theorem poly_wordLevelSums (hF : F.IsEfficient) {param : α → ℕ} {seed : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hseed : ComputableInPolyTime seed encIn encBits) :
    ComputableInPolyTime (fun a => F.wordLevelSums (param a) (seed a))
      encIn (encList encWordMsgPair) := by
  have _ := hF.ot.d
  have h0 := poly_wordSubtreeLevelSum hF (encIn := encProd encIn encUnary)
    (hparam.comp (.fst _ _)) (hseed.comp (.fst _ _)) (.snd _ _) (ComputableInPolyTime.const false)
  have h1 := poly_wordSubtreeLevelSum hF (encIn := encProd encIn encUnary)
    (hparam.comp (.fst _ _)) (hseed.comp (.fst _ _)) (.snd _ _) (ComputableInPolyTime.const true)
  exact ComputableInPolyTime.mapWithInput (by polytime) (encWordMsgPair_mk_polyTime h0 h1)

/-- `F.wordSibSums` is polynomial-time computable when `F` is efficient. -/
theorem poly_wordSibSums (hF : F.IsEfficient) {param : α → ℕ} {seed point : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hseed : ComputableInPolyTime seed encIn encBits)
    (hpoint : ComputableInPolyTime point encIn encBits) :
    ComputableInPolyTime (fun a => F.wordSibSums (param a) (seed a) (point a))
      encIn (encList encBits) := by
  have _ := hF.ot.d
  have hstep := poly_wordSubtreeLevelSum hF (encIn := encProd encIn encUnary)
    (hparam.comp (.fst _ _)) (hseed.comp (.fst _ _)) (.snd _ _)
    (by polytime : ComputableInPolyTime (fun ⟨a, l⟩ => !((point a).getD l false))
      (encProd encIn encUnary) encBool)
  exact ComputableInPolyTime.mapWithInput (by polytime) hstep

/-- `F.wordSibSumsOfCopath` is polynomial-time computable when `F` is efficient. -/
theorem poly_wordSibSumsOfCopath (hF : F.IsEfficient) {param : α → ℕ}
    {pk : α → GGM.PuncturedKeyWord} (hparam : ComputableInPolyTime param encIn encUnary)
    (hpk : ComputableInPolyTime pk encIn GGM.encPuncturedKeyWord) :
    ComputableInPolyTime (fun a => F.wordSibSumsOfCopath (param a) (pk a))
      encIn (encList encBits) := by
  have _ := hF.ot.d
  have _ := GGM.encPuncturedKeyWord_copath_polyTime hpk
  have _ := GGM.encPuncturedKeyWord_puncturedPoint_polyTime hpk
  let eL := encProd encIn encUnary
  have hinner := poly_wordSubtreeLevelSum hF (encIn := encProd eL encUnary)
    (param := fun ⟨⟨a, _⟩, _⟩ => param a) (seed := fun ⟨⟨a, _⟩, j⟩ => (pk a).copath.getD j [])
    (k := fun ⟨⟨_, l⟩, j⟩ => l - 1 - j)
    (b := fun ⟨⟨a, l⟩, _⟩ => !((pk a).puncturedPoint.getD l false))
    (by polytime) (by polytime) (by polytime) (by polytime)
  have hcontribs : ComputableInPolyTime (fun ⟨a, l⟩ => (List.range l).map fun j =>
      F.wordSubtreeLevelSum (param a) ((pk a).copath.getD j []) (l - 1 - j)
        (!((pk a).puncturedPoint.getD l false))) eL (encList encBits) :=
    ComputableInPolyTime.mapWithInput (by polytime) hinner
  have hhead : ComputableInPolyTime (fun ⟨a, l⟩ => (pk a).copath.getD l []) eL encBits := by
    polytime
  have hstep : ComputableInPolyTime (fun ⟨a, l⟩ =>
      BitString.listXor (param a) ((pk a).copath.getD l [] ::
        (List.range l).map fun j => F.wordSubtreeLevelSum (param a) ((pk a).copath.getD j [])
          (l - 1 - j) (!((pk a).puncturedPoint.getD l false)))) eL encBits :=
    ComputableInPolyTime.bitsXorWithInput (by polytime)
      ((ComputableInPolyTime.cons encBits).comp (hhead.prod hcontribs))
  exact ComputableInPolyTime.mapWithInput (by polytime) hstep

private theorem poly_wordPeelCopath (hF : F.IsEfficient) {param : α → ℕ} {point : α → List Bool}
    {sibSums : α → List (List Bool)} (hparam : ComputableInPolyTime param encIn encUnary)
    (hpoint : ComputableInPolyTime point encIn encBits)
    (hsib : ComputableInPolyTime sibSums encIn (encList encBits)) :
    ComputableInPolyTime (fun a => F.wordPeelCopath (param a) (point a) (sibSums a))
      encIn GGM.encPuncturedKeyWord := by
  have _ := hF.ot.d
  let ePar := encProd encUnary (encProd encBits (encList encBits))
  let eStep := encProd (encProd ePar (encList encBits)) encUnary
  have hinner := poly_wordSubtreeLevelSum hF (encIn := encProd eStep encUnary)
    (param := fun ⟨⟨⟨⟨n, _, _⟩, _⟩, _⟩, _⟩ => n)
    (seed := fun ⟨⟨⟨_, acc⟩, _⟩, j⟩ => acc.getD j [])
    (k := fun ⟨⟨_, l⟩, j⟩ => l - 1 - j)
    (b := fun ⟨⟨⟨⟨_, pt, _⟩, _⟩, l⟩, _⟩ => !(pt.getD l false))
    (by polytime) (by polytime) (by polytime) (by polytime)
  have hcontribs : ComputableInPolyTime
      (fun ⟨⟨⟨n, pt, _⟩, acc⟩, l⟩ => (List.range l).map fun j =>
        F.wordSubtreeLevelSum n (acc.getD j []) (l - 1 - j) (!(pt.getD l false)))
      eStep (encList encBits) := ComputableInPolyTime.mapWithInput (by polytime) hinner
  have hstep : ComputableInPolyTime
      (fun ⟨⟨⟨n, pt, sibs⟩, acc⟩, l⟩ => F.wordPeelStep n pt sibs acc l)
      eStep (encList encBits) := by
    have _ := hcontribs
    unfold wordPeelStep
    polytime
  have hp : PolyBounded (fun a => (encIn a).length) param := by
    simpa only [encUnary_apply, List.length_replicate] using hparam.polyBounded_length
  have hd : PolyBounded (fun a => (encIn a).length) (fun a => F.d (param a)) := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
      (hF.ot.d.comp hparam).polyBounded_length
  have hfold := (ComputableInPolyTime.foldlWith_spec
      (encP := ePar) (encA := encUnary) (encB := encList encBits) (encL := encList encUnary)
      (par := fun a => (param a, point a, sibSums a))
      (list := fun a => List.range (F.d (param a))) (init := fun _ => [])
      (step := fun ⟨n, pt, sibs⟩ acc l => F.wordPeelStep n pt sibs acc l)
      (by polytime) (by polytime) (by polytime) hstep
      (fun a consumed state => state.length = consumed.length ∧ ∀ w ∈ state, w.length = param a)
      (fun _ => ⟨rfl, by simp⟩)
      (fun a _ _ _ _ hinv => ⟨by simp [wordPeelStep, hinv.1], fun w hw => by
        simp only [wordPeelStep, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact hinv.2 w hw
        · exact BitString.length_listXor _ _⟩)
      (size := fun a => F.d (param a) * (2 * param a + 1))
      (by growth_poly)
      (fun a _ _ hpre hinv => length_encList_le_mul encBits
        (hinv.1 ▸ hpre.length_le.trans (by simp))
        fun w hw => by simp only [encBits_apply, hinv.2 w hw, le_rfl])).1
  exact GGM.encPuncturedKeyWord_mk_polyTime
    (ComputableInPolyTime.bitsRowWithInput (hF.ot.d.comp hparam) (.const 0) hpoint) hfold

/-- `F.wordTreeLeaves` is polynomial-time computable when `F` is efficient. -/
theorem poly_wordTreeLeaves (hF : F.IsEfficient) {param : α → ℕ} {seed : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hseed : ComputableInPolyTime seed encIn encBits) :
    ComputableInPolyTime (fun a => F.wordTreeLeaves (param a) (seed a))
      encIn (encList encBits) := by
  have _ := GGM.computableInPolyTime_eval hF.generator
  have hstep : ComputableInPolyTime (fun ⟨a, x⟩ => GGM.eval F.generator (seed a) x)
      (encProd encIn encBits) encBits := by polytime
  exact ComputableInPolyTime.mapWithInput
    (poly_bitsEnumList_le hF.twoPowD hparam (hF.ot.d.comp hparam) (fun _ => le_rfl)) hstep

/-- `F.wordTreeMsgSum` is polynomial-time computable when `F` is efficient. -/
theorem poly_wordTreeMsgSum (hF : F.IsEfficient) {param : α → ℕ} {wBase sC : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hwB : ComputableInPolyTime wBase encIn encBits)
    (hsC : ComputableInPolyTime sC encIn encBits) :
    ComputableInPolyTime (fun a => F.wordTreeMsgSum (param a) (wBase a) (sC a)) encIn encBits := by
  have _ := hF.ring.wordAdd
  have _ := hF.ring.wordNeg
  have _ := BitRingFamily.poly_wordSum hF.ring hparam (poly_wordTreeLeaves hF hparam hsC)
  unfold wordTreeMsgSum BitRingFamily.wordSub
  polytime

/-- `F.wordPuncLeavesAt` is polynomial-time computable when `F` is efficient. -/
theorem poly_wordPuncLeavesAt (hF : F.IsEfficient) {param : α → ℕ}
    {pk : α → GGM.PuncturedKeyWord} {αC atVal : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hpk : ComputableInPolyTime pk encIn GGM.encPuncturedKeyWord)
    (hαC : ComputableInPolyTime αC encIn encBits)
    (hat : ComputableInPolyTime atVal encIn encBits) :
    ComputableInPolyTime (fun a => F.wordPuncLeavesAt (param a) (pk a) (αC a) (atVal a))
      encIn (encList encBits) := by
  have _ := hF.ring.wordZero
  have _ := GGM.computableInPolyTime_ggmEvalPuncWord hF.generator
  have hstep : ComputableInPolyTime (fun ⟨a, x⟩ =>
      if x == αC a then atVal a
      else (GGM.ggmEvalPuncWord F.generator (pk a) x).getD (F.R.wordZero (param a)))
      (encProd encIn encBits) encBits := by polytime
  exact ComputableInPolyTime.mapWithInput
    (poly_bitsEnumList_le hF.twoPowD hparam (hF.ot.d.comp hparam) (fun _ => le_rfl)) hstep

/-- `F.wordSenderOut` is polynomial-time computable when `F` is efficient. -/
theorem poly_wordSenderOut (hF : F.IsEfficient) {param : α → ℕ}
    {vBase point msgSum : α → List Bool} {sibSums : α → List (List Bool)}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hvBase : ComputableInPolyTime vBase encIn encBits)
    (hpoint : ComputableInPolyTime point encIn encBits)
    (hsib : ComputableInPolyTime sibSums encIn (encList encBits))
    (hmsg : ComputableInPolyTime msgSum encIn encBits) :
    ComputableInPolyTime (fun a =>
      F.wordSenderOut (param a) (vBase a) (point a) (sibSums a) (msgSum a))
      encIn (encList encBits) := by
  have _ := hF.ring.wordAdd
  have _ := hF.ring.wordNeg
  have hαC := ComputableInPolyTime.bitsRowWithInput (hF.ot.d.comp hparam) (.const 0) hpoint
  have hpk := poly_wordPeelCopath hF hparam hαC hsib
  have hsum := BitRingFamily.poly_wordSum hF.ring hparam
    (poly_wordPuncLeavesAt hF hparam hpk hαC (hF.ring.wordZero.comp hparam))
  have hvAlpha : ComputableInPolyTime (fun a =>
      let αC := BitString.listRow (F.d (param a)) 0 (point a)
      let pk := F.wordPeelCopath (param a) αC (sibSums a)
      F.R.wordSub (param a) (F.R.wordSub (param a) (vBase a) (msgSum a))
        (F.R.wordSum (param a) (F.wordPuncLeavesAt (param a) pk αC (F.R.wordZero (param a)))))
      encIn encBits := by
    have _ := hsum
    unfold BitRingFamily.wordSub
    polytime
  exact poly_wordPuncLeavesAt hF hparam hpk hαC hvAlpha

end PolyTime

end SPVOLEFamily

end Cslib.Crypto.Protocols.VOLE
