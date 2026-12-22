/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Protocols.OT.BaseOT.Uniform
public import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE.ReverseSecurity
public import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE.UniformBase
public import CslibFrontier.Languages.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Game.HybridInterval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict-PPT Asymptotic Security of Reverse-Gilboa Base-VOLE

Lifts the concrete Reverse-Gilboa Base-VOLE protocol
(`CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE.lean`) and its fixed-parameter semi-honest
reductions (`CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE/ReverseSecurity.lean`, over any
dyadic finite commutative ring `BitRingFamily`, with no `CharP _ 2` or `Δ ≠ 0` restriction) to
uniform asymptotic families (`RevGilboaVOLEFamily`) over an `ExecBaseOTFamily`
(`CslibFrontier/Crypto/Protocols/OT/BaseOT/Uniform.lean`):

1. **Word records and encodings:** `WordRevGilboaReceiverView`, `WordRevGilboaSenderView`,
   `WordRevGilboaBlock`, `WordBlockOTSenderChal`, `WordBlockOTRecvChal`, and their framed
   encodings.
2. **Uniform reductions and simulators:** `revGilboaWordToOTSenderDist` and
   `revGilboaWordToOTRecvDist` wrap `revGilboaToOTSenderDist` and `revGilboaToOTRecvDist`;
   `wordRevGilboaReceiverSim` and `wordRevGilboaSenderSim` realize `revGilboaReceiverSim` and
   `revGilboaSenderSim` via `BitRingFamily.wordSampleAdditiveShares`. All four are certified
   uniform strict-PPT (`IsPPTOn`).
3. **Asymptotic headlines:** `negligible_corruptReceiverAdvantage_of_blockOTSenderInd` and
   `negligible_corruptSenderAdvantage_of_blockOTRecvInd` bound the declared-transcript /
   declared-state comparison games from `BlockOTSenderInd` / `BlockOTRecvInd` via
   `Game.advantage_hybrid_interval_le`, witnessed on growing `Fin (n + 1) → ZMod 2` at `Δ = 1`.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.WordRevGilboaReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.WordRevGilboaSenderView`,
  `Cslib.Crypto.Protocols.VOLE.WordRevGilboaBlock`,
  `Cslib.Crypto.Protocols.VOLE.WordBlockOTSenderChal`,
  `Cslib.Crypto.Protocols.VOLE.WordBlockOTRecvChal`: word-level Reverse-Gilboa view, hybrid-block,
  and block-indexed OT challenge records, with framed encodings (`encWordRevGilboaReceiverView`,
  `encWordRevGilboaSenderView`, `encWordRevGilboaBlock`, `encWordBlockOTSenderChal`,
  `encWordBlockOTRecvChal`), total polynomial-time view decoders (`decWordRevGilboaReceiverView`,
  `decWordRevGilboaSenderView`), and named compound input encodings (`encRevGilboaRecvInput`,
  `encRevGilboaSenderInput`, `encBlockOTSenderChalInput`, `encBlockOTRecvChalInput`).
* `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.IsEfficient`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.revGilboaWordToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.revGilboaWordToOTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.wordOtMul2BasisPairs`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.wordRevBlockReal`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.wordRevBlockSim`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.wordRevGilboaReceiverSim`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.wordRevGilboaSenderSim`: uniform Reverse-Gilboa
  family, reductions, shared Layer-1 word helpers, and word simulators.
* `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.BlockOTSenderInd`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.BlockOTRecvInd`: novel randomized-block
  semi-honest Base-OT security assumptions.

## Main results

* `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.wordOtMul2BasisPairs_eq`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.eval_wordRevBlockReal_false_eq`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.eval_wordRevBlockSim_false_eq`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.eval_wordRevBlockReal_true_eq`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.eval_wordRevBlockSim_true_eq`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.eval_wordRevGilboaReceiverSim_eq`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.eval_wordRevGilboaSenderSim_eq`: word-level
  and distributional agreement for the shared Layer-1 helpers and word simulators.
* `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.poly_wordOtMul2BasisPairs`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.isPPTOn_wordRevBlockReal`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.isPPTOn_wordRevBlockSim`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.isPPTOn_revGilboaWordToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.isPPTOn_revGilboaWordToOTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.isPPTOn_wordRevGilboaReceiverSim`,
  `Cslib.Crypto.Protocols.VOLE.RevGilboaVOLEFamily.isPPTOn_wordRevGilboaSenderSim`: uniform
  polynomial-time and strict-PPT certificates for the shared helpers, reductions, and simulators.
* `RevGilboaVOLEFamily.negligible_corruptReceiverAdvantage_of_blockOTSenderInd`,
  `RevGilboaVOLEFamily.negligible_corruptSenderAdvantage_of_blockOTRecvInd`:
  uniform asymptotic Reverse-Gilboa Base-VOLE security headlines.
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.OT Cslib.Probability
open Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ## 1. Word-Level Reverse-Gilboa Records and Framed Encodings -/

section ReverseWordRecords

/-- Word-encoded corrupted VOLE-Receiver view for Reverse-Gilboa Base-VOLE. -/
@[ext] structure WordRevGilboaReceiverView where
  /-- Receiver scalar `Δ`. -/
  delta : List Bool
  /-- Mask matrix `r`. -/
  r : List (List (List Bool))
  /-- Per-block OT-Sender transcripts. -/
  trOT : List (List Bool)
  /-- Receiver share `w`. -/
  w : List (List Bool)
  deriving DecidableEq

/-- Word-encoded corrupted VOLE-Sender view for Reverse-Gilboa Base-VOLE. -/
@[ext] structure WordRevGilboaSenderView where
  /-- Per-block choice bit vectors `γ`. -/
  γ : List (List Bool)
  /-- Per-block chosen OT messages. -/
  chosen : List (List (List Bool))
  /-- Per-block OT-Receiver transcripts. -/
  trOT : List (List Bool)
  /-- Sender share `v`. -/
  v : List (List Bool)
  deriving DecidableEq

/-- Word-encoded block-indexed OT-Sender challenge `(blockIdx, masks, m, trS, chosen)` for
Reverse-Gilboa. -/
@[ext] structure WordBlockOTSenderChal where
  /-- Challenged VOLE block index `j`. -/
  blockIdx : ℕ
  /-- Additive masks `r_j` for block `j`. -/
  masks : List (List Bool)
  /-- OT-Sender message pairs `m`. -/
  m : List WordMsgPair
  /-- OT-Sender transcript `trS`. -/
  trS : List Bool
  /-- Receiver's chosen messages. -/
  chosen : List (List Bool)
  deriving DecidableEq

/-- Word-encoded block-indexed OT-Receiver challenge `(blockIdx, masks, m, chosen, trR)` for
Reverse-Gilboa. -/
@[ext] structure WordBlockOTRecvChal where
  /-- Challenged VOLE block index `j`. -/
  blockIdx : ℕ
  /-- Additive masks `r_j` for block `j`. -/
  masks : List (List Bool)
  /-- OT-Sender message pairs `m`. -/
  m : List WordMsgPair
  /-- Receiver's chosen messages. -/
  chosen : List (List Bool)
  /-- OT-Receiver transcript `trR`. -/
  trR : List Bool
  deriving DecidableEq

/-- Word-encoded single Reverse-Gilboa hybrid block `(row, trOT, share)`. -/
@[ext] structure WordRevGilboaBlock where
  /-- Block row vector (`masks` for receiver, `chosen` for sender). -/
  row : List (List Bool)
  /-- Block OT transcript. -/
  trOT : List Bool
  /-- Block VOLE share (`shareV` for receiver, `shareW` for sender). -/
  share : List Bool
  deriving DecidableEq

/-- Framed encoding and total polynomial-time decoder for `WordRevGilboaReceiverView` in field
order `delta, r, trOT, w`: the first three fields are length-framed via `encProd`, and `w` is
trailing. -/
dec_structure encWordRevGilboaReceiverView decWordRevGilboaReceiverView :
    WordRevGilboaReceiverView where
  delta : Decoder.bits, r : (Decoder.list (Decoder.list Decoder.bits)),
  trOT : (Decoder.list Decoder.bits), w : (Decoder.list Decoder.bits)

/-- Framed encoding and total polynomial-time decoder for `WordRevGilboaSenderView` in field order
`γ, chosen, trOT, v`: the first three fields are length-framed via `encProd`, and `v` is
trailing. -/
dec_structure encWordRevGilboaSenderView decWordRevGilboaSenderView : WordRevGilboaSenderView where
  γ : (Decoder.list Decoder.bits), chosen : (Decoder.list (Decoder.list Decoder.bits)),
  trOT : (Decoder.list Decoder.bits), v : (Decoder.list Decoder.bits)

/-- Framed encoding of `WordRevGilboaBlock` in field order `row, trOT, share`: `row`
(`encList encBits`) and `trOT` (`encBits`) are length-framed via `encProd`, and `share`
(`encBits`) is trailing. -/
enc_structure encWordRevGilboaBlock : WordRevGilboaBlock where
  row : (encList encBits), trOT : encBits, share : encBits

/-- Framed `WordBlockOTSenderChal` encoding: unary `blockIdx` (`encUnary`), `masks`, `m`, `trS`,
and trailing `chosen` (the first four fields are length-framed via `encProd`). -/
enc_structure encWordBlockOTSenderChal : WordBlockOTSenderChal where
  blockIdx : encUnary, masks : (encList encBits), m : (encList encWordMsgPair),
  trS : encBits, chosen : (encList encBits)

/-- Framed `WordBlockOTRecvChal` encoding: unary `blockIdx` (`encUnary`), `masks`, `m`, `chosen`,
and trailing `trR` (the first four fields are length-framed via `encProd`). -/
enc_structure encWordBlockOTRecvChal : WordBlockOTRecvChal where
  blockIdx : encUnary, masks : (encList encBits), m : (encList encWordMsgPair),
  chosen : (encList encBits), trR : encBits

/-- Framed encoding of `(1ⁿ, (WordVOLECorr, WordRevGilboaReceiverView))`: `n` (`encUnary`) is
length-framed via `encProd` ahead of the `encProd`-framed correlation/view pair. -/
abbrev encRevGilboaRecvInput :
    ℕ × (WordVOLECorr × WordRevGilboaReceiverView) ↪ List Bool :=
  encProd encUnary (encProd encWordVOLECorr encWordRevGilboaReceiverView)

/-- Framed encoding of `(1ⁿ, (WordRevGilboaSenderView, WordVOLECorr))`: `n` (`encUnary`) is
length-framed via `encProd` ahead of the `encProd`-framed view/correlation pair. -/
abbrev encRevGilboaSenderInput :
    ℕ × (WordRevGilboaSenderView × WordVOLECorr) ↪ List Bool :=
  encProd encUnary (encProd encWordRevGilboaSenderView encWordVOLECorr)

/-- Framed encoding of `(1ⁿ, chal)` for block-indexed OT-Sender challenges: `n` (`encUnary`) is
length-framed via `encProd`, and `chal` (`encWordBlockOTSenderChal`) is trailing. -/
abbrev encBlockOTSenderChalInput : ℕ × WordBlockOTSenderChal ↪ List Bool :=
  encProd encUnary encWordBlockOTSenderChal

/-- Framed encoding of `(1ⁿ, chal)` for block-indexed OT-Receiver challenges: `n` (`encUnary`) is
length-framed via `encProd`, and `chal` (`encWordBlockOTRecvChal`) is trailing. -/
abbrev encBlockOTRecvChalInput : ℕ × WordBlockOTRecvChal ↪ List Bool :=
  encProd encUnary encWordBlockOTRecvChal

end ReverseWordRecords

/-! ## 2. Uniform Reverse-Gilboa Base-VOLE Family -/

/-- Uniform asymptotic Reverse-Gilboa Base-VOLE family over an arbitrary dyadic finite commutative
ring family `R` (no `CharP _ 2` restriction) and a growing-batch `ExecBaseOTFamily` over
`R.Carrier n`. -/
structure RevGilboaVOLEFamily where
  /-- Growing dyadic commutative ring family. -/
  R : BitRingFamily
  /-- Growing-batch Base-OT family over `R.Carrier n` with word-level execution. -/
  otFam : ExecBaseOTFamily R.Carrier R.bitLen R.equiv
  /-- Nonzero batch size at every parameter `n`. -/
  [dNeZero : ∀ n, NeZero (otFam.d n)]
  /-- VOLE length `t n`. -/
  t : ℕ → ℕ
  /-- Additive basis `pow2 n : Fin (otFam.d n) → R.Carrier n`. -/
  pow2 : ∀ n, Fin (otFam.d n) → R.Carrier n
  /-- Word-level basis list matching `pow2 n`. -/
  wordPow2 : ℕ → List (List Bool)
  /-- Agreement of `wordPow2` with `pow2`. -/
  wordPow2_eq : ∀ n, wordPow2 n = R.encodeVec n (pow2 n)

attribute [instance] RevGilboaVOLEFamily.dNeZero

namespace RevGilboaVOLEFamily

/-- Uniform strict-PPT efficiency bundle for a `RevGilboaVOLEFamily`. -/
structure IsEfficient (F : RevGilboaVOLEFamily) : Prop where
  /-- Ring arithmetic is polynomial-time. -/
  ring : F.R.IsEfficient
  /-- Underlying `ExecBaseOTFamily` is uniform strict-PPT. -/
  ot : F.otFam.IsEfficient
  /-- `t` is unary-polytime computable. -/
  t : ComputableInPolyTime F.t encUnary encUnary
  /-- `wordPow2` is polytime computable. -/
  wordPow2 : ComputableInPolyTime F.wordPow2 encUnary (encList encBits)

/-- Encode a typed `RevGilboaReceiverView` into `WordRevGilboaReceiverView`. -/
@[expose] def encodeReceiverView (F : RevGilboaVOLEFamily) (n : ℕ)
    (v : RevGilboaReceiverView (F.otFam.d n) (F.t n) (F.R.Carrier n) (List Bool)) :
    WordRevGilboaReceiverView :=
  ⟨F.R.encodeElem n v.delta, List.ofFn fun j => F.R.encodeVec n (v.masks j),
    List.ofFn v.trOT, F.R.encodeVec n v.w⟩

/-- Encode a typed `RevGilboaSenderView` into `WordRevGilboaSenderView`. -/
@[expose] def encodeSenderView (F : RevGilboaVOLEFamily) (n : ℕ)
    (v : RevGilboaSenderView (F.otFam.d n) (F.t n) (F.R.Carrier n) (List Bool)) :
    WordRevGilboaSenderView :=
  ⟨List.ofFn fun j => List.ofFn (v.uBits j), List.ofFn fun j => F.R.encodeVec n (v.otChosen j),
    List.ofFn v.trOT, F.R.encodeVec n v.v⟩

/-- Typed scalar `Δ` decoded from a word schedule `delta : ℕ → List Bool`. -/
@[expose] def typedDelta (F : RevGilboaVOLEFamily) (delta : ℕ → List Bool) (n : ℕ) :
    F.R.Carrier n :=
  F.R.decodeElem n (delta n)

/-- Typed per-block choice bit vectors decoded from `γ : ℕ → List (List Bool)`. -/
@[expose] def typedGamma (F : RevGilboaVOLEFamily) (γ : ℕ → List (List Bool)) (n : ℕ) :
    Fin (F.t n) → Fin (F.otFam.d n) → Bool :=
  fun j => BitString.ofList (F.otFam.d n) ((γ n).getD j.val [])

/-- Bridge from a word-level Reverse-Gilboa receiver distinguisher to a typed distinguisher. -/
@[expose] def typedRecvDist (F : RevGilboaVOLEFamily)
    (D : ℕ → WordVOLECorr × WordRevGilboaReceiverView → ProbComp Bool) (n : ℕ) :
    VOLECorrelation (F.R.Carrier n) (F.t n) ×
      RevGilboaReceiverView (F.otFam.d n) (F.t n) (F.R.Carrier n) (List Bool) → ProbComp Bool :=
  fun p => D n (F.R.encodeVOLECorr n p.1, F.encodeReceiverView n p.2)

/-- Bridge from a word-level Reverse-Gilboa sender distinguisher to a typed distinguisher. -/
@[expose] def typedSenderDist (F : RevGilboaVOLEFamily)
    (D : ℕ → WordRevGilboaSenderView × WordVOLECorr → ProbComp Bool) (n : ℕ) :
    RevGilboaSenderView (F.otFam.d n) (F.t n) (F.R.Carrier n) (List Bool) ×
      VOLECorrelation (F.R.Carrier n) (F.t n) → ProbComp Bool :=
  fun p => D n (F.encodeSenderView n p.1, F.R.encodeVOLECorr n p.2)

/-- Uniform block-indexed corrupted-Receiver OT-Sender reduction directly applying
`revGilboaToOTSenderDist`. -/
@[expose] noncomputable def revGilboaWordToOTSenderDist (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool))
    (D : ℕ → WordVOLECorr × WordRevGilboaReceiverView → ProbComp Bool)
    (n : ℕ) (input : WordBlockOTSenderChal) : ProbComp Bool :=
  if hj : input.blockIdx < F.t n then
    revGilboaToOTSenderDist (F.pow2 n) (F.otFam.ot n) (F.otFam.simOTS n) (F.typedDelta delta n)
      (F.typedGamma γ n) (F.typedRecvDist D n) ⟨input.blockIdx, hj⟩
      (F.R.decodeVec n (F.otFam.d n) input.masks)
      (input.trS, F.R.decodeVec n (F.otFam.d n) input.chosen)
  else pure false

/-- Uniform block-indexed corrupted-Sender OT-Receiver reduction directly applying
`revGilboaToOTRecvDist`. -/
@[expose] noncomputable def revGilboaWordToOTRecvDist (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool))
    (D : ℕ → WordRevGilboaSenderView × WordVOLECorr → ProbComp Bool)
    (n : ℕ) (input : WordBlockOTRecvChal) : ProbComp Bool :=
  if hj : input.blockIdx < F.t n then
    revGilboaToOTRecvDist (F.pow2 n) (F.otFam.ot n) (F.otFam.simOTR n) (F.typedDelta delta n)
      (F.typedGamma γ n) (F.typedSenderDist D n) ⟨input.blockIdx, hj⟩
      (F.R.decodeVec n (F.otFam.d n) input.masks)
      (F.R.decodeVec n (F.otFam.d n) input.chosen, input.trR)
  else pure false

/-- Word-level basis-OT message pairs matching `otMul2BasisPairs`. -/
def wordOtMul2BasisPairs (F : RevGilboaVOLEFamily) (n : ℕ)
    (deltaW : List Bool) (rW : List (List Bool)) : List WordMsgPair :=
  let pow2W := F.wordPow2 n
  (List.range (F.otFam.d n)).map fun i =>
    let ri := rW.getD i (F.R.wordZero n)
    let p2i := pow2W.getD i (F.R.wordZero n)
    WordMsgPair.mk (F.R.wordNeg n ri) (F.R.wordSub n (F.R.wordMul n deltaW p2i) ri)

/-- Word-level corrupted VOLE-Receiver simulator matching `revGilboaReceiverSim`. -/
noncomputable def wordRevGilboaReceiverSim (F : RevGilboaVOLEFamily) (n : ℕ)
    (delta : List Bool) (w : List (List Bool)) : ProbComp WordRevGilboaReceiverView := do
  let deltaC := BitString.listRow (F.R.bitLen n) 0 delta
  let wC := F.R.wordCanonVec n (F.t n) w
  let r ← (List.range (F.t n)).mapM fun j =>
    F.R.wordSampleAdditiveShares n (F.otFam.d n) (wC.getD j (F.R.wordZero n))
  let trOT ← (List.range (F.t n)).mapM fun j =>
    F.otFam.wordSimOTS n (wordOtMul2BasisPairs F n deltaC (r.getD j []))
  return ⟨deltaC, r, trOT, wC⟩

/-- Word-level corrupted VOLE-Sender simulator matching `revGilboaSenderSim`. -/
noncomputable def wordRevGilboaSenderSim (F : RevGilboaVOLEFamily) (n : ℕ)
    (γ : List (List Bool)) (v : List (List Bool)) : ProbComp WordRevGilboaSenderView := do
  let γC := (List.range (F.t n)).map fun j => BitString.listRow (F.otFam.d n) 0 (γ.getD j [])
  let vC := F.R.wordCanonVec n (F.t n) v
  let chosen ← (List.range (F.t n)).mapM fun j =>
    F.R.wordSampleAdditiveShares n (F.otFam.d n) (F.R.wordNeg n (vC.getD j (F.R.wordZero n)))
  let trOT ← (List.range (F.t n)).mapM fun j =>
    F.otFam.wordSimOTR n (γC.getD j []) (chosen.getD j [])
  return ⟨γC, chosen, trOT, vC⟩

/-- Word-level real single-block Reverse-Gilboa hybrid program (`isSender` selects sender view). -/
noncomputable def wordRevBlockReal (F : RevGilboaVOLEFamily) (isSender : Bool) (n : ℕ)
    (deltaC : List Bool) (γk : List Bool) : ProbComp WordRevGilboaBlock := do
  let rk ← (List.range (F.otFam.d n)).mapM fun _ => BitString.sampleList (F.R.bitLen n)
  let res ← F.otFam.wordExec n (wordOtMul2BasisPairs F n deltaC rk) γk
  return if isSender then ⟨res.chosen, res.trR, F.R.wordSum n rk⟩
    else ⟨rk, res.trS, F.R.wordNeg n (F.R.wordSum n res.chosen)⟩

/-- Word-level simulated single-block Reverse-Gilboa hybrid program. -/
noncomputable def wordRevBlockSim (F : RevGilboaVOLEFamily) (isSender : Bool) (n : ℕ)
    (deltaC : List Bool) (γk : List Bool) : ProbComp WordRevGilboaBlock :=
  if isSender then do
    let vk ← BitString.sampleList (F.R.bitLen n)
    let chosenk ← F.R.wordSampleAdditiveShares n (F.otFam.d n) (F.R.wordNeg n vk)
    let trR ← F.otFam.wordSimOTR n γk chosenk
    let uK := F.R.wordToDelta n (F.otFam.d n) (F.wordPow2 n) γk
    return ⟨chosenk, trR, F.R.wordAdd n (F.R.wordMul n uK deltaC) vk⟩
  else do
    let wk ← BitString.sampleList (F.R.bitLen n)
    let rk ← F.R.wordSampleAdditiveShares n (F.otFam.d n) wk
    let trS ← F.otFam.wordSimOTS n (wordOtMul2BasisPairs F n deltaC rk)
    let uK := F.R.wordToDelta n (F.otFam.d n) (F.wordPow2 n) γk
    return ⟨rk, trS, F.R.wordSub n wk (F.R.wordMul n uK deltaC)⟩

private noncomputable def wordRevHybridBlocks (F : RevGilboaVOLEFamily) (isSender : Bool)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool)) (n j : ℕ)
    (chalBlock : WordRevGilboaBlock) : ProbComp (List WordRevGilboaBlock) :=
  let deltaC := BitString.listRow (F.R.bitLen n) 0 (delta n)
  (List.range (F.t n)).mapM fun k =>
    let γk := BitString.listRow (F.otFam.d n) 0 ((γ n).getD k [])
    if k < j then wordRevBlockSim F isSender n deltaC γk
    else if k = j then pure chalBlock
    else wordRevBlockReal F isSender n deltaC γk

private noncomputable def wordRevOTSenderReduction (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool))
    (D : ℕ → WordVOLECorr × WordRevGilboaReceiverView → ProbComp Bool)
    (n : ℕ) (input : WordBlockOTSenderChal) : ProbComp Bool :=
  if input.blockIdx < F.t n then do
    let deltaC := BitString.listRow (F.R.bitLen n) 0 (delta n)
    let rjC := F.R.wordCanonVec n (F.otFam.d n) input.masks
    let chC := F.R.wordCanonVec n (F.otFam.d n) input.chosen
    let chalBlock : WordRevGilboaBlock :=
      ⟨rjC, input.trS, F.R.wordNeg n (F.R.wordSum n chC)⟩
    let blocks ← wordRevHybridBlocks F false delta γ n input.blockIdx chalBlock
    let γC := (List.range (F.t n)).map fun k =>
      BitString.listRow (F.otFam.d n) 0 ((γ n).getD k [])
    let rMat := blocks.map WordRevGilboaBlock.row
    let wVec := rMat.map (F.R.wordSum n)
    let uVec := γC.map fun γk => F.R.wordToDelta n (F.otFam.d n) (F.wordPow2 n) γk
    let vVec := blocks.map WordRevGilboaBlock.share
    let trOT := blocks.map WordRevGilboaBlock.trOT
    D n (⟨uVec, vVec, deltaC, wVec⟩, ⟨deltaC, rMat, trOT, wVec⟩)
  else pure false

private noncomputable def wordRevOTRecvReduction (F : RevGilboaVOLEFamily) (delta : ℕ → List Bool)
    (γ : ℕ → List (List Bool))
    (D : ℕ → WordRevGilboaSenderView × WordVOLECorr → ProbComp Bool)
    (n : ℕ) (input : WordBlockOTRecvChal) : ProbComp Bool :=
  if input.blockIdx < F.t n then do
    let deltaC := BitString.listRow (F.R.bitLen n) 0 (delta n)
    let rjC := F.R.wordCanonVec n (F.otFam.d n) input.masks
    let chC := F.R.wordCanonVec n (F.otFam.d n) input.chosen
    let chalBlock : WordRevGilboaBlock := ⟨chC, input.trR, F.R.wordSum n rjC⟩
    let blocks ← wordRevHybridBlocks F true delta γ n input.blockIdx chalBlock
    let γC := (List.range (F.t n)).map fun k =>
      BitString.listRow (F.otFam.d n) 0 ((γ n).getD k [])
    let chosenMat := blocks.map WordRevGilboaBlock.row
    let vVec := chosenMat.map fun row => F.R.wordNeg n (F.R.wordSum n row)
    let uVec := γC.map fun γk => F.R.wordToDelta n (F.otFam.d n) (F.wordPow2 n) γk
    let wVec := blocks.map WordRevGilboaBlock.share
    let trOT := blocks.map WordRevGilboaBlock.trOT
    D n (⟨γC, chosenMat, trOT, vVec⟩, ⟨uVec, vVec, deltaC, wVec⟩)
  else pure false

/-! ## 3. Distributional Bridges for Word Reductions and Simulators -/

/-- Word-level basis-OT pair encoding matches `otMul2BasisPairs`. -/
theorem wordOtMul2BasisPairs_eq (F : RevGilboaVOLEFamily) (n : ℕ)
    (delta : F.R.Carrier n) (r : Fin (F.otFam.d n) → F.R.Carrier n) :
    wordOtMul2BasisPairs F n (F.R.encodeElem n delta) (F.R.encodeVec n r) =
      F.otFam.encodePairs n (otMul2BasisPairs (R := F.R.Carrier n) (F.pow2 n) delta r) := by
  apply List.ext_getElem (by simp [wordOtMul2BasisPairs, BaseOTFamily.encodePairs])
  intro i hi _
  simp only [wordOtMul2BasisPairs, List.length_map, List.length_range] at hi
  simp only [wordOtMul2BasisPairs, BaseOTFamily.encodePairs, List.getElem_map,
    List.getElem_range, List.getElem_ofFn, F.wordPow2_eq, BitRingFamily.encodeVec,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
  congr 1
  · simp only [BitRingFamily.encodeElem, otMul2BasisPairs, Bool.false_eq_true, ↓reduceIte,
      zero_sub]
    exact F.R.wordNeg_eq n (r ⟨i, hi⟩)
  · simp only [BitRingFamily.encodeElem, F.R.wordMul_eq, otMul2BasisPairs, ↓reduceIte]
    exact F.R.wordSub_eq n (delta * F.pow2 n ⟨i, hi⟩) (r ⟨i, hi⟩)

/-- Distributional agreement of `wordRevBlockReal false` with `revGilboaRecvBlockReal`. -/
theorem eval_wordRevBlockReal_false_eq (F : RevGilboaVOLEFamily) (n : ℕ)
    (delta : F.R.Carrier n) (γk : Fin (F.otFam.d n) → Bool) :
    ProbComp.eval (wordRevBlockReal F false n (F.R.encodeElem n delta) (List.ofFn γk)) =
      (ProbComp.eval (revGilboaRecvBlockReal (F.pow2 n) (F.otFam.ot n) delta γk)).map fun b =>
        ⟨F.R.encodeVec n b.masks, b.trOT, F.R.encodeElem n b.shareV⟩ := by
  simp only [wordRevBlockReal, revGilboaRecvBlockReal, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    F.R.eval_sampleVec_eq_uniform n (F.otFam.d n), PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun rk => ?_)
  rw [wordOtMul2BasisPairs_eq, BaseOTFamily.encodePairs, F.otFam.eval_wordExec_eq, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun res => ?_)
  have hsum : F.R.wordSum n (List.ofFn fun i => List.ofFn (F.R.equiv n (res.chosen i))) =
      List.ofFn (F.R.equiv n (∑ i, res.chosen i)) := F.R.wordSum_encodeVec n res.chosen
  simp only [Function.comp_def, PMF.pure_map, hsum, F.R.wordNeg_eq, BitRingFamily.encodeElem]

/-- Distributional agreement of `wordRevBlockSim false` with `revGilboaRecvBlockSim`. -/
theorem eval_wordRevBlockSim_false_eq (F : RevGilboaVOLEFamily) (n : ℕ)
    (delta : F.R.Carrier n) (γk : Fin (F.otFam.d n) → Bool) :
    ProbComp.eval (wordRevBlockSim F false n (F.R.encodeElem n delta) (List.ofFn γk)) =
      (ProbComp.eval (revGilboaRecvBlockSim (F.pow2 n) (F.otFam.simOTS n) delta γk)).map fun b =>
        ⟨F.R.encodeVec n b.masks, b.trOT, F.R.encodeElem n b.shareV⟩ := by
  simp only [wordRevBlockSim, revGilboaRecvBlockSim, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, F.R.eval_sampleList_eq_uniform n,
    PMF.bind_map, Function.comp_def, F.R.eval_wordSampleAdditiveShares_eq]
  refine congrArg (PMF.bind _) (funext fun wk => congrArg (PMF.bind _) (funext fun rk => ?_))
  rw [wordOtMul2BasisPairs_eq, BaseOTFamily.encodePairs, F.otFam.eval_wordSimOTS_eq]
  refine congrArg (PMF.bind _) (funext fun trS => ?_)
  simp only [PMF.pure_map, F.wordPow2_eq, F.R.wordToDelta_eq, BitRingFamily.encodeElem,
    F.R.wordMul_eq, BitRingFamily.wordSub, F.R.wordNeg_eq, F.R.wordAdd_eq, sub_eq_add_neg]

/-- Distributional agreement of `wordRevBlockReal true` with `revGilboaSendBlockReal`. -/
theorem eval_wordRevBlockReal_true_eq (F : RevGilboaVOLEFamily) (n : ℕ)
    (delta : F.R.Carrier n) (γk : Fin (F.otFam.d n) → Bool) :
    ProbComp.eval (wordRevBlockReal F true n (F.R.encodeElem n delta) (List.ofFn γk)) =
      (ProbComp.eval (revGilboaSendBlockReal (F.pow2 n) (F.otFam.ot n) delta γk)).map fun b =>
        ⟨F.R.encodeVec n b.chosen, b.trOT, F.R.encodeElem n b.shareW⟩ := by
  simp only [wordRevBlockReal, revGilboaSendBlockReal, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, F.R.eval_sampleVec_eq_uniform n (F.otFam.d n), PMF.bind_map,
    Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun rk => ?_)
  rw [wordOtMul2BasisPairs_eq, BaseOTFamily.encodePairs, F.otFam.eval_wordExec_eq, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun res => ?_)
  rw [F.R.wordSum_encodeVec]
  simp only [Function.comp_def, PMF.pure_map, BitRingFamily.encodeVec, BitRingFamily.encodeElem]

/-- Distributional agreement of `wordRevBlockSim true` with `revGilboaSendBlockSim`. -/
theorem eval_wordRevBlockSim_true_eq (F : RevGilboaVOLEFamily) (n : ℕ)
    (delta : F.R.Carrier n) (γk : Fin (F.otFam.d n) → Bool) :
    ProbComp.eval (wordRevBlockSim F true n (F.R.encodeElem n delta) (List.ofFn γk)) =
      (ProbComp.eval (revGilboaSendBlockSim (F.pow2 n) (F.otFam.simOTR n) delta γk)).map fun b =>
        ⟨F.R.encodeVec n b.chosen, b.trOT, F.R.encodeElem n b.shareW⟩ := by
  simp only [wordRevBlockSim, revGilboaSendBlockSim, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, F.R.eval_sampleList_eq_uniform n, PMF.bind_map,
    Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun vk => ?_)
  rw [show F.R.wordNeg n (F.R.encodeElem n vk) = F.R.encodeElem n (-vk) from F.R.wordNeg_eq n vk,
    F.R.eval_wordSampleAdditiveShares_eq, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun chosenk => ?_)
  simp only [Function.comp_def, BitRingFamily.encodeVec, BitRingFamily.encodeElem,
    F.otFam.eval_wordSimOTR_eq]
  refine congrArg (PMF.bind _) (funext fun trR => ?_)
  simp only [PMF.pure_map, F.wordPow2_eq, F.R.wordToDelta_eq, BitRingFamily.encodeElem,
    F.R.wordMul_eq, F.R.wordAdd_eq]

private theorem wordCanonGamma_eq (F : RevGilboaVOLEFamily) (n : ℕ) (γ : List (List Bool)) :
    ((List.range (F.t n)).map fun k => BitString.listRow (F.otFam.d n) 0 (γ.getD k [])) =
      List.ofFn fun k : Fin (F.t n) =>
        List.ofFn (BitString.ofList (F.otFam.d n) (γ.getD k.val [])) := by
  apply List.ext_getElem (by simp)
  intro k hk _
  simp only [List.length_map, List.length_range] at hk
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, BitString.listRow_zero]

private theorem eval_wordRevOTSenderReduction_eq (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool))
    (D : ℕ → WordVOLECorr × WordRevGilboaReceiverView → ProbComp Bool)
    (n : ℕ) (input : WordBlockOTSenderChal) :
    ProbComp.eval (wordRevOTSenderReduction F delta γ D n input) =
      ProbComp.eval (F.revGilboaWordToOTSenderDist delta γ D n input) := by
  rcases input with ⟨j, rj, m, trS, chosen⟩
  unfold wordRevOTSenderReduction wordRevHybridBlocks revGilboaWordToOTSenderDist
  by_cases hj : j < F.t n
  · simp only [hj, ↓reduceIte, ↓reduceDIte, revGilboaToOTSenderDist, ProbComp.eval_bind]
    have hdel : BitString.listRow (F.R.bitLen n) 0 (delta n) =
        F.R.encodeElem n (F.typedDelta delta n) := (F.R.encodeElem_decodeElem_eq_listRow n _).symm
    let tReal := fun k => revGilboaRecvBlockReal (F.pow2 n) (F.otFam.ot n) (F.typedDelta delta n)
      (F.typedGamma γ n k)
    let tSim := fun k => revGilboaRecvBlockSim (F.pow2 n) (F.otFam.simOTS n) (F.typedDelta delta n)
      (F.typedGamma γ n k)
    let blk : RevGilboaRecvBlock (F.otFam.d n) (F.R.Carrier n) (List Bool) :=
      ⟨F.R.decodeVec n (F.otFam.d n) rj, trS,
        -(∑ i : Fin (F.otFam.d n), F.R.decodeVec n (F.otFam.d n) chosen i)⟩
    have hblocks := Game.eval_mapM_range_hybrid_eq_pi_update hj
      (wSim := fun k => wordRevBlockSim F false n (F.R.encodeElem n (F.typedDelta delta n))
        (BitString.listRow (F.otFam.d n) 0 ((γ n).getD k [])))
      (wChal := fun _ => pure ⟨F.R.wordCanonVec n (F.otFam.d n) rj, trS,
        F.R.wordNeg n (F.R.wordSum n (F.R.wordCanonVec n (F.otFam.d n) chosen))⟩)
      (wReal := fun k => wordRevBlockReal F false n (F.R.encodeElem n (F.typedDelta delta n))
        (BitString.listRow (F.otFam.d n) 0 ((γ n).getD k [])))
      (tReal := tReal) (tSim := tSim) (tChal := pure blk)
      (enc := fun b => ⟨F.R.encodeVec n b.masks, b.trOT, F.R.encodeElem n b.shareV⟩)
      (hSim := fun k _ => by
        rw [BitString.listRow_zero]
        exact eval_wordRevBlockSim_false_eq F n _ _)
      (hChal := by
        simp only [blk, F.R.wordCanonVec_eq, F.R.wordSum_encodeVec, ProbComp.eval_pure,
          PMF.pure_map, BitRingFamily.encodeElem, F.R.wordNeg_eq])
      (hReal := fun k _ => by
        rw [BitString.listRow_zero]
        exact eval_wordRevBlockReal_false_eq F n _ _)
    rw [hdel, hblocks, PMF.bind_map]
    have hslot := Game.eval_piSlotDistinguisher tReal tSim
      (fun blocks =>
        let r : Fin (F.t n) → Fin (F.otFam.d n) → F.R.Carrier n := fun k => (blocks k).masks
        let w := revGilboaComputeW r
        F.typedRecvDist D n (⟨fun k => toDelta (F.pow2 n) (F.typedGamma γ n k),
          fun k => (blocks k).shareV, F.typedDelta delta n, w⟩,
          ⟨F.typedDelta delta n, r, fun k => (blocks k).trOT, w⟩)) ⟨j, hj⟩ (pure blk)
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at hslot
    rw [show ProbComp.eval (Game.piSlotDistinguisher _ _ _ _ _) = _ from hslot]
    refine congrArg (PMF.bind _) (funext fun blocks => ?_)
    dsimp only [Function.comp_def]
    rw [wordCanonGamma_eq]
    simp only [typedRecvDist, BitRingFamily.encodeVOLECorr, encodeReceiverView,
      List.map_ofFn, Function.comp_def, F.wordPow2_eq, F.R.wordToDelta_eq, F.R.wordSum_encodeVec]
    rfl
  · simp [hj]

private theorem eval_wordRevOTRecvReduction_eq (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool))
    (D : ℕ → WordRevGilboaSenderView × WordVOLECorr → ProbComp Bool)
    (n : ℕ) (input : WordBlockOTRecvChal) :
    ProbComp.eval (wordRevOTRecvReduction F delta γ D n input) =
      ProbComp.eval (F.revGilboaWordToOTRecvDist delta γ D n input) := by
  rcases input with ⟨j, rj, m, chosen, trR⟩
  unfold wordRevOTRecvReduction wordRevHybridBlocks revGilboaWordToOTRecvDist
  by_cases hj : j < F.t n
  · simp only [hj, ↓reduceIte, ↓reduceDIte, revGilboaToOTRecvDist, ProbComp.eval_bind]
    have hdel : BitString.listRow (F.R.bitLen n) 0 (delta n) =
        F.R.encodeElem n (F.typedDelta delta n) := (F.R.encodeElem_decodeElem_eq_listRow n _).symm
    let tReal := fun k => revGilboaSendBlockReal (F.pow2 n) (F.otFam.ot n) (F.typedDelta delta n)
      (F.typedGamma γ n k)
    let tSim := fun k => revGilboaSendBlockSim (F.pow2 n) (F.otFam.simOTR n) (F.typedDelta delta n)
      (F.typedGamma γ n k)
    let blk : RevGilboaSendBlock (F.otFam.d n) (F.R.Carrier n) (List Bool) :=
      ⟨F.R.decodeVec n (F.otFam.d n) chosen, trR,
        ∑ i : Fin (F.otFam.d n), F.R.decodeVec n (F.otFam.d n) rj i⟩
    have hblocks := Game.eval_mapM_range_hybrid_eq_pi_update hj
      (wSim := fun k => wordRevBlockSim F true n (F.R.encodeElem n (F.typedDelta delta n))
        (BitString.listRow (F.otFam.d n) 0 ((γ n).getD k [])))
      (wChal := fun _ => pure ⟨F.R.wordCanonVec n (F.otFam.d n) chosen, trR,
        F.R.wordSum n (F.R.wordCanonVec n (F.otFam.d n) rj)⟩)
      (wReal := fun k => wordRevBlockReal F true n (F.R.encodeElem n (F.typedDelta delta n))
        (BitString.listRow (F.otFam.d n) 0 ((γ n).getD k [])))
      (tReal := tReal) (tSim := tSim) (tChal := pure blk)
      (enc := fun b => ⟨F.R.encodeVec n b.chosen, b.trOT, F.R.encodeElem n b.shareW⟩)
      (hSim := fun k _ => by
        rw [BitString.listRow_zero]
        exact eval_wordRevBlockSim_true_eq F n _ _)
      (hChal := by
        simp only [blk, F.R.wordCanonVec_eq, F.R.wordSum_encodeVec, ProbComp.eval_pure,
          PMF.pure_map])
      (hReal := fun k _ => by
        rw [BitString.listRow_zero]
        exact eval_wordRevBlockReal_true_eq F n _ _)
    rw [hdel, hblocks, PMF.bind_map]
    have hslot := Game.eval_piSlotDistinguisher tReal tSim
      (fun blocks =>
        let ch : Fin (F.t n) → Fin (F.otFam.d n) → F.R.Carrier n := fun k => (blocks k).chosen
        F.typedSenderDist D n (⟨F.typedGamma γ n, ch, fun k => (blocks k).trOT,
          revGilboaComputeV ch⟩, ⟨fun k => toDelta (F.pow2 n) (F.typedGamma γ n k),
          revGilboaComputeV ch, F.typedDelta delta n, fun k => (blocks k).shareW⟩))
      ⟨j, hj⟩ (pure blk)
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at hslot
    rw [show ProbComp.eval (Game.piSlotDistinguisher _ _ _ _ _) = _ from hslot]
    refine congrArg (PMF.bind _) (funext fun blocks => ?_)
    dsimp only [Function.comp_def]
    rw [wordCanonGamma_eq]
    simp only [typedSenderDist, encodeSenderView, BitRingFamily.encodeVOLECorr,
      List.map_ofFn, Function.comp_def, F.wordPow2_eq, F.R.wordToDelta_eq, F.R.wordSum_encodeVec]
    simp only [BitRingFamily.encodeElem, F.R.wordNeg_eq]
    rfl
  · simp [hj]

/-- Distributional equality of `wordRevGilboaReceiverSim` with `revGilboaReceiverSim`. -/
theorem eval_wordRevGilboaReceiverSim_eq (F : RevGilboaVOLEFamily) (n : ℕ) (delta : List Bool)
    (w : List (List Bool)) :
    ProbComp.eval (F.wordRevGilboaReceiverSim n delta w) =
      (ProbComp.eval (revGilboaReceiverSim (F.pow2 n) (F.otFam.simOTS n) (F.R.decodeElem n delta)
        (F.R.decodeVec n (F.t n) w))).map (F.encodeReceiverView n) := by
  unfold wordRevGilboaReceiverSim revGilboaReceiverSim
  have hdel : BitString.listRow (F.R.bitLen n) 0 delta =
      F.R.encodeElem n (F.R.decodeElem n delta) := (F.R.encodeElem_decodeElem_eq_listRow n _).symm
  have hr : ProbComp.eval ((List.range (F.t n)).mapM fun j =>
        F.R.wordSampleAdditiveShares n (F.otFam.d n)
          ((F.R.wordCanonVec n (F.t n) w).getD j (F.R.wordZero n))) =
      (ProbComp.eval (OracleComp.pi fun j =>
        ProbComp.sampleAdditiveShares (F.otFam.d n) (F.R.decodeVec n (F.t n) w j))).map
        fun r => List.ofFn fun j => F.R.encodeVec n (r j) := by
    rw [F.R.wordCanonVec_eq]
    refine Game.eval_mapM_range_eq_pi_map _ _ (F.R.encodeVec n) fun j => ?_
    simp only [BitRingFamily.encodeVec, List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt,
      ↓reduceDIte, Option.getD_some, F.R.eval_wordSampleAdditiveShares_eq]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, hr, PMF.bind_map, hdel]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  dsimp only [Function.comp_def]
  have htr : ProbComp.eval ((List.range (F.t n)).mapM fun j =>
        F.otFam.wordSimOTS n (wordOtMul2BasisPairs F n (F.R.encodeElem n (F.R.decodeElem n delta))
          ((List.ofFn fun k => F.R.encodeVec n (r k)).getD j []))) =
      (ProbComp.eval (OracleComp.pi fun j =>
        F.otFam.simOTS n (otMul2BasisPairs (F.pow2 n) (F.R.decodeElem n delta) (r j)))).map
        List.ofFn := by
    refine Game.eval_mapM_range_eq_pi_map _ _ id fun j => ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
      Option.getD_some, wordOtMul2BasisPairs_eq, PMF.map_id]
    exact F.otFam.eval_wordSimOTS_eq n _
  rw [htr, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun trOT => ?_)
  simp only [Function.comp_def, PMF.pure_map, F.R.wordCanonVec_eq, encodeReceiverView]

/-- Distributional equality of `wordRevGilboaSenderSim` with `revGilboaSenderSim`. -/
theorem eval_wordRevGilboaSenderSim_eq (F : RevGilboaVOLEFamily) (n : ℕ)
    (γ : List (List Bool)) (v : List (List Bool)) :
    ProbComp.eval (F.wordRevGilboaSenderSim n γ v) =
      (ProbComp.eval (revGilboaSenderSim (F.otFam.simOTR n)
        (fun j => BitString.ofList (F.otFam.d n) (γ.getD j.val []))
        (F.R.decodeVec n (F.t n) v))).map (F.encodeSenderView n) := by
  unfold wordRevGilboaSenderSim revGilboaSenderSim
  have hγ := wordCanonGamma_eq F n γ
  have hch : ProbComp.eval ((List.range (F.t n)).mapM fun j =>
        F.R.wordSampleAdditiveShares n (F.otFam.d n)
          (F.R.wordNeg n ((F.R.wordCanonVec n (F.t n) v).getD j (F.R.wordZero n)))) =
      (ProbComp.eval (OracleComp.pi fun j =>
        ProbComp.sampleAdditiveShares (F.otFam.d n) (-F.R.decodeVec n (F.t n) v j))).map
        fun chosen => List.ofFn fun j => F.R.encodeVec n (chosen j) := by
    rw [F.R.wordCanonVec_eq]
    refine Game.eval_mapM_range_eq_pi_map _ _ (F.R.encodeVec n) fun j => ?_
    simp only [BitRingFamily.encodeVec, List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt,
      ↓reduceDIte, Option.getD_some]
    have hneg : F.R.wordNeg n (F.R.encodeElem n (F.R.decodeVec n (F.t n) v j)) =
        F.R.encodeElem n (-F.R.decodeVec n (F.t n) v j) := F.R.wordNeg_eq n _
    rw [hneg, F.R.eval_wordSampleAdditiveShares_eq]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, hch, PMF.bind_map, hγ]
  refine congrArg (PMF.bind _) (funext fun chosen => ?_)
  dsimp only [Function.comp_def]
  have htr : ProbComp.eval ((List.range (F.t n)).mapM fun j =>
        F.otFam.wordSimOTR n
          ((List.ofFn fun k : Fin (F.t n) =>
            List.ofFn (BitString.ofList (F.otFam.d n) (γ.getD k.val []))).getD j [])
          ((List.ofFn fun k => F.R.encodeVec n (chosen k)).getD j [])) =
      (ProbComp.eval (OracleComp.pi fun j =>
        F.otFam.simOTR n (BitString.ofList (F.otFam.d n) (γ.getD j.val [])) (chosen j))).map
        List.ofFn := by
    refine Game.eval_mapM_range_eq_pi_map _ _ id fun j => ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
      Option.getD_some, PMF.map_id]
    change ProbComp.eval (F.otFam.wordSimOTR n (List.ofFn _)
        (List.ofFn fun i => List.ofFn (F.R.equiv n (chosen j i)))) = _
    exact F.otFam.eval_wordSimOTR_eq n _ _
  rw [htr, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun trOT => ?_)
  simp only [Function.comp_def, PMF.pure_map, F.R.wordCanonVec_eq, encodeSenderView]

/-! ## 4. Uniform Strict-PPT Certificates for Reductions and Simulators -/

/-- Polynomial-time computability of `wordOtMul2BasisPairs`. -/
theorem poly_wordOtMul2BasisPairs {F : RevGilboaVOLEFamily} (hF : F.IsEfficient)
    {α : Type} {encIn : α ↪ List Bool} {param : α → ℕ} {deltaW : α → List Bool}
    {rW : α → List (List Bool)}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hdel : ComputableInPolyTime deltaW encIn encBits)
    (hr : ComputableInPolyTime rW encIn (encList encBits)) :
    ComputableInPolyTime (fun a => wordOtMul2BasisPairs F (param a) (deltaW a) (rW a))
      encIn (encList encWordMsgPair) := by
  have _ := hF.ot.toBase.d
  have _ := hF.wordPow2
  have _ := hF.ring.wordZero
  have _ := hF.ring.wordNeg
  have _ := hF.ring.wordAdd
  have _ := hF.ring.wordMul
  unfold wordOtMul2BasisPairs BitRingFamily.wordSub
  exact ComputableInPolyTime.mapWithInput (by polytime)
    (encWordMsgPair_mk_polyTime (by polytime) (by polytime))

/-- Uniform strict-PPT certificate for `wordRevBlockReal`. -/
theorem isPPTOn_wordRevBlockReal {F : RevGilboaVOLEFamily} (hF : F.IsEfficient)
    (isSender : Bool) {α : Type} {encIn : α ↪ List Bool} {param : α → ℕ}
    {deltaC γk : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hdel : ComputableInPolyTime deltaC encIn encBits)
    (hγk : ComputableInPolyTime γk encIn encBits) :
    IsPPTOn encIn encWordRevGilboaBlock fun a =>
      wordRevBlockReal F isSender (param a) (deltaC a) (γk a) := by
  have _ := hF.ot.toBase.d
  have _ := hF.ring.bitLen
  have _ := hF.ot.wordExec
  have _ := hF.ring.wordNeg
  have hrk : IsPPTOn encIn (encList encBits) fun a =>
      (List.range (F.otFam.d (param a))).mapM fun _ =>
        BitString.sampleList (F.R.bitLen (param a)) :=
    (by realize_ppt : IsPPTOn (encProd encIn encUnary) encBits fun p =>
      BitString.sampleList (F.R.bitLen (param p.1))).mapMWith (by polytime)
  have _ := poly_wordOtMul2BasisPairs hF (encIn := encProd encIn (encList encBits))
    (hparam.comp (.fst _ _)) (hdel.comp (.fst _ _)) (.snd _ _)
  let eOut := encProd (encProd encIn (encList encBits)) encWordBaseOTExecResult
  cases isSender
  · have _ := BitRingFamily.poly_wordSum hF.ring (encIn := eOut)
      (hparam.comp (.comp (.fst _ _) (.fst _ _))) (xs := fun p => p.2.chosen) (by polytime)
    simp only [wordRevBlockReal, Bool.false_eq_true, ↓reduceIte]
    realize_ppt
  · have _ := BitRingFamily.poly_wordSum hF.ring (encIn := eOut)
      (hparam.comp (.comp (.fst _ _) (.fst _ _))) (ComputableInPolyTime.comp (.snd _ _) (.fst _ _))
    simp only [wordRevBlockReal, ↓reduceIte]
    realize_ppt

/-- Uniform strict-PPT certificate for `wordRevBlockSim`. -/
theorem isPPTOn_wordRevBlockSim {F : RevGilboaVOLEFamily} (hF : F.IsEfficient)
    (isSender : Bool) {α : Type} {encIn : α ↪ List Bool} {param : α → ℕ}
    {deltaC γk : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hdel : ComputableInPolyTime deltaC encIn encBits)
    (hγk : ComputableInPolyTime γk encIn encBits) :
    IsPPTOn encIn encWordRevGilboaBlock fun a =>
      wordRevBlockSim F isSender (param a) (deltaC a) (γk a) := by
  have _ := hF.ot.toBase.d
  have _ := hF.ring.bitLen
  have _ := hF.ot.toBase.wordSimOTS
  have _ := hF.ot.toBase.wordSimOTR
  have _ := hF.wordPow2
  have _ := hF.ring.wordMul
  have _ := hF.ring.wordAdd
  have _ := hF.ring.wordNeg
  let e2 := encProd (encProd encIn encBits) (encList encBits)
  have _ := BitRingFamily.poly_wordToDelta hF.ring (encIn := encProd e2 encBits)
    (param := fun p => param p.1.1.1) (d := fun p => F.otFam.d (param p.1.1.1))
    (pow2W := fun p => F.wordPow2 (param p.1.1.1)) (δ := fun p => γk p.1.1.1)
    (by polytime) (by polytime) (by polytime) (by polytime)
  cases isSender
  · have _ := BitRingFamily.isPPTOn_wordSampleAdditiveShares hF.ring
      (encIn := encProd encIn encBits) (param := fun p => param p.1)
      (d := fun p => F.otFam.d (param p.1)) (target := fun p => p.2)
      (by polytime) (by polytime) (by polytime)
    have _ := poly_wordOtMul2BasisPairs hF (encIn := e2)
      (param := fun p => param p.1.1) (deltaW := fun p => deltaC p.1.1) (rW := fun p => p.2)
      (by polytime) (by polytime) (by polytime)
    simp only [wordRevBlockSim, Bool.false_eq_true, ↓reduceIte, BitRingFamily.wordSub]
    realize_ppt
  · have _ := BitRingFamily.isPPTOn_wordSampleAdditiveShares hF.ring
      (encIn := encProd encIn encBits) (param := fun p => param p.1)
      (d := fun p => F.otFam.d (param p.1)) (target := fun p => F.R.wordNeg (param p.1) p.2)
      (by polytime) (by polytime) (by polytime)
    simp only [wordRevBlockSim, ↓reduceIte]
    realize_ppt

private theorem isPPTOn_wordRevChalBlocks {F : RevGilboaVOLEFamily} (hF : F.IsEfficient)
    (isSender : Bool) {delta : ℕ → List Bool} {γ : ℕ → List (List Bool)}
    {α : Type} {encIn : α ↪ List Bool} {param blockIdx : α → ℕ}
    {masks chosen : α → List (List Bool)} {tr : α → List Bool}
    (hdel : ComputableInPolyTime delta encUnary encBits)
    (hγ : ComputableInPolyTime γ encUnary (encList encBits))
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hidx : ComputableInPolyTime blockIdx encIn encUnary)
    (hmasks : ComputableInPolyTime masks encIn (encList encBits))
    (hchosen : ComputableInPolyTime chosen encIn (encList encBits))
    (htr : ComputableInPolyTime tr encIn encBits) :
    IsPPTOn encIn (encList encWordRevGilboaBlock) fun a =>
      let mC := F.R.wordCanonVec (param a) (F.otFam.d (param a)) (masks a)
      let cC := F.R.wordCanonVec (param a) (F.otFam.d (param a)) (chosen a)
      wordRevHybridBlocks F isSender delta γ (param a) (blockIdx a)
        (if isSender then ⟨cC, tr a, F.R.wordSum (param a) mC⟩
         else ⟨mC, tr a, F.R.wordNeg (param a) (F.R.wordSum (param a) cC)⟩) := by
  have _ := hF.ot.toBase.d
  have _ := hF.t
  have _ := hF.ring.bitLen
  have _ := hF.ring.wordNeg
  have hmC := BitRingFamily.poly_wordCanonVec hF.ring hparam (hF.ot.toBase.d.comp hparam) hmasks
  have hcC := BitRingFamily.poly_wordCanonVec hF.ring hparam (hF.ot.toBase.d.comp hparam) hchosen
  have _ := BitRingFamily.poly_wordSum hF.ring hparam hmC
  have _ := BitRingFamily.poly_wordSum hF.ring hparam hcC
  let chalBlock : α → WordRevGilboaBlock := fun a =>
    let mC := F.R.wordCanonVec (param a) (F.otFam.d (param a)) (masks a)
    let cC := F.R.wordCanonVec (param a) (F.otFam.d (param a)) (chosen a)
    if isSender then ⟨cC, tr a, F.R.wordSum (param a) mC⟩
    else ⟨mC, tr a, F.R.wordNeg (param a) (F.R.wordSum (param a) cC)⟩
  have _ : ComputableInPolyTime chalBlock encIn encWordRevGilboaBlock := by
    cases isSender
    · simp only [chalBlock, Bool.false_eq_true, ↓reduceIte]
      polytime
    · simp only [chalBlock, ↓reduceIte]
      polytime
  let eL := encProd encIn encUnary
  have hnL : ComputableInPolyTime (fun q : α × ℕ => param q.1) eL encUnary :=
    hparam.comp (.fst _ _)
  have hdelC : ComputableInPolyTime
      (fun q : α × ℕ => BitString.listRow (F.R.bitLen (param q.1)) 0 (delta (param q.1)))
      eL encBits := by polytime
  have hγk : ComputableInPolyTime
      (fun q : α × ℕ => BitString.listRow (F.otFam.d (param q.1)) 0 ((γ (param q.1)).getD q.2 []))
      eL encBits := by polytime
  have _ := isPPTOn_wordRevBlockSim hF isSender (encIn := eL) hnL hdelC hγk
  have _ := isPPTOn_wordRevBlockReal hF isSender (encIn := eL) hnL hdelC hγk
  have hstep : IsPPTOn eL encWordRevGilboaBlock fun q =>
      let deltaC := BitString.listRow (F.R.bitLen (param q.1)) 0 (delta (param q.1))
      let γk := BitString.listRow (F.otFam.d (param q.1)) 0 ((γ (param q.1)).getD q.2 [])
      if q.2 < blockIdx q.1 then wordRevBlockSim F isSender (param q.1) deltaC γk
      else if q.2 = blockIdx q.1 then pure (chalBlock q.1)
      else wordRevBlockReal F isSender (param q.1) deltaC γk := by realize_ppt
  exact hstep.mapMWith (by polytime)

private theorem poly_wordRevGammaCanon {F : RevGilboaVOLEFamily} (hF : F.IsEfficient)
    {α : Type} {encIn : α ↪ List Bool} {param : α → ℕ} {γ : α → List (List Bool)}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hγ : ComputableInPolyTime γ encIn (encList encBits)) :
    ComputableInPolyTime (fun a => (List.range (F.t (param a))).map fun k =>
      BitString.listRow (F.otFam.d (param a)) 0 ((γ a).getD k []))
      encIn (encList encBits) := by
  have _ := hF.ot.toBase.d
  have _ := hF.t
  exact ComputableInPolyTime.mapWithInput (by polytime) (by polytime)

private theorem poly_wordRevUVec {F : RevGilboaVOLEFamily} (hF : F.IsEfficient)
    {α : Type} {encIn : α ↪ List Bool} {param : α → ℕ} {γ : α → List (List Bool)}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hγ : ComputableInPolyTime γ encIn (encList encBits)) :
    ComputableInPolyTime (fun a => ((List.range (F.t (param a))).map fun k =>
      BitString.listRow (F.otFam.d (param a)) 0 ((γ a).getD k [])).map
      fun γk => F.R.wordToDelta (param a) (F.otFam.d (param a)) (F.wordPow2 (param a)) γk)
      encIn (encList encBits) := by
  have _ := hF.ot.toBase.d
  have _ := hF.wordPow2
  exact ComputableInPolyTime.mapWithInput (poly_wordRevGammaCanon hF hparam hγ)
    (BitRingFamily.poly_wordToDelta hF.ring (encIn := encProd encIn encBits)
      (param := fun q => param q.1) (d := fun q => F.otFam.d (param q.1))
      (pow2W := fun q => F.wordPow2 (param q.1)) (δ := fun q => q.2)
      (by polytime) (by polytime) (by polytime) (by polytime))

/-- Uniform strict-PPT certificate for `revGilboaWordToOTSenderDist`. -/
theorem isPPTOn_revGilboaWordToOTSenderDist {F : RevGilboaVOLEFamily} (hF : F.IsEfficient)
    {delta : ℕ → List Bool} {γ : ℕ → List (List Bool)}
    {D : ℕ → WordVOLECorr × WordRevGilboaReceiverView → ProbComp Bool}
    (hdel : ComputableInPolyTime delta encUnary encBits)
    (hγ : ComputableInPolyTime γ encUnary (encList encBits))
    (hD : IsPPTOn encRevGilboaRecvInput encBool fun p => D p.1 p.2) :
    IsPPTOn encBlockOTSenderChalInput encBool fun p =>
      F.revGilboaWordToOTSenderDist delta γ D p.1 p.2 := by
  refine (?_ : IsPPTOn encBlockOTSenderChalInput encBool fun p =>
      wordRevOTSenderReduction F delta γ D p.1 p.2).congr
    fun p => eval_wordRevOTSenderReduction_eq F delta γ D p.1 p.2
  have _ := hF.t
  have _ := hF.ring.bitLen
  let eIn := encBlockOTSenderChalInput
  let ePost := encProd eIn (encList encWordRevGilboaBlock)
  have hblocks := isPPTOn_wordRevChalBlocks hF false hdel hγ (encIn := eIn)
    (param := fun p => p.1) (blockIdx := fun p => p.2.blockIdx)
    (masks := fun p => p.2.masks) (chosen := fun p => p.2.chosen)
    (tr := fun p => p.2.trS)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  dsimp only [Bool.false_eq_true, ↓reduceIte] at hblocks
  have _ : ComputableInPolyTime (fun p : (ℕ × WordBlockOTSenderChal) ×
      List WordRevGilboaBlock => (p.2.map WordRevGilboaBlock.row).map (F.R.wordSum p.1.1))
      ePost (encList encBits) :=
    ComputableInPolyTime.mapWithInput (by polytime)
      (BitRingFamily.poly_wordSum hF.ring (encIn := encProd ePost (encList encBits))
        (param := fun q => q.1.1.1) (xs := fun q => q.2) (by polytime) (by polytime))
  have _ := poly_wordRevUVec hF (encIn := ePost) (param := fun p => p.1.1)
    (γ := fun p => γ p.1.1) (by polytime) (by polytime)
  have hcall : IsPPTOn ePost encBool fun p =>
      let deltaC := BitString.listRow (F.R.bitLen p.1.1) 0 (delta p.1.1)
      let γC := (List.range (F.t p.1.1)).map fun k =>
        BitString.listRow (F.otFam.d p.1.1) 0 ((γ p.1.1).getD k [])
      let rMat := p.2.map WordRevGilboaBlock.row
      let wVec := rMat.map (F.R.wordSum p.1.1)
      let uVec := γC.map fun γk => F.R.wordToDelta p.1.1 (F.otFam.d p.1.1) (F.wordPow2 p.1.1) γk
      D p.1.1 (⟨uVec, p.2.map WordRevGilboaBlock.share, deltaC, wVec⟩,
        ⟨deltaC, rMat, p.2.map WordRevGilboaBlock.trOT, wVec⟩) := by realize_ppt
  exact IsPPTOn.ite (by polytime) (hblocks.bind_pair hcall) (by realize_ppt)

/-- Uniform strict-PPT certificate for `revGilboaWordToOTRecvDist`. -/
theorem isPPTOn_revGilboaWordToOTRecvDist {F : RevGilboaVOLEFamily} (hF : F.IsEfficient)
    {delta : ℕ → List Bool} {γ : ℕ → List (List Bool)}
    {D : ℕ → WordRevGilboaSenderView × WordVOLECorr → ProbComp Bool}
    (hdel : ComputableInPolyTime delta encUnary encBits)
    (hγ : ComputableInPolyTime γ encUnary (encList encBits))
    (hD : IsPPTOn encRevGilboaSenderInput encBool fun p => D p.1 p.2) :
    IsPPTOn encBlockOTRecvChalInput encBool fun p =>
      F.revGilboaWordToOTRecvDist delta γ D p.1 p.2 := by
  refine (?_ : IsPPTOn encBlockOTRecvChalInput encBool fun p =>
      wordRevOTRecvReduction F delta γ D p.1 p.2).congr
    fun p => eval_wordRevOTRecvReduction_eq F delta γ D p.1 p.2
  have _ := hF.t
  have _ := hF.ring.bitLen
  have _ := hF.ring.wordNeg
  let eIn := encBlockOTRecvChalInput
  let ePost := encProd eIn (encList encWordRevGilboaBlock)
  have hblocks := isPPTOn_wordRevChalBlocks hF true hdel hγ (encIn := eIn)
    (param := fun p => p.1) (blockIdx := fun p => p.2.blockIdx)
    (masks := fun p => p.2.masks) (chosen := fun p => p.2.chosen)
    (tr := fun p => p.2.trR)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  dsimp only [↓reduceIte] at hblocks
  have _ := poly_wordRevGammaCanon hF (encIn := ePost) (param := fun p => p.1.1)
    (γ := fun p => γ p.1.1) (by polytime) (by polytime)
  have _ : ComputableInPolyTime (fun p : (ℕ × WordBlockOTRecvChal) × List WordRevGilboaBlock =>
      (p.2.map WordRevGilboaBlock.row).map fun row => F.R.wordNeg p.1.1 (F.R.wordSum p.1.1 row))
      ePost (encList encBits) := by
    have hrows : ComputableInPolyTime
        (fun p : (ℕ × WordBlockOTRecvChal) × List WordRevGilboaBlock =>
          p.2.map WordRevGilboaBlock.row) ePost (encList (encList encBits)) := by polytime
    have _ := BitRingFamily.poly_wordSum hF.ring (encIn := encProd ePost (encList encBits))
      (param := fun q => q.1.1.1) (xs := fun q => q.2) (by polytime) (by polytime)
    exact ComputableInPolyTime.mapWithInput hrows (by polytime)
  have _ := poly_wordRevUVec hF (encIn := ePost) (param := fun p => p.1.1)
    (γ := fun p => γ p.1.1) (by polytime) (by polytime)
  have hcall : IsPPTOn ePost encBool fun p =>
      let deltaC := BitString.listRow (F.R.bitLen p.1.1) 0 (delta p.1.1)
      let γC := (List.range (F.t p.1.1)).map fun k =>
        BitString.listRow (F.otFam.d p.1.1) 0 ((γ p.1.1).getD k [])
      let chosenMat := p.2.map WordRevGilboaBlock.row
      let vVec := chosenMat.map fun row => F.R.wordNeg p.1.1 (F.R.wordSum p.1.1 row)
      let uVec := γC.map fun γk => F.R.wordToDelta p.1.1 (F.otFam.d p.1.1) (F.wordPow2 p.1.1) γk
      D p.1.1 (⟨γC, chosenMat, p.2.map WordRevGilboaBlock.trOT, vVec⟩,
        ⟨uVec, vVec, deltaC, p.2.map WordRevGilboaBlock.share⟩) := by realize_ppt
  exact IsPPTOn.ite (by polytime) (hblocks.bind_pair hcall) (by realize_ppt)

private theorem isPPTOn_wordRevSimShares {F : RevGilboaVOLEFamily} (hF : F.IsEfficient)
    {α : Type} {encA : α ↪ List Bool} (neg : Bool) :
    IsPPTOn (encProd encUnary (encProd encA (encList encBits))) (encList (encList encBits))
      fun p =>
        let wC := F.R.wordCanonVec p.1 (F.t p.1) p.2.2
        (List.range (F.t p.1)).mapM fun j =>
          let x := wC.getD j (F.R.wordZero p.1)
          F.R.wordSampleAdditiveShares p.1 (F.otFam.d p.1)
            (if neg then F.R.wordNeg p.1 x else x) := by
  have _ := hF.ot.toBase.d
  have _ := hF.t
  have _ := hF.ring.wordZero
  have _ := hF.ring.wordNeg
  let eL := encProd (encProd encUnary (encProd encA (encList encBits))) encUnary
  have _ := BitRingFamily.poly_wordCanonVec hF.ring (encIn := eL)
    (param := fun q => q.1.1) (k := fun q => F.t q.1.1) (ws := fun q => q.1.2.2)
    (by polytime) (by polytime) (by polytime)
  cases neg
  · exact (BitRingFamily.isPPTOn_wordSampleAdditiveShares hF.ring (encIn := eL)
      (param := fun q => q.1.1) (d := fun q => F.otFam.d q.1.1)
      (target := fun q => (F.R.wordCanonVec q.1.1 (F.t q.1.1) q.1.2.2).getD q.2
        (F.R.wordZero q.1.1)) (by polytime) (by polytime) (by polytime)).mapMWith (by polytime)
  · exact (BitRingFamily.isPPTOn_wordSampleAdditiveShares hF.ring (encIn := eL)
      (param := fun q => q.1.1) (d := fun q => F.otFam.d q.1.1)
      (target := fun q => F.R.wordNeg q.1.1
        ((F.R.wordCanonVec q.1.1 (F.t q.1.1) q.1.2.2).getD q.2 (F.R.wordZero q.1.1)))
      (by polytime) (by polytime) (by polytime)).mapMWith (by polytime)

/-- Uniform strict-PPT certificate for `wordRevGilboaReceiverSim`. -/
theorem isPPTOn_wordRevGilboaReceiverSim {F : RevGilboaVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn (encProd encUnary (encProd encBits (encList encBits))) encWordRevGilboaReceiverView
      fun p => F.wordRevGilboaReceiverSim p.1 p.2.1 p.2.2 := by
  have _ := hF.t
  have _ := hF.ring.bitLen
  let eIn := encProd encUnary (encProd encBits (encList encBits))
  have hr := isPPTOn_wordRevSimShares hF (encA := encBits) false
  dsimp only [Bool.false_eq_true, ↓reduceIte] at hr
  let eL := encProd (encProd eIn (encList (encList encBits))) encUnary
  have hpairs := poly_wordOtMul2BasisPairs hF (encIn := eL) (param := fun r => r.1.1.1)
    (deltaW := fun r => BitString.listRow (F.R.bitLen r.1.1.1) 0 r.1.1.2.1)
    (rW := fun r => r.1.2.getD r.2 []) (by polytime) (by polytime) (by polytime)
  have htr : IsPPTOn (encProd eIn (encList (encList encBits))) (encList encBits) fun q =>
      let deltaC := BitString.listRow (F.R.bitLen q.1.1) 0 q.1.2.1
      (List.range (F.t q.1.1)).mapM fun j =>
        F.otFam.wordSimOTS q.1.1 (wordOtMul2BasisPairs F q.1.1 deltaC (q.2.getD j [])) :=
    (hF.ot.toBase.wordSimOTS.preprocess
      (ComputableInPolyTime.prod (by polytime) hpairs)).mapMWith (by polytime)
  let eAll := encProd (encProd eIn (encList (encList encBits))) (encList encBits)
  have hwC := BitRingFamily.poly_wordCanonVec hF.ring (encIn := eAll)
    (param := fun q => q.1.1.1) (k := fun q => F.t q.1.1.1) (ws := fun q => q.1.1.2.2)
    (by polytime) (by polytime) (by polytime)
  have hret := encWordRevGilboaReceiverView_mk_polyTime
    (by polytime : ComputableInPolyTime
      (fun q : ((ℕ × List Bool × List (List Bool)) × List (List (List Bool))) × List (List Bool) =>
        BitString.listRow (F.R.bitLen q.1.1.1) 0 q.1.1.2.1) eAll encBits)
    (ComputableInPolyTime.comp (.snd _ _) (.fst _ _)) (.snd _ _) hwC
  exact hr.bind_pair (htr.map_pair hret)

/-- Uniform strict-PPT certificate for `wordRevGilboaSenderSim`. -/
theorem isPPTOn_wordRevGilboaSenderSim {F : RevGilboaVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn (encProd encUnary (encProd (encList encBits) (encList encBits)))
      encWordRevGilboaSenderView fun p => F.wordRevGilboaSenderSim p.1 p.2.1 p.2.2 := by
  have _ := hF.ot.toBase.d
  have _ := hF.t
  let eIn := encProd encUnary (encProd (encList encBits) (encList encBits))
  have hch := isPPTOn_wordRevSimShares hF (encA := encList encBits) true
  dsimp only [↓reduceIte] at hch
  let eL := encProd (encProd eIn (encList (encList encBits))) encUnary
  have _ := poly_wordRevGammaCanon hF (encIn := eL)
    (param := fun r => r.1.1.1) (γ := fun r => r.1.1.2.1) (by polytime) (by polytime)
  have htr : IsPPTOn (encProd eIn (encList (encList encBits))) (encList encBits) fun q =>
      let γC := (List.range (F.t q.1.1)).map fun j =>
        BitString.listRow (F.otFam.d q.1.1) 0 (q.1.2.1.getD j [])
      (List.range (F.t q.1.1)).mapM fun j =>
        F.otFam.wordSimOTR q.1.1 (γC.getD j []) (q.2.getD j []) :=
    (hF.ot.toBase.wordSimOTR.preprocess (input := eL)
      (prepare := fun r => (r.1.1.1,
        ((List.range (F.t r.1.1.1)).map fun j =>
          BitString.listRow (F.otFam.d r.1.1.1) 0 (r.1.1.2.1.getD j [])).getD r.2 [],
        r.1.2.getD r.2 [])) (by polytime)).mapMWith (by polytime)
  let eAll := encProd (encProd eIn (encList (encList encBits))) (encList encBits)
  have hγA := poly_wordRevGammaCanon hF (encIn := eAll)
    (param := fun q => q.1.1.1) (γ := fun q => q.1.1.2.1) (by polytime) (by polytime)
  have hvA := BitRingFamily.poly_wordCanonVec hF.ring (encIn := eAll)
    (param := fun q => q.1.1.1) (k := fun q => F.t q.1.1.1) (ws := fun q => q.1.1.2.2)
    (by polytime) (by polytime) (by polytime)
  exact hch.bind_pair (htr.map_pair (encWordRevGilboaSenderView_mk_polyTime hγA
    (ComputableInPolyTime.comp (.snd _ _) (.fst _ _)) (.snd _ _) hvA))

/-! ## 5. Randomized-Block Base-OT Security Assumptions and Asymptotic Headlines -/

/-- Real randomized-block OT-Sender game for `RevGilboaVOLEFamily` against word distinguisher `A`.
-/
@[expose] noncomputable def blockOTSenderRealGame (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool))
    (A : ℕ → WordBlockOTSenderChal → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let j? ← ProbComp.sampleUniformInterval (F.t n) n
    match j? with
    | none => pure false
    | some j =>
      if hj : j < F.t n then
        let rj ← ProbComp.uniform (Fin (F.otFam.d n) → F.R.Carrier n)
        let m := otMul2BasisPairs (F.pow2 n) (F.typedDelta delta n) rj
        let out ← (F.otFam.ot n).exec m (F.typedGamma γ n ⟨j, hj⟩)
        A n ⟨j, F.R.encodeVec n rj, F.otFam.encodePairs n m, out.senderTranscript,
          F.R.encodeVec n out.chosen⟩
      else pure false

/-- Ideal randomized-block OT-Sender game for `RevGilboaVOLEFamily` against word distinguisher `A`.
-/
@[expose] noncomputable def blockOTSenderIdealGame (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool))
    (A : ℕ → WordBlockOTSenderChal → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let j? ← ProbComp.sampleUniformInterval (F.t n) n
    match j? with
    | none => pure false
    | some j =>
      if hj : j < F.t n then
        let rj ← ProbComp.uniform (Fin (F.otFam.d n) → F.R.Carrier n)
        let m := otMul2BasisPairs (F.pow2 n) (F.typedDelta delta n) rj
        let trS ← F.otFam.simOTS n m
        A n ⟨j, F.R.encodeVec n rj, F.otFam.encodePairs n m, trS,
          F.R.encodeVec n fun i => m i (F.typedGamma γ n ⟨j, hj⟩ i)⟩
      else pure false

/-- Real randomized-block OT-Receiver game for `RevGilboaVOLEFamily` against word distinguisher `A`.
-/
@[expose] noncomputable def blockOTRecvRealGame (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool))
    (A : ℕ → WordBlockOTRecvChal → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let j? ← ProbComp.sampleUniformInterval (F.t n) n
    match j? with
    | none => pure false
    | some j =>
      if hj : j < F.t n then
        let rj ← ProbComp.uniform (Fin (F.otFam.d n) → F.R.Carrier n)
        let m := otMul2BasisPairs (F.pow2 n) (F.typedDelta delta n) rj
        let out ← (F.otFam.ot n).exec m (F.typedGamma γ n ⟨j, hj⟩)
        A n ⟨j, F.R.encodeVec n rj, F.otFam.encodePairs n m, F.R.encodeVec n out.chosen,
          out.receiverTranscript⟩
      else pure false

/-- Ideal randomized-block OT-Receiver game for `RevGilboaVOLEFamily` against word distinguisher
`A`. -/
@[expose] noncomputable def blockOTRecvIdealGame (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool))
    (A : ℕ → WordBlockOTRecvChal → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let j? ← ProbComp.sampleUniformInterval (F.t n) n
    match j? with
    | none => pure false
    | some j =>
      if hj : j < F.t n then
        let rj ← ProbComp.uniform (Fin (F.otFam.d n) → F.R.Carrier n)
        let m := otMul2BasisPairs (F.pow2 n) (F.typedDelta delta n) rj
        let chosen : Fin (F.otFam.d n) → F.R.Carrier n := fun i => m i (F.typedGamma γ n ⟨j, hj⟩ i)
        let trR ← F.otFam.simOTR n (F.typedGamma γ n ⟨j, hj⟩) chosen
        A n ⟨j, F.R.encodeVec n rj, F.otFam.encodePairs n m, F.R.encodeVec n chosen, trR⟩
      else pure false

/-- Randomized-block semi-honest Base-OT sender security for `RevGilboaVOLEFamily`, novel to this
library: along schedules `(delta, γ)`, every uniform strict-PPT distinguisher reading
`(1ⁿ, blockIdx, masks, m, trS, chosen)` via `encBlockOTSenderChalInput` has negligible advantage
distinguishing `F.blockOTSenderRealGame` from `F.blockOTSenderIdealGame` (sampling a block index
`j` via `ProbComp.sampleUniformInterval`, a fresh uniform mask vector `r_j`, and feeding
`otMul2BasisPairs pow2 Δ r_j` into `otFam`, inheriting `BaseOTScheme`'s declared-transcript /
declared-state semantics). Because the distinguisher receives the sampled `(j, r_j)` and OT
inputs, this notion follows from textbook non-uniform all-inputs semi-honest OT security (for a
scheme whose declared transcripts are the parties' views, via averaging over `(j, r_j)` and fixing
a worst-case pair as advice), which makes it plausible for any standard semi-honest batch OT
scheme. It is not known to follow from the library's uniform fixed-schedule theorem
`ObliviousKEMFamily.negligible_corruptSenderAdvantage_of_obliviousPkInd` because a uniform
reduction cannot fix a worst-case `(j, r_j)` ahead of time; bridging KEM-OT to randomized-input OT
is tracked under #13167. -/
@[expose] def BlockOTSenderInd (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool)) : Prop :=
  Game.Indistinguishable (F.blockOTSenderRealGame delta γ) (F.blockOTSenderIdealGame delta γ)
    (fun A => IsPPTOn encBlockOTSenderChalInput encBool fun p => A p.1 p.2)

/-- Randomized-block semi-honest Base-OT receiver security for `RevGilboaVOLEFamily`, novel to this
library: along schedules `(delta, γ)`, every uniform strict-PPT distinguisher reading
`(1ⁿ, blockIdx, masks, m, chosen, trR)` via `encBlockOTRecvChalInput` has negligible advantage
distinguishing `F.blockOTRecvRealGame` from `F.blockOTRecvIdealGame` (sampling a block index `j`
via `ProbComp.sampleUniformInterval`, a fresh uniform mask vector `r_j`, and feeding
`otMul2BasisPairs pow2 Δ r_j` into `otFam`, inheriting `BaseOTScheme`'s declared-transcript /
declared-state semantics). Because the distinguisher receives the sampled `(j, r_j)` and OT
inputs, this notion follows from textbook non-uniform all-inputs semi-honest OT security (for a
scheme whose declared transcripts are the parties' views, via averaging over `(j, r_j)` and fixing
a worst-case pair as advice), which makes it plausible for any standard semi-honest batch OT
scheme. It is not known to follow from the library's uniform fixed-schedule theorem
`ObliviousKEMFamily.negligible_corruptReceiverAdvantage_of_obliviousEncapsInd` because a uniform
reduction cannot fix a worst-case `(j, r_j)` ahead of time; bridging KEM-OT to randomized-input OT
is tracked under #13167. -/
@[expose] def BlockOTRecvInd (F : RevGilboaVOLEFamily)
    (delta : ℕ → List Bool) (γ : ℕ → List (List Bool)) : Prop :=
  Game.Indistinguishable (F.blockOTRecvRealGame delta γ) (F.blockOTRecvIdealGame delta γ)
    (fun A => IsPPTOn encBlockOTRecvChalInput encBool fun p => A p.1 p.2)

private theorem revGilboa_blockHybrid_negligible {t : ℕ → ℕ} (ht : PolynomiallyBounded t)
    {realGame idealGame blockReal blockIdeal : ℕ → Game}
    (hBlock : Negligible fun n => Game.advantage (blockReal n) (blockIdeal n))
    (hStep : ∀ n, ∃ (α : Type) (fReal fSim : Fin (t n) → ProbComp α)
        (K : (Fin (t n) → α) → ProbComp Bool)
        (rSlot iSlot : Fin (t n) → ProbComp Bool),
      realGame n = ProbComp.eval (OracleComp.pi fReal >>= K) ∧
      idealGame n = ProbComp.eval (OracleComp.pi fSim >>= K) ∧
      blockReal n = ProbComp.eval (do
        let j? ← ProbComp.sampleUniformInterval (t n) n
        match j? with
        | none => pure false
        | some j => if hj : j < t n then rSlot ⟨j, hj⟩ else pure false) ∧
      blockIdeal n = ProbComp.eval (do
        let j? ← ProbComp.sampleUniformInterval (t n) n
        match j? with
        | none => pure false
        | some j => if hj : j < t n then iSlot ⟨j, hj⟩ else pure false) ∧
      (∀ j : Fin (t n), ProbComp.eval (rSlot j) =
        ProbComp.eval (OracleComp.pi (Game.hybridFamily fReal fSim j.val) >>= K)) ∧
      (∀ j : Fin (t n), ProbComp.eval (iSlot j) =
        ProbComp.eval (OracleComp.pi (Game.hybridFamily fReal fSim (j.val + 1)) >>= K))) :
    Negligible fun n => Game.advantage (realGame n) (idealGame n) := by
  have _ := negligible_inv_two_pow
  have hbound : ∀ n, Game.advantage (realGame n) (idealGame n) ≤
      (t n : ℝ≥0) * Game.advantage (blockReal n) (blockIdeal n) + ((2 : ℝ≥0) ^ n)⁻¹ := by
    intro n
    obtain ⟨α, fReal, fSim, K, rSlot, iSlot, hrEq, hiEq, hbr, hbi, hrSlot, hiSlot⟩ := hStep n
    let g : ℕ → Game := fun k =>
      ProbComp.eval (OracleComp.pi (Game.hybridFamily fReal fSim k) >>= K)
    have hElim (slot : Fin (t n) → ProbComp Bool) (target : ℕ → Game)
        (hslot : ∀ j : Fin (t n), ProbComp.eval (slot j) = target j.val) :
        ProbComp.eval (do
          let j? ← ProbComp.sampleUniformInterval (t n) n
          match j? with
          | none => pure false
          | some j => if hj : j < t n then slot ⟨j, hj⟩ else pure false) =
        (ProbComp.eval (ProbComp.sampleUniformInterval (t n) n)).bind fun j? =>
          j?.elim (PMF.pure false) target := by
      simpa only [PMF.pure_bind] using Game.eval_bind_sampleUniformInterval_elim n (PMF.pure ())
        (fun j? _ => match j? with
          | none => pure false
          | some j => if hj : j < t n then slot ⟨j, hj⟩ else pure false)
        target (fun _ => ProbComp.eval_pure false) fun j => by
          simpa only [dite_eq_left j.isLt, PMF.pure_bind] using hslot j
    rw [hrEq, hiEq]
    simpa only [g, Game.hybridFamily_zero, Game.hybridFamily_self,
      hbr.trans (hElim rSlot g hrSlot), hbi.trans (hElim iSlot (fun k => g (k + 1)) hiSlot)] using
      Game.advantage_hybrid_interval_le (t n) n g
  negligible using hbound

/-- Along every deterministic polynomial-time input schedule `(delta, γ)` (with no `Δ ≠ 0` side
condition), if `F` satisfies the novel randomized-block Base-OT sender assumption
`F.BlockOTSenderInd delta γ`, then every uniform strict-PPT distinguisher `D` has `Negligible`
advantage in the declared-transcript / declared-state Reverse-Gilboa corrupted VOLE-Receiver
comparison game against `revGilboaReceiverSim`. -/
theorem negligible_corruptReceiverAdvantage_of_blockOTSenderInd {F : RevGilboaVOLEFamily}
    (hF : F.IsEfficient) {delta : ℕ → List Bool} {γ : ℕ → List (List Bool)}
    (hdel : ComputableInPolyTime delta encUnary encBits)
    (hγ : ComputableInPolyTime γ encUnary (encList encBits))
    (hOT : F.BlockOTSenderInd delta γ)
    {D : ℕ → WordVOLECorr × WordRevGilboaReceiverView → ProbComp Bool}
    (hD : IsPPTOn encRevGilboaRecvInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval do
          let out ← revGilboaBaseVoleExec (F.pow2 n) (F.otFam.ot n) (F.typedDelta delta n)
            (F.typedGamma γ n)
          F.typedRecvDist D n (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin (F.t n) → F.R.Carrier n)
          let viewR ← revGilboaReceiverSim (F.pow2 n) (F.otFam.simOTS n) (F.typedDelta delta n) w
          let u : Fin (F.t n) → F.R.Carrier n := fun j => toDelta (F.pow2 n) (F.typedGamma γ n j)
          F.typedRecvDist D n (⟨u, fun j => w j - u j * F.typedDelta delta n,
            F.typedDelta delta n, w⟩, viewR)) := by
  refine revGilboa_blockHybrid_negligible hF.t.polynomiallyBounded
    (hOT (F.revGilboaWordToOTSenderDist delta γ D)
      (isPPTOn_revGilboaWordToOTSenderDist hF hdel hγ hD)) fun n => ?_
  let fReal := fun k => revGilboaRecvBlockReal (F.pow2 n) (F.otFam.ot n) (F.typedDelta delta n)
    (F.typedGamma γ n k)
  let fSim := fun k => revGilboaRecvBlockSim (F.pow2 n) (F.otFam.simOTS n) (F.typedDelta delta n)
    (F.typedGamma γ n k)
  let K : (Fin (F.t n) → RevGilboaRecvBlock (F.otFam.d n) (F.R.Carrier n) (List Bool)) →
      ProbComp Bool := fun p =>
    let r : Fin (F.t n) → Fin (F.otFam.d n) → F.R.Carrier n := fun k => (p k).masks
    let w := revGilboaComputeW r
    F.typedRecvDist D n (⟨fun k => toDelta (F.pow2 n) (F.typedGamma γ n k),
      fun k => (p k).shareV, F.typedDelta delta n, w⟩, ⟨F.typedDelta delta n, r,
      fun k => (p k).trOT, w⟩)
  refine ⟨_, fReal, fSim, K,
    fun j => do
      let rj ← ProbComp.uniform (Fin (F.otFam.d n) → F.R.Carrier n)
      let m := otMul2BasisPairs (F.pow2 n) (F.typedDelta delta n) rj
      let out ← (F.otFam.ot n).exec m (F.typedGamma γ n j)
      F.revGilboaWordToOTSenderDist delta γ D n ⟨j.val, F.R.encodeVec n rj,
        F.otFam.encodePairs n m, out.senderTranscript, F.R.encodeVec n out.chosen⟩,
    fun j => do
      let rj ← ProbComp.uniform (Fin (F.otFam.d n) → F.R.Carrier n)
      let m := otMul2BasisPairs (F.pow2 n) (F.typedDelta delta n) rj
      let trS ← F.otFam.simOTS n m
      F.revGilboaWordToOTSenderDist delta γ D n ⟨j.val, F.R.encodeVec n rj,
        F.otFam.encodePairs n m, trS, F.R.encodeVec n fun i => m i (F.typedGamma γ n j i)⟩,
    revGilboaRecv_eval_real_eq _ _ _ _ _, revGilboaRecv_eval_sim_eq _ _ _ _ _, rfl, rfl,
    fun j => by
      simp only [revGilboaWordToOTSenderDist, j.isLt, ↓reduceDIte,
        BitRingFamily.decodeVec_encodeVec, revGilboaToOTSenderDist]
      rw [← Game.eval_piSlotDistinguisher_real fReal fSim K j]
      simp only [fReal, revGilboaRecvBlockReal, pmf_norm, ProbComp.eval_uniform]
      rfl,
    fun j => by
      simp only [revGilboaWordToOTSenderDist, j.isLt, ↓reduceDIte,
        BitRingFamily.decodeVec_encodeVec]
      rw [← Game.eval_piSlotDistinguisher_ideal fReal fSim K j]
      simpa only [pmf_norm, ProbComp.eval_uniform] using
        (revGilboaRecv_slot_sim_eq (F.pow2 n) (F.otFam.ot n) (F.otFam.simOTS n)
          (F.typedDelta delta n) (F.typedGamma γ n) (F.typedRecvDist D n) j).symm⟩

/-- Along every deterministic polynomial-time input schedule `(delta, γ)` (with no `Δ ≠ 0` side
condition), if `F` satisfies the novel randomized-block Base-OT receiver assumption
`F.BlockOTRecvInd delta γ`, then every uniform strict-PPT distinguisher `D` has `Negligible`
advantage in the declared-transcript / declared-state Reverse-Gilboa corrupted VOLE-Sender
comparison game against `revGilboaSenderSim`. -/
theorem negligible_corruptSenderAdvantage_of_blockOTRecvInd {F : RevGilboaVOLEFamily}
    (hF : F.IsEfficient) {delta : ℕ → List Bool} {γ : ℕ → List (List Bool)}
    (hdel : ComputableInPolyTime delta encUnary encBits)
    (hγ : ComputableInPolyTime γ encUnary (encList encBits))
    (hOT : F.BlockOTRecvInd delta γ)
    {D : ℕ → WordRevGilboaSenderView × WordVOLECorr → ProbComp Bool}
    (hD : IsPPTOn encRevGilboaSenderInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval do
          let out ← revGilboaBaseVoleExec (F.pow2 n) (F.otFam.ot n) (F.typedDelta delta n)
            (F.typedGamma γ n)
          F.typedSenderDist D n (out.senderView, out.corr))
        (ProbComp.eval do
          let v ← ProbComp.uniform (Fin (F.t n) → F.R.Carrier n)
          let viewS ← revGilboaSenderSim (F.otFam.simOTR n) (F.typedGamma γ n) v
          F.typedSenderDist D n
            (viewS, voleSample (fun j => toDelta (F.pow2 n) (F.typedGamma γ n j)) v
              (F.typedDelta delta n))) := by
  refine revGilboa_blockHybrid_negligible hF.t.polynomiallyBounded
    (hOT (F.revGilboaWordToOTRecvDist delta γ D)
      (isPPTOn_revGilboaWordToOTRecvDist hF hdel hγ hD)) fun n => ?_
  let fReal := fun k => revGilboaSendBlockReal (F.pow2 n) (F.otFam.ot n) (F.typedDelta delta n)
    (F.typedGamma γ n k)
  let fSim := fun k => revGilboaSendBlockSim (F.pow2 n) (F.otFam.simOTR n) (F.typedDelta delta n)
    (F.typedGamma γ n k)
  let K : (Fin (F.t n) → RevGilboaSendBlock (F.otFam.d n) (F.R.Carrier n) (List Bool)) →
      ProbComp Bool := fun p =>
    let chosen : Fin (F.t n) → Fin (F.otFam.d n) → F.R.Carrier n := fun k => (p k).chosen
    F.typedSenderDist D n (⟨F.typedGamma γ n, chosen, fun k => (p k).trOT,
      revGilboaComputeV chosen⟩, ⟨fun k => toDelta (F.pow2 n) (F.typedGamma γ n k),
      revGilboaComputeV chosen, F.typedDelta delta n, fun k => (p k).shareW⟩)
  refine ⟨_, fReal, fSim, K,
    fun j => do
      let rj ← ProbComp.uniform (Fin (F.otFam.d n) → F.R.Carrier n)
      let m := otMul2BasisPairs (F.pow2 n) (F.typedDelta delta n) rj
      let out ← (F.otFam.ot n).exec m (F.typedGamma γ n j)
      F.revGilboaWordToOTRecvDist delta γ D n ⟨j.val, F.R.encodeVec n rj,
        F.otFam.encodePairs n m, F.R.encodeVec n out.chosen, out.receiverTranscript⟩,
    fun j => do
      let rj ← ProbComp.uniform (Fin (F.otFam.d n) → F.R.Carrier n)
      let m := otMul2BasisPairs (F.pow2 n) (F.typedDelta delta n) rj
      let chosen : Fin (F.otFam.d n) → F.R.Carrier n := fun i => m i (F.typedGamma γ n j i)
      let trR ← F.otFam.simOTR n (F.typedGamma γ n j) chosen
      F.revGilboaWordToOTRecvDist delta γ D n ⟨j.val, F.R.encodeVec n rj,
        F.otFam.encodePairs n m, F.R.encodeVec n chosen, trR⟩,
    revGilboaSend_eval_real_eq _ _ _ _ _, revGilboaSend_eval_sim_eq _ _ _ _ _, rfl, rfl,
    fun j => by
      simp only [revGilboaWordToOTRecvDist, j.isLt, ↓reduceDIte, BitRingFamily.decodeVec_encodeVec,
        revGilboaToOTRecvDist]
      rw [← Game.eval_piSlotDistinguisher_real fReal fSim K j]
      simp only [fReal, revGilboaSendBlockReal, pmf_norm, ProbComp.eval_uniform]
      rfl,
    fun j => by
      simp only [revGilboaWordToOTRecvDist, j.isLt, ↓reduceDIte, BitRingFamily.decodeVec_encodeVec]
      rw [← Game.eval_piSlotDistinguisher_ideal fReal fSim K j]
      simpa only [pmf_norm, ProbComp.eval_uniform] using
        (revGilboaSend_slot_sim_eq (F.pow2 n) (F.otFam.ot n) (F.otFam.simOTR n)
          (F.typedDelta delta n) (F.typedGamma γ n) (F.typedSenderDist D n) j).symm⟩

end RevGilboaVOLEFamily

/-! ## 6. Growing-Parameter Non-Vacuity Witness (Reverse Gilboa) -/

section ReverseWitness

private noncomputable def witnessRevFam : RevGilboaVOLEFamily where
  R := bitVecRingFamily
  otFam :=
    { d := fun n => n + 1
      ot := fun n => idealBaseOTScheme (n + 1) ([] : List Bool) ([] : List Bool)
      simOTS := fun _ _ => pure []
      simOTR := fun _ _ _ => pure []
      wordSimOTS := fun _ _ => pure []
      wordSimOTR := fun _ _ _ => pure []
      eval_wordSimOTS_eq := fun _ _ => rfl
      eval_wordSimOTR_eq := fun _ _ _ => rfl
      wordExec := fun n m γ => pure ⟨[], (List.range (n + 1)).map fun i =>
        let p := m.getD i ⟨[], []⟩
        if γ.getD i false then p.m1 else p.m0, []⟩
      eval_wordExec_eq := fun n m γ => by
        simp only [idealBaseOTScheme, ProbComp.eval_pure, PMF.pure_map]
        congr 1
        congr 1
        apply List.ext_getElem (by simp)
        intro i hi _
        simp only [List.length_map, List.length_range] at hi
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
          List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
        cases γ ⟨i, hi⟩ <;> rfl }
  t n := n + 1
  pow2 n i := Pi.single i (1 : ZMod 2)
  wordPow2 n := BitString.listSingles (n + 1)
  wordPow2_eq n := (bitVecRingFamily_encodeVec_single n).symm

private theorem witnessRevFam_isEfficient : witnessRevFam.IsEfficient where
  ring := bitVecRingFamily_isEfficient
  ot :=
    { toBase :=
        { d := by unfold witnessRevFam; polytime
          msgLen := bitVecRingFamily_isEfficient.bitLen
          wordSimOTS := by unfold witnessRevFam; realize_ppt
          wordSimOTR := by unfold witnessRevFam; realize_ppt }
      wordExec := by
        unfold witnessRevFam
        have hch : ComputableInPolyTime (fun p : ℕ × List WordMsgPair × List Bool =>
            (List.range (p.1 + 1)).map fun i =>
              let pair := p.2.1.getD i ⟨[], []⟩
              if p.2.2.getD i false then pair.m1 else pair.m0)
            encWordBaseOTExecInput (encList encBits) :=
          ComputableInPolyTime.mapWithInput (by polytime) (by polytime)
        realize_ppt }
  t := by unfold witnessRevFam; polytime
  wordPow2 := by unfold witnessRevFam; polytime

/-- Growing-parameter uniform non-vacuity witness (`d n = t n = n + 1`, ring `Fin (n + 1) → ZMod 2`,
at nonzero `Δ = 1` exercising the coordinate-basis `toDelta` path) instantiating both
Reverse-Gilboa asymptotic headlines and both strict-PPT simulator certificates. -/
private example :
    let delOne : ℕ → List Bool := fun n => List.replicate (n + 1) true
    let γOne : ℕ → List (List Bool) := fun n => List.replicate (n + 1) (List.replicate (n + 1) true)
    (IsPPTOn (encProd encUnary (encProd encBits (encList encBits))) encWordRevGilboaReceiverView
      fun p => witnessRevFam.wordRevGilboaReceiverSim p.1 p.2.1 p.2.2) ∧
    (IsPPTOn (encProd encUnary (encProd (encList encBits) (encList encBits)))
      encWordRevGilboaSenderView fun p => witnessRevFam.wordRevGilboaSenderSim p.1 p.2.1 p.2.2) ∧
    (∀ D, IsPPTOn encRevGilboaRecvInput encBool (fun p => D p.1 p.2) →
      Negligible fun n => Game.advantage
        (ProbComp.eval do
          let out ← revGilboaBaseVoleExec (witnessRevFam.pow2 n) (witnessRevFam.otFam.ot n)
            (witnessRevFam.typedDelta delOne n) (witnessRevFam.typedGamma γOne n)
          witnessRevFam.typedRecvDist D n (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin (witnessRevFam.t n) → witnessRevFam.R.Carrier n)
          let viewR ← revGilboaReceiverSim (witnessRevFam.pow2 n) (witnessRevFam.otFam.simOTS n)
            (witnessRevFam.typedDelta delOne n) w
          let u := fun j => toDelta (witnessRevFam.pow2 n) (witnessRevFam.typedGamma γOne n j)
          witnessRevFam.typedRecvDist D n
            (⟨u, fun j => w j - u j * witnessRevFam.typedDelta delOne n,
              witnessRevFam.typedDelta delOne n, w⟩, viewR))) ∧
    (∀ D, IsPPTOn encRevGilboaSenderInput encBool (fun p => D p.1 p.2) →
      Negligible fun n => Game.advantage
        (ProbComp.eval do
          let out ← revGilboaBaseVoleExec (witnessRevFam.pow2 n) (witnessRevFam.otFam.ot n)
            (witnessRevFam.typedDelta delOne n) (witnessRevFam.typedGamma γOne n)
          witnessRevFam.typedSenderDist D n (out.senderView, out.corr))
        (ProbComp.eval do
          let v ← ProbComp.uniform (Fin (witnessRevFam.t n) → witnessRevFam.R.Carrier n)
          let viewS ← revGilboaSenderSim (witnessRevFam.otFam.simOTR n)
            (witnessRevFam.typedGamma γOne n) v
          witnessRevFam.typedSenderDist D n
            (viewS, voleSample
              (fun j => toDelta (witnessRevFam.pow2 n) (witnessRevFam.typedGamma γOne n j)) v
              (witnessRevFam.typedDelta delOne n)))) := by
  intro delOne γOne
  have hdelOne : ComputableInPolyTime delOne encUnary encBits := by polytime
  have hγOne : ComputableInPolyTime γOne encUnary (encList encBits) := by polytime
  have hRevOTS : witnessRevFam.BlockOTSenderInd delOne γOne := fun A _ => by
    have heq : ∀ n, witnessRevFam.blockOTSenderRealGame delOne γOne A n =
        witnessRevFam.blockOTSenderIdealGame delOne γOne A n := fun n => by
      simp [RevGilboaVOLEFamily.blockOTSenderRealGame, RevGilboaVOLEFamily.blockOTSenderIdealGame,
        witnessRevFam, idealBaseOTScheme]
    simp [heq]
  have hRevOTR : witnessRevFam.BlockOTRecvInd delOne γOne := fun A _ => by
    have heq : ∀ n, witnessRevFam.blockOTRecvRealGame delOne γOne A n =
        witnessRevFam.blockOTRecvIdealGame delOne γOne A n := fun n => by
      simp [RevGilboaVOLEFamily.blockOTRecvRealGame, RevGilboaVOLEFamily.blockOTRecvIdealGame,
        witnessRevFam, idealBaseOTScheme]
    simp [heq]
  exact ⟨RevGilboaVOLEFamily.isPPTOn_wordRevGilboaReceiverSim witnessRevFam_isEfficient,
    RevGilboaVOLEFamily.isPPTOn_wordRevGilboaSenderSim witnessRevFam_isEfficient,
    fun D hD => RevGilboaVOLEFamily.negligible_corruptReceiverAdvantage_of_blockOTSenderInd
      witnessRevFam_isEfficient hdelOne hγOne hRevOTS hD,
    fun D hD => RevGilboaVOLEFamily.negligible_corruptSenderAdvantage_of_blockOTRecvInd
      witnessRevFam_isEfficient hdelOne hγOne hRevOTR hD⟩

end ReverseWitness

end Cslib.Crypto.Protocols.VOLE
