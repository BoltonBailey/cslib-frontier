/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PuncturablePRF.Security
public import CslibFrontier.Crypto.Protocols.OT.BaseOT.Sampled
public import CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.UniformBase
public import CslibFrontier.Languages.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Crypto.Game.HybridInterval
import CslibFrontier.Crypto.Protocols.VOLE.SPVOLE.Uniform
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Uniform Multi-Tree Layer-2 SPVOLE Hybrid Reductions

Certifies the three shared Layer-2 multi-tree SPVOLE reductions from
`CslibFrontier/Crypto/Protocols/VOLE/SilentVOLE/Basic.lean` (`svToLayer2OTRecvDist`,
`svToLayer2PPRFDist`, `svToLayer2OTSenderDist`) as uniform strict-PPT programs over any
`ExecSPVOLEFamily` (an exact-width dyadic finite commutative ring family with `F.R.bitLen n = n`
and polynomially bounded domain size `2 ^ F.d n`) and `RegularRingCode`
(`CslibFrontier/Crypto/Protocols/VOLE/SilentVOLE/UniformBase.lean`), and discharges the
`C.blocks n`-tree Layer-2 SPVOLE compression hybrids for any valid strict-PPT Layer-1 sampler
against uniform strict-PPT distinguishers under semi-honest declared-transcript / declared-state
`BaseOTScheme` semantics (reused by both Forward Silent-VOLE and Reverse-Gilboa Silent-VOLE):

* **Corrupted VOLE Sender (`multiTreeWordToOTRecvDist`, `multiTreeWordToPPRFAdv`,
  `multiTree_spvole_corruptSender_negligible_of_sampledOTRecvInd_prg`):** directly wraps
  `svToLayer2OTRecvDist` and `svToLayer2PPRFDist`, certifies them via `IsPPTOn` and
  `TwoStage.IsPPT`, and proves negligible distinguishing advantage across all `C.blocks n` trees
  (with uniformly and independently sampled puncture offsets `α`) from the novel
  `BaseOTFamily.SampledOTRecvInd` assumption and `PseudorandomGenerator F.generator F.genLen` via
  `Game.advantage_hybrid_interval_le`.
* **Corrupted VOLE Receiver (`multiTreeWordToOTSenderDist`,
  `multiTree_spvole_corruptReceiver_negligible_of_sampledOTSenderInd`):** directly wraps
  `svToLayer2OTSenderDist`, certifies it via `IsPPTOn`, and proves negligible distinguishing
  advantage across all `C.blocks n` trees (with uniformly and independently sampled `α`) from the
  novel `BaseOTFamily.SampledOTSenderInd` assumption via `Game.advantage_hybrid_interval_le`.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.MultiTreeOTAux`,
  `Cslib.Crypto.Protocols.VOLE.encMultiTreeOTAux`,
  `Cslib.Crypto.Protocols.VOLE.decMultiTreeOTAux`: framed auxiliary state record and total
  polynomial-time decoder packed inside `WordSampledOTInput.aux`.
* `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.multiTreeWordToOTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.multiTreeWordToPPRFAdv`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.multiTreeWordToOTSenderDist`: uniform multi-tree
  Layer-2 reductions directly applying `svToLayer2OTRecvDist`, `svToLayer2PPRFDist`, and
  `svToLayer2OTSenderDist`.

## Main results

* `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.isPPTOn_multiTreeWordToOTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.isPPT_multiTreeWordToPPRFAdv`,
  `Cslib.Crypto.Protocols.VOLE.ExecSPVOLEFamily.isPPTOn_multiTreeWordToOTSenderDist`: uniform
  strict-PPT certificates for all three Layer-2 reductions.
* `ExecSPVOLEFamily.multiTree_spvole_corruptSender_negligible_of_sampledOTRecvInd_prg`,
  `ExecSPVOLEFamily.multiTree_spvole_corruptReceiver_negligible_of_sampledOTSenderInd`: shared
  Layer-2 multi-tree hybrid discharge steps for arbitrary valid strict-PPT Layer-1 samplers.
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.OT Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal Matrix NNReal

/-- Auxiliary state packed inside `WordSampledOTInput.aux` for multi-tree Layer-2 OT2 hybrids. -/
@[ext] structure MultiTreeOTAux where
  /-- Hybrid tree index `j`. -/
  slot : ℕ
  /-- Word-encoded Layer-1 output. -/
  layer1 : WordLayer1Out
  /-- All `t` punctured-index words. -/
  alphas : List (List Bool)
  /-- Root seed `s` for slot `j`. -/
  rootSeed : List Bool
  deriving DecidableEq

/-- Framed encoding and total polynomial-time decoder for `MultiTreeOTAux` in field order `slot,
layer1, alphas, rootSeed`: unary `slot` (`Decoder.unary`), `layer1` (`decWordLayer1Out`), and
`alphas` (`Decoder.list Decoder.bits`) are length-framed via nested `encProd`, and `rootSeed`
(`Decoder.bits`) is trailing. -/
dec_structure encMultiTreeOTAux decMultiTreeOTAux : MultiTreeOTAux where
  slot : Decoder.unary, layer1 : decWordLayer1Out,
  alphas : (Decoder.list Decoder.bits), rootSeed : Decoder.bits

private structure MultiTreeOTCtx where
  param : ℕ
  aux : MultiTreeOTAux
  tr : List Bool
  chosen : List (List Bool)
  deriving DecidableEq

namespace ExecSPVOLEFamily

/-! ## 1. Certified Uniform Multi-Tree Layer-2 Reductions -/

/-- Uniform corrupted-sender OT2-receiver reduction directly applying `svToLayer2OTRecvDist`. -/
@[expose] noncomputable def multiTreeWordToOTRecvDist (F : ExecSPVOLEFamily)
    (C : RegularRingCode F.R)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool)
    (n : ℕ) (chal : WordSampledOTRecvChal) : ProbComp Bool :=
  match (Decoder.option decMultiTreeOTAux).decode chal.aux with
  | none => pure false
  | some aux =>
    if hj : aux.slot < C.blocks n then
      let S := F.toSPVOLEFamily
      svToLayer2OTRecvDist (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n) (F.otFam.simOTR n)
        (C.parityCheckMatrixAt n (F.d n)) (F.R.decodeElem n aux.layer1.delta)
        (fun i => BitString.ofList (F.d n) (aux.alphas.getD i.val []))
        (F.R.decodeVec n (C.blocks n) aux.layer1.uBase)
        (F.R.decodeVec n (C.blocks n) aux.layer1.vBase)
        (F.R.decodeVec n (C.blocks n) aux.layer1.wBase)
        (fun p => D n (aux.layer1.aux, F.R.encodeVOLECorr n p.1,
          List.ofFn fun i => S.encodeSenderView n (p.2 i)))
        ⟨aux.slot, hj⟩ (BitString.ofList n aux.rootSeed)
        (S.otFam.decodeMsgs n chal.chosen, chal.trR)
    else pure false

/-- Uniform two-stage selective PPRF adversary directly applying `svToLayer2PPRFDist`. -/
@[expose] noncomputable def multiTreeWordToPPRFAdv (F : ExecSPVOLEFamily)
    (C : RegularRingCode F.R) (wordLayer1 : ℕ → ProbComp WordLayer1Out)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool)
    (n : ℕ) : TwoStage Unit (List Bool) GGM.PuncturedChallenge Bool Unit where
  choose _ := do
    let αStar ← BitString.sampleList (F.d n)
    return (αStar, ())
  guess _ ch := do
    let j? ← ProbComp.sampleUniformInterval (C.blocks n) n
    match j? with
    | none => pure false
    | some j =>
      if hj : j < C.blocks n then
        let S := F.toSPVOLEFamily
        let l1 ← wordLayer1 n
        let αs ← (List.range (C.blocks n)).mapM fun _ => BitString.sampleList (F.d n)
        let α := Function.update (fun i : Fin (C.blocks n) =>
          BitString.ofList (F.d n) (αs.getD i.val [])) ⟨j, hj⟩
          (BitString.ofList (F.d n) ch.key.puncturedPoint)
        svToLayer2PPRFDist (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n) (F.otFam.simOTR n)
          (C.parityCheckMatrixAt n (F.d n)) (F.R.decodeElem n l1.delta) α
          (F.R.decodeVec n (C.blocks n) l1.uBase) (F.R.decodeVec n (C.blocks n) l1.vBase)
          (F.R.decodeVec n (C.blocks n) l1.wBase)
          (fun p => D n (l1.aux, F.R.encodeVOLECorr n p.1,
            List.ofFn fun i => S.encodeSenderView n (p.2 i)))
          ⟨j, hj⟩ (S.decodePuncturedKey n ch.key, BitString.ofList n ch.value)
      else pure false

/-- Uniform corrupted-receiver OT2-sender reduction directly applying `svToLayer2OTSenderDist`. -/
@[expose] noncomputable def multiTreeWordToOTSenderDist (F : ExecSPVOLEFamily)
    (C : RegularRingCode F.R)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLEReceiverView → ProbComp Bool)
    (n : ℕ) (chal : WordSampledOTSenderChal) : ProbComp Bool :=
  match (Decoder.option decMultiTreeOTAux).decode chal.aux with
  | none => pure false
  | some aux =>
    if hj : aux.slot < C.blocks n then
      let S := F.toSPVOLEFamily
      svToLayer2OTSenderDist (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n) (F.otFam.simOTS n)
        (C.parityCheckMatrixAt n (F.d n)) (F.R.decodeElem n aux.layer1.delta)
        (fun i => BitString.ofList (F.d n) (aux.alphas.getD i.val []))
        (F.R.decodeVec n (C.blocks n) aux.layer1.uBase)
        (F.R.decodeVec n (C.blocks n) aux.layer1.vBase)
        (F.R.decodeVec n (C.blocks n) aux.layer1.wBase)
        (fun p => D n (aux.layer1.aux, F.R.encodeVOLECorr n p.1,
          List.ofFn fun i => S.encodeReceiverView n (p.2 i)))
        ⟨aux.slot, hj⟩ (BitString.ofList n aux.rootSeed)
        (chal.trS, S.otFam.decodeMsgs n chal.chosen)
    else pure false

/-! ## 2. Word-Level Realizations, Agreement, and PPT Certificates -/

attribute [local fun_prop] isPPTOn_rangeMapM RegularRingCode.poly_syndrome
  RegularRingCode.poly_mulVecBlocks SPVOLEFamily.poly_wordLevelSums SPVOLEFamily.poly_wordTreeLeaves
  SPVOLEFamily.poly_wordOTRecvSlot SPVOLEFamily.poly_wordOTSenderSlot
  SPVOLEFamily.isPPTOn_wordPPRFChalSlot GGM.encPuncturedChallenge_key_polyTime
  GGM.encPuncturedKeyWord_puncturedPoint_polyTime

private def wordHonestShare (S : SPVOLEFamily) (isAdd : Bool) (n : ℕ)
    (Δ α uBase : List Bool) (vec : List (List Bool)) : List (List Bool) :=
  let αC := BitString.listRow (S.d n) 0 α
  let uΔ := S.R.wordMul n (BitString.listRow (S.R.bitLen n) 0 uBase)
    (BitString.listRow (S.R.bitLen n) 0 Δ)
  (BitString.enumList (S.d n)).zipIdx.map fun (x, r) =>
    let vr := BitString.listRow (S.R.bitLen n) 0 (vec.getD r [])
    if x == αC then if isAdd then S.R.wordAdd n uΔ vr else S.R.wordSub n vr uΔ else vr

private theorem wordHonestShare_eq (S : SPVOLEFamily) (isAdd : Bool) (n : ℕ)
    (Δ α uBase : List Bool) (vec : BitString (S.d n) → S.R.Carrier n) :
    wordHonestShare S isAdd n Δ α uBase (S.encodeFieldVec n vec) =
      S.encodeFieldVec n fun x =>
        if isAdd then
          (if x = BitString.ofList (S.d n) α then S.R.decodeElem n uBase else 0) *
            S.R.decodeElem n Δ + vec x
        else vec x - (if x = BitString.ofList (S.d n) α then S.R.decodeElem n uBase else 0) *
          S.R.decodeElem n Δ :=
  List.ext_getElem (by simp [wordHonestShare, SPVOLEFamily.encodeFieldVec,
      BitRingFamily.encodeVec]) fun r hr _ => by
    have hr' : r < 2 ^ S.d n := by simpa [wordHonestShare] using hr
    simp only [wordHonestShare, SPVOLEFamily.encodeFieldVec, BitRingFamily.encodeVec,
      BitString.enumList_eq_ofFn, List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn,
      zero_add, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hr', ↓reduceDIte, Option.getD_some,
      BitString.listRow_zero, ← S.R.encodeElem_decodeElem_eq_listRow, S.R.decodeElem_encodeElem]
    by_cases hx : (BitString.equivFin (S.d n)).symm ⟨r, hr'⟩ = BitString.ofList (S.d n) α <;>
      cases isAdd <;>
      simp [hx, BitRingFamily.encodeElem, BitRingFamily.wordSub, S.R.wordMul_eq,
        S.R.wordNeg_eq, S.R.wordAdd_eq, sub_eq_add_neg, List.ofFn_injective.eq_iff]

private theorem poly_wordHonestShare {S : SPVOLEFamily} (hS : S.IsEfficient) (isAdd : Bool) :
    ComputableInPolyTime (fun (n, Δ, α, uB, vec) => wordHonestShare S isAdd n Δ α uB vec)
      (encProd encUnary (encProd encBits (encProd encBits (encProd encBits (encList encBits)))))
      (encList encBits) := by
  have ⟨_, _, _, _, _⟩ := hS.ring
  have := hS.ot.d
  have := poly_bitsEnumList_le hS.twoPowD (encIn := encProd encUnary (encProd encBits
    (encProd encBits (encProd encBits (encList encBits))))) (param := fun (n, _, _, _, _) => n)
    (k := fun (n, _, _, _, _) => S.d n) (by realize_ppt) (by realize_ppt) (fun _ => le_rfl)
  realize_ppt [wordHonestShare, BitRingFamily.wordSub]

private noncomputable def wordSenderSimSlot (F : ExecSPVOLEFamily) (n : ℕ)
    (Δ α uBase vBase : List Bool) : ProbComp (WordSPVOLESenderView × List (List Bool)) := do
  let viewS ← F.toSPVOLEFamily.wordSimSPVOLESender n α uBase vBase
  return (viewS, wordHonestShare F.toSPVOLEFamily true n Δ α uBase viewS.v)

private noncomputable def wordSenderRealSlot (F : ExecSPVOLEFamily) (n : ℕ)
    (wBase α uBase vBase : List Bool) : ProbComp (WordSPVOLESenderView × List (List Bool)) := do
  let out ← F.wordSpvoleExec n wBase α uBase vBase
  return (out.senderView, out.w)

private noncomputable def wordRecvSimSlot (F : ExecSPVOLEFamily) (n : ℕ)
    (Δ α uBase wBase : List Bool) : ProbComp (WordSPVOLEReceiverView × List (List Bool)) := do
  let viewR ← F.toSPVOLEFamily.wordSimSPVOLEReceiver n wBase
  return (viewR, wordHonestShare F.toSPVOLEFamily false n Δ α uBase
    (F.toSPVOLEFamily.wordTreeLeaves n viewR.rootSeed))

private noncomputable def wordRecvRealSlot (F : ExecSPVOLEFamily) (n : ℕ)
    (wBase α uBase vBase : List Bool) : ProbComp (WordSPVOLEReceiverView × List (List Bool)) := do
  let out ← F.wordSpvoleExec n wBase α uBase vBase
  return (out.receiverView, out.v)

private def wordSenderPackCompress (F : ExecSPVOLEFamily) (C : RegularRingCode F.R) (n : ℕ)
    (l1 : WordLayer1Out) (αs : List (List Bool))
    (slots : List (WordSPVOLESenderView × List (List Bool))) :
    List Bool × WordVOLECorr × List WordSPVOLESenderView :=
  let C' := C.withBlockDepth F.d
  (l1.aux, ⟨C'.syndrome n αs l1.uBase, C'.mulVecBlocks n (slots.map fun sl => sl.1.v),
    BitString.listRow (F.R.bitLen n) 0 l1.delta, C'.mulVecBlocks n (slots.map Prod.snd)⟩,
    slots.map Prod.fst)

private def wordRecvPackCompress (F : ExecSPVOLEFamily) (C : RegularRingCode F.R) (n : ℕ)
    (l1 : WordLayer1Out) (αs : List (List Bool))
    (slots : List (WordSPVOLEReceiverView × List (List Bool))) :
    List Bool × WordVOLECorr × List WordSPVOLEReceiverView :=
  let C' := C.withBlockDepth F.d
  (l1.aux, ⟨C'.syndrome n αs l1.uBase, C'.mulVecBlocks n (slots.map Prod.snd),
    BitString.listRow (F.R.bitLen n) 0 l1.delta,
    C'.mulVecBlocks n (slots.map fun sl => F.toSPVOLEFamily.wordTreeLeaves n sl.1.rootSeed)⟩,
    slots.map Prod.fst)

private noncomputable def wordSenderOTSlot (F : ExecSPVOLEFamily) (c : MultiTreeOTCtx)
    (i : ℕ) : ProbComp (WordSPVOLESenderView × List (List Bool)) :=
  let αi := c.aux.alphas.getD i []
  let ui := c.aux.layer1.uBase.getD i []
  let vi := c.aux.layer1.vBase.getD i []
  let wi := c.aux.layer1.wBase.getD i []
  if i < c.aux.slot then wordSenderSimSlot F c.param c.aux.layer1.delta αi ui vi
  else if i = c.aux.slot then
    pure (F.toSPVOLEFamily.wordOTRecvSlot c.param wi αi ui vi c.aux.rootSeed c.chosen c.tr)
  else wordSenderRealSlot F c.param wi αi ui vi

private noncomputable def wordRecvOTSlot (F : ExecSPVOLEFamily) (c : MultiTreeOTCtx)
    (i : ℕ) : ProbComp (WordSPVOLEReceiverView × List (List Bool)) :=
  let αi := c.aux.alphas.getD i []
  let ui := c.aux.layer1.uBase.getD i []
  let vi := c.aux.layer1.vBase.getD i []
  let wi := c.aux.layer1.wBase.getD i []
  if i < c.aux.slot then wordRecvSimSlot F c.param c.aux.layer1.delta αi ui wi
  else if i = c.aux.slot then
    pure (F.toSPVOLEFamily.wordOTSenderSlot c.param wi αi vi c.aux.rootSeed c.tr c.chosen)
  else wordRecvRealSlot F c.param wi αi ui vi

private noncomputable def wordMultiTreeOTRed {Slot Out : Type} {F : ExecSPVOLEFamily}
    (C : RegularRingCode F.R) (n : ℕ) (auxBits tr : List Bool) (chosen : List (List Bool))
    (slotProg : MultiTreeOTCtx → ℕ → ProbComp Slot)
    (pack : ℕ → WordLayer1Out → List (List Bool) → List Slot → Out)
    (D : ℕ → Out → ProbComp Bool) : ProbComp Bool :=
  match (Decoder.option decMultiTreeOTAux).decode auxBits with
  | none => pure false
  | some aux =>
    if aux.slot < C.blocks n then do
      let slots ← (List.range (C.blocks n)).mapM (slotProg ⟨n, aux, tr, chosen⟩)
      D n (pack n aux.layer1 aux.alphas slots)
    else pure false

private noncomputable def wordMultiTreePPRFGuessRed (F : ExecSPVOLEFamily)
    (C : RegularRingCode F.R) (wordLayer1 : ℕ → ProbComp WordLayer1Out)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool)
    (n : ℕ) (ch : GGM.PuncturedChallenge) : ProbComp Bool := do
  let j? ← ProbComp.sampleUniformInterval (C.blocks n) n
  match j? with
  | none => pure false
  | some j =>
    if j < C.blocks n then
      let l1 ← wordLayer1 n
      let αs0 ← (List.range (C.blocks n)).mapM fun _ => BitString.sampleList (F.d n)
      let αStarC := BitString.listRow (F.d n) 0 ch.key.puncturedPoint
      let αs := (List.range (C.blocks n)).map fun i => if i = j then αStarC else αs0.getD i []
      let slots ← (List.range (C.blocks n)).mapM fun i =>
        let αi := αs.getD i []
        let ui := l1.uBase.getD i []
        let vi := l1.vBase.getD i []
        let wi := l1.wBase.getD i []
        if i < j then wordSenderSimSlot F n l1.delta αi ui vi
        else if i = j then F.toSPVOLEFamily.wordPPRFChalSlot n wi ch.key.puncturedPoint ui vi ch
        else wordSenderRealSlot F n wi αi ui vi
      D n (wordSenderPackCompress F C n l1 αs slots)
    else pure false

private def encSenderSlot (F : ExecSPVOLEFamily) (n : ℕ)
    (p : SPVOLESenderView n (F.d n) (F.R.Carrier n) (List Bool) ×
      (BitString (F.d n) → F.R.Carrier n)) : WordSPVOLESenderView × List (List Bool) :=
  (F.toSPVOLEFamily.encodeSenderView n p.1, F.toSPVOLEFamily.encodeFieldVec n p.2)

private def encRecvSlot (F : ExecSPVOLEFamily) (n : ℕ)
    (p : SPVOLEReceiverView n (F.R.Carrier n) (List Bool) ×
      (BitString (F.d n) → F.R.Carrier n)) : WordSPVOLEReceiverView × List (List Bool) :=
  (F.toSPVOLEFamily.encodeReceiverView n p.1, F.toSPVOLEFamily.encodeFieldVec n p.2)

private theorem eval_wordSenderSimSlot_eq (F : ExecSPVOLEFamily) (n : ℕ)
    (Δ α uBase vBase : List Bool) :
    ProbComp.eval (wordSenderSimSlot F n Δ α uBase vBase) =
      (ProbComp.eval (do
        let viewS ← spvoleSenderSim (F.toSPVOLEFamily.fixedGen n) (F.toSPVOLEFamily.leafEquiv n)
          (F.otFam.simOTR n) (BitString.ofList (F.d n) α)
          (F.R.decodeElem n uBase) (F.R.decodeElem n vBase)
        return (viewS, fun x => (if x = BitString.ofList (F.d n) α then F.R.decodeElem n uBase
          else 0) * F.R.decodeElem n Δ + viewS.v x))).map (encSenderSlot F n) := by
  simp only [wordSenderSimSlot, F.toSPVOLEFamily.eval_wordSimSPVOLESender_eq n, pmf_norm,
    encSenderSlot, SPVOLEFamily.encodeSenderView, wordHonestShare_eq, ↓reduceIte]
  rfl

private theorem eval_wordSenderRealSlot_eq (F : ExecSPVOLEFamily) (n : ℕ)
    (wBase α uBase vBase : List Bool) :
    ProbComp.eval (wordSenderRealSlot F n wBase α uBase vBase) =
      (ProbComp.eval (spvoleExec (F.toSPVOLEFamily.fixedGen n) (F.toSPVOLEFamily.leafEquiv n)
        (F.otFam.ot n) (F.R.decodeElem n wBase) (BitString.ofList (F.d n) α)
        (F.R.decodeElem n uBase) (F.R.decodeElem n vBase) >>= fun out =>
          pure (out.senderView, out.w))).map (encSenderSlot F n) := by
  simp only [wordSenderRealSlot, F.eval_wordSpvoleExec_eq n, encodeExecOut, encSenderSlot, pmf_norm]

private theorem eval_wordRecvSimSlot_eq (F : ExecSPVOLEFamily) (n : ℕ)
    (Δ α uBase wBase : List Bool) :
    ProbComp.eval (wordRecvSimSlot F n Δ α uBase wBase) =
      (ProbComp.eval (spvoleReceiverSim (F.toSPVOLEFamily.fixedGen n) (F.otFam.simOTS n)
        (F.R.decodeElem n wBase) >>= fun viewR => pure (viewR, fun x =>
          F.toSPVOLEFamily.leafEquiv n (GGM.evalBits (F.toSPVOLEFamily.fixedGen n) viewR.rootSeed x)
            - (if x = BitString.ofList (F.d n) α then F.R.decodeElem n uBase else 0) *
              F.R.decodeElem n Δ))).map (encRecvSlot F n) := by
  simp only [wordRecvSimSlot, F.toSPVOLEFamily.eval_wordSimSPVOLEReceiver_eq n, pmf_norm,
    encRecvSlot, SPVOLEFamily.encodeReceiverView, F.toSPVOLEFamily.wordTreeLeaves_eq n,
    wordHonestShare_eq, Bool.false_eq_true, ↓reduceIte]

private theorem wordSenderPackCompress_eq (F : ExecSPVOLEFamily) (C : RegularRingCode F.R)
    (n : ℕ) (l1 : WordLayer1Out) (αs : List (List Bool))
    (xs : Fin (C.blocks n) → SPVOLESenderView n (F.d n) (F.R.Carrier n) (List Bool) ×
      (BitString (F.d n) → F.R.Carrier n)) :
    let p := svSenderCompress (C.parityCheckMatrixAt n (F.d n)) (F.R.decodeElem n l1.delta)
      (fun i => BitString.ofList (F.d n) (αs.getD i [])) (F.R.decodeVec n (C.blocks n) l1.uBase) xs
    wordSenderPackCompress F C n l1 αs (List.ofFn fun i => encSenderSlot F n (xs i)) =
      (l1.aux, F.R.encodeVOLECorr n p.1,
        List.ofFn fun i => F.toSPVOLEFamily.encodeSenderView n (p.2 i)) := by
  simp only [wordSenderPackCompress, svSenderCompress, BitRingFamily.encodeVOLECorr, encSenderSlot,
    SPVOLEFamily.encodeSenderView, SPVOLEFamily.encodeFieldVec, List.map_ofFn, Function.comp_def,
    (C.withBlockDepth F.d).syndrome_of_raw_eq n (F.d n) rfl, ← F.R.encodeElem_decodeElem_eq_listRow]
  rw [(C.withBlockDepth F.d).mulVecBlocks_eq_mulVec_packBlocks n (fun i => (xs i).1.v),
    (C.withBlockDepth F.d).mulVecBlocks_eq_mulVec_packBlocks n (fun i => (xs i).2)]
  rfl

private theorem wordRecvPackCompress_eq (F : ExecSPVOLEFamily) (C : RegularRingCode F.R)
    (n : ℕ) (l1 : WordLayer1Out) (αs : List (List Bool))
    (xs : Fin (C.blocks n) →
      SPVOLEReceiverView n (F.R.Carrier n) (List Bool) × (BitString (F.d n) → F.R.Carrier n)) :
    let S := F.toSPVOLEFamily
    let p := svRecvCompress (S.fixedGen n) (S.leafEquiv n) (C.parityCheckMatrixAt n (F.d n))
      (F.R.decodeElem n l1.delta) (fun i => BitString.ofList (F.d n) (αs.getD i []))
      (F.R.decodeVec n (C.blocks n) l1.uBase) xs
    wordRecvPackCompress F C n l1 αs (List.ofFn fun i => encRecvSlot F n (xs i)) =
      (l1.aux, F.R.encodeVOLECorr n p.1,
        List.ofFn fun i => S.encodeReceiverView n (p.2 i)) := by
  simp only [wordRecvPackCompress, svRecvCompress, BitRingFamily.encodeVOLECorr, encRecvSlot,
    SPVOLEFamily.encodeReceiverView, SPVOLEFamily.encodeFieldVec, List.map_ofFn, Function.comp_def,
    (C.withBlockDepth F.d).syndrome_of_raw_eq n (F.d n) rfl, ← F.R.encodeElem_decodeElem_eq_listRow,
    F.toSPVOLEFamily.wordTreeLeaves_eq n]
  rw [(C.withBlockDepth F.d).mulVecBlocks_eq_mulVec_packBlocks n (fun i => (xs i).2),
    (C.withBlockDepth F.d).mulVecBlocks_eq_mulVec_packBlocks n fun i x =>
      F.toSPVOLEFamily.leafEquiv n (GGM.evalBits (F.toSPVOLEFamily.fixedGen n) (xs i).1.rootSeed x)]
  rfl

private theorem eval_multiTree_hybrid_mapM {Slot TSlot Out : Type} {d j : ℕ} (hj : j < d)
    (wSim wChal wReal : ℕ → ProbComp Slot) (tReal tSim : Fin d → ProbComp TSlot)
    (tChal : ProbComp TSlot) (enc : TSlot → Slot) (packW : List Slot → Out)
    (packT : (Fin d → TSlot) → Out) (D : Out → ProbComp Bool)
    (hSim : ∀ i : Fin d, i.val < j → ProbComp.eval (wSim i) = (ProbComp.eval (tSim i)).map enc)
    (hChal : ProbComp.eval (wChal j) = (ProbComp.eval tChal).map enc)
    (hReal : ∀ i : Fin d, j < i.val → ProbComp.eval (wReal i) = (ProbComp.eval (tReal i)).map enc)
    (hpack : ∀ xs : Fin d → TSlot, packW (List.ofFn fun i => enc (xs i)) = packT xs) :
    ProbComp.eval (((List.range d).mapM fun i => if i < j then wSim i else if i = j then wChal i
        else wReal i) >>= fun slots => D (packW slots)) =
      ProbComp.eval (tChal >>= Game.piSlotDistinguisher tReal tSim (fun xs => D (packT xs))
        ⟨j, hj⟩) := by
  rw [ProbComp.eval_bind, Game.eval_mapM_range_hybrid_eq_pi_update hj wSim wChal wReal tReal tSim
    tChal enc hSim hChal hReal, PMF.bind_map]
  simp_rw [Function.comp_def, hpack]
  rw [← ProbComp.eval_bind]
  exact (Game.eval_piSlotDistinguisher tReal tSim (fun xs => D (packT xs)) ⟨j, hj⟩ tChal).symm

private theorem eval_multiTree_sender_hybrid_eq (F : ExecSPVOLEFamily) (C : RegularRingCode F.R)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool)
    (n j : ℕ) (hj : j < C.blocks n) (l1 : WordLayer1Out) (αs : List (List Bool))
    (wChal : ℕ → ProbComp (WordSPVOLESenderView × List (List Bool)))
    (tChal : ProbComp (SPVOLESenderView n (F.d n) (F.R.Carrier n) (List Bool) ×
      (BitString (F.d n) → F.R.Carrier n)))
    (hChal : ProbComp.eval (wChal j) = (ProbComp.eval tChal).map (encSenderSlot F n)) :
    let S := F.toSPVOLEFamily; let uB := F.R.decodeVec n (C.blocks n) l1.uBase
    let vB := F.R.decodeVec n (C.blocks n) l1.vBase
    let α : Fin (C.blocks n) → BitString (F.d n) := fun i => BitString.ofList (F.d n) (αs.getD i [])
    ProbComp.eval (((List.range (C.blocks n)).mapM fun i =>
        if i < j then wordSenderSimSlot F n l1.delta (αs.getD i []) (l1.uBase.getD i [])
          (l1.vBase.getD i [])
        else if i = j then wChal i
        else wordSenderRealSlot F n (l1.wBase.getD i []) (αs.getD i []) (l1.uBase.getD i [])
          (l1.vBase.getD i [])) >>= fun slots => D n (wordSenderPackCompress F C n l1 αs slots)) =
      ProbComp.eval (tChal >>= Game.piSlotDistinguisher
        (svSenderTreeReal (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n) α uB vB
          (F.R.decodeVec n (C.blocks n) l1.wBase))
        (svSenderTreeSim (S.fixedGen n) (S.leafEquiv n) (F.otFam.simOTR n)
          (F.R.decodeElem n l1.delta) α uB vB)
        (fun xs =>
          let p := svSenderCompress (C.parityCheckMatrixAt n (F.d n))
            (F.R.decodeElem n l1.delta) α uB xs
          D n (l1.aux, F.R.encodeVOLECorr n p.1,
            List.ofFn fun i => S.encodeSenderView n (p.2 i))) ⟨j, hj⟩) :=
  eval_multiTree_hybrid_mapM hj _ _ _ _ _ _ (encSenderSlot F n) _ _ (D n)
    (fun i _ => eval_wordSenderSimSlot_eq F n l1.delta (αs.getD i []) (l1.uBase.getD i [])
      (l1.vBase.getD i [])) hChal
    (fun i _ => eval_wordSenderRealSlot_eq F n (l1.wBase.getD i []) (αs.getD i [])
      (l1.uBase.getD i []) (l1.vBase.getD i []))
    (wordSenderPackCompress_eq F C n l1 αs)

private theorem eval_wordMultiTreeOTRecvRed_eq (F : ExecSPVOLEFamily) (C : RegularRingCode F.R)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool)
    (n : ℕ) (chal : WordSampledOTRecvChal) :
    ProbComp.eval (wordMultiTreeOTRed C n chal.aux chal.trR chal.chosen (wordSenderOTSlot F)
        (wordSenderPackCompress F C) D) =
      ProbComp.eval (F.multiTreeWordToOTRecvDist C D n chal) := by
  unfold wordMultiTreeOTRed multiTreeWordToOTRecvDist wordSenderOTSlot
  cases (Decoder.option decMultiTreeOTAux).decode chal.aux with
  | none => rfl
  | some aux =>
    dsimp only
    split_ifs with hj
    · simpa only [svToLayer2OTRecvDist, spvoleToOTRecvDist, pure_bind] using
        eval_multiTree_sender_hybrid_eq F C D n aux.slot hj aux.layer1 aux.alphas _ (pure _)
          (by simp [SPVOLEFamily.wordOTRecvSlot_eq, encSenderSlot, BitRingFamily.decodeVec])
    · rfl

private theorem eval_wordMultiTreePPRFGuessRed_eq (F : ExecSPVOLEFamily) (C : RegularRingCode F.R)
    (wordLayer1 : ℕ → ProbComp WordLayer1Out)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool) :
    ∀ p : ℕ × Unit × GGM.PuncturedChallenge,
    ProbComp.eval (wordMultiTreePPRFGuessRed F C wordLayer1 D p.1 p.2.2) =
      ProbComp.eval ((F.multiTreeWordToPPRFAdv C wordLayer1 D p.1).guess p.2.1 p.2.2)
  | ⟨n, _, ch⟩ => by
    simp only [wordMultiTreePPRFGuessRed, multiTreeWordToPPRFAdv, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun | none => rfl | some j => ?_)
    dsimp only
    split_ifs with hj
    · simp only [ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun l1 => congrArg (PMF.bind _) (funext fun αs0 => ?_))
      rw [← ProbComp.eval_bind, eval_multiTree_sender_hybrid_eq F C D n j hj l1 _ _
        (hChal := F.toSPVOLEFamily.eval_wordPPRFChalSlot_eq n _ _ _ _ ch)]
      simp only [show (fun i : Fin (C.blocks n) => BitString.ofList (F.d n)
            (((List.range (C.blocks n)).map fun i => if i = j then
              BitString.listRow (F.d n) 0 ch.key.puncturedPoint else αs0.getD i []).getD i [])) =
          Function.update (fun i : Fin (C.blocks n) => BitString.ofList (F.d n) (αs0.getD i []))
            ⟨j, hj⟩ (BitString.ofList (F.d n) ch.key.puncturedPoint) from funext fun i => by
          by_cases hij : i.val = j <;> simp [hij, hj, Fin.ext_iff, Function.update_apply,
            List.getD_eq_getElem?_getD, i.isLt, BitString.listRow_zero],
        svToLayer2PPRFDist, spvoleToPPRFDist, pmf_norm, Function.update_self,
        BitRingFamily.decodeVec]
    · rfl

private theorem eval_wordMultiTreeOTSenderRed_eq (F : ExecSPVOLEFamily) (C : RegularRingCode F.R)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLEReceiverView → ProbComp Bool)
    (n : ℕ) (chal : WordSampledOTSenderChal) :
    ProbComp.eval (wordMultiTreeOTRed C n chal.aux chal.trS chal.chosen (wordRecvOTSlot F)
        (wordRecvPackCompress F C) D) =
      ProbComp.eval (F.multiTreeWordToOTSenderDist C D n chal) := by
  unfold wordMultiTreeOTRed multiTreeWordToOTSenderDist wordRecvOTSlot
  cases (Decoder.option decMultiTreeOTAux).decode chal.aux with
  | none => rfl
  | some aux =>
    dsimp only
    split_ifs with hj
    · simpa only [svToLayer2OTSenderDist, spvoleToOTSenderDist, pure_bind] using
        eval_multiTree_hybrid_mapM hj _ _ _ _ _ (pure _) (encRecvSlot F n) _ _ (D n)
          (fun i _ => eval_wordRecvSimSlot_eq F n aux.layer1.delta _ _ _)
          (by simp [SPVOLEFamily.wordOTSenderSlot_eq, encRecvSlot, BitRingFamily.decodeVec])
          (fun i _ => by simp only [wordRecvRealSlot, svRecvTreeReal, F.eval_wordSpvoleExec_eq n,
            pmf_norm, Function.comp_def, encodeExecOut, encRecvSlot, BitRingFamily.decodeVec])
          (wordRecvPackCompress_eq F C n aux.layer1 aux.alphas)
    · rfl

/-- Uniform strict-PPT certificate for `F.multiTreeWordToOTRecvDist`. -/
theorem isPPTOn_multiTreeWordToOTRecvDist {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (hF : F.IsEfficient) (hC : C.IsEfficient)
    {D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool}
    (hD : IsPPTOn encMultiTreeSenderInput encBool fun p => D p.1 p.2) :
    IsPPTOn encSampledOTRecvChalInput encBool fun p =>
      F.multiTreeWordToOTRecvDist C D p.1 p.2 := by
  refine IsPPTOn.congr ?_ (fun p => eval_wordMultiTreeOTRecvRed_eq F C D p.1 p.2)
  have := hC.withBlockDepth hF.toSPVOLE.ot.d hF.toSPVOLE.twoPowD
  have := hC.blocks
  have := hC.ring.bitLen
  have := hF.toSPVOLE
  have := SPVOLEFamily.isPPTOn_wordSimSPVOLESender hF.toSPVOLE
  have := isPPTOn_wordSpvoleExec hF
  have := poly_wordHonestShare hF.toSPVOLE true
  realize_ppt [wordMultiTreeOTRed, wordSenderOTSlot, wordSenderSimSlot, wordSenderRealSlot,
    wordSenderPackCompress]

/-- Uniform strict-PPT two-stage certificate for `F.multiTreeWordToPPRFAdv`. -/
theorem isPPT_multiTreeWordToPPRFAdv {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (hF : F.IsEfficient) (hC : C.IsEfficient)
    {wordLayer1 : ℕ → ProbComp WordLayer1Out}
    (hL1 : IsPPTOn encUnary encWordLayer1Out wordLayer1)
    {D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool}
    (hD : IsPPTOn encMultiTreeSenderInput encBool fun p => D p.1 p.2) :
    TwoStage.IsPPT encUnit encBits GGM.encPuncturedChallenge encBool encUnit
      (F.multiTreeWordToPPRFAdv C wordLayer1 D) where
  choose := by
    have := hF.toSPVOLE.ot.d
    realize_ppt [multiTreeWordToPPRFAdv]
  guess := by
    refine IsPPTOn.congr ?_ (eval_wordMultiTreePPRFGuessRed_eq F C wordLayer1 D)
    have := hC.withBlockDepth hF.toSPVOLE.ot.d hF.toSPVOLE.twoPowD
    have := hC.blocks
    have := hC.ring.bitLen
    have := hF.toSPVOLE
    have := hF.toSPVOLE.ot.d
    have := SPVOLEFamily.isPPTOn_wordSimSPVOLESender hF.toSPVOLE
    have := isPPTOn_wordSpvoleExec hF
    have := poly_wordHonestShare hF.toSPVOLE true
    realize_ppt [wordMultiTreePPRFGuessRed, wordSenderSimSlot, wordSenderRealSlot,
      wordSenderPackCompress]

/-- Uniform strict-PPT certificate for `F.multiTreeWordToOTSenderDist`. -/
theorem isPPTOn_multiTreeWordToOTSenderDist {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (hF : F.IsEfficient) (hC : C.IsEfficient)
    {D : ℕ → List Bool × WordVOLECorr × List WordSPVOLEReceiverView → ProbComp Bool}
    (hD : IsPPTOn encMultiTreeRecvInput encBool fun p => D p.1 p.2) :
    IsPPTOn encSampledOTSenderChalInput encBool fun p =>
      F.multiTreeWordToOTSenderDist C D p.1 p.2 := by
  refine IsPPTOn.congr ?_ (fun p => eval_wordMultiTreeOTSenderRed_eq F C D p.1 p.2)
  have := hC.withBlockDepth hF.toSPVOLE.ot.d hF.toSPVOLE.twoPowD
  have := hC.blocks
  have := hC.ring.bitLen
  have := hF.toSPVOLE
  have := SPVOLEFamily.isPPTOn_wordSimSPVOLEReceiver hF.toSPVOLE
  have := isPPTOn_wordSpvoleExec hF
  have := poly_wordHonestShare hF.toSPVOLE false
  realize_ppt [wordMultiTreeOTRed, wordRecvOTSlot, wordRecvSimSlot, wordRecvRealSlot,
    wordRecvPackCompress]

/-! ## 3. Shared Multi-Tree Layer-2 Hybrid Discharge Theorems -/

section Discharge

private noncomputable def multiTreeOTSample (F : ExecSPVOLEFamily) (C : RegularRingCode F.R)
    (wordLayer1 : ℕ → ProbComp WordLayer1Out) (n : ℕ) : ProbComp WordSampledOTInput := do
  let j? ← ProbComp.sampleUniformInterval (C.blocks n) n
  match j? with
  | none => return ⟨(encSilentOption encMultiTreeOTAux) none, [], []⟩
  | some j =>
    if j < C.blocks n then
      let S := F.toSPVOLEFamily
      let l1 ← wordLayer1 n
      let αs ← (List.range (C.blocks n)).mapM fun _ => BitString.sampleList (F.d n)
      let s ← BitString.sampleList n
      let αj := BitString.listRow (F.d n) 0 (αs.getD j [])
      return ⟨(encSilentOption encMultiTreeOTAux) (some ⟨j, l1, αs, s⟩),
        S.wordLevelSums n s, αj.map Bool.not⟩
    else return ⟨(encSilentOption encMultiTreeOTAux) none, [], []⟩

private theorem isPPTOn_multiTreeOTSample {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (hF : F.IsEfficient) (hC : C.IsEfficient) {wordLayer1 : ℕ → ProbComp WordLayer1Out}
    (hL1 : IsPPTOn encUnary encWordLayer1Out wordLayer1) :
    IsPPTOn encUnary encWordSampledOTInput (multiTreeOTSample F C wordLayer1) := by
  have := hC.blocks
  have := hF.toSPVOLE
  have := hF.toSPVOLE.ot.d
  realize_ppt [multiTreeOTSample]

variable (F : ExecSPVOLEFamily) (C : RegularRingCode F.R) {Aux : ℕ → Type}
  (encAux : ∀ n, Aux n → List Bool)
  (layer1 : ∀ n, ProbComp (Layer1Out (F.R.Carrier n) (Aux n) (C.blocks n)))

private noncomputable abbrev mkSenderD
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool) (n : ℕ)
    (aux : List Bool)
    (p : VOLECorrelation (F.R.Carrier n) (C.length n) ×
      (Fin (C.blocks n) → SPVOLESenderView n (F.d n) (F.R.Carrier n) (List Bool))) :
    ProbComp Bool :=
  D n (aux, F.R.encodeVOLECorr n p.1,
    List.ofFn fun i => F.toSPVOLEFamily.encodeSenderView n (p.2 i))

private noncomputable abbrev mkRecvD
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLEReceiverView → ProbComp Bool) (n : ℕ)
    (aux : List Bool)
    (p : VOLECorrelation (F.R.Carrier n) (C.length n) ×
      (Fin (C.blocks n) → SPVOLEReceiverView n (F.R.Carrier n) (List Bool))) :
    ProbComp Bool :=
  D n (aux, F.R.encodeVOLECorr n p.1,
    List.ofFn fun i => F.toSPVOLEFamily.encodeReceiverView n (p.2 i))

private noncomputable def senderHybGame
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool) (n k : ℕ) :
    Game :=
  let S := F.toSPVOLEFamily
  (ProbComp.eval (layer1 n)).bind fun l1 =>
    (PMF.uniformOfFintype (Fin (C.blocks n) → BitString (F.d n))).bind fun α =>
      ProbComp.eval (OracleComp.pi (Game.hybridFamily
        (svSenderTreeReal (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n) α l1.uBase l1.vBase
          l1.wBase)
        (svSenderTreeSim (S.fixedGen n) (S.leafEquiv n) (F.otFam.simOTR n) l1.delta α l1.uBase
          l1.vBase) k) >>= fun xs =>
        mkSenderD F C D n (encAux n l1.aux)
          (svSenderCompress (C.parityCheckMatrixAt n (F.d n)) l1.delta α l1.uBase xs))

private noncomputable def senderPPRFK
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool) (n : ℕ)
    (j : Fin (C.blocks n)) (l1 : Layer1Out (F.R.Carrier n) (Aux n) (C.blocks n))
    (α : Fin (C.blocks n) → BitString (F.d n))
    (r : PuncturedKey n (F.d n) × BitString n) : Game :=
  let S := F.toSPVOLEFamily
  ProbComp.eval (svToLayer2PPRFDist (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n)
    (F.otFam.simOTR n) (C.parityCheckMatrixAt n (F.d n)) l1.delta α l1.uBase l1.vBase l1.wBase
    (mkSenderD F C D n (encAux n l1.aux)) j r)

private noncomputable def senderMidGame
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool) (n j : ℕ) :
    Game :=
  (ProbComp.eval (layer1 n)).bind fun l1 =>
    (PMF.uniformOfFintype (Fin (C.blocks n) → BitString (F.d n))).bind fun α =>
      if hj : j < C.blocks n then
        (pprfRealDist (F.toSPVOLEFamily.fixedGen n) (α ⟨j, hj⟩)).bind fun r =>
          senderPPRFK F C encAux D n ⟨j, hj⟩ l1 α r
      else PMF.pure false

private theorem eval_multiTreeOT_game_eq {Out : Type} (wordLayer1 : ℕ → ProbComp WordLayer1Out)
    (n : ℕ) (hL1_eq : ProbComp.eval (wordLayer1 n) =
      (ProbComp.eval (layer1 n)).map (encodeLayer1Out F.R n (encAux n)))
    (otRun : (Fin (F.d n) → Bool → BitString n) → (Fin (F.d n) → Bool) → ProbComp Out)
    (wordDist : (j : Fin (C.blocks n)) → List Bool → F.R.Carrier n →
      (Fin (C.blocks n) → F.R.Carrier n) → (Fin (C.blocks n) → F.R.Carrier n) →
      (Fin (C.blocks n) → F.R.Carrier n) → (Fin (C.blocks n) → BitString (F.d n)) →
      BitString n → (Fin (F.d n) → Bool → BitString n) → (Fin (F.d n) → Bool) → Out → ProbComp Bool)
    (body : ℕ → Layer1Out (F.R.Carrier n) (Aux n) (C.blocks n) →
      (Fin (C.blocks n) → BitString (F.d n)) → Game)
    (hstep : ∀ (j : ℕ) (hj : j < C.blocks n) (l1 : Layer1Out (F.R.Carrier n) (Aux n) (C.blocks n)),
      l1 ∈ (ProbComp.eval (layer1 n)).support → ∀ (α : Fin (C.blocks n) → BitString (F.d n)),
        ((PMF.uniformOfFintype (BitString n)).bind fun s =>
          let m := spvoleLevelSums (F.toSPVOLEFamily.fixedGen n) (F.d n) s
          let γ := fun l => !(α ⟨j, hj⟩ l)
          ProbComp.eval (otRun m γ >>=
            wordDist ⟨j, hj⟩ (encAux n l1.aux) l1.delta l1.uBase l1.vBase l1.wBase α s m γ)) =
        body j l1 α) :
    (ProbComp.eval do
        let inp ← multiTreeOTSample F C wordLayer1 n
        let m := F.otFam.toBaseOTFamily.decodePairs n inp.m
        let γ := BitString.ofList (F.d n) inp.choices
        let o ← otRun m γ
        match (Decoder.option decMultiTreeOTAux).decode inp.aux with
        | none => pure false
        | some aux => (if hj : aux.slot < C.blocks n then
            wordDist ⟨aux.slot, hj⟩ aux.layer1.aux (F.R.decodeElem n aux.layer1.delta)
              (F.R.decodeVec n (C.blocks n) aux.layer1.uBase)
              (F.R.decodeVec n (C.blocks n) aux.layer1.vBase)
              (F.R.decodeVec n (C.blocks n) aux.layer1.wBase)
              (fun i => BitString.ofList (F.d n) (aux.alphas.getD i.val []))
              (BitString.ofList n aux.rootSeed) m γ o
          else pure false)) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (C.blocks n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => (ProbComp.eval (layer1 n)).bind fun l1 =>
          (PMF.uniformOfFintype (Fin (C.blocks n) → BitString (F.d n))).bind fun α =>
            body j l1 α := by
  simp only [multiTreeOTSample, ProbComp.eval_bind, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun
    | none, _ => by
      simp only [Option.elim_none, (Decoder.option decMultiTreeOTAux).decode_enc, pmf_norm,
        PMF.bind_const]
    | some j, hj? => ?_
  have hj := ProbComp.lt_of_mem_support_sampleUniformInterval hj?
  simp only [hj, ↓reduceIte, Option.elim_some, hL1_eq, eval_sampleAlphas_eq,
    BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun l1 hl1 => congrArg (PMF.bind _) (funext fun α =>
    (hstep j hj l1 hl1 α) ▸ congrArg (PMF.bind _) (funext fun s => ?_))
  simp only [(Decoder.option decMultiTreeOTAux).decode_enc, hj, ↓reduceDIte, encodeLayer1Out,
    F.R.decodeElem_encodeElem, F.R.decodeVec_encodeVec, ofList_getD_alphas,
    show BitString.ofList (F.d n) ((BitString.listRow (F.d n) 0
        ((List.ofFn fun i : Fin (C.blocks n) => List.ofFn (α i)).getD j [])).map Bool.not) =
      fun l => !(α ⟨j, hj⟩ l) from funext fun l => by
        simp [BitString.ofList, List.getD_eq_getElem?_getD, hj, BitString.listRow_zero],
    F.toSPVOLEFamily.wordLevelSums_eq n s, F.otFam.toBaseOTFamily.decodePairs_encodePairs,
    BitString.ofList_ofFn, ProbComp.eval_bind]

private theorem negligible_hybrid_endpoints {hyb : ℕ → ℕ → Game} {f : ℕ → ℝ≥0}
    (hC : PolynomiallyBounded C.blocks) (hf : Negligible f)
    (hstep : ∀ n, Game.advantage (hyb n 0) (hyb n (C.blocks n)) ≤
      (C.blocks n : ℝ≥0) * f n + ((2 : ℝ≥0) ^ n)⁻¹) :
    Negligible fun n => Game.advantage (hyb n 0) (hyb n (C.blocks n)) := by
  negligible using hstep

private theorem sender_otRecvReal_eq (wordLayer1 : ℕ → ProbComp WordLayer1Out) (n : ℕ)
    (hL1_eq : ProbComp.eval (wordLayer1 n) =
      (ProbComp.eval (layer1 n)).map (encodeLayer1Out F.R n (encAux n)))
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool) :
    F.otFam.toBaseOTFamily.sampledOTRecvRealGame (multiTreeOTSample F C wordLayer1)
        (F.multiTreeWordToOTRecvDist C D) n =
      (ProbComp.eval (ProbComp.sampleUniformInterval (C.blocks n) n)).bind fun j? =>
        j?.elim (PMF.pure false) (senderHybGame F C encAux layer1 D n) := by
  simp only [BaseOTFamily.sampledOTRecvRealGame, multiTreeWordToOTRecvDist,
    F.otFam.toBaseOTFamily.decodeMsgs_ofFn]
  exact eval_multiTreeOT_game_eq F C encAux layer1 wordLayer1 n hL1_eq (F.otFam.ot n).exec
    (fun j aux δ u v w α s _ _ r => svToLayer2OTRecvDist _ _ _ _ _ δ α u v w (mkSenderD F C D n aux)
      j s (r.chosen, r.receiverTranscript)) _
    fun j hj l1 _ α => (Game.eval_piSlotDistinguisher_real (j := ⟨j, hj⟩) ..).symm ▸ by
      simpa only [svSenderTreeReal, svToLayer2OTRecvDist, bind_assoc, pure_bind] using
        (spvoleExec_eval_sender_real_eq ..).symm

private theorem sender_otRecvIdeal_eq (wordLayer1 : ℕ → ProbComp WordLayer1Out) (n : ℕ)
    (hL1_eq : ProbComp.eval (wordLayer1 n) =
      (ProbComp.eval (layer1 n)).map (encodeLayer1Out F.R n (encAux n)))
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool) :
    F.otFam.toBaseOTFamily.sampledOTRecvIdealGame (multiTreeOTSample F C wordLayer1)
        (F.multiTreeWordToOTRecvDist C D) n =
      (ProbComp.eval (ProbComp.sampleUniformInterval (C.blocks n) n)).bind fun j? =>
        j?.elim (PMF.pure false) (senderMidGame F C encAux layer1 D n) := by
  simp only [BaseOTFamily.sampledOTRecvIdealGame, multiTreeWordToOTRecvDist,
    F.otFam.toBaseOTFamily.decodeMsgs_ofFn]
  exact eval_multiTreeOT_game_eq F C encAux layer1 wordLayer1 n hL1_eq
    (fun m γ => F.otFam.simOTR n γ (fun i => m i (γ i)))
    (fun j aux δ u v w α s m γ trR => svToLayer2OTRecvDist _ _ _ _ _ δ α u v w
      (mkSenderD F C D n aux) j s (fun i => m i (γ i), trR)) _
    fun j hj l1 _ α => by
      simp only [hj, ↓reduceDIte, senderPPRFK, svToLayer2OTRecvDist, svToLayer2PPRFDist]
      exact spvoleExec_eval_sender_otSim_eq _ (F.toSPVOLEFamily.leafEquiv n) _ _ _ _ _ _

private theorem eval_multiTreePPRF_game_eq (wordLayer1 : ℕ → ProbComp WordLayer1Out) (n : ℕ)
    (hL1_eq : ProbComp.eval (wordLayer1 n) =
      (ProbComp.eval (layer1 n)).map (encodeLayer1Out F.R n (encAux n)))
    (hL1_valid : ∀ l1, l1 ∈ (ProbComp.eval (layer1 n)).support →
      ∀ i, l1.wBase i = l1.uBase i * l1.delta + l1.vBase i)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool)
    (isIdeal : Bool) :
    ProbComp.eval (if isIdeal then GGM.pprfSelectiveIdealGame F.generator F.d
        (F.multiTreeWordToPPRFAdv C wordLayer1 D) n
      else GGM.pprfSelectiveRealGame F.generator F.d
        (F.multiTreeWordToPPRFAdv C wordLayer1 D) n) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (C.blocks n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j =>
          if isIdeal then senderHybGame F C encAux layer1 D n (j + 1)
          else senderMidGame F C encAux layer1 D n j := by
  let G := F.toSPVOLEFamily.fixedGen n
  let pSrc := (PMF.uniformOfFintype (BitString (F.d n))).bind fun αStar =>
    (PMF.uniformOfFintype (BitString n)).bind fun s =>
      (if isIdeal then PMF.uniformOfFintype (BitString n) else PMF.pure (GGM.evalBits G s αStar))
        |>.map (αStar, s, ·)
  trans pSrc.bind fun (αStar, s, y) => ProbComp.eval ((F.multiTreeWordToPPRFAdv C wordLayer1 D
      n).guess () ⟨.ofFinite (ggmPuncture G s αStar), List.ofFn y⟩)
  · cases isIdeal <;> simp only [pSrc, G, GGM.pprfSelectiveRealGame, GGM.pprfSelectiveIdealGame,
      multiTreeWordToPPRFAdv, pmf_norm, BitString.eval_sampleList, BitString.uniformList,
      List.length_ofFn, Bool.false_eq_true, ↓reduceIte,
      F.toSPVOLEFamily.ggmPunctureWord_ofFn_fixedGen, ← F.toSPVOLEFamily.ofFn_evalBits_fixedGen]
  simp only [multiTreeWordToPPRFAdv]
  refine Game.eval_bind_sampleUniformInterval_elim n pSrc _ _ (fun _ => rfl) fun j => ?_
  simp only [pSrc, G, j.isLt, ↓reduceDIte, hL1_eq, eval_sampleAlphas_eq, ProbComp.eval_uniform,
    F.toSPVOLEFamily.decodePuncturedKey_ofFinite, encodeLayer1Out, F.R.decodeElem_encodeElem,
    F.R.decodeVec_encodeVec, pmf_norm]
  simp only [GGM.PuncturedKeyWord.ofFinite, BitString.ofList_ofFn, puncturedPoint_ggmPuncture,
    ofList_getD_alphas, pmf_norm]
  simp_rw [PMF.bind_comm _ (ProbComp.eval (layer1 n))]
  cases isIdeal
  · simp only [Bool.false_eq_true, ↓reduceIte, senderMidGame, senderPPRFK, j.isLt, ↓reduceDIte,
      pprfRealDist, PMF.map, Function.comp_def, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun l1 => ?_)
    conv_rhs => rw [PMF.bind_uniformOfFintype_update j]
    simp only [Function.update_self]
    pmf_swap
  · simp only [↓reduceIte, senderHybGame]
    refine PMF.bind_congr_on_support _ _ _ fun l1 hl1 => ?_
    conv_rhs => rw [PMF.bind_uniformOfFintype_update j]
    pmf_swap with αStar α
    rw [← Game.eval_piSlotDistinguisher_ideal (j := j)]
    simpa only [svSenderTreeSim, svToLayer2PPRFDist, pprfIdealDist, PMF.map, Function.comp_def,
      Function.update_self, PMF.bind_bind, PMF.pure_bind, bind_assoc, pure_bind] using
      spvoleToPPRFDist_ideal_eq_sim _ (F.toSPVOLEFamily.leafEquiv n) _ (hL1_valid l1 hl1 j)
        αStar _

/-- Shared Layer-2 corrupted-sender hybrid step over an exact-width dyadic finite commutative ring
family (`F.R.bitLen n = n`) with polynomially bounded domain size (`PolynomiallyBounded fun n =>
2 ^ F.d n`): given the novel sampled-input Base-OT receiver assumption
`F.otFam.toBaseOTFamily.SampledOTRecvInd` (under semi-honest declared-transcript / declared-state
`BaseOTScheme` semantics) and `PseudorandomGenerator F.generator F.genLen`, replacing `C.blocks n`
real interactive SPVOLE trees by `spvoleSenderSim` trees after any valid strict-PPT Layer-1
sampler and uniformly and independently sampled `α` yields negligible distinguishing advantage
against every uniform strict-PPT distinguisher `D`. -/
theorem multiTree_spvole_corruptSender_negligible_of_sampledOTRecvInd_prg
    {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (hF : F.IsEfficient) (hC : C.IsEfficient)
    (L1 : MultiTreeLayer1 F C) (hL1 : L1.IsEfficient)
    (hOT : F.otFam.toBaseOTFamily.SampledOTRecvInd)
    (hPRG : PseudorandomGenerator F.generator F.genLen)
    {D : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool}
    (hD : IsPPTOn encMultiTreeSenderInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      let S := F.toSPVOLEFamily
      Game.advantage
        (ProbComp.eval do
          let l1 ← L1.sample n
          let α ← ProbComp.uniform (Fin (C.blocks n) → BitString (F.d n))
          let xs ← OracleComp.pi (svSenderTreeReal (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n)
            α l1.uBase l1.vBase l1.wBase)
          let p := svSenderCompress (C.parityCheckMatrixAt n (F.d n)) l1.delta α l1.uBase xs
          D n (L1.encAux n l1.aux, F.R.encodeVOLECorr n p.1,
            List.ofFn fun i => S.encodeSenderView n (p.2 i)))
        (ProbComp.eval do
          let l1 ← L1.sample n
          let α ← ProbComp.uniform (Fin (C.blocks n) → BitString (F.d n))
          let xs ← OracleComp.pi (svSenderTreeSim (S.fixedGen n) (S.leafEquiv n) (F.otFam.simOTR n)
            l1.delta α l1.uBase l1.vBase)
          let p := svSenderCompress (C.parityCheckMatrixAt n (F.d n)) l1.delta α l1.uBase xs
          D n (L1.encAux n l1.aux, F.R.encodeVOLECorr n p.1,
            List.ofFn fun i => S.encodeSenderView n (p.2 i))) := by
  simpa only [senderHybGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    Game.hybridFamily_zero, Game.hybridFamily_self] using
    negligible_hybrid_endpoints F C (hyb := senderHybGame F C L1.encAux L1.sample D)
      hC.blocks.polynomiallyBounded
      ((hOT _ (isPPTOn_multiTreeOTSample hF hC hL1.wordSample) _
          (isPPTOn_multiTreeWordToOTRecvDist hF hC hD)).add
        (hPRG.ggmSelectivePuncturedSecure F.hdouble
          (hF.toSPVOLE.ot.d : ComputableInPolyTime F.d encUnary encUnary) encUnit _
          (isPPT_multiTreeWordToPPRFAdv hF hC hL1.wordSample hD)))
      fun n => by
        have hL := L1.eval_wordSample_eq n
        have hP := eval_multiTreePPRF_game_eq F C L1.encAux L1.sample L1.wordSample n hL
          (L1.valid n) D
        have hPR := hP false
        have hPI := hP true
        simp only [Bool.false_eq_true, ↓reduceIte] at hPR hPI
        refine (Game.advantage_hybrid_interval_le (C.blocks n) n _).trans
          (add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le) le_rfl)
        rw [← sender_otRecvReal_eq F C L1.encAux L1.sample L1.wordSample n hL, ← hPI, Pi.add_apply,
          ← (sender_otRecvIdeal_eq F C L1.encAux L1.sample L1.wordSample n hL D).trans hPR.symm]
        exact Game.advantage_triangle _ _ _

private noncomputable def recvHybGame
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLEReceiverView → ProbComp Bool) (n k : ℕ) :
    Game :=
  let S := F.toSPVOLEFamily
  (ProbComp.eval (layer1 n)).bind fun l1 =>
    (PMF.uniformOfFintype (Fin (C.blocks n) → BitString (F.d n))).bind fun α =>
      ProbComp.eval (OracleComp.pi (Game.hybridFamily
        (svRecvTreeReal (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n) α l1.uBase l1.vBase
          l1.wBase)
        (svRecvTreeSim (S.fixedGen n) (S.leafEquiv n) (F.otFam.simOTS n) l1.delta α l1.uBase
          l1.wBase) k) >>= fun xs =>
        mkRecvD F C D n (encAux n l1.aux)
          (svRecvCompress (S.fixedGen n) (S.leafEquiv n) (C.parityCheckMatrixAt n (F.d n))
            l1.delta α l1.uBase xs))

private theorem recv_otSenderReal_eq (wordLayer1 : ℕ → ProbComp WordLayer1Out) (n : ℕ)
    (hL1_eq : ProbComp.eval (wordLayer1 n) =
      (ProbComp.eval (layer1 n)).map (encodeLayer1Out F.R n (encAux n)))
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLEReceiverView → ProbComp Bool) :
    F.otFam.toBaseOTFamily.sampledOTSenderRealGame (multiTreeOTSample F C wordLayer1)
        (F.multiTreeWordToOTSenderDist C D) n =
      (ProbComp.eval (ProbComp.sampleUniformInterval (C.blocks n) n)).bind fun j? =>
        j?.elim (PMF.pure false) (recvHybGame F C encAux layer1 D n) := by
  simp only [BaseOTFamily.sampledOTSenderRealGame, multiTreeWordToOTSenderDist,
    F.otFam.toBaseOTFamily.decodeMsgs_ofFn]
  exact eval_multiTreeOT_game_eq F C encAux layer1 wordLayer1 n hL1_eq (F.otFam.ot n).exec
    (fun j aux δ u v w α s _ _ r => svToLayer2OTSenderDist _ _ _ _ _ δ α u v w (mkRecvD F C D n aux)
      j s (r.senderTranscript, r.chosen)) _
    fun j hj l1 _ α => (Game.eval_piSlotDistinguisher_real (j := ⟨j, hj⟩) ..).symm ▸ by
      simpa only [svRecvTreeReal, svToLayer2OTSenderDist, bind_assoc, pure_bind] using
        (spvoleExec_eval_recv_real_eq ..).symm

private theorem recv_otSenderIdeal_eq (wordLayer1 : ℕ → ProbComp WordLayer1Out) (n : ℕ)
    (hL1_eq : ProbComp.eval (wordLayer1 n) =
      (ProbComp.eval (layer1 n)).map (encodeLayer1Out F.R n (encAux n)))
    (hL1_valid : ∀ l1, l1 ∈ (ProbComp.eval (layer1 n)).support →
      ∀ i, l1.wBase i = l1.uBase i * l1.delta + l1.vBase i)
    (D : ℕ → List Bool × WordVOLECorr × List WordSPVOLEReceiverView → ProbComp Bool) :
    F.otFam.toBaseOTFamily.sampledOTSenderIdealGame (multiTreeOTSample F C wordLayer1)
        (F.multiTreeWordToOTSenderDist C D) n =
      (ProbComp.eval (ProbComp.sampleUniformInterval (C.blocks n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => recvHybGame F C encAux layer1 D n (j + 1) := by
  simp only [BaseOTFamily.sampledOTSenderIdealGame, multiTreeWordToOTSenderDist,
    F.otFam.toBaseOTFamily.decodeMsgs_ofFn]
  exact eval_multiTreeOT_game_eq F C encAux layer1 wordLayer1 n hL1_eq
    (fun m _ => F.otFam.simOTS n m)
    (fun j aux δ u v w α s m γ trS => svToLayer2OTSenderDist _ _ _ _ _ δ α u v w
      (mkRecvD F C D n aux) j s (trS, fun i => m i (γ i))) _
    fun j hj l1 hl1 α => (Game.eval_piSlotDistinguisher_ideal (j := ⟨j, hj⟩) ..).symm ▸ by
      simp only [svRecvTreeSim, svToLayer2OTSenderDist, bind_assoc, pure_bind]
      exact (spvoleExec_eval_recv_sim_eq _ _ _ (hL1_valid l1 hl1 ⟨j, hj⟩) ..).symm

/-- Shared Layer-2 corrupted-receiver hybrid step over an exact-width dyadic finite commutative
ring family (`F.R.bitLen n = n`) with polynomially bounded domain size (`PolynomiallyBounded fun n
=> 2 ^ F.d n`): given the novel sampled-input Base-OT sender assumption
`F.otFam.toBaseOTFamily.SampledOTSenderInd` (under semi-honest declared-transcript / declared-state
`BaseOTScheme` semantics), replacing `C.blocks n` real interactive SPVOLE trees by
`spvoleReceiverSim` trees after any valid strict-PPT Layer-1 sampler and uniformly and
independently sampled `α` yields negligible distinguishing advantage against every uniform
strict-PPT distinguisher `D`. -/
theorem multiTree_spvole_corruptReceiver_negligible_of_sampledOTSenderInd
    {F : ExecSPVOLEFamily} {C : RegularRingCode F.R}
    (hF : F.IsEfficient) (hC : C.IsEfficient)
    (L1 : MultiTreeLayer1 F C) (hL1 : L1.IsEfficient)
    (hOT : F.otFam.toBaseOTFamily.SampledOTSenderInd)
    {D : ℕ → List Bool × WordVOLECorr × List WordSPVOLEReceiverView → ProbComp Bool}
    (hD : IsPPTOn encMultiTreeRecvInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      let S := F.toSPVOLEFamily
      Game.advantage
        (ProbComp.eval do
          let l1 ← L1.sample n
          let α ← ProbComp.uniform (Fin (C.blocks n) → BitString (F.d n))
          let xs ← OracleComp.pi (svRecvTreeReal (S.fixedGen n) (S.leafEquiv n) (F.otFam.ot n)
            α l1.uBase l1.vBase l1.wBase)
          let p := svRecvCompress (S.fixedGen n) (S.leafEquiv n) (C.parityCheckMatrixAt n (F.d n))
            l1.delta α l1.uBase xs
          D n (L1.encAux n l1.aux, F.R.encodeVOLECorr n p.1,
            List.ofFn fun i => S.encodeReceiverView n (p.2 i)))
        (ProbComp.eval do
          let l1 ← L1.sample n
          let α ← ProbComp.uniform (Fin (C.blocks n) → BitString (F.d n))
          let xs ← OracleComp.pi (svRecvTreeSim (S.fixedGen n) (S.leafEquiv n) (F.otFam.simOTS n)
            l1.delta α l1.uBase l1.wBase)
          let p := svRecvCompress (S.fixedGen n) (S.leafEquiv n) (C.parityCheckMatrixAt n (F.d n))
            l1.delta α l1.uBase xs
          D n (L1.encAux n l1.aux, F.R.encodeVOLECorr n p.1,
            List.ofFn fun i => S.encodeReceiverView n (p.2 i))) := by
  simpa only [recvHybGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    Game.hybridFamily_zero, Game.hybridFamily_self] using
    negligible_hybrid_endpoints F C (hyb := recvHybGame F C L1.encAux L1.sample D)
      hC.blocks.polynomiallyBounded
      (hOT _ (isPPTOn_multiTreeOTSample hF hC hL1.wordSample) _
        (isPPTOn_multiTreeWordToOTSenderDist hF hC hD))
      fun n => by
        have hL := L1.eval_wordSample_eq n
        rw [recv_otSenderReal_eq F C L1.encAux L1.sample L1.wordSample n hL,
          recv_otSenderIdeal_eq F C L1.encAux L1.sample L1.wordSample n hL (L1.valid n)]
        exact Game.advantage_hybrid_interval_le (C.blocks n) n _

end Discharge

/-! ## 4. Growing-Parameter Non-Vacuity Witness -/

section Witness

private noncomputable def witnessExecSPVOLEFam (g : List Bool → List Bool) (len : ℕ → ℕ)
    (hgenLen : ∀ s, (g s).length = len s.length) (hdouble : ∀ n, 2 * n ≤ len n) :
    ExecSPVOLEFamily where
  R := bitVecRingFamilyOf id
  hbitLen _ := rfl
  generator := g
  genLen := len
  hgenLen := hgenLen
  hdouble := hdouble
  otFam :=
    { d := fun _ => 1
      ot := fun _ => idealBaseOTScheme 1 ([] : List Bool) ([] : List Bool)
      simOTS := fun _ _ => pure []
      simOTR := fun _ _ _ => pure []
      wordSimOTS := fun _ _ => pure []
      wordSimOTR := fun _ _ _ => pure []
      eval_wordSimOTS_eq := fun _ _ => rfl
      eval_wordSimOTR_eq := fun _ _ _ => rfl
      wordExec := fun _ ws bs => pure ⟨[],
        [let p := ws.getD 0 ⟨[], []⟩; if bs.getD 0 false then p.m1 else p.m0], []⟩
      eval_wordExec_eq := fun _ m γ => by
        simp only [idealBaseOTScheme, ProbComp.eval_pure, PMF.pure_map]
        refine congrArg PMF.pure (WordBaseOTExecResult.ext rfl ?_ rfl)
        simp only [List.ofFn_succ, List.ofFn_zero, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, Option.getD_some, Equiv.refl_apply]
        cases γ 0 <;> rfl }

private def witnessRingCode : RegularRingCode (bitVecRingFamilyOf id) where
  blocks n := n + 1
  blockDepth _ := 1
  length n := n + 1
  column n _ _ := List.replicate (n + 1) (List.replicate n true)

private noncomputable def witnessLayer1 (g : List Bool → List Bool) (len : ℕ → ℕ)
    (hgenLen : ∀ s, (g s).length = len s.length) (hdouble : ∀ n, 2 * n ≤ len n) :
    MultiTreeLayer1 (witnessExecSPVOLEFam g len hgenLen hdouble) witnessRingCode where
  Aux _ := Unit
  encAux _ _ := []
  sample _ := pure ⟨(), 1, fun _ => 1, fun _ => 0, fun _ => 1⟩
  wordSample n := pure ⟨[], List.replicate n true, List.replicate (n + 1) (List.replicate n true),
    List.replicate (n + 1) (List.replicate n false), List.replicate (n + 1) (List.replicate n true)⟩
  eval_wordSample_eq n := by
    let e : (Fin n → ZMod 2) → List Bool := (bitVecRingFamilyOf id).encodeElem n
    have h1 : e 1 = List.replicate n true := List.ofFn_const n true
    have h0 : e 0 = List.replicate n false := List.ofFn_const n false
    simp only [ProbComp.eval_pure, PMF.pure_map, encodeLayer1Out, BitRingFamily.encodeVec]
    change PMF.pure _ = PMF.pure (WordLayer1Out.mk [] (e 1)
      (List.ofFn fun _ : Fin (n + 1) => e 1) (List.ofFn fun _ : Fin (n + 1) => e 0)
      (List.ofFn fun _ : Fin (n + 1) => e 1))
    rw [h1, h0, List.ofFn_const, List.ofFn_const]
  valid _ _ hl1 _ := by
    rcases (by simpa [ProbComp.eval_pure] using hl1 : _ = _) with rfl
    simp

/-- Growing-parameter non-vacuity witness on `bitVecRingFamilyOf id` + `idealBaseOTScheme`
(`blocks n = n + 1`, `blockDepth n = 1`, `length n = n + 1`) exercising concrete input-reading
strict-PPT distinguishers (`dS`, `dR`),
`multiTree_spvole_corruptSender_negligible_of_sampledOTRecvInd_prg` (conditional on any
length-doubling `PseudorandomGenerator`), and
`multiTree_spvole_corruptReceiver_negligible_of_sampledOTSenderInd` (unconditional). -/
private example :
    let dS : ℕ → List Bool × WordVOLECorr × List WordSPVOLESenderView → ProbComp Bool :=
      fun _ p => pure ((p.2.1.u.getD 0 []).getD 0 false ^^
        (p.2.2.getD 0 ⟨[], [], [], [], [], [], []⟩).alpha.getD 0 false)
    let dR : ℕ → List Bool × WordVOLECorr × List WordSPVOLEReceiverView → ProbComp Bool :=
      fun _ p => pure ((p.2.1.w.getD 0 []).getD 0 false ^^
        (p.2.2.getD 0 ⟨[], [], []⟩).wBase.getD 0 false)
    IsPPTOn encMultiTreeSenderInput encBool (fun p => dS p.1 p.2) ∧
    IsPPTOn encMultiTreeRecvInput encBool (fun p => dR p.1 p.2) ∧
    (∀ (g : List Bool → List Bool) (len : ℕ → ℕ) (hPRG : PseudorandomGenerator g len)
        (hdouble : ∀ n, 2 * n ≤ len n),
      let F := witnessExecSPVOLEFam g len hPRG.length_eq hdouble
      let L1 := witnessLayer1 g len hPRG.length_eq hdouble
      ∀ D, IsPPTOn encMultiTreeSenderInput encBool (fun p => D p.1 p.2) →
        Negligible fun n =>
          Game.advantage (senderHybGame F witnessRingCode L1.encAux L1.sample D n 0)
            (senderHybGame F witnessRingCode L1.encAux L1.sample D n (witnessRingCode.blocks n))) ∧
    (let F := witnessExecSPVOLEFam (fun s => s ++ s) (fun n => 2 * n)
        (fun s => by simp; omega) (fun _ => le_rfl)
      let L1 := witnessLayer1 (fun s => s ++ s) (fun n => 2 * n)
        (fun s => by simp; omega) (fun _ => le_rfl)
      ∀ D, IsPPTOn encMultiTreeRecvInput encBool (fun p => D p.1 p.2) →
        Negligible fun n =>
          Game.advantage (recvHybGame F witnessRingCode L1.encAux L1.sample D n 0)
            (recvHybGame F witnessRingCode L1.encAux L1.sample D n
              (witnessRingCode.blocks n))) := by
  have hC : witnessRingCode.IsEfficient :=
    ⟨bitVecRingFamilyOf_isEfficient (by polytime), by realize_ppt [witnessRingCode],
      by realize_ppt [witnessRingCode], by realize_ppt [witnessRingCode],
      by realize_ppt [witnessRingCode], PolynomiallyBounded.const 2⟩
  have hFOf {g len} (hgl : ∀ s, (g s).length = len s.length) (hd : ∀ n, 2 * n ≤ len n)
      (hg : ComputableInPolyTime g encBits encBits) :
      (witnessExecSPVOLEFam g len hgl hd).IsEfficient :=
    ⟨⟨bitVecRingFamilyOf_isEfficient (by polytime), PolynomiallyBounded.const 2, hg,
      ⟨by realize_ppt [witnessExecSPVOLEFam], by polytime,
        by realize_ppt [witnessExecSPVOLEFam], by realize_ppt [witnessExecSPVOLEFam]⟩⟩,
      by realize_ppt [witnessExecSPVOLEFam]⟩
  refine ⟨by realize_ppt, by realize_ppt,
    fun g len hPRG hdouble D hD => by
      simpa only [senderHybGame, ProbComp.eval_bind, ProbComp.eval_uniform,
        Game.hybridFamily_zero, Game.hybridFamily_self] using
        multiTree_spvole_corruptSender_negligible_of_sampledOTRecvInd_prg
          (hFOf hPRG.length_eq hdouble hPRG.polyTime) hC
          (witnessLayer1 g len hPRG.length_eq hdouble) ⟨by realize_ppt [witnessLayer1]⟩
          (BaseOTFamily.sampledOTRecvInd_of_ideal _ (fun _ => []) (fun _ => [])
            (fun _ => rfl) (fun _ _ _ => rfl)) hPRG hD,
    fun D hD => by
      simpa only [recvHybGame, ProbComp.eval_bind, ProbComp.eval_uniform,
        Game.hybridFamily_zero, Game.hybridFamily_self] using
        multiTree_spvole_corruptReceiver_negligible_of_sampledOTSenderInd
          (hFOf _ _ (by polytime)) hC
          (witnessLayer1 (fun s => s ++ s) (fun n => 2 * n)
            (fun s => by simp; omega) (fun _ => le_rfl)) ⟨by realize_ppt [witnessLayer1]⟩
          (BaseOTFamily.sampledOTSenderInd_of_ideal _ (fun _ => []) (fun _ => [])
            (fun _ => rfl) (fun _ _ => rfl)) hD⟩

end Witness

end ExecSPVOLEFamily

end Cslib.Crypto.Protocols.VOLE
