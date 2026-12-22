/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Protocols.OT.BaseOT.Sampled
public import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE.UniformReverse
public import CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.Reverse
public import CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.UniformBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Crypto.Game.HybridInterval
import CslibFrontier.Crypto.Protocols.VOLE.SPVOLE.Uniform
import CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.MultiTree
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict-PPT Asymptotic `F_sVOLE` Security for 3-Layer Reverse-Gilboa Silent-VOLE

Lifts `CslibFrontier/Crypto/Protocols/VOLE/SilentVOLE/Reverse.lean` to uniform asymptotic families
(`RevSilentVOLEFamily`) over arbitrary exact-width dyadic finite commutative ring families
(`F.spvole.R.bitLen n = n`, with polynomially bounded `2 ^ F.spvole.d n`, **no `CharP _ 2`**, no
Layer-1 PRG, no `Δ ≠ 0` exclusion, and no `n + 1` index shift), reusing `RevGilboaVOLEFamily`,
`ExecSPVOLEFamily`, `RegularRingCode`, `UniformBitDecomp`, and
`CslibFrontier/Crypto/Protocols/VOLE/SilentVOLE/MultiTree.lean`.

Both asymptotic `F_sVOLE` security headlines operate under semi-honest declared-transcript /
declared-state `BaseOTScheme` semantics (`uDist`'s internal coins — here the uniform sampler for
`uBase` — are not part of the sender trace, only the sampled `uBase`) and rely solely on direct
structure projections of `F`: the novel PPT-sampled-input Base-OT assumptions
`BaseOTFamily.SampledOTRecvInd` and `BaseOTFamily.SampledOTSenderInd` alongside the standard
length-doubling PRG (`PseudorandomGenerator`) and regular-noise ring dual-LPN
(`RegularRingCode.RingDualLPN`) assumptions.

Original 3-layer formalization grounded in [BoyleCouteauGilboaIshaiKohlScholl2019] and
[BoyleCGIKS2019] (not a numbered paper theorem).

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.WordRevSilentVOLESenderTrace`, `WordRevSilentVOLEReceiverTrace`,
  `WordRevSilentVOLESenderSimOut`, `RevSVLayer1OTAux`, `encWordRevSilentVOLESenderTrace`,
  `encWordRevSilentVOLEReceiverTrace`, `encWordRevSilentVOLESenderSimOut`, `encRevSVLayer1OTAux`,
  `decRevSVLayer1OTAux`, `encRevSilentVOLESenderInput`, `encRevSilentVOLERecvInput`: word records,
  framed encodings, and total polynomial-time decoder.
* `Cslib.Crypto.Protocols.VOLE.RevSilentVOLEFamily`, `RevSilentVOLEFamily.IsEfficient`,
  `RevSilentVOLEFamily.SenderTrace`, `RevSilentVOLEFamily.ReceiverTrace`,
  `RevSilentVOLEFamily.ringBitDecomp`, `RevSilentVOLEFamily.toRevGilboa`,
  `RevSilentVOLEFamily.realization`, `RevSilentVOLEFamily.fsSenderSim`,
  `RevSilentVOLEFamily.fsReceiverSim`, `RevSilentVOLEFamily.encodeSenderTrace`,
  `RevSilentVOLEFamily.encodeReceiverTrace`, `RevSilentVOLEFamily.typedSenderDist`,
  `RevSilentVOLEFamily.typedRecvDist`, `RevSilentVOLEFamily.wordRevSilentVoleFsSenderSim`,
  `RevSilentVOLEFamily.wordRevSilentVoleFsReceiverSim`,
  `RevSilentVOLEFamily.revSvWordToLayer1OTRecvDist`,
  `RevSilentVOLEFamily.revSvWordToLayer1OTSenderDist`,
  `RevSilentVOLEFamily.revSvWordToRingDualLPNDist`: family, simulators, and reductions.

## Main results

* `RevSilentVOLEFamily.toRevGilboa_isEfficient`,
  `RevSilentVOLEFamily.eval_wordRevSilentVoleFsSenderSim_eq`,
  `RevSilentVOLEFamily.eval_wordRevSilentVoleFsReceiverSim_eq`,
  `RevSilentVOLEFamily.isPPTOn_wordRevSilentVoleFsSenderSim`,
  `RevSilentVOLEFamily.isPPTOn_wordRevSilentVoleFsReceiverSim`: projection efficiency, word
  simulator agreement, and strict-PPT simulator certificates.
* `RevSilentVOLEFamily.isPPTOn_revSvWordToLayer1OTRecvDist`,
  `RevSilentVOLEFamily.isPPTOn_revSvWordToLayer1OTSenderDist`,
  `RevSilentVOLEFamily.isPPTOn_revSvWordToRingDualLPNDist`: strict-PPT reduction certificates.
* `RevSilentVOLEFamily.negligible_fsVoleCorruptSender_of_sampledOTRecvInd_prg`,
  `RevSilentVOLEFamily.negligible_fsVoleCorruptRecv_of_sampledOTSenderInd_lpn`: uniform strict-PPT
  asymptotic `F_sVOLE` security headlines for 3-layer Reverse-Gilboa Silent-VOLE.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019].
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019].
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.OT Cslib.Probability
open Turing.MultiTapeTM
open scoped BigOperators ENNReal Matrix NNReal

/-! ## 1. Word-Level Records and Framed Encodings -/

/-- Word-encoded corrupted VOLE-Sender trace for 3-layer Reverse-Gilboa Silent-VOLE. -/
@[ext] structure WordRevSilentVOLESenderTrace where
  /-- Layer-1 Reverse-Gilboa VOLE-Sender view. -/
  revGilboa : WordRevGilboaSenderView
  /-- Layer-2 `t`-tree SPVOLE VOLE-Sender views. -/
  spvole : List WordSPVOLESenderView
  deriving DecidableEq

/-- Word-encoded corrupted VOLE-Receiver trace for 3-layer Reverse-Gilboa Silent-VOLE. -/
@[ext] structure WordRevSilentVOLEReceiverTrace where
  /-- Layer-1 Reverse-Gilboa VOLE-Receiver view. -/
  revGilboa : WordRevGilboaReceiverView
  /-- Layer-2 `t`-tree SPVOLE VOLE-Receiver views. -/
  spvole : List WordSPVOLEReceiverView
  deriving DecidableEq

/-- Word-encoded output `(u, v, trace)` of `RevSilentVOLEFamily.wordRevSilentVoleFsSenderSim`. -/
@[ext] structure WordRevSilentVOLESenderSimOut where
  /-- Compressed sender input vector `u`. -/
  u : List (List Bool)
  /-- Compressed sender mask vector `v`. -/
  v : List (List Bool)
  /-- Corrupted VOLE-Sender trace. -/
  trace : WordRevSilentVOLESenderTrace
  deriving DecidableEq

/-- Auxiliary state packed inside `WordSampledOTInput.aux` for Layer-1 Reverse-Gilboa reductions. -/
@[ext] structure RevSVLayer1OTAux where
  /-- Optional challenged block index `j` (`none` when `sampleUniformInterval` aborts). -/
  blockIdx : Option ℕ
  /-- Canonical word encoding of the sampled global key `Δ`. -/
  delta : List Bool
  /-- Sampled `t` Layer-1 base weights `uBase`. -/
  uBase : List (List Bool)
  /-- Sampled `t` Layer-2 punctured indices `α`. -/
  α : List (List Bool)
  /-- Sampled additive masks `r_j` for the challenged block `j`. -/
  masks : List (List Bool)
  deriving DecidableEq

/-- Framed `WordRevSilentVOLESenderTrace` encoding: `revGilboa` framed, `spvole` trailing. -/
enc_structure encWordRevSilentVOLESenderTrace : WordRevSilentVOLESenderTrace where
  revGilboa : encWordRevGilboaSenderView, spvole : (encList encWordSPVOLESenderView)

/-- Framed `WordRevSilentVOLEReceiverTrace` encoding: `revGilboa` framed, `spvole` trailing. -/
enc_structure encWordRevSilentVOLEReceiverTrace : WordRevSilentVOLEReceiverTrace where
  revGilboa : encWordRevGilboaReceiverView, spvole : (encList encWordSPVOLEReceiverView)

/-- Framed `WordRevSilentVOLESenderSimOut` encoding: `u` and `v` framed, `trace` trailing. -/
enc_structure encWordRevSilentVOLESenderSimOut : WordRevSilentVOLESenderSimOut where
  u : (encList encBits), v : (encList encBits), trace : encWordRevSilentVOLESenderTrace

/-- Framed encoding and total polynomial-time decoder for `RevSVLayer1OTAux` in field order
`blockIdx, delta, uBase, α, masks`: `blockIdx` (`Decoder.option Decoder.unary`, i.e.
`encSilentOption encUnary`: empty word for `none`, `true`-tagged unary `ℕ` for `some j`), `delta`
(`Decoder.bits`), `uBase` (`Decoder.list Decoder.bits`), and `α` (`Decoder.list Decoder.bits`) are
length-framed via nested `encProd`, and `masks` (`Decoder.list Decoder.bits`) is trailing. -/
dec_structure encRevSVLayer1OTAux decRevSVLayer1OTAux : RevSVLayer1OTAux where
  blockIdx : (Decoder.option Decoder.unary), delta : Decoder.bits,
  uBase : (Decoder.list Decoder.bits), α : (Decoder.list Decoder.bits),
  masks : (Decoder.list Decoder.bits)

/-- Framed `(1ⁿ, (corr, trace))` encoding (`n` unary and `corr` framed, `trace` trailing). -/
abbrev encRevSilentVOLESenderInput :
    ℕ × (WordVOLECorr × WordRevSilentVOLESenderTrace) ↪ List Bool :=
  encProd encUnary (encProd encWordVOLECorr encWordRevSilentVOLESenderTrace)

/-- Framed `(1ⁿ, (corr, trace))` encoding (`n` unary and `corr` framed, `trace` trailing). -/
abbrev encRevSilentVOLERecvInput :
    ℕ × (WordVOLECorr × WordRevSilentVOLEReceiverTrace) ↪ List Bool :=
  encProd encUnary (encProd encWordVOLECorr encWordRevSilentVOLEReceiverTrace)

/-! ## 2. `RevSilentVOLEFamily`, `IsEfficient`, `toRevGilboa`, and Certified Word Simulators -/

/-- Uniform asymptotic 3-layer Reverse-Gilboa Silent-VOLE family directly indexed at `n` over an
exact-width dyadic finite commutative ring family `spvole.R` (no `CharP _ 2`, no PRG1, no shift). -/
structure RevSilentVOLEFamily where
  /-- Layer-2 exact-width executable interactive SPVOLE family. -/
  spvole : ExecSPVOLEFamily
  /-- Layer-1 growing-batch executable Base-OT family over `spvole.R.Carrier n`. -/
  ot1Fam : ExecBaseOTFamily spvole.R.Carrier spvole.R.bitLen spvole.R.equiv
  /-- Nonzero Layer-1 OT batch size at every parameter `n`. -/
  [dDeltaNeZero : ∀ n, NeZero (ot1Fam.d n)]
  /-- Layer-3 regular parity-check code over `spvole.R`. -/
  code : RegularRingCode spvole.R
  /-- Uniform additive bit decomposition on `spvole.R`. -/
  decomp : UniformBitDecomp spvole.R
  /-- Layer-1 OT batch size aligns with the bit-decomposition width at every `n`. -/
  hdecompD : ∀ n, ot1Fam.d n = decomp.d n

attribute [instance] RevSilentVOLEFamily.dDeltaNeZero

namespace RevSilentVOLEFamily

/-- Uniform strict-PPT efficiency bundle for a `RevSilentVOLEFamily`. -/
structure IsEfficient (F : RevSilentVOLEFamily) : Prop where
  /-- Layer-2 executable SPVOLE family is uniform strict-PPT. -/
  spvole : F.spvole.IsEfficient
  /-- Layer-1 executable Base-OT family is uniform strict-PPT. -/
  ot1 : F.ot1Fam.IsEfficient
  /-- Layer-3 regular ring code is polynomial-time. -/
  code : F.code.IsEfficient
  /-- Bit decomposition is polynomial-time. -/
  decomp : F.decomp.IsEfficient

/-- Corrupted VOLE-Sender trace type for `F` at security parameter `n`. -/
abbrev SenderTrace (F : RevSilentVOLEFamily) (n : ℕ) : Type :=
  RevSilentVOLESenderTrace (F.ot1Fam.d n) (F.spvole.d n) (F.code.blocks n) n
    (F.spvole.R.Carrier n) (List Bool) (List Bool)

/-- Corrupted VOLE-Receiver trace type for `F` at security parameter `n`. -/
abbrev ReceiverTrace (F : RevSilentVOLEFamily) (n : ℕ) : Type :=
  RevSilentVOLEReceiverTrace (F.ot1Fam.d n) (F.code.blocks n) n
    (F.spvole.R.Carrier n) (List Bool) (List Bool)

/-- Additive bit decomposition on `F.spvole.R.Carrier n` of width `F.ot1Fam.d n`. -/
@[expose] def ringBitDecomp (F : RevSilentVOLEFamily) (n : ℕ) :
    RingBitDecomp (F.spvole.R.Carrier n) (F.ot1Fam.d n) where
  pow2 i := (F.decomp.bd n).pow2 (i.cast (F.hdecompD n))
  bits x i := (F.decomp.bd n).bits x (i.cast (F.hdecompD n))
  sum_bits x := by
    simp only [toDelta]
    exact (Equiv.sum_comp (finCongr (F.hdecompD n)) (fun i =>
      if (F.decomp.bd n).bits x i then (F.decomp.bd n).pow2 i else 0)).trans
      ((F.decomp.bd n).sum_bits x)

/-- Projection of `F` to its underlying Layer-1 `RevGilboaVOLEFamily`. -/
abbrev toRevGilboa (F : RevSilentVOLEFamily) : RevGilboaVOLEFamily where
  R := F.spvole.R
  otFam := F.ot1Fam
  dNeZero := F.dDeltaNeZero
  t := F.code.blocks
  pow2 n := (F.ringBitDecomp n).pow2
  wordPow2 := F.decomp.wordPow2
  wordPow2_eq n := by
    rw [F.decomp.wordPow2_eq n]
    exact List.ext_getElem (by simp [BitRingFamily.encodeVec, F.hdecompD]) fun _ _ _ => by
      simp [BitRingFamily.encodeVec, ringBitDecomp]

/-- Layer-1 projection `F.toRevGilboa` is uniform strict-PPT whenever `F.IsEfficient`. -/
theorem toRevGilboa_isEfficient {F : RevSilentVOLEFamily} (hF : F.IsEfficient) :
    F.toRevGilboa.IsEfficient :=
  ⟨hF.spvole.toSPVOLE.ring, hF.ot1, hF.code.blocks, hF.decomp.wordPow2⟩

/-- Concrete 3-layer Reverse-Gilboa Silent-VOLE `VOLERealization` at security parameter `n`. -/
@[expose] noncomputable def realization (F : RevSilentVOLEFamily) (n : ℕ) :
    VOLERealization (F.spvole.R.Carrier n) (F.code.length n) (F.SenderTrace n)
      (F.ReceiverTrace n) :=
  revSilentVoleRealization (F.ringBitDecomp n) (F.ot1Fam.ot n)
    (F.spvole.toSPVOLEFamily.fixedGen n) (F.spvole.toSPVOLEFamily.leafEquiv n)
    (F.spvole.otFam.ot n) (F.code.parityCheckMatrixAt n (F.spvole.d n)) (ProbComp.uniform _)

/-- Concrete corrupted VOLE-Sender `F_sVOLE` simulator at security parameter `n`. -/
@[expose] noncomputable def fsSenderSim (F : RevSilentVOLEFamily) (n : ℕ) :
    ProbComp (VOLESenderSimOut (F.spvole.R.Carrier n) (F.code.length n) (F.SenderTrace n)) :=
  revSilentVoleFsSenderSim (F.ringBitDecomp n) (F.ot1Fam.simOTR n)
    (F.spvole.toSPVOLEFamily.fixedGen n) (F.spvole.toSPVOLEFamily.leafEquiv n)
    (F.spvole.otFam.simOTR n) (F.code.parityCheckMatrixAt n (F.spvole.d n)) (ProbComp.uniform _)

/-- Concrete corrupted VOLE-Receiver `F_sVOLE` simulator at `n` (valid for all `Δ`, incl. `0`). -/
@[expose] noncomputable def fsReceiverSim (F : RevSilentVOLEFamily) (n : ℕ)
    (Δ : F.spvole.R.Carrier n) :
    ProbComp (VOLEReceiverSimOut (F.spvole.R.Carrier n) (F.code.length n) (F.ReceiverTrace n)) :=
  revSilentVoleFsReceiverSim (F.ringBitDecomp n) (F.ot1Fam.simOTS n)
    (F.spvole.toSPVOLEFamily.fixedGen n) (F.spvole.toSPVOLEFamily.leafEquiv n)
    (F.spvole.otFam.simOTS n) (F.code.parityCheckMatrixAt n (F.spvole.d n)) Δ

/-- Encode a typed `F.SenderTrace n` into `WordRevSilentVOLESenderTrace`. -/
@[expose] def encodeSenderTrace (F : RevSilentVOLEFamily) (n : ℕ) (tr : F.SenderTrace n) :
    WordRevSilentVOLESenderTrace :=
  ⟨F.toRevGilboa.encodeSenderView n tr.revGilboa,
    List.ofFn fun i => F.spvole.toSPVOLEFamily.encodeSenderView n (tr.spvole i)⟩

/-- Encode a typed `F.ReceiverTrace n` into `WordRevSilentVOLEReceiverTrace`. -/
@[expose] def encodeReceiverTrace (F : RevSilentVOLEFamily) (n : ℕ) (tr : F.ReceiverTrace n) :
    WordRevSilentVOLEReceiverTrace :=
  ⟨F.toRevGilboa.encodeReceiverView n tr.revGilboa,
    List.ofFn fun i => F.spvole.toSPVOLEFamily.encodeReceiverView n (tr.spvole i)⟩

/-- Bridge from a word-level sender distinguisher `D` to a typed Silent-VOLE distinguisher. -/
@[expose] def typedSenderDist (F : RevSilentVOLEFamily)
    (D : ℕ → WordVOLECorr × WordRevSilentVOLESenderTrace → ProbComp Bool) (n : ℕ)
    (p : VOLECorrelation (F.spvole.R.Carrier n) (F.code.length n) × F.SenderTrace n) :
    ProbComp Bool := D n (F.spvole.R.encodeVOLECorr n p.1, F.encodeSenderTrace n p.2)

/-- Bridge from a word-level receiver distinguisher `D` to a typed Silent-VOLE distinguisher. -/
@[expose] def typedRecvDist (F : RevSilentVOLEFamily)
    (D : ℕ → WordVOLECorr × WordRevSilentVOLEReceiverTrace → ProbComp Bool) (n : ℕ)
    (p : VOLECorrelation (F.spvole.R.Carrier n) (F.code.length n) × F.ReceiverTrace n) :
    ProbComp Bool := D n (F.spvole.R.encodeVOLECorr n p.1, F.encodeReceiverTrace n p.2)

/-- Word-level corrupted VOLE-Sender `F_sVOLE` simulator matching `F.fsSenderSim`. -/
noncomputable def wordRevSilentVoleFsSenderSim (F : RevSilentVOLEFamily) (n : ℕ) :
    ProbComp WordRevSilentVOLESenderSimOut := do
  let αs ← (List.range (F.code.blocks n)).mapM fun _ => BitString.sampleList (F.spvole.d n)
  let uB ← (List.range (F.code.blocks n)).mapM fun _ => BitString.sampleList n
  let vB ← (List.range (F.code.blocks n)).mapM fun _ => BitString.sampleList n
  let gS ← F.toRevGilboa.wordRevGilboaSenderSim n (uB.map (F.decomp.wordBits n)) vB
  let pS ← (List.range (F.code.blocks n)).mapM fun i =>
    F.spvole.toSPVOLEFamily.wordSimSPVOLESender n (αs.getD i []) (uB.getD i []) (vB.getD i [])
  let C' := F.code.withBlockDepth F.spvole.d
  return ⟨C'.syndrome n αs uB, C'.mulVecBlocks n (pS.map (·.v)), ⟨gS, pS⟩⟩

/-- Word-level corrupted VOLE-Receiver `F_sVOLE` simulator matching `F.fsReceiverSim`. -/
noncomputable def wordRevSilentVoleFsReceiverSim (F : RevSilentVOLEFamily) (n : ℕ)
    (ΔW : List Bool) : ProbComp (List (List Bool) × WordRevSilentVOLEReceiverTrace) := do
  let wB ← (List.range (F.code.blocks n)).mapM fun _ => BitString.sampleList n
  let gR ← F.toRevGilboa.wordRevGilboaReceiverSim n ΔW wB
  let pR ← (List.range (F.code.blocks n)).mapM fun i =>
    F.spvole.toSPVOLEFamily.wordSimSPVOLEReceiver n (wB.getD i [])
  return ((F.code.withBlockDepth F.spvole.d).mulVecBlocks n
    (pR.map fun v => F.spvole.toSPVOLEFamily.wordTreeLeaves n v.rootSeed), ⟨gR, pR⟩)

/-! ## 3. Certified Uniform Reductions -/

/-- Uniform Layer-1 OT1-receiver reduction directly applying `revGilboaToOTRecvDist` and
`revSvToLayer1SenderDist`. -/
@[expose] noncomputable def revSvWordToLayer1OTRecvDist (F : RevSilentVOLEFamily)
    (D : ℕ → WordVOLECorr × WordRevSilentVOLESenderTrace → ProbComp Bool) (n : ℕ)
    (chal : WordSampledOTRecvChal) : ProbComp Bool :=
  let aux := decRevSVLayer1OTAux.decode chal.aux
  match aux.blockIdx with
  | none => pure false
  | some j =>
    if hj : j < F.code.blocks n then
      let S := F.spvole.toSPVOLEFamily
      let Δ := F.spvole.R.decodeElem n aux.delta
      let uB := F.spvole.R.decodeVec n (F.code.blocks n) aux.uBase
      let γ := fun k => (F.ringBitDecomp n).bits (uB k)
      let α := fun i => BitString.ofList (F.spvole.d n) (aux.α.getD i.val [])
      revGilboaToOTRecvDist (F.ringBitDecomp n).pow2 (F.ot1Fam.ot n) (F.ot1Fam.simOTR n) Δ γ
        (revSvToLayer1SenderDist (S.fixedGen n) (S.leafEquiv n) (F.spvole.otFam.ot n)
          (F.code.parityCheckMatrixAt n (F.spvole.d n)) α (F.typedSenderDist D n))
        ⟨j, hj⟩ (F.spvole.R.decodeVec n (F.ot1Fam.d n) aux.masks)
        (F.spvole.R.decodeVec n (F.ot1Fam.d n) chal.chosen, chal.trR)
    else pure false

/-- Uniform Layer-1 OT1-sender reduction directly applying `revGilboaToOTSenderDist` and
`revSvToLayer1RecvDist`. -/
@[expose] noncomputable def revSvWordToLayer1OTSenderDist (F : RevSilentVOLEFamily)
    (D : ℕ → WordVOLECorr × WordRevSilentVOLEReceiverTrace → ProbComp Bool) (n : ℕ)
    (chal : WordSampledOTSenderChal) : ProbComp Bool :=
  let aux := decRevSVLayer1OTAux.decode chal.aux
  match aux.blockIdx with
  | none => pure false
  | some j =>
    if hj : j < F.code.blocks n then
      let S := F.spvole.toSPVOLEFamily
      let Δ := F.spvole.R.decodeElem n aux.delta
      let uB := F.spvole.R.decodeVec n (F.code.blocks n) aux.uBase
      let γ := fun k => (F.ringBitDecomp n).bits (uB k)
      let α := fun i => BitString.ofList (F.spvole.d n) (aux.α.getD i.val [])
      revGilboaToOTSenderDist (F.ringBitDecomp n).pow2 (F.ot1Fam.ot n) (F.ot1Fam.simOTS n) Δ γ
        (revSvToLayer1RecvDist (S.fixedGen n) (S.leafEquiv n) (F.spvole.otFam.ot n)
          (F.code.parityCheckMatrixAt n (F.spvole.d n)) α (F.typedRecvDist D n))
        ⟨j, hj⟩ (F.spvole.R.decodeVec n (F.ot1Fam.d n) aux.masks)
        (chal.trS, F.spvole.R.decodeVec n (F.ot1Fam.d n) chal.chosen)
    else pure false

/-- Uniform Layer-3 ring dual-LPN reduction directly applying `revSvToRingDualLPNDist`. -/
@[expose] noncomputable def revSvWordToRingDualLPNDist (F : RevSilentVOLEFamily)
    (D : ℕ → WordVOLECorr × WordRevSilentVOLEReceiverTrace → ProbComp Bool) (n : ℕ)
    (uVecW : List (List Bool)) : ProbComp Bool := do
  let Δ ← ProbComp.uniform (F.spvole.R.Carrier n)
  let S := F.spvole.toSPVOLEFamily
  revSvToRingDualLPNDist (F.ringBitDecomp n) (F.ot1Fam.simOTS n)
    (S.fixedGen n) (S.leafEquiv n) (F.spvole.otFam.simOTS n)
    (F.code.parityCheckMatrixAt n (F.spvole.d n)) (F.typedRecvDist D n) Δ
    (F.spvole.R.decodeVec n (F.code.length n) uVecW)

/-! ### Word-level realizations, distributional agreement, and PPT certificates -/

private abbrev RN (F : RevSilentVOLEFamily) (n : ℕ) := F.spvole.R.Carrier n
private abbrev D1 (F : RevSilentVOLEFamily) (n : ℕ) := F.ot1Fam.d n
private abbrev D2 (F : RevSilentVOLEFamily) (n : ℕ) := F.spvole.d n
private abbrev TN (F : RevSilentVOLEFamily) (n : ℕ) := F.code.blocks n
private abbrev HN (F : RevSilentVOLEFamily) (n : ℕ) := F.code.parityCheckMatrixAt n (D2 F n)
private abbrev S2 (F : RevSilentVOLEFamily) := F.spvole.toSPVOLEFamily
private abbrev G2 (F : RevSilentVOLEFamily) (n : ℕ) := (S2 F).fixedGen n
private abbrev L2 (F : RevSilentVOLEFamily) (n : ℕ) := (S2 F).leafEquiv n
private abbrev encE (F : RevSilentVOLEFamily) (n : ℕ) := F.spvole.R.encodeElem n
private abbrev encV (F : RevSilentVOLEFamily) (n : ℕ) {k : ℕ} := F.spvole.R.encodeVec n (k := k)

attribute [local fun_prop] isPPTOn_rangeMapM RegularRingCode.poly_syndrome
  RegularRingCode.poly_mulVecBlocks SPVOLEFamily.poly_wordTreeLeaves
  BitRingFamily.poly_wordCanonVec BitRingFamily.poly_wordSum BitRingFamily.poly_wordLinComb
  RevGilboaVOLEFamily.poly_wordOtMul2BasisPairs

private theorem eval_sampleElem_eq (F : RevSilentVOLEFamily) (n : ℕ) :
    ProbComp.eval (BitString.sampleList n) =
      (ProbComp.eval (ProbComp.uniform (RN F n))).map (encE F n) := by
  simpa only [F.spvole.hbitLen] using F.spvole.R.eval_sampleList_eq_uniform n
private theorem eval_sampleVec_eq (F : RevSilentVOLEFamily) (n k : ℕ) :
    ProbComp.eval ((List.range k).mapM fun _ => BitString.sampleList n) =
      (ProbComp.eval (ProbComp.uniform (Fin k → RN F n))).map (encV F n) := by
  simpa only [F.spvole.hbitLen] using F.spvole.R.eval_sampleVec_eq_uniform n k
private theorem wordBits_eq_ringBitDecomp (F : RevSilentVOLEFamily) (n : ℕ) (x : RN F n) :
    F.decomp.wordBits n (encE F n x) = List.ofFn ((F.ringBitDecomp n).bits x) := by
  rw [F.decomp.wordBits_eq n x]
  exact List.ext_getElem (by simp [F.hdecompD]) fun _ _ _ => by simp [ringBitDecomp]
private theorem map_wordBits_encodeVec (F : RevSilentVOLEFamily) (n : ℕ)
    (uB : Fin (TN F n) → RN F n) :
    (encV F n uB).map (F.decomp.wordBits n) =
      List.ofFn fun j => List.ofFn ((F.ringBitDecomp n).bits (uB j)) := by
  simp only [BitRingFamily.encodeVec, List.map_ofFn, Function.comp_def,
    F.wordBits_eq_ringBitDecomp]
private theorem ofList_getD_map_wordBits (F : RevSilentVOLEFamily) (n : ℕ)
    (uB : Fin (TN F n) → RN F n) :
    (fun j : Fin (TN F n) =>
      BitString.ofList (D1 F n) (((encV F n uB).map (F.decomp.wordBits n)).getD j.val [])) =
      fun j => (F.ringBitDecomp n).bits (uB j) := by
  rw [F.map_wordBits_encodeVec]
  exact ofList_getD_alphas _
private theorem eval_wordRevGilboaSenderSim_eq_ring (F : RevSilentVOLEFamily) (n : ℕ)
    (uB vB : Fin (TN F n) → RN F n) :
    ProbComp.eval (F.toRevGilboa.wordRevGilboaSenderSim n ((encV F n uB).map (F.decomp.wordBits n))
        (encV F n vB)) =
      (ProbComp.eval (revGilboaSenderSim (F.ot1Fam.simOTR n)
        (fun j => (F.ringBitDecomp n).bits (uB j)) vB)).map
        (F.toRevGilboa.encodeSenderView n) := by
  rw [F.toRevGilboa.eval_wordRevGilboaSenderSim_eq n, F.ofList_getD_map_wordBits,
    F.spvole.R.decodeVec_encodeVec]
private theorem eval_wordRevGilboaReceiverSim_eq_ring (F : RevSilentVOLEFamily) (n : ℕ)
    (ΔW : List Bool) (wB : Fin (TN F n) → RN F n) :
    ProbComp.eval (F.toRevGilboa.wordRevGilboaReceiverSim n ΔW (encV F n wB)) =
      (ProbComp.eval (revGilboaReceiverSim (F.ringBitDecomp n).pow2 (F.ot1Fam.simOTS n)
        (F.spvole.R.decodeElem n ΔW) wB)).map (F.toRevGilboa.encodeReceiverView n) := by
  rw [F.toRevGilboa.eval_wordRevGilboaReceiverSim_eq n, F.spvole.R.decodeVec_encodeVec]

/-- Distributional equality of `F.wordRevSilentVoleFsSenderSim` with `F.fsSenderSim`. -/
theorem eval_wordRevSilentVoleFsSenderSim_eq (F : RevSilentVOLEFamily) (n : ℕ) :
    ProbComp.eval (F.wordRevSilentVoleFsSenderSim n) =
      (ProbComp.eval (F.fsSenderSim n)).map fun out =>
        ⟨F.spvole.R.encodeVec n out.u, F.spvole.R.encodeVec n out.v,
          F.encodeSenderTrace n out.transcript⟩ := by
  simp only [wordRevSilentVoleFsSenderSim, fsSenderSim, revSilentVoleFsSenderSim,
    F.eval_sampleVec_eq n, eval_sampleAlphas_eq, ProbComp.eval_uniform,
    F.eval_wordRevGilboaSenderSim_eq_ring n, pmf_norm]
  peel_binds α uB vB gS
  rw [Game.eval_mapM_range_eq_pi_map _ _ ((S2 F).encodeSenderView n) fun i => by
        simp only [BitRingFamily.getD_encodeVec]
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, Fin.isLt, ↓reduceDIte,
          Option.getD_some, F.spvole.R.decodeElem_encodeElem] using
          (S2 F).eval_wordSimSPVOLESender_eq n (List.ofFn (α i)) (encE F n (uB i))
            (encE F n (vB i))]
  simp only [encodeSenderTrace, List.map_ofFn, SPVOLEFamily.encodeSenderView,
    SPVOLEFamily.encodeFieldVec,
    (F.code.withBlockDepth F.spvole.d).syndrome_eq_mulVec_regularSparseVec n α uB,
    (F.code.withBlockDepth F.spvole.d).mulVecBlocks_eq_mulVec_packBlocks n, pmf_norm]
  rfl

/-- Distributional equality of `F.wordRevSilentVoleFsReceiverSim` with `F.fsReceiverSim`. -/
theorem eval_wordRevSilentVoleFsReceiverSim_eq (F : RevSilentVOLEFamily) (n : ℕ)
    (ΔW : List Bool) :
    ProbComp.eval (F.wordRevSilentVoleFsReceiverSim n ΔW) =
      (ProbComp.eval (F.fsReceiverSim n (F.spvole.R.decodeElem n ΔW))).map fun out =>
        (F.spvole.R.encodeVec n out.w, F.encodeReceiverTrace n out.transcript) := by
  simp only [wordRevSilentVoleFsReceiverSim, fsReceiverSim, revSilentVoleFsReceiverSim,
    F.eval_sampleVec_eq n, ProbComp.eval_uniform, F.eval_wordRevGilboaReceiverSim_eq_ring n,
    pmf_norm]
  peel_binds wB gR
  rw [Game.eval_mapM_range_eq_pi_map _ _ ((S2 F).encodeReceiverView n) fun i => by
        simpa only [BitRingFamily.getD_encodeVec, F.spvole.R.decodeElem_encodeElem] using
          (S2 F).eval_wordSimSPVOLEReceiver_eq n (encE F n (wB i)), PMF.bind_map]
  peel_binds pR
  simp only [encodeReceiverTrace, List.map_ofFn, Function.comp_def,
    SPVOLEFamily.encodeReceiverView, (S2 F).wordTreeLeaves_eq n, SPVOLEFamily.encodeFieldVec,
    (F.code.withBlockDepth F.spvole.d).mulVecBlocks_eq_mulVec_packBlocks n
      (fun i x => L2 F n (GGM.evalBits (G2 F n) (pR i).rootSeed x))]
  rfl

/-- Uniform strict-PPT certificate for `F.wordRevSilentVoleFsSenderSim`. -/
theorem isPPTOn_wordRevSilentVoleFsSenderSim {F : RevSilentVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn encUnary encWordRevSilentVOLESenderSimOut F.wordRevSilentVoleFsSenderSim := by
  have := hF.code.withBlockDepth hF.spvole.toSPVOLE.ot.d hF.spvole.toSPVOLE.twoPowD
  have := hF.spvole.toSPVOLE.ot.d
  have := RevGilboaVOLEFamily.isPPTOn_wordRevGilboaSenderSim (toRevGilboa_isEfficient hF)
  have := SPVOLEFamily.isPPTOn_wordSimSPVOLESender hF.spvole.toSPVOLE
  realize_ppt [wordRevSilentVoleFsSenderSim]

/-- Uniform strict-PPT certificate for `F.wordRevSilentVoleFsReceiverSim`. -/
theorem isPPTOn_wordRevSilentVoleFsReceiverSim {F : RevSilentVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn (encProd encUnary encBits)
      (encProd (encList encBits) encWordRevSilentVOLEReceiverTrace)
      fun p => F.wordRevSilentVoleFsReceiverSim p.1 p.2 := by
  have := hF.code.withBlockDepth hF.spvole.toSPVOLE.ot.d hF.spvole.toSPVOLE.twoPowD
  have := hF.spvole.toSPVOLE
  have := RevGilboaVOLEFamily.isPPTOn_wordRevGilboaReceiverSim (toRevGilboa_isEfficient hF)
  have := SPVOLEFamily.isPPTOn_wordSimSPVOLEReceiver hF.spvole.toSPVOLE
  realize_ppt [wordRevSilentVoleFsReceiverSim]

section LayerWordRuns
variable (F : RevSilentVOLEFamily)

private noncomputable def wordRevSVHybridBlocks (isSender : Bool) (n slot : ℕ) (delta : List Bool)
    (γs : List (List Bool)) (chal : WordRevGilboaBlock) : ProbComp (List WordRevGilboaBlock) :=
  (List.range (TN F n)).mapM fun k =>
    let γk := γs.getD k []
    if k < slot then F.toRevGilboa.wordRevBlockSim isSender n delta γk
    else if k = slot then pure chal
    else F.toRevGilboa.wordRevBlockReal isSender n delta γk

private noncomputable def wordRevSVLayer1OTRecvRun
    (D : ℕ → WordVOLECorr × WordRevSilentVOLESenderTrace → ProbComp Bool)
    (n : ℕ) (chal : WordSampledOTRecvChal) : ProbComp Bool :=
  let aux := decRevSVLayer1OTAux.decode chal.aux
  match aux.blockIdx with
  | none => pure false
  | some j =>
    if j < TN F n then do
      let deltaC := BitString.listRow n 0 aux.delta
      let uC := F.spvole.R.wordCanonVec n (TN F n) aux.uBase
      let γs := uC.map (F.decomp.wordBits n)
      let blocks ← wordRevSVHybridBlocks F true n j deltaC γs
        ⟨F.spvole.R.wordCanonVec n (D1 F n) chal.chosen, chal.trR,
          F.spvole.R.wordSum n (F.spvole.R.wordCanonVec n (D1 F n) aux.masks)⟩
      let chosenMat := blocks.map WordRevGilboaBlock.row
      let vVec := chosenMat.map fun row => F.spvole.R.wordNeg n (F.spvole.R.wordSum n row)
      let res ← F.spvole.wordLayer2Run F.code n aux.α
        ⟨uC, vVec, deltaC, blocks.map WordRevGilboaBlock.share⟩
      D n (res.corr, ⟨⟨γs, chosenMat, blocks.map WordRevGilboaBlock.trOT, vVec⟩, res.spS⟩)
    else pure false

private noncomputable def wordRevSVLayer1OTSenderRun
    (D : ℕ → WordVOLECorr × WordRevSilentVOLEReceiverTrace → ProbComp Bool)
    (n : ℕ) (chal : WordSampledOTSenderChal) : ProbComp Bool :=
  let aux := decRevSVLayer1OTAux.decode chal.aux
  match aux.blockIdx with
  | none => pure false
  | some j =>
    if j < TN F n then do
      let deltaC := BitString.listRow n 0 aux.delta
      let uC := F.spvole.R.wordCanonVec n (TN F n) aux.uBase
      let γs := uC.map (F.decomp.wordBits n)
      let blocks ← wordRevSVHybridBlocks F false n j deltaC γs
        ⟨F.spvole.R.wordCanonVec n (D1 F n) aux.masks, chal.trS,
          F.spvole.R.wordNeg n (F.spvole.R.wordSum n
            (F.spvole.R.wordCanonVec n (D1 F n) chal.chosen))⟩
      let rMat := blocks.map WordRevGilboaBlock.row
      let wVec := rMat.map (F.spvole.R.wordSum n)
      let res ← F.spvole.wordLayer2Run F.code n aux.α
        ⟨uC, blocks.map WordRevGilboaBlock.share, deltaC, wVec⟩
      D n (res.corr, ⟨⟨deltaC, rMat, blocks.map WordRevGilboaBlock.trOT, wVec⟩, res.spR⟩)
    else pure false

private theorem eval_wordRevSVLayer1OT_match {B : Type} (isSender : Bool) (n : ℕ)
    (aux : RevSVLayer1OTAux) (wChal : WordRevGilboaBlock)
    (tReal tSim : Fin (TN F n) → ProbComp B) (tChal : B) (enc : B → WordRevGilboaBlock)
    (contW : List WordRevGilboaBlock → ProbComp Bool)
    (contT : (Fin (TN F n) → B) → ProbComp Bool)
    (hSim : ∀ k : Fin (TN F n), ProbComp.eval (F.toRevGilboa.wordRevBlockSim isSender n
        (encE F n (F.spvole.R.decodeElem n aux.delta))
        (List.ofFn ((F.ringBitDecomp n).bits (F.spvole.R.decodeVec n (TN F n) aux.uBase k)))) =
      (ProbComp.eval (tSim k)).map enc)
    (hChal : wChal = enc tChal)
    (hReal : ∀ k : Fin (TN F n), ProbComp.eval (F.toRevGilboa.wordRevBlockReal isSender n
        (encE F n (F.spvole.R.decodeElem n aux.delta))
        (List.ofFn ((F.ringBitDecomp n).bits (F.spvole.R.decodeVec n (TN F n) aux.uBase k)))) =
      (ProbComp.eval (tReal k)).map enc)
    (hcont : ∀ blocks, ProbComp.eval (contW (List.ofFn fun i => enc (blocks i))) =
      ProbComp.eval (contT blocks)) :
    ProbComp.eval (match aux.blockIdx with
        | none => pure false
        | some j => if j < TN F n then
            wordRevSVHybridBlocks F isSender n j (BitString.listRow n 0 aux.delta)
              ((F.spvole.R.wordCanonVec n (TN F n) aux.uBase).map (F.decomp.wordBits n))
              wChal >>= contW else pure false) =
      ProbComp.eval (match aux.blockIdx with
        | none => pure false
        | some j => if hj : j < TN F n then
            Game.piSlotDistinguisher tReal tSim contT ⟨j, hj⟩ tChal
          else pure false) := by
  cases hidx : aux.blockIdx with
  | none => simp
  | some j =>
    by_cases hj : j < TN F n
    · simp only [hj, ↓reduceIte, ↓reduceDIte, wordRevSVHybridBlocks]
      have hdel : BitString.listRow n 0 aux.delta =
          encE F n (F.spvole.R.decodeElem n aux.delta) := by
        simpa only [F.spvole.hbitLen] using (F.spvole.R.encodeElem_decodeElem_eq_listRow n _).symm
      have huC := F.spvole.R.wordCanonVec_eq n (TN F n) aux.uBase
      have hγk (k : Fin (TN F n)) :
          ((encV F n (F.spvole.R.decodeVec n (TN F n) aux.uBase)).map (F.decomp.wordBits n)).getD
            k.val [] = List.ofFn ((F.ringBitDecomp n).bits
              (F.spvole.R.decodeVec n (TN F n) aux.uBase k)) := by
        rw [F.map_wordBits_encodeVec]
        simp [List.getD_eq_getElem?_getD, k.isLt]
      rw [ProbComp.eval_bind, hdel, huC, Game.eval_mapM_range_hybrid_eq_pi_update hj
        (tReal := tReal) (tSim := tSim) (tChal := pure tChal) (enc := enc)
        (hSim := fun k _ => hγk k ▸ hSim k) (hChal := by simp [hChal])
        (hReal := fun k _ => hγk k ▸ hReal k), PMF.bind_map]
      have hslot := Game.eval_piSlotDistinguisher tReal tSim contT ⟨j, hj⟩ (pure tChal)
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at hslot
      rw [show ProbComp.eval (Game.piSlotDistinguisher _ _ _ _ _) = _ from hslot]
      exact congrArg (PMF.bind _) (funext hcont)
    · simp [hj]

private theorem eval_wordRevSVLayer1OTRecvRun_eq
    (D : ℕ → WordVOLECorr × WordRevSilentVOLESenderTrace → ProbComp Bool)
    (n : ℕ) (chal : WordSampledOTRecvChal) :
    ProbComp.eval (wordRevSVLayer1OTRecvRun F D n chal) =
      ProbComp.eval (F.revSvWordToLayer1OTRecvDist D n chal) := by
  set aux := decRevSVLayer1OTAux.decode chal.aux
  refine eval_wordRevSVLayer1OT_match F true n aux
    ⟨F.spvole.R.wordCanonVec n (D1 F n) chal.chosen, chal.trR,
      F.spvole.R.wordSum n (F.spvole.R.wordCanonVec n (D1 F n) aux.masks)⟩ _ _
    ⟨F.spvole.R.decodeVec n (D1 F n) chal.chosen, chal.trR,
      ∑ i, F.spvole.R.decodeVec n (D1 F n) aux.masks i⟩
    (fun b : RevGilboaSendBlock (D1 F n) (RN F n) (List Bool) =>
      ⟨encV F n b.chosen, b.trOT, encE F n b.shareW⟩) _ _
    (fun k => F.toRevGilboa.eval_wordRevBlockSim_true_eq n _ _)
    (by simp [F.spvole.R.wordCanonVec_eq, F.spvole.R.wordSum_encodeVec])
    (fun k => F.toRevGilboa.eval_wordRevBlockReal_true_eq n _ _) fun blocks => ?_
  have hdel (w : List Bool) : BitString.listRow n 0 w = encE F n (F.spvole.R.decodeElem n w) := by
    simpa only [F.spvole.hbitLen] using (F.spvole.R.encodeElem_decodeElem_eq_listRow n w).symm
  have hneg (v : Fin (D1 F n) → RN F n) :
      F.spvole.R.wordNeg n (F.spvole.R.wordSum n (encV F n v)) = encE F n (-(∑ i, v i)) := by
    rw [F.spvole.R.wordSum_encodeVec]
    exact F.spvole.R.wordNeg_eq n _
  simp only [hdel, F.spvole.R.wordCanonVec_eq, ProbComp.eval_bind]
  rw [show WordVOLECorr.mk _ _ _ _ = F.spvole.R.encodeVOLECorr n
      ⟨F.spvole.R.decodeVec n (TN F n) aux.uBase, revGilboaComputeV (fun k => (blocks k).chosen),
        F.spvole.R.decodeElem n aux.delta, fun k => (blocks k).shareW⟩ by
    simp only [BitRingFamily.encodeVOLECorr, List.map_ofFn, Function.comp_def, hneg]
    rfl, F.spvole.eval_wordLayer2Run_eq F.code n, PMF.bind_map]
  simp only [revSvToLayer1SenderDist, (F.ringBitDecomp n).sum_bits, ProbComp.eval_bind,
    typedSenderDist, encodeSenderTrace, RevGilboaVOLEFamily.encodeSenderView,
    F.map_wordBits_encodeVec, List.map_ofFn, Function.comp_def, hneg]
  rfl

private theorem eval_wordRevSVLayer1OTSenderRun_eq
    (D : ℕ → WordVOLECorr × WordRevSilentVOLEReceiverTrace → ProbComp Bool)
    (n : ℕ) (chal : WordSampledOTSenderChal) :
    ProbComp.eval (wordRevSVLayer1OTSenderRun F D n chal) =
      ProbComp.eval (F.revSvWordToLayer1OTSenderDist D n chal) := by
  set aux := decRevSVLayer1OTAux.decode chal.aux
  refine eval_wordRevSVLayer1OT_match F false n aux
    ⟨F.spvole.R.wordCanonVec n (D1 F n) aux.masks, chal.trS,
      F.spvole.R.wordNeg n (F.spvole.R.wordSum n
        (F.spvole.R.wordCanonVec n (D1 F n) chal.chosen))⟩ _ _
    ⟨F.spvole.R.decodeVec n (D1 F n) aux.masks, chal.trS,
      -(∑ i, F.spvole.R.decodeVec n (D1 F n) chal.chosen i)⟩
    (fun b : RevGilboaRecvBlock (D1 F n) (RN F n) (List Bool) =>
      ⟨encV F n b.masks, b.trOT, encE F n b.shareV⟩) _ _
    (fun k => F.toRevGilboa.eval_wordRevBlockSim_false_eq n _ _)
    (by simp [F.spvole.R.wordCanonVec_eq, F.spvole.R.wordSum_encodeVec,
      F.spvole.R.wordNeg_eq, BitRingFamily.encodeElem])
    (fun k => F.toRevGilboa.eval_wordRevBlockReal_false_eq n _ _) fun blocks => ?_
  have hdel (w : List Bool) : BitString.listRow n 0 w = encE F n (F.spvole.R.decodeElem n w) := by
    simpa only [F.spvole.hbitLen] using (F.spvole.R.encodeElem_decodeElem_eq_listRow n w).symm
  simp only [hdel, F.spvole.R.wordCanonVec_eq, ProbComp.eval_bind]
  rw [show WordVOLECorr.mk _ _ _ _ = F.spvole.R.encodeVOLECorr n
      ⟨F.spvole.R.decodeVec n (TN F n) aux.uBase, fun k => (blocks k).shareV,
        F.spvole.R.decodeElem n aux.delta, revGilboaComputeW (fun k => (blocks k).masks)⟩ by
    simp only [BitRingFamily.encodeVOLECorr, List.map_ofFn, Function.comp_def,
      F.spvole.R.wordSum_encodeVec]
    rfl, F.spvole.eval_wordLayer2Run_eq F.code n, PMF.bind_map]
  simp only [revSvToLayer1RecvDist, (F.ringBitDecomp n).sum_bits, ProbComp.eval_bind,
    typedRecvDist, encodeReceiverTrace, RevGilboaVOLEFamily.encodeReceiverView, List.map_ofFn,
    Function.comp_def, F.spvole.R.wordSum_encodeVec]
  rfl

end LayerWordRuns

private theorem isPPTOn_wordRevSVHybridBlocks {F : RevSilentVOLEFamily} (hF : F.IsEfficient)
    (isSender : Bool) :
    IsPPTOn (encProd (encProd encUnary encUnary)
        (encProd encBits (encProd (encList encBits) encWordRevGilboaBlock)))
      (encList encWordRevGilboaBlock) fun ((n, slot), delta, γs, chal) =>
        wordRevSVHybridBlocks F isSender n slot delta γs chal := by
  have hRG := toRevGilboa_isEfficient hF
  have := hF.code.blocks
  let eL := encProd (encProd (encProd encUnary encUnary)
    (encProd encBits (encProd (encList encBits) encWordRevGilboaBlock))) encUnary
  have := RevGilboaVOLEFamily.isPPTOn_wordRevBlockSim hRG isSender (encIn := eL)
    (param := fun (((n, _), _), _) => n) (deltaC := fun ((_, delta, _), _) => delta)
    (γk := fun ((_, _, γs, _), k) => γs.getD k [])
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have := RevGilboaVOLEFamily.isPPTOn_wordRevBlockReal hRG isSender (encIn := eL)
    (param := fun (((n, _), _), _) => n) (deltaC := fun ((_, delta, _), _) => delta)
    (γk := fun ((_, _, γs, _), k) => γs.getD k [])
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [wordRevSVHybridBlocks]

/-- Uniform strict-PPT certificate for `F.revSvWordToLayer1OTRecvDist`. -/
theorem isPPTOn_revSvWordToLayer1OTRecvDist {F : RevSilentVOLEFamily} (hF : F.IsEfficient)
    {D : ℕ → WordVOLECorr × WordRevSilentVOLESenderTrace → ProbComp Bool}
    (hD : IsPPTOn encRevSilentVOLESenderInput encBool fun p => D p.1 p.2) :
    IsPPTOn encSampledOTRecvChalInput encBool fun p =>
      F.revSvWordToLayer1OTRecvDist D p.1 p.2 := by
  refine (?_ : IsPPTOn encSampledOTRecvChalInput encBool fun p =>
      wordRevSVLayer1OTRecvRun F D p.1 p.2).congr fun p =>
    eval_wordRevSVLayer1OTRecvRun_eq F D p.1 p.2
  have := hF.spvole.toSPVOLE.ring
  have := hF.ot1.toBase.d
  have := isPPTOn_wordRevSVHybridBlocks hF true
  have := ExecSPVOLEFamily.isPPTOn_wordLayer2Run hF.spvole hF.code
  realize_ppt [wordRevSVLayer1OTRecvRun]

/-- Uniform strict-PPT certificate for `F.revSvWordToLayer1OTSenderDist`. -/
theorem isPPTOn_revSvWordToLayer1OTSenderDist {F : RevSilentVOLEFamily} (hF : F.IsEfficient)
    {D : ℕ → WordVOLECorr × WordRevSilentVOLEReceiverTrace → ProbComp Bool}
    (hD : IsPPTOn encRevSilentVOLERecvInput encBool fun p => D p.1 p.2) :
    IsPPTOn encSampledOTSenderChalInput encBool fun p =>
      F.revSvWordToLayer1OTSenderDist D p.1 p.2 := by
  refine (?_ : IsPPTOn encSampledOTSenderChalInput encBool fun p =>
      wordRevSVLayer1OTSenderRun F D p.1 p.2).congr fun p =>
    eval_wordRevSVLayer1OTSenderRun_eq F D p.1 p.2
  have := hF.spvole.toSPVOLE.ring
  have := hF.ot1.toBase.d
  have := isPPTOn_wordRevSVHybridBlocks hF false
  have := ExecSPVOLEFamily.isPPTOn_wordLayer2Run hF.spvole hF.code
  realize_ppt [wordRevSVLayer1OTSenderRun]

/-- Uniform strict-PPT certificate for `F.revSvWordToRingDualLPNDist`. -/
theorem isPPTOn_revSvWordToRingDualLPNDist {F : RevSilentVOLEFamily} (hF : F.IsEfficient)
    {D : ℕ → WordVOLECorr × WordRevSilentVOLEReceiverTrace → ProbComp Bool}
    (hD : IsPPTOn encRevSilentVOLERecvInput encBool fun p => D p.1 p.2) :
    IsPPTOn encWordVecInput encBool fun p => F.revSvWordToRingDualLPNDist D p.1 p.2 := by
  have := hF.spvole.toSPVOLE.ring
  have := isPPTOn_wordRevSilentVoleFsReceiverSim hF
  refine (by realize_ppt : IsPPTOn encWordVecInput encBool fun (n, uVecW) => do
      let ΔW ← BitString.sampleList n
      let simOut ← F.wordRevSilentVoleFsReceiverSim n ΔW
      let uC := F.spvole.R.wordCanonVec n (F.code.length n) uVecW
      D n (⟨uC, F.spvole.R.wordLinComb false n (F.code.length n) simOut.1 uC ΔW, ΔW, simOut.1⟩,
        simOut.2)).congr fun ⟨n, uVecW⟩ => ?_
  simp only [revSvWordToRingDualLPNDist, revSvToRingDualLPNDist, fsReceiverSim, typedRecvDist,
    F.eval_sampleElem_eq, ProbComp.eval_uniform, F.eval_wordRevSilentVoleFsReceiverSim_eq n,
    F.spvole.R.decodeElem_encodeElem, BitRingFamily.encodeVOLECorr, F.spvole.R.wordCanonVec_eq,
    F.spvole.R.wordLinComb_eq, Bool.false_eq_true, ↓reduceIte, pmf_norm]

/-! ## 4. Layer-1/2/3 Discharge and Asymptotic `F_sVOLE` Security Headlines -/

private noncomputable def revSvLayer1OTSample (F : RevSilentVOLEFamily) (n : ℕ) :
    ProbComp WordSampledOTInput := do
  let some j ← ProbComp.sampleUniformInterval (TN F n) n
    | return ⟨encRevSVLayer1OTAux ⟨none, [], [], [], []⟩, [], []⟩
  if j < TN F n then
    let ΔW ← BitString.sampleList n
    let αs ← (List.range (TN F n)).mapM fun _ => BitString.sampleList (D2 F n)
    let uW ← (List.range (TN F n)).mapM fun _ => BitString.sampleList n
    let rjW ← (List.range (D1 F n)).mapM fun _ => BitString.sampleList n
    return ⟨encRevSVLayer1OTAux ⟨some j, ΔW, uW, αs, rjW⟩,
      F.toRevGilboa.wordOtMul2BasisPairs n ΔW rjW, F.decomp.wordBits n (uW.getD j [])⟩
  else return ⟨encRevSVLayer1OTAux ⟨none, [], [], [], []⟩, [], []⟩

private theorem isPPTOn_revSvLayer1OTSample {F : RevSilentVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn encUnary encWordSampledOTInput F.revSvLayer1OTSample := by
  have := toRevGilboa_isEfficient hF
  have := hF.spvole.toSPVOLE.ot.d
  have := hF.ot1.toBase.d
  realize_ppt [revSvLayer1OTSample]

private noncomputable def senderMultiTreeLayer1 (F : RevSilentVOLEFamily) :
    MultiTreeLayer1 F.spvole F.code where
  Aux n := RevGilboaSenderView (D1 F n) (TN F n) (RN F n) (List Bool)
  encAux n g := encWordRevGilboaSenderView (F.toRevGilboa.encodeSenderView n g)
  sample n := ProbComp.uniform (RN F n) >>= fun Δ => ProbComp.uniform (Fin (TN F n) → RN F n) >>=
    fun uB => ProbComp.uniform (Fin (TN F n) → RN F n) >>= fun vB =>
      revGilboaSenderSim (F.ot1Fam.simOTR n) (fun j => (F.ringBitDecomp n).bits (uB j)) vB >>=
        fun g => pure ⟨g, Δ, uB, vB, fun i => uB i * Δ + vB i⟩
  wordSample n := BitString.sampleList n >>= fun ΔW =>
    ((List.range (TN F n)).mapM fun _ => BitString.sampleList n) >>= fun uW =>
      ((List.range (TN F n)).mapM fun _ => BitString.sampleList n) >>= fun vW =>
        F.toRevGilboa.wordRevGilboaSenderSim n (uW.map (F.decomp.wordBits n)) vW >>= fun g =>
          pure ⟨encWordRevGilboaSenderView g, ΔW, uW, vW,
            F.spvole.R.wordLinComb true n (TN F n) vW uW ΔW⟩
  eval_wordSample_eq n := by
    simp only [F.eval_sampleElem_eq, F.eval_sampleVec_eq n, ProbComp.eval_uniform,
      F.eval_wordRevGilboaSenderSim_eq_ring n, F.spvole.R.wordLinComb_eq, ↓reduceIte,
      encodeLayer1Out, add_comm, pmf_norm]
  valid _ _ hl1 i := by
    rcases (by simpa [ProbComp.eval_bind, ProbComp.eval_pure] using hl1 :
      ∃ _ _ _ _, _ ∧ _) with ⟨_, _, _, _, _, rfl⟩
    rfl

private noncomputable def recvMultiTreeLayer1 (F : RevSilentVOLEFamily) :
    MultiTreeLayer1 F.spvole F.code where
  Aux n := RevGilboaReceiverView (D1 F n) (TN F n) (RN F n) (List Bool)
  encAux n g := encWordRevGilboaReceiverView (F.toRevGilboa.encodeReceiverView n g)
  sample n := ProbComp.uniform (RN F n) >>= fun Δ => ProbComp.uniform (Fin (TN F n) → RN F n) >>=
    fun uB => ProbComp.uniform (Fin (TN F n) → RN F n) >>= fun wB =>
      revGilboaReceiverSim (F.ringBitDecomp n).pow2 (F.ot1Fam.simOTS n) Δ wB >>= fun g =>
        pure ⟨g, Δ, uB, fun i => wB i - uB i * Δ, wB⟩
  wordSample n := BitString.sampleList n >>= fun ΔW =>
    ((List.range (TN F n)).mapM fun _ => BitString.sampleList n) >>= fun uW =>
      ((List.range (TN F n)).mapM fun _ => BitString.sampleList n) >>= fun wW =>
        F.toRevGilboa.wordRevGilboaReceiverSim n ΔW wW >>= fun g =>
          pure ⟨encWordRevGilboaReceiverView g, ΔW, uW,
            F.spvole.R.wordLinComb false n (TN F n) wW uW ΔW, wW⟩
  eval_wordSample_eq n := by
    simp only [F.eval_sampleElem_eq, F.eval_sampleVec_eq n, ProbComp.eval_uniform,
      F.eval_wordRevGilboaReceiverSim_eq_ring n, F.spvole.R.decodeElem_encodeElem,
      F.spvole.R.wordLinComb_eq, Bool.false_eq_true, ↓reduceIte, encodeLayer1Out, pmf_norm]
  valid _ _ hl1 i := by
    rcases (by simpa [ProbComp.eval_bind, ProbComp.eval_pure] using hl1 :
      ∃ _ _ _ _, _ ∧ _) with ⟨_, _, _, _, _, rfl⟩
    ring

private theorem isEfficient_senderMultiTreeLayer1 {F : RevSilentVOLEFamily} (hF : F.IsEfficient) :
    F.senderMultiTreeLayer1.IsEfficient := by
  have := hF.spvole.toSPVOLE.ring
  have := RevGilboaVOLEFamily.isPPTOn_wordRevGilboaSenderSim (toRevGilboa_isEfficient hF)
  have : ComputableInPolyTime (fun x => encWordRevGilboaSenderView x)
      encWordRevGilboaSenderView encBits := .of_eq fun _ => rfl
  exact ⟨by realize_ppt [senderMultiTreeLayer1]⟩

private theorem isEfficient_recvMultiTreeLayer1 {F : RevSilentVOLEFamily} (hF : F.IsEfficient) :
    F.recvMultiTreeLayer1.IsEfficient := by
  have := hF.spvole.toSPVOLE.ring
  have := RevGilboaVOLEFamily.isPPTOn_wordRevGilboaReceiverSim (toRevGilboa_isEfficient hF)
  have : ComputableInPolyTime (fun x => encWordRevGilboaReceiverView x)
      encWordRevGilboaReceiverView encBits := .of_eq fun _ => rfl
  exact ⟨by realize_ppt [recvMultiTreeLayer1]⟩

private noncomputable def liftMultiTreeDist {G V T : Type} (decG : List Bool → G)
    (mk : G → List V → T) (D : ℕ → WordVOLECorr × T → ProbComp Bool)
    (n : ℕ) (p : List Bool × WordVOLECorr × List V) : ProbComp Bool :=
  D n (p.2.1, mk (decG p.1) p.2.2)

private theorem isPPTOn_liftMultiTreeDist {G V T : Type} {eG : G ↪ List Bool} {eV : V ↪ List Bool}
    {eT : T ↪ List Bool} {decG : List Bool → G} (hdec : ComputableInPolyTime decG encBits eG)
    {mk : G → List V → T} (hmk : ComputableInPolyTime (fun p : G × List V => mk p.1 p.2)
      (encProd eG (encList eV)) eT) {D : ℕ → WordVOLECorr × T → ProbComp Bool}
    (hD : IsPPTOn (encProd encUnary (encProd encWordVOLECorr eT)) encBool fun p => D p.1 p.2) :
    IsPPTOn (encProd encUnary (encProd encBits (encProd encWordVOLECorr (encList eV)))) encBool
      fun p => liftMultiTreeDist decG mk D p.1 p.2 := by
  realize_ppt [liftMultiTreeDist]

private noncomputable def senderBlockHybGame (F : RevSilentVOLEFamily)
    (D : ℕ → WordVOLECorr × WordRevSilentVOLESenderTrace → ProbComp Bool) (n k : ℕ) : Game :=
  ProbComp.eval (ProbComp.uniform (RN F n) >>= fun Δ =>
    ProbComp.uniform (Fin (TN F n) → BitString (D2 F n)) >>= fun α =>
    ProbComp.uniform (Fin (TN F n) → RN F n) >>= fun uB =>
    let γ := fun r => (F.ringBitDecomp n).bits (uB r)
    OracleComp.pi (Game.hybridFamily
      (fun r => revGilboaSendBlockReal (F.ringBitDecomp n).pow2 (F.ot1Fam.ot n) Δ (γ r))
      (fun r => revGilboaSendBlockSim (F.ringBitDecomp n).pow2 (F.ot1Fam.simOTR n) Δ (γ r)) k)
      >>= fun blocks =>
    let ch := fun r => (blocks r).chosen
    revSvToLayer1SenderDist (G2 F n) (L2 F n) (F.spvole.otFam.ot n) (HN F n) α
      (F.typedSenderDist D n)
      (⟨γ, ch, fun r => (blocks r).trOT, revGilboaComputeV ch⟩,
        ⟨fun r => toDelta (F.ringBitDecomp n).pow2 (γ r), revGilboaComputeV ch, Δ,
          fun r => (blocks r).shareW⟩))

private noncomputable def recvBlockHybGame (F : RevSilentVOLEFamily)
    (D : ℕ → WordVOLECorr × WordRevSilentVOLEReceiverTrace → ProbComp Bool) (n k : ℕ) : Game :=
  ProbComp.eval (ProbComp.uniform (RN F n) >>= fun Δ =>
    ProbComp.uniform (Fin (TN F n) → BitString (D2 F n)) >>= fun α =>
    ProbComp.uniform (Fin (TN F n) → RN F n) >>= fun uB =>
    let γ := fun r => (F.ringBitDecomp n).bits (uB r)
    OracleComp.pi (Game.hybridFamily
      (fun r => revGilboaRecvBlockReal (F.ringBitDecomp n).pow2 (F.ot1Fam.ot n) Δ (γ r))
      (fun r => revGilboaRecvBlockSim (F.ringBitDecomp n).pow2 (F.ot1Fam.simOTS n) Δ (γ r)) k)
      >>= fun blocks =>
    let rMat := fun r => (blocks r).masks
    let w := revGilboaComputeW rMat
    revSvToLayer1RecvDist (G2 F n) (L2 F n) (F.spvole.otFam.ot n) (HN F n) α (F.typedRecvDist D n)
      (⟨fun r => toDelta (F.ringBitDecomp n).pow2 (γ r), fun r => (blocks r).shareV, Δ, w⟩,
        ⟨Δ, rMat, fun r => (blocks r).trOT, w⟩))

private theorem eval_revSvLayer1OT_game_eq {Out : Type} (F : RevSilentVOLEFamily) (n : ℕ)
    (otRun : (Fin (D1 F n) → Bool → RN F n) → (Fin (D1 F n) → Bool) → ProbComp Out)
    (cont : List Bool → (Fin (D1 F n) → Bool → RN F n) → BitString (D1 F n) → Out → ProbComp Bool)
    (body : ℕ → RN F n → (Fin (TN F n) → BitString (D2 F n)) → (Fin (TN F n) → RN F n) → Game)
    (hnone : ∀ m (γ : BitString (D1 F n)) o,
      cont (encRevSVLayer1OTAux ⟨none, [], [], [], []⟩) m γ o = pure false)
    (hstep : ∀ (j : Fin (TN F n)) (Δ : RN F n) (α : Fin (TN F n) → BitString (D2 F n))
        (uB : Fin (TN F n) → RN F n),
      ((PMF.uniformOfFintype (Fin (D1 F n) → RN F n)).bind fun rj =>
        let m := otMul2BasisPairs (F.ringBitDecomp n).pow2 Δ rj
        let γj := (F.ringBitDecomp n).bits (uB j)
        ProbComp.eval (otRun m γj >>= cont (encRevSVLayer1OTAux ⟨some j.val, encE F n Δ,
          encV F n uB, List.ofFn fun i => List.ofFn (α i), encV F n rj⟩) m γj)) =
        body j.val Δ α uB) :
    (ProbComp.eval do
        let inp ← F.revSvLayer1OTSample n
        let m := F.ot1Fam.toBaseOTFamily.decodePairs n inp.m
        let γ := BitString.ofList (D1 F n) inp.choices
        let o ← otRun m γ
        cont inp.aux m γ o) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (TN F n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j =>
          (PMF.uniformOfFintype (RN F n)).bind fun Δ =>
            (PMF.uniformOfFintype (Fin (TN F n) → BitString (D2 F n))).bind fun α =>
              (PMF.uniformOfFintype (Fin (TN F n) → RN F n)).bind fun uB => body j Δ α uB := by
  simp only [revSvLayer1OTSample, ProbComp.eval_bind, PMF.bind_bind]
  peel_binds j?
  cases j? with
  | none =>
    simp only [Option.elim_none, ProbComp.eval_pure, PMF.pure_bind, hnone, PMF.bind_const]
  | some j =>
    have hj := ProbComp.lt_of_mem_support_sampleUniformInterval j?_mem
    simp only [hj, ↓reduceIte, Option.elim_some, F.eval_sampleElem_eq, F.eval_sampleVec_eq n,
      eval_sampleAlphas_eq, ProbComp.eval_uniform, pmf_norm, Function.comp_def]
    peel_binds Δ α uB
    rw [← hstep ⟨j, hj⟩ Δ α uB]
    peel_binds rj
    rw [F.spvole.R.getD_encodeVec uB ⟨j, hj⟩ [], F.wordBits_eq_ringBitDecomp,
      F.toRevGilboa.wordOtMul2BasisPairs_eq n Δ rj,
      F.ot1Fam.toBaseOTFamily.decodePairs_encodePairs n]
    simp only [BitString.ofList_ofFn, ProbComp.eval_bind]

private theorem eval_revSvLayer1OT_slot_eq {Out B : Type} (F : RevSilentVOLEFamily) (n : ℕ)
    (isIdeal : Bool)
    (otRun : (Fin (D1 F n) → Bool → RN F n) → BitString (D1 F n) → ProbComp Out)
    (cont : List Bool → (Fin (D1 F n) → Bool → RN F n) → BitString (D1 F n) → Out → ProbComp Bool)
    (tReal tSim : RN F n → (Fin (TN F n) → RN F n) → Fin (TN F n) → ProbComp B)
    (K : RN F n → (Fin (TN F n) → BitString (D2 F n)) → (Fin (TN F n) → RN F n) →
      (Fin (TN F n) → B) → ProbComp Bool)
    (hnone : ∀ m γ o, cont (encRevSVLayer1OTAux ⟨none, [], [], [], []⟩) m γ o = pure false)
    (hslot : ∀ (j : Fin (TN F n)) Δ α uB,
      ((PMF.uniformOfFintype (Fin (D1 F n) → RN F n)).bind fun rj =>
        let m := otMul2BasisPairs (F.ringBitDecomp n).pow2 Δ rj
        let γj := (F.ringBitDecomp n).bits (uB j)
        ProbComp.eval (otRun m γj >>= cont (encRevSVLayer1OTAux ⟨some j.val, encE F n Δ,
          encV F n uB, List.ofFn fun i => List.ofFn (α i), encV F n rj⟩) m γj)) =
        ProbComp.eval ((if isIdeal then tSim Δ uB j else tReal Δ uB j) >>=
          Game.piSlotDistinguisher (tReal Δ uB) (tSim Δ uB) (K Δ α uB) j)) :
    (ProbComp.eval do
        let inp ← F.revSvLayer1OTSample n
        let m := F.ot1Fam.toBaseOTFamily.decodePairs n inp.m
        let γ := BitString.ofList (D1 F n) inp.choices
        let o ← otRun m γ
        cont inp.aux m γ o) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (TN F n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j =>
          ProbComp.eval (ProbComp.uniform (RN F n) >>= fun Δ =>
            ProbComp.uniform (Fin (TN F n) → BitString (D2 F n)) >>= fun α =>
            ProbComp.uniform (Fin (TN F n) → RN F n) >>= fun uB =>
            OracleComp.pi (Game.hybridFamily (tReal Δ uB) (tSim Δ uB)
              (if isIdeal then j + 1 else j)) >>= K Δ α uB) := by
  conv_rhs => simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
  refine eval_revSvLayer1OT_game_eq F n otRun cont _ hnone fun j Δ α uB =>
    (hslot j Δ α uB).trans ?_
  cases isIdeal
  · simpa only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind] using
      Game.eval_piSlotDistinguisher_real (tReal Δ uB) (tSim Δ uB) (K Δ α uB) j
  · simpa only [↓reduceIte, ProbComp.eval_bind] using
      Game.eval_piSlotDistinguisher_ideal (tReal Δ uB) (tSim Δ uB) (K Δ α uB) j

private theorem sender_layer1_otRecv_eq (F : RevSilentVOLEFamily)
    (D : ℕ → WordVOLECorr × WordRevSilentVOLESenderTrace → ProbComp Bool) (n : ℕ)
    (isIdeal : Bool) :
    (if isIdeal then F.ot1Fam.toBaseOTFamily.sampledOTRecvIdealGame F.revSvLayer1OTSample
        (F.revSvWordToLayer1OTRecvDist D) n
      else F.ot1Fam.toBaseOTFamily.sampledOTRecvRealGame F.revSvLayer1OTSample
        (F.revSvWordToLayer1OTRecvDist D) n) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (TN F n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j =>
          F.senderBlockHybGame D n (if isIdeal then j + 1 else j) := by
  have hdec (v : Fin (D1 F n) → RN F n) :
      F.spvole.R.decodeVec n (D1 F n) (List.ofFn fun i => List.ofFn (F.spvole.R.equiv n (v i))) =
        v := F.spvole.R.decodeVec_encodeVec n (D1 F n) v
  cases isIdeal
  · refine eval_revSvLayer1OT_slot_eq F n false (F.ot1Fam.ot n).exec
      (fun a m γ res => F.revSvWordToLayer1OTRecvDist D n ⟨a, F.ot1Fam.encodePairs n m,
        List.ofFn γ, List.ofFn fun i => List.ofFn (F.spvole.R.equiv n (res.chosen i)),
        res.receiverTranscript⟩) _ _ _
      (fun _ _ _ => by simp only [revSvWordToLayer1OTRecvDist, decRevSVLayer1OTAux.decode_enc])
      fun j Δ α uB => ?_
    simp only [Bool.false_eq_true, ↓reduceIte, revSvWordToLayer1OTRecvDist,
      decRevSVLayer1OTAux.decode_enc, j.isLt, ↓reduceDIte, F.spvole.R.decodeElem_encodeElem,
      F.spvole.R.decodeVec_encodeVec, ofList_getD_alphas, hdec, revGilboaToOTRecvDist,
      revGilboaSendBlockReal, pmf_norm, ProbComp.eval_uniform]
  · refine eval_revSvLayer1OT_slot_eq F n true (fun m γ => F.ot1Fam.simOTR n γ fun i => m i (γ i))
      (fun a m γ trR => F.revSvWordToLayer1OTRecvDist D n ⟨a, F.ot1Fam.encodePairs n m,
        List.ofFn γ, List.ofFn fun i => List.ofFn (F.spvole.R.equiv n (m i (γ i))), trR⟩) _ _ _
      (fun _ _ _ => by simp only [revSvWordToLayer1OTRecvDist, decRevSVLayer1OTAux.decode_enc])
      fun j Δ α uB => ?_
    simp only [↓reduceIte, revSvWordToLayer1OTRecvDist, decRevSVLayer1OTAux.decode_enc, j.isLt,
      ↓reduceDIte, F.spvole.R.decodeElem_encodeElem, F.spvole.R.decodeVec_encodeVec,
      ofList_getD_alphas, hdec]
    exact (revGilboaSend_slot_sim_eq (F.ringBitDecomp n).pow2 (F.ot1Fam.ot n) (F.ot1Fam.simOTR n) Δ
      (fun k => (F.ringBitDecomp n).bits (uB k))
      (revSvToLayer1SenderDist (G2 F n) (L2 F n) (F.spvole.otFam.ot n) (HN F n) α
        (F.typedSenderDist D n)) j).symm

private theorem recv_layer1_otSender_eq (F : RevSilentVOLEFamily)
    (D : ℕ → WordVOLECorr × WordRevSilentVOLEReceiverTrace → ProbComp Bool) (n : ℕ)
    (isIdeal : Bool) :
    (if isIdeal then F.ot1Fam.toBaseOTFamily.sampledOTSenderIdealGame F.revSvLayer1OTSample
        (F.revSvWordToLayer1OTSenderDist D) n
      else F.ot1Fam.toBaseOTFamily.sampledOTSenderRealGame F.revSvLayer1OTSample
        (F.revSvWordToLayer1OTSenderDist D) n) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (TN F n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j =>
          F.recvBlockHybGame D n (if isIdeal then j + 1 else j) := by
  have hdec (v : Fin (D1 F n) → RN F n) :
      F.spvole.R.decodeVec n (D1 F n) (List.ofFn fun i => List.ofFn (F.spvole.R.equiv n (v i))) =
        v := F.spvole.R.decodeVec_encodeVec n (D1 F n) v
  cases isIdeal
  · refine eval_revSvLayer1OT_slot_eq F n false (F.ot1Fam.ot n).exec
      (fun a m γ res => F.revSvWordToLayer1OTSenderDist D n ⟨a, F.ot1Fam.encodePairs n m,
        List.ofFn γ, res.senderTranscript,
        List.ofFn fun i => List.ofFn (F.spvole.R.equiv n (res.chosen i))⟩) _ _ _
      (fun _ _ _ => by simp only [revSvWordToLayer1OTSenderDist, decRevSVLayer1OTAux.decode_enc])
      fun j Δ α uB => ?_
    simp only [Bool.false_eq_true, ↓reduceIte, revSvWordToLayer1OTSenderDist,
      decRevSVLayer1OTAux.decode_enc, j.isLt, ↓reduceDIte, F.spvole.R.decodeElem_encodeElem,
      F.spvole.R.decodeVec_encodeVec, ofList_getD_alphas, hdec, revGilboaToOTSenderDist,
      revGilboaRecvBlockReal, pmf_norm, ProbComp.eval_uniform]
  · refine eval_revSvLayer1OT_slot_eq F n true (fun m _ => F.ot1Fam.simOTS n m)
      (fun a m γ trS => F.revSvWordToLayer1OTSenderDist D n ⟨a, F.ot1Fam.encodePairs n m,
        List.ofFn γ, trS, List.ofFn fun i => List.ofFn (F.spvole.R.equiv n (m i (γ i)))⟩) _ _ _
      (fun _ _ _ => by simp only [revSvWordToLayer1OTSenderDist, decRevSVLayer1OTAux.decode_enc])
      fun j Δ α uB => ?_
    simp only [↓reduceIte, revSvWordToLayer1OTSenderDist, decRevSVLayer1OTAux.decode_enc, j.isLt,
      ↓reduceDIte, F.spvole.R.decodeElem_encodeElem, F.spvole.R.decodeVec_encodeVec,
      ofList_getD_alphas, hdec]
    exact (revGilboaRecv_slot_sim_eq (F.ringBitDecomp n).pow2 (F.ot1Fam.ot n) (F.ot1Fam.simOTS n) Δ
      (fun k => (F.ringBitDecomp n).bits (uB k))
      (revSvToLayer1RecvDist (G2 F n) (L2 F n) (F.spvole.otFam.ot n) (HN F n) α
        (F.typedRecvDist D n)) j).symm

private theorem senderBlockHyb_endpoints (F : RevSilentVOLEFamily)
    (D : ℕ → WordVOLECorr × WordRevSilentVOLESenderTrace → ProbComp Bool) (n : ℕ) :
    (ProbComp.eval ((F.realization n).exec >>= fun o => F.typedSenderDist D n
        (o.corr, o.senderTranscript))) = F.senderBlockHybGame D n 0 ∧
    F.senderBlockHybGame D n (TN F n) = ProbComp.eval (ProbComp.uniform (RN F n) >>= fun Δ =>
      ProbComp.uniform (Fin (TN F n) → BitString (D2 F n)) >>= fun α =>
      ProbComp.uniform (Fin (TN F n) → RN F n) >>= fun uB =>
      ProbComp.uniform (Fin (TN F n) → RN F n) >>= fun vB =>
      revGilboaSenderSim (F.ot1Fam.simOTR n) (fun j => (F.ringBitDecomp n).bits (uB j)) vB >>=
        fun gS => revSvToLayer1SenderDist (G2 F n) (L2 F n) (F.spvole.otFam.ot n) (HN F n) α
          (F.typedSenderDist D n) (gS, voleSample
            (fun j => toDelta (F.ringBitDecomp n).pow2 ((F.ringBitDecomp n).bits (uB j))) vB Δ)) :=
  ⟨by
    unfold realization
    rw [revSilentVole_fsSender_eval_real_eq]
    simp only [senderBlockHybGame, Game.hybridFamily_zero, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    peel_binds Δ α uB
    simpa only [ProbComp.eval_bind] using
      revGilboaSend_eval_real_eq (F.ringBitDecomp n).pow2 (F.ot1Fam.ot n) Δ _ _,
   by
    simp only [senderBlockHybGame, Game.hybridFamily_self, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    peel_binds Δ α uB
    simpa only [ProbComp.eval_bind, ProbComp.eval_uniform] using
      (revGilboaSend_eval_sim_eq (F.ringBitDecomp n).pow2 (F.ot1Fam.simOTR n) Δ _ _).symm⟩

/-- Uniform strict-PPT semi-honest `F_sVOLE` corrupted VOLE-Sender indistinguishability for
3-layer Reverse-Gilboa Silent-VOLE over any exact-width dyadic finite commutative ring family
(`F.spvole.R.bitLen n = n`, with polynomially bounded `2 ^ F.spvole.d n` and no `CharP _ 2`
restriction): given the novel PPT-sampled-input Base-OT assumptions
`F.ot1Fam.toBaseOTFamily.SampledOTRecvInd` and `F.spvole.otFam.toBaseOTFamily.SampledOTRecvInd`
(under semi-honest declared-transcript / declared-state `BaseOTScheme` semantics; `uBase`'s
sampling coins are not part of the sender trace, only the sampled `uBase`) and standard
`PseudorandomGenerator F.spvole.generator F.spvole.genLen`, every uniform strict-PPT `D` has
negligible `fsVoleCorruptSenderAdvantage` against `F.fsSenderSim`, with zero PRG1, dual-LPN, or
`|F|⁻¹` loss. -/
theorem negligible_fsVoleCorruptSender_of_sampledOTRecvInd_prg
    {F : RevSilentVOLEFamily} (hF : F.IsEfficient)
    (hOT1 : F.ot1Fam.toBaseOTFamily.SampledOTRecvInd)
    (hOT2 : F.spvole.otFam.toBaseOTFamily.SampledOTRecvInd)
    (hPRG2 : PseudorandomGenerator F.spvole.generator F.spvole.genLen)
    {D : ℕ → WordVOLECorr × WordRevSilentVOLESenderTrace → ProbComp Bool}
    (hD : IsPPTOn encRevSilentVOLESenderInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      fsVoleCorruptSenderAdvantage (F.realization n) (F.fsSenderSim n) (F.typedSenderDist D n) := by
  let dOT := F.revSvWordToLayer1OTRecvDist D
  have _ := hF.code.blocks.polynomiallyBounded
  have _ := hOT1 F.revSvLayer1OTSample (isPPTOn_revSvLayer1OTSample hF) dOT
    (isPPTOn_revSvWordToLayer1OTRecvDist hF hD)
  have _ : Negligible fun n => Game.advantage (F.senderBlockHybGame D n (TN F n))
      (ProbComp.eval (fsVoleCorruptSenderIdeal _ (F.fsSenderSim n) >>= F.typedSenderDist D n)) := by
    convert ExecSPVOLEFamily.multiTree_spvole_corruptSender_negligible_of_sampledOTRecvInd_prg
      hF.spvole hF.code F.senderMultiTreeLayer1 (isEfficient_senderMultiTreeLayer1 hF) hOT2 hPRG2
      (isPPTOn_liftMultiTreeDist (mk := WordRevSilentVOLESenderTrace.mk)
        decWordRevGilboaSenderView.computableInPolyTime (by polytime) hD) using 2 with n
    rw [(F.senderBlockHyb_endpoints D n).2, fsSenderSim, revSilentVole_fsSender_eval_hyb1_eq,
      ← revSilentVole_fsSender_eval_ideal_eq]
    congr 1 <;>
    · simp only [senderMultiTreeLayer1, liftMultiTreeDist, decWordRevGilboaSenderView.decode_enc,
        typedSenderDist, encodeSenderTrace, pmf_norm, ProbComp.eval_uniform]
      pmf_swap
  have hle (n : ℕ) : fsVoleCorruptSenderAdvantage (F.realization n) (F.fsSenderSim n)
      (F.typedSenderDist D n) ≤
      (TN F n : ℝ≥0) * Game.advantage
        (F.ot1Fam.toBaseOTFamily.sampledOTRecvRealGame F.revSvLayer1OTSample dOT n)
        (F.ot1Fam.toBaseOTFamily.sampledOTRecvIdealGame F.revSvLayer1OTSample dOT n) +
      ((2 : ℝ≥0) ^ n)⁻¹ +
      Game.advantage (F.senderBlockHybGame D n (TN F n))
        (ProbComp.eval (fsVoleCorruptSenderIdeal _ (F.fsSenderSim n) >>=
          F.typedSenderDist D n)) := by
    unfold fsVoleCorruptSenderAdvantage
    rw [(F.senderBlockHyb_endpoints D n).1]
    have hR := sender_layer1_otRecv_eq F D n false
    have hI := sender_layer1_otRecv_eq F D n true
    simp only [Bool.false_eq_true, ↓reduceIte] at hR hI
    exact (Game.advantage_triangle _ (F.senderBlockHybGame D n (TN F n)) _).trans (add_le_add
      (by simpa only [dOT, hR, hI] using
        Game.advantage_hybrid_interval_le (TN F n) n (F.senderBlockHybGame D n)) le_rfl)
  negligible using hle

private theorem recvBlockHyb_endpoints (F : RevSilentVOLEFamily)
    (D : ℕ → WordVOLECorr × WordRevSilentVOLEReceiverTrace → ProbComp Bool) (n : ℕ) :
    (ProbComp.eval ((F.realization n).exec >>= fun o => F.typedRecvDist D n
        (o.corr, o.receiverTranscript))) = F.recvBlockHybGame D n 0 ∧
    F.recvBlockHybGame D n (TN F n) = (PMF.uniformOfFintype (RN F n)).bind fun Δ =>
      ProbComp.eval (ProbComp.uniform (Fin (TN F n) → BitString (D2 F n)) >>= fun α =>
        ProbComp.uniform (Fin (TN F n) → RN F n) >>= fun uB =>
        ProbComp.uniform (Fin (TN F n) → RN F n) >>= fun wB =>
        revGilboaReceiverSim (F.ringBitDecomp n).pow2 (F.ot1Fam.simOTS n) Δ wB >>= fun gR =>
        let u := fun j => toDelta (F.ringBitDecomp n).pow2 ((F.ringBitDecomp n).bits (uB j))
        revSvToLayer1RecvDist (G2 F n) (L2 F n) (F.spvole.otFam.ot n) (HN F n) α
          (F.typedRecvDist D n) (⟨u, fun j => wB j - u j * Δ, Δ, wB⟩, gR)) :=
  ⟨by
    unfold realization
    rw [revSilentVole_fsRecv_eval_real_eq]
    simp only [recvBlockHybGame, Game.hybridFamily_zero, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    peel_binds Δ α uB
    simpa only [ProbComp.eval_bind] using
      revGilboaRecv_eval_real_eq (F.ringBitDecomp n).pow2 (F.ot1Fam.ot n) Δ _ _,
   by
    simp only [recvBlockHybGame, Game.hybridFamily_self, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    peel_binds Δ α uB
    simpa only [ProbComp.eval_bind, ProbComp.eval_uniform] using
      (revGilboaRecv_eval_sim_eq (F.ringBitDecomp n).pow2 (F.ot1Fam.simOTS n) Δ _ _).symm⟩

/-- Uniform strict-PPT semi-honest `F_sVOLE` corrupted VOLE-Receiver indistinguishability for
3-layer Reverse-Gilboa Silent-VOLE over any exact-width dyadic finite commutative ring family
(`F.spvole.R.bitLen n = n`, with polynomially bounded `2 ^ F.spvole.d n`, eventual block depth
alignment `hdepth : ∀ᶠ n in Filter.atTop, F.code.blockDepth n = F.spvole.d n`, and no
`CharP _ 2` or `Δ ≠ 0` restriction): given the novel PPT-sampled-input Base-OT assumptions
`F.ot1Fam.toBaseOTFamily.SampledOTSenderInd` and
`F.spvole.otFam.toBaseOTFamily.SampledOTSenderInd` (under semi-honest declared-transcript /
declared-state `BaseOTScheme` semantics) and standard `F.code.RingDualLPN`, every uniform
strict-PPT `D` has negligible `fsVoleCorruptReceiverAdvantage` against `F.fsReceiverSim`, with
zero PRG1, PRG2, or `|F|⁻¹` loss. -/
theorem negligible_fsVoleCorruptRecv_of_sampledOTSenderInd_lpn
    {F : RevSilentVOLEFamily} (hF : F.IsEfficient)
    (hdepth : ∀ᶠ n in Filter.atTop, F.code.blockDepth n = F.spvole.d n)
    (hOT1 : F.ot1Fam.toBaseOTFamily.SampledOTSenderInd)
    (hOT2 : F.spvole.otFam.toBaseOTFamily.SampledOTSenderInd)
    (hLPN : F.code.RingDualLPN)
    {D : ℕ → WordVOLECorr × WordRevSilentVOLEReceiverTrace → ProbComp Bool}
    (hD : IsPPTOn encRevSilentVOLERecvInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      fsVoleCorruptReceiverAdvantage (F.realization n) (F.fsReceiverSim n)
        (F.typedRecvDist D n) := by
  let dOT := F.revSvWordToLayer1OTSenderDist D
  let red := F.revSvWordToRingDualLPNDist D
  let g2 (n : ℕ) : Game := (PMF.uniformOfFintype (RN F n)).bind fun Δ =>
    ringDualLPNReal (HN F n) (ProbComp.uniform (Fin (TN F n) → RN F n))
      (revSvToRingDualLPNDist (F.ringBitDecomp n) (F.ot1Fam.simOTS n) (G2 F n) (L2 F n)
        (F.spvole.otFam.simOTS n) (HN F n) (F.typedRecvDist D n) Δ)
  have _ := hF.code.blocks.polynomiallyBounded
  have _ := hOT1 F.revSvLayer1OTSample (isPPTOn_revSvLayer1OTSample hF) dOT
    (isPPTOn_revSvWordToLayer1OTSenderDist hF hD)
  have _ := hLPN red (isPPTOn_revSvWordToRingDualLPNDist hF hD)
  have _ : Negligible fun n => Game.advantage (F.recvBlockHybGame D n (TN F n)) (g2 n) := by
    convert ExecSPVOLEFamily.multiTree_spvole_corruptReceiver_negligible_of_sampledOTSenderInd
      hF.spvole hF.code F.recvMultiTreeLayer1 (isEfficient_recvMultiTreeLayer1 hF) hOT2
      (isPPTOn_liftMultiTreeDist (mk := WordRevSilentVOLEReceiverTrace.mk)
        decWordRevGilboaReceiverView.computableInPolyTime (by polytime) hD) using 2 with n
    simp only [(F.recvBlockHyb_endpoints D n).2, g2, ringDualLPNReal,
      revSilentVole_fsRecv_eval_hyb1_eq, ← revSilentVole_fsRecv_eval_hyb2_eq]
    congr 1 <;>
    · simp only [recvMultiTreeLayer1, liftMultiTreeDist, decWordRevGilboaReceiverView.decode_enc,
        typedRecvDist, encodeReceiverTrace, pmf_norm, ProbComp.eval_uniform]
      pmf_swap
  have hle : ∀ᶠ n in Filter.atTop,
      fsVoleCorruptReceiverAdvantage (F.realization n) (F.fsReceiverSim n) (F.typedRecvDist D n) ≤
        (TN F n : ℝ≥0) * Game.advantage
          (F.ot1Fam.toBaseOTFamily.sampledOTSenderRealGame F.revSvLayer1OTSample dOT n)
          (F.ot1Fam.toBaseOTFamily.sampledOTSenderIdealGame F.revSvLayer1OTSample dOT n) +
        ((2 : ℝ≥0) ^ n)⁻¹ +
        Game.advantage (F.recvBlockHybGame D n (TN F n)) (g2 n) +
        Game.advantage (F.code.ringDualLPNRealGame red n) (F.code.ringDualLPNIdealGame red n) :=
    hdepth.mono fun n hdn => by
      unfold fsVoleCorruptReceiverAdvantage fsReceiverSim
      rw [(F.recvBlockHyb_endpoints D n).1, revSilentVole_fsRecv_eval_ideal_eq]
      have hR := recv_layer1_otSender_eq F D n false
      have hI := recv_layer1_otSender_eq F D n true
      simp only [Bool.false_eq_true, ↓reduceIte] at hR hI
      have h1 := Game.advantage_hybrid_interval_le (TN F n) n (F.recvBlockHybGame D n)
      rw [← hR, ← hI] at h1
      game_trans [F.recvBlockHybGame D n (TN F n), g2 n] using [h1, le_rfl, le_rfl]
      refine add_le_add le_rfl (le_of_eq ?_)
      rw [← F.code.ringDualLPN_bridge_advantage_of_eq red n (D2 F n) hdn]
      congr 1 <;>
      · simp only [g2, red, ringDualLPNReal, ringDualLPNIdeal, revSvWordToRingDualLPNDist,
          F.spvole.R.decodeVec_encodeVec, pmf_norm, ProbComp.eval_uniform]
        pmf_swap
  negligible eventually hle

/-! ## 5. Growing-Parameter Non-Vacuity Witness -/

section Witness

private def witnessTrailingZeroDecomp : UniformBitDecomp (bitVecRingFamilyOf id) where
  d n := n + 1
  bd n :=
    { pow2 := fun i => if h : i.val < n then Pi.single ⟨i.val, h⟩ (1 : ZMod 2) else 0
      bits := fun x i =>
        if h : i.val < n then (bitVecRingFamilyOf id).equiv n x ⟨i.val, h⟩ else false
      sum_bits := fun x => by
        simp only [toDelta, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.isLt, ↓reduceDIte,
          Fin.val_last, lt_self_iff_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact (bitVecBitDecomp.bd n).sum_bits x }
  wordPow2 n := BitString.listSingles n ++ [List.replicate n false]
  wordBits n w := BitString.listRow n 0 w ++ [false]
  wordPow2_eq n := by
    rw [BitRingFamily.encodeVec, List.ofFn_succ']
    simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
      List.concat_eq_append]
    refine congrArg₂ (· ++ ·) (bitVecRingFamilyOf_encodeVec_single id n).symm ?_
    simp only [BitRingFamily.encodeElem, bitVecRingFamilyOf]
    exact congrArg (fun x => [x]) (List.ofFn_const n false).symm
  wordBits_eq n x := by
    rw [List.ofFn_succ']
    simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
      List.concat_eq_append]
    exact congrArg (· ++ [false]) (bitVecBitDecomp.wordBits_eq n x)

private theorem witnessTrailingZeroDecomp_isEfficient : witnessTrailingZeroDecomp.IsEfficient := by
  refine ⟨?_, ?_, ?_⟩
  all_goals realize_ppt [witnessTrailingZeroDecomp]
private noncomputable abbrev witnessIdealOT (d : ℕ → ℕ) {Msg : ℕ → Type} {len : ℕ → ℕ}
    {msgEquiv : ∀ n, Msg n ≃ BitString (len n)} : BaseOTFamily Msg len msgEquiv :=
  { d := d, ot := fun n => idealBaseOTScheme (d n) ([] : List Bool) []
    simOTS := fun _ _ => pure [], simOTR := fun _ _ _ => pure []
    wordSimOTS := fun _ _ => pure [], wordSimOTR := fun _ _ _ => pure []
    eval_wordSimOTS_eq := fun _ _ => rfl, eval_wordSimOTR_eq := fun _ _ _ => rfl }
private def witnessRevSVCode : RegularRingCode (bitVecRingFamilyOf id) :=
  ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun n _ _ => [List.replicate n true]⟩
private noncomputable def witnessRevSVFam (g : List Bool → List Bool) (len : ℕ → ℕ)
    (hl : ∀ s, (g s).length = len s.length) (hd : ∀ n, 2 * n ≤ len n) : RevSilentVOLEFamily where
  spvole :=
    { R := bitVecRingFamilyOf id, hbitLen := fun _ => rfl, generator := g, genLen := len
      hgenLen := hl, hdouble := hd
      otFam := ⟨witnessIdealOT (fun _ => 1),
        fun _ ws bs => pure ⟨[],
          [let p := ws.getD 0 ⟨[], []⟩; if bs.getD 0 false then p.m1 else p.m0], []⟩,
        fun _ m γ => by
          simp only [witnessIdealOT, idealBaseOTScheme, ProbComp.eval_pure, PMF.pure_map,
            List.ofFn_succ, List.ofFn_zero, List.getD_eq_getElem?_getD,
            List.getElem?_cons_zero, Option.getD_some, Equiv.refl_apply]
          cases γ 0 <;> rfl⟩ }
  ot1Fam :=
    ⟨witnessIdealOT (· + 1),
      fun n ws bs => pure ⟨[], (List.range (n + 1)).map fun i =>
        let p := ws.getD i ⟨[], []⟩; if bs.getD i false then p.m1 else p.m0, []⟩,
      fun n m γ => by
        simp only [witnessIdealOT, idealBaseOTScheme, ProbComp.eval_pure, PMF.pure_map]
        refine congrArg PMF.pure (WordBaseOTExecResult.ext rfl (List.ext_getElem (by simp)
          fun i hi _ => ?_) rfl)
        simp only [List.length_map, List.length_range] at hi
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
          List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
        cases γ ⟨i, hi⟩ <;> rfl⟩
  code := witnessRevSVCode
  decomp := witnessTrailingZeroDecomp
  hdecompD _ := rfl
private theorem witnessRevSVFam_isEfficient {g : List Bool → List Bool} {len : ℕ → ℕ}
    (hgl : ∀ s, (g s).length = len s.length) (hd : ∀ n, 2 * n ≤ len n)
    (hg : ComputableInPolyTime g encBits encBits) :
    (witnessRevSVFam g len hgl hd).IsEfficient := by
  have hR := bitVecRingFamilyOf_isEfficient (len := id) (by polytime)
  refine ⟨⟨⟨hR, PolynomiallyBounded.const 2, hg, ⟨?_, by polytime, ?_, ?_⟩⟩, ?_⟩,
    ⟨⟨?_, hR.bitLen, ?_, ?_⟩, ?_⟩,
    ⟨hR, ?_, ?_, ?_, ?_, PolynomiallyBounded.const 2⟩, witnessTrailingZeroDecomp_isEfficient⟩
  all_goals realize_ppt [witnessRevSVFam, witnessIdealOT, witnessRevSVCode]
private theorem witnessRevSVCode_ringDualLPN : witnessRevSVCode.RingDualLPN := fun D _ => by
  have h0 (n : ℕ) : Game.advantage (witnessRevSVCode.ringDualLPNRealGame D n)
      (witnessRevSVCode.ringDualLPNIdealGame D n) = 0 := by
    rw [← witnessRevSVCode.ringDualLPN_bridge_advantage D n]
    have h1 : (bitVecRingFamilyOf id).decodeElem n (List.replicate n true) = 1 := funext fun j => by
      change BitString.bitEquiv.symm ((List.replicate n true).getD j.val false) = 1
      simp [List.getD_eq_getElem?_getD]
    have hmul (α : Fin (witnessRevSVCode.blocks n) → BitString (witnessRevSVCode.blockDepth n))
        (u : Fin (witnessRevSVCode.blocks n) → (bitVecRingFamilyOf id).Carrier n) :
        witnessRevSVCode.parityCheckMatrix n *ᵥ regularSparseVec α u = u := funext fun i => by
      have hmat (j) : witnessRevSVCode.parityCheckMatrix n i j = 1 := by
        fin_cases i
        simpa [RegularRingCode.parityCheckMatrix, RegularRingCode.parityCheckMatrixAt,
          witnessRevSVCode] using h1
      simp only [Matrix.mulVec, dotProduct, hmat, one_mul, regularSparseVec, packBlocks]
      rw [← Equiv.sum_comp (blockIndexEquiv _ _), Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Fintype.sum_eq_single i fun j hj => absurd (Subsingleton.elim (α := Fin 1) j i) hj
    simp only [ringDualLPNReal, ringDualLPNIdeal, pmf_norm, ProbComp.eval_uniform, hmul,
      PMF.bind_const]
    exact Game.advantage_self _
  simp [h0]

/-- Growing-parameter non-vacuity witness on `bitVecRingFamilyOf id` with `dDelta n = n + 1`
(trailing `0` basis element, certifying `NeZero (ot1Fam.d 0)` and `d ≠ bitLen`) and
`idealBaseOTScheme`, exercising PPT distinguishers, both word simulators, and both headlines. -/
private example :
    let dS := fun (_ : ℕ) (p : WordVOLECorr × WordRevSilentVOLESenderTrace) =>
      pure ((p.1.u.getD 0 []).getD 0 false ^^ (p.2.revGilboa.v.getD 0 []).getD 0 false)
    let dR := fun (_ : ℕ) (p : WordVOLECorr × WordRevSilentVOLEReceiverTrace) =>
      pure ((p.1.w.getD 0 []).getD 0 false ^^ (p.2.revGilboa.w.getD 0 []).getD 0 false)
    let F0 := witnessRevSVFam (fun s => s ++ s) (fun n => 2 * n)
      (fun s => by simp [two_mul]) (fun _ => le_rfl)
    IsPPTOn encRevSilentVOLESenderInput encBool (fun p => dS p.1 p.2) ∧
    IsPPTOn encRevSilentVOLERecvInput encBool (fun p => dR p.1 p.2) ∧
    IsPPTOn encUnary encWordRevSilentVOLESenderSimOut F0.wordRevSilentVoleFsSenderSim ∧
    IsPPTOn (encProd encUnary encBits)
      (encProd (encList encBits) encWordRevSilentVOLEReceiverTrace)
      (fun p => F0.wordRevSilentVoleFsReceiverSim p.1 p.2) ∧
    (∀ (g : List Bool → List Bool) (len : ℕ → ℕ) (hPRG : PseudorandomGenerator g len)
        (hd : ∀ n, 2 * n ≤ len n), let F := witnessRevSVFam g len hPRG.length_eq hd
      ∀ D, IsPPTOn encRevSilentVOLESenderInput encBool (fun p => D p.1 p.2) → Negligible fun n =>
        fsVoleCorruptSenderAdvantage (F.realization n) (F.fsSenderSim n)
          (F.typedSenderDist D n)) ∧
    (∀ D, IsPPTOn encRevSilentVOLERecvInput encBool (fun p => D p.1 p.2) → Negligible fun n =>
      fsVoleCorruptReceiverAdvantage (F0.realization n) (F0.fsReceiverSim n)
        (F0.typedRecvDist D n)) := by
  intro dS dR F0
  have hF0 : F0.IsEfficient := witnessRevSVFam_isEfficient _ _ (by polytime)
  have hS {M L E} (d) : (@witnessIdealOT d M L E).SampledOTSenderInd :=
    BaseOTFamily.sampledOTSenderInd_of_ideal _ _ _ (fun _ => rfl) fun _ _ => rfl
  have hR {M L E} (d) : (@witnessIdealOT d M L E).SampledOTRecvInd :=
    BaseOTFamily.sampledOTRecvInd_of_ideal _ _ _ (fun _ => rfl) fun _ _ _ => rfl
  refine ⟨by realize_ppt [dS], by realize_ppt [dR], isPPTOn_wordRevSilentVoleFsSenderSim hF0,
    isPPTOn_wordRevSilentVoleFsReceiverSim hF0, fun g len hPRG hd D hD =>
      negligible_fsVoleCorruptSender_of_sampledOTRecvInd_prg
        (witnessRevSVFam_isEfficient hPRG.length_eq hd hPRG.polyTime) (hR _) (hR _) hPRG hD,
    fun D hD => negligible_fsVoleCorruptRecv_of_sampledOTSenderInd_lpn hF0
      (Filter.Eventually.of_forall fun _ => rfl) (hS _) (hS _) witnessRevSVCode_ringDualLPN hD⟩

end Witness

end RevSilentVOLEFamily

end Cslib.Crypto.Protocols.VOLE
