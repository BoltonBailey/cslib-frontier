/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Protocols.OT.BaseOT.Sampled
public import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE.UniformForward
public import CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE
public import CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.UniformBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Game.HybridInterval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Protocols.VOLE.SPVOLE.Uniform
import CslibFrontier.Crypto.Protocols.VOLE.SilentVOLE.MultiTree
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Uniform Strict-PPT Asymptotic `F_sVOLE` Security for 3-Layer Forward Silent-VOLE

Lifts `CslibFrontier/Crypto/Protocols/VOLE/SilentVOLE.lean` to uniform asymptotic families
(`SilentVOLEFamily`) over exact-width characteristic-2 dyadic commutative ring families
(`F.spvole.R.bitLen (n + 1) = n + 1`, with polynomially bounded `2 ^ F.spvole.d (n + 1)`), reusing
`GilboaVOLEFamily`, `ExecSPVOLEFamily`, `RegularRingCode`, `UniformBitDecomp`, and
`CslibFrontier/Crypto/Protocols/VOLE/SilentVOLE/MultiTree.lean`.

Both asymptotic `F_sVOLE` security headlines operate under semi-honest declared-transcript /
declared-state `BaseOTScheme` semantics and rely on the novel PPT-sampled-input Base-OT
assumptions `BaseOTFamily.SampledOTSenderInd` and `BaseOTFamily.SampledOTRecvInd` alongside the
standard word-realized PRG (`GilboaVOLEFamily.WordPRGSecure`), length-doubling PRG
(`PseudorandomGenerator`), and regular-noise ring dual-LPN (`RegularRingCode.RingDualLPN`)
assumptions.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.WordSilentVOLESenderTrace`, `WordSilentVOLEReceiverTrace`,
  `SVLayer1OTAux`, `encWordSilentVOLESenderTrace`, `encWordSilentVOLEReceiverTrace`,
  `encSVLayer1OTAux`, `decSVLayer1OTAux`, `encSilentVOLESenderInput`, `encSilentVOLERecvInput`:
  word records, framed encodings, and total polynomial-time auxiliary decoder.
* `Cslib.Crypto.Protocols.VOLE.SilentVOLEFamily`, `SilentVOLEFamily.IsEfficient`,
  `SilentVOLEFamily.realization`, `SilentVOLEFamily.fsSenderSim`,
  `SilentVOLEFamily.fsReceiverSim`, `SilentVOLEFamily.wordSilentVoleFsSenderSim`,
  `SilentVOLEFamily.wordSilentVoleFsReceiverSim`, `SilentVOLEFamily.svWordToLayer1OTSenderDist`,
  `SilentVOLEFamily.svWordToLayer1OTRecvDist`, `SilentVOLEFamily.svWordToLayer1PRG1Dist`,
  `SilentVOLEFamily.svWordToRingDualLPNDist`: family, word simulators, and uniform reductions.

## Main results

* `SilentVOLEFamily.eval_wordSilentVoleFsSenderSim_eq`, `eval_wordSilentVoleFsReceiverSim_eq`,
  `isPPTOn_wordSilentVoleFsSenderSim`, `isPPTOn_wordSilentVoleFsReceiverSim`: agreement and
  strict-PPT certificates for both `F_sVOLE` word simulators.
* `SilentVOLEFamily.isPPTOn_svWordToLayer1OTSenderDist`, `isPPTOn_svWordToLayer1OTRecvDist`,
  `isPPTOn_svWordToLayer1PRG1Dist`, `isPPTOn_svWordToRingDualLPNDist`: strict-PPT certificates for
  all Layer-1/3 reductions.
* `SilentVOLEFamily.negligible_fsVoleCorruptSender_of_sampledOTSenderInd_sampledOTRecvInd_prg`,
  `SilentVOLEFamily.negligible_fsVoleCorruptRecv_of_sampledOTRecvInd_sampledOTSenderInd_prg_lpn`:
  uniform strict-PPT asymptotic `F_sVOLE` security headlines for 3-layer Forward Silent-VOLE.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019].
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019].
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.OT Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal Matrix NNReal

/-! ## 1. Word-Level Records and Framed Encodings -/

/-- Word-encoded corrupted VOLE-Sender trace for 3-layer Forward Silent-VOLE. -/
@[ext] structure WordSilentVOLESenderTrace where
  /-- Layer-1 Forward-Gilboa VOLE-Sender view. -/
  gilboa : WordGilboaSenderView
  /-- Layer-2 `t`-tree SPVOLE VOLE-Sender views. -/
  spvole : List WordSPVOLESenderView
  deriving DecidableEq

/-- Word-encoded corrupted VOLE-Receiver trace for 3-layer Forward Silent-VOLE. -/
@[ext] structure WordSilentVOLEReceiverTrace where
  /-- Layer-1 Forward-Gilboa VOLE-Receiver view. -/
  gilboa : WordGilboaReceiverView
  /-- Layer-2 `t`-tree SPVOLE VOLE-Receiver views. -/
  spvole : List WordSPVOLEReceiverView
  deriving DecidableEq

/-- Auxiliary state packed inside `WordSampledOTInput.aux` for Layer-1 Base-OT reductions. -/
@[ext] structure SVLayer1OTAux where
  /-- Canonical word encoding of the sampled global key `Δ`. -/
  delta : List Bool
  /-- Sampled `t` Layer-2 punctured indices `α`. -/
  alphas : List (List Bool)
  /-- Sampled `t` Layer-1 base weights `uBase`. -/
  uBase : List (List Bool)
  deriving DecidableEq

/-- Framed encoding of `WordSilentVOLESenderTrace` (`gilboa` framed, `spvole` trailing). -/
enc_structure encWordSilentVOLESenderTrace : WordSilentVOLESenderTrace where
  gilboa : encWordGilboaSenderView, spvole : (encList encWordSPVOLESenderView)

/-- Framed encoding of `WordSilentVOLEReceiverTrace` (`gilboa` framed, `spvole` trailing). -/
enc_structure encWordSilentVOLEReceiverTrace : WordSilentVOLEReceiverTrace where
  gilboa : encWordGilboaReceiverView, spvole : (encList encWordSPVOLEReceiverView)

/-- Framed encoding and total polynomial-time decoder for `SVLayer1OTAux` in field order `delta,
alphas, uBase`: `delta` (`Decoder.bits`) and `alphas` (`Decoder.list Decoder.bits`) are
length-framed via nested `encProd`, and `uBase` (`Decoder.list Decoder.bits`) is trailing. -/
dec_structure encSVLayer1OTAux decSVLayer1OTAux : SVLayer1OTAux where
  delta : Decoder.bits, alphas : (Decoder.list Decoder.bits), uBase : (Decoder.list Decoder.bits)

/-- Framed encoding of `(1ⁿ, (corr, trace))` (`n` unary and `corr` framed, `trace` trailing). -/
abbrev encSilentVOLESenderInput : ℕ × (WordVOLECorr × WordSilentVOLESenderTrace) ↪ List Bool :=
  encProd encUnary (encProd encWordVOLECorr encWordSilentVOLESenderTrace)

/-- Framed encoding of `(1ⁿ, (corr, trace))` (`n` unary and `corr` framed, `trace` trailing). -/
abbrev encSilentVOLERecvInput : ℕ × (WordVOLECorr × WordSilentVOLEReceiverTrace) ↪ List Bool :=
  encProd encUnary (encProd encWordVOLECorr encWordSilentVOLEReceiverTrace)

/-! ## 2. Uniform `SilentVOLEFamily`, Simulators, and Reductions -/

/-- Uniform asymptotic 3-layer Forward Silent-VOLE family pairing a characteristic-2 Layer-1
`GilboaVOLEFamily` at `n` with an exact-width Layer-2 `ExecSPVOLEFamily`, Layer-3
`RegularRingCode`, and `UniformBitDecomp` at `n + 1` via an encoding-preserving `ringIso`. -/
structure SilentVOLEFamily where
  /-- Layer-1 characteristic-2 Forward-Gilboa Base-VOLE family (indexed at `n`). -/
  gilboa : GilboaVOLEFamily
  /-- Layer-2 exact-width executable interactive SPVOLE family (indexed at `n + 1`). -/
  spvole : ExecSPVOLEFamily
  /-- Layer-3 regular parity-check code over `spvole.R` (indexed at `n + 1`). -/
  code : RegularRingCode spvole.R
  /-- Encoding-preserving ring isomorphism aligning Layer 1 at `n` with Layer 2/3 at `n + 1`. -/
  ringIso : ∀ n, gilboa.R.Carrier n ≃+* spvole.R.Carrier (n + 1)
  /-- Canonical bit encodings agree across `ringIso`. -/
  hEnc : ∀ n (x : gilboa.R.Carrier n),
    spvole.R.encodeElem (n + 1) (ringIso n x) = gilboa.R.encodeElem n x
  /-- Uniform additive bit decomposition on `spvole.R`. -/
  decomp : UniformBitDecomp spvole.R
  /-- Layer-1 OT batch size matches the bit-decomposition width at `n + 1`. -/
  hdecompD : ∀ n, gilboa.otFam.d n = decomp.d (n + 1)
  /-- Layer-1 basis elements align with `decomp.bd (n + 1)` across `ringIso`. -/
  hpow2 : ∀ n (i : Fin (gilboa.otFam.d n)),
    ringIso n (gilboa.pow2 n i) = (decomp.bd (n + 1)).pow2 (i.cast (hdecompD n))
  /-- Layer-1 VOLE length matches the number of Layer-3 regular blocks at `n + 1`. -/
  hblocks : ∀ n, gilboa.t n = code.blocks (n + 1)

namespace SilentVOLEFamily

/-- Uniform strict-PPT efficiency bundle for a `SilentVOLEFamily`. -/
structure IsEfficient (F : SilentVOLEFamily) : Prop where
  /-- Layer-1 Forward-Gilboa family is uniform strict-PPT. -/
  gilboa : F.gilboa.IsEfficient
  /-- Layer-2 executable SPVOLE family is uniform strict-PPT. -/
  spvole : F.spvole.IsEfficient
  /-- Layer-3 regular ring code is polynomial-time. -/
  code : F.code.IsEfficient
  /-- Bit decomposition is polynomial-time. -/
  decomp : F.decomp.IsEfficient

/-- Characteristic-2 instance on `F.spvole.R.Carrier (n + 1)` transported along `F.ringIso n`. -/
instance instCharTwoSpvole (F : SilentVOLEFamily) (n : ℕ) :
    CharP (F.spvole.R.Carrier (n + 1)) 2 :=
  ⟨fun k => by
    rw [← (F.ringIso n).symm.injective.eq_iff, map_natCast, map_zero,
      CharP.cast_eq_zero_iff (F.gilboa.R.Carrier n) 2]⟩

/-- `DecidableEq` instance on `F.spvole.R.Carrier (n + 1)`. -/
instance instDecEqSpvole (F : SilentVOLEFamily) (n : ℕ) :
    DecidableEq (F.spvole.R.Carrier (n + 1)) := (F.spvole.R.equiv (n + 1)).decidableEq

/-- Corrupted VOLE-Sender trace type for `F` at security parameter `n`. -/
abbrev SenderTrace (F : SilentVOLEFamily) (n : ℕ) : Type :=
  SilentVOLESenderTrace (F.gilboa.otFam.d n) (F.spvole.d (n + 1)) (F.code.blocks (n + 1))
    (n + 1) (F.spvole.R.Carrier (n + 1)) (F.gilboa.Seed n) (List Bool) (List Bool)

/-- Corrupted VOLE-Receiver trace type for `F` at security parameter `n`. -/
abbrev ReceiverTrace (F : SilentVOLEFamily) (n : ℕ) : Type :=
  SilentVOLEReceiverTrace (F.gilboa.otFam.d n) (F.code.blocks (n + 1)) (n + 1)
    (F.spvole.R.Carrier (n + 1)) (F.gilboa.Seed n) (List Bool) (List Bool)

/-- Additive bit decomposition on `F.spvole.R.Carrier (n + 1)` of width `F.gilboa.otFam.d n`. -/
@[expose] def ringBitDecomp (F : SilentVOLEFamily) (n : ℕ) :
    RingBitDecomp (F.spvole.R.Carrier (n + 1)) (F.gilboa.otFam.d n) where
  pow2 i := F.ringIso n (F.gilboa.pow2 n i)
  bits x i := (F.decomp.bd (n + 1)).bits x (i.cast (F.hdecompD n))
  sum_bits x := by
    simp only [toDelta, F.hpow2]
    exact (Equiv.sum_comp (finCongr (F.hdecompD n)) (fun i =>
      if (F.decomp.bd (n + 1)).bits x i then (F.decomp.bd (n + 1)).pow2 i else 0)).trans
      ((F.decomp.bd (n + 1)).sum_bits x)

/-- Layer-1 PRG transported onto `Fin (F.code.blocks (n + 1)) → F.spvole.R.Carrier (n + 1)`. -/
@[expose] def gilboaGen (F : SilentVOLEFamily) (n : ℕ) :
    PRG.Generator (F.gilboa.Seed n) (Fin (F.code.blocks (n + 1)) → F.spvole.R.Carrier (n + 1)) :=
  ⟨fun s i => F.ringIso n (F.gilboa.G n s (i.cast (F.hblocks n).symm))⟩

/-- Concrete 3-layer Forward Silent-VOLE `VOLERealization` at security parameter `n`. -/
@[expose] noncomputable def realization (F : SilentVOLEFamily) (n : ℕ) :
    VOLERealization (F.spvole.R.Carrier (n + 1)) (F.code.length (n + 1))
      (F.SenderTrace n) (F.ReceiverTrace n) :=
  silentVoleRealization (F.ringBitDecomp n) (F.gilboaGen n) (F.gilboa.otFam.ot n)
    (F.spvole.toSPVOLEFamily.fixedGen (n + 1)) (F.spvole.toSPVOLEFamily.leafEquiv (n + 1))
    (F.spvole.otFam.ot (n + 1)) (F.code.parityCheckMatrixAt (n + 1) (F.spvole.d (n + 1)))
    (ProbComp.uniform _)

/-- Concrete corrupted VOLE-Sender `F_sVOLE` simulator at security parameter `n`. -/
@[expose] noncomputable def fsSenderSim (F : SilentVOLEFamily) (n : ℕ) :
    ProbComp (VOLESenderSimOut (F.spvole.R.Carrier (n + 1)) (F.code.length (n + 1))
      (F.SenderTrace n)) :=
  silentVoleFsSenderSim (F.gilboaGen n) (F.gilboa.otFam.simOTS n)
    (F.spvole.toSPVOLEFamily.fixedGen (n + 1)) (F.spvole.toSPVOLEFamily.leafEquiv (n + 1))
    (F.spvole.otFam.simOTR (n + 1)) (F.code.parityCheckMatrixAt (n + 1) (F.spvole.d (n + 1)))
    (ProbComp.uniform _)

/-- Concrete corrupted VOLE-Receiver `F_sVOLE` simulator at security parameter `n`. -/
@[expose] noncomputable def fsReceiverSim (F : SilentVOLEFamily) (n : ℕ)
    (Δ : F.spvole.R.Carrier (n + 1)) :
    ProbComp (VOLEReceiverSimOut (F.spvole.R.Carrier (n + 1)) (F.code.length (n + 1))
      (F.ReceiverTrace n)) :=
  silentVoleFsReceiverSim (F.ringBitDecomp n) (F.gilboaGen n) (F.gilboa.otFam.simOTR n)
    (F.spvole.toSPVOLEFamily.fixedGen (n + 1)) (F.spvole.toSPVOLEFamily.leafEquiv (n + 1))
    (F.spvole.otFam.simOTS (n + 1)) (F.code.parityCheckMatrixAt (n + 1) (F.spvole.d (n + 1))) Δ

/-- Encode a typed `F.SenderTrace n` into `WordSilentVOLESenderTrace`. -/
@[expose] def encodeSenderTrace (F : SilentVOLEFamily) (n : ℕ) (tr : F.SenderTrace n) :
    WordSilentVOLESenderTrace :=
  ⟨⟨F.spvole.R.encodeVec (n + 1) tr.gilboa.u, F.gilboa.otFam.encodePairs n tr.gilboa.otPairs,
    tr.gilboa.trOT, F.spvole.R.encodeVec (n + 1) tr.gilboa.v⟩,
    List.ofFn fun i => F.spvole.toSPVOLEFamily.encodeSenderView (n + 1) (tr.spvole i)⟩

/-- Encode a typed `F.ReceiverTrace n` into `WordSilentVOLEReceiverTrace`. -/
@[expose] def encodeReceiverTrace (F : SilentVOLEFamily) (n : ℕ) (tr : F.ReceiverTrace n) :
    WordSilentVOLEReceiverTrace :=
  ⟨⟨List.ofFn tr.gilboa.deltaBits,
    List.ofFn fun i => List.ofFn (F.gilboa.seedEquiv n (tr.gilboa.otChosen i)), tr.gilboa.trOT,
    List.ofFn fun i => F.spvole.R.encodeVec (n + 1) (tr.gilboa.cw i),
    F.spvole.R.encodeVec (n + 1) tr.gilboa.w⟩,
    List.ofFn fun i => F.spvole.toSPVOLEFamily.encodeReceiverView (n + 1) (tr.spvole i)⟩

/-- Bridge from a word-level sender distinguisher `D` to a typed Silent-VOLE distinguisher. -/
@[expose] def typedSenderDist (F : SilentVOLEFamily)
    (D : ℕ → WordVOLECorr × WordSilentVOLESenderTrace → ProbComp Bool) (n : ℕ)
    (p : VOLECorrelation (F.spvole.R.Carrier (n + 1)) (F.code.length (n + 1)) × F.SenderTrace n) :
    ProbComp Bool := D n (F.spvole.R.encodeVOLECorr (n + 1) p.1, F.encodeSenderTrace n p.2)

/-- Bridge from a word-level receiver distinguisher `D` to a typed Silent-VOLE distinguisher. -/
@[expose] def typedRecvDist (F : SilentVOLEFamily)
    (D : ℕ → WordVOLECorr × WordSilentVOLEReceiverTrace → ProbComp Bool) (n : ℕ)
    (p : VOLECorrelation (F.spvole.R.Carrier (n + 1)) (F.code.length (n + 1)) × F.ReceiverTrace n) :
    ProbComp Bool := D n (F.spvole.R.encodeVOLECorr (n + 1) p.1, F.encodeReceiverTrace n p.2)

private abbrev codeAtDepth (F : SilentVOLEFamily) : RegularRingCode F.spvole.R :=
  { F.code with blockDepth := F.spvole.d }

/-- Word-level corrupted VOLE-Sender `F_sVOLE` simulator matching `F.fsSenderSim`. -/
noncomputable def wordSilentVoleFsSenderSim (F : SilentVOLEFamily) (n : ℕ) :
    ProbComp ((List (List Bool) × List (List Bool)) × WordSilentVOLESenderTrace) := do
  let αs ← (List.range (F.code.blocks (n + 1))).mapM fun _ =>
    BitString.sampleList (F.spvole.d (n + 1))
  let uB ← (List.range (F.code.blocks (n + 1))).mapM fun _ => BitString.sampleList (n + 1)
  let gS ← F.gilboa.wordGilboaSenderSim n uB
  let pS ← (List.range (F.code.blocks (n + 1))).mapM fun i =>
    F.spvole.toSPVOLEFamily.wordSimSPVOLESender (n + 1) (αs.getD i []) (uB.getD i [])
      (gS.v.getD i [])
  return (((codeAtDepth F).syndrome (n + 1) αs uB,
    (codeAtDepth F).mulVecBlocks (n + 1) (pS.map (·.v))), ⟨gS, pS⟩)

/-- Word-level corrupted VOLE-Receiver `F_sVOLE` simulator matching `F.fsReceiverSim`. -/
noncomputable def wordSilentVoleFsReceiverSim (F : SilentVOLEFamily) (n : ℕ) (ΔW : List Bool) :
    ProbComp (List (List Bool) × WordSilentVOLEReceiverTrace) := do
  let wB ← (List.range (F.code.blocks (n + 1))).mapM fun _ => BitString.sampleList (n + 1)
  let gR ← F.gilboa.wordGilboaReceiverSim n
    (F.decomp.wordBits (n + 1) (BitString.listRow (n + 1) 0 ΔW)) wB
  let pR ← (List.range (F.code.blocks (n + 1))).mapM fun i =>
    F.spvole.toSPVOLEFamily.wordSimSPVOLEReceiver (n + 1) (wB.getD i [])
  return ((codeAtDepth F).mulVecBlocks (n + 1)
      (pR.map fun v => F.spvole.toSPVOLEFamily.wordTreeLeaves (n + 1) v.rootSeed), ⟨gR, pR⟩)

/-- Uniform Layer-1 OT1-sender reduction via `gilboaToOTSenderDist` + `svToLayer1SenderDist`. -/
@[expose] noncomputable def svWordToLayer1OTSenderDist (F : SilentVOLEFamily)
    (D : ℕ → WordVOLECorr × WordSilentVOLESenderTrace → ProbComp Bool) (n : ℕ)
    (chal : WordSampledOTSenderChal) : ProbComp Bool :=
  let aux := decSVLayer1OTAux.decode chal.aux
  let S := F.spvole.toSPVOLEFamily
  gilboaToOTSenderDist (F.ringBitDecomp n).pow2 (F.gilboaGen n)
    (BitString.ofList (F.gilboa.otFam.d n) chal.choices)
    (F.spvole.R.decodeVec (n + 1) (F.code.blocks (n + 1)) aux.uBase)
    (svToLayer1SenderDist (S.fixedGen (n + 1)) (S.leafEquiv (n + 1)) (F.spvole.otFam.ot (n + 1))
      (F.code.parityCheckMatrixAt (n + 1) (F.spvole.d (n + 1)))
      (fun i => BitString.ofList (F.spvole.d (n + 1)) (aux.alphas.getD i.val []))
      (F.typedSenderDist D n))
    (F.gilboa.otFam.decodePairs n chal.m) (chal.trS, F.gilboa.otFam.decodeMsgs n chal.chosen)

/-- Uniform Layer-1 OT1-recv reduction (`Δ ≠ 0`) via `gilboaToOTRecvDist` +
`svToLayer1RecvDist`. -/
@[expose] noncomputable def svWordToLayer1OTRecvDist (F : SilentVOLEFamily)
    (D : ℕ → WordVOLECorr × WordSilentVOLEReceiverTrace → ProbComp Bool) (n : ℕ)
    (chal : WordSampledOTRecvChal) : ProbComp Bool :=
  let aux := decSVLayer1OTAux.decode chal.aux
  let S := F.spvole.toSPVOLEFamily
  if F.spvole.R.decodeElem (n + 1) aux.delta = 0 then pure false
  else gilboaToOTRecvDist (F.ringBitDecomp n).pow2 (F.gilboaGen n)
    (BitString.ofList (F.gilboa.otFam.d n) chal.choices)
    (F.spvole.R.decodeVec (n + 1) (F.code.blocks (n + 1)) aux.uBase)
    (svToLayer1RecvDist (S.fixedGen (n + 1)) (S.leafEquiv (n + 1)) (F.spvole.otFam.ot (n + 1))
      (F.code.parityCheckMatrixAt (n + 1) (F.spvole.d (n + 1)))
      (fun i => BitString.ofList (F.spvole.d (n + 1)) (aux.alphas.getD i.val []))
      (F.typedRecvDist D n))
    (F.gilboa.otFam.decodePairs n chal.m) (F.gilboa.otFam.decodeMsgs n chal.chosen, chal.trR)

/-- Uniform Layer-1 PRG1 reduction (`Δ ≠ 0`) wrapping `gilboaToPRGDist` +
`svToLayer1RecvDist`. -/
@[expose] noncomputable def svWordToLayer1PRG1Dist (F : SilentVOLEFamily)
    (D : ℕ → WordVOLECorr × WordSilentVOLEReceiverTrace → ProbComp Bool) (n : ℕ)
    (vWord : List (List Bool)) : ProbComp Bool := do
  let some j ← ProbComp.sampleUniformInterval (F.gilboa.otFam.d n) n | return false
  if hj : j < F.gilboa.otFam.d n then
    let Δ ← ProbComp.uniform (F.spvole.R.Carrier (n + 1))
    let S := F.spvole.toSPVOLEFamily
    if Δ = 0 then pure false else
      let α ← ProbComp.uniform (Fin (F.code.blocks (n + 1)) → BitString (F.spvole.d (n + 1)))
      let uB ← ProbComp.uniform (Fin (F.code.blocks (n + 1)) → F.spvole.R.Carrier (n + 1))
      gilboaToPRGDist (F.ringBitDecomp n).pow2 (F.gilboaGen n) ((F.ringBitDecomp n).bits Δ) uB
        (F.gilboa.otFam.simOTR n) (svToLayer1RecvDist (S.fixedGen (n + 1)) (S.leafEquiv (n + 1))
          (F.spvole.otFam.ot (n + 1)) (F.code.parityCheckMatrixAt (n + 1) (F.spvole.d (n + 1))) α
          (F.typedRecvDist D n))
        ⟨j, hj⟩ (F.spvole.R.decodeVec (n + 1) (F.code.blocks (n + 1)) vWord)
  else pure false

/-- Uniform Layer-3 ring dual-LPN reduction wrapping `svToRingDualLPNDist` at `n + 1`. -/
@[expose] noncomputable def svWordToRingDualLPNDist (F : SilentVOLEFamily)
    (D : ℕ → WordVOLECorr × WordSilentVOLEReceiverTrace → ProbComp Bool) :
    ℕ → List (List Bool) → ProbComp Bool
  | 0, _ => pure false
  | n + 1, uVecW => do
    let Δ ← ProbComp.uniform (F.spvole.R.Carrier (n + 1))
    let S := F.spvole.toSPVOLEFamily
    svToRingDualLPNDist (F.ringBitDecomp n) (F.gilboaGen n) (F.gilboa.otFam.simOTR n)
      (S.fixedGen (n + 1)) (S.leafEquiv (n + 1)) (F.spvole.otFam.simOTS (n + 1))
      (F.code.parityCheckMatrixAt (n + 1) (F.spvole.d (n + 1))) (F.typedRecvDist D n) Δ
      (F.spvole.R.decodeVec (n + 1) (F.code.length (n + 1)) uVecW)

/-! ## 3. Word-Level Realizations, Agreement, and PPT Certificates -/

private abbrev R1 (F : SilentVOLEFamily) (n : ℕ) := F.spvole.R.Carrier (n + 1)
private abbrev D1 (F : SilentVOLEFamily) (n : ℕ) := F.gilboa.otFam.d n
private abbrev D2 (F : SilentVOLEFamily) (n : ℕ) := F.spvole.d (n + 1)
private abbrev T1 (F : SilentVOLEFamily) (n : ℕ) := F.code.blocks (n + 1)
private abbrev H1 (F : SilentVOLEFamily) (n : ℕ) := F.code.parityCheckMatrixAt (n + 1) (D2 F n)
private abbrev S2 (F : SilentVOLEFamily) := F.spvole.toSPVOLEFamily
private abbrev G2 (F : SilentVOLEFamily) (n : ℕ) := (S2 F).fixedGen (n + 1)
private abbrev L2 (F : SilentVOLEFamily) (n : ℕ) := (S2 F).leafEquiv (n + 1)
private abbrev encE (F : SilentVOLEFamily) (n : ℕ) := F.spvole.R.encodeElem (n + 1)
private abbrev encV (F : SilentVOLEFamily) (n : ℕ) {k : ℕ} := F.spvole.R.encodeVec (n + 1) (k := k)

private noncomputable abbrev svL1Recv (F : SilentVOLEFamily)
    (D : ℕ → WordVOLECorr × WordSilentVOLEReceiverTrace → ProbComp Bool) (n : ℕ)
    (α : Fin (T1 F n) → BitString (D2 F n)) :=
  svToLayer1RecvDist (G2 F n) (L2 F n) (F.spvole.otFam.ot (n + 1)) (H1 F n) α (F.typedRecvDist D n)
private noncomputable abbrev svReal (F : SilentVOLEFamily) (n : ℕ) :=
  fun _ : Fin (D1 F n) => F.gilboaGen n <$> ProbComp.uniform (F.gilboa.Seed n)
private noncomputable abbrev svIdeal (F : SilentVOLEFamily) (n : ℕ) :=
  fun _ : Fin (D1 F n) => ProbComp.uniform (Fin (T1 F n) → R1 F n)

private theorem isPPTOn_rangeMapM {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encG : γ ↪ List Bool} {f : β → ProbComp γ} (hf : IsPPTOn encB encG f)
    {len : α → ℕ} (hlen : ComputableInPolyTime len encA encUnary)
    {prep : α → ℕ → β} (hprep : ComputableInPolyTime (fun q : α × ℕ => prep q.1 q.2)
      (encProd encA encUnary) encB) :
    IsPPTOn encA (encList encG) fun a => (List.range (len a)).mapM fun i => f (prep a i) :=
  (hf.preprocess (input := encProd encA encUnary) (prepare := fun q => prep q.1 q.2)
    hprep).mapMWith (program := fun a i => f (prep a i)) (by polytime)

private theorem isPPTOn_sampleListVec :
    IsPPTOn (encProd encUnary encUnary) (encList encBits) fun p =>
      (List.range p.1).mapM fun _ => BitString.sampleList p.2 :=
  isPPTOn_rangeMapM (by realize_ppt : IsPPTOn encUnary encBits BitString.sampleList)
    (by polytime) (by polytime)

private theorem getD_encodeVec {R : BitRingFamily} {n k : ℕ} (v : Fin k → R.Carrier n)
    (i : Fin k) (d : List Bool) : (R.encodeVec n v).getD i.val d = R.encodeElem n (v i) := by
  simp [BitRingFamily.encodeVec, List.getD_eq_getElem?_getD, i.isLt]
private theorem ofList_getD_alphas {t d : ℕ} (α : Fin t → BitString d) :
    (fun i : Fin t => BitString.ofList d ((List.ofFn fun r => List.ofFn (α r)).getD i.val [])) =
      α := funext fun i => by simp [List.getD_eq_getElem?_getD, i.isLt, BitString.ofList_ofFn]

private theorem isPPTOn_natCases {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : ℕ → α → ProbComp β} (h0 : IsPPTOn encA encB (f 0))
    (hS : IsPPTOn (encProd encUnary encA) encB fun p => f (p.1 + 1) p.2) :
    IsPPTOn (encProd encUnary encA) encB fun p => f p.1 p.2 := by
  let fS (k : ℕ) (a : α) := f (k + 1) a
  have _ : IsPPTOn (encProd encUnary encA) encB fun p => fS p.1 p.2 := hS
  exact (by realize_ppt : IsPPTOn (encProd encUnary encA) encB fun p =>
    if p.1 = 0 then f 0 p.2 else fS (p.1 - 1) p.2).congr fun | (0, _) => rfl | (_ + 1, _) => rfl

section RingTransport
variable (F : SilentVOLEFamily) (n : ℕ)

private def vecRingIso : (Fin (F.gilboa.t n) → F.gilboa.R.Carrier n) ≃ (Fin (T1 F n) → R1 F n) :=
  (Equiv.piCongrLeft' (fun _ => F.gilboa.R.Carrier n) (finCongr (F.hblocks n))).trans
    (Equiv.piCongrRight fun _ => (F.ringIso n).toEquiv)
private theorem vecRingIso_apply (v) (i : Fin (T1 F n)) :
    vecRingIso F n v i = F.ringIso n (v (i.cast (F.hblocks n).symm)) := rfl
private theorem vecRingIso_add_mul (a b) (c : F.gilboa.R.Carrier n) :
    vecRingIso F n (fun r => a r + b r * c) =
      fun r => vecRingIso F n a r + vecRingIso F n b r * F.ringIso n c :=
  funext fun _ => by simp [vecRingIso_apply]
private theorem vecRingIso_gilboaComputeV (k : Fin (D1 F n) → Bool → F.gilboa.Seed n) :
    vecRingIso F n (gilboaComputeV (F.gilboa.G n) k) = gilboaComputeV (F.gilboaGen n) k :=
  funext fun _ => by simp [vecRingIso_apply, gilboaComputeV, gilboaGen, map_sum]
private theorem ringIso_toDelta (δ : Fin (D1 F n) → Bool) :
    F.ringIso n (toDelta (F.gilboa.pow2 n) δ) = toDelta (F.ringBitDecomp n).pow2 δ :=
  (map_sum (F.ringIso n) _ _).trans
    (Finset.sum_congr rfl fun i _ => by cases δ i <;> simp [ringBitDecomp])
private theorem vecRingIso_cw (a b : Fin (D1 F n) → Fin (F.gilboa.t n) → F.gilboa.R.Carrier n)
    (u : Fin (F.gilboa.t n) → F.gilboa.R.Carrier n) :
    (fun i => vecRingIso F n fun r => a i r + b i r + F.gilboa.pow2 n i * u r) =
      fun i r => vecRingIso F n (a i) r + vecRingIso F n (b i) r +
        (F.ringBitDecomp n).pow2 i * vecRingIso F n u r :=
  funext fun _ => funext fun _ => by simp [vecRingIso_apply, ringBitDecomp]
private theorem vecRingIso_gilboaComputeW (δ : Fin (D1 F n) → Bool)
    (ch : Fin (D1 F n) → F.gilboa.Seed n)
    (cw : Fin (D1 F n) → Fin (F.gilboa.t n) → F.gilboa.R.Carrier n) :
    vecRingIso F n (gilboaComputeW (F.gilboa.G n) δ ch cw) =
      gilboaComputeW (F.gilboaGen n) δ ch (fun i => vecRingIso F n (cw i)) := funext fun _ => by
  simp only [vecRingIso_apply, gilboaComputeW, gilboaGen, map_sum, map_add]
  exact Finset.sum_congr rfl fun i _ => by cases δ i <;> simp

private theorem map_vecRingIso_uniform :
    (ProbComp.eval (ProbComp.uniform (Fin (F.gilboa.t n) → F.gilboa.R.Carrier n))).map
        (vecRingIso F n) = ProbComp.eval (ProbComp.uniform (Fin (T1 F n) → R1 F n)) := by
  simp only [ProbComp.eval_uniform]
  symm
  relabel_uniform (vecRingIso F n)
private theorem map_vecRingIso_gilboaG :
    (ProbComp.eval (F.gilboa.G n <$> ProbComp.uniform (F.gilboa.Seed n))).map (vecRingIso F n) =
      ProbComp.eval (F.gilboaGen n <$> ProbComp.uniform (F.gilboa.Seed n)) := by
  simp only [gilboaGen, pmf_norm, ProbComp.eval_uniform]
  rfl

private theorem eval_sampleElem_eq : ProbComp.eval (BitString.sampleList (n + 1)) =
    (ProbComp.eval (ProbComp.uniform (R1 F n))).map (encE F n) := by
  simpa only [F.spvole.hbitLen] using F.spvole.R.eval_sampleList_eq_uniform (n + 1)
private theorem eval_sampleVec_eq (k : ℕ) :
    ProbComp.eval ((List.range k).mapM fun _ => BitString.sampleList (n + 1)) =
      (ProbComp.eval (ProbComp.uniform (Fin k → R1 F n))).map (encV F n) := by
  simpa only [F.spvole.hbitLen] using F.spvole.R.eval_sampleVec_eq_uniform (n + 1) k
private theorem listRow_eq_encodeElem_decodeElem (w : List Bool) :
    BitString.listRow (n + 1) 0 w = encE F n (F.spvole.R.decodeElem (n + 1) w) := by
  rw [encE, F.spvole.R.encodeElem_decodeElem_eq_listRow, F.spvole.hbitLen]
private theorem encodeElem_eq_wordZero_iff (x : R1 F n) :
    encE F n x = F.spvole.R.wordZero (n + 1) ↔ x = 0 := by
  rw [F.spvole.R.wordZero_eq]
  exact ⟨fun h => (F.spvole.R.equiv (n + 1)).injective (List.ofFn_injective h), fun h => h ▸ rfl⟩
private theorem encodeVec_vecRingIso (v : Fin (F.gilboa.t n) → F.gilboa.R.Carrier n) :
    encV F n (vecRingIso F n v) = F.gilboa.R.encodeVec n v :=
  List.ext_getElem (by simp [BitRingFamily.encodeVec, F.hblocks]) fun _ hi _ => by
    simp [BitRingFamily.encodeVec, vecRingIso, F.hEnc]
private theorem encodeVOLECorr_vecRingIso (c) :
    F.gilboa.R.encodeVOLECorr n c = F.spvole.R.encodeVOLECorr (n + 1)
      ⟨vecRingIso F n c.u, vecRingIso F n c.v, F.ringIso n c.delta, vecRingIso F n c.w⟩ := by
  simp only [BitRingFamily.encodeVOLECorr, F.encodeVec_vecRingIso, F.hEnc]
private theorem wordBits_eq_ringBitDecomp (x : R1 F n) :
    F.decomp.wordBits (n + 1) (encE F n x) = List.ofFn ((F.ringBitDecomp n).bits x) := by
  rw [F.decomp.wordBits_eq (n + 1) x]
  exact List.ext_getElem (by simp [F.hdecompD]) fun _ hi _ => by simp [ringBitDecomp]

private theorem decodeVec_spvole_eq (ws : List (List Bool)) :
    F.spvole.R.decodeVec (n + 1) (T1 F n) ws =
      vecRingIso F n (F.gilboa.R.decodeVec n (F.gilboa.t n) ws) := funext fun _ => by
  have hlen : F.gilboa.R.bitLen n = n + 1 := by
    simpa only [BitRingFamily.encodeElem, List.length_ofFn, F.spvole.hbitLen] using
      (congrArg List.length (F.hEnc n 0)).symm
  refine (F.spvole.R.equiv (n + 1)).injective (List.ofFn_injective ?_)
  change F.spvole.R.encodeElem (n + 1) _ = F.spvole.R.encodeElem (n + 1) _
  rw [vecRingIso_apply, F.hEnc]
  simp only [BitRingFamily.decodeVec, Fin.val_cast, F.spvole.R.encodeElem_decodeElem_eq_listRow,
    F.gilboa.R.encodeElem_decodeElem_eq_listRow, F.spvole.hbitLen, hlen]

private def wordLinAdd (k : ℕ) (base vec : List (List Bool)) (Δ : List Bool) : List (List Bool) :=
  (List.range k).map fun i =>
    F.spvole.R.wordAdd (n + 1) (base.getD i []) (F.spvole.R.wordMul (n + 1) (vec.getD i []) Δ)

private theorem wordLinAdd_eq (k : ℕ) (base vec : Fin k → R1 F n) (Δ : R1 F n) :
    wordLinAdd F n k (encV F n base) (encV F n vec) (encE F n Δ) =
      encV F n fun i => base i + vec i * Δ :=
  List.ext_getElem (by simp [wordLinAdd, BitRingFamily.encodeVec]) fun i hi _ => by
    have hi' : i < k := by simpa [wordLinAdd] using hi
    simp [wordLinAdd, BitRingFamily.encodeVec, BitRingFamily.encodeElem, List.getD_eq_getElem?_getD,
      hi', F.spvole.R.wordMul_eq, F.spvole.R.wordAdd_eq]

private def encGS (v : GilboaSenderView (D1 F n) (T1 F n) (R1 F n) (F.gilboa.Seed n) (List Bool)) :
    WordGilboaSenderView :=
  ⟨encV F n v.u, F.gilboa.otFam.encodePairs n v.otPairs, v.trOT, encV F n v.v⟩
private def encGR
    (v : GilboaReceiverView (D1 F n) (T1 F n) (R1 F n) (F.gilboa.Seed n) (List Bool)) :
    WordGilboaReceiverView :=
  ⟨List.ofFn v.deltaBits, List.ofFn fun i => List.ofFn (F.gilboa.seedEquiv n (v.otChosen i)),
    v.trOT, List.ofFn fun i => encV F n (v.cw i), encV F n v.w⟩

private theorem eval_wordGilboaSenderSim_spvole (uW : List (List Bool)) :
    ProbComp.eval (F.gilboa.wordGilboaSenderSim n uW) =
      (ProbComp.eval (gilboaSenderSim (F.gilboaGen n) (F.gilboa.otFam.simOTS n)
        (F.spvole.R.decodeVec (n + 1) (T1 F n) uW))).map (encGS F n) := by
  simp only [F.gilboa.eval_wordGilboaSenderSim_eq n uW, gilboaSenderSim, pmf_norm,
    ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun k => congrArg (PMF.bind _) (funext fun _ =>
    congrArg PMF.pure ?_))
  dsimp only [GilboaVOLEFamily.encodeSenderView, encGS]
  refine WordGilboaSenderView.ext (by rw [F.decodeVec_spvole_eq, F.encodeVec_vecRingIso]) rfl rfl ?_
  rw [← F.vecRingIso_gilboaComputeV, F.encodeVec_vecRingIso]

private theorem eval_wordGilboaReceiverSim_spvole (δW : List Bool) (wW : List (List Bool)) :
    ProbComp.eval (F.gilboa.wordGilboaReceiverSim n δW wW) =
      (ProbComp.eval (gilboaReceiverSim (F.gilboaGen n) (F.gilboa.otFam.simOTR n)
        (BitString.ofList (D1 F n) δW) (F.spvole.R.decodeVec (n + 1) (T1 F n) wW))).map
        (encGR F n) := by
  simp only [F.gilboa.eval_wordGilboaReceiverSim_eq n δW wW, gilboaReceiverSim, pmf_norm,
    ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun kAct => congrArg (PMF.bind _) (funext fun _ => ?_))
  let e := Equiv.piCongrRight fun _ : Fin (D1 F n) => vecRingIso F n
  symm
  relabel_uniform e with cwRand
  refine congrArg PMF.pure ?_
  dsimp only [GilboaVOLEFamily.encodeReceiverView, encGR]
  refine WordGilboaReceiverView.ext rfl rfl rfl (congrArg List.ofFn (funext fun i => ?_))
    (by rw [F.decodeVec_spvole_eq, F.encodeVec_vecRingIso])
  rw [← F.encodeVec_vecRingIso n]
  refine congrArg (encV F n) (funext fun _ => ?_)
  unfold gilboaSimCW
  cases (List.finRange (D1 F n)).find? (BitString.ofList (D1 F n) δW) with
  | none => rfl
  | some iStar =>
    dsimp only
    split_ifs
    · simp only [F.decodeVec_spvole_eq, vecRingIso_apply, map_add, map_sum, gilboaGen]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp [e, vecRingIso_apply])
    · rfl
end RingTransport

private theorem codeAtDepth_eff {F : SilentVOLEFamily} (hF : F.IsEfficient) :
    (codeAtDepth F).IsEfficient :=
  ⟨hF.code.ring, hF.code.blocks, hF.spvole.toSPVOLE.ot.d, hF.code.length, hF.code.column,
    hF.spvole.toSPVOLE.twoPowD⟩
private theorem poly_codeSyndrome {F : SilentVOLEFamily} (hF : F.IsEfficient) :
    ComputableInPolyTime (fun p => (codeAtDepth F).syndrome p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList encBits) (encList encBits))) (encList encBits) :=
  RegularRingCode.poly_syndrome (codeAtDepth_eff hF) (by polytime) (by polytime) (by polytime)
private theorem poly_codeMulVec {F : SilentVOLEFamily} (hF : F.IsEfficient) :
    ComputableInPolyTime (fun p => (codeAtDepth F).mulVecBlocks p.1 p.2)
      (encProd encUnary (encList (encList encBits))) (encList encBits) :=
  RegularRingCode.poly_mulVecBlocks (codeAtDepth_eff hF) (by polytime) (by polytime)
private theorem poly_wordLinAdd {F : SilentVOLEFamily} (hF : F.IsEfficient) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (List (List Bool) × List (List Bool) × List Bool) =>
        wordLinAdd F p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encProd encUnary encUnary) (encProd (encList encBits) (encProd (encList encBits)
        encBits))) (encList encBits) := by
  have _ := hF.spvole.toSPVOLE.ring
  realize_ppt [wordLinAdd]

/-- Distributional equality of `F.wordSilentVoleFsSenderSim` with `F.fsSenderSim`. -/
theorem eval_wordSilentVoleFsSenderSim_eq (F : SilentVOLEFamily) (n : ℕ) :
    ProbComp.eval (F.wordSilentVoleFsSenderSim n) =
      (ProbComp.eval (F.fsSenderSim n)).map fun out =>
        ((F.spvole.R.encodeVec (n + 1) out.u, F.spvole.R.encodeVec (n + 1) out.v),
          F.encodeSenderTrace n out.transcript) := by
  simp only [wordSilentVoleFsSenderSim, fsSenderSim, silentVoleFsSenderSim, ProbComp.eval_bind,
    ProbComp.eval_pure, eval_sampleAlphas_eq, F.eval_sampleVec_eq, ProbComp.eval_uniform,
    PMF.map_bind, PMF.bind_map, Function.comp_def, F.eval_wordGilboaSenderSim_spvole n,
    F.spvole.R.decodeVec_encodeVec]
  refine congrArg (PMF.bind _) (funext fun α => congrArg (PMF.bind _) (funext fun uB =>
    congrArg (PMF.bind _) (funext fun gS => ?_)))
  rw [Game.eval_mapM_range_eq_pi_map _ _ ((S2 F).encodeSenderView (n + 1)) fun i => by
        simp only [encGS, getD_encodeVec]
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, Fin.isLt, ↓reduceDIte,
          Option.getD_some, F.spvole.R.decodeElem_encodeElem] using
          (S2 F).eval_wordSimSPVOLESender_eq (n + 1) (List.ofFn (α i)) (encE F n (uB i))
            (encE F n (gS.v i)), PMF.bind_map]
  simp only [Function.comp_def, PMF.pure_map, encodeSenderTrace, encGS, List.map_ofFn,
    SPVOLEFamily.encodeSenderView, SPVOLEFamily.encodeFieldVec,
    (codeAtDepth F).syndrome_eq_mulVec_regularSparseVec (n + 1) α uB,
    (codeAtDepth F).mulVecBlocks_eq_mulVec_packBlocks (n + 1)]
  rfl

/-- Distributional equality of `F.wordSilentVoleFsReceiverSim` with `F.fsReceiverSim`. -/
theorem eval_wordSilentVoleFsReceiverSim_eq (F : SilentVOLEFamily) (n : ℕ) (ΔW : List Bool) :
    ProbComp.eval (F.wordSilentVoleFsReceiverSim n ΔW) =
      (ProbComp.eval (F.fsReceiverSim n (F.spvole.R.decodeElem (n + 1) ΔW))).map fun out =>
        (F.spvole.R.encodeVec (n + 1) out.w, F.encodeReceiverTrace n out.transcript) := by
  simp only [wordSilentVoleFsReceiverSim, fsReceiverSim, silentVoleFsReceiverSim,
    ProbComp.eval_bind, ProbComp.eval_pure, F.eval_sampleVec_eq, ProbComp.eval_uniform,
    PMF.map_bind, PMF.bind_map, Function.comp_def, F.listRow_eq_encodeElem_decodeElem,
    F.wordBits_eq_ringBitDecomp, F.eval_wordGilboaReceiverSim_spvole n, BitString.ofList_ofFn,
    F.spvole.R.decodeVec_encodeVec]
  refine congrArg (PMF.bind _) (funext fun wB => congrArg (PMF.bind _) (funext fun gR => ?_))
  rw [Game.eval_mapM_range_eq_pi_map _ _ ((S2 F).encodeReceiverView (n + 1)) fun i => by
        simpa only [getD_encodeVec, F.spvole.R.decodeElem_encodeElem] using
          (S2 F).eval_wordSimSPVOLEReceiver_eq (n + 1) (encE F n (wB i)), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun pR => ?_)
  simp only [Function.comp_def, PMF.pure_map, encodeReceiverTrace, encGR, List.map_ofFn,
    SPVOLEFamily.encodeReceiverView, (S2 F).wordTreeLeaves_eq (n + 1), SPVOLEFamily.encodeFieldVec,
    (codeAtDepth F).mulVecBlocks_eq_mulVec_packBlocks (n + 1)
      (fun i x => L2 F n (GGM.evalBits (G2 F n) (pR i).rootSeed x))]
  rfl

/-- Uniform strict-PPT certificate for `F.wordSilentVoleFsSenderSim`. -/
theorem isPPTOn_wordSilentVoleFsSenderSim {F : SilentVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn encUnary (encProd (encProd (encList encBits) (encList encBits))
      encWordSilentVOLESenderTrace) F.wordSilentVoleFsSenderSim := by
  have _ := hF.spvole.toSPVOLE.ot.d
  have _ := isPPTOn_sampleListVec
  have _ := GilboaVOLEFamily.isPPTOn_wordGilboaSenderSim hF.gilboa
  have _ := poly_codeSyndrome hF
  have _ := poly_codeMulVec hF
  have _ := isPPTOn_rangeMapM
    (encA := encProd encUnary (encProd (encList encBits) (encProd (encList encBits)
      (encList encBits))))
    (SPVOLEFamily.isPPTOn_wordSimSPVOLESender hF.spvole.toSPVOLE) (len := fun p => T1 F p.1)
    (by polytime) (prep := fun p i => (p.1 + 1, p.2.1.getD i [], p.2.2.1.getD i [],
      p.2.2.2.getD i [])) (by polytime)
  realize_ppt [wordSilentVoleFsSenderSim]

/-- Uniform strict-PPT certificate for `F.wordSilentVoleFsReceiverSim`. -/
theorem isPPTOn_wordSilentVoleFsReceiverSim {F : SilentVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn (encProd encUnary encBits) (encProd (encList encBits) encWordSilentVOLEReceiverTrace)
      fun p => F.wordSilentVoleFsReceiverSim p.1 p.2 := by
  have _ := isPPTOn_sampleListVec
  have _ := GilboaVOLEFamily.isPPTOn_wordGilboaReceiverSim hF.gilboa
  have _ := SPVOLEFamily.poly_wordTreeLeaves hF.spvole.toSPVOLE (encIn := encProd encUnary encBits)
    (param := Prod.fst) (seed := Prod.snd) (by polytime) (by polytime)
  have _ := poly_codeMulVec hF
  have _ := isPPTOn_rangeMapM (encA := encProd encUnary (encList encBits))
    (SPVOLEFamily.isPPTOn_wordSimSPVOLEReceiver hF.spvole.toSPVOLE) (len := fun p => T1 F p.1)
    (by polytime) (prep := fun p i => (p.1 + 1, p.2.getD i [])) (by polytime)
  realize_ppt [wordSilentVoleFsReceiverSim]

/-! ### Layer-1/2/3 word realizations and reduction certificates -/

section LayerWordRuns
variable (F : SilentVOLEFamily) (n : ℕ)

private noncomputable def wordSVLayer2Run (αs : List (List Bool)) (gCorr : WordVOLECorr) :
    ProbComp (WordVOLECorr × List WordSPVOLESenderView × List WordSPVOLEReceiverView) := do
  let pOuts ← (List.range (T1 F n)).mapM fun i => F.spvole.wordSpvoleExec (n + 1)
    (gCorr.w.getD i []) (αs.getD i []) (gCorr.u.getD i []) (gCorr.v.getD i [])
  return (⟨(codeAtDepth F).syndrome (n + 1) αs gCorr.u,
      (codeAtDepth F).mulVecBlocks (n + 1) (pOuts.map (·.v)), gCorr.delta,
      (codeAtDepth F).mulVecBlocks (n + 1) (pOuts.map (·.w))⟩,
    pOuts.map (·.senderView), pOuts.map (·.receiverView))
private noncomputable def wordSVLayer1OTRun (aux : SVLayer1OTAux) (choices : List Bool)
    (m : List WordMsgPair) (chosen : List (List Bool)) (tr : List Bool) :
    ProbComp (WordVOLECorr × WordSilentVOLESenderTrace × WordSilentVOLEReceiverTrace) := do
  let views := F.gilboa.wordGilboaOTViews n choices aux.uBase m chosen tr
  let res ← wordSVLayer2Run F n aux.alphas views.1
  return (res.1, ⟨views.2.1, res.2.1⟩, ⟨views.2.2, res.2.2⟩)
private noncomputable def wordSVLayer1PRG1FromBase
    (D : ℕ → WordVOLECorr × WordSilentVOLEReceiverTrace → ProbComp Bool) (j : ℕ)
    (vWord : List (List Bool)) (delta : List Bool) (alphas uBase : List (List Bool)) :
    ProbComp Bool := do
  let h ← F.gilboa.wordGilboaPRGSample n j (F.decomp.wordBits (n + 1) delta) uBase vWord
  let res ← wordSVLayer2Run F n alphas h.1
  D n (res.1, ⟨h.2, res.2.2⟩)

private theorem eval_wordSVLayer2Run_eq (αs : List (List Bool))
    (gCorr : VOLECorrelation (R1 F n) (T1 F n)) :
    let α := fun i : Fin (T1 F n) => BitString.ofList (D2 F n) (αs.getD i [])
    ProbComp.eval (wordSVLayer2Run F n αs (F.spvole.R.encodeVOLECorr (n + 1) gCorr)) =
      (ProbComp.eval (OracleComp.pi fun i => spvoleExec (G2 F n) (L2 F n)
          (F.spvole.otFam.ot (n + 1)) (gCorr.w i) (α i) (gCorr.u i) (gCorr.v i))).map fun p =>
        (F.spvole.R.encodeVOLECorr (n + 1) ⟨H1 F n *ᵥ regularSparseVec α gCorr.u,
            H1 F n *ᵥ packBlocks (fun i => (p i).v), gCorr.delta,
            H1 F n *ᵥ packBlocks (fun i => (p i).w)⟩,
          List.ofFn fun i => (S2 F).encodeSenderView (n + 1) (p i).senderView,
          List.ofFn fun i => (S2 F).encodeReceiverView (n + 1) (p i).receiverView) := by
  intro α
  simp only [wordSVLayer2Run, ProbComp.eval_bind, ProbComp.eval_pure, BitRingFamily.encodeVOLECorr]
  rw [Game.eval_mapM_range_eq_pi_map _ _ (F.spvole.encodeExecOut (n + 1)) fun i => by
        simpa only [α, getD_encodeVec, F.spvole.R.decodeElem_encodeElem] using
          F.spvole.eval_wordSpvoleExec_eq (n + 1) (encE F n (gCorr.w i)) (αs.getD i.val [])
            (encE F n (gCorr.u i)) (encE F n (gCorr.v i)), PMF.bind_map, PMF.map]
  simp only [List.map_ofFn, Function.comp_def, ExecSPVOLEFamily.encodeExecOut,
    SPVOLEFamily.encodeFieldVec, (codeAtDepth F).syndrome_of_raw_eq (n + 1) (D2 F n) rfl,
    F.spvole.R.decodeVec_encodeVec, (codeAtDepth F).mulVecBlocks_eq_mulVec_packBlocks (n + 1)]
  rfl

private theorem eval_wordSVLayer1OTRun_eq (aux : SVLayer1OTAux) (choices : List Bool)
    (m : List WordMsgPair) (chosen : List (List Bool)) (tr : List Bool) :
    let k := F.gilboa.otFam.decodePairs n m
    let δ := BitString.ofList (D1 F n) choices
    let u := F.spvole.R.decodeVec (n + 1) (T1 F n) aux.uBase
    let cw := gilboaCorrectionWords (F.ringBitDecomp n).pow2 (F.gilboaGen n) k u
    let w := gilboaComputeW (F.gilboaGen n) δ (F.gilboa.otFam.decodeMsgs n chosen) cw
    let α := fun i : Fin (T1 F n) => BitString.ofList (D2 F n) (aux.alphas.getD i.val [])
    ProbComp.eval (wordSVLayer1OTRun F n aux choices m chosen tr) =
      (ProbComp.eval (OracleComp.pi fun i => spvoleExec (G2 F n) (L2 F n)
          (F.spvole.otFam.ot (n + 1)) (w i) (α i) (u i) (gilboaComputeV (F.gilboaGen n) k i))).map
        fun p => (F.spvole.R.encodeVOLECorr (n + 1) ⟨H1 F n *ᵥ regularSparseVec α u,
            H1 F n *ᵥ packBlocks (fun i => (p i).v), toDelta (F.ringBitDecomp n).pow2 δ,
            H1 F n *ᵥ packBlocks (fun i => (p i).w)⟩,
          F.encodeSenderTrace n ⟨⟨u, k, tr, gilboaComputeV (F.gilboaGen n) k⟩,
            fun i => (p i).senderView⟩,
          F.encodeReceiverTrace n ⟨⟨δ, F.gilboa.otFam.decodeMsgs n chosen, tr, cw, w⟩,
            fun i => (p i).receiverView⟩) := by
  have hcw : (fun i => vecRingIso F n (gilboaCorrectionWords (F.gilboa.pow2 n) (F.gilboa.G n)
        (F.gilboa.otFam.decodePairs n m) (F.gilboa.R.decodeVec n (F.gilboa.t n) aux.uBase) i)) =
      gilboaCorrectionWords (F.ringBitDecomp n).pow2 (F.gilboaGen n)
        (F.gilboa.otFam.decodePairs n m) (F.spvole.R.decodeVec (n + 1) (T1 F n) aux.uBase) :=
    F.decodeVec_spvole_eq n aux.uBase ▸ F.vecRingIso_cw n _ _ _
  simp only [wordSVLayer1OTRun, F.gilboa.wordGilboaOTViews_eq, F.encodeVOLECorr_vecRingIso,
    ProbComp.eval_bind, eval_wordSVLayer2Run_eq, pmf_norm, ← F.decodeVec_spvole_eq,
    F.vecRingIso_gilboaComputeV, F.ringIso_toDelta, F.vecRingIso_gilboaComputeW, congrFun hcw,
    GilboaVOLEFamily.encodeSenderView, GilboaVOLEFamily.encodeReceiverView, encodeSenderTrace,
    encodeReceiverTrace, ← F.encodeVec_vecRingIso, PMF.map, Function.comp_def]

private theorem eval_wordSVLayer1PRG1FromBase_eq
    (D : ℕ → WordVOLECorr × WordSilentVOLEReceiverTrace → ProbComp Bool) (j : ℕ)
    (hj : j < D1 F n) (vWord : List (List Bool)) (Δ : R1 F n)
    (α : Fin (T1 F n) → BitString (D2 F n)) (uB : Fin (T1 F n) → R1 F n) :
    ProbComp.eval (wordSVLayer1PRG1FromBase F n D j vWord (encE F n Δ)
        (List.ofFn fun r => List.ofFn (α r)) (encV F n uB)) =
      ProbComp.eval (gilboaToPRGDist (F.ringBitDecomp n).pow2 (F.gilboaGen n)
        ((F.ringBitDecomp n).bits Δ) uB (F.gilboa.otFam.simOTR n) (svL1Recv F D n α)
        ⟨j, hj⟩ (F.spvole.R.decodeVec (n + 1) (T1 F n) vWord)) := by
  simp only [wordSVLayer1PRG1FromBase, gilboaToPRGDist, ProbComp.eval_bind,
    F.wordBits_eq_ringBitDecomp, F.gilboa.eval_wordGilboaPRGSample_eq n hj, BitString.ofList_ofFn,
    pmf_norm, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun kAct => congrArg (PMF.bind _) (funext fun trR => ?_))
  rw [← pure_bind (F.spvole.R.decodeVec (n + 1) (T1 F n) vWord)
      (Game.piSlotDistinguisher (svReal F n) (svIdeal F n) _ ⟨j, hj⟩),
    Game.eval_piSlotDistinguisher (svReal F n) (svIdeal F n), ProbComp.eval_bind,
    show ProbComp.eval (OracleComp.pi (Function.update
        (Game.hybridFamily (svReal F n) (svIdeal F n) j) ⟨j, hj⟩ _)) =
      (ProbComp.eval (OracleComp.pi (Function.update (Game.hybridFamily
        (fun _ => F.gilboa.G n <$> ProbComp.uniform _) (fun _ => ProbComp.uniform _) j)
        ⟨j, hj⟩ (pure (F.gilboa.R.decodeVec n (F.gilboa.t n) vWord))))).map fun opp i =>
        vecRingIso F n (opp i) by
      simp only [ProbComp.eval_pi_eq_piFin, ← PMF.piFin_map]
      refine congrArg PMF.piFin (funext fun i => by
        rcases eq_or_ne i ⟨j, hj⟩ with rfl | hij
        · simp [F.decodeVec_spvole_eq]
        · simp only [Function.update_of_ne hij, Game.hybridFamily]
          split_ifs
          · exact (F.map_vecRingIso_uniform n).symm
          · exact (F.map_vecRingIso_gilboaG n).symm), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun opp => ?_)
  rw [Function.comp_def, F.encodeVOLECorr_vecRingIso, eval_wordSVLayer2Run_eq, PMF.bind_map]
  simp only [Function.comp_def, gilboaHybOut, F.vecRingIso_add_mul,
    congrFun (F.vecRingIso_cw n (fun i => F.gilboa.G n (kAct i)) opp _), ← F.decodeVec_spvole_eq,
    F.spvole.R.decodeVec_encodeVec, F.ringIso_toDelta, F.vecRingIso_gilboaComputeW,
    ← F.encodeVec_vecRingIso, congrFun (ofList_getD_alphas α), svToLayer1RecvDist,
    GilboaVOLEFamily.encodeReceiverView, typedRecvDist, encodeReceiverTrace,
    BitRingFamily.encodeVOLECorr, pmf_norm]
  rfl
end LayerWordRuns

private theorem isPPTOn_wordSVLayer2Run {F : SilentVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn (encProd encUnary (encProd (encList encBits) encWordVOLECorr))
      (encProd encWordVOLECorr (encProd (encList encWordSPVOLESenderView)
        (encList encWordSPVOLEReceiverView))) fun p => wordSVLayer2Run F p.1 p.2.1 p.2.2 := by
  have _ := poly_codeSyndrome hF
  have _ := poly_codeMulVec hF
  have _ := isPPTOn_rangeMapM (encA := encProd encUnary (encProd (encList encBits) encWordVOLECorr))
    (ExecSPVOLEFamily.isPPTOn_wordSpvoleExec hF.spvole) (len := fun p => T1 F p.1) (by polytime)
    (prep := fun p i => (p.1 + 1, p.2.2.w.getD i [], p.2.1.getD i [], p.2.2.u.getD i [],
      p.2.2.v.getD i [])) (by polytime)
  realize_ppt [wordSVLayer2Run]

private theorem isPPTOn_wordSVLayer1OTRun {F : SilentVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn (encProd (encProd encUnary (encProd encSVLayer1OTAux encBits))
        (encProd (encList encWordMsgPair) (encProd (encList encBits) encBits)))
      (encProd encWordVOLECorr (encProd encWordSilentVOLESenderTrace
        encWordSilentVOLEReceiverTrace)) fun p =>
      wordSVLayer1OTRun F p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2 := by
  have _ := GilboaVOLEFamily.poly_wordGilboaOTViews hF.gilboa
    (encIn := encProd (encProd encUnary (encProd encSVLayer1OTAux encBits))
      (encProd (encList encWordMsgPair) (encProd (encList encBits) encBits)))
    (param := fun p => p.1.1) (δ := fun p => p.1.2.2) (u := fun p => p.1.2.1.uBase)
    (m := fun p => p.2.1) (chosen := fun p => p.2.2.1) (tr := fun p => p.2.2.2)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  have _ := isPPTOn_wordSVLayer2Run hF
  realize_ppt [wordSVLayer1OTRun]

/-- Uniform strict-PPT certificate for `F.svWordToLayer1OTSenderDist`. -/
theorem isPPTOn_svWordToLayer1OTSenderDist {F : SilentVOLEFamily} (hF : F.IsEfficient)
    {D : ℕ → WordVOLECorr × WordSilentVOLESenderTrace → ProbComp Bool}
    (hD : IsPPTOn encSilentVOLESenderInput encBool fun p => D p.1 p.2) :
    IsPPTOn encSampledOTSenderChalInput encBool fun p =>
      F.svWordToLayer1OTSenderDist D p.1 p.2 := by
  have _ := decSVLayer1OTAux.computableInPolyTime
  have _ := isPPTOn_wordSVLayer1OTRun hF
  refine (by realize_ppt : IsPPTOn encSampledOTSenderChalInput encBool fun p => do
      let res ← wordSVLayer1OTRun F p.1 (decSVLayer1OTAux.decode p.2.aux) p.2.choices p.2.m
        p.2.chosen p.2.trS
      D p.1 (res.1, res.2.1)).congr fun p => ?_
  simp only [ProbComp.eval_bind, eval_wordSVLayer1OTRun_eq, PMF.bind_map, Function.comp_def,
    svWordToLayer1OTSenderDist, gilboaToOTSenderDist, svToLayer1SenderDist, typedSenderDist]

/-- Uniform strict-PPT certificate for `F.svWordToLayer1OTRecvDist`. -/
theorem isPPTOn_svWordToLayer1OTRecvDist {F : SilentVOLEFamily} (hF : F.IsEfficient)
    {D : ℕ → WordVOLECorr × WordSilentVOLEReceiverTrace → ProbComp Bool}
    (hD : IsPPTOn encSilentVOLERecvInput encBool fun p => D p.1 p.2) :
    IsPPTOn encSampledOTRecvChalInput encBool fun p =>
      F.svWordToLayer1OTRecvDist D p.1 p.2 := by
  have _ := decSVLayer1OTAux.computableInPolyTime
  have _ := hF.spvole.toSPVOLE.ring.wordZero
  have _ := isPPTOn_wordSVLayer1OTRun hF
  refine (by realize_ppt : IsPPTOn encSampledOTRecvChalInput encBool fun p =>
      let aux := decSVLayer1OTAux.decode p.2.aux
      if BitString.listRow (p.1 + 1) 0 aux.delta = F.spvole.R.wordZero (p.1 + 1) then pure false
      else do
        let res ← wordSVLayer1OTRun F p.1 aux p.2.choices p.2.m p.2.chosen p.2.trR
        D p.1 (res.1, res.2.2)).congr fun p => ?_
  simp only [svWordToLayer1OTRecvDist, F.listRow_eq_encodeElem_decodeElem,
    F.encodeElem_eq_wordZero_iff]
  split_ifs
  · rfl
  · simp only [ProbComp.eval_bind, eval_wordSVLayer1OTRun_eq, PMF.bind_map, Function.comp_def,
      gilboaToOTRecvDist, svToLayer1RecvDist, typedRecvDist]

/-- Uniform strict-PPT certificate for `F.svWordToLayer1PRG1Dist`. -/
theorem isPPTOn_svWordToLayer1PRG1Dist {F : SilentVOLEFamily} (hF : F.IsEfficient)
    {D : ℕ → WordVOLECorr × WordSilentVOLEReceiverTrace → ProbComp Bool}
    (hD : IsPPTOn encSilentVOLERecvInput encBool fun p => D p.1 p.2) :
    IsPPTOn encWordVecInput encBool fun p => F.svWordToLayer1PRG1Dist D p.1 p.2 := by
  have _ := hF.gilboa.ot.d
  have _ := isPPTOn_sampleListVec
  have _ := hF.spvole.toSPVOLE.ring.wordZero
  have _ := hF.spvole.toSPVOLE.ot.d
  have _ := GilboaVOLEFamily.isPPTOn_wordGilboaPRGSample hF.gilboa
  have _ := isPPTOn_wordSVLayer2Run hF
  refine (by realize_ppt [wordSVLayer1PRG1FromBase] : IsPPTOn encWordVecInput encBool fun p => do
      let some j ← ProbComp.sampleUniformInterval (D1 F p.1) p.1 | return false
      if j < D1 F p.1 then do
        let ΔW ← BitString.sampleList (p.1 + 1)
        if ΔW == F.spvole.R.wordZero (p.1 + 1) then pure false else do
          let αs ← (List.range (T1 F p.1)).mapM fun _ => BitString.sampleList (D2 F p.1)
          let uB ← (List.range (T1 F p.1)).mapM fun _ => BitString.sampleList (p.1 + 1)
          wordSVLayer1PRG1FromBase F p.1 D j p.2 ΔW αs uB
      else pure false).congr fun ⟨n, vWord⟩ => ?_
  simp only [svWordToLayer1PRG1Dist, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun | none => rfl | some j => ?_)
  dsimp only
  split_ifs with hj
  · simp only [ProbComp.eval_bind, F.eval_sampleElem_eq, ProbComp.eval_uniform, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun Δ => by
      by_cases h0 : Δ = 0
      · simp [h0, F.encodeElem_eq_wordZero_iff]
      · simp only [Function.comp_def, h0, beq_false_of_ne (mt (F.encodeElem_eq_wordZero_iff n Δ).mp
          h0), ↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind, eval_sampleAlphas_eq,
          F.eval_sampleVec_eq, ProbComp.eval_uniform, PMF.bind_map]
        exact congrArg (PMF.bind _) (funext fun α => congrArg (PMF.bind _) (funext fun uB =>
          eval_wordSVLayer1PRG1FromBase_eq F n D j hj vWord Δ α uB)))
  · rfl

/-- Uniform strict-PPT certificate for `F.svWordToRingDualLPNDist`. -/
theorem isPPTOn_svWordToRingDualLPNDist {F : SilentVOLEFamily} (hF : F.IsEfficient)
    {D : ℕ → WordVOLECorr × WordSilentVOLEReceiverTrace → ProbComp Bool}
    (hD : IsPPTOn encSilentVOLERecvInput encBool fun p => D p.1 p.2) :
    IsPPTOn encWordVecInput encBool fun p => F.svWordToRingDualLPNDist D p.1 p.2 := by
  let red : ℕ → List (List Bool) → ProbComp Bool
    | 0, _ => pure false
    | n + 1, uVecW => do
      let ΔW ← BitString.sampleList (n + 1)
      let simOut ← F.wordSilentVoleFsReceiverSim n ΔW
      let uC := F.spvole.R.wordCanonVec (n + 1) (F.code.length (n + 1)) uVecW
      D n (⟨uC, wordLinAdd F n (F.code.length (n + 1)) simOut.1 uC ΔW, ΔW, simOut.1⟩, simOut.2)
  refine (isPPTOn_natCases (f := red) (by realize_ppt [red]) (by
      have _ := isPPTOn_wordSilentVoleFsReceiverSim hF
      have _ := BitRingFamily.poly_wordCanonVec hF.spvole.toSPVOLE.ring
        (encIn := encProd (encProd encUnary encUnary) (encList encBits))
        (param := fun p => p.1.1) (k := fun p => p.1.2) (ws := fun p => p.2)
        (by polytime) (by polytime) (by polytime)
      have _ := poly_wordLinAdd hF
      realize_ppt [red])).congr fun | (0, _) => rfl | (n + 1, uVecW) => ?_
  simp only [svWordToRingDualLPNDist, svToRingDualLPNDist, fsReceiverSim, typedRecvDist, red,
    F.eval_sampleElem_eq, ProbComp.eval_uniform, F.eval_wordSilentVoleFsReceiverSim_eq n,
    F.spvole.R.decodeElem_encodeElem, BitRingFamily.encodeVOLECorr, F.spvole.R.wordCanonVec_eq,
    wordLinAdd_eq, CharTwo.sub_eq_add, pmf_norm]

/-! ## 4. Layer-1/2/3 Discharge and Asymptotic `F_sVOLE` Security Headlines -/

private noncomputable def svLayer1OTSample (F : SilentVOLEFamily) (n : ℕ) :
    ProbComp WordSampledOTInput := do
  let ΔW ← BitString.sampleList (n + 1)
  let αs ← (List.range (T1 F n)).mapM fun _ => BitString.sampleList (D2 F n)
  let uW ← (List.range (T1 F n)).mapM fun _ => BitString.sampleList (n + 1)
  let k ← (List.range (D1 F n)).mapM fun _ => do
    return WordMsgPair.mk (← BitString.sampleList (F.gilboa.seedLen n))
      (← BitString.sampleList (F.gilboa.seedLen n))
  return ⟨encSVLayer1OTAux ⟨ΔW, αs, uW⟩, k, F.decomp.wordBits (n + 1) ΔW⟩

private theorem isPPTOn_svLayer1OTSample {F : SilentVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn encUnary encWordSampledOTInput F.svLayer1OTSample := by
  have _ := hF.spvole.toSPVOLE.ot.d
  have _ := hF.gilboa.ot
  have _ := isPPTOn_sampleListVec
  have _ := isPPTOn_rangeMapM (encA := encUnary) (by realize_ppt : IsPPTOn encUnary encWordMsgPair
      fun n => BitString.sampleList (F.gilboa.seedLen n) >>= fun m0 =>
        BitString.sampleList (F.gilboa.seedLen n) >>= fun m1 => pure ⟨m0, m1⟩)
    (len := D1 F) (by polytime) (prep := fun n _ => n) (by polytime)
  realize_ppt [svLayer1OTSample]

private theorem eval_svLayer1OTSample_eq (F : SilentVOLEFamily) (n : ℕ) :
    ProbComp.eval (F.svLayer1OTSample n) = (PMF.uniformOfFintype (R1 F n)).bind fun Δ =>
      (PMF.uniformOfFintype (Fin (T1 F n) → BitString (D2 F n))).bind fun α =>
        (PMF.uniformOfFintype (Fin (T1 F n) → R1 F n)).bind fun uB =>
          (PMF.uniformOfFintype (Fin (D1 F n) → Bool → F.gilboa.Seed n)).map fun k =>
            WordSampledOTInput.mk (encSVLayer1OTAux ⟨encE F n Δ,
                List.ofFn fun i => List.ofFn (α i), encV F n uB⟩)
              (F.gilboa.otFam.encodePairs n k) (List.ofFn ((F.ringBitDecomp n).bits Δ)) := by
  simp only [svLayer1OTSample, F.eval_sampleElem_eq, eval_sampleAlphas_eq, F.eval_sampleVec_eq,
    F.gilboa.otFam.eval_samplePairs_eq_uniform, ProbComp.eval_uniform,
    F.wordBits_eq_ringBitDecomp, pmf_norm]
  rfl

private noncomputable def mkSVLayer1 (F : SilentVOLEFamily) (AuxS : ℕ → Type) {AuxW : Type}
    (encAuxW : AuxW ↪ List Bool) (toW : ∀ n, AuxS n → AuxW)
    (step : ∀ n, R1 F n → (Fin (T1 F n) → R1 F n) →
      ProbComp (AuxS n × (Fin (T1 F n) → R1 F n) × (Fin (T1 F n) → R1 F n)))
    (wStep : ℕ → List Bool → List (List Bool) →
      ProbComp (AuxW × List (List Bool) × List (List Bool)))
    (heq : ∀ n Δ uB, ProbComp.eval (wStep n (encE F n Δ) (encV F n uB)) =
      (ProbComp.eval (step n Δ uB)).map fun p => (toW n p.1, encV F n p.2.1, encV F n p.2.2))
    (hval : ∀ n Δ uB p, p ∈ (ProbComp.eval (step n Δ uB)).support →
      ∀ i, p.2.2 i = uB i * Δ + p.2.1 i) : MultiTreeLayer1 F.spvole F.code where
  Aux | 0 => Unit | n + 1 => AuxS n
  encAux | 0, _ => [] | n + 1, a => encAuxW (toW n a)
  sample
    | 0 => pure ⟨(), 0, 0, 0, 0⟩
    | n + 1 => ProbComp.uniform (R1 F n) >>= fun Δ => ProbComp.uniform (Fin (T1 F n) → R1 F n) >>=
        fun uB => step n Δ uB >>= fun p => pure ⟨p.1, Δ, uB, p.2.1, p.2.2⟩
  wordSample
    | 0 => let z := List.replicate (F.code.blocks 0) []; pure ⟨[], [], z, z, z⟩
    | n + 1 => BitString.sampleList (n + 1) >>= fun ΔW =>
        ((List.range (T1 F n)).mapM fun _ => BitString.sampleList (n + 1)) >>= fun uW =>
          wStep n ΔW uW >>= fun p => pure ⟨encAuxW p.1, ΔW, uW, p.2.1, p.2.2⟩
  eval_wordSample_eq
    | 0 => by simp [encodeLayer1Out, BitRingFamily.encodeVec, List.ofFn_const, pmf_norm,
        List.eq_nil_of_length_eq_zero (show (F.spvole.R.encodeElem 0 0).length = 0 by
          simp [BitRingFamily.encodeElem, F.spvole.hbitLen 0])]
    | n + 1 => by simp only [F.eval_sampleElem_eq, F.eval_sampleVec_eq, ProbComp.eval_uniform, heq,
        encodeLayer1Out, pmf_norm]
  valid
    | 0, _, hl1, _ => by
      rcases (by simpa [ProbComp.eval_pure] using hl1 : _ = _) with rfl
      simp
    | n + 1, _, hl1, i => by
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hl1
      rcases hl1 with ⟨Δ, _, uB, _, p, hp, rfl⟩
      exact hval n Δ uB p hp i

private theorem isEfficient_mkSVLayer1 {F : SilentVOLEFamily} (hF : F.IsEfficient)
    {AuxS : ℕ → Type} {AuxW : Type} {encAuxW : AuxW ↪ List Bool} {toW step wStep heq hval}
    (hw : IsPPTOn (encProd encUnary (encProd encBits (encList encBits)))
      (encProd encAuxW (encProd (encList encBits) (encList encBits)))
      fun p => wStep p.1 p.2.1 p.2.2) :
    (mkSVLayer1 F AuxS encAuxW toW step wStep heq hval).IsEfficient :=
  ⟨(isPPTOn_natCases (encA := encUnit)
      (f := fun n (_ : Unit) => (mkSVLayer1 F AuxS encAuxW toW step wStep heq hval).wordSample n)
      (by realize_ppt [mkSVLayer1]) (by
        have _ := isPPTOn_sampleListVec
        have _ : ComputableInPolyTime (fun x => encAuxW x) encAuxW encBits := .of_eq fun _ => rfl
        realize_ppt [mkSVLayer1])).preprocess
    (input := encUnary) (prepare := fun n => (n, ())) (by polytime)⟩

private noncomputable def senderMultiTreeLayer1 (F : SilentVOLEFamily) :
    MultiTreeLayer1 F.spvole F.code :=
  mkSVLayer1 F (fun n => GilboaSenderView (D1 F n) (T1 F n) (R1 F n) (F.gilboa.Seed n) (List Bool))
    encWordGilboaSenderView (encGS F)
    (fun n Δ uB => gilboaSenderSim (F.gilboaGen n) (F.gilboa.otFam.simOTS n) uB >>= fun g =>
      pure (g, g.v, fun i => uB i * Δ + g.v i))
    (fun n ΔW uW => F.gilboa.wordGilboaSenderSim n uW >>= fun g =>
      pure (g, g.v, wordLinAdd F n (T1 F n) g.v uW ΔW))
    (fun n _ _ => by simp only [F.eval_wordGilboaSenderSim_spvole n, F.spvole.R.decodeVec_encodeVec,
      encGS, wordLinAdd_eq, add_comm, pmf_norm])
    (fun _ _ _ _ hp _ => by
      rcases (by simpa [ProbComp.eval_bind, ProbComp.eval_pure] using hp : ∃ g, _ ∧ _) with
        ⟨_, _, rfl⟩
      rfl)

private noncomputable def recvMultiTreeLayer1 (F : SilentVOLEFamily) :
    MultiTreeLayer1 F.spvole F.code :=
  mkSVLayer1 F (fun n => GilboaReceiverView (D1 F n) (T1 F n) (R1 F n) _ _)
    encWordGilboaReceiverView (encGR F)
    (fun n Δ uB => ProbComp.uniform (Fin (T1 F n) → R1 F n) >>= fun wB =>
      gilboaReceiverSim (F.gilboaGen n) (F.gilboa.otFam.simOTR n) ((F.ringBitDecomp n).bits Δ) wB
        >>= fun g => pure (g, fun i => wB i + uB i * Δ, wB))
    (fun n ΔW uW => ((List.range (T1 F n)).mapM fun _ => BitString.sampleList (n + 1)) >>= fun wW =>
      F.gilboa.wordGilboaReceiverSim n (F.decomp.wordBits (n + 1) ΔW) wW >>= fun g =>
        pure (g, wordLinAdd F n (T1 F n) wW uW ΔW, wW))
    (fun n _ _ => by simp only [F.eval_sampleVec_eq, ProbComp.eval_uniform,
      F.wordBits_eq_ringBitDecomp, F.eval_wordGilboaReceiverSim_spvole n, BitString.ofList_ofFn,
      F.spvole.R.decodeVec_encodeVec, encGR, wordLinAdd_eq, pmf_norm])
    (fun _ Δ uB _ hp i => by
      rcases (by simpa [ProbComp.eval_bind, ProbComp.eval_pure] using hp : ∃ _ _, _ ∧ _) with
        ⟨_, _, _, _, rfl⟩
      linear_combination -CharTwo.add_self_eq_zero (uB i * Δ))

private theorem isEfficient_senderMultiTreeLayer1 {F : SilentVOLEFamily} (hF : F.IsEfficient) :
    F.senderMultiTreeLayer1.IsEfficient :=
  isEfficient_mkSVLayer1 hF (by
    have _ := GilboaVOLEFamily.isPPTOn_wordGilboaSenderSim hF.gilboa
    have _ := poly_wordLinAdd hF
    realize_ppt)
private theorem isEfficient_recvMultiTreeLayer1 {F : SilentVOLEFamily} (hF : F.IsEfficient) :
    F.recvMultiTreeLayer1.IsEfficient :=
  isEfficient_mkSVLayer1 hF (by
    have _ := isPPTOn_sampleListVec
    have _ := GilboaVOLEFamily.isPPTOn_wordGilboaReceiverSim hF.gilboa
    have _ := poly_wordLinAdd hF
    realize_ppt)

private noncomputable def liftMultiTreeDist {G V T : Type} (decG : List Bool → G)
    (mk : G → List V → T) (D : ℕ → WordVOLECorr × T → ProbComp Bool) :
    ℕ → List Bool × WordVOLECorr × List V → ProbComp Bool
  | 0, _ => pure false
  | n + 1, (aux, corr, spViews) => D n (corr, mk (decG aux) spViews)

private theorem isPPTOn_liftMultiTreeDist {G V T : Type} {eG : G ↪ List Bool} {eV : V ↪ List Bool}
    {eT : T ↪ List Bool} {decG : List Bool → G} (hdec : ComputableInPolyTime decG encBits eG)
    {mk : G → List V → T} (hmk : ComputableInPolyTime (fun p : G × List V => mk p.1 p.2)
      (encProd eG (encList eV)) eT) {D : ℕ → WordVOLECorr × T → ProbComp Bool}
    (hD : IsPPTOn (encProd encUnary (encProd encWordVOLECorr eT)) encBool fun p => D p.1 p.2) :
    IsPPTOn (encProd encUnary (encProd encBits (encProd encWordVOLECorr (encList eV)))) encBool
      fun p => liftMultiTreeDist decG mk D p.1 p.2 :=
  isPPTOn_natCases (f := liftMultiTreeDist decG mk D)
    (by realize_ppt [liftMultiTreeDist]) (by realize_ppt [liftMultiTreeDist])

private noncomputable def senderHyb1 (F : SilentVOLEFamily)
    (D : ℕ → WordVOLECorr × WordSilentVOLESenderTrace → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (ProbComp.uniform (R1 F n) >>= fun Δ =>
    ProbComp.uniform (Fin (T1 F n) → BitString (D2 F n)) >>= fun α =>
      ProbComp.uniform (Fin (T1 F n) → R1 F n) >>= fun uB =>
        gilboaSenderSim (F.gilboaGen n) (F.gilboa.otFam.simOTS n) uB >>= fun g =>
          svToLayer1SenderDist (G2 F n) (L2 F n) (F.spvole.otFam.ot (n + 1)) (H1 F n) α
            (F.typedSenderDist D n) (g, voleSample uB g.v
              (toDelta (F.ringBitDecomp n).pow2 ((F.ringBitDecomp n).bits Δ))))

/-- Uniform strict-PPT `F_sVOLE` corrupted VOLE-Sender indistinguishability for 3-layer Forward
Silent-VOLE over an exact-width characteristic-2 dyadic commutative ring family
(`F.spvole.R.bitLen (n + 1) = n + 1`, with polynomially bounded `2 ^ F.spvole.d (n + 1)`): given
the novel sampled-input Base-OT assumptions `F.gilboa.otFam.SampledOTSenderInd` and
`F.spvole.otFam.toBaseOTFamily.SampledOTRecvInd` (under semi-honest declared-transcript /
declared-state `BaseOTScheme` semantics) and `PseudorandomGenerator F.spvole.generator
F.spvole.genLen`, every uniform strict-PPT distinguisher `D` has negligible
`fsVoleCorruptSenderAdvantage` against `F.fsSenderSim`, with no PRG1 or dual-LPN assumption. -/
theorem negligible_fsVoleCorruptSender_of_sampledOTSenderInd_sampledOTRecvInd_prg
    {F : SilentVOLEFamily} (hF : F.IsEfficient) (hOT1 : F.gilboa.otFam.SampledOTSenderInd)
    (hOT2 : F.spvole.otFam.toBaseOTFamily.SampledOTRecvInd)
    (hPRG2 : PseudorandomGenerator F.spvole.generator F.spvole.genLen)
    {D : ℕ → WordVOLECorr × WordSilentVOLESenderTrace → ProbComp Bool}
    (hD : IsPPTOn encSilentVOLESenderInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      fsVoleCorruptSenderAdvantage (F.realization n) (F.fsSenderSim n) (F.typedSenderDist D n) := by
  let dOT := F.svWordToLayer1OTSenderDist D
  let g1 n := senderHyb1 F D n
  let gId n :=
    ProbComp.eval (fsVoleCorruptSenderIdeal _ (F.fsSenderSim n) >>= F.typedSenderDist D n)
  have _ := hOT1 F.svLayer1OTSample (isPPTOn_svLayer1OTSample hF) dOT
    (isPPTOn_svWordToLayer1OTSenderDist hF hD)
  have _ : Negligible fun n => Game.advantage (g1 n) (gId n) := by
    convert (ExecSPVOLEFamily.multiTree_spvole_corruptSender_negligible_of_sampledOTRecvInd_prg
      hF.spvole hF.code F.senderMultiTreeLayer1 (isEfficient_senderMultiTreeLayer1 hF) hOT2 hPRG2
      (isPPTOn_liftMultiTreeDist (mk := WordSilentVOLESenderTrace.mk)
        decWordGilboaSenderView.computableInPolyTime (by polytime) hD)).shift 1 using 2
    dsimp only [g1, gId, senderHyb1, fsSenderSim]
    rw [silentVole_fsSender_eval_hyb1_eq, ← silentVole_fsSender_eval_ideal_eq]
    congr 1 <;>
    · simp only [senderMultiTreeLayer1, mkSVLayer1, liftMultiTreeDist,
        decWordGilboaSenderView.decode_enc, typedSenderDist, encodeSenderTrace, encGS, pmf_norm,
        ProbComp.eval_uniform]
      pmf_swap
  have hle (n : ℕ) : fsVoleCorruptSenderAdvantage (F.realization n) (F.fsSenderSim n)
      (F.typedSenderDist D n) ≤
      Game.advantage (F.gilboa.otFam.sampledOTSenderRealGame F.svLayer1OTSample dOT n)
        (F.gilboa.otFam.sampledOTSenderIdealGame F.svLayer1OTSample dOT n) +
      Game.advantage (g1 n) (gId n) := by
    unfold fsVoleCorruptSenderAdvantage realization
    rw [silentVole_fsSender_eval_real_eq]
    refine (Game.advantage_triangle _ (g1 n) _).trans (add_le_add (le_of_eq ?_) le_rfl)
    congr 1 <;>
    · simp only [g1, senderHyb1, dOT, BaseOTFamily.sampledOTSenderRealGame,
        BaseOTFamily.sampledOTSenderIdealGame, svWordToLayer1OTSenderDist, eval_svLayer1OTSample_eq,
        decSVLayer1OTAux.decode_enc, F.gilboa.otFam.decodePairs_encodePairs,
        F.gilboa.otFam.decodeMsgs_ofFn, BitString.ofList_ofFn, F.spvole.R.decodeVec_encodeVec,
        ofList_getD_alphas, pmf_norm, ProbComp.eval_uniform]
      refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
        congrArg (PMF.bind _) (funext fun _ => ?_)))
      first
      | simpa only [ProbComp.eval_bind] using gilboaBaseVole_eval_sender_real_eq _ _ _ _ _ _
      | simpa only [ProbComp.eval_bind] using gilboaBaseVole_eval_sender_sim_eq _ _ _ _ _ _
  negligible using hle

section RecvHybrids
variable (F : SilentVOLEFamily)
  (D : ℕ → WordVOLECorr × WordSilentVOLEReceiverTrace → ProbComp Bool)

private noncomputable abbrev bindR1 (n : ℕ) (g : R1 F n → Game) : Game :=
  (PMF.uniformOfFintype (R1 F n)).bind fun Δ => g Δ
private noncomputable abbrev svPRGAdv (n : ℕ) :
    PRG.Adversary (Fin (F.gilboa.t n) → F.gilboa.R.Carrier n) :=
  fun v => ProbComp.eval (F.svWordToLayer1PRG1Dist D n (F.gilboa.R.encodeVec n v))

private noncomputable def recvPrg1HybGame (n k : ℕ) : Game :=
  bindR1 F n fun Δ => if Δ ≠ 0 then ProbComp.eval (
    ProbComp.uniform (Fin (T1 F n) → BitString (D2 F n)) >>= fun α =>
    ProbComp.uniform (Fin (T1 F n) → R1 F n) >>= fun uB =>
    ProbComp.uniform (Fin (D1 F n) → F.gilboa.Seed n) >>= fun kAct =>
    F.gilboa.otFam.simOTR n ((F.ringBitDecomp n).bits Δ) kAct >>= fun trR =>
    OracleComp.pi (Game.hybridFamily (svReal F n) (svIdeal F n) k) >>= fun opp =>
    svL1Recv F D n α (gilboaHybOut (F.ringBitDecomp n).pow2 (F.gilboaGen n)
      ((F.ringBitDecomp n).bits Δ) uB kAct trR opp))
  else PMF.pure false
private noncomputable def recvRealAt (n : ℕ) (Δ : R1 F n) : Game :=
  ProbComp.eval (ProbComp.uniform (Fin (T1 F n) → BitString (D2 F n)) >>= fun α =>
    ProbComp.uniform (Fin (T1 F n) → R1 F n) >>= fun uB =>
    gilboaBaseVoleExec (F.ringBitDecomp n).pow2 (F.gilboaGen n) (F.gilboa.otFam.ot n)
      ((F.ringBitDecomp n).bits Δ) uB >>= fun g => svL1Recv F D n α (g.corr, g.receiverView))
private noncomputable def recvHyb1At (n : ℕ) (Δ : R1 F n) : Game :=
  ProbComp.eval (ProbComp.uniform (Fin (T1 F n) → BitString (D2 F n)) >>= fun α =>
    ProbComp.uniform (Fin (T1 F n) → R1 F n) >>= fun uB =>
    ProbComp.uniform (Fin (T1 F n) → R1 F n) >>= fun wB =>
    gilboaReceiverSim (F.gilboaGen n) (F.gilboa.otFam.simOTR n) ((F.ringBitDecomp n).bits Δ) wB >>=
      fun gR => let Δ' := toDelta (F.ringBitDecomp n).pow2 ((F.ringBitDecomp n).bits Δ)
      svL1Recv F D n α (⟨uB, fun j => wB j + uB j * Δ', Δ', wB⟩, gR))
private noncomputable def recvHyb2At (n : ℕ) (Δ : R1 F n) : Game :=
  ringDualLPNReal (H1 F n) (ProbComp.uniform (Fin (T1 F n) → R1 F n))
    (svToRingDualLPNDist (F.ringBitDecomp n) (F.gilboaGen n) (F.gilboa.otFam.simOTR n) (G2 F n)
      (L2 F n) (F.spvole.otFam.simOTS (n + 1)) (H1 F n) (F.typedRecvDist D n) Δ)

private theorem eval_svPRG1_slot_bind (n : ℕ) (isIdeal : Bool) :
    (if isIdeal then PRG.Generator.idealExperiment (svPRGAdv F D n)
      else (F.gilboa.G n).realExperiment (svPRGAdv F D n)) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (D1 F n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => F.recvPrg1HybGame D n (if isIdeal then j + 1 else j) := by
  let pSrc : ProbComp (Fin (T1 F n) → R1 F n) :=
    if isIdeal then ProbComp.uniform _ else F.gilboaGen n <$> ProbComp.uniform (F.gilboa.Seed n)
  rw [show (if isIdeal then PRG.Generator.idealExperiment (svPRGAdv F D n)
      else (F.gilboa.G n).realExperiment (svPRGAdv F D n)) = (ProbComp.eval pSrc).bind
        (fun v => ProbComp.eval (F.svWordToLayer1PRG1Dist D n (encV F n v))) by
    cases isIdeal <;>
    · simp only [pSrc, PRG.Generator.realExperiment, PRG.Generator.idealExperiment,
        PRG.Generator.outputDist, Bool.false_eq_true, ↓reduceIte, ← F.map_vecRingIso_uniform,
        ← F.map_vecRingIso_gilboaG, ProbComp.eval_map, ProbComp.eval_uniform, PMF.bind_map]
      exact congrArg _ (funext fun _ => by simp [F.encodeVec_vecRingIso])]
  simp only [svWordToLayer1PRG1Dist, F.spvole.R.decodeVec_encodeVec]
  refine Game.eval_bind_sampleUniformInterval_elim n (ProbComp.eval pSrc) _ _ (fun _ => rfl)
    fun j => ?_
  simp only [recvPrg1HybGame, bindR1, j.isLt, ↓reduceDIte, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  pmf_swap with Δ
  by_cases h0 : Δ = 0
  · simp [h0, PMF.bind_const]
  · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, gilboaToPRGDist, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    pmf_swap with αv
    pmf_swap with uB
    pmf_swap with kAct
    pmf_swap with trR
    cases isIdeal
    · simpa only [pSrc, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind] using
        Game.eval_piSlotDistinguisher_real (svReal F n) (svIdeal F n) _ j
    · simpa only [pSrc, ↓reduceIte, ProbComp.eval_bind] using
        Game.eval_piSlotDistinguisher_ideal (svReal F n) (svIdeal F n) _ j

private theorem recv_layer1_prg1_hybrid_le (n : ℕ) :
    Game.advantage (F.recvPrg1HybGame D n 0) (F.recvPrg1HybGame D n (D1 F n)) ≤
      (D1 F n : ℝ≥0) * Game.advantage ((F.gilboa.G n).realExperiment (svPRGAdv F D n))
        (PRG.Generator.idealExperiment (svPRGAdv F D n)) + ((2 : ℝ≥0) ^ n)⁻¹ := by
  have hR := eval_svPRG1_slot_bind F D n false
  have hI := eval_svPRG1_slot_bind F D n true
  simp only [Bool.false_eq_true, ↓reduceIte] at hR hI
  rw [hR, hI]
  exact Game.advantage_hybrid_interval_le (D1 F n) n (F.recvPrg1HybGame D n)
end RecvHybrids

private theorem recv_layer1_negligible {F : SilentVOLEFamily} (hF : F.IsEfficient)
    (hOT1 : F.gilboa.otFam.SampledOTRecvInd) (hPRG1 : F.gilboa.WordPRGSecure)
    {D : ℕ → WordVOLECorr × WordSilentVOLEReceiverTrace → ProbComp Bool}
    (hD : IsPPTOn encSilentVOLERecvInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      Game.advantage (bindR1 F n (recvRealAt F D n)) (bindR1 F n (recvHyb1At F D n)) := by
  let dOT := F.svWordToLayer1OTRecvDist D
  let eOT n := Game.advantage (F.gilboa.otFam.sampledOTRecvRealGame F.svLayer1OTSample dOT n)
    (F.gilboa.otFam.sampledOTRecvIdealGame F.svLayer1OTSample dOT n)
  have _ : Negligible eOT := hOT1 F.svLayer1OTSample (isPPTOn_svLayer1OTSample hF) dOT
    (isPPTOn_svWordToLayer1OTRecvDist hF hD)
  have _ := (PRG.Family.secure_iff_indistinguishable _ _).mp hPRG1 (svPRGAdv F D)
    ⟨_, isPPTOn_svWordToLayer1PRG1Dist hF hD, fun _ _ => rfl⟩
  have _ := hF.gilboa.ot.d.polynomiallyBounded
  have hle (n : ℕ) : Game.advantage (bindR1 F n (recvRealAt F D n))
      (bindR1 F n (recvHyb1At F D n)) ≤ ((2 : ℝ≥0) ^ (n + 1))⁻¹ + (eOT n + ((D1 F n : ℝ≥0) *
      Game.advantage ((F.gilboa.G n).realExperiment (svPRGAdv F D n))
        (PRG.Generator.idealExperiment (svPRGAdv F D n)) + ((2 : ℝ≥0) ^ n)⁻¹)) := by
    refine (Game.advantage_bind_split_bad (PMF.uniformOfFintype (R1 F n)) (fun Δ => decide (Δ = 0))
        (fun Δ => decide (Δ ≠ 0)) _ _ (fun _ _ _ => by simp_all)).trans (add_le_add (by
      simpa [Game.advantage_pure_false, Fintype.card_congr (F.spvole.R.equiv (n + 1)),
        F.spvole.hbitLen] using Game.advantage_bind_uniformOfFintype_of_ne_le (0 : R1 F n)
        (fun Δ => PMF.pure (decide (Δ = 0))) (PMF.pure false) (fun _ h => by simp [h])) ?_)
    simp only [decide_eq_true_eq]
    refine (Game.advantage_triangle _ (F.recvPrg1HybGame D n 0) _).trans
      (add_le_add (le_of_eq ?_) ?_)
    · congr 1 <;>
      · simp only [bindR1, recvRealAt, recvPrg1HybGame, Game.hybridFamily_zero, dOT,
          BaseOTFamily.sampledOTRecvRealGame, BaseOTFamily.sampledOTRecvIdealGame,
          svWordToLayer1OTRecvDist, eval_svLayer1OTSample_eq, decSVLayer1OTAux.decode_enc,
          F.spvole.R.decodeElem_encodeElem, F.gilboa.otFam.decodePairs_encodePairs,
          F.gilboa.otFam.decodeMsgs_ofFn, BitString.ofList_ofFn, F.spvole.R.decodeVec_encodeVec,
          ofList_getD_alphas, pmf_norm, ProbComp.eval_uniform]
        refine congrArg (PMF.bind _) (funext fun Δ => by
          rcases eq_or_ne Δ 0 with rfl | h0
          · simp [PMF.bind_const]
          · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
            refine congrArg (PMF.bind _) (funext fun _ =>
              congrArg (PMF.bind _) (funext fun _ => ?_))
            first
            | simpa only [ProbComp.eval_bind] using gilboaBaseVole_eval_recv_real_eq ..
            | simpa only [pmf_norm, ProbComp.eval_uniform] using
                (gilboaBaseVole_eval_recv_otSim_eq ..).symm)
    · refine (congrArg (Game.advantage _) ?_).trans_le (recv_layer1_prg1_hybrid_le F D n)
      dsimp only [recvPrg1HybGame, bindR1]
      refine congrArg (PMF.bind _) (funext fun Δ => by
        split_ifs with h0
        · simpa only [recvHyb1At, Game.hybridFamily_self, pmf_norm, ProbComp.eval_uniform]
            using congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
              (gilboaHyb_ideal_eq_sim _ _ _ _ _ ((F.ringBitDecomp n).exists_true_of_ne_zero h0)
                _).symm))
        · rfl)
  negligible using hle

/-- Uniform strict-PPT `F_sVOLE` corrupted VOLE-Receiver indistinguishability for 3-layer Forward
Silent-VOLE over an exact-width characteristic-2 dyadic commutative ring family
(`F.spvole.R.bitLen (n + 1) = n + 1`, with polynomially bounded `2 ^ F.spvole.d (n + 1)` and block
depth alignment `hdepth : ∀ n, F.code.blockDepth (n + 1) = F.spvole.d (n + 1)`): given the novel
sampled-input Base-OT assumptions `F.gilboa.otFam.SampledOTRecvInd` and
`F.spvole.otFam.toBaseOTFamily.SampledOTSenderInd` (under semi-honest declared-transcript /
declared-state `BaseOTScheme` semantics), `F.gilboa.WordPRGSecure`, and `F.code.RingDualLPN`,
every uniform strict-PPT distinguisher `D` has negligible `fsVoleCorruptReceiverAdvantage` against
`F.fsReceiverSim`, with no Layer-2 PPRF assumption. -/
theorem negligible_fsVoleCorruptRecv_of_sampledOTRecvInd_sampledOTSenderInd_prg_lpn
    {F : SilentVOLEFamily} (hF : F.IsEfficient)
    (hdepth : ∀ n, F.code.blockDepth (n + 1) = F.spvole.d (n + 1))
    (hOT1 : F.gilboa.otFam.SampledOTRecvInd) (hPRG1 : F.gilboa.WordPRGSecure)
    (hOT2 : F.spvole.otFam.toBaseOTFamily.SampledOTSenderInd) (hLPN : F.code.RingDualLPN)
    {D : ℕ → WordVOLECorr × WordSilentVOLEReceiverTrace → ProbComp Bool}
    (hD : IsPPTOn encSilentVOLERecvInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      fsVoleCorruptReceiverAdvantage (F.realization n) (F.fsReceiverSim n)
        (F.typedRecvDist D n) := by
  let g1 n := bindR1 F n (recvHyb1At F D n)
  let g2 n := bindR1 F n (recvHyb2At F D n)
  let red := F.svWordToRingDualLPNDist D
  have _ := recv_layer1_negligible hF hOT1 hPRG1 hD
  have _ := (hLPN red (isPPTOn_svWordToRingDualLPNDist hF hD)).shift 1
  have _ : Negligible fun n => Game.advantage (g1 n) (g2 n) := by
    convert (ExecSPVOLEFamily.multiTree_spvole_corruptReceiver_negligible_of_sampledOTSenderInd
      hF.spvole hF.code F.recvMultiTreeLayer1 (isEfficient_recvMultiTreeLayer1 hF) hOT2
      (isPPTOn_liftMultiTreeDist (mk := WordSilentVOLEReceiverTrace.mk)
        decWordGilboaReceiverView.computableInPolyTime (by polytime) hD)).shift 1 using 2
    simp only [g1, g2, bindR1, recvHyb1At, recvHyb2At, ringDualLPNReal,
      silentVole_fsRecv_eval_hyb1_eq, ← silentVole_fsRecv_eval_hyb2_eq]
    congr 1 <;>
    · simp only [recvMultiTreeLayer1, mkSVLayer1, liftMultiTreeDist,
        decWordGilboaReceiverView.decode_enc, typedRecvDist, encodeReceiverTrace, encGR, pmf_norm,
        ProbComp.eval_uniform]
      pmf_swap
  have hle (n : ℕ) : fsVoleCorruptReceiverAdvantage (F.realization n) (F.fsReceiverSim n)
      (F.typedRecvDist D n) ≤ Game.advantage (bindR1 F n (recvRealAt F D n)) (g1 n) +
      Game.advantage (g1 n) (g2 n) + Game.advantage (F.code.ringDualLPNRealGame red (n + 1))
        (F.code.ringDualLPNIdealGame red (n + 1)) := by
    unfold fsVoleCorruptReceiverAdvantage realization fsReceiverSim
    rw [silentVole_fsRecv_eval_real_eq, silentVole_fsRecv_eval_ideal_eq]
    game_trans [g1 n, g2 n] using [le_rfl, le_rfl, le_rfl]
    refine add_le_add le_rfl (le_of_eq ?_)
    rw [← F.code.ringDualLPN_bridge_advantage_of_eq red (n + 1) (D2 F n) (hdepth n)]
    congr 1 <;>
    · simp only [g2, bindR1, recvHyb2At, red, ringDualLPNReal, ringDualLPNIdeal,
        svWordToRingDualLPNDist, F.spvole.R.decodeVec_encodeVec, pmf_norm, ProbComp.eval_uniform]
      pmf_swap
  negligible using hle

/-! ## 5. Growing-Parameter Non-Vacuity Witness -/

private noncomputable abbrev witnessIdealOT (d : ℕ → ℕ) {Msg : ℕ → Type} {len : ℕ → ℕ}
    {msgEquiv : ∀ n, Msg n ≃ BitString (len n)} : BaseOTFamily Msg len msgEquiv :=
  { d := d, ot := fun n => idealBaseOTScheme (d n) ([] : List Bool) []
    simOTS := fun _ _ => pure [], simOTR := fun _ _ _ => pure []
    wordSimOTS := fun _ _ => pure [], wordSimOTR := fun _ _ _ => pure []
    eval_wordSimOTS_eq := fun _ _ => rfl, eval_wordSimOTR_eq := fun _ _ _ => rfl }

private def witnessSVCode : RegularRingCode (bitVecRingFamilyOf id) :=
  ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun n _ _ => [List.replicate n true]⟩

private noncomputable def witnessSVFam (g : List Bool → List Bool) (len : ℕ → ℕ)
    (hl : ∀ s, (g s).length = len s.length) (hd : ∀ n, 2 * n ≤ len n) : SilentVOLEFamily :=
  { gilboa :=
      { R := bitVecRingFamily, charTwo := bitVecRingFamily_charTwo, Seed := bitVecRingFamily.Carrier
        seedLen := (· + 1), seedEquiv := bitVecRingFamily.equiv, otFam := witnessIdealOT (· + 1)
        t := fun _ => 1, pow2 := fun _ i => Pi.single i (1 : ZMod 2)
        wordPow2 := fun n => BitString.listSingles (n + 1)
        wordPow2_eq := fun n => (bitVecRingFamily_encodeVec_single n).symm
        G := fun _ => ⟨fun s _ => s⟩, wordG := fun n s => [BitString.listRow (n + 1) 0 s]
        wordG_eq := fun n s => by
          rw [BitString.listRow_zero, BitString.ofList_ofFn]
          rfl }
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
    code := witnessSVCode, ringIso := fun _ => RingEquiv.refl _, hEnc := fun _ _ => rfl
    decomp := bitVecBitDecomp, hdecompD := fun _ => rfl, hpow2 := fun _ _ => rfl
    hblocks := fun _ => rfl }

private theorem witnessSVFam_isEfficient {g : List Bool → List Bool} {len : ℕ → ℕ}
    (hgl : ∀ s, (g s).length = len s.length) (hd : ∀ n, 2 * n ≤ len n)
    (hg : ComputableInPolyTime g encBits encBits) : (witnessSVFam g len hgl hd).IsEfficient := by
  have hR := bitVecRingFamilyOf_isEfficient (len := id) (by polytime)
  refine ⟨⟨bitVecRingFamily_isEfficient, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
    ⟨⟨hR, PolynomiallyBounded.const 2, hg, ⟨?_, by polytime, ?_, ?_⟩⟩, ?_⟩,
    ⟨hR, ?_, ?_, ?_, ?_, PolynomiallyBounded.const 2⟩, bitVecBitDecomp_isEfficient⟩
  all_goals realize_ppt [witnessSVFam, witnessIdealOT, witnessSVCode]

private theorem witnessSVCode_ringDualLPN : witnessSVCode.RingDualLPN := fun D _ => by
  have h0 (n : ℕ) : Game.advantage (witnessSVCode.ringDualLPNRealGame D n)
      (witnessSVCode.ringDualLPNIdealGame D n) = 0 := by
    rw [← witnessSVCode.ringDualLPN_bridge_advantage D n]
    have h1 : (bitVecRingFamilyOf id).decodeElem n (List.replicate n true) = 1 :=
      funext fun j => by
        change BitString.bitEquiv.symm ((List.replicate n true).getD j.val false) = 1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
        simp only [Option.getD_some, List.getElem_replicate]
        rfl
    have hmul (α : Fin 1 → BitString 1) (u : Fin 1 → (bitVecRingFamilyOf id).Carrier n) :
        witnessSVCode.parityCheckMatrix n *ᵥ regularSparseVec α u = u := funext fun i => by
      fin_cases i
      simp only [Matrix.mulVec, dotProduct, RegularRingCode.parityCheckMatrix,
        RegularRingCode.parityCheckMatrixAt, regularSparseVec, packBlocks, witnessSVCode,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, h1, one_mul]
      change (∑ i : Fin (1 * 2 ^ 1), if ((blockIndexEquiv 1 1).symm i).2 =
        α ((blockIndexEquiv 1 1).symm i).1 then u ((blockIndexEquiv 1 1).symm i).1 else 0) = u 0
      rw [← Equiv.sum_comp (blockIndexEquiv 1 1), Fintype.sum_prod_type]
      simp
    simp only [ringDualLPNReal, ringDualLPNIdeal, pmf_norm, ProbComp.eval_uniform]
    simp_rw [show ∀ (α : Fin (witnessSVCode.blocks n) → BitString (witnessSVCode.blockDepth n))
        (u : Fin (witnessSVCode.blocks n) → (bitVecRingFamilyOf id).Carrier n),
        witnessSVCode.parityCheckMatrix n *ᵥ regularSparseVec α u = u from hmul]
    rw [PMF.bind_const]
    exact Game.advantage_self _
  simp [h0]

/-- Growing-parameter uniform non-vacuity witness on `bitVecRingFamily` / `bitVecRingFamilyOf id`
certifying input-reading PPT distinguishers, both word simulators, and both `F_sVOLE` headlines. -/
private example :
    let dS := fun (_ : ℕ) (p : WordVOLECorr × WordSilentVOLESenderTrace) =>
      pure ((p.1.u.getD 0 []).getD 0 false ^^ (p.2.gilboa.v.getD 0 []).getD 0 false)
    let dR := fun (_ : ℕ) (p : WordVOLECorr × WordSilentVOLEReceiverTrace) =>
      pure ((p.1.w.getD 0 []).getD 0 false ^^ (p.2.gilboa.w.getD 0 []).getD 0 false)
    let F0 := witnessSVFam (fun s => s ++ s) (fun n => 2 * n)
      (fun s => by simp [two_mul]) (fun _ => le_rfl)
    IsPPTOn encSilentVOLESenderInput encBool (fun p => dS p.1 p.2) ∧
    IsPPTOn encSilentVOLERecvInput encBool (fun p => dR p.1 p.2) ∧
    IsPPTOn encUnary (encProd (encProd (encList encBits) (encList encBits))
      encWordSilentVOLESenderTrace) F0.wordSilentVoleFsSenderSim ∧
    IsPPTOn (encProd encUnary encBits) (encProd (encList encBits) encWordSilentVOLEReceiverTrace)
      (fun p => F0.wordSilentVoleFsReceiverSim p.1 p.2) ∧
    (∀ (g : List Bool → List Bool) (len : ℕ → ℕ) (hPRG : PseudorandomGenerator g len)
        (hd : ∀ n, 2 * n ≤ len n), let F := witnessSVFam g len hPRG.length_eq hd
      ∀ D, IsPPTOn encSilentVOLESenderInput encBool (fun p => D p.1 p.2) → Negligible fun n =>
        fsVoleCorruptSenderAdvantage (F.realization n) (F.fsSenderSim n) (F.typedSenderDist D n)) ∧
    (∀ D, IsPPTOn encSilentVOLERecvInput encBool (fun p => D p.1 p.2) → Negligible fun n =>
      fsVoleCorruptReceiverAdvantage (F0.realization n) (F0.fsReceiverSim n)
        (F0.typedRecvDist D n)) := by
  intro dS dR F0
  have hF0 : F0.IsEfficient := witnessSVFam_isEfficient _ _ (by polytime)
  have hPRG1 : F0.gilboa.WordPRGSecure := (PRG.Family.secure_iff_indistinguishable _ _).mpr
    fun A _ => by
      have heq n : (F0.gilboa.G n).realExperiment (A n) = PRG.Generator.idealExperiment (A n) := by
        simp only [PRG.Generator.realExperiment, PRG.Generator.idealExperiment,
          PRG.Generator.outputDist, pmf_norm]
        relabel_uniform (Equiv.funUnique (Fin 1) (bitVecRingFamily.Carrier n)).symm with s
      simp [heq]
  have hS {M L E} (d) : (@witnessIdealOT d M L E).SampledOTSenderInd :=
    BaseOTFamily.sampledOTSenderInd_of_ideal _ _ _ (fun _ => rfl) fun _ _ => rfl
  have hR {M L E} (d) : (@witnessIdealOT d M L E).SampledOTRecvInd :=
    BaseOTFamily.sampledOTRecvInd_of_ideal _ _ _ (fun _ => rfl) fun _ _ _ => rfl
  refine ⟨by realize_ppt [dS], by realize_ppt [dR], isPPTOn_wordSilentVoleFsSenderSim hF0,
    isPPTOn_wordSilentVoleFsReceiverSim hF0, fun g len hPRG hd D hD =>
      negligible_fsVoleCorruptSender_of_sampledOTSenderInd_sampledOTRecvInd_prg
        (witnessSVFam_isEfficient hPRG.length_eq hd hPRG.polyTime) (hS _) (hR _) hPRG hD,
    fun D hD => negligible_fsVoleCorruptRecv_of_sampledOTRecvInd_sampledOTSenderInd_prg_lpn hF0
      (fun _ => rfl) (hR _) hPRG1 (hS _) witnessSVCode_ringDualLPN hD⟩

end SilentVOLEFamily

end Cslib.Crypto.Protocols.VOLE
