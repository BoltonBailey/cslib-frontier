/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import Cslib.Crypto.Primitives.PRG.Asymptotic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Protocols.OT.BaseOT.Uniform
public import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE.ForwardSecurity
public import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE.UniformBase
public import CslibFrontier.Languages.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Game.HybridInterval
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Uniform Strict-PPT Asymptotic Security of Forward Gilboa Base-VOLE

Lifts the concrete characteristic-2 Forward-Gilboa Base-VOLE protocol and reductions from
`CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE.lean` and
`CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE/ForwardSecurity.lean` to uniform asymptotic
families (`GilboaVOLEFamily`) over `BitRingFamily` and `BaseOTFamily`
(`CslibFrontier/Crypto/Protocols/OT/BaseOT/Uniform.lean`,
`CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE/UniformBase.lean`):

1. **Word-level records and encodings (`WordGilboaSenderView`, `WordGilboaReceiverView`,
   `encWordGilboaSenderView`, `encWordGilboaReceiverView`, `encGilboaSenderInput`,
   `encGilboaRecvInput`, `BitRingFamily.vecEncoding`):** framed multi-tape encodings for
   Forward-Gilboa views, ring vectors, and distinguisher inputs.
2. **Uniform reductions (`gilboaWordToOTSenderDist`, `gilboaWordToOTRecvDist`,
   `gilboaWordToPRGDist`):** directly apply the concrete reductions `gilboaToOTSenderDist`,
   `gilboaToOTRecvDist`, and `gilboaToPRGDist` (with bounded-rejection slot sampling
   `ProbComp.sampleUniformInterval (F.otFam.d n) n`) and are certified uniform strict-PPT via
   `IsPPTOn` (`isPPTOn_gilboaWordToOTSenderDist`, `isPPTOn_gilboaWordToOTRecvDist`,
   `isPPTOn_gilboaWordToPRGDist`).
3. **Uniform simulators (`wordGilboaSenderSim`, `wordGilboaReceiverSim`):** word-level
   realizations proved distributionally equal to `gilboaSenderSim` and `gilboaReceiverSim` and
   certified uniform strict-PPT (`isPPTOn_wordGilboaSenderSim`, `isPPTOn_wordGilboaReceiverSim`).
4. **Asymptotic headlines (`negligible_corruptSenderAdvantage_of_randSeedOTSenderInd`,
   `negligible_corruptReceiverAdvantage_of_randSeedOTRecvInd_of_exists_true`):** along every
   deterministic polynomial-time input schedule `(δ, u)`, derive `Negligible` distinguishing
   advantages in the declared-transcript / declared-state comparison games from the novel
   randomized-seed Base-OT assumptions (`BaseOTFamily.RandSeedOTSenderInd`,
   `BaseOTFamily.RandSeedOTRecvInd`) and the standard word-realized PRG assumption
   `GilboaVOLEFamily.WordPRGSecure`. An inline growing-parameter non-vacuity witness at the end of
   this file instantiates both headlines and both simulator certificates.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.WordGilboaSenderView`,
  `Cslib.Crypto.Protocols.VOLE.WordGilboaReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.encWordGilboaSenderView`,
  `Cslib.Crypto.Protocols.VOLE.decWordGilboaSenderView`,
  `Cslib.Crypto.Protocols.VOLE.encWordGilboaReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.decWordGilboaReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.encGilboaSenderInput`,
  `Cslib.Crypto.Protocols.VOLE.encGilboaRecvInput`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.vecEncoding`: word-level Forward-Gilboa view records,
  framed multi-tape encodings, and total polynomial-time decoders.
* `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.IsEfficient`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.WordPRGSecure`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.encodeSenderView`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.encodeReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.typedDelta`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.typedU`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.typedSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.typedRecvDist`: uniform forward family and bridges.
* `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.gilboaWordToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.gilboaWordToOTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.gilboaWordToPRGDist`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.wordGilboaSenderSim`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.wordGilboaReceiverSim`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.wordGilboaOTViews`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.wordGilboaPRGSample`: uniform forward reductions,
  word simulators, and shared Layer-1 word helpers.

## Main results

* `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.wordGilboaOTViews_eq`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.eval_wordGilboaPRGSample_eq`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.eval_wordGilboaSenderSim_eq`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.eval_wordGilboaReceiverSim_eq`: distributional
  and word-level agreement for the shared Layer-1 helpers and word simulators.
* `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.poly_wordGilboaOTViews`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.isPPTOn_wordGilboaPRGSample`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.isPPTOn_gilboaWordToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.isPPTOn_gilboaWordToOTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.isPPTOn_gilboaWordToPRGDist`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.isPPTOn_wordGilboaSenderSim`,
  `Cslib.Crypto.Protocols.VOLE.GilboaVOLEFamily.isPPTOn_wordGilboaReceiverSim`: uniform strict-PPT
  and polynomial-time certificates for the shared helpers, forward reductions, and simulators.
* `GilboaVOLEFamily.negligible_corruptSenderAdvantage_of_randSeedOTSenderInd`,
  `GilboaVOLEFamily.negligible_corruptReceiverAdvantage_of_randSeedOTRecvInd_of_exists_true`:
  uniform asymptotic Forward-Gilboa Base-VOLE security headlines (shortened prefix to stay
  within 100 columns).
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.OT Cslib.Probability
open Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ## 1. Word-Level Forward-Gilboa Records and Framed Encodings -/

section WordRecords

/-- Word-encoded corrupted VOLE-Sender view for Forward Gilboa Base-VOLE. -/
@[ext] structure WordGilboaSenderView where
  /-- Sender input vector `u`. -/
  u : List (List Bool)
  /-- Seed pairs `k`. -/
  k : List WordMsgPair
  /-- OT-Sender transcript. -/
  trOT : List Bool
  /-- Sender share `v`. -/
  v : List (List Bool)
  deriving DecidableEq

/-- Word-encoded corrupted VOLE-Receiver view for Forward Gilboa Base-VOLE. -/
@[ext] structure WordGilboaReceiverView where
  /-- Receiver choice bits `δ`. -/
  δ : List Bool
  /-- Receiver chosen seeds `kAct`. -/
  kAct : List (List Bool)
  /-- OT-Receiver transcript. -/
  trOT : List Bool
  /-- Correction words `cw`. -/
  cw : List (List (List Bool))
  /-- Receiver share `w`. -/
  w : List (List Bool)
  deriving DecidableEq

/-- Framed encoding and total polynomial-time decoder for `WordGilboaSenderView` in field order
`u, k, trOT, v`: `u`, `k`, and `trOT` are length-framed via `encProd`, and `v` is the trailing
`encList encBits` field. -/
dec_structure encWordGilboaSenderView decWordGilboaSenderView : WordGilboaSenderView where
  u : (Decoder.list Decoder.bits),
  k : (Decoder.list ((Decoder.pair Decoder.bits Decoder.bits).map (enc' := encWordMsgPair)
        (fun p => ⟨p.1, p.2⟩) (fun x => (x.m0, x.m1)) (fun _ => rfl) (fun _ => rfl))),
  trOT : Decoder.bits, v : (Decoder.list Decoder.bits)

/-- Framed encoding and total polynomial-time decoder for `WordGilboaReceiverView` in field order
`δ, kAct, trOT, cw, w`: the first four fields are length-framed via `encProd`, and `w` is
trailing. -/
dec_structure encWordGilboaReceiverView decWordGilboaReceiverView : WordGilboaReceiverView where
  δ : Decoder.bits, kAct : (Decoder.list Decoder.bits), trOT : Decoder.bits,
  cw : (Decoder.list (Decoder.list Decoder.bits)), w : (Decoder.list Decoder.bits)

/-- Framed encoding of `(1ⁿ, (WordGilboaSenderView, WordVOLECorr))`: `n` (`encUnary`) is
length-framed via `encProd` ahead of the `encProd`-framed view/correlation pair. -/
abbrev encGilboaSenderInput :
    ℕ × (WordGilboaSenderView × WordVOLECorr) ↪ List Bool :=
  encProd encUnary (encProd encWordGilboaSenderView encWordVOLECorr)

/-- Framed encoding of `(1ⁿ, (WordVOLECorr, WordGilboaReceiverView))`: `n` (`encUnary`) is
length-framed via `encProd` ahead of the `encProd`-framed correlation/view pair. -/
abbrev encGilboaRecvInput :
    ℕ × (WordVOLECorr × WordGilboaReceiverView) ↪ List Bool :=
  encProd encUnary (encProd encWordVOLECorr encWordGilboaReceiverView)

/-- Canonical bit-list vector encoding packaged as an injective `Function.Embedding`. -/
@[expose] def BitRingFamily.vecEncoding (R : BitRingFamily) (n k : ℕ) :
    (Fin k → R.Carrier n) ↪ List (List Bool) where
  toFun := R.encodeVec n
  inj' _ _ h := funext fun j =>
    (R.equiv n).injective (List.ofFn_injective (congrFun (List.ofFn_injective h) j))

end WordRecords

/-! ## 2. Uniform Forward-Gilboa Family, Reductions, and Simulators -/

/-- Uniform asymptotic Forward-Gilboa Base-VOLE family over a characteristic-2 `BitRingFamily`,
a growing `BaseOTFamily`, and a word-realized PRG family `G`. -/
structure GilboaVOLEFamily where
  /-- Growing characteristic-2 dyadic ring family. -/
  R : BitRingFamily
  /-- Characteristic-2 proof at every parameter `n`. -/
  [charTwo : ∀ n, CharP (R.Carrier n) 2]
  /-- PRG seed / OT message type family. -/
  Seed : ℕ → Type
  /-- Finiteness of `Seed n`. -/
  [seedFintype : ∀ n, Fintype (Seed n)]
  /-- Seed bit-length at parameter `n`. -/
  seedLen : ℕ → ℕ
  /-- Canonical bijection `Seed n ≃ BitString (seedLen n)`. -/
  seedEquiv : ∀ n, Seed n ≃ BitString (seedLen n)
  /-- Batch Base-OT family over `Seed n`. -/
  otFam : BaseOTFamily Seed seedLen seedEquiv
  /-- VOLE length `t n`. -/
  t : ℕ → ℕ
  /-- Bit-basis vector `pow2 n : Fin (d n) → R.Carrier n`. -/
  pow2 : ∀ n, Fin (otFam.d n) → R.Carrier n
  /-- Word-level basis list matching `pow2 n`. -/
  wordPow2 : ℕ → List (List Bool)
  /-- Agreement of `wordPow2` with `pow2`. -/
  wordPow2_eq : ∀ n, wordPow2 n = R.encodeVec n (pow2 n)
  /-- PRG family mapping `Seed n` to `Fin (t n) → R.Carrier n`. -/
  G : PRG.Family Seed (fun n => Fin (t n) → R.Carrier n)
  /-- Word-level PRG evaluation on canonical seed words. -/
  wordG : ℕ → List Bool → List (List Bool)
  /-- Agreement of `wordG` with `G`. -/
  wordG_eq : ∀ n (s : Seed n),
    wordG n (List.ofFn (seedEquiv n s)) = R.encodeVec n (G n s)

attribute [instance] GilboaVOLEFamily.charTwo GilboaVOLEFamily.seedFintype

namespace GilboaVOLEFamily

/-- `F.Seed n` is nonempty at every parameter `n`, via `F.seedEquiv n`. -/
instance instNonemptySeed (F : GilboaVOLEFamily) (n : ℕ) : Nonempty (F.Seed n) :=
  ⟨(F.seedEquiv n).symm 0⟩

/-- Uniform strict-PPT efficiency bundle for a `GilboaVOLEFamily`. -/
structure IsEfficient (F : GilboaVOLEFamily) : Prop where
  /-- Ring arithmetic is polynomial-time. -/
  ring : F.R.IsEfficient
  /-- Base-OT family is uniform strict-PPT. -/
  ot : F.otFam.IsEfficient
  /-- `t` is unary-polytime computable. -/
  t : ComputableInPolyTime F.t encUnary encUnary
  /-- `wordPow2` is polytime computable. -/
  wordPow2 : ComputableInPolyTime F.wordPow2 encUnary (encList encBits)
  /-- `wordG` is polytime computable. -/
  wordG : ComputableInPolyTime (fun p : ℕ × List Bool => F.wordG p.1 p.2)
    (encProd encUnary encBits) (encList encBits)

/-- Word-realized asymptotic PRG security of `F.G` ([BonehShoup2023], Attack Game 3.1 and
Definition 3.1, pp. 46–47): every uniform strict-PPT word distinguisher reading
`(1ⁿ, F.R.vecEncoding n (F.t n) v)` has negligible distinguishing advantage between `(F.G n) s`
for uniform `s : F.Seed n` and a uniform output in `Fin (F.t n) → F.R.Carrier n`.

Deviations from [BonehShoup2023] Definition 3.1: adversaries are uniform strict-PPT word programs
reading `(1ⁿ, F.R.vecEncoding n (F.t n) v)` on finite typed outputs `Fin (F.t n) → F.R.Carrier n`
rather than arbitrary efficient algorithms on fixed bit-string spaces, and no stretch or efficiency
requirement on `F.G` is bundled inside `WordPRGSecure` itself (deterministic polynomial-time
evaluation `wordG` is carried separately by `F.IsEfficient`). -/
@[expose] def WordPRGSecure (F : GilboaVOLEFamily) : Prop :=
  F.G.Secure fun A =>
    ∃ W : ℕ → List (List Bool) → ProbComp Bool,
      IsPPTOn encWordVecInput encBool (fun p => W p.1 p.2) ∧
      ∀ n v, A n v = ProbComp.eval (W n (F.R.vecEncoding n (F.t n) v))

/-- Encode a typed `GilboaSenderView` into `WordGilboaSenderView`. -/
@[expose] def encodeSenderView (F : GilboaVOLEFamily) (n : ℕ)
    (v : GilboaSenderView (F.otFam.d n) (F.t n) (F.R.Carrier n) (F.Seed n) (List Bool)) :
    WordGilboaSenderView :=
  ⟨F.R.encodeVec n v.u, F.otFam.encodePairs n v.otPairs, v.trOT, F.R.encodeVec n v.v⟩

/-- Encode a typed `GilboaReceiverView` into `WordGilboaReceiverView`. -/
@[expose] def encodeReceiverView (F : GilboaVOLEFamily) (n : ℕ)
    (v : GilboaReceiverView (F.otFam.d n) (F.t n) (F.R.Carrier n) (F.Seed n) (List Bool)) :
    WordGilboaReceiverView :=
  ⟨List.ofFn v.deltaBits, List.ofFn fun i => List.ofFn (F.seedEquiv n (v.otChosen i)),
    v.trOT, List.ofFn fun i => F.R.encodeVec n (v.cw i), F.R.encodeVec n v.w⟩

/-- Typed choice bits decoded from a word schedule `δ : ℕ → List Bool`. -/
@[expose] def typedDelta (F : GilboaVOLEFamily) (δ : ℕ → List Bool) (n : ℕ) :
    Fin (F.otFam.d n) → Bool :=
  BitString.ofList (F.otFam.d n) (δ n)

/-- Typed sender vector decoded from a word schedule `u : ℕ → List (List Bool)`. -/
@[expose] def typedU (F : GilboaVOLEFamily) (u : ℕ → List (List Bool)) (n : ℕ) :
    Fin (F.t n) → F.R.Carrier n :=
  F.R.decodeVec n (F.t n) (u n)

/-- Bridge from a word-level sender distinguisher `D` to a typed `GilboaBaseVOLE` distinguisher. -/
@[expose] def typedSenderDist (F : GilboaVOLEFamily)
    (D : ℕ → WordGilboaSenderView × WordVOLECorr → ProbComp Bool) (n : ℕ) :
    GilboaSenderView (F.otFam.d n) (F.t n) (F.R.Carrier n) (F.Seed n) (List Bool) ×
      VOLECorrelation (F.R.Carrier n) (F.t n) → ProbComp Bool :=
  fun p => D n (F.encodeSenderView n p.1, F.R.encodeVOLECorr n p.2)

/-- Bridge from a word-level receiver distinguisher `D` to a typed `GilboaBaseVOLE` distinguisher.
-/
@[expose] def typedRecvDist (F : GilboaVOLEFamily)
    (D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool) (n : ℕ) :
    VOLECorrelation (F.R.Carrier n) (F.t n) ×
      GilboaReceiverView (F.otFam.d n) (F.t n) (F.R.Carrier n) (F.Seed n) (List Bool) →
      ProbComp Bool :=
  fun p => D n (F.R.encodeVOLECorr n p.1, F.encodeReceiverView n p.2)

/-- Uniform corrupted-Sender OT reduction directly applying `gilboaToOTSenderDist`. -/
@[expose] def gilboaWordToOTSenderDist (F : GilboaVOLEFamily)
    (δ : ℕ → List Bool) (u : ℕ → List (List Bool))
    (D : ℕ → WordGilboaSenderView × WordVOLECorr → ProbComp Bool)
    (n : ℕ) (chal : WordOTSenderChal) : ProbComp Bool :=
  gilboaToOTSenderDist (F.pow2 n) (F.G n) (F.typedDelta δ n) (F.typedU u n)
    (F.typedSenderDist D n) (F.otFam.decodePairs n chal.m)
    (chal.trS, F.otFam.decodeMsgs n chal.chosen)

/-- Uniform corrupted-Receiver OT reduction directly applying `gilboaToOTRecvDist`. -/
@[expose] def gilboaWordToOTRecvDist (F : GilboaVOLEFamily)
    (δ : ℕ → List Bool) (u : ℕ → List (List Bool))
    (D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool)
    (n : ℕ) (chal : WordOTRecvChal) : ProbComp Bool :=
  gilboaToOTRecvDist (F.pow2 n) (F.G n) (F.typedDelta δ n) (F.typedU u n)
    (F.typedRecvDist D n) (F.otFam.decodePairs n chal.m)
    (F.otFam.decodeMsgs n chal.chosen, chal.trR)

/-- Uniform randomized-index PRG reduction directly applying `gilboaToPRGDist` at a slot drawn by
`ProbComp.sampleUniformInterval (F.otFam.d n) n`. -/
@[expose] noncomputable def gilboaWordToPRGDist (F : GilboaVOLEFamily)
    (δ : ℕ → List Bool) (u : ℕ → List (List Bool))
    (D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool)
    (n : ℕ) (vWord : List (List Bool)) : ProbComp Bool := do
  let j? ← ProbComp.sampleUniformInterval (F.otFam.d n) n
  match j? with
  | none => pure false
  | some j =>
    if hj : j < F.otFam.d n then
      gilboaToPRGDist (F.pow2 n) (F.G n) (F.typedDelta δ n) (F.typedU u n)
        (F.otFam.simOTR n) (F.typedRecvDist D n) ⟨j, hj⟩ (F.R.decodeVec n (F.t n) vWord)
    else pure false

private def wordGilboaComputeV (F : GilboaVOLEFamily) (n : ℕ) (k : List WordMsgPair) :
    List (List Bool) :=
  let evals := (List.range (F.otFam.d n)).map fun i => F.wordG n (k.getD i ⟨[], []⟩).m0
  (List.range (F.t n)).map fun j =>
    F.R.wordSum n (evals.map fun row => row.getD j (F.R.wordZero n))

private def wordGilboaCoreCW (F : GilboaVOLEFamily) (n : ℕ) (uC : List (List Bool))
    (actEvals oppEvals : List (List (List Bool))) : List (List (List Bool)) :=
  let z := F.R.wordZero n
  let pow2W := F.wordPow2 n
  (List.range (F.otFam.d n)).map fun i =>
    (List.range (F.t n)).map fun j =>
      F.R.wordAdd n
        (F.R.wordAdd n ((actEvals.getD i []).getD j z) ((oppEvals.getD i []).getD j z))
        (F.R.wordMul n (pow2W.getD i z) (uC.getD j z))

private def wordGilboaCoreV (F : GilboaVOLEFamily) (useOpp : Bool) (n : ℕ) (δC : List Bool)
    (actEvals oppEvals : List (List (List Bool))) : List (List Bool) :=
  let z := F.R.wordZero n
  (List.range (F.t n)).map fun j =>
    F.R.wordSum n ((List.range (F.otFam.d n)).map fun i =>
      if useOpp && δC.getD i false then (oppEvals.getD i []).getD j z
      else (actEvals.getD i []).getD j z)

private def wordGilboaCoreW (F : GilboaVOLEFamily) (n : ℕ) (δC : List Bool)
    (chEvals cw : List (List (List Bool))) : List (List Bool) :=
  let z := F.R.wordZero n
  (List.range (F.t n)).map fun j =>
    F.R.wordSum n ((List.range (F.otFam.d n)).map fun i =>
      let gi := (chEvals.getD i []).getD j z
      if δC.getD i false then F.R.wordAdd n gi ((cw.getD i []).getD j z) else gi)

/-- Unified Layer-1 Forward-Gilboa word core computing `(corr, cw)` from raw choice bits `δ`,
raw sender vector `u`, and pre-evaluated generator tables `(chEvals, actEvals, oppEvals)`. When
`useOpp = false` (real OT path), `v` sums `actEvals`; when `useOpp = true` (PRG hybrid path), `v`
selects `oppEvals` on active bits `δ i = true` and `actEvals` otherwise. -/
private def wordGilboaCore (F : GilboaVOLEFamily) (useOpp : Bool) (n : ℕ) (δ : List Bool)
    (u : List (List Bool)) (chEvals actEvals oppEvals : List (List (List Bool))) :
    WordVOLECorr × List (List (List Bool)) :=
  let δC := BitString.listRow (F.otFam.d n) 0 δ
  let uC := F.R.wordCanonVec n (F.t n) u
  let cw := wordGilboaCoreCW F n uC actEvals oppEvals
  (⟨uC, wordGilboaCoreV F useOpp n δC actEvals oppEvals,
      F.R.wordToDelta n (F.otFam.d n) (F.wordPow2 n) δC,
      wordGilboaCoreW F n δC chEvals cw⟩, cw)

private def wordGilboaSimCWStarRow (F : GilboaVOLEFamily) (n iStar : ℕ) (δ : List Bool)
    (evals : List (List (List Bool))) (w : List (List Bool)) (cwRand : List (List (List Bool))) :
    List (List Bool) :=
  (List.range (F.t n)).map fun j =>
    let rest := F.R.wordSum n ((List.range (F.otFam.d n)).map fun r =>
      let gr := (evals.getD r []).getD j (F.R.wordZero n)
      if r = iStar then gr
      else if δ.getD r false then
        F.R.wordAdd n gr ((cwRand.getD r []).getD j (F.R.wordZero n))
      else gr)
    F.R.wordAdd n (w.getD j (F.R.wordZero n)) rest

private def wordGilboaSimCW (F : GilboaVOLEFamily) (n : ℕ) (δ : List Bool)
    (kAct : List (List Bool)) (w : List (List Bool)) (cwRand : List (List (List Bool))) :
    List (List (List Bool)) :=
  ((List.range (F.otFam.d n)).find? fun i => δ.getD i false).elim cwRand fun iStar =>
    let evals := (List.range (F.otFam.d n)).map fun i => F.wordG n (kAct.getD i [])
    let starRow := wordGilboaSimCWStarRow F n iStar δ evals w cwRand
    (List.range (F.otFam.d n)).map fun i => if i = iStar then starRow else cwRand.getD i []

/-- Word-level corrupted VOLE-Sender simulator matching `gilboaSenderSim`. -/
noncomputable def wordGilboaSenderSim (F : GilboaVOLEFamily) (n : ℕ) (u : List (List Bool)) :
    ProbComp WordGilboaSenderView := do
  let k ← (List.range (F.otFam.d n)).mapM fun _ => do
    let s0 ← BitString.sampleList (F.seedLen n)
    let s1 ← BitString.sampleList (F.seedLen n)
    return WordMsgPair.mk s0 s1
  let trS ← F.otFam.wordSimOTS n k
  return ⟨F.R.wordCanonVec n (F.t n) u, k, trS, wordGilboaComputeV F n k⟩

/-- Word-level corrupted VOLE-Receiver simulator matching `gilboaReceiverSim`. -/
noncomputable def wordGilboaReceiverSim (F : GilboaVOLEFamily) (n : ℕ) (δ : List Bool)
    (w : List (List Bool)) : ProbComp WordGilboaReceiverView := do
  let kAct ← (List.range (F.otFam.d n)).mapM fun _ => BitString.sampleList (F.seedLen n)
  let δCanon := BitString.listRow (F.otFam.d n) 0 δ
  let trR ← F.otFam.wordSimOTR n δCanon kAct
  let cwRand ← (List.range (F.otFam.d n)).mapM fun _ =>
    (List.range (F.t n)).mapM fun _ => BitString.sampleList (F.R.bitLen n)
  let wCanon := F.R.wordCanonVec n (F.t n) w
  return ⟨δCanon, kAct, trR, wordGilboaSimCW F n δCanon kAct wCanon cwRand, wCanon⟩

private def wordGilboaHybOut (F : GilboaVOLEFamily) (n : ℕ) (δ : List Bool)
    (u : List (List Bool)) (kAct : List (List Bool)) (trR : List Bool)
    (oppVecs : List (List (List Bool))) : WordVOLECorr × WordGilboaReceiverView :=
  let δCanon := BitString.listRow (F.otFam.d n) 0 δ
  let actEvals := (List.range (F.otFam.d n)).map fun i => F.wordG n (kAct.getD i [])
  let core := F.wordGilboaCore true n δCanon u actEvals actEvals oppVecs
  (core.1, ⟨δCanon, kAct, trR, core.2, core.1.w⟩)

/-- Computes the canonical word-level `(corr, senderView, receiverView)` triple for Layer-1
Forward Gilboa Base-VOLE from raw choice bits `δ`, sender vector `u`, OT message pairs `m`,
chosen messages `chosen`, and OT transcript `tr`. -/
def wordGilboaOTViews (F : GilboaVOLEFamily) (n : ℕ) (δ : List Bool) (u : List (List Bool))
    (m : List WordMsgPair) (chosen : List (List Bool)) (tr : List Bool) :
    WordVOLECorr × WordGilboaSenderView × WordGilboaReceiverView :=
  let kCanon := F.otFam.wordCanonPairs n m
  let chosenCanon := F.otFam.wordCanonMsgs n chosen
  let δCanon := BitString.listRow (F.otFam.d n) 0 δ
  let gCh := (List.range (F.otFam.d n)).map fun i => F.wordG n (chosenCanon.getD i [])
  let g0 := (List.range (F.otFam.d n)).map fun i => F.wordG n (kCanon.getD i ⟨[], []⟩).m0
  let g1 := (List.range (F.otFam.d n)).map fun i => F.wordG n (kCanon.getD i ⟨[], []⟩).m1
  let core := F.wordGilboaCore false n δCanon u gCh g0 g1
  (core.1, ⟨core.1.u, kCanon, tr, core.1.v⟩, ⟨δCanon, chosenCanon, tr, core.2, core.1.w⟩)

private def wordGilboaOTSenderReduction (F : GilboaVOLEFamily) (δ : ℕ → List Bool)
    (u : ℕ → List (List Bool))
    (D : ℕ → WordGilboaSenderView × WordVOLECorr → ProbComp Bool)
    (n : ℕ) (chal : WordOTSenderChal) : ProbComp Bool :=
  let views := F.wordGilboaOTViews n (δ n) (u n) chal.m chal.chosen chal.trS
  D n (views.2.1, views.1)

private def wordGilboaOTRecvReduction (F : GilboaVOLEFamily) (δ : ℕ → List Bool)
    (u : ℕ → List (List Bool))
    (D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool)
    (n : ℕ) (chal : WordOTRecvChal) : ProbComp Bool :=
  let views := F.wordGilboaOTViews n (δ n) (u n) chal.m chal.chosen chal.trR
  D n (views.1, views.2.2)

/-- Samples the `d n` opposite-branch vectors for slot `j` in the Forward-Gilboa PRG hybrid:
uniform ring vectors for `i < j`, canonicalized `vWord` at `i = j`, and `F.wordG n` on fresh
seeds for `i > j`. -/
private noncomputable def wordGilboaPRGOpp (F : GilboaVOLEFamily) (n j : ℕ)
    (vWord : List (List Bool)) : ProbComp (List (List (List Bool))) :=
  let vCanon := F.R.wordCanonVec n (F.t n) vWord
  (List.range (F.otFam.d n)).mapM fun i =>
    if i < j then
      (List.range (F.t n)).mapM fun _ => BitString.sampleList (F.R.bitLen n)
    else if i = j then
      pure vCanon
    else do
      let s ← BitString.sampleList (F.seedLen n)
      return F.wordG n s

/-- Samples `(kAct, trR, opp)` for slot `j` of the Forward-Gilboa PRG hybrid and returns the
resulting word-level hybrid output `(corr, receiverView)` matching `gilboaHybOut`. -/
noncomputable def wordGilboaPRGSample (F : GilboaVOLEFamily) (n j : ℕ) (δ : List Bool)
    (u vWord : List (List Bool)) : ProbComp (WordVOLECorr × WordGilboaReceiverView) := do
  let kAct ← (List.range (F.otFam.d n)).mapM fun _ => BitString.sampleList (F.seedLen n)
  let δCanon := BitString.listRow (F.otFam.d n) 0 δ
  let trR ← F.otFam.wordSimOTR n δCanon kAct
  let oppVecs ← F.wordGilboaPRGOpp n j vWord
  return wordGilboaHybOut F n δCanon u kAct trR oppVecs

private noncomputable def wordGilboaPRGReduction (F : GilboaVOLEFamily) (δ : ℕ → List Bool)
    (u : ℕ → List (List Bool))
    (D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool)
    (n : ℕ) (vWord : List (List Bool)) : ProbComp Bool := do
  let j? ← ProbComp.sampleUniformInterval (F.otFam.d n) n
  match j? with
  | none => pure false
  | some j =>
    if j < F.otFam.d n then F.wordGilboaPRGSample n j (δ n) (u n) vWord >>= D n else pure false

/-! ## 3. Word-to-Typed Distributional Agreement -/

private theorem wordGMap_getD_eq (F : GilboaVOLEFamily) (n : ℕ)
    (seeds : Fin (F.otFam.d n) → F.Seed n) (i : Fin (F.otFam.d n)) (j : Fin (F.t n)) :
    ((((List.range (F.otFam.d n)).map fun l =>
        F.wordG n ((List.ofFn fun m => List.ofFn (F.seedEquiv n (seeds m))).getD l [])).getD
        i.val []).getD j.val (F.R.wordZero n)) =
      F.R.encodeElem n (F.G n (seeds i) j) := by
  simp [List.getD_eq_getElem?_getD, i.isLt, j.isLt, F.wordG_eq, BitRingFamily.encodeVec]

private theorem wordSumCol_eq (F : GilboaVOLEFamily) (n : ℕ) (wTerm : ℕ → ℕ → List Bool)
    (tTerm : Fin (F.otFam.d n) → Fin (F.t n) → F.R.Carrier n)
    (h : ∀ (j : Fin (F.t n)) (i : Fin (F.otFam.d n)),
      wTerm j.val i.val = F.R.encodeElem n (tTerm i j)) :
    ((List.range (F.t n)).map fun j =>
      F.R.wordSum n ((List.range (F.otFam.d n)).map (wTerm j))) =
      F.R.encodeVec n fun j => ∑ i, tTerm i j := by
  apply List.ext_getElem (by simp [BitRingFamily.encodeVec])
  intro j hj _
  have hj' : j < F.t n := by simpa using hj
  simpa [BitRingFamily.encodeVec] using
    F.R.wordSum_map_range_eq n (F.otFam.d n) (wTerm j) (fun i => tTerm i ⟨j, hj'⟩) (h ⟨j, hj'⟩)

private theorem wordGilboaComputeV_eq (F : GilboaVOLEFamily) (n : ℕ)
    (k : Fin (F.otFam.d n) → Bool → F.Seed n) :
    wordGilboaComputeV F n (F.otFam.encodePairs n k) =
      F.R.encodeVec n (gilboaComputeV (F.G n) k) := by
  unfold gilboaComputeV
  simpa only [wordGilboaComputeV, List.map_map, Function.comp_def] using
    wordSumCol_eq F n _ (fun i j => F.G n (k i false) j) fun j i => by
      simp [BaseOTFamily.encodePairs, List.getD_eq_getElem?_getD, i.isLt, j.isLt, F.wordG_eq,
        BitRingFamily.encodeVec]

private theorem wordG_map_ofFn (F : GilboaVOLEFamily) (n : ℕ)
    (seeds : Fin (F.otFam.d n) → F.Seed n) :
    ((List.range (F.otFam.d n)).map fun i =>
      F.wordG n ((List.ofFn fun r => List.ofFn (F.seedEquiv n (seeds r))).getD i [])) =
      List.ofFn fun i => F.R.encodeVec n (F.G n (seeds i)) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  simp [List.getD_eq_getElem?_getD, hi, F.wordG_eq]

/-- Canonical agreement of `wordGilboaCore` with the typed Forward-Gilboa correlation and
correction-word tables (for both `useOpp = false` OT execution and `useOpp = true` PRG hybrids). -/
private theorem wordGilboaCore_eq (F : GilboaVOLEFamily) (n : ℕ) (useOpp : Bool) (δW : List Bool)
    (uW : List (List Bool)) (chosen : Fin (F.otFam.d n) → F.Seed n)
    (a b : Fin (F.otFam.d n) → Fin (F.t n) → F.R.Carrier n) :
    let δ := BitString.ofList (F.otFam.d n) δW
    let u := F.R.decodeVec n (F.t n) uW
    let cw := fun i j => a i j + b i j + F.pow2 n i * u j
    F.wordGilboaCore useOpp n δW uW
        (List.ofFn fun i => F.R.encodeVec n (F.G n (chosen i)))
        (List.ofFn fun i => F.R.encodeVec n (a i))
        (List.ofFn fun i => F.R.encodeVec n (b i)) =
      (F.R.encodeVOLECorr n ⟨u, fun j => ∑ i, if useOpp && δ i then b i j else a i j,
          toDelta (F.pow2 n) δ, gilboaComputeW (F.G n) δ chosen cw⟩,
        List.ofFn fun i => F.R.encodeVec n (cw i)) := by
  intro δ u cw
  let aW := List.ofFn fun i => F.R.encodeVec n (a i)
  let bW := List.ofFn fun i => F.R.encodeVec n (b i)
  let cwW := List.ofFn fun i => F.R.encodeVec n (cw i)
  have hcw : wordGilboaCoreCW F n (F.R.encodeVec n u) aW bW = cwW := by
    apply List.ext_getElem (by simp [wordGilboaCoreCW, cwW])
    intro i hi _
    simp only [wordGilboaCoreCW, List.length_map, List.length_range] at hi
    simp only [wordGilboaCoreCW, cwW, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      F.wordPow2_eq]
    apply List.ext_getElem (by simp [BitRingFamily.encodeVec])
    intro j hj _
    simp only [List.length_map, List.length_range] at hj
    simp [aW, bW, cw, List.getD_eq_getElem?_getD, hi, hj, BitRingFamily.encodeVec,
      BitRingFamily.encodeElem, F.R.wordAdd_eq, F.R.wordMul_eq]
  have hv : wordGilboaCoreV F useOpp n (List.ofFn δ) aW bW =
      F.R.encodeVec n fun j => ∑ i, if useOpp && δ i then b i j else a i j :=
    wordSumCol_eq F n _ _ fun j i => by
      cases useOpp <;> cases hδ : δ i <;>
        simp [aW, bW, List.getD_eq_getElem?_getD, i.isLt, j.isLt, hδ, BitRingFamily.encodeVec]
  have hw : wordGilboaCoreW F n (List.ofFn δ)
      (List.ofFn fun i => F.R.encodeVec n (F.G n (chosen i))) cwW =
      F.R.encodeVec n (gilboaComputeW (F.G n) δ chosen cw) :=
    wordSumCol_eq F n _ (fun i j => F.G n (chosen i) j + if δ i then cw i j else 0) fun j i => by
      cases hδ : δ i <;>
        simp [cwW, List.getD_eq_getElem?_getD, i.isLt, j.isLt, hδ, BitRingFamily.encodeVec,
          BitRingFamily.encodeElem, F.R.wordAdd_eq]
  unfold wordGilboaCore BitRingFamily.encodeVOLECorr
  dsimp only
  rw [BitString.listRow_zero, F.R.wordCanonVec_eq, hcw, hv, hw, F.wordPow2_eq, F.R.wordToDelta_eq]

/-- Canonical agreement of `wordGilboaOTViews` with the typed Forward-Gilboa correlation,
sender view, and receiver view. -/
theorem wordGilboaOTViews_eq (F : GilboaVOLEFamily) (n : ℕ) (δW : List Bool)
    (uW : List (List Bool)) (m : List WordMsgPair) (chosen : List (List Bool)) (tr : List Bool) :
    let k := F.otFam.decodePairs n m
    let ch := F.otFam.decodeMsgs n chosen
    let δ := BitString.ofList (F.otFam.d n) δW
    let u := F.R.decodeVec n (F.t n) uW
    let cw := gilboaCorrectionWords (F.pow2 n) (F.G n) k u
    let v := gilboaComputeV (F.G n) k
    let w := gilboaComputeW (F.G n) δ ch cw
    F.wordGilboaOTViews n δW uW m chosen tr =
      (F.R.encodeVOLECorr n ⟨u, v, toDelta (F.pow2 n) δ, w⟩,
        F.encodeSenderView n ⟨u, k, tr, v⟩,
        F.encodeReceiverView n ⟨δ, ch, tr, cw, w⟩) := by
  have hgMap (b : Bool) : ((List.range (F.otFam.d n)).map fun i => F.wordG n
      (let pr := (F.otFam.wordCanonPairs n m).getD i ⟨[], []⟩
       if b then pr.m1 else pr.m0)) =
      List.ofFn fun i => F.R.encodeVec n (F.G n (F.otFam.decodePairs n m i b)) := by
    rw [F.otFam.wordCanonPairs_eq]
    apply List.ext_getElem (by simp)
    intro i hi _
    have hi' : i < F.otFam.d n := by simpa using hi
    cases b <;> simp [BaseOTFamily.encodePairs, List.getD_eq_getElem?_getD, hi', F.wordG_eq]
  have hg0 := hgMap false
  have hg1 := hgMap true
  simp only [Bool.false_eq_true, ↓reduceIte] at hg0
  simp only [↓reduceIte] at hg1
  unfold wordGilboaOTViews encodeSenderView encodeReceiverView
  dsimp only
  rw [F.otFam.wordCanonMsgs_eq, BitString.listRow_zero, wordG_map_ofFn, hg0, hg1,
    wordGilboaCore_eq]
  simp only [F.otFam.wordCanonPairs_eq, BitString.ofList_ofFn, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, BitRingFamily.encodeVOLECorr]
  rfl

private theorem find?_range_eq_find?_finRange {d : ℕ} (δ : Fin d → Bool) :
    ((List.range d).find? fun i => (List.ofFn δ).getD i false) =
      ((List.finRange d).find? fun i => δ i).map Fin.val := by
  have hrg : List.range d = (List.finRange d).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [hrg, List.find?_map]
  have heq : (fun i : Fin d => (List.ofFn δ).getD i.val false) = δ := by
    funext i
    simp [List.getD_eq_getElem?_getD, i.isLt]
  simp only [Function.comp_def]
  rw [heq]

private theorem wordGilboaSimCWStarRow_eq (F : GilboaVOLEFamily) (n : ℕ)
    (iStar : Fin (F.otFam.d n)) (δ : Fin (F.otFam.d n) → Bool)
    (kAct : Fin (F.otFam.d n) → F.Seed n) (w : Fin (F.t n) → F.R.Carrier n)
    (cwRand : Fin (F.otFam.d n) → Fin (F.t n) → F.R.Carrier n) :
    wordGilboaSimCWStarRow F n iStar.val (List.ofFn δ)
      ((List.range (F.otFam.d n)).map fun l =>
        F.wordG n ((List.ofFn fun m => List.ofFn (F.seedEquiv n (kAct m))).getD l []))
      (F.R.encodeVec n w) (List.ofFn fun l => F.R.encodeVec n (cwRand l)) =
      F.R.encodeVec n (fun j => w j + (∑ l : Fin (F.otFam.d n), F.G n (kAct l) j) +
        ∑ l ∈ Finset.univ.erase iStar, if δ l then cwRand l j else 0) := by
  apply List.ext_getElem (by simp [wordGilboaSimCWStarRow, BitRingFamily.encodeVec])
  intro j hj _
  simp only [wordGilboaSimCWStarRow, List.length_map, List.length_range] at hj
  simp only [wordGilboaSimCWStarRow, BitRingFamily.encodeVec, List.getElem_map, List.getElem_range,
    List.getElem_ofFn]
  rw [F.R.wordSum_map_range_eq n (F.otFam.d n) _
    (fun r => F.G n (kAct r) ⟨j, hj⟩ + if r = iStar then 0 else if δ r then cwRand r ⟨j, hj⟩ else 0)
    fun r => by
      rw [wordGMap_getD_eq F n kAct r ⟨j, hj⟩]
      by_cases hri : r = iStar
      · simp [hri]
      · have hval : r.val ≠ iStar.val := fun h => hri (Fin.ext h)
        cases hδ : δ r <;>
          simp [hri, hval, hδ, List.getD_eq_getElem?_getD, r.isLt, hj, BitRingFamily.encodeElem,
            F.R.wordAdd_eq]]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, ↓reduceDIte, Option.getD_some,
    BitRingFamily.encodeElem, F.R.wordAdd_eq]
  congr 1
  rw [Finset.sum_add_distrib,
    ← Finset.add_sum_erase Finset.univ
      (fun r => if r = iStar then 0 else if δ r then cwRand r ⟨j, hj⟩ else 0)
      (Finset.mem_univ iStar)]
  simp only [↓reduceIte, zero_add, add_assoc]
  refine congrArg (F.R.equiv n) (congrArg (w ⟨j, hj⟩ + ·)
    (congrArg ((∑ x, (F.G n) (kAct x) ⟨j, hj⟩) + ·)
      (Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_erase.mp hr).1])))

private theorem wordGilboaSimCW_eq (F : GilboaVOLEFamily) (n : ℕ)
    (δ : Fin (F.otFam.d n) → Bool) (kAct : Fin (F.otFam.d n) → F.Seed n)
    (w : Fin (F.t n) → F.R.Carrier n) (cwRand : Fin (F.otFam.d n) → Fin (F.t n) → F.R.Carrier n) :
    wordGilboaSimCW F n (List.ofFn δ)
      (List.ofFn fun i => List.ofFn (F.seedEquiv n (kAct i)))
      (F.R.encodeVec n w) (List.ofFn fun i => F.R.encodeVec n (cwRand i)) =
      List.ofFn fun i => F.R.encodeVec n (gilboaSimCW (F.G n) δ kAct w cwRand i) := by
  unfold wordGilboaSimCW gilboaSimCW
  rw [find?_range_eq_find?_finRange]
  cases hfind : (List.finRange (F.otFam.d n)).find? fun i => δ i with
  | none => rfl
  | some iStar =>
    simp only [Option.map_some, Option.elim_some]
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    by_cases hEq : i = iStar.val
    · have hi' : (⟨i, hi⟩ : Fin (F.otFam.d n)) = iStar := Fin.ext hEq
      simp only [hEq, ↓reduceIte]
      exact wordGilboaSimCWStarRow_eq F n iStar δ kAct w cwRand
    · have hi' : (⟨i, hi⟩ : Fin (F.otFam.d n)) ≠ iStar := fun h => hEq (congrArg Fin.val h)
      simp [hEq, hi', List.getD_eq_getElem?_getD, hi]

private theorem wordGilboaHybOut_eq (F : GilboaVOLEFamily) (n : ℕ)
    (δ : Fin (F.otFam.d n) → Bool) (uW : List (List Bool))
    (kAct : Fin (F.otFam.d n) → F.Seed n) (trR : List Bool)
    (oppVecs : Fin (F.otFam.d n) → Fin (F.t n) → F.R.Carrier n) :
    wordGilboaHybOut F n (List.ofFn δ) uW
      (List.ofFn fun i => List.ofFn (F.seedEquiv n (kAct i))) trR
      (List.ofFn fun i => F.R.encodeVec n (oppVecs i)) =
    let h := gilboaHybOut (F.pow2 n) (F.G n) δ (F.R.decodeVec n (F.t n) uW) kAct trR oppVecs
    (F.R.encodeVOLECorr n h.1, F.encodeReceiverView n h.2) := by
  unfold wordGilboaHybOut gilboaHybOut encodeReceiverView
  dsimp only
  rw [BitString.listRow_zero, BitString.ofList_ofFn, wordG_map_ofFn, wordGilboaCore_eq]
  simp only [BitString.ofList_ofFn, Bool.true_and, BitRingFamily.encodeVOLECorr,
    funext (gilboaHyb_v_eq (F.pow2 n) (F.G n) δ (F.R.decodeVec n (F.t n) uW) kAct oppVecs)]

private theorem eval_wordGilboaOTSenderReduction_eq (F : GilboaVOLEFamily)
    (δ : ℕ → List Bool) (u : ℕ → List (List Bool))
    (D : ℕ → WordGilboaSenderView × WordVOLECorr → ProbComp Bool)
    (n : ℕ) (chal : WordOTSenderChal) :
    ProbComp.eval (wordGilboaOTSenderReduction F δ u D n chal) =
      ProbComp.eval (F.gilboaWordToOTSenderDist δ u D n chal) := by
  unfold wordGilboaOTSenderReduction gilboaWordToOTSenderDist gilboaToOTSenderDist typedSenderDist
  rw [wordGilboaOTViews_eq]
  rfl

private theorem eval_wordGilboaOTRecvReduction_eq (F : GilboaVOLEFamily)
    (δ : ℕ → List Bool) (u : ℕ → List (List Bool))
    (D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool)
    (n : ℕ) (chal : WordOTRecvChal) :
    ProbComp.eval (wordGilboaOTRecvReduction F δ u D n chal) =
      ProbComp.eval (F.gilboaWordToOTRecvDist δ u D n chal) := by
  unfold wordGilboaOTRecvReduction gilboaWordToOTRecvDist gilboaToOTRecvDist typedRecvDist
  rw [wordGilboaOTViews_eq]
  rfl

/-- Sampling a fresh seed word and applying `F.wordG n` matches the encoded real PRG distribution
`(F.G n <$> ProbComp.uniform (F.Seed n))`. -/
private theorem eval_wordGilboaPRG_realSlot (F : GilboaVOLEFamily) (n : ℕ) :
    ProbComp.eval (do
      let s ← BitString.sampleList (F.seedLen n)
      return F.wordG n s) =
      (ProbComp.eval (F.G n <$> ProbComp.uniform (F.Seed n))).map (F.R.encodeVec n) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform,
    PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [show (fun x => PMF.pure (F.wordG n (List.ofFn x))) =
      PMF.pure ∘ (fun x => F.wordG n (List.ofFn x)) from rfl, PMF.bind_pure_comp]
  relabel_uniform (F.seedEquiv n) with s
  simp [F.wordG_eq]

/-- Distributional agreement of `wordGilboaPRGSample` with the encoded slot-`j` PRG hybrid
sampling `gilboaHybOut`. -/
theorem eval_wordGilboaPRGSample_eq (F : GilboaVOLEFamily) (n : ℕ) {j : ℕ}
    (hj : j < F.otFam.d n) (δ : List Bool) (u vWord : List (List Bool)) :
    ProbComp.eval (F.wordGilboaPRGSample n j δ u vWord) =
      (ProbComp.eval do
        let kAct ← ProbComp.uniform (Fin (F.otFam.d n) → F.Seed n)
        let trR ← F.otFam.simOTR n (BitString.ofList (F.otFam.d n) δ) kAct
        let opp ← OracleComp.pi (Function.update
          (Game.hybridFamily
            (fun _ : Fin (F.otFam.d n) => F.G n <$> ProbComp.uniform (F.Seed n))
            (fun _ : Fin (F.otFam.d n) => ProbComp.uniform (Fin (F.t n) → F.R.Carrier n)) j)
          ⟨j, hj⟩ (pure (F.R.decodeVec n (F.t n) vWord)))
        return gilboaHybOut (F.pow2 n) (F.G n) (BitString.ofList (F.otFam.d n) δ)
          (F.R.decodeVec n (F.t n) u) kAct trR opp).map fun h =>
        (F.R.encodeVOLECorr n h.1, F.encodeReceiverView n h.2) := by
  unfold wordGilboaPRGSample wordGilboaPRGOpp
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    F.otFam.eval_sampleMsgs_eq_uniform, PMF.bind_map, Function.comp_def, BitString.listRow_zero,
    F.otFam.eval_wordSimOTR_eq]
  refine congrArg (PMF.bind _) (funext fun kAct => congrArg (PMF.bind _) (funext fun trR => ?_))
  rw [Game.eval_mapM_range_hybrid_eq_pi_update hj
    (tReal := fun _ : Fin (F.otFam.d n) => F.G n <$> ProbComp.uniform (F.Seed n))
    (tSim := fun _ : Fin (F.otFam.d n) => ProbComp.uniform (Fin (F.t n) → F.R.Carrier n))
    (tChal := pure (F.R.decodeVec n (F.t n) vWord))
    (enc := F.R.encodeVec n)
    (hSim := fun _ _ => F.R.eval_sampleVec_eq_uniform n (F.t n))
    (hChal := by simp only [F.R.wordCanonVec_eq, ProbComp.eval_pure, PMF.pure_map])
    (hReal := fun _ _ => eval_wordGilboaPRG_realSlot F n), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun opp => ?_)
  simp only [Function.comp_def, PMF.pure_map, wordGilboaHybOut_eq]

private theorem eval_wordGilboaPRGReduction_eq (F : GilboaVOLEFamily)
    (δ : ℕ → List Bool) (u : ℕ → List (List Bool))
    (D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool)
    (n : ℕ) (vWord : List (List Bool)) :
    ProbComp.eval (wordGilboaPRGReduction F δ u D n vWord) =
      ProbComp.eval (F.gilboaWordToPRGDist δ u D n vWord) := by
  unfold wordGilboaPRGReduction gilboaWordToPRGDist
  simp only [ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun | none => rfl | some j => ?_)
  by_cases hj : j < F.otFam.d n
  · simp only [hj, ↓reduceIte, ↓reduceDIte, gilboaToPRGDist, F.eval_wordGilboaPRGSample_eq n hj,
      pmf_norm]
    refine congrArg (PMF.bind _) (funext fun kAct => congrArg (PMF.bind _) (funext fun trR => ?_))
    simpa only [pmf_norm, typedRecvDist, typedDelta, typedU] using
      (Game.eval_piSlotDistinguisher _ _
        (fun opp => F.typedRecvDist D n (gilboaHybOut (F.pow2 n) (F.G n) (F.typedDelta δ n)
          (F.typedU u n) kAct trR opp)) ⟨j, hj⟩ (pure (F.R.decodeVec n (F.t n) vWord))).symm
  · simp [hj]

/-- Distributional equality of `wordGilboaSenderSim` with `gilboaSenderSim`. -/
theorem eval_wordGilboaSenderSim_eq (F : GilboaVOLEFamily) (n : ℕ) (u : List (List Bool)) :
    ProbComp.eval (F.wordGilboaSenderSim n u) =
      (ProbComp.eval (gilboaSenderSim (F.G n) (F.otFam.simOTS n) (F.R.decodeVec n (F.t n) u))).map
        (F.encodeSenderView n) := by
  unfold wordGilboaSenderSim gilboaSenderSim
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    F.otFam.eval_samplePairs_eq_uniform, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun k => ?_)
  dsimp only [Function.comp_def]
  have hsim : ProbComp.eval (F.otFam.wordSimOTS n (F.otFam.encodePairs n k)) =
      ProbComp.eval (F.otFam.simOTS n k) := F.otFam.eval_wordSimOTS_eq n k
  rw [hsim]
  refine congrArg (PMF.bind _) (funext fun trS => ?_)
  simp only [PMF.pure_map, F.R.wordCanonVec_eq, wordGilboaComputeV_eq, encodeSenderView]

/-- Distributional equality of `wordGilboaReceiverSim` with `gilboaReceiverSim`. -/
theorem eval_wordGilboaReceiverSim_eq (F : GilboaVOLEFamily) (n : ℕ) (δ : List Bool)
    (w : List (List Bool)) :
    ProbComp.eval (F.wordGilboaReceiverSim n δ w) =
      (ProbComp.eval (gilboaReceiverSim (F.G n) (F.otFam.simOTR n)
        (BitString.ofList (F.otFam.d n) δ) (F.R.decodeVec n (F.t n) w))).map
        (F.encodeReceiverView n) := by
  unfold wordGilboaReceiverSim gilboaReceiverSim
  have hcw : ProbComp.eval ((List.range (F.otFam.d n)).mapM fun _ =>
        (List.range (F.t n)).mapM fun _ => BitString.sampleList (F.R.bitLen n)) =
      (ProbComp.eval (ProbComp.uniform (Fin (F.otFam.d n) → Fin (F.t n) → F.R.Carrier n))).map
        fun f => List.ofFn fun i => F.R.encodeVec n (f i) := by
    rw [Game.eval_mapM_range_eq_pi_map _ (fun _ : Fin (F.otFam.d n) =>
          ProbComp.uniform (Fin (F.t n) → F.R.Carrier n)) (F.R.encodeVec n) fun _ =>
          F.R.eval_sampleVec_eq_uniform n (F.t n)]
    simp [ProbComp.eval_pi, ProbComp.eval_uniform, PMF.pi_uniformOfFintype]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    F.otFam.eval_sampleMsgs_eq_uniform, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun kAct => ?_)
  dsimp only [Function.comp_def]
  rw [BitString.listRow_zero, F.otFam.eval_wordSimOTR_eq]
  refine congrArg (PMF.bind _) (funext fun trR => ?_)
  rw [hcw, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun cwRand => ?_)
  simp only [Function.comp_def, PMF.pure_map, F.R.wordCanonVec_eq, wordGilboaSimCW_eq,
    encodeReceiverView]

/-! ## 4. Uniform Strict-PPT Certificates -/

private theorem poly_wordGilboaComputeV {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {k : α → List WordMsgPair}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hk : ComputableInPolyTime k encIn (encList encWordMsgPair)) :
    ComputableInPolyTime (fun a => wordGilboaComputeV F (param a) (k a))
      encIn (encList encBits) := by
  have _ := hF.wordG; have _ := hF.ring.wordZero; have _ := hF.ot.d; have _ := hF.t
  have hevals : ComputableInPolyTime (fun a => (List.range (F.otFam.d (param a))).map fun i =>
      F.wordG (param a) ((k a).getD i ⟨[], []⟩).m0) encIn (encList (encList encBits)) :=
    ComputableInPolyTime.mapWithInput (by polytime) (by polytime)
  unfold wordGilboaComputeV; dsimp only
  exact ComputableInPolyTime.mapWithInput (by polytime)
    (BitRingFamily.poly_wordSum hF.ring (by polytime)
      (ComputableInPolyTime.mapWithInput (hevals.comp (by polytime)) (by polytime)))

private theorem poly_wordGMap {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {seeds : α → List (List Bool)}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hseeds : ComputableInPolyTime seeds encIn (encList encBits)) :
    ComputableInPolyTime (fun a => (List.range (F.otFam.d (param a))).map fun i =>
      F.wordG (param a) ((seeds a).getD i [])) encIn (encList (encList encBits)) := by
  have _ := hF.wordG
  have _ := hF.ot.d
  exact ComputableInPolyTime.mapWithInput (by polytime) (by polytime)

/-- Polynomial-time certificate for `wordGilboaCore`. -/
private theorem poly_wordGilboaCore {F : GilboaVOLEFamily} (hF : F.IsEfficient) (useOpp : Bool)
    {α : Type} {encIn : α ↪ List Bool} {param : α → ℕ} {δ : α → List Bool}
    {u : α → List (List Bool)} {chEvals actEvals oppEvals : α → List (List (List Bool))}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hδ : ComputableInPolyTime δ encIn encBits)
    (hu : ComputableInPolyTime u encIn (encList encBits))
    (hch : ComputableInPolyTime chEvals encIn (encList (encList encBits)))
    (hact : ComputableInPolyTime actEvals encIn (encList (encList encBits)))
    (hopp : ComputableInPolyTime oppEvals encIn (encList (encList encBits))) :
    ComputableInPolyTime (fun a => F.wordGilboaCore useOpp (param a) (δ a) (u a) (chEvals a)
      (actEvals a) (oppEvals a)) encIn (encProd encWordVOLECorr (encList (encList encBits))) := by
  have ⟨_, _, _, _, _⟩ := hF.ring
  have _ := hF.ot.d
  have _ := hF.t
  have _ := hF.wordPow2
  have hδC : ComputableInPolyTime (fun a => BitString.listRow (F.otFam.d (param a)) 0 (δ a))
      encIn encBits := by polytime
  have _ := BitRingFamily.poly_wordCanonVec hF.ring hparam (hF.t.comp hparam) hu
  have _ : ComputableInPolyTime (fun a => wordGilboaCoreCW F (param a)
        (F.R.wordCanonVec (param a) (F.t (param a)) (u a)) (actEvals a) (oppEvals a))
      encIn (encList (encList encBits)) :=
    ComputableInPolyTime.mapWithInput (by polytime)
      (ComputableInPolyTime.mapWithInput (by polytime) (by polytime))
  have hCol (f : α → ℕ → ℕ → List Bool)
      (hf : ComputableInPolyTime (fun r : (α × ℕ) × ℕ => f r.1.1 r.1.2 r.2)
        (encProd (encProd encIn encUnary) encUnary) encBits) :
      ComputableInPolyTime (fun a => (List.range (F.t (param a))).map fun j =>
        F.R.wordSum (param a) ((List.range (F.otFam.d (param a))).map (f a j)))
        encIn (encList encBits) :=
    ComputableInPolyTime.mapWithInput (by polytime) (BitRingFamily.poly_wordSum hF.ring
      (encIn := encProd encIn encUnary) (param := fun q => param q.1) (by polytime)
      (ComputableInPolyTime.mapWithInput (by polytime) hf))
  have _ : ComputableInPolyTime (fun a => wordGilboaCoreV F useOpp (param a)
      (BitString.listRow (F.otFam.d (param a)) 0 (δ a)) (actEvals a) (oppEvals a))
      encIn (encList encBits) := hCol _ (by polytime)
  have _ : ComputableInPolyTime (fun a => wordGilboaCoreW F (param a)
      (BitString.listRow (F.otFam.d (param a)) 0 (δ a)) (chEvals a) (wordGilboaCoreCW F (param a)
        (F.R.wordCanonVec (param a) (F.t (param a)) (u a)) (actEvals a) (oppEvals a)))
      encIn (encList encBits) := hCol _ (by polytime)
  have _ := BitRingFamily.poly_wordToDelta hF.ring hparam (hF.ot.d.comp hparam)
    (hF.wordPow2.comp hparam) hδC
  unfold wordGilboaCore
  dsimp only
  polytime

private theorem poly_wordGilboaSimCWStarRow {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param iStar : α → ℕ} {δ : α → List Bool}
    {evals : α → List (List (List Bool))} {w : α → List (List Bool)}
    {cwRand : α → List (List (List Bool))}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hiStar : ComputableInPolyTime iStar encIn encUnary)
    (hδ : ComputableInPolyTime δ encIn encBits)
    (hevals : ComputableInPolyTime evals encIn (encList (encList encBits)))
    (hw : ComputableInPolyTime w encIn (encList encBits))
    (hcwRand : ComputableInPolyTime cwRand encIn (encList (encList encBits))) :
    ComputableInPolyTime (fun a => wordGilboaSimCWStarRow F (param a) (iStar a) (δ a)
      (evals a) (w a) (cwRand a)) encIn (encList encBits) := by
  have _ := hF.ot.d; have _ := hF.t; have _ := hF.ring.wordZero; have _ := hF.ring.wordAdd
  unfold wordGilboaSimCWStarRow; dsimp only
  refine ComputableInPolyTime.mapWithInput (by polytime) ?_
  have hterms : ComputableInPolyTime (fun p : α × ℕ =>
      (List.range (F.otFam.d (param p.1))).map fun r =>
        let gr := ((evals p.1).getD r []).getD p.2 (F.R.wordZero (param p.1))
        if r = iStar p.1 then gr
        else if (δ p.1).getD r false then
          F.R.wordAdd (param p.1) gr
            (((cwRand p.1).getD r []).getD p.2 (F.R.wordZero (param p.1)))
        else gr) (encProd encIn encUnary) (encList encBits) :=
    ComputableInPolyTime.mapWithInput (by polytime) (by polytime)
  have _ := BitRingFamily.poly_wordSum hF.ring (hparam.comp (.fst _ _)) hterms
  polytime

private theorem poly_wordGilboaSimCW {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {δ : α → List Bool} {kAct : α → List (List Bool)}
    {w : α → List (List Bool)} {cwRand : α → List (List (List Bool))}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hδ : ComputableInPolyTime δ encIn encBits)
    (hkAct : ComputableInPolyTime kAct encIn (encList encBits))
    (hw : ComputableInPolyTime w encIn (encList encBits))
    (hcwRand : ComputableInPolyTime cwRand encIn (encList (encList encBits))) :
    ComputableInPolyTime (fun a => wordGilboaSimCW F (param a) (δ a) (kAct a) (w a) (cwRand a))
      encIn (encList (encList encBits)) := by
  have _ := hF.ot.d; have _ := hF.wordG
  have hfind : ComputableInPolyTime (fun a =>
      (List.range (F.otFam.d (param a))).find? fun i => (δ a).getD i false)
      encIn (encSilentOption encUnary) :=
    ComputableInPolyTime.findWithInput (by polytime) (by polytime)
  have _ := poly_wordGMap hF hparam hkAct
  refine ComputableInPolyTime.optionElimWithInput hfind hcwRand ?_
  have _ := poly_wordGilboaSimCWStarRow hF (encIn := encProd encIn encUnary)
    (param := fun p => param p.1) (iStar := fun p => p.2) (δ := fun p => δ p.1)
    (evals := fun p => (List.range (F.otFam.d (param p.1))).map fun i =>
      F.wordG (param p.1) ((kAct p.1).getD i []))
    (w := fun p => w p.1) (cwRand := fun p => cwRand p.1)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  exact ComputableInPolyTime.mapWithInput (by polytime) (by polytime)

private theorem poly_wordGilboaHybOut {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {δ : α → List Bool} {u : α → List (List Bool)}
    {kAct : α → List (List Bool)} {trR : α → List Bool}
    {oppVecs : α → List (List (List Bool))}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hδ : ComputableInPolyTime δ encIn encBits)
    (hu : ComputableInPolyTime u encIn (encList encBits))
    (hkAct : ComputableInPolyTime kAct encIn (encList encBits))
    (htrR : ComputableInPolyTime trR encIn encBits)
    (hopp : ComputableInPolyTime oppVecs encIn (encList (encList encBits))) :
    ComputableInPolyTime (fun a => wordGilboaHybOut F (param a) (δ a) (u a) (kAct a) (trR a)
      (oppVecs a)) encIn (encProd encWordVOLECorr encWordGilboaReceiverView) := by
  have _ := hF.ot.d
  have hδC : ComputableInPolyTime (fun a => BitString.listRow (F.otFam.d (param a)) 0 (δ a))
      encIn encBits := by polytime
  have hact := poly_wordGMap hF hparam hkAct
  have _ := poly_wordGilboaCore hF true hparam hδC hu hact hact hopp
  unfold wordGilboaHybOut
  dsimp only
  polytime

/-- Polynomial-time certificate for `wordGilboaOTViews`. -/
theorem poly_wordGilboaOTViews {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {δ : α → List Bool} {u : α → List (List Bool)}
    {m : α → List WordMsgPair} {chosen : α → List (List Bool)} {tr : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hδ : ComputableInPolyTime δ encIn encBits)
    (hu : ComputableInPolyTime u encIn (encList encBits))
    (hm : ComputableInPolyTime m encIn (encList encWordMsgPair))
    (hchosen : ComputableInPolyTime chosen encIn (encList encBits))
    (htr : ComputableInPolyTime tr encIn encBits) :
    ComputableInPolyTime
      (fun a => F.wordGilboaOTViews (param a) (δ a) (u a) (m a) (chosen a) (tr a))
      encIn (encProd encWordVOLECorr
        (encProd encWordGilboaSenderView encWordGilboaReceiverView)) := by
  have _ := hF.ot.d
  have _ := hF.wordG
  have hkC := BaseOTFamily.poly_wordCanonPairs hF.ot hparam hm
  have hchC := BaseOTFamily.poly_wordCanonMsgs hF.ot hparam hchosen
  have hδC : ComputableInPolyTime (fun a => BitString.listRow (F.otFam.d (param a)) 0 (δ a))
      encIn encBits := by polytime
  have hgCh := poly_wordGMap hF hparam hchC
  have hgm (k : α → List WordMsgPair)
      (hk : ComputableInPolyTime k encIn (encList encWordMsgPair)) (sel : WordMsgPair → List Bool)
      (hsel : ComputableInPolyTime sel encWordMsgPair encBits) :
      ComputableInPolyTime (fun a => (List.range (F.otFam.d (param a))).map fun i =>
        F.wordG (param a) (sel ((k a).getD i ⟨[], []⟩))) encIn (encList (encList encBits)) :=
    ComputableInPolyTime.mapWithInput (by polytime) (by polytime)
  have _ := poly_wordGilboaCore hF false hparam hδC hu hgCh
    (hgm _ hkC WordMsgPair.m0 (by polytime)) (hgm _ hkC WordMsgPair.m1 (by polytime))
  unfold wordGilboaOTViews
  dsimp only
  polytime

private theorem isPPTOn_gilboaWordOT {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {δ : ℕ → List Bool} {u : ℕ → List (List Bool)}
    (hδ : ComputableInPolyTime δ encUnary encBits)
    (hu : ComputableInPolyTime u encUnary (encList encBits))
    {m : α → List WordMsgPair} {chosen : α → List (List Bool)} {tr : α → List Bool}
    (hm : ComputableInPolyTime m encA (encList encWordMsgPair))
    (hch : ComputableInPolyTime chosen encA (encList encBits))
    (htr : ComputableInPolyTime tr encA encBits)
    {sel : WordVOLECorr × WordGilboaSenderView × WordGilboaReceiverView → β}
    (hsel : ComputableInPolyTime sel (encProd encWordVOLECorr
      (encProd encWordGilboaSenderView encWordGilboaReceiverView)) encB)
    {D : ℕ → β → ProbComp Bool} (hD : IsPPTOn (encProd encUnary encB) encBool fun p => D p.1 p.2) :
    IsPPTOn (encProd encUnary encA) encBool fun p =>
      D p.1 (sel (F.wordGilboaOTViews p.1 (δ p.1) (u p.1) (m p.2) (chosen p.2) (tr p.2))) := by
  have _ := poly_wordGilboaOTViews hF (encIn := encProd encUnary encA) (param := Prod.fst)
    (δ := fun p => δ p.1) (u := fun p => u p.1) (m := fun p => m p.2)
    (chosen := fun p => chosen p.2) (tr := fun p => tr p.2) (by polytime) (by polytime)
    (by polytime) (by polytime) (by polytime) (by polytime)
  realize_ppt

/-- Uniform strict-PPT certificate for `gilboaWordToOTSenderDist`. -/
theorem isPPTOn_gilboaWordToOTSenderDist {F : GilboaVOLEFamily} (hF : F.IsEfficient)
    {δ : ℕ → List Bool} {u : ℕ → List (List Bool)}
    {D : ℕ → WordGilboaSenderView × WordVOLECorr → ProbComp Bool}
    (hδ : ComputableInPolyTime δ encUnary encBits)
    (hu : ComputableInPolyTime u encUnary (encList encBits))
    (hD : IsPPTOn encGilboaSenderInput encBool fun p => D p.1 p.2) :
    IsPPTOn encOTSenderChalInput encBool fun p => F.gilboaWordToOTSenderDist δ u D p.1 p.2 :=
  (isPPTOn_gilboaWordOT hF hδ hu (encA := encWordOTSenderChal) (m := (·.m)) (chosen := (·.chosen))
    (tr := (·.trS)) (by polytime) (by polytime) (by polytime) (sel := fun v => (v.2.1, v.1))
    (by polytime) hD).congr fun p => eval_wordGilboaOTSenderReduction_eq F δ u D p.1 p.2

/-- Uniform strict-PPT certificate for `gilboaWordToOTRecvDist`. -/
theorem isPPTOn_gilboaWordToOTRecvDist {F : GilboaVOLEFamily} (hF : F.IsEfficient)
    {δ : ℕ → List Bool} {u : ℕ → List (List Bool)}
    {D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool}
    (hδ : ComputableInPolyTime δ encUnary encBits)
    (hu : ComputableInPolyTime u encUnary (encList encBits))
    (hD : IsPPTOn encGilboaRecvInput encBool fun p => D p.1 p.2) :
    IsPPTOn encOTRecvChalInput encBool fun p => F.gilboaWordToOTRecvDist δ u D p.1 p.2 :=
  (isPPTOn_gilboaWordOT hF hδ hu (encA := encWordOTRecvChal) (m := (·.m)) (chosen := (·.chosen))
    (tr := (·.trR)) (by polytime) (by polytime) (by polytime) (sel := fun v => (v.1, v.2.2))
    (by polytime) hD).congr fun p => eval_wordGilboaOTRecvReduction_eq F δ u D p.1 p.2

private theorem isPPTOn_sampleVec {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ}
    (hparam : ComputableInPolyTime param encIn encUnary) :
    IsPPTOn encIn (encList encBits) fun a =>
      (List.range (F.t (param a))).mapM fun _ => BitString.sampleList (F.R.bitLen (param a)) := by
  have _ := hF.ring.bitLen
  have _ := hF.t
  have hs : IsPPTOn (encProd encIn encUnary) encBits fun p =>
      BitString.sampleList (F.R.bitLen (param p.1)) := by realize_ppt
  exact hs.mapMWith (by polytime)

/-- Uniform strict-PPT certificate for `wordGilboaPRGOpp`. -/
private theorem isPPTOn_wordGilboaPRGOpp {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param j : α → ℕ} {vWord : α → List (List Bool)}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hvWord : ComputableInPolyTime vWord encIn (encList encBits)) :
    IsPPTOn encIn (encList (encList encBits)) fun q =>
      F.wordGilboaPRGOpp (param q) (j q) (vWord q) := by
  have _ := hF.ot.d
  have _ := hF.ot.msgLen
  have _ := hF.t
  have _ := hF.wordG
  have hvC := BitRingFamily.poly_wordCanonVec hF.ring (encIn := encProd encIn encUnary)
    (param := fun p => param p.1) (k := fun p => F.t (param p.1)) (ws := fun p => vWord p.1)
    (by polytime) (by polytime) (by polytime)
  have hrand := isPPTOn_sampleVec hF (encIn := encProd encIn encUnary) (param := fun p => param p.1)
    (by polytime)
  have hprg : IsPPTOn (encProd encIn encUnary) (encList encBits) fun p => do
      let s ← BitString.sampleList (F.seedLen (param p.1))
      return F.wordG (param p.1) s := by realize_ppt
  exact (IsPPTOn.ite (by polytime) hrand
    (IsPPTOn.ite (by polytime) hvC.isPPTOn hprg)).mapMWith (by polytime)

private theorem isPPTOn_sampleActSeeds {F : GilboaVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ}
    (hparam : ComputableInPolyTime param encIn encUnary) :
    IsPPTOn encIn (encList encBits) fun a =>
      (List.range (F.otFam.d (param a))).mapM fun _ =>
        BitString.sampleList (F.seedLen (param a)) := by
  have _ := hF.ot.d; have _ := hF.ot.msgLen
  have hs : IsPPTOn (encProd encIn encUnary) encBits fun p =>
      BitString.sampleList (F.seedLen (param p.1)) := by realize_ppt
  exact hs.mapMWith (by polytime)

/-- Uniform strict-PPT certificate for `wordGilboaPRGSample`. -/
theorem isPPTOn_wordGilboaPRGSample {F : GilboaVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn (encProd (encProd encUnary encUnary)
        (encProd encBits (encProd (encList encBits) (encList encBits))))
      (encProd encWordVOLECorr encWordGilboaReceiverView) fun q =>
      F.wordGilboaPRGSample q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2 := by
  have _ := hF.ot.d
  have _ := hF.ot.msgLen
  have _ := hF.ot.wordSimOTR
  let eIn := encProd (encProd encUnary encUnary)
    (encProd encBits (encProd (encList encBits) (encList encBits)))
  have _ := isPPTOn_sampleActSeeds hF (encIn := eIn) (param := fun q => q.1.1) (by polytime)
  have _ := isPPTOn_wordGilboaPRGOpp hF
    (encIn := encProd encUnary (encProd encUnary (encList encBits)))
    (param := fun q => q.1) (j := fun q => q.2.1) (vWord := fun q => q.2.2)
    (by polytime) (by polytime) (by polytime)
  have _ := poly_wordGilboaHybOut hF
    (encIn := encProd (encProd encUnary (encProd encBits (encList encBits)))
      (encProd (encList encBits) (encProd encBits (encList (encList encBits)))))
    (param := fun p => p.1.1) (δ := fun p => p.1.2.1) (u := fun p => p.1.2.2)
    (kAct := fun p => p.2.1) (trR := fun p => p.2.2.1) (oppVecs := fun p => p.2.2.2)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  realize_ppt [wordGilboaPRGSample]

/-- Uniform strict-PPT certificate for `gilboaWordToPRGDist`. -/
theorem isPPTOn_gilboaWordToPRGDist {F : GilboaVOLEFamily} (hF : F.IsEfficient)
    {δ : ℕ → List Bool} {u : ℕ → List (List Bool)}
    {D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool}
    (hδ : ComputableInPolyTime δ encUnary encBits)
    (hu : ComputableInPolyTime u encUnary (encList encBits))
    (hD : IsPPTOn encGilboaRecvInput encBool fun p => D p.1 p.2) :
    IsPPTOn encWordVecInput encBool fun p =>
      F.gilboaWordToPRGDist δ u D p.1 p.2 := by
  refine (?_ : IsPPTOn encWordVecInput encBool fun p =>
      wordGilboaPRGReduction F δ u D p.1 p.2).congr
    fun p => eval_wordGilboaPRGReduction_eq F δ u D p.1 p.2
  have _ := hF.ot.d
  have _ := isPPTOn_wordGilboaPRGSample hF
  realize_ppt [wordGilboaPRGReduction]

/-- Uniform strict-PPT certificate for `wordGilboaSenderSim`. -/
theorem isPPTOn_wordGilboaSenderSim {F : GilboaVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn encWordVecInput encWordGilboaSenderView fun p =>
      F.wordGilboaSenderSim p.1 p.2 := by
  have _ := hF.ot.d; have _ := hF.ot.msgLen; have _ := hF.ot.wordSimOTS; have _ := hF.t
  let eIn := encWordVecInput
  have hk : IsPPTOn eIn (encList encWordMsgPair) fun p =>
      (List.range (F.otFam.d p.1)).mapM fun _ => do
        let s0 ← BitString.sampleList (F.seedLen p.1)
        let s1 ← BitString.sampleList (F.seedLen p.1)
        return WordMsgPair.mk s0 s1 := by
    have hstep : IsPPTOn (encProd eIn encUnary) encWordMsgPair fun q => do
        let s0 ← BitString.sampleList (F.seedLen q.1.1)
        let s1 ← BitString.sampleList (F.seedLen q.1.1)
        return WordMsgPair.mk s0 s1 := by realize_ppt
    exact hstep.mapMWith (by polytime)
  let ePost := encProd (encProd eIn (encList encWordMsgPair)) encBits
  have _ := BitRingFamily.poly_wordCanonVec hF.ring (encIn := ePost) (param := fun q => q.1.1.1)
    (k := fun q => F.t q.1.1.1) (ws := fun q => q.1.1.2) (by polytime) (by polytime) (by polytime)
  have _ := poly_wordGilboaComputeV hF (encIn := ePost) (param := fun q => q.1.1.1)
    (k := fun q => q.1.2) (by polytime) (by polytime)
  realize_ppt [wordGilboaSenderSim]

/-- Uniform strict-PPT certificate for `wordGilboaReceiverSim`. -/
theorem isPPTOn_wordGilboaReceiverSim {F : GilboaVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn (encProd encUnary (encProd encBits (encList encBits))) encWordGilboaReceiverView
      fun p => F.wordGilboaReceiverSim p.1 p.2.1 p.2.2 := by
  have _ := hF.ot.d
  have _ := hF.ot.msgLen
  have _ := hF.ot.wordSimOTR
  have _ := hF.t
  have _ := hF.ring.bitLen
  let eIn := encProd encUnary (encProd encBits (encList encBits))
  have _ := isPPTOn_sampleActSeeds hF (encIn := eIn) (param := Prod.fst) (by polytime)
  have _ : IsPPTOn (encProd (encProd eIn (encList encBits)) encBits) (encList (encList encBits))
      fun q => (List.range (F.otFam.d q.1.1.1)).mapM fun _ =>
        (List.range (F.t q.1.1.1)).mapM fun _ => BitString.sampleList (F.R.bitLen q.1.1.1) :=
    (isPPTOn_sampleVec hF (encIn := encProd (encProd (encProd eIn (encList encBits)) encBits)
      encUnary) (param := fun r => r.1.1.1.1) (by polytime)).mapMWith (by polytime)
  have _ := BitRingFamily.poly_wordCanonVec hF.ring
    (encIn := encProd encUnary (encList encBits)) (param := Prod.fst)
    (k := fun p => F.t p.1) (ws := Prod.snd) (by polytime) (by polytime) (by polytime)
  have _ := poly_wordGilboaSimCW hF
    (encIn := encProd (encProd encUnary encBits)
      (encProd (encList encBits) (encProd (encList encBits) (encList (encList encBits)))))
    (param := fun q => q.1.1) (δ := fun q => q.1.2) (kAct := fun q => q.2.1)
    (w := fun q => q.2.2.1) (cwRand := fun q => q.2.2.2)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  realize_ppt [wordGilboaReceiverSim]

/-! ## 5. Asymptotic Security Headlines -/

/-- Along every deterministic polynomial-time input schedule `(δ, u)`, if `F.otFam` satisfies the
novel randomized-seed Base-OT sender assumption `F.otFam.RandSeedOTSenderInd δ`, then every uniform
strict-PPT distinguisher `D` has `Negligible` advantage in the declared-transcript / declared-state
Forward Gilboa corrupted VOLE-Sender comparison game against `gilboaSenderSim` (which samples the
sender share `v` as a sum of `d n` generator outputs). -/
theorem negligible_corruptSenderAdvantage_of_randSeedOTSenderInd {F : GilboaVOLEFamily}
    (hF : F.IsEfficient) {δ : ℕ → List Bool} {u : ℕ → List (List Bool)}
    (hδ : ComputableInPolyTime δ encUnary encBits)
    (hu : ComputableInPolyTime u encUnary (encList encBits))
    (hOT : F.otFam.RandSeedOTSenderInd δ)
    {D : ℕ → WordGilboaSenderView × WordVOLECorr → ProbComp Bool}
    (hD : IsPPTOn encGilboaSenderInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec (F.pow2 n) (F.G n) (F.otFam.ot n) (F.typedDelta δ n)
            (F.typedU u n)
          F.typedSenderDist D n (out.senderView, out.corr))
        (ProbComp.eval do
          let viewS ← gilboaSenderSim (F.G n) (F.otFam.simOTS n) (F.typedU u n)
          F.typedSenderDist D n
            (viewS, voleSample (F.typedU u n) viewS.v
              (toDelta (F.pow2 n) (F.typedDelta δ n)))) := by
  have hRed := hOT (F.gilboaWordToOTSenderDist δ u D)
    (isPPTOn_gilboaWordToOTSenderDist hF hδ hu hD)
  refine negligible_of_le hRed fun n => ?_
  rw [gilboaBaseVole_eval_sender_real_eq, gilboaBaseVole_eval_sender_sim_eq]
  have h1 : (PMF.uniformOfFintype (Fin (F.otFam.d n) → Bool → F.Seed n)).bind (fun k =>
        ProbComp.eval ((F.otFam.ot n).exec k (F.typedDelta δ n) >>= fun r =>
          gilboaToOTSenderDist (F.pow2 n) (F.G n) (F.typedDelta δ n) (F.typedU u n)
            (F.typedSenderDist D n) k (r.senderTranscript, r.chosen))) =
      F.otFam.otSenderRealGame δ (F.gilboaWordToOTSenderDist δ u D) n := by
    simp only [BaseOTFamily.otSenderRealGame, gilboaWordToOTSenderDist,
      BaseOTFamily.decodePairs_encodePairs, BaseOTFamily.decodeMsgs_ofFn, pmf_norm,
      ProbComp.eval_uniform]
    rfl
  have h2 : (PMF.uniformOfFintype (Fin (F.otFam.d n) → Bool → F.Seed n)).bind (fun k =>
        ProbComp.eval (F.otFam.simOTS n k >>= fun trS =>
          gilboaToOTSenderDist (F.pow2 n) (F.G n) (F.typedDelta δ n) (F.typedU u n)
            (F.typedSenderDist D n) k (trS, fun i => k i (F.typedDelta δ n i)))) =
      F.otFam.otSenderIdealGame δ (F.gilboaWordToOTSenderDist δ u D) n := by
    simp only [BaseOTFamily.otSenderIdealGame, typedDelta, gilboaWordToOTSenderDist,
      BaseOTFamily.decodePairs_encodePairs, BaseOTFamily.decodeMsgs_ofFn, pmf_norm,
      ProbComp.eval_uniform]
  rw [h1, h2]

private theorem eval_gilboaWordPRG_hybrid_le (F : GilboaVOLEFamily) (δ : ℕ → List Bool)
    (u : ℕ → List (List Bool)) (D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool)
    (n : ℕ) :
    let realS := fun _ : Fin (F.otFam.d n) => F.G n <$> ProbComp.uniform (F.Seed n)
    let idealS := fun _ : Fin (F.otFam.d n) => ProbComp.uniform (Fin (F.t n) → F.R.Carrier n)
    let gPRG : ℕ → Game := fun k =>
      ProbComp.eval do
        let kAct ← ProbComp.uniform (Fin (F.otFam.d n) → F.Seed n)
        let trR ← F.otFam.simOTR n (F.typedDelta δ n) kAct
        let opp ← OracleComp.pi (Game.hybridFamily realS idealS k)
        F.typedRecvDist D n (gilboaHybOut (F.pow2 n) (F.G n) (F.typedDelta δ n) (F.typedU u n)
          kAct trR opp)
    let advPRG : PRG.Adversary (Fin (F.t n) → F.R.Carrier n) := fun v =>
      ProbComp.eval (F.gilboaWordToPRGDist δ u D n (F.R.encodeVec n v))
    Game.advantage (gPRG 0) (gPRG (F.otFam.d n)) ≤
      (F.otFam.d n : ℝ≥0) * Game.advantage ((F.G n).realExperiment advPRG)
        (PRG.Generator.idealExperiment advPRG) + ((2 : ℝ≥0) ^ n)⁻¹ := by
  intro realS idealS gPRG advPRG
  have hPRGReal : (F.G n).realExperiment advPRG =
      (ProbComp.eval (ProbComp.sampleUniformInterval (F.otFam.d n) n)).bind fun j? =>
        j?.elim (PMF.pure false) gPRG := by
    simp only [PRG.Generator.realExperiment, PRG.Generator.outputDist, advPRG,
      gilboaWordToPRGDist, BitRingFamily.decodeVec_encodeVec, PMF.bind_map, Function.comp_def]
    refine Game.eval_bind_sampleUniformInterval_elim n (PMF.uniformOfFintype (F.Seed n)) _ gPRG
      (fun _ => rfl) fun j => ?_
    simp only [gilboaToPRGDist, gPRG, realS, idealS, j.isLt, ↓reduceDIte, ProbComp.eval_bind]
    pmf_swap with kAct
    pmf_swap with trR
    simpa only [realS, idealS, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_uniform,
        PMF.bind_map, Function.comp_def] using
      Game.eval_piSlotDistinguisher_real realS idealS
        (fun opp => F.typedRecvDist D n (gilboaHybOut (F.pow2 n) (F.G n) (F.typedDelta δ n)
          (F.typedU u n) kAct trR opp)) j
  have hPRGIdeal : PRG.Generator.idealExperiment advPRG =
      (ProbComp.eval (ProbComp.sampleUniformInterval (F.otFam.d n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => gPRG (j + 1) := by
    simp only [PRG.Generator.idealExperiment, advPRG, gilboaWordToPRGDist,
      BitRingFamily.decodeVec_encodeVec]
    refine Game.eval_bind_sampleUniformInterval_elim n
      (PMF.uniformOfFintype (Fin (F.t n) → F.R.Carrier n)) _ (fun j => gPRG (j + 1))
      (fun _ => rfl) fun j => ?_
    simp only [gilboaToPRGDist, gPRG, realS, idealS, j.isLt, ↓reduceDIte, ProbComp.eval_bind]
    pmf_swap with kAct
    pmf_swap with trR
    simpa only [realS, idealS, ProbComp.eval_bind, ProbComp.eval_uniform] using
      Game.eval_piSlotDistinguisher_ideal realS idealS
        (fun opp => F.typedRecvDist D n (gilboaHybOut (F.pow2 n) (F.G n) (F.typedDelta δ n)
          (F.typedU u n) kAct trR opp)) j
  exact hPRGReal ▸ hPRGIdeal ▸ Game.advantage_hybrid_interval_le (F.otFam.d n) n gPRG

/-- Along every deterministic polynomial-time input schedule `(δ, u)` that is eventually active
(`∀ᶠ n in Filter.atTop, ∃ i, F.typedDelta δ n i = true`), if `F.otFam` satisfies the novel
randomized-seed Base-OT receiver assumption `F.otFam.RandSeedOTRecvInd δ` and `F` satisfies the
word-realized PRG security assumption `F.WordPRGSecure`, then every uniform strict-PPT
distinguisher `D` has `Negligible` advantage in the declared-transcript / declared-state Forward
Gilboa corrupted VOLE-Receiver comparison game against `gilboaReceiverSim`. -/
theorem negligible_corruptReceiverAdvantage_of_randSeedOTRecvInd_of_exists_true
    {F : GilboaVOLEFamily} (hF : F.IsEfficient)
    {δ : ℕ → List Bool} {u : ℕ → List (List Bool)}
    (hδ : ComputableInPolyTime δ encUnary encBits)
    (hu : ComputableInPolyTime u encUnary (encList encBits))
    (hActive : ∀ᶠ n in Filter.atTop, ∃ i : Fin (F.otFam.d n), F.typedDelta δ n i = true)
    (hOT : F.otFam.RandSeedOTRecvInd δ)
    (hPRG : F.WordPRGSecure)
    {D : ℕ → WordVOLECorr × WordGilboaReceiverView → ProbComp Bool}
    (hD : IsPPTOn encGilboaRecvInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec (F.pow2 n) (F.G n) (F.otFam.ot n) (F.typedDelta δ n)
            (F.typedU u n)
          F.typedRecvDist D n (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin (F.t n) → F.R.Carrier n)
          let viewR ← gilboaReceiverSim (F.G n) (F.otFam.simOTR n) (F.typedDelta δ n) w
          F.typedRecvDist D n
            (⟨F.typedU u n, fun j => w j + F.typedU u n j * toDelta (F.pow2 n) (F.typedDelta δ n),
              toDelta (F.pow2 n) (F.typedDelta δ n), w⟩, viewR)) := by
  let advPRG : ∀ n, PRG.Adversary (Fin (F.t n) → F.R.Carrier n) := fun n v =>
    ProbComp.eval (F.gilboaWordToPRGDist δ u D n (F.R.encodeVec n v))
  have _ := hOT (F.gilboaWordToOTRecvDist δ u D) (isPPTOn_gilboaWordToOTRecvDist hF hδ hu hD)
  have _ := (PRG.Family.secure_iff_indistinguishable _ _).mp hPRG advPRG
    ⟨F.gilboaWordToPRGDist δ u D, isPPTOn_gilboaWordToPRGDist hF hδ hu hD, fun _ _ => rfl⟩
  have _ : PolynomiallyBounded F.otFam.d := hF.ot.d.polynomiallyBounded
  have _ := negligible_inv_two_pow
  let realG (n : ℕ) : Game := ProbComp.eval do
    let out ← gilboaBaseVoleExec (F.pow2 n) (F.G n) (F.otFam.ot n) (F.typedDelta δ n)
      (F.typedU u n)
    F.typedRecvDist D n (out.corr, out.receiverView)
  let hybG (n k : ℕ) : Game := ProbComp.eval do
    let kAct ← ProbComp.uniform (Fin (F.otFam.d n) → F.Seed n)
    let trR ← F.otFam.simOTR n (F.typedDelta δ n) kAct
    let opp ← OracleComp.pi (Game.hybridFamily
      (fun _ : Fin (F.otFam.d n) => F.G n <$> ProbComp.uniform (F.Seed n))
      (fun _ : Fin (F.otFam.d n) => ProbComp.uniform (Fin (F.t n) → F.R.Carrier n)) k)
    F.typedRecvDist D n
      (gilboaHybOut (F.pow2 n) (F.G n) (F.typedDelta δ n) (F.typedU u n) kAct trR opp)
  let idealG (n : ℕ) : Game := ProbComp.eval do
    let w ← ProbComp.uniform (Fin (F.t n) → F.R.Carrier n)
    let viewR ← gilboaReceiverSim (F.G n) (F.otFam.simOTR n) (F.typedDelta δ n) w
    F.typedRecvDist D n
      (⟨F.typedU u n, fun j => w j + F.typedU u n j * toDelta (F.pow2 n) (F.typedDelta δ n),
        toDelta (F.pow2 n) (F.typedDelta δ n), w⟩, viewR)
  have hbound : ∀ᶠ n in Filter.atTop, Game.advantage (realG n) (idealG n) ≤
      Game.advantage (F.otFam.otRecvRealGame δ (F.gilboaWordToOTRecvDist δ u D) n)
        (F.otFam.otRecvIdealGame δ (F.gilboaWordToOTRecvDist δ u D) n) +
      ((F.otFam.d n : ℝ≥0) * Game.advantage ((F.G n).realExperiment (advPRG n))
        (PRG.Generator.idealExperiment (advPRG n)) + ((2 : ℝ≥0) ^ n)⁻¹) :=
    hActive.mono fun n hAct => by
      have hRealEq : realG n = F.otFam.otRecvRealGame δ (F.gilboaWordToOTRecvDist δ u D) n := by
        dsimp only [realG]; rw [gilboaBaseVole_eval_recv_real_eq]
        simp only [BaseOTFamily.otRecvRealGame, gilboaWordToOTRecvDist,
          BaseOTFamily.decodePairs_encodePairs, BaseOTFamily.decodeMsgs_ofFn, pmf_norm,
          ProbComp.eval_uniform]; rfl
      have hMidEq : F.otFam.otRecvIdealGame δ (F.gilboaWordToOTRecvDist δ u D) n = hybG n 0 := by
        dsimp only [hybG]; rw [Game.hybridFamily_zero, ← gilboaBaseVole_eval_recv_otSim_eq]
        simp only [BaseOTFamily.otRecvIdealGame, typedDelta, gilboaWordToOTRecvDist,
          BaseOTFamily.decodePairs_encodePairs, BaseOTFamily.decodeMsgs_ofFn, pmf_norm,
          ProbComp.eval_uniform]
      have hEndEq : hybG n (F.otFam.d n) = idealG n := by
        simpa only [hybG, idealG, Game.hybridFamily_self] using
          gilboaHyb_ideal_eq_sim (F.pow2 n) (F.G n) (F.typedDelta δ n) (F.typedU u n)
            (F.otFam.simOTR n) hAct (F.typedRecvDist D n)
      exact hRealEq ▸ (Game.advantage_triangle _ (hybG n 0) _).trans
        (add_le_add (by rw [hMidEq]) (hEndEq ▸ eval_gilboaWordPRG_hybrid_le F δ u D n))
  negligible eventually hbound

end GilboaVOLEFamily

/-! ## 6. Growing-Parameter Non-Vacuity Witness (Forward Gilboa) -/

section ForwardWitness

private noncomputable def witnessFwdFam : GilboaVOLEFamily where
  R := bitVecRingFamily
  charTwo := bitVecRingFamily_charTwo
  Seed n := bitVecRingFamily.Carrier n
  seedLen n := n + 1
  seedEquiv := bitVecRingFamily.equiv
  otFam :=
    { d := fun n => n + 1
      ot := fun n => idealBaseOTScheme (n + 1) ([] : List Bool) ([] : List Bool)
      simOTS := fun _ _ => pure []
      simOTR := fun _ _ _ => pure []
      wordSimOTS := fun _ _ => pure []
      wordSimOTR := fun _ _ _ => pure []
      eval_wordSimOTS_eq := fun _ _ => rfl
      eval_wordSimOTR_eq := fun _ _ _ => rfl }
  t _ := 1
  pow2 n i := Pi.single i (1 : ZMod 2)
  wordPow2 n := BitString.listSingles (n + 1)
  wordPow2_eq n := (bitVecRingFamily_encodeVec_single n).symm
  G _ := ⟨fun s _ => s⟩
  wordG n s := [BitString.listRow (n + 1) 0 s]
  wordG_eq n s := by
    rw [BitString.listRow_zero, BitString.ofList_ofFn]
    rfl

private theorem witnessFwdFam_isEfficient : witnessFwdFam.IsEfficient where
  ring := bitVecRingFamily_isEfficient
  ot :=
    { d := by unfold witnessFwdFam; polytime
      msgLen := by unfold witnessFwdFam; polytime
      wordSimOTS := by unfold witnessFwdFam; realize_ppt
      wordSimOTR := by unfold witnessFwdFam; realize_ppt }
  t := by unfold witnessFwdFam; polytime
  wordPow2 := by unfold witnessFwdFam; polytime
  wordG := by unfold witnessFwdFam; polytime

/-- Growing-parameter uniform non-vacuity witness (`d n = n + 1`, ring `Fin (n + 1) → ZMod 2`)
instantiating both Forward-Gilboa asymptotic headlines and both strict-PPT simulators. -/
private example :
    let δAct : ℕ → List Bool := fun n => List.replicate (n + 1) true
    let uOne : ℕ → List (List Bool) := fun n => [List.replicate (n + 1) true]
    (IsPPTOn encWordVecInput encWordGilboaSenderView fun p =>
      witnessFwdFam.wordGilboaSenderSim p.1 p.2) ∧
    (IsPPTOn (encProd encUnary (encProd encBits (encList encBits))) encWordGilboaReceiverView
      fun p => witnessFwdFam.wordGilboaReceiverSim p.1 p.2.1 p.2.2) ∧
    (∀ D, IsPPTOn encGilboaSenderInput encBool (fun p => D p.1 p.2) →
      Negligible fun n => Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec (witnessFwdFam.pow2 n) (witnessFwdFam.G n)
            (witnessFwdFam.otFam.ot n) (witnessFwdFam.typedDelta δAct n)
            (witnessFwdFam.typedU uOne n)
          witnessFwdFam.typedSenderDist D n (out.senderView, out.corr))
        (ProbComp.eval do
          let viewS ← gilboaSenderSim (witnessFwdFam.G n) (witnessFwdFam.otFam.simOTS n)
            (witnessFwdFam.typedU uOne n)
          witnessFwdFam.typedSenderDist D n
            (viewS, voleSample (witnessFwdFam.typedU uOne n) viewS.v
              (toDelta (witnessFwdFam.pow2 n) (witnessFwdFam.typedDelta δAct n))))) ∧
    (∀ D, IsPPTOn encGilboaRecvInput encBool (fun p => D p.1 p.2) →
      Negligible fun n => Game.advantage
        (ProbComp.eval do
          let out ← gilboaBaseVoleExec (witnessFwdFam.pow2 n) (witnessFwdFam.G n)
            (witnessFwdFam.otFam.ot n) (witnessFwdFam.typedDelta δAct n)
            (witnessFwdFam.typedU uOne n)
          witnessFwdFam.typedRecvDist D n (out.corr, out.receiverView))
        (ProbComp.eval do
          let w ← ProbComp.uniform (Fin (witnessFwdFam.t n) → witnessFwdFam.R.Carrier n)
          let viewR ← gilboaReceiverSim (witnessFwdFam.G n) (witnessFwdFam.otFam.simOTR n)
            (witnessFwdFam.typedDelta δAct n) w
          witnessFwdFam.typedRecvDist D n
            (⟨witnessFwdFam.typedU uOne n, fun j => w j + witnessFwdFam.typedU uOne n j *
                toDelta (witnessFwdFam.pow2 n) (witnessFwdFam.typedDelta δAct n),
              toDelta (witnessFwdFam.pow2 n) (witnessFwdFam.typedDelta δAct n), w⟩, viewR))) := by
  intro δAct uOne
  have hδAct : ComputableInPolyTime δAct encUnary encBits := by polytime
  have huOne : ComputableInPolyTime uOne encUnary (encList encBits) := by polytime
  have hFwdOTS : witnessFwdFam.otFam.RandSeedOTSenderInd δAct :=
    BaseOTFamily.randSeedOTSenderInd_of_ideal (fun _ => rfl) (fun _ _ => rfl) δAct
  have hFwdOTR : witnessFwdFam.otFam.RandSeedOTRecvInd δAct :=
    BaseOTFamily.randSeedOTRecvInd_of_ideal (fun _ => rfl) (fun _ _ _ => rfl) δAct
  have hFwdPRG : witnessFwdFam.WordPRGSecure :=
    (PRG.Family.secure_iff_indistinguishable _ _).mpr fun A _ => by
      have heq : ∀ n, (witnessFwdFam.G n).realExperiment (A n) =
          PRG.Generator.idealExperiment (A n) := fun n => by
        simp only [PRG.Generator.realExperiment, PRG.Generator.idealExperiment,
          PRG.Generator.outputDist, PMF.bind_map, Function.comp_def]
        relabel_uniform (Equiv.funUnique (Fin 1) (bitVecRingFamily.Carrier n)).symm with s
      simp [heq]
  exact ⟨GilboaVOLEFamily.isPPTOn_wordGilboaSenderSim witnessFwdFam_isEfficient,
    GilboaVOLEFamily.isPPTOn_wordGilboaReceiverSim witnessFwdFam_isEfficient,
    fun D hD => GilboaVOLEFamily.negligible_corruptSenderAdvantage_of_randSeedOTSenderInd
      witnessFwdFam_isEfficient hδAct huOne hFwdOTS hD,
    fun D hD =>
      GilboaVOLEFamily.negligible_corruptReceiverAdvantage_of_randSeedOTRecvInd_of_exists_true
        witnessFwdFam_isEfficient hδAct huOne
        (Filter.Eventually.of_forall fun n =>
          ⟨⟨0, Nat.succ_pos n⟩, by simp [GilboaVOLEFamily.typedDelta, BitString.ofList, δAct]⟩)
        hFwdOTR hFwdPRG hD⟩

end ForwardWitness

end Cslib.Crypto.Protocols.VOLE
