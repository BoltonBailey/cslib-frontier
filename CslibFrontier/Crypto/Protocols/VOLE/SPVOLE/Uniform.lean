/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PuncturablePRF.Security
public import CslibFrontier.Crypto.Protocols.VOLE.SPVOLE.UniformBase
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict-PPT Asymptotic Security of Interactive SPVOLE

Completes the uniform strict-PPT asymptotic security layer for interactive Single-Point VOLE
(`CslibFrontier/Crypto/Protocols/VOLE/SPVOLE.lean`) on top of the shared word records and
polynomial-time GGM/level-sum/peeling
infrastructure in `CslibFrontier/Crypto/Protocols/VOLE/SPVOLE/UniformBase.lean`:

* **Novel randomized-root level-sum Base-OT games and assumptions:** `LevelSumOTSenderInd` and
  `LevelSumOTRecvInd` formalize semi-honest Base-OT security on GGM level-sum inputs drawn from a
  uniform root seed, satisfied unconditionally by `idealBaseOTScheme`
  (`levelSumOTSenderInd_of_ideal`, `levelSumOTRecvInd_of_ideal`).
* **Word-level simulators and certified uniform reductions:** `wordSimSPVOLEReceiver` and
  `wordSimSPVOLESender` match `spvoleReceiverSim` and `spvoleSenderSim` distributionally and carry
  `IsPPTOn` certificates; `spvoleWordToOTSenderDist`, `spvoleWordToOTRecvDist`, and
  `spvoleWordToPPRFAdv` directly apply `spvoleToOTSenderDist`, `spvoleToOTRecvDist`, and
  `spvoleToPPRFDist` and carry `IsPPTOn` / `TwoStage.IsPPT` certificates.
* **Asymptotic headlines and growing-parameter non-vacuity witnesses:** along every deterministic
  polynomial-time schedule `(delta, uBase, vBase, α)` over an exact-width ring family
  (`F.R.bitLen n = n`) with polynomially bounded domain size `2 ^ F.d n`, derives `Negligible`
  distinguishing advantages against `spvoleReceiverSim` from `LevelSumOTSenderInd`, and against
  `spvoleSenderSim` from `LevelSumOTRecvInd` together with `PseudorandomGenerator F.generator
  F.genLen` (discharging the PPRF hop via `PseudorandomGenerator.ggmSelectivePuncturedSecure`).

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.levelSumOTSenderRealGame`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.levelSumOTSenderIdealGame`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.levelSumOTRecvRealGame`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.levelSumOTRecvIdealGame`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.LevelSumOTSenderInd`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.LevelSumOTRecvInd`: randomized-root level-sum Base-OT
  games and novel assumptions.
* `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.wordSimSPVOLEReceiver`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.wordSimSPVOLESender`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.spvoleWordToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.spvoleWordToOTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.spvoleWordToPPRFAdv`: word simulators and uniform
  reductions.

## Main results

* `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.levelSumOTSenderInd_of_ideal`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.levelSumOTRecvInd_of_ideal`: ideal Base-OT
  satisfaction.
* `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.eval_wordSimSPVOLEReceiver_eq`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.eval_wordSimSPVOLESender_eq`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.isPPTOn_wordSimSPVOLEReceiver`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.isPPTOn_wordSimSPVOLESender`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.isPPTOn_spvoleWordToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.isPPTOn_spvoleWordToOTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEFamily.isPPT_spvoleWordToPPRFAdv`: simulator agreement and
  uniform strict-PPT certificates.
* `SPVOLEFamily.negligible_corruptReceiverAdvantage_of_levelSumOTSenderInd`,
  `SPVOLEFamily.negligible_corruptSenderAdvantage_of_levelSumOTRecvInd_prg`: uniform asymptotic
  interactive SPVOLE security headlines.
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.OT Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

namespace SPVOLEFamily

/-! ## 1. Randomized-Root Level-Sum Base-OT Games and Novel Assumptions -/

section LevelSumOTGames

variable (F : SPVOLEFamily)

/-- Real randomized-root level-sum OT-Sender game for `SPVOLEFamily` along schedule `α`. -/
@[expose] noncomputable def levelSumOTSenderRealGame (α : ℕ → List Bool)
    (A : ℕ → WordLevelSumOTSenderChal → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let s ← ProbComp.uniform (BitString n)
    let m := spvoleLevelSums (F.fixedGen n) (F.d n) s
    let out ← (F.otFam.ot n).exec m (fun l => !(F.typedAlpha α n l))
    A n ⟨List.ofFn s, F.otFam.encodePairs n m, out.senderTranscript,
      List.ofFn fun i => List.ofFn (out.chosen i)⟩

/-- Ideal randomized-root level-sum OT-Sender game for `SPVOLEFamily` along schedule `α`. -/
@[expose] noncomputable def levelSumOTSenderIdealGame (α : ℕ → List Bool)
    (A : ℕ → WordLevelSumOTSenderChal → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let s ← ProbComp.uniform (BitString n)
    let m := spvoleLevelSums (F.fixedGen n) (F.d n) s
    let trS ← F.otFam.simOTS n m
    A n ⟨List.ofFn s, F.otFam.encodePairs n m, trS,
      List.ofFn fun i => List.ofFn (m i (!(F.typedAlpha α n i)))⟩

/-- Real randomized-root level-sum OT-Receiver game for `SPVOLEFamily` along schedule `α`. -/
@[expose] noncomputable def levelSumOTRecvRealGame (α : ℕ → List Bool)
    (A : ℕ → WordLevelSumOTRecvChal → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let s ← ProbComp.uniform (BitString n)
    let m := spvoleLevelSums (F.fixedGen n) (F.d n) s
    let out ← (F.otFam.ot n).exec m (fun l => !(F.typedAlpha α n l))
    A n ⟨List.ofFn s, F.otFam.encodePairs n m,
      List.ofFn fun i => List.ofFn (out.chosen i), out.receiverTranscript⟩

/-- Ideal randomized-root level-sum OT-Receiver game for `SPVOLEFamily` along schedule `α`. -/
@[expose] noncomputable def levelSumOTRecvIdealGame (α : ℕ → List Bool)
    (A : ℕ → WordLevelSumOTRecvChal → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let s ← ProbComp.uniform (BitString n)
    let m := spvoleLevelSums (F.fixedGen n) (F.d n) s
    let chosen : Fin (F.d n) → BitString n := fun i => m i (!(F.typedAlpha α n i))
    let trR ← F.otFam.simOTR n (fun l => !(F.typedAlpha α n l)) chosen
    A n ⟨List.ofFn s, F.otFam.encodePairs n m,
      List.ofFn fun i => List.ofFn (chosen i), trR⟩

/-- Randomized-root level-sum semi-honest Base-OT sender security for `SPVOLEFamily`, novel to
this library: along a punctured-index schedule `α`, every uniform strict-PPT distinguisher reading
`(1ⁿ, rootSeed, m, trS, chosen)` via `encLevelSumOTSenderChalInput` has negligible advantage
distinguishing `F.levelSumOTSenderRealGame α` from `F.levelSumOTSenderIdealGame α` (sampling a
fresh uniform GGM root seed `s ←$ BitString n` and feeding `spvoleLevelSums (F.fixedGen n) (F.d n)
s` into `F.otFam.ot n`, inheriting `BaseOTScheme`'s declared-transcript / declared-state
semantics). Because the distinguisher receives `s` and the OT inputs, this notion follows from
textbook non-uniform all-inputs semi-honest OT security (for a scheme whose declared transcripts
are the parties' views, via averaging over `s` and fixing a worst-case `s` as advice), which makes
it plausible for any standard semi-honest batch OT scheme. It is not known to follow from the
library's uniform fixed-schedule
`ObliviousKEMFamily.negligible_corruptSenderAdvantage_of_obliviousPkInd` because a uniform
reduction cannot fix a worst-case `s` ahead of time; bridging KEM-OT to randomized-input OT is
tracked under #13167. -/
@[expose] def LevelSumOTSenderInd (α : ℕ → List Bool) : Prop :=
  Game.Indistinguishable (F.levelSumOTSenderRealGame α) (F.levelSumOTSenderIdealGame α)
    (fun A => IsPPTOn encLevelSumOTSenderChalInput encBool fun p => A p.1 p.2)

/-- Randomized-root level-sum semi-honest Base-OT receiver security for `SPVOLEFamily`, novel to
this library: along a punctured-index schedule `α`, every uniform strict-PPT distinguisher reading
`(1ⁿ, rootSeed, m, chosen, trR)` via `encLevelSumOTRecvChalInput` has negligible advantage
distinguishing `F.levelSumOTRecvRealGame α` from `F.levelSumOTRecvIdealGame α` (sampling a fresh
uniform GGM root seed `s ←$ BitString n` and feeding `spvoleLevelSums (F.fixedGen n) (F.d n) s`
into `F.otFam.ot n`, inheriting `BaseOTScheme`'s declared-transcript / declared-state semantics).
Because the distinguisher receives `s` and the OT inputs, this notion follows from textbook
non-uniform all-inputs semi-honest OT security (for a scheme whose declared transcripts are the
parties' views, via averaging over `s` and fixing a worst-case `s` as advice), which makes it
plausible for any standard semi-honest batch OT scheme. It is not known to follow from the
library's uniform fixed-schedule
`ObliviousKEMFamily.negligible_corruptReceiverAdvantage_of_obliviousEncapsInd` because a uniform
reduction cannot fix a worst-case `s` ahead of time; bridging KEM-OT to randomized-input OT is
tracked under #13167. -/
@[expose] def LevelSumOTRecvInd (α : ℕ → List Bool) : Prop :=
  Game.Indistinguishable (F.levelSumOTRecvRealGame α) (F.levelSumOTRecvIdealGame α)
    (fun A => IsPPTOn encLevelSumOTRecvChalInput encBool fun p => A p.1 p.2)

/-- Any `SPVOLEFamily` backed by `idealBaseOTScheme` with matching constant `simOTS` satisfies
`LevelSumOTSenderInd` along every punctured-index schedule `α`. -/
theorem levelSumOTSenderInd_of_ideal {F : SPVOLEFamily} {trS trR : ℕ → List Bool}
    (hot : ∀ n, F.otFam.ot n = idealBaseOTScheme (F.otFam.d n) (trS n) (trR n))
    (hsim : ∀ n m, F.otFam.simOTS n m = pure (trS n)) (α : ℕ → List Bool) :
    F.LevelSumOTSenderInd α := fun A _ => by
  have heq : ∀ n, F.levelSumOTSenderRealGame α A n = F.levelSumOTSenderIdealGame α A n := fun n =>
    by simp [levelSumOTSenderRealGame, levelSumOTSenderIdealGame, hot n, hsim n, idealBaseOTScheme]
  simp [heq]

/-- Any `SPVOLEFamily` backed by `idealBaseOTScheme` with matching constant `simOTR` satisfies
`LevelSumOTRecvInd` along every punctured-index schedule `α`. -/
theorem levelSumOTRecvInd_of_ideal {F : SPVOLEFamily} {trS trR : ℕ → List Bool}
    (hot : ∀ n, F.otFam.ot n = idealBaseOTScheme (F.otFam.d n) (trS n) (trR n))
    (hsim : ∀ n γ ch, F.otFam.simOTR n γ ch = pure (trR n)) (α : ℕ → List Bool) :
    F.LevelSumOTRecvInd α := fun A _ => by
  have heq : ∀ n, F.levelSumOTRecvRealGame α A n = F.levelSumOTRecvIdealGame α A n := fun n =>
    by simp [levelSumOTRecvRealGame, levelSumOTRecvIdealGame, hot n, hsim n, idealBaseOTScheme]
  simp [heq]

end LevelSumOTGames

/-! ## 2. Word Simulators, Certified Uniform Reductions, and Asymptotic Headlines -/

/-- Word-level corrupted VOLE-Receiver simulator matching `spvoleReceiverSim`. -/
noncomputable def wordSimSPVOLEReceiver (F : SPVOLEFamily) (n : ℕ) (wBase : List Bool) :
    ProbComp WordSPVOLEReceiverView := do
  let s ← BitString.sampleList n
  let trOT ← F.otFam.wordSimOTS n (F.wordLevelSums n s)
  return ⟨s, BitString.listRow (F.R.bitLen n) 0 wBase, trOT⟩

/-- Word-level corrupted VOLE-Sender simulator matching `spvoleSenderSim`. -/
noncomputable def wordSimSPVOLESender (F : SPVOLEFamily) (n : ℕ) (α uBase vBase : List Bool) :
    ProbComp WordSPVOLESenderView := do
  let s' ← BitString.sampleList n
  let msgSum ← BitString.sampleList (F.R.bitLen n)
  let αC := BitString.listRow (F.d n) 0 α
  let sibSums := F.wordSibSums n s' αC
  let trOT ← F.otFam.wordSimOTR n (αC.map Bool.not) sibSums
  let vBaseC := BitString.listRow (F.R.bitLen n) 0 vBase
  return ⟨αC, BitString.listRow (F.R.bitLen n) 0 uBase, vBaseC, sibSums, trOT, msgSum,
    F.wordSenderOut n vBaseC αC sibSums msgSum⟩

/-- Distributional agreement of `wordSimSPVOLEReceiver` with `spvoleReceiverSim`. -/
theorem eval_wordSimSPVOLEReceiver_eq (F : SPVOLEFamily) (n : ℕ) (wBase : List Bool) :
    ProbComp.eval (F.wordSimSPVOLEReceiver n wBase) =
      (ProbComp.eval (spvoleReceiverSim (F.fixedGen n) (F.otFam.simOTS n)
        (F.R.decodeElem n wBase))).map (F.encodeReceiverView n) := by
  unfold wordSimSPVOLEReceiver spvoleReceiverSim
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    BitString.uniformList, ProbComp.eval_uniform, PMF.map_bind, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  dsimp only [Function.comp_def]
  rw [F.wordLevelSums_eq n s, BaseOTFamily.encodePairs, F.otFam.eval_wordSimOTS_eq n]
  refine congrArg (PMF.bind _) (funext fun trOT => ?_)
  simp only [PMF.pure_map, encodeReceiverView, F.R.encodeElem_decodeElem_eq_listRow]

/-- Distributional agreement of `wordSimSPVOLESender` with `spvoleSenderSim`. -/
theorem eval_wordSimSPVOLESender_eq (F : SPVOLEFamily) (n : ℕ) (α uBase vBase : List Bool) :
    ProbComp.eval (F.wordSimSPVOLESender n α uBase vBase) =
      (ProbComp.eval (spvoleSenderSim (F.fixedGen n) (F.leafEquiv n) (F.otFam.simOTR n)
        (fun i => α.getD i.val false) (F.R.decodeElem n uBase) (F.R.decodeElem n vBase))).map
        (F.encodeSenderView n) := by
  unfold wordSimSPVOLESender spvoleSenderSim
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map_bind]
  rw [BitString.eval_sampleList, BitString.uniformList, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun s' => ?_)
  dsimp only [Function.comp_def]
  rw [F.R.eval_sampleList_eq_uniform n, ProbComp.eval_uniform, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun msgSum => ?_)
  dsimp only [Function.comp_def]
  have hα : BitString.listRow (F.d n) 0 α =
      List.ofFn (fun i : Fin (F.d n) => α.getD i.val false) :=
    BitString.listRow_zero (F.d n) α
  have hnot : (List.ofFn (fun i : Fin (F.d n) => α.getD i.val false)).map Bool.not =
      List.ofFn (fun i : Fin (F.d n) => !(α.getD i.val false)) := by
    rw [List.map_ofFn]
    rfl
  rw [hα, hnot, F.wordSibSums_eq n s']
  have hsim : ProbComp.eval (F.otFam.wordSimOTR n
      (List.ofFn fun i : Fin (F.d n) => !(α.getD i.val false))
      (List.ofFn fun l => List.ofFn (spvoleSibSums (F.fixedGen n) s'
        (fun i => α.getD i.val false) l))) =
      ProbComp.eval (F.otFam.simOTR n (fun i => !(α.getD i.val false))
        (spvoleSibSums (F.fixedGen n) s' fun i => α.getD i.val false)) :=
    F.otFam.eval_wordSimOTR_eq n _ _
  rw [hsim]
  refine congrArg (PMF.bind _) (funext fun trOT => ?_)
  simp only [PMF.pure_map, encodeSenderView, ← F.R.encodeElem_decodeElem_eq_listRow,
    F.wordSenderOut_eq n]

/-- Uniform strict-PPT certificate for `wordSimSPVOLEReceiver`. -/
theorem isPPTOn_wordSimSPVOLEReceiver {F : SPVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn encSPVOLERecvSimInput encWordSPVOLEReceiverView fun p =>
      F.wordSimSPVOLEReceiver p.1 p.2 := by
  have _ := hF.ring.bitLen
  have _ := hF.ot.wordSimOTS
  have _ := poly_wordLevelSums hF (encIn := encProd encSPVOLERecvSimInput encBits)
    (param := fun ⟨⟨n, _⟩, _⟩ => n) (seed := fun ⟨_, s⟩ => s) (by polytime) (by polytime)
  realize_ppt [wordSimSPVOLEReceiver]

/-- Uniform strict-PPT certificate for `wordSimSPVOLESender`. -/
theorem isPPTOn_wordSimSPVOLESender {F : SPVOLEFamily} (hF : F.IsEfficient) :
    IsPPTOn encSPVOLESenderSimInput encWordSPVOLESenderView fun ⟨n, α, uBase, vBase⟩ =>
      F.wordSimSPVOLESender n α uBase vBase := by
  have _ := hF.ot.d
  have _ := hF.ring.bitLen
  let e1 := encProd encSPVOLESenderSimInput encBits
  let e2 := encProd e1 encBits
  let e3 := encProd e2 encBits
  have hs : IsPPTOn encSPVOLESenderSimInput encBits fun ⟨n, _, _, _⟩ => BitString.sampleList n := by
    realize_ppt
  have hmsg : IsPPTOn e1 encBits fun ⟨⟨n, _, _, _⟩, _⟩ => BitString.sampleList (F.R.bitLen n) := by
    realize_ppt
  have hα2 : ComputableInPolyTime
      (fun ⟨⟨⟨n, α, _, _⟩, _⟩, _⟩ => BitString.listRow (F.d n) 0 α) e2 encBits := by polytime
  have hsib2 := poly_wordSibSums hF (encIn := e2) (param := fun ⟨⟨⟨n, _, _, _⟩, _⟩, _⟩ => n)
    (seed := fun ⟨⟨_, s'⟩, _⟩ => s')
    (point := fun ⟨⟨⟨n, α, _, _⟩, _⟩, _⟩ => BitString.listRow (F.d n) 0 α)
    (by polytime) (by polytime) hα2
  have hnot2 : ComputableInPolyTime
      (fun ⟨⟨⟨n, α, _, _⟩, _⟩, _⟩ => (BitString.listRow (F.d n) 0 α).map Bool.not)
      e2 encBits := by
    have _ := hα2
    polytime
  have htr : IsPPTOn e2 encBits fun ⟨⟨⟨n, α, _, _⟩, s'⟩, _⟩ =>
      let αC := BitString.listRow (F.d n) 0 α
      F.otFam.wordSimOTR n (αC.map Bool.not) (F.wordSibSums n s' αC) :=
    hF.ot.wordSimOTR.preprocess
      ((by polytime : ComputableInPolyTime (fun ⟨⟨⟨n, _, _, _⟩, _⟩, _⟩ => n) e2 encUnary).prod
        (hnot2.prod hsib2))
  have hα3 := hα2.comp (.fst e2 encBits)
  have hsib3 := hsib2.comp (.fst e2 encBits)
  have huB3 : ComputableInPolyTime
      (fun ⟨⟨⟨⟨n, _, uBase, _⟩, _⟩, _⟩, _⟩ => BitString.listRow (F.R.bitLen n) 0 uBase)
      e3 encBits := by polytime
  have hvB3 : ComputableInPolyTime
      (fun ⟨⟨⟨⟨n, _, _, vBase⟩, _⟩, _⟩, _⟩ => BitString.listRow (F.R.bitLen n) 0 vBase)
      e3 encBits := by polytime
  have hmsg3 : ComputableInPolyTime (fun ⟨⟨_, msg⟩, _⟩ => msg) e3 encBits := by polytime
  have hv3 := poly_wordSenderOut hF (encIn := e3) (param := fun ⟨⟨⟨⟨n, _, _, _⟩, _⟩, _⟩, _⟩ => n)
    (vBase := fun ⟨⟨⟨⟨n, _, _, vBase⟩, _⟩, _⟩, _⟩ => BitString.listRow (F.R.bitLen n) 0 vBase)
    (point := fun ⟨⟨⟨⟨n, α, _, _⟩, _⟩, _⟩, _⟩ => BitString.listRow (F.d n) 0 α)
    (sibSums := fun ⟨⟨⟨⟨n, α, _, _⟩, s'⟩, _⟩, _⟩ =>
      F.wordSibSums n s' (BitString.listRow (F.d n) 0 α))
    (msgSum := fun ⟨⟨_, msg⟩, _⟩ => msg) (by polytime) hvB3 hα3 hsib3 hmsg3
  exact hs.bind_pair (hmsg.bind_pair (htr.map_pair
    (encWordSPVOLESenderView_mk_polyTime hα3 huB3 hvB3 hsib3 (.snd e2 encBits) hmsg3 hv3)))

/-- Uniform corrupted-Receiver OT-Sender reduction directly applying `spvoleToOTSenderDist`. -/
@[expose] def spvoleWordToOTSenderDist (F : SPVOLEFamily)
    (delta uBase vBase α : ℕ → List Bool)
    (D : ℕ → WordSPVOLEReceiverView × List (List Bool) → ProbComp Bool)
    (n : ℕ) (input : WordLevelSumOTSenderChal) : ProbComp Bool :=
  spvoleToOTSenderDist (F.fixedGen n) (F.leafEquiv n) (F.typedWBase delta uBase vBase n)
    (F.typedAlpha α n) (F.typedElem vBase n) (F.typedRecvDist D n)
    (BitString.ofList n input.rootSeed) (input.trS, F.otFam.decodeMsgs n input.chosen)

/-- Uniform corrupted-Sender OT-Receiver reduction directly applying `spvoleToOTRecvDist`. -/
@[expose] def spvoleWordToOTRecvDist (F : SPVOLEFamily)
    (delta uBase vBase α : ℕ → List Bool)
    (D : ℕ → WordSPVOLESenderView × List (List Bool) → ProbComp Bool)
    (n : ℕ) (input : WordLevelSumOTRecvChal) : ProbComp Bool :=
  spvoleToOTRecvDist (F.fixedGen n) (F.leafEquiv n) (F.typedWBase delta uBase vBase n)
    (F.typedAlpha α n) (F.typedElem uBase n) (F.typedElem vBase n) (F.typedSenderDist D n)
    (BitString.ofList n input.rootSeed) (F.otFam.decodeMsgs n input.chosen, input.trR)

/-- Uniform two-stage selective PPRF adversary directly applying `spvoleToPPRFDist`. -/
@[expose] def spvoleWordToPPRFAdv (F : SPVOLEFamily)
    (delta uBase vBase α : ℕ → List Bool)
    (D : ℕ → WordSPVOLESenderView × List (List Bool) → ProbComp Bool)
    (n : ℕ) : TwoStage Unit (List Bool) GGM.PuncturedChallenge Bool Unit where
  choose _ := pure (BitString.listRow (F.d n) 0 (α n), ())
  guess _ ch :=
    spvoleToPPRFDist (F.fixedGen n) (F.leafEquiv n) (F.otFam.simOTR n)
      (F.typedWBase delta uBase vBase n) (F.typedAlpha α n)
      (F.typedElem uBase n) (F.typedElem vBase n) (F.typedSenderDist D n)
      (F.decodePuncturedKey n ch.key, BitString.ofList n ch.value)

private def wordWBase (F : SPVOLEFamily) (n : ℕ) (delta uBase vBase : List Bool) : List Bool :=
  F.R.wordAdd n
    (F.R.wordMul n (BitString.listRow (F.R.bitLen n) 0 uBase)
      (BitString.listRow (F.R.bitLen n) 0 delta))
    (BitString.listRow (F.R.bitLen n) 0 vBase)

private theorem wordWBase_eq (F : SPVOLEFamily) (delta uBase vBase : ℕ → List Bool) (n : ℕ) :
    wordWBase F n (delta n) (uBase n) (vBase n) =
      F.R.encodeElem n (F.typedWBase delta uBase vBase n) := by
  simp only [wordWBase, typedWBase, typedElem, ← F.R.encodeElem_decodeElem_eq_listRow,
    BitRingFamily.encodeElem, F.R.wordMul_eq, F.R.wordAdd_eq]

private def wordTreeMsgSum (F : SPVOLEFamily) (n : ℕ) (wBase sC : List Bool) : List Bool :=
  F.R.wordSub n wBase (F.R.wordSum n (F.wordTreeLeaves n sC))

private def wordPPRFMsgSum (F : SPVOLEFamily) (n : ℕ) (wBase yC αC : List Bool)
    (pkC : GGM.PuncturedKeyWord) : List Bool :=
  F.R.wordSub n wBase (F.R.wordAdd n yC
    (F.R.wordSum n (F.wordPuncLeavesAt n pkC αC (F.R.wordZero n))))

private def wordOTSenderReduction (F : SPVOLEFamily) (delta uBase vBase α : ℕ → List Bool)
    (D : ℕ → WordSPVOLEReceiverView × List (List Bool) → ProbComp Bool)
    (n : ℕ) (input : WordLevelSumOTSenderChal) : ProbComp Bool :=
  let sC := BitString.listRow n 0 input.rootSeed
  let wBaseC := wordWBase F n (delta n) (uBase n) (vBase n)
  let msgSum := wordTreeMsgSum F n wBaseC sC
  let v := F.wordSenderOut n (BitString.listRow (F.R.bitLen n) 0 (vBase n))
    (BitString.listRow (F.d n) 0 (α n)) (F.otFam.wordCanonMsgs n input.chosen) msgSum
  D n (⟨sC, wBaseC, input.trS⟩, v)

private def wordOTRecvReduction (F : SPVOLEFamily) (delta uBase vBase α : ℕ → List Bool)
    (D : ℕ → WordSPVOLESenderView × List (List Bool) → ProbComp Bool)
    (n : ℕ) (input : WordLevelSumOTRecvChal) : ProbComp Bool :=
  let sC := BitString.listRow n 0 input.rootSeed
  let wBaseC := wordWBase F n (delta n) (uBase n) (vBase n)
  let uBaseC := BitString.listRow (F.R.bitLen n) 0 (uBase n)
  let vBaseC := BitString.listRow (F.R.bitLen n) 0 (vBase n)
  let αC := BitString.listRow (F.d n) 0 (α n)
  let chC := F.otFam.wordCanonMsgs n input.chosen
  let msgSum := wordTreeMsgSum F n wBaseC sC
  let v := F.wordSenderOut n vBaseC αC chC msgSum
  D n (⟨αC, uBaseC, vBaseC, chC, input.trR, msgSum, v⟩, F.wordTreeLeaves n sC)

private noncomputable def wordPPRFGuessReduction (F : SPVOLEFamily)
    (delta uBase vBase α : ℕ → List Bool)
    (D : ℕ → WordSPVOLESenderView × List (List Bool) → ProbComp Bool)
    (n : ℕ) (ch : GGM.PuncturedChallenge) : ProbComp Bool := do
  let pkC : GGM.PuncturedKeyWord :=
    ⟨BitString.listRow (F.d n) 0 ch.key.puncturedPoint, F.otFam.wordCanonMsgs n ch.key.copath⟩
  let yC := BitString.listRow n 0 ch.value
  let αC := BitString.listRow (F.d n) 0 (α n)
  let wBaseC := wordWBase F n (delta n) (uBase n) (vBase n)
  let sibSums := F.wordSibSumsOfCopath n pkC
  let trOT ← F.otFam.wordSimOTR n (αC.map Bool.not) sibSums
  let msgSum := wordPPRFMsgSum F n wBaseC yC αC pkC
  let vBaseC := BitString.listRow (F.R.bitLen n) 0 (vBase n)
  let v := F.wordSenderOut n vBaseC αC sibSums msgSum
  D n (⟨αC, BitString.listRow (F.R.bitLen n) 0 (uBase n), vBaseC, sibSums, trOT, msgSum, v⟩,
    F.wordPuncLeavesAt n pkC αC yC)

private theorem eval_wordOTSenderReduction_eq (F : SPVOLEFamily)
    (delta uBase vBase α : ℕ → List Bool)
    (D : ℕ → WordSPVOLEReceiverView × List (List Bool) → ProbComp Bool)
    (n : ℕ) (input : WordLevelSumOTSenderChal) :
    ProbComp.eval (wordOTSenderReduction F delta uBase vBase α D n input) =
      ProbComp.eval (F.spvoleWordToOTSenderDist delta uBase vBase α D n input) := by
  unfold wordOTSenderReduction wordTreeMsgSum spvoleWordToOTSenderDist spvoleToOTSenderDist
    typedRecvDist encodeReceiverView
  dsimp only
  simp only [← F.R.encodeElem_decodeElem_eq_listRow]
  simp only [BitString.listRow_zero, wordWBase_eq, F.otFam.wordCanonMsgs_eq, Equiv.refl_apply,
    F.wordTreeLeaves_eq n, wordSum_encodeFieldVec, F.R.wordSub_eq, F.wordSenderOut_eq n]
  rfl

private theorem eval_wordOTRecvReduction_eq (F : SPVOLEFamily)
    (delta uBase vBase α : ℕ → List Bool)
    (D : ℕ → WordSPVOLESenderView × List (List Bool) → ProbComp Bool)
    (n : ℕ) (input : WordLevelSumOTRecvChal) :
    ProbComp.eval (wordOTRecvReduction F delta uBase vBase α D n input) =
      ProbComp.eval (F.spvoleWordToOTRecvDist delta uBase vBase α D n input) := by
  unfold wordOTRecvReduction wordTreeMsgSum spvoleWordToOTRecvDist spvoleToOTRecvDist
    typedSenderDist encodeSenderView
  dsimp only
  simp only [← F.R.encodeElem_decodeElem_eq_listRow]
  simp only [BitString.listRow_zero, wordWBase_eq, F.otFam.wordCanonMsgs_eq, Equiv.refl_apply,
    F.wordTreeLeaves_eq n, wordSum_encodeFieldVec, F.R.wordSub_eq, F.wordSenderOut_eq n]
  rfl

private theorem eval_wordPPRFGuessReduction_eq (F : SPVOLEFamily)
    (delta uBase vBase α : ℕ → List Bool)
    (D : ℕ → WordSPVOLESenderView × List (List Bool) → ProbComp Bool)
    (n : ℕ) (ch : GGM.PuncturedChallenge) :
    ProbComp.eval (wordPPRFGuessReduction F delta uBase vBase α D n ch) =
      ProbComp.eval ((F.spvoleWordToPPRFAdv delta uBase vBase α D n).guess () ch) := by
  have hpk : (⟨BitString.listRow (F.d n) 0 ch.key.puncturedPoint,
      F.otFam.wordCanonMsgs n ch.key.copath⟩ : GGM.PuncturedKeyWord) =
      .ofFinite (F.decodePuncturedKey n ch.key) := by
    ext <;> simp [decodePuncturedKey, GGM.PuncturedKeyWord.ofFinite, BitString.listRow_zero,
      F.otFam.wordCanonMsgs_eq]
  have hy : BitString.listRow n 0 ch.value =
      F.R.encodeElem n (F.leafEquiv n (BitString.ofList n ch.value)) :=
    (BitString.listRow_zero n ch.value).trans (F.encodeElem_leafEquiv n _).symm
  have hadd : ∀ x y, F.R.wordAdd n (F.R.encodeElem n x) (F.R.encodeElem n y) =
      F.R.encodeElem n (x + y) := F.R.wordAdd_eq n
  dsimp only [wordPPRFGuessReduction, wordPPRFMsgSum, spvoleWordToPPRFAdv, spvoleToPPRFDist,
    typedSenderDist, encodeSenderView]
  rw [hpk]
  simp only [← F.R.encodeElem_decodeElem_eq_listRow]
  simp only [ProbComp.eval_bind, hy, BitString.listRow_zero, List.map_ofFn,
    F.wordSibSumsOfCopath_eq n, wordWBase_eq, wordPuncLeavesAt_eq, wordSum_puncLeavesAt_zero,
    hadd, F.R.wordSub_eq, F.wordSenderOut_eq n]
  exact congrArg (PMF.bind · _) (F.otFam.eval_wordSimOTR_eq n (fun l => !(F.typedAlpha α n l)) _)

private theorem poly_wordWBase {F : SPVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {delta uBase vBase : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hdel : ComputableInPolyTime delta encIn encBits)
    (hu : ComputableInPolyTime uBase encIn encBits)
    (hv : ComputableInPolyTime vBase encIn encBits) :
    ComputableInPolyTime (fun a => wordWBase F (param a) (delta a) (uBase a) (vBase a))
      encIn encBits := by
  have _ := hF.ring.bitLen
  have _ := hF.ring.wordAdd
  have _ := hF.ring.wordMul
  unfold wordWBase
  polytime

private theorem poly_wordTreeMsgSum {F : SPVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {wBase sC : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hwB : ComputableInPolyTime wBase encIn encBits)
    (hsC : ComputableInPolyTime sC encIn encBits) :
    ComputableInPolyTime (fun a => wordTreeMsgSum F (param a) (wBase a) (sC a)) encIn encBits := by
  have _ := hF.ring.wordAdd
  have _ := hF.ring.wordNeg
  have _ := BitRingFamily.poly_wordSum hF.ring hparam (poly_wordTreeLeaves hF hparam hsC)
  unfold wordTreeMsgSum BitRingFamily.wordSub
  polytime

private theorem poly_wordPPRFMsgSum {F : SPVOLEFamily} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {wBase yC αC : α → List Bool}
    {pkC : α → GGM.PuncturedKeyWord}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hwB : ComputableInPolyTime wBase encIn encBits)
    (hyC : ComputableInPolyTime yC encIn encBits)
    (hαC : ComputableInPolyTime αC encIn encBits)
    (hpkC : ComputableInPolyTime pkC encIn GGM.encPuncturedKeyWord) :
    ComputableInPolyTime (fun a => wordPPRFMsgSum F (param a) (wBase a) (yC a) (αC a) (pkC a))
      encIn encBits := by
  have _ := hF.ring.wordAdd
  have _ := hF.ring.wordNeg
  have _ := BitRingFamily.poly_wordSum hF.ring hparam
    (poly_wordPuncLeavesAt hF hparam hpkC hαC (hF.ring.wordZero.comp hparam))
  unfold wordPPRFMsgSum BitRingFamily.wordSub
  polytime

private theorem poly_wordOTChalBundle {F : SPVOLEFamily} (hF : F.IsEfficient)
    {β : Type} {encIn : β ↪ List Bool} {param : β → ℕ} {rootSeed : β → List Bool}
    {chosen : β → List (List Bool)} {delta uBase vBase α : ℕ → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hseed : ComputableInPolyTime rootSeed encIn encBits)
    (hchosen : ComputableInPolyTime chosen encIn (encList encBits))
    (hdel : ComputableInPolyTime delta encUnary encBits)
    (hu : ComputableInPolyTime uBase encUnary encBits)
    (hv : ComputableInPolyTime vBase encUnary encBits)
    (hα : ComputableInPolyTime α encUnary encBits) :
    ComputableInPolyTime (fun b => BitString.listRow (param b) 0 (rootSeed b)) encIn encBits ∧
    ComputableInPolyTime (fun b => wordWBase F (param b) (delta (param b)) (uBase (param b))
      (vBase (param b))) encIn encBits ∧
    ComputableInPolyTime (fun b => BitString.listRow (F.d (param b)) 0 (α (param b)))
      encIn encBits ∧
    ComputableInPolyTime (fun b => F.otFam.wordCanonMsgs (param b) (chosen b))
      encIn (encList encBits) ∧
    ComputableInPolyTime (fun b => wordTreeMsgSum F (param b)
      (wordWBase F (param b) (delta (param b)) (uBase (param b)) (vBase (param b)))
      (BitString.listRow (param b) 0 (rootSeed b))) encIn encBits ∧
    ComputableInPolyTime (fun b =>
      let sC := BitString.listRow (param b) 0 (rootSeed b)
      let wBaseC := wordWBase F (param b) (delta (param b)) (uBase (param b)) (vBase (param b))
      F.wordSenderOut (param b) (BitString.listRow (F.R.bitLen (param b)) 0 (vBase (param b)))
        (BitString.listRow (F.d (param b)) 0 (α (param b)))
        (F.otFam.wordCanonMsgs (param b) (chosen b))
        (wordTreeMsgSum F (param b) wBaseC sC)) encIn (encList encBits) := by
  have _ := hF.ring.bitLen
  have hsC : ComputableInPolyTime (fun b => BitString.listRow (param b) 0 (rootSeed b))
      encIn encBits := by polytime
  have hwB := poly_wordWBase hF hparam (hdel.comp hparam) (hu.comp hparam) (hv.comp hparam)
  have hvB : ComputableInPolyTime
      (fun b => BitString.listRow (F.R.bitLen (param b)) 0 (vBase (param b))) encIn encBits := by
    polytime
  have hαC := ComputableInPolyTime.bitsRowWithInput (hF.ot.d.comp hparam) (.const 0)
    (hα.comp hparam)
  have hchC := BaseOTFamily.poly_wordCanonMsgs hF.ot hparam hchosen
  have hmsg := poly_wordTreeMsgSum hF hparam hwB hsC
  exact ⟨hsC, hwB, hαC, hchC, hmsg, poly_wordSenderOut hF hparam hvB hαC hchC hmsg⟩

/-- Uniform strict-PPT certificate for `spvoleWordToOTSenderDist`. -/
theorem isPPTOn_spvoleWordToOTSenderDist {F : SPVOLEFamily} (hF : F.IsEfficient)
    {delta uBase vBase α : ℕ → List Bool}
    {D : ℕ → WordSPVOLEReceiverView × List (List Bool) → ProbComp Bool}
    (hdel : ComputableInPolyTime delta encUnary encBits)
    (hu : ComputableInPolyTime uBase encUnary encBits)
    (hv : ComputableInPolyTime vBase encUnary encBits)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hD : IsPPTOn encSPVOLERecvInput encBool fun p => D p.1 p.2) :
    IsPPTOn encLevelSumOTSenderChalInput encBool fun p =>
      F.spvoleWordToOTSenderDist delta uBase vBase α D p.1 p.2 := by
  refine (?_ : IsPPTOn encLevelSumOTSenderChalInput encBool fun p =>
      wordOTSenderReduction F delta uBase vBase α D p.1 p.2).congr
    fun p => eval_wordOTSenderReduction_eq F delta uBase vBase α D p.1 p.2
  let eIn := encLevelSumOTSenderChalInput
  have hn : ComputableInPolyTime (fun p : ℕ × WordLevelSumOTSenderChal => p.1) eIn encUnary :=
    .fst _ _
  obtain ⟨hsC, hwB, _, _, _, hvOut⟩ := poly_wordOTChalBundle hF (encIn := eIn) hn
    (rootSeed := fun p => p.2.rootSeed) (by polytime)
    (by polytime : ComputableInPolyTime (fun p : ℕ × WordLevelSumOTSenderChal => p.2.chosen)
      eIn (encList encBits)) hdel hu hv hα
  have hview := encWordSPVOLEReceiverView_mk_polyTime hsC hwB
    (by polytime : ComputableInPolyTime (fun p : ℕ × WordLevelSumOTSenderChal => p.2.trS)
      eIn encBits)
  exact hD.preprocess (hn.prod (hview.prod hvOut))

/-- Uniform strict-PPT certificate for `spvoleWordToOTRecvDist`. -/
theorem isPPTOn_spvoleWordToOTRecvDist {F : SPVOLEFamily} (hF : F.IsEfficient)
    {delta uBase vBase α : ℕ → List Bool}
    {D : ℕ → WordSPVOLESenderView × List (List Bool) → ProbComp Bool}
    (hdel : ComputableInPolyTime delta encUnary encBits)
    (hu : ComputableInPolyTime uBase encUnary encBits)
    (hv : ComputableInPolyTime vBase encUnary encBits)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hD : IsPPTOn encSPVOLESenderInput encBool fun p => D p.1 p.2) :
    IsPPTOn encLevelSumOTRecvChalInput encBool fun p =>
      F.spvoleWordToOTRecvDist delta uBase vBase α D p.1 p.2 := by
  refine (?_ : IsPPTOn encLevelSumOTRecvChalInput encBool fun p =>
      wordOTRecvReduction F delta uBase vBase α D p.1 p.2).congr
    fun p => eval_wordOTRecvReduction_eq F delta uBase vBase α D p.1 p.2
  have _ := hF.ring.bitLen
  let eIn := encLevelSumOTRecvChalInput
  have hn : ComputableInPolyTime (fun p : ℕ × WordLevelSumOTRecvChal => p.1) eIn encUnary :=
    .fst _ _
  obtain ⟨hsC, _, hαC, hchC, hmsg, hvOut⟩ := poly_wordOTChalBundle hF (encIn := eIn) hn
    (rootSeed := fun p => p.2.rootSeed) (by polytime) (by polytime : ComputableInPolyTime
      (fun p : ℕ × WordLevelSumOTRecvChal => p.2.chosen) eIn (encList encBits)) hdel hu hv hα
  have huB : ComputableInPolyTime (fun ⟨n, _⟩ => BitString.listRow (F.R.bitLen n) 0 (uBase n))
      eIn encBits := by polytime
  have hvB : ComputableInPolyTime (fun ⟨n, _⟩ => BitString.listRow (F.R.bitLen n) 0 (vBase n))
      eIn encBits := by polytime
  have hview := encWordSPVOLESenderView_mk_polyTime hαC huB hvB hchC
    (by polytime : ComputableInPolyTime (fun p : ℕ × WordLevelSumOTRecvChal => p.2.trR)
      eIn encBits) hmsg hvOut
  exact hD.preprocess (hn.prod (hview.prod (poly_wordTreeLeaves hF hn hsC)))

/-- Uniform strict-PPT two-stage certificate for `spvoleWordToPPRFAdv`. -/
theorem isPPT_spvoleWordToPPRFAdv {F : SPVOLEFamily} (hF : F.IsEfficient)
    {delta uBase vBase α : ℕ → List Bool}
    {D : ℕ → WordSPVOLESenderView × List (List Bool) → ProbComp Bool}
    (hdel : ComputableInPolyTime delta encUnary encBits)
    (hu : ComputableInPolyTime uBase encUnary encBits)
    (hv : ComputableInPolyTime vBase encUnary encBits)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hD : IsPPTOn encSPVOLESenderInput encBool fun p => D p.1 p.2) :
    TwoStage.IsPPT encUnit encBits GGM.encPuncturedChallenge encBool encUnit
      (F.spvoleWordToPPRFAdv delta uBase vBase α D) where
  choose := by have _ := hF.ot.d; realize_ppt [spvoleWordToPPRFAdv]
  guess := by
    refine (?_ : IsPPTOn (encProd encUnary (encProd encUnit GGM.encPuncturedChallenge)) encBool
        fun ⟨n, _, ch⟩ => wordPPRFGuessReduction F delta uBase vBase α D n ch).congr
      fun ⟨n, _, ch⟩ => eval_wordPPRFGuessReduction_eq F delta uBase vBase α D n ch
    have _ := hF.ring.bitLen; have _ := hF.ot.wordSimOTR
    let eIn := encProd encUnary (encProd encUnit GGM.encPuncturedChallenge)
    let p1 := ComputableInPolyTime.fst eIn encBits
    have hn : ComputableInPolyTime (fun p : ℕ × Unit × GGM.PuncturedChallenge => p.1)
        eIn encUnary := .fst _ _
    have hch : ComputableInPolyTime (fun ⟨_, _, ch⟩ => ch) eIn GGM.encPuncturedChallenge :=
      ComputableInPolyTime.comp (.snd encUnit _) (.snd encUnary _)
    have hkey := GGM.encPuncturedChallenge_key_polyTime hch
    have hpkC := GGM.encPuncturedKeyWord_mk_polyTime
      (ComputableInPolyTime.bitsRowWithInput (hF.ot.d.comp hn) (.const 0)
        (GGM.encPuncturedKeyWord_puncturedPoint_polyTime hkey))
      (BaseOTFamily.poly_wordCanonMsgs hF.ot hn (GGM.encPuncturedKeyWord_copath_polyTime hkey))
    have hαC := ComputableInPolyTime.bitsRowWithInput (hF.ot.d.comp hn) (.const 0) (hα.comp hn)
    have hsib := poly_wordSibSumsOfCopath hF hn hpkC
    have htr : IsPPTOn eIn encBits fun ⟨n, _, ch⟩ =>
        F.otFam.wordSimOTR n ((BitString.listRow (F.d n) 0 (α n)).map Bool.not)
          (F.wordSibSumsOfCopath n ⟨BitString.listRow (F.d n) 0 ch.key.puncturedPoint,
            F.otFam.wordCanonMsgs n ch.key.copath⟩) := by realize_ppt
    have hyO : ComputableInPolyTime (fun ⟨⟨n, _, ch⟩, _⟩ => BitString.listRow n 0 ch.value)
        (encProd eIn encBits) encBits := by
      have _ := (GGM.encPuncturedChallenge_value_polyTime hch).comp p1
      polytime
    have hpad (f : ℕ → List Bool) (hf : ComputableInPolyTime f encUnary encBits) :
        ComputableInPolyTime (fun ⟨⟨n, _, _⟩, _⟩ => BitString.listRow (F.R.bitLen n) 0 (f n))
          (encProd eIn encBits) encBits := by polytime
    have hmsgO := poly_wordPPRFMsgSum hF (hn.comp p1)
      (poly_wordWBase hF (hn.comp p1) (hdel.comp (hn.comp p1)) (hu.comp (hn.comp p1))
        (hv.comp (hn.comp p1))) hyO (hαC.comp p1) (hpkC.comp p1)
    have hview := encWordSPVOLESenderView_mk_polyTime (hαC.comp p1) (hpad uBase hu) (hpad vBase hv)
      (hsib.comp p1) (.snd eIn encBits) hmsgO
      (poly_wordSenderOut hF (hn.comp p1) (hpad vBase hv) (hαC.comp p1) (hsib.comp p1) hmsgO)
    exact htr.bind_pair (hD.preprocess ((hn.comp p1).prod (hview.prod
      (poly_wordPuncLeavesAt hF (hn.comp p1) (hpkC.comp p1) (hαC.comp p1) hyO))))

private theorem decodeMsgs_ofFn_id (F : SPVOLEFamily) (n : ℕ)
    (v : Fin (F.d n) → BitString n) :
    F.otFam.decodeMsgs n (List.ofFn fun i => List.ofFn (v i)) = v := by
  simpa only [Equiv.refl_apply] using F.otFam.decodeMsgs_ofFn n v

/-- Along every deterministic polynomial-time input schedule `(delta, uBase, vBase, α)` over an
arbitrary exact-width dyadic finite commutative ring family (`F.R.bitLen n = n`) with polynomially
bounded domain size (`PolynomiallyBounded fun n => 2 ^ F.d n`), if `F` satisfies the novel
randomized-root level-sum Base-OT sender assumption `F.LevelSumOTSenderInd α`, then every uniform
strict-PPT distinguisher `D` has `Negligible` advantage in the declared-transcript / declared-state
interactive SPVOLE corrupted VOLE-Receiver comparison game against `spvoleReceiverSim`. -/
theorem negligible_corruptReceiverAdvantage_of_levelSumOTSenderInd {F : SPVOLEFamily}
    (hF : F.IsEfficient) {delta uBase vBase α : ℕ → List Bool}
    (hdel : ComputableInPolyTime delta encUnary encBits)
    (hu : ComputableInPolyTime uBase encUnary encBits)
    (hv : ComputableInPolyTime vBase encUnary encBits)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hOT : F.LevelSumOTSenderInd α)
    {D : ℕ → WordSPVOLEReceiverView × List (List Bool) → ProbComp Bool}
    (hD : IsPPTOn encSPVOLERecvInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval do
          let out ← spvoleExec (F.fixedGen n) (F.leafEquiv n) (F.otFam.ot n)
            (F.typedWBase delta uBase vBase n) (F.typedAlpha α n)
            (F.typedElem uBase n) (F.typedElem vBase n)
          F.typedRecvDist D n (out.receiverView, out.v))
        (ProbComp.eval do
          let viewR ← spvoleReceiverSim (F.fixedGen n) (F.otFam.simOTS n)
            (F.typedWBase delta uBase vBase n)
          F.typedRecvDist D n (viewR, fun x =>
            F.leafEquiv n (GGM.evalBits (F.fixedGen n) viewR.rootSeed x) -
              (if x = F.typedAlpha α n then F.typedElem uBase n else 0) *
                F.typedElem delta n)) := by
  let adv := F.spvoleWordToOTSenderDist delta uBase vBase α D
  have hRed := hOT adv (isPPTOn_spvoleWordToOTSenderDist hF hdel hu hv hα hD)
  refine negligible_of_le hRed fun n => ?_
  rw [spvoleExec_eval_recv_real_eq, spvoleExec_eval_recv_sim_eq _ _ _ (rfl : F.typedWBase .. = _)]
  have h1 : (PMF.uniformOfFintype (BitString n)).bind (fun s =>
        ProbComp.eval ((F.otFam.ot n).exec (spvoleLevelSums (F.fixedGen n) (F.d n) s)
            (fun l => !(F.typedAlpha α n l)) >>= fun r =>
          spvoleToOTSenderDist (F.fixedGen n) (F.leafEquiv n)
            (F.typedWBase delta uBase vBase n) (F.typedAlpha α n) (F.typedElem vBase n)
            (F.typedRecvDist D n) s (r.senderTranscript, r.chosen))) =
      F.levelSumOTSenderRealGame α adv n := by
    simp only [levelSumOTSenderRealGame, adv, spvoleWordToOTSenderDist, BitString.ofList_ofFn,
      pmf_norm, ProbComp.eval_uniform, F.decodeMsgs_ofFn_id]
  have h2 : (PMF.uniformOfFintype (BitString n)).bind (fun s =>
        ProbComp.eval (F.otFam.simOTS n (spvoleLevelSums (F.fixedGen n) (F.d n) s) >>= fun trS =>
          spvoleToOTSenderDist (F.fixedGen n) (F.leafEquiv n)
            (F.typedWBase delta uBase vBase n) (F.typedAlpha α n) (F.typedElem vBase n)
            (F.typedRecvDist D n) s (trS, spvoleSibSums (F.fixedGen n) s (F.typedAlpha α n)))) =
      F.levelSumOTSenderIdealGame α adv n := by
    simp only [levelSumOTSenderIdealGame, adv, spvoleWordToOTSenderDist, BitString.ofList_ofFn,
      pmf_norm, ProbComp.eval_uniform, F.decodeMsgs_ofFn_id]
    rfl
  rw [h1, h2]

/-- Along every deterministic polynomial-time input schedule `(delta, uBase, vBase, α)` over an
arbitrary exact-width dyadic finite commutative ring family (`F.R.bitLen n = n`) with polynomially
bounded domain size (`PolynomiallyBounded fun n => 2 ^ F.d n`), if `F` satisfies the novel
randomized-root level-sum Base-OT receiver assumption `F.LevelSumOTRecvInd α` and `F.generator` is
a uniform strict-PPT `PseudorandomGenerator`, then every uniform strict-PPT distinguisher `D` has
`Negligible` advantage in the declared-transcript / declared-state interactive SPVOLE corrupted
VOLE-Sender comparison game against `spvoleSenderSim`. -/
theorem negligible_corruptSenderAdvantage_of_levelSumOTRecvInd_prg {F : SPVOLEFamily}
    (hF : F.IsEfficient) {delta uBase vBase α : ℕ → List Bool}
    (hdel : ComputableInPolyTime delta encUnary encBits)
    (hu : ComputableInPolyTime uBase encUnary encBits)
    (hv : ComputableInPolyTime vBase encUnary encBits)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hOT : F.LevelSumOTRecvInd α)
    (hPRG : PseudorandomGenerator F.generator F.genLen)
    {D : ℕ → WordSPVOLESenderView × List (List Bool) → ProbComp Bool}
    (hD : IsPPTOn encSPVOLESenderInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval do
          let out ← spvoleExec (F.fixedGen n) (F.leafEquiv n) (F.otFam.ot n)
            (F.typedWBase delta uBase vBase n) (F.typedAlpha α n)
            (F.typedElem uBase n) (F.typedElem vBase n)
          F.typedSenderDist D n (out.senderView, out.w))
        (ProbComp.eval do
          let viewS ← spvoleSenderSim (F.fixedGen n) (F.leafEquiv n) (F.otFam.simOTR n)
            (F.typedAlpha α n) (F.typedElem uBase n) (F.typedElem vBase n)
          F.typedSenderDist D n (viewS, fun x =>
            (if x = F.typedAlpha α n then F.typedElem uBase n else 0) * F.typedElem delta n +
              viewS.v x)) := by
  let advOT := F.spvoleWordToOTRecvDist delta uBase vBase α D
  let advPPRF := F.spvoleWordToPPRFAdv delta uBase vBase α D
  have _ := hOT advOT (isPPTOn_spvoleWordToOTRecvDist hF hdel hu hv hα hD)
  have _ := hPRG.ggmSelectivePuncturedSecure F.hdouble hF.ot.d encUnit advPPRF
    (isPPT_spvoleWordToPPRFAdv hF hdel hu hv hα hD)
  let realG (n : ℕ) : Game := ProbComp.eval do
    let out ← spvoleExec (F.fixedGen n) (F.leafEquiv n) (F.otFam.ot n)
      (F.typedWBase delta uBase vBase n) (F.typedAlpha α n)
      (F.typedElem uBase n) (F.typedElem vBase n)
    F.typedSenderDist D n (out.senderView, out.w)
  let idealG (n : ℕ) : Game := ProbComp.eval do
    let viewS ← spvoleSenderSim (F.fixedGen n) (F.leafEquiv n) (F.otFam.simOTR n)
      (F.typedAlpha α n) (F.typedElem uBase n) (F.typedElem vBase n)
    F.typedSenderDist D n (viewS, fun x =>
      (if x = F.typedAlpha α n then F.typedElem uBase n else 0) * F.typedElem delta n + viewS.v x)
  have hbound : ∀ n, Game.advantage (realG n) (idealG n) ≤
      Game.advantage (F.levelSumOTRecvRealGame α advOT n) (F.levelSumOTRecvIdealGame α advOT n) +
      Game.advantage (ProbComp.eval (GGM.pprfSelectiveRealGame F.generator F.d advPPRF n))
        (ProbComp.eval (GGM.pprfSelectiveIdealGame F.generator F.d advPPRF n)) := fun n => by
    have hRealOT : realG n = F.levelSumOTRecvRealGame α advOT n := by
      dsimp only [realG]
      rw [spvoleExec_eval_sender_real_eq]
      simp only [levelSumOTRecvRealGame, advOT, spvoleWordToOTRecvDist, BitString.ofList_ofFn,
        pmf_norm, ProbComp.eval_uniform, F.decodeMsgs_ofFn_id]
    have hIdealOT : F.levelSumOTRecvIdealGame α advOT n =
        ProbComp.eval (GGM.pprfSelectiveRealGame F.generator F.d advPPRF n) := by
      trans ((pprfRealDist (F.fixedGen n) (F.typedAlpha α n)).bind fun p =>
          ProbComp.eval (spvoleToPPRFDist (F.fixedGen n) (F.leafEquiv n) (F.otFam.simOTR n)
            (F.typedWBase delta uBase vBase n) (F.typedAlpha α n)
            (F.typedElem uBase n) (F.typedElem vBase n) (F.typedSenderDist D n) p))
      · rw [← spvoleExec_eval_sender_otSim_eq]
        simp only [levelSumOTRecvIdealGame, advOT, spvoleWordToOTRecvDist, BitString.ofList_ofFn,
          pmf_norm, ProbComp.eval_uniform, F.decodeMsgs_ofFn_id]
        rfl
      · simp only [GGM.pprfSelectiveRealGame, advPPRF, spvoleWordToPPRFAdv, BitString.listRow_zero,
          List.length_ofFn, ↓reduceIte, pprfRealDist, BitString.eval_sampleList,
          BitString.uniformList, pmf_norm, ggmPunctureWord_ofFn_fixedGen,
          decodePuncturedKey_ofFinite]
        refine congrArg (PMF.bind _) (funext fun s => ?_)
        rw [← ofFn_evalBits_fixedGen, BitString.ofList_ofFn]
    have hIdealPPRF : ProbComp.eval (GGM.pprfSelectiveIdealGame F.generator F.d advPPRF n) =
        idealG n := by
      dsimp only [idealG]
      rw [← spvoleToPPRFDist_ideal_eq_sim (F.fixedGen n) (F.leafEquiv n) (F.otFam.simOTR n)
        (rfl : F.typedWBase .. = _)]
      simp only [GGM.pprfSelectiveIdealGame, advPPRF, spvoleWordToPPRFAdv, BitString.listRow_zero,
        List.length_ofFn, ↓reduceIte, pprfIdealDist, BitString.eval_sampleList,
        BitString.uniformList, pmf_norm, ggmPunctureWord_ofFn_fixedGen,
        decodePuncturedKey_ofFinite, BitString.ofList_ofFn]
    rw [hRealOT, ← hIdealPPRF]
    exact (Game.advantage_triangle _ _ _).trans (add_le_add (by rw [hIdealOT]) le_rfl)
  negligible using hbound

end SPVOLEFamily

/-! ## 3. Growing-Parameter Non-Vacuity Witnesses -/

section SPVOLEWitness

private def witnessSPVOLEFamOf (g : List Bool → List Bool) (len : ℕ → ℕ)
    (hgenLen : ∀ s, (g s).length = len s.length) (hdouble : ∀ n, 2 * n ≤ len n) :
    SPVOLEFamily where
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
      eval_wordSimOTR_eq := fun _ _ _ => rfl }

private theorem witnessSPVOLEFamOf_isEfficient {g : List Bool → List Bool} {len : ℕ → ℕ}
    (hgenLen : ∀ s, (g s).length = len s.length) (hdouble : ∀ n, 2 * n ≤ len n)
    (hg : ComputableInPolyTime g encBits encBits) :
    (witnessSPVOLEFamOf g len hgenLen hdouble).IsEfficient where
  ring := bitVecRingFamilyOf_isEfficient (by polytime)
  twoPowD := by unfold witnessSPVOLEFamOf SPVOLEFamily.d; exact PolynomiallyBounded.const 2
  generator := hg
  ot :=
    { d := by unfold witnessSPVOLEFamOf; polytime
      msgLen := by polytime
      wordSimOTS := by unfold witnessSPVOLEFamOf; realize_ppt
      wordSimOTR := by unfold witnessSPVOLEFamOf; realize_ppt }

/-- Unconditional growing-parameter non-vacuity witness (`Fin n → ZMod 2` of size `2 ^ n`, depth
`d n = 1`, ideal Base-OT, nonzero schedules `Δ = uBase = 1` with `uBase * Δ ≠ 0` at `n = 1`)
checking `IsEfficient`, exact `VOLECorrelation.Valid` via `spvoleExec_correct`, both novel OT
assumptions, both strict-PPT simulators, and
`negligible_corruptReceiverAdvantage_of_levelSumOTSenderInd`. -/
private example :
    let F := witnessSPVOLEFamOf (fun s => s ++ s) (fun n => 2 * n) (fun s => by simp; omega)
      (fun _ => le_rfl)
    let oneS : ℕ → List Bool := fun n => List.replicate n true
    let zeroS : ℕ → List Bool := fun n => List.replicate n false
    let α : ℕ → List Bool := fun _ => [false]
    F.IsEfficient ∧
    F.typedElem oneS 1 * F.typedElem oneS 1 ≠ 0 ∧
    (∀ n out, out ∈ (ProbComp.eval (spvoleExec (F.fixedGen n) (F.leafEquiv n) (F.otFam.ot n)
        (F.typedWBase oneS oneS zeroS n) (F.typedAlpha α n) (F.typedElem oneS n)
        (F.typedElem zeroS n))).support →
      (out.toVOLECorrelation (F.typedElem oneS n)).Valid) ∧
    F.LevelSumOTSenderInd α ∧ F.LevelSumOTRecvInd α ∧
    (IsPPTOn encSPVOLERecvSimInput encWordSPVOLEReceiverView fun p =>
      F.wordSimSPVOLEReceiver p.1 p.2) ∧
    (IsPPTOn encSPVOLESenderSimInput encWordSPVOLESenderView fun ⟨n, a, u, v⟩ =>
      F.wordSimSPVOLESender n a u v) ∧
    (∀ D, IsPPTOn encSPVOLERecvInput encBool (fun p => D p.1 p.2) →
      Negligible fun n => Game.advantage
        (ProbComp.eval do
          let out ← spvoleExec (F.fixedGen n) (F.leafEquiv n) (F.otFam.ot n)
            (F.typedWBase oneS oneS zeroS n) (F.typedAlpha α n)
            (F.typedElem oneS n) (F.typedElem zeroS n)
          F.typedRecvDist D n (out.receiverView, out.v))
        (ProbComp.eval do
          let viewR ← spvoleReceiverSim (F.fixedGen n) (F.otFam.simOTS n)
            (F.typedWBase oneS oneS zeroS n)
          F.typedRecvDist D n (viewR, fun x =>
            F.leafEquiv n (GGM.evalBits (F.fixedGen n) viewR.rootSeed x) -
              (if x = F.typedAlpha α n then F.typedElem oneS n else 0) *
                F.typedElem oneS n))) := by
  have hF := witnessSPVOLEFamOf_isEfficient (g := fun s => s ++ s) (len := fun n => 2 * n)
    (fun s => by simp; omega) (fun _ => le_rfl) (by polytime)
  have h1 : ComputableInPolyTime (fun n : ℕ => List.replicate n true) encUnary encBits := by
    polytime
  have h0 : ComputableInPolyTime (fun n : ℕ => List.replicate n false) encUnary encBits := by
    polytime
  have hα : ComputableInPolyTime (fun _ : ℕ => [false]) encUnary encBits := by polytime
  have hS : (witnessSPVOLEFamOf (fun s => s ++ s) (fun n => 2 * n) (fun s => by simp; omega)
      (fun _ => le_rfl)).LevelSumOTSenderInd (fun _ => [false]) :=
    SPVOLEFamily.levelSumOTSenderInd_of_ideal (trS := fun _ => []) (trR := fun _ => [])
      (fun _ => rfl) (fun _ _ => rfl) _
  have hR : (witnessSPVOLEFamOf (fun s => s ++ s) (fun n => 2 * n) (fun s => by simp; omega)
      (fun _ => le_rfl)).LevelSumOTRecvInd (fun _ => [false]) :=
    SPVOLEFamily.levelSumOTRecvInd_of_ideal (trS := fun _ => []) (trR := fun _ => [])
      (fun _ => rfl) (fun _ _ _ => rfl) _
  have hne : (witnessSPVOLEFamOf (fun s => s ++ s) (fun n => 2 * n) (fun s => by simp; omega)
      (fun _ => le_rfl)).typedElem (fun n => List.replicate n true) 1 *
      (witnessSPVOLEFamOf (fun s => s ++ s) (fun n => 2 * n) (fun s => by simp; omega)
        (fun _ => le_rfl)).typedElem (fun n => List.replicate n true) 1 ≠ 0 := by
    intro h
    have h0' : BitString.bitEquiv.symm (BitString.ofList 1 [true] 0) *
        BitString.bitEquiv.symm (BitString.ofList 1 [true] 0) = 0 := congrFun h ⟨0, Nat.zero_lt_one⟩
    simp [BitString.ofList] at h0'
  exact ⟨hF, hne, fun n _ hout => spvoleExec_correct _ _ _ rfl rfl _ hout, hS, hR,
    SPVOLEFamily.isPPTOn_wordSimSPVOLEReceiver hF,
    SPVOLEFamily.isPPTOn_wordSimSPVOLESender hF,
    fun D hD => SPVOLEFamily.negligible_corruptReceiverAdvantage_of_levelSumOTSenderInd
      hF h1 h1 h0 hα hS hD⟩

/-- Conditional growing-parameter witness instantiating
`negligible_corruptSenderAdvantage_of_levelSumOTRecvInd_prg` from any length-doubling
`PseudorandomGenerator` (`Fin n → ZMod 2`, nonzero schedules `Δ = uBase = 1`, ideal Base-OT). -/
private example (g : List Bool → List Bool) (len : ℕ → ℕ)
    (hPRG : PseudorandomGenerator g len) (hdouble : ∀ n, 2 * n ≤ len n) :
    let F := witnessSPVOLEFamOf g len hPRG.length_eq hdouble
    let oneS : ℕ → List Bool := fun n => List.replicate n true
    let zeroS : ℕ → List Bool := fun n => List.replicate n false
    let α : ℕ → List Bool := fun _ => [false]
    ∀ D, IsPPTOn encSPVOLESenderInput encBool (fun p => D p.1 p.2) →
      Negligible fun n => Game.advantage
        (ProbComp.eval do
          let out ← spvoleExec (F.fixedGen n) (F.leafEquiv n) (F.otFam.ot n)
            (F.typedWBase oneS oneS zeroS n) (F.typedAlpha α n)
            (F.typedElem oneS n) (F.typedElem zeroS n)
          F.typedSenderDist D n (out.senderView, out.w))
        (ProbComp.eval do
          let viewS ← spvoleSenderSim (F.fixedGen n) (F.leafEquiv n) (F.otFam.simOTR n)
            (F.typedAlpha α n) (F.typedElem oneS n) (F.typedElem zeroS n)
          F.typedSenderDist D n (viewS, fun x =>
            (if x = F.typedAlpha α n then F.typedElem oneS n else 0) * F.typedElem oneS n +
              viewS.v x)) := by
  have hF := witnessSPVOLEFamOf_isEfficient hPRG.length_eq hdouble hPRG.polyTime
  have h1 : ComputableInPolyTime (fun n : ℕ => List.replicate n true) encUnary encBits := by
    polytime
  have h0 : ComputableInPolyTime (fun n : ℕ => List.replicate n false) encUnary encBits := by
    polytime
  have hα : ComputableInPolyTime (fun _ : ℕ => [false]) encUnary encBits := by polytime
  have hR : (witnessSPVOLEFamOf g len hPRG.length_eq hdouble).LevelSumOTRecvInd
      (fun _ => [false]) :=
    SPVOLEFamily.levelSumOTRecvInd_of_ideal (trS := fun _ => []) (trR := fun _ => [])
      (fun _ => rfl) (fun _ _ _ => rfl) _
  exact fun D hD => SPVOLEFamily.negligible_corruptSenderAdvantage_of_levelSumOTRecvInd_prg
    hF h1 h1 h0 hα hR hPRG hD

end SPVOLEWitness

end Cslib.Crypto.Protocols.VOLE
