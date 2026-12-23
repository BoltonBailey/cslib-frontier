/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.Asymptotic
public import CslibFrontier.Crypto.Protocols.MPC.Yao.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Protocols.MPC.EmptyCoalition
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Steps for Yao's protocol in the ideal oblivious-transfer hybrid model

`CslibFrontier/Crypto/Protocols/MPC/Yao/Family.lean` runs Yao's protocol over a garbling scheme `G`
in the ideal `batchOTWorld` (`batchOTSpec`) oblivious-transfer hybrid model (#6045) as both the
one-sided protocol family `Yao.oneSidedFamily G` ([BellareHoangRogaway2012], §7.1, Fig. 16, p. 34)
and the two-output protocol family `Yao.family G` ([LindellPinkas2009], Protocol 2, §4.2, p. 15),
proving the corrupted-garbler steps (`Yao.hybridSemiHonestSecure_oneSided_garbler`,
`Yao.hybridSemiHonestSecure_garbler`). This module proves the corrupted-evaluator steps from
simulation privacy of `G`
(`Scheme.PrvSimSecureUniversal.yaoOneSidedHybridSemiHonestSecure_evaluator`,
`Scheme.PrvSimSecureUniversal.yaoHybridSemiHonestSecure_evaluator`) and combines the cases into
`Scheme.PrvSimSecureUniversal.yaoOneSidedHybridSemiHonestSecure` (across all static coalitions
`I : Finset (Fin 2)`) and `Scheme.PrvSimSecureUniversal.yaoHybridSemiHonestSecure`, rather than
plain-model Theorem 7 of [LindellPinkas2009] (ePrint 2004/175, §4.2, p. 15) or Theorem 14 of
[BellareHoangRogaway2012] (§7.1, p. 35), which compose with a concrete semi-honest 1-out-of-2
oblivious-transfer protocol.

**The assumption.** `ProtocolFamily.SemiHonestSecure` asks for one simulator family for every
environment, and the reductions below build one garbling adversary per environment. So the scheme
needs one `prv.sim` simulator for every adversary, `Scheme.PrvSimSecureUniversal`.
`Scheme.PrvSimSecure`, with the quantifiers `∀ B ∃ S` of [BellareHoangRogaway2012] (§3.4, p. 9),
would give one simulator per environment. For arbitrary side information the one-simulator form is
novel to this library; [ZahurRosulekEvans2015] (§2, p. 5) state it for the side information
`Φ_circ`. So the theorems of this module rest on a novel assumption and are steps, named after it.
Point-and-permute and half-gates garbling satisfy it
(`CslibFrontier/Crypto/Protocols/MPC/Yao/Instances.lean`), so the instances there rest only on the
standard assumptions `PseudorandomFunction` and `CircularCorrelationRobust`.

**The simulators.** `Yao.oneSidedEvaluatorSim G Φ S` and `Yao.evaluatorSim G Φ S` run a garbling
simulator `S` on the security parameter, the evaluator's output and `Φ(f)`, and read the
evaluator's view from the simulated `(F, X, d)` (`Yao.oneSidedViewOfPrvView`,
`Yao.viewOfPrvView`): `X` splits into `G.inLen f` tokens of equal width, the first `garblerLen` of
which go into the garbler's message with `F` and `d`, and the others are the tokens that the
oblivious transfer delivers. They play the role of the simulator `S₂` of Case 2 of the proof of
Theorem 7 of [LindellPinkas2009] (pp. 18–19), with the garbling simulator in place of their fake
garbled circuit; in the hybrid model their first step, simulating the evaluator's view of the
oblivious-transfer protocol, is empty. Both are PPT when `S` is, `Φ` is computed in polynomial time
and `G` reads input lengths in polynomial time (`Yao.isPPT_oneSidedEvaluatorSim`,
`Yao.isPPT_evaluatorSim`).

**The reductions.** `Yao.oneSidedEvaluatorToPrvSim samp Z` and `Yao.evaluatorToPrvSim samp Z` turn
an environment `Z` into a `prv.sim` adversary, sharing the state `Yao.ReductionState` and its
encoding `Yao.encReductionState`. Their choice stages draw the public parameters with `samp`, run
`Z.choose` and query the function on the garbler's bits followed by the evaluator's; their guess
stages read the evaluator's view from `(F, X, d)` and run `Z.guess`, with `Yao.oneSidedOutputs`
(`[]` for the garbler, the function's output for the evaluator) or the function's output for both
parties. On a real garbled view, `oneSidedViewOfPrvView` and `viewOfPrvView` give the evaluator's
real view (`Yao.oneSidedViewOfPrvView_gb`, `Yao.viewOfPrvView_gb`), so from `n = 1` on an
environment's advantage is the `prv.sim` advantage of the reduction
(`Yao.advantage_oneSidedEvaluator_eq`, `Yao.advantage_evaluator_eq`), and both reductions are PPT
whenever `Z` is (`Yao.isPPT_oneSidedEvaluatorToPrvSim`, `Yao.isPPT_evaluatorToPrvSim`).

## Comparison with [LindellPinkas2009], Theorem 7, and [BellareHoangRogaway2012], Theorem 14

`Scheme.PrvSimSecureUniversal.yaoOneSidedHybridSemiHonestSecure` and
`Scheme.PrvSimSecureUniversal.yaoHybridSemiHonestSecure` are steps towards Theorem 7 (§4.2, p. 15)
and Theorem 14 (§7.1, p. 35), not those theorems:

* **Oblivious transfer.** The transfers are the ideal `batchOTSpec`. Both Theorem 7 and Theorem 14
  assume an oblivious transfer protocol secure against semi-honest adversaries, and their proofs
  simulate that protocol's views; composition with a protocol is not formalized here (#6045).
* **Garbling scheme and assumption.** Any garbling scheme with polynomial-time algorithms, correct
  from `n = 1` on, with the encoding `projectiveEncode` (projective in one word layout, with tokens
  of one width) and `prv.sim` secure with one simulator, in place of the double-encryption
  construction of [LindellPinkas2009] (§4.1, p. 12). This modular form follows
  [BellareHoangRogaway2012], §7.1 (Fig. 16, p. 34; Theorem 14, p. 35), whose quantifiers are
  `∀ B ∃ S` on both sides.
* **Environments.** Uniform PPT environments that choose the inputs after seeing the public
  parameters, the uniform variant of `ProtocolFamily.SemiHonestSecure`; Definition 1 (p. 5) of
  Lindell and Pinkas quantifies over all inputs against non-uniform distinguishers.
* **The function.** The function description is a public parameter drawn by a PPT sampler; a
  uniform family of functions is the case of a deterministic sampler. In Lindell and Pinkas the
  circuit is auxiliary input. The reduction draws the function itself, so security against the
  evaluator needs an efficient sampler; security against the garbler holds for every setup law.
* **Inputs and outputs.** The garbler holds the first `garblerLen` input bits and the evaluator the
  rest, where Lindell and Pinkas give each party `n` bits. `Yao.oneSidedFamily` delivers `[]` to
  the garbler and `G.ev fn x` to the evaluator (as in [BellareHoangRogaway2012], §7.1, Fig. 16);
  `Yao.family` delivers `G.ev fn x` to both parties (as in [LindellPinkas2009], Protocol 2).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Yao.oneSidedViewOfPrvView`,
  `Cslib.Crypto.Protocols.MPC.Yao.viewOfPrvView`: the evaluator's view from a garbled view.
* `Cslib.Crypto.Protocols.MPC.Yao.oneSidedEvaluatorSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.evaluatorSim`: the simulators for a corrupted evaluator.
* `Cslib.Crypto.Protocols.MPC.Yao.oneSidedEvaluatorToPrvSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.evaluatorToPrvSim`: the reductions to `prv.sim`, sharing
  `Cslib.Crypto.Protocols.MPC.Yao.ReductionState` and
  `Cslib.Crypto.Protocols.MPC.Yao.encReductionState`.
* `Cslib.Crypto.Protocols.MPC.Yao.ComposedReductionState`,
  `Cslib.Crypto.Protocols.MPC.Yao.encComposedReductionState`: shared `Desc`-parameterized saved
  state and encoding for composed-Yao `prv.sim` reductions (over `BatchOTComposition` and
  `PlainDDHOT`).
* `Cslib.Crypto.Protocols.MPC.Yao.oneSidedFullSim`, `Cslib.Crypto.Protocols.MPC.Yao.fullSim`:
  full-coalition (`Finset.univ`) simulators for `oneSidedFamily` and `family`.

## Main results

* `Cslib.Crypto.Protocols.MPC.Yao.oneSidedViewOfPrvView_gb`,
  `Cslib.Crypto.Protocols.MPC.Yao.viewOfPrvView_gb`: on a real garbled view, the evaluator's real
  view.
* `Cslib.Crypto.Protocols.MPC.Yao.advantage_oneSidedEvaluator_eq`,
  `Cslib.Crypto.Protocols.MPC.Yao.advantage_evaluator_eq`: the reductions are exact.
* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_oneSidedEvaluatorSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.isPPT_oneSidedEvaluatorToPrvSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.isPPT_evaluatorSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.isPPT_evaluatorToPrvSim`: the simulators and reductions are PPT.
* `Cslib.Crypto.Protocols.MPC.Yao.idealJoint_oneSided_empty`,
  `Cslib.Crypto.Protocols.MPC.Yao.idealJoint_empty`,
  `Cslib.Crypto.Protocols.MPC.Yao.idealJoint_oneSidedFullSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.idealJoint_fullSim`: exact empty- and full-coalition joint-law
  equalities for `n ≥ 1` in `batchOTWorld`.
* `Cslib.Crypto.Garbling.Scheme.PrvSimSecureUniversal.yaoOneSidedHybridSemiHonestSecure_evaluator`,
  `Cslib.Crypto.Garbling.Scheme.PrvSimSecureUniversal.yaoHybridSemiHonestSecure_evaluator`: steps
  for a corrupted evaluator in the ideal `batchOTWorld` hybrid (#6045).
* `Cslib.Crypto.Garbling.Scheme.PrvSimSecureUniversal.yaoOneSidedHybridSemiHonestSecure`: step
  across all static coalitions `I : Finset (Fin 2)` for `Yao.oneSidedFamily` in the ideal
  `batchOTWorld` hybrid (#6045).
* `Cslib.Crypto.Garbling.Scheme.PrvSimSecureUniversal.yaoHybridSemiHonestSecure`: step against
  either party for `Yao.family` in the ideal `batchOTWorld` hybrid (#6045).

## References

* [Y. Lindell, B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009], cited in the ePrint version 2004/175 of June 26, 2006:
  Definition 1 (§2.1, p. 5), §4.1 (p. 12), Theorem 7 (§4.2, p. 15), Case 2 (pp. 18–19).
* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012],
  §3.4 (p. 9) and §7.1 (Fig. 16, p. 34; Theorem 14, p. 35).
* [S. Zahur, M. Rosulek, D. Evans, *Two Halves Make a Whole: Reducing Data Transfer in Garbled
  Circuits using Half Gates*][ZahurRosulekEvans2015], §2 (p. 5).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib.Crypto.Garbling Probability Turing.MultiTapeTM

variable {Fn Λ : Type} {G : Scheme Fn}

/-! ### The evaluator's view from a garbled view -/

/-- The evaluator's view in `oneSidedProtocol` that a `prv.sim` view `(F, X, d)` gives: `X` is
split into `G.inLen c.fn` tokens of equal width, the first `c.garblerLen` of which go into the
garbler's message with `F` and `d`, and the others are the tokens that the oblivious transfer
delivers. -/
@[expose] def oneSidedViewOfPrvView (c : Params G) (x₁ : BitString c.evaluatorLen) (V : PrvView) :
    PartyView (Input c) Coins (oneSidedSchedule c) 1 :=
  let tokens := BitString.listRows (G.inLen c.fn) (V.input.length / G.inLen c.fn) V.input
  oneSidedEvaluatorView c x₁ ⟨V.fn, tokens.take c.garblerLen, V.decInfo⟩
    fun j => tokens.getD (c.garblerLen + j) []

/-- The evaluator's view in `protocol` that a `prv.sim` view `(F, X, d)` gives: `X` is split into
`G.inLen c.fn` tokens of equal width, the first `c.garblerLen` of which go into the garbler's
message with `F` and `d`, and the others are the tokens that the oblivious transfer delivers. -/
@[expose] def viewOfPrvView (c : Params G) (x₁ : BitString c.evaluatorLen) (V : PrvView) :
    PartyView (Input c) Coins (schedule c) 1 :=
  let tokens := BitString.listRows (G.inLen c.fn) (V.input.length / G.inLen c.fn) V.input
  evaluatorView c x₁ ⟨V.fn, tokens.take c.garblerLen, V.decInfo⟩
    fun j => tokens.getD (c.garblerLen + j) []

/-- On the real garbled view of the function's input with the garbler's coins `coins`,
`oneSidedViewOfPrvView` is the evaluator's view in `oneSidedProtocol` with these coins, when the
encoding of `G` is `projectiveEncode`. -/
theorem oneSidedViewOfPrvView_gb (hproj : G.encode = projectiveEncode) (n : ℕ) (c : Params G)
    (x : (i : Fin 2) → Input c i) (coins : List Bool) :
    oneSidedViewOfPrvView c (x 1) ⟨(G.gb n c.fn coins).fn,
        G.encode (G.gb n c.fn coins).encInfo (circuitInput x), (G.gb n c.fn coins).decInfo⟩ =
      oneSidedEvaluatorView c (x 1) (garblerMessage G n c (x 0) coins)
        (fun j => garblerOffer G n c coins j (x 1 j)) := by
  set e := (G.gb n c.fn coins).encInfo
  have hle := c.garblerLen_le
  set T : List (List Bool) :=
    List.ofFn (fun i : Fin c.garblerLen => projectiveToken e (G.inLen c.fn) i (x 0 i)) ++
      List.ofFn (fun j : Fin c.evaluatorLen =>
        projectiveToken e (G.inLen c.fn) (c.garblerLen + j) (x 1 j)) with hTdef
  have hX : G.encode e (circuitInput x) = T.flatten := by
    rw [hproj, projectiveEncode_eq_flatten_ofFn, hTdef, ofFn_projectiveToken_append]
  have hT : T.length = G.inLen c.fn := by
    simp only [hTdef, List.length_append, List.length_ofFn, Params.evaluatorLen]
    omega
  have hwidth : ∀ w ∈ T, w.length = e.length / (2 * G.inLen c.fn) := by
    intro w hw
    simp only [hTdef, List.mem_append, List.mem_ofFn] at hw
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := hw <;> simp [projectiveToken]
  have hrows : BitString.listRows (G.inLen c.fn) (T.flatten.length / G.inLen c.fn) T.flatten =
      T := by
    rcases Nat.eq_zero_or_pos (G.inLen c.fn) with hN | hN
    · have hT0 : T = [] := List.length_eq_zero_iff.mp (hT.trans hN)
      simp [hT0, hN, BitString.listRows]
    · have hflat : T.flatten.length = G.inLen c.fn * (e.length / (2 * G.inLen c.fn)) := by
        rw [List.length_flatten, List.map_congr_left hwidth, List.map_const', List.sum_replicate,
          smul_eq_mul, hT]
      rw [hflat, Nat.mul_div_cancel_left _ hN]
      have h := BitString.listRows_flatten T hwidth
      rwa [hT] at h
  simp only [oneSidedViewOfPrvView, hX, hrows]
  congr 1
  · refine Message.ext rfl ?_ rfl
    exact List.take_left' (List.length_ofFn)
  · funext j
    have hj : c.garblerLen + j < T.length := by
      rw [hT]
      have := j.isLt
      simp only [Params.evaluatorLen] at this
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      List.getElem_append_right (by simp), List.getElem_ofFn]
    simp only [List.length_ofFn, Nat.add_sub_cancel_left]
    rfl

/-- On the real garbled view of the function's input with the garbler's coins `coins`,
`viewOfPrvView` is the evaluator's view in `protocol` with these coins, when the encoding of `G` is
`projectiveEncode`. -/
theorem viewOfPrvView_gb (hproj : G.encode = projectiveEncode) (n : ℕ) (c : Params G)
    (x : (i : Fin 2) → Input c i) (coins : List Bool) :
    viewOfPrvView c (x 1) ⟨(G.gb n c.fn coins).fn,
        G.encode (G.gb n c.fn coins).encInfo (circuitInput x), (G.gb n c.fn coins).decInfo⟩ =
      evaluatorView c (x 1) (garblerMessage G n c (x 0) coins)
        (fun j => garblerOffer G n c coins j (x 1 j)) := by
  have h := congrArg PartyView.received (oneSidedViewOfPrvView_gb hproj n c x coins)
  dsimp only [oneSidedViewOfPrvView] at h
  exact PartyView.ext rfl rfl (by simp only [viewOfPrvView, evaluatorView, h])

/-! ### The simulator for a corrupted evaluator -/

variable (G) in
/-- The simulator family for a corrupted evaluator in `oneSidedFamily`, from a garbling simulator
`S` for the side information `Φ`: run `S` on the security parameter, the evaluator's output and
`Φ(c.fn)`, and read the evaluator's view from its garbled view (`oneSidedViewOfPrvView`). -/
@[expose] noncomputable def oneSidedEvaluatorSim (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ) :
    SimulatorFamily (oneSidedFamily G) {1} :=
  fun n c xI yI => do
    let V ← S n (yI ⟨1, Finset.mem_singleton_self 1⟩) (Φ.phi c.fn)
    return singletonView (oneSidedViewOfPrvView c (xI ⟨1, Finset.mem_singleton_self 1⟩) V)

variable (G) in
/-- The simulator family for a corrupted evaluator in `family`, from a garbling simulator `S` for
the side information `Φ`: run `S` on the security parameter, the evaluator's output and `Φ(c.fn)`,
and read the evaluator's view from its garbled view (`viewOfPrvView`). -/
@[expose] noncomputable def evaluatorSim (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ) :
    SimulatorFamily (family G) {1} :=
  fun n c xI yI => do
    let V ← S n (yI ⟨1, Finset.mem_singleton_self 1⟩) (Φ.phi c.fn)
    return singletonView (viewOfPrvView c (xI ⟨1, Finset.mem_singleton_self 1⟩) V)

/-! ### The reduction to simulation privacy -/

/-- What `oneSidedEvaluatorToPrvSim` and `evaluatorToPrvSim` keep between their stages: the public
parameters, the environment's state, the word of the evaluator's input bits and the function's
output. -/
structure ReductionState (G : Scheme Fn) where
  /-- The public parameters. -/
  params : Params G
  /-- The environment's state. -/
  envState : List Bool
  /-- The word of the evaluator's input bits. -/
  evaluatorInput : List Bool
  /-- The function's output on the chosen inputs. -/
  output : List Bool

/-- The encoding of the reduction's state: each field in turn, all but the last framed, with the
public parameters written by `encParams encFn`. -/
enc_structure encReductionState (encFn : Fn ↪ List Bool) : ReductionState G where
  params : (encParams (G := G) encFn), envState : encBits, evaluatorInput : encBits,
  output : encBits

/-- Shared `Desc`-parameterized state saved between the choosing and guessing stages of composed-Yao
`prv.sim` reductions: public parameters `desc`, environment state, evaluator input bits, and
evaluated output word. -/
structure ComposedReductionState (Desc : Type) where
  /-- The sampled public parameters of the composed protocol family. -/
  desc : Desc
  /-- The outer environment's saved state. -/
  envState : List Bool
  /-- The word of the evaluator's input bits. -/
  evaluatorInput : List Bool
  /-- The evaluated output word on the chosen inputs. -/
  output : List Bool

variable {Desc : Type} in
/-- Encoding of `ComposedReductionState Desc`: `encDesc`, `envState`, `evaluatorInput`, and
`output`, all but the last framed (right-nested `encProd`). -/
enc_structure encComposedReductionState (encDesc : Desc ↪ List Bool) :
    ComposedReductionState Desc where
  desc : encDesc, envState : encBits, evaluatorInput : encBits, output : encBits

/-- **The one-sided reduction** from an environment `Z` against a corrupted evaluator in
`oneSidedFamily` to a `prv.sim` adversary against `G`, for public parameters drawn by `samp`. Its
choice stage draws `c` with `samp k`, runs `Z.choose`, and queries `c.fn` on the garbler's bits
followed by the evaluator's; its guess stage reads the evaluator's view from `(F, X, d)`
(`oneSidedViewOfPrvView`) and runs `Z.guess` with `oneSidedOutputs` (`[]` for the garbler and the
output for the evaluator). -/
@[expose] noncomputable def oneSidedEvaluatorToPrvSim (samp : ℕ → ProbComp (Params G))
    (Z : Environment (oneSidedFamily G) (fun n => ProbComp.eval (samp n)) {1}) (k : ℕ) :
    PrvSimAdversary Fn (ReductionState G) where
  choose _ := open scoped Classical in do
    let c ← samp k
    if hc : c ∈ (ProbComp.eval (samp k)).support then
      let ch ← Z.choose k c hc
      return (⟨c.fn, circuitInput ch.inputs⟩,
        ⟨c, ch.state, List.ofFn (ch.inputs 1), G.ev c.fn (circuitInput ch.inputs)⟩)
    else
      return (⟨c.fn, List.replicate (G.inLen c.fn) false⟩, ⟨c, [], [], []⟩)
  guess st V := Z.guess k st.params st.envState
    (singletonView (oneSidedViewOfPrvView st.params (BitString.ofList _ st.evaluatorInput)
      (V.getD ⟨[], [], []⟩)), oneSidedOutputs st.output)

/-- **The reduction** from an environment `Z` against a corrupted evaluator to a `prv.sim`
adversary against `G`, for public parameters drawn by `samp`. Its choice stage draws `c` with
`samp k`, runs `Z.choose`, and queries the function `c.fn` on the garbler's bits followed by the
evaluator's; it keeps `c`, the environment's state, the evaluator's input word and the function's
output. Its guess stage reads the evaluator's view from the garbled view `(F, X, d)`
(`viewOfPrvView`) and runs `Z.guess` on it and on the output as both parties' outputs. -/
@[expose] noncomputable def evaluatorToPrvSim (samp : ℕ → ProbComp (Params G))
    (Z : Environment (family G) (fun n => ProbComp.eval (samp n)) {1}) (k : ℕ) :
    PrvSimAdversary Fn (ReductionState G) where
  choose _ := open scoped Classical in do
    let c ← samp k
    if hc : c ∈ (ProbComp.eval (samp k)).support then
      let ch ← Z.choose k c hc
      return (⟨c.fn, circuitInput ch.inputs⟩,
        ⟨c, ch.state, List.ofFn (ch.inputs 1), G.ev c.fn (circuitInput ch.inputs)⟩)
    else
      return (⟨c.fn, List.replicate (G.inLen c.fn) false⟩, ⟨c, [], [], []⟩)
  guess st V := Z.guess k st.params st.envState
    (singletonView (viewOfPrvView st.params (BitString.ofList _ st.evaluatorInput)
      (V.getD ⟨[], [], []⟩)), fun _ => st.output)

/-- Lift an environment against a corrupted evaluator of `oneSidedFamily` to one of `family` by
dropping the empty return round on party `1`'s view and setting party `0`'s output to `[]`. -/
private noncomputable def liftEvaluatorEnv {setup : ℕ → PMF (Params G)}
    (Z : Environment (oneSidedFamily G) setup {1}) :
    Environment (family G) setup {1} where
  choose n c hc := (fun ch => ⟨ch.inputs, ch.state⟩) <$> Z.choose n c hc
  guess n c st r := Z.guess n c st
    (singletonView (let v := r.1 ⟨1, Finset.mem_singleton_self 1⟩
      ⟨v.input, v.coins, (Schedule.Received.split (sc₁ := oneSidedSchedule c) v.received).1⟩),
      oneSidedOutputs (r.2 1))

private theorem eval_prvSimExperiment_oneSidedEvaluatorToPrvSim (samp : ℕ → ProbComp (Params G))
    (Z : Environment (oneSidedFamily G) (fun n => ProbComp.eval (samp n)) {1})
    (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ) (n : ℕ) (b : Bool) :
    ProbComp.eval (prvSimExperiment G Φ n (S n) (oneSidedEvaluatorToPrvSim samp Z n) b) =
      ProbComp.eval
        (prvSimExperiment G Φ n (S n) (evaluatorToPrvSim samp (liftEvaluatorEnv Z) n) b) := by
  have hchoose : ProbComp.eval ((oneSidedEvaluatorToPrvSim samp Z n).choose ()) =
      ProbComp.eval ((evaluatorToPrvSim samp (liftEvaluatorEnv Z) n).choose ()) := by
    simp only [oneSidedEvaluatorToPrvSim, evaluatorToPrvSim, ProbComp.eval_bind]
    refine Probability.PMF.bind_congr_on_support (ProbComp.eval (samp n)) _ _ fun c hc => ?_
    simp only [hc, ↓reduceDIte, liftEvaluatorEnv, pmf_norm]
  have hguess : (oneSidedEvaluatorToPrvSim samp Z n).guess =
      (evaluatorToPrvSim samp (liftEvaluatorEnv Z) n).guess := rfl
  simp only [prvSimExperiment, ProbComp.eval_bind, hchoose, hguess]

/-- The ideal game with `evaluatorSim G Φ S` is the experiment `PrvSim` of the reduction with the
simulator `S n`, on the simulated side (`b = false`), at every parameter. -/
theorem idealGame_evaluator_eq (samp : ℕ → ProbComp (Params G))
    (Z : Environment (family G) (fun n => ProbComp.eval (samp n)) {1}) (Φ : SideInfo Fn Λ)
    (S : ℕ → PrvSimulator Λ) (n : ℕ) :
    (family G).idealGame (fun _ c => functionality G c) (fun n => ProbComp.eval (samp n)) {1}
        (evaluatorSim G Φ S) Z n =
      ProbComp.eval (prvSimExperiment G Φ n (S n) (evaluatorToPrvSim samp Z n) false) := by
  simp only [ProtocolFamily.idealGame, prvSimExperiment, evaluatorToPrvSim, pmf_norm]
  refine Probability.PMF.bind_congr_on_support (ProbComp.eval (samp n)) _ _ fun c hc => ?_
  simp only [hc, ↓reduceDIte, pmf_norm]
  refine congrArg _ (funext fun ch => ?_)
  simp only [length_circuitInput, ↓reduceIte, Bool.false_eq_true]
  simp only [idealJoint, functionality, Functionality.ofDeterministic, evaluatorSim,
    Option.getD_some, BitString.ofList_ofFn (n := c.evaluatorLen) (ch.inputs 1), pmf_norm]
  rfl

/-- At every parameter `n ≥ 1`, the real game against a corrupted evaluator is the experiment
`PrvSim` of the reduction on the real side (`b = true`), when `G` is correct and its encoding is
`projectiveEncode`. -/
theorem realGame_evaluator_eq (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    {n : ℕ} (hn : 0 < n) (samp : ℕ → ProbComp (Params G))
    (Z : Environment (family G) (fun n => ProbComp.eval (samp n)) {1})
    (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ) :
    (family G).realGame (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
        (fun n => ProbComp.eval (samp n)) {1} Z n =
      ProbComp.eval (prvSimExperiment G Φ n (S n) (evaluatorToPrvSim samp Z n) true) := by
  simp only [ProtocolFamily.realGame, prvSimExperiment, evaluatorToPrvSim, pmf_norm]
  refine Probability.PMF.bind_congr_on_support (ProbComp.eval (samp n)) _ _ fun c hc => ?_
  simp only [hc, ↓reduceDIte, pmf_norm]
  refine congrArg _ (funext fun ch => ?_)
  simp only [length_circuitInput, ↓reduceIte]
  simp only [realJoint_evaluator, Scheme.prvView, Scheme.garble, BitString.eval_sampleList,
    Option.getD_some, BitString.ofList_ofFn (n := c.evaluatorLen) (ch.inputs 1), pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun coins hcoins => ?_
  simp only [viewOfPrvView_gb hproj,
    runOutput_eq hproj hcorrect hn c ch.inputs (BitString.mem_support_uniformList_iff.mp hcoins)]

/-- In `oneSidedFamily`, the ideal game with `oneSidedEvaluatorSim G Φ S` is the experiment
`PrvSim` of `oneSidedEvaluatorToPrvSim` with `S n` on the simulated side (`b = false`). -/
theorem idealGame_oneSidedEvaluator_eq (samp : ℕ → ProbComp (Params G))
    (Z : Environment (oneSidedFamily G) (fun n => ProbComp.eval (samp n)) {1}) (Φ : SideInfo Fn Λ)
    (S : ℕ → PrvSimulator Λ) (n : ℕ) :
    (oneSidedFamily G).idealGame (fun _ c => oneSidedFunctionality G c)
        (fun n => ProbComp.eval (samp n)) {1} (oneSidedEvaluatorSim G Φ S) Z n =
      ProbComp.eval (prvSimExperiment G Φ n (S n) (oneSidedEvaluatorToPrvSim samp Z n) false) := by
  rw [eval_prvSimExperiment_oneSidedEvaluatorToPrvSim, ← idealGame_evaluator_eq]
  simp only [ProtocolFamily.idealGame, liftEvaluatorEnv, idealJoint, oneSidedFunctionality,
    functionality, Functionality.ofDeterministic, oneSidedEvaluatorSim, evaluatorSim, pmf_norm]
  rfl

/-- At every parameter `n ≥ 1` in `oneSidedFamily`, the real game against a corrupted evaluator is
the experiment `PrvSim` of `oneSidedEvaluatorToPrvSim` on the real side (`b = true`), when `G` is
correct and its encoding is `projectiveEncode`. -/
theorem realGame_oneSidedEvaluator_eq (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    {n : ℕ} (hn : 0 < n) (samp : ℕ → ProbComp (Params G))
    (Z : Environment (oneSidedFamily G) (fun n => ProbComp.eval (samp n)) {1})
    (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ) :
    (oneSidedFamily G).realGame (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
        (fun n => ProbComp.eval (samp n)) {1} Z n =
      ProbComp.eval (prvSimExperiment G Φ n (S n) (oneSidedEvaluatorToPrvSim samp Z n) true) := by
  rw [eval_prvSimExperiment_oneSidedEvaluatorToPrvSim, ← realGame_evaluator_eq hproj hcorrect hn]
  simp only [ProtocolFamily.realGame, liftEvaluatorEnv, realJoint_oneSided_evaluator,
    realJoint_evaluator, pmf_norm]
  rfl

/-! ### Efficiency -/

attribute [local fun_prop] encParams_fn_polyTime encParams_garblerLen_polyTime
  Scheme.encGarbled_fn_polyTime Scheme.encGarbled_encInfo_polyTime
  Scheme.encGarbled_decInfo_polyTime

/-- The words of the evaluator's view that a `prv.sim` view `V` gives
(`evaluatorViewWords_viewOfPrvView`), from the function's input length `N`, the garbler's input
length `g` and the word `x₁` of the evaluator's bits. -/
private def viewWordsOfPrvView (N g : ℕ) (x₁ : List Bool) (V : PrvView) : EvaluatorViewWords :=
  let tokens := BitString.listRows N (V.input.length / N) V.input
  ⟨x₁, V.fn, tokens.take g, V.decInfo, (List.range (N - g)).map fun j => tokens.getD (g + j) []⟩

/-- `viewWordsOfPrvView` gives the words of `oneSidedViewOfPrvView`. -/
private theorem oneSidedEvaluatorViewWords_viewOfPrvView (c : Params G)
    (x₁ : BitString c.evaluatorLen) (V : PrvView) :
    oneSidedEvaluatorViewWords (oneSidedViewOfPrvView c x₁ V) =
      viewWordsOfPrvView (G.inLen c.fn) c.garblerLen (List.ofFn x₁) V := by
  change EvaluatorViewWords.mk _ _ _ _ (List.ofFn fun j : Fin c.evaluatorLen =>
    (BitString.listRows (G.inLen c.fn) (V.input.length / G.inLen c.fn) V.input).getD
      (c.garblerLen + j) []) = _
  congr 1
  refine List.ext_getElem ?_ fun j h₁ h₂ => ?_
  · simp only [List.length_ofFn, List.length_map, List.length_range]
  · simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]

/-- `viewWordsOfPrvView` gives the words of `viewOfPrvView`. -/
private theorem evaluatorViewWords_viewOfPrvView (c : Params G) (x₁ : BitString c.evaluatorLen)
    (V : PrvView) :
    evaluatorViewWords (viewOfPrvView c x₁ V) =
      viewWordsOfPrvView (G.inLen c.fn) c.garblerLen (List.ofFn x₁) V :=
  oneSidedEvaluatorViewWords_viewOfPrvView c x₁ V

/-- `viewWordsOfPrvView` of computed arguments is computed in polynomial time. -/
@[local fun_prop]
private theorem viewWordsOfPrvView_polyTime {γ : Type} {enc : γ ↪ List Bool} {N g : γ → ℕ}
    {x₁ : γ → List Bool} {V : γ → PrvView} (hN : ComputableInPolyTime N enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) (hx : ComputableInPolyTime x₁ enc encBits)
    (hV : ComputableInPolyTime V enc encPrvView) :
    ComputableInPolyTime (fun a => viewWordsOfPrvView (N a) (g a) (x₁ a) (V a)) enc
      encEvaluatorViewWords := by
  realize_ppt [viewWordsOfPrvView]

/-- The word that the evaluator's simulator writes: the one-entry table of the evaluator's view
words. -/
private noncomputable def evaluatorSimWord (N g : ℕ) (x₁ : List Bool) (V : PrvView) : List Bool :=
  encPi encBits fun _ : ({1} : Finset (Fin 2)) =>
    encEvaluatorViewWords (viewWordsOfPrvView N g x₁ V)

/-- `evaluatorSimWord` of computed arguments is computed in polynomial time. -/
@[local fun_prop]
private theorem evaluatorSimWord_polyTime {γ : Type} {enc : γ ↪ List Bool} {N g : γ → ℕ}
    {x₁ : γ → List Bool} {V : γ → PrvView} (hN : ComputableInPolyTime N enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) (hx : ComputableInPolyTime x₁ enc encBits)
    (hV : ComputableInPolyTime V enc encPrvView) :
    ComputableInPolyTime (fun a => evaluatorSimWord (N a) (g a) (x₁ a) (V a)) enc encBits :=
  (ComputableInPolyTime.pi fun _ =>
    (viewWordsOfPrvView_polyTime hN hg hx hV).encoding_comp).encoding_comp

/-- **The evaluator's simulator is PPT** for `encoding G encFn` when the garbling simulator `S` is
PPT on `(1^k, y, φ)`, `Φ` is computed in polynomial time and `G` reads input lengths in polynomial
time (`hinLen`). -/
theorem isPPT_evaluatorSim {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool} {Φ : SideInfo Fn Λ}
    {S : ℕ → PrvSimulator Λ} (hinLen : ComputableInPolyTime G.inLen encFn encUnary)
    (hΦ : ComputableInPolyTime Φ.phi encFn encΛ)
    (hS : IsPPTOn (encProd encUnary (encProd encBits encΛ)) encPrvView
      (fun (k, y, φ) => S k y φ)) :
    (evaluatorSim G Φ S).IsPPT (encoding G encFn) := by
  have hx₁ : ComputableInPolyTime (fun x : SimInput (family G) {1} =>
      (encoding G encFn).input.rep x.secParam x.desc 1
        (x.inputs ⟨1, Finset.mem_singleton_self 1⟩))
      (encSimInput (encoding G encFn)) encBits :=
    (encoding G encFn).input.encCoalition_apply_polyTime
      (encSimInput_inputs_polyTime (encoding G encFn) .id')
      (⟨1, Finset.mem_singleton_self 1⟩ : ({1} : Finset (Fin 2)))
  have hy : ComputableInPolyTime (fun x : SimInput (family G) {1} =>
      (encoding G encFn).output.rep x.secParam x.desc 1
        (x.outputs ⟨1, Finset.mem_singleton_self 1⟩))
      (encSimInput (encoding G encFn)) encBits :=
    (encoding G encFn).output.encCoalition_apply_polyTime
      (encSimInput_outputs_polyTime (encoding G encFn) .id')
      (⟨1, Finset.mem_singleton_self 1⟩ : ({1} : Finset (Fin 2)))
  have hprog : IsPPTOn (encSimInput (encoding G encFn)) encBits
      (fun x : SimInput (family G) {1} =>
        (fun V => evaluatorSimWord (G.inLen x.desc.fn) x.desc.garblerLen
          ((encoding G encFn).input.rep x.secParam x.desc 1
            (x.inputs ⟨1, Finset.mem_singleton_self 1⟩)) V) <$>
          S x.secParam ((encoding G encFn).output.rep x.secParam x.desc 1
            (x.outputs ⟨1, Finset.mem_singleton_self 1⟩)) (Φ.phi x.desc.fn)) := by
    realize_ppt
  refine isPPTOn_iff_encoded.mpr (hprog.congr fun ⟨n, c, xs, ys⟩ => ?_)
  simp only [evaluatorSim, ← PMF.bind_pure_comp, pmf_norm]
  refine congrArg _ (funext fun V => congrArg PMF.pure ?_)
  refine Eq.trans ?_ ((encoding G encFn).view.encCoalition_singleton n c 1 _).symm
  exact congrArg (encPi encBits) (funext fun _ => congrArg encEvaluatorViewWords
    (evaluatorViewWords_viewOfPrvView c _ V).symm)

/-- **The one-sided evaluator simulator is PPT** for `oneSidedEncoding G encFn` when the garbling
simulator `S` is PPT on `(1^k, y, φ)`, `Φ` is computed in polynomial time and `G` reads input
lengths in polynomial time (`hinLen`). -/
theorem isPPT_oneSidedEvaluatorSim {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool}
    {Φ : SideInfo Fn Λ} {S : ℕ → PrvSimulator Λ}
    (hinLen : ComputableInPolyTime G.inLen encFn encUnary)
    (hΦ : ComputableInPolyTime Φ.phi encFn encΛ)
    (hS : IsPPTOn (encProd encUnary (encProd encBits encΛ)) encPrvView
      (fun (k, y, φ) => S k y φ)) :
    (oneSidedEvaluatorSim G Φ S).IsPPT (oneSidedEncoding G encFn) := by
  have htwo := isPPTOn_iff_encoded.mp (isPPT_evaluatorSim (G := G) (encFn := encFn) hinLen hΦ hS)
  have hto : ComputableInPolyTime
      (fun x : SimInput (oneSidedFamily G) {1} =>
        (⟨x.secParam, x.desc, x.inputs, x.outputs⟩ : SimInput (family G) {1}))
      (encSimInput (oneSidedEncoding G encFn)) (encSimInput (encoding G encFn)) :=
    .of_eq fun _ => rfl
  refine isPPTOn_iff_encoded.mpr ((htwo.preprocess hto).congr fun ⟨n, c, xs, ys⟩ => ?_)
  simp only [evaluatorSim, oneSidedEvaluatorSim, ← PMF.bind_pure_comp, pmf_norm]
  refine congrArg _ (funext fun V => congrArg PMF.pure ?_)
  simp only [encDPi_apply]
  refine congrArg (encPi encBits) (funext fun ⟨j, hj⟩ => ?_)
  obtain rfl := Finset.mem_singleton.mp hj
  rfl

/-- The words of the environment's guessing input that the reduction's guess stage writes, laid
out as `encGuessInputFields`: the security parameter, the public parameters, the environment's
state, the one-entry table of the evaluator's view words and the table of the two outputs. -/
private noncomputable def guessWords (k : ℕ) (st : ReductionState G) (V : Option PrvView) :
    ℕ × Params G × List Bool × List Bool × List Bool :=
  (k, st.params, st.envState,
    evaluatorSimWord (G.inLen st.params.fn) st.params.garblerLen
      ((st.evaluatorInput ++ List.replicate st.params.evaluatorLen false).take
        st.params.evaluatorLen) (V.getD ⟨[], [], []⟩),
    encPi encBits fun _ : Fin 2 => st.output)

/-- The guessing stage of `evaluatorToPrvSim` is uniform strict PPT whenever `Z`'s guessing stage
is PPT for `encoding G encFn` and `G` reads input lengths in polynomial time. -/
theorem isPPTOn_evaluatorToPrvSim_guess {encFn : Fn ↪ List Bool}
    {setup : ℕ → PMF (Params G)} {Z : Environment (family G) setup {1}}
    (hinLen : ComputableInPolyTime G.inLen encFn encUnary)
    (hZ : IsPPTOn (encGuessInput (encoding G encFn)) encBool
      fun y => Z.guess y.secParam y.desc y.state (y.views, y.outputs)) :
    IsPPTOn (encProd encUnary (encProd (encReductionState (G := G) encFn)
      (encSilentOption encPrvView))) encBool
      fun ⟨k, st, V⟩ => Z.guess k st.params st.envState
        (singletonView (viewOfPrvView st.params (BitString.ofList _ st.evaluatorInput)
          (V.getD ⟨[], [], []⟩)), fun _ => st.output) := by
  obtain ⟨W, hW, hWeq⟩ := hZ.exists_bool_factor (encGuessInput_apply (encoding G encFn))
  let E := encProd encUnary (encProd (encReductionState (G := G) encFn)
    (encSilentOption encPrvView))
  have hwords : ComputableInPolyTime (fun p : ℕ × ReductionState G × Option PrvView =>
      guessWords p.1 p.2.1 p.2.2) E (encGuessInputFields (encoding G encFn)) := by
    realize_ppt [guessWords, Params.evaluatorLen]
  refine (hW.preprocess hwords).congr fun ⟨k, st, V⟩ => ?_
  refine congrArg ProbComp.eval
    (Eq.trans (congrArg W ?_) (hWeq ⟨k, st.params, st.envState, _, _⟩).symm)
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))
  refine Eq.trans ?_ ((encoding G encFn).view.encCoalition_singleton k st.params 1 _).symm
  refine congrArg (encPi encBits) (funext fun _ => congrArg encEvaluatorViewWords ?_)
  rw [← BitString.ofFn_ofList_eq_take]
  exact (evaluatorViewWords_viewOfPrvView st.params _ _).symm

/-- Shared choosing-stage PPT certificate for composed-Yao `prv.sim` reductions storing
`ComposedReductionState P.Desc`: when `samp` is PPT, `c` and `G.ev` are polynomial time, and a
supported-domain choosing computation `choose` yields PPT input/state words under
`encProd (encPi encBits) encBits`, sampling `d ← samp k` and running `choose k d hd` on support
(with the all-`false` fallback off support) is uniform strict PPT. -/
theorem isPPTOn_composedReduction_choose {encFn : Fn ↪ List Bool} {P : ProtocolFamily 2}
    {E : P.Encoding} {c : ℕ → P.Desc → Params G} {samp : ℕ → ProbComp P.Desc}
    {α : (n : ℕ) → (d : P.Desc) → Type}
    {inputs : ∀ {n d}, α n d → (i : Fin 2) → Input (c n d) i}
    {state : ∀ {n d}, α n d → List Bool}
    (choose : (n : ℕ) → (d : P.Desc) → d ∈ (ProbComp.eval (samp n)).support → ProbComp (α n d))
    (hev : ComputableInPolyTime (fun (f, x) => G.ev f x) (encProd encFn encBits) encBits)
    (hc : ComputableInPolyTime (fun p : ℕ × P.Desc => c p.1 p.2)
      (encProd encUnary E.desc) (encParams encFn))
    (hsamp : IsPPTOn encUnary E.desc samp)
    (hchoose : IsPPTOn (encSupportedDesc E (fun n => ProbComp.eval (samp n)))
      (encProd (encPi encBits) encBits)
      fun p => (fun ch =>
        ((fun i : Fin 2 => (inputEncoding G).rep p.val.1 (c p.val.1 p.val.2) i (inputs ch i)),
          state ch)) <$> choose p.val.1 p.val.2 p.property) :
    IsPPTOn (encProd encUnary encUnit)
      (encProd (encQuery Fn encFn) (encComposedReductionState E.desc))
      fun (k, _) => open scoped Classical in do
        let d ← samp k
        if hd : d ∈ (ProbComp.eval (samp k)).support then
          let ch ← choose k d hd
          return (⟨(c k d).fn, circuitInput (inputs ch)⟩,
            ⟨d, state ch, List.ofFn (inputs ch 1), G.ev (c k d).fn (circuitInput (inputs ch))⟩)
        else
          return (⟨(c k d).fn, List.replicate (G.inLen (c k d).fn) false⟩, ⟨d, [], [], []⟩) := by
  have hval : ComputableInPolyTime
      (fun p : SupportedDesc P (fun n => ProbComp.eval (samp n)) => p.val)
      (encSupportedDesc E (fun n => ProbComp.eval (samp n)))
      (encProd encUnary E.desc) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have _ : ComputableInPolyTime
      (fun p : SupportedDesc P (fun n => ProbComp.eval (samp n)) => c p.val.1 p.val.2)
      (encSupportedDesc E (fun n => ProbComp.eval (samp n))) (encParams encFn) :=
    hc.comp hval
  have hg : IsPPTOn (encSupportedDesc E (fun n => ProbComp.eval (samp n)))
      (encProd (encQuery Fn encFn) (encComposedReductionState E.desc))
      (fun p => do
        let cw : ((i : Fin 2) → List Bool) × List Bool ←
          (fun ch =>
            ((fun i : Fin 2 => (inputEncoding G).rep p.val.1 (c p.val.1 p.val.2) i (inputs ch i)),
              state ch)) <$> choose p.val.1 p.val.2 p.property
        pure (⟨(c p.val.1 p.val.2).fn, cw.1 0 ++ cw.1 1⟩,
          ⟨p.val.2, cw.2, cw.1 1, G.ev (c p.val.1 p.val.2).fn (cw.1 0 ++ cw.1 1)⟩)) := by
    realize_ppt
  have hbind := (isPPTOn_bind_supportedDesc (E := E) samp hsamp _ hg
    fun k d => pure (⟨(c k d).fn, List.replicate (G.inLen (c k d).fn) false⟩, ⟨d, [], [], []⟩)
    ).preprocess (ComputableInPolyTime.fst encUnary encUnit)
  refine hbind.congr fun (k, _) => ?_
  simp only [ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support (ProbComp.eval (samp k)) _ _ fun d hd => ?_
  simp only [hd, ↓reduceDIte, pmf_norm]
  rfl

/-- **The reduction is PPT** whenever the environment `Z` is PPT for `encoding G encFn`, the public
parameters are drawn by a PPT sampler `samp`, and `G` reads input lengths (`hinLen`) and evaluates
`ev` (`hev`) in polynomial time. -/
theorem isPPT_evaluatorToPrvSim {encFn : Fn ↪ List Bool} {samp : ℕ → ProbComp (Params G)}
    {Z : Environment (family G) (fun n => ProbComp.eval (samp n)) {1}}
    (hinLen : ComputableInPolyTime G.inLen encFn encUnary)
    (hev : ComputableInPolyTime (fun (f, x) => G.ev f x) (encProd encFn encBits) encBits)
    (hsamp : IsPPTOn encUnary (encParams encFn) samp) (hZ : Z.IsPPT (encoding G encFn)) :
    TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool
      (encReductionState (G := G) encFn) (evaluatorToPrvSim samp Z) where
  choose := by
    let toRed : Query Fn × ComposedReductionState (Params G) → Query Fn × ReductionState G
      | (q, st) => (q, ⟨st.desc, st.envState, st.evaluatorInput, st.output⟩)
    have hto : ComputableInPolyTime toRed
        (encProd (encQuery Fn encFn) (encComposedReductionState (encParams encFn)))
        (encProd (encQuery Fn encFn) (encReductionState (G := G) encFn)) :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have h := (isPPTOn_composedReduction_choose (G := G) (E := encoding G encFn)
      (c := fun _ d => d) Z.choose hev (ComputableInPolyTime.snd encUnary (encParams encFn))
      hsamp hZ.choose).map hto
    refine h.congr fun (k, _) => ?_
    simp only [evaluatorToPrvSim, toRed, ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
    refine Probability.PMF.bind_congr_on_support (ProbComp.eval (samp k)) _ _ fun c hc => ?_
    simp only [hc, ↓reduceDIte, pmf_norm]
  guess := isPPTOn_evaluatorToPrvSim_guess hinLen hZ.guess

private theorem isPPTOn_liftEvaluatorEnv_guess {encFn : Fn ↪ List Bool}
    {setup : ℕ → PMF (Params G)} {Z : Environment (oneSidedFamily G) setup {1}}
    (hZ : IsPPTOn (encGuessInput (oneSidedEncoding G encFn)) encBool
      fun y => Z.guess y.secParam y.desc y.state (y.views, y.outputs)) :
    IsPPTOn (encGuessInput (encoding G encFn)) encBool
      fun y => (liftEvaluatorEnv Z).guess y.secParam y.desc y.state (y.views, y.outputs) := by
  let E₁ := oneSidedEncoding G encFn
  let E₂ := encoding G encFn
  obtain ⟨W, hW, hWeq⟩ := hZ.exists_bool_factor (encGuessInput_apply (I := {1}) E₁)
  have hd : ComputableInPolyTime
      (fun y : GuessInput (family G) {1} => (y.desc : (oneSidedFamily G).Desc))
      (encGuessInput E₂) E₁.desc :=
    encGuessInput_desc_polyTime E₂ (I := {1}) .id'
  have hy₁ : ComputableInPolyTime (fun y : GuessInput (family G) {1} => y.outputs 1)
      (encGuessInput E₂) encBits :=
    E₂.output.encAll_apply_polyTime (encGuessInput_outputs_polyTime E₂ (I := {1}) .id') 1
  have hout : ComputableInPolyTime
      (fun y : GuessInput (family G) {1} =>
        E₁.output.encAll y.secParam y.desc (oneSidedOutputs (y.outputs 1)))
      (encGuessInput E₂) encBits :=
    (ComputableInPolyTime.dpi (enc := E₁.output.enc) fun i =>
      Fin.cases (motive := fun i => ComputableInPolyTime
          (fun y : GuessInput (family G) {1} => oneSidedOutputs (y.outputs 1) i)
          (encGuessInput E₂) (E₁.output.enc i))
        (.const []) (fun _ => hy₁) i).encoding_comp
  have hprep : ComputableInPolyTime
      (fun y : GuessInput (family G) {1} =>
        (y.secParam, (y.desc : Params G), y.state,
          E₂.view.encCoalition y.secParam y.desc {1} y.views,
          E₁.output.encAll y.secParam y.desc (oneSidedOutputs (y.outputs 1))))
      (encGuessInput E₂) (encGuessInputFields (P := oneSidedFamily G) E₁) := by
    realize_ppt
  refine (hW.preprocess hprep).congr fun y => ?_
  refine congrArg ProbComp.eval
    (Eq.trans (congrArg W ?_) (hWeq ⟨y.secParam, y.desc, y.state, _, _⟩).symm)
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))
  simp only [PartyEncoding.encCoalition, Function.Embedding.coeFn_mk, encDPi_apply]
  refine congrArg (encPi encBits) (funext fun ⟨j, hj⟩ => ?_)
  obtain rfl := Finset.mem_singleton.mp hj
  rfl

private theorem isPPT_liftEvaluatorEnv {encFn : Fn ↪ List Bool}
    {setup : ℕ → PMF (Params G)} {Z : Environment (oneSidedFamily G) setup {1}}
    (hZ : Z.IsPPT (oneSidedEncoding G encFn)) :
    (liftEvaluatorEnv Z).IsPPT (encoding G encFn) where
  choose := hZ.choose.congr fun ⟨⟨n, d⟩, hd⟩ => by
    change _ = ProbComp.eval ((fun c : InputChoice (family G) n d =>
      ((fun i => (encoding G encFn).input.rep n d i (c.inputs i)), c.state)) <$>
        (fun ch => ⟨ch.inputs, ch.state⟩) <$> Z.choose n d hd)
    simp only [ProbComp.eval_map, PMF.map_comp]
    rfl
  guess := isPPTOn_liftEvaluatorEnv_guess hZ.guess

/-- The guessing stage of `oneSidedEvaluatorToPrvSim` is uniform strict PPT whenever `Z`'s guessing
stage is PPT for `oneSidedEncoding G encFn` and `G` reads input lengths in polynomial time. -/
theorem isPPTOn_oneSidedEvaluatorToPrvSim_guess {encFn : Fn ↪ List Bool}
    {setup : ℕ → PMF (Params G)} {Z : Environment (oneSidedFamily G) setup {1}}
    (hinLen : ComputableInPolyTime G.inLen encFn encUnary)
    (hZ : IsPPTOn (encGuessInput (oneSidedEncoding G encFn)) encBool
      fun y => Z.guess y.secParam y.desc y.state (y.views, y.outputs)) :
    IsPPTOn (encProd encUnary (encProd (encReductionState (G := G) encFn)
      (encSilentOption encPrvView))) encBool
      fun ⟨k, st, V⟩ => Z.guess k st.params st.envState
        (singletonView (oneSidedViewOfPrvView st.params (BitString.ofList _ st.evaluatorInput)
          (V.getD ⟨[], [], []⟩)), oneSidedOutputs st.output) :=
  isPPTOn_evaluatorToPrvSim_guess hinLen (isPPTOn_liftEvaluatorEnv_guess hZ)

/-- **The one-sided reduction is PPT** whenever the environment `Z` is PPT for
`oneSidedEncoding G encFn`, the public parameters are drawn by a PPT sampler `samp`, and `G` reads
input lengths (`hinLen`) and evaluates `ev` (`hev`) in polynomial time. -/
theorem isPPT_oneSidedEvaluatorToPrvSim {encFn : Fn ↪ List Bool} {samp : ℕ → ProbComp (Params G)}
    {Z : Environment (oneSidedFamily G) (fun n => ProbComp.eval (samp n)) {1}}
    (hinLen : ComputableInPolyTime G.inLen encFn encUnary)
    (hev : ComputableInPolyTime (fun (f, x) => G.ev f x) (encProd encFn encBits) encBits)
    (hsamp : IsPPTOn encUnary (encParams encFn) samp) (hZ : Z.IsPPT (oneSidedEncoding G encFn)) :
    TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool
      (encReductionState (G := G) encFn) (oneSidedEvaluatorToPrvSim samp Z) := by
  have h := isPPT_evaluatorToPrvSim hinLen hev hsamp (isPPT_liftEvaluatorEnv hZ)
  refine ⟨h.choose.congr fun ⟨k, ()⟩ => ?_, h.guess⟩
  simp only [evaluatorToPrvSim, oneSidedEvaluatorToPrvSim, ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support (ProbComp.eval (samp k)) _ _ fun c hc => ?_
  simp only [hc, ↓reduceDIte, liftEvaluatorEnv, pmf_norm]

/-! ### Empty and full coalitions of `oneSidedFamily` -/

private theorem idealJoint_empty_of_realJoint {c : Params G}
    {sc : Schedule 2 (batchOTSpec c.evaluatorLen (List Bool))}
    {outs : List Bool → Fin 2 → List Bool} {f : Functionality 2 (Input c) (fun _ => List Bool)}
    {vs : List Bool → List Bool → (i : Fin 2) → PartyView (Input c) Coins sc i}
    {μ : PMF (((i : (∅ : Finset (Fin 2))) → PartyView (Input c) Coins sc i.val) ×
      ((i : Fin 2) → List Bool))}
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) {n : ℕ} (hn : 0 < n)
    (x : (i : Fin 2) → Input c i)
    (hf : f = Functionality.ofDeterministic fun z => outs (G.ev c.fn (circuitInput z)))
    (hμ : μ = (BitString.uniformList (G.coins n c.fn)).map fun coins =>
      ((∅ : Finset (Fin 2)).restrict (vs (runOutput G n c x coins) coins),
        outs (runOutput G n c x coins)))
    (S : CoalitionSimulator sc (Input c) Coins (fun _ => List Bool) ∅) :
    ProbComp.eval (idealJoint f ∅ S x) = μ := by
  rw [ProtocolFamily.idealJoint_empty_eq_map_outputs, hf, hμ, ← PMF.bind_pure_comp]
  simp only [Functionality.ofDeterministic, pmf_norm]
  refine ((Probability.PMF.bind_congr_on_support (BitString.uniformList (G.coins n c.fn)) _
    (fun _ => PMF.pure ((fun i : (∅ : Finset (Fin 2)) => isEmptyElim i),
      outs (G.ev c.fn (circuitInput x)))) fun coins hcoins => ?_).trans
    (PMF.bind_const _ _)).symm
  dsimp only [Function.comp_apply]
  rw [runOutput_eq hproj hcorrect hn c x (BitString.mem_support_uniformList_iff.mp hcoins)]
  exact congrArg PMF.pure (Prod.ext (funext fun i => nomatch i.property) rfl)

/-- For `n ≥ 1`, any empty-coalition simulator matches `oneSidedProtocol`'s real joint law in
`batchOTWorld`. -/
theorem idealJoint_oneSided_empty (hproj : G.encode = projectiveEncode)
    (hcorrect : G.Correct) {n : ℕ} (hn : 0 < n) (c : Params G)
    (S : CoalitionSimulator (oneSidedSchedule c) (Input c) Coins (fun _ => List Bool) ∅)
    (x : (i : Fin 2) → Input c i) :
    ProbComp.eval (idealJoint (oneSidedFunctionality G c) ∅ S x) =
      (oneSidedProtocol G n c).realJoint (batchOTWorld c.evaluatorLen (List Bool)) ∅ x :=
  idealJoint_empty_of_realJoint (outs := oneSidedOutputs)
    (vs := fun _ coins => oneSidedViews G n c x coins) hproj hcorrect hn x rfl
    (realJoint_oneSided G ∅ n c x) S

/-- For `n ≥ 1`, any empty-coalition simulator matches two-output `protocol`'s real joint law in
`batchOTWorld`. -/
theorem idealJoint_empty (hproj : G.encode = projectiveEncode)
    (hcorrect : G.Correct) {n : ℕ} (hn : 0 < n) (c : Params G)
    (S : CoalitionSimulator (schedule c) (Input c) Coins (fun _ => List Bool) ∅)
    (x : (i : Fin 2) → Input c i) :
    ProbComp.eval (idealJoint (functionality G c) ∅ S x) =
      (protocol G n c).realJoint (batchOTWorld c.evaluatorLen (List Bool)) ∅ x :=
  idealJoint_empty_of_realJoint (outs := fun y _ => y) (vs := fun y coins => views G n c x y coins)
    hproj hcorrect hn x rfl (realJoint_protocol G ∅ n c x) S

/-- Simulator for `I = Finset.univ` (both parties corrupted) in `oneSidedFamily`: draws `G.coins`
fair coins and constructs both parties' exact views from their inputs. -/
@[expose] noncomputable def oneSidedFullSim (G : Scheme Fn) :
    SimulatorFamily (oneSidedFamily G) Finset.univ :=
  fun n c xI _ => do
    let coins ← BitString.sampleList (G.coins n c.fn)
    return Finset.univ.restrict (oneSidedViews G n c (fun i => xI ⟨i, Finset.mem_univ i⟩) coins)

/-- Simulator for `I = Finset.univ` (both parties corrupted) in `family`: draws `G.coins` fair coins
and constructs both parties' exact views from their inputs and party `0`'s output. -/
@[expose] noncomputable def fullSim (G : Scheme Fn) :
    SimulatorFamily (family G) Finset.univ :=
  fun n c xI yI => do
    let coins ← BitString.sampleList (G.coins n c.fn)
    return Finset.univ.restrict
      (views G n c (fun i => xI ⟨i, Finset.mem_univ i⟩) (yI ⟨0, Finset.mem_univ 0⟩) coins)

private theorem idealJoint_full_of_realJoint {c : Params G}
    {sc : Schedule 2 (batchOTSpec c.evaluatorLen (List Bool))}
    {outs : List Bool → Fin 2 → List Bool} {f : Functionality 2 (Input c) (fun _ => List Bool)}
    {vs : List Bool → List Bool → (i : Fin 2) → PartyView (Input c) Coins sc i}
    {μ : PMF (((i : (Finset.univ : Finset (Fin 2))) → PartyView (Input c) Coins sc i.val) ×
      ((i : Fin 2) → List Bool))}
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) {n : ℕ} (hn : 0 < n)
    (x : (i : Fin 2) → Input c i)
    (hf : f = Functionality.ofDeterministic fun z => outs (G.ev c.fn (circuitInput z)))
    (hμ : μ = (BitString.uniformList (G.coins n c.fn)).map fun coins =>
      (Finset.univ.restrict (vs (runOutput G n c x coins) coins),
        outs (runOutput G n c x coins)))
    (hvy : ∀ y r, vs (outs y 0) r = vs y r) :
    ProbComp.eval (idealJoint f Finset.univ
        (fun _ yI => do
          let coins ← BitString.sampleList (G.coins n c.fn)
          return Finset.univ.restrict (vs (yI ⟨0, Finset.mem_univ 0⟩) coins)) x) = μ := by
  rw [hf, hμ, ← PMF.bind_pure_comp]
  simp only [idealJoint, Functionality.ofDeterministic, BitString.eval_sampleList, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun coins hcoins => ?_
  simp only [Finset.restrict,
    runOutput_eq hproj hcorrect hn c x (BitString.mem_support_uniformList_iff.mp hcoins), hvy]

/-- For `n ≥ 1`, `oneSidedFullSim` matches `oneSidedProtocol`'s real joint law at `Finset.univ` in
`batchOTWorld`. -/
theorem idealJoint_oneSidedFullSim (hproj : G.encode = projectiveEncode)
    (hcorrect : G.Correct) {n : ℕ} (hn : 0 < n) (c : Params G) (x : (i : Fin 2) → Input c i) :
    ProbComp.eval
        (idealJoint (oneSidedFunctionality G c) Finset.univ (oneSidedFullSim G n c) x) =
      (oneSidedProtocol G n c).realJoint (batchOTWorld c.evaluatorLen (List Bool))
        Finset.univ x :=
  idealJoint_full_of_realJoint (vs := fun _ coins => oneSidedViews G n c x coins)
    hproj hcorrect hn x rfl (realJoint_oneSided G Finset.univ n c x) fun _ _ => rfl

/-- For `n ≥ 1`, `fullSim` matches two-output `protocol`'s real joint law at `Finset.univ` in
`batchOTWorld`. -/
theorem idealJoint_fullSim (hproj : G.encode = projectiveEncode)
    (hcorrect : G.Correct) {n : ℕ} (hn : 0 < n) (c : Params G) (x : (i : Fin 2) → Input c i) :
    ProbComp.eval (idealJoint (functionality G c) Finset.univ (fullSim G n c) x) =
      (protocol G n c).realJoint (batchOTWorld c.evaluatorLen (List Bool)) Finset.univ x :=
  idealJoint_full_of_realJoint (outs := fun y _ => y) (vs := fun y coins => views G n c x y coins)
    hproj hcorrect hn x rfl (realJoint_protocol G Finset.univ n c x) fun _ _ => rfl

private theorem isPPT_oneSidedFullSim {encFn : Fn ↪ List Bool}
    (heff : G.IsEfficient encFn) (hproj : G.encode = projectiveEncode) :
    (oneSidedFullSim G).IsPPT (oneSidedEncoding G encFn) := by
  let E := oneSidedEncoding G encFn
  let P := encProd (encSimInput (I := Finset.univ) E) encBits
  have hx₀ : ComputableInPolyTime
      (fun p : SimInput (oneSidedFamily G) Finset.univ × List Bool =>
        List.ofFn (p.1.inputs ⟨0, Finset.mem_univ 0⟩)) P encBits :=
    (E.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E .id')
      (⟨0, Finset.mem_univ 0⟩ : (Finset.univ : Finset (Fin 2)))).comp (.fst _ _)
  have hx₁ : ComputableInPolyTime
      (fun p : SimInput (oneSidedFamily G) Finset.univ × List Bool =>
        List.ofFn (p.1.inputs ⟨1, Finset.mem_univ 1⟩)) P encBits :=
    (E.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E .id')
      (⟨1, Finset.mem_univ 1⟩ : (Finset.univ : Finset (Fin 2)))).comp (.fst _ _)
  let g0 (p : SimInput (oneSidedFamily G) Finset.univ × List Bool) : OneSidedGarblerViewWords :=
    ⟨List.ofFn (p.1.inputs ⟨0, Finset.mem_univ 0⟩), p.2⟩
  let g1 (p : SimInput (oneSidedFamily G) Finset.univ × List Bool) : EvaluatorViewWords :=
    viewWordsOfPrvView (G.inLen p.1.desc.fn) p.1.desc.garblerLen
      (List.ofFn (p.1.inputs ⟨1, Finset.mem_univ 1⟩))
      ⟨(G.gb p.1.secParam p.1.desc.fn p.2).fn,
        G.encode (G.gb p.1.secParam p.1.desc.fn p.2).encInfo
          (List.ofFn (p.1.inputs ⟨0, Finset.mem_univ 0⟩) ++
            List.ofFn (p.1.inputs ⟨1, Finset.mem_univ 1⟩)),
        (G.gb p.1.secParam p.1.desc.fn p.2).decInfo⟩
  have hreps : ComputableInPolyTime
      (fun (p : SimInput (oneSidedFamily G) Finset.univ × List Bool)
          (i : (Finset.univ : Finset (Fin 2))) =>
        Fin.cases (motive := fun j => E.view.Rep j) (g0 p) (fun _ => g1 p) i.val)
      P (encDPi fun i : (Finset.univ : Finset (Fin 2)) => E.view.enc i) := by
    refine ComputableInPolyTime.dpi fun ⟨j, hj⟩ => ?_
    fin_cases j
    · exact (by realize_ppt [g0] : ComputableInPolyTime g0 P encOneSidedGarblerViewWords)
    · exact (by realize_ppt [g1] : ComputableInPolyTime g1 P encEvaluatorViewWords)
  refine (IsPPTOn.of_seeded (count := fun x => G.coins x.secParam x.desc.fn)
    (by realize_ppt) hreps).congr fun ⟨n, c, xs, _⟩ => ?_
  simp only [oneSidedFullSim, ← PMF.bind_pure_comp, pmf_norm]
  refine congrArg _ (funext fun coins => congrArg PMF.pure (funext fun ⟨j, hj⟩ => ?_))
  fin_cases j
  · rfl
  · exact (oneSidedEvaluatorViewWords_viewOfPrvView c (xs ⟨1, Finset.mem_univ 1⟩) _).symm.trans
      (congrArg oneSidedEvaluatorViewWords
        (oneSidedViewOfPrvView_gb hproj n c (fun i => xs ⟨i, Finset.mem_univ i⟩) coins))

/-! ### Security -/

/-- **The one-sided reduction is exact**: at every parameter `n ≥ 1`, the advantage of an
environment `Z` between the real game of `oneSidedFamily` and the ideal game with
`oneSidedEvaluatorSim G Φ S` equals the `prv.sim` advantage of `oneSidedEvaluatorToPrvSim samp Z`
against `S n`, when `G` is correct and its encoding is `projectiveEncode`. -/
theorem advantage_oneSidedEvaluator_eq (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    {n : ℕ} (hn : 0 < n) (samp : ℕ → ProbComp (Params G))
    (Z : Environment (oneSidedFamily G) (fun n => ProbComp.eval (samp n)) {1})
    (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ) :
    Game.advantage
        ((oneSidedFamily G).realGame (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
          (fun n => ProbComp.eval (samp n)) {1} Z n)
        ((oneSidedFamily G).idealGame (fun _ c => oneSidedFunctionality G c)
          (fun n => ProbComp.eval (samp n)) {1} (oneSidedEvaluatorSim G Φ S) Z n) =
      Experiment.advantage
        (prvSimExperiment G Φ n (S n) (oneSidedEvaluatorToPrvSim samp Z n) false)
        (prvSimExperiment G Φ n (S n) (oneSidedEvaluatorToPrvSim samp Z n) true) := by
  rw [realGame_oneSidedEvaluator_eq hproj hcorrect hn samp Z Φ S,
    idealGame_oneSidedEvaluator_eq samp Z Φ S n, Game.advantage_comm]

/-- **The reduction is exact**: at every parameter `n ≥ 1`, the advantage of an environment `Z`
between the real game and the ideal game with `evaluatorSim G Φ S` equals the `prv.sim` advantage
of the reduction `evaluatorToPrvSim samp Z` against `S n`, when `G` is correct and its encoding is
`projectiveEncode`. -/
theorem advantage_evaluator_eq (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    {n : ℕ} (hn : 0 < n) (samp : ℕ → ProbComp (Params G))
    (Z : Environment (family G) (fun n => ProbComp.eval (samp n)) {1})
    (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ) :
    Game.advantage
        ((family G).realGame (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
          (fun n => ProbComp.eval (samp n)) {1} Z n)
        ((family G).idealGame (fun _ c => functionality G c)
          (fun n => ProbComp.eval (samp n)) {1} (evaluatorSim G Φ S) Z n) =
      Experiment.advantage
        (prvSimExperiment G Φ n (S n) (evaluatorToPrvSim samp Z n) false)
        (prvSimExperiment G Φ n (S n) (evaluatorToPrvSim samp Z n) true) := by
  rw [realGame_evaluator_eq hproj hcorrect hn samp Z Φ S,
    idealGame_evaluator_eq samp Z Φ S n, Game.advantage_comm]

/-- Perfect privacy from `n = 1` on with a PPT simulator gives `SemiHonestSecure` for
`oneSidedFamily`. -/
private theorem oneSided_semiHonestSecure_of_pos_perfect {setup : ℕ → PMF (Params G)}
    {I : Finset (Fin 2)} {encFn : Fn ↪ List Bool}
    {S : SimulatorFamily (oneSidedFamily G) I} (hS : S.IsPPT (oneSidedEncoding G encFn))
    (h : ∀ {n : ℕ}, 0 < n → ∀ c x,
      ProbComp.eval (idealJoint (oneSidedFunctionality G c) I (S n c) x) =
        (oneSidedProtocol G n c).realJoint (batchOTWorld c.evaluatorLen (List Bool)) I x) :
    (oneSidedFamily G).SemiHonestSecure (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
      (fun _ c => oneSidedFunctionality G c) setup I (oneSidedEncoding G encFn) := by
  refine ⟨S, hS, fun Z _ => ?_⟩
  refine negligible_of_eventually_le negligible_zero ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have heq : (oneSidedFamily G).realGame (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
      setup I Z n =
      (oneSidedFamily G).idealGame (fun _ c => oneSidedFunctionality G c) setup I S Z n := by
    simp only [ProtocolFamily.realGame, ProtocolFamily.idealGame, h hn]
  rw [heq, Game.advantage_self]

/-- Unconditional semi-honest security of `oneSidedFamily` for `I = ∅` (no corrupted parties) from
correctness at `n ≥ 1`. -/
private theorem hybridSemiHonestSecure_oneSided_empty {encFn : Fn ↪ List Bool}
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (setup : ℕ → PMF (Params G)) :
    (oneSidedFamily G).SemiHonestSecure (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
      (fun _ c => oneSidedFunctionality G c) setup ∅ (oneSidedEncoding G encFn) :=
  oneSided_semiHonestSecure_of_pos_perfect (SimulatorFamily.isPPT_empty _)
    (fun hn c x => idealJoint_oneSided_empty hproj hcorrect hn c
      (SimulatorFamily.empty (oneSidedFamily G) _ c) x)

/-- Unconditional semi-honest security of `oneSidedFamily` for `I = Finset.univ` (both parties
corrupted) from correctness at `n ≥ 1` and polynomial-time scheme algorithms. -/
private theorem hybridSemiHonestSecure_oneSided_univ {encFn : Fn ↪ List Bool}
    (heff : G.IsEfficient encFn) (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    (setup : ℕ → PMF (Params G)) :
    (oneSidedFamily G).SemiHonestSecure (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
      (fun _ c => oneSidedFunctionality G c) setup Finset.univ (oneSidedEncoding G encFn) :=
  oneSided_semiHonestSecure_of_pos_perfect (isPPT_oneSidedFullSim heff hproj)
    (fun hn c x => idealJoint_oneSidedFullSim hproj hcorrect hn c x)

end Cslib.Crypto.Protocols.MPC.Yao

namespace Cslib.Crypto.Garbling

open Protocols.MPC Probability Turing.MultiTapeTM

variable {Fn Λ : Type} {G : Scheme Fn}

/-- Step in the ideal `batchOTWorld` oblivious-transfer hybrid model (#6045), under the novel
assumption `Scheme.PrvSimSecureUniversal`: semi-honest security of `Yao.oneSidedFamily G` against a
corrupted evaluator, towards Theorem 7 of [LindellPinkas2009] (ePrint 2004/175, §4.2, p. 15; Case
2, pp. 18–19) and Theorem 14 of [BellareHoangRogaway2012] (§7.1, p. 35), not those plain-model
theorems, which compose with a concrete semi-honest 1-out-of-2 oblivious-transfer protocol. When
`G` satisfies `Scheme.PrvSimSecureUniversal` for side information `Φ` computed in polynomial time,
is correct, has encoding `projectiveEncode`, and reads input lengths and evaluates `ev` in
polynomial time, then for public parameters drawn by any PPT sampler the PPT simulator family
`Yao.oneSidedEvaluatorSim G Φ S` makes the real and ideal games indistinguishable for every PPT
environment through the certified reduction `Yao.oneSidedEvaluatorToPrvSim`
(`Yao.advantage_oneSidedEvaluator_eq`, `Yao.isPPT_oneSidedEvaluatorToPrvSim`). -/
theorem Scheme.PrvSimSecureUniversal.yaoOneSidedHybridSemiHonestSecure_evaluator
    {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool}
    {Φ : SideInfo Fn Λ} (hG : G.PrvSimSecureUniversal Φ encFn encΛ)
    (hinLen : ComputableInPolyTime G.inLen encFn encUnary)
    (hev : ComputableInPolyTime (fun (f, x) => G.ev f x) (encProd encFn encBits) encBits)
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    (hΦ : ComputableInPolyTime Φ.phi encFn encΛ) {samp : ℕ → ProbComp (Yao.Params G)}
    (hsamp : IsPPTOn encUnary (Yao.encParams encFn) samp) :
    (Yao.oneSidedFamily G).SemiHonestSecure (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
      (fun _ c => Yao.oneSidedFunctionality G c) (fun n => ProbComp.eval (samp n)) {1}
      (Yao.oneSidedEncoding G encFn) := by
  obtain ⟨S, hS, hsec⟩ := hG
  refine ⟨Yao.oneSidedEvaluatorSim G Φ S, Yao.isPPT_oneSidedEvaluatorSim hinLen hΦ hS,
    fun Z hZ => ?_⟩
  refine negligible_of_eventually_le (hsec _ (Yao.encReductionState (G := G) encFn) _
    (Yao.isPPT_oneSidedEvaluatorToPrvSim hinLen hev hsamp hZ)) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [Yao.advantage_oneSidedEvaluator_eq hproj hcorrect hn samp Z Φ S]

/-- Step in the ideal `batchOTWorld` oblivious-transfer hybrid model (#6045), under the novel
assumption `Scheme.PrvSimSecureUniversal`: semi-honest security of `Yao.oneSidedFamily G` across
every static coalition `I : Finset (Fin 2)`, towards Theorem 7 of [LindellPinkas2009] (ePrint
2004/175, §4.2, p. 15) and Theorem 14 of [BellareHoangRogaway2012] (§7.1, p. 35), not those
plain-model theorems, which compose with a concrete semi-honest 1-out-of-2 oblivious-transfer
protocol. The oblivious transfers are the ideal `batchOTWorld` (`batchOTSpec`), party `0` outputs
`[]` and party `1` outputs `G.ev fn x` (as in [BellareHoangRogaway2012], §7.1, Fig. 16, p. 34), and
the module documentation lists the other deviations (uniform environments that choose the inputs, a
setup law, the scheme as a parameter). Under `Scheme.PrvSimSecureUniversal`, `Scheme.IsEfficient`,
`G.encode = projectiveEncode`, `G.Correct`, polynomial-time `Φ.phi`, and a PPT public-parameter
sampler `samp`, `Yao.oneSidedFamily G` satisfies `ProtocolFamily.SemiHonestSecure` at every static
coalition `I`:
* `I = ∅` (no corruption): exact simulation from `n = 1` on;
* `I = {0}` (corrupted garbler): `Yao.hybridSemiHonestSecure_oneSided_garbler` (no computational
  assumption);
* `I = {1}` (corrupted evaluator):
  `Scheme.PrvSimSecureUniversal.yaoOneSidedHybridSemiHonestSecure_evaluator` via the certified
  reduction `Yao.oneSidedEvaluatorToPrvSim`;
* `I = Finset.univ` (both parties corrupted): exact simulation from `n = 1` on. -/
theorem Scheme.PrvSimSecureUniversal.yaoOneSidedHybridSemiHonestSecure {encFn : Fn ↪ List Bool}
    {encΛ : Λ ↪ List Bool} {Φ : SideInfo Fn Λ} (hG : G.PrvSimSecureUniversal Φ encFn encΛ)
    (heff : G.IsEfficient encFn) (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    (hΦ : ComputableInPolyTime Φ.phi encFn encΛ) {samp : ℕ → ProbComp (Yao.Params G)}
    (hsamp : IsPPTOn encUnary (Yao.encParams encFn) samp) (I : Finset (Fin 2)) :
    (Yao.oneSidedFamily G).SemiHonestSecure (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
      (fun _ c => Yao.oneSidedFunctionality G c) (fun n => ProbComp.eval (samp n)) I
      (Yao.oneSidedEncoding G encFn) := by
  have hcases : ∀ J : Finset (Fin 2), J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = Finset.univ := by decide
  rcases hcases I with rfl | rfl | rfl | rfl
  · exact Yao.hybridSemiHonestSecure_oneSided_empty hproj hcorrect _
  · exact Yao.hybridSemiHonestSecure_oneSided_garbler heff.coins hproj hcorrect _
  · exact hG.yaoOneSidedHybridSemiHonestSecure_evaluator heff.inLen heff.ev hproj hcorrect hΦ hsamp
  · exact Yao.hybridSemiHonestSecure_oneSided_univ heff hproj hcorrect _

/-- Semi-honest security of `Yao.family G` against a corrupted evaluator in the ideal `batchOTWorld`
oblivious-transfer hybrid model (#6045), under the novel assumption `Scheme.PrvSimSecureUniversal`:
a step towards Theorem 7 of [LindellPinkas2009] (ePrint 2004/175, §4.2, p. 15), not plain-model
Theorem 7 or its Case 2 (pp. 18–19), which compose with a concrete semi-honest 1-out-of-2
oblivious-transfer protocol. Case 2 first replaces the oblivious-transfer protocol by its simulator,
then the real garbled circuit by a fake one; with the ideal `batchOTWorld` (`batchOTSpec`) the first
step is empty, and the second is the `prv.sim` security of `G`. When `G` is `prv.sim` secure with
one simulator `S` for every adversary (`Scheme.PrvSimSecureUniversal`) for side information `Φ`
computed in polynomial time, `G` is correct, its encoding is `projectiveEncode`, and it reads input
lengths and evaluates `ev` in polynomial time, then for public parameters drawn by any PPT sampler
the PPT simulator family `Yao.evaluatorSim G Φ S` makes the real and ideal games indistinguishable
for every PPT environment: from `n = 1` on, an environment's advantage is the `prv.sim` advantage
of the certified reduction `Yao.evaluatorToPrvSim` (`Yao.advantage_evaluator_eq`,
`Yao.isPPT_evaluatorToPrvSim`). The other deviations are those of the module documentation. -/
theorem Scheme.PrvSimSecureUniversal.yaoHybridSemiHonestSecure_evaluator
    {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool}
    {Φ : SideInfo Fn Λ} (hG : G.PrvSimSecureUniversal Φ encFn encΛ)
    (hinLen : ComputableInPolyTime G.inLen encFn encUnary)
    (hev : ComputableInPolyTime (fun (f, x) => G.ev f x) (encProd encFn encBits) encBits)
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    (hΦ : ComputableInPolyTime Φ.phi encFn encΛ) {samp : ℕ → ProbComp (Yao.Params G)}
    (hsamp : IsPPTOn encUnary (Yao.encParams encFn) samp) :
    (Yao.family G).SemiHonestSecure (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
      (fun _ c => Yao.functionality G c) (fun n => ProbComp.eval (samp n)) {1}
      (Yao.encoding G encFn) := by
  obtain ⟨S, hS, hsec⟩ := hG
  refine ⟨Yao.evaluatorSim G Φ S, Yao.isPPT_evaluatorSim hinLen hΦ hS, fun Z hZ => ?_⟩
  refine negligible_of_eventually_le (hsec _ (Yao.encReductionState (G := G) encFn) _
    (Yao.isPPT_evaluatorToPrvSim hinLen hev hsamp hZ)) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [Yao.advantage_evaluator_eq hproj hcorrect hn samp Z Φ S]

/-- Semi-honest security of `Yao.family G` against the corruption of either party in the ideal
`batchOTWorld` oblivious-transfer hybrid model (#6045), under the novel assumption
`Scheme.PrvSimSecureUniversal`: a step towards Theorem 7 of [LindellPinkas2009] (ePrint 2004/175,
§4.2, p. 15), not plain-model Theorem 7, which composes with a concrete semi-honest 1-out-of-2
oblivious-transfer protocol. The oblivious transfers are the ideal `batchOTWorld` (`batchOTSpec`),
and the module documentation lists the other deviations (uniform environments that choose the
inputs, a setup law, the scheme as a parameter). The garbling scheme `G` is `prv.sim` secure with
one simulator for every adversary (`Scheme.PrvSimSecureUniversal`) for side information `Φ` computed
in polynomial time; it has polynomial-time algorithms (`Scheme.IsEfficient`), it is correct, and its
encoding is `projectiveEncode`; and the public parameters are drawn by a PPT sampler `samp`. Then
`Yao.family G` is semi-honest secure, in the sense of `ProtocolFamily.SemiHonestSecure`, against
the corruption of the garbler (`Yao.hybridSemiHonestSecure_garbler`, which needs no assumption) and
of the evaluator (`Scheme.PrvSimSecureUniversal.yaoHybridSemiHonestSecure_evaluator`, through the
certified reduction `Yao.evaluatorToPrvSim`). The modular form over a garbling scheme follows
[BellareHoangRogaway2012], §7.1 (Theorem 14, p. 35), whose quantifiers are `∀ B ∃ S` on both
sides. -/
theorem Scheme.PrvSimSecureUniversal.yaoHybridSemiHonestSecure {encFn : Fn ↪ List Bool}
    {encΛ : Λ ↪ List Bool} {Φ : SideInfo Fn Λ} (hG : G.PrvSimSecureUniversal Φ encFn encΛ)
    (heff : G.IsEfficient encFn) (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    (hΦ : ComputableInPolyTime Φ.phi encFn encΛ) {samp : ℕ → ProbComp (Yao.Params G)}
    (hsamp : IsPPTOn encUnary (Yao.encParams encFn) samp) (i : Fin 2) :
    (Yao.family G).SemiHonestSecure (fun _ c => batchOTWorld c.evaluatorLen (List Bool))
      (fun _ c => Yao.functionality G c) (fun n => ProbComp.eval (samp n)) {i}
      (Yao.encoding G encFn) := by
  fin_cases i
  · exact Yao.hybridSemiHonestSecure_garbler heff.coins hproj hcorrect _
  · exact hG.yaoHybridSemiHonestSecure_evaluator heff.inLen heff.ev hproj hcorrect hΦ hsamp

end Cslib.Crypto.Garbling
