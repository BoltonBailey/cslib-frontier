/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PietrzakVDF.Security.LowOrder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Languages.Probabilistic.Forking
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.SqrtExpect
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Native forking reduction and random-oracle bridge for Pietrzak VDF

Constructs the strict-PPT two-pass Fiat–Shamir forking reduction `pietrzakFSForkingAdversary` for
`CslibFrontier.Crypto.Computational.PietrzakVDF.Security` and proves the concrete forking-lemma
bound `pietrzakFSGame_succProbability_le` (all internal pass and oracle-bridge types remain
`private`).

Reuses `isOraclePPTOn_wordFSVerify` directly inside a unified saved-coin adversary + verifier
oracle computation (`vdfCombinedOracle`), runs it once against a deterministic answer-bank oracle
(`vdfForkStep`), and recovers the recorded verifier challenges read-only from the resulting oracle
table (`vdfCollectChallenges`).

## Main definitions

* `Cslib.Crypto.PietrzakVDF.pietrzakFSForkingAdversary`: native strict-PPT two-pass saved-coin
  forking reduction from `PietrzakFSSoundness` to `SignedLowOrderHard`.

## Main results

* `Cslib.Crypto.PietrzakVDF.isPPT_pietrzakFSForkingAdversary`: uniform strict-PPT certificate for
  `pietrzakFSForkingAdversary`.
* `Cslib.Crypto.PietrzakVDF.pietrzakFSGame_succProbability_le`: concrete forking-lemma reduction
  bound connecting `pietrzakFSGame` to `signedLowOrderGame` via `pietrzakFSForkingAdversary`.
-/

public section

namespace Cslib.Crypto.PietrzakVDF

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Answer-bank oracle state and combined adversary + verifier replay -/

private def vdfOutputDecoder : Decoder (encProd encNat (encProd encNat encVdfProof)) :=
  Decoder.nat.pair (Decoder.nat.pair vdfProofDecoder)

private structure VdfForkEntry where
  query : List Bool
  answer : List Bool
  index : ℕ
  deriving DecidableEq

private enc_structure encVdfForkEntry : VdfForkEntry where
  query : encBits, answer : encBits, index : encUnary

private structure VdfForkPassInput where
  secParam : ℕ
  modulus : ℕ
  tape : List Bool
  answers : List (List Bool)
  deriving DecidableEq

private enc_structure encVdfForkPassInput : VdfForkPassInput where
  secParam : encUnary, modulus : encNat, tape : encBits, answers : (encList encBits)

private def vdfForkStep (answers : List (List Bool)) (req : Unit × List Bool)
    (tab : List VdfForkEntry) : List Bool × List VdfForkEntry :=
  (tab.find? (fun e => e.query == req.2)).elim
    ((answers[tab.length]?).elim ([], tab) fun ans => (ans, ⟨req.2, ans, tab.length⟩ :: tab))
    fun e => (e.answer, tab)

private abbrev VdfStepIn := List (List Bool) × (Unit × List Bool) × List VdfForkEntry

private def encVdfStepIn : VdfStepIn ↪ List Bool :=
  encProd (encList encBits) (encProd (encProd encUnit encBits) (encList encVdfForkEntry))

private theorem computableInPolyTime_vdfForkStep :
    ComputableInPolyTime (fun p : VdfStepIn => vdfForkStep p.1 p.2.1 p.2.2)
      encVdfStepIn (encProd encBits (encList encVdfForkEntry)) := by
  have hanswer : ComputableInPolyTime (fun x : VdfStepIn => x.1[x.2.2.length]?)
      encVdfStepIn (encOption encBits) :=
    ComputableInPolyTime.getElem? (by polytime [encVdfStepIn])
      ((ComputableInPolyTime.length_list encVdfForkEntry).comp (by polytime [encVdfStepIn]))
  realize_ppt [vdfForkStep, encVdfStepIn]

private theorem length_le_encList_bits {w : List Bool} {ws : List (List Bool)}
    (hw : w ∈ ws) : w.length ≤ (encList encBits ws).length := by
  simpa [encBits_apply] using length_le_encList_of_mem encBits hw

private def VdfForkInvariant (answers : List (List Bool)) (tab : List VdfForkEntry) : Prop :=
  tab.length ≤ answers.length ∧
    ∀ e ∈ tab, e.index < tab.length ∧ answers[e.index]? = some e.answer

private theorem vdfForkStep_preserve (answers : List (List Bool)) (req : Unit × List Bool)
    (tab : List VdfForkEntry) (hinv : VdfForkInvariant answers tab) :
    let res := vdfForkStep answers req tab
    VdfForkInvariant answers res.2 ∧
      res.1.length ≤ 32 * (req.2.length + (encList encBits answers).length + 1) ∧
      (encList encVdfForkEntry res.2).length ≤ (encList encVdfForkEntry tab).length +
        32 * (req.2.length + (encList encBits answers).length + 1) := by
  rcases hinv with ⟨hcnt, hent⟩
  simp only [vdfForkStep]
  cases hfind : tab.find? (fun e => e.query == req.2) with
  | some e =>
    simp only [Option.elim_some]
    have := length_le_encList_bits
      (List.mem_of_getElem? (hent e (List.mem_of_find?_eq_some hfind)).2)
    exact ⟨⟨hcnt, hent⟩, by omega, by omega⟩
  | none =>
    simp only [Option.elim_none]
    cases hans : answers[tab.length]? with
    | none =>
      simp only [Option.elim_none]
      exact ⟨⟨hcnt, hent⟩, by simp, by omega⟩
    | some ans =>
      simp only [Option.elim_some]
      have hlt := (List.getElem?_eq_some_iff.mp hans).1
      have hla := Cslib.Encoding.length_le_length_encList encBits answers
      have ha := length_le_encList_bits (List.mem_of_getElem? hans)
      refine ⟨⟨Nat.succ_le_of_lt hlt, fun e' he' => ?_⟩, by omega, ?_⟩
      · rcases List.mem_cons.mp he' with rfl | hold
        · exact ⟨Nat.lt_succ_self _, hans⟩
        · exact ⟨Nat.lt_succ_of_lt (hent e' hold).1, (hent e' hold).2⟩
      · simp only [encVdfForkEntry_apply, length_encList, List.map_cons, List.sum_cons,
          length_encProd, encBits_apply, encUnary_apply, List.length_replicate] at hla ha ⊢
        omega

private def vdfCombinedOracle {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (p : (ℕ × ℕ) × List Bool) :
    FunctionOracleComp Unit (List Bool × Bool) := do
  let outBits ← machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.2
    (encProd encUnary encNat p.1)
  let dec := vdfOutputDecoder.decode outBits
  let ok ← wordFSVerify (challengeBits p.1.1) (rounds p.1.1) ⟨p.1.2, dec.1, dec.2.1⟩ dec.2.2
  return (outBits, ok)

private theorem isOraclePPTOn_vdfCombinedOracle {kTM : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary) :
    IsOraclePPTOn (encProd (encProd encUnary encNat) encBits) (encProd encBits encBool)
      (vdfCombinedOracle machine rounds challengeBits) := by
  have _ := machine.isOraclePPTOn_runCoins
  have _ := vdfOutputDecoder.computableInPolyTime
  realize_ppt [vdfCombinedOracle]

private noncomputable def vdfRunCombined {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (inp : VdfForkPassInput) :
    ProbComp ((List Bool × Bool) × List VdfForkEntry) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
      (fun req tab => pure (vdfForkStep inp.answers req tab)))
    (vdfCombinedOracle machine rounds challengeBits ((inp.secParam, inp.modulus), inp.tape))).run
    []

private theorem isPPTOn_vdfRunCombined {kTM : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary) :
    IsPPTOn encVdfForkPassInput (encProd (encProd encBits encBool) (encList encVdfForkEntry))
      (vdfRunCombined machine rounds challengeBits) :=
  (isOraclePPTOn_vdfCombinedOracle machine hrounds hchal).run_interpret_preprocess
    (resources := fun inp q => 32 * (q.length + (encList encBits inp.answers).length + 1))
    (by polytime)
    ((computableInPolyTime_vdfForkStep.comp (by polytime [encVdfStepIn] : ComputableInPolyTime
      (fun p : VdfForkPassInput × (Unit × List Bool) × List VdfForkEntry =>
        (p.1.answers, (p.2.1, p.2.2))) _ encVdfStepIn)).isPPTOn)
    (.const ([] : List VdfForkEntry)) (fun inp tab => VdfForkInvariant inp.answers tab)
    (fun _ => ⟨Nat.zero_le _, fun _ h => by simp at h⟩) (by polytime)
    fun inp req tab hinv res hmem => by
      supp_cases hmem
      exact vdfForkStep_preserve inp.answers req tab hinv

/-! ### Read-only challenge recovery and two-pass PPT reduction -/

private abbrev VdfChalScan := ℕ × ℕ × ℕ × List ℕ

private abbrev encVdfChalScan : VdfChalScan ↪ List Bool :=
  encProd encUnary (encProd encNat (encProd encNat (encList encNat)))

private def vdfCollectStep (w N : ℕ) (prf : VdfProof) (tab : List VdfForkEntry) :
    VdfChalScan → VdfChalScan
  | (j, curX, curY, revChal) =>
    let μ := prf.midpoints.getD j 0
    let r := (tab.find? (fun e => e.query == encVdfChallengeQuery ⟨N, j, curX, curY, μ⟩)).elim
      0 fun e => ofBits (e.answer.take w)
    let next := wordFold N (curX, curY) μ r
    (j + 1, next.1, next.2, r :: revChal)

private def vdfCollectChallenges (w k N x y : ℕ) (prf : VdfProof)
    (tab : List VdfForkEntry) : List ℕ :=
  (Nat.iterate (vdfCollectStep w N prf tab) k (0, absMod N x, absMod N y, [])).2.2.2.reverse

private abbrev VdfPassOutIn := VdfForkPassInput × ((List Bool × Bool) × List VdfForkEntry)

private abbrev encVdfPassOutIn : VdfPassOutIn ↪ List Bool :=
  encProd encVdfForkPassInput (encProd (encProd encBits encBool) (encList encVdfForkEntry))

private theorem computableInPolyTime_vdfCollectChallenges {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary) :
    ComputableInPolyTime
      (fun p : VdfPassOutIn =>
        let dec := vdfOutputDecoder.decode p.2.1.1
        vdfCollectChallenges (challengeBits p.1.secParam) (rounds p.1.secParam) p.1.modulus
          dec.1 dec.2.1 dec.2.2 p.2.2)
      encVdfPassOutIn (encList encNat) := by
  have hdec := vdfOutputDecoder.computableInPolyTime.comp
    (by polytime : ComputableInPolyTime (fun p : VdfPassOutIn => p.2.1.1) encVdfPassOutIn encBits)
  have hstep : ComputableInPolyTime
      (fun q : VdfPassOutIn × VdfChalScan =>
        vdfCollectStep (challengeBits q.1.1.secParam) q.1.1.modulus
          (vdfOutputDecoder.decode q.1.2.1.1).2.2 q.1.2.2 q.2)
      (encProd encVdfPassOutIn encVdfChalScan) encVdfChalScan := by
    have hdec' := hdec.comp (by polytime :
      ComputableInPolyTime Prod.fst (encProd encVdfPassOutIn encVdfChalScan) encVdfPassOutIn)
    realize_ppt [vdfCollectStep, encVdfChalScan]
  have hchal' : ComputableInPolyTime (fun p : VdfPassOutIn => challengeBits p.1.secParam)
      encVdfPassOutIn encUnary := by polytime
  obtain ⟨hiter, _⟩ := ComputableInPolyTime.iterateWith_spec
    (par := id) (count := fun p : VdfPassOutIn => rounds p.1.secParam)
    (init := fun p : VdfPassOutIn =>
      ((0, absMod p.1.modulus (vdfOutputDecoder.decode p.2.1.1).1,
        absMod p.1.modulus (vdfOutputDecoder.decode p.2.1.1).2.1, []) : VdfChalScan))
    (step := fun p sc => vdfCollectStep (challengeBits p.1.secParam) p.1.modulus
      (vdfOutputDecoder.decode p.2.1.1).2.2 p.2.2 sc)
    (encIn := encVdfPassOutIn) (by polytime) (by polytime) (by polytime) hstep
    (fun p i sc => i ≤ rounds p.1.secParam ∧ sc.1 = i ∧ sc.2.1 ≤ p.1.modulus ∧
      sc.2.2.1 ≤ p.1.modulus ∧
      (encList encNat sc.2.2.2).length ≤ i * (2 * challengeBits p.1.secParam + 1))
    (fun _ => ⟨Nat.zero_le _, rfl,
      (Nat.le_mul_of_pos_left _ Nat.two_pos).trans (absMod_le_half _ _),
      (Nat.le_mul_of_pos_left _ Nat.two_pos).trans (absMod_le_half _ _), by simp⟩)
    (fun p i ⟨j, curX, curY, revChal⟩ hi ⟨_, hj, _, _, hch⟩ => by
      dsimp only [vdfCollectStep, id] at hj ⊢
      refine ⟨hi, by omega, (wordFold_le_modulus ..).1, (wordFold_le_modulus ..).2, ?_⟩
      simp only [length_encList, List.map_cons, List.sum_cons, Nat.succ_mul i] at hch ⊢
      generalize p.2.2.find? _ = opt
      have hbit : (encNat (opt.elim 0 fun e =>
          ofBits (e.answer.take (challengeBits p.1.secParam)))).length ≤
          challengeBits p.1.secParam := by
        cases opt with
        | none => simp [encNat_apply]
        | some e => exact (length_encNat_ofBits_le _).trans (List.length_take_le _ _)
      omega)
    (size := fun p => 2 * rounds p.1.secParam + 12 * (encVdfPassOutIn p).length +
      16 * (rounds p.1.secParam * (2 * challengeBits p.1.secParam + 1)) + 16)
    (by growth_poly)
    (fun p _ ⟨_, _, _, _⟩ hi ⟨_, hj, hx, hy, hch⟩ => by
      dsimp only at hj hx hy hch
      have hNle : (encNat p.1.modulus).length ≤ (encVdfPassOutIn p).length := by
        enc_len [encVdfPassOutIn, encVdfForkPassInput_apply]
      set L := (encVdfPassOutIn p).length
      have hx' := (length_encNat_mono hx).trans hNle
      have hy' := (length_encNat_mono hy).trans hNle
      have hm := Nat.mul_le_mul_right (2 * challengeBits p.1.secParam + 1) hi
      enc_len [encVdfChalScan])
  exact (by polytime : ComputableInPolyTime (fun sc : VdfChalScan => sc.2.2.2.reverse)
    encVdfChalScan (encList encNat)).comp hiter

private def vdfFinishFrom (rounds : ℕ → ℕ) (n N : ℕ) (outBits : List Bool)
    (ok : Bool) (tab : List VdfForkEntry) (chals : List ℕ) : VdfForkPassOut :=
  let k := rounds n
  let dec := vdfOutputDecoder.decode outBits
  if ok && decide (dec.2.1 ≠ wordEval N k dec.1) then
    let w := findDishonestRound N k dec.1 dec.2.1 dec.2.2.midpoints chals
    let query := encVdfChallengeQuery ⟨N, w.round, w.curX, w.curY, w.midpoint⟩
    (tab.find? (fun e => e.query == query)).elim
      ⟨0, 0, 0, 0, 0, 0⟩
      fun e => ⟨e.index + 1, w.round, w.curX, w.curY, w.midpoint, chals.getD w.round 0⟩
  else ⟨0, 0, 0, 0, 0, 0⟩

private def vdfFinishPass (rounds challengeBits : ℕ → ℕ) (n N : ℕ) (outBits : List Bool)
    (ok : Bool) (tab : List VdfForkEntry) : VdfForkPassOut :=
  let dec := vdfOutputDecoder.decode outBits
  vdfFinishFrom rounds n N outBits ok tab
    (vdfCollectChallenges (challengeBits n) (rounds n) N dec.1 dec.2.1 dec.2.2 tab)

private theorem computableInPolyTime_vdfFinishPass {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n))
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary) :
    ComputableInPolyTime
      (fun p : VdfPassOutIn =>
        vdfFinishPass rounds challengeBits p.1.secParam p.1.modulus p.2.1.1 p.2.1.2 p.2.2)
      encVdfPassOutIn encVdfForkPassOut := by
  have hdec := vdfOutputDecoder.computableInPolyTime.comp
    (by polytime : ComputableInPolyTime (fun q : VdfPassOutIn × List ℕ => q.1.2.1.1)
      (encProd encVdfPassOutIn (encList encNat)) encBits)
  have heval := computableInPolyTime_wordEval hrounds hbudget
  have hdish := computableInPolyTime_findDishonestRound hrounds hbudget
  have hfrom : ComputableInPolyTime
      (fun q : VdfPassOutIn × List ℕ =>
        vdfFinishFrom rounds q.1.1.secParam q.1.1.modulus q.1.2.1.1 q.1.2.1.2 q.1.2.2 q.2)
      (encProd encVdfPassOutIn (encList encNat)) encVdfForkPassOut := by
    realize_ppt [vdfFinishFrom]
  have hcol := computableInPolyTime_vdfCollectChallenges hrounds hchal
  exact hfrom.comp (by polytime : ComputableInPolyTime
    (fun p : VdfPassOutIn => (p,
      let dec := vdfOutputDecoder.decode p.2.1.1
      vdfCollectChallenges (challengeBits p.1.secParam) (rounds p.1.secParam) p.1.modulus
        dec.1 dec.2.1 dec.2.2 p.2.2))
    encVdfPassOutIn (encProd encVdfPassOutIn (encList encNat)))

private noncomputable def pietrzakFSNativePass {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (rounds challengeBits : ℕ → ℕ) (inp : VdfForkPassInput) : ProbComp VdfForkPassOut := do
  let ((outBits, ok), forkSt) ← vdfRunCombined machine rounds challengeBits inp
  return vdfFinishPass rounds challengeBits inp.secParam inp.modulus outBits ok forkSt

private theorem computableInPolyTime_vdfForkExtract {rounds : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n)) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (VdfForkPassOut × VdfForkPassOut) =>
        vdfForkExtract p.1.1 p.1.2 rounds p.2.1 p.2.2)
      (encProd (encProd encUnary encNat) (encProd encVdfForkPassOut encVdfForkPassOut))
      (encProd encNat encNat) := by
  have hsq := computableInPolyTime_wordIterSquare_twoPowSub
    (encIn := encProd (encProd encUnary encNat) (encProd encVdfForkPassOut encVdfForkPassOut))
    (fun p : (ℕ × ℕ) × (VdfForkPassOut × VdfForkPassOut) => p.1.1) (fun p => p.1.2)
    (fun p => p.2.1.curX) (fun p => p.2.1.round) hrounds hbudget (by polytime)
    (by polytime) (by polytime) (by polytime)
  realize_ppt [vdfForkExtract]

/-- Native strict-PPT two-pass forking reduction from `PietrzakFSSoundness` to
`SignedLowOrderHard`. -/
noncomputable def pietrzakFSForkingAdversary {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (c d : ℕ) (rounds challengeBits : ℕ → ℕ) : SignedLowOrderAdversary := fun n N => do
  let B := c * ((encProd encUnary encNat (n, N)).length + 1) ^ d
  let q := B + rounds n + 1
  let tape ← BitString.sampleList B
  let answers ← OracleComp.replicate q (BitString.sampleList (challengeBits n))
  let answers' ← OracleComp.replicate q (BitString.sampleList (challengeBits n))
  let first ← pietrzakFSNativePass machine rounds challengeBits ⟨n, N, tape, answers⟩
  let spliced := answers.take (first.tag - 1) ++ answers'.drop (first.tag - 1)
  let second ← pietrzakFSNativePass machine rounds challengeBits ⟨n, N, tape, spliced⟩
  return vdfForkExtract n N rounds first second

/-- Uniform strict PPT certificate for `pietrzakFSForkingAdversary`. -/
theorem isPPT_pietrzakFSForkingAdversary {kTM : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (c d : ℕ) {rounds challengeBits : ℕ → ℕ}
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hbudget : PolyBounded id (fun n => 2 ^ rounds n))
    (hchal : ComputableInPolyTime challengeBits encUnary encUnary) :
    (pietrzakFSForkingAdversary machine c d rounds challengeBits).IsPPT := by
  have hpow := (ComputableInPolyTime.unary_pow d).comp
    (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => (encProd encUnary encNat p).length + 1)
      (encProd encUnary encNat) encUnary)
  have hpass : IsPPTOn encVdfForkPassInput encVdfForkPassOut
      (pietrzakFSNativePass machine rounds challengeBits) :=
    (isPPTOn_vdfRunCombined machine hrounds hchal).bind_with
      (computableInPolyTime_vdfFinishPass hrounds hbudget hchal).isPPTOn
  have hextract := computableInPolyTime_vdfForkExtract hrounds hbudget
  realize_ppt [SignedLowOrderAdversary.IsPPT, pietrzakFSForkingAdversary]

/-! ### Pure `WordQuerySpec` model of the combined adversary + verifier program -/

private abbrev WordQuerySpec : OracleSpec (List Bool) := fun _ : List Bool => List Bool

private abbrev liftWordQuery {α : Type} (p : OracleComp WordQuerySpec α) :
    FunctionOracleComp Unit α :=
  OracleComp.interpret
    (fun word => ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), word)) p

private def vdfReplayPure {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (tape input : List Bool) : OracleComp WordQuerySpec (List Bool) :=
  Turing.MultiTapePTM.runCoins machine (fun _ word => OracleComp.query word) tape input

private theorem isQueryBounded_vdfReplayPure {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit) (tape input : List Bool) :
    (vdfReplayPure machine tape input).IsQueryBounded tape.length := by
  simpa only [vdfReplayPure, Nat.mul_one] using
    machine.isCostBounded_runCoins (fun _ word => OracleComp.query word) 1
      (fun _ word => .query word) tape input

private def wordFSVerifyStepPure (w N : ℕ) (prf : VdfProof) :
    ℕ × (ℕ × ℕ) → OracleComp WordQuerySpec (ℕ × (ℕ × ℕ))
  | (j, cur) => do
    let μ := prf.midpoints.getD j 0
    let reply ← OracleComp.query (encVdfChallengeQuery ⟨N, j, cur.1, cur.2, μ⟩)
    return (j + 1, wordFold N cur μ (ofBits (reply.take w)))

private def wordFSVerifyPure (w k : ℕ) (claim : VdfClaim) (prf : VdfProof) :
    OracleComp WordQuerySpec Bool :=
  if isSignedUnit claim.modulus claim.x && isSignedUnit claim.modulus claim.y &&
      decide (prf.midpoints.length = k) && prf.midpoints.all (isSignedUnit claim.modulus) then do
    let (_, (fx, fy)) ← OracleComp.iterate k (wordFSVerifyStepPure w claim.modulus prf)
      (0, (absMod claim.modulus claim.x, absMod claim.modulus claim.y))
    return decide (fy = signedMul claim.modulus fx fx)
  else return false

private theorem isQueryBounded_wordFSVerifyPure (w k : ℕ) (claim : VdfClaim) (prf : VdfProof) :
    (wordFSVerifyPure w k claim prf).IsQueryBounded k := by
  unfold wordFSVerifyPure
  split_ifs
  · have hstep : ∀ st, (wordFSVerifyStepPure w claim.modulus prf st).IsQueryBounded 1 :=
      fun ⟨_, _⟩ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
    simpa only [Nat.mul_one, Nat.add_zero] using
      (OracleComp.IsCostBounded.iterate hstep k _).bind fun _ => .pure _ 0
  · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le k)

private theorem liftWordQuery_wordFSVerifyPure (w k : ℕ) (claim : VdfClaim) (prf : VdfProof) :
    liftWordQuery (wordFSVerifyPure w k claim prf) = wordFSVerify w k claim prf := by
  unfold wordFSVerifyPure wordFSVerify
  split_ifs
  · have hloop : ∀ m st,
        liftWordQuery (OracleComp.iterate m (wordFSVerifyStepPure w claim.modulus prf) st) =
          OracleComp.iterate m (wordFSVerifyStep w claim.modulus prf) st := fun m => by
      induction m with
      | zero => exact fun _ => rfl
      | succ m ih =>
        intro st
        simp only [OracleComp.iterate, liftWordQuery, OracleComp.interpret_bind] at ih ⊢
        rw [ih st]
        refine congrArg (Bind.bind (m := FunctionOracleComp Unit) _) (funext fun ⟨_, _⟩ => ?_)
        simp only [wordFSVerifyStepPure, wordFSVerifyStep, challengeQueryWord,
          OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    simp only [liftWordQuery, OracleComp.interpret_bind, OracleComp.interpret_pure]
    exact congrArg (· >>= fun (_, fx, fy) =>
      pure (decide (fy = signedMul claim.modulus fx fx))) (hloop k _)
  · rfl

/-! ### Typed random-oracle handler directly on `List VdfForkEntry` -/

private def vdfCacheOf (w : ℕ) (tab : List VdfForkEntry) : List (List Bool × BitString w) :=
  tab.map fun e => (e.query, BitString.ofList w e.answer)

private def vdfTypedStep (w : ℕ) (q : List Bool) :
    StateT (List VdfForkEntry) (OracleComp (fun _ : List Bool => BitString w)) (List Bool) :=
  fun tab =>
    match tab.find? (fun e => e.query == q) with
    | some e => pure (e.answer, tab)
    | none => (fun d => (List.ofFn d, ⟨q, List.ofFn d, tab.length⟩ :: tab)) <$>
        OracleComp.query (spec := fun _ : List Bool => BitString w) q

private theorem lookup_vdfCacheOf (w : ℕ) (tab : List VdfForkEntry) (q : List Bool) :
    @List.lookup (List Bool) (BitString w) instBEqOfDecidableEq q (vdfCacheOf w tab) =
      (tab.find? (fun e => e.query == q)).map fun e => BitString.ofList w e.answer := by
  induction tab with
  | nil => rfl
  | cons hd tl ih =>
    simp only [vdfCacheOf, List.map_cons, List.lookup_cons, List.find?_cons]
    by_cases h : hd.query = q
    · subst h
      simp
    · have hbeq : @BEq.beq _ instBEqOfDecidableEq q hd.query = false := by
        simpa [beq_iff_eq] using Ne.symm h
      simpa [beq_false_of_ne h, hbeq, vdfCacheOf] using ih

private theorem wordHashHandler_apply (w : ℕ) (q : List Bool)
    (cache : List (List Bool × BitString w)) :
    wordHashHandler w ((), q) cache =
      ((Protocols.ROMSignature.oracle (BitString w) q).run cache).map
        (Prod.map List.ofFn id) := rfl

private theorem run_interpret_countingUniform_vdfTyped {α : Type} {w : ℕ}
    (p : OracleComp WordQuerySpec α) (tab : List VdfForkEntry) (cnt : ℕ)
    (htab : ∀ e ∈ tab, e.answer.length = w) :
    ((OracleComp.interpret OracleComp.countingUniform
        ((OracleComp.interpret (vdfTypedStep w) p).run tab)).run cnt).map
        (fun ((a, tab'), _) => (a, vdfCacheOf w tab')) =
      ProbOracleComp.runWith (wordHashHandler w) (liftWordQuery p) (vdfCacheOf w tab) := by
  induction p using OracleComp.induction generalizing tab cnt with
  | pure _ => simp only [liftWordQuery, interp_norm, runWith_norm, pmf_norm]
  | query_bind q _ ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, liftWordQuery, interp_norm, runWith_norm, pmf_norm,
      wordHashHandler_apply]
    cases hfind : tab.find? (fun e => e.query == q) with
    | some e =>
      have hl : @List.lookup _ _ instBEqOfDecidableEq q (vdfCacheOf w tab) =
          some (BitString.ofList w e.answer) := by simp [lookup_vdfCacheOf, hfind]
      rw [show (vdfTypedStep w q).run tab = pure (e.answer, tab) by
          simp [StateT.run, vdfTypedStep, hfind],
        Protocols.ROMSignature.run_oracle_of_lookup_eq_some hl]
      simp only [interp_norm, pmf_norm,
        BitString.ofFn_ofList (htab e (List.mem_of_find?_eq_some hfind))]
      exact ih e.answer tab cnt htab
    | none =>
      have hl : @List.lookup _ _ instBEqOfDecidableEq q (vdfCacheOf w tab) = none := by
        simp [lookup_vdfCacheOf, hfind]
      have hL : (OracleComp.interpret OracleComp.countingUniform ((vdfTypedStep w q).run tab)).run
          cnt = (PMF.uniformOfFintype (BitString w)).map fun d =>
            ((List.ofFn d, ⟨q, List.ofFn d, tab.length⟩ :: tab), cnt + 1) := by
        simp only [StateT.run, vdfTypedStep, hfind, interp_norm, pmf_norm]
        exact PMF.map_comp _ _ _
      rw [hL, Protocols.ROMSignature.run_oracle_of_lookup_eq_none hl]
      simp only [pmf_norm]
      refine congrArg (PMF.bind _) (funext fun d => ?_)
      simpa [vdfCacheOf] using ih (List.ofFn d) (⟨q, List.ofFn d, tab.length⟩ :: tab) (cnt + 1)
        fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ List.length_ofFn) (htab e)

private theorem isQueryBounded_vdfTypedStep (w : ℕ) (q : List Bool) (tab : List VdfForkEntry) :
    ((vdfTypedStep w q).run tab).IsQueryBounded 1 := by
  dsimp only [StateT.run, vdfTypedStep]
  cases tab.find? (fun e => e.query == q) with
  | some _ => exact .pure _ 1
  | none => exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query q)

private def VdfAnswersInv {w : ℕ} (answers : List (BitString w)) (tab : List VdfForkEntry)
    (queries : List (List Bool)) : Prop :=
  tab.length = queries.length ∧
    ∀ e ∈ tab, e.index < queries.length ∧ queries[e.index]? = some e.query ∧
      e.answer = List.ofFn (answers.getD e.index default) ∧
      tab.find? (fun e' => e'.query == e.query) = some e

private theorem vdfTypedStep_preserve_find {q q0 : List Bool} {e : VdfForkEntry}
    (tab : List VdfForkEntry) (ans : List Bool)
    (hnone : tab.find? (fun e' => e'.query == q) = none)
    (hfind : tab.find? (fun e' => e'.query == q0) = some e) :
    ((⟨q, ans, tab.length⟩ :: tab).find? (fun e' => e'.query == q0)) = some e := by
  have hne : (q == q0) = false := beq_false_of_ne fun h => by
    rw [h, hfind] at hnone
    cases hnone
  simp only [List.find?_cons, hne, hfind]

private theorem runWithAnswers_vdfTypedStep_records {w : ℕ} (q : List Bool)
    (tab : List VdfForkEntry) (htab : ∀ e ∈ tab, e.answer.length = w)
    (ans : List (BitString w)) :
    let r := OracleComp.runWithAnswers default ((vdfTypedStep w q).run tab) ans
    (∃ e, r.1.2.find? (fun e' => e'.query == q) = some e ∧
        r.1.1 = e.answer ∧ e.answer.length = w) ∧
      (∀ e ∈ r.1.2, e.answer.length = w) ∧
      (∀ q0 e0, tab.find? (fun e' => e'.query == q0) = some e0 →
        r.1.2.find? (fun e' => e'.query == q0) = some e0) := by
  dsimp only [vdfTypedStep, StateT.run]
  cases hfind : tab.find? (fun e' => e'.query == q) with
  | some e =>
    exact ⟨⟨e, hfind, rfl, htab e (List.mem_of_find?_eq_some hfind)⟩, htab, fun _ _ h => h⟩
  | none =>
    simp only [OracleComp.runWithAnswers_map_query]
    exact ⟨⟨⟨q, List.ofFn (ans.headD default), tab.length⟩, by simp, rfl, List.length_ofFn⟩,
      fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ List.length_ofFn) (htab e),
      fun _ _ h => vdfTypedStep_preserve_find tab _ hfind h⟩

private theorem vdfTypedStep_inv {w : ℕ} (answers : List (BitString w)) (q : List Bool)
    (tab : List VdfForkEntry) (queries : List (List Bool))
    (hinv : VdfAnswersInv answers tab queries) :
    let r := OracleComp.runWithAnswers default ((vdfTypedStep w q).run tab)
      (answers.drop queries.length)
    VdfAnswersInv answers r.1.2 (queries ++ r.2) := by
  dsimp only [vdfTypedStep, StateT.run]
  cases hfind : tab.find? (fun e' => e'.query == q) with
  | some e => simpa using hinv
  | none =>
    simp only [OracleComp.runWithAnswers_map_query]
    obtain ⟨hcount, hent⟩ := hinv
    refine ⟨by simp [hcount], fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | hold
    · refine ⟨by simp [hcount], by rw [hcount, List.getElem?_concat_length], ?_, by simp⟩
      simp [hcount, List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
    · obtain ⟨hlt', hq', ha', hf'⟩ := hent e hold
      exact ⟨by simp [Nat.lt_succ_of_lt hlt'], by rwa [List.getElem?_append_left hlt'], ha',
        vdfTypedStep_preserve_find tab _ hfind hf'⟩

private theorem runWithAnswers_vdfTyped_inv {α : Type} {w : ℕ}
    (answers : List (BitString w)) (p : OracleComp WordQuerySpec α) :
    let r := OracleComp.runWithAnswers default ((OracleComp.interpret (vdfTypedStep w) p).run [])
      answers
    VdfAnswersInv answers r.1.2 r.2 := by
  simpa using OracleComp.runWithAnswers_run_interpret_invariant default (vdfTypedStep w) answers
    (VdfAnswersInv answers) (fun q tab qs h => vdfTypedStep_inv answers q tab qs h) p [] []
    ⟨rfl, fun _ hm => by simp at hm⟩

private theorem eval_vdfForkStep_eq_runWithAnswers {α : Type} {w : ℕ}
    (answers : List (BitString w)) (p : OracleComp WordQuerySpec α)
    (tab : List VdfForkEntry) (queries : List (List Bool))
    (hinv : VdfAnswersInv answers tab queries)
    (hlen : queries.length + (OracleComp.runWithAnswers default
      ((OracleComp.interpret (vdfTypedStep w) p).run tab)
      (answers.drop queries.length)).2.length ≤ answers.length) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
        (fun req s => pure (vdfForkStep (answers.map List.ofFn) req s)))
      (liftWordQuery p)).run tab) =
      PMF.pure (OracleComp.runWithAnswers default
        ((OracleComp.interpret (vdfTypedStep w) p).run tab) (answers.drop queries.length)).1 := by
  induction p using OracleComp.induction generalizing tab queries with
  | pure _ => simp only [liftWordQuery, interp_norm, pmf_norm, OracleComp.runWithAnswers_pure]
  | query_bind q _ ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, liftWordQuery, interp_norm,
      OracleComp.runWithAnswers_bind] at hlen ⊢
    change ProbComp.eval (PFunctor.FreeM.bind
      (pure (vdfForkStep (answers.map List.ofFn) ((), q) tab)) _) = _
    rw [PFunctor.FreeM.bind_eq_bind, pure_bind]
    generalize hrun₁ : OracleComp.runWithAnswers default ((vdfTypedStep w q).run tab)
      (answers.drop queries.length) = r₁ at hlen ⊢
    have hinv₁ : VdfAnswersInv answers r₁.1.2 (queries ++ r₁.2) :=
      hrun₁ ▸ vdfTypedStep_inv answers q tab queries hinv
    have hstep : vdfForkStep (answers.map List.ofFn) ((), q) tab = r₁.1 := by
      rw [← hrun₁]
      dsimp only [vdfForkStep, vdfTypedStep, StateT.run]
      cases hfind : tab.find? (fun e' => e'.query == q) with
      | some e => rfl
      | none =>
        rw [← hrun₁] at hlen
        simp only [vdfTypedStep, StateT.run, hfind, OracleComp.runWithAnswers_map_query,
          List.length_append, List.length_cons, List.length_nil] at hlen
        have hlt : queries.length < answers.length := by omega
        simp [hinv.1, List.getElem?_eq_getElem hlt, List.headD_eq_head?_getD, List.head?_drop]
    have hdrop : (answers.drop queries.length).drop r₁.2.length =
        answers.drop (queries ++ r₁.2).length := by rw [List.drop_drop, List.length_append]
    rw [hstep, hdrop]
    exact ih r₁.1.1 r₁.1.2 (queries ++ r₁.2) hinv₁
      (by simpa only [List.length_append, hdrop, Nat.add_assoc] using hlen)

/-! ### Read-only challenge recovery matches `wordFSVerifyPure` -/

private theorem runWithAnswers_wordFSVerifyLoopPure (w k N x y : ℕ) (prf : VdfProof)
    (tab₀ : List VdfForkEntry) (ans : List (BitString w))
    (hπ : k ≤ prf.midpoints.length) (htab₀ : ∀ e ∈ tab₀, e.answer.length = w) :
    let run := OracleComp.runWithAnswers default
      ((OracleComp.interpret (vdfTypedStep w)
        (OracleComp.iterate k (wordFSVerifyStepPure w N prf) (0, (absMod N x, absMod N y)))).run
        tab₀) ans
    (∀ e ∈ run.1.2, e.answer.length = w) ∧
      ∀ tab : List VdfForkEntry,
        (∀ q e, run.1.2.find? (fun e' => e'.query == q) = some e →
          tab.find? (fun e' => e'.query == q) = some e) →
        let sc := Nat.iterate (vdfCollectStep w N prf tab) k (0, absMod N x, absMod N y, [])
        run.1.1 = (k, (sc.2.1, sc.2.2.1)) ∧ sc.1 = k ∧ sc.2.2.2.length = k ∧
          (sc.2.1, sc.2.2.1) = wordFoldPrefix N x y prf.midpoints sc.2.2.2.reverse k ∧
          ∀ j < k,
            let cur := wordFoldPrefix N x y prf.midpoints sc.2.2.2.reverse j
            ∃ e, tab.find? (fun e' => e'.query ==
                encVdfChallengeQuery ⟨N, j, cur.1, cur.2, prf.midpoints.getD j 0⟩) = some e ∧
              sc.2.2.2.reverse.getD j 0 = ofBits e.answer := by
  induction k with
  | zero => exact ⟨htab₀, fun _ _ => ⟨rfl, rfl, rfl, rfl, fun _ hj => by cases hj⟩⟩
  | succ k ih =>
    obtain ⟨htab_len, hih⟩ := ih (Nat.le_of_succ_le hπ)
    simp only [OracleComp.iterate, interp_norm, OracleComp.runWithAnswers_bind]
    set r₁ := OracleComp.runWithAnswers default
      ((OracleComp.interpret (vdfTypedStep w)
        (OracleComp.iterate k (wordFSVerifyStepPure w N prf) (0, (absMod N x, absMod N y)))).run
        tab₀) ans
    set qk := encVdfChallengeQuery ⟨N, r₁.1.1.1, r₁.1.1.2.1, r₁.1.1.2.2,
      prf.midpoints.getD r₁.1.1.1 0⟩
    obtain ⟨⟨e, he_find, he_ans, he_len⟩, hst_len', hpres⟩ :=
      runWithAnswers_vdfTypedStep_records qk r₁.1.2 htab_len (ans.drop r₁.2.length)
    have htake : (OracleComp.runWithAnswers default ((vdfTypedStep w qk).run r₁.1.2)
        (ans.drop r₁.2.length)).1.1.take w = e.answer := by
      rw [he_ans, List.take_of_length_le he_len.le]
    simp only [wordFSVerifyStepPure, interp_norm, OracleComp.runWithAnswers_bind,
      OracleComp.runWithAnswers_pure]
    refine ⟨hst_len', fun tab htab => ?_⟩
    obtain ⟨hr₁, hsc1, hlen, hfold, hkj⟩ := hih tab fun q e0 h => htab q e0 (hpres q e0 h)
    rw [Function.iterate_succ_apply']
    set sc := Nat.iterate (vdfCollectStep w N prf tab) k (0, absMod N x, absMod N y, [])
    have hfind_tab : tab.find? (fun e' => e'.query ==
        encVdfChallengeQuery ⟨N, k, sc.2.1, sc.2.2.1, prf.midpoints.getD k 0⟩) = some e := by
      simpa only [qk, hr₁] using htab qk e he_find
    have hpref {m : ℕ} (hm : m ≤ k) :
        wordFoldPrefix N x y prf.midpoints (sc.2.2.2.reverse ++ [ofBits e.answer]) m =
          wordFoldPrefix N x y prf.midpoints sc.2.2.2.reverse m := by
      simp only [wordFoldPrefix, List.zip_eq_zipWith, List.take_zipWith,
        List.take_append_of_le_length (by simp [hlen, hm] : m ≤ sc.2.2.2.reverse.length)]
    dsimp only [vdfCollectStep]
    rw [hsc1, hfind_tab, Option.elim_some, List.take_of_length_le he_len.le]
    refine ⟨?_, rfl, by simp [hlen], ?_, fun j hj => ?_⟩
    · simp only [qk, hr₁] at htake ⊢
      rw [htake]
    · rw [List.reverse_cons, wordFoldPrefix_succ (by omega) (by simp [hlen]), hpref le_rfl, ← hfold]
      simp [List.getD_eq_getElem?_getD, hlen]
    · rw [List.reverse_cons]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
      · obtain ⟨ej, hfj, hgj⟩ := hkj j hjlt
        rw [hpref hjlt.le]
        exact ⟨ej, hfj, by
          simpa [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [hlen, hjlt] : j < sc.2.2.2.reverse.length)]
            using hgj⟩
      · rw [hpref le_rfl, ← hfold]
        exact ⟨e, hfind_tab, by
          simp [List.getD_eq_getElem?_getD, show j = sc.2.2.2.reverse.length by simp [hlen]]⟩

/-! ### Forking program equivalence and per-modulus bound -/

section Reduction

variable {kTM : ℕ} {Control : Type}
  (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
  (rounds challengeBits : ℕ → ℕ) (n N : ℕ)

private def vdfCombinedPure (tape : List Bool) :
    OracleComp WordQuerySpec (List Bool × Bool) := do
  let outBits ← vdfReplayPure machine tape (encProd encUnary encNat (n, N))
  let dec := vdfOutputDecoder.decode outBits
  let ok ← wordFSVerifyPure (challengeBits n) (rounds n) ⟨N, dec.1, dec.2.1⟩ dec.2.2
  return (outBits, ok)

private theorem liftWordQuery_vdfCombinedPure (tape : List Bool) :
    liftWordQuery (vdfCombinedPure machine rounds challengeBits n N tape) =
      vdfCombinedOracle machine rounds challengeBits ((n, N), tape) := by
  simp only [vdfCombinedPure, vdfCombinedOracle, vdfReplayPure, liftWordQuery,
    OracleComp.interpret_bind, OracleComp.interpret_pure,
    Turing.MultiTapePTM.interpret_runCoins, OracleComp.interpret_query]
  refine congrArg (Bind.bind (m := FunctionOracleComp Unit) _) (funext fun outBits => ?_)
  rw [← liftWordQuery, liftWordQuery_wordFSVerifyPure]

private abbrev vdfCoreProgram (tape : List Bool) :
    OracleComp (fun _ : List Bool => BitString (challengeBits n))
      ((List Bool × Bool) × List VdfForkEntry) :=
  (OracleComp.interpret (vdfTypedStep (challengeBits n))
    (vdfCombinedPure machine rounds challengeBits n N tape)).run []

private theorem isQueryBounded_vdfCoreProgram (tape : List Bool) :
    (vdfCoreProgram machine rounds challengeBits n N tape).IsQueryBounded
      (tape.length + rounds n) :=
  OracleComp.IsCostBounded.run_interpret (fun q s => isQueryBounded_vdfTypedStep _ q s)
    ((isQueryBounded_vdfReplayPure machine tape _).bind fun _ =>
      (isQueryBounded_wordFSVerifyPure _ (rounds n) _ _).bind fun _ => .pure _ 0) []

private def vdfTypedFinishPair (p : (List Bool × Bool) × List VdfForkEntry) :
    Option ℕ × VdfForkPassOut :=
  let out := vdfFinishPass rounds challengeBits n N p.1.1 p.1.2 p.2
  (if out.tag = 0 then none else some (out.tag - 1), out)

private abbrev vdfTypedProgram (tape : List Bool) :
    OracleComp (fun _ : List Bool => BitString (challengeBits n)) (Option ℕ × VdfForkPassOut) :=
  (vdfTypedFinishPair rounds challengeBits n N) <$>
    vdfCoreProgram machine rounds challengeBits n N tape

private theorem isQueryBounded_vdfTypedProgram (tape : List Bool) :
    (vdfTypedProgram machine rounds challengeBits n N tape).IsQueryBounded
      (tape.length + rounds n + 1) :=
  ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (isQueryBounded_vdfCoreProgram machine rounds challengeBits n N tape)).mono (Nat.le_succ _)

private theorem vdfCoreProgram_win_spec (tape : List Bool)
    {q : ℕ} (h : Fin q → BitString (challengeBits n))
    {outBits : List Bool} {tab₂ : List VdfForkEntry} {qs : List (List Bool)}
    (hcore : OracleComp.runWithAnswers default
      (vdfCoreProgram machine rounds challengeBits n N tape) (List.ofFn h) =
      (((outBits, true), tab₂), qs))
    (hne : (vdfOutputDecoder.decode outBits).2.1 ≠
      wordEval N (rounds n) (vdfOutputDecoder.decode outBits).1) :
    let dec := vdfOutputDecoder.decode outBits
    let chals := vdfCollectChallenges (challengeBits n) (rounds n) N dec.1 dec.2.1 dec.2.2 tab₂
    let w := findDishonestRound N (rounds n) dec.1 dec.2.1 dec.2.2.midpoints chals
    VdfAnswersInv (List.ofFn h) tab₂ qs ∧
      wordVerify (rounds n) ⟨N, dec.1, dec.2.1⟩ dec.2.2 chals = true ∧
      ∃ e, tab₂.find? (fun e' => e'.query ==
          encVdfChallengeQuery ⟨N, w.round, w.curX, w.curY, w.midpoint⟩) = some e ∧
        chals.getD w.round 0 = ofBits e.answer ∧
        vdfTypedFinishPair rounds challengeBits n N ((outBits, true), tab₂) =
          (some e.index, ⟨e.index + 1, w.round, w.curX, w.curY, w.midpoint, ofBits e.answer⟩) := by
  have hinv₂ : VdfAnswersInv (List.ofFn h) tab₂ qs := by
    simpa only [vdfCoreProgram, hcore] using
      runWithAnswers_vdfTyped_inv (List.ofFn h)
        (vdfCombinedPure machine rounds challengeBits n N tape)
  simp only [vdfCoreProgram, vdfCombinedPure, interp_norm, OracleComp.runWithAnswers_bind,
    OracleComp.runWithAnswers_pure] at hcore
  have hinv₁ := runWithAnswers_vdfTyped_inv (List.ofFn h)
    (vdfReplayPure machine tape (encProd encUnary encNat (n, N)))
  generalize OracleComp.runWithAnswers default
    ((OracleComp.interpret (vdfTypedStep (challengeBits n))
      (vdfReplayPure machine tape (encProd encUnary encNat (n, N)))).run []) (List.ofFn h) =
    r₁ at hcore hinv₁
  have hrout : r₁.1.1 = outBits := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hcore).1).1).1
  set dec := vdfOutputDecoder.decode outBits
  simp only [hrout, wordFSVerifyPure] at hcore
  split_ifs at hcore with hpre
  · simp only [interp_norm, OracleComp.runWithAnswers_bind, OracleComp.runWithAnswers_pure,
      Prod.mk.injEq] at hcore
    obtain ⟨⟨⟨-, hok_eq⟩, hst₂_eq⟩, -⟩ := hcore
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpre
    obtain ⟨⟨⟨hx, hy⟩, hπlen⟩, hπu⟩ := hpre
    obtain ⟨hfinal, -, hlen, hfold, hkj⟩ := (runWithAnswers_wordFSVerifyLoopPure (challengeBits n)
      (rounds n) N dec.1 dec.2.1 dec.2.2 r₁.1.2 ((List.ofFn h).drop r₁.2.length)
      (le_of_eq hπlen.symm) fun e he => (hinv₁.2 e he).2.2.1 ▸ List.length_ofFn).2 tab₂
      (hst₂_eq ▸ fun _ _ h => h)
    set chals := vdfCollectChallenges (challengeBits n) (rounds n) N dec.1 dec.2.1 dec.2.2 tab₂
    have hch_len : chals.length = rounds n := by simpa [chals, vdfCollectChallenges] using hlen
    have hver : wordVerify (rounds n) ⟨N, dec.1, dec.2.1⟩ dec.2.2 chals = true := by
      rw [hfinal] at hok_eq
      simp only [wordVerify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok_eq ⊢
      refine ⟨⟨⟨⟨⟨hx, hy⟩, hπlen⟩, hch_len⟩, hπu⟩, ?_⟩
      rw [← List.take_of_length_le (i := rounds n) (l := dec.2.2.midpoints.zip chals)
        (by simp [List.length_zip, hch_len])]
      exact (congrArg Prod.snd hfold).symm ▸ (congrArg Prod.fst hfold).symm ▸ hok_eq
    set w := findDishonestRound N (rounds n) dec.1 dec.2.1 dec.2.2.midpoints chals
    have hspec := findDishonestRound_spec hver hne
    have hcur : (w.curX, w.curY) = wordFoldPrefix N dec.1 dec.2.1 dec.2.2.midpoints chals w.round :=
      findDishonestRound_cur_eq_foldl hver hne
    obtain ⟨e, he_find, he_ans⟩ := hkj w.round hspec.2.1
    dsimp only [chals, vdfCollectChallenges] at hcur
    have he_find : tab₂.find? (fun e' => e'.query ==
        encVdfChallengeQuery ⟨N, w.round, w.curX, w.curY, w.midpoint⟩) = some e := by
      rw [show w.midpoint = dec.2.2.midpoints.getD w.round 0 from hspec.2.2.1]
      simpa only [← congrArg Prod.fst hcur, ← congrArg Prod.snd hcur] using he_find
    refine ⟨hinv₂, hver, e, he_find, he_ans, ?_⟩
    simp only [vdfTypedFinishPair, vdfFinishPass, vdfFinishFrom, dec, chals, w,
      decide_eq_true_eq.mpr hne, Bool.true_and, ↓reduceIte, he_find, Option.elim_some,
      Nat.succ_ne_zero, Nat.add_sub_cancel]
    exact Prod.ext rfl (congrArg (VdfForkPassOut.mk (e.index + 1) w.round w.curX w.curY w.midpoint)
      he_ans)
  · simp [interp_norm] at hcore

private theorem pietrzakFSGame_at_modulus_le_validIndex (A : PietrzakFSAdversary) (c d : ℕ)
    (hrep : ProbOracleComp.runWith (wordHashHandler (challengeBits n))
        ((encProd encNat (encProd encNat encVdfProof)) <$> A n N) [] =
      (BitString.uniformList (c * ((encProd encUnary encNat (n, N)).length + 1) ^ d)).bind
        fun coins =>
          ProbOracleComp.runWith (wordHashHandler (challengeBits n))
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encNat (n, N))) []) :
    let B := c * ((encProd encUnary encNat (n, N)).length + 1) ^ d
    let q := B + rounds n + 1
    ((ProbOracleComp.runWith (wordHashHandler (challengeBits n)) (A n N) []).bind
      fun ((x, y, prf), cache) =>
        (ProbOracleComp.runWith (wordHashHandler (challengeBits n))
          (wordFSVerify (challengeBits n) (rounds n) ⟨N, x, y⟩ prf) cache).bind
          fun (acc, _) => PMF.pure (acc && decide (y ≠ wordEval N (rounds n) x))) true ≤
      ((PMF.uniformOfFintype (BitString B)).bind fun tape =>
        ((OracleComp.interpret OracleComp.countingUniform
          (vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape))).run 0).bind
          fun run => PMF.pure (OracleComp.validIndex q run.2 run.1.1).isSome) true := by
  intro B q
  have hdec : ProbOracleComp.runWith (wordHashHandler (challengeBits n)) (A n N) [] =
      (ProbOracleComp.runWith (wordHashHandler (challengeBits n))
        ((encProd encNat (encProd encNat encVdfProof)) <$> A n N) []).map
          (Prod.map vdfOutputDecoder.decode id) := by
    rw [← ProbOracleComp.runWith_map, ← comp_map,
      show vdfOutputDecoder.decode ∘ _ = id from funext vdfOutputDecoder.decode_enc, id_map]
  rw [hdec, hrep, PMF.map_bind, PMF.bind_bind]
  change ((PMF.uniformOfFintype (BitString B)).map List.ofFn |>.bind _) true ≤ _
  rw [PMF.bind_map]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun tape _ => ?_
  have hcomb_eq := congrArg (fun m => m.bind fun ((outBits, ok), _) =>
      PMF.pure (ok && decide ((vdfOutputDecoder.decode outBits).2.1 ≠
        wordEval N (rounds n) (vdfOutputDecoder.decode outBits).1)))
    (run_interpret_countingUniform_vdfTyped (w := challengeBits n)
      (vdfCombinedPure machine rounds challengeBits n N (List.ofFn tape)) [] 0
      (fun _ hm => by cases hm))
  simp only [liftWordQuery_vdfCombinedPure, vdfCombinedOracle, vdfCacheOf, List.map_nil,
    runWith_norm, pmf_norm, Function.comp_def] at hcomb_eq
  dsimp only [Function.comp_def]
  rw [PMF.bind_map]
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]
  rw [← hcomb_eq,
    OracleComp.run_interpret_countingUniform_eq (default : BitString (challengeBits n)) _
      ((isQueryBounded_vdfCoreProgram machine rounds challengeBits n N (List.ofFn tape)).mono
        (m := q) (by simpa only [List.length_ofFn] using Nat.le_succ (B + rounds n))),
    OracleComp.run_interpret_countingUniform_eq (default : BitString (challengeBits n)) _
      ((isQueryBounded_vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape)).mono
        (m := q) (by rw [List.length_ofFn])),
    PMF.bind_map, PMF.bind_map]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun h _ => ?_
  simp only [Function.comp_def, Nat.zero_add, OracleComp.runWithAnswers_map]
  generalize hrun : OracleComp.runWithAnswers (default : BitString (challengeBits n))
    (vdfCoreProgram machine rounds challengeBits n N (List.ofFn tape)) (List.ofFn h) = run
  rcases run with ⟨⟨⟨outBits, ok⟩, tab₂⟩, qs⟩
  cases ok with
  | false => simp
  | true =>
    by_cases hne : (vdfOutputDecoder.decode outBits).2.1 ≠
        wordEval N (rounds n) (vdfOutputDecoder.decode outBits).1
    · obtain ⟨hinv₂, -, e, he_find, -, hpair⟩ :=
        vdfCoreProgram_win_spec machine rounds challengeBits n N (List.ofFn tape) h hrun hne
      have he_lt := (hinv₂.2 e (List.mem_of_find?_eq_some he_find)).1
      have hbd := (isQueryBounded_vdfCoreProgram machine rounds challengeBits n N
        (List.ofFn tape)).length_runWithAnswers_le default (List.ofFn h)
      rw [hrun, List.length_ofFn] at hbd
      have he_q : e.index < q := Nat.lt_succ_of_lt (lt_of_lt_of_le he_lt hbd)
      simp [hne, hpair, OracleComp.validIndex, he_lt, he_q]
    · simp [hne]

private theorem tag_eq_succ_of_runWithAnswers (tape : List Bool)
    (answers : List (BitString (challengeBits n))) {idx : ℕ} {out : VdfForkPassOut}
    {qs : List (List Bool)}
    (hout : OracleComp.runWithAnswers default
      (vdfTypedProgram machine rounds challengeBits n N tape) answers = ((some idx, out), qs)) :
    out.tag = idx + 1 := by
  rw [vdfTypedProgram, OracleComp.runWithAnswers_map] at hout
  obtain ⟨htag, hout_eq⟩ := Prod.mk.inj (Prod.mk.inj hout).1
  change (if (vdfFinishPass _ _ _ _ _ _ _).tag = 0 then none else _) = some idx at htag
  rw [hout_eq] at htag
  by_cases h0 : out.tag = 0
  · simp [h0] at htag
  · simp only [h0, ↓reduceIte, Option.some.injEq] at htag
    omega

private theorem forkPassOut_witness_of_runWithAnswers (tape : List Bool)
    {q : ℕ} (h : Fin q → BitString (challengeBits n))
    {j : Fin q} {out : VdfForkPassOut} {queries : List (List Bool)}
    (hout : OracleComp.runWithAnswers default
      (vdfTypedProgram machine rounds challengeBits n N tape) (List.ofFn h) =
      ((some j.val, out), queries)) :
    let t := rounds n - (out.round + 1)
    isSignedUnit N out.curX = true ∧ isSignedUnit N out.curY = true ∧
      isSignedUnit N out.midpoint = true ∧
      out.curY ≠ wordEval N (t + 1) out.curX ∧
      (wordFold N (out.curX, out.curY) out.midpoint out.challenge).2 =
        wordEval N t (wordFold N (out.curX, out.curY) out.midpoint out.challenge).1 ∧
      out.round < rounds n ∧
      queries[j.val]? = some (encVdfChallengeQuery
        ⟨N, out.round, out.curX, out.curY, out.midpoint⟩) ∧
      out.challenge = ofBits (List.ofFn (h j)) := by
  rw [OracleComp.runWithAnswers_map] at hout
  generalize hcore : OracleComp.runWithAnswers default
    (vdfCoreProgram machine rounds challengeBits n N tape) (List.ofFn h) = core at hout
  obtain ⟨⟨⟨outBits, ok⟩, tab₂⟩, qs⟩ := core
  obtain ⟨hpair, rfl⟩ := Prod.mk.inj hout
  cases ok with
  | false => simp [vdfTypedFinishPair, vdfFinishPass, vdfFinishFrom] at hpair
  | true =>
    have hne : (vdfOutputDecoder.decode outBits).2.1 ≠
        wordEval N (rounds n) (vdfOutputDecoder.decode outBits).1 := fun h => by
      simp [vdfTypedFinishPair, vdfFinishPass, vdfFinishFrom, h] at hpair
    obtain ⟨hinv₂, hver, e, he_find, hch_eq, hfin⟩ :=
      vdfCoreProgram_win_spec machine rounds challengeBits n N tape h hcore hne
    rw [hfin, Prod.mk.injEq, Option.some.injEq] at hpair
    obtain ⟨hidx, hout_eq⟩ := hpair
    obtain ⟨-, hlt_w, -, hx, hy, hμ, hneq, hok⟩ := findDishonestRound_spec hver hne
    have he_q := List.find?_some he_find
    rw [beq_iff_eq] at he_q
    obtain ⟨-, hq_get, ha_get, -⟩ := hinv₂.2 e (List.mem_of_find?_eq_some he_find)
    rw [← hout_eq]
    dsimp only
    refine ⟨hx, hy, hμ, ?_, ?_, hlt_w, ?_, ?_⟩
    · rw [← Nat.sub_sub]
      exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt_w)).symm ▸ hneq
    · rwa [← hch_eq]
    · rwa [← hidx, ← he_q]
    · simp [ha_get, hidx, List.getD_eq_getElem?_getD, j.isLt]

private theorem isSignedLowOrderSolution_of_mem_support_fork (B : ℕ)
    {j : Fin (B + rounds n + 1)} {pos₁ pos₂ : Option ℕ} {out₁ out₂ : VdfForkPassOut}
    {qs₁ qs₂ : List (List Bool)}
    (hmem : some (j, ((pos₁, out₁), qs₁), ((pos₂, out₂), qs₂)) ∈
      (Probability.Forking.fork (PMF.uniformOfFintype (BitString B))
        (OracleComp.forkingAlgorithm (default : BitString (challengeBits n)) (B + rounds n + 1)
          fun tape => vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape))).support) :
    isSignedLowOrderSolution N (vdfForkExtract n N rounds out₁ out₂) = true := by
  obtain ⟨tape, -, h, h', -, hne, hout₁, hout₂, rfl, rfl, -, query, hq₁, hq₂⟩ :=
    OracleComp.mem_support_fork hmem
  have htag1 := tag_eq_succ_of_runWithAnswers machine rounds challengeBits n N _ _ hout₁.symm
  have htag2 := tag_eq_succ_of_runWithAnswers machine rounds challengeBits n N _ _ hout₂.symm
  obtain ⟨hx₁, hy₁, hμ₁, hne₁, hok₁, -, hq₁', hc₁⟩ := forkPassOut_witness_of_runWithAnswers machine
    rounds challengeBits n N (List.ofFn tape) h hout₁.symm
  obtain ⟨-, -, -, -, hok₂, -, hq₂', hc₂⟩ := forkPassOut_witness_of_runWithAnswers machine
    rounds challengeBits n N (List.ofFn tape) h' hout₂.symm
  obtain ⟨-, hrnd_eq, hx_eq, hy_eq, hμ_eq⟩ := VdfChallengeQuery.mk.inj
    (encVdfChallengeQuery.injective
      ((Option.some.inj (hq₁.symm.trans hq₁')).symm.trans (Option.some.inj (hq₂.symm.trans hq₂'))))
  have hchal_ne : out₁.challenge ≠ out₂.challenge := fun heq => hne <| funext fun i =>
    congrFun (List.ofFn_injective (Turing.MultiTapeTM.ofBits_injective_of_length_eq (by simp)
      (hc₁.symm.trans (heq.trans hc₂)))) i
  simpa [vdfForkExtract, htag1, htag2, hchal_ne] using
    isSignedLowOrderSolution_of_fork hx₁ hy₁ hμ₁ hne₁ hchal_ne hok₁
      (by rwa [hrnd_eq, hx_eq, hy_eq, hμ_eq])

private theorem pass_eval_eq_runWithAnswers_ofFn (B : ℕ) (tape : BitString B)
    (h : Fin (B + rounds n + 1) → BitString (challengeBits n)) :
    ProbComp.eval (pietrzakFSNativePass machine rounds challengeBits
        ⟨n, N, List.ofFn tape, (List.ofFn h).map List.ofFn⟩) =
      PMF.pure (OracleComp.runWithAnswers (default : BitString (challengeBits n))
        (vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape)) (List.ofFn h)).1.2 := by
  have hle := (isQueryBounded_vdfCoreProgram machine rounds challengeBits n N
    (List.ofFn tape)).length_runWithAnswers_le default (List.ofFn h)
  have heval := eval_vdfForkStep_eq_runWithAnswers (List.ofFn h)
    (vdfCombinedPure machine rounds challengeBits n N (List.ofFn tape)) [] []
    ⟨rfl, fun _ hm => by simp at hm⟩
    (by simp only [vdfCoreProgram, List.length_nil, List.drop_zero, Nat.zero_add,
          List.length_ofFn] at hle ⊢
        omega)
  simp only [List.length_nil, List.drop_zero] at heval
  simp only [pietrzakFSNativePass, vdfRunCombined, ← liftWordQuery_vdfCombinedPure, pmf_norm,
    heval, vdfTypedProgram, OracleComp.runWithAnswers_map]
  rfl

private theorem fork_le_pietrzakFSForkingAdversary (c d : ℕ) :
    let B := c * ((encProd encUnary encNat (n, N)).length + 1) ^ d
    let q := B + rounds n + 1
    ((Probability.Forking.fork (PMF.uniformOfFintype (BitString B))
      (OracleComp.forkingAlgorithm (default : BitString (challengeBits n)) q
        fun tape => vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape))).map
      Option.isSome) true ≤
      ((ProbComp.eval (pietrzakFSForkingAdversary machine c d rounds challengeBits n N)).map
        (isSignedLowOrderSolution N)) true := by
  intro B q
  set prog := fun tape : BitString B =>
    vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape)
  set alg := OracleComp.forkingAlgorithm (default : BitString (challengeBits n)) q prog
  simp only [pietrzakFSForkingAdversary, BitString.eval_sampleList, BitString.uniformList,
    ProbComp.eval_replicate_sampleList, Probability.Forking.fork, Probability.Forking.onTapes,
    pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun tape htape =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun h hh =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun h' hh' => ?_
  rw [pass_eval_eq_runWithAnswers_ofFn, PMF.pure_bind]
  cases hvis₁ : (alg tape h).1 with
  | none => simp
  | some j =>
    generalize hrun₁ : OracleComp.runWithAnswers (default : BitString (challengeBits n))
      (prog tape) (List.ofFn h) = r₁
    have hpos₁ : r₁.1.1 = some j.val :=
      (OracleComp.validIndex_eq_some (by
        simpa only [alg, OracleComp.forkingAlgorithm, hrun₁] using hvis₁)).1
    have htag₁ := tag_eq_succ_of_runWithAnswers machine rounds challengeBits n N (List.ofFn tape)
      (List.ofFn h) (hrun₁.trans (Prod.ext (Prod.ext hpos₁ rfl) rfl))
    have hspliced : ((List.ofFn h).map List.ofFn).take (r₁.1.2.tag - 1) ++
        ((List.ofFn h').map List.ofFn).drop (r₁.1.2.tag - 1) =
        (List.ofFn (Probability.Forking.splice j h h')).map List.ofFn := by
      rw [htag₁, Nat.add_sub_cancel, ← List.map_take, ← List.map_drop, ← List.map_append,
        ← Probability.Forking.ofFn_splice]
    rw [hspliced, pass_eval_eq_runWithAnswers_ofFn, PMF.pure_bind]
    by_cases hwin : (alg tape (Probability.Forking.splice j h h')).1 = some j ∧ h j ≠ h' j
    · have hmem : some (j, r₁, OracleComp.runWithAnswers (default : BitString (challengeBits n))
            (prog tape) (List.ofFn (Probability.Forking.splice j h h'))) ∈
          (Probability.Forking.fork (PMF.uniformOfFintype (BitString B)) alg).support := by
        simp only [Probability.Forking.fork, Probability.Forking.onTapes, pmf_norm,
          PMF.support_bind, Set.mem_iUnion, PMF.mem_support_pure_iff]
        refine ⟨tape, htape, h, hh, h', hh', ?_⟩
        simp only [hvis₁, eq_true hwin, ↓reduceIte]
        simp only [alg, OracleComp.forkingAlgorithm, hrun₁]
      have hsol :=
        isSignedLowOrderSolution_of_mem_support_fork machine rounds challengeBits n N B hmem
      simp only [eq_true hwin, ↓reduceIte, Option.isSome_some, prog] at hsol ⊢
      rw [hsol]
    · simp only [hwin, ↓reduceIte, Option.isSome_none, PMF.pure_apply, Bool.true_eq_false, zero_le]

private theorem pietrzakFSGame_perN_le (A : PietrzakFSAdversary) (c d : ℕ)
    (hrep : ProbOracleComp.runWith (wordHashHandler (challengeBits n))
        ((encProd encNat (encProd encNat encVdfProof)) <$> A n N) [] =
      (BitString.uniformList (c * ((encProd encUnary encNat (n, N)).length + 1) ^ d)).bind
        fun coins =>
          ProbOracleComp.runWith (wordHashHandler (challengeBits n))
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encNat (n, N))) [])
    {Q : ℕ} (hqQ : c * ((encProd encUnary encNat (n, N)).length + 1) ^ d + rounds n + 1 ≤ Q) :
    (((ProbOracleComp.runWith (wordHashHandler (challengeBits n)) (A n N) []).bind
      fun ((x, y, prf), cache) =>
        (ProbOracleComp.runWith (wordHashHandler (challengeBits n))
          (wordFSVerify (challengeBits n) (rounds n) ⟨N, x, y⟩ prf) cache).bind
          fun (acc, _) => PMF.pure (acc && decide (y ≠ wordEval N (rounds n) x))) true).toReal ≤
      (Q : ℝ) * ((1 : ℝ) / 2 ^ challengeBits n) +
        √((Q : ℝ) * (((ProbComp.eval (pietrzakFSForkingAdversary machine c d rounds
          challengeBits n N)).map (isSignedLowOrderSolution N)) true).toReal) := by
  let B := c * ((encProd encUnary encNat (n, N)).length + 1) ^ d
  have hqQ_real : ((B + rounds n + 1 : ℕ) : ℝ) ≤ Q := Nat.cast_le.mpr hqQ
  have hfr := OracleComp.toReal_le_add_sqrt_fork_of_le (PMF.uniformOfFintype (BitString B))
    (fun tape => vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape))
    (default : BitString (challengeBits n))
    (fun tape => by
      simpa [B, List.length_ofFn] using
        isQueryBounded_vdfTypedProgram machine rounds challengeBits n N (List.ofFn tape))
    ENNReal.zero_ne_top
    ((pietrzakFSGame_at_modulus_le_validIndex machine rounds challengeBits n N A c d
      hrep).trans le_self_add)
    (fork_le_pietrzakFSForkingAdversary machine rounds challengeBits n N c d)
    (PMF.apply_ne_top _ true)
  simp only [ENNReal.toReal_zero, add_zero, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hfr
  refine hfr.trans (add_le_add ?_ (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right hqQ_real ENNReal.toReal_nonneg)))
  rw [div_eq_mul_inv, one_div]
  exact mul_le_mul_of_nonneg_right hqQ_real (by positivity)

end Reduction

/-- **Concrete Fiat–Shamir forking bound**: for any saved-coin realization `(machine, c, d)` of
adversary `A` and any uniform per-modulus query bound `Q` at security parameter `n`, the
winning probability of `A` in `pietrzakFSGame` is bounded by `Q / 2 ^ challengeBits n` plus
`√(Q · Pr[signedLowOrderGame setup (pietrzakFSForkingAdversary machine c d rounds
challengeBits) n])`. -/
theorem pietrzakFSGame_succProbability_le {kTM : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM kTM Bool Control Unit)
    (setup : ℕ → PMF ℕ) (rounds challengeBits : ℕ → ℕ) (A : PietrzakFSAdversary) (c d : ℕ)
    (hrep : ∀ n N s, ProbOracleComp.runWith (wordHashHandler (challengeBits n))
        ((encProd encNat (encProd encNat encVdfProof)) <$> A n N) s =
      (BitString.uniformList (c * ((encProd encUnary encNat (n, N)).length + 1) ^ d)).bind
        fun coins =>
          ProbOracleComp.runWith (wordHashHandler (challengeBits n))
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encNat (n, N))) s)
    (Q : ℕ) (n : ℕ)
    (hQ : ∀ N ∈ (setup n).support,
      c * ((encProd encUnary encNat (n, N)).length + 1) ^ d + rounds n + 1 ≤ Q) :
    Game.succProbability (pietrzakFSGame setup rounds challengeBits A n) ≤
      (Q : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ challengeBits n) +
        NNReal.sqrt ((Q : ℝ≥0) * Game.succProbability (signedLowOrderGame setup
          (pietrzakFSForkingAdversary machine c d rounds challengeBits) n)) := by
  rw [← NNReal.coe_le_coe]
  push_cast [Real.coe_sqrt]
  simp only [pietrzakFSGame, signedLowOrderGame, pmf_norm]
  rw [Probability.PMF.bind_apply_toReal_tsum, Probability.PMF.bind_apply_toReal_tsum]
  refine le_trans ?_ (add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (Probability.PMF.tsum_mul_sqrt_le_sqrt_tsum (setup n) 1 (fun _ => ENNReal.toReal_nonneg)
      fun _ => Probability.PMF.toReal_apply_le_one _ _)
    (Real.sqrt_nonneg _)).trans_eq (Real.sqrt_mul (Nat.cast_nonneg _) _).symm))
  exact Probability.PMF.tsum_toReal_mul_le_affine_of_support (setup n)
    (Probability.PMF.summable_toReal_mul_of_abs_le _ _ (C := 1) fun _ _ => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact Probability.PMF.toReal_apply_le_one _ _)
    (Probability.PMF.summable_toReal_mul_of_abs_le _ _ (C := 1) fun _ _ => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (Probability.PMF.toReal_apply_le_one _ _))
    fun N hN => by
      simpa only [← PMF.bind_pure_comp, Function.comp_def, Real.sqrt_mul (Nat.cast_nonneg _)] using
        pietrzakFSGame_perN_le machine rounds challengeBits n N A c d (hrep n N []) (hQ N hN)

end Cslib.Crypto.PietrzakVDF
