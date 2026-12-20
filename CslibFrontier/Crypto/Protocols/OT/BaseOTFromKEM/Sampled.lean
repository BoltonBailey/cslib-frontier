/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Crypto.Protocols.OT.BaseOT.Sampled
public import CslibFrontier.Crypto.Protocols.OT.BaseOTFromKEM.Uniform
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Game.HybridInterval
import CslibFrontier.Crypto.Game.PiHybrid
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Sampled-Input `ExecBaseOTFamily` Instantiation from an Oblivious-Key KEM

Packages the uniform oblivious-key KEM Base-OT construction from
`CslibFrontier/Crypto/Protocols/OT/BaseOTFromKEM/Uniform.lean` into a growing-batch
`ExecBaseOTFamily` over any bit-string-equivalent message family
`Msg n ≃ BitString (F.msgLen n)` and batch size `d : ℕ → ℕ`, certifies its uniform strict-PPT
execution and simulator implementations, and discharges both PPT-sampled-input security notions
(`BaseOTFamily.SampledOTSenderInd` and `BaseOTFamily.SampledOTRecvInd` from
`CslibFrontier/Crypto/Protocols/OT/BaseOT/Sampled.lean`) directly from
`ObliviousKEMFamily.ObliviousPkInd`, `ObliviousKEMFamily.ObliviousEncapsInd`, and
`Negligible F.failProb`.

## Main definitions

* `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.IsEfficient`: uniform strict-PPT efficiency bundle
  for an `ObliviousKEMFamily` (`seedLen`, `msgLen`, `keyGen`, `encaps`, `decaps`, `obliviousPk`).
* `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.wordExecBaseOT`: word-level `List.mapM` execution
  program realizing `(F.at n).toTwoMsgBaseOTScheme (d n)`.
* `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.toExecBaseOTFamily` (with `@[simp]` projections
  `toExecBaseOTFamily_d` and `toExecBaseOTFamily_failProb`): lifts an `ObliviousKEMFamily` and
  batch size `d : ℕ → ℕ` to an `ExecBaseOTFamily` over any message family
  `Msg n ≃ BitString (F.msgLen n)` with word-encoded transcripts and `wordExecBaseOT`.
* `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.sampledSenderHybridDist`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.sampledRecvHybridDist`: uniform randomized-index
  hybrid reductions for PPT-sampled Base-OT inputs invoking `ObliviousKEM.senderHybridDist` and
  `ObliviousKEM.recvHybridDist`.

## Main results

* `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.isEfficient_toExecBaseOTFamily`: uniform
  strict-PPT efficiency certificate for `ObliviousKEMFamily.toExecBaseOTFamily`.
* `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.isPPT_sampledSenderHybridDist`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.isPPTOn_sampledRecvHybridDist`: uniform strict-PPT
  certificates for both sampled-input randomized-index hybrid reductions.
* `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.sampledOTSender_advantage_interval_le`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.sampledOTRecv_advantage_interval_le`: concrete
  randomized-index hybrid bounds carrying the `(2 ^ n)⁻¹` rejection-sampling term.
* `ObliviousKEMFamily.sampledOTSenderInd_toExecBaseOTFamily_of_obliviousPkInd`,
  `ObliviousKEMFamily.sampledOTRecvInd_toExecBaseOTFamily_of_obliviousEncapsInd`:
  discharge of `BaseOTFamily.SampledOTSenderInd` and `BaseOTFamily.SampledOTRecvInd` from
  `ObliviousKEMFamily.ObliviousPkInd` and `ObliviousKEMFamily.ObliviousEncapsInd`.
-/

public section

namespace Cslib.Crypto.Protocols.OT

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ## 1. `ObliviousKEMFamily.IsEfficient` and `toExecBaseOTFamily` -/

section ToExecBaseOT

/-- Uniform strict-PPT efficiency bundle for an `ObliviousKEMFamily`: unary-polytime seed and
message bit-lengths, strict-PPT `keyGen` and `encaps`, and polynomial-time `decaps` and
`obliviousPk`. -/
structure ObliviousKEMFamily.IsEfficient (F : ObliviousKEMFamily) : Prop where
  /-- `seedLen` is unary-polytime computable. -/
  seedLen : ComputableInPolyTime F.seedLen encUnary encUnary
  /-- `msgLen` is unary-polytime computable. -/
  msgLen : ComputableInPolyTime F.msgLen encUnary encUnary
  /-- `keyGen` is uniform strict-PPT. -/
  keyGen : IsPPTOn encUnary (encProd encBits encBits) F.keyGen
  /-- `encaps` is uniform strict-PPT. -/
  encaps : IsPPT (encProd encBits encBits) F.encaps
  /-- `decaps` is polynomial-time computable. -/
  decaps : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => F.decaps n sk ct)
    (encKeyedInput encBits) (encSilentOption encBits)
  /-- `obliviousPk` is polynomial-time computable. -/
  obliviousPk : ComputableInPolyTime (fun p : ℕ × List Bool => F.obliviousPk p.1 p.2)
    (encProd encUnary encBits) encBits

private structure WordExecSlotResult where
  sk : List Bool
  fakeSeed : List Bool
  msg1Slot : WordPKPair
  msg2Slot : WordOTMsg2Slot
  chosenMsg : List Bool
  deriving DecidableEq

private enc_structure encWordExecSlotResult : WordExecSlotResult where
  sk : encBits, fakeSeed : encBits, msg1Slot : encWordPKPair, msg2Slot : encWordOTMsg2Slot,
  chosenMsg : encBits

private structure ExecLoopCtx where
  param : ℕ
  ws : List WordMsgPair
  choices : List Bool
  deriving DecidableEq

private enc_structure encExecLoopCtx : ExecLoopCtx where
  param : encUnary, ws : (encList encWordMsgPair), choices : encBits

private noncomputable def wordExecSlot (F : ObliviousKEMFamily) (n : ℕ)
    (pair : WordMsgPair) (b : Bool) : ProbComp WordExecSlotResult := do
  let (pk, sk) ← F.keyGen n
  let sFake ← BitString.sampleList (F.seedLen n)
  let fakePk := F.obliviousPk n sFake
  let pk0 := if b then fakePk else pk
  let pk1 := if b then pk else fakePk
  let (ct0, k0) ← F.encaps n pk0
  let (ct1, k1) ← F.encaps n pk1
  let pad0 := BitString.listXor (F.msgLen n) [pair.m0, k0]
  let pad1 := BitString.listXor (F.msgLen n) [pair.m1, k1]
  let chosenCt := if b then ct1 else ct0
  let chosenPad := if b then pad1 else pad0
  let decKey := (F.decaps n sk chosenCt).getD []
  let chosenMsg := BitString.listXor (F.msgLen n) [chosenPad, decKey]
  return ⟨sk, sFake, ⟨pk0, pk1⟩, ⟨ct0, pad0, ct1, pad1⟩, chosenMsg⟩

private def packWordExecResult (d : ℕ) (γ : List Bool) (slots : List WordExecSlotResult) :
    WordBaseOTExecResult :=
  let msg1 := slots.map (·.msg1Slot)
  let stR : WordKemOTReceiverState :=
    ⟨BitString.listRow d 0 γ, slots.map (·.sk), slots.map (·.fakeSeed)⟩
  let trR : TwoMsgBaseOTReceiverTranscript (List WordPKPair) WordKemOTReceiverState
      (List WordOTMsg2Slot) := ⟨stR, msg1, slots.map (·.msg2Slot)⟩
  ⟨encList encWordPKPair msg1, slots.map (·.chosenMsg), encWordBaseOTRecvTranscript trR⟩

/-- Word-level `List.mapM` execution program realizing `((F.at n).toTwoMsgBaseOTScheme (d n))`
with transcripts framed via `encList encWordPKPair` and `encWordBaseOTRecvTranscript`. -/
noncomputable def ObliviousKEMFamily.wordExecBaseOT (F : ObliviousKEMFamily) (d : ℕ → ℕ)
    (n : ℕ) (ws : List WordMsgPair) (γ : List Bool) : ProbComp WordBaseOTExecResult := do
  let slots ← (List.range (d n)).mapM fun i =>
    wordExecSlot F n (ws.getD i ⟨[], []⟩) (γ.getD i false)
  return packWordExecResult (d n) γ slots

private theorem add_ofList_getD_eq_sub_option_map {k : ℕ} (pad : BitString k)
    (opt : Option (List Bool)) :
    pad + BitString.ofList k (opt.getD []) = pad - (opt.map (BitString.ofList k)).getD 0 := by
  funext i
  cases opt with
  | none =>
    simp only [Option.getD_none, Option.map_none, Pi.add_apply, Pi.sub_apply, Pi.zero_apply,
      BitString.ofList, List.getD_nil]
    cases pad i <;> rfl
  | some w =>
    simp only [Option.getD_some, Option.map_some, Pi.add_apply, Pi.sub_apply]
    cases pad i <;> cases BitString.ofList k w i <;> rfl

private def encodeExecSlotPair (F : ObliviousKEMFamily) (n : ℕ)
    (m0 m1 : BitString (F.msgLen n)) (b : Bool)
    (s : List Bool × List Bool × BitString (F.seedLen n))
    (e : (List Bool × BitString (F.msgLen n)) × (List Bool × BitString (F.msgLen n))) :
    WordExecSlotResult :=
  let (pk, sk, sFake) := s
  let ((ct0, k0), (ct1, k1)) := e
  let pkPair : Bool → List Bool := fun b' => if b' = b then pk else (F.at n).obliviousPk sFake
  let msg2 : Bool → List Bool × BitString (F.msgLen n) :=
    fun b' => if b' then (ct1, m1 + k1) else (ct0, m0 + k0)
  let chosen := (msg2 b).2 - ((F.at n).decaps sk (msg2 b).1).getD 0
  ⟨sk, List.ofFn sFake, encodeWordPKPair pkPair, encodeWordOTMsg2Slot msg2, List.ofFn chosen⟩

private theorem eval_wordExecSlot_eq (F : ObliviousKEMFamily) (n : ℕ)
    (m0 m1 : BitString (F.msgLen n)) (b : Bool) :
    ProbComp.eval (wordExecSlot F n ⟨List.ofFn m0, List.ofFn m1⟩ b) =
      ProbComp.eval (do
        let (pk, sk) ← (F.at n).keyGen
        let sFake ← ProbComp.uniform (BitString (F.seedLen n))
        let pkPair : Bool → List Bool :=
          fun b' => if b' = b then pk else (F.at n).obliviousPk sFake
        let e0 ← (F.at n).encaps (pkPair false)
        let e1 ← (F.at n).encaps (pkPair true)
        return encodeExecSlotPair F n m0 m1 b (pk, sk, sFake) (e0, e1)) := by
  cases b <;>
    simp only [wordExecSlot, encodeExecSlotPair, ObliviousKEMFamily.at, encodeWordPKPair,
      encodeWordOTMsg2Slot, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, pmf_norm,
      BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform,
      BitString.listXor_pair, BitString.ofList_ofFn, add_ofList_getD_eq_sub_option_map]

private theorem eval_wordExecBaseOT_eq (F : ObliviousKEMFamily) (d : ℕ → ℕ)
    (n : ℕ) (m : Fin (d n) → Bool → BitString (F.msgLen n)) (γ : Fin (d n) → Bool) :
    ProbComp.eval (F.wordExecBaseOT d n
        (List.ofFn fun i => ⟨List.ofFn (m i false), List.ofFn (m i true)⟩)
        (List.ofFn γ)) =
      (ProbComp.eval (((F.at n).toTwoMsgBaseOTScheme (d n)).toBaseOTScheme.exec m γ)).map fun r =>
        ⟨encList encWordPKPair (List.ofFn fun i => encodeWordPKPair (r.senderTranscript i)),
          List.ofFn fun i => List.ofFn (r.chosen i),
          encWordBaseOTRecvTranscript (encodeWordRecvTranscript r.receiverTranscript)⟩ := by
  let p1 : Fin (d n) → ProbComp (List Bool × List Bool × BitString (F.seedLen n)) := fun _ => do
    let (pk, sk) ← (F.at n).keyGen
    let sFake ← ProbComp.uniform (BitString (F.seedLen n))
    return (pk, sk, sFake)
  let p2 : (i : Fin (d n)) → List Bool × List Bool × BitString (F.seedLen n) →
      ProbComp ((List Bool × BitString (F.msgLen n)) × (List Bool × BitString (F.msgLen n))) :=
    fun i s => do
      let (pk, _, sFake) := s
      let pkPair : Bool → List Bool := fun b => if b = γ i then pk else (F.at n).obliviousPk sFake
      let e0 ← (F.at n).encaps (pkPair false)
      let e1 ← (F.at n).encaps (pkPair true)
      return (e0, e1)
  let encSlot (i : Fin (d n)) := encodeExecSlotPair F n (m i false) (m i true) (γ i)
  have hslot (i : Fin (d n)) :
      ProbComp.eval (wordExecSlot F n
        ((List.ofFn fun j => ⟨List.ofFn (m j false), List.ofFn (m j true)⟩).getD i.val ⟨[], []⟩)
        ((List.ofFn γ).getD i.val false)) =
      (ProbComp.eval (do let s ← p1 i; let e ← p2 i s; return encSlot i s e)).map id := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
      Option.getD_some, PMF.map_id]
    simpa only [p1, p2, encSlot, pmf_norm] using
      eval_wordExecSlot_eq F n (m i false) (m i true) (γ i)
  have htwo :
      ProbComp.eval (OracleComp.pi fun i => do let s ← p1 i; let e ← p2 i s; return encSlot i s e) =
      ProbComp.eval (do
        let s ← OracleComp.pi p1
        let e ← OracleComp.pi fun i => p2 i (s i)
        return fun i => encSlot i (s i) (e i)) := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_pi_bind p1]
    refine congrArg _ (funext fun a => ?_)
    simpa only [PMF.map, Function.comp_def, bind_pure_comp, pmf_norm] using
      ProbComp.eval_pi_map (fun i => p2 i (a i)) (fun i b => encSlot i (a i) b)
  rw [ObliviousKEMFamily.wordExecBaseOT, ProbComp.eval_bind,
    Game.eval_mapM_range_eq_pi_map _ _ id hslot, htwo]
  simp only [TwoMsgBaseOTScheme.toBaseOTScheme, ObliviousKEM.toTwoMsgBaseOTScheme,
    packWordExecResult, encodeExecSlotPair, encodeWordRecvTranscript,
    encodeWordKemOTReceiverState, p1, p2, encSlot, BitString.listRow_zero, BitString.ofList_ofFn,
    List.map_ofFn, Function.comp_def, id_eq, Prod.mk.eta, pmf_norm]

private theorem eval_wordSimOTReceiver_ofFn (F : ObliviousKEMFamily) (d n : ℕ)
    (γ : Fin d → Bool) (chosen : Fin d → BitString (F.msgLen n)) :
    ProbComp.eval (F.wordSimOTReceiver n (List.ofFn γ)
        (List.ofFn fun i => List.ofFn (chosen i))) =
      (ProbComp.eval ((F.at n).simOTReceiver d γ chosen)).map encodeWordRecvTranscript := by
  have hcast : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (γ₁ : Fin d₁ → Bool) (γ₂ : Fin d₂ → Bool)
      (c₁ : Fin d₁ → BitString (F.msgLen n)) (c₂ : Fin d₂ → BitString (F.msgLen n)),
      (∀ i, γ₁ i = γ₂ (i.cast h)) → (∀ i, c₁ i = c₂ (i.cast h)) →
      (ProbComp.eval ((F.at n).simOTReceiver d₁ γ₁ c₁)).map encodeWordRecvTranscript =
        (ProbComp.eval ((F.at n).simOTReceiver d₂ γ₂ c₂)).map encodeWordRecvTranscript := by
    intro d₁ d₂ h; subst h; intro γ₁ γ₂ c₁ c₂ hγ hc
    have hγ' : γ₁ = γ₂ := funext hγ; have hc' : c₁ = c₂ := funext hc
    subst hγ' hc'; rfl
  rw [F.eval_wordSimOTReceiver_eq]
  refine hcast List.length_ofFn _ γ _ chosen
    (fun i => by simp only [Fin.getElem_fin, List.getElem_ofFn]; rfl) fun i => ?_
  have hi : i.val < d := by simpa only [List.length_ofFn] using i.isLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte,
    Option.getD_some, BitString.ofList_ofFn]
  rfl

/-- Lift an `ObliviousKEMFamily` and batch size `d : ℕ → ℕ` to an `ExecBaseOTFamily` over any
bit-string-equivalent message family `Msg n ≃ BitString (F.msgLen n)`. -/
@[expose] noncomputable def ObliviousKEMFamily.toExecBaseOTFamily (F : ObliviousKEMFamily)
    (d : ℕ → ℕ) (Msg : ℕ → Type)
    (msgEquiv : ∀ n, Msg n ≃ BitString (F.msgLen n)) :
    ExecBaseOTFamily Msg F.msgLen msgEquiv where
  d := d
  ot n :=
    { exec := fun m γ => do
        let res ← ((F.at n).toTwoMsgBaseOTScheme (d n)).toBaseOTScheme.exec
          (fun i b => msgEquiv n (m i b)) γ
        return ⟨encList encWordPKPair
            (List.ofFn fun i => encodeWordPKPair (res.senderTranscript i)),
          fun i => (msgEquiv n).symm (res.chosen i),
          encWordBaseOTRecvTranscript (encodeWordRecvTranscript res.receiverTranscript)⟩
      failProb := (d n : ℝ≥0) * F.failProb n
      correct := fun m γ => by
        have h := (((F.at n).toTwoMsgBaseOTScheme (d n)).toBaseOTScheme.correct
          (fun i b => msgEquiv n (m i b)) γ).map (fun v i => (msgEquiv n).symm (v i))
        simpa only [PMF.pure_map, Equiv.symm_apply_apply, TwoMsgBaseOTScheme.toBaseOTScheme,
          ObliviousKEM.toTwoMsgBaseOTScheme_failProb, ObliviousKEMFamily.at, pmf_norm,
          PMF.map, Function.comp_def] using h }
  simOTS n _ := do
    let msg1 ← (F.at n).simOTSender (d n)
    return encList encWordPKPair (List.ofFn fun i => encodeWordPKPair (msg1 i))
  simOTR n γ chosen := do
    let trR ← (F.at n).simOTReceiver (d n) γ (fun i => msgEquiv n (chosen i))
    return encWordBaseOTRecvTranscript (encodeWordRecvTranscript trR)
  wordSimOTS n _ := do
    let msg1 ← F.wordSimOTSender n (d n)
    return encList encWordPKPair msg1
  wordSimOTR n γ chosen := do
    let trR ← F.wordSimOTReceiver n γ chosen
    return encWordBaseOTRecvTranscript trR
  eval_wordSimOTS_eq n _ := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, F.eval_wordSimOTSender_eq, pmf_norm]
  eval_wordSimOTR_eq n γ chosen := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure,
      eval_wordSimOTReceiver_ofFn F (d n) n γ (fun i => msgEquiv n (chosen i)), pmf_norm]
  wordExec := F.wordExecBaseOT d
  eval_wordExec_eq n m γ := by
    simpa only [Equiv.apply_symm_apply, PMF.map, Function.comp_def, pmf_norm] using
      eval_wordExecBaseOT_eq F d n (fun i b => msgEquiv n (m i b)) γ

/-- Batch size of `ObliviousKEMFamily.toExecBaseOTFamily`. -/
@[simp] theorem ObliviousKEMFamily.toExecBaseOTFamily_d (F : ObliviousKEMFamily) (d : ℕ → ℕ)
    (Msg : ℕ → Type) (msgEquiv : ∀ n, Msg n ≃ BitString (F.msgLen n))
    (n : ℕ) :
    (F.toExecBaseOTFamily d Msg msgEquiv).d n = d n := rfl

/-- Failure-probability bound of `ObliviousKEMFamily.toExecBaseOTFamily`. -/
@[simp] theorem ObliviousKEMFamily.toExecBaseOTFamily_failProb (F : ObliviousKEMFamily)
    (d : ℕ → ℕ) (Msg : ℕ → Type)
    (msgEquiv : ∀ n, Msg n ≃ BitString (F.msgLen n)) (n : ℕ) :
    ((F.toExecBaseOTFamily d Msg msgEquiv).ot n).failProb = (d n : ℝ≥0) * F.failProb n := rfl

private theorem isPPTOn_wordExecSlot {α : Type} {encIn : α ↪ List Bool}
    {F : ObliviousKEMFamily} (hF : F.IsEfficient)
    {param : α → ℕ} {pair : α → WordMsgPair} {bit : α → Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hpair : ComputableInPolyTime pair encIn encWordMsgPair)
    (hbit : ComputableInPolyTime bit encIn encBool) :
    IsPPTOn encIn encWordExecSlotResult (fun a => wordExecSlot F (param a) (pair a) (bit a)) := by
  have _ := hF.seedLen; have _ := hF.msgLen; have _ := hF.keyGen
  have _ := hF.encaps.on; have _ := hF.decaps; have _ := hF.obliviousPk
  realize_ppt [wordExecSlot]

/-- Uniform strict-PPT efficiency certificate for `ObliviousKEMFamily.toExecBaseOTFamily`. -/
theorem ObliviousKEMFamily.isEfficient_toExecBaseOTFamily {F : ObliviousKEMFamily}
    (hF : F.IsEfficient) {d : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary encUnary)
    (Msg : ℕ → Type) (msgEquiv : ∀ n, Msg n ≃ BitString (F.msgLen n)) :
    (F.toExecBaseOTFamily d Msg msgEquiv).IsEfficient := by
  have _ := F.isPPTOn_wordSimOTSender hF.seedLen hF.obliviousPk
  have _ := F.isPPTOn_wordSimOTReceiver hF.seedLen hF.msgLen hF.keyGen hF.encaps hF.obliviousPk
  refine ⟨⟨hd, hF.msgLen, ?_, ?_⟩, ?_⟩
  · dsimp only [ObliviousKEMFamily.toExecBaseOTFamily]
    realize_ppt
  · dsimp only [ObliviousKEMFamily.toExecBaseOTFamily]
    realize_ppt
  · have hloop : IsPPTOn (encProd encExecLoopCtx encUnary) encWordExecSlotResult
        (fun p => wordExecSlot F p.1.param (p.1.ws.getD p.2 ⟨[], []⟩)
          (p.1.choices.getD p.2 false)) :=
      isPPTOn_wordExecSlot hF (by polytime) (by polytime) (by polytime)
    have hmapM : IsPPTOn encExecLoopCtx (encList encWordExecSlotResult)
        (fun ctx => (List.range (d ctx.param)).mapM fun i =>
          wordExecSlot F ctx.param (ctx.ws.getD i ⟨[], []⟩) (ctx.choices.getD i false)) :=
      hloop.mapMWith (by polytime)
    have hpack : ComputableInPolyTime
        (fun p : ExecLoopCtx × List WordExecSlotResult =>
          packWordExecResult (d p.1.param) p.1.choices p.2)
        (encProd encExecLoopCtx (encList encWordExecSlotResult)) encWordBaseOTExecResult := by
      realize_ppt [packWordExecResult]
    have hexec : IsPPTOn encExecLoopCtx encWordBaseOTExecResult
        (fun ctx => F.wordExecBaseOT d ctx.param ctx.ws ctx.choices) := by
      realize_ppt [ObliviousKEMFamily.wordExecBaseOT]
    have hpre : ComputableInPolyTime
        (fun ⟨n, ws, γ⟩ => ExecLoopCtx.mk n ws γ) encWordBaseOTExecInput encExecLoopCtx := by
      polytime
    exact (hexec.preprocess hpre).congr fun ⟨_, _, _⟩ => rfl

end ToExecBaseOT

/-! ## 2. Sampled-Input Randomized-Index Reductions and Strict-PPT Certificates -/

section SampledReductions

private noncomputable abbrev bitBaseOT (F : ObliviousKEMFamily) (d : ℕ → ℕ) :
    BaseOTFamily (fun n => BitString (F.msgLen n)) F.msgLen (fun _ => Equiv.refl _) :=
  (F.toExecBaseOTFamily d (fun n => BitString (F.msgLen n)) (fun _ => Equiv.refl _)).toBaseOTFamily

private def decodeBitPairs (F : ObliviousKEMFamily) (d : ℕ → ℕ) (n : ℕ)
    (ws : List WordMsgPair) : Fin (d n) → Bool → BitString (F.msgLen n) :=
  fun i b =>
    let pair := ws.getD i.val ⟨[], []⟩
    BitString.ofList (F.msgLen n) (if b then pair.m1 else pair.m0)

private noncomputable def senderChalToTyped (F : ObliviousKEMFamily) (d : ℕ → ℕ)
    (D : ℕ → WordSampledOTSenderChal → ProbComp Bool) (n : ℕ) (inp : WordSampledOTInput) :
    (Fin (d n) → Bool → List Bool) × (Fin (d n) → BitString (F.msgLen n)) → ProbComp Bool :=
  fun v =>
    D n ⟨inp.aux, (bitBaseOT F d).wordCanonPairs n inp.m, BitString.listRow (d n) 0 inp.choices,
      encList encWordPKPair (List.ofFn fun i => encodeWordPKPair (v.1 i)),
      List.ofFn fun i => List.ofFn (v.2 i)⟩

private noncomputable def recvChalToTyped (F : ObliviousKEMFamily) (d : ℕ → ℕ)
    (D : ℕ → WordSampledOTRecvChal → ProbComp Bool) (n : ℕ) (inp : WordSampledOTInput) :
    (Fin (d n) → BitString (F.msgLen n)) ×
      TwoMsgBaseOTReceiverTranscript (Fin (d n) → Bool → List Bool)
        (KemOTReceiverState (d n) (List Bool) (BitString (F.seedLen n)))
        (Fin (d n) → Bool → List Bool × BitString (F.msgLen n)) → ProbComp Bool :=
  fun v =>
    D n ⟨inp.aux, (bitBaseOT F d).wordCanonPairs n inp.m, BitString.listRow (d n) 0 inp.choices,
      List.ofFn fun i => List.ofFn (v.1 i),
      encWordBaseOTRecvTranscript (encodeWordRecvTranscript v.2)⟩

/-- Uniform randomized-index corrupted OT-Sender hybrid reduction for PPT-sampled Base-OT inputs:
draws `j? ← sampleUniformInterval (d n) n`, then `inp ← sample n`, and invokes
`(F.at n).senderHybridDist` at slot `j` (outputting `false` on sampler exhaustion). -/
noncomputable def ObliviousKEMFamily.sampledSenderHybridDist (F : ObliviousKEMFamily)
    (d : ℕ → ℕ) (sample : ℕ → ProbComp WordSampledOTInput)
    (D : ℕ → WordSampledOTSenderChal → ProbComp Bool) (n : ℕ) (pk : List Bool) :
    ProbComp Bool := do
  let j? ← ProbComp.sampleUniformInterval (d n) n
  match j? with
  | none => pure false
  | some j =>
    if hj : j < d n then
      let inp ← sample n
      (F.at n).senderHybridDist (decodeBitPairs F d n inp.m)
        (BitString.ofList (d n) inp.choices) (senderChalToTyped F d D n inp) ⟨j, hj⟩ pk
    else
      pure false

/-- Uniform randomized-index corrupted OT-Receiver hybrid reduction for PPT-sampled Base-OT inputs:
draws `j? ← sampleUniformInterval (d n) n`, then `inp ← sample n`, and invokes
`(F.at n).recvHybridDist` at slot `j` (outputting `false` on sampler exhaustion). -/
noncomputable def ObliviousKEMFamily.sampledRecvHybridDist (F : ObliviousKEMFamily)
    (d : ℕ → ℕ) (sample : ℕ → ProbComp WordSampledOTInput)
    (D : ℕ → WordSampledOTRecvChal → ProbComp Bool) (n : ℕ)
    (chal : ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool)) : ProbComp Bool := do
  let j? ← ProbComp.sampleUniformInterval (d n) n
  match j? with
  | none => pure false
  | some j =>
    if hj : j < d n then
      let inp ← sample n
      (F.at n).recvHybridDist (decodeBitPairs F d n inp.m)
        (BitString.ofList (d n) inp.choices) (recvChalToTyped F d D n inp) ⟨j, hj⟩
        ⟨BitString.ofList (F.seedLen n) chal.seed, chal.ct,
          BitString.ofList (F.msgLen n) chal.key⟩
    else
      pure false

private structure SenderRedLoopCtx where
  param : ℕ
  pk : List Bool
  slot : ℕ
  inp : WordSampledOTInput
  deriving DecidableEq

private enc_structure encSenderRedLoopCtx : SenderRedLoopCtx where
  param : encUnary, pk : encBits, slot : encUnary, inp : encWordSampledOTInput

private structure RecvRedLoopCtx where
  param : ℕ
  chal : ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool)
  slot : ℕ
  inp : WordSampledOTInput
  deriving DecidableEq

private enc_structure encRecvRedLoopCtx : RecvRedLoopCtx where
  param : encUnary, chal : encWordObliviousEncapsChallenge, slot : encUnary,
  inp : encWordSampledOTInput

private def wordChosenMsgs (F : ObliviousKEMFamily) (d : ℕ → ℕ) (n : ℕ)
    (inp : WordSampledOTInput) : List (List Bool) :=
  (List.range (d n)).map fun i =>
    let pair := inp.m.getD i ⟨[], []⟩
    BitString.listRow (F.msgLen n) 0 (if inp.choices.getD i false then pair.m1 else pair.m0)

private noncomputable def sampledSenderWordRed (F : ObliviousKEMFamily) (d : ℕ → ℕ)
    (sample : ℕ → ProbComp WordSampledOTInput)
    (D : ℕ → WordSampledOTSenderChal → ProbComp Bool) (n : ℕ) (pk : List Bool) :
    ProbComp Bool := do
  let j? ← ProbComp.sampleUniformInterval (d n) n
  match j? with
  | none => pure false
  | some j =>
    if j < d n then
      let inp ← sample n
      let slots ← (List.range (d n)).mapM fun i =>
        if i < j then wordSenderSlotSim F n
        else if i = j then wordSenderSlotChallenge F n (inp.choices.getD i false) pk
        else wordSenderSlotReal F n (inp.choices.getD i false)
      D n ⟨inp.aux, (bitBaseOT F d).wordCanonPairs n inp.m, BitString.listRow (d n) 0 inp.choices,
        encList encWordPKPair slots, wordChosenMsgs F d n inp⟩
    else
      pure false

private noncomputable def sampledRecvWordRed (F : ObliviousKEMFamily) (d : ℕ → ℕ)
    (sample : ℕ → ProbComp WordSampledOTInput)
    (D : ℕ → WordSampledOTRecvChal → ProbComp Bool) (n : ℕ)
    (chal : ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool)) : ProbComp Bool := do
  let j? ← ProbComp.sampleUniformInterval (d n) n
  match j? with
  | none => pure false
  | some j =>
    if j < d n then
      let inp ← sample n
      let slots ← (List.range (d n)).mapM fun i =>
        let pair := inp.m.getD i ⟨[], []⟩
        let bi := inp.choices.getD i false
        if i < j then wordRecvSlotSim F n bi (if bi then pair.m1 else pair.m0)
        else if i = j then wordRecvSlotChallenge F n pair bi chal
        else wordRecvSlotReal F n pair bi
      D n ⟨inp.aux, (bitBaseOT F d).wordCanonPairs n inp.m, BitString.listRow (d n) 0 inp.choices,
        wordChosenMsgs F d n inp,
        encWordBaseOTRecvTranscript
          (packWordRecvTranscript (BitString.listRow (d n) 0 inp.choices) slots)⟩
    else
      pure false

private theorem wordChosenMsgs_eq_ofFn (F : ObliviousKEMFamily) (d : ℕ → ℕ) (n : ℕ)
    (inp : WordSampledOTInput) :
    wordChosenMsgs F d n inp =
      List.ofFn fun i : Fin (d n) =>
        List.ofFn (decodeBitPairs F d n inp.m i (BitString.ofList (d n) inp.choices i)) :=
  by
    apply List.ext_getElem (by simp [wordChosenMsgs])
    intro i hi _
    simp only [wordChosenMsgs, List.length_map, List.length_range] at hi
    simp [wordChosenMsgs, decodeBitPairs, BitString.ofList, BitString.listRow_zero]

private theorem eval_sampledSenderWordRed_eq (F : ObliviousKEMFamily) (d : ℕ → ℕ)
    (sample : ℕ → ProbComp WordSampledOTInput)
    (D : ℕ → WordSampledOTSenderChal → ProbComp Bool) (n : ℕ) (pk : List Bool) :
    ProbComp.eval (sampledSenderWordRed F d sample D n pk) =
      ProbComp.eval (F.sampledSenderHybridDist d sample D n pk) := by
  simp only [sampledSenderWordRed, ObliviousKEMFamily.sampledSenderHybridDist, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun j? => ?_)
  rcases j? with _ | j
  · rfl
  · by_cases hj : j < d n
    · simp only [hj, ↓reduceDIte, ↓reduceIte, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun inp => ?_)
      rw [(F.at n).eval_senderHybridDist_eq_update, ProbComp.eval_bind,
        Game.eval_mapM_range_hybrid_eq_pi_update hj
          (hSim := fun _ _ => eval_wordSenderSlotSim_eq F n)
          (hChal := eval_wordSenderSlotChallenge_eq F n _ pk)
          (hReal := fun i _ => eval_wordSenderSlotReal_eq F n _),
        PMF.bind_map, wordChosenMsgs_eq_ofFn]
      rfl
    · simp [hj]

private theorem eval_sampledRecvWordRed_eq (F : ObliviousKEMFamily) (d : ℕ → ℕ)
    (sample : ℕ → ProbComp WordSampledOTInput)
    (D : ℕ → WordSampledOTRecvChal → ProbComp Bool) (n : ℕ)
    (chal : ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool)) :
    ProbComp.eval (sampledRecvWordRed F d sample D n chal) =
      ProbComp.eval (F.sampledRecvHybridDist d sample D n chal) := by
  simp only [sampledRecvWordRed, ObliviousKEMFamily.sampledRecvHybridDist, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun j? => ?_)
  rcases j? with _ | j
  · rfl
  · by_cases hj : j < d n
    · simp only [hj, ↓reduceDIte, ↓reduceIte, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun inp => ?_)
      rw [(F.at n).eval_recvHybridDist_eq_update, ProbComp.eval_bind,
        Game.eval_mapM_range_hybrid_eq_pi_update hj
          (hSim := fun i _ => eval_wordRecvSlotSim_eq F n _ _)
          (hChal := eval_wordRecvSlotChallenge_eq F n _ _ chal)
          (hReal := fun i _ => eval_wordRecvSlotReal_eq F n _ _),
        PMF.bind_map, wordChosenMsgs_eq_ofFn]
      refine congrArg (PMF.bind _) (funext fun slots => ?_)
      simp only [Function.comp_def, recvChalToTyped, packWordRecvTranscript,
        encodeWordRecvTranscript, encodeWordKemOTReceiverState, ObliviousKEM.packRecvView,
        encodeRecvSlot, BitString.listRow_zero, List.map_ofFn]
    · simp [hj]

private theorem poly_sampledCanonAndChosen {α : Type} {encIn : α ↪ List Bool}
    {F : ObliviousKEMFamily} (hF : F.IsEfficient) {d : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    {param : α → ℕ} {inp : α → WordSampledOTInput}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hinp : ComputableInPolyTime inp encIn encWordSampledOTInput) :
    ComputableInPolyTime (fun a => (bitBaseOT F d).wordCanonPairs (param a) (inp a).m)
      encIn (encList encWordMsgPair) ∧
    ComputableInPolyTime (fun a => wordChosenMsgs F d (param a) (inp a))
      encIn (encList encBits) := by
  have hbase := (F.isEfficient_toExecBaseOTFamily hF hd
    (fun n => BitString (F.msgLen n)) (fun _ => Equiv.refl _)).toBase
  have _ := hF.msgLen
  have hstep : ComputableInPolyTime (fun p : α × ℕ =>
      let pair := (inp p.1).m.getD p.2 ⟨[], []⟩
      BitString.listRow (F.msgLen (param p.1)) 0
        (if (inp p.1).choices.getD p.2 false then pair.m1 else pair.m0))
      (encProd encIn encUnary) encBits := by polytime
  exact ⟨BaseOTFamily.poly_wordCanonPairs hbase hparam (by polytime),
    ComputableInPolyTime.mapWithInput (by polytime) hstep⟩

private theorem isPPTOn_sampledSlotRed {Outer Ctx Slot Chal : Type}
    {encOut : Outer ↪ List Bool} {encCtx : Ctx ↪ List Bool}
    {encSlot : Slot ↪ List Bool} {encChal : Chal ↪ List Bool}
    {d : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary encUnary)
    {outParam : Outer → ℕ} (houtParam : ComputableInPolyTime outParam encOut encUnary)
    {mkCtx : Outer × WordSampledOTInput → Ctx}
    (hmkCtx : ComputableInPolyTime mkCtx (encProd encOut encWordSampledOTInput) encCtx)
    {ctxParam : Ctx → ℕ} (hctxParam : ComputableInPolyTime ctxParam encCtx encUnary)
    (hparamEq : ∀ q inp, ctxParam (mkCtx (q, inp)) = outParam q)
    {sample : ℕ → ProbComp WordSampledOTInput}
    (hsample : IsPPTOn encUnary encWordSampledOTInput sample)
    {slotFn : Ctx → ℕ → ProbComp Slot}
    (hslot : IsPPTOn (encProd encCtx encUnary) encSlot fun p => slotFn p.1 p.2)
    {mkChal : Ctx × List Slot → Chal}
    (hmk : ComputableInPolyTime mkChal (encProd encCtx (encList encSlot)) encChal)
    {D : ℕ → Chal → ProbComp Bool}
    (hD : IsPPTOn (encProd encUnary encChal) encBool fun p => D p.1 p.2) :
    IsPPTOn encOut encBool (fun q => do
      let inp ← sample (outParam q)
      let slots ← (List.range (d (outParam q))).mapM fun i => slotFn (mkCtx (q, inp)) i
      D (outParam q) (mkChal (mkCtx (q, inp), slots))) := by
  have hmapM : IsPPTOn encCtx (encList encSlot)
      (fun ctx => (List.range (d (ctxParam ctx))).mapM (slotFn ctx)) :=
    hslot.mapMWith (by polytime)
  have hpre : ComputableInPolyTime (fun p : Ctx × List Slot => (ctxParam p.1, mkChal p))
      (encProd encCtx (encList encSlot)) (encProd encUnary encChal) := by polytime
  refine ((hsample.preprocess houtParam).bind_pair
    ((hmapM.bind_pair (hD.preprocess hpre)).preprocess hmkCtx)).congr fun q => ?_
  simp only [ProbComp.eval_bind, hparamEq]

/-- Uniform strict-PPT certificate for `ObliviousKEMFamily.sampledSenderHybridDist`. -/
theorem ObliviousKEMFamily.isPPT_sampledSenderHybridDist {F : ObliviousKEMFamily}
    (hF : F.IsEfficient) {d : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary encUnary)
    {sample : ℕ → ProbComp WordSampledOTInput}
    {D : ℕ → WordSampledOTSenderChal → ProbComp Bool}
    (hsample : IsPPTOn encUnary encWordSampledOTInput sample)
    (hD : IsPPTOn encSampledOTSenderChalInput encBool fun p => D p.1 p.2) :
    IsPPT encBool (F.sampledSenderHybridDist d sample D) := by
  refine IsPPT.congr ?_ (eval_sampledSenderWordRed_eq F d sample D)
  let eL := encProd encSenderRedLoopCtx encUnary
  have hp : ComputableInPolyTime (fun p : SenderRedLoopCtx × ℕ => p.1.param) eL encUnary := by
    polytime
  have hbi : ComputableInPolyTime
      (fun p : SenderRedLoopCtx × ℕ => p.1.inp.choices.getD p.2 false) eL encBool := by polytime
  have _ := isPPTOn_wordSenderSlotSim hF.seedLen hF.obliviousPk hp
  have _ := isPPTOn_wordSenderSlotChallenge hF.seedLen hF.obliviousPk hp hbi
    (pk := fun p => p.1.pk) (by polytime)
  have _ := isPPTOn_wordSenderSlotReal hF.seedLen hF.keyGen hF.obliviousPk hp hbi
  have ⟨_, _⟩ := poly_sampledCanonAndChosen hF hd (α := SenderRedLoopCtx × List WordPKPair)
    (encIn := encProd encSenderRedLoopCtx (encList encWordPKPair))
    (param := fun p => p.1.param) (inp := fun p => p.1.inp) (by polytime) (by polytime)
  have _ := isPPTOn_sampledSlotRed (encOut := encProd (encProd encUnary encBits) encUnary)
    (encCtx := encSenderRedLoopCtx) (encSlot := encWordPKPair)
    (encChal := encWordSampledOTSenderChal) hd
    (outParam := fun p => p.1.1) (by polytime)
    (mkCtx := fun p => ⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩) (by polytime)
    (ctxParam := fun ctx => ctx.param) (by polytime) (fun _ _ => rfl) hsample
    (slotFn := fun ctx i =>
      if i < ctx.slot then wordSenderSlotSim F ctx.param
      else if i = ctx.slot then
        wordSenderSlotChallenge F ctx.param (ctx.inp.choices.getD i false) ctx.pk
      else wordSenderSlotReal F ctx.param (ctx.inp.choices.getD i false))
    (by realize_ppt)
    (mkChal := fun p => ⟨p.1.inp.aux, (bitBaseOT F d).wordCanonPairs p.1.param p.1.inp.m,
      BitString.listRow (d p.1.param) 0 p.1.inp.choices,
      encList encWordPKPair p.2, wordChosenMsgs F d p.1.param p.1.inp⟩)
    (by polytime) hD
  realize_ppt [sampledSenderWordRed]

/-- Uniform strict-PPT certificate for `ObliviousKEMFamily.sampledRecvHybridDist`. -/
theorem ObliviousKEMFamily.isPPTOn_sampledRecvHybridDist {F : ObliviousKEMFamily}
    (hF : F.IsEfficient) {d : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary encUnary)
    {sample : ℕ → ProbComp WordSampledOTInput}
    {D : ℕ → WordSampledOTRecvChal → ProbComp Bool}
    (hsample : IsPPTOn encUnary encWordSampledOTInput sample)
    (hD : IsPPTOn encSampledOTRecvChalInput encBool fun p => D p.1 p.2) :
    IsPPTOn encWordObliviousEncapsInput encBool fun p =>
      F.sampledRecvHybridDist d sample D p.1 p.2 := by
  refine IsPPTOn.congr ?_ (fun p => eval_sampledRecvWordRed_eq F d sample D p.1 p.2)
  let eL := encProd encRecvRedLoopCtx encUnary
  have hp : ComputableInPolyTime (fun p : RecvRedLoopCtx × ℕ => p.1.param) eL encUnary := by
    polytime
  have hpr : ComputableInPolyTime
      (fun p : RecvRedLoopCtx × ℕ => p.1.inp.m.getD p.2 ⟨[], []⟩) eL encWordMsgPair := by polytime
  have hbi : ComputableInPolyTime
      (fun p : RecvRedLoopCtx × ℕ => p.1.inp.choices.getD p.2 false) eL encBool := by polytime
  have hch : ComputableInPolyTime (fun p : RecvRedLoopCtx × ℕ =>
      if p.1.inp.choices.getD p.2 false then (p.1.inp.m.getD p.2 ⟨[], []⟩).m1
      else (p.1.inp.m.getD p.2 ⟨[], []⟩).m0) eL encBits := by polytime
  have _ := isPPTOn_wordRecvSlotSim hF.seedLen hF.msgLen hF.keyGen hF.encaps hF.obliviousPk
    hp hbi hch
  have _ := isPPTOn_wordRecvSlotChallenge hF.seedLen hF.msgLen hF.keyGen hF.encaps hF.obliviousPk
    hp hpr hbi (chal := fun p => p.1.chal) (by polytime)
  have _ := isPPTOn_wordRecvSlotReal hF.seedLen hF.msgLen hF.keyGen hF.encaps hF.obliviousPk
    hp hpr hbi
  let eC := encProd encRecvRedLoopCtx (encList encWordKemOTRecvSlot)
  have ⟨_, _⟩ := poly_sampledCanonAndChosen hF hd (encIn := eC)
    (param := fun p => p.1.param) (inp := fun p => p.1.inp) (by polytime) (by polytime)
  have _ := poly_packWordRecvTranscript (encIn := eC)
    (γ := fun p => BitString.listRow (d p.1.param) 0 p.1.inp.choices) (slots := fun p => p.2)
    (by polytime) (by polytime)
  have _ := isPPTOn_sampledSlotRed (encOut := encProd encWordObliviousEncapsInput encUnary)
    (encCtx := encRecvRedLoopCtx) (encSlot := encWordKemOTRecvSlot)
    (encChal := encWordSampledOTRecvChal) hd (outParam := fun p => p.1.1) (by polytime)
    (mkCtx := fun p => ⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩) (by polytime)
    (ctxParam := fun ctx => ctx.param) (by polytime) (fun _ _ => rfl) hsample
    (slotFn := fun ctx i =>
      let pair := ctx.inp.m.getD i ⟨[], []⟩
      let bi := ctx.inp.choices.getD i false
      if i < ctx.slot then wordRecvSlotSim F ctx.param bi (if bi then pair.m1 else pair.m0)
      else if i = ctx.slot then wordRecvSlotChallenge F ctx.param pair bi ctx.chal
      else wordRecvSlotReal F ctx.param pair bi) (by realize_ppt)
    (mkChal := fun p => ⟨p.1.inp.aux, (bitBaseOT F d).wordCanonPairs p.1.param p.1.inp.m,
      BitString.listRow (d p.1.param) 0 p.1.inp.choices, wordChosenMsgs F d p.1.param p.1.inp,
      encWordBaseOTRecvTranscript
        (packWordRecvTranscript (BitString.listRow (d p.1.param) 0 p.1.inp.choices) p.2)⟩)
    (by polytime) hD
  realize_ppt [sampledRecvWordRed]

end SampledReductions

/-! ## 3. Concrete Hybrid Bounds and Discharge of `SampledOT{Sender,Recv}Ind` -/

section SampledDischarge

private noncomputable def sampledSenderHybGame (F : ObliviousKEMFamily) (d : ℕ → ℕ)
    (sample : ℕ → ProbComp WordSampledOTInput)
    (D : ℕ → WordSampledOTSenderChal → ProbComp Bool) (n k : ℕ) : Game :=
  ProbComp.eval do
    let inp ← sample n
    let mBits := decodeBitPairs F d n inp.m
    let γBits := BitString.ofList (d n) inp.choices
    let msg1 ← OracleComp.pi (Game.hybridFamily
      (fun i => (F.at n).senderSlotReal (γBits i))
      (fun _ => (F.at n).senderSlotSim) k)
    senderChalToTyped F d D n inp (msg1, fun i => mBits i (γBits i))

private noncomputable def sampledRecvHybGame (F : ObliviousKEMFamily) (d : ℕ → ℕ)
    (sample : ℕ → ProbComp WordSampledOTInput)
    (D : ℕ → WordSampledOTRecvChal → ProbComp Bool) (n k : ℕ) : Game :=
  ProbComp.eval do
    let inp ← sample n
    let mBits := decodeBitPairs F d n inp.m
    let γBits := BitString.ofList (d n) inp.choices
    let slots ← OracleComp.pi (Game.hybridFamily
      (fun i => (F.at n).recvSlotReal (mBits i) (γBits i))
      (fun i => (F.at n).recvSlotSim (γBits i) (mBits i (γBits i))) k)
    recvChalToTyped F d D n inp (fun i => mBits i (γBits i), ObliviousKEM.packRecvView γBits slots)

private theorem sampled_replace_chosen_le {α : Type} (F : ObliviousKEMFamily) (d : ℕ → ℕ)
    (sample : ℕ → ProbComp WordSampledOTInput) (n : ℕ)
    (proj : (Fin (d n) → BitString (F.msgLen n)) →
      BaseOTResult (d n) (BitString (F.msgLen n)) (Fin (d n) → Bool → List Bool)
        (TwoMsgBaseOTReceiverTranscript (Fin (d n) → Bool → List Bool)
          (KemOTReceiverState (d n) (List Bool) (BitString (F.seedLen n)))
          (Fin (d n) → Bool → List Bool × BitString (F.msgLen n))) → α)
    (D' : WordSampledOTInput → α → ProbComp Bool) :
    Game.advantage
      ((ProbComp.eval (sample n)).bind fun inp =>
        ProbComp.eval (((F.at n).toTwoMsgBaseOTScheme (d n)).toBaseOTScheme.exec
          (decodeBitPairs F d n inp.m) (BitString.ofList (d n) inp.choices) >>= fun res =>
          D' inp (proj res.chosen res)))
      ((ProbComp.eval (sample n)).bind fun inp =>
        ProbComp.eval (((F.at n).toTwoMsgBaseOTScheme (d n)).toBaseOTScheme.exec
          (decodeBitPairs F d n inp.m) (BitString.ofList (d n) inp.choices) >>= fun res =>
          D' inp (proj (fun i => decodeBitPairs F d n inp.m i
            (BitString.ofList (d n) inp.choices i)) res))) ≤
      (d n : ℝ≥0) * F.failProb n :=
  Game.advantage_bind_le _ _ _ fun inp =>
    ((F.at n).toTwoMsgBaseOTScheme (d n)).toBaseOTScheme.advantage_replace_chosen_le
      (decodeBitPairs F d n inp.m) (BitString.ofList (d n) inp.choices) proj (D' inp)

private theorem sampledSender_hop0_le (F : ObliviousKEMFamily) (d : ℕ → ℕ)
    (Msg : ℕ → Type)
    (msgEquiv : ∀ n, Msg n ≃ BitString (F.msgLen n))
    (sample : ℕ → ProbComp WordSampledOTInput)
    (D : ℕ → WordSampledOTSenderChal → ProbComp Bool) (n : ℕ) :
    Game.advantage
        ((F.toExecBaseOTFamily d Msg msgEquiv).toBaseOTFamily.sampledOTSenderRealGame sample D n)
        (sampledSenderHybGame F d sample D n 0) ≤
      (d n : ℝ≥0) * F.failProb n := by
  convert sampled_replace_chosen_le F d sample n
    (fun c res => (res.senderTranscript, c)) (senderChalToTyped F d D n) using 2
  · simp only [BaseOTFamily.sampledOTSenderRealGame, ← BaseOTFamily.wordCanonPairs_eq,
      ← BitString.listRow_zero]
    simp only [ObliviousKEMFamily.toExecBaseOTFamily, BaseOTFamily.wordCanonPairs,
      BaseOTFamily.decodePairs, senderChalToTyped, Equiv.apply_symm_apply, pmf_norm]
    rfl
  · simp only [sampledSenderHybGame, Game.hybridFamily_zero, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun inp => ?_)
    rw [← (F.at n).eval_sender_real_view (decodeBitPairs F d n inp.m)
      (BitString.ofList (d n) inp.choices), PMF.bind_map]
    rfl

private theorem sampledRecv_hop0_le (F : ObliviousKEMFamily) (d : ℕ → ℕ)
    (Msg : ℕ → Type)
    (msgEquiv : ∀ n, Msg n ≃ BitString (F.msgLen n))
    (sample : ℕ → ProbComp WordSampledOTInput)
    (D : ℕ → WordSampledOTRecvChal → ProbComp Bool) (n : ℕ) :
    Game.advantage
        ((F.toExecBaseOTFamily d Msg msgEquiv).toBaseOTFamily.sampledOTRecvRealGame sample D n)
        (sampledRecvHybGame F d sample D n 0) ≤
      (d n : ℝ≥0) * F.failProb n := by
  convert sampled_replace_chosen_le F d sample n
    (fun c res => (c, res.receiverTranscript)) (recvChalToTyped F d D n) using 2
  · simp only [BaseOTFamily.sampledOTRecvRealGame, ← BaseOTFamily.wordCanonPairs_eq,
      ← BitString.listRow_zero]
    simp only [ObliviousKEMFamily.toExecBaseOTFamily, BaseOTFamily.wordCanonPairs,
      BaseOTFamily.decodePairs, recvChalToTyped, Equiv.apply_symm_apply, pmf_norm]
    rfl
  · simp only [sampledRecvHybGame, Game.hybridFamily_zero, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun inp => ?_)
    have hv := (F.at n).eval_recv_real_view (decodeBitPairs F d n inp.m)
      (BitString.ofList (d n) inp.choices)
    simpa only [pmf_norm] using congrArg (fun μ => μ.bind fun tr => ProbComp.eval
      (recvChalToTyped F d D n inp (fun i => decodeBitPairs F d n inp.m i
        (BitString.ofList (d n) inp.choices i), tr))) hv.symm

private theorem sampledSender_eval_real_rand_hyb (F : ObliviousKEMFamily) (d : ℕ → ℕ)
    (sample : ℕ → ProbComp WordSampledOTInput)
    (D : ℕ → WordSampledOTSenderChal → ProbComp Bool) (n : ℕ) :
    F.obliviousPkRealGame (F.sampledSenderHybridDist d sample D) n =
        ((ProbComp.eval (ProbComp.sampleUniformInterval (d n) n)).bind fun j? =>
          j?.elim (PMF.pure false) (sampledSenderHybGame F d sample D n)) ∧
    F.obliviousPkRandGame (F.sampledSenderHybridDist d sample D) n =
        ((ProbComp.eval (ProbComp.sampleUniformInterval (d n) n)).bind fun j? =>
          j?.elim (PMF.pure false) fun j => sampledSenderHybGame F d sample D n (j + 1)) := by
  constructor
  · simp only [ObliviousKEMFamily.obliviousPkRealGame, ObliviousKEMFamily.sampledSenderHybridDist]
    rw [ProbComp.eval_bind]
    refine Game.eval_bind_sampleUniformInterval_elim n (ProbComp.eval (F.at n).keyGen) _
      (sampledSenderHybGame F d sample D n) (fun _ => ProbComp.eval_pure false) fun j => ?_
    simp only [j.isLt, ↓reduceDIte, sampledSenderHybGame, ProbComp.eval_bind]
    pmf_swap
    simpa only [ProbComp.eval_bind] using
      (F.at n).eval_senderHybridDist_real (decodeBitPairs F d n _)
        (BitString.ofList (d n) _) (senderChalToTyped F d D n _) j
  · simp only [ObliviousKEMFamily.obliviousPkRandGame, ObliviousKEMFamily.sampledSenderHybridDist]
    rw [ProbComp.eval_bind, BitString.eval_sampleList, BitString.uniformList, PMF.bind_map]
    refine Game.eval_bind_sampleUniformInterval_elim n
      (PMF.uniformOfFintype (BitString (F.seedLen n))) _
      (fun j => sampledSenderHybGame F d sample D n (j + 1))
      (fun _ => ProbComp.eval_pure false) fun j => ?_
    simp only [j.isLt, ↓reduceDIte, sampledSenderHybGame, ProbComp.eval_bind]
    pmf_swap
    simpa only [ObliviousKEMFamily.at, ProbComp.eval_bind, ProbComp.eval_uniform] using
      (F.at n).eval_senderHybridDist_ideal (decodeBitPairs F d n _)
        (BitString.ofList (d n) _) (senderChalToTyped F d D n _) j

private theorem eval_bind_sampledRecvHybridDist (F : ObliviousKEMFamily) (d : ℕ → ℕ)
    (sample : ℕ → ProbComp WordSampledOTInput)
    (D : ℕ → WordSampledOTRecvChal → ProbComp Bool) (n : ℕ)
    (chalDist : PMF (ObliviousEncapsChallenge (BitString (F.seedLen n)) (List Bool)
      (BitString (F.msgLen n)))) (shift : ℕ → ℕ)
    (hsome : ∀ (j : Fin (d n)) (inp : WordSampledOTInput),
      chalDist.bind (fun c => ProbComp.eval ((F.at n).recvHybridDist
        (decodeBitPairs F d n inp.m) (BitString.ofList (d n) inp.choices)
        (recvChalToTyped F d D n inp) j c)) =
      ProbComp.eval (OracleComp.pi (Game.hybridFamily
        (fun i => (F.at n).recvSlotReal (decodeBitPairs F d n inp.m i)
          (BitString.ofList (d n) inp.choices i))
        (fun i => (F.at n).recvSlotSim (BitString.ofList (d n) inp.choices i)
          (decodeBitPairs F d n inp.m i
            (BitString.ofList (d n) inp.choices i))) (shift j.val)) >>=
        fun slots => recvChalToTyped F d D n inp
          (fun i => decodeBitPairs F d n inp.m i (BitString.ofList (d n) inp.choices i),
            ObliviousKEM.packRecvView (BitString.ofList (d n) inp.choices) slots))) :
    chalDist.bind (fun c => ProbComp.eval (F.sampledRecvHybridDist d sample D n
        ⟨List.ofFn c.seed, c.ct, List.ofFn c.key⟩)) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (d n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => sampledRecvHybGame F d sample D n (shift j) := by
  let kSlot : Option ℕ → ObliviousEncapsChallenge (BitString (F.seedLen n)) (List Bool)
      (BitString (F.msgLen n)) → ProbComp Bool := fun j? c =>
    match j? with
    | none => pure false
    | some j =>
      if hj : j < d n then do
        let inp ← sample n
        (F.at n).recvHybridDist (decodeBitPairs F d n inp.m)
          (BitString.ofList (d n) inp.choices) (recvChalToTyped F d D n inp) ⟨j, hj⟩ c
      else pure false
  simpa only [ObliviousKEMFamily.sampledRecvHybridDist, kSlot, BitString.ofList_ofFn,
    pmf_norm] using
    Game.eval_bind_sampleUniformInterval_elim (d := d n) n chalDist kSlot
      (fun j => sampledRecvHybGame F d sample D n (shift j))
      (fun _ => ProbComp.eval_pure false) fun j => by
        simp only [kSlot, j.isLt, ↓reduceDIte, sampledRecvHybGame, ProbComp.eval_bind]
        pmf_swap
        simpa only [ProbComp.eval_bind] using hsome j _

private theorem sampledRecv_eval_real_rand_hyb (F : ObliviousKEMFamily) (d : ℕ → ℕ)
    (sample : ℕ → ProbComp WordSampledOTInput)
    (D : ℕ → WordSampledOTRecvChal → ProbComp Bool) (n : ℕ) :
    F.obliviousEncapsRealGame (F.sampledRecvHybridDist d sample D) n =
        ((ProbComp.eval (ProbComp.sampleUniformInterval (d n) n)).bind fun j? =>
          j?.elim (PMF.pure false) (sampledRecvHybGame F d sample D n)) ∧
    F.obliviousEncapsRandGame (F.sampledRecvHybridDist d sample D) n =
        ((ProbComp.eval (ProbComp.sampleUniformInterval (d n) n)).bind fun j? =>
          j?.elim (PMF.pure false) fun j => sampledRecvHybGame F d sample D n (j + 1)) := by
  refine ⟨?_, ?_⟩
  · simpa only [ObliviousKEMFamily.obliviousEncapsRealGame,
      ObliviousKEMFamily.sampledRecvHybridDist, ObliviousKEMFamily.at,
      BitString.eval_sampleList, BitString.uniformList, BitString.ofList_ofFn,
      ProbComp.eval_uniform, id_eq, pmf_norm] using
      eval_bind_sampledRecvHybridDist F d sample D n
        (ProbComp.eval do
          let s ← ProbComp.uniform (BitString (F.seedLen n))
          let (ct, key) ← (F.at n).encaps ((F.at n).obliviousPk s)
          return ObliviousEncapsChallenge.mk s ct key) id fun j inp => by
            simpa only [id_eq, pmf_norm] using (F.at n).eval_recvHybridDist_real
              (decodeBitPairs F d n inp.m) (BitString.ofList (d n) inp.choices)
              (recvChalToTyped F d D n inp) j
  · simpa only [ObliviousKEMFamily.obliviousEncapsRandGame, ObliviousKEMFamily.at,
      BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform, pmf_norm] using
      eval_bind_sampledRecvHybridDist F d sample D n
        (ProbComp.eval do
          let s ← ProbComp.uniform (BitString (F.seedLen n))
          let (ct, _) ← (F.at n).encaps ((F.at n).obliviousPk s)
          let u ← ProbComp.uniform (BitString (F.msgLen n))
          return ObliviousEncapsChallenge.mk s ct u) (· + 1) fun j inp => by
            simpa only [pmf_norm] using (F.at n).eval_recvHybridDist_ideal
              (decodeBitPairs F d n inp.m) (BitString.ofList (d n) inp.choices)
              (recvChalToTyped F d D n inp) j

/-- **Randomized-index sampled-input corrupted OT-Sender hybrid bound:** bounds the advantage
between `sampledOTSenderRealGame` and `sampledOTSenderIdealGame` for
`(F.toExecBaseOTFamily d Msg msgEquiv).toBaseOTFamily` by
`d n * F.failProb n + d n * adv(sampledSenderHybridDist) + (2 ^ n)⁻¹`. -/
theorem ObliviousKEMFamily.sampledOTSender_advantage_interval_le (F : ObliviousKEMFamily)
    (d : ℕ → ℕ) (Msg : ℕ → Type)
    (msgEquiv : ∀ n, Msg n ≃ BitString (F.msgLen n))
    (sample : ℕ → ProbComp WordSampledOTInput)
    (D : ℕ → WordSampledOTSenderChal → ProbComp Bool) (n : ℕ) :
    Game.advantage
        ((F.toExecBaseOTFamily d Msg msgEquiv).toBaseOTFamily.sampledOTSenderRealGame sample D n)
        ((F.toExecBaseOTFamily d Msg msgEquiv).toBaseOTFamily.sampledOTSenderIdealGame sample D n) ≤
      (d n : ℝ≥0) * F.failProb n +
        (d n : ℝ≥0) * Game.advantage
          (F.obliviousPkRealGame (F.sampledSenderHybridDist d sample D) n)
          (F.obliviousPkRandGame (F.sampledSenderHybridDist d sample D) n) +
        ((2 : ℝ≥0) ^ n)⁻¹ := by
  have hIdealEnd :
      sampledSenderHybGame F d sample D n (d n) =
        (F.toExecBaseOTFamily d Msg msgEquiv).toBaseOTFamily.sampledOTSenderIdealGame
          sample D n := by
    simp only [sampledSenderHybGame, Game.hybridFamily_self, BaseOTFamily.sampledOTSenderIdealGame,
      ← BaseOTFamily.wordCanonPairs_eq, ← BitString.listRow_zero]
    simp only [ObliviousKEMFamily.toExecBaseOTFamily, BaseOTFamily.wordCanonPairs,
      BaseOTFamily.decodePairs, decodeBitPairs, senderChalToTyped, ObliviousKEM.simOTSender,
      Equiv.apply_symm_apply, pmf_norm]
    rfl
  obtain ⟨hRealHyb, hRandHyb⟩ := sampledSender_eval_real_rand_hyb F d sample D n
  rw [add_assoc, ← hIdealEnd]
  exact (Game.advantage_triangle _ (sampledSenderHybGame F d sample D n 0) _).trans
    (add_le_add (sampledSender_hop0_le F d Msg msgEquiv sample D n)
      (hRealHyb ▸ hRandHyb ▸
        Game.advantage_hybrid_interval_le (d n) n (sampledSenderHybGame F d sample D n)))

/-- **Randomized-index sampled-input corrupted OT-Receiver hybrid bound:** bounds the advantage
between `sampledOTRecvRealGame` and `sampledOTRecvIdealGame` for
`(F.toExecBaseOTFamily d Msg msgEquiv).toBaseOTFamily` by
`d n * F.failProb n + d n * adv(sampledRecvHybridDist) + (2 ^ n)⁻¹`. -/
theorem ObliviousKEMFamily.sampledOTRecv_advantage_interval_le (F : ObliviousKEMFamily)
    (d : ℕ → ℕ) (Msg : ℕ → Type)
    (msgEquiv : ∀ n, Msg n ≃ BitString (F.msgLen n))
    (sample : ℕ → ProbComp WordSampledOTInput)
    (D : ℕ → WordSampledOTRecvChal → ProbComp Bool) (n : ℕ) :
    Game.advantage
        ((F.toExecBaseOTFamily d Msg msgEquiv).toBaseOTFamily.sampledOTRecvRealGame sample D n)
        ((F.toExecBaseOTFamily d Msg msgEquiv).toBaseOTFamily.sampledOTRecvIdealGame sample D n) ≤
      (d n : ℝ≥0) * F.failProb n +
        (d n : ℝ≥0) * Game.advantage
          (F.obliviousEncapsRealGame (F.sampledRecvHybridDist d sample D) n)
          (F.obliviousEncapsRandGame (F.sampledRecvHybridDist d sample D) n) +
        ((2 : ℝ≥0) ^ n)⁻¹ := by
  have hIdealEnd :
      sampledRecvHybGame F d sample D n (d n) =
        (F.toExecBaseOTFamily d Msg msgEquiv).toBaseOTFamily.sampledOTRecvIdealGame
          sample D n := by
    simp only [sampledRecvHybGame, Game.hybridFamily_self, BaseOTFamily.sampledOTRecvIdealGame,
      ← BaseOTFamily.wordCanonPairs_eq, ← BitString.listRow_zero]
    simp only [ObliviousKEMFamily.toExecBaseOTFamily, BaseOTFamily.wordCanonPairs,
      BaseOTFamily.decodePairs, decodeBitPairs, recvChalToTyped, ObliviousKEM.simOTReceiver,
      Equiv.apply_symm_apply, pmf_norm]
    rfl
  obtain ⟨hRealHyb, hRandHyb⟩ := sampledRecv_eval_real_rand_hyb F d sample D n
  rw [add_assoc, ← hIdealEnd]
  exact (Game.advantage_triangle _ (sampledRecvHybGame F d sample D n 0) _).trans
    (add_le_add (sampledRecv_hop0_le F d Msg msgEquiv sample D n)
      (hRealHyb ▸ hRandHyb ▸
        Game.advantage_hybrid_interval_le (d n) n (sampledRecvHybGame F d sample D n)))

/-- Under `F.ObliviousPkInd`, `Negligible F.failProb`, and uniform efficiency of `F` and `d`,
`(F.toExecBaseOTFamily d Msg msgEquiv).toBaseOTFamily` satisfies
`BaseOTFamily.SampledOTSenderInd`. -/
theorem ObliviousKEMFamily.sampledOTSenderInd_toExecBaseOTFamily_of_obliviousPkInd
    {F : ObliviousKEMFamily} (hF : F.IsEfficient)
    {d : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary encUnary)
    (Msg : ℕ → Type)
    (msgEquiv : ∀ n, Msg n ≃ BitString (F.msgLen n))
    (hfail : Negligible F.failProb) (hpk : F.ObliviousPkInd) :
    (F.toExecBaseOTFamily d Msg msgEquiv).toBaseOTFamily.SampledOTSenderInd :=
  fun sample hsample D hD => by
    have _ := hd.polynomiallyBounded
    have _ := hpk _ (F.isPPT_sampledSenderHybridDist hF hd hsample hD)
    have _ := negligible_inv_two_pow
    negligible using F.sampledOTSender_advantage_interval_le d Msg msgEquiv sample D

/-- Under `F.ObliviousEncapsInd`, `Negligible F.failProb`, and uniform efficiency of `F` and `d`,
`(F.toExecBaseOTFamily d Msg msgEquiv).toBaseOTFamily` satisfies
`BaseOTFamily.SampledOTRecvInd`. -/
theorem ObliviousKEMFamily.sampledOTRecvInd_toExecBaseOTFamily_of_obliviousEncapsInd
    {F : ObliviousKEMFamily} (hF : F.IsEfficient)
    {d : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary encUnary)
    (Msg : ℕ → Type)
    (msgEquiv : ∀ n, Msg n ≃ BitString (F.msgLen n))
    (hfail : Negligible F.failProb) (henc : F.ObliviousEncapsInd) :
    (F.toExecBaseOTFamily d Msg msgEquiv).toBaseOTFamily.SampledOTRecvInd :=
  fun sample hsample D hD => by
    have _ := hd.polynomiallyBounded
    have _ := henc _ (F.isPPTOn_sampledRecvHybridDist hF hd hsample hD)
    have _ := negligible_inv_two_pow
    negligible using F.sampledOTRecv_advantage_interval_le d Msg msgEquiv sample D

end SampledDischarge

/-! ## 4. Non-Vacuity Witness Over Growing Security Parameter `n` -/

section Witness

private theorem toOuterMeasure_ne_zero_of_support {α : Type} {p : ProbComp (α × α)}
    (h : ∀ x ∈ (ProbComp.eval p).support, x.1 = x.2) :
    (ProbComp.eval p).toOuterMeasure {x | x.1 ≠ x.2} ≤ (0 : ℝ≥0∞) := by
  rw [nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro x hx hne
  exact hne (h x hx)

private noncomputable def sampledWitnessSenderKEM : ObliviousKEMFamily where
  seedLen n := n
  msgLen n := n
  keyGen n := do
    let s ← BitString.sampleList n
    return (s, [])
  encaps _ _ := pure ([true], [true])
  decaps _ _ ct := some ct
  obliviousPk _ s := s
  failProb _ := 0
  decapsCorrect n := toOuterMeasure_ne_zero_of_support fun _ hp => by
    simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
    obtain ⟨_, _, rfl⟩ := hp
    rfl

private noncomputable def sampledWitnessRecvKEM : ObliviousKEMFamily where
  seedLen n := n
  msgLen n := n
  keyGen _ := pure ([true], [])
  encaps n pk := do
    let k ← BitString.sampleList n
    return (if pk = [true] then k else [], k)
  decaps _ _ ct := some ct
  obliviousPk _ _ := [false]
  failProb _ := 0
  decapsCorrect n := toOuterMeasure_ne_zero_of_support fun _ hp => by
    simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
    obtain ⟨_, _, rfl⟩ := hp
    rfl

/-- Growing-parameter non-vacuity witness instantiating `ObliviousKEMFamily.toExecBaseOTFamily` on
batch size `d n = n + 1` and message family `BitString n`, certifying `IsEfficient`,
`isEfficient_toExecBaseOTFamily`, `sampledOTSenderInd_toExecBaseOTFamily_of_obliviousPkInd`, and
`sampledOTRecvInd_toExecBaseOTFamily_of_obliviousEncapsInd`. -/
private example :
    let d : ℕ → ℕ := fun n => n + 1
    let Msg : ℕ → Type := fun n => BitString n
    let msgEquiv : ∀ n, Msg n ≃ BitString n := fun _ => Equiv.refl _
    let E_S := sampledWitnessSenderKEM.toExecBaseOTFamily d Msg msgEquiv
    let E_R := sampledWitnessRecvKEM.toExecBaseOTFamily d Msg msgEquiv
    sampledWitnessSenderKEM.IsEfficient ∧
      sampledWitnessRecvKEM.IsEfficient ∧
      E_S.IsEfficient ∧ E_R.IsEfficient ∧
      E_S.toBaseOTFamily.SampledOTSenderInd ∧
      E_R.toBaseOTFamily.SampledOTRecvInd := by
  intro d Msg msgEquiv E_S E_R
  have hd : ComputableInPolyTime d encUnary encUnary := by dsimp only [d]; polytime
  have hSEff : sampledWitnessSenderKEM.IsEfficient :=
    ⟨by dsimp only [sampledWitnessSenderKEM]; polytime,
     by dsimp only [sampledWitnessSenderKEM]; polytime,
     by dsimp only [sampledWitnessSenderKEM]; realize_ppt,
     by dsimp only [sampledWitnessSenderKEM]; realize_ppt,
     by dsimp only [sampledWitnessSenderKEM]; polytime,
     by dsimp only [sampledWitnessSenderKEM]; polytime⟩
  have hREff : sampledWitnessRecvKEM.IsEfficient :=
    ⟨by dsimp only [sampledWitnessRecvKEM]; polytime,
     by dsimp only [sampledWitnessRecvKEM]; polytime,
     by dsimp only [sampledWitnessRecvKEM]; realize_ppt,
     by dsimp only [sampledWitnessRecvKEM]; realize_ppt,
     by dsimp only [sampledWitnessRecvKEM]; polytime,
     by dsimp only [sampledWitnessRecvKEM]; polytime⟩
  have hpk : sampledWitnessSenderKEM.ObliviousPkInd := by
    unfold ObliviousKEMFamily.ObliviousPkInd
    have heq : sampledWitnessSenderKEM.obliviousPkRealGame =
        sampledWitnessSenderKEM.obliviousPkRandGame := by
      funext D n
      simp [ObliviousKEMFamily.obliviousPkRealGame, ObliviousKEMFamily.obliviousPkRandGame,
        sampledWitnessSenderKEM, pmf_norm]
    exact heq ▸ Game.Indistinguishable.refl _ _
  have henc : sampledWitnessRecvKEM.ObliviousEncapsInd := by
    unfold ObliviousKEMFamily.ObliviousEncapsInd
    have heq : sampledWitnessRecvKEM.obliviousEncapsRealGame =
        sampledWitnessRecvKEM.obliviousEncapsRandGame := by
      funext A n
      simp [ObliviousKEMFamily.obliviousEncapsRealGame, ObliviousKEMFamily.obliviousEncapsRandGame,
        sampledWitnessRecvKEM, pmf_norm, PMF.bind_const]
    exact heq ▸ Game.Indistinguishable.refl _ _
  exact ⟨hSEff, hREff,
    sampledWitnessSenderKEM.isEfficient_toExecBaseOTFamily hSEff hd Msg msgEquiv,
    sampledWitnessRecvKEM.isEfficient_toExecBaseOTFamily hREff hd Msg msgEquiv,
    sampledWitnessSenderKEM.sampledOTSenderInd_toExecBaseOTFamily_of_obliviousPkInd hSEff hd
      Msg msgEquiv negligible_zero hpk,
    sampledWitnessRecvKEM.sampledOTRecvInd_toExecBaseOTFamily_of_obliviousEncapsInd hREff hd
      Msg msgEquiv negligible_zero henc⟩

end Witness

end Cslib.Crypto.Protocols.OT
