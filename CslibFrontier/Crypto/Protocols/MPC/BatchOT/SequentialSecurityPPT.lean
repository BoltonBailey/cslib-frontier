/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.BatchOT.SequentialPPT
public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridPPT
public import CslibFrontier.Probability.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridPPT.WordMachinery
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Fin.Tuple.Take

/-!
# PPT security and round-environment reductions for sequential batched OT

Original composition infrastructure (supporting `#6045` and `#5293`) proving asymptotic
semi-honest security of `seqBatchOT` and providing a certified strict-PPT single-OT environment
`SeqBatchOTSystem.composeSeqBatchOTRoundEnvToSubEnv` for fixed-schedule two-level composition.

## Scope and proof notes

* **Security model and fixed-schedule scope:** Stand-alone static-coalition semi-honest security
  against uniform strict-PPT two-stage environments, with `SubViewWords` view encodings and
  `SeqBatchOTSubRealPPT` witnesses for single-OT real execution. `SeqBatchOTSystem` fixes a
  constant `(n, d)`-independent outer `ScheduleFamily` `S.sc₁` of `S.sc₁.oracleRounds` `batchOTSpec`
  calls and requires a `d`-independent `PolynomiallyBounded` batch size `S.k` plus outer
  coin-sampling PPT witness `hOuterCoins`; `(n, d)`-dependent outer schedules remain open.
* **`sampleDyadicIndex` padding and simulator fallback:** `seqBatchOTSubEnv` samples an index
  uniformly over `Fin (dyadicSize (k n))` (`≤ 2 * max 1 (k n)`), using `defaultOTIn` and
  `PMF.pure false` when `idx ≥ k n` (incurring factor `dyadicSize (k n)` in
  `advantage_seqBatchOT_le_mul`), and falls back to `fun _ => pure []` on `none` or non-PPT `S₂`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.seqBatchOTSubEnv`: a strict-PPT single-OT environment that
  samples a uniform coordinate in `Fin (dyadicSize (k n))` via `sampleDyadicIndex`, outputs `false`
  when out of range, and otherwise runs a sequential batched-OT environment in the corresponding
  hybrid.
* `Cslib.Crypto.Protocols.MPC.SeqBatchOTSystem`: a two-level sequential batched-OT composition
  system packaging an outer protocol calling `batchOTSpec` over a single-OT protocol family.
* `Cslib.Crypto.Protocols.MPC.SeqBatchOTSystem.composeSeqBatchOTRoundEnvToSubEnv`: the certified
  strict-PPT single-OT environment for outer oracle round `j` and a uniformly sampled inner
  transfer `idx` of `composeSeqBatchOTRoundEnv`.

## Main results

* `Cslib.Crypto.Protocols.MPC.isPPT_seqBatchOTSubEnv`: PPT certificate for `seqBatchOTSubEnv`.
* `Cslib.Crypto.Protocols.MPC.eval_seqBatchOTSubEnv_eq`: distributional equivalence between
  `seqBatchOTSubEnv` and the `sampleDyadicIndex (k n)` mixture over `seqBatchOT` hybrids.
* `Cslib.Crypto.Protocols.MPC.advantage_seqBatchOT_le_mul`: concrete advantage bound comparing
  `seqBatchOT` with `seqBatchOTSubEnv`.
* `Cslib.Crypto.Protocols.MPC.ProtocolFamily.SemiHonestSecure.seqBatchOT`: asymptotic
  semi-honest security of sequentially composed `seqBatchOT`.
* `Cslib.Crypto.Protocols.MPC.SeqBatchOTSystem.isPPT_composeSeqBatchOTRoundEnvToSubEnv`: PPT
  certificate for `composeSeqBatchOTRoundEnvToSubEnv`.
* `Cslib.Crypto.Protocols.MPC.SeqBatchOTSystem.eval_composeSeqBatchOTRoundEnvToSubEnv_eq`:
  exact PMF equivalence linking `composeSeqBatchOTRoundEnvToSubEnv` to the `sampleDyadicIndex`
  mixture over `composeSeqBatchOTRoundEnv`.
* `Cslib.Crypto.Protocols.MPC.ProtocolFamily.SemiHonestSecure.compose_seqBatchOT_fixedSchedule`:
  asymptotic semi-honest composition for fixed-schedule outer protocols calling sequential
  batched OT.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Encoding Cslib.Probability Cslib.ProbComp Cslib.Crypto Detail
open Turing.MultiTapeTM

section SeqBatchOTSubEnv

private structure SeqBatchOTSubSaved where
  valid : Bool
  idx : ℕ
  q0Word : List Bool
  q1Word : List Bool
  zState : List Bool

private dec_structure encSeqBatchOTSubSaved decSeqBatchOTSubSaved : SeqBatchOTSubSaved where
  valid : Decoder.bool, idx : Decoder.unary, q0Word : Decoder.bits, q1Word : Decoder.bits,
  zState : Decoder.bits

section PrivatePPTSub

variable {Desc : Type} {encDesc : Desc ↪ List Bool} {M : ℕ → Desc → Type}
  {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
  {Coins₂ : ℕ → Desc → Fin 2 → Type}

private noncomputable def optSingleSimExt (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) {I : Finset (Fin 2)}
    (S₂ : Option (SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I)) :
    List Bool → ProbComp (List Bool) := let := Classical.propDecidable
  match S₂ with
  | none => fun _ => pure []
  | some S =>
    if hS : SimulatorFamily.IsPPT (otSubEncoding mEnc coins₂ received₂).toEncoding S then
      pptWordExt (hS.map ComputableInPolyTime.id'.encoding_comp)
    else fun _ => pure []

private theorem isPPTOn_optSingleSimExt (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) {I : Finset (Fin 2)}
    (S₂ : Option (SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I)) :
    IsPPTOn encBits encBits (optSingleSimExt mEnc coins₂ received₂ S₂) := by
  let := Classical.propDecidable
  cases S₂ with
  | none => exact (ComputableInPolyTime.const []).isPPTOn
  | some S =>
    dsimp only [optSingleSimExt]
    split_ifs with hS
    · exact isPPTOn_pptWordExt (hS.map ComputableInPolyTime.id'.encoding_comp)
    · exact (ComputableInPolyTime.const []).isPPTOn

private theorem optSingleSimExt_some (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) {I : Finset (Fin 2)}
    (S : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I)
    (hS : SimulatorFamily.IsPPT (otSubEncoding mEnc coins₂ received₂).toEncoding S) :
    optSingleSimExt mEnc coins₂ received₂ (some S) =
      pptWordExt (hS.map ComputableInPolyTime.id'.encoding_comp) :=
  let := Classical.propDecidable
  dite_eq_left hS

private noncomputable def seqBatchOTSubChoose (k : ℕ → ℕ)
    (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    {I : Finset (Fin 2)} (Z : Environment (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) I)
    (n : ℕ) (d : Desc) :
    ProbComp (InputChoice (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) n d) := do
  let ch ← Z.choose n d
  let idx ← sampleDyadicIndex (k n)
  if hidx : idx < k n then
    let t : Fin (k n) := ⟨idx, hidx⟩
    pure {
      inputs := Fin.cases (ch.inputs 0 t false, ch.inputs 0 t true) (fun _ => ch.inputs 1 t),
      state := encSeqBatchOTSubSaved ⟨true, idx,
        ((batchQueryEncoding k mEnc).enc 0) ((batchQueryEncoding k mEnc).rep n d 0 (ch.inputs 0)),
        ((batchQueryEncoding k mEnc).enc 1) ((batchQueryEncoding k mEnc).rep n d 1 (ch.inputs 1)),
        ch.state⟩ }
  else
    pure { inputs := defaultOTIn mEnc n d, state := encSeqBatchOTSubSaved ⟨false, idx, [], [], []⟩ }

private theorem decode_batchQueryWords_pair (k : ℕ → ℕ)
    (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (n : ℕ) (d : Desc) (ch : InputChoice (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) n d) :
    ((Decoder.bits.pair Decoder.bits).list.decode (((batchQueryEncoding k mEnc).enc 0)
        ((batchQueryEncoding k mEnc).rep n d 0 (ch.inputs 0))) =
      List.ofFn fun t : Fin (k n) => (mEnc.enc (mEnc.rep n d (ch.inputs 0 t false)),
        mEnc.enc (mEnc.rep n d (ch.inputs 0 t true)))) ∧
    (((batchQueryEncoding k mEnc).enc 1) ((batchQueryEncoding k mEnc).rep n d 1 (ch.inputs 1)) =
      List.ofFn (ch.inputs 1 : Fin (k n) → Bool)) := by
  have hdec := decode_batchQueryWords k mEnc n d ch.inputs
  rwa [decodePi_bits_encAll (batchQueryEncoding k mEnc) n d ch.inputs 0,
    decodePi_bits_encAll (batchQueryEncoding k mEnc) n d ch.inputs 1] at hdec

private theorem isPPTOn_seqBatchOTSubChoose (k : ℕ → ℕ)
    (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) {I : Finset (Fin 2)}
    (Z : Environment (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) I)
    (hZ : Environment.IsPPT (batchSubEncoding k mEnc coins₂ received₂).toEncoding Z) :
    IsPPTOn (encProd encUnary encDesc) (encProd (encDPi (otInEncoding mEnc).enc) encBits)
      (fun x => (fun c => (fun i => (otInEncoding mEnc).rep x.1 x.2 i (c.inputs i), c.state)) <$>
        seqBatchOTSubChoose k mEnc Z x.1 x.2) := by
  let encPair := encProd encUnary encDesc
  let encCh := encProd (encDPi (batchQueryEncoding k mEnc).enc) encBits
  let encPC := encProd encPair encCh
  let hZChoose : IsPPTOn encPair encCh (fun p => (fun c =>
      (fun i => (batchQueryEncoding k mEnc).rep p.1 p.2 i (c.inputs i), c.state)) <$>
      Z.choose p.1 p.2) := hZ.choose.congr_enc id (fun _ => rfl) (fun _ => rfl)
  let hWordsPC : ComputableInPolyTime (fun p : (ℕ × Desc) ×
      (((s : Fin 2) → (batchQueryEncoding k mEnc).Rep s) × List Bool) =>
      fun s : Fin 2 => (batchQueryEncoding k mEnc).enc s (p.2.1 s)) encPC (encPi encBits) :=
    ((ComputableInPolyTime.fst (encDPi (batchQueryEncoding k mEnc).enc) encBits).comp
      (ComputableInPolyTime.snd encPair encCh)).of_enc_eq fun _ => rfl
  let hKLenPC := ((ComputableInPolyTime.pi_apply encBits 1).comp hWordsPC).length_bits_comp
  let hWords := hWordsPC.comp (ComputableInPolyTime.fst encPC encUnary)
  let hq0W := (ComputableInPolyTime.pi_apply encBits (0 : Fin 2)).comp hWords
  let hq1W := (ComputableInPolyTime.pi_apply encBits (1 : Fin 2)).comp hWords
  have _ := mEnc.default_polyTime
  have _ := (Decoder.bits.pair Decoder.bits).list.computableInPolyTime
  let out0Fn (pc : (ℕ × Desc) × (((s : Fin 2) → (batchQueryEncoding k mEnc).Rep s) × List Bool))
      (idx : ℕ) :=
    if decide (idx < ((batchQueryEncoding k mEnc).enc 1 (pc.2.1 1)).length) = true then
      ((Decoder.bits.pair Decoder.bits).list.decode
        ((batchQueryEncoding k mEnc).enc 0 (pc.2.1 0))).getD idx ([], [])
    else (mEnc.enc (mEnc.rep pc.1.1 pc.1.2 (mEnc.default pc.1.1 pc.1.2)),
      mEnc.enc (mEnc.rep pc.1.1 pc.1.2 (mEnc.default pc.1.1 pc.1.2)))
  let out1Fn (pc : (ℕ × Desc) × (((s : Fin 2) → (batchQueryEncoding k mEnc).Rep s) × List Bool))
      (idx : ℕ) :=
    if decide (idx < ((batchQueryEncoding k mEnc).enc 1 (pc.2.1 1)).length) = true then
      ((batchQueryEncoding k mEnc).enc 1 (pc.2.1 1)).getD idx false else false
  have hOut0 : ComputableInPolyTime (fun p => out0Fn p.1 p.2)
      (encProd encPC encUnary) (encProd encBits encBits) := by polytime
  have hOut1 : ComputableInPolyTime (fun p => out1Fn p.1 p.2)
      (encProd encPC encUnary) encBool := by polytime
  let stepVec pc idx : Fin 2 → List Bool :=
    Fin.cases (encProd encBits encBits (out0Fn pc idx)) fun _ => [out1Fn pc idx]
  have hVec : ComputableInPolyTime (fun p => stepVec p.1 p.2)
      (encProd encPC encUnary) (encPi encBits) := ComputableInPolyTime.pi fun s => by
    fin_cases s
    · exact hOut0.encoding_comp.of_enc_eq fun _ => rfl
    · exact hOut1.encoding_comp.of_enc_eq fun _ => rfl
  let stepSaved (pc : (ℕ × Desc) ×
      (((s : Fin 2) → (batchQueryEncoding k mEnc).Rep s) × List Bool)) (idx : ℕ) : List Bool :=
    let v := decide (idx < ((batchQueryEncoding k mEnc).enc 1 (pc.2.1 1)).length)
    encSeqBatchOTSubSaved ⟨v, idx,
      if v = true then (batchQueryEncoding k mEnc).enc 0 (pc.2.1 0) else [],
      if v = true then (batchQueryEncoding k mEnc).enc 1 (pc.2.1 1) else [],
      if v = true then pc.2.2 else []⟩
  have hSaved : ComputableInPolyTime (fun p => stepSaved p.1 p.2)
      (encProd encPC encUnary) encBits := by polytime
  have hStep : IsPPTOn (encProd encPC encUnary) (encProd (encPi encBits) encBits)
      (fun p => pure (stepVec p.1 p.2, stepSaved p.1 p.2)) := by
    have _ := hVec
    have _ := hSaved
    realize_ppt
  let stepDyadic p1 p2 : ProbComp ((Fin 2 → List Bool) × List Bool) := do
    let idx ← sampleDyadicIndex ((batchQueryEncoding k mEnc).enc 1 (p2.1 1)).length
    pure (stepVec (p1, p2) idx, stepSaved (p1, p2) idx)
  have hDyadicStep : IsPPTOn encPC (encProd (encPi encBits) encBits)
      (fun p => stepDyadic p.1 p.2) := (isPPTOn_sampleDyadicIndex hKLenPC).bind_with hStep
  have hWordPPT := hZChoose.bind_with hDyadicStep
  refine isPPTOn_iff_encoded.mpr ((isPPTOn_iff_encoded.mp hWordPPT).congr fun x => ?_)
  dsimp only [stepDyadic, stepVec, stepSaved, out0Fn, out1Fn]
  simp only [seqBatchOTSubChoose, ProbComp.eval_map, ProbComp.eval_bind, Functor.map_map,
    bind_map_left, PMF.map_bind]
  refine congrArg (Z.choose x.1 x.2).eval.bind (funext fun ch => ?_)
  have hdec := decode_batchQueryWords_pair k mEnc x.1 x.2 ch
  have hkLen : ((batchQueryEncoding k mEnc).enc 1
      ((batchQueryEncoding k mEnc).rep x.1 x.2 1 (ch.inputs 1))).length = k x.1 := by
    simpa only [hdec.2] using List.length_ofFn (f := (ch.inputs 1 : Fin (k x.1) → Bool))
  rw [hkLen]
  refine congrArg (sampleDyadicIndex (k x.1)).eval.bind (funext fun idx => ?_)
  have hPureDPi {f : Fin 2 → List Bool} {g : (s : Fin 2) → (otInEncoding mEnc).Rep s}
      {w : List Bool} (hf : ∀ s, f s = (otInEncoding mEnc).enc s (g s)) :
      PMF.pure (encProd (encPi encBits) encBits (f, w)) =
        PMF.pure (encProd (encDPi (otInEncoding mEnc).enc) encBits (g, w)) :=
    congrArg PMF.pure ((encProd_apply _ _ _).trans ((congrArg (fun a => delimit a ++ w)
      ((congrArg (encPi encBits) (funext hf)).trans (encDPi_apply _ g).symm)).trans
      (encProd_apply (encDPi (otInEncoding mEnc).enc) encBits (g, w)).symm))
  by_cases hidx : idx < k x.1 <;> simp only [hidx, ↓reduceDIte, ProbComp.eval_pure,
    PMF.pure_map, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, defaultOTIn]
  · refine hPureDPi fun s => ?_
    fin_cases s
    · change (encProd encBits encBits)
          (((Decoder.bits.pair Decoder.bits).list.decode
              ((batchQueryEncoding k mEnc).enc 0
                ((batchQueryEncoding k mEnc).rep x.1 x.2 0 (ch.inputs 0)))).getD idx ([], [])) =
        (encProd mEnc.enc mEnc.enc)
          (mEnc.rep x.1 x.2 (ch.inputs 0 ⟨idx, hidx⟩ false),
            mEnc.rep x.1 x.2 (ch.inputs 0 ⟨idx, hidx⟩ true))
      rw [hdec.1, List.getD_ofFn_eq_dite]
      simp only [hidx, ↓reduceDIte]
      rfl
    · change [((batchQueryEncoding k mEnc).enc 1
          ((batchQueryEncoding k mEnc).rep x.1 x.2 1 (ch.inputs 1))).getD idx false] =
        [ch.inputs 1 ⟨idx, hidx⟩]
      rw [hdec.2]
      change [(List.ofFn fun t : Fin (k x.1) => (ch.inputs 1 t : Bool)).getD idx false] = _
      rw [List.getD_ofFn_eq_dite]
      simp only [hidx, ↓reduceDIte]
  · exact hPureDPi fun s => by fin_cases s <;> rfl

private structure SeqBatchOTSubGuessInput (I : Finset (Fin 2)) where
  secParam : ℕ
  descWord : List Bool
  state : List Bool
  subCoins : ↥I → List Bool
  subRecv : ↥I → List Bool
  out1Word : List Bool
  prefRes : List (TransferStepResult Finset.univ)
  suffRes : List (SimStepResult I)

noncomputable section
private enc_structure encSeqBatchOTSubGuessInput (I : Finset (Fin 2)) :
    SeqBatchOTSubGuessInput I where
  secParam : encUnary, descWord : encBits, state : encBits,
  subCoins : (encPi (Index := I) encBits), subRecv : (encPi (Index := I) encBits),
  out1Word : encBits, prefRes : (encList (encTransferStepResult Finset.univ)),
  suffRes : (encList (encSimStepResult I))
end

private def seqBatchOTSubPrefItems (state : List Bool) : List ((List Bool × List Bool) × Bool) :=
  let saved := decSeqBatchOTSubSaved.decode state
  let q0List := (Decoder.bits.pair Decoder.bits).list.decode saved.q0Word
  (q0List.take saved.idx).zip (saved.q1Word.take saved.idx)

private def seqBatchOTSubSuffPairs (state : List Bool) : List ((List Bool × List Bool) × Bool) :=
  let saved := decSeqBatchOTSubSaved.decode state
  let q0List := (Decoder.bits.pair Decoder.bits).list.decode saved.q0Word
  (q0List.drop (saved.idx + 1)).zip (saved.q1Word.drop (saved.idx + 1))

private def seqBatchOTSubSuffItems (state : List Bool) :
    List ((List Bool × List Bool) × Bool × List Bool) :=
  (seqBatchOTSubSuffPairs state).map fun p => (p.1, p.2, cond p.2 p.1.2 p.1.1)

private noncomputable def seqBatchOTSubGuessArg (I : Finset (Fin 2))
    (p : SeqBatchOTSubGuessInput I) : List Bool :=
  let saved := decSeqBatchOTSubSaved.decode p.state
  let viewWord : ↥I → List Bool := fun i =>
    let cList := p.prefRes.map (fun res => res.coinsJ ⟨i.val, Finset.mem_univ _⟩) ++
      p.subCoins i :: p.suffRes.map (fun res => res.coinsJ i)
    let rList := p.prefRes.map (fun res => res.recvJ ⟨i.val, Finset.mem_univ _⟩) ++
      p.subRecv i :: p.suffRes.map (fun res => res.recvJ i)
    encSubViewWords ⟨if i.val = 0 then saved.q0Word else saved.q1Word,
      encList encBits cList, encList encBits rList⟩
  let out1List := p.prefRes.map (fun res => res.out1) ++
    p.out1Word :: (seqBatchOTSubSuffPairs p.state).map fun q => cond q.2 q.1.2 q.1.1
  let outputsWord := (encPi encBits)
    ((Fin.cases (encUnit ()) fun _ => encList encBits out1List) : Fin 2 → List Bool)
  (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits))))
    (p.secParam, p.descWord, saved.zState, (encPi encBits) viewWord, outputsWord)

private theorem seqBatchOTSubPrefItems_polyTime :
    ComputableInPolyTime seqBatchOTSubPrefItems encBits
      (encList (encProd (encProd encBits encBits) encBool)) := by
  have _ := decSeqBatchOTSubSaved.computableInPolyTime
  have _ := (Decoder.bits.pair Decoder.bits).list.computableInPolyTime
  polytime [seqBatchOTSubPrefItems]

private theorem seqBatchOTSubSuffPairs_polyTime :
    ComputableInPolyTime seqBatchOTSubSuffPairs encBits
      (encList (encProd (encProd encBits encBits) encBool)) := by
  have _ := decSeqBatchOTSubSaved.computableInPolyTime
  have _ := (Decoder.bits.pair Decoder.bits).list.computableInPolyTime
  polytime [seqBatchOTSubSuffPairs]

private theorem seqBatchOTSubSuffItems_polyTime :
    ComputableInPolyTime seqBatchOTSubSuffItems encBits
      (encList (encProd (encProd encBits encBits) (encProd encBool encBits))) := by
  have _ := seqBatchOTSubSuffPairs_polyTime
  polytime [seqBatchOTSubSuffItems]

private theorem seqBatchOTSubGuessArg_polyTime (I : Finset (Fin 2)) :
    ComputableInPolyTime (seqBatchOTSubGuessArg I) (encSeqBatchOTSubGuessInput I) encBits := by
  let encIn := encSeqBatchOTSubGuessInput I
  have _ := decSeqBatchOTSubSaved.computableInPolyTime
  have _ := seqBatchOTSubSuffPairs_polyTime
  have _ := encSeqBatchOTSubGuessInput_secParam_polyTime I .id'
  have _ := encSeqBatchOTSubGuessInput_descWord_polyTime I .id'
  have _ := encSeqBatchOTSubGuessInput_state_polyTime I .id'
  have _ := encSeqBatchOTSubGuessInput_out1Word_polyTime I .id'
  have _ := encSeqBatchOTSubGuessInput_prefRes_polyTime I .id'
  have _ := encSeqBatchOTSubGuessInput_suffRes_polyTime I .id'
  have hSeg (fldT : TransferStepResult Finset.univ → ↥(Finset.univ : Finset (Fin 2)) → List Bool)
      (hfldT : ComputableInPolyTime fldT (encTransferStepResult Finset.univ)
        (encPi (Index := Finset.univ) encBits))
      (fldMid : SeqBatchOTSubGuessInput I → ↥I → List Bool)
      (hfldMid : ComputableInPolyTime fldMid encIn (encPi (Index := I) encBits))
      (fldS : SimStepResult I → ↥I → List Bool)
      (hfldS : ComputableInPolyTime fldS (encSimStepResult I) (encPi (Index := I) encBits))
      (i : ↥I) :
      ComputableInPolyTime (fun p : SeqBatchOTSubGuessInput I => encList encBits
        (p.prefRes.map (fun res => fldT res ⟨i.val, Finset.mem_univ _⟩) ++
          fldMid p i :: p.suffRes.map (fun res => fldS res i))) encIn encBits := by
    have _ := hfldT
    have _ := hfldMid
    have _ := hfldS
    have _ := ComputableInPolyTime.pi_apply (Index := Finset.univ) encBits
      ⟨i.val, Finset.mem_univ _⟩
    have _ := ComputableInPolyTime.pi_apply (Index := I) encBits i
    refine ComputableInPolyTime.encoding_comp ?_
    polytime
  have hViewVec : ComputableInPolyTime (fun (p : SeqBatchOTSubGuessInput I) (i : ↥I) =>
      let saved := decSeqBatchOTSubSaved.decode p.state
      encSubViewWords ⟨if i.val = 0 then saved.q0Word else saved.q1Word,
        encList encBits (p.prefRes.map (fun res => res.coinsJ ⟨i.val, Finset.mem_univ _⟩) ++
          p.subCoins i :: p.suffRes.map (fun res => res.coinsJ i)),
        encList encBits (p.prefRes.map (fun res => res.recvJ ⟨i.val, Finset.mem_univ _⟩) ++
          p.subRecv i :: p.suffRes.map (fun res => res.recvJ i))⟩)
      encIn (encPi encBits) := ComputableInPolyTime.pi fun i => by
    have hQWord : ComputableInPolyTime (fun p : SeqBatchOTSubGuessInput I =>
        if i.val = 0 then (decSeqBatchOTSubSaved.decode p.state).q0Word
        else (decSeqBatchOTSubSaved.decode p.state).q1Word) encIn encBits := by
      by_cases hi0 : i.val = 0 <;> simp only [hi0, ↓reduceIte] <;> polytime
    exact (encSubViewWords_mk_polyTime hQWord
      (hSeg _ (encTransferStepResult_coinsJ_polyTime Finset.univ .id')
        _ (encSeqBatchOTSubGuessInput_subCoins_polyTime I .id')
        _ (encSimStepResult_coinsJ_polyTime I .id') i)
      (hSeg _ (encTransferStepResult_recvJ_polyTime Finset.univ .id')
        _ (encSeqBatchOTSubGuessInput_subRecv_polyTime I .id')
        _ (encSimStepResult_recvJ_polyTime I .id') i)).encoding_comp
  have hOutVec : ComputableInPolyTime (fun p : SeqBatchOTSubGuessInput I =>
      (Fin.cases (encUnit ()) (fun _ => encList encBits
        (p.prefRes.map (fun res => res.out1) ++ p.out1Word ::
          (seqBatchOTSubSuffPairs p.state).map fun q => cond q.2 q.1.2 q.1.1)) :
        Fin 2 → List Bool)) encIn (encPi encBits) :=
    ComputableInPolyTime.pi fun s => by
      fin_cases s
      · exact (ComputableInPolyTime.const (encUnit ())).of_enc_eq fun _ => rfl
      · dsimp only [Fin.cases_succ]
        refine ComputableInPolyTime.encoding_comp ?_
        polytime
  have _ := hViewVec.encoding_comp
  have _ := hOutVec.encoding_comp
  unfold seqBatchOTSubGuessArg
  refine ComputableInPolyTime.encoding_comp ?_
  polytime

private noncomputable def seqBatchOTSubGuess (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) {I : Finset (Fin 2)}
    (S₂ : Option (SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I))
    (subRealExt : List Bool → ProbComp (List Bool)) (zGuessExt : List Bool → ProbComp Bool)
    (n : ℕ) (d : Desc) (state : List Bool)
    (r : ((i : ↥I) → PartyView (OTIn (M n d)) (Coins₂ n d) (sc₂ n d) ↑i) ×
      ((i : Fin 2) → OTOut (M n d) i)) : ProbComp Bool :=
  let saved := decSeqBatchOTSubSaved.decode state
  if saved.valid then do
    let prefRes ← (seqBatchOTSubPrefItems state).mapM fun item =>
      runSingleSubRealWord encDesc Finset.univ subRealExt (n, d, item)
    let suffRes ← (seqBatchOTSubSuffItems state).mapM fun item =>
      runSingleSubSimWord encDesc I (optSingleSimExt mEnc coins₂ received₂ S₂) (n, d, item)
    zGuessExt (seqBatchOTSubGuessArg I
      ⟨n, encDesc d, state,
        fun i => (coins₂.enc i.val) ((coins₂.rep n d i.val) (r.1 i).coins),
        fun i => (received₂.enc i.val) ((received₂.rep n d i.val) (r.1 i).received),
        mEnc.enc (mEnc.rep n d (r.2 1)), prefRes, suffRes⟩)
  else pure false

private theorem isPPTOn_seqBatchOTSubGuess (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) {I : Finset (Fin 2)}
    (S₂ : Option (SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I))
    {subRealExt : List Bool → ProbComp (List Bool)}
    (hSubRealExt : IsPPTOn encBits encBits subRealExt) {zGuessExt : List Bool → ProbComp Bool}
    (hzGuessExt : IsPPTOn encBits encBool zGuessExt) :
    IsPPTOn
      (encGuessInput (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding (I := I))
      encBool (fun y => seqBatchOTSubGuess mEnc coins₂ received₂ S₂ subRealExt zGuessExt
        y.secParam y.desc y.state (y.views, y.outputs)) := by
  let E₀ := (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding
  let encG := encGuessInput E₀ (I := I)
  have _ := encGuessInput_secParam_polyTime E₀ (I := I) .id'
  have _ := encGuessInput_desc_polyTime E₀ (I := I) .id'
  have _ := encGuessInput_state_polyTime E₀ (I := I) .id'
  have _ := decSeqBatchOTSubSaved.computableInPolyTime
  have _ := isPPTOn_runSingleSubRealWord (encDesc := encDesc) Finset.univ hSubRealExt
  have _ := isPPTOn_runSingleSubSimWord (encDesc := encDesc) I
    (isPPTOn_optSingleSimExt mEnc coins₂ received₂ S₂)
  have _ := seqBatchOTSubPrefItems_polyTime
  have _ := seqBatchOTSubSuffItems_polyTime
  have _ := seqBatchOTSubGuessArg_polyTime I
  have _ := hzGuessExt
  let decVw (y : GuessInput (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I) (i : ↥I) :=
    (Decoder.pi (Index := I) decSubViewWords).decode
      ((E₀.view.encCoalition y.secParam y.desc I) y.views) i
  let o1 (y : GuessInput (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I) :=
    (Decoder.bits.pi (Index := Fin 2)).decode ((E₀.output.encAll y.secParam y.desc) y.outputs) 1
  have hVwDec : ComputableInPolyTime decVw encG (encPi (Index := I) encSubViewWords) :=
    (Decoder.pi (Index := I) decSubViewWords).computableInPolyTime.comp
      (encGuessInput_views_polyTime E₀ (I := I) .id')
  have ho1Poly : ComputableInPolyTime o1 encG encBits :=
    (ComputableInPolyTime.pi_apply (Index := Fin 2) encBits (1 : Fin 2)).comp
      ((Decoder.bits.pi (Index := Fin 2)).computableInPolyTime.comp
        (encGuessInput_outputs_polyTime E₀ (I := I) .id'))
  have hSubC : ComputableInPolyTime (fun y => (decVw y · |>.coins)) encG (encPi encBits) :=
    ComputableInPolyTime.pi fun i => encSubViewWords_coins_polyTime
      ((ComputableInPolyTime.pi_apply (Index := I) encSubViewWords i).comp hVwDec)
  have hSubR : ComputableInPolyTime (fun y => (decVw y · |>.received)) encG (encPi encBits) :=
    ComputableInPolyTime.pi fun i => encSubViewWords_received_polyTime
      ((ComputableInPolyTime.pi_apply (Index := I) encSubViewWords i).comp hVwDec)
  have hPrefMap : IsPPTOn (encProd encG (encProd (encProd encBits encBits) encBool))
      (encTransferStepResult Finset.univ)
      (fun p => runSingleSubRealWord encDesc Finset.univ subRealExt
        (p.1.secParam, p.1.desc, p.2)) := by realize_ppt
  have hPrefStep : IsPPTOn encG (encList (encTransferStepResult Finset.univ))
      (fun y => (seqBatchOTSubPrefItems y.state).mapM fun item =>
        runSingleSubRealWord encDesc Finset.univ subRealExt (y.secParam, y.desc, item)) :=
    hPrefMap.mapMWith (by polytime)
  have hSimMap : IsPPTOn (encProd (encProd encG (encList (encTransferStepResult Finset.univ)))
      (encProd (encProd encBits encBits) (encProd encBool encBits)))
      (encSimStepResult I)
      (fun p => runSingleSubSimWord encDesc I (optSingleSimExt mEnc coins₂ received₂ S₂)
        (p.1.1.secParam, p.1.1.desc, p.2)) := by realize_ppt
  have hSuffStep : IsPPTOn (encProd encG (encList (encTransferStepResult Finset.univ)))
      (encList (encSimStepResult I))
      (fun p => (seqBatchOTSubSuffItems p.1.state).mapM fun item =>
        runSingleSubSimWord encDesc I (optSingleSimExt mEnc coins₂ received₂ S₂)
          (p.1.secParam, p.1.desc, item)) :=
    hSimMap.mapMWith (by polytime)
  have _ := (encGuessInput_desc_polyTime E₀ (I := I) .id').encoding_comp
  have _ := hSubC
  have _ := hSubR
  have _ := ho1Poly
  have _ : ComputableInPolyTime
      (fun p : (GuessInput (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I ×
          List (TransferStepResult Finset.univ)) × List (SimStepResult I) =>
        (⟨p.1.1.secParam, encDesc p.1.1.desc, p.1.1.state, fun i => (decVw p.1.1 i).coins,
          fun i => (decVw p.1.1 i).received, o1 p.1.1, p.1.2, p.2⟩ : SeqBatchOTSubGuessInput I))
      (encProd (encProd encG (encList (encTransferStepResult Finset.univ)))
        (encList (encSimStepResult I)))
      (encSeqBatchOTSubGuessInput I) :=
    encSeqBatchOTSubGuessInput_mk_polyTime I (by polytime) (by polytime) (by polytime)
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  have hZStep : IsPPTOn (encProd (encProd encG (encList (encTransferStepResult Finset.univ)))
      (encList (encSimStepResult I))) encBool
      (fun p => zGuessExt (seqBatchOTSubGuessArg I ⟨p.1.1.secParam, encDesc p.1.1.desc,
        p.1.1.state, fun i => (decVw p.1.1 i).coins, fun i => (decVw p.1.1 i).received,
        o1 p.1.1, p.1.2, p.2⟩)) := by realize_ppt
  have hWord : IsPPTOn encG encBool
      (fun y => if (decSeqBatchOTSubSaved.decode y.state).valid then do
        let prefRes ← (seqBatchOTSubPrefItems y.state).mapM fun item =>
          runSingleSubRealWord encDesc Finset.univ subRealExt (y.secParam, y.desc, item)
        let suffRes ← (seqBatchOTSubSuffItems y.state).mapM fun item =>
          runSingleSubSimWord encDesc I (optSingleSimExt mEnc coins₂ received₂ S₂)
            (y.secParam, y.desc, item)
        zGuessExt (seqBatchOTSubGuessArg I ⟨y.secParam, encDesc y.desc, y.state,
          fun i => (decVw y i).coins, fun i => (decVw y i).received, o1 y, prefRes, suffRes⟩)
      else pure false) :=
    IsPPTOn.cond (by polytime) (hPrefStep.bind_with (hSuffStep.bind_with hZStep))
      (by realize_ppt)
  refine hWord.congr fun y => ?_
  dsimp only [seqBatchOTSubGuess]
  by_cases hv : (decSeqBatchOTSubSaved.decode y.state).valid = true
  · simp only [hv, ↓reduceIte, ProbComp.eval_bind]
    refine congrArg _ (funext fun prefRes => congrArg _ (funext fun suffRes => ?_))
    have hDecVw (i : ↥I) : decVw y i = E₀.view.rep y.secParam y.desc i.val (y.views i) := by
      dsimp only [decVw]
      rw [decodePi_decSubViewWords_encCoalition (otSubEncoding mEnc coins₂ received₂)]
      rfl
    have ho1 : o1 y = mEnc.enc (mEnc.rep y.secParam y.desc (y.outputs 1)) :=
      decodePi_bits_encAll (otOutEncoding mEnc) y.secParam y.desc y.outputs 1
    simp only [hDecVw, ho1]
    rfl
  · simp [hv]

end PrivatePPTSub

/-- A strict-PPT single-OT environment that samples a uniform transfer index in
`Fin (dyadicSize (k n))` via `sampleDyadicIndex`, padding `idx ≥ k n` with `defaultOTIn` and
returning `PMF.pure false` in `guess`; runs a sequential batched-OT environment `Z` in the
corresponding hybrid between real subprotocol calls (`< idx`) and simulated ones (`> idx`),
falling back to `fun _ => pure []` on `none` or non-PPT `S₂`. -/
noncomputable def seqBatchOTSubEnv {Desc : Type} {encDesc : Desc ↪ List Bool} (k : ℕ → ℕ)
    {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : ℕ → Desc → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) (I : Finset (Fin 2))
    (S₂ : Option (SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I))
    (hSubReal : SeqBatchOTSubRealPPT encDesc mEnc sub W₂ coins₂ received₂)
    (Z : Environment (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) I)
    (hZ : Environment.IsPPT (batchSubEncoding k mEnc coins₂ received₂).toEncoding Z) :
    Environment (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I where
  choose := seqBatchOTSubChoose k mEnc Z
  guess := seqBatchOTSubGuess mEnc coins₂ received₂ S₂
    (pptWordExt (IsPPTOn.map hSubReal ComputableInPolyTime.id'.encoding_comp)) (pptBoolExt hZ.guess)

/-- PPT certificate for `seqBatchOTSubEnv`. -/
theorem isPPT_seqBatchOTSubEnv {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : ℕ → Desc → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) (I : Finset (Fin 2))
    (S₂ : Option (SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I))
    (hSubReal : SeqBatchOTSubRealPPT encDesc mEnc sub W₂ coins₂ received₂)
    (Z : Environment (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) I)
    (hZ : Environment.IsPPT (batchSubEncoding k mEnc coins₂ received₂).toEncoding Z) :
    Environment.IsPPT (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding
      (seqBatchOTSubEnv k mEnc sub W₂ coins₂ received₂ I S₂ hSubReal Z hZ) :=
  ⟨isPPTOn_seqBatchOTSubChoose k mEnc coins₂ received₂ Z hZ,
    isPPTOn_seqBatchOTSubGuess mEnc sub coins₂ received₂ S₂
      (isPPTOn_pptWordExt (IsPPTOn.map hSubReal ComputableInPolyTime.id'.encoding_comp))
      (isPPTOn_pptBoolExt hZ.guess)⟩

section PrivateSeqLemmas

variable {Desc : Type} {encDesc : Desc ↪ List Bool} {M : ℕ → Desc → Type}
  {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
  {Coins₂ : ℕ → Desc → Fin 2 → Type}

private theorem list_drop_ofFn {α : Type} {k j : ℕ} (f : Fin k → α) :
    (List.ofFn f).drop j = List.ofFn fun t : Fin (k - j) => f ⟨j + t.val, by omega⟩ :=
  List.ext_getElem (by simp) fun _ _ _ => by simp

private theorem seqBatchOTSubPrefItems_eq {k : ℕ → ℕ} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (n : ℕ) (d : Desc) (ch : InputChoice (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) n d)
    {idx : ℕ} (hidx : idx < k n) :
    seqBatchOTSubPrefItems
        (encSeqBatchOTSubSaved ⟨true, idx,
          ((batchQueryEncoding k mEnc).enc 0) ((batchQueryEncoding k mEnc).rep n d 0 (ch.inputs 0)),
          ((batchQueryEncoding k mEnc).enc 1) ((batchQueryEncoding k mEnc).rep n d 1 (ch.inputs 1)),
          ch.state⟩) =
      List.ofFn fun t : Fin idx =>
        ((mEnc.enc (mEnc.rep n d (ch.inputs 0 ⟨t.val, by omega⟩ false)),
          mEnc.enc (mEnc.rep n d (ch.inputs 0 ⟨t.val, by omega⟩ true))),
         ch.inputs 1 ⟨t.val, by omega⟩) := by
  have hdec := decode_batchQueryWords_pair k mEnc n d ch
  dsimp only [seqBatchOTSubPrefItems]
  rw [decSeqBatchOTSubSaved.decode_enc]
  dsimp only [SeqBatchOTSubSaved.idx, SeqBatchOTSubSaved.q0Word, SeqBatchOTSubSaved.q1Word]
  rw [hdec.1, hdec.2, ← Fin.ofFn_take_eq_take_ofFn hidx.le,
    ← Fin.ofFn_take_eq_take_ofFn hidx.le (v := (ch.inputs 1 : Fin (k n) → Bool))]
  exact Cslib.ForMathlib.List.zip_ofFn _ _

private theorem seqBatchOTSubSuffPairs_eq {k : ℕ → ℕ} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (n : ℕ) (d : Desc) (ch : InputChoice (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) n d)
    {idx : ℕ} (hidx : idx < k n) :
    seqBatchOTSubSuffPairs
        (encSeqBatchOTSubSaved ⟨true, idx,
          ((batchQueryEncoding k mEnc).enc 0) ((batchQueryEncoding k mEnc).rep n d 0 (ch.inputs 0)),
          ((batchQueryEncoding k mEnc).enc 1) ((batchQueryEncoding k mEnc).rep n d 1 (ch.inputs 1)),
          ch.state⟩) =
      List.ofFn fun t : Fin (k n - (idx + 1)) =>
        ((mEnc.enc (mEnc.rep n d (ch.inputs 0 ⟨idx + 1 + t.val, by omega⟩ false)),
          mEnc.enc (mEnc.rep n d (ch.inputs 0 ⟨idx + 1 + t.val, by omega⟩ true))),
         ch.inputs 1 ⟨idx + 1 + t.val, by omega⟩) := by
  have hdec := decode_batchQueryWords_pair k mEnc n d ch
  dsimp only [seqBatchOTSubSuffPairs]
  rw [decSeqBatchOTSubSaved.decode_enc]
  dsimp only [SeqBatchOTSubSaved.idx, SeqBatchOTSubSaved.q0Word, SeqBatchOTSubSaved.q1Word]
  rw [hdec.1, hdec.2, list_drop_ofFn (j := idx + 1) _,
    list_drop_ofFn (j := idx + 1) (f := (ch.inputs 1 : Fin (k n) → Bool))]
  exact Cslib.ForMathlib.List.zip_ofFn _ _

private theorem seqBatchOTSubSuffItems_eq {k : ℕ → ℕ}
    (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (n : ℕ) (d : Desc) (ch : InputChoice (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) n d)
    {idx : ℕ} (hidx : idx < k n) :
    seqBatchOTSubSuffItems
        (encSeqBatchOTSubSaved ⟨true, idx,
          ((batchQueryEncoding k mEnc).enc 0) ((batchQueryEncoding k mEnc).rep n d 0 (ch.inputs 0)),
          ((batchQueryEncoding k mEnc).enc 1) ((batchQueryEncoding k mEnc).rep n d 1 (ch.inputs 1)),
          ch.state⟩) =
      List.ofFn fun t : Fin (k n - (idx + 1)) =>
        ((mEnc.enc (mEnc.rep n d (ch.inputs 0 ⟨idx + 1 + t.val, by omega⟩ false)),
          mEnc.enc (mEnc.rep n d (ch.inputs 0 ⟨idx + 1 + t.val, by omega⟩ true))),
         ch.inputs 1 ⟨idx + 1 + t.val, by omega⟩,
         cond (ch.inputs 1 ⟨idx + 1 + t.val, by omega⟩)
           (mEnc.enc (mEnc.rep n d (ch.inputs 0 ⟨idx + 1 + t.val, by omega⟩ true)))
           (mEnc.enc (mEnc.rep n d (ch.inputs 0 ⟨idx + 1 + t.val, by omega⟩ false)))) := by
  dsimp only [seqBatchOTSubSuffItems]
  rw [seqBatchOTSubSuffPairs_eq mEnc n d ch hidx, List.map_ofFn]
  rfl

private theorem bind_subCoalition_refl_apply {M : Type} {spec₂ : MultiOracleSpec}
    {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}
    (κ : (J : Finset (Fin 2)) → ((s : Fin 2) → OTIn M s) →
      PMF (((s : J) → PartyView (OTIn M) Coins₂ sc₂ s.val) × ((s : Fin 2) → OTOut M s)))
    (I : Finset (Fin 2)) (q : (s : Fin 2) → OTIn M s)
    (g : ((s : I) → PartyView (OTIn M) Coins₂ sc₂ s.val) × ((s : Fin 2) → OTOut M s) → PMF Bool) :
    ((κ (Composition.subCoalition (Function.Embedding.refl (Fin 2)) I) q).bind fun r =>
        g (fun i => r.1 ⟨i.val, Composition.mem_subCoalition.mpr i.property⟩, r.2)) =
      (κ I q).bind g := by
  have aux (J : Finset (Fin 2)) (hJ : J = I) :
      ((κ J q).bind fun r => g (fun i => r.1 ⟨i.val, hJ ▸ i.property⟩, r.2)) = (κ I q).bind g := by
    subst hJ
    rfl
  exact aux _ (Composition.subCoalition_refl I)

section SeqOTSteps

private abbrev SeqBatchOTStepDist {sp : MultiOracleSpec} (sc : Schedule 2 sp)
    (C : Fin 2 → Type) (M₀ : Type) (k : ℕ) (I : Finset (Fin 2)) (Out : Fin 2 → Type) :=
  ((i : I) → Schedule.SubCoins (fun _ => C) (seqBatchOTSchedule k M₀) i.val ×
    (Schedule.compose (fun _ => sc) (seqBatchOTSchedule k M₀)).Received i.val) ×
    ((i : Fin 2) → Out i) → ProbComp Bool

private abbrev SeqBatchOTStepFEq (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) {I : Finset (Fin 2)}
    {n : ℕ} {d : Desc} {k : ℕ} {State Out : Fin 2 → Type}
    (st : (i : Fin 2) → State i)
    (output : (s : Fin 2) → State s → (Fin k → OTOut (M n d) s) → Out s)
    (D : SeqBatchOTStepDist (sc₂ n d) (Coins₂ n d) (M n d) k I Out)
    (F : (I → List (List Bool)) → (I → List (List Bool)) → List (List Bool) → PMF Bool) : Prop :=
  ∀ (c : (i : I) → Schedule.SubCoins (fun _ => Coins₂ n d) (seqBatchOTSchedule k (M n d)) i.val)
    (r : (i : I) → (Schedule.compose (fun _ => sc₂ n d)
      (seqBatchOTSchedule k (M n d))).Received i.val)
    (ans : (i : Fin 2) → Fin k → OTOut (M n d) i),
    ProbComp.eval (D ((fun i => (c i, r i)), fun i => output i (st i) (ans i))) =
    F (fun i => (seqBatchOTCoinsRep (M := M) coins₂ n d i.val k (c i)).map (coins₂.enc i.val))
      (fun i => (seqBatchOTReceivedRep (M := M) sc₂ received₂ n d i.val k (r i)).map
        (received₂.enc i.val))
      (List.ofFn fun t : Fin k => mEnc.enc (mEnc.rep n d (ans 1 t)))

private abbrev OTDeliv (M₀ : Type) (s : Fin 2) :=
  (s' : Fin 2) → Function.Embedding.refl (Fin 2) s' = s → (otSpec M₀).Answer () s'

variable (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
  (sub : (n : ℕ) → (d : Desc) →
    Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
  (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
  (coins₂ : PartyEncoding Desc 2 Coins₂)
  (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s)

private noncomputable abbrev seqOTSimItem {n : ℕ} {d : Desc} (p : M n d × M n d) (b : Bool) :
    (List Bool × List Bool) × Bool × List Bool :=
  ((mEnc.enc (mEnc.rep n d p.1), mEnc.enc (mEnc.rep n d p.2)), b,
    cond b (mEnc.enc (mEnc.rep n d p.2)) (mEnc.enc (mEnc.rep n d p.1)))

private theorem seqBatchOT_step_F_eq {I : Finset (Fin 2)} {n : ℕ} {d : Desc} {k' : ℕ}
    {State Out : Fin 2 → Type} (st : (i : Fin 2) → State i)
    (output : (s : Fin 2) → State s → (Fin (k' + 1) → OTOut (M n d) s) → Out s)
    (D : SeqBatchOTStepDist (sc₂ n d) (Coins₂ n d) (M n d) (k' + 1) I Out)
    (F : (I → List (List Bool)) → (I → List (List Bool)) → List (List Bool) → PMF Bool)
    (hD : SeqBatchOTStepFEq mEnc coins₂ received₂ st output D F)
    (coins₀ : (s : ↥(Composition.subCoalition (Function.Embedding.refl (Fin 2)) I)) →
      Coins₂ n d s.val)
    (recv₀ : (s : ↥(Composition.subCoalition (Function.Embedding.refl (Fin 2)) I)) →
      (sc₂ n d).Received s.val)
    (ans₀ : (i : Fin 2) → OTOut (M n d) i)
    (c : (i : I) → Schedule.SubCoins (fun _ => Coins₂ n d) (seqBatchOTSchedule k' (M n d)) i.val)
    (r : (i : I) → (Schedule.compose (fun _ => sc₂ n d)
      (seqBatchOTSchedule k' (M n d))).Received i.val)
    (ans : (i : Fin 2) → Fin k' → OTOut (M n d) i) :
    ProbComp.eval (D ((fun i : I =>
        ((Composition.pushTupleRestrict (Function.Embedding.refl (Fin 2)) I coins₀ i, c i),
          Schedule.Received.append (Composition.pushScheduleReceivedRestrict
            (Function.Embedding.refl (Fin 2)) I (sc₂ n d) recv₀ i) (r i))),
        fun i => output i (st i) (Fin.cons (ans₀ i) (ans i)))) =
      F (fun i => coins₂.enc i.val (coins₂.rep n d i.val
            (coins₀ ⟨i.val, Composition.mem_subCoalition.mpr i.property⟩)) ::
          (seqBatchOTCoinsRep (M := M) coins₂ n d i.val k' (c i)).map (coins₂.enc i.val))
        (fun i => received₂.enc i.val (received₂.rep n d i.val
            (recv₀ ⟨i.val, Composition.mem_subCoalition.mpr i.property⟩)) ::
          (seqBatchOTReceivedRep (M := M) sc₂ received₂ n d i.val k' (r i)).map
            (received₂.enc i.val))
        (mEnc.enc (mEnc.rep n d (ans₀ 1)) ::
          List.ofFn fun t : Fin k' => mEnc.enc (mEnc.rep n d (ans 1 t))) := by
  let cAll : (i : I) → _ := fun i =>
    (Composition.pushTupleRestrict (Function.Embedding.refl (Fin 2)) I coins₀ i, c i)
  let rAll : (i : I) → _ := fun i => Schedule.Received.append
    (Composition.pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I (sc₂ n d)
      recv₀ i) (r i)
  rw [hD cAll rAll (fun i => Fin.cons (ans₀ i) (ans i))]
  exact congr (congr (congrArg F (funext fun _ => rfl))
    (funext fun i => (seqBatchOTReceivedRep_cons received₂ n d k' recv₀ r i).symm))
    List.ofFn_succ

private theorem list_ofFn_congr_idx {α : Type} {m₁ m₂ k : ℕ} (h : m₁ = m₂)
    (idx₁ : Fin m₁ → Fin k) (idx₂ : Fin m₂ → Fin k)
    (hidx : ∀ i (hi : i < m₁), idx₁ ⟨i, hi⟩ = idx₂ ⟨i, h ▸ hi⟩) (g : Fin k → α) :
    List.ofFn (fun t => g (idx₁ t)) = List.ofFn (fun t => g (idx₂ t)) :=
  List.ext_getElem (by simp [h]) fun i hi _ => by
    simpa [List.getElem_ofFn] using congrArg g (hidx i (by simpa using hi))

private abbrev seqOTNextSt {M : Type} {State : Fin 2 → Type}
    (st : (i : Fin 2) → State i) (ans₀ : (s : Fin 2) → OTOut M s) (i : Fin 2) :
    State i × OTDeliv M i :=
  (st i, Round.deliverOracle (spec := otSpec M) (op := ())
    (Function.Embedding.refl (Fin 2)) ans₀ i)

private abbrev seqOTNextQ {M : Type} {State : Fin 2 → Type} {k' : ℕ}
    (qStep : Fin (k' + 1) → (s : Fin 2) → State s → OTIn M s)
    (t : Fin k') (s : Fin 2) (st' : State s × OTDeliv M s) : OTIn M s :=
  qStep t.succ s st'.1

private abbrev seqOTNextOut {M : Type} {State Out : Fin 2 → Type} {k' : ℕ}
    (output : (s : Fin 2) → State s → (Fin (k' + 1) → OTOut M s) → Out s)
    (s : Fin 2) (st' : State s × OTDeliv M s) (ans : Fin k' → OTOut M s) : Out s :=
  output s st'.1 (Fin.cons (st'.2 s rfl) ans)

private theorem eval_roundEnv_seqOTSteps_eq {I : Finset (Fin 2)}
    (hSubReal : SeqBatchOTSubRealPPT encDesc mEnc sub W₂ coins₂ received₂)
    (S : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I)
    (hS : S.IsPPT (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding)
    (n : ℕ) (d : Desc) (j k : ℕ) (hj : j < k) {State Out : Fin 2 → Type}
    (q0 : Fin k → M n d × M n d) (q1 : Fin k → Bool) (st : (i : Fin 2) → State i)
    (qStep : Fin k → (s : Fin 2) → State s → OTIn (M n d) s)
    (hq : ∀ t s, qStep t s (st s) = Fin.cases (q0 t) (fun _ => q1 t) s)
    (output : (s : Fin 2) → State s → (Fin k → OTOut (M n d) s) → Out s)
    (D : SeqBatchOTStepDist (sc₂ n d) (Coins₂ n d) (M n d) k I Out)
    (F : (I → List (List Bool)) → (I → List (List Bool)) → List (List Bool) → PMF Bool)
    (hD : SeqBatchOTStepFEq mEnc coins₂ received₂ st output D F)
    (κ : (J : Finset (Fin 2)) → ((s : Fin 2) → OTIn (M n d) s) →
      PMF (((s : J) → PartyView (OTIn (M n d)) (Coins₂ n d) (sc₂ n d) s.val) ×
        ((s : Fin 2) → OTOut (M n d) s))) :
    (ProbComp.eval ((List.ofFn fun t : Fin j =>
        ((mEnc.enc (mEnc.rep n d (q0 ⟨t.val, by omega⟩).1),
          mEnc.enc (mEnc.rep n d (q0 ⟨t.val, by omega⟩).2)),
         q1 ⟨t.val, by omega⟩)).mapM fun item => runSingleSubRealWord encDesc Finset.univ
        (pptWordExt (IsPPTOn.map hSubReal ComputableInPolyTime.id'.encoding_comp))
        (n, d, item))).bind (fun prefRes =>
      (κ I (Fin.cases (q0 ⟨j, hj⟩) (fun _ => q1 ⟨j, hj⟩))).bind (fun r =>
        (ProbComp.eval ((List.ofFn fun t : Fin (k - (j + 1)) =>
            ((mEnc.enc (mEnc.rep n d (q0 ⟨j + 1 + t.val, by omega⟩).1),
              mEnc.enc (mEnc.rep n d (q0 ⟨j + 1 + t.val, by omega⟩).2)),
             q1 ⟨j + 1 + t.val, by omega⟩, cond (q1 ⟨j + 1 + t.val, by omega⟩)
               (mEnc.enc (mEnc.rep n d (q0 ⟨j + 1 + t.val, by omega⟩).2))
               (mEnc.enc (mEnc.rep n d (q0 ⟨j + 1 + t.val, by omega⟩).1)))).mapM
            fun item => runSingleSubSimWord encDesc I
              (pptWordExt (hS.map ComputableInPolyTime.id'.encoding_comp)) (n, d, item))).bind
          fun suffRes =>
            F (fun i => prefRes.map (fun p => p.coinsJ ⟨i.val, Finset.mem_univ _⟩) ++
                  coins₂.enc i.val (coins₂.rep n d i.val (r.1 i).coins) ::
                  suffRes.map (fun s => s.coinsJ i))
              (fun i => prefRes.map (fun p => p.recvJ ⟨i.val, Finset.mem_univ _⟩) ++
                  received₂.enc i.val (received₂.rep n d i.val (r.1 i).received) ::
                  suffRes.map (fun s => s.recvJ i))
              (prefRes.map (fun p => p.out1) ++ mEnc.enc (mEnc.rep n d (r.2 1)) ::
                List.ofFn fun t : Fin (k - (j + 1)) => cond (q1 ⟨j + 1 + t.val, by omega⟩)
                  (mEnc.enc (mEnc.rep n d (q0 ⟨j + 1 + t.val, by omega⟩).2))
                  (mEnc.enc (mEnc.rep n d (q0 ⟨j + 1 + t.val, by omega⟩).1))))) =
    (Composition.roundEnv (otWorld (M n d)) (fun _ J => liftSingleOTSim mEnc sub W₂ S J n d)
        (fun _ J q => (sub n d).realJoint (W₂ n d) J q) I
        (seqOTSteps k qStep output) j st D).bind
      (Composition.roundGame fun _ J q => κ J q) := by
  induction j generalizing k State q0 q1 st qStep output D F with
  | zero =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [List.ofFn_zero, List.mapM_nil, ProbComp.eval_pure, PMF.pure_bind,
      seqOTSteps, Composition.roundEnv, Composition.roundGame, PMF.pure_bind]
    simp only [List.map_nil, List.nil_append, Sum.elim_inr, Composition.roundDistinguisher,
      show (fun s => qStep 0 s (st (Function.Embedding.refl (Fin 2) s))) =
        Fin.cases (q0 0) (fun _ => q1 0) from funext fun s => hq 0 s]
    refine (bind_subCoalition_refl_apply κ I (Fin.cases (q0 0) (fun _ => q1 0)) _).symm.trans
      (congrArg (PMF.bind _) (funext fun r => ?_))
    let nextSt := seqOTNextSt st r.2
    let items := List.ofFn fun t : Fin k' => seqOTSimItem mEnc (q0 t.succ) (q1 t.succ)
    let ansI := fun (i : I) (t : Fin k') =>
      otOutputs (Fin.cases (q0 t.succ) (fun _ => q1 t.succ)) i.val
    have heval := eval_mapM_seqOTSim encDesc mEnc sub W₂ coins₂ received₂ I S
      (pptWordExt (hS.map ComputableInPolyTime.id'.encoding_comp)) n d k' (seqOTNextQ qStep)
      (seqOTNextOut output) (fun i : I => nextSt i.val) ansI items List.length_ofFn (fun t => by
        simp only [items, Fin.cast, List.get_eq_getElem, List.getElem_ofFn, Fin.eta]
        exact eval_runSingleSubSimWord mEnc sub coins₂ received₂ S _ n d
          (fun q a => by
            have h := eval_pptWordExt (hS.map ComputableInPolyTime.id'.encoding_comp) ⟨n, d, q, a⟩
            simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def] at h
            exact h.trans rfl)
          (fun s : I => seqOTNextQ qStep t s.val (nextSt s.val)) (fun s : I => ansI s t) _ _ _ _
          (fun _ => by
            simp only [seqOTNextQ, nextSt, hq t.succ 0]
            rfl)
          (fun _ => by
            simp only [seqOTNextQ, nextSt, hq t.succ 0]
            rfl)
          (fun _ => by
            simp only [seqOTNextQ, nextSt, hq t.succ 1]
            rfl)
          (fun _ => by
            dsimp only [ansI]
            cases q1 t.succ <;> rfl))
      (fun cs rs => F
        (fun i => coins₂.enc i.val (coins₂.rep n d i.val (r.1 ⟨i.val,
          Composition.mem_subCoalition.mpr i.property⟩).coins) :: cs i)
        (fun i => received₂.enc i.val (received₂.rep n d i.val (r.1 ⟨i.val,
          Composition.mem_subCoalition.mpr i.property⟩).received) :: rs i)
        (mEnc.enc (mEnc.rep n d (r.2 1)) :: List.ofFn fun t : Fin k' =>
          (seqOTSimItem mEnc (q0 t.succ) (q1 t.succ)).2.2))
    rw [ProbComp.eval_bind, Composition.eval_kernelProg,
      ← Composition.evalWith_bind_expandSimSteps_eq_kernelRun, evalWith_seqOTSteps,
      PMF.bind_bind, PMF.pure_bind, PMF.bind_map]
    have hans : (fun i : I => seqOTReceived k' i.val (ansI i)) = I.restrict fun i =>
        seqOTReceived k' i fun j => otOutputs (fun s => qStep j.succ s (st s)) i := funext fun i =>
      congrArg (seqOTReceived k' i.val) (funext fun t =>
        congrArg (fun q => otOutputs q i.val) (funext fun s => (hq t.succ s).symm))
    have hstep := congrArg (fun p => p.bind id) heval
    simp only [PMF.bind_map, hans] at hstep
    have hidxSwap {α : Type} (g : Fin k'.succ → α) := list_ofFn_congr_idx (by omega)
      (fun t : Fin (k'.succ - 1) => (⟨0 + 1 + t.val, by omega⟩ : Fin k'.succ))
      (fun t : Fin k' => t.succ) (fun _ _ => Fin.ext (by
        dsimp only [Fin.val_succ]
        omega)) g
    rw [hidxSwap (fun t => seqOTSimItem mEnc (q0 t) (q1 t)),
      hidxSwap (fun t => (seqOTSimItem mEnc (q0 t) (q1 t)).2.2)]
    refine hstep.trans (congrArg (PMF.bind _) (funext fun res => ?_))
    have houtAt : (fun i => (seqOTSteps k' (seqOTNextQ qStep) (seqOTNextOut output)).outputAt i
          (nextSt i) (seqOTReceived k' i fun t =>
            otOutputs (fun s => seqOTNextQ qStep t s (nextSt s)) i)) =
        fun i => output i (st i) (Fin.cons (r.2 i) fun t =>
          otOutputs (Fin.cases (q0 t.succ) (fun _ => q1 t.succ)) i) := funext fun i => by
      rw [outputAt_seqOTSteps]
      exact congrArg (output i (st i)) (congrArg (@Fin.cons k' (fun _ => OTOut (M n d) i) _)
        (funext fun t => congrArg (fun q => otOutputs q i) (funext fun s => hq t.succ s)))
    dsimp only [Function.comp_apply]
    rw [houtAt, seqBatchOT_step_F_eq mEnc coins₂ received₂ st output D F hD
      (fun s => (r.1 s).coins) (fun s => (r.1 s).received) r.2 (fun i => (res i).1)
      (fun i => (res i).2)]
    exact congrArg (F _ _) (congrArg (mEnc.enc (mEnc.rep n d (r.2 1)) :: ·)
      (congrArg List.ofFn (funext fun t => by cases q1 t.succ <;> rfl)))
  | succ j' ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hj' : j' < k' := Nat.succ_lt_succ_iff.mp hj
    rw [List.ofFn_succ, List.mapM_cons]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      List.map_cons, List.cons_append, Fin.val_zero]
    let qFirst : (s : Fin 2) → OTIn (M n d) s :=
      Fin.cases (q0 ⟨0, Nat.zero_lt_succ k'⟩) (fun _ => q1 ⟨0, Nat.zero_lt_succ k'⟩)
    have hqFirst := eval_runSingleSubRealWord mEnc sub W₂ coins₂ received₂ _ n d
      (fun q => by
        simpa only [ProbComp.eval_map, Protocol.eval_realJointProg, PMF.map_comp,
          Function.comp_def] using
          eval_pptWordExt (hSubReal.map ComputableInPolyTime.id'.encoding_comp) ⟨n, d, q⟩)
      Finset.univ qFirst
    rw [show qFirst 0 = q0 ⟨0, Nat.zero_lt_succ k'⟩ from rfl,
      show qFirst 1 = q1 ⟨0, Nat.zero_lt_succ k'⟩ from rfl] at hqFirst
    rw [hqFirst, PMF.bind_map]
    conv_rhs =>
      rw [seqOTSteps, Composition.roundEnv, PMF.bind_bind,
        show (fun s => qStep 0 s (st (Function.Embedding.refl (Fin 2) s))) = qFirst from
          funext fun s => hq 0 s,
        ← realJoint_univ_map_restrict (sub n d) (W₂ n d)
          (Composition.subCoalition (Function.Embedding.refl (Fin 2)) I) qFirst, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun r₀ => ?_)
    let r₀U := fun s : Fin 2 => r₀.1 ⟨s, Finset.mem_univ s⟩
    let nextSt := seqOTNextSt st r₀.2
    let F' (cs rs : I → List (List Bool)) (os : List (List Bool)) : PMF Bool := F
        (fun i => coins₂.enc i.val (coins₂.rep n d i.val (r₀U i.val).coins) :: cs i)
        (fun i => received₂.enc i.val (received₂.rep n d i.val (r₀U i.val).received) :: rs i)
        (mEnc.enc (mEnc.rep n d (r₀.2 1)) :: os)
    have hih := ih k' hj' (fun t => q0 t.succ) (fun t => q1 t.succ) nextSt (seqOTNextQ qStep)
      (fun t s => hq t.succ s) (seqOTNextOut output)
      (fun res => D (fun i : I => ((Composition.pushTupleRestrict (Function.Embedding.refl (Fin 2))
          I (fun s => (r₀U s.val).coins) i, (res.1 i).1),
        Schedule.Received.append (Composition.pushScheduleReceivedRestrict
          (Function.Embedding.refl (Fin 2)) I (sc₂ n d) (fun s => (r₀U s.val).received) i)
          (res.1 i).2), res.2))
      F' (fun c r ans => seqBatchOT_step_F_eq mEnc coins₂ received₂ st output D F hD
        (fun s => (r₀U s.val).coins) (fun s => (r₀U s.val).received) r₀.2 c r ans)
    let hsuff {α : Type} (g : Fin k'.succ → α) := list_ofFn_congr_idx (by omega)
      (fun t : Fin (k' - (j' + 1)) => (⟨j' + 1 + t.val, by omega⟩ : Fin k').succ)
      (fun t : Fin (k'.succ - (j' + 1 + 1)) => ⟨j' + 1 + 1 + t.val, by omega⟩)
      (fun _ _ => Fin.ext (by
        dsimp only [Fin.val_succ]
        omega)) g
    dsimp only [Function.comp_apply, F', nextSt, seqOTNextSt, seqOTNextQ, seqOTNextOut] at hih ⊢
    rw [hsuff (fun t => seqOTSimItem mEnc (q0 t) (q1 t)),
      hsuff (fun t => (seqOTSimItem mEnc (q0 t) (q1 t)).2.2),
      show (⟨j', hj'⟩ : Fin k').succ = ⟨j' + 1, hj⟩ from Fin.ext rfl] at hih
    exact hih

end SeqOTSteps

private theorem eval_seqBatchOTSubEnv_choose_bind_eq (k : ℕ → ℕ)
    (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) (I : Finset (Fin 2))
    (S : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I)
    (hS : S.IsPPT (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding)
    (hSubReal : SeqBatchOTSubRealPPT encDesc mEnc sub W₂ coins₂ received₂)
    (Z : Environment (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) I)
    (hZ : Environment.IsPPT (batchSubEncoding k mEnc coins₂ received₂).toEncoding Z)
    (n : ℕ) (d : Desc) (ch : InputChoice (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) n d)
    (κ : (J : Finset (Fin 2)) → ((s : Fin 2) → OTIn (M n d) s) →
      PMF (((s : J) → PartyView (OTIn (M n d)) (Coins₂ n d) (sc₂ n d) s.val) ×
        ((s : Fin 2) → OTOut (M n d) s))) :
    ((ProbComp.eval (sampleDyadicIndex (k n))).bind fun idx =>
      if hidx : idx < k n then
        (κ I (Fin.cases (ch.inputs 0 ⟨idx, hidx⟩ false, ch.inputs 0 ⟨idx, hidx⟩ true)
            fun _ => ch.inputs 1 ⟨idx, hidx⟩)).bind fun r =>
          ProbComp.eval ((seqBatchOTSubEnv k mEnc sub W₂ coins₂ received₂ I (some S)
              hSubReal Z hZ).guess n d (encSeqBatchOTSubSaved ⟨true, idx,
              ((batchQueryEncoding k mEnc).enc 0)
                ((batchQueryEncoding k mEnc).rep n d 0 (ch.inputs 0)),
              ((batchQueryEncoding k mEnc).enc 1)
                ((batchQueryEncoding k mEnc).rep n d 1 (ch.inputs 1)),
              ch.state⟩) r)
      else
        (κ I (defaultOTIn mEnc n d)).bind fun r =>
          ProbComp.eval ((seqBatchOTSubEnv k mEnc sub W₂ coins₂ received₂ I (some S)
              hSubReal Z hZ).guess n d (encSeqBatchOTSubSaved ⟨false, idx, [], [], []⟩) r)) =
    (PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind fun idx =>
      if idx.val < k n then
        (composeRoundEnv (seqBatchOT (k n) (M n d)) (otWorld (M n d)) (W₂ n d)
            (fun _ => sub n d) (fun _ J => liftSingleOTSim mEnc sub W₂ S J n d)
            I ch.inputs (Z.guess n d ch.state) idx.val).bind
          (Composition.roundGame fun _ J q => κ J q)
      else PMF.pure false := by
  rw [eval_sampleDyadicIndex, PMF.bind_map]
  refine congrArg (PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind (funext fun idx => ?_)
  dsimp only [Function.comp_apply]
  by_cases hidx : idx.val < k n
  · simp only [hidx, ↓reduceDIte, ↓reduceIte, seqBatchOTSubEnv, seqBatchOTSubGuess]
    rw [decSeqBatchOTSubSaved.decode_enc]
    simp only [↓reduceIte, ProbComp.eval_bind, optSingleSimExt_some mEnc coins₂ received₂ S hS,
      seqBatchOTSubPrefItems_eq mEnc n d ch hidx, seqBatchOTSubSuffItems_eq mEnc n d ch hidx]
    let q0 := fun t : Fin (k n) => (ch.inputs 0 t false, ch.inputs 0 t true)
    let q1 := fun t : Fin (k n) => ch.inputs 1 t
    let qW := fun i : Fin 2 => (batchQueryEncoding k mEnc).enc i
      ((batchQueryEncoding k mEnc).rep n d i (ch.inputs i))
    let F (cs rs : I → List (List Bool)) (os : List (List Bool)) : PMF Bool :=
      ProbComp.eval (pptBoolExt hZ.guess ((encProd encUnary (encProd encBits (encProd encBits
        (encProd encBits encBits)))) (n, encDesc d, ch.state,
          (encPi encBits) (fun i : I => encSubViewWords
            ⟨if i.val = 0 then qW 0 else qW 1, encList encBits (cs i), encList encBits (rs i)⟩),
          (encPi encBits) ((Fin.cases (encUnit ()) fun _ => encList encBits os) :
            Fin 2 → List Bool))))
    have hsplit := eval_roundEnv_seqOTSteps_eq mEnc sub W₂ coins₂ received₂ hSubReal S hS n d
      idx.val (k n) hidx
      (Out := fun s => (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub).Out n d s)
      q0 q1 (fun i => (ch.inputs i, ())) (fun j s st => batchOTQueryAt j s st.1)
      (fun t s => by fin_cases s <;> rfl) (fun s _ ans => batchOTAnswerOfRounds s ans)
      (fun res => Z.guess n d ch.state
        (fun i : I => ⟨ch.inputs i.val, ((), (res.1 i).1), (res.1 i).2⟩, res.2))
      F (fun c r ans => by
        refine (eval_pptBoolExt hZ.guess ⟨n, d, ch.state,
            fun i => ⟨ch.inputs i.val, ((), c i), r i⟩,
            fun i => batchOTAnswerOfRounds i (ans i)⟩).symm.trans
          (congrArg (fun w => ProbComp.eval (pptBoolExt hZ.guess w)) ?_)
        simp only [encGuessInput_apply, Turing.MultiTapeTM.encProd_apply,
          Turing.MultiTapeTM.encBits_apply, encCoalition_eq_encPi, encAll_eq_encPi]
        refine congrArg (fun w => delimit (encUnary n) ++
            (delimit (encDesc d) ++ (delimit ch.state ++ w)))
          (congrArg₂ (fun u v : List Bool => delimit u ++ v) ?_ ?_)
        · refine congrArg (encPi (Index := I) encBits) (funext fun i => ?_)
          rcases i with ⟨i, _⟩
          fin_cases i
          · refine congrArg encSubViewWords (congr (congr (congrArg SubViewWords.mk rfl)
              (encList_eq_encList_bits_map (coins₂.enc 0) _))
              (encList_eq_encList_bits_map (received₂.enc 0) _))
          · refine congrArg encSubViewWords (congr (congr (congrArg SubViewWords.mk rfl)
              (encList_eq_encList_bits_map (coins₂.enc 1) _))
              (encList_eq_encList_bits_map (received₂.enc 1) _))
        · refine congrArg (encPi (Index := Fin 2) encBits) (funext fun s => ?_)
          fin_cases s
          · rfl
          · change encList mEnc.enc (List.ofFn fun t : Fin (k n) =>
                mEnc.rep n d (batchOTAnswerOfRounds 1 (ans 1) t)) = _
            rw [encList_eq_encList_bits_map mEnc.enc, List.map_ofFn]
            rfl)
      κ
    rw [composeRoundEnv, seqBatchOT, ProbComp.eval_pi_pure, PMF.pure_bind]
    refine Eq.trans ?_ hsplit
    pmf_swap
    dsimp only [F, seqBatchOTSubGuessArg]
    rw [decSeqBatchOTSubSaved.decode_enc, seqBatchOTSubSuffPairs_eq mEnc n d ch hidx, List.map_ofFn]
    rfl
  · simp only [hidx, ↓reduceDIte, ↓reduceIte, seqBatchOTSubEnv, seqBatchOTSubGuess]
    rw [decSeqBatchOTSubSaved.decode_enc]
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]

end PrivateSeqLemmas

/-- Distributional equivalence between running `seqBatchOTSubEnv` (for total PPT `S`,
`d`-independent `k`, and any single-OT kernel `κ`) and the uniform `Fin (dyadicSize (k n))`
mixture over `seqBatchOT` hybrid steps, returning `PMF.pure false` when `idx.val ≥ k n`. -/
theorem eval_seqBatchOTSubEnv_eq {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : ℕ → Desc → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) (I : Finset (Fin 2))
    (S : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I)
    (hS : S.IsPPT (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding)
    (hSubReal : SeqBatchOTSubRealPPT encDesc mEnc sub W₂ coins₂ received₂)
    (Z : Environment (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) I)
    (hZ : Environment.IsPPT (batchSubEncoding k mEnc coins₂ received₂).toEncoding Z)
    (setup : ℕ → PMF Desc) (n : ℕ)
    (κ : (d : Desc) → (J : Finset (Fin 2)) → ((s : Fin 2) → OTIn (M n d) s) →
      PMF (((s : J) → PartyView (OTIn (M n d)) (Coins₂ n d) (sc₂ n d) s.val) ×
        ((s : Fin 2) → OTOut (M n d) s))) :
    ((setup n).bind fun d =>
        (ProbComp.eval ((seqBatchOTSubEnv k mEnc sub W₂ coins₂ received₂ I (some S)
            hSubReal Z hZ).choose n d)).bind fun ch =>
          (κ d I ch.inputs).bind fun r =>
            ProbComp.eval ((seqBatchOTSubEnv k mEnc sub W₂ coins₂ received₂ I (some S)
                hSubReal Z hZ).guess n d ch.state r)) =
      (PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind fun idx =>
        if idx.val < k n then
          (setup n).bind fun d => (ProbComp.eval (Z.choose n d)).bind fun ch =>
            (composeRoundEnv (seqBatchOT (k n) (M n d)) (otWorld (M n d)) (W₂ n d)
                (fun _ => sub n d) (fun _ J => liftSingleOTSim mEnc sub W₂ S J n d)
                I ch.inputs (Z.guess n d ch.state) idx.val).bind
              (Composition.roundGame fun _ J q => κ d J q)
        else PMF.pure false := by
  calc
    _ = (setup n).bind fun d => (ProbComp.eval (Z.choose n d)).bind fun ch =>
        (PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind fun idx =>
          if idx.val < k n then
            (composeRoundEnv (seqBatchOT (k n) (M n d)) (otWorld (M n d)) (W₂ n d)
                (fun _ => sub n d) (fun _ J => liftSingleOTSim mEnc sub W₂ S J n d)
                I ch.inputs (Z.guess n d ch.state) idx.val).bind
              (Composition.roundGame fun _ J q => κ d J q)
          else PMF.pure false := by
      refine congrArg (setup n).bind (funext fun d => ?_)
      dsimp only [seqBatchOTSubEnv, seqBatchOTSubChoose]
      simp only [ProbComp.eval_bind, PMF.bind_bind]
      refine congrArg (ProbComp.eval (Z.choose n d)).bind (funext fun ch => ?_)
      rw [← eval_seqBatchOTSubEnv_choose_bind_eq k mEnc sub W₂ coins₂ received₂ I S hS hSubReal
        Z hZ n d ch (κ d)]
      refine congrArg (ProbComp.eval (sampleDyadicIndex (k n))).bind (funext fun idx => ?_)
      by_cases hidx : idx < k n <;>
        simp only [hidx, ↓reduceDIte, ProbComp.eval_pure, PMF.pure_bind] <;> rfl
    _ = _ := by
      rw [congrArg (setup n).bind (funext fun d => PMF.bind_comm _ _ _), PMF.bind_comm]
      refine congrArg (PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind (funext fun idx => ?_)
      by_cases hidx : idx.val < k n <;> simp only [hidx, ↓reduceIte, PMF.bind_const]

/-- Concrete advantage bound comparing sequential `seqBatchOT` with `seqBatchOTSubEnv`:
the security advantage of `seqBatchOTComposedFamily` against `Z` is at most `dyadicSize (k n)`
times the advantage of `seqBatchOTSingleFamily` against `seqBatchOTSubEnv`. -/
theorem advantage_seqBatchOT_le_mul {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) (setup : ℕ → PMF Desc)
    (I : Finset (Fin 2)) (S : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I)
    (hS : S.IsPPT (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding)
    (hSubReal : SeqBatchOTSubRealPPT encDesc mEnc sub W₂ coins₂ received₂)
    (Z : Environment (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) I)
    (hZ : Environment.IsPPT (batchSubEncoding k mEnc coins₂ received₂).toEncoding Z) (n : ℕ) :
    Game.advantage ((seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub).realGame W₂ setup I Z n)
        ((seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub).idealGame
          (fun n d => batchOTFunctionality (k n) (M n d)) setup I
          (seqBatchOTComposedSimFamily k mEnc sub W₂ S) Z n) ≤
      (dyadicSize (k n) : NNReal) * Game.advantage
        ((seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub).realGame W₂ setup I
          (seqBatchOTSubEnv k mEnc sub W₂ coins₂ received₂ I (some S) hSubReal Z hZ) n)
        ((seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub).idealGame
          (fun n d => otFunctionality (M n d)) setup I S
          (seqBatchOTSubEnv k mEnc sub W₂ coins₂ received₂ I (some S) hSubReal Z hZ) n) := by
  let games (j : ℕ) : Game := (setup n).bind fun d => (ProbComp.eval (Z.choose n d)).bind fun ch =>
    (composeRoundEnv (seqBatchOT (k n) (M n d)) (otWorld (M n d)) (W₂ n d)
        (fun _ => sub n d) (fun _ J => liftSingleOTSim mEnc sub W₂ S J n d)
        I ch.inputs (Z.guess n d ch.state) j).bind
      (Composition.roundGame fun _ J q => ProbComp.eval
        (idealJoint (otWorld (M n d) ()) J (liftSingleOTSim mEnc sub W₂ S J n d) q))
  have h0 : games 0 = (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub).idealGame
      (fun n d => batchOTFunctionality (k n) (M n d)) setup I
      (seqBatchOTComposedSimFamily k mEnc sub W₂ S) Z n := by
    dsimp only [games, ProtocolFamily.idealGame, seqBatchOTComposedSimFamily]
    refine congrArg (setup n).bind (funext fun d => congrArg _ (funext fun ch => ?_))
    rw [composeRoundEnv_zero_bind_roundGame,
      ← (perfectSemiHonestPrivate_seqBatchOT (k n) (M n d)) I ch.inputs, ← ProbComp.eval_bind]
    exact ((eval_idealJoint_composeSim_bind (seqBatchOT (k n) (M n d))
      (batchOTFunctionality (k n) (M n d)) I (seqBatchOTSim (k n) (M n d) I)
      (fun _ J => liftSingleOTSim mEnc sub W₂ S J n d) ch.inputs (Z.guess n d ch.state)).symm.trans
      (ProbComp.eval_bind _ _))
  have hkGame : games (k n) =
      (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub).realGame W₂ setup I Z n := by
    dsimp only [games, ProtocolFamily.realGame, seqBatchOTComposedFamily]
    exact congrArg (setup n).bind (funext fun d => congrArg _ (funext fun ch =>
      composeRoundEnv_bind_roundGame_of_oracleRounds_le _ _ _ _ _ _ _ _ _
        (oracleRounds_seqBatchOTSchedule (k n) (M n d)).le))
  have havg := Game.advantage_hybrid_average games (k n) (dyadicSize (k n)) (lt_dyadicSize (k n)).le
  rw [h0, hkGame] at havg
  have hL : ((PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind fun idx =>
        if idx.val < k n then games idx.val else PMF.pure false) =
      (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub).idealGame
        (fun n d => otFunctionality (M n d)) setup I S
        (seqBatchOTSubEnv k mEnc sub W₂ coins₂ received₂ I (some S) hSubReal Z hZ) n := by
    rw [← eval_seqBatchOTSubEnv_eq k mEnc sub W₂ coins₂ received₂ I S hS hSubReal Z hZ setup n
      (fun d J q => ProbComp.eval (idealJoint (otWorld (M n d) ()) J
        (liftSingleOTSim mEnc sub W₂ S J n d) q))]
    refine congrArg (setup n).bind (funext fun d => congrArg _ (funext fun ch => ?_))
    rw [show ProbComp.eval (idealJoint (otWorld (M n d) ()) I
        (liftSingleOTSim mEnc sub W₂ S I n d) ch.inputs) =
      ProbComp.eval (idealJoint (otFunctionality (M n d)) I (S n d) ch.inputs) from by
      simp only [idealJoint, otWorld, ProbComp.eval_bind, ProbComp.eval_pure]
      exact congrArg (PMF.bind _) (funext fun _ =>
        eval_liftSingleOTSim_refl mEnc sub W₂ S n d rfl _ _ _)]
    rfl
  have hR : ((PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind fun idx =>
        if idx.val < k n then games (idx.val + 1) else PMF.pure false) =
      (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub).realGame W₂ setup I
        (seqBatchOTSubEnv k mEnc sub W₂ coins₂ received₂ I (some S) hSubReal Z hZ) n := by
    refine Eq.trans ?_ (eval_seqBatchOTSubEnv_eq k mEnc sub W₂ coins₂ received₂ I S hS hSubReal
      Z hZ setup n (fun d J q => (sub n d).realJoint (W₂ n d) J q)).symm
    refine congrArg (PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind (funext fun idx => ?_)
    split_ifs with hlt
    · exact congrArg (setup n).bind (funext fun d => congrArg _ (funext fun ch =>
        composeRoundEnv_succ_bind_roundGame _ _ _ _ _ _ _ _ idx.val))
    · rfl
  rw [hL, hR, Game.advantage_comm] at havg
  rw [havg, Game.advantage_comm]

/-- Sequential composition of semi-honest single-OT protocols realizes `batchOTFunctionality`
(original composition infrastructure supporting `#6045` and `#5293`, not tied to a single cited
theorem): under stand-alone static-coalition semi-honest security against uniform strict-PPT
two-stage environments with `SubViewWords` view encodings, `d`-independent
`PolynomiallyBounded k` (padded via `dyadicSize (k n)`), and joint single-OT real execution PPT
`hSubReal`, `seqBatchOTComposedFamily` realizes `batchOTFunctionality` in `W₂`. -/
theorem ProtocolFamily.SemiHonestSecure.seqBatchOT {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) (hk : PolynomiallyBounded k)
    {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : ℕ → Desc → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) (setup : ℕ → PMF Desc)
    (I : Finset (Fin 2)) (hSubReal : SeqBatchOTSubRealPPT encDesc mEnc sub W₂ coins₂ received₂)
    (hSubSec : (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub).SemiHonestSecure W₂
      (fun n d => otFunctionality (M n d)) setup I
      (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding) :
    (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub).SemiHonestSecure W₂
      (fun n d => batchOTFunctionality (k n) (M n d)) setup I
      (batchSubEncoding (sub := sub) k mEnc coins₂ received₂).toEncoding := by
  obtain ⟨S, hS, hInd⟩ := hSubSec
  refine ⟨seqBatchOTComposedSimFamily k mEnc sub W₂ S,
    isPPT_seqBatchOTComposedSimFamily k mEnc sub W₂ coins₂ received₂ hS, fun Z hZ => ?_⟩
  have hSubNeg := hInd _ (isPPT_seqBatchOTSubEnv k mEnc sub W₂ coins₂ received₂ I (some S)
    hSubReal Z hZ)
  have hDyadic := dyadicSize_polynomiallyBounded.comp hk
  negligible using fun n =>
    advantage_seqBatchOT_le_mul k mEnc sub W₂ coins₂ received₂ setup I S hS hSubReal Z hZ n

end SeqBatchOTSubEnv

section SeqBatchOTComposition

section SeqBatchOTHelpers

variable {Desc : Type} {encDesc : Desc ↪ List Bool} {M : ℕ → Desc → Type}
  {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
  {Coins₂ : ℕ → Desc → Fin 2 → Type}

private theorem eval_expandSimSteps_seqOTSteps {M₀ : Type} {sp : MultiOracleSpec}
    {sc₀ : Schedule 2 sp} {C₀ : Fin 2 → Type} {Out State : Fin 2 → Type}
    (S_a S_b : Unit → (K : Finset (Fin 2)) →
      CoalitionSimulator sc₀ (OTIn M₀) C₀ (OTOut M₀) K) (J : Finset (Fin 2))
    (hSim : ∀ q o, ProbComp.eval (S_a () J q o) = ProbComp.eval (S_b () J q o)) (k : ℕ)
    (qStep : Fin k → (s : Fin 2) → State s → OTIn M₀ s)
    (output : (s : Fin 2) → State s → (Fin k → OTOut M₀ s) → Out s)
    (stJ : (i : J) → State i.val) (recv₁ : (i : J) → (seqBatchOTSchedule k M₀).Received i.val) :
    ProbComp.eval (Composition.expandSimSteps S_a J (seqOTSteps k qStep output) stJ recv₁) =
      ProbComp.eval (Composition.expandSimSteps S_b J (seqOTSteps k qStep output) stJ recv₁) := by
  induction k generalizing State with
  | zero => rfl
  | succ k' ih =>
    dsimp only [seqOTSteps, Composition.expandSimSteps]
    simp only [ProbComp.eval_bind]
    have hK (K : Finset (Fin 2)) (hK : K = J) q o :
        ProbComp.eval (S_a () K q o) = ProbComp.eval (S_b () K q o) := by
      subst hK
      exact hSim q o
    rw [hK _ (Composition.subCoalition_refl J) _ _]
    exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind · _) (ih _ _ _ _))

section SeqBatchOTLiftHelpers

variable (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
  (sub : (n : ℕ) → (d : Desc) →
    Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
  (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))

private theorem eval_liftSingleOTSim_pmf {J : Finset (Fin 2)}
    (S₂ : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) J)
    (n : ℕ) (d : Desc) (q : (i : J) → OTIn (M n d) i.val) (o : (i : J) → OTOut (M n d) i.val) :
    ProbComp.eval (liftSingleOTSim mEnc sub W₂ S₂ J n d q o) = ProbComp.eval (S₂ n d q o) := by
  rw [← PMF.bind_pure (ProbComp.eval (liftSingleOTSim mEnc sub W₂ S₂ J n d q o)),
    ← PMF.bind_pure (ProbComp.eval (S₂ n d q o))]
  exact eval_liftSingleOTSim_refl mEnc sub W₂ S₂ n d rfl q o PMF.pure

private theorem eval_composeSim_seqBatchOTComposedSimFamily_eq (k : ℕ → ℕ)
    (S₂ : (J : Finset (Fin 2)) → SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) J)
    (J : Finset (Fin 2)) (n : ℕ) (d : Desc)
    (x : (i : J) → (batchOTSpec (k n) (M n d)).Query () i.val)
    (y : (i : J) → (batchOTSpec (k n) (M n d)).Answer () i.val) :
    ProbComp.eval ((seqBatchOTComposedSimFamily k mEnc sub W₂ (S₂ J) n d) x y) =
      ProbComp.eval (composeSim (seqBatchOT (k n) (M n d)) (seqBatchOTSim (k n) (M n d) J)
        (fun _ K => S₂ K n d) x y) := by
  dsimp only [seqBatchOTComposedSimFamily, composeSim, seqBatchOT]
  simp only [ProbComp.eval_bind]
  exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind · _)
    (eval_expandSimSteps_seqOTSteps (fun _ K => liftSingleOTSim mEnc sub W₂ (S₂ J) K n d)
      (fun _ K => S₂ K n d) J (eval_liftSingleOTSim_pmf mEnc sub W₂ (S₂ J) n d) (k n) _ _ _ _))

private theorem eval_roundEnv_seqOTSteps_lift_eq
    (S₂ : (J : Finset (Fin 2)) → SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) J)
    (J : Finset (Fin 2)) (n d : _)
    (κ : (J : Finset (Fin 2)) → ((s : Fin 2) → OTIn (M n d) s) →
      PMF (((s : J) → PartyView (OTIn (M n d)) (Coins₂ n d) (sc₂ n d) s.val) ×
        ((s : Fin 2) → OTOut (M n d) s)))
    (k j : ℕ) {State Out : Fin 2 → Type}
    (qStep : Fin k → (s : Fin 2) → State s → OTIn (M n d) s)
    (output : (s : Fin 2) → State s → (Fin k → OTOut (M n d) s) → Out s)
    (st : (i : Fin 2) → State i)
    (D : ((i : J) → Schedule.SubCoins (fun _ => Coins₂ n d) (seqBatchOTSchedule k (M n d)) i.val ×
        (Schedule.compose (fun _ => sc₂ n d) (seqBatchOTSchedule k (M n d))).Received i.val) ×
      ((i : Fin 2) → Out i) → ProbComp Bool) :
    (Composition.roundEnv (otWorld (M n d)) (fun _ K => liftSingleOTSim mEnc sub W₂ (S₂ J) K n d)
        (fun _ K q => (sub n d).realJoint (W₂ n d) K q) J (seqOTSteps k qStep output) j st D).bind
      (Composition.roundGame fun _ K q => κ K q) =
    (Composition.roundEnv (otWorld (M n d)) (fun _ K => S₂ K n d)
        (fun _ K q => (sub n d).realJoint (W₂ n d) K q) J (seqOTSteps k qStep output) j st D).bind
      (Composition.roundGame fun _ K q => κ K q) := by
  induction k generalizing j State with
  | zero => rfl
  | succ k' ih =>
    cases j with
    | zero =>
      simp only [seqOTSteps, Composition.roundEnv, Composition.roundGame, Sum.elim_inr,
        PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun _ => ?_)
      simp only [Composition.roundDistinguisher, ProbComp.eval_bind, Composition.eval_kernelProg,
        ← Composition.evalWith_bind_expandSimSteps_eq_kernelRun, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun _ =>
        congrArg (fun p => (PMF.map _ p).bind _) (eval_expandSimSteps_seqOTSteps
          (fun _ K => liftSingleOTSim mEnc sub W₂ (S₂ J) K n d) (fun _ K => S₂ K n d) J
          (eval_liftSingleOTSim_pmf mEnc sub W₂ (S₂ J) n d) k' _ _ _ _))
    | succ j' =>
      simp only [seqOTSteps, Composition.roundEnv, Composition.roundGame, PMF.bind_bind]
      exact congrArg (PMF.bind _) (funext fun _ => ih _ _ _ _ _)

end SeqBatchOTLiftHelpers

private theorem roundEnv_sim_congr {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type} (W₁ : MultiOracleWorld spec₁)
    (S_a S_b : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (ν κ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) →
      PMF (((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s.val) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s)))
    (hSim : ∀ op J q o, ProbComp.eval (S_a op J q o) = ProbComp.eval (S_b op J q o))
    (I : Finset (Fin m)) {State Out : Fin m → Type} {sc₁ : Schedule m spec₁}
    (steps : Steps State Out sc₁) (j : ℕ) (st : (i : Fin m) → State i)
    (D : ((i : I) → Schedule.SubCoins Coins₂ sc₁ i.val ×
        (Schedule.compose sc₂ sc₁).Received i.val) × ((i : Fin m) → Out i) → ProbComp Bool) :
    (Composition.roundEnv W₁ S_a ν I steps j st D).bind (Composition.roundGame κ) =
      (Composition.roundEnv W₁ S_b ν I steps j st D).bind (Composition.roundGame κ) := by
  have hμ : (fun op J q => ProbComp.eval (idealJoint (W₁ op) J (S_a op J) q)) =
      fun op J q => ProbComp.eval (idealJoint (W₁ op) J (S_b op J) q) := by
    funext op J q
    simp only [idealJoint, ProbComp.eval_bind, ProbComp.eval_pure]
    exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind · _) (hSim op _ _ _))
  rw [CompositionSystem.Detail.roundEnv_bind_roundGame_eq_hybridKernelRunAt,
    CompositionSystem.Detail.roundEnv_bind_roundGame_eq_hybridKernelRunAt, hμ]

end SeqBatchOTHelpers

/-- Two-level sequential batched-OT composition system: an outer `m`-party protocol whose
oracles all invoke `batchOTSpec (k n) (M n d)`, realized by sequentially composing a single-OT
`2`-party protocol family `sub`. -/
structure SeqBatchOTSystem (m : ℕ) : Type 1 where
  /-- Parameter description type. -/
  Desc : Type
  /-- Batch size schedule. -/ k : ℕ → ℕ
  /-- Single-OT message space family. -/ M : ℕ → Desc → Type
  /-- Outer oracle schedule family calling `batchOTSpec`. -/
  sc₁ : ScheduleFamily m Desc Unit (fun _ => 2)
    (fun n d _ => (batchOTSpec (k n) (M n d)).Query ())
    (fun n d _ => (batchOTSpec (k n) (M n d)).Answer ())
  /-- Outer party input types. -/
  In : ℕ → Desc → Fin m → Type
  /-- Outer party random-coins types. -/ Coins₁ : ℕ → Desc → Fin m → Type
  /-- Outer party output types. -/ Out : ℕ → Desc → Fin m → Type
  /-- Outer protocol family in the `batchOTSpec`-hybrid model. -/
  outer : (n : ℕ) → (d : Desc) →
    Protocol m (batchOTSpec (k n) (M n d)) (sc₁.atParam n d) (In n d) (Coins₁ n d) (Out n d)
  /-- Lower-level multi-oracle specification for the single-OT subprotocol. -/
  spec₂ : ℕ → Desc → MultiOracleSpec
  /-- Single-OT oracle schedule family. -/ sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)
  /-- Single-OT party random-coins types. -/ Coins₂ : ℕ → Desc → Fin 2 → Type
  /-- Two-party single-OT subprotocol family. -/
  sub : (n : ℕ) → (d : Desc) →
    Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))

namespace SeqBatchOTSystem

/-- View a `SeqBatchOTSystem` as a general single-op `CompositionSystem`. -/
@[expose, reducible] noncomputable def toCompositionSystem {m : ℕ}
    (S : SeqBatchOTSystem m) : CompositionSystem m where
  Desc := S.Desc
  Op := Unit
  arity _ := 2
  Query n d _ := (batchOTSpec (S.k n) (S.M n d)).Query ()
  Answer n d _ := (batchOTSpec (S.k n) (S.M n d)).Answer ()
  sc₁ := S.sc₁
  In := S.In
  Coins₁ := S.Coins₁
  Out := S.Out
  outer := S.outer
  spec₂ := S.spec₂
  sc₂ _ n d := Schedule.compose (fun _ => S.sc₂ n d) (seqBatchOTSchedule (S.k n) (S.M n d))
  Coins₂ _ n d := Schedule.ComposedCoins (fun _ => S.Coins₂ n d) (fun _ => Unit)
    (seqBatchOTSchedule (S.k n) (S.M n d))
  sub _ n d := (seqBatchOT (S.k n) (S.M n d)).compose fun _ => S.sub n d

/-- Outer protocol family calling `batchOTSpec`. -/
@[expose, reducible] noncomputable def outerFamily {m : ℕ} (S : SeqBatchOTSystem m) :
    ProtocolFamily m := S.toCompositionSystem.outerFamily

/-- Two-party single-OT subprotocol family. -/
@[expose, reducible] noncomputable def singleOTFamily {m : ℕ} (S : SeqBatchOTSystem m) :
    ProtocolFamily 2 := seqBatchOTSingleFamily S.M S.spec₂ S.sc₂ S.Coins₂ S.sub

/-- Sequentially composed batched-OT protocol family. -/
@[expose, reducible] noncomputable def batchOTFamily {m : ℕ} (S : SeqBatchOTSystem m) :
    ProtocolFamily 2 := S.toCompositionSystem.subFamily ()

/-- Ideal batched-OT functionality family. -/
@[expose, reducible] noncomputable def idealBatchFunc {m : ℕ} (S : SeqBatchOTSystem m) :
    FunctionalityFamily S.batchOTFamily := fun n d => batchOTFunctionality (S.k n) (S.M n d)

/-- Composed outer protocol family substituting `sub` for each `batchOTSpec` call. -/
@[expose, reducible] noncomputable def composedFamily {m : ℕ} (S : SeqBatchOTSystem m) :
    ProtocolFamily m := S.toCompositionSystem.composedFamily

/-- Encodings and polynomial-time outer-step certificates for a `SeqBatchOTSystem`. -/
structure Encoding {m : ℕ} (S : SeqBatchOTSystem m) : Type 1 where
  /-- Parameter description encoding. -/ desc : S.Desc ↪ List Bool
  /-- Single-OT message encoding family. -/ msg : SeqBatchOTMsgEncoding S.Desc desc S.M
  /-- Outer party input encoding. -/ input : PartyEncoding S.Desc m S.In
  /-- Outer party random-coins encoding. -/ coins₁ : PartyEncoding S.Desc m S.Coins₁
  /-- Outer party output encoding. -/ output : PartyEncoding S.Desc m S.Out
  /-- Single-OT party random-coins encoding. -/ coins₂ : PartyEncoding S.Desc 2 S.Coins₂
  /-- Single-OT party received-message encoding. -/
  received₂ : PartyEncoding S.Desc 2 fun n d s => (S.sc₂ n d).Received s
  /-- Polynomial bound on the batch-size schedule. -/ k_polyBounded : PolynomiallyBounded S.k
  /-- Polynomial-time next-step computation certificate for outer parties. -/
  stepsPPT : OuterStepsPPT desc (fun _ => batchQueryEncoding S.k msg)
    (fun _ => batchAnswerEncoding S.k msg) output S.sc₁ (fun n d i => S.In n d i × S.Coins₁ n d i)
    (fun n d i => encProd ((input.rep n d i).trans (input.enc i))
      ((coins₁.rep n d i).trans (coins₁.enc i))) fun n d => (S.outer n d).steps

namespace Encoding

/-- Lift a `SeqBatchOTSystem.Encoding` to `CompositionSystem.Encoding`. -/
@[expose, reducible] noncomputable def toCompositionEncoding {m : ℕ} {S : SeqBatchOTSystem m}
    (E : S.Encoding) : S.toCompositionSystem.Encoding where
  desc := E.desc
  input := E.input
  coins₁ := E.coins₁
  output := E.output
  query _ := batchQueryEncoding S.k E.msg
  answer _ := batchAnswerEncoding S.k E.msg
  coins₂ _ := batchCoinsEncoding S.k S.M E.coins₂
  received₂ _ := batchReceivedEncoding S.k S.M S.sc₂ E.received₂
  stepsPPT := E.stepsPPT

/-- Outer protocol encoding induced by `E`. -/
@[expose, reducible] noncomputable def outerEncoding {m : ℕ} {S : SeqBatchOTSystem m}
    (E : S.Encoding) : S.outerFamily.Encoding := E.toCompositionEncoding.outerEncoding

/-- Single-OT subprotocol encoding induced by `E`. -/
@[expose, reducible] noncomputable def singleOTEncoding {m : ℕ} {S : SeqBatchOTSystem m}
    (E : S.Encoding) : S.singleOTFamily.Encoding :=
  (otSubEncoding (sub := S.sub) E.msg E.coins₂ E.received₂).toEncoding

/-- Composed protocol encoding induced by `E`. -/
@[expose, reducible] noncomputable def composedEncoding {m : ℕ} {S : SeqBatchOTSystem m}
    (E : S.Encoding) : S.composedFamily.Encoding := E.toCompositionEncoding.composedEncoding

/-- Lift outer coin-sampling and single-OT real-execution PPT witnesses to `ComponentsPPT`. -/
theorem componentsPPT {m : ℕ} {S : SeqBatchOTSystem m} (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (hOuterCoins : ∀ i : Fin m, IsPPTOn (encProd encUnary E.desc) encBits fun p =>
      (fun c => (E.coins₁.enc i) ((E.coins₁.rep p.1 p.2 i) c)) <$>
        (S.outer p.1 p.2).sampleCoins i)
    (hSubReal : SeqBatchOTSubRealPPT E.desc E.msg S.sub W₂ E.coins₂ E.received₂) :
    S.toCompositionSystem.ComponentsPPT E.toCompositionEncoding W₂ (fun _ => S.idealBatchFunc) where
  outerCoins := hOuterCoins
  subReal _ := isPPTOn_seqBatchOTComposed_realJoint S.k E.msg S.sub W₂ E.coins₂ E.received₂ hSubReal
  idealFunc _ := isPPTOn_batchOTFunctionality S.k E.msg

end Encoding

/-- Certified single-OT environment for outer oracle round `j < S.sc₁.oracleRounds` of
`composeSeqBatchOTRoundEnv`: draws an index in `Fin (dyadicSize (S.k n))`, padding `idx ≥ S.k n`
with `defaultOTIn` and returning `PMF.pure false` in `guess`; falls back to `fun _ => pure []` on
`none` or non-PPT `S₂`. -/
noncomputable def composeSeqBatchOTRoundEnvToSubEnv {m : ℕ} (S : SeqBatchOTSystem m)
    (E : S.Encoding) (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (S₂ : (J : Finset (Fin 2)) → Option (SimulatorFamily S.singleOTFamily J)) (I : Finset (Fin m))
    (hOuterCoins : ∀ i : Fin m, IsPPTOn (encProd encUnary E.desc) encBits fun p =>
      (fun c => (E.coins₁.enc i) ((E.coins₁.rep p.1 p.2 i) c)) <$>
        (S.outer p.1 p.2).sampleCoins i)
    (hSubReal : SeqBatchOTSubRealPPT E.desc E.msg S.sub W₂ E.coins₂ E.received₂)
    (Z : Environment S.composedFamily I) (hZ : Environment.IsPPT E.composedEncoding Z)
    (j : ℕ) (hj : j < S.sc₁.oracleRounds) :
    Environment S.singleOTFamily (S.sc₁.nthSubCoalition I j hj) :=
  let hComp := E.componentsPPT W₂ hOuterCoins hSubReal
  let S₁₂ (_ : Unit) J := (S₂ J).map (seqBatchOTComposedSimFamily S.k E.msg S.sub W₂)
  seqBatchOTSubEnv S.k E.msg S.sub W₂ E.coins₂ E.received₂
    (S.sc₁.nthSubCoalition I j hj) (S₂ (S.sc₁.nthSubCoalition I j hj)) hSubReal
    (S.toCompositionSystem.composeRoundEnvToSubEnv E.toCompositionEncoding W₂
      (fun _ => S.idealBatchFunc) S₁₂ I hComp Z hZ j hj)
    (S.toCompositionSystem.isPPT_composeRoundEnvToSubEnv E.toCompositionEncoding W₂
      (fun _ => S.idealBatchFunc) S₁₂ I hComp Z hZ j hj)

/-- Strict-PPT certificate for `composeSeqBatchOTRoundEnvToSubEnv`. -/
theorem isPPT_composeSeqBatchOTRoundEnvToSubEnv {m : ℕ} (S : SeqBatchOTSystem m)
    (E : S.Encoding) (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (S₂ : (J : Finset (Fin 2)) → Option (SimulatorFamily S.singleOTFamily J)) (I : Finset (Fin m))
    (hOuterCoins : ∀ i : Fin m, IsPPTOn (encProd encUnary E.desc) encBits fun p =>
      (fun c => (E.coins₁.enc i) ((E.coins₁.rep p.1 p.2 i) c)) <$>
        (S.outer p.1 p.2).sampleCoins i)
    (hSubReal : SeqBatchOTSubRealPPT E.desc E.msg S.sub W₂ E.coins₂ E.received₂)
    (Z : Environment S.composedFamily I) (hZ : Environment.IsPPT E.composedEncoding Z)
    (j : ℕ) (hj : j < S.sc₁.oracleRounds) :
    Environment.IsPPT E.singleOTEncoding
      (S.composeSeqBatchOTRoundEnvToSubEnv E W₂ S₂ I hOuterCoins hSubReal Z hZ j hj) :=
  let hComp := E.componentsPPT W₂ hOuterCoins hSubReal
  isPPT_seqBatchOTSubEnv S.k E.msg S.sub W₂ E.coins₂ E.received₂
    (S.sc₁.nthSubCoalition I j hj) (S₂ (S.sc₁.nthSubCoalition I j hj)) hSubReal _
    (S.toCompositionSystem.isPPT_composeRoundEnvToSubEnv E.toCompositionEncoding W₂
      (fun _ => S.idealBatchFunc) (fun _ J => (S₂ J).map (seqBatchOTComposedSimFamily S.k E.msg
        S.sub W₂)) I hComp Z hZ j hj)

/-- PMF identity linking `composeSeqBatchOTRoundEnvToSubEnv` (for a fixed outer
`ScheduleFamily` `S.sc₁` at `j < S.sc₁.oracleRounds` and `d`-independent `S.k`, given `hS₂` over
all `l < S.sc₁.oracleRounds`) to the uniform `Fin (dyadicSize (S.k n))` mixture over
`composeSeqBatchOTRoundEnv`, returning `PMF.pure false` for `idx.val ≥ S.k n`. -/
theorem eval_composeSeqBatchOTRoundEnvToSubEnv_eq {m : ℕ} (S : SeqBatchOTSystem m)
    (E : S.Encoding) (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (S₂ : (J : Finset (Fin 2)) → SimulatorFamily S.singleOTFamily J) (I : Finset (Fin m))
    (hS₂ : ∀ (j : ℕ) (hj : j < S.sc₁.oracleRounds),
      (S₂ (S.sc₁.nthSubCoalition I j hj)).IsPPT E.singleOTEncoding)
    (hOuterCoins : ∀ i : Fin m, IsPPTOn (encProd encUnary E.desc) encBits fun p =>
      (fun c => (E.coins₁.enc i) ((E.coins₁.rep p.1 p.2 i) c)) <$>
        (S.outer p.1 p.2).sampleCoins i)
    (hSubReal : SeqBatchOTSubRealPPT E.desc E.msg S.sub W₂ E.coins₂ E.received₂)
    (Z : Environment S.composedFamily I) (hZ : Environment.IsPPT E.composedEncoding Z)
    (j : ℕ) (hj : j < S.sc₁.oracleRounds) (setup : ℕ → PMF S.Desc) (n : ℕ)
    (κ : (d : S.Desc) → (J : Finset (Fin 2)) → ((s : Fin 2) → OTIn (S.M n d) s) →
      PMF (((s : J) → PartyView (OTIn (S.M n d)) (S.Coins₂ n d) (S.sc₂ n d) s.val) ×
        ((s : Fin 2) → OTOut (S.M n d) s))) :
    ((setup n).bind fun d =>
        (ProbComp.eval ((S.composeSeqBatchOTRoundEnvToSubEnv E W₂ (fun J => some (S₂ J)) I
            hOuterCoins hSubReal Z hZ j hj).choose n d)).bind fun ch =>
          (κ d (S.sc₁.nthSubCoalition I j hj) ch.inputs).bind fun r =>
            ProbComp.eval ((S.composeSeqBatchOTRoundEnvToSubEnv E W₂ (fun J => some (S₂ J)) I
                hOuterCoins hSubReal Z hZ j hj).guess n d ch.state r)) =
      (PMF.uniformOfFintype (Fin (dyadicSize (S.k n)))).bind fun idx =>
        if idx.val < S.k n then
          (setup n).bind fun d => (ProbComp.eval (Z.choose n d)).bind fun ch =>
            (composeSeqBatchOTRoundEnv (S.k n) (S.M n d) (S.outer n d) (W₂ n d) (S.sub n d)
                (fun J => S₂ J n d) I ch.inputs (Z.guess n d ch.state) j idx.val).bind
              (Composition.roundGame fun _ J q => κ d J q)
        else PMF.pure false := by
  let hComp := E.componentsPPT W₂ hOuterCoins hSubReal
  let S₁₂ (_ : Unit) J := seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ (S₂ J)
  have hS₁₂ : S.toCompositionSystem.SubSimulatorsIsPPT E.toCompositionEncoding I S₁₂ := fun l hl =>
    isPPT_seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ E.coins₂ E.received₂ (hS₂ l hl)
  let Zj := S.toCompositionSystem.composeRoundEnvToSubEnv E.toCompositionEncoding W₂
    (fun _ => S.idealBatchFunc) (fun _ J => some (S₁₂ () J)) I hComp Z hZ j hj
  let hZj := S.toCompositionSystem.isPPT_composeRoundEnvToSubEnv E.toCompositionEncoding W₂
    (fun _ => S.idealBatchFunc) (fun _ J => some (S₁₂ () J)) I hComp Z hZ j hj
  rw [show S.composeSeqBatchOTRoundEnvToSubEnv E W₂ (fun J => some (S₂ J)) I hOuterCoins hSubReal
        Z hZ j hj = seqBatchOTSubEnv S.k E.msg S.sub W₂ E.coins₂ E.received₂
        (S.sc₁.nthSubCoalition I j hj) (some (S₂ (S.sc₁.nthSubCoalition I j hj)))
        hSubReal Zj hZj from rfl]
  rw [eval_seqBatchOTSubEnv_eq S.k E.msg S.sub W₂ E.coins₂ E.received₂
    (S.sc₁.nthSubCoalition I j hj) (S₂ (S.sc₁.nthSubCoalition I j hj)) (hS₂ j hj) hSubReal
    Zj hZj setup n κ]
  refine congrArg (PMF.uniformOfFintype (Fin (dyadicSize (S.k n)))).bind (funext fun idx => ?_)
  split_ifs with hlt
  · let κOuter (d : S.Desc) (_ : Unit) (J : Finset (Fin 2))
        (q : (s : Fin 2) → S.toCompositionSystem.Query n d () s) :=
      (CompositionSystem.Detail.hybridKernelRunAt
        (fun _ K q' => ProbComp.eval (idealJoint ((otWorld (S.M n d)) ()) K (S₂ K n d) q'))
        (fun _ K q' => (S.sub n d).realJoint (W₂ n d) K q') (fun _ K q' => κ d K q')
        J (seqBatchOT (S.k n) (S.M n d)).steps idx.val fun i => (q i, ())).map fun res =>
          (fun i : J => (⟨q i.val, ((), (res.1 i).1), (res.1 i).2⟩ :
            PartyView (S.toCompositionSystem.Query n d ()) (S.toCompositionSystem.Coins₂ () n d)
              (S.toCompositionSystem.sc₂ () n d) i.val), res.2)
    have hWrap (d : S.Desc) (K : Finset (Fin 2))
        (q' : (s : Fin 2) → S.toCompositionSystem.Query n d () s)
        (D' : ((i : K) → PartyView (S.toCompositionSystem.Query n d ())
            (S.toCompositionSystem.Coins₂ () n d) (S.toCompositionSystem.sc₂ () n d) i.val) ×
          ((i : Fin 2) → (batchOTSpec (S.k n) (S.M n d)).Answer () i) → ProbComp Bool) :
        (PMF.bind (ProbComp.eval (OracleComp.pi (seqBatchOT (S.k n) (S.M n d)).sampleCoins))
          fun c₀ => (Composition.roundEnv (otWorld (S.M n d)) (fun _ K => S₂ K n d)
            (fun _ K q => (S.sub n d).realJoint (W₂ n d) K q) K
            (seqBatchOT (S.k n) (S.M n d)).steps idx.val (fun i => (q' i, c₀ i))
            fun res => D' (fun i : K => ⟨q' i.val, (c₀ i.val, (res.1 i).1), (res.1 i).2⟩,
              res.2)).bind (Composition.roundGame fun _ K q => κ d K q)) =
          (κOuter d () K q').bind fun r => ProbComp.eval (D' r) := by
      simp_rw [CompositionSystem.Detail.roundEnv_bind_roundGame_eq_hybridKernelRunAt]
      change (PMF.bind _ fun _ : Fin 2 → Unit =>
        (CompositionSystem.Detail.hybridKernelRunAt _ _ _ K (seqBatchOT (S.k n) (S.M n d)).steps
            idx.val fun i => (q' i, ())).bind
          fun res => ProbComp.eval (D' (fun i : K => ⟨q' i.val, ((), (res.1 i).1), (res.1 i).2⟩,
            res.2))) = _
      rw [PMF.bind_const, PMF.bind_map]
      rfl
    have hIn (d : S.Desc) (ch : InputChoice (S.toCompositionSystem.subFamily (S.sc₁.nthOp j hj))
        n d) : (composeRoundEnv (seqBatchOT (S.k n) (S.M n d)) (otWorld (S.M n d)) (W₂ n d)
          (fun _ => S.sub n d) (fun _ K => liftSingleOTSim E.msg S.sub W₂
            (S₂ (S.sc₁.nthSubCoalition I j hj)) K n d) (S.sc₁.nthSubCoalition I j hj) ch.inputs
          (Zj.guess n d ch.state) idx.val).bind (Composition.roundGame fun _ K q => κ d K q) =
        (κOuter d (S.sc₁.nthOp j hj) (S.sc₁.nthSubCoalition I j hj) ch.inputs).bind fun r =>
          ProbComp.eval (Zj.guess n d ch.state r) := by
      rw [composeRoundEnv, PMF.bind_bind]
      dsimp only [seqBatchOT]
      simp_rw [eval_roundEnv_seqOTSteps_lift_eq E.msg S.sub W₂ S₂]
      exact hWrap d _ ch.inputs (Zj.guess n d ch.state)
    simp_rw [hIn]
    rw [S.toCompositionSystem.eval_composeRoundEnvToSubEnv_eq E.toCompositionEncoding W₂
      (fun _ => S.idealBatchFunc) S₁₂ I hS₁₂ hComp Z hZ j hj setup n κOuter]
    refine congrArg (setup n).bind (funext fun d => congrArg _ (funext fun ch => ?_))
    dsimp only [composeSeqBatchOTRoundEnv]
    rw [Composition.bind_elim_bind_roundGame,
      show S.toCompositionSystem.idealWorld (fun _ => S.idealBatchFunc) n d =
        batchOTWorld (S.k n) (S.M n d) from rfl]
    simp only [composeRoundEnv, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    rw [roundEnv_sim_congr (batchOTWorld (S.k n) (S.M n d)) (fun _ J => S₁₂ () J n d)
      (fun _ J => composeSim (seqBatchOT (S.k n) (S.M n d)) (seqBatchOTSim (S.k n) (S.M n d) J)
        (fun _ K => S₂ K n d))
      (fun _ J q => ((seqBatchOT (S.k n) (S.M n d)).compose fun _ => S.sub n d).realJoint
        (W₂ n d) J q) (κOuter d)
      (fun _ J q r => eval_composeSim_seqBatchOTComposedSimFamily_eq E.msg S.sub W₂ S.k S₂
        J n d q r)]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    exact match r with | .inl _ => rfl | .inr c => (hWrap d c.coalition c.query c.guess).symm
  · rfl

/-- Concrete hybrid advantage bound reducing `SeqBatchOTSystem` to the outer protocol plus
`oracleRounds` scaled calls to `composeSeqBatchOTRoundEnvToSubEnv`. -/
theorem advantage_compose_seqBatchOT_le_add_sum_subEnv {m : ℕ} (S : SeqBatchOTSystem m)
    (E : S.Encoding) (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f : FunctionalityFamily S.outerFamily) (setup : ℕ → PMF S.Desc) (I : Finset (Fin m))
    (hOuterCoins : ∀ i : Fin m, IsPPTOn (encProd encUnary E.desc) encBits fun p =>
      (fun c => (E.coins₁.enc i) ((E.coins₁.rep p.1 p.2 i) c)) <$>
        (S.outer p.1 p.2).sampleCoins i)
    (hSubReal : SeqBatchOTSubRealPPT E.desc E.msg S.sub W₂ E.coins₂ E.received₂)
    (S₁ : SimulatorFamily S.outerFamily I)
    (S₂ : (J : Finset (Fin 2)) → SimulatorFamily S.singleOTFamily J)
    (hS₂ : ∀ (j : ℕ) (hj : j < S.sc₁.oracleRounds),
      (S₂ (S.sc₁.nthSubCoalition I j hj)).IsPPT E.singleOTEncoding)
    (Z : Environment S.composedFamily I) (hZ : Environment.IsPPT E.composedEncoding Z) (n : ℕ) :
    Game.advantage (S.composedFamily.realGame W₂ setup I Z n)
        (S.composedFamily.idealGame f setup I (S.toCompositionSystem.composeSimFamily I S₁
          (fun _ J => seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ (S₂ J))) Z n) ≤
      Game.advantage
          (S.outerFamily.realGame (S.toCompositionSystem.idealWorld fun _ => S.idealBatchFunc)
            setup I (S.toCompositionSystem.composeEnvToOuterEnv E.toCompositionEncoding I
              (fun _ J => some (seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ (S₂ J))) Z hZ) n)
          (S.outerFamily.idealGame f setup I S₁
            (S.toCompositionSystem.composeEnvToOuterEnv E.toCompositionEncoding I
              (fun _ J => some (seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ (S₂ J))) Z hZ) n) +
        ∑ j : Fin S.sc₁.oracleRounds, (dyadicSize (S.k n) : NNReal) * Game.advantage
          (S.singleOTFamily.realGame W₂ setup (S.sc₁.nthSubCoalition I j.val j.isLt)
            (S.composeSeqBatchOTRoundEnvToSubEnv E W₂ (fun J => some (S₂ J)) I hOuterCoins
              hSubReal Z hZ j.val j.isLt) n)
          (S.singleOTFamily.idealGame (fun n d => otFunctionality (S.M n d)) setup
            (S.sc₁.nthSubCoalition I j.val j.isLt) (S₂ (S.sc₁.nthSubCoalition I j.val j.isLt))
            (S.composeSeqBatchOTRoundEnvToSubEnv E W₂ (fun J => some (S₂ J)) I hOuterCoins
              hSubReal Z hZ j.val j.isLt) n) := by
  let hComp := E.componentsPPT W₂ hOuterCoins hSubReal
  refine (S.toCompositionSystem.advantage_compose_le_add_sum_subEnv E.toCompositionEncoding W₂ f
    (fun _ => S.idealBatchFunc) setup I hComp S₁
    (fun _ J => seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ (S₂ J))
    (fun l hl => isPPT_seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ E.coins₂ E.received₂
      (hS₂ l hl)) Z hZ n).trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_))
  let S₁₂ (_ : Unit) J := seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ (S₂ J)
  exact advantage_seqBatchOT_le_mul S.k E.msg S.sub W₂ E.coins₂ E.received₂ setup
    (S.sc₁.nthSubCoalition I j.val j.isLt) (S₂ _) (hS₂ j.val j.isLt) hSubReal
    (S.toCompositionSystem.composeRoundEnvToSubEnv E.toCompositionEncoding W₂
      (fun _ => S.idealBatchFunc) (fun _ J => some (S₁₂ () J)) I hComp Z hZ j.val j.isLt)
    (S.toCompositionSystem.isPPT_composeRoundEnvToSubEnv E.toCompositionEncoding W₂
      (fun _ => S.idealBatchFunc) (fun _ J => some (S₁₂ () J)) I hComp Z hZ j.val j.isLt) n

end SeqBatchOTSystem

/-- Fixed-schedule asymptotic semi-honest composition theorem for outer protocols calling
`batchOTSpec` (original composition infrastructure supporting `#6045` and `#5293`): reduces
stand-alone static semi-honest security against uniform strict-PPT two-stage environments to the
outer protocol in the `batchOTFunctionality`-hybrid model and the single-OT subprotocol at each
oracle round's induced sub-coalition, assuming a fixed `(n, d)`-independent outer `ScheduleFamily`,
`d`-independent `PolynomiallyBounded S.k`, `SubViewWords` view encodings, outer coin-sampling PPT
`hOuterCoins`, and single-OT real-execution PPT `hSubReal` (`(n, d)`-dependent outer schedules
remain open). -/
theorem ProtocolFamily.SemiHonestSecure.compose_seqBatchOT_fixedSchedule {m : ℕ}
    (S : SeqBatchOTSystem m) (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f : FunctionalityFamily S.outerFamily) (setup : ℕ → PMF S.Desc) (I : Finset (Fin m))
    (hOuterCoins : ∀ i : Fin m, IsPPTOn (encProd encUnary E.desc) encBits fun p =>
      (fun c => (E.coins₁.enc i) ((E.coins₁.rep p.1 p.2 i) c)) <$>
        (S.outer p.1 p.2).sampleCoins i)
    (hSubReal : SeqBatchOTSubRealPPT E.desc E.msg S.sub W₂ E.coins₂ E.received₂)
    (hOuter : S.outerFamily.SemiHonestSecure
      (S.toCompositionSystem.idealWorld fun _ => S.idealBatchFunc) f setup I E.outerEncoding)
    (hSub : ∀ (j : ℕ) (hj : j < S.sc₁.oracleRounds),
      S.singleOTFamily.SemiHonestSecure W₂ (fun n d => otFunctionality (S.M n d)) setup
        (S.sc₁.nthSubCoalition I j hj) E.singleOTEncoding) :
    S.composedFamily.SemiHonestSecure W₂ f setup I E.composedEncoding := by
  have hcast (Q : ∀ J : Finset (Fin 2), SimulatorFamily S.singleOTFamily J → Prop)
      {J₁ J₂ : Finset (Fin 2)} (hJ : J₁ = J₂) (Sim : SimulatorFamily S.singleOTFamily J₁)
      (hQ : Q J₁ Sim) : Q J₂ (hJ ▸ Sim) := by
    cases hJ
    exact hQ
  obtain ⟨S₁, hS₁, hOuterNeg⟩ := hOuter
  let hEx (l : Fin S.sc₁.oracleRounds) := hSub l.val l.isLt
  let S₂ : (J : Finset (Fin 2)) → SimulatorFamily S.singleOTFamily J := fun J =>
    if h : ∃ l : Fin S.sc₁.oracleRounds, S.sc₁.nthSubCoalition I l.val l.isLt = J then
      (Classical.choose_spec h) ▸ Classical.choose (hEx (Classical.choose h))
    else fun n d xJ _ => pure fun s =>
      ⟨xJ s, (Classical.choice (exists_subCoins_and_received E.msg S.sub W₂ n d s.val)).1,
        (Classical.choice (exists_subCoins_and_received E.msg S.sub W₂ n d s.val)).2⟩
  have hS₂ : ∀ (j : ℕ) (hj : j < S.sc₁.oracleRounds),
      (S₂ (S.sc₁.nthSubCoalition I j hj)).IsPPT E.singleOTEncoding := fun j hj => by
    have h : ∃ l : Fin S.sc₁.oracleRounds,
        S.sc₁.nthSubCoalition I l.val l.isLt = S.sc₁.nthSubCoalition I j hj := ⟨⟨j, hj⟩, rfl⟩
    dsimp only [S₂]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact hcast (fun J Sim => Sim.IsPPT E.singleOTEncoding) (Classical.choose_spec h) _
      (Classical.choose_spec (hEx (Classical.choose h))).1
  have hSimPPT : (S.toCompositionSystem.composeSimFamily I S₁
      (fun _ J => seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ (S₂ J))).IsPPT
        E.composedEncoding :=
    S.toCompositionSystem.isPPT_composeSimFamily E.toCompositionEncoding I hS₁ fun l hl =>
      isPPT_seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ E.coins₂ E.received₂ (hS₂ l hl)
  refine ⟨_, hSimPPT, fun Z hZ => ?_⟩
  have hDyadicPoly : PolynomiallyBounded (fun n => dyadicSize (S.k n)) :=
    dyadicSize_polynomiallyBounded.comp E.k_polyBounded
  let hOuterAdv := hOuterNeg
    (S.toCompositionSystem.composeEnvToOuterEnv E.toCompositionEncoding I
      (fun _ J => some (seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ (S₂ J))) Z hZ)
    (S.toCompositionSystem.isPPT_composeEnvToOuterEnv E.toCompositionEncoding I _ Z hZ)
  let Zj (j : Fin S.sc₁.oracleRounds) := S.composeSeqBatchOTRoundEnvToSubEnv E W₂
    (fun J => some (S₂ J)) I hOuterCoins hSubReal Z hZ j.val j.isLt
  have hRoundNeg : ∀ j ∈ (Finset.univ : Finset (Fin S.sc₁.oracleRounds)),
      Negligible fun n => (dyadicSize (S.k n) : NNReal) * Game.advantage
        (S.singleOTFamily.realGame W₂ setup (S.sc₁.nthSubCoalition I j.val j.isLt) (Zj j) n)
        (S.singleOTFamily.idealGame (fun n d => otFunctionality (S.M n d)) setup
          (S.sc₁.nthSubCoalition I j.val j.isLt) (S₂ (S.sc₁.nthSubCoalition I j.val j.isLt))
          (Zj j) n) := fun j _ => by
    have h : ∃ l : Fin S.sc₁.oracleRounds,
        S.sc₁.nthSubCoalition I l.val l.isLt = S.sc₁.nthSubCoalition I j.val j.isLt := ⟨j, rfl⟩
    refine Negligible.polynomiallyBounded_mul ?_ hDyadicPoly
    have h2 := hcast (fun J Sim => ∀ Z', Environment.IsPPT E.singleOTEncoding Z' →
        Negligible fun n => Game.advantage (S.singleOTFamily.realGame W₂ setup J Z' n)
          (S.singleOTFamily.idealGame (fun n d => otFunctionality (S.M n d)) setup J Sim Z' n))
      (Classical.choose_spec h) _ (Classical.choose_spec (hEx (Classical.choose h))).2 (Zj j)
      (S.isPPT_composeSeqBatchOTRoundEnvToSubEnv E W₂ (fun J => some (S₂ J)) I hOuterCoins
        hSubReal Z hZ j.val j.isLt)
    dsimp only [S₂]
    rwa [dite_eq_left_of_eq_true (eq_true h)]
  have hSum : Negligible fun n => ∑ j : Fin S.sc₁.oracleRounds,
      (dyadicSize (S.k n) : NNReal) * Game.advantage
        (S.singleOTFamily.realGame W₂ setup (S.sc₁.nthSubCoalition I j.val j.isLt) (Zj j) n)
        (S.singleOTFamily.idealGame (fun n d => otFunctionality (S.M n d)) setup
          (S.sc₁.nthSubCoalition I j.val j.isLt) (S₂ (S.sc₁.nthSubCoalition I j.val j.isLt))
          (Zj j) n) := by
    convert Negligible.sum Finset.univ hRoundNeg using 1
    ext n
    simp only [Finset.sum_apply]
  negligible using fun n =>
    S.advantage_compose_seqBatchOT_le_add_sum_subEnv E W₂ f setup I hOuterCoins hSubReal S₁ S₂ hS₂
      Z hZ n

end SeqBatchOTComposition

end Cslib.Crypto.Protocols.MPC
