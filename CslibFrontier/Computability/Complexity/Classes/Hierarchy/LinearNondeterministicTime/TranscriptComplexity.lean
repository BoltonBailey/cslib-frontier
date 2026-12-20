/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LinearNondeterministicTime.Transcript
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Tactic.Degree
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-time `ComputableInOWithOutput` certificate for transcript verification

Proves that `validTranscript` runs in time and space
`O(|raw| + (|eDesc d| + 1) * |rawτ| + (T + 1) * (|eDesc d| + 1) ^ d_tr)` with **no `log T` factor**
and zero dependence on dishonest frame lengths:

1. `checkCtrl_inO`: folds `ctrlStep` over the decoded frames via
   `ComputableInOWithOutput.streamFold_pair_final`, bounding intermediate `CtrlState` encodings
   uniformly by
   `O(|eDesc d| + listMax List.length τ)`.
2. `checkInTape_inO`: streams 4-bit `InOp`s via `ComputableInOWithOutput.streamFold` and pipes them
into
   `simInTape_inO`.
3. `checkAllWorkTapes_inO`: iterates `workLoopStep` across `j = 0 .. d.tapes - 1` using
   `ComputableInOWithOutput.iterate`, with each round streaming 6-bit `WorkOp`s into
   `simWorkTape_inO`.
4. `validTranscript_inO`: runs `checkMaxFrameLen` and the length guard `τ.length ≤ T` up front so
   the three streaming passes only execute when every frame has length `≤ |eDesc d| + 1` and
   `τ.length ≤ T`.

## Main definitions

* `Cslib.Complexity.LinearNTIME.ValidTranscriptIn`,
  `Cslib.Complexity.LinearNTIME.encValidTranscriptIn`: input record `(desc, rawIn, budget,
  rawTrace)` and its right-nested `encProd` encoding.

## Main results

* `Cslib.Complexity.LinearNTIME.validTranscript_inO`: full `ComputableInOWithOutput` certificate for
  `validTranscript` with zero `log T` overhead.

## Implementation notes

The internal record encodings `encDescTape`, `encInTapeCheckIn`, `encWorkLoopState`, and
`encValidTranscriptIn` are generated with `enc_structure` and match their right-nested `encProd`
tuple layouts bit-for-bit (checked by in-module `rfl` regression guards).
-/

public section

namespace Cslib.Complexity.LinearNTIME

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open _root_.Turing.MultiTapeTM.Encodings

/-! ### Record encodings for transcript-verification stages -/

noncomputable section

private enc_structure encCtrlState : CtrlState where
  desc : eDesc,
  state : eSym,
  track : (encFinite OutputSummary),
  ok : encBool

end

/-- Input bundle `(desc, tapeIdx)` identifying a work tape of a machine description. -/
private structure DescTape where
  /-- Encoded Turing-machine description. -/
  desc : Desc
  /-- Zero-based work-tape index. -/
  tapeIdx : ℕ

/-- Right-nested `encProd` encoding of `DescTape` (`desc` via `eDesc`, `tapeIdx` in unary
`encUnary`), bit-for-bit identical to `encProd eDesc encUnary`. -/
private enc_structure encDescTape : DescTape where
  desc : eDesc,
  tapeIdx : encUnary

/-- Input bundle `(desc, rawIn, trace)` for input-tape replay verification (`checkInTape_inO`). -/
private structure InTapeCheckIn where
  /-- Encoded Turing-machine description. -/
  desc : Desc
  /-- Raw input tape bitstring. -/
  rawIn : List Bool
  /-- Decoded list of transcript step frames. -/
  trace : List (List Bool)

/-- Private flattened right-nested `encProd` encoding of `InTapeCheckIn` (`desc` via `eDesc`,
`rawIn` via `encBits`, `trace` via `encList encBits`). -/
private enc_structure encInTapeCheckIn : InTapeCheckIn where
  desc : eDesc,
  rawIn : encBits,
  trace : (encList encBits)

/-- Right-nested `encProd` encoding of `WorkLoopState` (`desc` via `eDesc`, `trace` via
`encList encBits`, `tapeIdx` in unary `encUnary`, `ok` via `encBool`), bit-for-bit identical to
`encProd eDesc (encProd (encList encBits) (encProd encUnary encBool))`. -/
private enc_structure encWorkLoopState : WorkLoopState where
  desc : eDesc,
  trace : (encList encBits),
  tapeIdx : encUnary,
  ok : encBool

/-- Input bundle `(desc, rawIn, budget, rawTrace)` for full transcript verification
(`validTranscript_inO`). -/
structure ValidTranscriptIn where
  /-- Encoded Turing-machine description. -/
  desc : Desc
  /-- Raw input tape bitstring. -/
  rawIn : List Bool
  /-- Step-count budget for the nondeterministic transcript. -/
  budget : ℕ
  /-- Raw encoded transcript bitstring prior to frame splitting. -/
  rawTrace : List Bool

/-- Flattened right-nested `encProd` encoding of `ValidTranscriptIn` (`desc` via `eDesc`, `rawIn`
via `encBits`, `budget` in binary `encNat`, `rawTrace` via `encBits`). -/
enc_structure encValidTranscriptIn : ValidTranscriptIn where
  desc : eDesc,
  rawIn : encBits,
  budget : encNat,
  rawTrace : encBits

-- Bit-for-bit encoding-word guards verifying the private `enc_structure` wire layouts match their
-- right-nested `encProd` tuple encodings.
example (x : DescTape) :
    encDescTape x = encProd eDesc encUnary (x.desc, x.tapeIdx) := rfl

example (x : InTapeCheckIn) :
    encInTapeCheckIn x =
      encProd eDesc (encProd encBits (encList encBits)) (x.desc, x.rawIn, x.trace) := rfl

example (x : WorkLoopState) :
    encWorkLoopState x =
      encProd eDesc (encProd (encList encBits) (encProd encUnary encBool))
        (x.desc, x.trace, x.tapeIdx, x.ok) := rfl

example (x : ValidTranscriptIn) :
    encValidTranscriptIn x =
      encProd eDesc (encProd encBits (encProd encNat encBits))
        (x.desc, x.rawIn, x.budget, x.rawTrace) := rfl

/-! ### Polynomial-time step primitives and `checkCtrl_inO` -/

@[local fun_prop]
private lemma computableInPolyTime_isBitSym : ComputableInPolyTime isBitSym eSym encBool :=
  (by polytime : ComputableInPolyTime
      (fun o : Option ℕ => o.elim true (fun n => decide (n ≤ 1))) eSym encBool).of_enc_eq
    fun o => by rcases o with _ | (_ | (_ | n)) <;> simp [isBitSym]

@[local fun_prop]
private lemma computableInPolyTime_optNatToBit :
    ComputableInPolyTime optNatToBit eSym (encOption encBool) :=
  (by polytime : ComputableInPolyTime
      (fun o : Option ℕ => o.elim (none : Option Bool) (fun n => some (!decide (n ≤ 0))))
      eSym (encOption encBool)).of_enc_eq fun o => by
    rcases o with _ | (_ | n) <;> simp [optNatToBit]

@[local fun_prop]
private lemma computableInPolyTime_isBitTapeAct :
    ComputableInPolyTime isBitTapeAct eTA encBool :=
  (by polytime : ComputableInPolyTime
      (fun a : Option (Option ℕ) × SignType => a.1.elim true isBitSym) eTA encBool).of_enc_eq
    fun a => by cases ha : a.1 <;> simp [isBitTapeAct, ha]

@[local fun_prop]
private lemma computableInPolyTime_optOptNatToBit :
    ComputableInPolyTime optOptNatToBit (encOption eSym) (encOption (encOption encBool)) := by
  polytime [optOptNatToBit]

private lemma length_encProd_eSym_le_eDesc (d : Desc) (st : Option ℕ)
    (hmem : st = some d.q₀ ∨ ∃ e ∈ d.table, st = e.2.state) :
    (eSym st).length ≤ (eDesc d).length + 2 := by
  rcases hmem with rfl | ⟨e, he, rfl⟩
  · enc_len [eDesc_apply, encOption_some]
  · have h1 := SizedListEncoding.length_elem_le (encA := encProd eKey eAct)
      (encL := encList (encProd eKey eAct)) d.table e he
    enc_len [eDesc_apply, eAct_apply] at h1 ⊢

@[local fun_prop]
private lemma computableInPolyTime_ctrlMatchFirst :
    ComputableInPolyTime (fun q : Desc × (Key × Act) => ctrlMatchFirst q.1 q.2)
      (encProd eDesc (encProd eKey eAct)) encBool := by
  refine (by polytime : ComputableInPolyTime
      (fun q : Desc × (Key × Act) =>
        (q.1.table.find? fun e => decide (e.1 = q.2.1)).elim false fun e =>
          decide (e.1 = q.2.1) &&
          decide (e.2.inputTape = q.2.2.inputTape) &&
          decide (e.2.workTapes = q.2.2.workTapes) &&
          decide (e.2.output = q.2.2.output) &&
          decide (e.2.state = q.2.2.state))
      (encProd eDesc (encProd eKey eAct)) encBool).of_enc_eq fun q => ?_
  dsimp only [ctrlMatchFirst]
  cases q.1.table.find? (fun e => decide (e.1 = q.2.1)) with
  | none => rfl
  | some e =>
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Option.elim_some, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

attribute [local fun_prop]
  encCtrlState_desc_polyTime encCtrlState_state_polyTime encCtrlState_track_polyTime
  encCtrlState_ok_polyTime encCtrlState_mk_polyTime

@[local fun_prop]
private lemma computableInPolyTime_ctrlOkStep :
    ComputableInPolyTime (fun q : CtrlState × (Key × Act) => ctrlOkStep q.1 q.2)
      (encProd encCtrlState (encProd eKey eAct)) encBool := by
  polytime [ctrlOkStep]

private lemma computableInPolyTime_ctrlStep :
    ComputableInPolyTime ctrlStep (encProd encCtrlState encBits) encCtrlState := by
  have _ : ComputableInPolyTime (fun q : OutputSummary × Option Bool => q.1.append q.2)
      (encProd (encFinite OutputSummary) (encOption encBool)) (encFinite OutputSummary) :=
    ComputableInPolyTime.of_finite _
  have _ : ComputableInPolyTime (fun p : CtrlState × List Bool => p.1.desc.table.length)
      (encProd encCtrlState encBits) encNat :=
    ComputableInPolyTime.unary_to_binary.comp' (by polytime)
  polytime [ctrlStep]

private lemma ctrlStep_foldl_inv (ys : List (List Bool)) (s : CtrlState) :
    (ys.foldl (fun s f => ctrlStep (s, f)) s).desc = s.desc ∧
    ((ys.foldl (fun s f => ctrlStep (s, f)) s).state = s.state ∨
      ∃ e ∈ s.desc.table, (ys.foldl (fun s f => ctrlStep (s, f)) s).state = e.2.state) := by
  induction ys generalizing s with
  | nil => exact ⟨rfl, Or.inl rfl⟩
  | cons f ys ih =>
    simp only [List.foldl_cons]
    have hstep : (ctrlStep (s, f)).desc = s.desc ∧
        ((ctrlStep (s, f)).state = s.state ∨
          ∃ e ∈ s.desc.table, (ctrlStep (s, f)).state = e.2.state) := by
      dsimp only [ctrlStep]
      split_ifs with h1 h2 h3
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inl rfl⟩
      · have hlt : ofBits f < s.desc.table.length := by simpa using h2
        exact ⟨rfl, Or.inr ⟨_, List.getElem_eq_getD (h := hlt) default ▸ List.getElem_mem hlt, rfl⟩⟩
      · exact ⟨rfl, Or.inl rfl⟩
    obtain ⟨hd1, hst1⟩ := ih (ctrlStep (s, f))
    grind

private lemma ctrlState_stream_len_le (q : CtrlState × List (List Bool)) (j : ℕ) :
    (encCtrlState (streamState q.1 ctrlStep q.2 j)).length ≤
      8 * (encCtrlState q.1).length + 8 * (eDesc q.1.desc).length + listMax List.length q.2 +
        4 * (Nat.card OutputSummary + 8) + 16 := by
  obtain ⟨hd, hst⟩ := ctrlStep_foldl_inv (q.2.take j) q.1
  set s := streamState q.1 ctrlStep q.2 j
  change s.desc = q.1.desc at hd
  change s.state = q.1.state ∨ ∃ e ∈ q.1.desc.table, s.state = e.2.state at hst
  have hst_len :
      (eSym s.state).length ≤ (encCtrlState q.1).length + (eDesc q.1.desc).length + 2 := by
    rcases hst with heq | ⟨e, he, heq⟩
    · rw [heq]
      exact (encCtrlState_state_length_le q.1).trans (by omega)
    · have := length_encProd_eSym_le_eDesc q.1.desc s.state (Or.inr ⟨e, he, heq⟩)
      omega
  have htr_len := length_encFinite_lt s.track
  enc_len [encCtrlState_apply, encCtrlStateFields, hd] at hst_len ⊢

private lemma checkCtrl_inO :
    ∃ d₁ : ℕ, ComputableInOWithOutput (fun p : Desc × List (List Bool) => checkCtrl p.1 p.2)
      (encProd eDesc (encList encBits)) encBool
      (fun p => (encProd eDesc (encList encBits) p).length +
        (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d₁)
      (fun p => (encProd eDesc (encList encBits) p).length +
        (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d₁) := by
  let C_tr : ℕ := Nat.card OutputSummary + 8
  let lMax (q : CtrlState × List (List Bool)) : ℕ :=
    8 * (encCtrlState q.1).length + 8 * (eDesc q.1.desc).length +
      listMax List.length q.2 + 4 * C_tr + 16
  obtain ⟨d, hfold⟩ := ComputableInOWithOutput.streamFold_pair_final (finish := id)
    computableInPolyTime_ctrlStep (ComputableInPolyTime.of_eq fun _ => rfl) (lMax := lMax)
    (fun q j _ => ctrlState_stream_len_le q j)
    (fun q j hj => by
      have h1 : q.2[j].length ≤ listMax List.length q.2 :=
        le_listMax (f := List.length) (List.getElem_mem hj)
      enc_len [lMax])
  let mkInit (p : Desc × List (List Bool)) : CtrlState × List (List Bool) :=
    (⟨p.1, some p.1.q₀, .empty, true⟩, p.2)
  have hd := ComputableInOWithOutput.fst eDesc (encList encBits)
  have hq0 := ComputableInOWithOutput.some'.comp_linear
    ((ComputableInOWithOutput.of_linear
      (by degree : ComputableInDegree Desc.q₀ eDesc encUnary 1 1)).comp_linear hd)
  have hcs := (encCtrlState_mk_inO hd hq0
    (ComputableInOWithOutput.const (encMid := encFinite OutputSummary) OutputSummary.empty)
    (ComputableInOWithOutput.const (encMid := encBool) true)).weaken_same
    (T' := fun p => (encProd eDesc (encList encBits) p).length) 8 fun _ => by omega
  have hinit := (hcs.prod (ComputableInOWithOutput.snd eDesc (encList encBits))).weaken_same
    (T' := fun p => (encProd eDesc (encList encBits) p).length) 2 fun _ => by omega
  have hfin_check := ((encCtrlState_ok_inO.and' encCtrlState_state_inO.optionIsNone).and'
    (encCtrlState_track_inO.decideEq' .accept)).weaken_same
    (T' := fun s => (encCtrlState s).length) 4 fun _ => by omega
  let M : ℕ := 128 + 32 * C_tr
  have hbound (p : Desc × List (List Bool)) :
      (encProd eDesc (encList encBits) p).length +
        (p.2.length + 1) * (lMax (mkInit p) + 1) ^ d ≤
      (M ^ d + 2) * ((encProd eDesc (encList encBits) p).length +
        (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d + 1) := by
    have htr := length_encFinite_lt OutputSummary.empty
    have hq0_len := length_encProd_eSym_le_eDesc p.1 _ (Or.inl rfl)
    have hcs_len : (encCtrlState (mkInit p).1).length ≤ 4 * (eDesc p.1).length + 2 * C_tr + 8 := by
      enc_len [mkInit, C_tr, encCtrlState_apply, encCtrlStateFields, -encSilentOption_some]
    have hl : lMax (mkInit p) + 1 ≤ M * ((eDesc p.1).length + listMax List.length p.2 + 1) := by
      dsimp only [lMax, mkInit, M]
      nlinarith
    have hmul : (p.2.length + 1) * (lMax (mkInit p) + 1) ^ d ≤
        M ^ d * ((p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d) :=
      (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hl d).trans_eq (mul_pow ..))).trans_eq (by ring)
    set N := (encProd eDesc (encList encBits) p).length
    set X := (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d
    have : (M ^ d + 2) * (N + X + 1) = M ^ d * N + M ^ d * X + M ^ d + 2 * N + 2 * X + 2 := by ring
    omega
  refine ⟨d, (hfin_check.comp_linear (hfold.comp hinit)).mono (M ^ d + 2) hbound
    fun p => (Nat.add_le_add_left
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos p.2.length)) _).trans (hbound p)⟩

/-! ### Streaming input-tape and work-tape verification certificates -/

private lemma checkInTape_inO :
    ∃ d₂ : ℕ, ComputableInOWithOutput (fun p : InTapeCheckIn => checkInTape p.desc p.rawIn p.trace)
      encInTapeCheckIn encBool
      (fun p => (encInTapeCheckIn p).length +
        (p.trace.length + 1) * ((eDesc p.desc).length + listMax List.length p.trace + 1) ^ d₂)
      (fun p => (encInTapeCheckIn p).length +
        (p.trace.length + 1) * ((eDesc p.desc).length + listMax List.length p.trace + 1) ^ d₂) := by
  have hemit : ComputableInPolyTime
      (fun q : Desc × List Bool => [inOpOfFrame q.1 q.2])
      (encProd eDesc encBits) (encList encInOp) := by
    polytime [inOpOfFrame]
  obtain ⟨d, hextr_raw⟩ := computableInO_streamFlatMapWith
    (encP := eDesc) (encA := encBits) (encB := encInOp) _ hemit
  have hextr := hextr_raw.of_enc_eq (encC := encList encInOp)
    (g := fun q : Desc × List (List Bool) => q.2.map (inOpOfFrame q.1)) fun q =>
      congrArg (encList encInOp) (List.map_eq_flatMap ..)
  have hops := hextr.comp ((encInTapeCheckIn_desc_inO.prod encInTapeCheckIn_trace_inO).weaken_same
    (T' := fun p => (encInTapeCheckIn p).length) 4 fun _ => by omega)
  have hfull := simInTape_inO.comp_linear (encInTapeCheckIn_rawIn_inO.prod hops)
  refine ⟨d, (hfull.of_enc_eq fun _ => rfl).weaken_same 16 fun p => ?_⟩
  have hlen_p : (encProd eDesc (encList encBits) (p.desc, p.trace)).length ≤
      2 * (encInTapeCheckIn p).length := by enc_len [encInTapeCheckIn_apply]
  dsimp only [encStateStream, encBits_apply]
  rw [show listMax (fun a : List Bool => a.length) p.trace = listMax List.length p.trace from rfl]
  omega

private lemma computableInPolyTime_workOpOfFrame :
    ComputableInPolyTime (fun q : DescTape × List Bool => [workOpOfFrame q.1.desc q.1.tapeIdx q.2])
      (encProd encDescTape encBits) (encList encWorkOp) := by
  have hop : ComputableInPolyTime
      (fun q : DescTape × List Bool => workOpOfFrame q.1.desc q.1.tapeIdx q.2)
      (encProd encDescTape encBits) encWorkOp :=
    (by polytime : ComputableInPolyTime (fun q : DescTape × List Bool =>
        let e := q.1.desc.table.getD (ofBits q.2) default
        let ta := e.2.workTapes.getD q.1.tapeIdx (none, (0 : SignType))
        encOptBool (optNatToBit (e.1.work.getD q.1.tapeIdx none)) ++
          encOptOptBool (optOptNatToBit ta.1) ++ encSign2 ta.2)
      (encProd encDescTape encBits) encBits).of_enc_eq fun _ => rfl
  polytime

private lemma checkWorkTapeAt_inO :
    ∃ d₃ : ℕ, ComputableInOWithOutput (fun p : DescTape × List (List Bool) =>
        checkWorkTapeAt p.1.desc p.1.tapeIdx p.2)
      (encProd encDescTape (encList encBits)) encBool
      (fun p => (encProd encDescTape (encList encBits) p).length +
        (p.2.length + 1) *
          ((eDesc p.1.desc).length + p.1.tapeIdx + listMax List.length p.2 + 1) ^ d₃)
      (fun p => (encProd encDescTape (encList encBits) p).length +
        (p.2.length + 1) *
          ((eDesc p.1.desc).length + p.1.tapeIdx + listMax List.length p.2 + 1) ^ d₃) := by
  obtain ⟨d, hextr_raw⟩ := computableInO_streamFlatMapWith
    (encP := encDescTape) (encA := encBits) (encB := encWorkOp) _ computableInPolyTime_workOpOfFrame
  have hextr := hextr_raw.of_enc_eq (encC := encList encWorkOp)
    (g := fun q : DescTape × List (List Bool) => q.2.map (workOpOfFrame q.1.desc q.1.tapeIdx))
    fun q => congrArg (encList encWorkOp) (List.map_eq_flatMap ..)
  refine ⟨d, ((simWorkTape_inO.comp_linear hextr).of_enc_eq fun _ => rfl).weaken_same (16 ^ d + 1)
    fun p => ?_⟩
  dsimp only [encStateStream, encBits_apply]
  rw [show listMax (fun a : List Bool => a.length) p.2 = listMax List.length p.2 from rfl]
  set N := (encProd encDescTape (encList encBits) p).length
  set X := (p.2.length + 1) *
    ((eDesc p.1.desc).length + p.1.tapeIdx + listMax List.length p.2 + 1) ^ d
  have hpow : ((encDescTape p.1).length + listMax List.length p.2 + 1) ^ d ≤
      16 ^ d * ((eDesc p.1.desc).length + p.1.tapeIdx + listMax List.length p.2 + 1) ^ d :=
    pow_scale_le_of_pos (by decide) (Nat.succ_pos _) le_rfl (by enc_len [encDescTape_apply])
  have hmul : (p.2.length + 1) * ((encDescTape p.1).length + listMax List.length p.2 + 1) ^ d ≤
      16 ^ d * X := by
    refine (Nat.mul_le_mul_left _ hpow).trans_eq ?_
    dsimp only [X]
    ring
  have h16 : 1 ≤ 16 ^ d := Nat.one_le_pow _ _ (by decide)
  have : (16 ^ d + 1) * (N + X + 1) = 16 ^ d * N + 16 ^ d * X + 16 ^ d + N + X + 1 := by ring
  omega

private lemma workLoopStep_inO :
    ∃ d : ℕ, ComputableInOWithOutput workLoopStep encWorkLoopState encWorkLoopState
      (fun s => (encWorkLoopState s).length +
        (s.trace.length + 1) *
          ((eDesc s.desc).length + s.tapeIdx + listMax List.length s.trace + 1) ^ d)
      (fun s => (encWorkLoopState s).length +
        (s.trace.length + 1) *
          ((eDesc s.desc).length + s.tapeIdx + listMax List.length s.trace + 1) ^ d) := by
  obtain ⟨d, hW⟩ := checkWorkTapeAt_inO
  have hj1 := ComputableInOWithOutput.unarySucc'.comp_linear encWorkLoopState_tapeIdx_inO
  have hdt := encDescTape_mk_inO encWorkLoopState_desc_inO encWorkLoopState_tapeIdx_inO
  have hchk := hW.comp ((hdt.prod encWorkLoopState_trace_inO).weaken_same
    (T' := fun s => (encWorkLoopState s).length) 8 fun _ => by omega)
  refine ⟨d, ((encWorkLoopState_mk_inO encWorkLoopState_desc_inO encWorkLoopState_trace_inO hj1
    (encWorkLoopState_ok_inO.ite hchk (ComputableInOWithOutput.const false))).of_enc_eq
    (g := workLoopStep) fun _ => rfl).weaken_same 16 fun s => ?_⟩
  have hlen_arg : (encProd encDescTape (encList encBits) (⟨s.desc, s.tapeIdx⟩, s.trace)).length ≤
      4 * (encWorkLoopState s).length := by
    enc_len [encDescTape_apply, encWorkLoopState_apply]
  dsimp only
  split_ifs <;> omega

private lemma checkAllWorkTapes_tapes_bin_inO :
    ComputableInOWithOutput (fun p : Desc × List (List Bool) => p.1.tapes)
      (encProd eDesc (encList encBits)) encNat
      (fun p => ((eDesc p.1).length + 1) * ((encProd eDesc (encList encBits) p).length + 1))
      (fun p => (encProd eDesc (encList encBits) p).length) := by
  have hn_unary := (ComputableInOWithOutput.of_linear
    (by degree : ComputableInDegree Desc.tapes eDesc encUnary 1 1)).comp_linear
    (ComputableInOWithOutput.fst eDesc (encList encBits))
  refine (ComputableInOWithOutput.unaryToNat.comp hn_unary).mono 2 (fun p => ?_) fun p => ?_
  · have ht : p.1.tapes ≤ (encProd eDesc (encList encBits) p).length := by enc_len [eDesc_apply]
    have hle : (encProd eDesc (encList encBits) p).length ≤
        ((eDesc p.1).length + 1) * ((encProd eDesc (encList encBits) p).length + 1) :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    dsimp only [Function.comp_apply]
    omega
  · have ht : p.1.tapes ≤ (encProd eDesc (encList encBits) p).length := by enc_len [eDesc_apply]
    dsimp only [Function.comp_apply]
    omega

private lemma workLoopInit_inO :
    ComputableInOWithOutput
      (fun p : Desc × List (List Bool) => (⟨p.1, p.2, 0, true⟩ : WorkLoopState))
      (encProd eDesc (encList encBits)) encWorkLoopState
      (fun p => (encProd eDesc (encList encBits) p).length)
      (fun p => (encProd eDesc (encList encBits) p).length) :=
  (encWorkLoopState_mk_inO (ComputableInOWithOutput.fst eDesc (encList encBits))
    (ComputableInOWithOutput.snd eDesc (encList encBits))
    (ComputableInOWithOutput.const (encMid := encUnary) 0)
    (ComputableInOWithOutput.const true)).weaken_same 8 fun _ => by omega

private lemma checkAllWorkTapes_inO :
    ∃ d₃ : ℕ, ComputableInOWithOutput (fun p : Desc × List (List Bool) => checkAllWorkTapes p.1 p.2)
      (encProd eDesc (encList encBits)) encBool
      (fun p => ((eDesc p.1).length + 1) *
        ((encProd eDesc (encList encBits) p).length +
          (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d₃))
      (fun p => ((eDesc p.1).length + 1) *
        ((encProd eDesc (encList encBits) p).length +
          (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d₃)) := by
  obtain ⟨d, hstep⟩ := workLoopStep_inO
  have htapes_le (d' : Desc) : d'.tapes ≤ (eDesc d').length := by enc_len [eDesc_apply]
  let R (p : Desc × List (List Bool)) : ℕ :=
    8 * (encProd eDesc (encList encBits) p).length + 16 +
      2 ^ d * ((p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d)
  let B (p : Desc × List (List Bool)) : ℕ := 8 * (encProd eDesc (encList encBits) p).length + 16
  have hB_bound (p : Desc × List (List Bool)) (r : ℕ) (hr : r ≤ p.1.tapes) :
      (encWorkLoopState (workLoopStep^[r] ⟨p.1, p.2, 0, true⟩)).length ≤ B p := by
    rw [workLoopStep_iterate]
    have hrl : r ≤ (eDesc p.1).length := hr.trans (htapes_le p.1)
    enc_len [B, encWorkLoopState_apply]
  have hRQ (p : Desc × List (List Bool)) (r : ℕ) (hr : r ≤ p.1.tapes) :
      (encWorkLoopState (workLoopStep^[r] ⟨p.1, p.2, 0, true⟩)).length +
        ((workLoopStep^[r] ⟨p.1, p.2, 0, true⟩).trace.length + 1) *
          ((eDesc (workLoopStep^[r] ⟨p.1, p.2, 0, true⟩).desc).length +
            (workLoopStep^[r] ⟨p.1, p.2, 0, true⟩).tapeIdx +
            listMax List.length (workLoopStep^[r] ⟨p.1, p.2, 0, true⟩).trace + 1) ^ d ≤ R p := by
    have hlenB := hB_bound p r hr
    rw [workLoopStep_iterate] at hlenB ⊢
    have hrl : r ≤ (eDesc p.1).length := hr.trans (htapes_le p.1)
    have hpow := pow_scale_le_of_pos (c := 2) (d := d) (D := d) (by decide) (Nat.succ_pos _) le_rfl
      (by omega : (eDesc p.1).length + r + listMax List.length p.2 + 1 ≤
        2 * ((eDesc p.1).length + listMax List.length p.2 + 1))
    have hmul := Nat.mul_le_mul_left (p.2.length + 1) hpow
    dsimp only [R, B] at hlenB ⊢
    nlinarith
  have hit := ComputableInOWithOutput.iterate checkAllWorkTapes_tapes_bin_inO workLoopInit_inO hstep
    (R := R) (Q := R) (B := B) hRQ hRQ hB_bound
  have htime (p : Desc × List (List Bool)) :
      ((eDesc p.1).length + 1) * ((encProd eDesc (encList encBits) p).length + 1) +
        (encProd eDesc (encList encBits) p).length +
        (p.1.tapes + 1) * (R p + B p + ((encNat p.1.tapes).length + 1) ^ 2) ≤
      (2 ^ d + 64) * (((eDesc p.1).length + 1) *
        ((encProd eDesc (encList encBits) p).length +
          (p.2.length + 1) *
            ((eDesc p.1).length + listMax List.length p.2 + 1) ^ max d 2) + 1) := by
    set D := (eDesc p.1).length + 1
    set N := (encProd eDesc (encList encBits) p).length
    set X := (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ max d 2
    have hpowd : (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d ≤ X :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d 2))
    have h1X : 0 < X := by positivity
    have ht := htapes_le p.1
    have hnat : (encNat p.1.tapes).length ≤ (eDesc p.1).length :=
      (length_encNat_le_self p.1.tapes).trans ht
    have hsq : ((encNat p.1.tapes).length + 1) ^ 2 ≤ X := by
      have h1 : ((encNat p.1.tapes).length + 1) ^ 2 ≤
          ((eDesc p.1).length + listMax List.length p.2 + 1) ^ max d 2 := by
        calc _ ≤ ((eDesc p.1).length + listMax List.length p.2 + 1) ^ 2 :=
              Nat.pow_le_pow_left (by omega) 2
          _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d 2)
      exact h1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hR : R p + B p + ((encNat p.1.tapes).length + 1) ^ 2 ≤ (2 ^ d + 48) * (N + X) := by
      have hmul2d := Nat.mul_le_mul_left (2 ^ d) hpowd
      dsimp only [R, B]
      nlinarith [Nat.zero_le (2 ^ d), Nat.zero_le (2 ^ d * N)]
    have hDR : (p.1.tapes + 1) * (R p + B p + ((encNat p.1.tapes).length + 1) ^ 2) ≤
        (2 ^ d + 48) * (D * (N + X)) :=
      (Nat.mul_le_mul (by omega : p.1.tapes + 1 ≤ D) hR).trans_eq (by ring)
    have hDN : N ≤ D * (N + X) := (Nat.le_add_right N X).trans (Nat.le_mul_of_pos_left _ (by omega))
    have hD1 : D * (N + 1) ≤ D * (N + X) := by
      gcongr
      omega
    nlinarith [Nat.zero_le (2 ^ d)]
  refine ⟨max d 2, ((encWorkLoopState_ok_inO.comp_linear hit).of_enc_eq fun _ => rfl).mono
    (2 ^ d + 64) htime fun p => ?_⟩
  have h1 : (encNat p.1.tapes).length ≤ ((encNat p.1.tapes).length + 1) ^ 2 := by nlinarith
  have h2 : R p + B p + ((encNat p.1.tapes).length + 1) ^ 2 ≤
      (p.1.tapes + 1) * (R p + B p + ((encNat p.1.tapes).length + 1) ^ 2) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h3 : (encProd eDesc (encList encBits) p).length ≤
      ((eDesc p.1).length + 1) * ((encProd eDesc (encList encBits) p).length + 1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  refine le_trans ?_ (htime p)
  omega

/-! ### Combined `validTranscript_inO` certificate -/

private lemma length_encList_frames_le (raw : List Bool) :
    (encList encBits (frames raw)).length ≤ 2 * raw.length + 2 := by
  induction raw using frames.induct with
  | case1 => simp
  | case2 w hw ih =>
    rw [frames_of_ne_nil hw, encList_cons, List.length_append, length_delimit, encBits_apply]
    have h1 := length_undelimit_add_dropDelimited_le w
    have h2 := length_dropDelimited_lt hw
    omega

/-- Combined degree exponent `d_tr` used to bound all three transcript-verification passes. -/
private abbrev transcriptDeg (d₁ d₂ d₃ : ℕ) : ℕ :=
  max (max d₁ d₂) (max d₃ 1) + 1

/-- Normalized cost bounds on the three transcript passes once the frame-length cap and
transcript-length guard have succeeded. -/
private structure ValidTranscriptCoreBounds (d₁ d₂ d₃ : ℕ) (p : ValidTranscriptIn) : Prop where
  hdτ_mulD : ((eDesc p.desc).length + 1) *
      (encProd eDesc (encList encBits) (p.desc, frames p.rawTrace)).length ≤
    2 * (((eDesc p.desc).length + 1) * (p.rawTrace.length + 1)) +
      4 * ((p.budget + 1) * ((eDesc p.desc).length + 1) ^ transcriptDeg d₁ d₂ d₃)
  hdrawτ_len : (encInTapeCheckIn ⟨p.desc, p.rawIn, frames p.rawTrace⟩).length ≤
    8 * (encValidTranscriptIn p).length + 8
  hc1_b : ((frames p.rawTrace).length + 1) *
      ((eDesc p.desc).length + listMax List.length (frames p.rawTrace) + 1) ^ d₁ ≤
    2 ^ transcriptDeg d₁ d₂ d₃ *
      ((p.budget + 1) * ((eDesc p.desc).length + 1) ^ transcriptDeg d₁ d₂ d₃)
  hc2_b : ((frames p.rawTrace).length + 1) *
      ((eDesc p.desc).length + listMax List.length (frames p.rawTrace) + 1) ^ d₂ ≤
    2 ^ transcriptDeg d₁ d₂ d₃ *
      ((p.budget + 1) * ((eDesc p.desc).length + 1) ^ transcriptDeg d₁ d₂ d₃)
  hc3_b : ((frames p.rawTrace).length + 1) *
      ((eDesc p.desc).length + listMax List.length (frames p.rawTrace) + 1) ^ d₃ ≤
    2 ^ transcriptDeg d₁ d₂ d₃ *
      ((p.budget + 1) * ((eDesc p.desc).length + 1) ^ transcriptDeg d₁ d₂ d₃)
  hpow_mulD : ((eDesc p.desc).length + 1) * (((frames p.rawTrace).length + 1) *
      ((eDesc p.desc).length + listMax List.length (frames p.rawTrace) + 1) ^ d₃) ≤
    2 ^ transcriptDeg d₁ d₂ d₃ *
      ((p.budget + 1) * ((eDesc p.desc).length + 1) ^ transcriptDeg d₁ d₂ d₃)

private lemma validTranscript_core_bounds {d₁ d₂ d₃ : ℕ}
    (p : ValidTranscriptIn)
    (hmaxW : listMax List.length (frames p.rawTrace) ≤ (eDesc p.desc).length + 1)
    (hlen : (frames p.rawTrace).length ≤ p.budget) :
    ValidTranscriptCoreBounds d₁ d₂ d₃ p := by
  set d_tr := transcriptDeg d₁ d₂ d₃
  have hd_tr_def : d_tr = max (max d₁ d₂) (max d₃ 1) + 1 := rfl
  set N := (encValidTranscriptIn p).length
  set D := (eDesc p.desc).length + 1
  set X := (p.budget + 1) * D ^ d_tr
  have hD_le_N : (eDesc p.desc).length ≤ N := by enc_len [N, encValidTranscriptIn_apply]
  have hraw_le_N : p.rawIn.length ≤ N := by enc_len [N, encValidTranscriptIn_apply]
  have hrawτ_le_N : p.rawTrace.length ≤ N := by enc_len [N, encValidTranscriptIn_apply]
  have hτ_le_N := length_encList_frames_le p.rawTrace
  have hbase : (eDesc p.desc).length + listMax List.length (frames p.rawTrace) + 1 ≤ 2 * D := by
    omega
  have hpow_mul (e : ℕ) (he : e ≤ d_tr) :
      ((frames p.rawTrace).length + 1) *
        ((eDesc p.desc).length + listMax List.length (frames p.rawTrace) + 1) ^ e ≤
        2 ^ d_tr * X := by
    calc _ ≤ (p.budget + 1) * (2 ^ d_tr * D ^ d_tr) :=
          Nat.mul_le_mul (by omega)
            (pow_scale_le_of_pos (by decide) (Nat.succ_pos _) he hbase)
      _ = 2 ^ d_tr * X := by
        dsimp only [X]
        ring
  have hdτ_len : (encProd eDesc (encList encBits) (p.desc, frames p.rawTrace)).length ≤
      2 * D + 2 * p.rawTrace.length + 3 := by enc_len [D]
  have hdτ_mulD : D * (encProd eDesc (encList encBits) (p.desc, frames p.rawTrace)).length ≤
      2 * (D * (p.rawTrace.length + 1)) + 4 * X := by
    have hD2 : D * D ≤ X := by
      calc D * D = D ^ 2 := (sq D).symm
        _ ≤ D ^ d_tr := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
        _ ≤ X := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hD_pos : 0 < D := Nat.succ_pos _
    nlinarith [Nat.mul_le_mul_left D hdτ_len]
  have hpow_mulD : D * (((frames p.rawTrace).length + 1) *
      ((eDesc p.desc).length + listMax List.length (frames p.rawTrace) + 1) ^ d₃) ≤
      2 ^ d_tr * X := by
    have h1 := pow_scale_le_of_pos (c := 2) (by decide) (Nat.succ_pos _) (le_rfl : d₃ ≤ d₃) hbase
    have h2 : D * (2 ^ d₃ * D ^ d₃) ≤ 2 ^ d_tr * D ^ d_tr := by
      calc D * (2 ^ d₃ * D ^ d₃) = 2 ^ d₃ * D ^ (d₃ + 1) := by
            rw [pow_succ']
            ring
        _ ≤ 2 ^ d_tr * D ^ d_tr := by gcongr <;> omega
    calc _ = ((frames p.rawTrace).length + 1) *
            (D * ((eDesc p.desc).length + listMax List.length (frames p.rawTrace) + 1) ^ d₃) := by
          ring
      _ ≤ (p.budget + 1) * (2 ^ d_tr * D ^ d_tr) :=
          Nat.mul_le_mul (by omega) ((Nat.mul_le_mul_left D h1).trans h2)
      _ = 2 ^ d_tr * X := by
        dsimp only [X]
        ring
  exact ⟨hdτ_mulD, by enc_len [encInTapeCheckIn_apply], hpow_mul d₁ (by omega),
    hpow_mul d₂ (by omega), hpow_mul d₃ (by omega), hpow_mulD⟩

/-- Full `ComputableInOWithOutput` certificate for `validTranscript`: runs in time
`O(|raw| + (|eDesc d| + 1) * |rawτ| + (T + 1) * (|eDesc d| + 1) ^ d_tr)` with **no `log T` factor**
and zero dependence on dishonest frame lengths. -/
lemma validTranscript_inO :
    ∃ d_tr : ℕ, 1 ≤ d_tr ∧
      ComputableInOWithOutput (fun p : ValidTranscriptIn =>
          validTranscript p.desc p.rawIn p.budget p.rawTrace)
        encValidTranscriptIn encBool
        (fun p => (encValidTranscriptIn p).length +
          ((eDesc p.desc).length + 1) * (p.rawTrace.length + 1) +
          (p.budget + 1) * ((eDesc p.desc).length + 1) ^ d_tr)
        (fun p => (encValidTranscriptIn p).length +
          ((eDesc p.desc).length + 1) * (p.rawTrace.length + 1) +
          (p.budget + 1) * ((eDesc p.desc).length + 1) ^ d_tr) := by
  obtain ⟨d₁, hCtrl⟩ := checkCtrl_inO
  obtain ⟨d₂, hIn⟩ := checkInTape_inO
  obtain ⟨d₃, hWork⟩ := checkAllWorkTapes_inO
  have hτ : ComputableInOWithOutput (fun p : ValidTranscriptIn => frames p.rawTrace)
      encValidTranscriptIn (encList encBits)
      (fun p => (encValidTranscriptIn p).length) (fun p => (encValidTranscriptIn p).length) :=
    computableInDegree_frames.inO_one.comp_linear encValidTranscriptIn_rawTrace_inO
  have hcap : ComputableInOWithOutput (fun p : ValidTranscriptIn => (eDesc p.desc).length + 1)
      encValidTranscriptIn encUnary
      (fun p => (encValidTranscriptIn p).length) (fun p => (encValidTranscriptIn p).length) :=
    ComputableInOWithOutput.unarySucc'.comp_linear
      (ComputableInOWithOutput.lengthUnary.comp_linear
        ((ComputableInOWithOutput.of_eq (f := fun d => eDesc d) (encIn := eDesc) (encMid := encBits)
          fun _ => rfl).comp_linear encValidTranscriptIn_desc_inO))
  have hτBits : ComputableInOWithOutput
      (fun p : ValidTranscriptIn => encList encBits (frames p.rawTrace))
      encValidTranscriptIn encBits
      (fun p => (encValidTranscriptIn p).length) (fun p => (encValidTranscriptIn p).length) :=
    (ComputableInOWithOutput.of_eq (f := fun l => encList encBits l) (encIn := encList encBits)
      (encMid := encBits) fun _ => rfl).comp_linear hτ
  have hmax := ((checkMaxFrameLen_inO.comp_linear (hcap.prod hτBits)).not').weaken_same
    (T' := fun p => (encValidTranscriptIn p).length) 4 fun _ => by omega
  have hτlen := (ComputableInOWithOutput.listLengthBin encBits).comp_linear hτ
  have hlen_le := (((ComputableInOWithOutput.of_linear ComputableInDegree.natLe).comp_linear
    (hτlen.prod encValidTranscriptIn_budget_inO)).not').weaken_same
    (T' := fun p => (encValidTranscriptIn p).length) 4 fun _ => by omega
  have hdτ := (encValidTranscriptIn_desc_inO.prod hτ).weaken_same
    (T' := fun p => (encValidTranscriptIn p).length) 4 fun _ => by omega
  have hdrawτ := (encInTapeCheckIn_mk_inO encValidTranscriptIn_desc_inO
    encValidTranscriptIn_rawIn_inO hτ).weaken_same
    (T' := fun p => (encValidTranscriptIn p).length) 8 fun _ => by omega
  have hfull := hmax.ite (ComputableInOWithOutput.const false)
    (hlen_le.ite (ComputableInOWithOutput.const false)
      ((hCtrl.comp hdτ).not'.ite (ComputableInOWithOutput.const false)
        ((hIn.comp hdrawτ).not'.ite (ComputableInOWithOutput.const false) (hWork.comp hdτ))))
  let d_tr := transcriptDeg d₁ d₂ d₃
  have hd_ge2 : 2 ≤ d_tr := by
    dsimp only [d_tr, transcriptDeg]
    omega
  refine ⟨d_tr, Nat.succ_pos _,
    (hfull.of_enc_eq fun _ => rfl).weaken_same (8 ^ d_tr + 64) fun p => ?_⟩
  set N := (encValidTranscriptIn p).length
  set D := (eDesc p.desc).length + 1 with hD_def
  set X := (p.budget + 1) * D ^ d_tr with hX_def
  have hD_le_N : (eDesc p.desc).length ≤ N := by enc_len [N, encValidTranscriptIn_apply]
  have hrawτ_le_N : p.rawTrace.length ≤ N := by enc_len [N, encValidTranscriptIn_apply]
  have h8d : 0 < 8 ^ d_tr := by positivity
  simp only [Function.comp_apply, ← hD_def]
  cases h1 : checkMaxFrameLen D (encList encBits (frames p.rawTrace))
  · simp only [Bool.not_false, ↓reduceIte]
    nlinarith [Nat.zero_le (8 ^ d_tr), Nat.zero_le (8 ^ d_tr * N),
      Nat.zero_le (8 ^ d_tr * (D * (p.rawTrace.length + 1))), Nat.zero_le (8 ^ d_tr * X)]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hmaxW : listMax List.length (frames p.rawTrace) ≤ D := listMax_le fun w hw => by
      simpa only [encBits_apply] using
        (checkMaxFrameLen_encList_iff encBits D (frames p.rawTrace)).mp h1 w hw
    by_cases h2 : ¬ (frames p.rawTrace).length ≤ p.budget
    · simp only [h2, decide_false, Bool.not_false, ↓reduceIte]
      nlinarith [Nat.zero_le (8 ^ d_tr), Nat.zero_le (8 ^ d_tr * N),
        Nat.zero_le (8 ^ d_tr * (D * (p.rawTrace.length + 1))), Nat.zero_le (8 ^ d_tr * X)]
    · have h2t : (frames p.rawTrace).length ≤ p.budget := not_not.mp h2
      simp only [h2t, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hdτ_mulD, hdrawτ_len, hc1_b, hc2_b, hc3_b, hpow_mulD⟩ :=
        validTranscript_core_bounds (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) p hmaxW h2t
      have hd_tr_eq : transcriptDeg d₁ d₂ d₃ = d_tr := rfl
      simp only [hd_tr_eq, ← hD_def, ← hX_def] at hdτ_mulD hdrawτ_len hc1_b hc2_b hc3_b hpow_mulD
      have h8_le : 8 * 2 ^ d_tr ≤ 8 ^ d_tr := by
        calc 8 * 2 ^ d_tr = 2 ^ (3 + d_tr) := (pow_add 2 3 d_tr).symm
          _ ≤ 2 ^ (3 * d_tr) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 8 ^ d_tr := pow_mul 2 3 d_tr
      have h8X : 8 * (2 ^ d_tr * X) ≤ 8 ^ d_tr * X := by
        rw [← Nat.mul_assoc]
        gcongr
      have hhd_le : (encProd eDesc (encList encBits) (p.desc, frames p.rawTrace)).length ≤
          D * (encProd eDesc (encList encBits) (p.desc, frames p.rawTrace)).length :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have hdist := Nat.mul_add D
        (encProd eDesc (encList encBits) (p.desc, frames p.rawTrace)).length
        (((frames p.rawTrace).length + 1) *
          ((eDesc p.desc).length + listMax List.length (frames p.rawTrace) + 1) ^ d₃)
      split_ifs <;> nlinarith [Nat.zero_le (8 ^ d_tr), Nat.zero_le (8 ^ d_tr * N),
        Nat.zero_le (8 ^ d_tr * (D * (p.rawTrace.length + 1)))]

end Cslib.Complexity.LinearNTIME
