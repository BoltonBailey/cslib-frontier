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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Complexity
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

private lemma computableInPolyTime_isBitSym : ComputableInPolyTime isBitSym eSym encBool :=
  (by polytime : ComputableInPolyTime
      (fun o : Option ℕ => o.elim true (fun n => decide (n ≤ 1))) eSym encBool).of_enc_eq
    fun o => by rcases o with _ | (_ | (_ | n)) <;> simp [isBitSym]

private lemma computableInPolyTime_optNatToBit :
    ComputableInPolyTime optNatToBit eSym (encOption encBool) :=
  (by polytime : ComputableInPolyTime
      (fun o : Option ℕ => o.elim (none : Option Bool) (fun n => some (!decide (n ≤ 0))))
      eSym (encOption encBool)).of_enc_eq fun o => by
    rcases o with _ | (_ | n) <;> simp [optNatToBit]

private lemma computableInPolyTime_isBitTapeAct :
    ComputableInPolyTime isBitTapeAct eTA encBool := by
  have _ := computableInPolyTime_isBitSym
  exact (by polytime : ComputableInPolyTime
      (fun a : Option (Option ℕ) × SignType => a.1.elim true isBitSym) eTA encBool).of_enc_eq
    fun a => by cases ha : a.1 <;> simp [isBitTapeAct, ha]

private lemma computableInPolyTime_optOptNatToBit :
    ComputableInPolyTime optOptNatToBit (encOption eSym) (encOption (encOption encBool)) := by
  have _ := computableInPolyTime_optNatToBit
  exact (by polytime : ComputableInPolyTime
      (fun w : Option (Option ℕ) => w.elim (none : Option (Option Bool))
        (fun o => some (optNatToBit o))) (encOption eSym) (encOption (encOption encBool))).of_enc_eq
    fun w => by cases w <;> rfl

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
    simp only [Option.elim_some]
    apply congrArg encBool
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

attribute [local fun_prop]
  computableInPolyTime_isBitSym computableInPolyTime_isBitTapeAct
  computableInPolyTime_optNatToBit computableInPolyTime_optOptNatToBit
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
  have htblLen : ComputableInPolyTime (fun p : CtrlState × List Bool => p.1.desc.table.length)
      (encProd encCtrlState encBits) encNat :=
    ComputableInPolyTime.unary_to_binary.comp' (by polytime)
  have h : ∀ tlen : CtrlState × List Bool → ℕ,
      ComputableInPolyTime tlen (encProd encCtrlState encBits) encNat →
      ComputableInPolyTime (fun p : CtrlState × List Bool =>
        if !p.1.ok then p.1
        else if !(ofBits p.2 < tlen p) then ⟨p.1.desc, p.1.state, p.1.track, false⟩
        else
          let entry := p.1.desc.table.getD (ofBits p.2) default
          if ctrlOkStep p.1 entry then
            ⟨p.1.desc, entry.2.state, p.1.track.append (optNatToBit entry.2.output), p.1.ok⟩
          else ⟨p.1.desc, p.1.state, p.1.track, false⟩)
        (encProd encCtrlState encBits) encCtrlState :=
    fun _ _ => by polytime
  exact h _ htblLen

private lemma ctrlStep_foldl_inv (ys : List (List Bool)) (s : CtrlState) :
    (ys.foldl (fun s f => ctrlStep (s, f)) s).desc = s.desc ∧
    ((ys.foldl (fun s f => ctrlStep (s, f)) s).state = s.state ∨
      ∃ e ∈ s.desc.table, (ys.foldl (fun s f => ctrlStep (s, f)) s).state = e.2.state) := by
  induction ys generalizing s with
  | nil => exact ⟨rfl, Or.inl rfl⟩
  | cons f ys ih =>
    simp only [List.foldl_cons]
    obtain ⟨hd1, hst1⟩ := ih (ctrlStep (s, f))
    have hstep : (ctrlStep (s, f)).desc = s.desc ∧
        ((ctrlStep (s, f)).state = s.state ∨
          ∃ e ∈ s.desc.table, (ctrlStep (s, f)).state = e.2.state) := by
      dsimp only [ctrlStep]
      split_ifs with h1 h2 h3
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inl rfl⟩
      · have hlt : ofBits f < s.desc.table.length := by simpa using h2
        refine ⟨rfl, Or.inr ⟨s.desc.table.getD (ofBits f) default, ?_, rfl⟩⟩
        rw [← List.getElem_eq_getD (h := hlt) default]
        exact List.getElem_mem hlt
      · exact ⟨rfl, Or.inl rfl⟩
    refine ⟨hd1.trans hstep.1, ?_⟩
    rcases hst1 with h | ⟨e, he, h⟩
    · rcases hstep.2 with hs | ⟨e, he, hs⟩
      · exact Or.inl (h.trans hs)
      · exact Or.inr ⟨e, he, h.trans hs⟩
    · exact Or.inr ⟨e, hstep.1 ▸ he, h⟩

private lemma ctrlState_stream_len_le {C_tr : ℕ} (hC_tr : C_tr = Nat.card OutputSummary + 8)
    (q : CtrlState × List (List Bool)) (j : ℕ) :
    (encCtrlState (streamState q.1 ctrlStep q.2 j)).length ≤
      8 * (encCtrlState q.1).length + 8 * (eDesc q.1.desc).length + listMax List.length q.2 +
        4 * C_tr + 16 := by
  obtain ⟨hd, hst⟩ := ctrlStep_foldl_inv (q.2.take j) q.1
  set s := streamState q.1 ctrlStep q.2 j
  change s.desc = q.1.desc at hd
  change s.state = q.1.state ∨ ∃ e ∈ q.1.desc.table, s.state = e.2.state at hst
  have hst_len :
      (eSym s.state).length ≤ (encCtrlState q.1).length + (eDesc q.1.desc).length + 2 := by
    rcases hst with heq | ⟨e, he, heq⟩
    · rw [heq]
      exact (encCtrlState_state_length_le q.1).trans (by omega)
    · have h1 := length_encProd_eSym_le_eDesc q.1.desc s.state (Or.inr ⟨e, he, heq⟩)
      omega
  have htr_len : (encFinite OutputSummary s.track).length < C_tr := by
    refine (length_encFinite_lt s.track).trans ?_
    rw [hC_tr]
    omega
  enc_len [encCtrlState_apply, encCtrlStateFields, hd] at hst_len ⊢

private lemma checkCtrl_inO :
    ∃ d₁ : ℕ, ComputableInOWithOutput (fun p : Desc × List (List Bool) => checkCtrl p.1 p.2)
      (encProd eDesc (encList encBits)) encBool
      (fun p => (encProd eDesc (encList encBits) p).length +
        (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d₁)
      (fun p => (encProd eDesc (encList encBits) p).length +
        ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d₁) := by
  obtain ⟨C_tr, hC_tr⟩ : ∃ c : ℕ, c = Nat.card OutputSummary + 8 := ⟨_, rfl⟩
  let lMax (q : CtrlState × List (List Bool)) : ℕ :=
    8 * (encCtrlState q.1).length + 8 * (eDesc q.1.desc).length +
      listMax List.length q.2 + 4 * C_tr + 16
  -- Phase 1: stream-fold `ctrlStep` across the transcript frames.
  obtain ⟨d, hfold⟩ := ComputableInOWithOutput.streamFold_pair_final (finish := id)
    computableInPolyTime_ctrlStep (ComputableInPolyTime.of_eq fun _ => rfl) (lMax := lMax)
    (fun q j _ => ctrlState_stream_len_le hC_tr q j)
    (fun q j hj => by
      have h1 : q.2[j].length ≤ listMax List.length q.2 :=
        le_listMax (f := List.length) (List.getElem_mem hj)
      enc_len [lMax])
  -- Phase 2: build the initial `CtrlState` and check the final accepting predicate.
  let mkInit (p : Desc × List (List Bool)) : CtrlState × List (List Bool) :=
    (⟨p.1, some p.1.q₀, .empty, true⟩, p.2)
  have hinit : ComputableInOWithOutput mkInit (encProd eDesc (encList encBits))
      (encProd encCtrlState (encList encBits))
      (fun p => (encProd eDesc (encList encBits) p).length)
      (fun p => (encProd eDesc (encList encBits) p).length) := by
    have hd := ComputableInOWithOutput.fst eDesc (encList encBits)
    have hτ := ComputableInOWithOutput.snd eDesc (encList encBits)
    have hq0 : ComputableInOWithOutput (fun p : Desc × List (List Bool) => some p.1.q₀)
        (encProd eDesc (encList encBits)) eSym
        (fun p => (encProd eDesc (encList encBits) p).length)
        (fun p => (encProd eDesc (encList encBits) p).length) :=
      (((ComputableInDegree.optionSome (enc₁ := encUnary) (enc := eSym)).inO_one.comp_linear
        ((ComputableInOWithOutput.of_linear
          (by degree : ComputableInDegree Desc.q₀ eDesc encUnary 1 1)).comp_linear
          hd)).mono 4 (fun _ => by omega) (fun _ => by omega))
    have hcs : ComputableInOWithOutput
        (fun p : Desc × List (List Bool) => (⟨p.1, some p.1.q₀, .empty, true⟩ : CtrlState))
        (encProd eDesc (encList encBits)) encCtrlState
        (fun p => (encProd eDesc (encList encBits) p).length)
        (fun p => (encProd eDesc (encList encBits) p).length) :=
      (encCtrlState_mk_inO hd hq0
        (ComputableInOWithOutput.const (encMid := encFinite OutputSummary) OutputSummary.empty)
        (ComputableInOWithOutput.const (encMid := encBool) true)).mono 8
        (fun _ => by omega) (fun _ => by omega)
    exact (hcs.prod hτ).mono 2 (fun _ => by omega) (fun _ => by omega)
  have hfin_check : ComputableInOWithOutput
      (fun s : CtrlState => s.ok && s.state.isNone && decide (s.track = .accept))
      encCtrlState encBool (fun s => (encCtrlState s).length)
      (fun s => (encCtrlState s).length) := by
    have hnone := (ComputableInDegree.isSome encUnary).inO_one.not'.comp_linear
      encCtrlState_state_inO
    have hacc :=
      (ComputableInDegree.of_finite (encIn := encFinite OutputSummary) (encMid := encBool)
        fun t => decide (t = .accept)).inO_one.comp_linear encCtrlState_track_inO
    refine (((encCtrlState_ok_inO.and' hnone).and' hacc).mono 8
      (fun _ => by omega) (fun _ => by omega)).of_enc_eq fun s => ?_
    simp only [Function.comp_apply]
    cases s.state <;> rfl
  -- Phase 3: normalize the time and space bounds into `(τ.length + 1) * (D + maxFrame + 1) ^ d`.
  obtain ⟨M, hM⟩ : ∃ m : ℕ, m = 128 + 32 * C_tr := ⟨_, rfl⟩
  have hctrl_scale {N X : ℕ} :
      (M ^ d + 16 * C_tr + 64) * (N + X + 1) =
        M ^ d * N + M ^ d * X + M ^ d + (16 * C_tr + 64) * N +
          (16 * C_tr + 64) * X + (16 * C_tr + 64) ∧
      10 * N ≤ (16 * C_tr + 64) * N :=
    ⟨by ring, Nat.mul_le_mul_right N (by omega)⟩
  refine ⟨d, (hfin_check.comp_linear (hfold.comp hinit)).mono (M ^ d + 16 * C_tr + 64)
    (fun p => ?_) (fun p => ?_)⟩
  all_goals
    set N := (encProd eDesc (encList encBits) p).length
    have hcs_len : (encCtrlState (mkInit p).1).length ≤ 4 * (eDesc p.1).length + 2 * C_tr + 8 := by
      have htr : (encFinite OutputSummary OutputSummary.empty).length < C_tr := by
        refine (length_encFinite_lt _).trans ?_
        rw [hC_tr]
        omega
      have hq0 : (eSym (some p.1.q₀)).length ≤ (eDesc p.1).length + 2 :=
        length_encProd_eSym_le_eDesc p.1 _ (Or.inl rfl)
      enc_len [mkInit, encCtrlState_apply, encCtrlStateFields, -encSilentOption_some]
    have hl : lMax (mkInit p) + 1 ≤ M * ((eDesc p.1).length + listMax List.length p.2 + 1) := by
      dsimp only [lMax, mkInit]
      rw [hM]
      nlinarith
    have hpow : (lMax (mkInit p) + 1) ^ d ≤
        M ^ d * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hl d
    have h1pow : 1 ≤ ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d :=
      Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hMpow : 1 ≤ M ^ d := Nat.one_le_pow _ _ (by
      rw [hM]
      omega)
  · have hmul := Nat.mul_le_mul_left (p.2.length + 1) hpow
    have heq : (p.2.length + 1) *
          (M ^ d * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d) =
        M ^ d * ((p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d) := by
      ring
    set X := (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d
    obtain ⟨hbig, h10N⟩ := hctrl_scale (N := N) (X := X)
    have hmk2 : (mkInit p).2 = p.2 := rfl
    rw [hmk2]
    omega
  · set X := ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d
    obtain ⟨hbig, h10N⟩ := hctrl_scale (N := N) (X := X)
    omega

/-! ### Streaming input-tape and work-tape verification certificates -/

/-- Shared `16 ^ d` scaling arithmetic for `checkInTape_inO` and `checkWorkTapeAt_inO`. -/
private lemma stream_lMax16_bounds {d L A len N M : ℕ}
    (hl : L + 1 ≤ 16 * A) (hA : 1 ≤ A) :
    (len + 1) * (L + 1) ^ d ≤ 16 ^ d * ((len + 1) * A ^ d) ∧
    (L + 1) ^ d ≤ 16 ^ d * ((len + 1) * A ^ d) ∧
    len ≤ (len + 1) * A ^ d ∧
    1 ≤ 16 ^ d ∧
    (16 ^ d + M) * (N + (len + 1) * A ^ d + 1) =
      16 ^ d * N + 16 ^ d * ((len + 1) * A ^ d) + 16 ^ d +
        M * N + M * ((len + 1) * A ^ d) + M := by
  have hpow : (L + 1) ^ d ≤ 16 ^ d * A ^ d := (Nat.pow_le_pow_left hl d).trans_eq (mul_pow _ _ _)
  have hmul : (len + 1) * (L + 1) ^ d ≤ 16 ^ d * ((len + 1) * A ^ d) :=
    (Nat.mul_le_mul_left (len + 1) hpow).trans_eq (by ring)
  exact ⟨hmul, (Nat.le_mul_of_pos_left _ (Nat.succ_pos len)).trans hmul,
    (Nat.le_succ len).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hA)),
    Nat.one_le_pow d 16 (by decide), by ring⟩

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
    (encP := eDesc) (encA := encBits) (encB := encInOp)
    (fun q : Desc × List Bool => [inOpOfFrame q.1 q.2]) hemit
  have hextr := hextr_raw.of_enc_eq (encC := encList encInOp)
    (g := fun q : Desc × List (List Bool) => q.2.map (inOpOfFrame q.1)) fun q =>
      congrArg (encList encInOp) (by
        induction q.2 with
        | nil => rfl
        | cons _ _ ih => simp [ih])
  have hops := hextr.comp ((encInTapeCheckIn_desc_inO.prod encInTapeCheckIn_trace_inO).mono
    (T' := fun p => (encInTapeCheckIn p).length) (S' := fun p => (encInTapeCheckIn p).length)
    4 (fun _ => by omega) (fun _ => by omega))
  have hfull := simInTape_inO.comp_linear (encInTapeCheckIn_rawIn_inO.prod hops)
  refine ⟨d, (hfull.of_enc_eq fun _ => rfl).mono 16 (fun p => ?_) (fun p => ?_)⟩
  all_goals
    have hlen_p : (encProd eDesc (encList encBits) (p.desc, p.trace)).length ≤
        2 * (encInTapeCheckIn p).length := by enc_len [encInTapeCheckIn_apply]
    dsimp only [encStateStream, encBits_apply]
    have hlm : listMax (fun a : List Bool => a.length) p.trace = listMax List.length p.trace := rfl
    rw [hlm]
    omega

private lemma computableInPolyTime_workSymAct :
    ComputableInPolyTime
      (fun q : DescTape × List Bool =>
        ((q.1.desc.table.getD (ofBits q.2) default).1.work.getD q.1.tapeIdx none,
         (q.1.desc.table.getD (ofBits q.2) default).2.workTapes.getD q.1.tapeIdx
          (none, (0 : SignType))))
      (encProd encDescTape encBits) (encProd eSym eTA) := by
  polytime

private lemma computableInPolyTime_encWorkOp :
    ComputableInPolyTime
      (fun r : Option ℕ × (Option (Option ℕ) × SignType) =>
        [(⟨optNatToBit r.1, optOptNatToBit r.2.1, r.2.2⟩ : WorkOp)])
      (encProd eSym eTA) (encList encWorkOp) := by
  have hop : ComputableInPolyTime
      (fun r : Option ℕ × (Option (Option ℕ) × SignType) =>
        (⟨optNatToBit r.1, optOptNatToBit r.2.1, r.2.2⟩ : WorkOp))
      (encProd eSym eTA) encWorkOp :=
    (by polytime : ComputableInPolyTime
        (fun r : Option ℕ × (Option (Option ℕ) × SignType) =>
          encOptBool (optNatToBit r.1) ++ encOptOptBool (optOptNatToBit r.2.1) ++ encSign2 r.2.2)
        (encProd eSym eTA) encBits).of_enc_eq fun r => by
      simp only [encWorkOp, Function.Embedding.coeFn_mk, encWorkOpFun, encBits_apply]
  polytime

private lemma computableInPolyTime_workOpOfFrame :
    ComputableInPolyTime (fun q : DescTape × List Bool => [workOpOfFrame q.1.desc q.1.tapeIdx q.2])
      (encProd encDescTape encBits) (encList encWorkOp) :=
  (computableInPolyTime_encWorkOp.comp computableInPolyTime_workSymAct).of_enc_eq fun _ => rfl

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
    (encP := encDescTape) (encA := encBits) (encB := encWorkOp)
    (fun q : DescTape × List Bool => [workOpOfFrame q.1.desc q.1.tapeIdx q.2])
    computableInPolyTime_workOpOfFrame
  have hextr := hextr_raw.of_enc_eq (encC := encList encWorkOp)
    (g := fun q : DescTape × List (List Bool) => q.2.map (workOpOfFrame q.1.desc q.1.tapeIdx))
    fun q => congrArg (encList encWorkOp) (by
      induction q.2 with
      | nil => rfl
      | cons _ _ ih => simp [ih])
  have hfull := simWorkTape_inO.comp_linear hextr
  refine ⟨d, (hfull.of_enc_eq fun _ => rfl).mono (16 ^ d + 16) (fun p => ?_) (fun p => ?_)⟩
  all_goals
    clear hextr hextr_raw hfull
    dsimp only [encStateStream, encBits_apply]
    have hlm : listMax (fun a : List Bool => a.length) p.2 = listMax List.length p.2 := rfl
    rw [hlm]
    have hlMax : (encDescTape p.1).length + listMax List.length p.2 + 1 ≤
        16 * ((eDesc p.1.desc).length + p.1.tapeIdx + listMax List.length p.2 + 1) := by
      enc_len [encDescTape_apply]
    obtain ⟨hmul, hpow_le, hp2_le, h16, hbig⟩ := stream_lMax16_bounds (d := d)
      (L := (encDescTape p.1).length + listMax List.length p.2)
      (A := (eDesc p.1.desc).length + p.1.tapeIdx + listMax List.length p.2 + 1)
      (len := p.2.length) (N := (encProd encDescTape (encList encBits) p).length)
      (M := 16) hlMax (Nat.succ_pos _)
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
  have hj1 :
    ComputableInOWithOutput (fun s : WorkLoopState => s.tapeIdx + 1) encWorkLoopState encUnary
      (fun s => (encWorkLoopState s).length) (fun s => (encWorkLoopState s).length) :=
    ((ComputableInDegree.unary_succ.inO_one).comp_linear encWorkLoopState_tapeIdx_inO).mono 4
      (fun _ => by omega) (fun _ => by omega)
  have hdt := encDescTape_mk_inO encWorkLoopState_desc_inO encWorkLoopState_tapeIdx_inO
  have hchk := hW.comp ((hdt.prod encWorkLoopState_trace_inO).mono
    (T' := fun s => (encWorkLoopState s).length) (S' := fun s => (encWorkLoopState s).length)
    8 (fun _ => by omega) (fun _ => by omega))
  refine ⟨d, ((encWorkLoopState_mk_inO encWorkLoopState_desc_inO encWorkLoopState_trace_inO hj1
    (encWorkLoopState_ok_inO.ite hchk (ComputableInOWithOutput.const false))).of_enc_eq
    (g := workLoopStep) fun _ => rfl).mono 16 (fun s => ?_) (fun s => ?_)⟩
  all_goals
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
  have hn_unary : ComputableInOWithOutput (fun p : Desc × List (List Bool) => p.1.tapes)
      (encProd eDesc (encList encBits)) encUnary
      (fun p => (encProd eDesc (encList encBits) p).length)
      (fun p => (encProd eDesc (encList encBits) p).length) :=
    ((ComputableInOWithOutput.of_linear
      (by degree : ComputableInDegree Desc.tapes eDesc encUnary 1 1)).comp_linear
      (ComputableInOWithOutput.fst eDesc (encList encBits))).mono 4
      (fun _ => by omega) (fun _ => by omega)
  have hlen_nat : ComputableInOWithOutput (fun p : Desc × List (List Bool) => p.1.tapes)
      (encProd eDesc (encList encBits)) encNat
      (fun p => (encProd eDesc (encList encBits) p).length)
      (fun p => (encProd eDesc (encList encBits) p).length) :=
    ((ComputableInOWithOutput.lengthNat.comp_linear
      ((ComputableInOWithOutput.of_eq (encIn := encUnary) (encMid := encBits) fun _ =>
        rfl).comp_linear
        hn_unary)).of_enc_eq fun p => by simp).mono 4
      (fun _ => by omega) (fun _ => by omega)
  refine hlen_nat.mono 2 (fun p => ?_) (fun _ => by omega)
  have hle : (encProd eDesc (encList encBits) p).length ≤
      ((eDesc p.1).length + 1) * ((encProd eDesc (encList encBits) p).length + 1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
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
      (ComputableInOWithOutput.const true)).mono 8
    (fun _ => by omega) (fun _ => by omega)

private lemma checkAllWorkTapes_inO :
    ∃ d₃ : ℕ, ComputableInOWithOutput (fun p : Desc × List (List Bool) => checkAllWorkTapes p.1 p.2)
      (encProd eDesc (encList encBits)) encBool
      (fun p => ((eDesc p.1).length + 1) *
        ((encProd eDesc (encList encBits) p).length +
          (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d₃))
      (fun p => (encProd eDesc (encList encBits) p).length +
        (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d₃) := by
  obtain ⟨d, hstep⟩ := workLoopStep_inO
  have htapes_le (d' : Desc) : d'.tapes ≤ (eDesc d').length := by enc_len [eDesc_apply]
  -- Phase 1: bound intermediate state lengths and per-round costs across `r ≤ p.1.tapes`.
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
    have hpow : ((eDesc p.1).length + r + listMax List.length p.2 + 1) ^ d ≤
        2 ^ d * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d :=
      (Nat.pow_le_pow_left (by omega) d).trans_eq (mul_pow _ _ _)
    have hmul : (p.2.length + 1) * ((eDesc p.1).length + r + listMax List.length p.2 + 1) ^ d ≤
        2 ^ d * ((p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d) :=
      (Nat.mul_le_mul_left (p.2.length + 1) hpow).trans_eq (by ring)
    dsimp only [R, B] at hlenB ⊢
    omega
  -- Phase 2: iterate `workLoopStep` `p.1.tapes` times and simplify the aggregated bounds.
  have hit := ComputableInOWithOutput.iterate checkAllWorkTapes_tapes_bin_inO workLoopInit_inO hstep
    (R := R) (Q := R) (B := B) hRQ hRQ hB_bound
  refine ⟨max d 2, ((encWorkLoopState_ok_inO.comp_linear hit).of_enc_eq fun _ => rfl).mono
    (2 ^ d + 64) (fun p => ?_) (fun p => ?_)⟩
  all_goals
    have hpowd : (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d ≤
        (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ max d 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d 2))
    set D := (eDesc p.1).length + 1
    set N := (encProd eDesc (encList encBits) p).length
    set X := (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ max d 2
    have h1X : 1 ≤ X := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
    have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hmul2d := Nat.mul_le_mul_left (2 ^ d) hpowd
  · have ht : p.1.tapes ≤ (eDesc p.1).length := htapes_le p.1
    have hnat : (encNat p.1.tapes).length ≤ (eDesc p.1).length :=
      (length_encNat_le_self p.1.tapes).trans ht
    have hsq : ((encNat p.1.tapes).length + 1) ^ 2 ≤ X :=
      ((Nat.pow_le_pow_left (by omega : (encNat p.1.tapes).length + 1 ≤
        (eDesc p.1).length + listMax List.length p.2 + 1) 2).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d 2))).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos p.2.length))
    have hR : R p + B p + ((encNat p.1.tapes).length + 1) ^ 2 ≤
        16 * N + (2 ^ d + 1) * X + 32 := by
      have hX1 : (2 ^ d + 1) * X = 2 ^ d * X + X := by ring
      dsimp only [R, B]
      omega
    have hmul := Nat.mul_le_mul (by omega : p.1.tapes + 1 ≤ D) hR
    have hND : D * (N + 1) ≤ D * N + D * X := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right D h1X) _
    have hsum : D * (16 * N + (2 ^ d + 1) * X + 32) =
        16 * (D * N) + (2 ^ d + 1) * (D * X) + 32 * D := by ring
    have h32D : 32 * D ≤ 32 * (D * X) := Nat.mul_le_mul_left 32 (Nat.le_mul_of_pos_right D h1X)
    have hbig : (2 ^ d + 64) * (D * (N + X) + 1) =
        2 ^ d * (D * N) + 64 * (D * N) + (2 ^ d + 1) * (D * X) + 63 * (D * X) + (2 ^ d + 64) := by
      ring
    have hN_le_DN : N ≤ D * N := Nat.le_mul_of_pos_left N (Nat.succ_pos _)
    omega
  · have hD_le_N : (eDesc p.1).length ≤ N := by enc_len [N]
    have hnat : (encNat p.1.tapes).length ≤ (eDesc p.1).length :=
      (length_encNat_le_self p.1.tapes).trans (htapes_le p.1)
    have hR : R p ≤ 8 * N + 16 + 2 ^ d * X := by
      dsimp only [R]
      omega
    have hbig : (2 ^ d + 64) * (N + X + 1) =
        2 ^ d * N + 64 * N + 2 ^ d * X + 64 * X + (2 ^ d + 64) := by ring
    dsimp only [B]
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
  hdτ_len : (encProd eDesc (encList encBits) (p.desc, frames p.rawTrace)).length ≤
    2 * ((eDesc p.desc).length + 1) + 2 * p.rawTrace.length + 3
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
  hc1_s : ((eDesc p.desc).length + listMax List.length (frames p.rawTrace) + 1) ^ d₁ ≤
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
  set N := (encValidTranscriptIn p).length
  set D := (eDesc p.desc).length + 1
  set X := (p.budget + 1) * D ^ d_tr
  have hD_le_N : (eDesc p.desc).length ≤ N := by enc_len [N, encValidTranscriptIn_apply]
  have hraw_le_N : p.rawIn.length ≤ N := by enc_len [N, encValidTranscriptIn_apply]
  have hrawτ_le_N : p.rawTrace.length ≤ N := by enc_len [N, encValidTranscriptIn_apply]
  have hτ_le_N := length_encList_frames_le p.rawTrace
  have hd1 : d₁ ≤ d_tr := Nat.le_succ_of_le ((le_max_left _ _).trans (le_max_left _ _))
  have hd2 : d₂ ≤ d_tr := Nat.le_succ_of_le ((le_max_right _ _).trans (le_max_left _ _))
  have hd3 : d₃ ≤ d_tr := Nat.le_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))
  have hd3s : d₃ + 1 ≤ d_tr := Nat.succ_le_succ ((le_max_left _ _).trans (le_max_right _ _))
  have hd_ge2 : 2 ≤ d_tr := Nat.succ_le_succ ((le_max_right _ _).trans (le_max_right _ _))
  have hbase : (eDesc p.desc).length + listMax List.length (frames p.rawTrace) + 1 ≤ 2 * D := by
    omega
  -- Uniform power bounds once every frame has width `≤ D`.
  have hpow (e : ℕ) (he : e ≤ d_tr) :
      ((eDesc p.desc).length + listMax List.length (frames p.rawTrace) + 1) ^ e ≤
        2 ^ d_tr * D ^ d_tr :=
    ((Nat.pow_le_pow_left hbase e).trans
      (Nat.pow_le_pow_right (by omega) he)).trans_eq (mul_pow _ _ _)
  have hpow_mul (e : ℕ) (he : e ≤ d_tr) :
      ((frames p.rawTrace).length + 1) *
        ((eDesc p.desc).length + listMax List.length (frames p.rawTrace) + 1) ^ e ≤
        2 ^ d_tr * X := by
    refine (Nat.mul_le_mul (by omega : (frames p.rawTrace).length + 1 ≤ p.budget + 1)
      (hpow e he)).trans_eq ?_
    dsimp only [X]
    ring
  -- Bound the encoded `(desc, frames)` input length and its product with `D`.
  have hdτ_len : (encProd eDesc (encList encBits) (p.desc, frames p.rawTrace)).length ≤
      2 * D + 2 * p.rawTrace.length + 3 := by enc_len [D]
  have hdτ_mulD : D * (encProd eDesc (encList encBits) (p.desc, frames p.rawTrace)).length ≤
      2 * (D * (p.rawTrace.length + 1)) + 4 * X := by
    have hD2 : D * D ≤ X := by
      calc D * D = D ^ 2 := (sq D).symm
        _ ≤ D ^ d_tr := Nat.pow_le_pow_right (Nat.succ_pos _) hd_ge2
        _ ≤ X := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hD1 : D ≤ X := (Nat.le_self_pow (Nat.succ_ne_zero _) D).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hstep : D * (2 * D + 2 * p.rawTrace.length + 3) =
        2 * (D * D) + 2 * (D * (p.rawTrace.length + 1)) + D := by ring
    have := Nat.mul_le_mul_left D hdτ_len
    omega
  have hpow_mulD : D * (((frames p.rawTrace).length + 1) *
      ((eDesc p.desc).length + listMax List.length (frames p.rawTrace) + 1) ^ d₃) ≤
      2 ^ d_tr * X := by
    have h1' : ((eDesc p.desc).length + listMax List.length (frames p.rawTrace) + 1) ^ d₃ ≤
        2 ^ d₃ * D ^ d₃ :=
      (Nat.pow_le_pow_left hbase d₃).trans_eq (mul_pow _ _ _)
    have h2' : D * (2 ^ d₃ * D ^ d₃) ≤ 2 ^ d_tr * D ^ d_tr := by
      calc D * (2 ^ d₃ * D ^ d₃) = 2 ^ d₃ * D ^ (d₃ + 1) := by
            rw [pow_succ']
            ring
        _ ≤ 2 ^ d_tr * D ^ d_tr :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd3)
            (Nat.pow_le_pow_right (Nat.succ_pos _) hd3s)
    calc D * (((frames p.rawTrace).length + 1) *
          ((eDesc p.desc).length + listMax List.length (frames p.rawTrace) + 1) ^ d₃)
        = ((frames p.rawTrace).length + 1) *
            (D * ((eDesc p.desc).length + listMax List.length (frames p.rawTrace) + 1) ^ d₃) := by
          ring
      _ ≤ (p.budget + 1) * (D * (2 ^ d₃ * D ^ d₃)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left D h1')
      _ ≤ (p.budget + 1) * (2 ^ d_tr * D ^ d_tr) := Nat.mul_le_mul_left _ h2'
      _ = 2 ^ d_tr * X := by
          dsimp only [X]
          ring
  refine ⟨hdτ_len, hdτ_mulD, by enc_len [encInTapeCheckIn_apply], hpow_mul d₁ hd1,
    (hpow d₁ hd1).trans ?_, hpow_mul d₂ hd2, hpow_mul d₃ hd3, hpow_mulD⟩
  have hXeq : 2 ^ d_tr * X = (p.budget + 1) * (2 ^ d_tr * D ^ d_tr) := by
    dsimp only [X]
    ring
  rw [hXeq]
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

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
  -- Phase 1: build the linear-time pre-checks (frame splitting, width cap, length guard).
  let toL {β : Type} {e : β ↪ List Bool} {f : ValidTranscriptIn → β} {T S}
      (h : ComputableInOWithOutput f encValidTranscriptIn e T S) (c : ℕ)
      (hT : ∀ p, T p ≤ c * ((encValidTranscriptIn p).length + 1) := by exact fun _ => by omega)
      (hS : ∀ p, S p ≤ c * ((encValidTranscriptIn p).length + 1) := by exact fun _ => by omega) :=
    h.mono (T' := fun p => (encValidTranscriptIn p).length)
      (S' := fun p => (encValidTranscriptIn p).length) c hT hS
  have hτ := toL (f := fun p => frames p.rawTrace)
    (computableInDegree_frames.inO_one.comp_linear encValidTranscriptIn_rawTrace_inO) 2
  have hcap := toL (f := fun p => (eDesc p.desc).length + 1)
    (ComputableInDegree.unary_succ.inO_one.comp_linear
      (ComputableInOWithOutput.lengthUnary.comp_linear
        ((ComputableInOWithOutput.of_eq (encIn := eDesc)
        (encMid := encBits) fun _ => rfl).comp_linear encValidTranscriptIn_desc_inO))) 8
  have hτBits := toL (f := fun p => encList encBits (frames p.rawTrace))
    ((ComputableInOWithOutput.of_eq (encIn := encList encBits) (encMid := encBits)
      fun _ => rfl).comp_linear hτ) 2
  have hmax := toL (checkMaxFrameLen_inO.comp_linear (hcap.prod hτBits)).not' 16
  have hτlen := toL ((ComputableInOWithOutput.listLengthBin encBits).comp_linear hτ) 2
  have hlen_le := toL (((ComputableInOWithOutput.of_linear ComputableInDegree.natLe).comp_linear
    (hτlen.prod encValidTranscriptIn_budget_inO)).not') 8
  have hdτ := toL (encValidTranscriptIn_desc_inO.prod hτ) 4
  have hdrawτ := toL (encInTapeCheckIn_mk_inO encValidTranscriptIn_desc_inO
    encValidTranscriptIn_rawIn_inO hτ) 8
  -- Phase 2: compose the guarded decision tree and bound time/space in every branch.
  have hfull := hmax.ite (ComputableInOWithOutput.const false)
    (hlen_le.ite (ComputableInOWithOutput.const false)
      ((hCtrl.comp hdτ).not'.ite (ComputableInOWithOutput.const false)
        ((hIn.comp hdrawτ).not'.ite (ComputableInOWithOutput.const false) (hWork.comp hdτ))))
  let d_tr := transcriptDeg d₁ d₂ d₃
  have hd_ge2 : 2 ≤ d_tr := Nat.succ_le_succ ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨d_tr, Nat.succ_pos _,
    (hfull.of_enc_eq fun _ => rfl).mono (8 ^ d_tr + 64) (fun p => ?_) (fun p => ?_)⟩
  all_goals
    set N := (encValidTranscriptIn p).length
    set D := (eDesc p.desc).length + 1 with hD_def
    set X := (p.budget + 1) * D ^ d_tr with hX_def
    have hD_le_N : (eDesc p.desc).length ≤ N := by enc_len [N, encValidTranscriptIn_apply]
    have hrawτ_le_N : p.rawTrace.length ≤ N := by enc_len [N, encValidTranscriptIn_apply]
    have h1X : 1 ≤ X := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
    have h8d : 1 ≤ 8 ^ d_tr := Nat.one_le_pow d_tr 8 (by decide)
    have h2d : 1 ≤ 2 ^ d_tr := Nat.one_le_two_pow
    have hbig : (8 ^ d_tr + 64) * (N + D * (p.rawTrace.length + 1) + X + 1) =
        (8 ^ d_tr + 64) * N + (8 ^ d_tr + 64) * (D * (p.rawTrace.length + 1)) +
          (8 ^ d_tr + 64) * X + (8 ^ d_tr + 64) := by ring
    have h32N : 32 * N ≤ (8 ^ d_tr + 64) * N :=
      Nat.mul_le_mul_right N (Nat.le_trans (by decide) (Nat.le_add_left 64 _))
    simp only [Function.comp_apply, ← hD_def]
    cases h1 : checkMaxFrameLen D (encList encBits (frames p.rawTrace))
    · simp only [Bool.not_false, ↓reduceIte]
      omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hmaxW : listMax List.length (frames p.rawTrace) ≤ D := listMax_le fun w hw => by
        simpa only [encBits_apply] using
          (checkMaxFrameLen_encList_iff encBits D (frames p.rawTrace)).mp h1 w hw
      by_cases h2 : ¬ (frames p.rawTrace).length ≤ p.budget
      · simp only [h2, decide_false, Bool.not_false, ↓reduceIte]
        omega
      · have h2t : (frames p.rawTrace).length ≤ p.budget := not_not.mp h2
        simp only [h2t, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨_, hdτ_mulD, hdrawτ_len, hc1_b, hc1_s, hc2_b, hc3_b, hpow_mulD⟩ :=
          validTranscript_core_bounds (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) p hmaxW h2t
        have hd_tr_eq : transcriptDeg d₁ d₂ d₃ = d_tr := rfl
        simp only [hd_tr_eq, ← hD_def, ← hX_def]
          at hdτ_mulD hdrawτ_len hc1_b hc1_s hc2_b hc3_b hpow_mulD
        have h8X : 8 * (2 ^ d_tr * X) ≤ (8 ^ d_tr + 64) * X := by
          have h8_le : 8 * 2 ^ d_tr ≤ 8 ^ d_tr := by
            calc 8 * 2 ^ d_tr = 2 ^ (3 + d_tr) := (pow_add 2 3 d_tr).symm
              _ ≤ 2 ^ (3 * d_tr) := Nat.pow_le_pow_right (by decide) (by omega)
              _ = 8 ^ d_tr := pow_mul 2 3 d_tr
          exact Nat.mul_assoc 8 _ X ▸ Nat.mul_le_mul_right X (by omega)
        have h4DP : 4 * (D * (p.rawTrace.length + 1)) ≤
            (8 ^ d_tr + 64) * (D * (p.rawTrace.length + 1)) :=
          Nat.mul_le_mul_right _ (Nat.le_trans (by decide) (Nat.le_add_left 64 _))
        have h4X : 4 * X + 2 ^ d_tr * X + 2 ^ d_tr * X + 2 ^ d_tr * X ≤ (8 ^ d_tr + 64) * X := by
          have := Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left X (Nat.two_pow_pos d_tr))
          omega
        cases h3 : checkCtrl p.desc (frames p.rawTrace)
        · simp only [Bool.not_false, ↓reduceIte]
          omega
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases h4 : checkInTape p.desc p.rawIn (frames p.rawTrace)
          · simp only [Bool.not_false, ↓reduceIte]
            omega
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have := Nat.mul_add D
              (encProd eDesc (encList encBits) (p.desc, frames p.rawTrace)).length
              (((frames p.rawTrace).length + 1) *
                ((eDesc p.desc).length + listMax List.length (frames p.rawTrace) + 1) ^ d₃)
            omega

end Cslib.Complexity.LinearNTIME
