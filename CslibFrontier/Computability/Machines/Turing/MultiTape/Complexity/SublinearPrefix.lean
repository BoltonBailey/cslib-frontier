/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.OutputToTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sublinear Framed-Prefix Extraction on Multi-Tape Turing Machines

Multi-tape Turing machine complexity primitives for sublinear-time computation on framed pairs
`encPair encA encBits (a, v) = frame (encA a) ++ v`. Unlike full-input frame transducers, these
machines halt immediately after reading the framed header `frame (encA a)` or the requested prefix
`v.take (L a)` without scanning the remainder of `v`.

## Main results

* `Turing.MultiTapeTM.ComputableInO.fstAfterFrame`: extracts the framed first component `a` from
  `encPair encA encBits (a, v)` in `O(|encA a|)` time and charged space `O(|encA a|)` (realized by
  a zero-work-tape machine), without scanning `v`.
* `Turing.MultiTapeTM.ComputableInO.takeAfterFrame`: computes a unary prefix length `L a` and
  extracts `v.take (L a)` from `encPair encA encBits (a, v)` in `O(|encA a| + T_L a + L a)` time
  and charged space `O(|encA a| + S_L a + L a)`, without scanning past the extracted prefix.
-/

public section

namespace Turing.MultiTapeTM

private lemma frameMatch_append (u v : List Bool) :
    ∀ j < (frame u).length, (frame u ++ v)[0 + j]? = (frame u)[j]? := by
  intro j hj
  simp only [zero_add]
  exact List.getElem?_append_left hj

private lemma frameMatch_nil {w : List Bool} {i : ℕ}
    (hi : i + (frame ([] : List Bool)).length ≤ w.length)
    (hmatch : ∀ j < (frame ([] : List Bool)).length, w[i + j]? = (frame ([] : List Bool))[j]?) :
    ∃ h : i < w.length, w[i] = false := by
  have hi_lt : i < w.length := by
    have := length_frame ([] : List Bool)
    omega
  refine ⟨hi_lt, ?_⟩
  have h0 := hmatch 0 (by simp)
  simp only [Nat.add_zero] at h0
  rw [List.getElem?_eq_getElem hi_lt] at h0
  exact Option.some.inj h0

private lemma frameMatch_cons {b : Bool} {u w : List Bool} {i : ℕ}
    (hi : i + (frame (b :: u)).length ≤ w.length)
    (hmatch : ∀ j < (frame (b :: u)).length, w[i + j]? = (frame (b :: u))[j]?) :
    ∃ (hi0 : i < w.length) (hi1 : i + 1 < w.length),
      w[i] = true ∧ w[i + 1] = b ∧ i + 2 + (frame u).length ≤ w.length ∧
      ∀ j < (frame u).length, w[(i + 2) + j]? = (frame u)[j]? := by
  have hlen : (frame (b :: u)).length = 2 * u.length + 3 := by
    rw [length_frame]
    simp only [List.length_cons]
    omega
  have hi0 : i < w.length := by omega
  have hi1 : i + 1 < w.length := by omega
  have hget0 : w[i] = true := by
    have h0 := hmatch 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [List.getElem?_eq_getElem hi0] at h0
    simpa using Option.some.inj h0
  have hget1 : w[i + 1] = b := by
    have h1 := hmatch 1 (by omega)
    rw [List.getElem?_eq_getElem hi1] at h1
    simpa using Option.some.inj h1
  refine ⟨hi0, hi1, hget0, hget1, by rw [length_frame]; omega, ?_⟩
  intro j hj
  have hj' : j + 2 < (frame (b :: u)).length := by
    rw [length_frame] at hj
    omega
  have hm := hmatch (j + 2) hj'
  rw [show i + (j + 2) = i + 2 + j by omega] at hm
  simpa [frame_cons] using hm

private inductive FramePrefixState
  | marker
  | bit
  deriving DecidableEq

private instance : Finite FramePrefixState :=
  Finite.of_surjective (fun b : Bool => if b then .marker else .bit) fun q => by
    cases q; exacts [⟨true, rfl⟩, ⟨false, rfl⟩]

/-- Zero-work-tape machine reading only `frame u` from `frame u ++ v` and halting immediately at
the frame terminator, emitting `u` in `2 * u.length + 1` steps. -/
private noncomputable def readFramePrefixTM : MultiTapeTM 0 Bool FramePrefixState :=
  MultiTapeTM.ofTr .marker fun q inp _ =>
    match q, inp with
    | .marker, some true =>
        { inputTape := 1, workTapes := Fin.elim0, output := none, state := some .bit }
    | .marker, _ =>
        { inputTape := 0, workTapes := Fin.elim0, output := none, state := none }
    | .bit, some b =>
        { inputTape := 1, workTapes := Fin.elim0, output := some b, state := some .marker }
    | .bit, none =>
        { inputTape := 0, workTapes := Fin.elim0, output := none, state := none }

private def framePrefixCfg (input : List Bool) (st : Option FramePrefixState)
    (pos : Fin (input.length + 2)) (o : List Bool) : Cfg 0 Bool FramePrefixState input :=
  ⟨st, pos, fun _ _ => none, fun _ => 0, o⟩

private theorem runFrom_readFramePrefixTM (u v : List Bool) (i : ℕ)
    (hi : i + (frame u).length ≤ v.length)
    (hmatch : ∀ j < (frame u).length, v[i + j]? = (frame u)[j]?)
    (o : List Bool) :
    readFramePrefixTM.runFrom
      (framePrefixCfg v (some .marker) ⟨i + 1, by omega⟩ o) (2 * u.length + 1) =
      framePrefixCfg v none ⟨i + 2 * u.length + 1, by
        have := length_frame u; omega⟩ (o ++ u) := by
  induction u generalizing i o with
  | nil =>
    obtain ⟨hi_lt, hget⟩ := frameMatch_nil hi hmatch
    have hsym : (framePrefixCfg v (some .marker) ⟨i + 1, by omega⟩ o).inputSymbol = some false := by
      rw [inputSymbolInner i (by simp [framePrefixCfg]; omega) hi_lt, hget]
    conv_lhs => rw [show 2 * ([] : List Bool).length + 1 = 1 from rfl]
    rw [runFrom_one, step_of_state rfl, hsym]
    tm_step [framePrefixCfg, readFramePrefixTM]
  | cons b u ih =>
    obtain ⟨hi0, hi1, hget0, hget1, hi', hmatch'⟩ := frameMatch_cons hi hmatch
    have hsym0 : (framePrefixCfg v (some .marker) ⟨i + 1, by omega⟩ o).inputSymbol = some true := by
      rw [inputSymbolInner i (by simp [framePrefixCfg]; omega) hi0, hget0]
    have hsym1 : (framePrefixCfg v (some .bit) ⟨i + 2, by omega⟩ o).inputSymbol = some b := by
      rw [inputSymbolInner (i + 1) (by simp [framePrefixCfg]; omega) hi1, hget1]
    have hstep0 : readFramePrefixTM.step (framePrefixCfg v (some .marker) ⟨i + 1, by omega⟩ o) =
        framePrefixCfg v (some .bit) ⟨i + 2, by omega⟩ o := by
      rw [step_of_state rfl, hsym0]
      tm_step [framePrefixCfg, readFramePrefixTM]
    have hstep1 : readFramePrefixTM.step (framePrefixCfg v (some .bit) ⟨i + 2, by omega⟩ o) =
        framePrefixCfg v (some .marker) ⟨i + 3, by omega⟩ (o ++ [b]) := by
      rw [step_of_state rfl, hsym1]
      tm_step [framePrefixCfg, readFramePrefixTM]
    conv_lhs =>
      rw [show 2 * (b :: u).length + 1 = 1 + (1 + (2 * u.length + 1)) by
        simp only [List.length_cons]; omega]
    rw [runFrom_add, runFrom_one, hstep0, runFrom_add, runFrom_one, hstep1,
      show (⟨i + 3, by omega⟩ : Fin (v.length + 2)) = ⟨i + 2 + 1, by omega⟩ from rfl,
      ih (i + 2) hi' hmatch' (o ++ [b])]
    congr 1
    · ext; simp only [List.length_cons]; omega
    · simp only [List.append_assoc, List.singleton_append]

/-- Sublinear first projection from `encPair encA encBits`: reads `frame (encA a)` in time
`O(|encA a|)` and charged space `O(|encA a|)` (realized by a zero-work-tape machine), without
scanning the second component `v`. -/
theorem ComputableInO.fstAfterFrame {α : Type} (encA : α ↪ List Bool) :
    ComputableInO (fun p : α × List Bool => p.1) (encPair encA encBits) encA
      (fun p => (encA p.1).length) (fun p => (encA p.1).length) := by
  refine ⟨2, ⟨0, FramePrefixState, inferInstance, readFramePrefixTM, fun ⟨a, v⟩ => ?_⟩,
    fun ⟨a, _⟩ => by dsimp only; omega⟩
  simp only [encPair_apply, encBits, Function.Embedding.refl_apply]
  set u := encA a
  have hrun := runFrom_readFramePrefixTM u (frame u ++ v) 0 (by simp) (frameMatch_append u v) []
  have hinit : readFramePrefixTM.initCfg (frame u ++ v) =
      framePrefixCfg (frame u ++ v) (some .marker) ⟨0 + 1, by simp⟩ [] := by
    tm_step [framePrefixCfg, readFramePrefixTM]
  rw [← hinit, List.nil_append] at hrun
  have hhalt : (readFramePrefixTM.runFrom (readFramePrefixTM.initCfg (frame u ++ v))
      (2 * u.length + 1)).Halted := by rw [hrun]; rfl
  have htime_le : 2 * u.length + 1 ≤ 2 * (u.length + 1) := by omega
  refine ⟨⟨2 * u.length + 1, hhalt, by rw [hrun]; rfl⟩,
    runsInTime_iff_halted.mpr (by
      rw [runFrom_eq_of_halt _ _ htime_le hhalt]; exact hhalt),
    MultiTapeNTM.runsInSpace_zero_tapes _ _ _⟩

private inductive CopyAfterFrameState
  | skipMarker
  | skipBit
  | copy
  deriving DecidableEq

private instance : Finite CopyAfterFrameState :=
  Finite.of_surjective (fun o : Option Bool =>
    match o with | none => .copy | some true => .skipMarker | some false => .skipBit)
    fun q => by cases q; exacts [⟨some true, rfl⟩, ⟨some false, rfl⟩, ⟨none, rfl⟩]

/-- One-work-tape machine that skips `frame u` on the input tape, then copies as many bits as the
unary length `L` stored on work tape `0` (stopping early at end-of-input if `v.length < L`). -/
private noncomputable def copyLenAfterFrameTM : MultiTapeTM 1 Bool CopyAfterFrameState :=
  MultiTapeTM.ofTr .skipMarker fun q inp work =>
    match q with
    | .skipMarker =>
      match inp with
      | some true =>
          { inputTape := 1, workTapes := fun _ => (none, 0),
            output := none, state := some .skipBit }
      | some false =>
          { inputTape := 1, workTapes := fun _ => (none, 0),
            output := none, state := some .copy }
      | none =>
          { inputTape := 0, workTapes := fun _ => (none, 0),
            output := none, state := none }
    | .skipBit =>
      match inp with
      | some _ =>
          { inputTape := 1, workTapes := fun _ => (none, 0),
            output := none, state := some .skipMarker }
      | none =>
          { inputTape := 0, workTapes := fun _ => (none, 0),
            output := none, state := none }
    | .copy =>
      match work 0, inp with
      | some true, some b =>
          { inputTape := 1, workTapes := fun _ => (none, 1),
            output := some b, state := some .copy }
      | _, _ =>
          { inputTape := 0, workTapes := fun _ => (none, 0),
            output := none, state := none }

private def copyCfg (input : List Bool) (st : Option CopyAfterFrameState)
    (pos : Fin (input.length + 2)) (w : List Bool) (wp : ℤ) (o : List Bool) :
    Cfg 1 Bool CopyAfterFrameState input :=
  ⟨st, pos, fun _ => tapeOfList w, fun _ => wp, o⟩

private theorem runFrom_copyLenAfterFrame_skip (u w Lword : List Bool) (i : ℕ)
    (hi : i + (frame u).length ≤ w.length)
    (hmatch : ∀ j < (frame u).length, w[i + j]? = (frame u)[j]?) (o : List Bool) :
    copyLenAfterFrameTM.runFrom
      (copyCfg w (some .skipMarker) ⟨i + 1, by omega⟩ Lword 0 o) (2 * u.length + 1) =
      copyCfg w (some .copy) ⟨i + 2 * u.length + 2, by have := length_frame u; omega⟩
        Lword 0 o := by
  induction u generalizing i with
  | nil =>
    obtain ⟨hi_lt, hget⟩ := frameMatch_nil hi hmatch
    have hsym : (copyCfg w (some .skipMarker) ⟨i + 1, by omega⟩ Lword 0 o).inputSymbol =
        some false := by
      rw [inputSymbolInner i (by simp [copyCfg]; omega) hi_lt, hget]
    conv_lhs => rw [show 2 * ([] : List Bool).length + 1 = 1 from rfl]
    rw [runFrom_one]
    have hst : copyLenAfterFrameTM.step
        (copyCfg w (some .skipMarker) ⟨i + 1, by omega⟩ Lword 0 o) =
        copyCfg w (some .copy) ⟨i + 2, by omega⟩ Lword 0 o := by
      rw [step_of_state rfl, hsym]
      tm_step [copyCfg, copyLenAfterFrameTM]
    exact hst
  | cons b u ih =>
    obtain ⟨hi0, hi1, hget0, hget1, hi', hmatch'⟩ := frameMatch_cons hi hmatch
    have hsym0 : (copyCfg w (some .skipMarker) ⟨i + 1, by omega⟩ Lword 0 o).inputSymbol =
        some true := by
      rw [inputSymbolInner i (by simp [copyCfg]; omega) hi0, hget0]
    have hsym1 : (copyCfg w (some .skipBit) ⟨i + 2, by omega⟩ Lword 0 o).inputSymbol =
        some b := by
      rw [inputSymbolInner (i + 1) (by simp [copyCfg]; omega) hi1, hget1]
    have hstep0 : copyLenAfterFrameTM.step
        (copyCfg w (some .skipMarker) ⟨i + 1, by omega⟩ Lword 0 o) =
        copyCfg w (some .skipBit) ⟨i + 2, by omega⟩ Lword 0 o := by
      rw [step_of_state rfl, hsym0]
      tm_step [copyCfg, copyLenAfterFrameTM]
    have hstep1 : copyLenAfterFrameTM.step
        (copyCfg w (some .skipBit) ⟨i + 2, by omega⟩ Lword 0 o) =
        copyCfg w (some .skipMarker) ⟨i + 3, by omega⟩ Lword 0 o := by
      rw [step_of_state rfl, hsym1]
      tm_step [copyCfg, copyLenAfterFrameTM]
    conv_lhs =>
      rw [show 2 * (b :: u).length + 1 = 1 + (1 + (2 * u.length + 1)) by
        simp only [List.length_cons]; omega]
    rw [runFrom_add, runFrom_one, hstep0, runFrom_add, runFrom_one, hstep1,
      show (⟨i + 3, by omega⟩ : Fin (w.length + 2)) = ⟨i + 2 + 1, by omega⟩ from rfl,
      ih (i + 2) hi' hmatch']
    congr 1
    ext; simp only [List.length_cons]; omega

private theorem runFrom_copyLenAfterFrame_copy (w : List Bool) (L : ℕ) :
    ∀ (rem : ℕ) (p j : ℕ) (hp : p ≤ w.length), j + rem = L → ∀ (o : List Bool),
      ∃ t ≤ rem + 1, ∃ pos wp,
        copyLenAfterFrameTM.runFrom
          (copyCfg w (some .copy) ⟨p + 1, by omega⟩ (List.replicate L true) (j : ℤ) o) t =
          copyCfg w none pos (List.replicate L true) wp (o ++ (w.drop p).take rem) := by
  intro rem
  induction rem with
  | zero =>
    intro p j hp hj o
    have hjL : j = L := by omega
    rw [hjL]
    have hw : tapeOfList (List.replicate L true) (L : ℤ) = none := by
      simp [tapeOfList]
    have hstep : copyLenAfterFrameTM.step
        (copyCfg w (some .copy) ⟨p + 1, by omega⟩ (List.replicate L true) (L : ℤ) o) =
        copyCfg w none ⟨p + 1, by omega⟩ (List.replicate L true) (L : ℤ) o := by
      rw [step_of_state rfl]
      have hws : (copyCfg w (some .copy) ⟨p + 1, by omega⟩
          (List.replicate L true) (L : ℤ) o).workTapeSymbols 0 = none := by
        simp [Cfg.workTapeSymbols, copyCfg, hw]
      cases hinp : (copyCfg w (some .copy) ⟨p + 1, by omega⟩
          (List.replicate L true) (L : ℤ) o).inputSymbol <;>
        tm_step [copyCfg, copyLenAfterFrameTM, hws, hinp]
    exact ⟨1, le_rfl, ⟨p + 1, by omega⟩, (L : ℤ), by simp [runFrom_one, hstep]⟩
  | succ rem ih =>
    intro p j hp hj o
    have hj_lt : j < L := by omega
    have hw : tapeOfList (List.replicate L true) (j : ℤ) = some true := by
      simp [tapeOfList, hj_lt]
    by_cases hpend : p < w.length
    · have hsym : (copyCfg w (some .copy) ⟨p + 1, by omega⟩
          (List.replicate L true) (j : ℤ) o).inputSymbol = some w[p] :=
        inputSymbolInner p (by simp [copyCfg]; omega) hpend
      have hstep : copyLenAfterFrameTM.step
          (copyCfg w (some .copy) ⟨p + 1, by omega⟩ (List.replicate L true) (j : ℤ) o) =
          copyCfg w (some .copy) ⟨p + 2, by omega⟩ (List.replicate L true) ((j + 1 : ℕ) : ℤ)
            (o ++ [w[p]]) := by
        rw [Nat.cast_add, Nat.cast_one, step_of_state rfl, hsym]
        tm_step [copyCfg, copyLenAfterFrameTM, hw]
      obtain ⟨t, ht, pos, wp, hrec⟩ := ih (p + 1) (j + 1) (by omega) (by omega) (o ++ [w[p]])
      refine ⟨1 + t, by omega, pos, wp, ?_⟩
      rw [runFrom_add, runFrom_one, hstep, hrec, List.drop_eq_getElem_cons hpend,
        List.take_succ_cons, List.append_assoc, List.singleton_append]
    · have hpeq : p = w.length := by omega
      subst hpeq
      have hsym : (copyCfg w (some .copy) ⟨w.length + 1, by omega⟩ (List.replicate L true)
          (j : ℤ) o).inputSymbol = none :=
        inputSymbol_eq_none_of_boundary (.inr rfl)
      have hstep : copyLenAfterFrameTM.step
          (copyCfg w (some .copy) ⟨w.length + 1, by omega⟩ (List.replicate L true) (j : ℤ) o) =
          copyCfg w none ⟨w.length + 1, by omega⟩ (List.replicate L true) (j : ℤ) o := by
        rw [step_of_state rfl, hsym]
        have hws : (copyCfg w (some .copy) ⟨w.length + 1, by omega⟩ (List.replicate L true)
            (j : ℤ) o).workTapeSymbols 0 = some true := by
          simpa [Cfg.workTapeSymbols, copyCfg] using hw
        tm_step [copyCfg, copyLenAfterFrameTM, hws]
      exact ⟨1, by omega, ⟨w.length + 1, by omega⟩, (j : ℤ), by
        simp [runFrom_one, hstep]⟩

private theorem exists_runPath_copyLenAfterFrame (u v : List Bool) (L : ℕ) :
    ∃ p : copyLenAfterFrameTM.RunPath (frame u ++ v),
      p.head = wordsCfg (frame u ++ v) (some copyLenAfterFrameTM.q₀)
        (fun _ => List.replicate L true) [] ∧
      p.last.Halted ∧ p.last.output = v.take L ∧
      p.time ≤ 2 * u.length + L + 2 ∧ p.space ≤ 2 * u.length + L + 3 := by
  have hskip := runFrom_copyLenAfterFrame_skip u (frame u ++ v) (List.replicate L true) 0
    (by simp) (frameMatch_append u v) []
  obtain ⟨t, ht, pos, wp, hcopy⟩ := runFrom_copyLenAfterFrame_copy (frame u ++ v) L L
    (2 * u.length + 1) 0 (by simp) (by omega) []
  have hcomb : copyLenAfterFrameTM.runFrom
      (wordsCfg (frame u ++ v) (some copyLenAfterFrameTM.q₀)
        (fun _ => List.replicate L true) []) (2 * u.length + 1 + t) =
      copyCfg (frame u ++ v) none pos (List.replicate L true) wp (v.take L) := by
    have hhead_eq : wordsCfg (frame u ++ v) (some copyLenAfterFrameTM.q₀)
        (fun _ => List.replicate L true) [] =
        copyCfg (frame u ++ v) (some .skipMarker) ⟨0 + 1, by simp⟩
          (List.replicate L true) 0 [] := by
      tm_step [copyCfg, copyLenAfterFrameTM]
    rw [hhead_eq, runFrom_add, hskip]
    have hdrop : (frame u ++ v).drop (2 * u.length + 1) = v := by
      rw [← length_frame u, List.drop_left]
    simpa [hdrop] using hcopy
  let p := MultiTapeNTM.RunPath.ofDeterministic copyLenAfterFrameTM
    (wordsCfg (frame u ++ v) (some copyLenAfterFrameTM.q₀)
      (fun _ => List.replicate L true) []) (2 * u.length + 1 + t)
  refine ⟨p, rfl, ?_, ?_, by change 2 * u.length + 1 + t ≤ _; omega, ?_⟩
  · change (copyLenAfterFrameTM.runFrom _ (2 * u.length + 1 + t)).Halted
    rw [hcomb]; rfl
  · change (copyLenAfterFrameTM.runFrom _ (2 * u.length + 1 + t)).output = v.take L
    rw [hcomb]; rfl
  · have hs := p.space_le_mul_time_add_one
    change p.space ≤ _
    have hpt : p.time = 2 * u.length + 1 + t := rfl
    omega

/-- Sublinear prefix extraction: given `L : α → ℕ` computable from `encA` into unary in time
`O(T_L a)` and charged space `O(S_L a)`, extracting `v.take (L a)` from
`encPair encA encBits (a, v)` is computable in time `O(|encA a| + T_L a + L a)` and charged space
`O(|encA a| + S_L a + L a)`, without reading past `v.take (L a)`. -/
theorem ComputableInO.takeAfterFrame {α : Type} {encA : α ↪ List Bool}
    {L T_L S_L : α → ℕ} (hL : ComputableInO L encA encUnary T_L S_L) :
    ComputableInO (fun p : α × List Bool => p.2.take (L p.1))
      (encPair encA encBits) encBits
      (fun p => (encA p.1).length + T_L p.1 + L p.1)
      (fun p => (encA p.1).length + S_L p.1 + L p.1) := by
  have hcompL : ComputableInO (fun p : α × List Bool => L p.1)
      (encPair encA encBits) encUnary
      (fun p => (encA p.1).length + T_L p.1) (fun p => (encA p.1).length + S_L p.1) :=
    hL.comp (ComputableInO.fstAfterFrame encA)
  obtain ⟨c, ⟨k, Q, hfin, tmL, htmL⟩, -⟩ := Internal.NormalForm.inO hcompL
  let tm := tmL.outputToWord.seq (copyLenAfterFrameTM.extendTapes (tapeEmb (Fin.last k)))
  let C : ℕ := c + 2 * k + 20
  refine ⟨C, ⟨k + 1, _, inferInstance, tm, fun ⟨a, v⟩ => ?_⟩, fun ⟨a, v⟩ => ?_⟩
  · simp only [encPair_apply, encBits, Function.Embedding.refl_apply]
    set u := encA a
    have hphase1 := (htmL (a, v)).outputToWord
    obtain ⟨ws₁, em₁, ⟨hws₁, hem₁⟩, p₀, hp₀_head, hp₀_last, hp₀_time, hp₀_space⟩ :=
      hphase1 (frame u ++ v) (fun _ => []) [] ⟨rfl, rfl⟩
    subst hws₁; subst hem₁
    obtain ⟨p₁, hp₁_head, hp₁_halt, hp₁_out, hp₁_time, hp₁_space⟩ :=
      exists_runPath_copyLenAfterFrame u v (L a)
    let p₁_ext := p₁.map (embedHom copyLenAfterFrameTM (tapeEmb (Fin.last k))
      (fun _ => tapeOfList []) (fun _ => 0))
    have hp₁_ext_head : p₁_ext.head =
        p₀.last.withState (some (copyLenAfterFrameTM.extendTapes (tapeEmb (Fin.last k))).q₀) := by
      simp only [p₁_ext, RelSeries.head_map, hp₁_head, embedHom_apply, extendTapes_q₀, hp₀_last,
        List.append_nil]
      refine (embed_wordsCfg (tapeEmb (Fin.last k))
        (ws' := Function.update (fun _ => []) (Fin.last k) (List.replicate (L a) true))
        (fun j => by simp [Fin.eq_zero j])
        (fun l hl => by
          have hne : l ≠ Fin.last k := fun h => hl ⟨0, by simp [h]⟩
          simp [hne])).trans rfl
    have hp₀_halt : p₀.last.Halted := by rw [hp₀_last]; rfl
    obtain ⟨q, hq_head, hq_last, hq_time, hq_space, -⟩ :=
      exists_runPath_seq (p₀ := p₀) (p₁ := p₁_ext) hp₀_halt hp₁_ext_head
    have hq_init : q.head = tm.initCfg (frame u ++ v) := by
      rw [hq_head, hp₀_head]
      simp only [Cfg.mapState, handOver, wordsCfg, MultiTapeNTM.initCfg, tapeOfList_nil,
        tm, MultiTapeTM.seq, MultiTapeTM.combine, MultiTapeTM.outputToWord]
      rfl
    have hq_halt : q.last.Halted := by
      rw [hq_last]
      simpa [p₁_ext, embedHom_apply, Cfg.mapState, Cfg.Halted] using hp₁_halt
    have hq_out : q.last.output = v.take (L a) := by
      rw [hq_last]
      simpa [p₁_ext, embedHom_apply, Cfg.mapState] using hp₁_out
    have hlen_u : (encUnary (L a)).length = L a := by simp
    have hT_le : q.time ≤ C * (u.length + T_L a + L a + 1) := by
      change q.length ≤ _
      change p₀.length ≤ c * (u.length + T_L a + 1) + (encUnary (L a)).length + 2 at hp₀_time
      change p₁.length ≤ 2 * u.length + L a + 2 at hp₁_time
      have hp₁_t : p₁_ext.length = p₁.length := rfl
      rw [hlen_u] at hp₀_time
      have hmul1 := Nat.mul_le_mul_left c (show u.length + T_L a + 1 ≤ u.length + T_L a + L a + 1 by
        omega)
      have hCeq : C * (u.length + T_L a + L a + 1) =
          c * (u.length + T_L a + L a + 1) + 2 * k * (u.length + T_L a + L a + 1) +
            20 * (u.length + T_L a + L a + 1) := by dsimp only [C]; ring
      omega
    have hS_le : q.space ≤ C * (u.length + S_L a + L a + 1) := by
      have hp₁_s : p₁_ext.space ≤ p₁.space + ((k + 1) - 1) := space_map_embedHom_le ..
      change p₀.space ≤ c * (u.length + S_L a + 1) + 2 * (encUnary (L a)).length + k + 4
        at hp₀_space
      rw [hlen_u] at hp₀_space
      have hmul1 := Nat.mul_le_mul_left c (show u.length + S_L a + 1 ≤ u.length + S_L a + L a + 1 by
        omega)
      have hmulk : 2 * k ≤ 2 * k * (u.length + S_L a + L a + 1) :=
        Nat.le_mul_of_pos_right (2 * k) (by omega)
      have hCeq : C * (u.length + S_L a + L a + 1) =
          c * (u.length + S_L a + L a + 1) + 2 * k * (u.length + S_L a + L a + 1) +
            20 * (u.length + S_L a + L a + 1) := by dsimp only [C]; ring
      omega
    have hq_run : tm.runFrom (tm.initCfg (frame u ++ v)) q.time = q.last := by
      rw [← hq_init]; exact (runPath_last_eq_runFrom q).symm
    refine ⟨⟨q.time, by rw [hq_run]; exact hq_halt, by rw [hq_run]; exact hq_out⟩, ?_, ?_⟩
    · refine runsInTime_iff_halted.mpr ?_
      have hrunT : tm.runFrom (tm.initCfg (frame u ++ v))
          (C * (u.length + T_L a + L a + 1)) = q.last := by
        rw [← hq_init]; exact runFrom_eq_of_runPath hq_halt hT_le
      rw [hrunT]; exact hq_halt
    · exact runsInSpace_of_runPath hq_init hq_halt hS_le
  · simp only [encBits, Function.Embedding.refl_apply]
    have h1 : (v.take (L a)).length ≤ L a := List.length_take_le _ _
    have hC1 : 1 ≤ C := by dsimp only [C]; omega
    nlinarith

end Turing.MultiTapeTM
