/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OneWorkTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Tactic.Degree
import CslibFrontier.Tactic.EncLen

/-!
# Linear-time frame stripping, frame-length capping, and 1-work-tape codecs

Shared linear-time streaming primitives used by the linear-time nondeterministic transcript
verifier:

1. A 2-state frame-stripping transducer (`stripFrames_inO`) that removes framing overhead from
   streams of constant-width tape operations.
2. A 5-state 1-work-tape machine (`checkMaxFrameLen_inO`) checking in linear time `O(cap + |raw|)`
   that every delimited frame in a bitstring has length at most `cap`, insulating downstream
   streaming passes from dishonest frame lengths.
3. Fixed 2-bit codecs (`encOptBool`, `encOptOptBool`, `encSign2`) and shared 1-work-tape segment
   helpers (`inputAt_of_drop`, `seg_readExp_mismatch`) used by both the work-tape and input-tape
   replay checkers.

## Main definitions

* `Cslib.Complexity.LinearNTIME.checkMaxFrameLen`: linear-time predicate verifying that every
  delimited frame in a bitstring has length at most `cap`.
* `Cslib.Complexity.LinearNTIME.encOptBool`, `Cslib.Complexity.LinearNTIME.encOptOptBool`,
  `Cslib.Complexity.LinearNTIME.encSign2`: fixed 2-bit encodings of tape symbols, writes, and head
  moves.

## Main results

* `Cslib.Complexity.LinearNTIME.stripFrames_inO`: strips framing from `encList encA xs` in linear
  time and space.
* `Cslib.Complexity.LinearNTIME.checkMaxFrameLen_encList_iff`: characterizes `checkMaxFrameLen`
  on `encList enc l` as a uniform element-length bound.
* `Cslib.Complexity.LinearNTIME.checkMaxFrameLen_inO`: linear-time `ComputableInOWithOutput`
  certificate
  for `checkMaxFrameLen`.

## Implementation notes

`checkFrameTM` copies the unary cap onto work-tape cells `0 .. cap - 1` (`capTape cap`) so the
work-tape head acts as a bounded unary counter during the single left-to-right scan over `raw`.
Whenever a frame-end delimiter `false` arrives, the head rewinds across at most the bits consumed
in that frame, giving a total amortized step count of `4 * cap + 2 * |raw| + 6` and space
`cap + 2`.
-/

public section

namespace Cslib.Complexity.LinearNTIME

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.OneWorkTape
open _root_.Turing.MultiTapeTM.Encodings

/-! ### Frame-stripping transducer and fixed-width flat list encoding -/

/-- 2-state transducer converting `encList encA xs` into `xs.flatMap encA` in linear time. -/
private def stripFramesT : Transducer Bool Bool where
  q₀ := false
  step q b := if q then (false, [b]) else (b, [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private lemma stripFramesT_run_frame_append (w rest : List Bool) :
    stripFramesT.run false (delimit w ++ rest) = w ++ stripFramesT.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [delimit, List.cons_append, stripFramesT]
    exact congrArg (b :: ·) ih

private lemma stripFramesT_run_encList {α : Type} (encA : α ↪ List Bool) (xs : List α) :
    stripFramesT.run false (encList encA xs) = xs.flatMap (fun a => encA a) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [encList_cons, List.flatMap_cons]
    rw [stripFramesT_run_frame_append, ih]

/-- Strip delimiters from `encList encA xs`, producing `xs.flatMap encA` in linear time and
space. -/
lemma stripFrames_inO {α : Type} (encA : α ↪ List Bool) :
    ComputableInOWithOutput (fun xs : List α => xs.flatMap (fun a => encA a)) (encList encA) encBits
      (fun xs => (encList encA xs).length) (fun xs => (encList encA xs).length) :=
  (ComputableInDegree.of_transducer stripFramesT fun xs =>
    (stripFramesT_run_encList encA xs).symm).inO_one

/-! ### Shared 1-work-tape input-position helpers -/

/-- Normal form for `inputAt` at a valid 1-based position `1 ≤ p ≤ w.length + 1`. -/
private lemma inputAt_pos {w : List Bool} {p : ℕ} (hp : 1 ≤ p) (hle : p ≤ w.length + 1) :
    inputAt w (min p (w.length + 1)) = w[p - 1]? := by
  rw [Nat.min_eq_left hle, inputAt, ite_eq_right (by omega)]

/-- Advancing the input head by `1` moves `min pos (n + 1)` to `min (pos + 1) (n + 1)`. -/
lemma min_moveInputPosNat_one {n pos : ℕ} :
    min (moveInputPosNat n (min pos (n + 1)) 1) (n + 1) = min (pos + 1) (n + 1) := by
  simp only [moveInputPosNat, SignType.coe_one]
  omega

/-- Reading the next bit from `w.drop (pos - 1) = b :: rest` yields `some b` and advances the
remaining suffix to `rest`. -/
lemma inputAt_of_drop {w rest : List Bool} {pos : ℕ} {b : Bool}
    (hpos : 1 ≤ pos) (hdrop : w.drop (pos - 1) = b :: rest) :
    inputAt w (min pos (w.length + 1)) = some b ∧ w.drop pos = rest := by
  have hlt : pos - 1 < w.length := by
    by_contra h
    exact List.cons_ne_nil b rest (hdrop.symm.trans (List.drop_eq_nil_of_le (by omega)))
  exact ⟨by simp [inputAt_pos (w := w) hpos (by omega),
      show w[pos - 1]? = (w.drop (pos - 1))[0]? by simp, hdrop],
    by simpa [Nat.sub_add_cancel hpos, hdrop] using (List.tail_drop (l := w) (i := pos - 1)).symm⟩

/-- Reaching an empty suffix `w.drop (pos - 1) = []` means the input head reads `none`. -/
lemma inputAt_of_drop_nil {w : List Bool} {pos : ℕ} (hdrop : w.drop (pos - 1) = []) :
    inputAt w (min pos (w.length + 1)) = none := by
  rcases pos with _ | pos
  · simp [inputAt]
  · have := List.drop_eq_nil_iff.mp hdrop
    simp [inputAt, Nat.min_eq_right (by omega : w.length + 1 ≤ pos + 1)]

/-! ### Linear-time frame-length cap checker (5-state 1-work-tape TM) -/

private def checkMaxFrameLenAux (cap : ℕ) : Bool → ℕ → List Bool → Bool
  | _, _, [] => true
  | false, cur, true :: rest =>
    if cur < cap then checkMaxFrameLenAux cap true (cur + 1) rest else false
  | false, _, false :: rest => checkMaxFrameLenAux cap false 0 rest
  | true, cur, _ :: rest => checkMaxFrameLenAux cap false cur rest

/-- Pure predicate checking that every delimited frame in `raw` contains at most `cap` payload
bits. -/
def checkMaxFrameLen (cap : ℕ) (raw : List Bool) : Bool :=
  checkMaxFrameLenAux cap false 0 raw

private theorem checkMaxFrameLenAux_frame_append (cap : ℕ) (w rest : List Bool) :
    checkMaxFrameLenAux cap false 0 (delimit w ++ rest) =
      (decide (w.length ≤ cap) && checkMaxFrameLenAux cap false 0 rest) := by
  suffices h : ∀ (cur : ℕ) (u : List Bool), cur ≤ cap →
      checkMaxFrameLenAux cap false cur (delimit u ++ rest) =
        (decide (cur + u.length ≤ cap) && checkMaxFrameLenAux cap false 0 rest) by
    simpa only [zero_add] using h 0 w (Nat.zero_le cap)
  intro cur u
  induction u generalizing cur with
  | nil => exact fun hcur => by simp [delimit_nil, checkMaxFrameLenAux, hcur]
  | cons b u ih =>
    intro hcur
    simp only [delimit_cons, List.cons_append, checkMaxFrameLenAux, List.length_cons]
    split_ifs with hlt
    · simpa only [Nat.add_right_comm cur 1 u.length, Nat.add_assoc] using ih (cur + 1) (by omega)
    · simp [show ¬ cur + (u.length + 1) ≤ cap by omega]

/-- On `encList enc l`, `checkMaxFrameLen cap` holds iff every element's codeword has length
`≤ cap`. -/
theorem checkMaxFrameLen_encList_iff {α : Type} (enc : α ↪ List Bool) (cap : ℕ)
    (l : List α) :
    checkMaxFrameLen cap (encList enc l) = true ↔ ∀ a ∈ l, (enc a).length ≤ cap := by
  induction l with
  | nil => simp [checkMaxFrameLen, checkMaxFrameLenAux]
  | cons a l ih =>
    simpa only [checkMaxFrameLen, encList_cons, checkMaxFrameLenAux_frame_append,
      Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp] using
      and_congr_right fun _ => ih

private inductive CheckFrameState
  | capEven | capOdd | rewind | scanEven | scanOdd
  deriving DecidableEq

private instance : Finite CheckFrameState :=
  Finite.of_injective
    (fun s : CheckFrameState => match s with
      | .capEven => (0 : Fin 5)
      | .capOdd => 1
      | .rewind => 2
      | .scanEven => 3
      | .scanOdd => 4)
    (fun a b h => by cases a <;> cases b <;> first | rfl | (simp at h))

private def checkFrameAction : CheckFrameState → Option Bool → Option Bool →
    Action 1 Bool CheckFrameState
  | .capEven, some true, _ => ⟨1, fun _ => (some (some true), 1), none, some .capOdd⟩
  | .capEven, _, _ => ⟨1, fun _ => (none, -1), none, some .rewind⟩
  | .capOdd, _, _ => ⟨1, fun _ => (none, 0), none, some .capEven⟩
  | .rewind, _, some _ => ⟨0, fun _ => (none, -1), none, some .rewind⟩
  | .rewind, _, none => ⟨0, fun _ => (none, 1), none, some .scanEven⟩
  | .scanEven, none, _ => ⟨0, fun _ => (none, 0), some true, none⟩
  | .scanEven, some true, some _ => ⟨1, fun _ => (none, 1), none, some .scanOdd⟩
  | .scanEven, some true, none => ⟨0, fun _ => (none, 0), some false, none⟩
  | .scanEven, some false, _ => ⟨1, fun _ => (none, -1), none, some .rewind⟩
  | .scanOdd, none, _ => ⟨0, fun _ => (none, 0), some true, none⟩
  | .scanOdd, some _, _ => ⟨1, fun _ => (none, 0), none, some .scanEven⟩

private def checkFrameTM : MultiTapeTM 1 Bool CheckFrameState :=
  MultiTapeTM.ofTr .capEven fun s i ws => checkFrameAction s i (ws 0)

private lemma checkFrameTM_tr (s : CheckFrameState) (i y : Option Bool) :
    checkFrameTM.tr s i (fun _ => y) = checkFrameAction s i y := by
  rw [checkFrameTM, MultiTapeTM.tr_ofTr]

private def capTape (cap : ℕ) : ℤ → Option Bool :=
  fun z => if 0 ≤ z ∧ z < cap then some true else none

/-- Input tape layout `delimit (encUnary cap) ++ raw` read by `checkFrameTM`. -/
private abbrev frameWord (cap : ℕ) (raw : List Bool) : List Bool :=
  delimit (encUnary cap) ++ raw

private lemma seg_act {cap : ℕ} {w : List Bool} (s : CheckFrameState) {p p' : ℕ}
    {t t' : ℤ → Option Bool} {h h' : ℤ} {s' : Option CheckFrameState} {i y : Option Bool}
    {di dw : SignType} {wr : Option (Option Bool)} {out : Option Bool}
    (hin : inputAt w (min p (w.length + 1)) = i) (hy : t h = y)
    (hact : checkFrameAction s i y = ⟨di, fun _ => (wr, dw), out, s'⟩)
    (hdi : (di = 0 ∧ p' = p) ∨ (di = 1 ∧ p' = p + 1))
    (ht : wr.elim t (Function.update t h) = t') (hh : h + (dw : ℤ) = h')
    (hb : -1 ≤ h ∧ h ≤ cap ∧ -1 ≤ h' ∧ h' ≤ cap) :
    Seg checkFrameTM (cells cap) (cfgAt w (some s) p t h [])
      (cfgAt w s' p' t' h' out.toList) 1 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hb
  refine Seg.single (cfgAt_mem_cells h₁ h₂) ?_ (cfgAt_mem_cells h₃ h₄)
  rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin, hy, hact]
  dsimp only
  cases wr <;> simp only [Option.elim_none, Option.elim_some] at ht ⊢
  all_goals
    rw [ht, hh, List.nil_append]
    refine cfgAt_congr ?_ rfl
    rcases hdi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [moveInputPosNat, SignType.coe_zero]
      omega
    · exact min_moveInputPosNat_one

section FrameCap

variable (cap : ℕ)

private lemma seg_copyCap (raw : List Bool) :
    ∀ m ≤ cap,
      Seg checkFrameTM (cells cap)
        (cfgAt (frameWord cap raw) (some .capEven) (1 + 2 * m) (capTape m) (m : ℤ) [])
        (cfgAt (frameWord cap raw) (some .capEven) (1 + 2 * cap) (capTape cap) (cap : ℤ) [])
        (2 * (cap - m)) := by
  set w := frameWord cap raw
  intro m hm
  induction d : cap - m generalizing m with
  | zero =>
    obtain rfl : m = cap := by omega
    exact Seg.refl (cfgAt_mem_cells (by omega) (by omega))
  | succ d ih =>
    have hw_len : w.length = 2 * cap + 1 + raw.length := by enc_len [w, frameWord]
    obtain ⟨hg1, hg2⟩ := getElem?_delimit_append (encUnary cap) raw (i := m) (by enc_len)
    have hin1 : inputAt w (min (1 + 2 * m) (w.length + 1)) = some true := by
      rw [inputAt_pos (by omega) (by omega), Nat.add_sub_cancel_left]
      exact hg1
    have hin2 : inputAt w (min (1 + 2 * m + 1) (w.length + 1)) = some true := by
      rw [inputAt_pos (by omega) (by omega), Nat.add_sub_cancel, Nat.add_comm 1 (2 * m)]
      simpa [w, frameWord, encUnary_apply] using hg2
    have hupd : Function.update (capTape m) (m : ℤ) (some true) = capTape (m + 1) := by
      funext z
      simp only [Function.update_apply, capTape]
      split_ifs <;> first | rfl | omega
    exact (((seg_act (cap := cap) .capEven hin1 (hy := (rfl : capTape m m = _)) rfl
      (Or.inr ⟨rfl, rfl⟩) hupd (by norm_cast : (m : ℤ) + (1 : SignType) = ((m + 1 : ℕ) : ℤ))
      (by omega)).trans
      (seg_act (cap := cap) .capOdd hin2
        (hy := (rfl : capTape (m + 1) ((m + 1 : ℕ) : ℤ) = _)) rfl
        (Or.inr ⟨rfl, (by omega : 1 + 2 * (m + 1) = 1 + 2 * m + 1 + 1)⟩) rfl
        (add_zero ((m + 1 : ℕ) : ℤ)) (by omega))).trans
      (ih (m + 1) (by omega) (by omega))).mono (by omega)

private lemma seg_rewind (w : List Bool) (p : ℕ) :
    ∀ k ≤ cap,
      Seg checkFrameTM (cells cap)
        (cfgAt w (some .rewind) p (capTape cap) ((k : ℤ) - 1) [])
        (cfgAt w (some .scanEven) p (capTape cap) 0 [])
        (k + 1) := by
  intro k hk
  induction k with
  | zero =>
    exact seg_act (cap := cap) .rewind rfl (by simp [capTape] : capTape cap ((0 : ℤ) - 1) = none)
      rfl (Or.inl ⟨rfl, rfl⟩) rfl (by simp) (by omega)
  | succ k ih =>
    exact ((seg_act (cap := cap) .rewind rfl
      (ite_eq_left (by omega) : capTape cap (((k + 1 : ℕ) : ℤ) - 1) = some true)
      rfl (Or.inl ⟨rfl, rfl⟩) rfl
      (by
        simpa [SignType.coe_neg_one] using
          (by omega : (((k + 1 : ℕ) : ℤ) - 1) + -1 = (k : ℤ) - 1))
      (by omega)).trans (ih (by omega))).mono (by omega)

private lemma seg_scan (w : List Bool) :
    ∀ (rest : List Bool) (inBit : Bool) (pos cur : ℕ),
      1 ≤ pos → cur ≤ cap → w.drop (pos - 1) = rest →
      ∃ (p' : ℕ) (h' : ℤ),
        Seg checkFrameTM (cells cap)
          (cfgAt w (some (if inBit then .scanOdd else .scanEven)) pos (capTape cap) (cur : ℤ) [])
          (cfgAt w none p' (capTape cap) h' [checkMaxFrameLenAux cap inBit cur rest])
          (2 * rest.length + cur + 2) := by
  intro rest
  induction rest with
  | nil =>
    intro inBit pos cur _ hcur hdrop
    have hy : capTape cap cur = capTape cap cur := rfl
    refine ⟨pos, cur, Seg.mono (t := 1) ?_ (by omega)⟩
    cases inBit
    · exact seg_act (cap := cap) .scanEven (inputAt_of_drop_nil hdrop) hy rfl
        (Or.inl ⟨rfl, rfl⟩) rfl (add_zero _) (by omega)
    · exact seg_act (cap := cap) .scanOdd (inputAt_of_drop_nil hdrop) hy rfl
        (Or.inl ⟨rfl, rfl⟩) rfl (add_zero _) (by omega)
  | cons b rest ih =>
    intro inBit pos cur hpos hcur hdrop
    obtain ⟨hin, hdrop_next⟩ := inputAt_of_drop hpos hdrop
    cases inBit <;>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, checkMaxFrameLenAux]
    · cases b <;> dsimp only [checkMaxFrameLenAux]
      · obtain ⟨p', h', hrest⟩ := ih false (pos + 1) 0 (by omega) (Nat.zero_le cap) hdrop_next
        exact ⟨p', h', ((seg_act (cap := cap) .scanEven hin (hy := (rfl : capTape cap cur = _)) rfl
          (Or.inr ⟨rfl, rfl⟩) rfl (sub_eq_add_neg (cur : ℤ) 1).symm (by omega)).trans
            ((seg_rewind cap w (pos + 1) cur hcur).trans hrest)).mono (by omega)⟩
      · by_cases hlt : cur < cap
        · rw [ite_eq_left hlt]
          obtain ⟨p', h', hrest⟩ := ih true (pos + 1) (cur + 1) (by omega) (by omega) hdrop_next
          exact ⟨p', h', ((seg_act (cap := cap) .scanEven hin
            (ite_eq_left (by omega) : capTape cap cur = some true) rfl (Or.inr ⟨rfl, rfl⟩) rfl
            (by norm_cast) (by omega)).trans hrest).mono (by omega)⟩
        · rw [ite_eq_right hlt]
          have hy : capTape cap cur = none := ite_eq_right (by omega)
          refine ⟨pos, cur, Seg.mono (t := 1) ?_ (by omega)⟩
          exact seg_act (cap := cap) .scanEven hin hy rfl (Or.inl ⟨rfl, rfl⟩) rfl
            (add_zero _) (by omega)
    · obtain ⟨p', h', hrest⟩ := ih false (pos + 1) cur (by omega) hcur hdrop_next
      exact ⟨p', h', ((seg_act (cap := cap) .scanOdd hin (hy := (rfl : capTape cap cur = _)) rfl
        (Or.inr ⟨rfl, rfl⟩) rfl (add_zero _) (by omega)).trans hrest).mono (by omega)⟩

end FrameCap

/-- `checkMaxFrameLen` is computable in linear time and space `O(cap + |raw|)`. -/
theorem checkMaxFrameLen_inO :
    ComputableInOWithOutput (fun p : ℕ × List Bool => checkMaxFrameLen p.1 p.2)
      (encProd encUnary encBits) encBool
      (fun p => (encProd encUnary encBits p).length)
      (fun p => (encProd encUnary encBits p).length) := by
  refine ComputableInOWithOutput.of_bounds (t := fun p => 4 * p.1 + 2 * p.2.length + 6)
    (s := fun p => p.1 + 2) ⟨1, CheckFrameState, inferInstance, checkFrameTM, fun ⟨cap, raw⟩ => ?_⟩
    8 (fun _ => by enc_len) (fun _ => by enc_len) (fun _ => by enc_len)
  set w := frameWord cap raw
  have hinit : checkFrameTM.initCfg w = cfgAt w (some .capEven) 1 (capTape 0) 0 [] :=
    Cfg.ext rfl (Fin.ext (by simp [Cfg.init, cfgAt]))
      (funext fun _ => funext fun _ => by simp [Cfg.init, cfgAt, capTape])
      (funext fun _ => by simp [Cfg.init, cfgAt]) rfl
  have hclose_in : inputAt w (min (1 + 2 * cap) (w.length + 1)) = some false := by
    have hw_len : w.length = 2 * cap + 1 + raw.length := by enc_len [w, frameWord]
    rw [inputAt_pos (by omega) (by omega), Nat.add_sub_cancel_left]
    simpa only [w, frameWord, encUnary_apply, List.length_replicate] using
      getElem?_delimit_append_length (encUnary cap) raw
  obtain ⟨p', h', hscan⟩ := seg_scan cap w raw false (2 * cap + 2) 0 (by omega) (Nat.zero_le cap)
    ((show 2 * cap + 2 - 1 = (delimit (encUnary cap)).length by enc_len) ▸ List.drop_left)
  obtain ⟨m, hm, hrun, hcells⟩ : Seg checkFrameTM (cells cap) (checkFrameTM.initCfg w)
      (cfgAt w none p' (capTape cap) h' [checkMaxFrameLen cap raw])
      (4 * cap + 2 * raw.length + 6) :=
    hinit ▸ (((show Seg checkFrameTM (cells cap) (cfgAt w (some .capEven) 1 (capTape 0) 0 [])
      (cfgAt w (some .capEven) (1 + 2 * cap) (capTape cap) (cap : ℤ) []) (2 * cap) by
      simpa only [Nat.mul_zero, add_zero, Nat.sub_zero, Nat.cast_zero] using
        seg_copyCap cap raw 0 (Nat.zero_le cap)).trans
      (seg_act (cap := cap) .capEven hclose_in (hy := (rfl : capTape cap cap = _)) rfl
        (Or.inr ⟨rfl, (by omega : 2 * cap + 2 = 1 + 2 * cap + 1)⟩) rfl
        (sub_eq_add_neg (cap : ℤ) 1).symm (by omega))).trans
      ((seg_rewind cap w (2 * cap + 2) cap le_rfl).trans hscan)).mono (by omega)
  have hhalt : (checkFrameTM.runFrom (checkFrameTM.initCfg w) m).Halted := hrun ▸ rfl
  change checkFrameTM.ComputesInTimeAndSpace w _ _ _
  refine ⟨⟨m, hhalt, hrun ▸ rfl⟩,
    runsInTime_of_halted (runFrom_eq_of_halt _ _ hm hhalt ▸ hhalt),
    runsInSpace_of_halted hhalt ?_⟩
  simpa only [MultiTapeNTM.RunPath.space, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, cells, Int.card_Icc,
    show (cap : ℤ) + 1 - -1 = ((cap + 2 : ℕ) : ℤ) by omega, Int.toNat_natCast] using
    spaceUsedByTape_le_card _ hcells

/-! ### Fixed 2-bit codecs and shared expected-symbol mismatch rejection -/

/-- Fixed 2-bit encoding of `Option Bool`. -/
@[expose] def encOptBool : Option Bool → List Bool
  | none => [false, false]
  | some b => [true, b]

/-- Fixed 2-bit encoding of `Option (Option Bool)` (no-write, write-blank, write-0, write-1). -/
@[expose] def encOptOptBool : Option (Option Bool) → List Bool
  | none => [false, false]
  | some none => [false, true]
  | some (some false) => [true, false]
  | some (some true) => [true, true]

/-- Fixed 2-bit encoding of `SignType`. -/
@[expose] def encSign2 : SignType → List Bool
  | .zero => [false, false]
  | .pos => [true, false]
  | .neg => [true, true]

/-- Decode two bits into a work-tape write action `Option (Option Bool)`. -/
@[expose] def decodeWrt2 (b0 b1 : Bool) : Option (Option Bool) :=
  match b0, b1 with
  | false, false => none
  | false, true => some none
  | true, false => some (some false)
  | true, true => some (some true)

/-- Decode two bits into a head move `SignType`. -/
@[expose] def decodeMov2 (b0 b1 : Bool) : SignType :=
  if !b0 then .zero else if !b1 then .pos else .neg

/-- Injectivity of `encOptBool`. -/
lemma encOptBool_inj : Function.Injective encOptBool := by
  intro a b h
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> simp_all [encOptBool]

/-- Injectivity of `encOptOptBool`. -/
lemma encOptOptBool_inj : Function.Injective encOptOptBool := by
  intro a b h
  rcases a with _ | (_ | (_ | _)) <;> rcases b with _ | (_ | (_ | _)) <;>
    simp_all [encOptOptBool]

/-- Injectivity of `encSign2`. -/
lemma encSign2_inj : Function.Injective encSign2 := by
  intro a b h
  cases a <;> cases b <;> simp_all [encSign2]

/-- Shared two-bit expected-symbol mismatch rejection for `workTapeCheckTM` and `inTapeCheckTM`. -/
lemma seg_readExp_mismatch {Q : Type} {M : MultiTapeTM 1 Bool Q}
    {act : Q → Option Bool → Option Bool → Action 1 Bool Q}
    (htr : ∀ s i y, M.tr s i (fun _ => y) = act s i y)
    {w : List Bool} {S : Finset ℤ} {pos : ℕ} {tape : ℤ → Option Bool} {h : ℤ}
    {s0 s1 : Q} {exp : Option Bool} {e0 e1 : Bool}
    (hmem : h ∈ S) (he_eq : encOptBool exp = [e0, e1])
    (hin0 : inputAt w (min pos (w.length + 1)) = some e0)
    (hin1 : inputAt w (min (pos + 1) (w.length + 1)) = some e1)
    (hact0_none : exp = none →
      act s0 (some false) (tape h) = ⟨0, fun _ => (none, 0), some false, none⟩)
    (hact0_some : act s0 (some true) (tape h) = ⟨1, fun _ => (none, 0), none, some s1⟩)
    (hact1_some : ∀ b, exp = some b →
      act s1 (some b) (tape h) = ⟨0, fun _ => (none, 0), some false, none⟩) :
    ∃ p' : ℕ, Seg M S
      (cfgAt w (some s0) pos tape h [])
      (cfgAt w none p' tape h [false]) 2 := by
  have hhalt {s : Q} {p : ℕ} {b : Bool} (hin : inputAt w (min p (w.length + 1)) = some b)
      (hact : act s (some b) (tape h) = ⟨0, fun _ => (none, 0), some false, none⟩) :
      M.step (cfgAt w (some s) p tape h []) = cfgAt w none p tape h [false] := by
    rw [step_cfgAt htr, hin, hact]
    simp only [SignType.coe_zero, add_zero, List.nil_append, Option.toList_some,
      moveInputPosNat_zero (Nat.min_le_right _ _)]
    exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) rfl
  rcases exp with _ | b
  · obtain ⟨rfl, rfl⟩ : false = e0 ∧ false = e1 := by simpa [encOptBool] using he_eq
    exact ⟨pos, (Seg.single hmem (hhalt hin0 (hact0_none rfl)) hmem).mono (by omega)⟩
  · obtain ⟨rfl, rfl⟩ : true = e0 ∧ b = e1 := by simpa [encOptBool] using he_eq
    have hst0 : M.step (cfgAt w (some s0) pos tape h []) =
        cfgAt w (some s1) (pos + 1) tape h [] := by
      rw [step_cfgAt htr, hin0, hact0_some]
      simp only [SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
      exact cfgAt_congr min_moveInputPosNat_one rfl
    exact ⟨pos + 1, (Seg.single hmem hst0 hmem).trans
      (Seg.single hmem (hhalt hin1 (hact1_some b rfl)) hmem)⟩

end Cslib.Complexity.LinearNTIME
