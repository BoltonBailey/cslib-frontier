/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Encoding.Delimit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Nondeterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.OutputSummary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run.FirstStep
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Streaming deterministic coin-replay on delimited pairs

`Turing.MultiTapePTM.streamReplay machine` is a deterministic multi-tape Turing machine on
`delimit x ++ w` that decodes the framed instance `x` onto a work tape in `3 * |x| + 3` steps and
then simulates `machine` on virtual input `x`, streaming one coin bit per step from `w` (defaulting
to `false` once `w` is exhausted) and halting immediately with `[decide (output = [true])]` when
`machine` halts.

Because `streamReplay` stops reading `w` the instant `machine` halts, its running time
`3 * |x| + 3 + T` and work space `(k + 2) * (2 * (S + |x| + 1) + 1)` depend only on `|x|`, `T`,
and `S` — never on `|w|`. This bridges `BPTIME` / `BPTISP` to instance-clocked `BPTIMERAND` and,
combined with `Turing.MultiTapeNTM.runsInTime_choiceTable` and
`Turing.MultiTapeNTM.runsInSpace_choiceTable`, bridges `NTISP` to `ExistsBPTISP`.

## Main definitions

* `Turing.MultiTapePTM.StreamState`: finite control states for `streamReplay`.
* `Turing.MultiTapePTM.streamReplay`: deterministic streaming coin-replay machine.

## Main results

* `Turing.MultiTapePTM.streamReplay_runFrom`: halting time and output verdict for `streamReplay`.
* `Turing.MultiTapePTM.runsInSpace_streamReplay`: work-space bound for `streamReplay`.
-/

public section

namespace Turing.MultiTapePTM

open Cslib MultiTapeMachine

variable {k : ℕ} {State : Type}

/-- Control states for `streamReplay`. -/
inductive StreamState (State : Type) : Type
  | mark
  | readTag
  | readBit
  | rewind
  | sim (q : State) (track : OutputSummary)
  deriving DecidableEq

instance [Finite State] : Finite (StreamState State) :=
  Finite.of_equiv (Fin 4 ⊕ (State × OutputSummary))
    { toFun
        | .inl ⟨0, _⟩ => .mark
        | .inl ⟨1, _⟩ => .readTag
        | .inl ⟨2, _⟩ => .readBit
        | .inl ⟨3, _⟩ => .rewind
        | .inr (q, tr) => .sim q tr
      invFun
        | .mark => .inl ⟨0, by decide⟩
        | .readTag => .inl ⟨1, by decide⟩
        | .readBit => .inl ⟨2, by decide⟩
        | .rewind => .inl ⟨3, by decide⟩
        | .sim q tr => .inr (q, tr)
      left_inv := fun s => by
        rcases s with ⟨i, hi⟩ | ⟨q, tr⟩
        · interval_cases i <;> rfl
        · rfl
      right_inv := fun s => by cases s <;> rfl }

private def streamVMove (dir : SignType) (vSym lMark : Option Bool) : SignType :=
  if dir = -1 ∧ lMark = some true then 0
  else if dir = 1 ∧ vSym = none ∧ lMark = none then 0
  else dir

private def streamSimAction (machine : MultiTapePTM k Bool State) (q : State)
    (track : OutputSummary) (symbol : Option Bool) (work : Fin (k + 2) → Option Bool) :
    Turing.Action (k + 2) Bool (StreamState State) :=
  let vSym := work (Fin.natAdd k 0)
  let lMark := work (Fin.natAdd k 1)
  let a := Action.emptyOracleEquiv
    (machine.tr q vSym (fun i => work (Fin.castAdd 2 i)) Empty.elim (symbol.getD false))
  let vMove := streamVMove a.inputTape vSym lMark
  let nextTrack := track.append a.output
  match a.state with
  | some q' =>
    ⟨1, Fin.append a.workTapes ![(none, vMove), (none, vMove)], none, some (.sim q' nextTrack)⟩
  | none =>
    ⟨1, Fin.append a.workTapes ![(none, vMove), (none, vMove)],
      some (decide (nextTrack == .accept)), none⟩

/-- **Deterministic streaming coin-replay machine**: on `delimit x ++ w`, decodes `x` onto work
tape `k` (with left marker on tape `k + 1`) in `3 * |x| + 3` steps, then simulates `machine` on
virtual input `x` streaming one coin bit per step from `w` (defaulting to `false` past `w`) and
halting immediately when `machine` halts with verdict `[decide (output = [true])]`. -/
def streamReplay (machine : MultiTapePTM k Bool State) :
    MultiTapeTM (k + 2) Bool (StreamState State) :=
  MultiTapeTM.ofTr .mark fun state symbol work =>
    match state with
    | .mark => ⟨0, Fin.append (fun _ => (none, 0)) ![(none, 1), (some (some true), 1)], none,
        some .readTag⟩
    | .readTag =>
      match symbol with
      | some true => ⟨1, fun _ => (none, 0), none, some .readBit⟩
      | _ => ⟨1, Fin.append (fun _ => (none, 0)) ![(none, -1), (none, -1)], none, some .rewind⟩
    | .readBit => ⟨1, Fin.append (fun _ => (none, 0)) ![(some symbol, 1), (none, 1)], none,
        some .readTag⟩
    | .rewind =>
      match work (Fin.natAdd k 1) with
      | none => ⟨0, Fin.append (fun _ => (none, 0)) ![(none, -1), (none, -1)], none, some .rewind⟩
      | some _ => ⟨0, Fin.append (fun _ => (none, 0)) ![(none, 1), (none, 1)], none,
          some (.sim machine.initial .empty)⟩
    | .sim q track => streamSimAction machine q track symbol work

private def vTapePrefix (x : List Bool) (i : ℕ) : ℤ → Option Bool :=
  fun z => if 1 ≤ z ∧ z ≤ i then x[z.toNat - 1]? else none

private def lMarkTape : ℤ → Option Bool := Function.update (fun _ => none) 0 (some true)

private def streamSetupCfg (x w : List Bool) (s : StreamState State) (ip : ℕ)
    (hip : ip < (Cslib.Encoding.delimit x ++ w).length + 2) (i : ℕ) (hp : ℤ) :
    Cfg (k + 2) Bool (StreamState State) (Cslib.Encoding.delimit x ++ w) where
  state := some s
  inputPos := ⟨ip, hip⟩
  workTapes := Fin.append (fun _ _ => none) ![vTapePrefix x i, lMarkTape]
  workTapePos := Fin.append (fun _ => 0) ![hp, hp]
  output := []

private theorem streamSetupCfg_workTapes (x w : List Bool) (s : StreamState State) (ip : ℕ)
    (hip : ip < (Cslib.Encoding.delimit x ++ w).length + 2) (i : ℕ) (hp : ℤ) :
    (streamSetupCfg (k := k) x w s ip hip i hp).workTapes =
      Fin.append (fun _ _ => none) ![vTapePrefix x i, lMarkTape] := rfl

private theorem streamSetupCfg_workTapePos (x w : List Bool) (s : StreamState State) (ip : ℕ)
    (hip : ip < (Cslib.Encoding.delimit x ++ w).length + 2) (i : ℕ) (hp : ℤ) :
    (streamSetupCfg (k := k) x w s ip hip i hp).workTapePos =
      Fin.append (fun _ => 0) ![hp, hp] := rfl

private theorem apply_append_workTapes {S : Type} {y : List Bool} {d : SignType}
    {vL : Fin k → Option (Option Bool) × SignType} {r0 r1 : Option (Option Bool) × SignType}
    {out : Option Bool} {st : Option S} {c : Cfg (k + 2) Bool S y}
    {wtL wtL' : Fin k → ℤ → Option Bool} {t0 t1 t0' t1' : ℤ → Option Bool}
    (hwt : c.workTapes = Fin.append wtL ![t0, t1])
    (hL : ∀ i z, (if z = c.workTapePos (Fin.castAdd 2 i) then (vL i).1.getD (wtL i z)
      else wtL i z) = wtL' i z)
    (h0 : ∀ z, (if z = c.workTapePos (Fin.natAdd k 0) then r0.1.getD (t0 z) else t0 z) = t0' z)
    (h1 : ∀ z, (if z = c.workTapePos (Fin.natAdd k 1) then r1.1.getD (t1 z) else t1 z) = t1' z) :
    ((⟨d, Fin.append vL ![r0, r1], out, st⟩ : Turing.Action (k + 2) Bool S).apply c).workTapes =
      Fin.append wtL' ![t0', t1'] := by
  funext l z
  simp only [Turing.Action.apply_workTapes, hwt]
  induction l using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    rw [← hL i z]
    rcases (vL i).1 with _ | s <;> split_ifs with hz <;> simp [hz]
  | right i =>
    fin_cases i
    · simp only [Fin.append_right, Fin.zero_eta, Matrix.cons_val_zero]
      rw [← h0 z]
      rcases r0.1 with _ | s <;> split_ifs with hz <;> simp [hz]
    · simp only [Fin.append_right, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← h1 z]
      rcases r1.1 with _ | s <;> split_ifs with hz <;> simp [hz]

private theorem apply_append_workTapePos {S : Type} {y : List Bool} {d : SignType}
    {vL : Fin k → Option (Option Bool) × SignType} {r0 r1 : Option (Option Bool) × SignType}
    {out : Option Bool} {st : Option S} {c : Cfg (k + 2) Bool S y}
    {wpL wpL' : Fin k → ℤ} {p0 p1 p0' p1' : ℤ}
    (hwp : c.workTapePos = Fin.append wpL ![p0, p1])
    (hL : ∀ i, wpL i + ((vL i).2 : ℤ) = wpL' i)
    (h0 : p0 + (r0.2 : ℤ) = p0') (h1 : p1 + (r1.2 : ℤ) = p1') :
    ((⟨d, Fin.append vL ![r0, r1], out, st⟩ : Turing.Action (k + 2) Bool S).apply c).workTapePos =
      Fin.append wpL' ![p0', p1'] := by
  funext l
  induction l using Fin.addCases with
  | left i => simpa only [Turing.Action.apply_workTapePos, hwp, Fin.append_left] using hL i
  | right i =>
    fin_cases i
    · simpa only [Turing.Action.apply_workTapePos, hwp, Fin.append_right, Fin.zero_eta,
        Matrix.cons_val_zero] using h0
    · simpa only [Turing.Action.apply_workTapePos, hwp, Fin.append_right, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_zero] using h1

private theorem lt_delimit_append_len (x w : List Bool) {p : ℕ} (hp : p ≤ 2 * x.length + 2) :
    p < (Cslib.Encoding.delimit x ++ w).length + 2 := by
  enc_len

private theorem step_streamSetup_mark (machine : MultiTapePTM k Bool State) (x w : List Bool) :
    (streamReplay machine).step
        ((streamReplay machine).initCfg (Cslib.Encoding.delimit x ++ w)) =
      streamSetupCfg x w .readTag 1 (by simp) 0 1 := by
  rw [MultiTapeTM.step_of_state (q := .mark) rfl]
  simp only [streamReplay, MultiTapeTM.tr_ofTr]
  have hwt0 : ((streamReplay machine).initCfg (Cslib.Encoding.delimit x ++ w)).workTapes =
      Fin.append (fun _ _ => none) ![fun _ => none, fun _ => none] := by
    funext l z
    induction l using Fin.addCases with
    | left i => simp [MultiTapeNTM.initCfg, Cfg.init]
    | right i => fin_cases i <;> simp [MultiTapeNTM.initCfg, Cfg.init]
  have hwp0 : ((streamReplay machine).initCfg (Cslib.Encoding.delimit x ++ w)).workTapePos =
      Fin.append (fun _ => 0) ![0, 0] := by
    funext l
    induction l using Fin.addCases with
    | left i => simp [MultiTapeNTM.initCfg, Cfg.init]
    | right i => fin_cases i <;> simp [MultiTapeNTM.initCfg, Cfg.init]
  refine Cfg.ext rfl (by simp [MultiTapeNTM.initCfg, Cfg.init, streamSetupCfg]) ?_ ?_
    (by simp [streamSetupCfg])
  · dsimp only [streamSetupCfg]
    apply apply_append_workTapes
    · exact hwt0
    · intro _ _
      simp only [Option.getD_none, ite_self]
    · intro z
      simp only [Option.getD_none, ite_self, vTapePrefix]
      split_ifs <;> first | omega | rfl
    · intro z
      by_cases hz : z = 0
      · simp only [MultiTapeNTM.initCfg, Cfg.init, lMarkTape, Option.getD_some, hz, ↓reduceIte]
        update_simp
      · simp only [MultiTapeNTM.initCfg, Cfg.init, lMarkTape, hz, ↓reduceIte]
        update_simp
  · dsimp only [streamSetupCfg]
    apply apply_append_workTapePos
    · exact hwp0
    all_goals simp

private theorem streamSetupCfg_inputSymbol (x w : List Bool) (st : StreamState State) (p : ℕ)
    (hp : p < (Cslib.Encoding.delimit x ++ w).length + 2) (hp0 : p ≠ 0) (filled : ℕ) (vpos : ℤ) :
    (streamSetupCfg x w st p hp filled vpos :
        Cfg (k + 2) Bool (StreamState State) (Cslib.Encoding.delimit x ++ w)).inputSymbol =
      (Cslib.Encoding.delimit x ++ w)[p - 1]? := by
  rw [Cfg.inputSymbol_eq_inputAt, inputAt]
  simp [streamSetupCfg, hp0]

private theorem step_streamSetup_readTag_true (machine : MultiTapePTM k Bool State)
    (x w : List Bool) {i : ℕ} (hi : i < x.length) :
    (streamReplay machine).step (streamSetupCfg x w .readTag (2 * i + 1)
        (lt_delimit_append_len x w (by omega)) i (i + 1)) =
      streamSetupCfg x w .readBit (2 * i + 2)
        (lt_delimit_append_len x w (by omega)) i (i + 1) := by
  have hsym : (streamSetupCfg x w .readTag (2 * i + 1)
      (lt_delimit_append_len x w (by omega)) i (i + 1) :
      Cfg (k + 2) Bool (StreamState State) (Cslib.Encoding.delimit x ++ w)).inputSymbol =
      some true := by
    rw [streamSetupCfg_inputSymbol _ _ _ _ _ (by omega), Nat.add_sub_cancel]
    exact (MultiTapeTM.getElem?_delimit_append x w hi).1
  rw [MultiTapeTM.step_of_state rfl]
  simp only [streamReplay, MultiTapeTM.tr_ofTr, hsym]
  refine Cfg.ext rfl (Fin.ext (by
      simp only [streamSetupCfg, Turing.Action.apply_inputPos, MultiTapeTM.val_moveInputPos_pos]
      enc_len))
    (by funext l z; simp [streamSetupCfg, Turing.Action.apply_workTapes])
    (by funext l; simp [streamSetupCfg, Turing.Action.apply_workTapePos])
    (by simp [streamSetupCfg])

private theorem step_streamSetup_readBit (machine : MultiTapePTM k Bool State) (x w : List Bool)
    {i : ℕ} (hi : i < x.length) :
    (streamReplay machine).step (streamSetupCfg x w .readBit (2 * i + 2)
        (lt_delimit_append_len x w (by omega)) i (i + 1)) =
      streamSetupCfg x w .readTag (2 * (i + 1) + 1)
        (lt_delimit_append_len x w (by omega)) (i + 1) ((i + 1 : ℕ) + 1) := by
  have hsym : (streamSetupCfg x w .readBit (2 * i + 2)
      (lt_delimit_append_len x w (by omega)) i (i + 1) :
      Cfg (k + 2) Bool (StreamState State) (Cslib.Encoding.delimit x ++ w)).inputSymbol =
      some x[i] := by
    rw [streamSetupCfg_inputSymbol _ _ _ _ _ (by omega), show 2 * i + 2 - 1 = 2 * i + 1 by omega]
    exact (MultiTapeTM.getElem?_delimit_append x w hi).2
  rw [MultiTapeTM.step_of_state rfl]
  simp only [streamReplay, MultiTapeTM.tr_ofTr, hsym]
  refine Cfg.ext rfl (Fin.ext (by
      simp only [streamSetupCfg, Turing.Action.apply_inputPos, MultiTapeTM.val_moveInputPos_pos]
      enc_len)) ?_ ?_ (by simp [streamSetupCfg])
  · dsimp only [streamSetupCfg]
    apply apply_append_workTapes
    · exact streamSetupCfg_workTapes x w .readBit (2 * i + 2) _ i (i + 1)
    · intro _ _
      simp
    · intro z
      simp only [Fin.append_right, Matrix.cons_val_zero, Option.getD_some, vTapePrefix]
      by_cases hz : z = (i : ℤ) + 1
      · subst hz
        simp [List.getElem?_eq_getElem hi]
      · simp only [hz, ↓reduceIte]
        split_ifs <;> first | rfl | omega
    · intro _
      simp
  · dsimp only [streamSetupCfg]
    apply apply_append_workTapePos
    · exact streamSetupCfg_workTapePos x w .readBit (2 * i + 2) _ i (i + 1)
    all_goals simp

private theorem streamReplay_decode_loop (machine : MultiTapePTM k Bool State) (x w : List Bool) :
    ∀ i (hi : i ≤ x.length),
      (streamReplay machine).runFrom (streamSetupCfg x w .readTag 1 (by simp) 0 1) (2 * i) =
      streamSetupCfg x w .readTag (2 * i + 1)
        (lt_delimit_append_len x w (by omega)) i (i + 1) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have hstep : (streamReplay machine).runFrom
        (streamSetupCfg x w .readTag 1 (by simp) 0 1) (2 * i + 1 + 1) =
        (streamReplay machine).step ((streamReplay machine).step
          ((streamReplay machine).runFrom
            (streamSetupCfg x w .readTag 1 (by simp) 0 1) (2 * i))) := by
      rw [MultiTapeTM.runFrom_succ, MultiTapeTM.runFrom_succ]
    conv_lhs => rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
    rw [hstep, ih (by omega), step_streamSetup_readTag_true machine x w (by omega),
      step_streamSetup_readBit machine x w (by omega)]

private theorem step_streamSetup_endTag (machine : MultiTapePTM k Bool State) (x w : List Bool) :
    (streamReplay machine).step (streamSetupCfg x w .readTag (2 * x.length + 1)
        (lt_delimit_append_len x w (by omega)) x.length (x.length + 1)) =
      streamSetupCfg x w .rewind (2 * x.length + 2)
        (lt_delimit_append_len x w (by omega)) x.length x.length := by
  have hsym : (streamSetupCfg x w .readTag (2 * x.length + 1)
      (lt_delimit_append_len x w (by omega)) x.length (x.length + 1) :
      Cfg (k + 2) Bool (StreamState State) (Cslib.Encoding.delimit x ++ w)).inputSymbol =
      some false := by
    rw [streamSetupCfg_inputSymbol _ _ _ _ _ (by omega), Nat.add_sub_cancel]
    exact MultiTapeTM.getElem?_delimit_append_length x w
  rw [MultiTapeTM.step_of_state rfl]
  simp only [streamReplay, MultiTapeTM.tr_ofTr, hsym]
  refine Cfg.ext rfl (Fin.ext (by
      simp only [streamSetupCfg, Turing.Action.apply_inputPos, MultiTapeTM.val_moveInputPos_pos]
      enc_len)) ?_ ?_ (by simp [streamSetupCfg])
  · dsimp only [streamSetupCfg]
    apply apply_append_workTapes
    · exact streamSetupCfg_workTapes x w .readTag (2 * x.length + 1) _ x.length (x.length + 1)
    all_goals simp
  · dsimp only [streamSetupCfg]
    apply apply_append_workTapePos
    · exact streamSetupCfg_workTapePos x w .readTag (2 * x.length + 1) _ x.length (x.length + 1)
    all_goals simp

private theorem step_streamSetup_rewind_pos (machine : MultiTapePTM k Bool State) (x w : List Bool)
    (d : ℕ) :
    (streamReplay machine).step (streamSetupCfg x w .rewind (2 * x.length + 2)
        (lt_delimit_append_len x w (by omega)) x.length ((d + 1 : ℕ) : ℤ)) =
      streamSetupCfg x w .rewind (2 * x.length + 2)
        (lt_delimit_append_len x w (by omega)) x.length (d : ℤ) := by
  have hmk : (streamSetupCfg x w .rewind (2 * x.length + 2)
      (lt_delimit_append_len x w (by omega)) x.length ((d + 1 : ℕ) : ℤ) :
      Cfg (k + 2) Bool (StreamState State) (Cslib.Encoding.delimit x ++ w)).workTapeSymbols
      (Fin.natAdd k 1) = none := by
    simp only [Cfg.workTapeSymbols, streamSetupCfg, lMarkTape, Fin.append_right,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    update_simp
  rw [MultiTapeTM.step_of_state rfl]
  simp only [streamReplay, MultiTapeTM.tr_ofTr, hmk]
  refine Cfg.ext rfl (by simp [streamSetupCfg]) ?_ ?_ (by simp [streamSetupCfg])
  · dsimp only [streamSetupCfg]
    apply apply_append_workTapes
    · exact streamSetupCfg_workTapes x w .rewind (2 * x.length + 2) _ x.length ((d + 1 : ℕ) : ℤ)
    all_goals simp
  · dsimp only [streamSetupCfg]
    apply apply_append_workTapePos
    · exact streamSetupCfg_workTapePos x w .rewind (2 * x.length + 2) _ x.length ((d + 1 : ℕ) : ℤ)
    all_goals simp

private theorem streamReplay_rewind_partial (machine : MultiTapePTM k Bool State)
    (x w : List Bool) :
    ∀ (d r : ℕ), r ≤ d →
      (streamReplay machine).runFrom (streamSetupCfg x w .rewind (2 * x.length + 2)
          (lt_delimit_append_len x w (by omega)) x.length d) r =
        streamSetupCfg x w .rewind (2 * x.length + 2)
          (lt_delimit_append_len x w (by omega)) x.length ((d - r : ℕ) : ℤ) := by
  intro d r
  induction r generalizing d with
  | zero =>
    intro _
    simp [MultiTapeTM.runFrom]
  | succ r ih =>
    intro hr
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [MultiTapeTM.runFrom_succ_eq_step, step_streamSetup_rewind_pos, ih d' (by omega),
      Nat.succ_sub_succ]

private theorem streamReplay_rewind_loop (machine : MultiTapePTM k Bool State) (x w : List Bool)
    (d : ℕ) :
    (streamReplay machine).runFrom (streamSetupCfg x w .rewind (2 * x.length + 2)
        (lt_delimit_append_len x w (by omega)) x.length d) (d + 1) =
      streamSetupCfg x w (.sim machine.initial .empty) (2 * x.length + 2)
        (lt_delimit_append_len x w (by omega)) x.length 1 := by
  rw [MultiTapeTM.runFrom_succ, streamReplay_rewind_partial machine x w d d le_rfl, Nat.sub_self,
    MultiTapeTM.step_of_state rfl]
  have hmk : (streamSetupCfg x w .rewind (2 * x.length + 2)
      (lt_delimit_append_len x w (by omega)) x.length ((0 : ℕ) : ℤ) :
      Cfg (k + 2) Bool (StreamState State) (Cslib.Encoding.delimit x ++ w)).workTapeSymbols
      (Fin.natAdd k 1) = some true := by
    simp [Cfg.workTapeSymbols, streamSetupCfg, lMarkTape]
  simp only [streamReplay, MultiTapeTM.tr_ofTr, hmk]
  refine Cfg.ext rfl (by simp [streamSetupCfg]) ?_ ?_ (by simp [streamSetupCfg])
  · dsimp only [streamSetupCfg]
    apply apply_append_workTapes
    · exact streamSetupCfg_workTapes x w .rewind (2 * x.length + 2) _ x.length ((0 : ℕ) : ℤ)
    all_goals simp
  · dsimp only [streamSetupCfg]
    apply apply_append_workTapePos
    · exact streamSetupCfg_workTapePos x w .rewind (2 * x.length + 2) _ x.length ((0 : ℕ) : ℤ)
    all_goals simp

private def streamSimCfg (w : List Bool) {x : List Bool} (c : Cfg k Bool State x) (j : ℕ) :
    Cfg (k + 2) Bool (StreamState State) (Cslib.Encoding.delimit x ++ w) where
  state := c.state.map fun q => .sim q (OutputSummary.ofList c.output)
  inputPos := ⟨min (2 * x.length + 2 + j) ((Cslib.Encoding.delimit x ++ w).length + 1), by omega⟩
  workTapes := Fin.append c.workTapes ![vTapePrefix x x.length, lMarkTape]
  workTapePos := Fin.append c.workTapePos ![c.inputPos.val, c.inputPos.val]
  output := if c.state.isNone = true then [decide (c.output = [true])] else []

private theorem streamSimCfg_inputSymbol_getD (w : List Bool) {x : List Bool}
    (c : Cfg k Bool State x) (j : ℕ) :
    (streamSimCfg w c j).inputSymbol.getD false = w.getD j false := by
  rw [Cfg.inputSymbol_eq_inputAt, inputAt, List.getD_eq_getElem?_getD]
  simp only [streamSimCfg]
  by_cases hlt : j < w.length
  · have hmin : min (2 * x.length + 2 + j) ((Cslib.Encoding.delimit x ++ w).length + 1) =
        2 * x.length + 2 + j := Nat.min_eq_left (by enc_len)
    simp only [hmin, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, false_and, ↓reduceIte,
      show 2 * x.length + 2 + j - 1 = 2 * x.length + 1 + j by omega,
      MultiTapeTM.getElem?_delimit_append_boundary]
  · have hmin : min (2 * x.length + 2 + j) ((Cslib.Encoding.delimit x ++ w).length + 1) =
        (Cslib.Encoding.delimit x ++ w).length + 1 := Nat.min_eq_right (by enc_len)
    simp only [hmin, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      List.getElem?_eq_none le_rfl, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]

private theorem streamSimCfg_vsym (w : List Bool) {x : List Bool} (c : Cfg k Bool State x)
    (j : ℕ) : (streamSimCfg w c j).workTapeSymbols (Fin.natAdd k 0) = c.inputSymbol := by
  rw [Cfg.workTapeSymbols, Cfg.inputSymbol_eq_inputAt, inputAt]
  simp only [streamSimCfg, Fin.append_right, Matrix.cons_val_zero, vTapePrefix]
  have hlt := c.inputPos.isLt
  split_ifs with h1 h2
  · omega
  · simp only [Int.toNat_natCast]
  · rfl
  · exact (List.getElem?_eq_none (by omega)).symm

private theorem streamSim_vMove_eq (w : List Bool) {x : List Bool} (c : Cfg k Bool State x)
    (j : ℕ) (dir : SignType) :
    (c.inputPos.val : ℤ) +
      (streamVMove dir c.inputSymbol ((streamSimCfg w c j).workTapeSymbols (Fin.natAdd k 1)) : ℤ) =
      ((moveInputPos c.inputPos dir).val : ℤ) := by
  have hlt := c.inputPos.isLt
  simp only [streamVMove, Cfg.workTapeSymbols, streamSimCfg, lMarkTape, Fin.append_right,
    Matrix.cons_val_one, Matrix.cons_val_zero, Function.update_apply, Int.natCast_eq_zero,
    Cfg.inputSymbol_eq_inputAt, inputAt]
  by_cases h0 : c.inputPos.val = 0
  · cases dir <;> simp [h0, SignType.zero_eq_zero, SignType.neg_eq_neg_one, SignType.pos_eq_one]
  · cases dir with
    | zero => simp [SignType.zero_eq_zero, moveInputPos_zero]
    | neg => simp [SignType.neg_eq_neg_one, h0]; omega
    | pos =>
      by_cases hend : c.inputPos.val = x.length + 1
      · simp [SignType.pos_eq_one, hend]
      · simp [SignType.pos_eq_one, h0,
          List.getElem?_eq_getElem (by omega : c.inputPos.val - 1 < x.length)]; omega

private theorem step_streamSimCfg (machine : MultiTapePTM k Bool State) (w : List Bool)
    {x : List Bool} (c : Cfg k Bool State x) (j : ℕ) {q : State} (hs : c.state = some q) :
    (streamReplay machine).step (streamSimCfg w c j) =
      streamSimCfg w ((machine.withCoin (w.getD j false)).toTM.step c) (j + 1) := by
  have hwork : (fun i : Fin k => (streamSimCfg w c j).workTapeSymbols (Fin.castAdd 2 i)) =
      c.workTapeSymbols := funext fun i => by simp [Cfg.workTapeSymbols, streamSimCfg]
  rw [MultiTapeTM.step_of_state (q := .sim q (OutputSummary.ofList c.output))
      (by simp [streamSimCfg, hs]),
    ← step_toTM (machine.withCoin (w.getD j false)) ⟨c, Empty.elim⟩,
    step_withCoin_of_state machine (c := ⟨c, Empty.elim⟩) hs (w.getD j false)]
  simp only [streamReplay, MultiTapeTM.tr_ofTr, streamSimAction, streamSimCfg_inputSymbol_getD,
    streamSimCfg_vsym, hwork]
  cases htr : machine.tr q c.inputSymbol c.workTapeSymbols Empty.elim (w.getD j false) with
  | query op _ => exact op.elim
  | step a _ _ =>
    rw [Action.emptyOracleEquiv_step]
    have hvmove := streamSim_vMove_eq w c j a.inputTape
    have hip : moveInputPos (streamSimCfg w c j).inputPos 1 =
        (streamSimCfg w (a.apply c) (j + 1)).inputPos := Fin.ext (by
      simp only [streamSimCfg, MultiTapeTM.val_moveInputPos_pos]
      enc_len)
    cases hast : a.state <;>
      refine Cfg.ext ?_ hip
        (apply_append_workTapes rfl (fun i z => by
          rw [Turing.Action.apply_workTapes]
          rcases h : (a.workTapes i).1 with _ | s <;> split_ifs with hz <;>
            simp_all [streamSimCfg]) (fun _ => by simp) (fun _ => by simp))
        (apply_append_workTapePos rfl (fun _ => rfl) hvmove hvmove) ?_
    · simp [streamSimCfg, hast]
    · simp only [streamSimCfg, hs, Turing.Action.apply_state, hast, Option.isNone_some,
        Option.isNone_none, Bool.false_eq_true, ↓reduceIte, Turing.Action.apply_output,
        List.nil_append, Option.toList_some, beq_iff_eq, ← OutputSummary.ofList_append,
        OutputSummary.ofList_eq_accept_iff]
    · simp [streamSimCfg, hast, OutputSummary.ofList_append]
    · simp [streamSimCfg, hs, hast]

private theorem streamReplay_setup_to_rewind (machine : MultiTapePTM k Bool State)
    (x w : List Bool) :
    (streamReplay machine).runFrom
        ((streamReplay machine).initCfg (Cslib.Encoding.delimit x ++ w)) (2 * x.length + 2) =
      streamSetupCfg x w .rewind (2 * x.length + 2)
        (lt_delimit_append_len x w (by omega)) x.length x.length := by
  conv_lhs => rw [show 2 * x.length + 2 = (1 + 2 * x.length) + 1 by omega]
  rw [MultiTapeTM.runFrom_succ, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one,
    step_streamSetup_mark, streamReplay_decode_loop machine x w x.length le_rfl,
    step_streamSetup_endTag]

private theorem streamReplay_setup (machine : MultiTapePTM k Bool State) (x w : List Bool) :
    (streamReplay machine).runFrom
        ((streamReplay machine).initCfg (Cslib.Encoding.delimit x ++ w)) (3 * x.length + 3) =
      streamSimCfg w (machine.toNTM.initCfg x) 0 := by
  rw [show 3 * x.length + 3 = (2 * x.length + 2) + (x.length + 1) by omega,
    MultiTapeTM.runFrom_add, streamReplay_setup_to_rewind, streamReplay_rewind_loop]
  refine Cfg.ext (by
      change some (StreamState.sim machine.initial .empty) =
        some (StreamState.sim machine.toNTM.q₀ (OutputSummary.ofList []))
      rfl)
    (Fin.ext (by simp only [streamSetupCfg, streamSimCfg]; enc_len))
    rfl (by funext l; induction l using Fin.addCases with
      | left j => simp [streamSetupCfg, streamSimCfg, MultiTapeNTM.initCfg, Cfg.init]
      | right j => fin_cases j <;> simp [streamSetupCfg, streamSimCfg, MultiTapeNTM.initCfg,
          Cfg.init])
    (by simp [streamSetupCfg, streamSimCfg, MultiTapeNTM.initCfg, Cfg.init])

private theorem streamReplay_sim_runFrom (machine : MultiTapePTM k Bool State) (x w : List Bool) :
    ∀ t j (c : Cfg k Bool State x),
      ∃ j', (streamReplay machine).runFrom (streamSimCfg w c j) t =
        streamSimCfg w (machine.stepCoins (List.ofFn fun i : Fin t => w.getD (j + i.val) false) c)
          j' := by
  intro t
  induction t with
  | zero => exact fun j c => ⟨j, by simp [MultiTapeTM.runFrom, stepCoins]⟩
  | succ t ih =>
    intro j c
    rw [MultiTapeTM.runFrom_succ_eq_step, List.ofFn_succ, stepCoins_cons]
    cases hs : c.state with
    | none =>
      have hhalt : (streamSimCfg w c j).state = none := by simp [streamSimCfg, hs]
      rw [MultiTapeTM.step_of_halt hhalt, MultiTapeTM.step_of_halt hs,
        MultiTapeTM.runFrom_eq_of_halt (streamReplay machine) (streamSimCfg w c j) (Nat.zero_le t)
          hhalt, machine.stepCoins_of_halted hs]
      exact ⟨j, rfl⟩
    | some q =>
      rw [step_streamSimCfg machine w c j hs]
      obtain ⟨j', hj'⟩ := ih (j + 1) ((machine.withCoin (w.getD j false)).toTM.step c)
      refine ⟨j', ?_⟩
      simpa only [Fin.val_zero, Nat.add_zero, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1] using hj'

private theorem streamSetupCfg_workTapePos_mem_window {x w : List Bool} {s : StreamState State}
    {ip : ℕ} {hip : ip < (Cslib.Encoding.delimit x ++ w).length + 2} {i : ℕ} {hp : ℤ} {B : ℕ}
    (hlo : 0 ≤ hp) (hhi : hp ≤ B) (l : Fin (k + 2)) :
    (streamSetupCfg x w s ip hip i hp).workTapePos l ∈ window B := by
  induction l using Fin.addCases with
  | left j => simp [streamSetupCfg, mem_window]
  | right j => fin_cases j <;> (simp [streamSetupCfg, mem_window]; omega)

private theorem streamReplay_setup_window (machine : MultiTapePTM k Bool State) (x w : List Bool)
    (S u : ℕ) (hu : u ≤ 3 * x.length + 3) (l : Fin (k + 2)) :
    ((streamReplay machine).runFrom
        ((streamReplay machine).initCfg (Cslib.Encoding.delimit x ++ w)) u).workTapePos l ∈
      window (S + x.length + 1) := by
  by_cases h0 : u = 0
  · subst h0
    simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg, Cfg.init, mem_window]
  · by_cases hdec : u ≤ 2 * x.length + 1
    · obtain ⟨q, rfl | rfl⟩ : ∃ q, u = 1 + 2 * q ∨ u = 1 + 2 * q + 1 := ⟨(u - 1) / 2, by omega⟩
      · rw [MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one, step_streamSetup_mark,
          streamReplay_decode_loop machine x w q (by omega)]
        exact streamSetupCfg_workTapePos_mem_window (by omega) (by omega) l
      · rw [MultiTapeTM.runFrom_succ, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one,
          step_streamSetup_mark, streamReplay_decode_loop machine x w q (by omega),
          step_streamSetup_readTag_true machine x w (by omega)]
        exact streamSetupCfg_workTapePos_mem_window (by omega) (by omega) l
    · by_cases hlast : u = 3 * x.length + 3
      · rw [hlast, streamReplay_setup]
        induction l using Fin.addCases with
        | left j => simp [streamSimCfg, MultiTapeNTM.initCfg, Cfg.init, mem_window]
        | right j => fin_cases j <;> simp [streamSimCfg, MultiTapeNTM.initCfg, Cfg.init, mem_window]
      · rw [show u = (2 * x.length + 2) + (u - (2 * x.length + 2)) by omega,
          MultiTapeTM.runFrom_add, streamReplay_setup_to_rewind,
          streamReplay_rewind_partial machine x w x.length (u - (2 * x.length + 2)) (by omega)]
        exact streamSetupCfg_workTapePos_mem_window (by omega) (by omega) l

/-- **Streaming coin-replay halting and verdict**: when `machine` halts on `x` within `T` steps,
`streamReplay machine` on `delimit x ++ w` halts within `3 * |x| + 3 + T` steps (independent of
`|w|`) and outputs
`[decide (machine.runClosedCoins (List.ofFn fun i : Fin T => w.getD i.val false) x = [true])]`. -/
theorem streamReplay_runFrom (machine : MultiTapePTM k Bool State) (x w : List Bool) {T : ℕ}
    (ht : machine.toNTM.RunsInTime x T) :
    ((streamReplay machine).runFrom
      ((streamReplay machine).initCfg (Cslib.Encoding.delimit x ++ w))
      (3 * x.length + 3 + T)).Halted ∧
    ((streamReplay machine).runFrom
      ((streamReplay machine).initCfg (Cslib.Encoding.delimit x ++ w))
      (3 * x.length + 3 + T)).output =
      [decide (machine.runClosedCoins
        (List.ofFn fun i : Fin T => w.getD i.val false) x = [true])] := by
  obtain ⟨j', hj'⟩ : ∃ j', (streamReplay machine).runFrom
      ((streamReplay machine).initCfg (Cslib.Encoding.delimit x ++ w)) (3 * x.length + 3 + T) =
      streamSimCfg w (machine.stepCoins (List.ofFn fun i : Fin T => w.getD i.val false)
        (machine.toNTM.initCfg x)) j' := by
    rw [MultiTapeTM.runFrom_add, streamReplay_setup]
    simpa only [Nat.zero_add] using
      streamReplay_sim_runFrom machine x w T 0 (machine.toNTM.initCfg x)
  have hhalt_m : (machine.stepCoins (List.ofFn fun i : Fin T => w.getD i.val false)
      (machine.toNTM.initCfg x)).state = none :=
    machine.halted_stepCoins ht (coins := List.ofFn fun i : Fin T => w.getD i.val false) (by simp)
  rw [hj']
  exact ⟨by simp only [Cfg.Halted, streamSimCfg, Option.map_eq_none_iff]; exact hhalt_m,
    by simp only [streamSimCfg, hhalt_m, Option.isNone_none, ↓reduceIte, runClosedCoins,
      tapes_runClosedConfigFromCoins, ← initCfg_toNTM]⟩

/-- **Streaming coin-replay work space**: when `machine` uses at most `S` work space on `x`,
`streamReplay machine` on `delimit x ++ w` uses at most `(k + 2) * (2 * (S + |x| + 1) + 1)` work
space (independent of `|w|`). -/
theorem runsInSpace_streamReplay (machine : MultiTapePTM k Bool State) (x w : List Bool) {S : ℕ}
    (hs : machine.toNTM.RunsInSpace x S) :
    (streamReplay machine).toMultiTapeNTM.RunsInSpace (Cslib.Encoding.delimit x ++ w)
      ((k + 2) * (2 * (S + x.length + 1) + 1)) := fun p => by
  rw [p.eq_ofDeterministic]
  apply MultiTapeNTM.RunPath.InWindow.space_le
  rintro _ ⟨idx, rfl⟩ l
  change ((streamReplay machine).runFrom
    ((streamReplay machine).initCfg (Cslib.Encoding.delimit x ++ w)) idx.val).workTapePos l ∈ _
  by_cases hle : idx.val ≤ 3 * x.length + 3
  · exact streamReplay_setup_window machine x w S idx.val hle l
  · set t := idx.val - (3 * x.length + 3)
    rw [show idx.val = (3 * x.length + 3) + t by omega, MultiTapeTM.runFrom_add,
      streamReplay_setup]
    obtain ⟨j'', hj''⟩ := streamReplay_sim_runFrom machine x w t 0 (machine.toNTM.initCfg x)
    rw [hj'']
    induction l using Fin.addCases with
    | left i =>
      have hwin := workTapePos_runClosedCoins_mem_window machine hs
        (List.ofFn fun m : Fin t => w.getD (0 + m.val) false) i
      rw [tapes_runClosedConfigFromCoins, ← initCfg_toNTM] at hwin
      simp only [streamSimCfg, Fin.append_left, mem_window] at hwin ⊢
      omega
    | right i =>
      have hlt := (machine.stepCoins (List.ofFn fun m : Fin t => w.getD (0 + m.val) false)
        (machine.toNTM.initCfg x)).inputPos.isLt
      fin_cases i <;> (simp [streamSimCfg, mem_window]; omega)

end Turing.MultiTapePTM
