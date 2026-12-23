/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)
-- vendored: `spaceUsed` is the space of a run path since cslib #1133 and #1122; `try` steps
-- that the unused-tactic linter flags are dropped; the public universal theorem returns plain
-- `ComputableInTimeAndSpace` (#862); `SimState` and `St` migrated from nested pairs to
-- `structure`s with `enc_structure`, encoded words unchanged (#4385)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Translate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Machine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Tactic.EncLen

/-!
# The universal machine, reading its input in place

The universal function (`Turing.MultiTapeTM.Universal.universal`) is computed by a multi-pass fold
over its input, one pass per step of the simulation. The state of the fold holds the description,
the configuration and the number of steps left, but never the input `x` of the simulated machine:
a pass reads the symbol under the simulated input head by counting down the symbols of `x` on the
input tape. A finite-state translator (`Turing.MultiTapeTM.Universal.inTr`) turns the encoded
input into events, one per unary digit and one per end of a symbol of `x`, so that the fold is
a plain function on events.

## Main definitions

* `Turing.MultiTapeTM.Universal.inTr`: the events of the encoded input.
* `Turing.MultiTapeTM.Universal.scan`: the countdown to the symbol under the input head.
* `Turing.MultiTapeTM.Universal.stateSpace`: a bound on the states of the fold.

## Main results

* `Turing.MultiTapeTM.Universal.events_eIn`: the events of the encoded input.
* `Turing.MultiTapeTM.Universal.inputSymbol_scan`: the countdown finds the symbol under the input
  head.
* `Turing.MultiTapeTM.Universal.computableInTimeAndSpace_universal_inPlace`: the universal
  function is computable in space linear in `stateSpace`.
* `Turing.MultiTapeTM.Universal.stateSpace_desc`: on descriptions of machines, `stateSpace` is
  linear in the description times the space of the machine, plus logarithms of the length of the
  input and of the number of steps, plus the largest symbol of the input.
-/

namespace Turing.MultiTapeTM

/-- The bits of `w`, each after a marker `true`: `delimit w` is `doubled w` followed by `false`. -/
@[expose] public def doubled (w : List Bool) : List Bool := w.flatMap fun b => [true, b]

@[simp] public lemma doubled_nil : doubled [] = [] := rfl

@[simp] public lemma doubled_cons (b : Bool) (w : List Bool) :
    doubled (b :: w) = true :: b :: doubled w := rfl

@[simp] public lemma doubled_append (u v : List Bool) : doubled (u ++ v) = doubled u ++ doubled v :=
  by simp [doubled]

public lemma delimit_eq_doubled (w : List Bool) : delimit w = doubled w ++ [false] := rfl

/-- Doubles its input. -/
def doubledT : Transducer Bool Unit where
  q₀ := ()
  step _ b := ((), [true, b])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

lemma doubledT_run (w : List Bool) : doubledT.run () w = doubled w := by
  induction w with
  | nil => rfl
  | cons b _ ih => exact congrArg (true :: b :: ·) ih

/-- A function computed by a transducer is computed in the space of its output. -/
public theorem ComputableInOWithOutput.of_transducer {Q : Type} [Finite Q] (τ : Transducer Bool Q)
    {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    (hf : ∀ a, encOut (f a) = τ.run τ.q₀ (encIn a)) :
    ComputableInOWithOutput f encIn encOut (fun a => (encIn a).length)
      fun a => (encOut (f a)).length :=
  .of_bounds (τ.computableInTimeAndSpace hf) 8 (fun a => by omega)
    (fun _ => Nat.zero_le _) (fun a => by omega)

namespace Universal

/-! ### The events of the input -/

/-- The states of the translator: in the framed description, at a marker or a bit; in the framed
input `x`, at a marker or a bit of the outer frame, before an inner marker or digit; after the
input, in the number of steps. -/
public inductive InState
  | descMarker | descBit | marker | bit | digitMarker | digit | steps
deriving DecidableEq

public instance : Finite InState :=
  Finite.of_surjective (fun n : Fin 7 => [InState.descMarker, .descBit, .marker, .bit,
    .digitMarker, .digit, .steps][n]) fun q => by
      cases q
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]

/-- The translator of the encoded input into events: `true` for each unary digit of a symbol of
`x` and `false` at the end of each symbol. -/
@[expose] public def inTr : Translator InState Bool where
  q₀ := .descMarker
  step
    | .descMarker, true => (.descBit, none)
    | .descMarker, false => (.marker, none)
    | .descBit, _ => (.descMarker, none)
    | .marker, true => (.bit, none)
    | .marker, false => (.steps, none)
    | .bit, true => (.digitMarker, some true)
    | .bit, false => (.marker, some false)
    | .digitMarker, true => (.digit, none)
    | .digitMarker, false => (.steps, none)
    | .digit, _ => (.marker, none)
    | .steps, _ => (.steps, none)

@[simp] lemma inTr_step_descBit (b : Bool) : inTr.step .descBit b = (.descMarker, none) := rfl
@[simp] lemma inTr_step_marker_true : inTr.step .marker true = (.bit, none) := rfl
@[simp] lemma inTr_step_marker_false : inTr.step .marker false = (.steps, none) := rfl
@[simp] lemma inTr_step_bit_true : inTr.step .bit true = (.digitMarker, some true) := rfl
@[simp] lemma inTr_step_bit_false : inTr.step .bit false = (.marker, some false) := rfl
@[simp] lemma inTr_step_digitMarker : inTr.step .digitMarker true = (.digit, none) := rfl
@[simp] lemma inTr_step_digit (b : Bool) : inTr.step .digit b = (.marker, none) := rfl
@[simp] lemma inTr_step_steps (b : Bool) : inTr.step .steps b = (.steps, none) := rfl

/-- The events of a symbol: its unary digits, then the end. -/
@[expose] public def tok (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- The translator skips a framed word at the start of the input. -/
public lemma inTr_run_delimit (w v : List Bool) :
    inTr.run .descMarker (delimit w ++ v) = inTr.run .marker v := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> exact ih

/-- After the framed list of symbols, the translator emits nothing. -/
public lemma inTr_run_steps (v : List Bool) : inTr.run .steps v = (.steps, []) := by
  induction v <;> simp [Translator.run, *]

/-- The translator turns a symbol of the framed list into its events. -/
public lemma inTr_run_symbol (n : ℕ) (v : List Bool) :
    inTr.run .marker (doubled (delimit (List.replicate n true)) ++ v) =
      ((inTr.run .marker v).1, tok n ++ (inTr.run .marker v).2) := by
  induction n <;> simp [List.replicate_succ, delimit_cons, Translator.run, tok, *]

/-- The events of an input made of a framed word, a framed list of symbols `x` and anything else
are the events of the symbols of `x`. -/
public theorem inTr_events_delimit (w : List Bool) (x : List ℕ) (v : List Bool) :
    inTr.events (delimit w ++ (delimit (encList encUnary x) ++ v)) = (x.map tok).flatten := by
  have hx (v : List Bool) : inTr.run .marker (doubled (encList encUnary x) ++ v) =
      ((inTr.run .marker v).1, (x.map tok).flatten ++ (inTr.run .marker v).2) := by
    induction x <;> simp [encList_cons, List.append_assoc, encUnary_apply, inTr_run_symbol, *]
  rw [Translator.events, show inTr.q₀ = .descMarker from rfl, inTr_run_delimit, delimit_eq_doubled,
    List.append_assoc, hx, List.singleton_append]
  simp [Translator.run, inTr_run_steps]

/-- **The events of the encoded input** are the events of the symbols of `x`. -/
public theorem events_eIn (d : Desc) (x : List ℕ) (t : ℕ) :
    inTr.events (eIn (d, x, t)) = (x.map tok).flatten :=
  inTr_events_delimit _ _ _

/-! ### The countdown -/

/-- A round of the countdown: a digit counts towards the symbol read while the countdown is at
`1`, and the end of a symbol counts down. -/
@[expose] public def scan (p : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  if b then (p.1, if p.1 = 1 then p.2 + 1 else p.2) else (p.1 - 1, p.2)

/-- Along unary digits, the countdown stays and the symbol read grows while it is at `1`. -/
public lemma foldl_scan_replicate (k cur j : ℕ) :
    (List.replicate j true).foldl scan (k, cur) = (k, if k = 1 then cur + j else cur) := by
  induction j generalizing cur with
  | zero => simp
  | succ j ih =>
    simp only [List.replicate_succ, List.foldl_cons, scan, ↓reduceIte, ih]
    split_ifs <;> simp [Nat.add_right_comm, Nat.add_assoc]

public lemma scan_tok (k cur n : ℕ) :
    (tok n).foldl scan (k, cur) = (k - 1, if k = 1 then cur + n else cur) := by
  simp [tok, List.foldl_append, foldl_scan_replicate, scan]

/-- A finished countdown stays finished. -/
public lemma scan_zero (l : List Bool) (cur : ℕ) : l.foldl scan (0, cur) = (0, cur) := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [scan, ih]

/-- The countdown from `k ≥ 1` ends at `0` exactly when `k ≤ x.length`, having read `x[k - 1]`. -/
lemma scan_all (x : List ℕ) (k cur : ℕ) (hk : 1 ≤ k) :
    ((x.map tok).flatten).foldl scan (k, cur) =
      (k - x.length, cur + (x.drop (k - 1)).head?.getD 0) := by
  induction x generalizing k cur with
  | nil => simp
  | cons n x ih =>
    rcases k with _ | _ | k
    · omega
    · simp [scan_tok, scan_zero]
    · simpa [scan_tok, Nat.add_sub_cancel] using ih (k + 1) cur (Nat.le_add_left 1 k)

/-- **The countdown finds the symbol under the input head.** -/
public theorem inputSymbol_scan (x : List ℕ) (p : ℕ) :
    inputSymbol x p = if p = 0 ∨ ((x.map tok).flatten.foldl scan (p, 0)).1 ≠ 0 then none
      else some ((x.map tok).flatten.foldl scan (p, 0)).2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [inputSymbol]
  rw [scan_all x p 0 hp]
  rcases Nat.lt_or_ge (p - 1) x.length with h | h <;>
    simp [inputSymbol, hp.ne', List.head?_drop, h, show p - x.length = 0 ↔ p ≤ x.length by omega,
      show p ≤ x.length ↔ p - 1 < x.length by omega]

/-! ### The fold -/

/-- The simulated machine description and configuration carried across passes of the in-place
fold. -/
@[ext]
public structure SimState where
  /-- The description of the simulated machine. -/
  desc : Desc
  /-- The simulated configuration. -/
  cfg : SCfg

/-- The encoding of `SimState`: framed machine description followed by configuration. -/
public enc_structure eSimState : SimState where
  desc : eDesc,
  cfg : eCfg

/-- The state of the fold: the simulated machine description and configuration (`SimState`), then
the number of steps left, the countdown and the symbol read so far. -/
@[ext]
public structure St extends SimState where
  /-- The number of steps left in the simulation. -/
  stepsLeft : ℕ
  /-- The countdown to the symbol under the input head. -/
  countdown : ℕ
  /-- The unary symbol accumulated so far during the current pass. -/
  cur : ℕ

/-- The encoding of states of the fold: framed `SimState`, framed binary number of steps left,
framed binary countdown, and unary symbol read so far. -/
public enc_structure eSt : St where
  toSimState : eSimState,
  stepsLeft : encNat,
  countdown : encNat,
  cur : encUnary

/-- The initial state: the initial configuration, all steps left, and the countdown at the input
head. -/
@[expose] public def foldInit (i : Desc × List ℕ × ℕ) : St :=
  let (d, _, t) := i
  { desc := d, cfg := init d, stepsLeft := t, countdown := 1, cur := 0 }

/-- A round: one event of the countdown. -/
@[expose] public def foldNext (p : St × Bool) : St :=
  let sc := scan (p.1.countdown, p.1.cur) p.2
  { p.1 with countdown := sc.1, cur := sc.2 }

/-- The symbol under the input head, at the end of a pass. -/
@[expose] public def symAt (s : St) : Option ℕ :=
  if s.cfg.inputPos = 0 ∨ s.countdown ≠ 0 then none else some s.cur

/-- The step at the end of a pass, if any steps are left, and the symbol it emits. -/
@[expose] public def stepAt (s : St) : SCfg × Option ℕ :=
  if s.stepsLeft = 0 then (s.cfg, none) else stepWith s.desc s.cfg (symAt s)

/-- The end of a pass: the step, and the countdown reset to the new input head. -/
@[expose] public def foldEnd (s : St) : St :=
  let next := (stepAt s).1
  { desc := s.desc, cfg := next, stepsLeft := s.stepsLeft - 1, countdown := next.inputPos,
    cur := 0 }

/-- The emitted symbol, as its part of the encoded output. -/
@[expose] public def foldEmit (s : St) : List Bool :=
  (stepAt s).2.elim [] fun n => doubled (delimit (encUnary n))

/-- Whether another pass follows. -/
@[expose] public def foldCont (s : St) : Bool := s.stepsLeft ≠ 0

/-- Whether the simulated machine has halted. -/
@[expose] public def foldFinish (s : St) : Bool := s.cfg.state.isNone

/-- The end of the encoded output: the end of the frame of the output, then whether the machine
has halted. -/
@[expose] public def eHalted : Bool ↪ List Bool :=
  ⟨fun b => [false, b], fun _ _ h => by simpa using h⟩

/-- The events of the input `x`. -/
@[expose] public def events (x : List ℕ) : List Bool := (x.map tok).flatten

lemma streamState_foldNext (s : St) (l : List Bool) (j : ℕ) :
    streamState s foldNext l j =
      { s with
        countdown := ((l.take j).foldl scan (s.countdown, s.cur)).1
        cur := ((l.take j).foldl scan (s.countdown, s.cur)).2 } :=
  List.foldl_hom (fun a : ℕ × ℕ => St.mk s.toSimState s.stepsLeft a.1 a.2)
    (g₁ := scan) (g₂ := fun s b => foldNext (s, b)) (l := l.take j) (init := (s.countdown, s.cur))
    (fun _ _ => rfl)

/-- The end of pass `i`, after the countdown over the input. -/
public lemma stepAt_scan (d : Desc) (x : List ℕ) (c : SCfg) (r : ℕ) :
    stepAt {
        desc := d, cfg := c, stepsLeft := r,
        countdown := ((events x).foldl scan (c.inputPos, 0)).1,
        cur := ((events x).foldl scan (c.inputPos, 0)).2 } =
      if r = 0 then (c, none) else step d x c := by
  rw [stepAt, step_eq_stepWith, inputSymbol_scan]
  rfl

/-- **The passes** follow the steps of the simulation, as long as steps are left. -/
public theorem passState_fold (d : Desc) (x : List ℕ) (t i : ℕ) :
    passState (foldInit (d, x, t)) foldNext foldEnd (events x) i =
      { desc := d, cfg := run d x (min i t), stepsLeft := t - i,
        countdown := (run d x (min i t)).inputPos, cur := 0 } := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [passState, ih, streamState_foldNext, List.take_length, foldEnd]
    dsimp only
    rw [stepAt_scan]
    split_ifs with h
    · simp [show min (i + 1) t = min i t by omega, show t - i - 1 = t - (i + 1) by omega]
    · simp [show min (i + 1) t = min i t + 1 by omega, run_succ,
        show t - i - 1 = t - (i + 1) by omega]

/-- What pass `i` emits. -/
lemma foldEmit_pass (d : Desc) (x : List ℕ) (t i : ℕ) :
    foldEmit (streamState (passState (foldInit (d, x, t)) foldNext foldEnd (events x) i) foldNext
      (events x) (events x).length) =
      if i < t then (step d x (run d x i)).2.elim [] fun n => doubled (delimit (encUnary n))
      else [] := by
  rw [passState_fold, streamState_foldNext, List.take_length, foldEmit, stepAt_scan]
  by_cases h : i < t
  · simp [h, Nat.sub_ne_zero_of_lt h, Nat.min_eq_left h.le]
  · simp [h, Nat.sub_eq_zero_of_le (Nat.not_lt.mp h)]

public lemma simulate_eq (d : Desc) (x : List ℕ) (t : ℕ) : simulate d x t =
    (((List.range t).map fun i => (step d x (run d x i)).2.toList).flatten,
      (run d x t).state.isNone) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [simulate, Function.iterate_succ_apply', run_succ, List.range_succ, List.map_append,
      List.flatten_append, Prod.mk.injEq] at ih ⊢
    refine ⟨?_, rfl⟩
    rw [← ih.1]
    simp [stepOut, run]

/-- The encoded output: the symbols emitted by the passes, then whether the machine has halted. -/
public theorem eOut_universal (d : Desc) (x : List ℕ) (t : ℕ) :
    eOut (universal (d, x, t)) = ((List.range (t - 1 + 1)).map fun i =>
      encBits (foldEmit (streamState (passState (foldInit (d, x, t)) foldNext foldEnd (events x) i)
        foldNext (events x) (events x).length))).flatten ++
      eHalted (foldFinish (passState (foldInit (d, x, t)) foldNext foldEnd (events x)
        (t - 1 + 1))) := by
  have hout (out : List ℕ) (b : Bool) : eOut (out, b) =
      (out.map fun n => doubled (delimit (encUnary n))).flatten ++ eHalted b := by
    rw [show eOut (out, b) = delimit (encList encUnary out) ++ [b] from rfl, delimit_eq_doubled,
      List.append_assoc]
    exact congrArg (· ++ _) (by induction out <;> simp [encList_cons, *])
  rw [universal, simulate_eq, hout, foldFinish, passState_fold, show min (t - 1 + 1) t = t by omega]
  congr 1
  simp only [encBits_apply, foldEmit_pass, List.map_flatten, List.map_map, List.flatten_flatten]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rfl
  rw [show t - 1 + 1 = t by omega]
  refine congrArg List.flatten (List.map_congr_left fun i hi => ?_)
  cases h : (step d x (run d x i)).2 <;> simp [h, List.mem_range.mp hi]

/-! ### The parts of the fold, within bounds in the length of the state -/

open ComputableInOWithOutput

/-- A round of the countdown. -/
public lemma foldNext_inO : ComputableInOWithOutput foldNext (encProd eSt encBool) eSt
    (fun p => ((encProd eSt encBool p).length + 1) ^ 2)
    fun p => (encProd eSt encBool p).length + 1 := by
  have hs := fst eSt encBool
  have hsim := eSt_toSimState_inO.comp_linear hs
  have hr := eSt_stepsLeft_inO.comp_linear hs
  have hk := eSt_countdown_inO.comp_linear hs
  have hcur := eSt_cur_inO.comp_linear hs
  refine (((snd eSt encBool).ite
      (eSt_mk_inO hsim hr hk (((ComputableInOWithOutput.eq encNat).comp
        (hk.prod (const (encMid := encNat) 1))).ite
        ((of_linear (.of_cons_true (f := (· + 1)) (encIn := encUnary) (encMid := encUnary)
          fun _ => rfl)).comp_linear hcur) hcur))
      (eSt_mk_inO hsim hr (ComputableInOWithOutput.natPred.comp hk) hcur)).of_enc_eq
    (g := foldNext) fun ⟨⟨_, _, _, _⟩, b⟩ => by cases b <;> simp [foldNext, scan]).mono 100
    (fun p => ?_) fun p => ?_
  all_goals
    dsimp only [Function.comp_apply]
    have h1 : (encNat 1).length = 1 := rfl
    have h2 : (encNat p.1.countdown).length ≤ (encProd eSt encBool p).length ∧
        (encProd encNat encNat (p.1.countdown, 1)).length ≤
          2 * (encProd eSt encBool p).length + 2 := by
      enc_len [h1, eSt_apply]
    split_ifs <;> nlinarith

/-- The context of the step at the end of a pass is no longer than the state. -/
lemma length_ctx_le (s : St) :
    (eWCtx ((s.desc, s.cfg), symAt s)).length ≤ (eSt s).length + 1 := by
  have : (eSym (symAt s)).length ≤ s.cur + 1 := by
    unfold symAt
    split_ifs <;> simp
  enc_len [eSt_apply, eSimState_apply] at this ⊢

lemma wTime_le (s : St) : wTime ((s.desc, s.cfg), symAt s) ≤ 9 * ((eSt s).length + 1) ^ 3 := by
  have ht := length_le_length_encList eTape s.cfg.workTapes
  have hd := length_le_length_encList (encProd eKey eAct) s.desc.table
  have hlen : s.cfg.workTapes.length + s.desc.table.length + 1 ≤ (eSt s).length + 1 ∧
      (eDesc s.desc).length ≤ (eSt s).length ∧
      (encNat s.cfg.inputPos).length ≤ (eSt s).length := by
    enc_len [eSt_apply, eSimState_apply, eCfg_apply, eDesc_apply] at ht hd ⊢
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul hlen.1 (Nat.succ_le_succ hlen.2.1))
    (Nat.succ_le_succ (length_ctx_le s))
  have hdig := Nat.pow_le_pow_left (Nat.succ_le_succ hlen.2.2) 2
  unfold wTime
  dsimp only [WCtx.desc, WCtx.cfg] at hprod hdig ⊢
  nlinarith [Nat.pow_le_pow_right (Nat.succ_pos (eSt s).length) (by decide : 2 ≤ 3)]

/-- The step at the end of a pass. -/
public lemma stepAt_inO : ComputableInOWithOutput stepAt eSt (encProd eCfg eSym)
    (fun s => ((eSt s).length + 1) ^ 3) fun s => (eSt s).length + 1 := by
  have hcfg := eSimState_cfg_inO.comp_linear eSt_toSimState_inO
  have hor := (ComputableInDegree.of_finite (encIn := encProd encBool encBool)
    (encMid := encBool) fun b : Bool × Bool => b.1 || !b.2).inO_one.comp_linear
      ((ComputableInOWithOutput.natIsZero.comp_linear (eCfg_inputPos_inO.comp_linear hcfg)).prod
        (ComputableInOWithOutput.natIsZero.comp_linear eSt_countdown_inO))
  have hsym : ComputableInOWithOutput symAt eSt eSym _ _ :=
    (hor.ite (const none) ((ComputableInDegree.optionSome (enc₁ := encUnary)
      (enc := eSym)).inO_one.comp_linear eSt_cur_inO)).of_enc_eq fun s => by
        simp only [symAt, Function.comp_apply]
        split_ifs <;> simp_all
  -- bridge for #862: tidy client of the plain `stepWith_inO`
  have hctx : ComputableInOWithOutput (fun s : St => ((s.desc, s.cfg), symAt s)) eSt eWCtx _ _ :=
    (eSt_toSimState_inO.prod hsym).of_enc_eq fun _ => rfl
  refine (((ComputableInOWithOutput.natIsZero.comp_linear eSt_stepsLeft_inO).ite
    (hcfg.prod (const (encMid := eSym) none)) (stepWith_inO.comp hctx)).of_enc_eq (g := stepAt)
    fun s => by
      simp only [stepAt, Function.comp_apply]
      split_ifs <;> simp_all).mono 100 (fun s => ?_) fun s => ?_
  all_goals
    have := wTime_le s
    have := length_ctx_le s
    generalize (eSt s).length = L at *
    split_ifs <;> linarith [Nat.le_self_pow (by decide : 3 ≠ 0) (L + 1)]

/-- The end of a pass. -/
public lemma foldEnd_inO : ComputableInOWithOutput foldEnd eSt eSt
    (fun s => ((eSt s).length + 1) ^ 3) fun s => (eSt s).length + 1 := by
  have hc := stepAt_inO.fst'
  refine ((eSt_mk_inO (eSimState_mk_inO (eSimState_desc_inO.comp_linear eSt_toSimState_inO) hc)
      (ComputableInOWithOutput.natPred.comp eSt_stepsLeft_inO) (eCfg_inputPos_inO.comp_linear hc)
      (const (encMid := encUnary) 0)).of_enc_eq (g := foldEnd) fun _ => rfl).mono 100
    (fun s => ?_) fun s => ?_
  all_goals nlinarith [eSt_stepsLeft_length_le s,
    Nat.le_self_pow (by decide : 3 ≠ 0) ((eSt s).length + 1),
    Nat.pow_le_pow_right (Nat.succ_pos (eSt s).length) (by decide : 2 ≤ 3)]

/-- What a pass emits. -/
public lemma foldEmit_inO : ComputableInOWithOutput foldEmit eSt encBits
    (fun s => ((eSt s).length + 1) ^ 3) fun s => (eSt s).length + 1 := by
  have ho := stepAt_inO.snd'
  have hdbl := (of_linear (ComputableInDegree.of_transducer doubledT (f := doubled)
    (encIn := encBits) (encMid := encBits) fun w => (doubledT_run w).symm)).comp_linear
    (of_linear (.of_delimit (f := fun n => delimit (encUnary n)) fun _ => rfl))
  refine ((((ComputableInDegree.isSome encUnary).inO_one.comp_linear ho).ite
      (hdbl.comp_linear ((ComputableInDegree.getD (enc₁ := encUnary) (enc := eSym)
        0).inO_one.comp_linear ho)) (const (encMid := encBits) [])).of_enc_eq (g := foldEmit)
    fun s => by cases h : (stepAt s).2 <;> simp [foldEmit, h]).mono 100
    (fun s => ?_) fun s => ?_
  all_goals split_ifs <;> linarith [Nat.le_self_pow (by decide : 3 ≠ 0) ((eSt s).length + 1)]

/-- Whether another pass follows. -/
public lemma foldCont_inO : ComputableInOWithOutput foldCont eSt encBool
    (fun s => ((eSt s).length + 1) ^ 3) fun s => (eSt s).length + 1 :=
  (((ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool)
    fun b : Bool => !b).inO_one.comp_linear
      (ComputableInOWithOutput.natIsZero.comp_linear eSt_stepsLeft_inO)).of_enc_eq
    (g := foldCont) fun s => by simp [foldCont]).mono 1
    (fun s => by linarith [Nat.le_self_pow (by decide : 3 ≠ 0) ((eSt s).length + 1)])
    fun _ => by omega

/-- Whether the simulated machine has halted. -/
public lemma foldFinish_inO : ComputableInOWithOutput foldFinish eSt eHalted
    (fun s => ((eSt s).length + 1) ^ 3) fun s => (eSt s).length + 1 :=
  (((ComputableInDegree.of_finite (encIn := encBool) (encMid := eHalted)
    fun b : Bool => !b).inO_one.comp_linear
      ((ComputableInDegree.isSome encUnary).inO_one.comp_linear
        -- bridge for #862: tidy client of the plain `state_inO`
        (state_inO.comp_linear (eSimState_cfg_inO.comp_linear eSt_toSimState_inO)))).of_enc_eq
    (g := foldFinish) fun s => by
      simp only [foldFinish, Function.comp_apply]
      cases s.cfg.state <;> rfl).mono 1
    (fun s => by linarith [Nat.le_self_pow (by decide : 3 ≠ 0) ((eSt s).length + 1)])
    fun _ => by omega

/-! ### The initial state, without the input -/

/-- The states of the extracting transducer: in the framed description, at a marker or a bit; in
the framed input, at a marker or a bit; in the number of steps. -/
public inductive ExState
  | descMarker | descBit | marker | bit | steps

public instance : Finite ExState :=
  Finite.of_surjective (fun n : Fin 5 => [ExState.descMarker, .descBit, .marker, .bit,
    .steps][n]) fun q => by
      cases q
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]

/-- Copies the framed description, drops the framed input and copies the rest, the number of
steps (`Turing.MultiTapeTM.Universal.extractT_run_delimit`). -/
public def extractT : Transducer Bool ExState where
  q₀ := .descMarker
  step
    | .descMarker, true => (.descBit, [true])
    | .descMarker, false => (.marker, [false])
    | .descBit, b => (.descMarker, [b])
    | .marker, true => (.bit, [])
    | .marker, false => (.steps, [])
    | .bit, _ => (.marker, [])
    | .steps, b => (.steps, [b])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

/-- The extracting transducer copies a framed word and drops the framed word after it. -/
public lemma extractT_run_delimit (w u v : List Bool) :
    extractT.run extractT.q₀ (delimit w ++ (delimit u ++ v)) = delimit w ++ v := by
  let rec h₁ (w v : List Bool) :
      extractT.run .descMarker (delimit w ++ v) = delimit w ++ extractT.run .marker v :=
    match w with | [] => rfl | b :: w => congrArg (true :: b :: ·) (h₁ w v)
  let rec h₂ (w v : List Bool) : extractT.run .marker (delimit w ++ v) = extractT.run .steps v :=
    match w with | [] => rfl | _ :: w => h₂ w v
  let rec h₃ (w : List Bool) : extractT.run .steps w = w :=
    match w with | [] => rfl | b :: w => congrArg (b :: ·) (h₃ w)
  simp only [show extractT.q₀ = .descMarker from rfl, h₁, h₂, h₃]

/-- The initial state, in the space of the description and the number of steps. -/
public lemma foldInit_inO : ComputableInOWithOutput foldInit eIn eSt
    (fun i => (eIn i).length + ((encProd eDesc encNat (i.1, i.2.2)).length + 1) ^ 2)
    fun i => (encProd eDesc encNat (i.1, i.2.2)).length + 1 := by
  have hd := fst eDesc encNat
  refine (((eSt_mk_inO (eSimState_mk_inO hd (init_inO.comp hd)) (snd eDesc encNat)
      (const (encMid := encNat) 1) (const (encMid := encUnary) 0)).comp
      (ComputableInOWithOutput.of_transducer extractT (f := fun i : Desc × List ℕ × ℕ =>
        (i.1, i.2.2)) (encIn := eIn) (encOut := encProd eDesc encNat) fun i =>
          (extractT_run_delimit (eDesc i.1) (encList encUnary i.2.1)
            (encNat i.2.2)).symm)).of_enc_eq
    (g := foldInit) fun _ => rfl).mono 10 (fun i => ?_) fun i => ?_
  all_goals
    have : (eDesc i.1).length ≤ (encProd eDesc encNat (i.1, i.2.2)).length := by enc_len
    dsimp only
    nlinarith

/-! ### The size of the state -/

/-- Along the events of a symbol, the countdown does not go up and the symbol read grows by at
most the symbol. -/
public lemma scan_take_tok (n k cur j : ℕ) :
    (((tok n).take j).foldl scan (k, cur)).1 ≤ k ∧
      (((tok n).take j).foldl scan (k, cur)).2 ≤ cur + n ∧
      ((((tok n).take j).foldl scan (k, cur)).2 = cur ∨ k = 1) := by
  rcases Nat.lt_or_ge n j with h | h
  · rw [List.take_of_length_le (by simp [tok]; omega), scan_tok]
    split_ifs <;> simp_all
  · rw [tok, List.take_append_of_le_length (by simpa using h), List.take_replicate,
      Nat.min_eq_left h, foldl_scan_replicate]
    split_ifs <;> simp_all

/-- **Along the events of the input**, the countdown does not go up and the symbol read stays
within the largest symbol. -/
public lemma scan_take (x : List ℕ) (k cur j : ℕ) :
    (((events x).take j).foldl scan (k, cur)).1 ≤ k ∧
      (((events x).take j).foldl scan (k, cur)).2 ≤ cur + x.foldr max 0 := by
  induction x generalizing k cur j with
  | nil => simp [events]
  | cons n x ih =>
    rw [events, List.map_cons, List.flatten_cons, ← events, List.take_append, List.foldl_append]
    obtain ⟨h₁, h₂, h₃⟩ := scan_take_tok n k cur j
    obtain ⟨h₄, h₅⟩ := ih _ _ (j - (tok n).length)
    refine ⟨h₄.trans h₁, ?_⟩
    rcases h₃ with h₃ | rfl
    · simp only [Prod.mk.eta, List.foldr_cons] at h₅ ⊢
      omega
    · rcases Nat.lt_or_ge j (tok n).length with hj | hj
      · simp [Nat.sub_eq_zero_of_le hj.le,
          h₂.trans (Nat.add_le_add_left (le_max_left _ _) _)]
      · simp [List.take_of_length_le hj, scan_tok, scan_zero]

public lemma simSpace_mono (d : Desc) (x : List ℕ) {j j' : ℕ} (h : j ≤ j') :
    simSpace d x j ≤ simSpace d x j' :=
  Finset.sum_le_sum fun _ _ =>
    Finset.card_le_card (Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ h)))

/-- A bound on the configurations of the simulation within `t` steps, from
`Turing.MultiTapeTM.Universal.length_eCfg_le_space`. -/
@[expose] public def cfgSpace (d : Desc) (x : List ℕ) (t : ℕ) : ℕ :=
  2 * descLen d + 3 + 2 * (encNat (x.length + 1)).length + 1 +
    3 * (2 * descLen d + 5) * 2 * simSpace d x t + d.tapes

/-- A bound on the states of the fold: the description, a configuration, the number of steps and
the position of the input head in binary, and the largest symbol of the input. -/
@[expose] public def stateSpace (d : Desc) (x : List ℕ) (t : ℕ) : ℕ :=
  2 * (2 * descLen d + 1 + cfgSpace d x t) + 1 + (2 * (encNat t).length + 1 +
    (2 * (encNat (x.length + 1)).length + 1 + x.foldr max 0))

/-- **The size of the states** of the fold. -/
public lemma length_eSt_le (d : Desc) (x : List ℕ) (t i j : ℕ) :
    (eSt (streamState (passState (foldInit (d, x, t)) foldNext foldEnd (events x) i) foldNext
      (events x) j)).length ≤ stateSpace d x t := by
  rw [passState_fold, streamState_foldNext]
  have hc : (eCfg (run d x (min i t))).length ≤ cfgSpace d x t :=
    (length_eCfg_le_space d x (min i t)).trans (by
      have := simSpace_mono d x (Nat.min_le_right i t)
      unfold cfgSpace
      gcongr)
  obtain ⟨hk, hcur⟩ := scan_take x (run d x (min i t)).inputPos 0 j
  have hr := length_encNat_mono (Nat.sub_le t i)
  have hk' := length_encNat_mono (hk.trans (inv_iterate d x (min i t)).1.inputPos)
  enc_len [stateSpace, descLen, eSt_apply, eSimState_apply] at *

/-! ### The universal machine -/

/-- The states of the translator, by number. -/
def InState.toFin : InState → Fin 7
  | .descMarker => 0 | .descBit => 1 | .marker => 2 | .bit => 3 | .digitMarker => 4 | .digit => 5
  | .steps => 6

/-- An encoding of the states of the translator. -/
def encInState : InState ↪ List Bool :=
  ⟨fun q => encUnary q.toFin, fun a b h => by
    cases a <;> cases b <;> simp_all [InState.toFin]⟩

/-- The time of the universal machine, simplified. -/
public lemma final_time (c N t L P E : ℕ) (hP : P ≤ L) (hE : E ≤ L) :
    c * (N + (P + 1) ^ 2 + (E + 1) ^ 3 + (t - 1 + 1) * (N + (N + 1) * (9 * (L + 1) ^ 3 + L + 1)))
      ≤ 20 * c * ((t + 1) * (N + 1) ^ 2 * (L + 1) ^ 3) := by
  have hL : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have hN : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by decide) _
  have hP' : (P + 1) ^ 2 ≤ (L + 1) ^ 3 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (Nat.succ_pos L) (by decide))
  have hE' : (E + 1) ^ 3 ≤ (L + 1) ^ 3 := by gcongr
  set Y := (L + 1) ^ 3
  set M := (N + 1) ^ 2
  have hscan : N + (N + 1) * (9 * Y + L + 1) ≤ 11 * (M * Y) := by nlinarith
  have hloop : (t - 1 + 1) * (N + (N + 1) * (9 * Y + L + 1)) ≤ 11 * ((t + 1) * (M * Y)) :=
    Nat.mul_left_comm (t + 1) 11 _ ▸ Nat.mul_le_mul (by omega) hscan
  have hZ : M * Y ≤ (t + 1) * (M * Y) := Nat.le_mul_of_pos_left _ (Nat.succ_pos t)
  rw [Nat.mul_assoc 20, Nat.mul_left_comm 20 c, Nat.mul_assoc (t + 1)]
  exact Nat.mul_le_mul_left c (by nlinarith)

/-- The space of the universal machine, simplified. -/
lemma final_space (c L P E : ℕ) (hP : P ≤ L) (hE : E ≤ L) :
    c * (P + 1 + (E + 1) + 9 * (L + 1) + L + 1) ≤ 12 * c * (L + 1) := by
  rw [Nat.mul_assoc 12, Nat.mul_left_comm 12 c]
  exact Nat.mul_le_mul_left c (by omega)

lemma length_eSt_le' (d : Desc) (x : List ℕ) (t i j : ℕ) :
    (eSt (streamState (passState (foldInit (d, x, t)) foldNext foldEnd (inTr.events (eIn (d, x, t)))
      i) foldNext (inTr.events (eIn (d, x, t))) j)).length ≤ stateSpace d x t := by
  rw [events_eIn]
  exact length_eSt_le d x t i j

private lemma length_eSt_pass_le (d : Desc) (x : List ℕ) (t i : ℕ) :
    (eSt (passState (foldInit (d, x, t)) foldNext foldEnd (inTr.events (eIn (d, x, t)))
      i)).length ≤ stateSpace d x t :=
  length_eSt_le' d x t i 0

/-- **The universal machine, reading its input in place.** The universal function is computable
in space linear in a bound on the states of the simulation (`stateSpace`): the description, a
configuration, the number of steps and the position of the input head in binary, and the largest
symbol of the input. It never copies the input. Each step reads the whole input. -/
public theorem computableInTimeAndSpace_universal_inPlace : ∃ c,
    ComputableInTimeAndSpace universal eIn eOut
      (fun i => c * ((i.2.2 + 1) * ((eIn i).length + 1) ^ 2 * (stateSpace i.1 i.2.1 i.2.2 + 1) ^ 3))
      (fun i => c * (stateSpace i.1 i.2.1 i.2.2 + 1)) := by
  obtain ⟨c, h⟩ := ComputableInTimeAndSpace.multiPassFold_translate inTr (encQ := encInState)
    foldInit_inO foldNext_inO foldEmit_inO foldEnd_inO foldCont_inO foldFinish_inO
    (passes := fun i => i.2.2 - 1) (g := universal) (encOut := eOut)
    (fun ⟨d, x, t⟩ i hi => by
      dsimp only at hi ⊢
      rw [events_eIn, ← events, passState_fold]
      simp only [foldCont, decide_eq_decide]
      omega)
    (fun ⟨d, x, t⟩ => events_eIn d x t ▸ eOut_universal d x t)
    (tMax := fun i => 9 * (stateSpace i.1 i.2.1 i.2.2 + 1) ^ 3)
    (sMax := fun i => 9 * (stateSpace i.1 i.2.1 i.2.2 + 1))
    (lMax := fun i => stateSpace i.1 i.2.1 i.2.2)
    (fun ⟨d, x, t⟩ i _ j _ => by
      have := length_eSt_le' d x t i j
      rw [length_encProd, encBool_apply, List.length_singleton]
      generalize (eSt _).length = a at this ⊢
      nlinarith [Nat.pow_le_pow_right (Nat.succ_pos (stateSpace d x t)) (by decide : 2 ≤ 3)])
    (fun ⟨d, x, t⟩ i _ j _ => by
      have := length_eSt_le' d x t i j
      enc_len at this ⊢)
    (fun ⟨d, x, t⟩ i _ => by
      have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right (length_eSt_le' d x t i
        (inTr.events (eIn (d, x, t))).length) 1) 3
      have h2 := Nat.pow_le_pow_left
        (Nat.add_le_add_right (length_eSt_pass_le d x t (i + 1)) 1) 3
      dsimp only
      omega)
    (fun ⟨d, x, t⟩ i _ => by
      have h1 := length_eSt_le' d x t i (inTr.events (eIn (d, x, t))).length
      have h2 := length_eSt_pass_le d x t (i + 1)
      dsimp only
      omega)
    (fun ⟨d, x, t⟩ i _ j _ => length_eSt_le' d x t i j)
    (fun ⟨d, x, t⟩ => length_eSt_pass_le d x t (t - 1 + 1))
  refine ⟨20 * c, h.mono (fun ⟨d, x, t⟩ => ?_) fun ⟨d, x, t⟩ => ?_⟩ <;> dsimp only
  · exact final_time c _ t _ _ _ (by enc_len [stateSpace, descLen])
      (length_eSt_pass_le d x t (t - 1 + 1))
  · exact (final_space c _ _ _ (by enc_len [stateSpace, descLen])
      (length_eSt_pass_le d x t (t - 1 + 1))).trans (Nat.mul_le_mul_right _ (by omega))

/-- The bound on the states, in the description, the cells visited by the simulation, the
lengths of the input and the number of steps in binary, and the largest symbol of the input. -/
public lemma stateSpace_le (d : Desc) (x : List ℕ) (t : ℕ) :
    stateSpace d x t ≤ 60 * (descLen d + 1) * (simSpace d x t + 1) +
      6 * (encNat (x.length + 1)).length + 2 * (encNat t).length + x.foldr max 0 := by
  have : d.tapes ≤ descLen d := by enc_len [descLen, eDesc_apply]
  simp only [stateSpace, cfgSpace]
  nlinarith

/-- **The space of the universal machine** on the description of a machine: linear in the
description times the space of the machine, plus the logarithms of the length of the input and of
the number of steps, plus the largest symbol of the input. -/
public theorem stateSpace_desc {k : ℕ} {Symbol S : Type} [Fintype S] [Fintype Symbol]
    (eS : S ↪ ℕ) (eY : Symbol ↪ ℕ) (tm : MultiTapeTM k Symbol S) (x : List Symbol) (t : ℕ) :
    stateSpace (desc eS eY tm) (x.map eY) t ≤
      60 * (descLen (desc eS eY tm) + 1) *
          ((MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg x) t).space + 1) +
        6 * (encNat (x.length + 1)).length + 2 * (encNat t).length + (x.map eY).foldr max 0 := by
  simpa [simSpace_desc] using stateSpace_le (desc eS eY tm) (x.map eY) t

end Universal

end Turing.MultiTapeTM
