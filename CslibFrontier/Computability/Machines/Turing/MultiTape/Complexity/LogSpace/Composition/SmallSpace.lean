/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)
-- vendored: `spaceUsed` is the space of a run path since cslib #1133 and #1122; `try` steps
-- that the unused-tactic linter flags are dropped
-- vendored: this is `Universal/Compose.lean` of that branch, moved out of `Universal` at the branch
-- author's request (#2179) so that composition depends on the universal machine; `eBit` is in
-- `Universal/Bit.lean` and two halting lemmas are in `HaltsAt.lean`
-- vendored: `computableInTimeAndSpace_compose` returns plain `ComputableInTimeAndSpace` (#862)
-- vendored: `ComposePair`, `Ctl`, and `CSt` migrated from nested pairs to `structure`s reusing
-- `Universal.SimState` with `enc_structure`, encoded words unchanged (#4385)
-- vendored: `stepCount_inO` generalized over the state type and encoding and exported for reuse

public import CslibFrontier.Computability.Machines.Turing.MultiTape.HaltsAt
public import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InPlace
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Foundations.Data.List.Countdown
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Tactic.EncLen

/-!
# Composition within small space

If `f` and `g` are computable within space `sf` and `sg`, then `g ∘ f` is computable within space
`O(sf a + sg (f a) + log |a| + log |f a|)`, without ever writing down `f a`: a multi-pass fold over
the input simulates the machine of `g` on descriptions, and whenever it needs the symbol of `f a`
under the input head of `g`, it simulates the machine of `f` from the start, reading `a` in place
and counting down its emitted symbols to the one needed.

## Main results

* `Turing.MultiTapeTM.ComputableInTimeAndSpace.comp_space`: composition within small space.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.comp_logSpace`: logarithmic space is closed under
  composition.
* `Turing.MultiTapeTM.Universal.computableInTimeAndSpace_compose`: the composition, on descriptions,
  as a multi-pass fold.
-/

namespace Turing.MultiTapeTM

open Cslib.ForMathlib.List (foldl_countdown)

/-! ### Halting and space -/

section Halting

variable {k : ℕ} {State Symbol : Type*} {tm : MultiTapeTM k Symbol State}

/-- The machine starts in a state, so it halts at a positive time. -/
public lemma haltsAt_pos {input : List Symbol} {h : ℕ} (hh : tm.HaltsAt (tm.initCfg input) h) :
    0 < h :=
  Nat.pos_of_ne_zero fun h0 => by
    simpa [h0, runFrom, MultiTapeNTM.initCfg, Cfg.Halted] using hh.halted

/-- A space bound bounds the space of every run. -/
public lemma RunsInSpace.space_le {input : List Symbol} {s : ℕ}
    (h : tm.RunsInSpace input s) (t : ℕ) :
    (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).space ≤ s :=
  (computationPath_space_eq_space
    ⟨⟨t, fun i => tm.runFrom (tm.initCfg input) i, fun i => by simp [step_iff, runFrom_succ]⟩,
      rfl⟩).symm ▸ h _

end Halting

namespace Universal

/-! ### Reading bits in place -/

/-- The translator whose events are the bits. -/
@[expose] public def bitTr : Translator Unit Bool := ⟨(), fun _ b => ((), some b)⟩

lemma bitTr_run (q : Unit) (w : List Bool) : bitTr.run q w = ((), w) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    simp only [Translator.run]
    rw [ih]
    rfl

public lemma bitTr_events (w : List Bool) : bitTr.events w = w := by
  simp [Translator.events, bitTr_run]

/-- A round of the countdown over bits: the countdown goes down, and at `1` the bit is read. -/
@[expose] public def bitScan (p : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  (p.1 - 1, if p.1 = 1 then eBit b else p.2)

/-- **The countdown over bits finds the symbol under the input head.** -/
public lemma inputSymbol_bitScan (w : List Bool) (p : ℕ) :
    inputSymbol (w.map eBit) p =
      if p = 0 ∨ (w.foldl bitScan (p, 0)).1 ≠ 0 then none else some (w.foldl bitScan (p, 0)).2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [inputSymbol]
  rw [show w.foldl bitScan (p, 0) = _ from foldl_countdown eBit w p 0 false]
  rcases Nat.lt_or_ge (p - 1) w.length with h | h <;>
    simp [inputSymbol, hp, hp.ne', List.head?_drop, h,
      show p - w.length = 0 ↔ p ≤ w.length by omega,
      show p ≤ w.length ↔ p - 1 < w.length by omega]

/-- Along the bits, the countdown does not go up and the bit read is a bit. -/
public lemma bitScan_le (l : List Bool) (k cur : ℕ) (hcur : cur ≤ 1) :
    (l.foldl bitScan (k, cur)).1 ≤ k ∧ (l.foldl bitScan (k, cur)).2 ≤ 1 := by
  induction l generalizing k cur with
  | nil => exact ⟨le_rfl, hcur⟩
  | cons b l ih =>
    have := ih (k - 1) (if k = 1 then eBit b else cur)
      (by cases b <;> split_ifs <;> first | decide | exact hcur)
    exact ⟨this.1.trans (Nat.sub_le _ _), this.2⟩

/-! ### Counting down emitted symbols -/

/-- A round of the countdown over emitted symbols: nothing, or the events of a symbol. -/
@[expose] public def emitScan (p : ℕ × ℕ) (o : Option ℕ) : ℕ × ℕ :=
  o.elim p fun n => (tok n).foldl scan p

public lemma emitScan_some (p : ℕ × ℕ) (n : ℕ) :
    emitScan p (some n) = (p.1 - 1, if p.1 = 1 then p.2 + n else p.2) :=
  scan_tok p.1 p.2 n

/-- The countdown over emitted symbols is the countdown over their events. -/
public lemma foldl_emitScan (l : List (Option ℕ)) (p : ℕ × ℕ) :
    l.foldl emitScan p = (events (l.map Option.toList).flatten).foldl scan p := by
  induction l generalizing p with
  | nil => rfl
  | cons o l ih => cases o <;> simp [emitScan, ih, events]

/-- Along symbols that are bits, the countdown does not go up and the symbol read is a bit. -/
public lemma emitScan_le (l : List (Option ℕ)) (hl : ∀ o ∈ l, o.getD 0 ≤ 1) (k cur : ℕ)
    (hcur : cur ≤ 1) (hk : 1 ≤ k → cur = 0) :
    (l.foldl emitScan (k, cur)).1 ≤ k ∧ (l.foldl emitScan (k, cur)).2 ≤ 1 := by
  induction l generalizing k cur with
  | nil => exact ⟨le_rfl, hcur⟩
  | cons o l ih =>
    cases o with
    | none => exact ih (fun o ho => hl o (List.mem_cons_of_mem _ ho)) k cur hcur hk
    | some n =>
      have hn : n ≤ 1 := hl (some n) List.mem_cons_self
      have := ih (fun o ho => hl o (List.mem_cons_of_mem _ ho)) (k - 1)
        (if k = 1 then cur + n else cur) (by split_ifs <;> omega) (by split_ifs <;> omega)
      simpa [emitScan_some] using And.intro (this.1.trans (Nat.sub_le _ _)) this.2

/-! ### The control of the composition -/

/-- The pair of simulated machine states (outer machine `g` and inner machine `f`) carried by the
composition control state. -/
@[ext]
public structure ComposePair where
  /-- The description and configuration of the outer machine `g`. -/
  outer : SimState
  /-- The description and configuration of the inner machine `f`. -/
  inner : SimState

/-- The encoding of `ComposePair`: framed outer `SimState` followed by inner `SimState`. -/
public enc_structure eComposePair : ComposePair where
  outer : eSimState,
  inner : eSimState

/-- The control state: the descriptions and configurations of the outer machine `g` and inner
machine `f` (`ComposePair`), and the countdown over symbols emitted by `f` to the input head of
`g`. -/
@[ext]
public structure Ctl extends ComposePair where
  /-- The countdown over symbols emitted by `f` to the input head of `g`. -/
  countdown : ℕ
  /-- The unary symbol accumulated so far from `f`'s emissions. -/
  cur : ℕ

/-- The encoding of control states: framed `ComposePair`, framed binary countdown, and unary
symbol read so far. -/
public enc_structure eCtl : Ctl where
  toComposePair : eComposePair,
  countdown : encNat,
  cur : encUnary

/-- The symbol under the input head of `g`, once `f` has halted. -/
@[expose] public def gSym (c : Ctl) : Option ℕ :=
  if c.outer.cfg.inputPos = 0 ∨ c.countdown ≠ 0 then none else some c.cur

/-- A step of the composition, with `sym` under the input head of `f`: a step of `f`, counting
down its emitted symbol, or, once `f` has halted, a step of `g`, restarting `f`. -/
@[expose] public def cstep (c : Ctl) (sym : Option ℕ) : Ctl :=
  if c.inner.cfg.state.isNone then
    let (cg', _) := stepWith c.outer.desc c.outer.cfg (gSym c)
    { outer := ⟨c.outer.desc, cg'⟩
      inner := ⟨c.inner.desc, init c.inner.desc⟩
      countdown := cg'.inputPos
      cur := 0 }
  else
    let (cf', emitted) := stepWith c.inner.desc c.inner.cfg sym
    let count' := emitScan (c.countdown, c.cur) emitted
    { outer := c.outer
      inner := ⟨c.inner.desc, cf'⟩
      countdown := count'.1
      cur := count'.2 }

/-- A bit as a symbol, decoded. -/
@[expose] public def decodeBit (o : Option ℕ) : List Bool := o.elim [] fun n => [decide (n ≠ 0)]

/-- What a step of the composition emits: the bit emitted by `g`, if any. -/
@[expose] public def gEmit (c : Ctl) : List Bool :=
  if c.inner.cfg.state.isNone then decodeBit (stepWith c.outer.desc c.outer.cfg (gSym c)).2 else []

/-- The initial control state. -/
@[expose] public def ctl₀ (dg df : Desc) : Ctl :=
  { outer := ⟨dg, init dg⟩, inner := ⟨df, init df⟩, countdown := 1, cur := 0 }

section Semantics

variable (dg df : Desc) (x y : List ℕ) (uf : ℕ)

/-- The countdown over the symbols that `f` emits in its first `r` steps. -/
@[expose] public def emitCount (p r : ℕ) : ℕ × ℕ :=
  ((List.range r).map fun j => (step df x (run df x j)).2).foldl emitScan (p, 0)

/-- Once `f` has halted, the countdown has found the symbol of its output under the input head
of `g`. -/
lemma gSym_halted
    (hy : ((List.range uf).map fun j => (step df x (run df x j)).2.toList).flatten = y)
    (cg cf : SCfg) :
    gSym { outer := ⟨dg, cg⟩, inner := ⟨df, cf⟩,
           countdown := (emitCount df x cg.inputPos uf).1,
           cur := (emitCount df x cg.inputPos uf).2 } = inputSymbol y cg.inputPos := by
  rw [inputSymbol_scan, gSym, emitCount, foldl_emitScan, List.map_map]
  simp only [Function.comp_def, hy]
  rfl

/-- **The composition after `q` steps of `g` and `r ≤ uf` steps of `f`**, where `f` halts after
`uf` steps with the output `y`. -/
public theorem iterate_cstep (hhalt : ∀ r, (run df x r).state = none ↔ uf ≤ r)
    (hy : ((List.range uf).map fun j => (step df x (run df x j)).2.toList).flatten = y) (q r : ℕ)
    (hr : r ≤ uf) : (fun c => cstep c (inputSymbol x c.inner.cfg.inputPos))^[q * (uf + 1) + r]
      (ctl₀ dg df) =
        { outer := ⟨dg, run dg y q⟩
          inner := ⟨df, run df x r⟩
          countdown := (emitCount df x (run dg y q).inputPos r).1
          cur := (emitCount df x (run dg y q).inputPos r).2 } := by
  set G := fun c : Ctl => cstep c (inputSymbol x c.inner.cfg.inputPos)
  let target (q r : ℕ) : Ctl :=
    let ec := emitCount df x (run dg y q).inputPos r
    { outer := ⟨dg, run dg y q⟩, inner := ⟨df, run df x r⟩, countdown := ec.1, cur := ec.2 }
  have hinner (q : ℕ) (h₀ : G^[q * (uf + 1)] (ctl₀ dg df) = target q 0) :
      ∀ r ≤ uf, G^[q * (uf + 1) + r] (ctl₀ dg df) = target q r := fun r hr => by
    induction r with
    | zero => exact h₀
    | succ r ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (by omega)]
      have hnh : (run df x r).state ≠ none := mt (hhalt r).mp (by omega)
      simp [G, target, cstep, hnh, ← step_eq_stepWith, run_succ, emitCount, List.range_succ]
  induction q generalizing r with
  | zero => exact hinner 0 (by simp [target, ctl₀, emitCount, run, init]) r hr
  | succ q ih =>
    refine hinner (q + 1) ?_ r hr
    rw [show (q + 1) * (uf + 1) = q * (uf + 1) + uf + 1 by ring, Function.iterate_succ_apply',
      ih uf le_rfl]
    have hh : (run df x uf).state = none := (hhalt uf).mpr le_rfl
    simp only [G, target, cstep, Option.isNone_iff_eq_none, hh, ↓reduceIte,
      gSym_halted dg df x y uf hy, ← step_eq_stepWith, run_succ]
    rfl

/-- What the composition emits after `q` steps of `g` and `r ≤ uf` steps of `f`: the bit `g`
emits, once `f` has halted. -/
public theorem gEmit_iterate (hhalt : ∀ r, (run df x r).state = none ↔ uf ≤ r)
    (hy : ((List.range uf).map fun j => (step df x (run df x j)).2.toList).flatten = y) (q r : ℕ)
    (hr : r ≤ uf) :
    gEmit ((fun c => cstep c (inputSymbol x c.inner.cfg.inputPos))^[q * (uf + 1) + r]
        (ctl₀ dg df)) =
      if r = uf then decodeBit (step dg y (run dg y q)).2 else [] := by
  rw [iterate_cstep dg df x y uf hhalt hy q r hr, gEmit]
  have hh : (run df x r).state.isNone = true ↔ r = uf := by
    rw [Option.isNone_iff_eq_none, hhalt]
    omega
  by_cases h : r = uf
  · subst h
    simp only [hh, ↓reduceIte, gSym_halted dg df x y r hy, ← step_eq_stepWith]
  · simp only [hh, h, ↓reduceIte]

/-- **The output of the composition** after `ug` steps of `g`: the bits `g` emits. -/
public theorem flatten_gEmit (hhalt : ∀ r, (run df x r).state = none ↔ uf ≤ r)
    (hy : ((List.range uf).map fun j => (step df x (run df x j)).2.toList).flatten = y) (ug : ℕ) :
    ((List.range (ug * (uf + 1))).map fun i =>
      gEmit ((fun c => cstep c (inputSymbol x c.inner.cfg.inputPos))^[i] (ctl₀ dg df))).flatten =
      (simulate dg y ug).1.map (fun n => decide (n ≠ 0)) := by
  rw [simulate_eq, List.map_flatten, List.map_map]
  induction ug with
  | zero => simp
  | succ ug ih =>
    rw [show (ug + 1) * (uf + 1) = ug * (uf + 1) + (uf + 1) by ring, List.range_add,
      List.map_append, List.flatten_append, ih, List.range_succ (n := ug), List.map_append,
      List.flatten_append, List.map_map, List.range_succ, List.map_append, List.flatten_append]
    congr 1
    have hz : ((List.range uf).map fun r => gEmit ((fun c => cstep c
        (inputSymbol x c.inner.cfg.inputPos))^[ug * (uf + 1) + r] (ctl₀ dg df))).flatten = [] :=
      List.flatten_eq_nil_iff.mpr fun l hl => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
        rw [gEmit_iterate dg df x y uf hhalt hy ug r (List.mem_range.mp hr).le]
        simp [(List.mem_range.mp hr).ne]
    simp only [Function.comp_def, hz, List.nil_append, List.map_singleton,
      List.flatten_singleton, gEmit_iterate dg df x y uf hhalt hy ug uf le_rfl, ↓reduceIte,
      decodeBit]
    cases (step dg y (run dg y ug)).2 <;> rfl

end Semantics

/-! ### The fold -/

/-- The state of the fold: the composition control state, and the countdown over the input of
`f`. -/
@[ext]
public structure CSt where
  /-- The composition control state. -/
  ctl : Ctl
  /-- The countdown over the input bits of `f`. -/
  countdown : ℕ
  /-- The unary symbol accumulated so far from the input of `f`. -/
  cur : ℕ

/-- The encoding of states of the fold: framed control state, framed binary countdown over the
input of `f`, and unary symbol read so far. -/
public enc_structure eCSt : CSt where
  ctl : eCtl,
  countdown : encNat,
  cur : encUnary

/-- A round: one bit of the countdown. -/
@[expose] public def cNext (p : CSt × Bool) : CSt :=
  let sc := bitScan (p.1.countdown, p.1.cur) p.2
  { p.1 with countdown := sc.1, cur := sc.2 }

/-- The symbol under the input head of `f`, at the end of a pass. -/
@[expose] public def xSym (s : CSt) : Option ℕ :=
  if s.ctl.inner.cfg.inputPos = 0 ∨ s.countdown ≠ 0 then none else some s.cur

/-- The end of a pass: a step of the composition, and the countdown reset to the new input head
of `f`. -/
@[expose] public def cEnd (s : CSt) : CSt :=
  let ctl' := cstep s.ctl (xSym s)
  { ctl := ctl', countdown := ctl'.inner.cfg.inputPos, cur := 0 }

/-- The initial state. -/
@[expose] public def cInit (dg df : Desc) : CSt :=
  { ctl := ctl₀ dg df, countdown := 1, cur := 0 }

lemma streamState_cNext (s : CSt) (l : List Bool) (j : ℕ) :
    streamState s cNext l j =
      { s with
        countdown := ((l.take j).foldl bitScan (s.countdown, s.cur)).1
        cur := ((l.take j).foldl bitScan (s.countdown, s.cur)).2 } :=
  List.foldl_hom (fun a : ℕ × ℕ => CSt.mk s.ctl a.1 a.2)
    (g₁ := bitScan) (g₂ := fun s b => cNext (s, b)) (l := l.take j) (init := (s.countdown, s.cur))
    (fun _ _ => rfl)

/-- **The passes** are the steps of the composition. -/
public theorem passState_cInit (dg df : Desc) (w : List Bool) (i : ℕ) :
    passState (cInit dg df) cNext cEnd w i =
      { ctl := (fun c => cstep c (inputSymbol (w.map eBit) c.inner.cfg.inputPos))^[i] (ctl₀ dg df)
        countdown := ((fun c => cstep c (inputSymbol (w.map eBit) c.inner.cfg.inputPos))^[i]
          (ctl₀ dg df)).inner.cfg.inputPos
        cur := 0 } := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [passState, ih, streamState_cNext, List.take_length, cEnd, Function.iterate_succ_apply']
    set c := (fun c => cstep c (inputSymbol (w.map eBit) c.inner.cfg.inputPos))^[i] (ctl₀ dg df)
    dsimp only
    rw [show xSym ⟨c, (w.foldl bitScan (c.inner.cfg.inputPos, 0)).1,
        (w.foldl bitScan (c.inner.cfg.inputPos, 0)).2⟩ =
        inputSymbol (w.map eBit) c.inner.cfg.inputPos from
      (inputSymbol_bitScan w c.inner.cfg.inputPos).symm]

/-! ### The parts of the fold, within bounds in the length of the state -/

open ComputableInOWithOutput

private lemma le_cube (n : ℕ) : n + 1 ≤ (n + 1) ^ 3 ∧ (n + 1) ^ 2 ≤ (n + 1) ^ 3 :=
  ⟨Nat.le_self_pow (by decide) _, Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)⟩

private lemma eCSt_outer_inO : ComputableInOWithOutput (fun s : CSt => s.ctl.outer) eCSt eSimState
    (fun s => (eCSt s).length) fun s => (eCSt s).length :=
  eComposePair_outer_inO.comp_linear (eCtl_toComposePair_inO.comp_linear eCSt_ctl_inO)

private lemma eCSt_inner_inO : ComputableInOWithOutput (fun s : CSt => s.ctl.inner) eCSt eSimState
    (fun s => (eCSt s).length) fun s => (eCSt s).length :=
  eComposePair_inner_inO.comp_linear (eCtl_toComposePair_inO.comp_linear eCSt_ctl_inO)

/-- Whether a configuration computed within bounds has halted. -/
lemma halted_inO {α : Type} {enc : α ↪ List Bool} {c : α → SCfg} {T S : α → ℕ}
    (h : ComputableInOWithOutput c enc eCfg T S) :
    ComputableInOWithOutput (fun a => (c a).state.isNone) enc encBool T S :=
  ((ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool)
    fun b : Bool => !b).inO_one.comp_linear
      ((ComputableInDegree.isSome encUnary).inO_one.comp_linear
        -- bridge for #862: tidy client of the plain `state_inO`
        (state_inO.comp_linear h))).of_enc_eq fun a => by
        simp only [Function.comp_apply]
        cases (c a).state <;> rfl

/-- The symbol under a countdown, from the input position and the countdown. -/
lemma countSym_inO {α : Type} {enc : α ↪ List Bool} {p k cur : α → ℕ} {T S : α → ℕ}
    (hp : ComputableInOWithOutput p enc encNat T S) (hk : ComputableInOWithOutput k enc encNat T S)
    (hcur : ComputableInOWithOutput cur enc encUnary T S) :
    ComputableInOWithOutput (fun a => if p a = 0 ∨ k a ≠ 0 then none else some (cur a)) enc eSym
      (fun a => T a + (enc a).length) fun a => S a + (enc a).length := by
  have hor := (ComputableInDegree.of_finite (encIn := encProd encBool encBool)
    (encMid := encBool) fun b : Bool × Bool => b.1 || !b.2).inO_one.comp_linear
      ((ComputableInOWithOutput.natIsZero.comp_linear hp).prod
        (ComputableInOWithOutput.natIsZero.comp_linear hk))
  refine (((hor.ite (const none) ((ComputableInDegree.optionSome (enc₁ := encUnary)
    (enc := eSym)).inO_one.comp_linear hcur)).of_enc_eq fun a => by
      simp only [Function.comp_apply]
      by_cases h1 : p a = 0 <;> by_cases h2 : k a = 0 <;> simp [h1, h2])).mono 4
    (fun a => ?_) fun a => ?_
  all_goals
    simp only [Function.comp_apply]
    split_ifs <;> omega

/-- The time of a step, in the length of its context. -/
public lemma wTime_le' (c : WCtx) : wTime c ≤ 2 * ((eWCtx c).length + 1) ^ 3 := by
  have ht := length_le_length_encList eTape c.cfg.workTapes
  have hd := length_le_length_encList (encProd eKey eAct) c.desc.table
  have hl : c.cfg.workTapes.length + c.desc.table.length + 1 ≤ (eWCtx c).length + 1 ∧
      (eDesc c.desc).length ≤ (eWCtx c).length ∧
      (encNat c.cfg.inputPos).length ≤ (eWCtx c).length := by
    enc_len [WCtx.desc, WCtx.cfg, eCfg_apply, eDesc_apply] at ht hd ⊢
  have hprod := Nat.mul_le_mul_right ((eWCtx c).length + 1)
    (Nat.mul_le_mul hl.1 (Nat.succ_le_succ hl.2.1))
  have hdig : ((encNat c.cfg.inputPos).length + 1) ^ 2 ≤ ((eWCtx c).length + 1) ^ 3 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (le_cube _).2
  unfold wTime
  nlinarith

/-- A step of a machine whose description and configuration are read off the state of the fold,
with the symbol found by a countdown `(k, cur)` that is also read off the state. The bounds hold
when the description, configuration and current symbol together fit in the state. -/
public lemma stepCount_inO {σ : Type} {enc : σ ↪ List Bool} {sim : σ → SimState} {k cur : σ → ℕ}
    (hsim : ComputableInOWithOutput sim enc eSimState (fun s => (enc s).length)
      fun s => (enc s).length)
    (hk : ComputableInOWithOutput k enc encNat (fun s => (enc s).length) fun s => (enc s).length)
    (hcur : ComputableInOWithOutput cur enc encUnary (fun s => (enc s).length)
      fun s => (enc s).length)
    (hlen : ∀ s, 2 * (eSimState (sim s)).length + cur s + 1 ≤ (enc s).length) :
    ComputableInOWithOutput
      (fun s => stepWith (sim s).desc (sim s).cfg
        (if (sim s).cfg.inputPos = 0 ∨ k s ≠ 0 then none else some (cur s)))
      enc (encProd eCfg eSym) (fun s => ((enc s).length + 1) ^ 3)
      fun s => (enc s).length + 1 := by
  have hsym := countSym_inO
    (eCfg_inputPos_inO.comp_linear (eSimState_cfg_inO.comp_linear hsim)) hk hcur
  -- bridge for #862: tidy client of the plain `stepWith_inO`
  have hctx : ComputableInOWithOutput (fun s : σ => (((sim s).desc, (sim s).cfg),
      if (sim s).cfg.inputPos = 0 ∨ k s ≠ 0 then none else some (cur s))) enc eWCtx _ _ :=
    (hsim.prod hsym).of_enc_eq fun _ => rfl
  refine (stepWith_inO.comp hctx).mono 100 (fun s => ?_) fun s => ?_
  all_goals
    set sym := if (sim s).cfg.inputPos = 0 ∨ k s ≠ 0 then none else some (cur s)
    have hctx : (eWCtx (((sim s).desc, (sim s).cfg), sym)).length ≤ (enc s).length + 1 := by
      have hsym : (eSym sym).length ≤ cur s + 1 := by
        dsimp only [sym]
        split_ifs <;> simp
      have := hlen s
      enc_len [eSimState_apply] at hsym this ⊢
    have hcube : ((eWCtx (((sim s).desc, (sim s).cfg), sym)).length + 1) ^ 3 ≤
        8 * ((enc s).length + 1) ^ 3 := by
      calc _ ≤ (2 * ((enc s).length + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = _ := by ring
    linarith [wTime_le' (((sim s).desc, (sim s).cfg), sym), (le_cube (enc s).length).1]

/-- A step of `g`, with the symbol found by the countdown. -/
public lemma stepG_inO :
    ComputableInOWithOutput (fun s : CSt => stepWith s.ctl.outer.desc s.ctl.outer.cfg (gSym s.ctl))
    eCSt (encProd eCfg eSym) (fun s => ((eCSt s).length + 1) ^ 3) fun s => (eCSt s).length + 1 :=
  stepCount_inO eCSt_outer_inO
    (eCtl_countdown_inO.comp_linear eCSt_ctl_inO) (eCtl_cur_inO.comp_linear eCSt_ctl_inO)
    fun _ => by enc_len [eCSt_apply, eCtl_apply, eComposePair_apply]

/-- A step of `f`, with the symbol found by the countdown over the input. -/
public lemma stepF_inO :
    ComputableInOWithOutput (fun s : CSt => stepWith s.ctl.inner.desc s.ctl.inner.cfg (xSym s))
    eCSt (encProd eCfg eSym) (fun s => ((eCSt s).length + 1) ^ 3) fun s => (eCSt s).length + 1 :=
  stepCount_inO eCSt_inner_inO
    eCSt_countdown_inO eCSt_cur_inO fun _ => by
      enc_len [eCSt_apply, eCtl_apply, eComposePair_apply]

/-- The `g` branch of a step of the composition: a step of `g`, restarting `f`. -/
lemma gBranch_inO : ComputableInOWithOutput (fun s : CSt =>
    ({ outer := ⟨s.ctl.outer.desc, (stepWith s.ctl.outer.desc s.ctl.outer.cfg (gSym s.ctl)).1⟩
       inner := ⟨s.ctl.inner.desc, init s.ctl.inner.desc⟩
       countdown := (stepWith s.ctl.outer.desc s.ctl.outer.cfg (gSym s.ctl)).1.inputPos
       cur := 0 } : Ctl)) eCSt eCtl
    (fun s => ((eCSt s).length + 1) ^ 3) fun s => (eCSt s).length + 1 := by
  have hdg := eSimState_desc_inO.comp_linear eCSt_outer_inO
  have hdf := eSimState_desc_inO.comp_linear eCSt_inner_inO
  have hcg := stepG_inO.fst'
  refine (eCtl_mk_inO
    (eComposePair_mk_inO (eSimState_mk_inO hdg hcg) (eSimState_mk_inO hdf (init_inO.comp hdf)))
    (eCfg_inputPos_inO.comp_linear hcg) (const (encMid := encUnary) 0)).mono 100
    (fun s => ?_) fun s => ?_
  all_goals
    dsimp only [Function.comp_apply]
    have hd : (eDesc s.ctl.inner.desc).length ≤ (eCSt s).length := by
      enc_len [eCSt_apply, eCtl_apply, eComposePair_apply, eSimState_apply]
    nlinarith [le_cube (eCSt s).length]

lemma emitScan_eq (p : ℕ × ℕ) (o : Option ℕ) : emitScan p o =
    if o.isSome then (p.1 - 1, if p.1 = 1 then p.2 + o.getD 0 else p.2) else p := by
  cases o
  · rfl
  · simp [emitScan_some]

/-- The `f` branch of a step of the composition: a step of `f`, counting down its emitted
symbol. -/
lemma fBranch_inO : ComputableInOWithOutput (fun s : CSt =>
    let (cf', emitted) := stepWith s.ctl.inner.desc s.ctl.inner.cfg (xSym s)
    let count' := emitScan (s.ctl.countdown, s.ctl.cur) emitted
    ({ outer := s.ctl.outer
       inner := ⟨s.ctl.inner.desc, cf'⟩
       countdown := count'.1
       cur := count'.2 } : Ctl)) eCSt eCtl
    (fun s => ((eCSt s).length + 1) ^ 3) fun s => (eCSt s).length + 1 := by
  have ho := stepF_inO.snd'
  have hk := eCtl_countdown_inO.comp_linear eCSt_ctl_inO
  have hcur := eCtl_cur_inO.comp_linear eCSt_ctl_inO
  have hk1 := (ComputableInOWithOutput.eq encNat).comp (hk.prod (const (encMid := encNat) 1))
  have hsum := ComputableInOWithOutput.append (g := fun s : CSt => s.ctl.cur +
    (stepWith s.ctl.inner.desc s.ctl.inner.cfg (xSym s)).2.getD 0) (encOut := encUnary) hcur
    ((ComputableInDegree.getD (enc₁ := encUnary) (enc := eSym) 0).inO_one.comp_linear ho)
    fun _ => by simp
  have hpair := eComposePair_mk_inO eCSt_outer_inO
    (eSimState_mk_inO (eSimState_desc_inO.comp_linear eCSt_inner_inO) stepF_inO.fst')
  refine ((((ComputableInDegree.isSome encUnary).inO_one.comp_linear ho).ite
    (eCtl_mk_inO hpair (ComputableInOWithOutput.natPred.comp hk) (hk1.ite hsum hcur))
    (eCtl_mk_inO hpair hk hcur)).of_enc_eq fun s => by
      simp only [Function.comp_apply, emitScan_eq]
      by_cases h1 : (stepWith s.ctl.inner.desc s.ctl.inner.cfg (xSym s)).2.isSome = true <;>
        by_cases h2 : s.ctl.countdown = 1 <;> simp [h1, h2]).mono 100 (fun s => ?_) fun s => ?_
  all_goals
    dsimp only [Function.comp_apply]
    have h1 : (encNat 1).length = 1 := rfl
    have h2 : (encNat s.ctl.countdown).length ≤ (eCSt s).length ∧
        (encProd encNat encNat (s.ctl.countdown, 1)).length ≤ 2 * (eCSt s).length + 2 := by
      enc_len [h1, eCSt_apply, eCtl_apply]
    split_ifs <;> nlinarith [le_cube (eCSt s).length]

/-- A step of the composition at the end of a pass. -/
lemma cstep_inO : ComputableInOWithOutput (fun s : CSt => cstep s.ctl (xSym s)) eCSt eCtl
    (fun s => ((eCSt s).length + 1) ^ 3) fun s => (eCSt s).length + 1 := by
  refine (((halted_inO (eSimState_cfg_inO.comp_linear eCSt_inner_inO)).ite gBranch_inO
    fBranch_inO).of_enc_eq (g := fun s : CSt => cstep s.ctl (xSym s)) fun _ => rfl).mono 3
    (fun s => ?_) fun s => ?_
  all_goals split_ifs <;> linarith [(le_cube (eCSt s).length).1]

/-- **The end of a pass.** -/
public lemma cEnd_inO : ComputableInOWithOutput cEnd eCSt eCSt
    (fun s => ((eCSt s).length + 1) ^ 3) fun s => (eCSt s).length + 1 :=
  (eCSt_mk_inO cstep_inO
    (eCfg_inputPos_inO.comp_linear (eSimState_cfg_inO.comp_linear
      (eComposePair_inner_inO.comp_linear (eCtl_toComposePair_inO.comp_linear cstep_inO))))
    (const (encMid := encUnary) 0)).mono 3
    (fun s => by linarith [(le_cube (eCSt s).length).1]) fun _ => by omega

/-- **What a pass emits.** -/
public lemma cEmit_inO : ComputableInOWithOutput (fun s : CSt => gEmit s.ctl) eCSt encBits
    (fun s => ((eCSt s).length + 1) ^ 3) fun s => (eCSt s).length + 1 := by
  have ho := stepG_inO.snd'
  have hz : ComputableInOWithOutput (fun n => decide (n ≠ 0)) encUnary encBool
      (fun n => (encUnary n).length) fun n => (encUnary n).length :=
    ((ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool)
      fun b : Bool => !b).inO_one.comp_linear
        (of_linear (.of_isEmpty (f := fun n => decide (n = 0))
        fun n => by cases n <;> simp))).of_enc_eq fun n => by simp
  have hb := (hz.comp_linear ((ComputableInDegree.getD (enc₁ := encUnary)
      (enc := eSym) 0).inO_one.comp_linear ho)).of_enc_eq (encOut := encBits)
    (g := fun s : CSt => [decide ((stepWith s.ctl.outer.desc s.ctl.outer.cfg
      (gSym s.ctl)).2.getD 0 ≠ 0)]) fun _ => rfl
  refine (((halted_inO (eSimState_cfg_inO.comp_linear eCSt_inner_inO)).ite
    (((ComputableInDegree.isSome encUnary).inO_one.comp_linear ho).ite hb (const []))
    (const [])).of_enc_eq fun s => by
      clear ho hz hb
      simp only [gEmit, decodeBit, Function.comp_apply]
      by_cases h1 : s.ctl.inner.cfg.state.isNone = true
      · simp only [h1, ↓reduceIte]
        have ho : ∀ o : Option ℕ, o.elim [] (fun n => [decide (n ≠ 0)]) =
            if o.isSome = true then [decide (o.getD 0 ≠ 0)] else [] := fun o => by cases o <;> rfl
        exact congrArg encBits (ho _)
      · simp [h1]).mono 100 (fun s => ?_) fun s => ?_
  all_goals split_ifs <;> linarith [(le_cube (eCSt s).length).1]

/-- Whether another pass follows: `g` has not halted. -/
public lemma cCont_inO :
    ComputableInOWithOutput (fun s : CSt => s.ctl.outer.cfg.state.isSome) eCSt encBool
    (fun s => ((eCSt s).length + 1) ^ 3) fun s => (eCSt s).length + 1 :=
  ((ComputableInDegree.isSome encUnary).inO_one.comp_linear
    -- bridge for #862: tidy client of the plain `state_inO`
    (state_inO.comp_linear (eSimState_cfg_inO.comp_linear eCSt_outer_inO))).mono 1
    (fun s => by linarith [(le_cube (eCSt s).length).1]) fun _ => by omega

/-- **A round**: one bit of the countdown over the input. -/
public lemma cNext_inO : ComputableInOWithOutput cNext (encProd eCSt encBool) eCSt
    (fun p => ((encProd eCSt encBool p).length + 1) ^ 2)
    fun p => (encProd eCSt encBool p).length + 1 := by
  have hs := fst eCSt encBool
  have hk := eCSt_countdown_inO.comp_linear hs
  refine ((eCSt_mk_inO (eCSt_ctl_inO.comp_linear hs) (ComputableInOWithOutput.natPred.comp hk)
    (((ComputableInOWithOutput.eq encNat).comp (hk.prod (const (encMid := encNat) 1))).ite
      ((ComputableInDegree.of_finite (encIn := encBool) (encMid := encUnary)
        eBit).inO_one.comp_linear (snd eCSt encBool))
      (eCSt_cur_inO.comp_linear hs))).of_enc_eq (g := cNext) fun ⟨⟨_, k, _⟩, _⟩ => by
        simp only [cNext, bitScan, Function.comp_apply]
        by_cases h1 : k = 1 <;> simp [h1]).mono 100 (fun p => ?_) fun p => ?_
  all_goals
    dsimp only [Function.comp_apply]
    have h1 : (encNat 1).length = 1 := rfl
    have h2 : (encNat p.1.countdown).length ≤ (encProd eCSt encBool p).length ∧
        (encProd encNat encNat (p.1.countdown, 1)).length ≤
          2 * (encProd eCSt encBool p).length + 2 := by
      enc_len [h1, eCSt_apply]
    split_ifs <;> nlinarith

/-! ### The size of the states -/

/-- A bound on the states of the composition: the descriptions and configurations of both
machines, and the positions of their input heads in binary. -/
@[expose] public def composeSpace (dg df : Desc) (x y : List ℕ) (uf ug : ℕ) : ℕ :=
  2 * (2 * (2 * (2 * descLen dg + 1 + cfgSpace dg y ug) + 1 +
    (2 * descLen df + 1 + cfgSpace df x uf)) + 1 + (2 * (encNat (y.length + 1)).length + 1 + 1)) +
      1 + (2 * (encNat (x.length + 1)).length + 1 + 1)

public lemma length_eCfg_le_cfgSpace (d : Desc) (x : List ℕ) {j t : ℕ} (h : j ≤ t) :
    (eCfg (run d x j)).length ≤ cfgSpace d x t :=
  (length_eCfg_le_space d x j).trans (by
    have := simSpace_mono d x h
    unfold cfgSpace
    gcongr)

/-- **The size of the states** of the composition. -/
public lemma length_eCSt_le (dg df : Desc) (w : List Bool) (y : List ℕ) (uf ug : ℕ)
    (hhalt : ∀ r, (run df (w.map eBit) r).state = none ↔ uf ≤ r)
    (hy : ((List.range uf).map fun j =>
      (step df (w.map eBit) (run df (w.map eBit) j)).2.toList).flatten = y)
    (hbits : ∀ n ∈ y, n ≤ 1) {i : ℕ} (hi : i ≤ ug * (uf + 1)) (j : ℕ) :
    (eCSt (streamState (passState (cInit dg df) cNext cEnd w i) cNext w j)).length ≤
      composeSpace dg df (w.map eBit) y uf ug := by
  set x := w.map eBit
  have hq : i / (uf + 1) ≤ ug := Nat.div_le_of_le_mul (Nat.mul_comm _ _ ▸ hi)
  have hr : i % (uf + 1) ≤ uf := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _))
  rw [passState_cInit, streamState_cNext, ← Nat.div_add_mod' i (uf + 1),
    iterate_cstep dg df x y uf hhalt hy _ _ hr]
  have hcg := length_eCfg_le_cfgSpace dg y hq
  have hcf := length_eCfg_le_cfgSpace df x hr
  obtain ⟨hk, hfound⟩ := emitScan_le ((List.range (i % (uf + 1))).map fun j =>
    (step df x (run df x j)).2) (fun o ho => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho
      cases h : (step df x (run df x j)).2 with
      | none => simp
      | some n => exact hbits n (hy ▸ List.mem_flatten.mpr
          ⟨_, List.mem_map.mpr ⟨j,
            List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hj) hr),
            rfl⟩, by simp [h]⟩)) ((run dg y (i / (uf + 1))).inputPos) 0 (by omega) (fun _ => rfl)
  obtain ⟨hkx, hcur⟩ := bitScan_le (w.take j) ((run df x (i % (uf + 1))).inputPos) 0 (by omega)
  have h₁ := length_encNat_mono (hk.trans (inv_iterate dg y (i / (uf + 1))).1.inputPos)
  have h₂ := length_encNat_mono (hkx.trans (inv_iterate df x (i % (uf + 1))).1.inputPos)
  simp only [emitCount] at hk hfound h₁ ⊢
  enc_len [composeSpace, descLen, List.length_map, eCSt_apply, eCtl_apply, eComposePair_apply,
    eSimState_apply, x] at *

/-! ### The composition as a fold -/

private lemma add3_le_9 {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) : a + a + b ≤ 9 * c := by
  omega

/-- **The composition, on given descriptions.** If the machine described by `df` halts on the
bits of every input after `uf` steps with the symbols `y`, which are bits, and the machine
described by `dg` halts on `y` after `ug` steps with the encoded value of `h`, then `h` is
computable in space linear in `composeSpace`. -/
public theorem computableInTimeAndSpace_compose {α γ : Type} {encIn : α ↪ List Bool}
    {encOut : γ ↪ List Bool} (h : α → γ) (dg df : Desc) (y : α → List ℕ) (uf ug : α → ℕ)
    (hhaltf : ∀ a r, (run df ((encIn a).map eBit) r).state = none ↔ uf a ≤ r)
    (hy : ∀ a, ((List.range (uf a)).map fun j => (step df ((encIn a).map eBit)
      (run df ((encIn a).map eBit) j)).2.toList).flatten = y a)
    (hbits : ∀ a, ∀ n ∈ y a, n ≤ 1)
    (hhaltg : ∀ a q, (run dg (y a) q).state = none ↔ ug a ≤ q) (hug : ∀ a, 0 < ug a)
    (hout : ∀ a, encOut (h a) = (simulate dg (y a) (ug a)).1.map fun n => decide (n ≠ 0)) :
    ∃ c, ComputableInTimeAndSpace h encIn encOut
      (fun a => c * (ug a * (uf a + 1) * ((encIn a).length + 1) ^ 2 *
        (composeSpace dg df ((encIn a).map eBit) (y a) (uf a) (ug a) + 1) ^ 3))
      (fun a => c * (composeSpace dg df ((encIn a).map eBit) (y a) (uf a) (ug a) + 1)) := by
  set L := fun a => composeSpace dg df ((encIn a).map eBit) (y a) (uf a) (ug a)
  have hpos (a : α) : 1 ≤ ug a * (uf a + 1) := Nat.mul_pos (hug a) (Nat.succ_pos _)
  have hL (a : α) (i : ℕ) (hi : i ≤ ug a * (uf a + 1)) (j : ℕ) :
      (eCSt (streamState (passState (cInit dg df) cNext cEnd (bitTr.events (encIn a)) i) cNext
        (bitTr.events (encIn a)) j)).length ≤ L a := by
    rw [bitTr_events]
    exact length_eCSt_le dg df (encIn a) (y a) (uf a) (ug a) (hhaltf a) (hy a) (hbits a) hi j
  have hPass (a : α) (i : ℕ) (hi : i ≤ ug a * (uf a + 1)) :
      (eCSt (passState (cInit dg df) cNext cEnd (bitTr.events (encIn a)) i)).length ≤ L a :=
    hL a i hi 0
  obtain ⟨c₀, hc₀⟩ := computableInTimeAndSpace_of_const (encIn := encIn) (encOut := eCSt)
    (cInit dg df)
  have hinit : ComputableInOWithOutput (fun _ : α => cInit dg df) encIn eCSt
      (fun a => (encIn a).length) fun _ => 0 :=
    .of_bounds hc₀ (2 * c₀ + 2 + (eCSt (cInit dg df)).length)
      (fun _ => by nlinarith) (fun _ => Nat.zero_le _) (fun _ => by simp)
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.multiPassFold_translate bitTr (encQ := encUnit)
    hinit cNext_inO cEmit_inO cEnd_inO cCont_inO
    (ComputableInOWithOutput.const (encMid := encUnit) ())
    (passes := fun a => ug a * (uf a + 1) - 1) (g := h) (encOut := encOut)
    (fun a i hi => by
      have hr : (i + 1) % (uf a + 1) ≤ uf a := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _))
      rw [bitTr_events, passState_cInit, ← Nat.div_add_mod' (i + 1) (uf a + 1),
        iterate_cstep dg df _ (y a) (uf a) (hhaltf a) (hy a) _ _ hr, Bool.eq_iff_iff,
        Option.isSome_iff_ne_none, ne_eq, hhaltg, decide_eq_true_iff, not_le,
        Nat.div_lt_iff_lt_mul (by omega)]
      have := hpos a
      omega)
    (fun a => by
      rw [hout a, bitTr_events, Nat.sub_add_cancel (hpos a)]
      simp only [encBits_apply, streamState_cNext, passState_cInit,
        flatten_gEmit dg df _ (y a) (uf a) (hhaltf a) (hy a), encUnit_apply, List.append_nil])
    (tMax := fun a => 9 * (L a + 1) ^ 3) (sMax := fun a => 9 * (L a + 1)) (lMax := L)
    (fun a i hi j _ => by
      have := hL a i (by omega) j
      rw [length_encProd, encBool_apply, List.length_singleton]
      generalize (eCSt _).length = n at this ⊢
      nlinarith [(le_cube (L a)).2])
    (fun a i hi j _ => by
      have := hL a i (by omega) j
      enc_len at this ⊢)
    (fun a i hi => add3_le_9
      (Nat.pow_le_pow_left
        (Nat.succ_le_succ (hL a i (by omega) (bitTr.events (encIn a)).length)) 3)
      (Nat.pow_le_pow_left
        (Nat.succ_le_succ (hPass a (i + 1) (Nat.add_le_of_le_sub (hpos a) hi))) 3))
    (fun a i hi => add3_le_9
      (Nat.succ_le_succ (hL a i (by omega) (bitTr.events (encIn a)).length))
      (Nat.succ_le_succ (hPass a (i + 1) (Nat.add_le_of_le_sub (hpos a) hi))))
    (fun a i hi j _ => hL a i (by omega) j)
    (fun a => hPass a (ug a * (uf a + 1) - 1 + 1) (Nat.sub_add_cancel (hpos a)).le)
  refine ⟨40 * c, hc.mono (fun a => ?_) fun a => ?_⟩
  · set Q := ug a * (uf a + 1)
    have hE := hPass a (Q - 1 + 1) (Nat.sub_add_cancel (hpos a)).le
    generalize (eCSt (passState (cInit dg df) cNext cEnd (bitTr.events (encIn a))
      (Q - 1 + 1))).length = E at hE ⊢
    have hE' : E ≤ (E + 1) ^ 3 := (Nat.le_succ E).trans (le_cube E).1
    have hQ : Q + 1 ≤ 2 * Q := two_mul Q ▸ Nat.add_le_add_left (hpos a) Q
    calc _ ≤ c * ((encIn a).length + (0 + 1) ^ 2 + (E + 1) ^ 3 + (Q - 1 + 1) *
          ((encIn a).length + ((encIn a).length + 1) * (9 * (L a + 1) ^ 3 + L a + 1))) :=
        Nat.mul_le_mul_left c (Nat.add_le_add_right (by lia) _)
      _ ≤ 20 * c * ((Q + 1) * ((encIn a).length + 1) ^ 2 * (L a + 1) ^ 3) :=
        final_time c (encIn a).length Q (L a) 0 E (Nat.zero_le _) hE
      _ ≤ 20 * c * (2 * Q * ((encIn a).length + 1) ^ 2 * (L a + 1) ^ 3) := by gcongr
      _ = _ := by ring
  · have hE := hPass a (ug a * (uf a + 1) - 1 + 1) (Nat.sub_add_cancel (hpos a)).le
    change _ ≤ 40 * c * (L a + 1)
    rw [Nat.mul_assoc 40, Nat.mul_left_comm 40 c]
    exact Nat.mul_le_mul_left c (by linarith)

/-! ### Machines -/

section Machines

variable {k : ℕ} {S : Type} [Fintype S] (eS : S ↪ ℕ) (tm : MultiTapeTM k Bool S)

/-- The simulation of a machine has halted exactly from the halting time of the machine on. -/
public lemma run_desc_halted (x : List Bool) {u : ℕ} (hh : tm.HaltsAt (tm.initCfg x) u)
    (r : ℕ) :
    (run (desc eS eBit tm) (x.map eBit) r).state = none ↔ u ≤ r := by
  have h := congrArg Prod.snd (simulate_desc eS eBit tm x r)
  change (run (desc eS eBit tm) (x.map eBit) r).state.isNone = _ at h
  rw [← Option.isNone_iff_eq_none, h, Option.isNone_iff_eq_none]
  exact ⟨hh.le_of_halted, fun hr => (hh.runFrom_eq hr).symm ▸ hh.halted⟩

/-- The simulation of a machine emits its output by its halting time. -/
public lemma simulate_desc_output (x : List Bool) {out : List Bool} (hc : tm.Computes x out)
    {u : ℕ} (hh : tm.HaltsAt (tm.initCfg x) u) :
    (simulate (desc eS eBit tm) (x.map eBit) u).1 = out.map eBit := by
  rw [simulate_desc, output_haltsAt hc hh]

/-- The space of the simulation of a machine within its space bound. -/
public lemma cfgSpace_desc_le (x : List Bool) {s : ℕ} (hs : tm.RunsInSpace x s) (t : ℕ) :
    cfgSpace (desc eS eBit tm) (x.map eBit) t ≤ (12 * descLen (desc eS eBit tm) + 40) *
      (s + (encNat (x.length + 1)).length + 1) := by
  have hS : simSpace (desc eS eBit tm) (x.map eBit) t ≤ s :=
    (simSpace_desc eS eBit tm x t).trans_le (RunsInSpace.space_le hs t)
  have : (desc eS eBit tm).tapes ≤ descLen (desc eS eBit tm) := by
    enc_len [descLen, eDesc_apply]
  simp only [cfgSpace, List.length_map]
  nlinarith

end Machines

/-- The space of the composition, simplified. -/
lemma composeSpace_le (Dg Df CG CF Ex Ey Kg Kf Sg Sf : ℕ) (hg : CG ≤ Kg * (Sg + Ey + 1))
    (hf : CF ≤ Kf * (Sf + Ex + 1)) :
    2 * (2 * (2 * (2 * Dg + 1 + CG) + 1 + (2 * Df + 1 + CF)) + 1 + (2 * Ey + 1 + 1)) + 1 +
        (2 * Ex + 1 + 1) + 1 ≤
      (8 * Kg + 4 * Kf + 16 * Dg + 8 * Df + 30) * (Sf + Sg + Ex + Ey + 1) := by
  nlinarith

private lemma scale_time_le (c K A A' N CS S : ℕ) (hA : A ≤ A') (hCS : CS + 1 ≤ K * S) :
    c * (A * (N + 1) ^ 2 * (CS + 1) ^ 3) ≤ c * K ^ 3 * (A' * (N + 1) ^ 2 * S ^ 3) := by
  calc _ ≤ c * (A' * (N + 1) ^ 2 * (K * S) ^ 3) := by gcongr
    _ = _ := by ring

private lemma scale_space_le (c K CS S : ℕ) (hCS : CS + 1 ≤ K * S) :
    c * (CS + 1) ≤ c * K ^ 3 * S := by
  have : K ≤ K ^ 3 := Nat.le_self_pow (by decide) _
  calc _ ≤ c * (K * S) := by gcongr
    _ ≤ c * (K ^ 3 * S) := by gcongr
    _ = _ := by ring

end Universal

open Universal in
/-- **Composition within small space.** If `f` and `g` are computable within the time bounds
`tf`, `tg` and the space bounds `sf`, `sg`, then `g ∘ f` is computable within space linear in
`sf a + sg (f a)` plus the logarithms of the lengths of the input and of the intermediate value,
without ever writing down the intermediate value. Its time is polynomial in the time bounds, the
length of the input and the space bound. -/
public theorem ComputableInTimeAndSpace.comp_space {α β γ : Type} {encIn : α ↪ List Bool}
    {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool} {f : α → β} {g : β → γ}
    {tf sf : α → ℕ} {tg sg : β → ℕ} (hf : ComputableInTimeAndSpace f encIn encMid tf sf)
    (hg : ComputableInTimeAndSpace g encMid encOut tg sg) :
    ∃ c, ComputableInTimeAndSpace (g ∘ f) encIn encOut
      (fun a => c * ((tg (f a) + 1) * (tf a + 1) * ((encIn a).length + 1) ^ 2 *
        (sf a + sg (f a) + (encNat ((encIn a).length + 1)).length +
          (encNat ((encMid (f a)).length + 1)).length + 1) ^ 3))
      (fun a => c * (sf a + sg (f a) + (encNat ((encIn a).length + 1)).length +
          (encNat ((encMid (f a)).length + 1)).length + 1)) := by
  obtain ⟨kf, Sf, _, tmf, htmf⟩ := hf
  obtain ⟨kg, Sg, _, tmg, htmg⟩ := hg
  let := Fintype.ofFinite Sf
  let := Fintype.ofFinite Sg
  obtain ⟨ef, hef⟩ := Countable.exists_injective_nat Sf
  obtain ⟨eg, heg⟩ := Countable.exists_injective_nat Sg
  set df := desc ⟨ef, hef⟩ eBit tmf
  set dg := desc ⟨eg, heg⟩ eBit tmg
  choose uf huf_le huf using fun a => exists_haltsAt_of_runsInTime (htmf a).2.1
  choose ug hug_le hug using fun a => exists_haltsAt_of_runsInTime (htmg (f a)).2.1
  obtain ⟨c, hc⟩ := computableInTimeAndSpace_compose (encIn := encIn) (encOut := encOut) (g ∘ f)
    dg df (fun a => (encMid (f a)).map eBit) uf ug
    (fun a => run_desc_halted _ tmf (encIn a) (huf a))
    (fun a => (congrArg Prod.fst (simulate_eq df _ (uf a))).symm.trans
      (simulate_desc_output _ tmf (encIn a) (htmf a).1 (huf a)))
    (fun a n hn => (List.mem_map.mp hn).elim fun b ⟨_, hb⟩ => hb ▸ by cases b <;> decide)
    (fun a => run_desc_halted _ tmg (encMid (f a)) (hug a))
    (fun a => haltsAt_pos (hug a))
    (fun a => by
      rw [simulate_desc_output _ tmg (encMid (f a)) (htmg (f a)).1 (hug a), List.map_map]
      simpa [Function.comp_def] using
        (List.map_congr_left (g := id) fun b _ => by cases b <;> rfl).symm)
  set K := 8 * (12 * descLen dg + 40) + 4 * (12 * descLen df + 40) + 16 * descLen dg +
    8 * descLen df + 30
  have hK (a : α) : composeSpace dg df ((encIn a).map eBit) ((encMid (f a)).map eBit) (uf a) (ug a)
      + 1 ≤ K * (sf a + sg (f a) + (encNat ((encIn a).length + 1)).length +
        (encNat ((encMid (f a)).length + 1)).length + 1) := by
    simpa only [composeSpace, List.length_map] using
      composeSpace_le (descLen dg) (descLen df) _ _ _ _ _ _ _ _
        (cfgSpace_desc_le ⟨eg, heg⟩ tmg (encMid (f a)) (htmg (f a)).2.2 (ug a))
        (cfgSpace_desc_le ⟨ef, hef⟩ tmf (encIn a) (htmf a).2.2 (uf a))
  exact ⟨c * K ^ 3, hc.mono (fun a => scale_time_le c K _ _ _ _ _
      (Nat.mul_le_mul (Nat.le_succ_of_le (hug_le a)) (Nat.succ_le_succ (huf_le a))) (hK a))
    fun a => scale_space_le c K _ _ (hK a)⟩

-- vendored: `length_encNat_pow_le` is the shared lemma of `Internal/BinarySizeFacts`
open Universal in
/-- **Logarithmic space is closed under composition.** If `f` and `g` are computable in space
logarithmic in the lengths of their inputs, and `f` takes inputs of length `n` to values of length
less than `(n + 1) ^ d`, then `g ∘ f` is computable in space logarithmic in the length of its
input. -/
public theorem ComputableInTimeAndSpace.comp_logSpace {α β γ : Type} {encIn : α ↪ List Bool}
    {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool} {f : α → β} {g : β → γ}
    {tf : α → ℕ} {tg : β → ℕ} {kf kg d : ℕ}
    (hf : ComputableInTimeAndSpace f encIn encMid tf
      fun a => kf * (encNat ((encIn a).length + 1)).length)
    (hg : ComputableInTimeAndSpace g encMid encOut tg
      fun b => kg * (encNat ((encMid b).length + 1)).length)
    (hlen : ∀ a, (encMid (f a)).length + 1 ≤ ((encIn a).length + 1) ^ d) :
    ∃ c, ComputableInTimeAndSpace (g ∘ f) encIn encOut
      (fun a => c * ((tg (f a) + 1) * (tf a + 1) * ((encIn a).length + 1) ^ 2 *
        (encNat ((encIn a).length + 1)).length ^ 3))
      (fun a => c * (encNat ((encIn a).length + 1)).length) := by
  obtain ⟨c, h⟩ := hf.comp_space hg
  set M := kf + (kg + 1) * (d + 1) + 3
  have hM (a : α) : kf * (encNat ((encIn a).length + 1)).length +
      kg * (encNat ((encMid (f a)).length + 1)).length + (encNat ((encIn a).length + 1)).length +
        (encNat ((encMid (f a)).length + 1)).length + 1 ≤
          M * (encNat ((encIn a).length + 1)).length := by
    have hℓ : 1 ≤ (encNat ((encIn a).length + 1)).length :=
      length_encNat_mono (m := 1) (by omega)
    have hy : (encNat ((encMid (f a)).length + 1)).length ≤
        (d + 1) * (encNat ((encIn a).length + 1)).length :=
      (length_encNat_mono (hlen a)).trans
        ((length_encNat_pow_le _ d).trans (by nlinarith))
    have := Nat.mul_le_mul_left kg hy
    dsimp only [M]
    nlinarith
  exact ⟨c * M ^ 3, h.mono (fun a => scale_time_le c M _ _ _ _ _ le_rfl (hM a))
    fun a => scale_space_le c M _ _ (hM a)⟩

end Turing.MultiTapeTM
