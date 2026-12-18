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

/-! ### Halting and space -/

section Halting

variable {k : ℕ} {State Symbol : Type*} {tm : MultiTapeTM k Symbol State}

/-- The machine starts in a state, so it halts at a positive time. -/
public lemma haltsAt_pos {input : List Symbol} {h : ℕ} (hh : tm.HaltsAt (tm.initCfg input) h) :
    0 < h := by
  rcases Nat.eq_zero_or_pos h with rfl | h
  · exact absurd hh.halted (by simp [runFrom, MultiTapeNTM.initCfg, Cfg.Halted])
  · exact h

/-- A space bound bounds the space of every run. -/
public lemma RunsInSpace.space_le {input : List Symbol} {s : ℕ}
    (h : tm.RunsInSpace input s) (t : ℕ) :
    (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).space ≤ s := by
  let p : tm.ComputationPath input :=
    { toRunPath :=
        { length := t
          toFun := fun i => tm.runFrom (tm.initCfg input) i
          step := fun i => by simp [step_iff, runFrom_succ] }
      head_eq := rfl }
  have := h p
  rwa [computationPath_space_eq_space] at this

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
  unfold bitScan
  rw [List.foldl_countdown eBit w p 0 false]
  simp only [hp, true_and, inputSymbol, hp.ne', false_or, ne_eq]
  rcases Nat.lt_or_ge (p - 1) w.length with h | h
  · simp [Nat.sub_eq_zero_iff_le.mpr (by omega : p ≤ w.length), List.head?_drop, h]
    omega
  · simp [show p - w.length ≠ 0 by omega]
    omega

/-- Along the bits, the countdown does not go up and the bit read is a bit. -/
public lemma bitScan_le (l : List Bool) (k cur : ℕ) (hcur : cur ≤ 1) :
    (l.foldl bitScan (k, cur)).1 ≤ k ∧ (l.foldl bitScan (k, cur)).2 ≤ 1 := by
  induction l generalizing k cur with
  | nil => exact ⟨le_rfl, hcur⟩
  | cons b l ih =>
    have := ih (k - 1) (if k = 1 then eBit b else cur) (by
      split_ifs
      · cases b <;> decide
      · exact hcur)
    exact ⟨this.1.trans (by omega), this.2⟩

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
      have hn : n ≤ 1 := hl (some n) (by simp)
      rw [List.foldl_cons, emitScan_some]
      have := ih (fun o ho => hl o (List.mem_cons_of_mem _ ho)) (k - 1)
        (if k = 1 then cur + n else cur) (by split_ifs <;> omega) (by split_ifs <;> omega)
      exact ⟨this.1.trans (by omega), this.2⟩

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
      ∀ r ≤ uf, G^[q * (uf + 1) + r] (ctl₀ dg df) = target q r := by
    intro r hr
    induction r with
    | zero => exact h₀
    | succ r ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (by omega)]
      have hnh : (run df x r).state.isNone = false := by
        rw [Bool.eq_false_iff, ne_eq, Option.isNone_iff_eq_none, hhalt]
        omega
      simp only [G, target, cstep, hnh, Bool.false_eq_true, ↓reduceIte, ← step_eq_stepWith,
        run_succ]
      simp [emitCount, List.range_succ]
  induction q generalizing r with
  | zero => exact hinner 0 (by rw [Nat.zero_mul]; rfl) r hr
  | succ q ih =>
    refine hinner (q + 1) ?_ r hr
    have h := ih uf le_rfl
    rw [show (q + 1) * (uf + 1) = q * (uf + 1) + uf + 1 by ring, Function.iterate_succ_apply', h]
    have hh : (run df x uf).state.isNone = true := by
      simpa [Option.isNone_iff_eq_none] using (hhalt uf).mpr le_rfl
    simp only [G, target, cstep, hh, ↓reduceIte, gSym_halted dg df x y uf hy, ← step_eq_stepWith,
      run_succ]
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
      List.flatten_append, List.map_map]
    congr 1
    rw [List.range_succ, List.map_append, List.flatten_append]
    have hz : ((List.range uf).map ((fun i => gEmit ((fun c => cstep c
        (inputSymbol x c.inner.cfg.inputPos))^[i] (ctl₀ dg df))) ∘
          (ug * (uf + 1) + ·))).flatten = [] :=
      List.flatten_eq_nil_iff.mpr fun l hl => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
        rw [Function.comp_apply, gEmit_iterate dg df x y uf hhalt hy ug r
          (List.mem_range.mp hr).le]
        simp [(List.mem_range.mp hr).ne]
    rw [hz, List.nil_append]
    simp only [List.map_cons, List.map_nil, Function.comp_apply, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    rw [gEmit_iterate dg df x y uf hhalt hy ug uf le_rfl]
    simp only [↓reduceIte, decodeBit]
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
    (enc := eSym)).inO_one.comp_linear hcur)).of_enc_eq fun a => ?_)).mono 4 (fun a => ?_)
    fun a => ?_
  · clear hp hk hcur hor
    simp only [Function.comp_apply]
    by_cases h1 : p a = 0 <;> by_cases h2 : k a = 0 <;> simp [h1, h2]
  all_goals
    simp only [Function.comp_apply]
    split_ifs <;> omega

/-- The time of a step, in the length of its context. -/
public lemma wTime_le' (c : WCtx) : wTime c ≤ 2 * ((eWCtx c).length + 1) ^ 3 := by
  have ht := length_le_length_encList eTape c.cfg.workTapes
  have hd := length_le_length_encList (encProd eKey eAct) c.desc.table
  have hl : c.cfg.workTapes.length + c.desc.table.length + 1 ≤ (eWCtx c).length + 1 := by
    enc_len [WCtx.desc, WCtx.cfg, eCfg_apply, eDesc_apply] at ht hd ⊢
  have hdesc : (eDesc c.desc).length + 1 ≤ (eWCtx c).length + 1 := by enc_len [WCtx.desc]
  have hpos : (encNat c.cfg.inputPos).length + 1 ≤ (eWCtx c).length + 1 := by
    enc_len [WCtx.cfg, eCfg_apply]
  have hproduct := Nat.mul_le_mul_right ((eWCtx c).length + 1) (Nat.mul_le_mul hl hdesc)
  have hdigits := Nat.pow_le_pow_left hpos 2
  have hsquare : ((eWCtx c).length + 1) ^ 2 ≤ ((eWCtx c).length + 1) ^ 3 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  unfold wTime
  calc _ ≤ ((eWCtx c).length + 1) * ((eWCtx c).length + 1) * ((eWCtx c).length + 1) +
          ((eWCtx c).length + 1) ^ 2 := Nat.add_le_add hproduct hdigits
    _ = ((eWCtx c).length + 1) ^ 3 + ((eWCtx c).length + 1) ^ 2 := by ring
    _ ≤ 2 * ((eWCtx c).length + 1) ^ 3 := by omega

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
    have hw := wTime_le' (((sim s).desc, (sim s).cfg), sym)
    have hctx : (eWCtx (((sim s).desc, (sim s).cfg), sym)).length ≤ (enc s).length + 1 := by
      have hsym : (eSym sym).length ≤ cur s + 1 := by
        dsimp only [sym]
        split_ifs <;> simp
      have := hlen s
      enc_len [eSimState_apply] at hsym this ⊢
    have hcube : ((eWCtx (((sim s).desc, (sim s).cfg), sym)).length + 1) ^ 3 ≤
        8 * ((enc s).length + 1) ^ 3 := by
      have := Nat.pow_le_pow_left
        (show (eWCtx (((sim s).desc, (sim s).cfg), sym)).length + 1 ≤
          2 * ((enc s).length + 1) by omega) 3
      rwa [Nat.mul_pow] at this
    linarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) ((enc s).length + 1)]

/-- A step of `g`, with the symbol found by the countdown. -/
public lemma stepG_inO :
    ComputableInOWithOutput (fun s : CSt => stepWith s.ctl.outer.desc s.ctl.outer.cfg (gSym s.ctl))
    eCSt (encProd eCfg eSym) (fun s => ((eCSt s).length + 1) ^ 3) fun s => (eCSt s).length + 1 :=
  stepCount_inO
    (eComposePair_outer_inO.comp_linear (eCtl_toComposePair_inO.comp_linear eCSt_ctl_inO))
    (eCtl_countdown_inO.comp_linear eCSt_ctl_inO) (eCtl_cur_inO.comp_linear eCSt_ctl_inO)
    fun _ => by enc_len [eCSt_apply, eCtl_apply, eComposePair_apply]

/-- A step of `f`, with the symbol found by the countdown over the input. -/
public lemma stepF_inO :
    ComputableInOWithOutput (fun s : CSt => stepWith s.ctl.inner.desc s.ctl.inner.cfg (xSym s))
    eCSt (encProd eCfg eSym) (fun s => ((eCSt s).length + 1) ^ 3) fun s => (eCSt s).length + 1 :=
  stepCount_inO
    (eComposePair_inner_inO.comp_linear (eCtl_toComposePair_inO.comp_linear eCSt_ctl_inO))
    eCSt_countdown_inO eCSt_cur_inO fun _ => by
      enc_len [eCSt_apply, eCtl_apply, eComposePair_apply]

/-- The `g` branch of a step of the composition: a step of `g`, restarting `f`. -/
lemma gBranch_inO : ComputableInOWithOutput (fun s : CSt =>
    ({ outer := ⟨s.ctl.outer.desc, (stepWith s.ctl.outer.desc s.ctl.outer.cfg (gSym s.ctl)).1⟩
       inner := ⟨s.ctl.inner.desc, init s.ctl.inner.desc⟩
       countdown := (stepWith s.ctl.outer.desc s.ctl.outer.cfg (gSym s.ctl)).1.inputPos
       cur := 0 } : Ctl)) eCSt eCtl
    (fun s => ((eCSt s).length + 1) ^ 3) fun s => (eCSt s).length + 1 := by
  have hp := eCtl_toComposePair_inO.comp_linear eCSt_ctl_inO
  have hdg := eSimState_desc_inO.comp_linear (eComposePair_outer_inO.comp_linear hp)
  have hdf := eSimState_desc_inO.comp_linear (eComposePair_inner_inO.comp_linear hp)
  have hcg := stepG_inO.fst'
  refine (eCtl_mk_inO
    (eComposePair_mk_inO (eSimState_mk_inO hdg hcg) (eSimState_mk_inO hdf (init_inO.comp hdf)))
    (eCfg_inputPos_inO.comp_linear hcg) (const (encMid := encUnary) 0)).mono 100
    (fun s => ?_) fun s => ?_
  all_goals
    dsimp only [Function.comp_apply]
    have hd : (eDesc s.ctl.inner.desc).length ≤ (eCSt s).length := by
      enc_len [eCSt_apply, eCtl_apply, eComposePair_apply, eSimState_apply]
    have h₂ : ((eCSt s).length + 1) ^ 2 ≤ ((eCSt s).length + 1) ^ 3 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hL : (eCSt s).length + 1 ≤ ((eCSt s).length + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    nlinarith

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
  have hp := eCtl_toComposePair_inO.comp_linear eCSt_ctl_inO
  have hout := eComposePair_outer_inO.comp_linear hp
  have hdf := eSimState_desc_inO.comp_linear (eComposePair_inner_inO.comp_linear hp)
  have ho := stepF_inO.snd'
  have hk := eCtl_countdown_inO.comp_linear eCSt_ctl_inO
  have hcur := eCtl_cur_inO.comp_linear eCSt_ctl_inO
  have hsome := (ComputableInDegree.isSome encUnary).inO_one.comp_linear ho
  have hn := (ComputableInDegree.getD (enc₁ := encUnary) (enc := eSym) 0).inO_one.comp_linear ho
  have hk1 := (ComputableInOWithOutput.eq encNat).comp (hk.prod (const (encMid := encNat) 1))
  have hsum := ComputableInOWithOutput.append (g := fun s : CSt => s.ctl.cur +
    (stepWith s.ctl.inner.desc s.ctl.inner.cfg (xSym s)).2.getD 0) (encOut := encUnary) hcur hn
    fun _ => by simp
  have hpair := eComposePair_mk_inO hout (eSimState_mk_inO hdf stepF_inO.fst')
  refine ((hsome.ite
    (eCtl_mk_inO hpair (ComputableInOWithOutput.natPred.comp hk) (hk1.ite hsum hcur))
    (eCtl_mk_inO hpair hk hcur)).of_enc_eq fun s => ?_).mono 100 (fun s => ?_) fun s => ?_
  · clear hp hout hdf ho hk hcur hsome hn hk1 hsum hpair
    simp only [Function.comp_apply, emitScan_eq]
    by_cases h1 : (stepWith s.ctl.inner.desc s.ctl.inner.cfg (xSym s)).2.isSome = true <;>
      by_cases h2 : s.ctl.countdown = 1 <;> simp [h1, h2]
  all_goals
    dsimp only [Function.comp_apply]
    have hkL : (encNat s.ctl.countdown).length ≤ (eCSt s).length :=
      (eCtl_countdown_length_le s.ctl).trans (eCSt_ctl_length_le s)
    have h1 : (encNat 1).length = 1 := rfl
    have h2 : (encProd encNat encNat (s.ctl.countdown, 1)).length ≤
        2 * (eCSt s).length + 2 := by enc_len [h1] at hkL ⊢
    have h₂ : ((eCSt s).length + 1) ^ 2 ≤ ((eCSt s).length + 1) ^ 3 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hL : (eCSt s).length + 1 ≤ ((eCSt s).length + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    split_ifs <;> nlinarith

/-- A step of the composition at the end of a pass. -/
lemma cstep_inO : ComputableInOWithOutput (fun s : CSt => cstep s.ctl (xSym s)) eCSt eCtl
    (fun s => ((eCSt s).length + 1) ^ 3) fun s => (eCSt s).length + 1 := by
  have hcf := eSimState_cfg_inO.comp_linear
    (eComposePair_inner_inO.comp_linear (eCtl_toComposePair_inO.comp_linear eCSt_ctl_inO))
  refine (((halted_inO hcf).ite gBranch_inO fBranch_inO).of_enc_eq (g := fun s : CSt =>
    cstep s.ctl (xSym s)) fun _ => rfl).mono 3 (fun s => ?_) fun s => ?_
  all_goals
    split_ifs <;> linarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) ((eCSt s).length + 1)]

/-- **The end of a pass.** -/
public lemma cEnd_inO : ComputableInOWithOutput cEnd eCSt eCSt
    (fun s => ((eCSt s).length + 1) ^ 3) fun s => (eCSt s).length + 1 :=
  (eCSt_mk_inO cstep_inO
    (eCfg_inputPos_inO.comp_linear (eSimState_cfg_inO.comp_linear
      (eComposePair_inner_inO.comp_linear (eCtl_toComposePair_inO.comp_linear cstep_inO))))
    (const (encMid := encUnary) 0)).mono 3
    (fun s => by linarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) ((eCSt s).length + 1)])
    fun _ => by omega

/-- **What a pass emits.** -/
public lemma cEmit_inO : ComputableInOWithOutput (fun s : CSt => gEmit s.ctl) eCSt encBits
    (fun s => ((eCSt s).length + 1) ^ 3) fun s => (eCSt s).length + 1 := by
  have hcf := eSimState_cfg_inO.comp_linear
    (eComposePair_inner_inO.comp_linear (eCtl_toComposePair_inO.comp_linear eCSt_ctl_inO))
  have ho := stepG_inO.snd'
  have hsome := (ComputableInDegree.isSome encUnary).inO_one.comp_linear ho
  have hn := (ComputableInDegree.getD (enc₁ := encUnary) (enc := eSym) 0).inO_one.comp_linear ho
  have hz : ComputableInOWithOutput (fun n => decide (n ≠ 0)) encUnary encBool
      (fun n => (encUnary n).length) fun n => (encUnary n).length :=
    ((ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool)
      fun b : Bool => !b).inO_one.comp_linear
        (of_linear (.of_isEmpty (f := fun n => decide (n = 0))
        fun n => by cases n <;> simp))).of_enc_eq fun n => by simp
  have hb := (hz.comp_linear hn).of_enc_eq (encOut := encBits) (g := fun s : CSt =>
      [decide ((stepWith s.ctl.outer.desc s.ctl.outer.cfg (gSym s.ctl)).2.getD 0 ≠ 0)])
    fun _ => rfl
  refine (((halted_inO hcf).ite (hsome.ite hb (const [])) (const [])).of_enc_eq
    fun s => ?_).mono 100 (fun s => ?_) fun s => ?_
  · clear hcf ho hsome hn hz hb
    simp only [gEmit, decodeBit, Function.comp_apply]
    by_cases h1 : s.ctl.inner.cfg.state.isNone = true
    · simp only [h1, ↓reduceIte]
      have ho : ∀ o : Option ℕ, o.elim [] (fun n => [decide (n ≠ 0)]) =
          if o.isSome = true then [decide (o.getD 0 ≠ 0)] else [] := fun o => by cases o <;> rfl
      exact congrArg encBits (ho _)
    · simp [h1]
  all_goals
    split_ifs <;> linarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) ((eCSt s).length + 1)]

/-- Whether another pass follows: `g` has not halted. -/
public lemma cCont_inO :
    ComputableInOWithOutput (fun s : CSt => s.ctl.outer.cfg.state.isSome) eCSt encBool
    (fun s => ((eCSt s).length + 1) ^ 3) fun s => (eCSt s).length + 1 :=
  ((ComputableInDegree.isSome encUnary).inO_one.comp_linear
    -- bridge for #862: tidy client of the plain `state_inO`
    (state_inO.comp_linear (eSimState_cfg_inO.comp_linear
      (eComposePair_outer_inO.comp_linear (eCtl_toComposePair_inO.comp_linear eCSt_ctl_inO))))).mono
    1 (fun s => by linarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) ((eCSt s).length + 1)])
    fun _ => by omega

/-- **A round**: one bit of the countdown over the input. -/
public lemma cNext_inO : ComputableInOWithOutput cNext (encProd eCSt encBool) eCSt
    (fun p => ((encProd eCSt encBool p).length + 1) ^ 2)
    fun p => (encProd eCSt encBool p).length + 1 := by
  have hs := fst eCSt encBool
  have hk := eCSt_countdown_inO.comp_linear hs
  have hcur := eCSt_cur_inO.comp_linear hs
  have hk1 := (ComputableInOWithOutput.eq encNat).comp (hk.prod (const (encMid := encNat) 1))
  have hbit := (ComputableInDegree.of_finite (encIn := encBool) (encMid := encUnary)
    eBit).inO_one.comp_linear (snd eCSt encBool)
  refine ((eCSt_mk_inO (eCSt_ctl_inO.comp_linear hs) (ComputableInOWithOutput.natPred.comp hk)
    (hk1.ite hbit hcur)).of_enc_eq (g := cNext) fun p => ?_).mono 100 (fun p => ?_) fun p => ?_
  · obtain ⟨⟨_, k, _⟩, _⟩ := p
    simp only [cNext, bitScan, Function.comp_apply]
    by_cases h1 : k = 1 <;> simp [h1]
  all_goals
    have h1 : (encNat 1).length = 1 := rfl
    have h2 : (encNat p.1.countdown).length ≤ (encProd eCSt encBool p).length ∧
        (encProd encNat encNat (p.1.countdown, 1)).length ≤
          2 * (encProd eCSt encBool p).length + 2 := by
      enc_len [h1, eCSt_apply]
    dsimp only [Function.comp_apply]
    try simp only [h1]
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
  have hq : i / (uf + 1) ≤ ug := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hi)
  have hr : i % (uf + 1) ≤ uf := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  rw [passState_cInit, streamState_cNext, ← Nat.div_add_mod' i (uf + 1),
    iterate_cstep dg df x y uf hhalt hy _ _ hr]
  have hcg := length_eCfg_le_cfgSpace dg y hq
  have hcf := length_eCfg_le_cfgSpace df x hr
  have hp := (inv_iterate dg y (i / (uf + 1))).1.inputPos
  have hpf := (inv_iterate df x (i % (uf + 1))).1.inputPos
  obtain ⟨hk, hfound⟩ := emitScan_le ((List.range (i % (uf + 1))).map fun j =>
    (step df x (run df x j)).2) (by
      intro o ho
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho
      cases h : (step df x (run df x j)).2 with
      | none => simp
      | some n =>
        refine hbits n (hy ▸ List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨j, ?_, rfl⟩, by simp [h]⟩)
        simp only [List.mem_range] at hj ⊢
        omega) ((run dg y (i / (uf + 1))).inputPos) 0 (by omega) (fun _ => rfl)
  obtain ⟨hkx, hcur⟩ := bitScan_le (w.take j) ((run df x (i % (uf + 1))).inputPos) 0 (by omega)
  have h₁ := length_encNat_mono (hk.trans hp)
  have h₂ := length_encNat_mono (hkx.trans hpf)
  simp only [emitCount] at hk hfound h₁ ⊢
  enc_len [composeSpace, descLen, List.length_map, eCSt_apply, eCtl_apply, eComposePair_apply,
    eSimState_apply, x] at *

/-! ### The composition as a fold -/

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
  set L := fun a => composeSpace dg df ((encIn a).map eBit) (y a) (uf a) (ug a) with hLdef
  have hpos (a : α) : 1 ≤ ug a * (uf a + 1) :=
    Nat.one_le_iff_ne_zero.mpr (by have := hug a; positivity)
  have hL (a : α) {i : ℕ} (hi : i ≤ ug a * (uf a + 1)) (j : ℕ) :
      (eCSt (streamState (passState (cInit dg df) cNext cEnd (bitTr.events (encIn a)) i) cNext
        (bitTr.events (encIn a)) j)).length ≤ L a := by
    rw [bitTr_events]
    exact length_eCSt_le dg df (encIn a) (y a) (uf a) (ug a) (hhaltf a) (hy a) (hbits a) hi j
  have hFinal (a : α) :
      (eCSt (passState (cInit dg df) cNext cEnd (bitTr.events (encIn a))
        (ug a * (uf a + 1) - 1 + 1))).length ≤ L a :=
    hL a (Nat.sub_add_cancel (hpos a)).le 0
  have hinit : ComputableInOWithOutput (fun _ : α => cInit dg df) encIn eCSt
      (fun a => (encIn a).length) fun _ => 0 := by
    obtain ⟨c₀, hc₀⟩ := computableInTimeAndSpace_of_const (encIn := encIn) (encOut := eCSt)
      (cInit dg df)
    exact .of_bounds hc₀ (2 * c₀ + 2 + (eCSt (cInit dg df)).length)
      (fun a => by nlinarith) (fun _ => Nat.zero_le _) (fun a => by simp)
  refine Exists.elim (ComputableInTimeAndSpace.multiPassFold_translate bitTr
    (encQ := encUnit) hinit cNext_inO cEmit_inO cEnd_inO cCont_inO
    (ComputableInOWithOutput.const (encMid := encUnit) ())
    (passes := fun a => ug a * (uf a + 1) - 1) (g := h) (encOut := encOut) ?_ ?_
    (tMax := fun a => 9 * (L a + 1) ^ 3) (sMax := fun a => 9 * (L a + 1)) (lMax := L)
    ?_ ?_ ?_ ?_ ?_ ?_) fun c hc => ?_
  case refine_1 =>
    intro a i hi
    have hr : (i + 1) % (uf a + 1) ≤ uf a := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
    rw [bitTr_events, passState_cInit, ← Nat.div_add_mod' (i + 1) (uf a + 1),
      iterate_cstep dg df _ (y a) (uf a) (hhaltf a) (hy a) _ _ hr]
    rw [Bool.eq_iff_iff, Option.isSome_iff_ne_none, ne_eq, hhaltg, decide_eq_true_iff, not_le,
      Nat.div_lt_iff_lt_mul (by omega)]
    have := hug a
    have : 1 ≤ ug a * (uf a + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  case refine_2 =>
    intro a
    have hP : ug a * (uf a + 1) - 1 + 1 = ug a * (uf a + 1) :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by have := hug a; positivity))
    rw [hout a, bitTr_events, hP]
    simp only [encBits_apply, streamState_cNext, passState_cInit]
    rw [flatten_gEmit dg df _ (y a) (uf a) (hhaltf a) (hy a)]
    exact (List.append_nil _).symm
  case refine_3 =>
    rintro a i hi j -
    have := hL a (show i ≤ ug a * (uf a + 1) by omega) j
    rw [length_encProd, encBool_apply, List.length_singleton]
    generalize (eCSt _).length = n at this ⊢
    have h₁ := Nat.pow_le_pow_left (show 2 * n + 1 + 1 + 1 ≤ 3 * (L a + 1) by omega) 2
    have h₂ : (L a + 1) ^ 2 ≤ (L a + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  case refine_4 =>
    rintro a i hi j -
    have := hL a (show i ≤ ug a * (uf a + 1) by omega) j
    enc_len at this ⊢
  case refine_5 =>
    intro a i hi
    have h₁ := hL a (show i ≤ ug a * (uf a + 1) by omega) (bitTr.events (encIn a)).length
    have h₂ : (eCSt (passState (cInit dg df) cNext cEnd (bitTr.events (encIn a)) (i + 1))).length
        ≤ L a := hL a (show i + 1 ≤ ug a * (uf a + 1) by have := hpos a; omega) 0
    have h₃ := Nat.pow_le_pow_left (Nat.add_le_add_right h₁ 1) 3
    have h₄ := Nat.pow_le_pow_left (Nat.add_le_add_right h₂ 1) 3
    omega
  case refine_6 =>
    intro a i hi
    have h₁ := hL a (show i ≤ ug a * (uf a + 1) by omega) (bitTr.events (encIn a)).length
    have h₂ : (eCSt (passState (cInit dg df) cNext cEnd (bitTr.events (encIn a)) (i + 1))).length
        ≤ L a := hL a (show i + 1 ≤ ug a * (uf a + 1) by have := hpos a; omega) 0
    omega
  case refine_7 =>
    rintro a i hi j -
    exact hL a (show i ≤ ug a * (uf a + 1) by omega) j
  case refine_8 =>
    exact hFinal
  refine ⟨40 * c, hc.mono (fun a => ?_) fun a => ?_⟩
  all_goals
    have hE := hFinal a
    generalize (eCSt (passState (cInit dg df) cNext cEnd (bitTr.events (encIn a))
      (ug a * (uf a + 1) - 1 + 1))).length = E at hE ⊢
  · let Q := ug a * (uf a + 1)
    let N := (encIn a).length
    change _ ≤ 40 * c * (Q * (N + 1) ^ 2 * (L a + 1) ^ 3)
    have hQ : Q + 1 ≤ 2 * Q := by have : 1 ≤ Q := hpos a; lia
    have hE' : E ≤ (E + 1) ^ 3 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
    calc
      _ ≤ _ := Nat.mul_le_mul_left c (Nat.add_le_add_right (by lia) _)
      _ ≤ 20 * c * ((Q + 1) * (N + 1) ^ 2 * (L a + 1) ^ 3) :=
        final_time c N Q (L a) 0 E (Nat.zero_le _) hE
      _ ≤ 20 * c * (2 * Q * (N + 1) ^ 2 * (L a + 1) ^ 3) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hQ))
      _ = _ := by rw [show (40 : ℕ) = 20 * 2 by rfl]; ac_rfl
  · change _ ≤ 40 * c * (L a + 1)
    rw [Nat.mul_assoc 40, Nat.mul_left_comm 40 c]
    exact Nat.mul_le_mul_left c (by lia)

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

/-- The time of the composition, in the given bounds. -/
lemma final_time_le (c K A A' N CS S : ℕ) (hA : A ≤ A') (hCS : CS + 1 ≤ K * (S + 1)) :
    c * (A * (N + 1) ^ 2 * (CS + 1) ^ 3) ≤ c * K ^ 3 * (A' * (N + 1) ^ 2 * (S + 1) ^ 3) := by
  have h₁ := Nat.pow_le_pow_left hCS 3
  calc _ ≤ c * (A' * (N + 1) ^ 2 * (K * (S + 1)) ^ 3) := by gcongr
    _ = _ := by ring

/-- The space of the composition, in the given bounds. -/
lemma final_space_le (c K CS S : ℕ) (hCS : CS + 1 ≤ K * (S + 1)) :
    c * (CS + 1) ≤ c * K ^ 3 * (S + 1) := by
  have : K ≤ K ^ 3 := Nat.le_self_pow (by norm_num) _
  calc _ ≤ c * (K * (S + 1)) := Nat.mul_le_mul_left c hCS
    _ ≤ c * (K ^ 3 * (S + 1)) := by gcongr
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
  obtain ⟨c, hc⟩ := computableInTimeAndSpace_compose (encIn := encIn) (encOut := encOut)
    (g ∘ f) dg df
    (fun a => (encMid (f a)).map eBit) uf ug
    (fun a => run_desc_halted _ tmf (encIn a) (huf a))
    (fun a => (congrArg Prod.fst (simulate_eq df _ (uf a))).symm.trans
      (simulate_desc_output _ tmf (encIn a) (htmf a).1 (huf a)))
    (fun a n hn => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hn
      cases b <;> decide)
    (fun a => run_desc_halted _ tmg (encMid (f a)) (hug a))
    (fun a => haltsAt_pos (hug a))
    (fun a => by
      rw [simulate_desc_output _ tmg (encMid (f a)) (htmg (f a)).1 (hug a), List.map_map]
      conv_lhs => rw [← List.map_id (encOut ((g ∘ f) a))]
      congr 1
      funext b
      cases b <;> rfl)
  set K := 8 * (12 * descLen dg + 40) + 4 * (12 * descLen df + 40) + 16 * descLen dg +
    8 * descLen df + 30
  have hK (a : α) : composeSpace dg df ((encIn a).map eBit) ((encMid (f a)).map eBit) (uf a) (ug a)
      + 1 ≤ K * (sf a + sg (f a) + (encNat ((encIn a).length + 1)).length +
        (encNat ((encMid (f a)).length + 1)).length + 1) := by
    have hg := cfgSpace_desc_le ⟨eg, heg⟩ tmg (encMid (f a)) (htmg (f a)).2.2 (ug a)
    have hf := cfgSpace_desc_le ⟨ef, hef⟩ tmf (encIn a) (htmf a).2.2 (uf a)
    have := composeSpace_le (descLen dg) (descLen df) _ _ _ _ _ _ _ _ hg hf
    simp only [composeSpace, List.length_map] at this ⊢
    omega
  refine ⟨c * K ^ 3, hc.mono
    (fun a => ?_) fun a => ?_⟩
  · exact final_time_le c K _ _ _ _ _ (Nat.mul_le_mul (by have := hug_le a; omega)
      (by have := huf_le a; omega)) (hK a)
  · exact final_space_le c K _ _ (hK a)

-- vendored: `length_encNat_pow_le` is the shared lemma of `Internal/BinarySizeFacts`
lemma log_time_le (c M A N S ℓ : ℕ) (h : S + 1 ≤ M * ℓ) :
    c * (A * (N + 1) ^ 2 * (S + 1) ^ 3) ≤ c * M ^ 3 * (A * (N + 1) ^ 2 * ℓ ^ 3) := by
  have h₁ := Nat.pow_le_pow_left h 3
  calc _ ≤ c * (A * (N + 1) ^ 2 * (M * ℓ) ^ 3) := by gcongr
    _ = _ := by ring

lemma log_space_le (c M S ℓ : ℕ) (h : S + 1 ≤ M * ℓ) : c * (S + 1) ≤ c * M ^ 3 * ℓ := by
  have : M ≤ M ^ 3 := Nat.le_self_pow (by norm_num) _
  calc _ ≤ c * (M * ℓ) := Nat.mul_le_mul_left c h
    _ ≤ c * (M ^ 3 * ℓ) := by gcongr
    _ = _ := by ring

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
    have e : M * (encNat ((encIn a).length + 1)).length =
        kf * (encNat ((encIn a).length + 1)).length +
          kg * ((d + 1) * (encNat ((encIn a).length + 1)).length) +
          (d + 1) * (encNat ((encIn a).length + 1)).length +
          3 * (encNat ((encIn a).length + 1)).length := by
      simp only [M]
      ring
    omega
  exact ⟨c * M ^ 3, h.mono (fun a => log_time_le c M _ _ _ _ (hM a))
    fun a => log_space_le c M _ _ (hM a)⟩

end Turing.MultiTapeTM
