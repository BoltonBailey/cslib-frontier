/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Nondeterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-!
# Exact-space virtual input-tape simulations for delimited words

Two input-tape transformers for binary multi-tape Turing machines (`MultiTapeNTM` and
`MultiTapeTM`) that simulate framed inputs directly on the read-only input tape without copying to
work tapes, preserving visited-cell workspace exactly (even for `O(1)` or `0` space) and
preserving time up to a constant factor:

* **Removing empty-suffix framing (`simDelimitedEmpty`):** simulates a machine expecting
  `delimit u` directly on `u` in exact 1-to-1 lockstep (identical time `T` and identical space
  `S`), using a 3-state finite phase tracking marker vs. data positions.
* **Simulating on a framed prefix (`simOnDelimitedPrefix`):** simulates a machine expecting `u` on
  `delimit u ++ v` for an arbitrary unread suffix `v` within time `4 * T + 2` and identical space
  `S`, treating the framing terminator `false` as the virtual right end-of-input.

## Main definitions

* `Turing.DelimitPhase`, `Turing.MultiTapeNTM.simDelimitedEmpty`,
  `Turing.MultiTapeTM.simDelimitedEmpty`: lockstep virtual-`delimit` simulator.
* `Turing.PrefixSimState`, `Turing.MultiTapeNTM.simOnDelimitedPrefix`,
  `Turing.MultiTapeTM.simOnDelimitedPrefix`: exact-space framed-prefix simulator.
* `Turing.FirstBitAfterFrameState`, `Turing.firstBitAfterFrameTM`: zero-space first-bit reader
  past a delimited prefix.

## Main results

* `Turing.MultiTapeTM.simDelimitedEmpty_computesInTimeAndSpace`,
  `Turing.MultiTapeNTM.simDelimitedEmpty_decidesInTime`: exact time and space preservation for
  `simDelimitedEmpty`.
* `Turing.MultiTapeTM.simOnDelimitedPrefix_computesInTimeAndSpace`,
  `Turing.MultiTapeNTM.simOnDelimitedPrefix_decidesInTime`: `4 * T + 2` time and exact space
  preservation for `simOnDelimitedPrefix`.
* `Turing.firstBitAfterFrameTM_computesInTimeAndSpace`: linear-time, zero-space first-bit reading
  after a delimited prefix.
-/

public section

namespace Turing

open MultiTapeTM

/-! ### 1. Lockstep simulation of `delimit u` over `u` -/

/-- Finite input-head phase for simulating a machine on `delimit u` directly on `u`:
`marker` sits at odd positions `2 * p - 1`, `dataOrLeft` at even positions `2 * p`, and
`rightEnd` at the right blank `2 * |u| + 2`. -/
inductive DelimitPhase
  /-- Positioned at a framing marker (`true` before a data bit, or final `false`). -/
  | marker
  /-- Positioned at a data bit or the left input boundary (`pos = 0`). -/
  | dataOrLeft
  /-- Positioned at the right input boundary beyond the final `false`. -/
  | rightEnd
  deriving DecidableEq

instance : Finite DelimitPhase :=
  Finite.of_injective
    (fun p => match p with | .marker => (0 : Fin 3) | .dataOrLeft => 1 | .rightEnd => 2)
    (fun a b h => by cases a <;> cases b <;> simp_all)

private def delimitVirtualSym (ph : DelimitPhase) (inp : Option Bool) : Option Bool :=
  match ph, inp with
  | .marker, some _ => some true
  | .marker, none => some false
  | .dataOrLeft, b => b
  | .rightEnd, _ => none

private def delimitNextPhase (ph : DelimitPhase) (inp : Option Bool) (dir : SignType) :
    DelimitPhase × SignType :=
  match ph, inp, dir with
  | .marker, some _, 0 => (.marker, 0)
  | .marker, some _, 1 => (.dataOrLeft, 0)
  | .marker, some _, -1 => (.dataOrLeft, -1)
  | .marker, none, 0 => (.marker, 0)
  | .marker, none, 1 => (.rightEnd, 0)
  | .marker, none, -1 => (.dataOrLeft, -1)
  | .dataOrLeft, none, 1 => (.marker, 1)
  | .dataOrLeft, none, _ => (.dataOrLeft, 0)
  | .dataOrLeft, some _, 0 => (.dataOrLeft, 0)
  | .dataOrLeft, some _, -1 => (.marker, 0)
  | .dataOrLeft, some _, 1 => (.marker, 1)
  | .rightEnd, _, -1 => (.marker, 0)
  | .rightEnd, _, _ => (.rightEnd, 0)

private def delimitAdaptAction {k : ℕ} {State : Type*} (ph : DelimitPhase) (inp : Option Bool)
    (a : Action k Bool State) : Action k Bool (State × DelimitPhase) :=
  let (ph', dir') := delimitNextPhase ph inp a.inputTape
  { inputTape := dir'
    workTapes := a.workTapes
    output := a.output
    state := a.state.map (·, ph') }

/-- Lockstep nondeterministic simulator running `ntm` on virtual input `delimit u` when given
physical input `u`, with identical work tapes, time, and space. -/
def MultiTapeNTM.simDelimitedEmpty {k : ℕ} {State : Type*} (ntm : MultiTapeNTM k Bool State) :
    MultiTapeNTM k Bool (State × DelimitPhase) where
  q₀ := (ntm.q₀, .marker)
  Tr qp inp work a' :=
    ∃ a, ntm.Tr qp.1 (delimitVirtualSym qp.2 inp) work a ∧
      a' = delimitAdaptAction qp.2 inp a

private lemma simDelimitedEmpty_isDeterministic {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k Bool State) :
    tm.toMultiTapeNTM.simDelimitedEmpty.IsDeterministic := by
  intro ⟨q, ph⟩ inp work
  refine ⟨delimitAdaptAction ph inp (tm.tr q (delimitVirtualSym ph inp) work),
    ⟨tm.tr q (delimitVirtualSym ph inp) work, tm.tr_iff.mpr rfl, rfl⟩, ?_⟩
  rintro a' ⟨a, ha, rfl⟩
  rw [tm.tr_iff.mp ha]

/-- Lockstep deterministic simulator running `tm` on virtual input `delimit u` when given physical
input `u`, with identical work tapes, time, and space. -/
def MultiTapeTM.simDelimitedEmpty {k : ℕ} {State : Type*} (tm : MultiTapeTM k Bool State) :
    MultiTapeTM k Bool (State × DelimitPhase) :=
  ⟨tm.toMultiTapeNTM.simDelimitedEmpty, simDelimitedEmpty_isDeterministic tm⟩

private def delimitVirtualPos (n : ℕ) (p : Fin (n + 2)) (ph : DelimitPhase) : ℕ :=
  match ph with
  | .marker => 2 * p.val - 1
  | .dataOrLeft => 2 * p.val
  | .rightEnd => 2 * n + 2

private structure DelimitMatch {k : ℕ} {State : Type*} {u : List Bool}
    (c : Cfg k Bool (State × DelimitPhase) u) (d : Cfg k Bool State (delimit u)) : Prop where
  workTapes : c.workTapes = d.workTapes
  workTapePos : c.workTapePos = d.workTapePos
  output : c.output = d.output
  ctrl : match c.state with
    | none => d.state = none
    | some (q, ph) =>
        d.state = some q ∧ d.inputPos.val = delimitVirtualPos u.length c.inputPos ph ∧
        (ph = .marker → 1 ≤ c.inputPos.val) ∧
        (ph = .dataOrLeft → c.inputPos.val ≤ u.length) ∧
        (ph = .rightEnd → c.inputPos.val = u.length + 1)

private lemma delimitMatch_halted_iff {k : ℕ} {State : Type*} {u : List Bool}
    {c : Cfg k Bool (State × DelimitPhase) u} {d : Cfg k Bool State (delimit u)}
    (hm : DelimitMatch c d) : c.Halted ↔ d.Halted := by
  have h := hm.ctrl
  cases hc : c.state with
  | none =>
    rw [hc] at h
    simp [Cfg.Halted, hc, h]
  | some qp =>
    rw [hc] at h
    simp [Cfg.Halted, hc, h.1]

private lemma delimitMatch_inputSymbol {k : ℕ} {State : Type*} {u : List Bool}
    {c : Cfg k Bool (State × DelimitPhase) u} {d : Cfg k Bool State (delimit u)}
    {q : State} {ph : DelimitPhase} (hm : DelimitMatch c d) (hc : c.state = some (q, ph)) :
    delimitVirtualSym ph c.inputSymbol = d.inputSymbol := by
  have hctrl := hm.ctrl
  rw [hc] at hctrl
  obtain ⟨-, hpos, h1, h2, h3⟩ := hctrl
  rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt, hpos]
  cases ph with
  | marker =>
    have hp1 : 1 ≤ c.inputPos.val := h1 rfl
    have hlt := c.inputPos.isLt
    by_cases hle : c.inputPos.val ≤ u.length
    · have hi : c.inputPos.val - 1 < u.length := by omega
      have hsym : inputAt u c.inputPos.val = some u[c.inputPos.val - 1] := by
        simp [inputAt, show c.inputPos.val ≠ 0 by omega, hi]
      rw [hsym, delimitVirtualSym, delimitVirtualPos, inputAt]
      simp only [show 2 * c.inputPos.val - 1 ≠ 0 by omega, ↓reduceIte,
        show 2 * c.inputPos.val - 1 - 1 = 2 * (c.inputPos.val - 1) by omega,
        getElem?_delimit_two_mul hi]
    · have heq : c.inputPos.val = u.length + 1 := by omega
      have hnone : u[u.length]? = none := List.getElem?_eq_none le_rfl
      rw [delimitVirtualPos, heq, inputAt, inputAt]
      simp only [show u.length + 1 ≠ 0 by omega, show 2 * (u.length + 1) - 1 ≠ 0 by omega,
        ↓reduceIte, Nat.add_sub_cancel, hnone, delimitVirtualSym,
        show 2 * (u.length + 1) - 1 - 1 = 2 * u.length by omega, getElem?_delimit_two_mul_length u]
  | dataOrLeft =>
    have hle : c.inputPos.val ≤ u.length := h2 rfl
    cases hval : c.inputPos.val with
    | zero => simp [inputAt, delimitVirtualSym, delimitVirtualPos, hval]
    | succ i =>
      have hi : i < u.length := by omega
      rw [delimitVirtualSym, delimitVirtualPos, hval, inputAt, inputAt]
      simp only [Nat.succ_ne_zero, ↓reduceIte, show 2 * (i + 1) ≠ 0 by omega,
        show i + 1 - 1 = i by omega, show 2 * (i + 1) - 1 = 2 * i + 1 by omega,
        getElem?_delimit_two_mul_add_one hi]
  | rightEnd =>
    have hnone : (delimit u)[2 * u.length + 1]? = none :=
      List.getElem?_eq_none (by rw [length_delimit])
    rw [delimitVirtualSym, delimitVirtualPos, inputAt]
    simp only [show 2 * u.length + 2 ≠ 0 by omega, ↓reduceIte,
      show 2 * u.length + 2 - 1 = 2 * u.length + 1 by omega, hnone]

private lemma delimitMatch_apply {k : ℕ} {State : Type*} {u : List Bool}
    {c : Cfg k Bool (State × DelimitPhase) u} {d : Cfg k Bool State (delimit u)}
    {q : State} {ph : DelimitPhase} (hm : DelimitMatch c d) (hc : c.state = some (q, ph))
    (a : Action k Bool State) :
    DelimitMatch ((delimitAdaptAction ph c.inputSymbol a).apply c) (a.apply d) := by
  have hctrl := hm.ctrl
  rw [hc] at hctrl
  obtain ⟨-, hpos, h1, h2, h3⟩ := hctrl
  refine ⟨by simp [Action.apply, delimitAdaptAction, hm.workTapes, hm.workTapePos],
    by simp [Action.apply, delimitAdaptAction, hm.workTapePos],
    by simp [Action.apply, delimitAdaptAction, hm.output], ?_⟩
  cases ha : a.state with
  | none => simp [Action.apply, delimitAdaptAction, ha]
  | some q' =>
    have hplt := c.inputPos.isLt
    have hlen : (delimit u).length = 2 * u.length + 1 := length_delimit u
    have htri : (c.inputPos.val = 0 ∧ c.inputSymbol = none) ∨
        (1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ u.length ∧ ∃ b, c.inputSymbol = some b) ∨
        (c.inputPos.val = u.length + 1 ∧ c.inputSymbol = none) := by
      rw [Cfg.inputSymbol_eq_inputAt, inputAt]
      by_cases h0 : c.inputPos.val = 0
      · exact Or.inl ⟨h0, by simp [h0]⟩
      · by_cases hle : c.inputPos.val ≤ u.length
        · exact Or.inr (Or.inl ⟨by omega, hle, u[c.inputPos.val - 1], by
            simp [h0, show c.inputPos.val - 1 < u.length by omega]⟩)
        · exact Or.inr (Or.inr ⟨by omega, by
            simp [h0, List.getElem?_eq_none (show u.length ≤ c.inputPos.val - 1 by omega)]⟩)
    rcases htri with ⟨h0, hinp⟩ | ⟨hlo, hhi, b, hinp⟩ | ⟨heq, hinp⟩ <;>
      cases ph <;> cases hdir : a.inputTape <;>
      simp only [Action.apply, delimitAdaptAction, ha, hinp, hdir, Option.map_some,
        delimitNextPhase, delimitVirtualPos, val_moveInputPos_eq_moveInputPosNat,
        moveInputPosNat, hpos, hlen, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
        SignType.pos_eq_one, SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one,
        reduceCtorEq, false_implies, forall_const, true_and, and_true] at h1 h2 h3 ⊢ <;>
      omega

private lemma delimitMatch_step_fwd {k : ℕ} {State : Type*} {u : List Bool}
    {ntm : MultiTapeNTM k Bool State}
    {c c' : Cfg k Bool (State × DelimitPhase) u} {d : Cfg k Bool State (delimit u)}
    (hm : DelimitMatch c d) (hstep : ntm.simDelimitedEmpty.Step c c') :
    ∃ d', ntm.Step d d' ∧ DelimitMatch c' d' := by
  cases hc : c.state with
  | none =>
    have hd : d.state = none := by simpa [hc] using hm.ctrl
    rw [MultiTapeNTM.step_of_halt hc] at hstep
    exact ⟨d, (MultiTapeNTM.step_of_halt hd).mpr rfl, hstep ▸ hm⟩
  | some qp =>
    rcases qp with ⟨q, ph⟩
    have hd : d.state = some q := (by simpa [hc] using hm.ctrl : _ ∧ _).1
    simp only [MultiTapeNTM.Step, hc, MultiTapeNTM.simDelimitedEmpty] at hstep
    obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hstep
    have hws : c.workTapeSymbols = d.workTapeSymbols :=
      funext fun _ => by simp only [Cfg.workTapeSymbols, hm.workTapes, hm.workTapePos]
    rw [delimitMatch_inputSymbol hm hc, hws] at ha
    refine ⟨a.apply d, ?_, delimitMatch_apply hm hc a⟩
    simp only [MultiTapeNTM.Step, hd]
    exact ⟨a, ha, rfl⟩

private lemma delimitMatch_step_bwd {k : ℕ} {State : Type*} {u : List Bool}
    {ntm : MultiTapeNTM k Bool State}
    {c : Cfg k Bool (State × DelimitPhase) u} {d d' : Cfg k Bool State (delimit u)}
    (hm : DelimitMatch c d) (hstep : ntm.Step d d') :
    ∃ c', ntm.simDelimitedEmpty.Step c c' ∧ DelimitMatch c' d' := by
  cases hc : c.state with
  | none =>
    have hd : d.state = none := by simpa [hc] using hm.ctrl
    rw [MultiTapeNTM.step_of_halt hd] at hstep
    exact ⟨c, (MultiTapeNTM.step_of_halt hc).mpr rfl, hstep ▸ hm⟩
  | some qp =>
    rcases qp with ⟨q, ph⟩
    have hd : d.state = some q := (by simpa [hc] using hm.ctrl : _ ∧ _).1
    simp only [MultiTapeNTM.Step, hd] at hstep
    obtain ⟨a, ha, rfl⟩ := hstep
    have hws : c.workTapeSymbols = d.workTapeSymbols :=
      funext fun _ => by simp only [Cfg.workTapeSymbols, hm.workTapes, hm.workTapePos]
    rw [← delimitMatch_inputSymbol hm hc, ← hws] at ha
    refine ⟨(delimitAdaptAction ph c.inputSymbol a).apply c, ?_, delimitMatch_apply hm hc a⟩
    simp only [MultiTapeNTM.Step, hc, MultiTapeNTM.simDelimitedEmpty]
    exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩

private lemma delimitMatch_init {k : ℕ} {State : Type*} (ntm : MultiTapeNTM k Bool State)
    (u : List Bool) :
    DelimitMatch (ntm.simDelimitedEmpty.initCfg u) (ntm.initCfg (delimit u)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [MultiTapeNTM.initCfg, MultiTapeNTM.simDelimitedEmpty, Cfg.init, delimitVirtualPos]

private lemma exists_compPath_delimit_fwd {k : ℕ} {State : Type*} {u : List Bool}
    {ntm : MultiTapeNTM k Bool State} (p : ntm.simDelimitedEmpty.ComputationPath u) :
    ∃ q : ntm.ComputationPath (delimit u),
      q.time = p.time ∧ DelimitMatch p.last q.last ∧
      MultiTapeNTM.RunPath.space p.toRunPath ≤ MultiTapeNTM.RunPath.space q.toRunPath := by
  suffices h : ∀ (r : ntm.simDelimitedEmpty.RunPath u) (d₀ : Cfg k Bool State (delimit u)),
      DelimitMatch r.head d₀ → ∃ q : ntm.RunPath (delimit u),
        q.head = d₀ ∧ q.length = r.length ∧ DelimitMatch r.last q.last ∧
        ∀ c ∈ r, ∃ d ∈ q, c.workTapePos = d.workTapePos by
    obtain ⟨q, hhead, hlen, hlast, hpos⟩ :=
      h p.toRunPath _ (p.head_eq.symm ▸ delimitMatch_init ntm u)
    refine ⟨⟨q, hhead⟩, hlen, hlast,
      MultiTapeNTM.RunPath.space_le_sum_card p.toRunPath
        (S := MultiTapeNTM.RunPath.visitedByTapeHead q) fun c hc i => ?_⟩
    obtain ⟨d, hd, hwp⟩ := hpos c hc
    exact (MultiTapeNTM.RunPath.mem_visitedByTapeHead q).mpr ⟨d, hd, congrFun hwp.symm i⟩
  intro r
  induction r using RelSeries.inductionOn' with
  | singleton c =>
    intro d₀ h₀
    refine ⟨RelSeries.singleton _ d₀, rfl, rfl, h₀, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨d₀, ⟨0, rfl⟩, h₀.workTapePos⟩
  | snoc r c hstep ih =>
    intro d₀ h₀
    obtain ⟨q, hhead, hlen, hlast, hpos⟩ := ih d₀ h₀
    obtain ⟨d', hdstep, hmatch'⟩ := delimitMatch_step_fwd hlast hstep
    refine ⟨q.snoc d' hdstep, by simpa using hhead, by simp [hlen], by simpa using hmatch',
      fun x hx => ?_⟩
    rcases RelSeries.mem_snoc.mp hx with hx | rfl
    · obtain ⟨d, hd, hwp⟩ := hpos x hx
      exact ⟨d, RelSeries.mem_snoc.mpr (Or.inl hd), hwp⟩
    · exact ⟨d', RelSeries.mem_snoc.mpr (Or.inr rfl), hmatch'.workTapePos⟩

private lemma exists_compPath_delimit_bwd {k : ℕ} {State : Type*} {u : List Bool}
    {ntm : MultiTapeNTM k Bool State} (q : ntm.ComputationPath (delimit u)) :
    ∃ p : ntm.simDelimitedEmpty.ComputationPath u,
      p.time = q.time ∧ DelimitMatch p.last q.last := by
  suffices h : ∀ (r : ntm.RunPath (delimit u)) (c₀ : Cfg k Bool (State × DelimitPhase) u),
      DelimitMatch c₀ r.head → ∃ p : ntm.simDelimitedEmpty.RunPath u,
        p.head = c₀ ∧ p.length = r.length ∧ DelimitMatch p.last r.last by
    obtain ⟨p, hhead, hlen, hlast⟩ := h q.toRunPath _ (q.head_eq.symm ▸ delimitMatch_init ntm u)
    exact ⟨⟨p, hhead⟩, hlen, hlast⟩
  intro r
  induction r using RelSeries.inductionOn' with
  | singleton d =>
    intro c₀ h₀
    exact ⟨RelSeries.singleton _ c₀, rfl, rfl, h₀⟩
  | snoc r d hstep ih =>
    intro c₀ h₀
    obtain ⟨p, hhead, hlen, hlast⟩ := ih c₀ h₀
    obtain ⟨c', hcstep, hmatch'⟩ := delimitMatch_step_bwd hlast hstep
    exact ⟨p.snoc c' hcstep, by simpa using hhead, by simp [hlen], by simpa using hmatch'⟩

/-- `tm.simDelimitedEmpty` preserves exact time and exact space when simulating `delimit u` on
`u`. -/
theorem MultiTapeTM.simDelimitedEmpty_computesInTimeAndSpace {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k Bool State) {u out : List Bool} {T S : ℕ}
    (h : tm.ComputesInTimeAndSpace (delimit u) out T S) :
    tm.simDelimitedEmpty.ComputesInTimeAndSpace u out T S := by
  have hrun : ∀ t, DelimitMatch (tm.simDelimitedEmpty.runFrom
      (tm.simDelimitedEmpty.initCfg u) t) (tm.runFrom (tm.initCfg (delimit u)) t) := by
    intro t
    induction t with
    | zero => exact delimitMatch_init tm.toMultiTapeNTM u
    | succ t ih =>
      rw [runFrom_succ, runFrom_succ]
      obtain ⟨d', hdstep, hmatch'⟩ :=
        delimitMatch_step_fwd ih (tm.simDelimitedEmpty.step_iff.mpr rfl)
      rw [← tm.step_iff.mp hdstep] at hmatch'
      exact hmatch'
  obtain ⟨⟨t, hhalt, hout⟩, htime, hspace⟩ := h
  refine ⟨⟨t, (delimitMatch_halted_iff (hrun t)).mpr hhalt, (hrun t).output.trans hout⟩,
    fun p hp => ?_, fun p => ?_⟩
  · obtain ⟨q, hqlen, hlast, -⟩ := exists_compPath_delimit_fwd p
    exact (delimitMatch_halted_iff hlast).mpr (htime q (hqlen.symm ▸ hp))
  · obtain ⟨q, -, -, hsp⟩ := exists_compPath_delimit_fwd p
    exact hsp.trans (hspace q)

/-- `ntm.simDelimitedEmpty` decides `A` on `enc` in the exact same time bound as `ntm` on
`delimit (enc x)`. -/
theorem MultiTapeNTM.simDelimitedEmpty_decidesInTime {k : ℕ} {State : Type*} {α : Type*}
    {enc : α ↪ List Bool} {A : Set α} {t : α → ℕ} {ntm : MultiTapeNTM k Bool State}
    (h : ∀ x, ntm.RunsInTime (delimit (enc x)) (t x) ∧ (x ∈ A ↔ ntm.Accepts (delimit (enc x)))) :
    ntm.simDelimitedEmpty.DecidesInTime enc A t := by
  intro x
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨q, hqlen, hlast, -⟩ := exists_compPath_delimit_fwd p
    exact (delimitMatch_halted_iff hlast).mpr ((h x).1 q (hqlen.symm ▸ hp))
  · rw [(h x).2]
    constructor
    · rintro ⟨q, hqhalt, hqout⟩
      obtain ⟨p, -, hlast⟩ := exists_compPath_delimit_bwd q
      exact ⟨p, (delimitMatch_halted_iff hlast).mpr hqhalt, hlast.output.trans hqout⟩
    · rintro ⟨p, hphalt, hpout⟩
      obtain ⟨q, -, hlast, -⟩ := exists_compPath_delimit_fwd p
      exact ⟨q, (delimitMatch_halted_iff hlast).mp hphalt, hlast.output.symm.trans hpout⟩

/-! ### 2. Exact-space simulation of `u` over `delimit u ++ v` -/

/-- Control state for simulating a machine expecting `u` directly on `delimit u ++ v` without
copying `u` to work tapes or reading `v`. -/
inductive PrefixSimState (State : Type*)
  /-- Aligned on a marker cell (`2 * pos - 1`) or the left blank (`0`). -/
  | ready (q : State)
  /-- Stepped onto the data cell (`2 * pos`) to read `u[pos - 1]`. -/
  | readData (q : State)
  /-- First left step when moving virtually left from a data cell. -/
  | stepLeft2 (q : State)
  /-- Final left step aligning back to `0` or `2 * pos - 1`. -/
  | moveLeft (q : State)
  deriving DecidableEq

instance {State : Type*} [Finite State] : Finite (PrefixSimState State) := by
  let _ := Fintype.ofFinite State
  exact Finite.of_injective
    (fun s => match s with
      | .ready q => ((0 : Fin 4), q)
      | .readData q => (1, q)
      | .stepLeft2 q => (2, q)
      | .moveLeft q => (3, q))
    (fun a b h => by cases a <;> cases b <;> simp_all)

private def prefixStayAction {k : ℕ} {State : Type*} (dir : SignType)
    (st : PrefixSimState State) : Action k Bool (PrefixSimState State) :=
  { inputTape := dir
    workTapes := fun _ => (none, 0)
    output := none
    state := some st }

private def prefixAdaptAtEnd {k : ℕ} {State : Type*} (isRight : Bool)
    (a : Action k Bool State) : Action k Bool (PrefixSimState State) :=
  if isRight then
    match a.inputTape, a.state with
    | -1, some q' =>
      { inputTape := -1, workTapes := a.workTapes, output := a.output
        state := some (.moveLeft q') }
    | _, st =>
      { inputTape := 0, workTapes := a.workTapes, output := a.output, state := st.map .ready }
  else
    { inputTape := match a.inputTape with | 1 => 1 | _ => 0
      workTapes := a.workTapes
      output := a.output
      state := a.state.map .ready }

private def prefixAdaptRead {k : ℕ} {State : Type*} (a : Action k Bool State) :
    Action k Bool (PrefixSimState State) :=
  match a.state with
  | none =>
    { inputTape := 0, workTapes := a.workTapes, output := a.output, state := none }
  | some q' =>
    match a.inputTape with
    | 1 =>
      { inputTape := 1, workTapes := a.workTapes, output := a.output, state := some (.ready q') }
    | 0 =>
      { inputTape := -1, workTapes := a.workTapes, output := a.output, state := some (.ready q') }
    | -1 =>
      { inputTape := -1, workTapes := a.workTapes, output := a.output
        state := some (.stepLeft2 q') }

/-- Exact-space nondeterministic simulator running `ntm` on virtual input `u` when given physical
input `delimit u ++ v` for an arbitrary unread suffix `v`. -/
def MultiTapeNTM.simOnDelimitedPrefix {k : ℕ} {State : Type*} (ntm : MultiTapeNTM k Bool State) :
    MultiTapeNTM k Bool (PrefixSimState State) where
  q₀ := .ready ntm.q₀
  Tr s inp work a' :=
    match s with
    | .ready q =>
      match inp with
      | none => ∃ a, ntm.Tr q none work a ∧ a' = prefixAdaptAtEnd false a
      | some false => ∃ a, ntm.Tr q none work a ∧ a' = prefixAdaptAtEnd true a
      | some true => a' = prefixStayAction 1 (.readData q)
    | .readData q =>
      ∃ a, ntm.Tr q inp work a ∧ a' = prefixAdaptRead a
    | .stepLeft2 q => a' = prefixStayAction (-1) (.moveLeft q)
    | .moveLeft q =>
      match inp with
      | none => a' = prefixStayAction 0 (.ready q)
      | some _ => a' = prefixStayAction (-1) (.ready q)

private lemma simOnDelimitedPrefix_isDeterministic {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k Bool State) :
    tm.toMultiTapeNTM.simOnDelimitedPrefix.IsDeterministic := by
  intro s inp work
  cases s with
  | ready q =>
    cases inp with
    | none =>
      refine ⟨prefixAdaptAtEnd false (tm.tr q none work),
        ⟨tm.tr q none work, tm.tr_iff.mpr rfl, rfl⟩, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      rw [tm.tr_iff.mp ha]
    | some b =>
      cases b
      · refine ⟨prefixAdaptAtEnd true (tm.tr q none work),
          ⟨tm.tr q none work, tm.tr_iff.mpr rfl, rfl⟩, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        rw [tm.tr_iff.mp ha]
      · exact ⟨prefixStayAction 1 (.readData q), rfl, fun _ h => h⟩
  | readData q =>
    refine ⟨prefixAdaptRead (tm.tr q inp work), ⟨tm.tr q inp work, tm.tr_iff.mpr rfl, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    rw [tm.tr_iff.mp ha]
  | stepLeft2 q => exact ⟨prefixStayAction (-1) (.moveLeft q), rfl, fun _ h => h⟩
  | moveLeft q =>
    cases inp with
    | none => exact ⟨prefixStayAction 0 (.ready q), rfl, fun _ h => h⟩
    | some _ => exact ⟨prefixStayAction (-1) (.ready q), rfl, fun _ h => h⟩

/-- Exact-space deterministic simulator running `tm` on virtual input `u` when given physical input
`delimit u ++ v` for an arbitrary unread suffix `v`. -/
def MultiTapeTM.simOnDelimitedPrefix {k : ℕ} {State : Type*} (tm : MultiTapeTM k Bool State) :
    MultiTapeTM k Bool (PrefixSimState State) :=
  ⟨tm.toMultiTapeNTM.simOnDelimitedPrefix, simOnDelimitedPrefix_isDeterministic tm⟩

private def prefixPos (pos : ℕ) : ℕ :=
  if pos = 0 then 0 else 2 * pos - 1

private def prefixCredit {State : Type*} : Option (PrefixSimState State) → ℕ
  | none => 0
  | some (.ready _) => 1
  | some (.readData _) => 0
  | some (.stepLeft2 _) => 3
  | some (.moveLeft _) => 2

private structure PrefixMatch {k : ℕ} {State : Type*} {u v : List Bool}
    (c : Cfg k Bool State u)
    (c' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)) : Prop where
  workTapes : c'.workTapes = c.workTapes
  workTapePos : c'.workTapePos = c.workTapePos
  output : c'.output = c.output
  ctrl : match c'.state with
    | none => c.state = none
    | some (.ready q) => c.state = some q ∧ c'.inputPos.val = prefixPos c.inputPos.val
    | some (.readData q) =>
        c.state = some q ∧ 1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ u.length ∧
        c'.inputPos.val = 2 * c.inputPos.val
    | some (.stepLeft2 q) =>
        c.state = some q ∧ c.inputPos.val < u.length ∧
        c'.inputPos.val = 2 * c.inputPos.val + 1
    | some (.moveLeft q) =>
        c.state = some q ∧ c.inputPos.val ≤ u.length ∧
        c'.inputPos.val = 2 * c.inputPos.val

private lemma prefixMatch_halted_iff {k : ℕ} {State : Type*} {u v : List Bool}
    {c : Cfg k Bool State u} {c' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)}
    (hm : PrefixMatch c c') : c'.Halted ↔ c.Halted := by
  have h := hm.ctrl
  cases hc' : c'.state with
  | none =>
    rw [hc'] at h
    simp [Cfg.Halted, hc', h]
  | some s =>
    cases s <;>
    · rw [hc'] at h
      simp [Cfg.Halted, hc', h.1]

private lemma inputSymbol_delimit_append_at {k : ℕ} {State : Type*} {u v : List Bool}
    (c' : Cfg k Bool State (delimit u ++ v)) {p : ℕ} (hp : c'.inputPos.val = p) :
    (p = 0 → c'.inputSymbol = none) ∧
    (∀ i, (hi : i < u.length) → p = 2 * i + 1 → c'.inputSymbol = some true) ∧
    (∀ i, (hi : i < u.length) → p = 2 * i + 2 → c'.inputSymbol = some u[i]) ∧
    (p = 2 * u.length + 1 → c'.inputSymbol = some false) := by
  have hlen : (delimit u).length = 2 * u.length + 1 := length_delimit u
  rw [Cfg.inputSymbol_eq_inputAt, hp]
  refine ⟨fun h0 => by simp [inputAt, h0], fun i hi h2 => ?_, fun i hi h2 => ?_, fun h2 => ?_⟩
  · rw [inputAt]
    simp only [show p ≠ 0 by omega, ↓reduceIte, show p - 1 = 2 * i by omega]
    rw [List.getElem?_append_left (by omega), getElem?_delimit_two_mul hi]
  · rw [inputAt]
    simp only [show p ≠ 0 by omega, ↓reduceIte, show p - 1 = 2 * i + 1 by omega]
    rw [List.getElem?_append_left (by omega), getElem?_delimit_two_mul_add_one hi,
      List.getElem?_eq_getElem hi]
  · rw [inputAt]
    simp only [show p ≠ 0 by omega, ↓reduceIte, show p - 1 = 2 * u.length by omega]
    rw [List.getElem?_append_left (by omega), getElem?_delimit_two_mul_length u]

private lemma PrefixMatch.workTapeSymbols {k : ℕ} {State : Type*} {u v : List Bool}
    {c : Cfg k Bool State u} {c' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)}
    (hm : PrefixMatch c c') : c'.workTapeSymbols = c.workTapeSymbols :=
  funext fun _ => by simp only [Cfg.workTapeSymbols, hm.workTapes, hm.workTapePos]

private lemma PrefixMatch.apply_prefixStayAction {k : ℕ} {State : Type*} {u v : List Bool}
    {c : Cfg k Bool State u} {c' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)}
    (hm : PrefixMatch c c') (dir : SignType) (st : PrefixSimState State)
    (hctrl : match st with
      | .ready q => c.state = some q ∧ (moveInputPos c'.inputPos dir).val = prefixPos c.inputPos.val
      | .readData q =>
          c.state = some q ∧ 1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ u.length ∧
          (moveInputPos c'.inputPos dir).val = 2 * c.inputPos.val
      | .stepLeft2 q =>
          c.state = some q ∧ c.inputPos.val < u.length ∧
          (moveInputPos c'.inputPos dir).val = 2 * c.inputPos.val + 1
      | .moveLeft q =>
          c.state = some q ∧ c.inputPos.val ≤ u.length ∧
          (moveInputPos c'.inputPos dir).val = 2 * c.inputPos.val) :
    PrefixMatch c ((prefixStayAction dir st).apply c') :=
  ⟨by simp [Action.apply, prefixStayAction, hm.workTapes],
    by simp [Action.apply, prefixStayAction, hm.workTapePos],
    by simp [Action.apply, prefixStayAction, hm.output],
    by cases st <;> simpa only [Action.apply, prefixStayAction] using hctrl⟩

private lemma prefixMatch_inputSymbol_at {k : ℕ} {State : Type*} {u : List Bool}
    (c : Cfg k Bool State u) :
    (c.inputPos.val = 0 → c.inputSymbol = none) ∧
    (∀ (_ : 1 ≤ c.inputPos.val) (hle : c.inputPos.val ≤ u.length),
      c.inputSymbol = some (u[c.inputPos.val - 1]'(by omega))) ∧
    (c.inputPos.val = u.length + 1 → c.inputSymbol = none) := by
  refine ⟨fun h0 => by simp [Cfg.inputSymbol_eq_inputAt, inputAt, h0], fun h1 hle => ?_,
    fun heq => ?_⟩
  · rw [Cfg.inputSymbol_eq_inputAt, inputAt]
    simp [show c.inputPos.val ≠ 0 by omega,
      List.getElem?_eq_getElem (show c.inputPos.val - 1 < u.length by omega)]
  · rw [Cfg.inputSymbol_eq_inputAt, inputAt]
    simp [show c.inputPos.val ≠ 0 by omega,
      List.getElem?_eq_none (show u.length ≤ c.inputPos.val - 1 by omega)]

private lemma prefixMatch_apply_atEnd {k : ℕ} {State : Type*} {u v : List Bool}
    {c : Cfg k Bool State u} {c' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)}
    {q : State} (hm : PrefixMatch c c') (hc' : c'.state = some (.ready q))
    (isRight : Bool) (hpos : if isRight then c.inputPos.val = u.length + 1 else c.inputPos.val = 0)
    (a : Action k Bool State) :
    PrefixMatch (a.apply c) ((prefixAdaptAtEnd isRight a).apply c') := by
  have hctrl := hm.ctrl
  rw [hc'] at hctrl
  have hcp := hctrl.2
  have hlen : (delimit u ++ v).length = 2 * u.length + 1 + v.length := by
    rw [List.length_append, length_delimit]
  rcases a with ⟨dir, wt, out, st⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases isRight <;> cases dir <;> cases st <;>
      simp [Action.apply, prefixAdaptAtEnd, hm.workTapes, hm.workTapePos]
  · cases isRight <;> cases dir <;> cases st <;>
      simp [Action.apply, prefixAdaptAtEnd, hm.workTapePos]
  · cases isRight <;> cases dir <;> cases st <;>
      simp [Action.apply, prefixAdaptAtEnd, hm.output]
  · cases isRight <;> cases st <;> cases dir <;>
      simp only [Bool.false_eq_true, ↓reduceIte, prefixAdaptAtEnd, Action.apply,
        Option.map_none, Option.map_some, val_moveInputPos_eq_moveInputPosNat, moveInputPosNat,
        prefixPos, hcp, hlen, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
        SignType.pos_eq_one, SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one,
        true_and] at hpos ⊢ <;>
      split_ifs <;> omega

private lemma prefixMatch_apply_read {k : ℕ} {State : Type*} {u v : List Bool}
    {c : Cfg k Bool State u} {c' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)}
    {q : State} (hm : PrefixMatch c c') (hc' : c'.state = some (.readData q))
    (a : Action k Bool State) :
    PrefixMatch (a.apply c) ((prefixAdaptRead a).apply c') := by
  have hctrl := hm.ctrl
  rw [hc'] at hctrl
  obtain ⟨-, h1, hle, hcp⟩ := hctrl
  have hlen : (delimit u ++ v).length = 2 * u.length + 1 + v.length := by
    rw [List.length_append, length_delimit]
  rcases a with ⟨dir, wt, out, st⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases st <;> cases dir <;>
      simp [Action.apply, prefixAdaptRead, hm.workTapes, hm.workTapePos]
  · cases st <;> cases dir <;>
      simp [Action.apply, prefixAdaptRead, hm.workTapePos]
  · cases st <;> cases dir <;>
      simp [Action.apply, prefixAdaptRead, hm.output]
  · cases st <;> cases dir <;>
      simp only [prefixAdaptRead, Action.apply, val_moveInputPos_eq_moveInputPosNat,
        moveInputPosNat, prefixPos, hcp, hlen, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
        SignType.pos_eq_one, SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one,
        true_and] <;>
      (try split_ifs) <;> omega

private lemma prefixMatch_step_aux {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State} {c : Cfg k Bool State u}
    {c' c'' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)}
    (hm : PrefixMatch c c')
    (haux : (∃ q, c'.state = some (.ready q) ∧ 1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ u.length) ∨
      (∃ q, c'.state = some (.stepLeft2 q)) ∨ (∃ q, c'.state = some (.moveLeft q)))
    (hstep : ntm.simOnDelimitedPrefix.Step c' c'') :
    PrefixMatch c c'' ∧ prefixCredit c''.state + 1 = prefixCredit c'.state := by
  have hlen : (delimit u ++ v).length = 2 * u.length + 1 + v.length := by
    rw [List.length_append, length_delimit]
  have hctrl := hm.ctrl
  rcases haux with ⟨q, hc', h1, hle⟩ | ⟨q, hc'⟩ | ⟨q, hc'⟩
  · rw [hc'] at hctrl
    have hs1 : c'.inputSymbol = some true :=
      (inputSymbol_delimit_append_at c' hctrl.2).2.1 (c.inputPos.val - 1) (by omega) (by
        simp only [prefixPos, show c.inputPos.val ≠ 0 by omega, ↓reduceIte]
        omega)
    simp only [MultiTapeNTM.Step, hc', MultiTapeNTM.simOnDelimitedPrefix, hs1] at hstep
    obtain ⟨_, rfl, rfl⟩ := hstep
    refine ⟨hm.apply_prefixStayAction 1 (.readData q) ?_, by simp [Action.apply, prefixStayAction,
      prefixCredit, hc']⟩
    simp only [hctrl.1, true_and, val_moveInputPos_eq_moveInputPosNat, moveInputPosNat, hctrl.2,
      prefixPos, show c.inputPos.val ≠ 0 by omega, ↓reduceIte, hlen, SignType.coe_one]
    omega
  · rw [hc'] at hctrl
    simp only [MultiTapeNTM.Step, hc', MultiTapeNTM.simOnDelimitedPrefix] at hstep
    obtain ⟨_, rfl, rfl⟩ := hstep
    refine ⟨hm.apply_prefixStayAction (-1) (.moveLeft q) ?_, by simp [Action.apply,
      prefixStayAction, prefixCredit, hc']⟩
    simp only [hctrl.1, true_and, val_moveInputPos_eq_moveInputPosNat, moveInputPosNat, hctrl.2.2,
      hlen, SignType.coe_neg_one]
    omega
  · rw [hc'] at hctrl
    simp only [MultiTapeNTM.Step, hc', MultiTapeNTM.simOnDelimitedPrefix] at hstep
    have hsym := inputSymbol_delimit_append_at c' hctrl.2.2
    by_cases h0 : c.inputPos.val = 0
    · rw [hsym.1 (by omega)] at hstep
      obtain ⟨_, rfl, rfl⟩ := hstep
      exact ⟨hm.apply_prefixStayAction 0 (.ready q) (by simp [hctrl.1, prefixPos, h0, hctrl.2.2]),
        by simp [Action.apply, prefixStayAction, prefixCredit, hc']⟩
    · rw [hsym.2.2.1 (c.inputPos.val - 1) (by omega) (by omega)] at hstep
      obtain ⟨_, rfl, rfl⟩ := hstep
      refine ⟨hm.apply_prefixStayAction (-1) (.ready q) ?_, by simp [Action.apply,
        prefixStayAction, prefixCredit, hc']⟩
      simp only [hctrl.1, true_and, val_moveInputPos_eq_moveInputPosNat, moveInputPosNat, hctrl.2.2,
        prefixPos, h0, ↓reduceIte, hlen, SignType.coe_neg_one]
      omega

private lemma exists_atEnd_of_not_mid {k : ℕ} {State : Type*} {u : List Bool}
    (c : Cfg k Bool State u) (h : ¬ (1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ u.length)) :
    ∃ isRight : Bool, if isRight then c.inputPos.val = u.length + 1 else c.inputPos.val = 0 := by
  have := c.inputPos.isLt
  by_cases h0 : c.inputPos.val = 0
  · exact ⟨false, h0⟩
  · exact ⟨true, show c.inputPos.val = u.length + 1 by omega⟩

private lemma prefixMatch_step_atEnd_iff {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State} {c : Cfg k Bool State u}
    {c' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)} {q : State}
    (hm : PrefixMatch c c') (hc' : c'.state = some (.ready q)) (isRight : Bool)
    (hpos : if isRight then c.inputPos.val = u.length + 1 else c.inputPos.val = 0)
    (c'' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)) :
    ntm.simOnDelimitedPrefix.Step c' c'' ↔
      ∃ a, ntm.Tr q c.inputSymbol c.workTapeSymbols a ∧
        c'' = (prefixAdaptAtEnd isRight a).apply c' := by
  have hctrl := hm.ctrl
  rw [hc'] at hctrl
  have hsym := inputSymbol_delimit_append_at c' hctrl.2
  cases isRight
  · simp only [Bool.false_eq_true, ↓reduceIte] at hpos
    have hs : c'.inputSymbol = none := hsym.1 (by simp [prefixPos, hpos])
    simp only [MultiTapeNTM.Step, hc', MultiTapeNTM.simOnDelimitedPrefix, hs,
      (prefixMatch_inputSymbol_at c).1 hpos, hm.workTapeSymbols]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨_, ⟨a, ha, rfl⟩, h⟩⟩
  · simp only [↓reduceIte] at hpos
    have hs : c'.inputSymbol = some false := hsym.2.2.2 (by
      simp only [prefixPos, show c.inputPos.val ≠ 0 by omega, ↓reduceIte]
      omega)
    simp only [MultiTapeNTM.Step, hc', MultiTapeNTM.simOnDelimitedPrefix, hs,
      (prefixMatch_inputSymbol_at c).2.2 hpos, hm.workTapeSymbols]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨_, ⟨a, ha, rfl⟩, h⟩⟩

private lemma prefixMatch_step_read_iff {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State} {c : Cfg k Bool State u}
    {c' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)} {q : State}
    (hm : PrefixMatch c c') (hc' : c'.state = some (.readData q))
    (c'' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)) :
    ntm.simOnDelimitedPrefix.Step c' c'' ↔
      ∃ a, ntm.Tr q c.inputSymbol c.workTapeSymbols a ∧
        c'' = (prefixAdaptRead a).apply c' := by
  have hctrl := hm.ctrl
  rw [hc'] at hctrl
  obtain ⟨-, h1, hle, hcp⟩ := hctrl
  have hs := (inputSymbol_delimit_append_at c' hcp).2.2.1 (c.inputPos.val - 1) (by omega) (by omega)
  simp only [MultiTapeNTM.Step, hc', MultiTapeNTM.simOnDelimitedPrefix, hs,
    (prefixMatch_inputSymbol_at c).2.1 h1 hle, hm.workTapeSymbols]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨_, ⟨a, ha, rfl⟩, h⟩⟩

private lemma prefixMatch_step_fwd {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State}
    {c : Cfg k Bool State u}
    {c' c'' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)}
    (hm : PrefixMatch c c') (hstep : ntm.simOnDelimitedPrefix.Step c' c'') :
    (PrefixMatch c c'' ∧ prefixCredit c''.state + 1 = prefixCredit c'.state) ∨
    (∃ c₁, ntm.Step c c₁ ∧ PrefixMatch c₁ c'' ∧
      prefixCredit c''.state ≤ prefixCredit c'.state + 3) := by
  have hctrl := hm.ctrl
  cases hc' : c'.state with
  | none =>
    rw [hc'] at hctrl
    rw [MultiTapeNTM.step_of_halt hc'] at hstep
    exact Or.inr ⟨c, (MultiTapeNTM.step_of_halt hctrl).mpr rfl, hstep ▸ hm, by simp [hstep, hc']⟩
  | some s =>
    rw [hc'] at hctrl
    cases s with
    | ready q =>
      by_cases hmid : 1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ u.length
      · exact Or.inl (by simpa only [hc'] using
          prefixMatch_step_aux hm (Or.inl ⟨q, hc', hmid.1, hmid.2⟩) hstep)
      · obtain ⟨isRight, hpos⟩ := exists_atEnd_of_not_mid c hmid
        obtain ⟨a, ha, rfl⟩ := (prefixMatch_step_atEnd_iff hm hc' isRight hpos c'').mp hstep
        refine Or.inr ⟨a.apply c, ?_, prefixMatch_apply_atEnd hm hc' isRight hpos a, ?_⟩
        · simp only [MultiTapeNTM.Step, hctrl.1]
          exact ⟨a, ha, rfl⟩
        · rcases a with ⟨dir, wt, out, st⟩
          cases isRight <;> cases dir <;> cases st <;>
            simp [Action.apply, prefixAdaptAtEnd, prefixCredit]
    | readData q =>
      obtain ⟨a, ha, rfl⟩ := (prefixMatch_step_read_iff hm hc' c'').mp hstep
      refine Or.inr ⟨a.apply c, ?_, prefixMatch_apply_read hm hc' a, ?_⟩
      · simp only [MultiTapeNTM.Step, hctrl.1]
        exact ⟨a, ha, rfl⟩
      · rcases a with ⟨dir, wt, out, st⟩
        cases st <;> cases dir <;> simp [Action.apply, prefixAdaptRead, prefixCredit]
    | stepLeft2 q =>
      exact Or.inl (by simpa only [hc'] using
        prefixMatch_step_aux hm (Or.inr (Or.inl ⟨q, hc'⟩)) hstep)
    | moveLeft q =>
      exact Or.inl (by simpa only [hc'] using
        prefixMatch_step_aux hm (Or.inr (Or.inr ⟨q, hc'⟩)) hstep)

private lemma prefixMatch_finish {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State} {c : Cfg k Bool State u}
    {d' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)}
    (hm : PrefixMatch c d') (hnr : ∀ q, d'.state ≠ some (.readData q)) :
    ∃ r : ntm.simOnDelimitedPrefix.RunPath (delimit u ++ v),
      r.head = d' ∧ PrefixMatch c r.last ∧ r.last.state = c.state.map .ready := by
  have hmove {e'} {q : State} (he : PrefixMatch c e') (hst : e'.state = some (.moveLeft q)) :
      ∃ r : ntm.simOnDelimitedPrefix.RunPath (delimit u ++ v),
        r.head = e' ∧ PrefixMatch c r.last ∧ r.last.state = c.state.map .ready := by
    let a' : Action k Bool (PrefixSimState State) :=
      prefixStayAction (if e'.inputSymbol.isNone then 0 else -1) (.ready q)
    have hs : ntm.simOnDelimitedPrefix.Step e' (a'.apply e') := by
      simp only [MultiTapeNTM.Step, hst, MultiTapeNTM.simOnDelimitedPrefix]
      cases h : e'.inputSymbol <;> exact ⟨a', by simp [a', h], rfl⟩
    exact ⟨(RelSeries.singleton _ e').snoc (a'.apply e') hs, rfl,
      (prefixMatch_step_aux he (Or.inr (Or.inr ⟨q, hst⟩)) hs).1,
      by simp [Action.apply, a', prefixStayAction, (hst ▸ he.ctrl).1]⟩
  cases hst : d'.state with
  | none =>
    exact ⟨RelSeries.singleton _ d', rfl, hm, by simp [hst, hst ▸ hm.ctrl]⟩
  | some s =>
    cases s with
    | ready q =>
      exact ⟨RelSeries.singleton _ d', rfl, hm, by simp [hst, (hst ▸ hm.ctrl).1]⟩
    | readData q => exact absurd hst (hnr q)
    | moveLeft q => exact hmove hm hst
    | stepLeft2 q =>
      let e' := (prefixStayAction (-1) (.moveLeft q)).apply d'
      have hs : ntm.simOnDelimitedPrefix.Step d' e' := by
        simp only [MultiTapeNTM.Step, hst]
        exact ⟨_, rfl, rfl⟩
      obtain ⟨r, hrh, hrm, hrs⟩ :=
        hmove (prefixMatch_step_aux hm (Or.inr (Or.inl ⟨q, hst⟩)) hs).1 rfl
      exact ⟨((RelSeries.singleton _ d').snoc e' hs).smash r
          ((RelSeries.last_snoc _ _ _).trans hrh.symm),
        rfl, by simpa using hrm, by simpa using hrs⟩

private lemma prefixMatch_step_bwd {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State}
    {c c₁ : Cfg k Bool State u}
    {c' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)}
    (hm : PrefixMatch c c') (hready : c'.state = c.state.map .ready) (hstep : ntm.Step c c₁) :
    ∃ r : ntm.simOnDelimitedPrefix.RunPath (delimit u ++ v),
      r.head = c' ∧ PrefixMatch c₁ r.last ∧ r.last.state = c₁.state.map .ready := by
  cases hc : c.state with
  | none =>
    rw [hc] at hready
    rw [MultiTapeNTM.step_of_halt hc] at hstep
    exact ⟨RelSeries.singleton _ c', rfl, hstep ▸ hm, by simpa [hstep, hc] using hready⟩
  | some q =>
    rw [hc, Option.map_some] at hready
    have hctrl := hm.ctrl
    rw [hready] at hctrl
    simp only [MultiTapeNTM.Step, hc] at hstep
    obtain ⟨a, ha, rfl⟩ := hstep
    suffices ∃ r0 : ntm.simOnDelimitedPrefix.RunPath (delimit u ++ v),
        r0.head = c' ∧ PrefixMatch (a.apply c) r0.last ∧
          ∀ q', r0.last.state ≠ some (.readData q') by
      obtain ⟨r0, h0h, h0m, h0nr⟩ := this
      obtain ⟨r1, h1h, h1m, h1s⟩ := prefixMatch_finish (ntm := ntm) h0m h0nr
      exact ⟨r0.smash r1 h1h.symm, by simpa using h0h, by simpa using h1m, by simpa using h1s⟩
    by_cases hmid : 1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ u.length
    · have hs1 : c'.inputSymbol = some true :=
        (inputSymbol_delimit_append_at c' hctrl.2).2.1 (c.inputPos.val - 1) (by omega) (by
          simp only [prefixPos, show c.inputPos.val ≠ 0 by omega, ↓reduceIte]
          omega)
      let d1 := (prefixStayAction 1 (.readData q)).apply c'
      have hst1 : ntm.simOnDelimitedPrefix.Step c' d1 := by
        simp only [MultiTapeNTM.Step, hready, MultiTapeNTM.simOnDelimitedPrefix, hs1]
        exact ⟨_, rfl, rfl⟩
      have hm1 := (prefixMatch_step_aux hm (Or.inl ⟨q, hready, hmid.1, hmid.2⟩) hst1).1
      have hst2 := (prefixMatch_step_read_iff hm1 rfl _).mpr ⟨a, ha, rfl⟩
      refine ⟨((RelSeries.singleton _ c').snoc d1 hst1).snoc ((prefixAdaptRead a).apply d1)
          ((RelSeries.last_snoc _ _ _).symm ▸ hst2),
        rfl, by simpa using prefixMatch_apply_read hm1 rfl a, fun _ => ?_⟩
      simp only [RelSeries.last_snoc]
      rcases a with ⟨dir, wt, out, st⟩
      cases st <;> cases dir <;> simp [Action.apply, prefixAdaptRead]
    · obtain ⟨isRight, hpos⟩ := exists_atEnd_of_not_mid c hmid
      have hst := (prefixMatch_step_atEnd_iff hm hready isRight hpos _).mpr ⟨a, ha, rfl⟩
      refine ⟨(RelSeries.singleton _ c').snoc _ hst, rfl,
        prefixMatch_apply_atEnd hm hready isRight hpos a, fun _ => ?_⟩
      rcases a with ⟨dir, wt, out, st⟩
      cases isRight <;> cases dir <;> cases st <;> simp [Action.apply, prefixAdaptAtEnd]

private lemma prefixMatch_init {k : ℕ} {State : Type*} (ntm : MultiTapeNTM k Bool State)
    (u v : List Bool) :
    PrefixMatch (ntm.initCfg u) (ntm.simOnDelimitedPrefix.initCfg (delimit u ++ v)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [MultiTapeNTM.initCfg, MultiTapeNTM.simOnDelimitedPrefix, Cfg.init, prefixPos]

private lemma exists_compPath_prefix_fwd {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State}
    (p' : ntm.simOnDelimitedPrefix.ComputationPath (delimit u ++ v)) :
    ∃ p : ntm.ComputationPath u,
      p'.time + prefixCredit p'.last.state ≤ 4 * p.time + 1 ∧
      PrefixMatch p.last p'.last ∧
      MultiTapeNTM.RunPath.space p'.toRunPath ≤ MultiTapeNTM.RunPath.space p.toRunPath := by
  suffices h : ∀ (r' : ntm.simOnDelimitedPrefix.RunPath (delimit u ++ v))
      (c₀ : Cfg k Bool State u), PrefixMatch c₀ r'.head →
      ∃ r : ntm.RunPath u, r.head = c₀ ∧
        r'.length + prefixCredit r'.last.state ≤ 4 * r.length + prefixCredit r'.head.state ∧
        PrefixMatch r.last r'.last ∧
        ∀ d' ∈ r', ∃ d ∈ r, d'.workTapePos = d.workTapePos by
    obtain ⟨r, hhead, hlen, hlast, hpos⟩ :=
      h p'.toRunPath _ (p'.head_eq.symm ▸ prefixMatch_init ntm u v)
    have hcr0 : prefixCredit p'.toRunPath.head.state = 1 := by
      rw [p'.head_eq]
      rfl
    refine ⟨⟨r, hhead⟩, hcr0 ▸ hlen, hlast,
      MultiTapeNTM.RunPath.space_le_sum_card p'.toRunPath
        (S := MultiTapeNTM.RunPath.visitedByTapeHead r) fun d' hd' i =>
        let ⟨d, hd, hwp⟩ := hpos d' hd'
        (MultiTapeNTM.RunPath.mem_visitedByTapeHead r).mpr ⟨d, hd, congrFun hwp.symm i⟩⟩
  intro r'
  induction r' using RelSeries.inductionOn' with
  | singleton d₀ =>
    exact fun c₀ h₀ => ⟨RelSeries.singleton _ c₀, rfl, by simp, h₀,
      fun _ ⟨_, hx⟩ => ⟨c₀, ⟨0, rfl⟩, hx ▸ h₀.workTapePos⟩⟩
  | snoc r' d' hstep ih =>
    intro c₀ h₀
    obtain ⟨r, hhead, hlen, hlast, hpos⟩ := ih c₀ h₀
    rcases prefixMatch_step_fwd hlast hstep with ⟨hm', hcr⟩ | ⟨c₁, hcstep, hm', hcr⟩
    · refine ⟨r, hhead, ?_, by simpa using hm', fun x hx => ?_⟩
      · simp only [RelSeries.snoc_length, RelSeries.head_snoc, RelSeries.last_snoc]
        omega
      · rcases RelSeries.mem_snoc.mp hx with hx | rfl
        exacts [hpos x hx, ⟨r.last, RelSeries.last_mem r, hm'.workTapePos⟩]
    · refine ⟨r.snoc c₁ hcstep, by simpa using hhead, ?_, by simpa using hm', fun x hx => ?_⟩
      · simp only [RelSeries.snoc_length, RelSeries.head_snoc, RelSeries.last_snoc]
        omega
      · rcases RelSeries.mem_snoc.mp hx with hx | rfl
        · obtain ⟨d, hd, hwp⟩ := hpos x hx
          exact ⟨d, RelSeries.mem_snoc.mpr (Or.inl hd), hwp⟩
        · exact ⟨c₁, RelSeries.mem_snoc.mpr (Or.inr rfl), hm'.workTapePos⟩

private lemma exists_compPath_prefix_bwd {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State} (p : ntm.ComputationPath u) :
    ∃ p' : ntm.simOnDelimitedPrefix.ComputationPath (delimit u ++ v),
      PrefixMatch p.last p'.last ∧ p'.last.state = p.last.state.map .ready := by
  suffices h : ∀ (r : ntm.RunPath u) (c₀' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)),
      PrefixMatch r.head c₀' → c₀'.state = r.head.state.map .ready →
      ∃ r' : ntm.simOnDelimitedPrefix.RunPath (delimit u ++ v),
        r'.head = c₀' ∧ PrefixMatch r.last r'.last ∧ r'.last.state = r.last.state.map .ready by
    obtain ⟨r', hhead, hlast, hst⟩ := h p.toRunPath _
      (p.head_eq.symm ▸ prefixMatch_init ntm u v) (by rw [p.head_eq]; rfl)
    exact ⟨⟨r', hhead⟩, hlast, hst⟩
  intro r
  induction r using RelSeries.inductionOn' with
  | singleton c => exact fun c₀' h₀ hst => ⟨RelSeries.singleton _ c₀', rfl, h₀, hst⟩
  | snoc r c₁ hstep ih =>
    intro c₀' h₀ hst
    obtain ⟨r', hhead, hlast, hst'⟩ := ih c₀' h₀ hst
    obtain ⟨seg, hsegh, hsegm, hsegs⟩ := prefixMatch_step_bwd hlast hst' hstep
    exact ⟨r'.smash seg hsegh.symm, by simpa using hhead,
      by simpa using hsegm, by simpa using hsegs⟩

/-- `tm.simOnDelimitedPrefix` computes the same output on `delimit u ++ v` in time `4 * T + 2`
and exact space `S`, completely independent of the unread suffix `v`. -/
theorem MultiTapeTM.simOnDelimitedPrefix_computesInTimeAndSpace {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k Bool State) {u v out : List Bool} {T S : ℕ}
    (h : tm.ComputesInTimeAndSpace u out T S) :
    tm.simOnDelimitedPrefix.ComputesInTimeAndSpace (delimit u ++ v) out (4 * T + 2) S := by
  obtain ⟨⟨t, hhalt, hout⟩, htime, hspace⟩ := h
  have htime' : tm.simOnDelimitedPrefix.RunsInTime (delimit u ++ v) (4 * T + 2) := by
    intro (p' : tm.toMultiTapeNTM.simOnDelimitedPrefix.ComputationPath (delimit u ++ v)) hp'
    change 4 * T + 2 ≤ p'.time at hp'
    obtain ⟨p, hlen, hlast, -⟩ := exists_compPath_prefix_fwd p'
    exact (prefixMatch_halted_iff hlast).mpr (htime p (by omega))
  have hspace' : tm.simOnDelimitedPrefix.RunsInSpace (delimit u ++ v) S := by
    intro p'
    obtain ⟨p, -, -, hsp⟩ := exists_compPath_prefix_fwd p'
    exact hsp.trans (hspace p)
  refine ⟨⟨4 * T + 2, runsInTime_iff_halted.mp htime', ?_⟩, htime', hspace'⟩
  let p' : tm.toMultiTapeNTM.simOnDelimitedPrefix.ComputationPath (delimit u ++ v) :=
    MultiTapeNTM.ComputationPath.ofDeterministic tm.simOnDelimitedPrefix
      (delimit u ++ v) (4 * T + 2)
  obtain ⟨p, hlen, hlast, -⟩ := exists_compPath_prefix_fwd p'
  have hTp : T ≤ p.time := by
    have hpt : p'.time = 4 * T + 2 := rfl
    rw [hpt] at hlen
    omega
  have hp_out : p.last.output = out := by
    rw [MultiTapeTM.computationPath_last_eq_runFrom p]
    exact (MultiTapeTM.ComputesInTimeAndSpace.runFrom_of_le
      ⟨⟨t, hhalt, hout⟩, htime, hspace⟩ hTp).2
  have hp'_last : p'.last = tm.simOnDelimitedPrefix.runFrom
      (tm.simOnDelimitedPrefix.initCfg (delimit u ++ v)) (4 * T + 2) :=
    MultiTapeTM.computationPath_last_eq_runFrom (tm := tm.simOnDelimitedPrefix) p'
  exact (hp'_last ▸ hlast.output).trans hp_out

/-- `ntm.simOnDelimitedPrefix` decides `{p | p.1 ∈ A}` on `encProd enc encB` within time
`4 * t p.1 + 2`, completely independent of the second component `p.2`. -/
theorem MultiTapeNTM.simOnDelimitedPrefix_decidesInTime {k : ℕ} {State : Type*} {α β : Type*}
    {enc : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {t : α → ℕ}
    {ntm : MultiTapeNTM k Bool State} (h : ntm.DecidesInTime enc A t) :
    ntm.simOnDelimitedPrefix.DecidesInTime (encProd enc encB) (Prod.fst ⁻¹' A)
      (fun p => 4 * t p.1 + 2) := by
  intro p
  refine ⟨fun (p' : ntm.simOnDelimitedPrefix.ComputationPath (delimit (enc p.1) ++ encB p.2))
      hp' => ?_, ?_⟩
  · change 4 * t p.1 + 2 ≤ p'.time at hp'
    obtain ⟨q, hlen, hlast, -⟩ := exists_compPath_prefix_fwd p'
    exact (prefixMatch_halted_iff hlast).mpr ((h p.1).1 q (by omega))
  · rw [Set.mem_preimage, (h p.1).2]
    constructor
    · rintro ⟨q, hqhalt, hqout⟩
      obtain ⟨p', hlast, -⟩ := exists_compPath_prefix_bwd (v := encB p.2) q
      exact ⟨p', (prefixMatch_halted_iff hlast).mpr hqhalt, hlast.output.trans hqout⟩
    · rintro ⟨p', hp'halt, hp'out⟩
      obtain ⟨q, -, hlast, -⟩ := exists_compPath_prefix_fwd p'
      exact ⟨q, (prefixMatch_halted_iff hlast).mp hp'halt, hlast.output.symm.trans hp'out⟩

/-! ### 3. Zero-space first-bit reader after a delimited prefix -/

/-- Control state for a 0-work-tape machine that skips `delimit x` and outputs the first bit
(defaulting to `false`) of the suffix `adv`. -/
inductive FirstBitAfterFrameState
  /-- Scanning a framing marker (`true` before a data bit, or terminating `false`). -/
  | skipMarker
  /-- Skipping one data bit after a `true` marker. -/
  | skipBit
  /-- Reading the first suffix bit immediately past the terminating `false`. -/
  | readFirst
  deriving DecidableEq

instance : Finite FirstBitAfterFrameState :=
  Finite.of_injective
    (fun s => match s with | .skipMarker => (0 : Fin 3) | .skipBit => 1 | .readFirst => 2)
    (fun a b h => by cases a <;> cases b <;> simp_all)

/-- Zero-work-tape deterministic machine reading the first suffix bit `adv.headD false` from
`delimit x ++ adv` in `2 * (x.length + 1)` steps and `0` work-tape space. -/
def firstBitAfterFrameTM : MultiTapeTM 0 Bool FirstBitAfterFrameState :=
  MultiTapeTM.ofTr .skipMarker fun q inp _ =>
    match q with
    | .skipMarker =>
      match inp with
      | some true =>
        { inputTape := 1, workTapes := Fin.elim0, output := none, state := some .skipBit }
      | some false =>
        { inputTape := 1, workTapes := Fin.elim0, output := none, state := some .readFirst }
      | none =>
        { inputTape := 0, workTapes := Fin.elim0, output := some false, state := none }
    | .skipBit =>
      match inp with
      | some _ =>
        { inputTape := 1, workTapes := Fin.elim0, output := none, state := some .skipMarker }
      | none =>
        { inputTape := 0, workTapes := Fin.elim0, output := some false, state := none }
    | .readFirst =>
      match inp with
      | some b => { inputTape := 0, workTapes := Fin.elim0, output := some b, state := none }
      | none => { inputTape := 0, workTapes := Fin.elim0, output := some false, state := none }

private def fbCfg (w : List Bool) (st : Option FirstBitAfterFrameState)
    (pos : Fin (w.length + 2)) (out : List Bool) :
    Cfg 0 Bool FirstBitAfterFrameState w :=
  ⟨st, pos, Fin.elim0, Fin.elim0, out⟩

private lemma fbCfg_step_right {w : List Bool} {q q' : FirstBitAfterFrameState} {j : ℕ}
    {hj : j + 2 < w.length + 2} {sym : Option Bool}
    (hsym : w[j]? = sym)
    (htr : firstBitAfterFrameTM.tr q sym Fin.elim0 =
      { inputTape := 1, workTapes := Fin.elim0, output := none, state := some q' }) :
    firstBitAfterFrameTM.step (fbCfg w (some q) ⟨j + 1, by omega⟩ []) =
      fbCfg w (some q') ⟨j + 2, hj⟩ [] := by
  have hread : (fbCfg w (some q) ⟨j + 1, by omega⟩ []).inputSymbol = sym := by
    rw [Cfg.inputSymbol_eq_inputAt, inputAt]
    simpa [fbCfg] using hsym
  rw [MultiTapeTM.step_of_state rfl, hread]
  have htr' : firstBitAfterFrameTM.tr q sym (fbCfg w (some q) ⟨j + 1, by omega⟩ []).workTapeSymbols
      = { inputTape := 1, workTapes := Fin.elim0, output := none, state := some q' } :=
    (congrArg (firstBitAfterFrameTM.tr q sym) (funext fun i : Fin 0 => i.elim0)).trans htr
  rw [htr']
  refine Cfg.ext_zero_tapes rfl (Fin.ext ?_) rfl
  simp only [Action.apply, fbCfg, val_moveInputPos_eq_moveInputPosNat, moveInputPosNat,
    SignType.coe_one]
  omega

private lemma runFrom_firstBit_skip (x w r : List Bool) (i : ℕ)
    (hw : w.drop i = delimit x ++ r) (hi : i + 2 * x.length + 2 < w.length + 2) :
    firstBitAfterFrameTM.runFrom (fbCfg w (some .skipMarker) ⟨i + 1, by omega⟩ [])
      (2 * x.length + 1) =
      fbCfg w (some .readFirst) ⟨i + 2 * x.length + 2, hi⟩ [] := by
  induction x generalizing i with
  | nil =>
    have h0 : w[i]? = some false := by
      simpa [List.head?_drop, delimit_nil] using congrArg List.head? hw
    simpa [runFrom_one] using fbCfg_step_right h0 (by simp [firstBitAfterFrameTM])
  | cons b x ih =>
    simp only [List.length_cons] at hi ⊢
    rw [delimit_cons] at hw
    have hwi : w[i]? = some true := by simpa [List.head?_drop] using congrArg List.head? hw
    have hwi1 : w[i + 1]? = some b := by
      simpa [List.head?_drop, List.drop_drop] using congrArg (fun l => (l.drop 1).head?) hw
    have hdrop2 : w.drop (i + 2) = delimit x ++ r := by
      simpa [List.drop_drop] using congrArg (List.drop 2) hw
    have hs1 := fbCfg_step_right (q := .skipMarker) (q' := .skipBit) (hj := by omega) hwi
      (by simp [firstBitAfterFrameTM])
    have hs2 := fbCfg_step_right (q := .skipBit) (q' := .skipMarker) (hj := by omega) hwi1
      (by simp [firstBitAfterFrameTM])
    rw [show 2 * (x.length + 1) + 1 = 1 + (1 + (2 * x.length + 1)) by omega,
      runFrom_add, runFrom_one, hs1, runFrom_add, runFrom_one, hs2, ih (i + 2) hdrop2 (by omega)]
    exact Cfg.ext_zero_tapes rfl (Fin.ext (by simp only [fbCfg]; omega)) rfl

/-- `firstBitAfterFrameTM` computes `[adv.headD false]` on `delimit x ++ adv` in
`2 * (x.length + 1)` steps and `0` work-tape space. -/
theorem firstBitAfterFrameTM_computesInTimeAndSpace (x adv : List Bool) :
    firstBitAfterFrameTM.ComputesInTimeAndSpace (delimit x ++ adv) [adv.headD false]
      (2 * (x.length + 1)) 0 := by
  let w := delimit x ++ adv
  have hlen : w.length = 2 * x.length + 1 + adv.length := by
    rw [List.length_append, length_delimit]
  have hinit : firstBitAfterFrameTM.initCfg w =
      fbCfg w (some .skipMarker) ⟨0 + 1, by omega⟩ [] :=
    Cfg.ext_zero_tapes rfl rfl rfl
  have hskip := runFrom_firstBit_skip x w adv 0 rfl (by omega)
  have hread : firstBitAfterFrameTM.step
      (fbCfg w (some .readFirst) ⟨0 + 2 * x.length + 2, by omega⟩ []) =
      fbCfg w none ⟨0 + 2 * x.length + 2, by omega⟩ [adv.headD false] := by
    have hsym : (fbCfg w (some .readFirst) ⟨0 + 2 * x.length + 2, by omega⟩ []).inputSymbol =
        adv[0]? := by
      rw [Cfg.inputSymbol_eq_inputAt, inputAt]
      simp only [fbCfg, show 0 + 2 * x.length + 2 ≠ 0 by omega, ↓reduceIte,
        show 0 + 2 * x.length + 2 - 1 = (delimit x).length by rw [length_delimit]; omega,
        w, List.getElem?_append_right le_rfl, Nat.sub_self]
    rw [MultiTapeTM.step_of_state rfl, hsym]
    cases adv <;>
      refine Cfg.ext_zero_tapes (by simp [Action.apply, firstBitAfterFrameTM, fbCfg])
        (Fin.ext (by simp [Action.apply, firstBitAfterFrameTM, fbCfg]))
        (by simp [Action.apply, firstBitAfterFrameTM, fbCfg])
  have htot : firstBitAfterFrameTM.runFrom (firstBitAfterFrameTM.initCfg w) (2 * (x.length + 1)) =
      fbCfg w none ⟨0 + 2 * x.length + 2, by omega⟩ [adv.headD false] := by
    rw [hinit, show 2 * (x.length + 1) = (2 * x.length + 1) + 1 by omega,
      runFrom_add, hskip, runFrom_one, hread]
  dsimp only [w] at htot
  exact ⟨⟨2 * (x.length + 1), by simp only [Cfg.Halted, htot, fbCfg], by simp only [htot, fbCfg]⟩,
    runsInTime_iff_halted.mpr (by simp only [Cfg.Halted, htot, fbCfg]),
    fun p => by simp [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space]⟩

end Turing
