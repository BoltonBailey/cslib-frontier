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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step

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

private lemma exists_compPath_fwd {k : ℕ} {S₁ S₂ : Type*} {w₁ w₂ : List Bool}
    {m₁ : MultiTapeNTM k Bool S₁} {m₂ : MultiTapeNTM k Bool S₂}
    (I : ℕ → ℕ → Cfg k Bool S₁ w₁ → Cfg k Bool S₂ w₂ → Prop)
    (hpos : ∀ n m c d, I n m c d → c.workTapePos = d.workTapePos)
    (hinit : I 0 0 (m₁.initCfg w₁) (m₂.initCfg w₂))
    (hstep : ∀ n m c c₁ d, I n m c d → m₁.Step c c₁ →
      I (n + 1) m c₁ d ∨ ∃ d₁, m₂.Step d d₁ ∧ I (n + 1) (m + 1) c₁ d₁)
    (p : m₁.ComputationPath w₁) :
    ∃ q : m₂.ComputationPath w₂, I p.time q.time p.last q.last ∧
      MultiTapeNTM.RunPath.space p.toRunPath ≤ MultiTapeNTM.RunPath.space q.toRunPath := by
  suffices h : ∀ (r : m₁.RunPath w₁) d₀, I 0 0 r.head d₀ →
      ∃ q : m₂.RunPath w₂, q.head = d₀ ∧ I r.length q.length r.last q.last ∧
        ∀ c ∈ r, ∃ d ∈ q, c.workTapePos = d.workTapePos by
    obtain ⟨q, hhead, hI, hp⟩ := h p.toRunPath _ (p.head_eq.symm ▸ hinit)
    refine ⟨⟨q, hhead⟩, hI, MultiTapeNTM.RunPath.space_le_sum_card p.toRunPath
      (S := MultiTapeNTM.RunPath.visitedByTapeHead q) fun c hc i =>
        let ⟨d, hd, hwp⟩ := hp c hc
        (MultiTapeNTM.RunPath.mem_visitedByTapeHead q).mpr ⟨d, hd, congrFun hwp.symm i⟩⟩
  intro r
  induction r using RelSeries.inductionOn' with
  | singleton c =>
    exact fun d₀ h₀ => ⟨RelSeries.singleton _ d₀, rfl, h₀,
      fun _ ⟨_, hx⟩ => ⟨d₀, ⟨0, rfl⟩, hx ▸ hpos _ _ _ _ h₀⟩⟩
  | snoc r c₁ hs ih =>
    intro d₀ h₀
    obtain ⟨q, hhead, hI, hp⟩ := ih d₀ h₀
    rcases hstep _ _ _ _ _ hI hs with hstay | ⟨d₁, hds, hI'⟩
    · exact ⟨q, hhead, by simpa using hstay,
        by grind [RelSeries.mem_snoc, RelSeries.last_mem, hpos _ _ _ _ hstay]⟩
    · exact ⟨q.snoc d₁ hds, by simpa using hhead, by simpa using hI',
        by grind [RelSeries.mem_snoc, hpos _ _ _ _ hI']⟩

private lemma exists_compPath_bwd {k : ℕ} {S₁ S₂ : Type*} {w₁ w₂ : List Bool}
    {m₁ : MultiTapeNTM k Bool S₁} {m₂ : MultiTapeNTM k Bool S₂}
    (R : Cfg k Bool S₁ w₁ → Cfg k Bool S₂ w₂ → Prop)
    (hinit : R (m₁.initCfg w₁) (m₂.initCfg w₂))
    (hstep : ∀ c c₁ d, R c d → m₁.Step c c₁ →
      ∃ seg : m₂.RunPath w₂, seg.head = d ∧ R c₁ seg.last)
    (p : m₁.ComputationPath w₁) :
    ∃ q : m₂.ComputationPath w₂, R p.last q.last := by
  suffices h : ∀ (r : m₁.RunPath w₁) d₀, R r.head d₀ →
      ∃ r' : m₂.RunPath w₂, r'.head = d₀ ∧ R r.last r'.last by
    obtain ⟨r', hhead, hlast⟩ := h p.toRunPath _ (p.head_eq.symm ▸ hinit)
    exact ⟨⟨r', hhead⟩, hlast⟩
  intro r
  induction r using RelSeries.inductionOn' with
  | singleton c => exact fun d₀ h₀ => ⟨RelSeries.singleton _ d₀, rfl, h₀⟩
  | snoc r c₁ hs ih =>
    intro d₀ h₀
    obtain ⟨r', hhead, hlast⟩ := ih d₀ h₀
    obtain ⟨seg, hsegh, hsegm⟩ := hstep _ _ _ hlast hs
    exact ⟨r'.smash seg hsegh.symm, by simpa using hhead, by simpa using hsegm⟩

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
  rintro ⟨q, ph⟩ inp work
  exact ⟨_, ⟨_, tm.tr_iff.mpr rfl, rfl⟩,
    fun _ ⟨_, ha, h⟩ => h.trans (congrArg _ (tm.tr_iff.mp ha).symm)⟩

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
  have := hm.ctrl
  cases hc : c.state <;> simp_all [Cfg.Halted]

private lemma DelimitMatch.workTapeSymbols {k : ℕ} {State : Type*} {u : List Bool}
    {c : Cfg k Bool (State × DelimitPhase) u} {d : Cfg k Bool State (delimit u)}
    (hm : DelimitMatch c d) : c.workTapeSymbols = d.workTapeSymbols :=
  funext fun _ => by simp only [Cfg.workTapeSymbols, hm.workTapes, hm.workTapePos]

private lemma delimitMatch_inputSymbol {k : ℕ} {State : Type*} {u : List Bool}
    {c : Cfg k Bool (State × DelimitPhase) u} {d : Cfg k Bool State (delimit u)}
    {q : State} {ph : DelimitPhase} (hm : DelimitMatch c d) (hc : c.state = some (q, ph)) :
    delimitVirtualSym ph c.inputSymbol = d.inputSymbol := by
  obtain ⟨-, hpos, h1, h2, h3⟩ := by simpa only [hc] using hm.ctrl
  rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt, hpos]
  cases ph with
  | rightEnd => simp [delimitVirtualSym, delimitVirtualPos]
  | dataOrLeft =>
    cases hval : c.inputPos.val with
    | zero => simp [delimitVirtualSym, delimitVirtualPos, hval]
    | succ i =>
      simp [delimitVirtualSym, delimitVirtualPos, hval, show 2 * (i + 1) = 2 * i + 1 + 1 by omega,
        getElem?_delimit_two_mul_add_one (by grind : i < u.length)]
  | marker =>
    obtain ⟨i, hval⟩ := Nat.exists_eq_succ_of_ne_zero (by grind : c.inputPos.val ≠ 0)
    have hlt := c.inputPos.isLt
    rw [hval, inputAt_succ, delimitVirtualPos, hval, show 2 * (i + 1) - 1 = 2 * i + 1 by omega,
      inputAt_succ]
    by_cases h : i < u.length
    · simp [delimitVirtualSym, h, getElem?_delimit_two_mul h]
    · obtain rfl : i = u.length := by omega
      rw [List.getElem?_eq_none le_rfl, delimitVirtualSym, getElem?_delimit_two_mul_length]

private lemma delimitMatch_apply {k : ℕ} {State : Type*} {u : List Bool}
    {c : Cfg k Bool (State × DelimitPhase) u} {d : Cfg k Bool State (delimit u)}
    {q : State} {ph : DelimitPhase} (hm : DelimitMatch c d) (hc : c.state = some (q, ph))
    (a : Action k Bool State) :
    DelimitMatch ((delimitAdaptAction ph c.inputSymbol a).apply c) (a.apply d) := by
  obtain ⟨-, hpos, h1, h2, h3⟩ := by simpa only [hc] using hm.ctrl
  refine ⟨by simp [Action.apply, delimitAdaptAction, hm.workTapes, hm.workTapePos],
    by simp [Action.apply, delimitAdaptAction, hm.workTapePos],
    by simp [Action.apply, delimitAdaptAction, hm.output], ?_⟩
  cases ha : a.state with
  | none => simp [Action.apply, delimitAdaptAction, ha]
  | some q' =>
    have hplt := c.inputPos.isLt
    have hlen := length_delimit u
    have hbd : match c.inputSymbol with
        | none => c.inputPos.val = 0 ∨ c.inputPos.val = u.length + 1
        | some _ => 1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ u.length := by
      rw [c.inputSymbol_eq_inputAt]
      cases hsym : inputAt u c.inputPos.val with
      | none => grind [inputAt_eq_none_iff]
      | some b => grind [inputAt_eq_some_iff, List.getElem?_eq_some_iff]
    cases hinp : c.inputSymbol <;> cases ph <;> cases hdir : a.inputTape <;>
      simp only [Action.apply, delimitAdaptAction, ha, hinp, hdir, Option.map_some,
        delimitNextPhase, delimitVirtualPos, val_moveInputPos_eq_moveInputPosNat,
        moveInputPosNat, hpos, hlen, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
        SignType.pos_eq_one, SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one,
        reduceCtorEq, false_implies, forall_const, true_and, and_true] at h1 h2 h3 hbd ⊢ <;>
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
    have hd : d.state = some qp.1 := (by simpa [hc] using hm.ctrl : _ ∧ _).1
    obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := by
      simpa only [MultiTapeNTM.Step, hc, MultiTapeNTM.simDelimitedEmpty] using hstep
    rw [delimitMatch_inputSymbol hm hc, hm.workTapeSymbols] at ha
    exact ⟨a.apply d, by simpa only [MultiTapeNTM.Step, hd] using ⟨a, ha, rfl⟩,
      delimitMatch_apply hm hc a⟩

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
    have hd : d.state = some qp.1 := (by simpa [hc] using hm.ctrl : _ ∧ _).1
    obtain ⟨a, ha, rfl⟩ := by simpa only [MultiTapeNTM.Step, hd] using hstep
    rw [← delimitMatch_inputSymbol hm hc, ← hm.workTapeSymbols] at ha
    exact ⟨(delimitAdaptAction qp.2 c.inputSymbol a).apply c,
      by simpa only [MultiTapeNTM.Step, hc, MultiTapeNTM.simDelimitedEmpty] using
        ⟨_, ⟨a, ha, rfl⟩, rfl⟩,
      delimitMatch_apply hm hc a⟩

private lemma delimitMatch_init {k : ℕ} {State : Type*} (ntm : MultiTapeNTM k Bool State)
    (u : List Bool) :
    DelimitMatch (ntm.simDelimitedEmpty.initCfg u) (ntm.initCfg (delimit u)) :=
  ⟨rfl, rfl, rfl, by
    simp [MultiTapeNTM.initCfg, MultiTapeNTM.simDelimitedEmpty, Cfg.init, delimitVirtualPos]⟩

private lemma exists_compPath_delimit_fwd {k : ℕ} {State : Type*} {u : List Bool}
    {ntm : MultiTapeNTM k Bool State} (p : ntm.simDelimitedEmpty.ComputationPath u) :
    ∃ q : ntm.ComputationPath (delimit u),
      (q.time = p.time ∧ DelimitMatch p.last q.last) ∧
      MultiTapeNTM.RunPath.space p.toRunPath ≤ MultiTapeNTM.RunPath.space q.toRunPath :=
  exists_compPath_fwd (fun n m c d => m = n ∧ DelimitMatch c d)
    (fun _ _ _ _ h => h.2.workTapePos) ⟨rfl, delimitMatch_init ntm u⟩
    (fun _ _ _ _ _ ⟨hmn, hm⟩ hs =>
      let ⟨d', hd, hm'⟩ := delimitMatch_step_fwd hm hs
      Or.inr ⟨d', hd, congrArg Nat.succ hmn, hm'⟩) p

/-- `tm.simDelimitedEmpty` preserves exact time and exact space when simulating `delimit u` on
`u`. -/
theorem MultiTapeTM.simDelimitedEmpty_computesInTimeAndSpace {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k Bool State) {u out : List Bool} {T S : ℕ}
    (h : tm.ComputesInTimeAndSpace (delimit u) out T S) :
    tm.simDelimitedEmpty.ComputesInTimeAndSpace u out T S := by
  obtain ⟨⟨t, hhalt, hout⟩, htime, hspace⟩ := h
  let p0 : tm.toMultiTapeNTM.simDelimitedEmpty.ComputationPath u :=
    MultiTapeNTM.ComputationPath.ofDeterministic tm.simDelimitedEmpty u t
  obtain ⟨q, ⟨hqlen, hlast⟩, -⟩ := exists_compPath_delimit_fwd p0
  have hp0 : p0.last = tm.simDelimitedEmpty.runFrom (tm.simDelimitedEmpty.initCfg u) t := rfl
  have hq : q.last = tm.runFrom (tm.initCfg (delimit u)) t :=
    (MultiTapeTM.computationPath_last_eq_runFrom q).trans (congrArg _ hqlen)
  rw [hp0, hq] at hlast
  refine ⟨⟨t, (delimitMatch_halted_iff hlast).mpr hhalt, hlast.output.trans hout⟩,
    fun p hp => ?_, fun p => ?_⟩
  · obtain ⟨q, ⟨hqlen, hl⟩, -⟩ := exists_compPath_delimit_fwd p
    exact (delimitMatch_halted_iff hl).mpr (htime q (hqlen.symm ▸ hp))
  · obtain ⟨q, -, hsp⟩ := exists_compPath_delimit_fwd p
    exact hsp.trans (hspace q)

/-- `ntm.simDelimitedEmpty` decides `A` on `enc` in the exact same time bound as `ntm` on
`delimit (enc x)`. -/
theorem MultiTapeNTM.simDelimitedEmpty_decidesInTime {k : ℕ} {State : Type*} {α : Type*}
    {enc : α ↪ List Bool} {A : Set α} {t : α → ℕ} {ntm : MultiTapeNTM k Bool State}
    (h : ∀ x, ntm.RunsInTime (delimit (enc x)) (t x) ∧ (x ∈ A ↔ ntm.Accepts (delimit (enc x)))) :
    ntm.simDelimitedEmpty.DecidesInTime enc A t := by
  intro x
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨q, ⟨hqlen, hlast⟩, -⟩ := exists_compPath_delimit_fwd p
    exact (delimitMatch_halted_iff hlast).mpr ((h x).1 q (hqlen.symm ▸ hp))
  · rw [(h x).2]
    constructor
    · rintro ⟨q, hqhalt, hqout⟩
      obtain ⟨p, hlast⟩ := exists_compPath_bwd (fun d c => DelimitMatch c d)
        (delimitMatch_init ntm (enc x))
        (fun _ _ _ hm hs =>
          let ⟨c', hcs, hm'⟩ := delimitMatch_step_bwd hm hs
          ⟨(RelSeries.singleton _ _).snoc c' hcs, rfl, hm'⟩) q
      exact ⟨p, (delimitMatch_halted_iff hlast).mpr hqhalt, hlast.output.trans hqout⟩
    · rintro ⟨p, hphalt, hpout⟩
      obtain ⟨q, ⟨-, hlast⟩, -⟩ := exists_compPath_delimit_fwd p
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
  have hdet {s inp' work} (f : Action k Bool State → Action k Bool (PrefixSimState State)) :
      ∃! a', ∃ a, tm.Tr s inp' work a ∧ a' = f a :=
    ⟨_, ⟨_, tm.tr_iff.mpr rfl, rfl⟩,
      fun _ ⟨_, ha, h⟩ => h.trans (congrArg _ (tm.tr_iff.mp ha).symm)⟩
  rintro (q | q | q | q) (none | false | true) work <;>
    first | exact hdet _ | exact ⟨_, rfl, fun _ h => h⟩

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
  have := hm.ctrl
  rcases hc' : c'.state with _ | (_ | _ | _ | _) <;> simp_all [Cfg.Halted]

private lemma inputSymbol_delimit_append_at {k : ℕ} {State : Type*} {u v : List Bool}
    (c' : Cfg k Bool State (delimit u ++ v)) {p : ℕ} (hp : c'.inputPos.val = p) :
    (p = 0 → c'.inputSymbol = none) ∧
    (∀ i, (hi : i < u.length) → p = 2 * i + 1 → c'.inputSymbol = some true) ∧
    (∀ i, (hi : i < u.length) → p = 2 * i + 2 → c'.inputSymbol = some u[i]) ∧
    (p = 2 * u.length + 1 → c'.inputSymbol = some false) := by
  rw [Cfg.inputSymbol_eq_inputAt, hp]
  exact ⟨fun h => h ▸ rfl, fun i hi h => h ▸ (getElem?_delimit_append u v hi).1,
    fun i hi h => h ▸ (getElem?_delimit_append u v hi).2,
    fun h => h ▸ getElem?_delimit_append_length u v⟩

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

private lemma prefixMatch_apply_atEnd {k : ℕ} {State : Type*} {u v : List Bool}
    {c : Cfg k Bool State u} {c' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)}
    {q : State} (hm : PrefixMatch c c') (hc' : c'.state = some (.ready q))
    (isRight : Bool) (hpos : if isRight then c.inputPos.val = u.length + 1 else c.inputPos.val = 0)
    (a : Action k Bool State) :
    PrefixMatch (a.apply c) ((prefixAdaptAtEnd isRight a).apply c') := by
  have hcp := (by simpa only [hc'] using hm.ctrl : _ ∧ _).2
  have hlen := length_delimit_append u v
  rcases a with ⟨dir, wt, out, st⟩
  cases isRight <;> cases st <;> cases dir <;>
    refine ⟨by simp [Action.apply, prefixAdaptAtEnd, hm.workTapes, hm.workTapePos],
      by simp [Action.apply, prefixAdaptAtEnd, hm.workTapePos],
      by simp [Action.apply, prefixAdaptAtEnd, hm.output], ?_⟩ <;>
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
  obtain ⟨-, h1, hle, hcp⟩ := by simpa only [hc'] using hm.ctrl
  have hlen := length_delimit_append u v
  rcases a with ⟨dir, wt, out, st⟩
  cases st <;> cases dir <;>
    refine ⟨by simp [Action.apply, prefixAdaptRead, hm.workTapes, hm.workTapePos],
      by simp [Action.apply, prefixAdaptRead, hm.workTapePos],
      by simp [Action.apply, prefixAdaptRead, hm.output], ?_⟩ <;>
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
  have hlen := length_delimit_append u v
  have hctrl := hm.ctrl
  rcases haux with ⟨q, hc', h1, hle⟩ | ⟨q, hc'⟩ | ⟨q, hc'⟩ <;> rw [hc'] at hctrl
  · have hs1 := (inputSymbol_delimit_append_at c' hctrl.2).2.1 (c.inputPos.val - 1) (by omega)
      (by grind [prefixPos])
    obtain ⟨_, rfl, rfl⟩ := by
      simpa only [MultiTapeNTM.Step, hc', MultiTapeNTM.simOnDelimitedPrefix, hs1] using hstep
    exact ⟨hm.apply_prefixStayAction 1 (.readData q)
      (by grind [val_moveInputPos_eq_moveInputPosNat, moveInputPosNat, prefixPos,
        SignType.coe_one]),
      by simp [Action.apply, prefixStayAction, prefixCredit, hc']⟩
  · obtain ⟨_, rfl, rfl⟩ := by
      simpa only [MultiTapeNTM.Step, hc', MultiTapeNTM.simOnDelimitedPrefix] using hstep
    exact ⟨hm.apply_prefixStayAction (-1) (.moveLeft q)
      (by grind [val_moveInputPos_eq_moveInputPosNat, moveInputPosNat, SignType.coe_neg_one]),
      by simp [Action.apply, prefixStayAction, prefixCredit, hc']⟩
  · have hsym := inputSymbol_delimit_append_at c' hctrl.2.2
    by_cases h0 : c.inputPos.val = 0
    · obtain ⟨_, rfl, rfl⟩ := by
        simpa only [MultiTapeNTM.Step, hc', MultiTapeNTM.simOnDelimitedPrefix,
          hsym.1 (by omega)] using hstep
      exact ⟨hm.apply_prefixStayAction 0 (.ready q) (by simp [hctrl.1, prefixPos, h0, hctrl.2.2]),
        by simp [Action.apply, prefixStayAction, prefixCredit, hc']⟩
    · obtain ⟨_, rfl, rfl⟩ := by
        simpa only [MultiTapeNTM.Step, hc', MultiTapeNTM.simOnDelimitedPrefix,
          hsym.2.2.1 (c.inputPos.val - 1) (by omega) (by omega)] using hstep
      exact ⟨hm.apply_prefixStayAction (-1) (.ready q)
        (by grind [val_moveInputPos_eq_moveInputPosNat, moveInputPosNat, prefixPos,
          SignType.coe_neg_one]),
        by simp [Action.apply, prefixStayAction, prefixCredit, hc']⟩

private lemma exists_atEnd_of_not_mid {k : ℕ} {State : Type*} {u : List Bool}
    (c : Cfg k Bool State u) (h : ¬ (1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ u.length)) :
    ∃ isRight : Bool, if isRight then c.inputPos.val = u.length + 1 else c.inputPos.val = 0 := by
  have := c.inputPos.isLt
  exact if h0 : c.inputPos.val = 0 then ⟨false, h0⟩
    else ⟨true, show c.inputPos.val = u.length + 1 by omega⟩

private lemma prefixMatch_step_atEnd_iff {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State} {c : Cfg k Bool State u}
    {c' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)} {q : State}
    (hm : PrefixMatch c c') (hc' : c'.state = some (.ready q)) (isRight : Bool)
    (hpos : if isRight then c.inputPos.val = u.length + 1 else c.inputPos.val = 0)
    (c'' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)) :
    ntm.simOnDelimitedPrefix.Step c' c'' ↔
      ∃ a, ntm.Tr q c.inputSymbol c.workTapeSymbols a ∧
        c'' = (prefixAdaptAtEnd isRight a).apply c' := by
  have hsym := inputSymbol_delimit_append_at c' (by simpa only [hc'] using hm.ctrl : _ ∧ _).2
  cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpos
  · simp [MultiTapeNTM.Step, hc', MultiTapeNTM.simOnDelimitedPrefix,
      hsym.1 (by simp [prefixPos, hpos]), Cfg.inputSymbol_eq_inputAt, hpos, hm.workTapeSymbols]
  · simp [MultiTapeNTM.Step, hc', MultiTapeNTM.simOnDelimitedPrefix,
      hsym.2.2.2 (by grind [prefixPos]), Cfg.inputSymbol_eq_inputAt, hpos, hm.workTapeSymbols]

private lemma prefixMatch_step_read_iff {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State} {c : Cfg k Bool State u}
    {c' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)} {q : State}
    (hm : PrefixMatch c c') (hc' : c'.state = some (.readData q))
    (c'' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)) :
    ntm.simOnDelimitedPrefix.Step c' c'' ↔
      ∃ a, ntm.Tr q c.inputSymbol c.workTapeSymbols a ∧
        c'' = (prefixAdaptRead a).apply c' := by
  obtain ⟨-, h1, hle, hcp⟩ := by simpa only [hc'] using hm.ctrl
  have hs := (inputSymbol_delimit_append_at c' hcp).2.2.1 (c.inputPos.val - 1) (by omega) (by omega)
  have hc_sym : c.inputSymbol = some (u[c.inputPos.val - 1]'(by omega)) := by
    simp [Cfg.inputSymbol_eq_inputAt, inputAt, show c.inputPos.val ≠ 0 by omega,
      show c.inputPos.val - 1 < u.length by omega]
  simp [MultiTapeNTM.Step, hc', MultiTapeNTM.simOnDelimitedPrefix, hs, hc_sym, hm.workTapeSymbols]

private lemma prefixMatch_step_fwd {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State}
    {c : Cfg k Bool State u}
    {c' c'' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)}
    (hm : PrefixMatch c c') (hstep : ntm.simOnDelimitedPrefix.Step c' c'') :
    (PrefixMatch c c'' ∧ prefixCredit c''.state + 1 = prefixCredit c'.state) ∨
    (∃ c₁, ntm.Step c c₁ ∧ PrefixMatch c₁ c'' ∧
      prefixCredit c''.state ≤ prefixCredit c'.state + 3) := by
  have hctrl := hm.ctrl
  rcases hc' : c'.state with _ | (q | q | q | q) <;> rw [hc'] at hctrl
  · rw [MultiTapeNTM.step_of_halt hc'] at hstep
    exact Or.inr ⟨c, (MultiTapeNTM.step_of_halt hctrl).mpr rfl, hstep ▸ hm, by simp [hstep, hc']⟩
  · by_cases hmid : 1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ u.length
    · exact Or.inl (by simpa only [hc'] using
        prefixMatch_step_aux hm (Or.inl ⟨q, hc', hmid.1, hmid.2⟩) hstep)
    · obtain ⟨isRight, hpos⟩ := exists_atEnd_of_not_mid c hmid
      obtain ⟨a, ha, rfl⟩ := (prefixMatch_step_atEnd_iff hm hc' isRight hpos c'').mp hstep
      refine Or.inr ⟨a.apply c, by simpa only [MultiTapeNTM.Step, hctrl.1] using ⟨a, ha, rfl⟩,
        prefixMatch_apply_atEnd hm hc' isRight hpos a, ?_⟩
      rcases a with ⟨dir, wt, out, st⟩
      cases isRight <;> cases dir <;> cases st <;>
        simp [Action.apply, prefixAdaptAtEnd, prefixCredit]
  · obtain ⟨a, ha, rfl⟩ := (prefixMatch_step_read_iff hm hc' c'').mp hstep
    refine Or.inr ⟨a.apply c, by simpa only [MultiTapeNTM.Step, hctrl.1] using ⟨a, ha, rfl⟩,
      prefixMatch_apply_read hm hc' a, ?_⟩
    rcases a with ⟨dir, wt, out, st⟩
    cases st <;> cases dir <;> simp [Action.apply, prefixAdaptRead, prefixCredit]
  · exact Or.inl
      (by simpa only [hc'] using prefixMatch_step_aux hm (Or.inr (Or.inl ⟨q, hc'⟩)) hstep)
  · exact Or.inl
      (by simpa only [hc'] using prefixMatch_step_aux hm (Or.inr (Or.inr ⟨q, hc'⟩)) hstep)

private lemma prefixMatch_finish {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State} {c : Cfg k Bool State u}
    {d' : Cfg k Bool (PrefixSimState State) (delimit u ++ v)}
    (hm : PrefixMatch c d') (hnr : ∀ q, d'.state ≠ some (.readData q)) :
    ∃ r : ntm.simOnDelimitedPrefix.RunPath (delimit u ++ v),
      r.head = d' ∧ PrefixMatch c r.last ∧ r.last.state = c.state.map .ready := by
  have hmove {e'} {q : State} (he : PrefixMatch c e') (hst : e'.state = some (.moveLeft q)) :
      ∃ r : ntm.simOnDelimitedPrefix.RunPath (delimit u ++ v),
        r.head = e' ∧ PrefixMatch c r.last ∧ r.last.state = c.state.map .ready := by
    let a' := prefixStayAction (k := k) (if e'.inputSymbol.isNone then 0 else -1) (.ready q)
    have hs : ntm.simOnDelimitedPrefix.Step e' (a'.apply e') := by
      cases h : e'.inputSymbol <;>
        simp [MultiTapeNTM.Step, hst, MultiTapeNTM.simOnDelimitedPrefix, a', h]
    exact ⟨(RelSeries.singleton _ e').snoc _ hs, rfl,
      (prefixMatch_step_aux he (Or.inr (Or.inr ⟨q, hst⟩)) hs).1,
      by simp [Action.apply, a', prefixStayAction, (hst ▸ he.ctrl).1]⟩
  rcases hst : d'.state with _ | (q | q | q | q)
  · exact ⟨RelSeries.singleton _ d', rfl, hm, by simp [hst, hst ▸ hm.ctrl]⟩
  · exact ⟨RelSeries.singleton _ d', rfl, hm, by simp [hst, (hst ▸ hm.ctrl).1]⟩
  · exact absurd hst (hnr q)
  · have hs :
        ntm.simOnDelimitedPrefix.Step d' ((prefixStayAction (-1) (.moveLeft q)).apply d') := by
      simp [MultiTapeNTM.Step, hst, MultiTapeNTM.simOnDelimitedPrefix]
    obtain ⟨r, hrh, hrm, hrs⟩ :=
      hmove (prefixMatch_step_aux hm (Or.inr (Or.inl ⟨q, hst⟩)) hs).1 rfl
    exact ⟨((RelSeries.singleton _ d').snoc _ hs).smash r
        ((RelSeries.last_snoc _ _ _).trans hrh.symm),
      rfl, by simpa using hrm, by simpa using hrs⟩
  · exact hmove hm hst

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
    obtain ⟨a, ha, rfl⟩ := by simpa only [MultiTapeNTM.Step, hc] using hstep
    suffices ∃ r0 : ntm.simOnDelimitedPrefix.RunPath (delimit u ++ v),
        r0.head = c' ∧ PrefixMatch (a.apply c) r0.last ∧
          ∀ q', r0.last.state ≠ some (.readData q') by
      obtain ⟨r0, h0h, h0m, h0nr⟩ := this
      obtain ⟨r1, h1h, h1m, h1s⟩ := prefixMatch_finish (ntm := ntm) h0m h0nr
      exact ⟨r0.smash r1 h1h.symm, by simpa using h0h, by simpa using h1m, by simpa using h1s⟩
    by_cases hmid : 1 ≤ c.inputPos.val ∧ c.inputPos.val ≤ u.length
    · have hcp := (by simpa only [hready] using hm.ctrl : _ ∧ _).2
      have hs1 := (inputSymbol_delimit_append_at c' hcp).2.1 (c.inputPos.val - 1) (by omega)
        (by grind [prefixPos])
      let d1 := (prefixStayAction 1 (.readData q)).apply c'
      have hst1 : ntm.simOnDelimitedPrefix.Step c' d1 := by
        simpa only [MultiTapeNTM.Step, hready, MultiTapeNTM.simOnDelimitedPrefix, hs1] using
          ⟨_, rfl, rfl⟩
      have hm1 := (prefixMatch_step_aux hm (Or.inl ⟨q, hready, hmid.1, hmid.2⟩) hst1).1
      have hst2 := (prefixMatch_step_read_iff hm1 rfl _).mpr ⟨a, ha, rfl⟩
      refine ⟨((RelSeries.singleton _ c').snoc d1 hst1).snoc ((prefixAdaptRead a).apply d1)
          ((RelSeries.last_snoc _ _ _).symm ▸ hst2),
        rfl, by simpa using prefixMatch_apply_read hm1 rfl a, fun _ => ?_⟩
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
    PrefixMatch (ntm.initCfg u) (ntm.simOnDelimitedPrefix.initCfg (delimit u ++ v)) :=
  ⟨rfl, rfl, rfl, by
    simp [MultiTapeNTM.initCfg, MultiTapeNTM.simOnDelimitedPrefix, Cfg.init, prefixPos]⟩

private lemma exists_compPath_prefix_fwd {k : ℕ} {State : Type*} {u v : List Bool}
    {ntm : MultiTapeNTM k Bool State}
    (p' : ntm.simOnDelimitedPrefix.ComputationPath (delimit u ++ v)) :
    ∃ p : ntm.ComputationPath u,
      (p'.time + prefixCredit p'.last.state ≤ 4 * p.time + 1 ∧ PrefixMatch p.last p'.last) ∧
      MultiTapeNTM.RunPath.space p'.toRunPath ≤ MultiTapeNTM.RunPath.space p.toRunPath :=
  exists_compPath_fwd
    (fun n m c' c => n + prefixCredit c'.state ≤ 4 * m + 1 ∧ PrefixMatch c c')
    (fun _ _ _ _ h => h.2.workTapePos)
    ⟨by simp [MultiTapeNTM.initCfg, MultiTapeNTM.simOnDelimitedPrefix, Cfg.init, prefixCredit],
      prefixMatch_init ntm u v⟩
    (fun _ _ _ _ _ ⟨hle, hm⟩ hs =>
      (prefixMatch_step_fwd hm hs).imp (fun ⟨hm', hcr⟩ => ⟨by omega, hm'⟩)
        fun ⟨c₁, hc, hm', hcr⟩ => ⟨c₁, hc, by omega, hm'⟩) p'

/-- `tm.simOnDelimitedPrefix` computes the same output on `delimit u ++ v` in time `4 * T + 2`
and exact space `S`, completely independent of the unread suffix `v`. -/
theorem MultiTapeTM.simOnDelimitedPrefix_computesInTimeAndSpace {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k Bool State) {u v out : List Bool} {T S : ℕ}
    (h : tm.ComputesInTimeAndSpace u out T S) :
    tm.simOnDelimitedPrefix.ComputesInTimeAndSpace (delimit u ++ v) out (4 * T + 2) S := by
  have htime' : tm.simOnDelimitedPrefix.RunsInTime (delimit u ++ v) (4 * T + 2) := by
    intro (p' : tm.toMultiTapeNTM.simOnDelimitedPrefix.ComputationPath (delimit u ++ v)) hp'
    change 4 * T + 2 ≤ p'.time at hp'
    obtain ⟨p, ⟨hlen, hlast⟩, -⟩ := exists_compPath_prefix_fwd p'
    exact (prefixMatch_halted_iff hlast).mpr (h.2.1 p (by omega))
  let p' : tm.toMultiTapeNTM.simOnDelimitedPrefix.ComputationPath (delimit u ++ v) :=
    MultiTapeNTM.ComputationPath.ofDeterministic tm.simOnDelimitedPrefix
      (delimit u ++ v) (4 * T + 2)
  obtain ⟨p, ⟨hlen, hlast⟩, -⟩ := exists_compPath_prefix_fwd p'
  refine ⟨⟨4 * T + 2, runsInTime_iff_halted.mp htime', ?_⟩, htime', fun q' =>
    let ⟨q, _, hsp⟩ := exists_compPath_prefix_fwd q'
    hsp.trans (h.2.2 q)⟩
  have hp' : p'.last =
      tm.simOnDelimitedPrefix.runFrom (tm.simOnDelimitedPrefix.initCfg (delimit u ++ v))
        (4 * T + 2) := rfl
  change 4 * T + 2 + _ ≤ _ at hlen
  rw [← hp', hlast.output, MultiTapeTM.computationPath_last_eq_runFrom p]
  exact (h.runFrom_of_le (by omega)).2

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
    obtain ⟨q, ⟨hlen, hlast⟩, -⟩ := exists_compPath_prefix_fwd p'
    exact (prefixMatch_halted_iff hlast).mpr ((h p.1).1 q (by omega))
  · rw [Set.mem_preimage, (h p.1).2]
    constructor
    · rintro ⟨q, hqhalt, hqout⟩
      obtain ⟨p', hlast, -⟩ := exists_compPath_bwd (w₂ := delimit (enc p.1) ++ encB p.2)
        (fun c c' => PrefixMatch c c' ∧ c'.state = c.state.map .ready)
        ⟨prefixMatch_init ntm _ _, rfl⟩
        (fun _ _ _ ⟨hm, hr⟩ hs =>
          let ⟨seg, h1, h2, h3⟩ := prefixMatch_step_bwd hm hr hs
          ⟨seg, h1, h2, h3⟩) q
      exact ⟨p', (prefixMatch_halted_iff hlast).mpr hqhalt, hlast.output.trans hqout⟩
    · rintro ⟨p', hp'halt, hp'out⟩
      obtain ⟨q, ⟨-, hlast⟩, -⟩ := exists_compPath_prefix_fwd p'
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
    simpa [Cfg.inputSymbol_eq_inputAt, fbCfg] using hsym
  have hws : (fbCfg w (some q) ⟨j + 1, by omega⟩ []).workTapeSymbols = Fin.elim0 :=
    funext fun i => i.elim0
  rw [MultiTapeTM.step_of_state rfl, hread, hws, htr]
  tm_step [fbCfg]

private lemma runFrom_firstBit_skip (x adv : List Bool) (k : ℕ) (hk : k ≤ x.length) :
    firstBitAfterFrameTM.runFrom
      (fbCfg (delimit x ++ adv) (some .skipMarker) ⟨1, by grind [length_delimit_append]⟩ [])
      (2 * k) =
      fbCfg (delimit x ++ adv) (some .skipMarker)
        ⟨2 * k + 1, by grind [length_delimit_append]⟩ [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := getElem?_delimit_append x adv (by omega : k < x.length)
    conv_lhs => rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    rw [runFrom_succ, runFrom_succ, ih (by omega),
      fbCfg_step_right (q := .skipMarker) (q' := .skipBit) (hj := by grind [length_delimit_append])
        h.1 (by simp [firstBitAfterFrameTM]),
      fbCfg_step_right (q := .skipBit) (q' := .skipMarker) (hj := by grind [length_delimit_append])
        h.2 (by simp [firstBitAfterFrameTM])]
    tm_step [fbCfg]

/-- `firstBitAfterFrameTM` computes `[adv.headD false]` on `delimit x ++ adv` in
`2 * (x.length + 1)` steps and `0` work-tape space. -/
theorem firstBitAfterFrameTM_computesInTimeAndSpace (x adv : List Bool) :
    firstBitAfterFrameTM.ComputesInTimeAndSpace (delimit x ++ adv) [adv.headD false]
      (2 * (x.length + 1)) 0 := by
  have hlen := length_delimit_append x adv
  have hread : firstBitAfterFrameTM.step
      (fbCfg (delimit x ++ adv) (some .readFirst) ⟨2 * x.length + 2, by omega⟩ []) =
      fbCfg (delimit x ++ adv) none ⟨2 * x.length + 2, by omega⟩ [adv.headD false] := by
    rw [MultiTapeTM.step_of_state rfl,
      show (fbCfg (delimit x ++ adv) (some .readFirst)
          ⟨2 * x.length + 2, by omega⟩ []).inputSymbol =
        adv[0]? by simpa [Cfg.inputSymbol_eq_inputAt, fbCfg] using
          getElem?_delimit_append_boundary x adv 0,
      show (fbCfg (delimit x ++ adv) (some .readFirst)
        ⟨2 * x.length + 2, by omega⟩ []).workTapeSymbols = Fin.elim0 from funext fun i => i.elim0]
    cases adv <;> tm_step [firstBitAfterFrameTM, fbCfg]
  have htot : firstBitAfterFrameTM.runFrom (firstBitAfterFrameTM.initCfg (delimit x ++ adv))
      (2 * (x.length + 1)) =
      fbCfg (delimit x ++ adv) none ⟨2 * x.length + 2, by omega⟩ [adv.headD false] := by
    rw [show firstBitAfterFrameTM.initCfg (delimit x ++ adv) =
        fbCfg _ (some .skipMarker) ⟨1, by omega⟩ [] from Cfg.ext_zero_tapes rfl rfl rfl,
      show 2 * (x.length + 1) = 2 * x.length + 1 + 1 by omega, runFrom_succ, runFrom_succ,
      runFrom_firstBit_skip x adv x.length le_rfl,
      fbCfg_step_right (q := .skipMarker) (q' := .readFirst) (hj := by omega)
        (getElem?_delimit_append_length x adv) (by simp [firstBitAfterFrameTM]), hread]
  exact ⟨⟨2 * (x.length + 1), by simp only [Cfg.Halted, htot, fbCfg], by simp only [htot, fbCfg]⟩,
    runsInTime_iff_halted.mpr (by simp only [Cfg.Halted, htot, fbCfg]),
    fun _ => by simp [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space]⟩

end Turing
