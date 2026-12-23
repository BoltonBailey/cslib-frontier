/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextSensitive.LinearBoundedAutomaton
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Space
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Basic.Finite.Sum

/-!
# Linear-bounded automaton tape compression and exact space

Formalizes constant-factor work-tape compression for linear-bounded automata
([Mateescu and Salomaa][MateescuSalomaa1997], §2.4, Theorem 2.7) and equivalence with exact-space
LBAs (Definition 2.6).

## Space-model note

`Turing.MultiTapeNTM.RunsInSpace.numTapes_le` proves `k ≤ s` unconditionally because the initial
configuration visits cell `0` on each work tape, so for `k = 1`, `RunsInSpace ... 0` is impossible
on `w = []`. The sharpest possible work-tape budget on `Turing.MultiTapeNTM 1` is `max w.length 1`:
exact `w.length` cells for `w ≠ []`, and `1` cell on `w = []`.

Given `K > 0`, `M.compress K hK` marks cell `0` (`isOrigin = true`) in one init step, then simulates
`M` step-for-step by folding `[0, ∞)` and `(-∞, -1]` into `2 * K`-slot blocks on cells
`0, ..., (s - 1) / K` (via `Turing.MultiTapeNTM.RunPath.natAbs_lt_spaceUsedByTape`).

## Main definitions and results

* `Cslib.LinearBoundedAutomaton.IsExactSpace`, `compress`, `Cslib.Language.IsExactLinearBounded`.
* `Cslib.LinearBoundedAutomaton.compress_runsInSpace`, `compress_language`, `compress_isExactSpace`,
  `exists_exactSpace`, and `Cslib.Language.isLinearBounded_iff_isExactLinearBounded`.

## References

* [A. Mateescu and A. Salomaa, *Aspects of Classical Language Theory*,
  Handbook of Formal Languages, Vol. 1, Ch. 4][MateescuSalomaa1997]
-/

public section

namespace Cslib

open _root_.Turing

namespace LinearBoundedAutomaton

variable {T : Type*}

/-- An LBA runs in exact space when every computation prefix on `M.framedInput w` visits at most
`max w.length 1` work-tape cells: exact `w.length` cells for `w ≠ []`, and `1` cell for `w = []`
(the minimum allowed by `Turing.MultiTapeNTM.RunsInSpace.numTapes_le`). -/
@[expose] def IsExactSpace (M : LinearBoundedAutomaton T) : Prop :=
  ∀ w : List T, M.ntm.RunsInSpace (M.framedInput w) (max w.length 1)

/-- On every nonempty word `w`, an exact-space LBA visits at most `w.length` work-tape cells. -/
theorem IsExactSpace.runsInSpace_of_ne_nil {M : LinearBoundedAutomaton T} (hM : M.IsExactSpace)
    {w : List T} (hw : w ≠ []) : M.ntm.RunsInSpace (M.framedInput w) w.length := by
  simpa only [Nat.max_eq_left (List.length_pos_of_ne_nil hw)] using hM w

/-- On the empty word `[]`, an exact-space LBA visits at most `1` work-tape cell. -/
theorem IsExactSpace.runsInSpace_nil {M : LinearBoundedAutomaton T} (hM : M.IsExactSpace) :
    M.ntm.RunsInSpace (M.framedInput []) 1 :=
  hM []

/-! ### Block-folded tape representation and coordinate stepping -/

private structure Slot (K : ℕ) where
  isNeg : Bool
  idx : Fin K
  deriving DecidableEq
private structure BlockData (S : Type) (K : ℕ) where
  isOrigin : Bool
  cells : Slot K → Option S
private inductive CompSymbol (S : Type) (K : ℕ) where
  | io (s : S)
  | block (b : BlockData S K)
private inductive CompState (Q : Type) (K : ℕ) where
  | init
  | sim (q : Q) (slot : Slot K)

private theorem finite_slot (K : ℕ) : Finite (Slot K) :=
  Finite.of_injective (fun s : Slot K => (s.isNeg, s.idx)) fun ⟨_, _⟩ ⟨_, _⟩ h => by simp_all
private theorem finite_compSymbol {S : Type} [Finite S] (K : ℕ) : Finite (CompSymbol S K) := by
  have : Finite (Slot K) := finite_slot K
  have : Finite (BlockData S K) := Finite.of_injective
    (fun b : BlockData S K => (b.isOrigin, b.cells)) fun ⟨_, _⟩ ⟨_, _⟩ h => by simp_all
  exact Finite.of_injective
    (fun | CompSymbol.io a => Sum.inl a | CompSymbol.block b => Sum.inr b)
    (fun x y h => by cases x <;> cases y <;> simp_all)
private theorem finite_compState {Q : Type} [Finite Q] (K : ℕ) : Finite (CompState Q K) := by
  have : Finite (Slot K) := finite_slot K
  exact Finite.of_injective
    (fun | CompState.init => none | CompState.sim q sl => some (q, sl))
    (fun x y h => by cases x <;> cases y <;> simp_all)

private def magOfInt : ℤ → ℕ
  | .ofNat n => n
  | .negSucc n => n
private def blockOfInt (K : ℕ) (z : ℤ) : ℕ := magOfInt z / K
private def slotOfInt {K : ℕ} (hK : 0 < K) : ℤ → Slot K
  | .ofNat n => ⟨false, ⟨n % K, Nat.mod_lt n hK⟩⟩
  | .negSucc n => ⟨true, ⟨n % K, Nat.mod_lt n hK⟩⟩

private theorem eq_of_coord_eq {K : ℕ} {hK : 0 < K} {z₁ z₂ : ℤ}
    (hb : blockOfInt K z₁ = blockOfInt K z₂) (hs : slotOfInt hK z₁ = slotOfInt hK z₂) :
    z₁ = z₂ := by
  rcases z₁ with n₁ | n₁ <;> rcases z₂ with n₂ | n₂ <;> simp only [blockOfInt, slotOfInt,
    magOfInt, Slot.mk.injEq, Fin.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and,
    true_and] at hb hs
  · exact congrArg Int.ofNat (by rw [← Nat.div_add_mod n₁ K, hb, hs, Nat.div_add_mod])
  · exact congrArg Int.negSucc (by rw [← Nat.div_add_mod n₁ K, hb, hs, Nat.div_add_mod])

private structure StepRes (K : ℕ) where
  slot : Slot K
  move : SignType
private def effectiveDir : Bool → SignType → SignType
  | false, d => d
  | true, .neg => .pos
  | true, .zero => .zero
  | true, .pos => .neg
private def stepEff {K : ℕ} (hK : 0 < K) (isOrigin : Bool) (s : Slot K) : SignType → StepRes K
  | .zero => ⟨s, .zero⟩
  | .pos =>
    if h : s.idx.val + 1 < K then ⟨⟨s.isNeg, ⟨s.idx.val + 1, h⟩⟩, .zero⟩
    else ⟨⟨s.isNeg, ⟨0, hK⟩⟩, .pos⟩
  | .neg =>
    if h : 0 < s.idx.val then ⟨⟨s.isNeg, ⟨s.idx.val - 1, by omega⟩⟩, .zero⟩
    else if isOrigin then ⟨⟨!s.isNeg, ⟨0, hK⟩⟩, .zero⟩
    else ⟨⟨s.isNeg, ⟨K - 1, by omega⟩⟩, .neg⟩
private def stepCoord {K : ℕ} (hK : 0 < K) (isOrigin : Bool) (s : Slot K) (dir : SignType) :
    StepRes K := stepEff hK isOrigin s (effectiveDir s.isNeg dir)

private theorem stepEff_spec {K : ℕ} (hK : 0 < K) (isNeg : Bool) (n : ℕ) :
    (let r := stepEff hK (decide (n / K = 0)) ⟨isNeg, ⟨n % K, Nat.mod_lt n hK⟩⟩ .pos
     ((n / K : ℕ) : ℤ) + r.move = (((n + 1) / K : ℕ) : ℤ) ∧
       r.slot = ⟨isNeg, ⟨(n + 1) % K, Nat.mod_lt _ hK⟩⟩) ∧
    (let r := stepEff hK (decide ((n + 1) / K = 0)) ⟨isNeg, ⟨(n + 1) % K, Nat.mod_lt _ hK⟩⟩ .neg
     (((n + 1) / K : ℕ) : ℤ) + r.move = ((n / K : ℕ) : ℤ) ∧
       r.slot = ⟨isNeg, ⟨n % K, Nat.mod_lt n hK⟩⟩) := by
  have hdm := Nat.mod_add_div n K
  have hlt := Nat.mod_lt n hK
  have hmul := Nat.mul_add_one K (n / K)
  by_cases h : n % K + 1 < K
  · have ⟨hq, hr⟩ : (n + 1) / K = n / K ∧ (n + 1) % K = n % K + 1 :=
      (Nat.div_mod_unique hK).mpr ⟨by omega, h⟩
    simp [stepEff, h, hq, hr]
  · have ⟨hq, hr⟩ : (n + 1) / K = n / K + 1 ∧ (n + 1) % K = 0 :=
      (Nat.div_mod_unique hK).mpr ⟨by omega, hK⟩
    have hmod : n % K = K - 1 := by omega
    simp [stepEff, hq, hr, hmod, show ¬ K - 1 + 1 < K by omega, SignType.cast]
private theorem stepCoord_spec {K : ℕ} (hK : 0 < K) (z : ℤ) (dir : SignType) :
    let res := stepCoord hK (decide (blockOfInt K z = 0)) (slotOfInt hK z) dir
    (blockOfInt K z : ℤ) + res.move = (blockOfInt K (z + dir) : ℤ) ∧
      res.slot = slotOfInt hK (z + dir) := by
  match z, dir with
  | .ofNat _, .zero | .negSucc _, .zero => simp [stepCoord, stepEff, effectiveDir, slotOfInt]
  | .ofNat n, .pos => exact (stepEff_spec hK false n).1
  | .ofNat 0, .neg =>
    rw [show Int.ofNat 0 + (SignType.neg.cast : ℤ) = Int.negSucc 0 from rfl]
    simp [stepCoord, stepEff, effectiveDir, blockOfInt, slotOfInt, magOfInt]
  | .ofNat (m + 1), .neg =>
    rw [show Int.ofNat (m + 1) + (SignType.neg.cast : ℤ) = Int.ofNat m from
      Int.add_neg_cancel_right (m : ℤ) 1]
    exact (stepEff_spec hK false m).2
  | .negSucc n, .neg => exact (stepEff_spec hK true n).1
  | .negSucc 0, .pos =>
    simp [stepCoord, stepEff, effectiveDir, blockOfInt, slotOfInt, magOfInt, SignType.cast]
  | .negSucc (m + 1), .pos => exact (stepEff_spec hK true m).2

/-! ### Compressed machine and step simulation -/

private abbrev ioEmb (K : ℕ) {S : Type} : S ↪ CompSymbol S K :=
  ⟨CompSymbol.io, fun _ _ h => CompSymbol.io.inj h⟩
private abbrev ioMap (K : ℕ) {S : Type} (l : List S) : List (CompSymbol S K) := l.map CompSymbol.io
private def decodeIO {S : Type} {K : ℕ} : Option (CompSymbol S K) → Option S
  | some (.io s) => some s
  | _ => none
private def decodeCell {S : Type} {K : ℕ} : Option (CompSymbol S K) → BlockData S K
  | some (.block b) => b
  | _ => ⟨false, fun _ => none⟩
private def initAction (M : LinearBoundedAutomaton T) {K : ℕ} (hK : 0 < K) :
    Action 1 (CompSymbol M.Symbol K) (CompState M.State K) :=
  ⟨.zero, fun _ => (some (some (.block ⟨true, fun _ => none⟩)), .zero), none,
    some (.sim M.ntm.q₀ ⟨false, ⟨0, hK⟩⟩)⟩

private def compAction {S Q : Type} {K : ℕ} (hK : 0 < K) (sl : Slot K)
    (cell : Option (CompSymbol S K)) (act : Action 1 S Q) :
    Action 1 (CompSymbol S K) (CompState Q K) :=
  let bd := decodeCell cell
  let (writeSym, moveDir) := act.workTapes 0
  let res := stepCoord hK bd.isOrigin sl moveDir
  let writeOpt : Option (Option (CompSymbol S K)) := match writeSym with
    | none => none
    | some sym => some (some (.block { bd with cells := Function.update bd.cells sl sym }))
  ⟨act.inputTape, fun _ => (writeOpt, res.move), act.output.map CompSymbol.io,
    act.state.map fun q' => .sim q' res.slot⟩

private def compNTM (M : LinearBoundedAutomaton T) {K : ℕ} (hK : 0 < K) :
    MultiTapeNTM 1 (CompSymbol M.Symbol K) (CompState M.State K) where
  q₀ := .init
  Tr q inp work act' := match q with
    | .init => act' = initAction M hK
    | .sim q₀ sl => ∃ act : Action 1 M.Symbol M.State,
        M.ntm.Tr q₀ (decodeIO inp) (fun _ => (decodeCell (work 0)).cells sl) act ∧
        act' = compAction hK sl (work 0) act

section Simulation

private abbrev CompCfg (M : LinearBoundedAutomaton T) (K : ℕ) (inp : List M.Symbol) :=
  Cfg 1 (CompSymbol M.Symbol K) (CompState M.State K) (ioMap K inp)

variable {M : LinearBoundedAutomaton T} {K : ℕ} {hK : 0 < K} {inp : List M.Symbol}

private structure SimRel (M : LinearBoundedAutomaton T) {K : ℕ} (hK : 0 < K)
    {inp : List M.Symbol} (c : Cfg 1 M.Symbol M.State inp) (c' : CompCfg M K inp) : Prop where
  state : c'.state = c.state.map fun q => .sim q (slotOfInt hK (c.workTapePos 0))
  inputPos : c'.inputPos.val = c.inputPos.val
  workTapePos : c'.workTapePos 0 = (blockOfInt K (c.workTapePos 0) : ℤ)
  originMark : ∀ b : ℕ, (decodeCell (c'.workTapes 0 (b : ℤ))).isOrigin = decide (b = 0)
  tapeContents : ∀ z : ℤ,
    (decodeCell (c'.workTapes 0 (blockOfInt K z : ℤ))).cells (slotOfInt hK z) = c.workTapes 0 z
  output : c'.output = ioMap K c.output

private theorem simRel_init (M : LinearBoundedAutomaton T) (hK : 0 < K) (inp : List M.Symbol) :
    SimRel M hK (M.ntm.initCfg inp)
      ((initAction M hK).apply ((compNTM M hK).initCfg (ioMap K inp))) where
  state := by simp [initAction, Action.apply, slotOfInt]
  inputPos := by simp [initAction, Action.apply]
  workTapePos := by simp [initAction, Action.apply, blockOfInt, magOfInt]
  originMark b := by by_cases hb : b = 0 <;> simp [initAction, Action.apply, decodeCell, hb]
  tapeContents z := by
    by_cases hb : blockOfInt K z = 0 <;> simp [initAction, Action.apply, decodeCell, hb]
  output := by simp [initAction, Action.apply, ioMap]
private theorem SimRel.decode_heads {c : Cfg 1 M.Symbol M.State inp} {c' : CompCfg M K inp}
    (h : SimRel M hK c c') :
    decodeIO c'.inputSymbol = c.inputSymbol ∧
      (fun _ => (decodeCell (c'.workTapeSymbols 0)).cells (slotOfInt hK (c.workTapePos 0))) =
        c.workTapeSymbols := by
  refine ⟨?_, funext fun i => by
    simp only [Fin.eq_zero i, Cfg.workTapeSymbols, h.workTapePos, h.tapeContents]⟩
  have hlen : (ioMap K inp).length = inp.length := List.length_map _
  have hpos := h.inputPos
  by_cases hb : c.inputPos.val = 0 ∨ c.inputPos.val = inp.length + 1
  · rw [inputSymbol_eq_none_of_boundary hb, inputSymbol_eq_none_of_boundary (by omega)]
    rfl
  · have hlt := c.inputPos.isLt
    rw [inputSymbolInner (c.inputPos.val - 1) (by omega) (by omega),
      inputSymbolInner (c.inputPos.val - 1) (by omega) (by omega), List.getElem_map]
    rfl
private theorem SimRel.apply {c : Cfg 1 M.Symbol M.State inp} {c' : CompCfg M K inp}
    (h : SimRel M hK c c') (act : Action 1 M.Symbol M.State) :
    SimRel M hK (act.apply c)
      ((compAction hK (slotOfInt hK (c.workTapePos 0)) (c'.workTapeSymbols 0) act).apply c') := by
  have horig : (decodeCell (c'.workTapeSymbols 0)).isOrigin =
      decide (blockOfInt K (c.workTapePos 0) = 0) := by
    simp only [Cfg.workTapeSymbols, h.workTapePos, h.originMark]
  have hsc := horig ▸ stepCoord_spec hK (c.workTapePos 0) (act.workTapes 0).2
  refine ⟨by simp only [Action.apply, compAction, hsc.2], ?_,
    by simp only [Action.apply, compAction, h.workTapePos, hsc.1], ?_, ?_,
    by rcases ho : act.output with _ | a <;> simp [Action.apply, compAction, ioMap, h.output, ho]⟩
  · have := val_moveInputPos_eq c'.inputPos act.inputTape
    have := val_moveInputPos_eq c.inputPos act.inputTape
    have := h.inputPos
    simp only [Action.apply, compAction, ioMap, List.length_map] at *
    omega
  · intro b
    rcases hw : (act.workTapes 0).1 with _ | sym
    · simp [Action.apply, compAction, hw, h.originMark]
    · simp only [Action.apply, compAction, hw, h.workTapePos]
      by_cases hb : b = blockOfInt K (c.workTapePos 0)
      · rw [hb]
        update_simp using horig
      · update_simp using h.originMark b
  · intro z'
    rcases hw : (act.workTapes 0).1 with _ | sym
    · simp [Action.apply, compAction, hw, h.tapeContents]
    · simp only [Action.apply, compAction, hw, h.workTapePos]
      by_cases hb : blockOfInt K z' = blockOfInt K (c.workTapePos 0)
      · rw [hb]
        update_simp
        change Function.update (decodeCell (c'.workTapeSymbols 0)).cells _ sym _ = _
        by_cases hs : slotOfInt hK z' = slotOfInt hK (c.workTapePos 0)
        · rw [hs, eq_of_coord_eq hb hs]
          update_simp
        · have hz : z' ≠ c.workTapePos 0 := fun h' => hs (h' ▸ rfl)
          update_simp
          simp [Cfg.workTapeSymbols, h.workTapePos, ← hb, h.tapeContents]
      · have hz : z' ≠ c.workTapePos 0 := fun h' => hb (congrArg (blockOfInt K) h')
        update_simp using h.tapeContents z'
private theorem simRel_step_forward {c c₂ : Cfg 1 M.Symbol M.State inp} {c' : CompCfg M K inp}
    (h : SimRel M hK c c') (hstep : M.ntm.Step c c₂) :
    ∃ c₂', (compNTM M hK).Step c' c₂' ∧ SimRel M hK c₂ c₂' := by
  rcases hq : c.state with _ | q
  · exact ⟨c', (MultiTapeNTM.step_of_halt (h.state.trans (hq ▸ rfl))).mpr rfl,
      (MultiTapeNTM.step_of_halt hq).mp hstep ▸ h⟩
  · simp only [MultiTapeNTM.Step, hq] at hstep
    obtain ⟨act, htr, rfl⟩ := hstep
    obtain ⟨hinp, hwork⟩ := h.decode_heads
    refine ⟨_, ?_, h.apply act⟩
    rw [MultiTapeNTM.Step, h.state, hq, Option.map_some]
    exact ⟨_, ⟨act, by rwa [hinp, hwork], rfl⟩, rfl⟩
private theorem simRel_step_backward {c : Cfg 1 M.Symbol M.State inp} {c' c₂' : CompCfg M K inp}
    (h : SimRel M hK c c') (hstep : (compNTM M hK).Step c' c₂') :
    ∃ c₂, M.ntm.Step c c₂ ∧ SimRel M hK c₂ c₂' := by
  rcases hq : c.state with _ | q
  · exact ⟨c, (MultiTapeNTM.step_of_halt hq).mpr rfl,
      (MultiTapeNTM.step_of_halt (h.state.trans (hq ▸ rfl))).mp hstep ▸ h⟩
  · simp only [MultiTapeNTM.Step, h.state, hq, Option.map_some, compNTM] at hstep
    obtain ⟨_, ⟨act, htr, rfl⟩, rfl⟩ := hstep
    obtain ⟨hinp, hwork⟩ := h.decode_heads
    refine ⟨act.apply c, ?_, h.apply act⟩
    rw [MultiTapeNTM.Step, hq]
    exact ⟨act, by rwa [← hinp, ← hwork], rfl⟩

private theorem compNTM_lift_forward (hK : 0 < K)
    (p : M.ntm.RunPath inp) (hp : p.head = M.ntm.initCfg inp) :
    ∃ p' : (compNTM M hK).ComputationPath (ioMap K inp), SimRel M hK p.last p'.last := by
  induction p using RelSeries.inductionOn' with
  | singleton c =>
    subst hp
    let c₀' := (compNTM M hK).initCfg (ioMap K inp)
    exact ⟨⟨(RelSeries.singleton _ c₀').snoc _ (⟨initAction M hK, rfl, rfl⟩ :
        (compNTM M hK).Step c₀' ((initAction M hK).apply c₀')), RelSeries.head_snoc _ _ _⟩,
      simRel_init M hK inp⟩
  | snoc p c hc ih =>
    obtain ⟨p', hrel⟩ := ih ((RelSeries.head_snoc p c hc).symm.trans hp)
    obtain ⟨c', hstep', hrel'⟩ := simRel_step_forward hrel hc
    exact ⟨⟨p'.toRunPath.snoc c' hstep', (RelSeries.head_snoc _ _ _).trans p'.head_eq⟩,
      by simpa only [RelSeries.last_snoc] using hrel'⟩
private theorem compNTM_lift_backward (hK : 0 < K)
    (p' : (compNTM M hK).RunPath (ioMap K inp))
    (hp' : p'.head = (compNTM M hK).initCfg (ioMap K inp)) :
    (p'.last = (compNTM M hK).initCfg (ioMap K inp) ∧ ∀ c' ∈ p', c'.workTapePos 0 = 0) ∨
      ∃ p : M.ntm.ComputationPath inp, SimRel M hK p.last p'.last ∧
        ∀ c' ∈ p', c'.workTapePos 0 = 0 ∨
          ∃ c ∈ p.toRunPath, c'.workTapePos 0 = (blockOfInt K (c.workTapePos 0) : ℤ) := by
  induction p' using RelSeries.inductionOn' with
  | singleton c' => exact .inl ⟨hp', fun _ ⟨_, hi⟩ => hi ▸ congrArg (·.workTapePos 0) hp'⟩
  | snoc q' c' hc' ih =>
    rcases ih ((RelSeries.head_snoc q' c' hc').symm.trans hp') with ⟨hlast, hzero⟩ | ⟨p, hrel, hpos⟩
    · change (compNTM M hK).Step q'.last c' at hc'
      rw [hlast] at hc'
      obtain ⟨_, rfl, rfl⟩ := hc'
      exact .inr ⟨⟨RelSeries.singleton _ (M.ntm.initCfg inp), rfl⟩,
        by simpa only [RelSeries.last_snoc, RelSeries.last_singleton] using simRel_init M hK inp,
        fun x hx => .inl <| (RelSeries.mem_snoc.mp hx).elim (hzero x)
          fun h => h ▸ by simp [initAction, Action.apply]⟩
    · obtain ⟨c, hstep, hrel'⟩ := simRel_step_backward hrel hc'
      exact .inr ⟨⟨p.toRunPath.snoc c hstep, (RelSeries.head_snoc _ _ _).trans p.head_eq⟩,
        by simpa only [RelSeries.last_snoc] using hrel',
        fun x hx => (RelSeries.mem_snoc.mp hx).elim
          (fun hx => (hpos x hx).imp_right
            fun ⟨y, hy, hp⟩ => ⟨y, by simp [RelSeries.mem_snoc, hy], hp⟩)
          fun h => .inr ⟨c, by simp [RelSeries.mem_snoc], h ▸ hrel'.workTapePos⟩⟩
private theorem compNTM_runsInSpace (hK : 0 < K) {s : ℕ} (hs : M.ntm.RunsInSpace inp s) :
    (compNTM M hK).RunsInSpace (ioMap K inp) ((s - 1) / K + 1) := by
  intro p'
  let S : Finset ℤ := Finset.Icc (0 : ℤ) (((s - 1) / K : ℕ) : ℤ)
  have hmem0 : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg _⟩
  refine (MultiTapeNTM.RunPath.space_le_sum_card p'.toRunPath (S := fun _ => S)
    fun c' hc' i => ?_).trans (by simp [S, Int.card_Icc])
  rw [Fin.eq_zero i]
  rcases compNTM_lift_backward hK p'.toRunPath p'.head_eq with ⟨-, hzero⟩ | ⟨p, -, hpos⟩
  · exact hzero c' hc' ▸ hmem0
  · rcases hpos c' hc' with h0 | ⟨_, ⟨j, rfl⟩, hce⟩
    · exact h0 ▸ hmem0
    · have hhead := (RelSeries.head_take p.toRunPath j).trans p.head_eq
      have hlt := (MultiTapeNTM.RunPath.natAbs_lt_spaceUsedByTape (p.toRunPath.take j) 0
        (fun z => congrArg (·.workTapes 0 z) hhead) (congrArg (·.workTapePos 0) hhead)).1
      have hsub : MultiTapeNTM.RunPath.spaceUsedByTape (p.toRunPath.take j) 0 ≤ p.space := by
        simpa [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space,
          MultiTapeNTM.RunPath.spaceUsedByTape] using Finset.card_le_card
          (MultiTapeNTM.RunPath.visitedByTapeHead_take_subset p.toRunPath j 0)
      have hmag :
          magOfInt ((p.toRunPath j).workTapePos 0) ≤ ((p.toRunPath j).workTapePos 0).natAbs := by
        cases (p.toRunPath j).workTapePos 0 <;> simp [magOfInt]
      exact hce ▸ Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr <|
        Nat.div_le_div_right (hmag.trans (Nat.le_sub_one_of_lt
          (((RelSeries.last_take p.toRunPath j) ▸ hlt).trans_le (hsub.trans (hs p)))))⟩

end Simulation

/-! ### Constant-factor tape compression -/

private theorem ioMap_framedInput (M : LinearBoundedAutomaton T) (K : ℕ) (w : List T) :
    ioMap K (M.framedInput w) =
      CompSymbol.io M.leftEnd :: w.map (M.embed.trans (ioEmb K)) ++ [CompSymbol.io M.rightEnd] := by
  simp only [ioMap, framedInput, List.map_cons, List.map_append, List.map_map]
  rfl

/-- **Constant-factor tape compression** ([Mateescu and Salomaa][MateescuSalomaa1997], §2.4,
Theorem 2.7): fold both half-tapes of `M` into `2 * K`-slot blocks so that every `s`-cell
computation uses at most `(s - 1) / K + 1` work-tape cells. -/
def compress (M : LinearBoundedAutomaton T) (K : ℕ) (hK : 0 < K) : LinearBoundedAutomaton T where
  Symbol := CompSymbol M.Symbol K
  finiteSymbol := @finite_compSymbol _ M.finiteSymbol K
  State := CompState M.State K
  finiteState := @finite_compState _ M.finiteState K
  embed := M.embed.trans (ioEmb K)
  leftEnd := CompSymbol.io M.leftEnd
  rightEnd := CompSymbol.io M.rightEnd
  leftEnd_ne_rightEnd h := M.leftEnd_ne_rightEnd (CompSymbol.io.inj h)
  leftEnd_notMem_range := fun ⟨a, ha⟩ => M.leftEnd_notMem_range ⟨a, CompSymbol.io.inj ha⟩
  rightEnd_notMem_range := fun ⟨a, ha⟩ => M.rightEnd_notMem_range ⟨a, CompSymbol.io.inj ha⟩
  acceptSymbol := CompSymbol.io M.acceptSymbol
  ntm := compNTM M hK
  spaceCoeff := M.spaceCoeff
  spaceConst := M.spaceConst
  runsInLinearSpace w := by
    have h1 : 1 ≤ M.spaceCoeff * w.length + M.spaceConst := (M.runsInLinearSpace w).numTapes_le
    have hdiv := Nat.div_le_self (M.spaceCoeff * w.length + M.spaceConst - 1) K
    exact (ioMap_framedInput M K w).symm ▸ (compNTM_runsInSpace hK (M.runsInLinearSpace w)).mono
      (by omega)

/-- **Tape compression theorem** ([Mateescu and Salomaa][MateescuSalomaa1997], §2.4, Theorem 2.7):
compressing `M` by factor `K > 0` reduces a work-tape space bound `s` to `(s - 1) / K + 1`. -/
theorem compress_runsInSpace (M : LinearBoundedAutomaton T) (K : ℕ) (hK : 0 < K)
    {w : List T} {s : ℕ} (hs : M.ntm.RunsInSpace (M.framedInput w) s) :
    (M.compress K hK).ntm.RunsInSpace ((M.compress K hK).framedInput w) ((s - 1) / K + 1) := by
  rw [show (M.compress K hK).framedInput w = ioMap K (M.framedInput w) from
    (ioMap_framedInput M K w).symm]
  exact compNTM_runsInSpace hK hs

/-- Tape compression preserves the recognized language. -/
theorem compress_language (M : LinearBoundedAutomaton T) (K : ℕ) (hK : 0 < K) :
    (M.compress K hK).language = M.language := by
  ext w
  simp only [mem_language_iff, Accepts]
  rw [show (M.compress K hK).framedInput w = ioMap K (M.framedInput w) from
    (ioMap_framedInput M K w).symm]
  constructor
  · rintro ⟨p', hhalt', hout'⟩
    rcases compNTM_lift_backward hK p'.toRunPath p'.head_eq with ⟨hlast, -⟩ | ⟨p, hrel, -⟩
    · exact absurd (congrArg Cfg.state hlast |>.symm.trans hhalt') (Option.some_ne_none _)
    · exact ⟨p, Option.map_eq_none_iff.mp (hrel.state.symm.trans hhalt'),
        List.map_injective_iff.mpr (fun _ _ h => CompSymbol.io.inj h)
          (hrel.output.symm.trans hout')⟩
  · rintro ⟨p, hhalt, hout⟩
    obtain ⟨p', hrel⟩ := compNTM_lift_forward hK p.toRunPath p.head_eq
    exact ⟨p', hrel.state.trans (hhalt ▸ rfl), hrel.output.trans (hout ▸ rfl)⟩

/-- Compressing `M` by `M.spaceCoeff + M.spaceConst + 1` yields an exact-space LBA. -/
theorem compress_isExactSpace (M : LinearBoundedAutomaton T) :
    (M.compress (M.spaceCoeff + M.spaceConst + 1) (Nat.succ_pos _)).IsExactSpace := by
  intro w
  refine (M.compress_runsInSpace (M.spaceCoeff + M.spaceConst + 1) (Nat.succ_pos _)
    (M.runsInLinearSpace w)).mono (Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul ?_))
  have := Nat.le_mul_of_pos_right M.spaceConst (Nat.le_max_right w.length 1)
  have := Nat.mul_le_mul_left M.spaceCoeff (Nat.le_max_left w.length 1)
  simp only [Nat.add_mul, Nat.one_mul]
  omega

/-- Every linear-bounded automaton has an equivalent exact-space linear-bounded automaton. -/
theorem exists_exactSpace (M : LinearBoundedAutomaton T) :
    ∃ M' : LinearBoundedAutomaton T, M'.IsExactSpace ∧ M'.language = M.language :=
  ⟨M.compress (M.spaceCoeff + M.spaceConst + 1) (Nat.succ_pos _),
    M.compress_isExactSpace, M.compress_language _ _⟩

end LinearBoundedAutomaton

namespace Language

/-- The class of languages recognized by an exact-space linear-bounded automaton
([Mateescu and Salomaa][MateescuSalomaa1997], §2.4, Definition 2.6). -/
@[expose] def IsExactLinearBounded {T : Type*} (L : Language T) : Prop :=
  ∃ M : LinearBoundedAutomaton T, M.IsExactSpace ∧ M.language = L

/-- Affine-space linear-bounded automata and exact-space linear-bounded automata recognize the same
class of languages. -/
theorem isLinearBounded_iff_isExactLinearBounded {T : Type*} {L : Language T} :
    IsLinearBounded L ↔ IsExactLinearBounded L :=
  ⟨fun ⟨M, hL⟩ => hL ▸ M.exists_exactSpace, fun ⟨M, _, hL⟩ => ⟨M, hL⟩⟩

end Language

end Cslib
