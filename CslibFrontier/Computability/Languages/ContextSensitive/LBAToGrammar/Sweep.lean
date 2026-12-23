/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextSensitive.LBAToGrammar.Grammar

/-!
# Configuration representation and unified sweep invariants for LBA-to-grammar translation

Internal Layer-A invariant module under `Cslib.LBAToGrammar.Internal` defining the machine
configuration representation `TapeRep`, pure head-movement correctness, generic single-head sweep
invariants (`HeadRightInv`, `HeadLeftInv`), and the bundled right-sweep and left-sweep invariants
(`RightInv`, `LeftInv`) driving both soundness and completeness.

## Main definitions

* `Cslib.LBAToGrammar.Internal.UniqueAt`, `AllNone`: single-head list uniqueness predicates.
* `Cslib.LBAToGrammar.Internal.TapeRep`: agreement between a grammar cell array and a 1-work-tape
  `Turing.Cfg` on `M.framedInput w`.
* `Cslib.LBAToGrammar.Internal.RightInv`, `LeftInv`: bundled right-sweep and left-sweep invariants
  combining `ValidCells`, work-tape tracks, and generic single-head invariants.

## Main results

* `Cslib.LBAToGrammar.Internal.tapeRep_initCells`: `initCells M w` represents the initial
  configuration on `M.framedInput w`.
* `Cslib.LBAToGrammar.Internal.RightInv.ofTapeRep`, `RightInv.local`, `RightInv.move`,
  `RightInv.turnLeft`: right-sweep preservation and turnaround onto `act.apply c`.
* `Cslib.LBAToGrammar.Internal.LeftInv.local`, `LeftInv.move`, `LeftInv.at_zero`: left-sweep
  preservation and recovery of `TapeRep` at cell `0`.
* `Cslib.LBAToGrammar.Internal.RightInv.scanRight_exists`, `RightInv.depositRight_exists`,
  `RightInv.end_carries`, `LeftInv.depositLeft_exists`: deterministic progress lemmas.
-/

public section

namespace Cslib.LBAToGrammar.Internal

open _root_.Turing

variable {T : Type}

/-! ### Private local-operator lemmas and list-uniqueness primitives -/

private theorem slotToInt_injective {K j₁ j₂ : ℕ} {neg₁ neg₂ : Bool} {r₁ r₂ : Fin K}
    (h : slotToInt K j₁ neg₁ r₁ = slotToInt K j₂ neg₂ r₂) :
    j₁ = j₂ ∧ neg₁ = neg₂ ∧ r₁ = r₂ := by
  have hpair : neg₁ = neg₂ ∧ K * j₁ + r₁.val = K * j₂ + r₂.val := by
    cases neg₁ <;> cases neg₂ <;> simp only [slotToInt, Bool.false_eq_true, ↓reduceIte] at h
    · exact ⟨rfl, by grind⟩
    · omega
    · omega
    · exact ⟨rfl, by grind⟩
  have hK : 0 < K := Nat.pos_of_ne_zero fun h0 => absurd r₁.isLt (by simp [h0])
  have hdiv := congrArg (· / K) hpair.2
  have hmod := congrArg (· % K) hpair.2
  simp only [Nat.mul_add_div hK, Nat.div_eq_of_lt r₁.isLt, Nat.div_eq_of_lt r₂.isLt,
    Nat.add_zero] at hdiv
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] at hmod
  exact ⟨hdiv, hpair.1, Fin.ext hmod⟩

@[local simp] private theorem stepHeadOpt_true {H C : Type*} (cur : Option H)
    (step : H → Option (HeadStepOutcome H C)) :
    stepHeadOpt true cur step = some (cur, true, none) := rfl

@[local simp] private theorem stepHeadOpt_false_none {H C : Type*}
    (step : H → Option (HeadStepOutcome H C)) :
    stepHeadOpt false none step = some (none, false, none) := rfl

@[local simp] private theorem stepHeadOpt_false_some {H C : Type*} (h : H)
    (step : H → Option (HeadStepOutcome H C)) :
    stepHeadOpt false (some h) step = (step h).map HeadStepOutcome.toStep := rfl

@[local simp] private theorem depositOpt_none {H C : Type*} (deposit : C → H) (cur : Option H) :
    depositOpt deposit none cur = some cur := rfl

@[local simp] private theorem depositOpt_some_none {H C : Type*} (deposit : C → H) (c : C) :
    depositOpt deposit (some c) none = some (some (deposit c)) := rfl

section UniqueList

variable {α β : Type*}

/-- Exactly one entry of `xs` (index `j₀`) satisfies `f xs[j] = some v`; all others are `none`. -/
@[expose] def UniqueAt (f : α → Option β) (xs : List α) (j₀ : Fin xs.length) (v : β) : Prop :=
  ∀ j : Fin xs.length, f xs[j] = if j = j₀ then some v else none

/-- Every entry of `xs` satisfies `f xs[j] = none`. -/
@[expose] def AllNone (f : α → Option β) (xs : List α) : Prop :=
  ∀ j : Fin xs.length, f xs[j] = none

variable {f : α → Option β} {xs : List α} {j₀ : Fin xs.length} {v : β}

private theorem UniqueAt.get_eq (h : UniqueAt f xs j₀ v) {m : ℕ} (hm : m < xs.length)
    (heq : j₀.val = m) : f xs[m] = some v := by
  simpa [Fin.getElem_fin, heq] using h j₀

private theorem UniqueAt.get_ne (h : UniqueAt f xs j₀ v) {m : ℕ} (hm : m < xs.length)
    (hne : j₀.val ≠ m) : f xs[m] = none := by
  have hne' : (⟨m, hm⟩ : Fin xs.length) ≠ j₀ := fun e => hne (congrArg Fin.val e).symm
  simpa [hne'] using h ⟨m, hm⟩

private theorem UniqueAt.set_unchanged (h : UniqueAt f xs j₀ v) {m : ℕ} (hm : m < xs.length)
    {d' : α} (hd : f d' = f xs[m]) : UniqueAt f (xs.set m d') ⟨j₀.val, by simp⟩ v := fun j =>
  by grind [h ⟨j.val, by simpa using j.isLt⟩]

private theorem UniqueAt.set_target (h : UniqueAt f xs j₀ v) {m : ℕ} (heq : j₀.val = m)
    {d' : α} {v' : β} (hd : f d' = some v') : UniqueAt f (xs.set m d') ⟨j₀.val, by simp⟩ v' :=
  fun j => by grind [h ⟨j.val, by simpa using j.isLt⟩]

private theorem UniqueAt.set_clear (h : UniqueAt f xs j₀ v) {m : ℕ} (heq : j₀.val = m) {d' : α}
    (hd : f d' = none) : AllNone f (xs.set m d') := fun j =>
  by grind [h ⟨j.val, by simpa using j.isLt⟩]

private theorem AllNone.set_some (h : AllNone f xs) {m k : ℕ} {d' : α}
    (hk : k < (xs.set m d').length) (hkm : k = m) {v' : β} (hd : f d' = some v') :
    UniqueAt f (xs.set m d') ⟨k, hk⟩ v' := fun j =>
  by grind [h ⟨j.val, by simpa using j.isLt⟩]

private theorem getElem_set_fin_field_eq (g : α → β) {m : ℕ} (hm : m < xs.length) {d' : α}
    (hd : g d' = g xs[m]) (j : Fin xs.length) :
    g (xs.set m d')[(⟨j.val, by simp⟩ : Fin (xs.set m d').length)] = g xs[j] :=
  getElem_set_field_eq g hm hd j.isLt

end UniqueList

section LocalStepLemmas

variable {M : LinearBoundedAutomaton T}

private theorem stepInCell_eq_some_iff {orig : T} {pos : CellPos} {inSym : Option M.Symbol}
    {move : SignType} {loc : InHeadLoc} {out : HeadStepOutcome InHeadLoc Unit} :
    stepInCell M orig pos inSym move loc = some out ↔
      loc ≠ .leavingLeft ∧ inHeadValidPos pos loc ∧ inHeadSymbol M orig loc = inSym ∧
      out = moveInHead pos loc move := by
  classical
  cases loc with
  | leavingLeft => simp [stepInCell]
  | leftBlank | leftEnd | onCell | rightEnd | rightBlank =>
    simp only [stepInCell, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    split_ifs with h <;> grind

private theorem stepWorkCell_atSlot_eq_some_iff {pos : CellPos} {workSym : Option M.Symbol}
    {dir : SignType} {track : Bool → Fin (blockSize M) → Option M.Symbol} {neg : Bool}
    {r : Fin (blockSize M)} {out : HeadStepOutcome (WorkHeadLoc (blockSize M)) Bool} :
    stepWorkCell M pos workSym dir track (.atSlot neg r) = some out ↔
      track neg r = workSym ∧
      out = moveWorkHead (blockSize M) (blockSize_pos M) pos neg r dir := by
  classical
  simp only [stepWorkCell]
  split_ifs with h <;> simp [h, eq_comm]

private theorem scanRightLocal_eq_some {spec : StepSpec M} {seenIn seenWork : Bool}
    {d : CellData M} {res : ScanRightRes M} :
    scanRightLocal M spec seenIn seenWork d = some res ↔
      ∃ inH' wh',
        stepHeadOpt seenIn d.inHead (stepInCell M d.orig d.pos spec.inSym spec.act.inputTape) =
          some (inH', res.seenIn, res.carry.inC) ∧
        stepHeadOpt seenWork d.workHead
          (stepWorkCell M d.pos spec.workSym (spec.act.workTapes 0).2 d.workTrack) =
          some (wh', res.seenWork, res.carry.workC) ∧
        { d with
          inHead := inH'
          workTrack := stepWorkTrack M (spec.act.workTapes 0).1 seenWork d.workTrack d.workHead
          workHead := wh' } = res.cell := by
  rcases res with ⟨cell, si, sw, ⟨ci, cw⟩⟩
  simp only [scanRightLocal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, ScanRightRes.mk.injEq, Carry.mk.injEq]
  grind

private theorem depositCell_eq_some {slot : Fin (blockSize M)} {carry : Carry}
    {d d' : CellData M} :
    depositCell M slot carry d = some d' ↔
      ∃ inH' wh',
        depositOpt (fun _ => .onCell) carry.inC d.inHead = some inH' ∧
        depositOpt (fun neg => .atSlot neg slot) carry.workC d.workHead = some wh' ∧
        { d with inHead := inH', workHead := wh' } = d' := by
  simp [depositCell, Option.bind_eq_some_iff]

private theorem workTracks_set_unchanged {cells : List (CellData M)} {m : ℕ}
    (hm : m < cells.length) {d' : CellData M} (hd : d'.workTrack = cells[m].workTrack)
    {tape : ℤ → Option M.Symbol}
    (htracks : ∀ (j : ℕ) (hj : j < cells.length) neg r,
      cells[j].workTrack neg r = tape (slotToInt (blockSize M) j neg r)) :
    ∀ (j : ℕ) (hj : j < (cells.set m d').length) neg r,
      (cells.set m d')[j].workTrack neg r = tape (slotToInt (blockSize M) j neg r) := by
  intro j hj neg r
  have hj' : j < cells.length := List.length_set ▸ hj
  rw [getElem_set_field_eq CellData.workTrack hm hd hj']
  exact htracks j hj' neg r

end LocalStepLemmas

/-! ### Configuration representation -/

/-- Agreement between a cell array `cells` and a configuration `c` of `M.ntm` on
`M.framedInput w`. -/
structure TapeRep (M : LinearBoundedAutomaton T) {w : List T}
    (cells : List (CellData M))
    (c : Cfg 1 M.Symbol M.State (M.framedInput w)) : Prop extends ValidCells M w cells where
  workCells : ∀ (j : ℕ) (hj : j < cells.length) (neg : Bool) (r : Fin (blockSize M)),
    cells[j].workTrack neg r = c.workTapes 0 (slotToInt (blockSize M) j neg r)
  inHead : ∃ (j₀ : Fin cells.length) (loc₀ : InHeadLoc),
    inHeadValidPos cells[j₀].pos loc₀ ∧
    inHeadToPos j₀.val loc₀ = c.inputPos.val ∧
    UniqueAt CellData.inHead cells j₀ loc₀
  workHead : ∃ (j₁ : Fin cells.length) (neg₁ : Bool) (r₁ : Fin (blockSize M)),
    slotToInt (blockSize M) j₁.val neg₁ r₁ = c.workTapePos 0 ∧
    UniqueAt CellData.workHead cells j₁ (.atSlot neg₁ r₁)

private theorem uniqueAt_initCells_zero {M : LinearBoundedAutomaton T} {β : Type*}
    {f : CellData M → Option β} {w : List T} (h0 : 0 < (initCells M w).length) {v : β}
    (hinit : ∀ a pos, f (initCell M a pos) = some v)
    (hblank : ∀ a pos, f (blankCell M a pos) = none) :
    UniqueAt f (initCells M w) ⟨0, h0⟩ v := fun j => by
  conv_lhs =>
    rw [Fin.getElem_fin]
    simp only [initCells, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  by_cases hj0 : j.val = 0
  · simp [show j = ⟨0, h0⟩ from Fin.ext hj0, hinit]
  · simp [hj0, show j ≠ ⟨0, h0⟩ from fun h => hj0 (congrArg Fin.val h), hblank]

theorem tapeRep_initCells (M : LinearBoundedAutomaton T) {w : List T} (hw : 1 ≤ w.length) :
    TapeRep M (initCells M w) (M.ntm.initCfg (M.framedInput w)) := by
  have hlen : (initCells M w).length = w.length := by simp [initCells]
  refine ⟨⟨?_, by omega, ?_⟩, ?_, ?_, ?_⟩
  · refine List.ext_getElem (by simp [initCells]) fun i _ _ => ?_
    simp only [List.getElem_map, initCells, List.getElem_zipIdx, Nat.zero_add]
    split_ifs <;> rfl
  · intro i hi
    simp only [initCells, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    by_cases h0 : i = 0
    · by_cases h1 : w.length = 1 <;>
        simp [initCell, CellPos.isLeft, CellPos.isRight, h0, h1, eq_comm]
    · by_cases h2 : i + 1 = w.length <;>
        simp [blankCell, CellPos.isLeft, CellPos.isRight, h0, h2]
  · intro j hj neg r
    simp only [initCells, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    split_ifs <;> rfl
  · refine ⟨⟨0, by omega⟩, .leftEnd, ?_, ?_,
      uniqueAt_initCells_zero (by omega) (fun _ _ => rfl) (fun _ _ => rfl)⟩
    · simp only [Fin.getElem_fin, initCells, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
        ↓reduceIte, inHeadValidPos, initCell]
      split_ifs <;> rfl
    · simp only [inHeadToPos, MultiTapeNTM.initCfg, Cfg.init, Fin.val_one']
      have hfl := M.length_framedInput w
      exact (Nat.mod_eq_of_lt (by omega)).symm
  · exact ⟨⟨0, by omega⟩, false, ⟨0, blockSize_pos M⟩,
      by simp [slotToInt, MultiTapeNTM.initCfg, Cfg.init],
      uniqueAt_initCells_zero (by omega) (fun _ _ => rfl) (fun _ _ => rfl)⟩

/-! ### Pure head-movement and work-track update correctness -/

section HeadMotion

variable {M : LinearBoundedAutomaton T} {w : List T} {cells : List (CellData M)}
  {c : Cfg 1 M.Symbol M.State (M.framedInput w)}

private theorem inHeadSymbol_eq_inputSymbol (hvc : ValidCells M w cells) {j₀ : Fin cells.length}
    {loc₀ : InHeadLoc} (hval : inHeadValidPos cells[j₀].pos loc₀)
    (hpos : inHeadToPos j₀.val loc₀ = c.inputPos.val) :
    inHeadSymbol M cells[j₀].orig loc₀ = c.inputSymbol := by
  have hlen := hvc.length_eq
  have hfl := M.length_framedInput w
  cases loc₀ <;> simp only [inHeadToPos, inHeadSymbol] at hpos ⊢
  · rw [inputSymbol_eq_none_of_boundary (Or.inl hpos.symm)]
  · rw [inputSymbolInner 0 (by omega) (by omega)]
    rfl
  · rw [inputSymbolInner (j₀.val + 1) (by omega) (by omega)]
    simp [LinearBoundedAutomaton.framedInput, List.getElem_append_left,
      show j₀.val < w.length by omega, hvc.getElem_orig j₀.isLt]
  · have hjR := (hvc.posValid.isRight_eq_true_iff j₀.isLt).mp hval
    rw [inputSymbolInner (w.length + 1) (by omega) (by omega)]
    simp [LinearBoundedAutomaton.framedInput, List.getElem_append_right]
  · have hjR := (hvc.posValid.isRight_eq_true_iff j₀.isLt).mp hval
    rw [inputSymbol_eq_none_of_boundary (Or.inr (by omega))]
  · cases hval

private theorem moveInputPos_of_moveInHead (hvc : ValidCells M w cells) {j₀ : Fin cells.length}
    {loc₀ : InHeadLoc} (hval : inHeadValidPos cells[j₀].pos loc₀)
    (hpos : inHeadToPos j₀.val loc₀ = c.inputPos.val) (move : SignType) :
    match moveInHead cells[j₀].pos loc₀ move with
    | .stay .leavingLeft =>
      0 < j₀.val ∧ inHeadToPos (j₀.val - 1) .onCell = (moveInputPos c.inputPos move).val
    | .stay loc' =>
      inHeadValidPos cells[j₀].pos loc' ∧
      inHeadToPos j₀.val loc' = (moveInputPos c.inputPos move).val
    | .carryRight () =>
      j₀.val + 1 < cells.length ∧
      inHeadToPos (j₀.val + 1) .onCell = (moveInputPos c.inputPos move).val := by
  have hlen := hvc.length_eq
  have hfl := M.length_framedInput w
  have hmv := val_moveInputPos_eq c.inputPos move
  have hfl' : ((M.framedInput w).length : ℤ) + 1 = (cells.length : ℤ) + 3 := by omega
  rw [hfl'] at hmv
  cases loc₀ with
  | leavingLeft => cases hval
  | leftBlank | leftEnd =>
    have hj0 := (hvc.posValid.isLeft_eq_true_iff j₀.isLt).mp hval
    cases move <;>
      simp only [moveInHead, inHeadToPos, inHeadValidPos, SignType.cast] at hpos hmv ⊢ <;>
      exact ⟨by first | exact hval | exact trivial, by omega⟩
  | rightEnd | rightBlank =>
    have hjEnd := (hvc.posValid.isRight_eq_true_iff j₀.isLt).mp hval
    cases move <;>
      simp only [moveInHead, inHeadToPos, inHeadValidPos, SignType.cast] at hpos hmv ⊢ <;>
      exact ⟨by first | exact hval | exact trivial, by omega⟩
  | onCell =>
    cases move <;> simp only [moveInHead, inHeadToPos, SignType.cast] at hpos hmv ⊢
    · exact ⟨trivial, by omega⟩
    · cases hL : cells[j₀].pos.isLeft
      · have hjPos := (hvc.posValid.isLeft_eq_false_iff j₀.isLt).mp hL
        exact ⟨hjPos, by omega⟩
      · have hj0 := (hvc.posValid.isLeft_eq_true_iff j₀.isLt).mp hL
        exact ⟨hL, by grind⟩
    · cases hR : cells[j₀].pos.isRight
      · have hjLt := (hvc.posValid.isRight_eq_false_iff j₀.isLt).mp hR
        exact ⟨hjLt, by omega⟩
      · have hjEnd := (hvc.posValid.isRight_eq_true_iff j₀.isLt).mp hR
        exact ⟨hR, by grind⟩

private theorem workTracks_set_update {m : ℕ} (hm : m < cells.length) {neg₁ : Bool}
    {r₁ : Fin (blockSize M)} {d' : CellData M} (wWrite : Option (Option M.Symbol))
    (htracks : ∀ (j : ℕ) (hj : j < cells.length) neg r,
      cells[j].workTrack neg r = c.workTapes 0 (slotToInt (blockSize M) j neg r))
    (hpos : slotToInt (blockSize M) m neg₁ r₁ = c.workTapePos 0)
    (hd : d'.workTrack = updateTrack cells[m].workTrack neg₁ r₁ wWrite) :
    ∀ (j : ℕ) (hj : j < (cells.set m d').length) neg r,
      (cells.set m d')[j].workTrack neg r =
        (wWrite.elim (c.workTapes 0) (fun v => Function.update (c.workTapes 0) (c.workTapePos 0) v))
          (slotToInt (blockSize M) j neg r) := by
  intro j hj neg r
  have hj' : j < cells.length := List.length_set ▸ hj
  by_cases hjm : j = m
  · subst j
    rw [List.getElem_set_self, hd]
    cases wWrite with
    | none => exact htracks m hm neg r
    | some v =>
      simp only [updateTrack, Option.elim_some, Function.update_apply]
      by_cases hbs : neg = neg₁ ∧ r = r₁
      · rcases hbs with ⟨rfl, rfl⟩
        simp [hpos]
      · have hne : slotToInt (blockSize M) m neg r ≠ c.workTapePos 0 := fun h =>
          hbs (slotToInt_injective (h.trans hpos.symm)).2
        simp [hbs, hne, htracks m hm neg r]
  · rw [List.getElem_set_ne (Ne.symm hjm), htracks j hj' neg r]
    cases wWrite with
    | none => rfl
    | some v =>
      have hne : slotToInt (blockSize M) j neg r ≠ c.workTapePos 0 := fun h =>
        hjm (slotToInt_injective (h.trans hpos.symm)).1
      simp [Function.update_of_ne hne]

private theorem workHead_of_moveWorkHead (hpv : PosValid cells) (j₁ : Fin cells.length)
    {neg₁ : Bool} {r₁ : Fin (blockSize M)}
    (hpos : slotToInt (blockSize M) j₁.val neg₁ r₁ = c.workTapePos 0) (dir : SignType) :
    let newPos : ℤ := c.workTapePos 0 + dir
    match moveWorkHead (blockSize M) (blockSize_pos M) cells[j₁].pos neg₁ r₁ dir with
    | .stay (.atSlot neg' r') => slotToInt (blockSize M) j₁.val neg' r' = newPos
    | .stay (.leavingLeft neg') =>
      0 < j₁.val ∧ slotToInt (blockSize M) (j₁.val - 1) neg' (lastSlot M) = newPos
    | .carryRight neg' =>
      slotToInt (blockSize M) (j₁.val + 1) neg' ⟨0, blockSize_pos M⟩ = newPos := by
  have hprev : 0 < j₁.val →
      (j₁.val - 1) * blockSize M + (lastSlot M).val + 1 = j₁.val * blockSize M := fun hjPos => by
    have hmul : (j₁.val - 1 + 1) * blockSize M = j₁.val * blockSize M :=
      congrArg (· * blockSize M) (Nat.sub_add_cancel hjPos)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hlast : (lastSlot M).val = blockSize M - 1 := rfl
    have := blockSize_pos M
    omega
  have hnext : ¬ r₁.val + 1 < blockSize M →
      (j₁.val + 1) * blockSize M = j₁.val * blockSize M + r₁.val + 1 := fun hr => by
    have hmul : (j₁.val + 1) * blockSize M = j₁.val * blockSize M + blockSize M := by
      rw [Nat.add_mul, Nat.one_mul]
    have := r₁.isLt
    omega
  cases dir with
  | zero => simp [moveWorkHead, hpos]
  | one | neg_one =>
    dsimp only [moveWorkHead]
    split_ifs with haway hr hr' hL
    on_goal 2 => have := hnext hr
    on_goal 4 =>
      have hj0 := (hpv.isLeft_eq_true_iff j₁.isLt).mp hL
      rw [hj0] at hpos ⊢
    on_goal 5 =>
      have hjPos := (hpv.isLeft_eq_false_iff j₁.isLt).mp (Bool.eq_false_iff.mpr hL)
      have hpr := hprev hjPos
      refine ⟨hjPos, ?_⟩
    all_goals
      cases neg₁ <;>
        simp only [slotToInt, SignType.coe_one, SignType.coe_neg_one, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hpos ⊢ <;>
        first | omega | simp_all

end HeadMotion

/-! ### Generic Layer-A single-head sweep invariants -/

/-- Generic right-sweep invariant for a single head field `f`. -/
@[expose] def HeadRightInv {α H C : Type*} (f : α → Option H) (deposit : C → H)
    (xs : List α) (j : Fin xs.length) (origLoc : H) (out : HeadStepOutcome H C)
    (m : ℕ) (isMove seen : Bool) (carry : Option C) : Prop :=
  let passed : Bool := if isMove then decide (j.val ≤ m) else decide (j.val < m)
  seen = passed ∧
  (passed = false → carry = none ∧ UniqueAt f xs j origLoc) ∧
  (passed = true →
    match out with
    | .stay loc' => carry = none ∧ UniqueAt f xs j loc'
    | .carryRight c =>
      if isMove = true ∧ m = j.val then carry = some c ∧ AllNone f xs
      else carry = none ∧ ∃ hj : j.val + 1 < xs.length, UniqueAt f xs ⟨j.val + 1, hj⟩ (deposit c))

section HeadRight

variable {α H C : Type*} {f : α → Option H} {deposit : C → H} {xs : List α}
  {j : Fin xs.length} {origLoc : H} {out : HeadStepOutcome H C}

private theorem HeadRightInv.init (huniq : UniqueAt f xs j origLoc) :
    HeadRightInv f deposit xs j origLoc out 0 false false none :=
  ⟨by simp, fun _ => ⟨rfl, huniq⟩, fun h => by simp at h⟩

private theorem HeadRightInv.local_step {m : ℕ} (hm : m < xs.length) {seen seen' : Bool}
    {carry' : Option C} {d' : α} {step : H → Option (HeadStepOutcome H C)}
    (hinv : HeadRightInv f deposit xs j origLoc out m false seen none)
    (hstep : stepHeadOpt seen (f xs[m]) step = some (f d', seen', carry'))
    (hmatch : j.val = m → ∀ out', step origLoc = some out' → out' = out) :
    HeadRightInv f deposit (xs.set m d') ⟨j.val, by simp⟩ origLoc out m true seen' carry' ∧
      (j.val = m → step origLoc = some out) := by
  obtain ⟨hseenEq, hnot, hyes⟩ := hinv
  by_cases hlt : j.val < m
  · have hse : seen = true := by simpa [hlt] using hseenEq
    simp only [hse, stepHeadOpt_true, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨hd, rfl, rfl⟩ := hstep
    have hm' := hyes (by simp [hlt])
    refine ⟨⟨by simp [show j.val ≤ m by omega], fun h => by grind, fun _ => ?_⟩, fun _ => by omega⟩
    cases out with
    | stay loc' => exact ⟨rfl, hm'.2.set_unchanged hm hd.symm⟩
    | carryRight c =>
      simp only [Bool.false_eq_true, false_and, ↓reduceIte] at hm'
      simp only [show m ≠ j.val by omega, and_false, ↓reduceIte]
      exact ⟨trivial, by simpa using hm'.2.1, hm'.2.2.set_unchanged hm hd.symm⟩
  · have hse : seen = false := by simpa [hlt] using hseenEq
    obtain ⟨-, hcells⟩ := hnot (by simp [hlt])
    by_cases heq : j.val = m
    · rw [hse, hcells.get_eq hm heq, stepHeadOpt_false_some] at hstep
      obtain ⟨out', hso, hto⟩ := Option.map_eq_some_iff.mp hstep
      have houtEq := hmatch heq out' hso
      subst houtEq
      refine ⟨?_, fun _ => hso⟩
      cases out' with
      | stay loc' =>
        obtain ⟨hd, rfl, rfl⟩ := Prod.mk.injEq .. ▸ hto
        exact ⟨by simp [heq], fun h => by grind, fun _ => ⟨rfl, hcells.set_target heq hd.symm⟩⟩
      | carryRight c =>
        obtain ⟨hd, rfl, rfl⟩ := Prod.mk.injEq .. ▸ hto
        refine ⟨by simp [heq], fun h => by grind, fun _ => ?_⟩
        simp only [heq, and_self, ↓reduceIte]
        exact ⟨trivial, hcells.set_clear heq hd.symm⟩
    · simp only [hse, hcells.get_ne hm heq, stepHeadOpt_false_none, Option.some.injEq,
        Prod.mk.injEq] at hstep
      obtain ⟨hd, rfl, rfl⟩ := hstep
      exact ⟨⟨by simp [show ¬ j.val ≤ m by omega],
        fun _ => ⟨rfl, hcells.set_unchanged hm (hd.symm.trans (hcells.get_ne hm heq).symm)⟩,
        fun h => by grind⟩, fun h => absurd h heq⟩

private theorem HeadRightInv.local_exists {m : ℕ} (hm : m < xs.length) {seen : Bool}
    {step : H → Option (HeadStepOutcome H C)}
    (hinv : HeadRightInv f deposit xs j origLoc out m false seen none)
    (hstep : j.val = m → step origLoc = some out) :
    ∃ res, stepHeadOpt seen (f xs[m]) step = some res := by
  by_cases hlt : j.val < m
  · have hse : seen = true := by simpa [hlt] using hinv.1
    exact ⟨(f xs[m], true, none), by simp [hse]⟩
  · have hse : seen = false := by simpa [hlt] using hinv.1
    have hcells := (hinv.2.1 (by simp [hlt])).2
    by_cases heq : j.val = m
    · exact ⟨out.toStep, by simp [hse, hcells.get_eq hm heq, hstep heq]⟩
    · exact ⟨(none, false, none), by simp [hse, hcells.get_ne hm heq]⟩

private theorem HeadRightInv.move_step {m : ℕ} (hm1 : m + 1 < xs.length) {seen : Bool}
    {carry : Option C} {d₂' : α}
    (hinv : HeadRightInv f deposit xs j origLoc out m true seen carry)
    (hdep : depositOpt deposit carry (f xs[m + 1]) = some (f d₂')) :
    HeadRightInv f deposit (xs.set (m + 1) d₂') ⟨j.val, by simp⟩ origLoc out (m + 1) false seen
      none := by
  obtain ⟨hseenEq, hnot, hyes⟩ := hinv
  have hnone_dep : carry = none → f d₂' = f xs[m + 1] := fun hc => by
    simpa [hc, eq_comm] using hdep
  have heqPass : decide (j.val < m + 1) = decide (j.val ≤ m) := by simp
  refine ⟨by simpa [heqPass] using hseenEq, fun hnot' => ?_, fun hyes' => ?_⟩
  · obtain ⟨hcarry, hcells⟩ := hnot (heqPass ▸ hnot')
    exact ⟨rfl, hcells.set_unchanged hm1 (hnone_dep hcarry)⟩
  · have hmatch := hyes (heqPass ▸ hyes')
    cases out with
    | stay loc' => exact ⟨rfl, hmatch.2.set_unchanged hm1 (hnone_dep hmatch.1)⟩
    | carryRight c =>
      simp only [Bool.false_eq_true, false_and, ↓reduceIte]
      by_cases hmj : m = j.val
      · simp only [hmj, and_self, ↓reduceIte] at hmatch
        obtain ⟨hcarry, hcells⟩ := hmatch
        have hnone : f xs[m + 1] = none := hcells ⟨m + 1, hm1⟩
        simp only [hcarry, hnone, depositOpt_some_none, Option.some.injEq] at hdep
        exact ⟨trivial, List.length_set.symm ▸ (hmj ▸ hm1),
          hcells.set_some (List.length_set.symm ▸ (hmj ▸ hm1)) (by omega) hdep.symm⟩
      · simp only [hmj, and_false, ↓reduceIte] at hmatch
        exact ⟨trivial, by simpa using hmatch.2.1,
          hmatch.2.2.set_unchanged hm1 (hnone_dep hmatch.1)⟩

private theorem HeadRightInv.deposit_exists {m : ℕ} (hm1 : m + 1 < xs.length) {seen : Bool}
    {carry : Option C} (hinv : HeadRightInv f deposit xs j origLoc out m true seen carry) :
    ∃ h', depositOpt deposit carry (f xs[m + 1]) = some h' := by
  cases hcarry : carry with
  | none => exact ⟨f xs[m + 1], rfl⟩
  | some c =>
    by_cases hle : j.val ≤ m
    · have hmatch := hinv.2.2 (by simp [hle])
      cases out with
      | stay _ => simp [hcarry] at hmatch
      | carryRight _ =>
        split_ifs at hmatch with hmj
        · have hnone : f xs[m + 1] = none := hmatch.2 ⟨m + 1, hm1⟩
          exact ⟨some (deposit c), by simp [hnone]⟩
        · simp [hcarry] at hmatch
    · have := (hinv.2.1 (by simp [hle])).1
      simp [hcarry] at this

private theorem HeadRightInv.at_end_seen {seen : Bool} {carry : Option C}
    (hinv : HeadRightInv f deposit xs j origLoc out (xs.length - 1) true seen carry) :
    seen = true := by
  simpa [show j.val ≤ xs.length - 1 by omega] using hinv.1

private theorem HeadRightInv.at_end_stay {loc' : H} {seen : Bool} {carry : Option C}
    (hinv : HeadRightInv f deposit xs j origLoc out (xs.length - 1) true seen carry)
    (hout : out = .stay loc') : carry = none ∧ UniqueAt f xs j loc' := by
  subst hout
  simpa using hinv.2.2 (by simp [show j.val ≤ xs.length - 1 by omega])

private theorem HeadRightInv.at_end_carry {c : C} {seen : Bool} {carry : Option C}
    (hinv : HeadRightInv f deposit xs j origLoc out (xs.length - 1) true seen carry)
    (hout : out = .carryRight c) :
    if xs.length - 1 = j.val then carry = some c ∧ AllNone f xs
    else carry = none ∧ ∃ hj : j.val + 1 < xs.length,
      UniqueAt f xs ⟨j.val + 1, hj⟩ (deposit c) := by
  subst hout
  simpa using hinv.2.2 (by simp [show j.val ≤ xs.length - 1 by omega])

private theorem HeadRightInv.at_end_carry_lt {c : C} {seen : Bool} {carry : Option C}
    (hinv : HeadRightInv f deposit xs j origLoc out (xs.length - 1) true seen carry)
    (hout : out = .carryRight c) (hj : j.val + 1 < xs.length) :
    carry = none ∧ UniqueAt f xs ⟨j.val + 1, hj⟩ (deposit c) := by
  have h := hinv.at_end_carry hout
  simp only [show xs.length - 1 ≠ j.val by omega, ↓reduceIte] at h
  exact ⟨h.1, h.2.2⟩

end HeadRight

/-- Generic left-sweep invariant for a single head field `f`. -/
@[expose] def HeadLeftInv {α H C : Type*} (f : α → Option H) (leaving deposit : C → H)
    (xs : List α) (j : Fin xs.length) (target : H)
    (m : ℕ) (isMove : Bool) (carry : Option C) : Prop :=
  (carry = none ∧ UniqueAt f xs j target) ∨
  (∃ (c : C) (hj : j.val + 1 < xs.length), target = deposit c ∧
    ((isMove = true ∧ m = j.val + 1 ∧ carry = some c ∧ AllNone f xs) ∨
     ((if isMove then j.val + 1 < m else j.val + 1 ≤ m) ∧ carry = none ∧
       UniqueAt f xs ⟨j.val + 1, hj⟩ (leaving c))))

section HeadLeft

variable {α H C : Type*} {f : α → Option H} {leaving deposit : C → H} {xs : List α}
  {j : Fin xs.length} {target : H}

private theorem HeadLeftInv.of_leaving {c : C} (hj : 0 < j.val)
    (huniq : UniqueAt f xs j (leaving c)) :
    HeadLeftInv f leaving deposit xs ⟨j.val - 1, by omega⟩ (deposit c) (xs.length - 1) false
      none := by
  refine Or.inr ⟨c, by grind, rfl, Or.inr ⟨by grind, rfl, fun k => ?_⟩⟩
  have hEq : (⟨(⟨j.val - 1, by omega⟩ : Fin xs.length).val + 1, by grind⟩ : Fin xs.length) = j :=
    Fin.ext (by grind)
  rw [hEq]
  exact huniq k

private theorem HeadLeftInv.local_step {extract : H → Option C} {m : ℕ} (hm : m < xs.length)
    {carry' : Option C} {d' : α} (hinv : HeadLeftInv f leaving deposit xs j target m false none)
    (htgt : extract target = none) (hleave : ∀ c, extract (leaving c) = some c)
    (hstep : (f d', carry') = scanLeftField extract (f xs[m])) :
    HeadLeftInv f leaving deposit (xs.set m d') ⟨j.val, by simp⟩ target m true carry' := by
  rcases hinv with ⟨-, hcells⟩ | ⟨c, hj1, hEq, ⟨habs, -⟩ | ⟨hle, -, hcells⟩⟩
  · left
    have hres : f d' = f xs[m] ∧ carry' = none := by
      have h1 := hcells ⟨m, hm⟩
      simp only [Fin.getElem_fin] at h1
      rw [h1] at hstep ⊢
      split_ifs at hstep ⊢ <;> simpa [scanLeftField, htgt] using hstep
    exact ⟨hres.2, hcells.set_unchanged hm hres.1⟩
  · cases habs
  · right
    refine ⟨c, by grind, hEq, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hle
    by_cases hmeq : m = j.val + 1
    · left
      have hres : f d' = none ∧ carry' = some c := by
        simpa [hcells.get_eq hm hmeq.symm, scanLeftField, hleave] using hstep
      exact ⟨rfl, hmeq, hres.2, hcells.set_clear hmeq.symm hres.1⟩
    · right
      have hres : f d' = none ∧ carry' = none := by
        simpa [hcells.get_ne hm (Ne.symm hmeq), scanLeftField] using hstep
      exact ⟨by grind, hres.2,
        hcells.set_unchanged hm (hres.1.trans (hcells.get_ne hm (Ne.symm hmeq)).symm)⟩

private theorem HeadLeftInv.move_step {m : ℕ} (hm0 : 0 < m) (hm : m < xs.length)
    {carry : Option C} {d₁' : α} (hinv : HeadLeftInv f leaving deposit xs j target m true carry)
    (hdep : depositOpt deposit carry (f xs[m - 1]) = some (f d₁')) :
    HeadLeftInv f leaving deposit (xs.set (m - 1) d₁') ⟨j.val, by simp⟩ target (m - 1) false
      none := by
  have hm1 : m - 1 < xs.length := by omega
  have hnone_dep : carry = none → f d₁' = f xs[m - 1] := fun hc => by
    simpa [hc, eq_comm] using hdep
  rcases hinv with ⟨hcarry, hcells⟩ |
      ⟨c, hj1, hEq, ⟨-, hmeq, hcarry, hcells⟩ | ⟨hlt, hcarry, hcells⟩⟩
  · exact Or.inl ⟨rfl, hcells.set_unchanged hm1 (hnone_dep hcarry)⟩
  · have hnone : f xs[m - 1] = none := hcells ⟨m - 1, hm1⟩
    simp only [hcarry, hnone, depositOpt_some_none, Option.some.injEq] at hdep
    exact Or.inl ⟨rfl, hcells.set_some (by simp) (by omega) (hEq.symm ▸ hdep.symm)⟩
  · simp only [↓reduceIte] at hlt
    exact Or.inr ⟨c, by grind, hEq,
      Or.inr ⟨by grind, rfl, hcells.set_unchanged hm1 (hnone_dep hcarry)⟩⟩

private theorem HeadLeftInv.deposit_exists {m : ℕ} (hm0 : 0 < m) (hm : m < xs.length)
    {carry : Option C} (hinv : HeadLeftInv f leaving deposit xs j target m true carry) :
    ∃ h', depositOpt deposit carry (f xs[m - 1]) = some h' := by
  cases hcarry : carry with
  | none => exact ⟨f xs[m - 1], rfl⟩
  | some c =>
    rcases hinv with ⟨h0, -⟩ | ⟨_, _, _, ⟨-, -, -, hcells⟩ | ⟨-, h0, -⟩⟩
    · simp [hcarry] at h0
    · have hnone : f xs[m - 1] = none := hcells ⟨m - 1, by omega⟩
      exact ⟨some (deposit c), by simp [hnone]⟩
    · simp [hcarry] at h0

private theorem HeadLeftInv.at_zero {carry : Option C}
    (hinv : HeadLeftInv f leaving deposit xs j target 0 true carry) :
    carry = none ∧ UniqueAt f xs j target := by
  rcases hinv with h | ⟨_, _, _, ⟨-, h0, -⟩ | ⟨h0, -⟩⟩
  · exact h
  · omega
  · simp at h0

end HeadLeft

/-! ### Bundled right-sweep and left-sweep invariants -/

/-- Bundled right-sweep invariant combining `ValidCells`, input-head `HeadRightInv`, and
work-head/work-track `HeadRightInv` at cell `m`. -/
structure RightInv (M : LinearBoundedAutomaton T) {w : List T} (cells : List (CellData M))
    (c : Cfg 1 M.Symbol M.State (M.framedInput w)) (spec : StepSpec M)
    (m : ℕ) (seenIn seenWork : Bool) (move : Option Carry) :
    Prop extends ValidCells M w cells where
  inInv : ∃ (j₀ : Fin cells.length) (loc₀ : InHeadLoc),
    inHeadValidPos cells[j₀].pos loc₀ ∧
    inHeadToPos j₀.val loc₀ = c.inputPos.val ∧
    (seenIn = true → spec.inSym = c.inputSymbol) ∧
    HeadRightInv CellData.inHead (fun _ => .onCell) cells j₀ loc₀
      (moveInHead cells[j₀].pos loc₀ spec.act.inputTape) m move.isSome seenIn (Carry.inOf move)
  workInv : ∃ (j₁ : Fin cells.length) (neg₁ : Bool) (r₁ : Fin (blockSize M)),
    slotToInt (blockSize M) j₁.val neg₁ r₁ = c.workTapePos 0 ∧
    (seenWork = false →
      ∀ (j : ℕ) (hj : j < cells.length) neg r,
        cells[j].workTrack neg r = c.workTapes 0 (slotToInt (blockSize M) j neg r)) ∧
    (seenWork = true →
      spec.workSym = c.workTapeSymbols 0 ∧
      ∀ (j : ℕ) (hj : j < cells.length) neg r,
        cells[j].workTrack neg r =
          ((spec.act.workTapes 0).1.elim (c.workTapes 0)
            (fun v => Function.update (c.workTapes 0) (c.workTapePos 0) v))
            (slotToInt (blockSize M) j neg r)) ∧
    HeadRightInv CellData.workHead (fun neg => .atSlot neg ⟨0, blockSize_pos M⟩) cells j₁
      (.atSlot neg₁ r₁)
      (moveWorkHead (blockSize M) (blockSize_pos M) cells[j₁].pos neg₁ r₁ (spec.act.workTapes 0).2)
      m move.isSome seenWork (Carry.workOf move)

/-- Bundled left-sweep invariant combining `ValidCells`, updated work tracks, input-head
`HeadLeftInv`, and work-head `HeadLeftInv` at cell `m`. -/
structure LeftInv (M : LinearBoundedAutomaton T) {w : List T} (cells : List (CellData M))
    (c' : Cfg 1 M.Symbol M.State (M.framedInput w)) (m : ℕ) (move : Option Carry) :
    Prop extends ValidCells M w cells where
  workCells : ∀ (j : ℕ) (hj : j < cells.length) neg r,
    cells[j].workTrack neg r = c'.workTapes 0 (slotToInt (blockSize M) j neg r)
  inInv : ∃ (j₀ : Fin cells.length) (loc₀ : InHeadLoc),
    inHeadValidPos cells[j₀].pos loc₀ ∧
    inHeadToPos j₀.val loc₀ = c'.inputPos.val ∧
    HeadLeftInv CellData.inHead (fun _ => .leavingLeft) (fun _ => .onCell)
      cells j₀ loc₀ m move.isSome (Carry.inOf move)
  workInv : ∃ (j₁ : Fin cells.length) (neg₁ : Bool) (r₁ : Fin (blockSize M)),
    slotToInt (blockSize M) j₁.val neg₁ r₁ = c'.workTapePos 0 ∧
    HeadLeftInv CellData.workHead WorkHeadLoc.leavingLeft (fun neg => .atSlot neg (lastSlot M))
      cells j₁ (.atSlot neg₁ r₁) m move.isSome (Carry.workOf move)

section BundledSweeps

variable {M : LinearBoundedAutomaton T} {w : List T} {cells : List (CellData M)}
  {c c' : Cfg 1 M.Symbol M.State (M.framedInput w)}

theorem RightInv.ofTapeRep (hrep : TapeRep M cells c) (spec : StepSpec M) :
    RightInv M cells c spec 0 false false none where
  toValidCells := hrep.toValidCells
  inInv := by
    obtain ⟨j₀, loc₀, hval, hpos, huniq⟩ := hrep.inHead
    exact ⟨j₀, loc₀, hval, hpos, fun h => by simp at h, HeadRightInv.init huniq⟩
  workInv := by
    obtain ⟨j₁, neg₁, r₁, hpos, huniq⟩ := hrep.workHead
    exact ⟨j₁, neg₁, r₁, hpos, fun _ => hrep.workCells, fun h => by simp at h,
      HeadRightInv.init huniq⟩

theorem RightInv.local {spec : StepSpec M} {m : ℕ} (hm : m < cells.length)
    {seenIn seenWork : Bool} {res : ScanRightRes M}
    (hr : RightInv M cells c spec m seenIn seenWork none)
    (hupd : scanRightLocal M spec seenIn seenWork cells[m] = some res) :
    RightInv M (cells.set m res.cell) c spec m res.seenIn res.seenWork (some res.carry) := by
  obtain ⟨inH', wh', hInStep, hWStep, hcellEq⟩ := scanRightLocal_eq_some.mp hupd
  rcases res with ⟨cell, si, sw, carry⟩
  dsimp only at hInStep hWStep hcellEq
  subst hcellEq
  set cell' : CellData M :=
    { cells[m] with
      inHead := inH'
      workTrack :=
        stepWorkTrack M (spec.act.workTapes 0).1 seenWork cells[m].workTrack cells[m].workHead
      workHead := wh' }
  refine ⟨hr.toValidCells.set hm (d' := cell') rfl rfl, ?_, ?_⟩
  · obtain ⟨j₀, loc₀, hval, hpos, hsymInv, hhead⟩ := hr.inInv
    have hpos_j0 := getElem_set_fin_field_eq CellData.pos hm (d' := cell') rfl j₀
    obtain ⟨hhead', hhit⟩ := hhead.local_step hm (d' := cell') hInStep (fun heq out' hso => by
      have hposEq : cells[j₀].pos = cells[m].pos := by simp only [Fin.getElem_fin, heq]
      exact hposEq ▸ (stepInCell_eq_some_iff.mp hso).2.2.2)
    refine ⟨⟨j₀.val, by simp⟩, loc₀, hpos_j0.symm ▸ hval, hpos, fun hse' => ?_,
      hpos_j0.symm ▸ hhead'⟩
    by_cases hlt : j₀.val < m
    · exact hsymInv (by simpa [hlt] using hhead.1)
    · have hse'1 := hhead'.1
      have heq : j₀.val = m := by grind
      have horigEq : cells[j₀].orig = cells[m].orig := by simp only [Fin.getElem_fin, heq]
      exact (stepInCell_eq_some_iff.mp (hhit heq)).2.2.1.symm.trans
        (horigEq ▸ inHeadSymbol_eq_inputSymbol hr.toValidCells hval hpos)
  · obtain ⟨j₁, neg₁, r₁, hpos, htrFalse, htrTrue, hhead⟩ := hr.workInv
    have hpos_j1 := getElem_set_fin_field_eq CellData.pos hm (d' := cell') rfl j₁
    obtain ⟨hhead', hhit⟩ := hhead.local_step hm (d' := cell') hWStep (fun heq out' hso => by
      have hposEq : cells[j₁].pos = cells[m].pos := by simp only [Fin.getElem_fin, heq]
      exact hposEq ▸ (stepWorkCell_atSlot_eq_some_iff.mp hso).2)
    refine ⟨⟨j₁.val, by simp⟩, neg₁, r₁, hpos, fun hse' => ?_, fun hse' => ?_,
      hpos_j1.symm ▸ hhead'⟩
    · have hse'1 := hhead'.1
      have hgt : m < j₁.val := by grind
      have hse : seenWork = false := by simpa [show ¬ j₁.val < m by omega] using hhead.1
      have hnone := (hhead.2.1 (by simp [show ¬ j₁.val < m by omega])).2.get_ne hm (by omega)
      exact workTracks_set_unchanged hm (d' := cell') (by simp [cell', stepWorkTrack, hse, hnone])
        (htrFalse hse)
    · by_cases hlt : j₁.val < m
      · have hse : seenWork = true := by simpa [hlt] using hhead.1
        exact ⟨(htrTrue hse).1,
          workTracks_set_unchanged hm (d' := cell') (by simp [cell', stepWorkTrack, hse])
            (htrTrue hse).2⟩
      · have hse'1 := hhead'.1
        have heq : j₁.val = m := by grind
        have hse : seenWork = false := by simpa [hlt] using hhead.1
        have hcur := (hhead.2.1 (by simp [hlt])).2.get_eq hm heq
        refine ⟨(stepWorkCell_atSlot_eq_some_iff.mp (hhit heq)).1.symm.trans ?_,
          workTracks_set_update hm _ (htrFalse hse) (heq ▸ hpos)
            (by simp [cell', stepWorkTrack, hse, hcur])⟩
        rw [htrFalse hse m hm, ← heq, hpos]
        rfl

theorem RightInv.move {spec : StepSpec M} {m : ℕ} (hm1 : m + 1 < cells.length)
    {seenIn seenWork : Bool} {carry : Carry} {d₂' : CellData M}
    (hr : RightInv M cells c spec m seenIn seenWork (some carry))
    (hdep : depositCell M ⟨0, blockSize_pos M⟩ carry cells[m + 1] = some d₂') :
    RightInv M (cells.set (m + 1) d₂') c spec (m + 1) seenIn seenWork none := by
  obtain ⟨inH', wh', hdepIn, hdepWork, hdEq⟩ := depositCell_eq_some.mp hdep
  subst hdEq
  set cell' : CellData M := { cells[m + 1] with inHead := inH', workHead := wh' }
  refine ⟨hr.toValidCells.set hm1 (d' := cell') rfl rfl, ?_, ?_⟩
  · obtain ⟨j₀, loc₀, hval, hpos, hsymInv, hhead⟩ := hr.inInv
    have hpos_j0 := getElem_set_fin_field_eq CellData.pos hm1 (d' := cell') rfl j₀
    exact ⟨⟨j₀.val, by simp⟩, loc₀, hpos_j0.symm ▸ hval, hpos, hsymInv,
      hpos_j0.symm ▸ hhead.move_step hm1 (d₂' := cell') hdepIn⟩
  · obtain ⟨j₁, neg₁, r₁, hpos, htrFalse, htrTrue, hhead⟩ := hr.workInv
    have hpos_j1 := getElem_set_fin_field_eq CellData.pos hm1 (d' := cell') rfl j₁
    exact ⟨⟨j₁.val, by simp⟩, neg₁, r₁, hpos,
      fun h => workTracks_set_unchanged hm1 (d' := cell') rfl (htrFalse h),
      fun h => ⟨(htrTrue h).1, workTracks_set_unchanged hm1 (d' := cell') rfl (htrTrue h).2⟩,
      hpos_j1.symm ▸ hhead.move_step hm1 (d₂' := cell') hdepWork⟩

theorem RightInv.turnLeft {spec : StepSpec M}
    (hr : RightInv M cells c spec (cells.length - 1) true true (some Carry.empty)) :
    spec.inSym = c.inputSymbol ∧ spec.workSym = c.workTapeSymbols 0 ∧
      LeftInv M cells (spec.act.apply c) (cells.length - 1) none := by
  obtain ⟨j₀, loc₀, hval₀, hpos₀, hsymIn, hhead₀⟩ := hr.inInv
  obtain ⟨j₁, neg₁, r₁, hpos₁, -, htrTrue, hhead₁⟩ := hr.workInv
  obtain ⟨hwsEq, htracks⟩ := htrTrue rfl
  refine ⟨hsymIn rfl, hwsEq, ⟨hr.toValidCells, fun j hj neg r => by
      cases hw1 : (spec.act.workTapes 0).1 <;>
        simpa [Action.apply, hw1] using htracks j hj neg r,
    ?_, ?_⟩⟩
  · have hmv := moveInputPos_of_moveInHead hr.toValidCells hval₀ hpos₀ spec.act.inputTape
    cases hout : moveInHead cells[j₀].pos loc₀ spec.act.inputTape with
    | stay loc' =>
      have hmatch := hhead₀.at_end_stay hout
      rw [hout] at hmv
      cases loc' with
      | leavingLeft =>
        exact ⟨⟨j₀.val - 1, by omega⟩, .onCell, trivial, by simpa [Action.apply] using hmv.2,
          HeadLeftInv.of_leaving (c := ()) hmv.1 hmatch.2⟩
      | leftBlank | leftEnd | onCell | rightEnd | rightBlank =>
        exact ⟨j₀, _, hmv.1, by simpa [Action.apply] using hmv.2, Or.inl ⟨rfl, hmatch.2⟩⟩
    | carryRight u =>
      cases u
      rw [hout] at hmv
      exact ⟨⟨j₀.val + 1, hmv.1⟩, .onCell, trivial, by simpa [Action.apply] using hmv.2,
        Or.inl ⟨rfl, (hhead₀.at_end_carry_lt hout hmv.1).2⟩⟩
  · have hmv := workHead_of_moveWorkHead hr.posValid j₁ hpos₁ (spec.act.workTapes 0).2
    cases hout : moveWorkHead (blockSize M) (blockSize_pos M) cells[j₁].pos neg₁ r₁
        (spec.act.workTapes 0).2 with
    | stay loc' =>
      have hmatch := hhead₁.at_end_stay hout
      rw [hout] at hmv
      cases loc' with
      | atSlot neg' r' =>
        exact ⟨j₁, neg', r', by simpa [Action.apply] using hmv, Or.inl ⟨rfl, hmatch.2⟩⟩
      | leavingLeft neg' =>
        exact ⟨⟨j₁.val - 1, by omega⟩, neg', lastSlot M, by simpa [Action.apply] using hmv.2,
          HeadLeftInv.of_leaving hmv.1 hmatch.2⟩
    | carryRight neg' =>
      have hmatch := hhead₁.at_end_carry hout
      rw [hout] at hmv
      split_ifs at hmatch with hmeq
      · cases hmatch.1
      · exact ⟨⟨j₁.val + 1, hmatch.2.1⟩, neg', ⟨0, blockSize_pos M⟩,
          by simpa [Action.apply] using hmv, Or.inl ⟨rfl, hmatch.2.2⟩⟩

theorem LeftInv.local {m : ℕ} (hm : m < cells.length) (hl : LeftInv M cells c' m none) :
    LeftInv M (cells.set m (scanLeftLocal M cells[m]).cell) c' m
      (some (scanLeftLocal M cells[m]).carry) where
  toValidCells := hl.toValidCells.set hm (d' := (scanLeftLocal M cells[m]).cell) rfl rfl
  workCells := workTracks_set_unchanged hm (d' := (scanLeftLocal M cells[m]).cell) rfl hl.workCells
  inInv := by
    obtain ⟨j₀, loc₀, hval, hpos, hhead⟩ := hl.inInv
    have hpos_j0 := getElem_set_fin_field_eq CellData.pos hm
      (d' := (scanLeftLocal M cells[m]).cell) rfl j₀
    have htgt : inHeadExtract loc₀ = none := by cases loc₀ <;> first | rfl | cases hval
    exact ⟨⟨j₀.val, by simp⟩, loc₀, hpos_j0.symm ▸ hval, hpos,
      hhead.local_step hm (d' := (scanLeftLocal M cells[m]).cell) htgt (fun _ => rfl) rfl⟩
  workInv := by
    obtain ⟨j₁, neg₁, r₁, hpos, hhead⟩ := hl.workInv
    exact ⟨⟨j₁.val, by simp⟩, neg₁, r₁, hpos,
      hhead.local_step hm (d' := (scanLeftLocal M cells[m]).cell) rfl (fun _ => rfl) rfl⟩

theorem LeftInv.move {m : ℕ} (hm0 : 0 < m) (hm : m < cells.length) {carry : Carry}
    {d₁' : CellData M} (hl : LeftInv M cells c' m (some carry))
    (hdep : depositCell M (lastSlot M) carry cells[m - 1] = some d₁') :
    LeftInv M (cells.set (m - 1) d₁') c' (m - 1) none := by
  obtain ⟨inH', wh', hdepIn, hdepWork, hdEq⟩ := depositCell_eq_some.mp hdep
  subst hdEq
  set cell' : CellData M := { cells[m - 1] with inHead := inH', workHead := wh' }
  refine ⟨hl.toValidCells.set (by omega) (d' := cell') rfl rfl,
    workTracks_set_unchanged (by omega) (d' := cell') rfl hl.workCells, ?_, ?_⟩
  · obtain ⟨j₀, loc₀, hval, hpos, hhead⟩ := hl.inInv
    have hpos_j0 := getElem_set_fin_field_eq CellData.pos (by omega) (d' := cell') rfl j₀
    exact ⟨⟨j₀.val, by simp⟩, loc₀, hpos_j0.symm ▸ hval, hpos,
      hhead.move_step hm0 hm (d₁' := cell') hdepIn⟩
  · obtain ⟨j₁, neg₁, r₁, hpos, hhead⟩ := hl.workInv
    exact ⟨⟨j₁.val, by simp⟩, neg₁, r₁, hpos, hhead.move_step hm0 hm (d₁' := cell') hdepWork⟩

theorem LeftInv.at_zero {carry : Carry} (hl : LeftInv M cells c' 0 (some carry)) :
    carry = Carry.empty ∧ TapeRep M cells c' := by
  obtain ⟨j₀, loc₀, hval₀, hpos₀, hhead₀⟩ := hl.inInv
  obtain ⟨j₁, neg₁, r₁, hpos₁, hhead₁⟩ := hl.workInv
  rcases carry with ⟨ci, cw⟩
  obtain ⟨rfl, hci⟩ := hhead₀.at_zero
  obtain ⟨rfl, hcw⟩ := hhead₁.at_zero
  exact ⟨rfl, ⟨hl.toValidCells, hl.workCells, ⟨j₀, loc₀, hval₀, hpos₀, hci⟩,
    ⟨j₁, neg₁, r₁, hpos₁, hcw⟩⟩⟩

/-! ### Progress and boundary lemmas for completeness -/

theorem RightInv.scanRight_exists {spec : StepSpec M} {m : ℕ} (hm : m < cells.length)
    {seenIn seenWork : Bool} (hinSym : spec.inSym = c.inputSymbol)
    (hworkSym : spec.workSym = c.workTapeSymbols 0)
    (hr : RightInv M cells c spec m seenIn seenWork none) :
    ∃ res : ScanRightRes M,
      scanRightLocal M spec seenIn seenWork cells[m] = some res ∧
      RightInv M (cells.set m res.cell) c spec m res.seenIn res.seenWork (some res.carry) := by
  obtain ⟨j₀, loc₀, hval₀, hpos₀, -, hhead₀⟩ := hr.inInv
  obtain ⟨j₁, neg₁, r₁, hpos₁, htrFalse, -, hhead₁⟩ := hr.workInv
  obtain ⟨⟨inH', si', ci'⟩, hInEq⟩ := hhead₀.local_exists hm (fun heq => by
    have horigEq : cells[j₀].orig = cells[m].orig := by simp only [Fin.getElem_fin, heq]
    have hposEq : cells[j₀].pos = cells[m].pos := by simp only [Fin.getElem_fin, heq]
    have hne : loc₀ ≠ .leavingLeft := fun h => by cases h ▸ hval₀
    have hsym := (horigEq ▸ inHeadSymbol_eq_inputSymbol hr.toValidCells hval₀ hpos₀).trans
      hinSym.symm
    exact stepInCell_eq_some_iff.mpr ⟨hne, hposEq ▸ hval₀, hsym, by rw [hposEq]⟩)
  obtain ⟨⟨wh', sw', cw'⟩, hWEq⟩ := hhead₁.local_exists hm (fun heq => by
    have hse : seenWork = false := by simpa [heq] using hhead₁.1
    have hposEq : cells[j₁].pos = cells[m].pos := by simp only [Fin.getElem_fin, heq]
    have hsym : cells[m].workTrack neg₁ r₁ = spec.workSym := by
      rw [hworkSym, htrFalse hse m hm, ← heq, hpos₁]
      rfl
    exact stepWorkCell_atSlot_eq_some_iff.mpr ⟨hsym, by rw [hposEq]⟩)
  have hupd := (scanRightLocal_eq_some (res :=
    ⟨{ cells[m] with
        inHead := inH'
        workTrack :=
          stepWorkTrack M (spec.act.workTapes 0).1 seenWork cells[m].workTrack cells[m].workHead
        workHead := wh' }, si', sw', ⟨ci', cw'⟩⟩)).mpr ⟨inH', wh', hInEq, hWEq, rfl⟩
  exact ⟨_, hupd, hr.local hm hupd⟩

theorem RightInv.depositRight_exists {spec : StepSpec M} {m : ℕ} (hm1 : m + 1 < cells.length)
    {si sw : Bool} {carry : Carry} (hr : RightInv M cells c spec m si sw (some carry)) :
    ∃ d₂' : CellData M,
      depositCell M ⟨0, blockSize_pos M⟩ carry cells[m + 1] = some d₂' ∧
      RightInv M (cells.set (m + 1) d₂') c spec (m + 1) si sw none := by
  obtain ⟨_, _, _, _, _, hheadIn⟩ := hr.inInv
  obtain ⟨_, _, _, _, _, _, hheadWork⟩ := hr.workInv
  obtain ⟨inH', hDepIn⟩ := hheadIn.deposit_exists hm1
  obtain ⟨wh', hDepWork⟩ := hheadWork.deposit_exists hm1
  have hdep := depositCell_eq_some.mpr ⟨inH', wh', hDepIn, hDepWork, rfl⟩
  exact ⟨_, hdep, hr.move hm1 hdep⟩

theorem RightInv.end_carries {spec : StepSpec M} {si sw : Bool} {carry : Carry}
    (hr : RightInv M cells c spec (cells.length - 1) si sw (some carry))
    (hbound : ((spec.act.apply c).workTapePos 0).natAbs < blockSize M * cells.length) :
    si = true ∧ sw = true ∧ carry = Carry.empty := by
  obtain ⟨j₀, loc₀, hval₀, hpos₀, -, hhead₀⟩ := hr.inInv
  obtain ⟨j₁, neg₁, r₁, hpos₁, -, -, hhead₁⟩ := hr.workInv
  rcases carry with ⟨ci, cw⟩
  refine ⟨hhead₀.at_end_seen, hhead₁.at_end_seen, ?_⟩
  have hci : ci = none := by
    have hmv := moveInputPos_of_moveInHead hr.toValidCells hval₀ hpos₀ spec.act.inputTape
    cases hout : moveInHead cells[j₀].pos loc₀ spec.act.inputTape with
    | stay _ => exact (hhead₀.at_end_stay hout).1
    | carryRight u =>
      cases u
      rw [hout] at hmv
      exact (hhead₀.at_end_carry_lt hout hmv.1).1
  have hcw : cw = none := by
    have hmv := workHead_of_moveWorkHead hr.posValid j₁ hpos₁ (spec.act.workTapes 0).2
    rcases hout : moveWorkHead (blockSize M) (blockSize_pos M) cells[j₁].pos neg₁ r₁
        (spec.act.workTapes 0).2 with _ | neg'
    · exact (hhead₁.at_end_stay hout).1
    · rw [hout] at hmv
      have hj1 : j₁.val + 1 < cells.length := by
        by_contra hge
        have hposNew : slotToInt (blockSize M) cells.length neg' ⟨0, blockSize_pos M⟩ =
            (spec.act.apply c).workTapePos 0 := by
          rw [show cells.length = j₁.val + 1 by omega]
          simpa [Action.apply] using hmv
        rw [← hposNew] at hbound
        cases neg' <;> simp only [slotToInt, Bool.false_eq_true, ↓reduceIte] at hbound <;>
          grind
      exact (hhead₁.at_end_carry_lt hout hj1).1
  simp [Carry.empty, hci, hcw]

theorem LeftInv.depositLeft_exists {m : ℕ} (hm0 : 0 < m) (hmLt : m < cells.length)
    {carry : Carry} (hl : LeftInv M cells c' m (some carry)) :
    ∃ d₁' : CellData M,
      depositCell M (lastSlot M) carry cells[m - 1] = some d₁' ∧
      LeftInv M (cells.set (m - 1) d₁') c' (m - 1) none := by
  obtain ⟨_, _, _, _, hheadIn⟩ := hl.inInv
  obtain ⟨_, _, _, _, hheadWork⟩ := hl.workInv
  obtain ⟨inH', hDepIn⟩ := hheadIn.deposit_exists hm0 hmLt
  obtain ⟨wh', hDepWork⟩ := hheadWork.deposit_exists hm0 hmLt
  have hdep := depositCell_eq_some.mpr ⟨inH', wh', hDepIn, hDepWork, rfl⟩
  exact ⟨_, hdep, hl.move hm0 hmLt hdep⟩

end BundledSweeps

end Cslib.LBAToGrammar.Internal
