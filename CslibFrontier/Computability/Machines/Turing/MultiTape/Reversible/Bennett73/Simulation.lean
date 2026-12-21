/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible.Bennett73.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import Mathlib.Algebra.BigOperators.Fin

/-!
# Bennett (1973) reversible simulator: history-tape execution and clean uncomputation

Proves unconditional global reversibility (`b73TM_isReversible`) and the full time-space and
clean-erasure simulation specification (`b73TM_spec`) for
`Turing.MultiTapeTM.Bennett73Internal.b73TM` [Bennett1973].

## Main results

* `Turing.MultiTapeTM.Bennett73Internal.b73TM_isReversible`: unconditional `IsReversible` for every
  binary `MultiTapeTM` and empty-input fallback.
* `Turing.MultiTapeTM.Bennett73Internal.b73TM_spec`: exact `O(t)` time, `O(t + s)` space, blank
  final work tapes, and reset head positions.

## References

* [C. H. Bennett, *Logical Reversibility of Computation*][Bennett1973]
-/

public section

namespace Turing.MultiTapeTM.Bennett73Internal

variable {k : ℕ} {State : Type} [Fintype State]

attribute [local simp] decodeHist?_encodeHist emitHaltVal_emitHalt
  liftWorkAction_castSucc liftWorkAction_last

/-! ### History-tape layout, interval patching, and configuration builder -/

private noncomputable def b73HistTape (recs : List (HistRecord k State)) (z : ℤ) : Option Bool :=
  if z = 0 then some true
  else if 0 < z then (recs.reverse.flatMap encodeHist)[(z - 1).toNat]?
  else none

private def patchTape (hTape : ℤ → Option Bool) (base : ℤ) (n : ℕ)
    (f : ℕ → Option Bool) (z : ℤ) : Option Bool :=
  if base ≤ z ∧ z < base + n then f (z - base).toNat else hTape z

private theorem patchTape_one (hTape : ℤ → Option Bool) (base : ℤ) (v : Option Bool) :
    Function.update hTape base v = patchTape hTape base 1 (fun _ => v) := by
  funext z
  grind [patchTape, Function.update_apply]

private theorem patchTape_update_left (hTape : ℤ → Option Bool) (base : ℤ) (n : ℕ)
    (v : Option Bool) (f : ℕ → Option Bool) :
    patchTape (Function.update hTape base v) (base + 1) n f =
      patchTape hTape base (n + 1) (fun j => if j = 0 then v else f (j - 1)) := by
  funext z
  grind [patchTape, Function.update_apply]

private theorem patchTape_update_right (hTape : ℤ → Option Bool) (base : ℤ) (n : ℕ)
    (v : Option Bool) (f : ℕ → Option Bool) :
    patchTape (Function.update hTape (base + n) v) base n f =
      patchTape hTape base (n + 1) (fun j => if j = n then v else f j) := by
  funext z
  grind [patchTape, Function.update_apply]

private theorem length_flatMap_encodeHist (recs : List (HistRecord k State)) :
    (recs.reverse.flatMap encodeHist).length = recs.length * histWidth k State := by
  simp [List.length_flatMap, length_encodeHist, List.map_const', List.sum_replicate]

@[local simp]
private theorem b73HistTape_nil :
    b73HistTape ([] : List (HistRecord k State)) =
      Function.update (fun _ : ℤ => (none : Option Bool)) 0 (some true) := by
  funext z
  grind [b73HistTape, Function.update]

private theorem b73HistTape_at_offset (recs : List (HistRecord k State)) (m j : ℕ) :
    b73HistTape recs (1 + (m : ℤ) + j) = (recs.reverse.flatMap encodeHist)[m + j]? := by
  grind [b73HistTape]

private theorem b73HistTape_blank_after (recs : List (HistRecord k State)) (j : ℕ) :
    b73HistTape recs (1 + ((recs.length * histWidth k State : ℕ) : ℤ) + j) = none := by
  rw [b73HistTape_at_offset]
  exact List.getElem?_eq_none (length_flatMap_encodeHist recs ▸ Nat.le_add_right _ _)

private theorem b73HistTape_cons_outside (recs : List (HistRecord k State)) (r : HistRecord k State)
    {z : ℤ} (hnot : ¬ (1 + ((recs.length * histWidth k State : ℕ) : ℤ) ≤ z ∧
      z < 1 + ((recs.length * histWidth k State : ℕ) : ℤ) + (histWidth k State : ℕ))) :
    b73HistTape (r :: recs) z = b73HistTape recs z := by
  have := length_flatMap_encodeHist recs
  have := length_encodeHist r
  grind [b73HistTape, List.reverse_cons, List.flatMap_singleton, List.getElem?_eq_none_iff]

private theorem b73HistTape_cons_mem (recs : List (HistRecord k State)) (r : HistRecord k State)
    (j : ℕ) :
    b73HistTape (r :: recs) (1 + ((recs.length * histWidth k State : ℕ) : ℤ) + j) =
      (encodeHist r)[j]? := by
  have hlen := length_flatMap_encodeHist recs
  rw [b73HistTape_at_offset, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
    List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]

private theorem patchTape_eq_of_eq {hTape gTape : ℤ → Option Bool} {base : ℤ} {n : ℕ}
    {f : ℕ → Option Bool}
    (hin : ∀ j : ℕ, j < n → f j = gTape (base + j))
    (hout : ∀ z : ℤ, ¬ (base ≤ z ∧ z < base + n) → hTape z = gTape z) :
    patchTape hTape base n f = gTape := by
  funext z
  grind [patchTape]

private theorem b73HistTape_push_eq (recs : List (HistRecord k State)) (r : HistRecord k State) :
    patchTape (b73HistTape recs) (1 + (recs.length * histWidth k State : ℕ)) (histWidth k State)
      (fun j => (encodeHist r)[j]?) = b73HistTape (r :: recs) :=
  patchTape_eq_of_eq (fun j _ => (b73HistTape_cons_mem recs r j).symm)
    (fun _ h => (b73HistTape_cons_outside recs r h).symm)

private theorem b73HistTape_pop_eq (recs : List (HistRecord k State)) (r : HistRecord k State) :
    patchTape (b73HistTape (r :: recs)) (1 + (recs.length * histWidth k State : ℕ))
      (histWidth k State) (fun _ => none) = b73HistTape recs :=
  patchTape_eq_of_eq (fun j _ => (b73HistTape_blank_after recs j).symm)
    (fun _ h => b73HistTape_cons_outside recs r h)

private def b73Cfg {input : List Bool}
    (st : Option (B73State k State)) (c : Cfg k Bool (BdState State) input)
    (hTape : ℤ → Option Bool) (hPos : ℤ) (out : List Bool) :
    Cfg (k + 1) Bool (B73State k State) input where
  state := st
  inputPos := c.inputPos
  workTapes := Fin.lastCases hTape c.workTapes
  workTapePos := Fin.lastCases hPos c.workTapePos
  output := out

private theorem b73Cfg_inputSymbol {input : List Bool} (st : Option (B73State k State))
    (c : Cfg k Bool (BdState State) input) (hTape : ℤ → Option Bool) (hPos : ℤ) (out : List Bool) :
    (b73Cfg st c hTape hPos out).inputSymbol = c.inputSymbol := by
  simp [Cfg.inputSymbol_eq_inputAt, b73Cfg]

private theorem b73Cfg_workTapeSymbols_castSucc {input : List Bool} (st : Option (B73State k State))
    (c : Cfg k Bool (BdState State) input) (hTape : ℤ → Option Bool) (hPos : ℤ) (out : List Bool)
    (i : Fin k) :
    (b73Cfg st c hTape hPos out).workTapeSymbols i.castSucc = c.workTapeSymbols i := by
  simp [Cfg.workTapeSymbols, b73Cfg]

@[local simp]
private theorem b73Cfg_workTapeSymbols_last {input : List Bool} (st : Option (B73State k State))
    (c : Cfg k Bool (BdState State) input) (hTape : ℤ → Option Bool) (hPos : ℤ) (out : List Bool) :
    (b73Cfg st c hTape hPos out).workTapeSymbols (Fin.last k) = hTape hPos := by
  simp [Cfg.workTapeSymbols, b73Cfg]

private theorem b73Cfg_ext {input : List Bool} {st₁ st₂ : Option (B73State k State)}
    {c₁ c₂ : Cfg k Bool (BdState State) input} {h₁ h₂ : ℤ → Option Bool} {p₁ p₂ : ℤ}
    {o₁ o₂ : List Bool} (hst : st₁ = st₂) (hip : c₁.inputPos = c₂.inputPos)
    (hwt : c₁.workTapes = c₂.workTapes) (hwp : c₁.workTapePos = c₂.workTapePos)
    (hh : h₁ = h₂) (hp : p₁ = p₂) (ho : o₁ = o₂) :
    b73Cfg st₁ c₁ h₁ p₁ o₁ = b73Cfg st₂ c₂ h₂ p₂ o₂ :=
  Cfg.ext hst hip (by simp [b73Cfg, hh, hwt]) (by simp [b73Cfg, hp, hwp]) ho

private theorem apply_liftWorkAction_b73Cfg {input : List Bool}
    (dIn : SignType) (w : Fin k → Option (Option Bool)) (dW : Fin k → SignType)
    (hWrite : Option (Option Bool)) (dHist : SignType)
    (next st : Option (B73State k State)) (c : Cfg k Bool (BdState State) input)
    (hTape : ℤ → Option Bool) (hPos : ℤ) (out : List Bool) :
    (Action.mk dIn (liftWorkAction (fun i => (w i, dW i)) (hWrite, dHist)) none next).apply
        (b73Cfg st c hTape hPos out) =
      b73Cfg next
        (Cfg.mk c.state (moveInputPos c.inputPos dIn)
          (fun i z =>
            if z = c.workTapePos i then (w i).getD (c.workTapes i z) else c.workTapes i z)
          (fun i => c.workTapePos i + (dW i : ℤ)) c.output)
        (match hWrite with | none => hTape | some sym => Function.update hTape hPos sym)
        (hPos + (dHist : ℤ)) out := by
  refine Cfg.ext rfl (by simp [b73Cfg]) (funext fun i => funext fun z => ?_)
    (funext fun i => by induction i using Fin.lastCases <;> simp [b73Cfg]) (by simp [b73Cfg])
  rw [Action.apply_workTapes_eq_ite]
  induction i using Fin.lastCases with
  | last => cases hWrite <;> simp [b73Cfg, Function.update]
  | cast _ => simp [b73Cfg]

@[local simp]
private theorem apply_histOnlyAction_b73Cfg {input : List Bool}
    (hWrite : Option (Option Bool)) (dHist : SignType)
    (next st : Option (B73State k State)) (c : Cfg k Bool (BdState State) input)
    (hTape : ℤ → Option Bool) (hPos : ℤ) (out : List Bool) :
    (histOnlyAction (k := k) hWrite dHist next).apply (b73Cfg st c hTape hPos out) =
      b73Cfg next c
        (match hWrite with | none => hTape | some sym => Function.update hTape hPos sym)
        (hPos + (dHist : ℤ)) out := by
  simpa [histOnlyAction, b73Cfg] using
    apply_liftWorkAction_b73Cfg 0 (fun _ => none) (fun _ => 0) hWrite dHist next st c hTape hPos out

private theorem apply_moveOnlyAction_b73Cfg {input : List Bool}
    (dIn : SignType) (dW : Fin k → SignType) (dHist : SignType)
    (next st : Option (B73State k State)) (c : Cfg k Bool (BdState State) input)
    (hTape : ℤ → Option Bool) (hPos : ℤ) (out : List Bool) :
    (moveOnlyAction (k := k) dIn dW dHist next).apply (b73Cfg st c hTape hPos out) =
      b73Cfg next
        (Cfg.mk c.state (moveInputPos c.inputPos dIn) c.workTapes
          (fun i => c.workTapePos i + (dW i : ℤ)) c.output)
        hTape (hPos + (dHist : ℤ)) out := by
  simpa [moveOnlyAction, b73Cfg] using
    apply_liftWorkAction_b73Cfg dIn (fun _ => none) dW none dHist next st c hTape hPos out

private theorem apply_writeOnlyAction_b73Cfg {input : List Bool}
    (w : Fin k → Option (Option Bool))
    (next st : Option (B73State k State)) (c : Cfg k Bool (BdState State) input)
    (hTape : ℤ → Option Bool) (hPos : ℤ) (out : List Bool) :
    (writeOnlyAction (k := k) w next).apply (b73Cfg st c hTape hPos out) =
      b73Cfg next
        (Cfg.mk c.state c.inputPos
          (fun i z =>
            if z = c.workTapePos i then (w i).getD (c.workTapes i z) else c.workTapes i z)
          c.workTapePos c.output)
        hTape hPos out := by
  simpa [writeOnlyAction, b73Cfg] using
    apply_liftWorkAction_b73Cfg 0 w (fun _ => 0) none 0 next st c hTape hPos out

/-! ### Compositional trace segments (`B73Run`) -/

private structure B73Run (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (start finish : Cfg (k + 1) Bool (B73State k State) input)
    (n : ℕ) (P : Fin k → ℤ → Prop) (lo hi : ℤ) : Prop where
  end_eq : (b73TM M emptyAns).runFrom start n = finish
  steps : ∀ s < n,
    let cfg := (b73TM M emptyAns).runFrom start s
    (b73TM M emptyAns).NoInputClamp cfg ∧
    (∀ i : Fin k, P i (cfg.workTapePos i.castSucc)) ∧
    lo ≤ cfg.workTapePos (Fin.last k) ∧ cfg.workTapePos (Fin.last k) ≤ hi

private theorem B73Run.rfl {M : MultiTapeTM k Bool State} {emptyAns : Bool} {input : List Bool}
    {c : Cfg (k + 1) Bool (B73State k State) input} {P : Fin k → ℤ → Prop} {lo hi : ℤ} :
    B73Run M emptyAns c c 0 P lo hi :=
  ⟨by simp [runFrom], fun _ hs => by simp at hs⟩

private theorem B73Run.of_b73Cfg_step {M : MultiTapeTM k Bool State} {emptyAns : Bool}
    {input : List Bool} {q : B73State k State} {c : Cfg k Bool (BdState State) input}
    {hTape : ℤ → Option Bool} {hPos lo hi : ℤ} {finish : Cfg (k + 1) Bool (B73State k State) input}
    {P : Fin k → ℤ → Prop}
    (hstep : (b73TM M emptyAns).step (b73Cfg (some q) c hTape hPos []) = finish)
    (hnc : (b73TM M emptyAns).NoInputClamp (b73Cfg (some q) c hTape hPos []))
    (hP : ∀ i : Fin k, P i (c.workTapePos i)) (hlo : lo ≤ hPos) (hhi : hPos ≤ hi) :
    B73Run M emptyAns (b73Cfg (some q) c hTape hPos []) finish 1 P lo hi :=
  ⟨by rw [runFrom, Function.iterate_one, hstep],
    fun _ hs => (Nat.lt_one_iff.mp hs) ▸
      ⟨hnc, fun i => by simpa [runFrom, b73Cfg] using hP i,
        by simpa [runFrom, b73Cfg] using hlo, by simpa [runFrom, b73Cfg] using hhi⟩⟩

private theorem B73Run.of_b73Cfg_zeroMove {M : MultiTapeTM k Bool State} {emptyAns : Bool}
    {input : List Bool} {q : B73State k State} {c : Cfg k Bool (BdState State) input}
    {hTape : ℤ → Option Bool} {hPos lo hi : ℤ} {finish : Cfg (k + 1) Bool (B73State k State) input}
    {P : Fin k → ℤ → Prop}
    (hstep : (b73TM M emptyAns).step (b73Cfg (some q) c hTape hPos []) = finish)
    (hd0 : (b73Tr M emptyAns q c.inputSymbol
      (b73Cfg (some q) c hTape hPos []).workTapeSymbols).inputTape = 0)
    (hP : ∀ i : Fin k, P i (c.workTapePos i)) (hlo : lo ≤ hPos) (hhi : hPos ≤ hi) :
    B73Run M emptyAns (b73Cfg (some q) c hTape hPos []) finish 1 P lo hi :=
  B73Run.of_b73Cfg_step hstep
    (noInputClamp_of_zero_move (q := q) (Eq.refl _)
      (by simpa [b73TM_tr, b73Cfg_inputSymbol] using hd0))
    hP hlo hhi

private theorem B73Run.mono {M : MultiTapeTM k Bool State} {emptyAns : Bool} {input : List Bool}
    {start finish : Cfg (k + 1) Bool (B73State k State) input} {n : ℕ}
    {P P' : Fin k → ℤ → Prop} {lo hi lo' hi' : ℤ}
    (h : B73Run M emptyAns start finish n P lo hi)
    (hP : ∀ i z, P i z → P' i z) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    B73Run M emptyAns start finish n P' lo' hi' :=
  ⟨h.end_eq, fun s hs =>
    let ⟨hnc, hwk, hl, hh⟩ := h.steps s hs
    ⟨hnc, fun i => hP i _ (hwk i), hlo.trans hl, hh.trans hhi⟩⟩

private theorem B73Run.trans {M : MultiTapeTM k Bool State} {emptyAns : Bool} {input : List Bool}
    {a b c : Cfg (k + 1) Bool (B73State k State) input} {n₁ n₂ : ℕ}
    {P : Fin k → ℤ → Prop} {lo hi : ℤ}
    (h₁ : B73Run M emptyAns a b n₁ P lo hi) (h₂ : B73Run M emptyAns b c n₂ P lo hi) :
    B73Run M emptyAns a c (n₁ + n₂) P lo hi := by
  refine ⟨by rw [runFrom_add, h₁.end_eq, h₂.end_eq], fun s hs => ?_⟩
  by_cases hlt : s < n₁
  · exact h₁.steps s hlt
  · rw [show s = n₁ + (s - n₁) by omega, runFrom_add, h₁.end_eq]
    exact h₂.steps (s - n₁) (by omega)

private theorem B73Run.cast_n {M : MultiTapeTM k Bool State} {emptyAns : Bool} {input : List Bool}
    {a b : Cfg (k + 1) Bool (B73State k State) input} {n₁ n₂ : ℕ}
    {P : Fin k → ℤ → Prop} {lo hi : ℤ} (h : n₁ = n₂)
    (hr : B73Run M emptyAns a b n₁ P lo hi) :
    B73Run M emptyAns a b n₂ P lo hi :=
  h ▸ hr

private theorem b73_swapCell_pair (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    {input : List Bool} (v : Bool) (q' : NonInitBd State) (rest : StrictBits (histWidth k State))
    (mode : Option Bool) (c : Cfg k Bool (BdState State) input) (hTape : ℤ → Option Bool)
    (hPos lo hi : ℤ) (hlo : lo ≤ hPos) (hhi : hPos ≤ hi)
    {finish : Cfg (k + 1) Bool (B73State k State) input}
    (hstep2 : (b73TM M emptyAns).step
      (b73Cfg (some (.afterSwap v q' rest (hTape hPos))) c
        (Function.update hTape hPos mode) hPos []) = finish) :
    B73Run M emptyAns (b73Cfg (some (.swapCell v q' rest mode)) c hTape hPos []) finish 2
      (fun i z => z = c.workTapePos i) lo hi := by
  have hd0 : ∀ inp w,
      (b73Tr M emptyAns (.afterSwap v q' rest (hTape hPos)) inp w).inputTape = 0 := by
    intro _ _
    dsimp only [b73Tr]
    repeat' split
    all_goals rfl
  refine (B73Run.of_b73Cfg_zeroMove (P := fun i z => z = c.workTapePos i) ?_ rfl
      (fun _ => rfl) hlo hhi).trans
    (B73Run.of_b73Cfg_zeroMove (P := fun i z => z = c.workTapePos i)
      hstep2 (hd0 _ _) (fun _ => rfl) hlo hhi)
  rw [step_of_state (q := .swapCell v q' rest mode) rfl, b73TM_tr]
  simp [b73Tr]

/-! ### Bit push/pop loops, forward step, and reverse step -/

private theorem b73_push_bits (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (c : Cfg k Bool (BdState State) input) (q' : NonInitBd State) (v : Bool) :
    ∀ (restL : List Bool) (hrest : restL.length < histWidth k State)
      (hTape : ℤ → Option Bool) (base : ℤ) (b : Bool),
      (∀ j : ℕ, j ≤ restL.length → hTape (base + j) = none) →
      B73Run M emptyAns
        (b73Cfg (some (.swapCell v q' ⟨restL, hrest⟩ (some b))) c hTape base [])
        (b73Cfg (some (.fwd q'.val v)) c
          (patchTape hTape base (restL.length + 1) (fun j => (b :: restL)[j]?))
          (base + (restL.length + 1 : ℕ)) [])
        (2 * (restL.length + 1)) (fun i z => z = c.workTapePos i) base
        (base + (restL.length + 1 : ℕ)) := by
  intro restL
  induction restL with
  | nil =>
    intro hrest hTape base b hblank
    refine b73_swapCell_pair M emptyAns v q' ⟨[], hrest⟩ (some b) c hTape base base (base + (1 : ℕ))
      le_rfl (by omega) ?_
    rw [show hTape base = none by simpa using hblank 0 le_rfl,
      step_of_state (q := .afterSwap v q' ⟨[], hrest⟩ none) rfl, b73TM_tr]
    simp only [b73Tr, apply_histOnlyAction_b73Cfg, SignType.coe_one, patchTape_one]
    congr 1
    funext z
    grind [patchTape]
  | cons b' tl ih =>
    intro hrest hTape base b hblank
    let hTape1 := Function.update hTape base (some b)
    have hblank' : ∀ j : ℕ, j ≤ tl.length → hTape1 (base + 1 + j) = none := fun j hj => by
      rw [show base + 1 + (j : ℤ) = base + ((j + 1 : ℕ) : ℤ) by omega]
      simpa only [hTape1, Function.update_of_ne (by omega : base + ((j + 1 : ℕ) : ℤ) ≠ base)] using
        hblank (j + 1) (Nat.succ_le_succ hj)
    have htape : patchTape hTape1 (base + 1) (tl.length + 1) (fun j => (b' :: tl)[j]?) =
        patchTape hTape base ((b' :: tl).length + 1) (fun j => (b :: b' :: tl)[j]?) := by
      rw [patchTape_update_left]
      congr 1
      funext j
      cases j <;> rfl
    have hpos : base + 1 + ((tl.length + 1 : ℕ) : ℤ) =
        base + (((b' :: tl).length + 1 : ℕ) : ℤ) := by grind
    have hrec := (ih (Nat.lt_of_succ_lt hrest) hTape1 (base + 1) b' hblank').mono
      (fun _ _ h => h) (by omega : base ≤ base + 1) (le_of_eq hpos)
    rw [htape, hpos] at hrec
    exact ((b73_swapCell_pair M emptyAns v q' ⟨b' :: tl, hrest⟩ (some b) c hTape base base
      (base + ((b' :: tl).length + 1 : ℕ)) le_rfl (by omega) (by
        rw [show hTape base = none by simpa using hblank 0 (Nat.zero_le _),
          step_of_state (q := .afterSwap v q' ⟨b' :: tl, hrest⟩ none) rfl, b73TM_tr]
        simp [b73Tr, hTape1])).trans hrec).cast_n (by grind)

private theorem b73_pop_bits (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (c : Cfg k Bool (BdState State) input) (q' : NonInitBd State) (v : Bool)
    (base : ℤ) (bs : FullBits (histWidth k State)) :
    ∀ (m : ℕ), m + 1 ≤ histWidth k State →
      ∀ (hTape : ℤ → Option Bool) (acc : StrictBits (histWidth k State)),
      acc.val = bs.val.drop (m + 1) →
      (∀ j : ℕ, j < m + 1 → hTape (base + j) = bs.val[j]?) →
      B73Run M emptyAns
        (b73Cfg (some (.swapCell v q' acc none)) c hTape (base + (m : ℕ)) [])
        (b73Cfg (some (.decodePop v q' bs)) c
          (patchTape hTape base (m + 1) (fun _ => none)) base [])
        (2 * (m + 1)) (fun i z => z = c.workTapePos i) base (base + (m + 1 : ℕ)) := by
  intro m
  induction m with
  | zero =>
    intro hm hTape acc hacc hmem
    have hm_lt : 0 < bs.val.length := bs.property.symm ▸ hm
    have hlen : acc.val.length = histWidth k State - 1 := by
      rw [hacc, List.length_drop, bs.property]
    have hbs_eq : (⟨bs.val[0]'hm_lt :: acc.val,
        (congrArg (· + 1) hlen).trans (Nat.sub_add_cancel hm)⟩ :
        FullBits (histWidth k State)) = bs :=
      Subtype.ext ((congrArg (_ :: ·) hacc).trans (List.getElem_cons_drop hm_lt))
    refine b73_swapCell_pair M emptyAns v q' acc none c hTape (base + (0 : ℕ)) base (base + (1 : ℕ))
      (by omega) (by omega) ?_
    rw [show hTape (base + (0 : ℕ)) = some (bs.val[0]'hm_lt) by
        simpa [List.getElem?_eq_getElem hm_lt] using hmem 0 Nat.zero_lt_one,
      step_of_state (q := .afterSwap v q' acc (some (bs.val[0]'hm_lt))) rfl, b73TM_tr]
    dsimp only [b73Tr]
    rw [dite_eq_right (by omega : ¬ acc.val.length + 1 < histWidth k State), hbs_eq]
    simp [patchTape_one]
  | succ m ih =>
    intro hm hTape acc hacc hmem
    have hm_lt : m + 1 < bs.val.length := bs.property.symm ▸ Nat.lt_of_succ_le hm
    let b := bs.val[m + 1]'hm_lt
    have hltW : acc.val.length + 1 < histWidth k State := by
      rw [hacc, List.length_drop, bs.property]
      omega
    let hTape1 := Function.update hTape (base + ((m + 1 : ℕ) : ℤ)) none
    have hmem' : ∀ j < m + 1, hTape1 (base + j) = bs.val[j]? := fun j hj => by
      simpa only [hTape1,
        Function.update_of_ne (by omega : base + (j : ℤ) ≠ base + ((m + 1 : ℕ) : ℤ))] using
        hmem j (by omega)
    have hrec := (ih (by omega) hTape1 ⟨b :: acc.val, hltW⟩
      ((congrArg (b :: ·) hacc).trans (List.getElem_cons_drop hm_lt)) hmem').mono
      (fun _ _ h => h) le_rfl (by omega : base + ((m + 1 : ℕ) : ℤ) ≤ base + ((m + 2 : ℕ) : ℤ))
    simp only [hTape1, patchTape_update_right, ite_self] at hrec
    refine ((b73_swapCell_pair M emptyAns v q' acc none c hTape (base + (m + 1 : ℕ)) base
      (base + ((m + 2 : ℕ) : ℤ)) (by omega) (by omega) ?_).trans hrec).cast_n (by omega)
    rw [show hTape (base + (m + 1 : ℕ)) = some b by
        simpa [b, List.getElem?_eq_getElem hm_lt] using hmem (m + 1) (Nat.lt_succ_self _),
      step_of_state (q := .afterSwap v q' acc (some b)) rfl, b73TM_tr]
    dsimp only [b73Tr]
    rw [dite_eq_left hltW, apply_histOnlyAction_b73Cfg]
    simp only [SignType.coe_neg_one,
      show base + ((m + 1 : ℕ) : ℤ) + (-1 : ℤ) = base + (m : ℕ) by omega]

private theorem b73_hist_top (recs : List (HistRecord k State)) (r : HistRecord k State) :
    (1 : ℤ) + (recs.length * histWidth k State : ℕ) + (histWidth k State : ℕ) =
      1 + ((r :: recs).length * histWidth k State : ℕ) := by
  simp [Nat.succ_mul, add_assoc]

@[local simp]
private theorem b73Tr_fwd_live (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    (q : LiveBd State) (v : Bool) (inp : Option Bool) (w : Fin (k + 1) → Option Bool) :
    b73Tr M emptyAns (.fwd q.val v) inp w =
      let wM : Fin k → Option Bool := fun i => w i.castSucc
      let act := (normalizeBoundaryTM M emptyAns).tr q.val inp wM
      writeOnlyAction (fun i => (act.workTapes i).1) (some (.fwdMove ⟨q, inp, wM⟩ v)) := by
  have hne : ¬ ∃ ans, q.val = BdState.emitHalt ans := fun ⟨ans, h⟩ => q.property ans h
  dsimp only [b73Tr]
  rw [dite_eq_right hne]

@[local simp]
private theorem b73Tr_rev_nonInit (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    (q : NonInitBd State) (v : Bool) (inp : Option Bool) (w : Fin (k + 1) → Option Bool) :
    b73Tr M emptyAns (.rev q.val v) inp w =
      histOnlyAction none (-1) (some (.swapCell v q ⟨[], histWidth_pos k State⟩ none)) := by
  dsimp only [b73Tr]
  rw [dite_eq_right q.property]

private theorem b73Tr_decodePop_encode (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    (r : HistRecord k State) (v : Bool) (inp : Option Bool) (w : Fin (k + 1) → Option Bool) :
    b73Tr M emptyAns (.decodePop v (liveBdNext M emptyAns r) ⟨encodeHist r, length_encodeHist r⟩)
        inp w =
      let act := (normalizeBoundaryTM M emptyAns).tr r.state.val r.inp r.work
      moveOnlyAction (-act.inputTape) (fun i => -(act.workTapes i).2) 0 (some (.revWrite r v)) := by
  dsimp only [b73Tr]
  simp

private theorem b73_fwdStep (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (c : Cfg k Bool (BdState State) input) (q : LiveBd State) (v : Bool)
    (recs : List (HistRecord k State)) (hc_st : c.state = some q.val)
    (hnc : (normalizeBoundaryTM M emptyAns).NoInputClamp c) :
    let Mbd := normalizeBoundaryTM M emptyAns
    let W := histWidth k State
    let r : HistRecord k State := ⟨q, c.inputSymbol, c.workTapeSymbols⟩
    let c' := Mbd.step c
    let q' := liveBdNext M emptyAns r
    c'.state = some q'.val ∧
      B73Run M emptyAns
        (b73Cfg (some (.fwd q.val v)) c (b73HistTape recs) (1 + (recs.length * W : ℕ)) [])
        (b73Cfg (some (.fwd q'.val v)) c' (b73HistTape (r :: recs))
          (1 + ((r :: recs).length * W : ℕ)) [])
        (2 * W + 2) (fun i z => z = c.workTapePos i ∨ z = c'.workTapePos i)
        (1 + (recs.length * W : ℕ)) (1 + ((r :: recs).length * W : ℕ)) := by
  intro Mbd W r c' q'
  let base : ℤ := 1 + (recs.length * W : ℕ)
  let top : ℤ := 1 + ((r :: recs).length * W : ℕ)
  let bs : FullBits W := ⟨encodeHist r, length_encodeHist r⟩
  let cMid : Cfg k Bool (BdState State) input :=
    Cfg.mk c.state c.inputPos c'.workTapes c.workTapePos []
  have htop_eq : base + (W : ℕ) = top := b73_hist_top recs r
  have hbase_le : base ≤ top := by omega
  have hc'_eq : c' = (Mbd.tr q.val c.inputSymbol c.workTapeSymbols).apply c := step_of_state hc_st
  refine ⟨by rw [hc'_eq, Action.apply_state]; exact liveBdNext_spec M emptyAns r, ?_⟩
  have hpush := (b73_push_bits M emptyAns c' q' v _
    (fullBitsTail (histWidth_pos k State) bs).property
    (b73HistTape recs) base (fullBitsHead (histWidth_pos k State) bs)
    (fun j _ => b73HistTape_blank_after recs j)).mono
    (P' := fun i z => z = c.workTapePos i ∨ z = c'.workTapePos i) (fun _ _ h => Or.inr h)
    le_rfl le_rfl
  rw [fullBitsTail_length_succ (histWidth_pos k State) bs,
    cons_fullBitsHead_tail (histWidth_pos k State) bs, b73HistTape_push_eq recs r, htop_eq] at hpush
  refine B73Run.cast_n (by omega) (B73Run.trans (B73Run.trans
    (b := b73Cfg (some (.fwdMove r v)) cMid (b73HistTape recs) base [])
    (B73Run.of_b73Cfg_zeroMove ?_ (by simp [writeOnlyAction]) (fun _ => Or.inl rfl) le_rfl hbase_le)
    (B73Run.of_b73Cfg_step ?_
      (by simp only [NoInputClamp, b73Cfg, b73TM_tr, b73Tr, moveOnlyAction]
          simpa only [NoInputClamp, hc_st] using hnc)
      (fun _ => Or.inl rfl) le_rfl hbase_le)) hpush)
  · rw [step_of_state (q := .fwd q.val v) rfl, b73TM_tr]
    simp only [b73Tr_fwd_live, apply_writeOnlyAction_b73Cfg, b73Cfg_inputSymbol,
      b73Cfg_workTapeSymbols_castSucc]
    exact b73Cfg_ext rfl rfl (funext fun _ => funext fun _ => by
      simp only [cMid, hc'_eq, Action.apply_workTapes_eq_ite, Mbd]) rfl rfl rfl rfl
  · rw [step_of_state (q := .fwdMove r v) rfl, b73TM_tr]
    dsimp only [b73Tr]
    rw [apply_moveOnlyAction_b73Cfg]
    tm_step [b73Cfg, cMid, hc'_eq, Mbd, r]

private theorem b73Tr_revWrite_match (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    (r : HistRecord k State) (v : Bool) (w : Fin (k + 1) → Option Bool)
    (hw : ∀ i : Fin k, w i.castSucc = postWork M emptyAns r i) :
    b73Tr M emptyAns (.revWrite r v) r.inp w =
      writeOnlyAction (fun i => some (r.work i)) (some (.rev r.state.val v)) := by
  dsimp only [b73Tr]
  exact ite_eq_left ⟨rfl, hw⟩

private theorem b73_revStep (M : MultiTapeTM k Bool State) (emptyAns : Bool) {input : List Bool}
    (c : Cfg k Bool (BdState State) input) (q : LiveBd State) (v : Bool)
    (recs : List (HistRecord k State)) (hc_st : c.state = some q.val)
    (hnc : (normalizeBoundaryTM M emptyAns).NoInputClamp c) :
    let Mbd := normalizeBoundaryTM M emptyAns
    let W := histWidth k State
    let r : HistRecord k State := ⟨q, c.inputSymbol, c.workTapeSymbols⟩
    let c' := Mbd.step c
    let q' := liveBdNext M emptyAns r
    B73Run M emptyAns
      (b73Cfg (some (.rev q'.val v)) c' (b73HistTape (r :: recs))
        (1 + ((r :: recs).length * W : ℕ)) [])
      (b73Cfg (some (.rev q.val v)) c (b73HistTape recs) (1 + (recs.length * W : ℕ)) [])
      (2 * W + 3) (fun i z => z = c.workTapePos i ∨ z = c'.workTapePos i)
      (1 + (recs.length * W : ℕ)) (1 + ((r :: recs).length * W : ℕ)) := by
  intro Mbd W r c' q'
  have hW : 1 ≤ W := histWidth_pos k State
  let base : ℤ := 1 + (recs.length * W : ℕ)
  let top : ℤ := 1 + ((r :: recs).length * W : ℕ)
  let bs : FullBits W := ⟨encodeHist r, length_encodeHist r⟩
  let cMid := Cfg.mk c.state c.inputPos c'.workTapes c.workTapePos []
  let P : Fin k → ℤ → Prop := fun i z => z = c.workTapePos i ∨ z = c'.workTapePos i
  have htop_eq : top = base + (W : ℕ) := (b73_hist_top recs r).symm
  have hbase_le : base ≤ top := by omega
  have hc'_eq : c' = (Mbd.tr q.val c.inputSymbol c.workTapeSymbols).apply c := step_of_state hc_st
  have hpost : ∀ i : Fin k,
      (b73Cfg (some (.revWrite r v)) cMid (b73HistTape recs) base []).workTapeSymbols i.castSucc =
        postWork M emptyAns r i := fun i => by
    rw [b73Cfg_workTapeSymbols_castSucc]
    simp [Cfg.workTapeSymbols, cMid, hc'_eq, Action.apply_workTapes_eq_ite, postWork, r, Mbd]
  have hpop := (b73_pop_bits M emptyAns c' q' v base bs (W - 1) (by omega) (b73HistTape (r :: recs))
    ⟨[], hW⟩ (List.drop_eq_nil_of_le (bs.property.trans_le (by omega))).symm
    (fun j _ => b73HistTape_cons_mem recs r j)).mono
    (P' := P) (fun _ _ h => Or.inr h) le_rfl (by omega : base + ((W - 1 + 1 : ℕ) : ℤ) ≤ top)
  rw [show W - 1 + 1 = W by omega, b73HistTape_pop_eq recs r] at hpop
  refine B73Run.cast_n (by omega) (B73Run.trans
    (b := b73Cfg (some (.revWrite r v)) cMid (b73HistTape recs) base [])
    (B73Run.trans (B73Run.trans
      (B73Run.of_b73Cfg_zeroMove ?_ (by simp [histOnlyAction])
        (fun _ => Or.inr rfl) hbase_le le_rfl)
      hpop)
      (B73Run.of_b73Cfg_step ?_
        (by simpa only [NoInputClamp, b73Cfg, b73TM_tr, bs, q', b73Tr_decodePop_encode,
              moveOnlyAction, hc'_eq, Action.apply_inputPos, Mbd, r] using
            noInputClamp_rev_move c.inputPos _)
        (fun _ => Or.inr rfl) le_rfl hbase_le))
    (B73Run.of_b73Cfg_zeroMove ?_
      (by simpa [writeOnlyAction, show cMid.inputSymbol = r.inp from rfl] using
        congrArg Action.inputTape (b73Tr_revWrite_match M emptyAns r v _ hpost))
      (fun _ => Or.inl rfl) le_rfl hbase_le))
  · rw [step_of_state (q := .rev q'.val v) rfl, b73TM_tr]
    simp only [b73Tr_rev_nonInit, apply_histOnlyAction_b73Cfg, SignType.coe_neg_one]
    exact b73Cfg_ext rfl rfl rfl rfl rfl (by omega) rfl
  · rw [step_of_state (q := .decodePop v q' bs) rfl, b73TM_tr]
    simp only [bs, q', b73Tr_decodePop_encode, apply_moveOnlyAction_b73Cfg, SignType.coe_zero,
      add_zero]
    refine b73Cfg_ext rfl ?_ rfl (funext fun j => ?_) rfl rfl rfl
    · simpa only [cMid, hc'_eq, Action.apply_inputPos] using
        moveInputPos_neg_moveInputPos (by simpa only [NoInputClamp, hc_st] using hnc)
    · simp only [cMid, hc'_eq, Action.apply_workTapePos, SignType.coe_neg, Mbd, r]
      omega
  · rw [step_of_state (q := .revWrite r v) rfl, b73TM_tr, b73Cfg_inputSymbol,
      show cMid.inputSymbol = r.inp from rfl, b73Tr_revWrite_match _ _ _ _ _ hpost,
      apply_writeOnlyAction_b73Cfg]
    refine b73Cfg_ext rfl rfl (funext fun j => funext fun z => ?_) rfl rfl rfl rfl
    grind [Action.apply_workTapes_eq_ite, Cfg.workTapeSymbols]

/-! ### Boot, finish, full forward-reverse trace, and main specifications -/

private theorem b73_boot (M : MultiTapeTM k Bool State) (emptyAns : Bool) (input : List Bool) :
    let B := b73TM M emptyAns
    let Mbd := normalizeBoundaryTM M emptyAns
    B73Run M emptyAns (B.initCfg input)
      (b73Cfg (some (.fwd BdState.init false)) (Mbd.initCfg input)
        (b73HistTape (k := k) (State := State) []) 1 [])
      2 (fun _ z => z = 0) 0 1 := by
  intro B Mbd
  rw [show B.initCfg input = b73Cfg (some .boot) (Mbd.initCfg input) (fun _ => none) 0 [] by
    tm_step [b73Cfg, MultiTapeNTM.initCfg, Cfg.init, B, b73TM_q₀]]
  refine B73Run.trans (n₁ := 1) (n₂ := 1)
    (b := b73Cfg (some .bootMove) (Mbd.initCfg input)
      (b73HistTape (k := k) (State := State) []) 0 []) ?_ ?_
  · refine B73Run.of_b73Cfg_zeroMove ?_ rfl (fun _ => rfl) le_rfl (by omega)
    tm_step [B, b73TM_tr, b73Tr, histOnlyAction, liftWorkAction, b73Cfg, cycleOptBool,
      b73HistTape_nil]
  · refine B73Run.of_b73Cfg_zeroMove ?_ rfl (fun _ => rfl) le_rfl (by omega)
    tm_step [B, b73TM_tr, b73Tr, histOnlyAction, liftWorkAction, b73Cfg]

private theorem b73_finish (M : MultiTapeTM k Bool State) (emptyAns : Bool) (input : List Bool)
    (v : Bool) :
    let Mbd := normalizeBoundaryTM M emptyAns
    B73Run M emptyAns
      (b73Cfg (some (.rev BdState.init v)) (Mbd.initCfg input)
        (b73HistTape (k := k) (State := State) []) 1 [])
      (Cfg.mk none (Mbd.initCfg input).inputPos (fun _ _ => none) (fun _ => 0) [v])
      3 (fun _ z => z = 0) 0 1 := by
  let B := b73TM M emptyAns
  let Mbd := normalizeBoundaryTM M emptyAns
  refine B73Run.trans (n₁ := 2) (n₂ := 1)
    (b := b73Cfg (some (.finishHalt v)) (Mbd.initCfg input) (fun _ => none) 0 [])
    (B73Run.trans (n₁ := 1) (n₂ := 1)
      (b := b73Cfg (some (.finishErase v)) (Mbd.initCfg input)
        (b73HistTape (k := k) (State := State) []) 0 []) ?_ ?_) ?_
  · refine B73Run.of_b73Cfg_zeroMove ?_ (by simp [b73Tr, histOnlyAction]) (fun _ => rfl)
      (by omega) le_rfl
    tm_step [B, b73TM_tr, b73Tr, histOnlyAction, liftWorkAction, b73Cfg]
  · refine B73Run.of_b73Cfg_zeroMove ?_ rfl (fun _ => rfl) le_rfl (by omega)
    tm_step [B, b73TM_tr, b73Tr, histOnlyAction, liftWorkAction, b73Cfg, b73HistTape_nil,
      cycleOptBoolInv, Function.update_idem, Function.update_eq_self]
  · refine B73Run.of_b73Cfg_zeroMove ?_ rfl (fun _ => rfl) le_rfl (by omega)
    tm_step [B, b73TM_tr, b73Tr, b73Cfg, MultiTapeNTM.initCfg, Cfg.init]

private theorem b73_fwd_rev_steps (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    (input : List Bool) :
    let Mbd := normalizeBoundaryTM M emptyAns
    let W := histWidth k State
    let h0 := b73HistTape (k := k) (State := State) []
    ∀ m : ℕ,
      (∀ j < m, ¬ ∃ ans, (Mbd.runFrom (Mbd.initCfg input) j).state =
        some (BdState.emitHalt ans)) →
      ∃ (recs : List (HistRecord k State)) (q_m : BdState State),
        recs.length = m ∧
        (Mbd.runFrom (Mbd.initCfg input) m).state = some q_m ∧
        B73Run M emptyAns
          (b73Cfg (some (.fwd BdState.init false)) (Mbd.initCfg input) h0 1 [])
          (b73Cfg (some (.fwd q_m false)) (Mbd.runFrom (Mbd.initCfg input) m)
            (b73HistTape recs) (1 + (m * W : ℕ)) [])
          (m * (2 * W + 2))
          (fun i z => ∃ j ≤ m, z = (Mbd.runFrom (Mbd.initCfg input) j).workTapePos i)
          1 (1 + (m * W : ℕ)) ∧
        ∀ v : Bool,
          B73Run M emptyAns
            (b73Cfg (some (.rev q_m v)) (Mbd.runFrom (Mbd.initCfg input) m)
              (b73HistTape recs) (1 + (m * W : ℕ)) [])
            (b73Cfg (some (.rev BdState.init v)) (Mbd.initCfg input) h0 1 [])
            (m * (2 * W + 3))
            (fun i z => ∃ j ≤ m, z = (Mbd.runFrom (Mbd.initCfg input) j).workTapePos i)
            1 (1 + (m * W : ℕ)) := by
  let Mbd := normalizeBoundaryTM M emptyAns
  let W := histWidth k State
  dsimp only
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨[], BdState.init, rfl,
      by simpa [runFrom] using congrArg some (normalizeBoundaryTM_q₀ M emptyAns),
      by simpa [runFrom] using B73Run.rfl, fun _ => by simpa [runFrom] using B73Run.rfl⟩
  | succ m ih =>
    intro hno
    obtain ⟨recs, q_m, hlen, hqm_st, hfwd, hrev⟩ := ih (fun j hj => hno j (by omega))
    let qLive : LiveBd State :=
      ⟨q_m, fun ans h => hno m (Nat.lt_succ_self m) ⟨ans, by rw [hqm_st, h]⟩⟩
    let c_m := Mbd.runFrom (Mbd.initCfg input) m
    let r : HistRecord k State := ⟨qLive, c_m.inputSymbol, c_m.workTapeSymbols⟩
    let q' := liveBdNext M emptyAns r
    have hhi_le : (1 : ℤ) + (m * W : ℕ) ≤ 1 + ((m + 1) * W : ℕ) :=
      Int.add_le_add_left (Int.ofNat_le.mpr (Nat.mul_le_mul_right W (Nat.le_succ m))) 1
    have hc_succ : Mbd.runFrom (Mbd.initCfg input) (m + 1) = Mbd.step c_m :=
      runFrom_succ (Mbd.initCfg input) m
    have hmem : ∀ i z, z = c_m.workTapePos i ∨
        z = (Mbd.runFrom (Mbd.initCfg input) (m + 1)).workTapePos i →
        ∃ j ≤ m + 1, z = (Mbd.runFrom (Mbd.initCfg input) j).workTapePos i := fun _ _ h =>
      h.elim (fun h1 => ⟨m, Nat.le_succ m, h1⟩) (fun h2 => ⟨m + 1, le_rfl, h2⟩)
    have hnc := normalizeBoundaryTM_noInputClamp M emptyAns input m
    obtain ⟨hc'_st, hstep_fwd⟩ := b73_fwdStep M emptyAns c_m qLive false recs hqm_st hnc
    have hstep_rev := fun v => b73_revStep M emptyAns c_m qLive v recs hqm_st hnc
    simp only [hlen, List.length_cons, ← hc_succ] at hstep_fwd hstep_rev
    refine ⟨r :: recs, q'.val, by simp [hlen], by rw [hc_succ]; exact hc'_st, ?_, fun v => ?_⟩
    · exact ((hfwd.mono (fun _ _ ⟨j, hj, hp⟩ => ⟨j, by omega, hp⟩) le_rfl hhi_le).trans
        (hstep_fwd.mono hmem (by omega) le_rfl)).cast_n (by grind)
    · exact (((hstep_rev v).mono hmem (by omega) le_rfl).trans
        ((hrev v).mono (fun _ _ ⟨j, hj, hp⟩ => ⟨j, by omega, hp⟩) le_rfl hhi_le)).cast_n (by grind)

private theorem b73_halting_trace (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    (input : List Bool) {m₀ : ℕ} {ans : Bool}
    (hno : ∀ j < m₀, ¬ ∃ a,
      ((normalizeBoundaryTM M emptyAns).runFrom
        ((normalizeBoundaryTM M emptyAns).initCfg input) j).state = some (BdState.emitHalt a))
    (hans : ((normalizeBoundaryTM M emptyAns).runFrom
      ((normalizeBoundaryTM M emptyAns).initCfg input) m₀).state = some (BdState.emitHalt ans)) :
    let B := b73TM M emptyAns
    let Mbd := normalizeBoundaryTM M emptyAns
    let W := histWidth k State
    let T := (4 * W + 5) * m₀ + 6
    B73Run M emptyAns (B.initCfg input)
      (Cfg.mk none (Mbd.initCfg input).inputPos (fun _ _ => none) (fun _ => 0) [ans]) T
      (fun i z => ∃ j ≤ m₀, z = (Mbd.runFrom (Mbd.initCfg input) j).workTapePos i)
      0 (1 + (m₀ * W : ℕ)) := by
  let B := b73TM M emptyAns
  let Mbd := normalizeBoundaryTM M emptyAns
  let W := histWidth k State
  obtain ⟨recs, q_m, _, hqm_st, hfwd, hrev⟩ := b73_fwd_rev_steps M emptyAns input m₀ hno
  obtain rfl : q_m = BdState.emitHalt ans := Option.some.inj (hqm_st.symm.trans hans)
  let P : Fin k → ℤ → Prop :=
    fun i z => ∃ j ≤ m₀, z = (Mbd.runFrom (Mbd.initCfg input) j).workTapePos i
  refine B73Run.cast_n (by grind) (B73Run.trans (B73Run.trans (B73Run.trans
    ((b73_boot M emptyAns input).mono (P' := P) (hi' := 1 + (m₀ * W : ℕ))
      (fun _ _ h => ⟨0, Nat.zero_le _, h⟩) le_rfl (by omega))
    (hfwd.mono (fun _ _ h => h) (by omega) le_rfl))
    (B73Run.of_b73Cfg_zeroMove ?_ (by cases ans <;> simp [b73Tr, moveOnlyAction])
      (fun _ => ⟨m₀, le_rfl, rfl⟩) (by omega) le_rfl))
    (((hrev ans).mono (fun _ _ h => h) (by omega) le_rfl).trans
      ((b73_finish M emptyAns input ans).mono (P' := P) (hi' := 1 + (m₀ * W : ℕ))
        (fun _ _ h => ⟨0, Nat.zero_le _, h⟩) le_rfl (by omega))))
  rw [step_of_state (q := .fwd (BdState.emitHalt ans) false) rfl, b73TM_tr]
  dsimp only [b73Tr]
  rw [dite_eq_left ⟨ans, rfl⟩, apply_moveOnlyAction_b73Cfg]
  tm_step [b73Cfg, emitHaltVal_emitHalt]

/-- `b73TM M emptyAns` is unconditionally globally reversible for every binary `MultiTapeTM` `M`
and empty-input answer `emptyAns`. -/
theorem b73TM_isReversible (M : MultiTapeTM k Bool State) (emptyAns : Bool) :
    (b73TM M emptyAns).IsReversible := by
  classical
  let B := b73TM M emptyAns
  let Mbd := normalizeBoundaryTM M emptyAns
  refine b73TM_isReversible_of_noClamp M emptyAns fun input u => ?_
  by_cases hex : ∃ m, ∃ ans,
      (Mbd.runFrom (Mbd.initCfg input) m).state = some (BdState.emitHalt ans)
  · set m₀ := Nat.find hex
    have hno : ∀ j < m₀, ¬ ∃ ans, (Mbd.runFrom (Mbd.initCfg input) j).state =
        some (BdState.emitHalt ans) := fun j hj => Nat.find_min hex hj
    obtain ⟨ans, hans⟩ := Nat.find_spec hex
    have htr := b73_halting_trace M emptyAns input hno hans
    let T := (4 * histWidth k State + 5) * m₀ + 6
    by_cases hu : u < T
    · exact (htr.steps u hu).1
    · rw [runFrom_eq_of_halt B _ (by omega : T ≤ u) (congrArg Cfg.state htr.end_eq), htr.end_eq]
      trivial
  · have hboot := b73_boot M emptyAns input
    by_cases hu0 : u < 2
    · exact (hboot.steps u hu0).1
    · have hno : ∀ j < u + 1, ¬ ∃ ans, (Mbd.runFrom (Mbd.initCfg input) j).state =
          some (BdState.emitHalt ans) := fun j _ h => hex ⟨j, h⟩
      obtain ⟨_, _, _, _, hfwd, _⟩ := b73_fwd_rev_steps M emptyAns input (u + 1) hno
      rw [show u = 2 + (u - 2) by omega, runFrom_add, hboot.end_eq]
      have hmul : u + 1 ≤ (u + 1) * (2 * histWidth k State + 2) :=
        Nat.le_mul_of_pos_right _ (by omega)
      exact (hfwd.steps (u - 2) (by omega)).1

private theorem b73TM_spec_space (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    {input : List Bool} {b : Bool} {t s m₀ : ℕ} (hm₀_le : m₀ ≤ 2 * t + 2)
    (hMbd_comp : (normalizeBoundaryTM M emptyAns).ComputesInTimeAndSpace input [b] (2 * t + 3) s)
    (htr : B73Run M emptyAns ((b73TM M emptyAns).initCfg input)
      (Cfg.mk none ((normalizeBoundaryTM M emptyAns).initCfg input).inputPos
        (fun _ _ => none) (fun _ => 0) [b])
      ((4 * histWidth k State + 5) * m₀ + 6)
      (fun i z => ∃ j ≤ m₀,
        z = ((normalizeBoundaryTM M emptyAns).runFrom
          ((normalizeBoundaryTM M emptyAns).initCfg input) j).workTapePos i)
      0 (1 + (m₀ * histWidth k State : ℕ))) :
    (MultiTapeNTM.RunPath.ofDeterministic (b73TM M emptyAns)
      ((b73TM M emptyAns).initCfg input) ((4 * histWidth k State + 5) * m₀ + 6)).space ≤
      s + histWidth k State * (2 * t + 2) + 2 := by
  let B := b73TM M emptyAns
  let Mbd := normalizeBoundaryTM M emptyAns
  let W := histWidth k State
  let T := (4 * W + 5) * m₀ + 6
  let p := MultiTapeNTM.RunPath.ofDeterministic B (B.initCfg input) T
  let q := MultiTapeNTM.ComputationPath.ofDeterministic Mbd input m₀
  let S : Fin (k + 1) → Finset ℤ :=
    Fin.lastCases (Finset.Icc (0 : ℤ) (1 + (m₀ * W : ℕ)))
      (fun i => MultiTapeNTM.RunPath.visitedByTapeHead q.toRunPath i)
  have hmem : ∀ c ∈ p, ∀ i : Fin (k + 1), c.workTapePos i ∈ S i := by
    rintro _ ⟨idx, rfl⟩ i
    change (B.runFrom (B.initCfg input) idx.val).workTapePos i ∈ S i
    have hpos := if hlt : idx.val < T then (htr.steps idx.val hlt).2 else by
      have hlt' : idx.val < T + 1 := idx.isLt
      rw [show idx.val = T by omega, htr.end_eq]
      exact ⟨fun _ => ⟨0, Nat.zero_le _, rfl⟩, le_rfl,
        show (0 : ℤ) ≤ 1 + (m₀ * W : ℕ) by omega⟩
    induction i using Fin.lastCases with
    | last => simpa [S] using hpos.2
    | cast j =>
      obtain ⟨r, hr_le, hr_eq⟩ := hpos.1 j
      simpa [S, MultiTapeNTM.RunPath.mem_visitedByTapeHead] using
        ⟨q.toRunPath ⟨r, Nat.lt_succ_of_le hr_le⟩, ⟨⟨r, Nat.lt_succ_of_le hr_le⟩, rfl⟩, hr_eq.symm⟩
  have hsp_le := (MultiTapeNTM.RunPath.space_le_sum_card p hmem).trans_eq (Fin.sum_univ_castSucc _)
  have hsum_k : (∑ i : Fin k, (S i.castSucc).card) ≤ s := by
    simpa [S, MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space,
      MultiTapeNTM.RunPath.spaceUsedByTape] using hMbd_comp.2.2 q
  have hcard_last : (S (Fin.last k)).card = m₀ * W + 2 := by
    simp only [S, Fin.lastCases_last, Int.card_Icc]
    omega
  have : m₀ * W ≤ W * (2 * t + 2) := Nat.mul_comm m₀ W ▸ Nat.mul_le_mul_left W hm₀_le
  change p.space ≤ s + W * (2 * t + 2) + 2
  omega

/-- Full time-space and clean-uncomputation specification of `b73TM M emptyAns`. -/
theorem b73TM_spec (M : MultiTapeTM k Bool State) (emptyAns : Bool)
    {input : List Bool} {b : Bool} {t s : ℕ}
    (hM : M.ComputesInTimeAndSpace input [b] t s)
    (hempty : input = [] → emptyAns = b) :
    let W := histWidth k State
    let B := b73TM M emptyAns
    B.ComputesInTimeAndSpace input [b]
      ((4 * W + 5) * (2 * t + 2) + 6) (s + W * (2 * t + 2) + 2) ∧
    ∃ T ≤ (4 * W + 5) * (2 * t + 2) + 6,
      (B.runFrom (B.initCfg input) T).Halted ∧
      (B.runFrom (B.initCfg input) T).output = [b] ∧
      (B.runFrom (B.initCfg input) T).workTapes = (fun _ _ => none) ∧
      (B.runFrom (B.initCfg input) T).workTapePos = (fun _ => 0) ∧
      (B.runFrom (B.initCfg input) T).inputPos = (B.initCfg input).inputPos := by
  let B := b73TM M emptyAns
  let W := histWidth k State
  obtain ⟨hMbd_comp, _⟩ := normalizeBoundaryTM_spec M emptyAns hM hempty
  obtain ⟨m₀, hm₀_le, hno, hans⟩ := normalizeBoundaryTM_first_emitHalt M emptyAns hMbd_comp
  have htr := b73_halting_trace M emptyAns input hno hans
  let T := (4 * W + 5) * m₀ + 6
  have hT_le : T ≤ (4 * W + 5) * (2 * t + 2) + 6 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ hm₀_le) 6
  refine ⟨computesInTimeAndSpace_iff_exists_runPath.mpr
      ⟨MultiTapeNTM.RunPath.ofDeterministic B (B.initCfg input) T, rfl,
        congrArg Cfg.state htr.end_eq, congrArg Cfg.output htr.end_eq, hT_le,
        b73TM_spec_space M emptyAns hm₀_le hMbd_comp htr⟩,
    T, hT_le, congrArg Cfg.state htr.end_eq, congrArg Cfg.output htr.end_eq,
    congrArg Cfg.workTapes htr.end_eq, congrArg Cfg.workTapePos htr.end_eq,
    (congrArg Cfg.inputPos htr.end_eq).trans rfl⟩

end Turing.MultiTapeTM.Bennett73Internal
