/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-!
# Reversible multi-tape Turing machines

Defines reversibility directly as a predicate `Turing.MultiTapeTM.IsReversible` on the library's
canonical deterministic multi-tape Turing machine type `Turing.MultiTapeTM` (no parallel machine
type) together with the input-boundary non-clamping predicate `Turing.MultiTapeTM.NoInputClamp` and
local finite-table reversibility criteria [Bennett1973].

## Main definitions

* `Turing.MultiTapeTM.NoInputClamp`: a live step does not clamp the input head at `0` or `n + 1`.
* `Turing.MultiTapeTM.IsReversible`: global backward determinism on live non-clamping
  configurations together with boundary safety along runs.

## Main results

* `Turing.MultiTapeTM.moveInputPos_injective_of_noClamp`: non-clamping input moves are injective
  for every input length (including `0`).
* `Turing.MultiTapeTM.noInputClamp_rev_move`, `Turing.MultiTapeTM.moveInputPos_neg_moveInputPos`:
  reversing any input move is non-clamping, and reversing a non-clamping move recovers the previous
  position.
* `Turing.MultiTapeTM.IsReversible.of_local`, `Turing.MultiTapeTM.IsReversible.of_local_witness`:
  local finite-table criteria for `IsReversible`.

## References

* [C. H. Bennett, *Logical Reversibility of Computation*][Bennett1973]
-/

public section

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*}

/-- A live step of `tm` from `c` does not clamp the input head against the left boundary `0` or
the right boundary `input.length + 1`. -/
@[expose] def NoInputClamp (tm : MultiTapeTM k Symbol State) {input : List Symbol}
    (c : Cfg k Symbol State input) : Prop :=
  match c.state with
  | none => True
  | some q =>
    let d := (tm.tr q c.inputSymbol c.workTapeSymbols).inputTape
    (c.inputPos.val = 0 → d ≠ .neg) ∧ (c.inputPos.val = input.length + 1 → d ≠ .pos)

/-- A live transition with zero input-head movement never clamps the input head. -/
theorem noInputClamp_of_zero_move {tm : MultiTapeTM k Symbol State} {input : List Symbol}
    {c : Cfg k Symbol State input} {q : State} (hq : c.state = some q)
    (hd : (tm.tr q c.inputSymbol c.workTapeSymbols).inputTape = 0) :
    tm.NoInputClamp c := by
  simp only [NoInputClamp, hq, hd]
  exact ⟨fun _ => by decide, fun _ => by decide⟩

/-- Reversing any input-head move is non-clamping at the destination position. -/
theorem noInputClamp_rev_move {n : ℕ} (p : Fin (n + 2)) (d : SignType) :
    ((moveInputPos p d).val = 0 → -d ≠ .neg) ∧
      ((moveInputPos p d).val = n + 1 → -d ≠ .pos) := by
  have hp := p.isLt
  cases d with
  | zero => exact ⟨fun _ => by decide, fun _ => by decide⟩
  | neg_one =>
    have hv : (moveInputPos p (-1)).val = p.val - 1 := val_moveInputPos_neg p
    exact ⟨fun _ => by decide, fun hn => by omega⟩
  | one =>
    have hv : (moveInputPos p 1).val = min (p.val + 1) (n + 1) := val_moveInputPos_pos p
    exact ⟨fun h0 => by omega, fun _ => by decide⟩

/-- Applying the opposite direction after a non-clamping input move restores the original head
position. -/
theorem moveInputPos_neg_moveInputPos {n : ℕ} {p : Fin (n + 2)} {d : SignType}
    (h : (p.val = 0 → d ≠ .neg) ∧ (p.val = n + 1 → d ≠ .pos)) :
    moveInputPos (moveInputPos p d) (-d) = p := by
  have hp := p.isLt
  apply Fin.ext
  cases d with
  | zero => simp
  | neg_one =>
    have h0 : p.val ≠ 0 := fun h0 => h.1 h0 rfl
    change (moveInputPos (moveInputPos p (-1)) 1).val = p.val
    simp only [val_moveInputPos_pos, val_moveInputPos_neg]
    omega
  | one =>
    have h1 : p.val ≠ n + 1 := fun h1 => h.2 h1 rfl
    change (moveInputPos (moveInputPos p 1) (-1)).val = p.val
    simp only [val_moveInputPos_neg, val_moveInputPos_pos]
    omega

/-- Non-clamping input-head moves are strictly injective for every input length `n` (including
`n = 0`). -/
theorem moveInputPos_injective_of_noClamp {n : ℕ} {p₁ p₂ : Fin (n + 2)} {d : SignType}
    (h₁ : (p₁.val = 0 → d ≠ .neg) ∧ (p₁.val = n + 1 → d ≠ .pos))
    (h₂ : (p₂.val = 0 → d ≠ .neg) ∧ (p₂.val = n + 1 → d ≠ .pos))
    (heq : moveInputPos p₁ d = moveInputPos p₂ d) : p₁ = p₂ := by
  have h := congrArg (fun p => moveInputPos p (-d)) heq
  rwa [moveInputPos_neg_moveInputPos h₁, moveInputPos_neg_moveInputPos h₂] at h

/-- **Reversibility of a deterministic multi-tape Turing machine** [Bennett1973]:
every reachable step from `initCfg input` respects input-head boundaries (`NoInputClamp`), and
`tm.step` is globally injective on all live non-clamping configurations sharing the same input
word (every non-initial configuration has at most one live non-clamping predecessor). -/
@[expose] def IsReversible (tm : MultiTapeTM k Symbol State) : Prop :=
  (∀ (input : List Symbol) (t : ℕ), tm.NoInputClamp (tm.runFrom (tm.initCfg input) t)) ∧
  (∀ {input : List Symbol} {c₁ c₂ : Cfg k Symbol State input},
    ¬c₁.Halted → ¬c₂.Halted → tm.NoInputClamp c₁ → tm.NoInputClamp c₂ →
      tm.step c₁ = tm.step c₂ → c₁ = c₂)

private theorem option_toList_eq_of_isSome_eq {α : Type*} {w₁ w₂ : List α} {o₁ o₂ : Option α}
    (happend : w₁ ++ o₁.toList = w₂ ++ o₂.toList) (hshape : o₁.isSome = o₂.isSome) :
    w₁ = w₂ ∧ o₁ = o₂ := by
  have hlen : o₁.toList.length = o₂.toList.length := by
    cases o₁ <;> cases o₂ <;> simp at hshape ⊢
  obtain ⟨hw, ho⟩ := List.append_inj' happend hlen
  exact ⟨hw, by cases o₁ <;> cases o₂ <;> simp_all⟩

private theorem workTapes_eq_of_apply_eq {input : List Symbol}
    {c₁ c₂ : Cfg k Symbol State input} {a₁ a₂ : Action k Symbol State}
    (hstep : a₁.apply c₁ = a₂.apply c₂) (hwp : c₁.workTapePos = c₂.workTapePos)
    (hwsym : c₁.workTapeSymbols = c₂.workTapeSymbols) :
    c₁.workTapes = c₂.workTapes := by
  funext i z
  by_cases hz : z = c₁.workTapePos i
  · rw [hz]
    simpa only [Cfg.workTapeSymbols, ← hwp] using congrFun hwsym i
  · have h := congrFun (congrFun (congrArg Cfg.workTapes hstep) i) z
    rw [Action.apply_workTapes_eq_ite, Action.apply_workTapes_eq_ite, ← hwp] at h
    simpa only [hz, ↓reduceIte] using h

/-- **Local finite-table criterion for global reversibility**: if every reachable step satisfies
`NoInputClamp`, and whenever two transitions `(q₁, inp₁, w₁) ↦ a₁` and `(q₂, inp₂, w₂) ↦ a₂` share
the same target state `a₁.state = a₂.state`:
1. either both emit or neither emits (`a₁.output.isSome = a₂.output.isSome`),
2. matching outputs determine all head moves (`a₁.inputTape = a₂.inputTape` and work head moves),
3. matching outputs, input symbol, and post-write work symbols uniquely determine `(q, w)`,
then `tm.IsReversible`. -/
theorem IsReversible.of_local {tm : MultiTapeTM k Symbol State}
    (hclamp : ∀ (input : List Symbol) (t : ℕ), tm.NoInputClamp (tm.runFrom (tm.initCfg input) t))
    (hout_shape : ∀ q₁ q₂ inp₁ inp₂ w₁ w₂,
      (tm.tr q₁ inp₁ w₁).state = (tm.tr q₂ inp₂ w₂).state →
      (tm.tr q₁ inp₁ w₁).output.isSome = (tm.tr q₂ inp₂ w₂).output.isSome)
    (hmoves : ∀ q₁ q₂ inp₁ inp₂ w₁ w₂,
      (tm.tr q₁ inp₁ w₁).state = (tm.tr q₂ inp₂ w₂).state →
      (tm.tr q₁ inp₁ w₁).output = (tm.tr q₂ inp₂ w₂).output →
      (tm.tr q₁ inp₁ w₁).inputTape = (tm.tr q₂ inp₂ w₂).inputTape ∧
        ∀ i, ((tm.tr q₁ inp₁ w₁).workTapes i).2 = ((tm.tr q₂ inp₂ w₂).workTapes i).2)
    (hlocal : ∀ q₁ q₂ inp w₁ w₂,
      (tm.tr q₁ inp w₁).state = (tm.tr q₂ inp w₂).state →
      (tm.tr q₁ inp w₁).output = (tm.tr q₂ inp w₂).output →
      (∀ i, ((tm.tr q₁ inp w₁).workTapes i).1.getD (w₁ i) =
        ((tm.tr q₂ inp w₂).workTapes i).1.getD (w₂ i)) →
      q₁ = q₂ ∧ w₁ = w₂) :
    tm.IsReversible := by
  refine ⟨hclamp, fun {input c₁ c₂} hlive₁ hlive₂ hnc₁ hnc₂ hstep => ?_⟩
  obtain ⟨q₁, hq₁⟩ := Option.ne_none_iff_exists'.mp hlive₁
  obtain ⟨q₂, hq₂⟩ := Option.ne_none_iff_exists'.mp hlive₂
  rw [step_of_state hq₁, step_of_state hq₂] at hstep
  let a₁ := tm.tr q₁ c₁.inputSymbol c₁.workTapeSymbols
  let a₂ := tm.tr q₂ c₂.inputSymbol c₂.workTapeSymbols
  have hst : a₁.state = a₂.state := congrArg Cfg.state hstep
  have ⟨hc_out, ha_out⟩ :=
    option_toList_eq_of_isSome_eq (congrArg Cfg.output hstep) (hout_shape _ _ _ _ _ _ hst)
  have ⟨hin_mv, hwk_mv⟩ := hmoves _ _ _ _ _ _ hst ha_out
  have hin_pos : c₁.inputPos = c₂.inputPos := by
    have heq : moveInputPos c₁.inputPos a₁.inputTape = moveInputPos c₂.inputPos a₁.inputTape := by
      have h : moveInputPos c₁.inputPos a₁.inputTape = moveInputPos c₂.inputPos a₂.inputTape :=
        congrArg Cfg.inputPos hstep
      rwa [← hin_mv] at h
    exact moveInputPos_injective_of_noClamp
      (by simpa only [NoInputClamp, hq₁] using hnc₁)
      (by rw [hin_mv]; simpa only [NoInputClamp, hq₂] using hnc₂) heq
  have hin_sym : c₁.inputSymbol = c₂.inputSymbol := by
    rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt, hin_pos]
  have hwk_pos : c₁.workTapePos = c₂.workTapePos := funext fun i => by
    have h : c₁.workTapePos i + (a₁.workTapes i).2 = c₂.workTapePos i + (a₂.workTapes i).2 :=
      congrFun (congrArg Cfg.workTapePos hstep) i
    rw [← hwk_mv i] at h
    exact add_right_cancel h
  have hpost_sym : ∀ i, (a₁.workTapes i).1.getD (c₁.workTapeSymbols i) =
      (a₂.workTapes i).1.getD (c₂.workTapeSymbols i) := fun i => by
    have h := congrFun (congrFun (congrArg Cfg.workTapes hstep) i) (c₁.workTapePos i)
    rw [Action.apply_workTapes_eq_ite, Action.apply_workTapes_eq_ite, hwk_pos] at h
    simpa only [↓reduceIte, Cfg.workTapeSymbols, hwk_pos] using h
  have htr_eq : a₁ = tm.tr q₁ c₂.inputSymbol c₁.workTapeSymbols :=
    congrArg (fun x => tm.tr q₁ x c₁.workTapeSymbols) hin_sym
  have ⟨hq_eq, hw_sym⟩ := hlocal q₁ q₂ c₂.inputSymbol c₁.workTapeSymbols c₂.workTapeSymbols
    (htr_eq ▸ hst) (htr_eq ▸ ha_out) (fun i => htr_eq ▸ hpost_sym i)
  exact Cfg.ext (by rw [hq₁, hq₂, hq_eq]) hin_pos
    (workTapes_eq_of_apply_eq hstep hwk_pos hw_sym) hwk_pos hc_out

/-- Witness-based variant of `IsReversible.of_local`: if target state determines output-emission
shape (`hout_shape`), determines all head moves via `targetMoves`, and target `(state, output)`
together with the input symbol and post-write work symbols invertibly determine `(q, w)` via
`targetPre`, then `tm.IsReversible`. -/
theorem IsReversible.of_local_witness {tm : MultiTapeTM k Symbol State}
    (hclamp : ∀ (input : List Symbol) (t : ℕ), tm.NoInputClamp (tm.runFrom (tm.initCfg input) t))
    (hout_shape : ∀ q₁ q₂ inp₁ inp₂ w₁ w₂,
      (tm.tr q₁ inp₁ w₁).state = (tm.tr q₂ inp₂ w₂).state →
      (tm.tr q₁ inp₁ w₁).output.isSome = (tm.tr q₂ inp₂ w₂).output.isSome)
    (targetMoves : Option State → SignType × (Fin k → SignType))
    (hmoves : ∀ q inp w,
      ((tm.tr q inp w).inputTape, fun i => ((tm.tr q inp w).workTapes i).2) =
        targetMoves (tm.tr q inp w).state)
    (targetPre : Option State → Option Symbol → Option Symbol → (Fin k → Option Symbol) →
      State × (Fin k → Option Symbol))
    (hpre : ∀ q inp w,
      targetPre (tm.tr q inp w).state (tm.tr q inp w).output inp
        (fun i => ((tm.tr q inp w).workTapes i).1.getD (w i)) = (q, w)) :
    tm.IsReversible := by
  refine IsReversible.of_local hclamp hout_shape ?_ ?_
  · intro q₁ q₂ inp₁ inp₂ w₁ w₂ hst _
    have heq := (hmoves q₁ inp₁ w₁).trans (hst ▸ (hmoves q₂ inp₂ w₂).symm)
    exact ⟨congrArg Prod.fst heq, fun i => congrFun (congrArg Prod.snd heq) i⟩
  · intro q₁ q₂ inp w₁ w₂ hst hout hpost
    have h1 := hpre q₁ inp w₁
    rw [hst, hout, funext hpost] at h1
    exact Prod.mk.inj (h1.symm.trans (hpre q₂ inp w₂))

end Turing.MultiTapeTM
