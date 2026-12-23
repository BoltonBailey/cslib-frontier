/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.ConfigEncoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Registers
import Mathlib.Tactic.LinearCombination

/-!
# A bit-local window machine for a deterministic space-bounded machine

A deterministic `k`-work-tape Turing machine running in work space `S` on a read-only input `w` is
simulated by a bit-local transition rule `localNext tm w` on `ConfigEncoding.Fields k b bq bin`.
Each work tape is stored in a circular window of `2 ^ b` two-bit cells addressed by a `b`-bit head
pointer. Whenever the left and right ternary stack codes stay below `3 ^ l` and `3 ^ r` with
`l + 1 + (r + 1) + 1 = 2 ^ b`, moving the pointer modulo `2 ^ b` reproduces the normalized tape
step of `Turing.MultiTapeNTM.ConfigurationGraph.tapeStep`.

To provide a single canonical absorbing accepting configuration using only local rewrites, the step
uses a three-mode state machine:

* mode `0` runs the machine, entering mode `1` upon halting with output tag `1` and self-looping on
  non-accepting halts or malformed codes;
* mode `1` erases all `k` windows cell by cell across `2 ^ b` steps, resetting all control fields
  and entering mode `2` on the final step;
* mode `2` (and `3`) self-loops, making `acceptFields` the unique canonical absorbing accepting
  configuration.

Choosing `windowBits S := Nat.size (8 * S + 5)`,
`stateBits State := Nat.size (card (Option State))`, and
`inputPosBits w.length := Nat.size (w.length + 1)` yields a total bit width
`configBits k State w.length S = O(S + log₂(|w| + 2))` (`configBits_le`), and entry
`(start, accept)` of the `2 ^ m`-th power of the `{0, 1}` transition matrix is `1` if and only if
the machine accepts `w` (`stepMatrix_pow_apply_eq_one_iff_accepts_of_runsInSpace`,
`stepMatrix_pow_apply_eq_one_iff_accepts_fin_of_runsInSpace`).

Because every transition is given by `ConfigEncoding.bitStep (localNext tm w)`, its multilinear
extension factors via `ConfigEncoding.eval_matrixExtension_bitStep` and
`ConfigEncoding.eval_multilinearExtension_bitStepFin`. This supplies the bit-local configuration
matrix for the bounded-space interactive proof of
[Goldwasser, Kalai and Rothblum][GoldwasserKalaiRothblum2015].

## Main definitions

* `Cslib.Interactive.GKR.ConfigMachine.ptrMove`, `Cslib.Interactive.GKR.ConfigMachine.runStep`,
  `Cslib.Interactive.GKR.ConfigMachine.localNext`: the bit-local transition function of a
  deterministic multi-tape machine with an erasing phase to a unique absorbing accept state.
* `Cslib.Interactive.GKR.ConfigMachine.startFields`,
  `Cslib.Interactive.GKR.ConfigMachine.acceptFields`: the start and accepting configurations.
* `Cslib.Interactive.GKR.ConfigMachine.windowBits`,
  `Cslib.Interactive.GKR.ConfigMachine.stateBits`,
  `Cslib.Interactive.GKR.ConfigMachine.inputPosBits`,
  `Cslib.Interactive.GKR.ConfigMachine.configBits`: bit widths accommodating work space `S` and
  input length `n`.

## Main results

* `Cslib.Interactive.GKR.ConfigMachine.configBits_le`: the configuration width is
  `O(S + log₂(n + 2))` for fixed `k` and `State`.
* `Cslib.Interactive.GKR.ConfigMachine.stepMatrix_pow_apply_eq_one_iff_accepts`: acceptance as an
  entry of the `2 ^ m`-th power of the transition matrix under stack bounds.
* `Cslib.Interactive.GKR.ConfigMachine.stepMatrix_pow_apply_eq_one_iff_accepts_of_runsInSpace`,
  `Cslib.Interactive.GKR.ConfigMachine.stepMatrix_pow_apply_eq_one_iff_accepts_fin_of_runsInSpace`:
  the `RunsInSpace w S` corollaries on `Slot → Bool` and flat `BitString (configBits ...)`.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015]
-/

@[expose] public section

open Turing Turing.MultiTapeNTM.ConfigurationGraph
open scoped Fin.NatCast Fin.CommRing

namespace Cslib.Interactive.GKR.ConfigMachine

/-! ### Circular windows -/

section Window

variable {n : ℕ} [NeZero n]

/-- The ternary code of the `m` cells below the pointer `p` of a circular window, nearest cell
first. -/
private def leftCode (m : ℕ) (c : Fin n → ℕ) (p : Fin n) : ℕ :=
  ∑ j ∈ Finset.range m, c (p - ((j + 1 : ℕ) : Fin n)) * 3 ^ j

/-- The ternary code of the `m` cells above the pointer `p` of a circular window, nearest cell
first. -/
private abbrev rightCode (m : ℕ) (c : Fin n → ℕ) (p : Fin n) : ℕ :=
  leftCode m (fun x => c (-x)) (-p)

omit [NeZero n] in
private theorem update_neg (c : Fin n → ℕ) (p : Fin n) (h : ℕ) :
    (fun x => Function.update c p h (-x)) = Function.update (fun x => c (-x)) (-p) h := by
  funext x
  simp [Function.update, neg_eq_iff_eq_neg]

private theorem sub_natCast_ne {x : ℕ} (h0 : 0 < x) (hx : x < n) (p : Fin n) :
    p - (x : Fin n) ≠ p := fun h =>
  absurd (Nat.le_of_dvd h0 (Fin.natCast_eq_zero.mp (by linear_combination -h))) (by omega)

/-- The code below splits off its nearest cell. -/
private theorem leftCode_succ (m : ℕ) (c : Fin n → ℕ) (p : Fin n) :
    leftCode (m + 1) c p = c (p - 1) + 3 * leftCode m c (p - 1) := by
  rw [leftCode, Finset.sum_range_succ', leftCode, Finset.mul_sum, add_comm]
  refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun j _ => ?_)
  rw [show p - ((j + 1 + 1 : ℕ) : Fin n) = p - 1 - ((j + 1 : ℕ) : Fin n) by
    rw [Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub, sub_right_comm], pow_succ]
  ring

/-- The code below does not see a cell it does not reach. -/
private theorem leftCode_update_of_ne {m : ℕ} {c : Fin n → ℕ} {p q : Fin n} (h : ℕ)
    (hne : ∀ j < m, p - ((j + 1 : ℕ) : Fin n) ≠ q) :
    leftCode m (Function.update c q h) p = leftCode m c p :=
  Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (hne j (Finset.mem_range.mp hj))]

/-- A code below `3 ^ m` has a blank cell at distance `m + 1`. -/
private theorem leftCode_top_eq_zero {m : ℕ} {c : Fin n → ℕ} {p : Fin n}
    (h : leftCode (m + 1) c p < 3 ^ m) :
    c (p - ((m + 1 : ℕ) : Fin n)) = 0 ∧ leftCode (m + 1) c p = leftCode m c p := by
  rw [leftCode, Finset.sum_range_succ] at h ⊢
  have hz : c (p - ((m + 1 : ℕ) : Fin n)) = 0 :=
    Nat.lt_one_iff.mp (Nat.lt_of_mul_lt_mul_right (a := 3 ^ m) (by omega))
  exact ⟨hz, by rw [hz, zero_mul, add_zero, leftCode]⟩

/-- **Moving the pointer down** in a window whose `l + 1` cells below and `r + 1` cells above the
pointer are all its other cells: when the farthest cell above is blank, the cell below becomes the
head, the written cell is pushed onto the code above, and the code below loses its nearest cell. -/
private theorem window_moveDown {l r : ℕ} (hn : l + 1 + (r + 1) + 1 = n) {c : Fin n → ℕ}
    (hd : ∀ x, c x < 3) (p : Fin n) (h : ℕ) (hr : rightCode (r + 1) c p < 3 ^ r) :
    Function.update c p h (p - 1) = leftCode (l + 1) c p % 3 ∧
      leftCode (l + 1) (Function.update c p h) (p - 1) = leftCode (l + 1) c p / 3 ∧
      rightCode (r + 1) (Function.update c p h) (p - 1) = h + 3 * rightCode (r + 1) c p := by
  obtain ⟨hz, hr'⟩ := leftCode_top_eq_zero hr
  have hsub (j : ℕ) : p - 1 - ((j + 1 : ℕ) : Fin n) = p - ((j + 2 : ℕ) : Fin n) := by
    push_cast
    ring
  have hzl : p - 1 - ((l + 1 : ℕ) : Fin n) = -(-p - ((r + 1 : ℕ) : Fin n)) := by
    have h0 : ((l + 1 + (r + 1) + 1 : ℕ) : Fin n) = 0 := hn ▸ Fin.natCast_self n
    push_cast at h0 ⊢
    linear_combination -h0
  have hd1 := hd (p - 1)
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by simpa using sub_natCast_ne one_pos (by omega) p), leftCode_succ]
    omega
  · rw [leftCode_succ l c p, leftCode, Finset.sum_range_succ,
      Function.update_of_ne (hsub l ▸ sub_natCast_ne (by omega) (by omega) p), hzl, hz, zero_mul,
      add_zero, ← leftCode,
      leftCode_update_of_ne h fun j hj => hsub j ▸ sub_natCast_ne (by omega) (by omega) p]
    omega
  · rw [rightCode, update_neg, show -(p - 1) = -p + 1 by ring, leftCode_succ,
      add_sub_cancel_right, Function.update_self,
      leftCode_update_of_ne h fun j hj => sub_natCast_ne (by omega) (by omega) (-p), ← hr']

/-- **Moving the pointer up**, the mirror image of `window_moveDown`: the farthest cell below must
be blank. -/
private theorem window_moveUp {l r : ℕ} (hn : l + 1 + (r + 1) + 1 = n) {c : Fin n → ℕ}
    (hd : ∀ x, c x < 3) (p : Fin n) (h : ℕ) (hl : leftCode (l + 1) c p < 3 ^ l) :
    Function.update c p h (p + 1) = rightCode (r + 1) c p % 3 ∧
      leftCode (l + 1) (Function.update c p h) (p + 1) = h + 3 * leftCode (l + 1) c p ∧
      rightCode (r + 1) (Function.update c p h) (p + 1) = rightCode (r + 1) c p / 3 := by
  have ⟨h₁, h₂, h₃⟩ := window_moveDown (l := r) (r := l) (by omega) (fun x => hd (-x)) (-p) h
    (by simpa [rightCode] using hl)
  simp only [show -p - 1 = -(p + 1) by ring, ← update_neg, rightCode, neg_neg] at h₁ h₂ h₃
  exact ⟨h₁, h₃, h₂⟩

/-- **Keeping the pointer**: only the head changes. -/
private theorem window_stay {l r : ℕ} (hn : l + r + 1 = n) (c : Fin n → ℕ) (p : Fin n) (h : ℕ) :
    Function.update c p h p = h ∧ leftCode l (Function.update c p h) p = leftCode l c p ∧
      rightCode r (Function.update c p h) p = rightCode r c p :=
  ⟨Function.update_self ..,
    leftCode_update_of_ne h fun j hj => sub_natCast_ne (by omega) (by omega) p,
    (congrArg (leftCode r · (-p)) (update_neg c p h)).trans
      (leftCode_update_of_ne h fun j hj => sub_natCast_ne (by omega) (by omega) (-p))⟩

end Window

/-! ### The local step of a machine -/

section Machine

open ConfigEncoding

variable {k b bq bin : ℕ} {State : Type} [Fintype State] (tm : MultiTapeTM k Bool State)
  (w : List Bool)

/-- A head move as an offset of the head pointer. -/
def ptrMove : SignType → Fin (2 ^ b)
  | .neg => -1
  | .zero => 0
  | .pos => 1

/-- One step of the machine from the control state `q` and the head symbols `s`: the action of
the machine rewrites the control fields and the cells under the head pointers. -/
noncomputable def runStep (q : State) (s : Fin k → Option Bool) (c : Ctrl k b bq bin)
    (h : Heads k) : Ctrl k b bq bin × Heads k :=
  let a := tm.tr q (inputAt w c.pos.val) s
  ({ c with
      state := (stateCode a.state : ℕ)
      out := (outputStep c.out.val a.output : ℕ)
      pos := (inputMove w.length c.pos.val a.inputTape : ℕ)
      ptr := fun t => c.ptr t + ptrMove (a.workTapes t).2 },
    fun t => (((a.workTapes t).1.elim (h t).val symbolCode : ℕ) : Fin (2 ^ 2)))

/-- The control fields of the accepting configuration. -/
def acceptCtrl : Ctrl k b bq bin := ⟨2, 0, 0, 0, 0, fun _ => 0⟩

open Classical in
/-- **The local step.** In mode `0` the machine runs: a halted configuration with output tag `1`
enters mode `1`, any other halted configuration and any configuration with an invalid code stays,
and a running configuration takes the step of the machine. In mode `1` the windows are erased
cell by cell, and after `2 ^ b` cells all control fields are reset and the mode becomes `2`.
Any other mode stays. -/
noncomputable def localNext (L : Ctrl k b bq bin × Heads k) : Ctrl k b bq bin × Heads k :=
  if L.1.mode.val = 0 then
    if L.1.state.val = stateCode (none : Option State) then
      if L.1.out.val = 1 then ({ L.1 with mode := 1 }, L.2) else L
    else if hq : ∃ qs : State × (Fin k → Option Bool),
        stateCode (some qs.1) = L.1.state.val ∧ ∀ t, symbolCode (qs.2 t) = (L.2 t).val then
      runStep tm w hq.choose.1 hq.choose.2 L.1 L.2
    else L
  else if L.1.mode.val = 1 then
    (if L.1.cnt.val + 1 = 2 ^ b then acceptCtrl
      else { L.1 with cnt := L.1.cnt + 1, ptr := fun t => L.1.ptr t + 1 }, fun _ => 0)
  else L

variable {tm w}

/-- A running configuration with valid codes takes the step of the machine. -/
theorem localNext_run {L : Ctrl k b bq bin × Heads k} {q : State} {s : Fin k → Option Bool}
    (hmode : L.1.mode.val = 0) (hstate : stateCode (some q) = L.1.state.val)
    (hs : ∀ t, symbolCode (s t) = (L.2 t).val) : localNext tm w L = runStep tm w q s L.1 L.2 := by
  have hne : L.1.state.val ≠ stateCode (none : Option State) := fun h =>
    Option.some_ne_none q (stateCode_injective (hstate.trans h))
  have hq : ∃ qs : State × (Fin k → Option Bool),
      stateCode (some qs.1) = L.1.state.val ∧ ∀ t, symbolCode (qs.2 t) = (L.2 t).val :=
    ⟨(q, s), hstate, hs⟩
  have hc : hq.choose = (q, s) := Prod.ext
    (Option.some.inj (stateCode_injective (hq.choose_spec.1.trans hstate.symm)))
    (funext fun t => symbolCode_injective ((hq.choose_spec.2 t).trans (hs t).symm))
  simp only [localNext, hmode, ↓reduceIte, hne, hq, ↓reduceDIte, hc]

/-- The fields of a configuration represent a register tuple of the machine: the machine runs,
the counter is zero, the scalar registers are the control fields, and on every tape the head
register is the cell under the pointer and the two stack registers are the codes of the `l + 1`
cells below and the `r + 1` cells above the pointer. -/
private structure Rep (l r : ℕ) (F : Fields k b bq bin) (ρ : Register k → ℕ) : Prop where
  mode : F.ctrl.mode.val = 0
  cnt : F.ctrl.cnt.val = 0
  control : ρ .control = F.ctrl.state.val
  output : ρ .output = F.ctrl.out.val
  inputPos : ρ .inputPos = F.ctrl.pos.val
  digit : ∀ t x, (F.cell t x).val < 3
  head : ∀ t, ρ (.head t) = (F.cell t (F.ctrl.ptr t)).val
  left : ∀ t, ρ (.left t) = leftCode (l + 1) (fun x => (F.cell t x).val) (F.ctrl.ptr t)
  right : ∀ t, ρ (.right t) = rightCode (r + 1) (fun x => (F.cell t x).val) (F.ctrl.ptr t)

/-- One tape of the window machine follows the arithmetic tape step on its three registers, as
long as both stack codes leave the farthest cell of their side blank. -/
private theorem tapeStep_window {l r : ℕ} (hwin : l + 1 + (r + 1) + 1 = 2 ^ b)
    (cell : Fin (2 ^ b) → Fin (2 ^ 2)) (hd : ∀ x, (cell x).val < 3) (p : Fin (2 ^ b))
    (a : Option (Option Bool) × SignType)
    (hl : leftCode (l + 1) (fun x => (cell x).val) p < 3 ^ l)
    (hr : rightCode (r + 1) (fun x => (cell x).val) p < 3 ^ r) :
    let cell' : Fin (2 ^ b) → Fin (2 ^ 2) :=
      fun x => if x = p then ((a.1.elim (cell p).val symbolCode : ℕ) : Fin (2 ^ 2)) else cell x
    (∀ x, (cell' x).val < 3) ∧
      tapeStep a ((cell p).val, leftCode (l + 1) (fun x => (cell x).val) p,
        rightCode (r + 1) (fun x => (cell x).val) p) =
      ((cell' (p + ptrMove a.2)).val,
        leftCode (l + 1) (fun x => (cell' x).val) (p + ptrMove a.2),
        rightCode (r + 1) (fun x => (cell' x).val) (p + ptrMove a.2)) := by
  obtain ⟨wr, d⟩ := a
  set hv : ℕ := wr.elim (cell p).val symbolCode
  have hv3 : hv < 3 := by cases wr <;> simp [hv, hd, symbolCode_lt]
  have hhv : ((hv : ℕ) : Fin (2 ^ 2)).val = hv := Nat.mod_eq_of_lt (by omega)
  have hcell (x : Fin (2 ^ b)) :
      (if x = p then ((hv : ℕ) : Fin (2 ^ 2)) else cell x).val =
        Function.update (fun x => (cell x).val) p hv x := by
    by_cases hx : x = p <;> simp [hx, hhv]
  refine ⟨fun x => hcell x ▸ by by_cases hx : x = p <;> simp [Function.update, hx, hv3, hd], ?_⟩
  simp only [hcell]
  symm
  cases d with
  | neg_one => simpa [ptrMove, ← sub_eq_add_neg, tapeStep] using window_moveDown hwin hd p hv hr
  | zero =>
    simpa [ptrMove, tapeStep, hv] using window_stay (by omega) (fun x => (cell x).val) p hv
  | one => simpa [ptrMove, tapeStep] using window_moveUp hwin hd p hv hl

/-- Output-tag updates preserve any strict upper bound `B ≥ 3`. -/
theorem outputStep_lt {B o : ℕ} (hB : 3 ≤ B) (ho : o < B) (e : Option Bool) :
    outputStep o e < B := by
  rcases e with _ | e
  · exact ho
  · simp only [outputStep]
    split_ifs <;> omega

private theorem inputMove_le {n p : ℕ} (hp : p ≤ n + 1) (d : SignType) :
    inputMove n p d ≤ n + 1 := by
  cases d <;> simp only [inputMove] <;> omega

/-- **One step of the machine on a represented register tuple.** If the fields represent a
running register tuple whose stack registers leave the farthest cells blank, then the local step
represents its successor. -/
private theorem Rep.step {l r : ℕ} (hwin : l + 1 + (r + 1) + 1 = 2 ^ b)
    (hq : Fintype.card (Option State) ≤ 2 ^ bq) (hin : w.length + 2 ≤ 2 ^ bin)
    (hfit : ∀ v, Relation.ReflTransGen tm.toMultiTapeNTM.ViewStep
      (tm.toMultiTapeNTM.initView w) v →
        ∀ t, registers v (.left t) < 3 ^ l ∧ registers v (.right t) < 3 ^ r)
    {F : Fields k b bq bin} {ρ ρ' : Register k → ℕ}
    (hρ : Relation.ReflTransGen (RegisterStep tm.toMultiTapeNTM w)
      (startRegisters tm.toMultiTapeNTM) ρ)
    (hF : Rep l r F ρ) (hstep : RegisterStep tm.toMultiTapeNTM w ρ ρ')
    (hrun : ρ .control ≠ stateCode (none : Option State)) :
    Rep l r (F.next (localNext tm w)) ρ' := by
  rcases hstep with ⟨hc, -⟩ | ⟨q, s, heads, a, ha, hc, hs, hh, rfl⟩
  · exact absurd hc hrun
  obtain ⟨v, hv, rfl⟩ := (reflTransGen_registerStep_iff ρ).mp hρ
  have hpos : registers v .inputPos ≤ w.length + 1 :=
    Nat.lt_succ_iff.mp (congrArg List.length (input_of_reachable hv) ▸ v.inputPos.isLt)
  have hnext : localNext tm w F.view = runStep tm w q heads F.ctrl F.heads :=
    localNext_run hF.mode (hc.symm.trans hF.control) fun t => (hh t).symm.trans (hF.head t)
  have ha' : tm.tr q (inputAt w F.ctrl.pos.val) heads = a :=
    MultiTapeTM.tr_iff.mp (by rwa [← hF.inputPos, hs])
  have htape (t : Fin k) := tapeStep_window hwin (F.cell t) (hF.digit t) (F.ctrl.ptr t)
    (a.workTapes t) (hF.left t ▸ (hfit v hv t).1) (hF.right t ▸ (hfit v hv t).2)
  simp only [Fields.next, hnext, runStep, ha']
  refine ⟨hF.mode, hF.cnt,
    by simp [nextRegisters, Nat.mod_eq_of_lt ((stateCode_lt _).trans_le hq)],
    by simp [nextRegisters, ← hF.output, registers,
      Nat.mod_eq_of_lt ((outputStep_lt le_rfl (outputCode_lt v.output) a.output).trans
        (by decide : 3 < 4))],
    by simp [nextRegisters, ← hF.inputPos,
      Nat.mod_eq_of_lt ((inputMove_le hpos a.inputTape).trans_lt
        (by omega : w.length + 1 < 2 ^ bin))],
    fun t => (htape t).1, fun t => ?_, fun t => ?_, fun t => ?_⟩
  all_goals simp only [nextRegisters, hF.head t, hF.left t, hF.right t, (htape t).2, Fields.heads]

variable (tm) in
/-- The start configuration: the machine runs in its initial state with the input head on the
first cell and blank windows. -/
noncomputable def startFields : Fields k b bq bin :=
  ⟨⟨0, (stateCode (some tm.q₀) : ℕ), 0, ((1 : ℕ) : Fin (2 ^ bin)), 0, fun _ => 0⟩, fun _ _ => 0⟩

/-- The accepting configuration: mode `2` with every other field zero. -/
def acceptFields : Fields k b bq bin := ⟨acceptCtrl, fun _ _ => 0⟩

private theorem rep_startFields (hq : Fintype.card (Option State) ≤ 2 ^ bq)
    (hin : w.length + 2 ≤ 2 ^ bin) (l r : ℕ) :
    Rep l r (startFields tm : Fields k b bq bin) (startRegisters tm.toMultiTapeNTM) := by
  rw [← registers_initView (ntm := tm.toMultiTapeNTM) w]
  constructor <;>
    simp [startFields, registers, MultiTapeNTM.initView, FiniteCfg.init, outputCode,
      OutputSummary.ofList, OutputSummary.equivFin, Cslib.Turing.BiTape.nil, symbolCode, leftCode,
      Nat.mod_eq_of_lt ((stateCode_lt _).trans_le hq), Nat.mod_eq_of_lt (by omega : 1 < 2 ^ bin)]

/-- The erasing phase after `j` cells: the `j` cells below every head pointer are blank. -/
private def Cleaning (j : ℕ) (G : Fields k b bq bin) : Prop :=
  G.ctrl.mode.val = 1 ∧ G.ctrl.cnt.val = j ∧
    ∀ t, ∀ i < j, G.cell t (G.ctrl.ptr t - ((i + 1 : ℕ) : Fin (2 ^ b))) = 0

private theorem Cleaning.step {j : ℕ} {G : Fields k b bq bin} (hG : Cleaning j G)
    (hj : j + 1 < 2 ^ b) :
    Cleaning (j + 1) (G.next (localNext tm w)) := by
  obtain ⟨hmode, hcnt, hcell⟩ := hG
  have hne : G.ctrl.cnt.val + 1 ≠ 2 ^ b := by omega
  simp only [Cleaning, Fields.next, localNext, Fields.view, hmode, one_ne_zero, ↓reduceIte, hne]
  refine ⟨trivial,
    by rw [show G.ctrl.cnt + 1 = ((G.ctrl.cnt.val + 1 : ℕ) : Fin (2 ^ b)) by simp, Fin.val_natCast,
      Nat.mod_eq_of_lt (by omega), hcnt],
    fun t i hi => ?_⟩
  split_ifs with hx
  · rfl
  · cases i with
    | zero => exact absurd (by simp) hx
    | succ i =>
      rw [Nat.cast_succ, sub_add_eq_sub_sub, sub_right_comm, add_sub_cancel_right]
      exact hcell t i (by omega)

private theorem Cleaning.finish {G : Fields k b bq bin} (hG : Cleaning (2 ^ b - 1) G) :
    G.next (localNext tm w) = acceptFields := by
  obtain ⟨hmode, hcnt, hcell⟩ := hG
  have heq : G.ctrl.cnt.val + 1 = 2 ^ b := by omega
  simp only [Fields.next, localNext, Fields.view, hmode, one_ne_zero, ↓reduceIte, heq,
    acceptFields, Fields.mk.injEq, true_and]
  funext t x
  split_ifs with hx
  · rfl
  · set d := G.ctrl.ptr t - x
    have hd : 0 < d.val := Nat.pos_of_ne_zero fun h0 =>
      hx (sub_eq_zero.mp (Fin.ext h0)).symm
    simpa [Nat.sub_add_cancel hd, d] using hcell t (d.val - 1) (by omega)

/-- From the start of the erasing phase the accepting configuration is reached after `2 ^ b`
steps. -/
private theorem iterate_next_of_cleaning {G : Fields k b bq bin} (hG : Cleaning 0 G) :
    (Fields.next (localNext tm w))^[2 ^ b] G = acceptFields := by
  have h : ∀ j ≤ 2 ^ b - 1, Cleaning j ((Fields.next (localNext tm w))^[j] G) := by
    intro j
    induction j with
    | zero => exact fun _ => hG
    | succ j ih => exact fun hj => Function.iterate_succ_apply' .. ▸ (ih (by omega)).step (by omega)
  rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := b)), Function.iterate_succ_apply']
  exact (h _ le_rfl).finish

/-- A represented accepting register tuple starts the erasing phase. -/
private theorem Rep.cleaning {l r : ℕ} {F : Fields k b bq bin} {ρ : Register k → ℕ}
    (hF : Rep l r F ρ)
    (hc : ρ .control = stateCode (none : Option State)) (ho : ρ .output = 1) :
    Cleaning 0 (F.next (localNext tm w)) := by
  simp only [Cleaning, Fields.next, localNext, Fields.view, hF.mode, ← hF.control, hc, ← hF.output,
    ho, ↓reduceIte]
  exact ⟨rfl, hF.cnt, fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩

/-- A represented halted register tuple that does not accept stays. -/
private theorem Rep.next_of_halted {l r : ℕ} {F : Fields k b bq bin} {ρ : Register k → ℕ}
    (hF : Rep l r F ρ) (hc : ρ .control = stateCode (none : Option State)) (ho : ρ .output ≠ 1) :
    F.next (localNext tm w) = F :=
  Fields.next_of_view_eq (by
    simp only [localNext, Fields.view, hF.mode, ← hF.control, hc, ← hF.output, ho, ↓reduceIte])

/-- Every reachable register tuple is represented after some number of local steps, when the
stack registers of reachable views leave the farthest cells blank. -/
private theorem exists_rep_of_reachable {l r : ℕ} (hwin : l + 1 + (r + 1) + 1 = 2 ^ b)
    (hq : Fintype.card (Option State) ≤ 2 ^ bq) (hin : w.length + 2 ≤ 2 ^ bin)
    (hfit : ∀ v, Relation.ReflTransGen tm.toMultiTapeNTM.ViewStep
      (tm.toMultiTapeNTM.initView w) v →
        ∀ t, registers v (.left t) < 3 ^ l ∧ registers v (.right t) < 3 ^ r)
    {ρ : Register k → ℕ} (hρ : Relation.ReflTransGen (RegisterStep tm.toMultiTapeNTM w)
      (startRegisters tm.toMultiTapeNTM) ρ) :
    ∃ n, Rep l r ((Fields.next (localNext tm w))^[n] (startFields tm : Fields k b bq bin)) ρ := by
  induction hρ with
  | refl => exact ⟨0, rep_startFields hq hin l r⟩
  | @tail ρ₁ ρ₂ hρ₁ hstep ih =>
    obtain ⟨n, hrep⟩ := ih
    by_cases hhalt : ρ₁ .control = stateCode (none : Option State)
    · rcases hstep with ⟨-, rfl⟩ | ⟨q, -, -, -, -, hc, -⟩
      · exact ⟨n, hrep⟩
      · exact absurd (stateCode_injective (hhalt.symm.trans hc)) (Option.some_ne_none q).symm
    · exact ⟨n + 1, Function.iterate_succ_apply' .. ▸
        hrep.step hwin hq hin hfit hρ₁ hstep hhalt⟩

/-- Along the local steps from the start configuration, a reachable register tuple is represented
until the machine accepts. -/
private theorem rep_or_accepts {l r : ℕ} (hwin : l + 1 + (r + 1) + 1 = 2 ^ b)
    (hq : Fintype.card (Option State) ≤ 2 ^ bq) (hin : w.length + 2 ≤ 2 ^ bin)
    (hfit : ∀ v, Relation.ReflTransGen tm.toMultiTapeNTM.ViewStep
      (tm.toMultiTapeNTM.initView w) v →
        ∀ t, registers v (.left t) < 3 ^ l ∧ registers v (.right t) < 3 ^ r) (n : ℕ) :
    (∃ ρ, Relation.ReflTransGen (RegisterStep tm.toMultiTapeNTM w)
        (startRegisters tm.toMultiTapeNTM) ρ ∧
      Rep l r ((Fields.next (localNext tm w))^[n] (startFields tm : Fields k b bq bin)) ρ) ∨
      tm.toMultiTapeNTM.Accepts w := by
  induction n with
  | zero => exact .inl ⟨_, .refl, rep_startFields hq hin l r⟩
  | succ n ih =>
    refine ih.elim (fun ⟨ρ, hρ, hrep⟩ => ?_) .inr
    rw [Function.iterate_succ_apply']
    by_cases hhalt : ρ .control = stateCode (none : Option State)
    · by_cases ho : ρ .output = 1
      · exact .inr (accepts_iff_registerStep.mpr ⟨ρ, hρ, hhalt, ho⟩)
      · exact .inl ⟨ρ, hρ, (hrep.next_of_halted hhalt ho).symm ▸ hrep⟩
    · obtain ⟨v, _, rfl⟩ := (reflTransGen_registerStep_iff ρ).mp hρ
      obtain ⟨q, hq'⟩ :=
        (Option.ne_none_iff_exists' (o := v.state)).mp fun hs => hhalt (by simp [registers, hs])
      have hstep : RegisterStep tm.toMultiTapeNTM w (registers v) _ :=
        .inr ⟨q, _, _, _, MultiTapeTM.tr_iff.mpr rfl, by simp [registers, hq'], rfl,
          fun _ => rfl, rfl⟩
      exact .inl ⟨_, hρ.tail hstep, hrep.step hwin hq hin hfit hρ hstep hhalt⟩

/-- **The accepting configuration is reached exactly when the machine accepts**, when the stack
registers of reachable views leave the farthest cells of the windows blank. -/
private theorem exists_iterate_eq_acceptFields_iff {l r : ℕ} (hwin : l + 1 + (r + 1) + 1 = 2 ^ b)
    (hq : Fintype.card (Option State) ≤ 2 ^ bq) (hin : w.length + 2 ≤ 2 ^ bin)
    (hfit : ∀ v, Relation.ReflTransGen tm.toMultiTapeNTM.ViewStep
      (tm.toMultiTapeNTM.initView w) v →
        ∀ t, registers v (.left t) < 3 ^ l ∧ registers v (.right t) < 3 ^ r) :
    (∃ n, (Fields.next (localNext tm w))^[n] (startFields tm : Fields k b bq bin) =
      acceptFields) ↔ tm.toMultiTapeNTM.Accepts w := by
  constructor
  · rintro ⟨n, hn⟩
    exact (rep_or_accepts hwin hq hin hfit n).elim
      (fun ⟨_, _, hrep⟩ => absurd (hn ▸ hrep.mode) (by simp [acceptFields, acceptCtrl])) id
  · intro hacc
    obtain ⟨ρ, hρ, hc, ho⟩ := accepts_iff_registerStep.mp hacc
    obtain ⟨n, hrep⟩ := exists_rep_of_reachable hwin hq hin hfit hρ
    exact ⟨2 ^ b + (n + 1), by
      rw [Function.iterate_add_apply, Function.iterate_succ_apply']
      exact iterate_next_of_cleaning (hrep.cleaning hc ho)⟩

/-- The accepting configuration is absorbing. -/
theorem next_acceptFields :
    (acceptFields : Fields k b bq bin).next (localNext tm w) = acceptFields :=
  Fields.next_of_view_eq (by simp [localNext, Fields.view, acceptFields, acceptCtrl])

/-- **Acceptance is an entry of a power of the transition matrix.** The transition matrix of the
local step on the bits of a configuration has entry `1` at the start and the accepting
configuration of its `2 ^ m`-th power, where `m` is the number of bits of a configuration, exactly
when the machine accepts `w`. -/
theorem stepMatrix_pow_apply_eq_one_iff_accepts {R : Type*} [Semiring R] [Nontrivial R]
    {l r : ℕ} (hwin : l + 1 + (r + 1) + 1 = 2 ^ b)
    (hq : Fintype.card (Option State) ≤ 2 ^ bq) (hin : w.length + 2 ≤ 2 ^ bin)
    (hfit : ∀ v, Relation.ReflTransGen tm.toMultiTapeNTM.ViewStep
      (tm.toMultiTapeNTM.initView w) v →
        ∀ t, registers v (.left t) < 3 ^ l ∧ registers v (.right t) < 3 ^ r) :
    (stepMatrix R (bitStep (localNext tm w)) ^ 2 ^ Fintype.card (Slot k b bq bin))
      (encode (startFields tm : Fields k b bq bin)) (encode acceptFields) = 1 ↔
      tm.toMultiTapeNTM.Accepts w := by
  rw [stepMatrix_pow_apply_eq_one_iff,
    show 2 ^ Fintype.card (Slot k b bq bin) = Fintype.card (Slot k b bq bin → Bool) by simp,
    iterate_card_eq_iff_exists (by rw [bitStep, decode_encode, next_acceptFields]),
    ← exists_iterate_eq_acceptFields_iff hwin hq hin hfit]
  exact exists_congr fun n => by rw [iterate_bitStep_encode, encode_injective.eq_iff]

/-- **Acceptance is an entry of a power of the flat bit-string transition matrix.** -/
theorem stepMatrix_pow_apply_eq_one_iff_accepts_fin {R : Type*} [Semiring R] [Nontrivial R]
    {l r : ℕ} (hwin : l + 1 + (r + 1) + 1 = 2 ^ b)
    (hq : Fintype.card (Option State) ≤ 2 ^ bq) (hin : w.length + 2 ≤ 2 ^ bin)
    (hfit : ∀ v, Relation.ReflTransGen tm.toMultiTapeNTM.ViewStep
      (tm.toMultiTapeNTM.initView w) v →
        ∀ t, registers v (.left t) < 3 ^ l ∧ registers v (.right t) < 3 ^ r) :
    (stepMatrix R (bitStepFin (localNext tm w)) ^ 2 ^ slotCount k b bq bin)
      (encodeFin (startFields tm : Fields k b bq bin)) (encodeFin acceptFields) = 1 ↔
      tm.toMultiTapeNTM.Accepts w :=
  (Iff.of_eq (congrArg (· = 1) (stepMatrix_pow_conj
      (Equiv.arrowCongr (slotEquiv k b bq bin) (.refl Bool)) (bitStep (localNext tm w))
      (2 ^ slotCount k b bq bin) (encode (startFields tm : Fields k b bq bin))
      (encode acceptFields)))).trans
    (card_slot k b bq bin ▸ stepMatrix_pow_apply_eq_one_iff_accepts hwin hq hin hfit)

end Machine

/-! ### Space-bounded parameters and `RunsInSpace` corollaries -/

section SpaceBounds

open ConfigEncoding

/-- The pointer bit-width for a circular window accommodating work space `S`:
`8 * S + 6 ≤ 2 ^ windowBits S ≤ 16 * S + 10`. -/
def windowBits (S : ℕ) : ℕ := Nat.size (8 * S + 5)

/-- The window pointer width is at least `3`, so the window holds at least `8` cells. -/
theorem three_le_windowBits (S : ℕ) : 3 ≤ windowBits S := by
  have := Nat.size_le (m := 8 * S + 5) (n := 2)
  unfold windowBits
  omega

/-- The window length `2 ^ windowBits S` is at least `8 * S + 6`. -/
theorem le_two_pow_windowBits (S : ℕ) : 8 * S + 6 ≤ 2 ^ windowBits S :=
  Nat.lt_size_self (8 * S + 5)

/-- The window length `2 ^ windowBits S` is linear in `S`: at most `16 * S + 10`. -/
theorem two_pow_windowBits_le (S : ℕ) : 2 ^ windowBits S ≤ 16 * S + 10 :=
  (Turing.MultiTapeTM.two_pow_size_le_two_mul (n := 8 * S + 5) (by omega)).trans (by omega)

/-- The number of state bits accommodating `Option State`. -/
def stateBits (State : Type) [Fintype State] : ℕ := Nat.size (Fintype.card (Option State))

/-- `stateBits State` suffices to hold every `stateCode`. -/
theorem card_le_two_pow_stateBits (State : Type) [Fintype State] :
    Fintype.card (Option State) ≤ 2 ^ stateBits State :=
  (Nat.lt_size_self _).le

/-- The number of input-head position bits accommodating inputs of length `n`. -/
def inputPosBits (n : ℕ) : ℕ := Nat.size (n + 1)

/-- `2 ^ inputPosBits n` accommodates all `n + 2` input-head positions `0, …, n + 1`. -/
theorem le_two_pow_inputPosBits (n : ℕ) : n + 2 ≤ 2 ^ inputPosBits n :=
  Nat.lt_size_self (n + 1)

/-- `2 ^ inputPosBits n` is linear in `n`: at most `2 * (n + 1)`. -/
theorem two_pow_inputPosBits_le (n : ℕ) : 2 ^ inputPosBits n ≤ 2 * (n + 1) :=
  Turing.MultiTapeTM.two_pow_size_le_two_mul (by omega)

/-- `inputPosBits n` is at most `Nat.log2 (n + 2) + 1`. -/
theorem inputPosBits_le_log2 (n : ℕ) : inputPosBits n ≤ Nat.log2 (n + 2) + 1 :=
  Nat.size_le.mpr <|
    (Nat.lt_succ_self (n + 1)).trans ((Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _))

/-- The total bit width of a configuration for `k` work tapes, state type `State`, input length
`n`, and work space `S`. -/
def configBits (k : ℕ) (State : Type) [Fintype State] (n S : ℕ) : ℕ :=
  slotCount k (windowBits S) (stateBits State) (inputPosBits n)

/-- **Linear configuration-size bound**: for fixed `k` and `State`, the bit width of a
configuration is `O(S + log₂(n + 2))`. -/
theorem configBits_le (k : ℕ) (State : Type) [Fintype State] (n S : ℕ) :
    configBits k State n S ≤
      (48 * k + 16) * S + Nat.log2 (n + 2) + stateBits State + (30 * k + 15) := by
  have hW := two_pow_windowBits_le S
  have hb : windowBits S ≤ 16 * S + 10 := Nat.lt_two_pow_self.le.trans hW
  have hbin := inputPosBits_le_log2 n
  unfold configBits slotCount
  nlinarith

private theorem space_window_params (S : ℕ) :
    let b := windowBits S
    let l := 2 ^ (b - 1) - 1
    let r := 2 ^ (b - 1) - 2
    l + 1 + (r + 1) + 1 = 2 ^ b ∧ 4 * S + 1 ≤ l ∧ 4 * S + 1 ≤ r := by
  have hb3 := three_le_windowBits S
  have hpow : 2 ^ windowBits S = 2 * 2 ^ (windowBits S - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hW := le_two_pow_windowBits S
  omega

private theorem stack_lt_of_runsInSpace {k S : ℕ} {State : Type} [Fintype State]
    {tm : MultiTapeTM k Bool State} {w : List Bool} (hs : tm.toMultiTapeNTM.RunsInSpace w S)
    {v : FiniteCfg k Bool State}
    (hv : Relation.ReflTransGen tm.toMultiTapeNTM.ViewStep (tm.toMultiTapeNTM.initView w) v)
    (t : Fin k) :
    registers v (.left t) < 3 ^ (2 ^ (windowBits S - 1) - 1) ∧
      registers v (.right t) < 3 ^ (2 ^ (windowBits S - 1) - 2) := by
  obtain ⟨_, hl, hr⟩ := space_window_params S
  have ht := MultiTapeNTM.spaceUsed_workTapes_le hs hv t
  simp only [Cslib.Turing.BiTape.spaceUsed] at ht
  refine ⟨(stackCode_lt _).trans_le (Nat.pow_le_pow_right (by omega) (by omega)),
    (stackCode_lt _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))⟩

/-- **Space-bounded acceptance on `Slot → Bool`**: if `tm` runs in work space `S` on `w`, then
entry `(start, accept)` of the `2 ^ m`-th power of its bit-local transition matrix (with
`m = configBits k State w.length S = O(S + log₂(|w| + 2))`) is `1` if and only if `tm` accepts
`w`. -/
theorem stepMatrix_pow_apply_eq_one_iff_accepts_of_runsInSpace {k S : ℕ} {State : Type}
    [Fintype State] {R : Type*} [Semiring R] [Nontrivial R]
    {tm : MultiTapeTM k Bool State} {w : List Bool} (hs : tm.toMultiTapeNTM.RunsInSpace w S) :
    (stepMatrix R (bitStep (k := k) (b := windowBits S) (bq := stateBits State)
        (bin := inputPosBits w.length) (localNext tm w)) ^
        2 ^ Fintype.card (Slot k (windowBits S) (stateBits State) (inputPosBits w.length)))
      (encode (startFields tm : Fields k (windowBits S) (stateBits State) (inputPosBits w.length)))
      (encode acceptFields) = 1 ↔ tm.toMultiTapeNTM.Accepts w :=
  stepMatrix_pow_apply_eq_one_iff_accepts (space_window_params S).1
    (card_le_two_pow_stateBits State) (le_two_pow_inputPosBits w.length)
    (fun _ hv t => stack_lt_of_runsInSpace hs hv t)

/-- **Space-bounded acceptance on flat `BitString (configBits ...)`**: the `MatrixPower`-compatible
bit-string transition matrix of width `m = configBits k State w.length S = O(S + log₂(|w| + 2))`
has entry `1` at `(start, accept)` of its `2 ^ m`-th power if and only if `tm` accepts `w`. -/
theorem stepMatrix_pow_apply_eq_one_iff_accepts_fin_of_runsInSpace {k S : ℕ} {State : Type}
    [Fintype State] {R : Type*} [Semiring R] [Nontrivial R]
    {tm : MultiTapeTM k Bool State} {w : List Bool} (hs : tm.toMultiTapeNTM.RunsInSpace w S) :
    (stepMatrix R (bitStepFin (k := k) (b := windowBits S) (bq := stateBits State)
        (bin := inputPosBits w.length) (localNext tm w)) ^
        2 ^ configBits k State w.length S)
      (encodeFin (startFields tm : Fields k (windowBits S) (stateBits State)
        (inputPosBits w.length)))
      (encodeFin acceptFields) = 1 ↔ tm.toMultiTapeNTM.Accepts w :=
  stepMatrix_pow_apply_eq_one_iff_accepts_fin (space_window_params S).1
    (card_le_two_pow_stateBits State) (le_two_pow_inputPosBits w.length)
    (fun _ hv t => stack_lt_of_runsInSpace hs hv t)

end SpaceBounds

end Cslib.Interactive.GKR.ConfigMachine
