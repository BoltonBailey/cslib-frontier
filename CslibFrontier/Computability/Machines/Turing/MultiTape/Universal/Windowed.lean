/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Machine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Space
import Mathlib.Data.List.GetD

/-!
# Windowed simulation

In `n` steps, a head reads only cells within distance `n` of where it started. The windowed
simulation exploits this to simulate `n` steps on *windows*: for every tape, the zipper of the
cells within distance `n` of its head. It cuts the windows of radius `⌈n / 2⌉` around the heads,
simulates the first `⌈n / 2⌉` steps on them recursively, pastes the result back, and does the same
for the remaining `⌊n / 2⌋` steps. A single step is `Turing.MultiTapeTM.Universal.stepWith`.

Cutting and pasting take time linear in the enclosing window, so `n` steps take time
`O(n log n)` for a fixed machine; that cost analysis is
`Turing.MultiTapeTM.Universal.computableInO_universal_nlogn`, in a separate module. This module
defines the simulation and proves that it computes the universal function.

A windowed configuration (`Turing.MultiTapeTM.Universal.Windowed.Win`) holds the state, then the
input window followed by the work windows. The `head` fields of the window zippers are not used.
Input cells are coded so that a step can be taken without the position of the input head:
`some 0` is the left end at position `0`, `some (a + 1)` the input symbol `a`, and `none` a blank
after the input.

The correctness proof follows each window against its tape cell by cell: if every window agrees
with its tape within distance `n` of the head, then `n` windowed steps take the same steps, the
windows keep agreeing with the tapes there, and the cells beyond are untouched. Pasting a window
back is exact because a list of a cut window either has exactly the cut length, in which case the
run keeps it aligned with the rest of the outer list, or ends early, in which case the outer list
has no cells beyond it either.

## Main definitions

* `Turing.MultiTapeTM.Universal.Windowed.extract`, `.restore`: cutting windows and pasting them
  back.
* `Turing.MultiTapeTM.Universal.Windowed.wstep`: one step on windows.
* `Turing.MultiTapeTM.Universal.Windowed.sim`: the recursive simulation of `n` steps.
* `Turing.MultiTapeTM.Universal.Windowed.initWin`: the windows of the initial configuration.

## Main results

* `Turing.MultiTapeTM.Universal.Windowed.sim_spec`: from the windows of any configuration that
  agree with its tapes within distance `n` of the heads, `n` windowed steps emit the symbols and
  reach the state of `n` steps, and the windows keep agreeing with the tapes.
* `Turing.MultiTapeTM.Universal.Windowed.sim_block_spec`, `.sim_block_covered`: block-level
  correctness and visited-cell space preservation (`Turing.MultiTapeTM.Universal.Tape.Covered`)
  after `paste n`.
* `Turing.MultiTapeTM.Universal.Windowed.universal_eq_sim`: the windowed simulation of `t` steps
  from the radius-`t` windows of the initial configuration computes the universal function.
* `Turing.MultiTapeTM.Universal.Windowed.length_sim`, `.length_sim_le`, `.sim_cells`,
  `.sim_state`, `.sim_output`: the number and lengths of the windows, their cells, the state and
  the emitted symbols, for the cost analysis.
-/

public section

namespace Turing.MultiTapeTM.Universal.Windowed

/-- A windowed configuration: the state, then the input window followed by the work windows. -/
structure Win where
  /-- The state of the windowed configuration, `none` once the machine has halted. -/
  state : Option ℕ
  /-- The windows of the windowed configuration: the input window followed by the work windows. -/
  tapes : List Tape

/-- The result of a windowed simulation: the updated windows and the emitted output symbols. -/
structure Sol where
  /-- The windows after the simulated steps. -/
  win : Win
  /-- The output symbols emitted during the simulated steps. -/
  out : List ℕ

/-- The cells of `t` within distance `r` of its head, as a zipper with head field `0`. -/
@[expose] def cut (r : ℕ) (t : Tape) : Tape := ⟨0, t.left.take r, t.right.take (r + 1)⟩

/-- The window `inner`, cut from `outer` with radius `r` and then run, with the cells of `outer`
beyond distance `r` of its head put back around it. -/
@[expose] def paste (r : ℕ) (outer inner : Tape) : Tape :=
  ⟨0, inner.left ++ outer.left.drop r, inner.right ++ outer.right.drop (r + 1)⟩

/-- The windows of radius `r`. -/
@[expose] def extract (r : ℕ) (w : Win) : Win := ⟨w.state, w.tapes.map (cut r)⟩

/-- The windows `inner`, extracted from `outer` with radius `r` and then run, pasted back. -/
@[expose] def restore (r : ℕ) (outer inner : Win) : Win :=
  ⟨inner.state, List.zipWith (paste r) outer.tapes inner.tapes⟩

/-- The input symbol of a coded input cell. -/
@[expose] def inSym (c : Option ℕ) : Option ℕ :=
  c.bind fun v => if v = 0 then none else some (v - 1)

/-- A stand-in for the position of the input head on a coded input cell: `0` at the left end and
`1` elsewhere. `Turing.MultiTapeTM.Universal.moveInput` distinguishes only these cases. -/
@[expose] def inPos (c : Option ℕ) : ℕ := if c = some 0 then 0 else 1

/-- The input window, moved as the input head moved from `p` to `p'`. -/
@[expose] def moveIn (t : Tape) (p p' : ℕ) : Tape :=
  if p' = p + 1 then t.move .pos else if p' + 1 = p then t.move .neg else t

/-- One step on a windowed configuration, and the symbol it emits. -/
@[expose] def wstep (d : Desc) (w : Win) : Win × Option ℕ :=
  match w.tapes with
  | [] => (w, none)
  | i :: ts =>
    (⟨(stepWith d ⟨w.state, inPos i.read, ts⟩ (inSym i.read)).1.state,
      moveIn i (inPos i.read) (stepWith d ⟨w.state, inPos i.read, ts⟩ (inSym i.read)).1.inputPos ::
        (stepWith d ⟨w.state, inPos i.read, ts⟩ (inSym i.read)).1.workTapes⟩,
      (stepWith d ⟨w.state, inPos i.read, ts⟩ (inSym i.read)).2)

/-- The number of steps of the first half of a block of `n` steps. -/
@[expose] def firstHalf (n : ℕ) : ℕ := n - n / 2

/-- The windowed simulation of `n` steps, and the symbols emitted. -/
@[expose] def sim (d : Desc) : ℕ → Win → Sol
  | 0, w => ⟨w, []⟩
  | 1, w => ⟨(wstep d w).1, (wstep d w).2.toList⟩
  | n + 2, w =>
    let r₁ := sim d (firstHalf (n + 2)) (extract (firstHalf (n + 2)) w)
    let w₁ := restore (firstHalf (n + 2)) w r₁.win
    let r₂ := sim d ((n + 2) / 2) (extract ((n + 2) / 2) w₁)
    ⟨restore ((n + 2) / 2) w₁ r₂.win, r₁.out ++ r₂.out⟩
termination_by n => n
decreasing_by all_goals first | omega | (simp only [firstHalf]; omega)

/-- The windows of the initial configuration on the input `x`: the input head on the first input
symbol, after the left end, and blank work tapes. -/
@[expose] def initWin (d : Desc) (x : List ℕ) : Win :=
  ⟨some d.q₀, ⟨0, [some 0], x.map fun a => some (a + 1)⟩ :: List.replicate d.tapes ⟨0, [], []⟩⟩

/-! ### Cells of zippers -/

/-- The cell of `t` at offset `i` from its head; the cells beyond the lists are blank. -/
@[expose] def cellAt (t : Tape) (i : ℤ) : Option ℕ :=
  if 0 ≤ i then t.right.getD i.toNat none else t.left.getD (-i - 1).toNat none

lemma cellAt_of_nonneg (t : Tape) {i : ℤ} (h : 0 ≤ i) :
    cellAt t i = t.right.getD i.toNat none :=
  ite_eq_left h

lemma cellAt_of_neg (t : Tape) {i : ℤ} (h : i < 0) :
    cellAt t i = t.left.getD (-i - 1).toNat none :=
  ite_eq_right h.not_ge

private lemma cellAt_zero (t : Tape) : cellAt t 0 = t.read := by
  obtain ⟨_, _, _ | _⟩ := t <;> rfl

private lemma cellAt_recenter (t : Tape) (h z : ℤ) :
    cellAt t (z - h) = ({ t with head := h } : Tape).cellAt z := by
  by_cases hz : h ≤ z <;> simp [cellAt, Tape.cellAt, hz, neg_sub]

private lemma apply_with_head (t : Tape) (h : ℤ) (a : Option (Option ℕ) × SignType) :
    ({ t with head := h } : Tape).apply a = { t.apply a with head := h + a.2 } := by
  rcases a with ⟨_ | o, _ | _ | _⟩ <;>
    simp [Tape.apply, Tape.write, Tape.move, Tape.read, sub_eq_add_neg]

private lemma cellAt_apply (t : Tape) (a : Option (Option ℕ) × SignType) (h z : ℤ) :
    cellAt (t.apply a) (z - (h + a.2)) =
      if z = h then a.1.getD (cellAt t (z - h)) else cellAt t (z - h) := by
  rw [cellAt_recenter, ← apply_with_head, Tape.cellAt_apply, cellAt_recenter]
  obtain ⟨_ | _, _⟩ := a <;> simp [Function.update_apply]

private lemma length_left_apply (t : Tape) (a : Option (Option ℕ) × SignType)
    (h : 1 ≤ t.left.length) : ((t.apply a).left.length : ℤ) = t.left.length + a.2 := by
  obtain ⟨_ | o, _ | _ | _⟩ := a <;>
    simp [Tape.apply, Tape.move, Tape.write, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
      SignType.pos_eq_one] <;> omega

private lemma length_right_apply (t : Tape) (a : Option (Option ℕ) × SignType)
    (h : 2 ≤ t.right.length) : ((t.apply a).right.length : ℤ) + a.2 = t.right.length := by
  obtain ⟨_ | o, _ | _ | _⟩ := a <;>
    simp [Tape.apply, Tape.move, Tape.write, Tape.read, SignType.zero_eq_zero,
      SignType.neg_eq_neg_one, SignType.pos_eq_one] <;> omega

lemma cellAt_cut (r : ℕ) (t : Tape) (i : ℤ) :
    cellAt (cut r t) i = if -(r : ℤ) ≤ i ∧ i ≤ r then cellAt t i else none := by
  simp only [cellAt, cut, List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs <;> first | rfl | omega

/-- The cells of `A ++ B.drop k`, when `A` is either exactly the part of the list `B` before `k`,
shifted by `s`, or `B` has no cells at `k` and beyond and neither has `A`. -/
private lemma getD_append_drop {A B : List (Option ℕ)} {k : ℕ} {s : ℤ}
    (hk : k ≤ B.length → (A.length : ℤ) + s = k)
    (hA : ∀ m : ℕ, (k : ℤ) ≤ m + s → A.getD m none = none) (m : ℕ) :
    (A ++ B.drop k).getD m none =
      if (m : ℤ) + s < k then A.getD m none else B.getD (m + s).toNat none := by
  simp only [List.getD_eq_getElem?_getD] at hA ⊢
  grind

private lemma cellAt_paste {r : ℕ} {O I : Tape} {h h' : ℤ} (h₁ : h - r ≤ h') (h₂ : h' ≤ h + r)
    (hL : r ≤ O.left.length → (I.left.length : ℤ) + h = r + h')
    (hR : r + 1 ≤ O.right.length → (I.right.length : ℤ) + h' = h + r + 1)
    (hB : ∀ z, (z < h - r ∨ h + r < z) → cellAt I (z - h') = none) (z : ℤ) :
    cellAt (paste r O I) (z - h') =
      if h - r ≤ z ∧ z ≤ h + r then cellAt I (z - h') else cellAt O (z - h) := by
  by_cases hz : 0 ≤ z - h'
  · have e := getD_append_drop (A := I.right) (B := O.right) (k := r + 1) (s := h' - h)
      (fun hb => by grind [hR hb])
      (fun m hm => by simpa [cellAt] using hB (h' + m) (Or.inr (by omega))) (z - h').toNat
    simp only [cellAt, paste, ite_eq_left hz, e]
    split_ifs <;> first | rfl | omega | exact congrArg (O.right.getD · none) (by omega)
  · have e := getD_append_drop (A := I.left) (B := O.left) (k := r) (s := h - h')
      (fun hb => by grind [hL hb])
      (fun m hm => by
        have := hB (h' - m - 1) (Or.inl (by omega))
        rw [cellAt_of_neg _ (by omega)] at this
        exact (congrArg (I.left.getD · none) (by omega)).trans this)
      (-(z - h') - 1).toNat
    simp only [cellAt, paste, ite_eq_right hz, e]
    split_ifs <;> first | rfl | omega | exact congrArg (O.left.getD · none) (by omega)

/-! ### Steps on windows -/

/-- The action taken in the state `q`, with the input head reading `a` and the work-tape heads
reading `rs`. In a halting configuration, or without a matching transition, it changes nothing
but the state. -/
private def act (d : Desc) : Option ℕ → Option ℕ → List (Option ℕ) → Act
  | none, _, _ => ⟨.zero, [], none, none⟩
  | some q, a, rs =>
    match d.table.find? (·.1 = ⟨q, a, rs⟩) with
    | none => ⟨.zero, [], none, none⟩
    | some e => e.2

private lemma getElem?_applyTapes (ts : List Tape) (as : List (Option (Option ℕ) × SignType))
    (k : ℕ) : (applyTapes ts as)[k]? = ts[k]?.map (·.apply (as.getD k (none, .zero))) := by
  induction ts generalizing as k with
  | nil => rfl
  | cons t ts ih =>
    rcases as with _ | ⟨a, as⟩ <;> rcases k with _ | k <;>
      simp [applyTapes, Tape.apply_none_zero, ih]

private lemma stepWith_eq (d : Desc) (c : SCfg) (a : Option ℕ) :
    stepWith d c a = (⟨(act d c.state a (c.workTapes.map Tape.read)).state,
      moveInput c.inputPos a (act d c.state a (c.workTapes.map Tape.read)).inputTape,
      applyTapes c.workTapes (act d c.state a (c.workTapes.map Tape.read)).workTapes⟩,
      (act d c.state a (c.workTapes.map Tape.read)).output) := by
  obtain ⟨_ | q, p, ts⟩ := c
  · simp [stepWith, act, moveInput, applyTapes_nil_right]
  · simp only [stepWith, act]
    cases h : d.table.find? _ <;> simp [moveInput, applyTapes_nil_right]

private lemma wstep_eq (d : Desc) (q : Option ℕ) (i : Tape) (ts : List Tape) :
    wstep d ⟨q, i :: ts⟩ =
      (⟨(act d q (inSym i.read) (ts.map Tape.read)).state,
        moveIn i (inPos i.read) (moveInput (inPos i.read) (inSym i.read)
          (act d q (inSym i.read) (ts.map Tape.read)).inputTape) ::
          applyTapes ts (act d q (inSym i.read) (ts.map Tape.read)).workTapes⟩,
        (act d q (inSym i.read) (ts.map Tape.read)).output) := by
  simp only [wstep, stepWith_eq]

/-- The coded input cell at position `z`: `some 0` at `0`, `some (a + 1)` for the input symbol `a`
and blank elsewhere. -/
@[expose] def inCell (x : List ℕ) (z : ℤ) : Option ℕ :=
  if z = 0 then some 0 else if 0 < z then x[(z - 1).toNat]?.map (· + 1) else none

private lemma inSym_inCell (x : List ℕ) (p : ℕ) : inSym (inCell x p) = inputSymbol x p := by
  rcases p with _ | p
  · rfl
  · cases h : x[p]? <;> simp [inSym, inCell, inputSymbol, h, show ((p : ℤ) + 1 ≠ 0) by omega]

private lemma inPos_inCell (x : List ℕ) (p : ℕ) : inPos (inCell x p) = 0 ↔ p = 0 := by
  rcases p with _ | p
  · simp [inPos, inCell]
  · cases h : x[p]? <;> simp [inPos, inCell, h, show ((p : ℤ) + 1 ≠ 0) by omega]

private lemma moveIn_eq (i : Tape) (p : ℕ) (hPp : inPos i.read = 0 ↔ p = 0)
    (a : Option ℕ) (mv : SignType) :
    ∃ m : SignType, moveIn i (inPos i.read) (moveInput (inPos i.read) a mv) = i.move m ∧
      ((moveInput p a mv : ℕ) : ℤ) = p + m := by
  have hP : inPos i.read = 0 ∨ inPos i.read = 1 := by
    by_cases h : i.read = some 0 <;> simp [inPos, h]
  generalize inPos i.read = P at hP hPp ⊢
  refine ⟨match mv with
    | .zero => .zero
    | .neg => if p = 0 then .zero else .neg
    | .pos => if p ≠ 0 ∧ a.isNone then .zero else .pos, ?_, ?_⟩
  all_goals
    rcases hP with rfl | rfl <;> rcases mv with _ | _ | _ <;> cases a <;>
      simp_all [moveIn, moveInput, Tape.move, SignType.zero_eq_zero, SignType.neg_eq_neg_one,
        SignType.pos_eq_one] <;> omega

/-! ### Windows agreeing with tapes -/

/-- An abstract tape: its cells by absolute position, and the position of its head. -/
abbrev ATape := (ℤ → Option ℕ) × ℤ

/-- The window `W`, with its head at the head of `F`, agrees with `F` within distance `n` of the
head. -/
@[expose] def Agr (n : ℕ) (W : Tape) (F : ATape) : Prop :=
  ∀ z, F.2 - n ≤ z → z ≤ F.2 + n → cellAt W (z - F.2) = F.1 z

/-- A run of `n` steps took the window `W` agreeing with `F` to `W'`, and the tape `F` to `F'`: the
head moved by at most `n`, the cells of `F` within distance `n` of its head are mirrored in `W'`,
the other cells of `F` and `W` are unchanged, and lists of `W` long enough for the run keep their
place. -/
structure Tr (n : ℕ) (W : Tape) (F : ATape) (W' : Tape) (F' : ATape) : Prop where
  le_head : F.2 - n ≤ F'.2
  head_le : F'.2 ≤ F.2 + n
  real : ∀ z, z < F.2 - n ∨ F.2 + n < z → F'.1 z = F.1 z
  agree : ∀ z, F.2 - n ≤ z → z ≤ F.2 + n → cellAt W' (z - F'.2) = F'.1 z
  outside : ∀ z, z < F.2 - n ∨ F.2 + n < z → cellAt W' (z - F'.2) = cellAt W (z - F.2)
  left : n ≤ W.left.length → (W'.left.length : ℤ) + F.2 = W.left.length + F'.2
  right : n + 1 ≤ W.right.length → (W'.right.length : ℤ) + F'.2 = W.right.length + F.2

/-- The effect of an action on an abstract tape. -/
private def absApply (F : ATape) (a : Option (Option ℕ) × SignType) : ATape :=
  (fun z => if z = F.2 then a.1.getD (F.1 z) else F.1 z, F.2 + a.2)

/-- A work tape as an abstract tape. -/
@[expose] def realView (t : Tape) : ATape := (fun z => cellAt t (z - t.head), t.head)

private lemma realView_apply (t : Tape) (a : Option (Option ℕ) × SignType) :
    realView (t.apply a) = absApply (realView t) a := by
  simp only [realView, absApply, Tape.head_apply]
  congr 1 with z : 1
  exact cellAt_apply t a t.head z

private lemma tr_zero {W : Tape} {F : ATape} (h : Agr 0 W F) : Tr 0 W F W F :=
  ⟨by omega, by omega, fun _ _ => rfl, h, fun _ _ => rfl, fun _ => by omega, fun _ => by omega⟩

private lemma tr_apply {W : Tape} {F : ATape} (h : Agr 1 W F)
    (a : Option (Option ℕ) × SignType) : Tr 1 W F (W.apply a) (absApply F a) := by
  have hm : -1 ≤ (a.2 : ℤ) ∧ (a.2 : ℤ) ≤ 1 := by rcases a.2 with _ | _ | _ <;> decide
  dsimp only [absApply]
  refine ⟨by omega, by omega, fun z hz => ite_eq_right (by omega),
    fun z h1 h2 => by rw [cellAt_apply, h z h1 h2],
    fun z hz => (cellAt_apply W a F.2 z).trans (ite_eq_right (by omega)),
    fun hl => by linarith [length_left_apply W a hl],
    fun hr => by linarith [length_right_apply W a hr]⟩

private lemma Agr.mono {n m : ℕ} {W : Tape} {F : ATape} (h : Agr n W F) (hmn : m ≤ n) :
    Agr m W F :=
  fun z h1 h2 => h z (by omega) (by omega)

lemma Agr.cut {r : ℕ} {W : Tape} {F : ATape} (h : Agr r W F) : Agr r (cut r W) F :=
  fun z h1 h2 => (cellAt_cut r W (z - F.2)).trans ((ite_eq_left (by omega)).trans (h z h1 h2))

private lemma Tr.left_cut {r : ℕ} {O I : Tape} {F F' : ATape}
    (hT : Tr r (cut r O) F I F') (h : r ≤ O.left.length) :
    (I.left.length : ℤ) + F.2 = r + F'.2 := by
  simpa [cut, h] using hT.left (by simp [cut, h])

private lemma Tr.right_cut {r : ℕ} {O I : Tape} {F F' : ATape}
    (hT : Tr r (cut r O) F I F') (h : r + 1 ≤ O.right.length) :
    (I.right.length : ℤ) + F'.2 = F.2 + r + 1 := by
  have := hT.right (by simp [cut, h])
  simp only [cut, List.length_take, Nat.min_eq_left h] at this
  omega

lemma tr_paste {r : ℕ} {O I : Tape} {F F' : ATape} (hT : Tr r (cut r O) F I F')
    {lo hi : ℤ} (hO : ∀ z, lo ≤ z → z ≤ hi → cellAt O (z - F.2) = F.1 z) :
    (∀ z, lo ≤ z → z ≤ hi → cellAt (paste r O I) (z - F'.2) = F'.1 z) ∧
    (∀ z, z < F.2 - r ∨ F.2 + r < z → cellAt (paste r O I) (z - F'.2) = cellAt O (z - F.2)) ∧
    (r ≤ O.left.length → ((paste r O I).left.length : ℤ) + F.2 = O.left.length + F'.2) ∧
    (r + 1 ≤ O.right.length →
      ((paste r O I).right.length : ℤ) + F'.2 = O.right.length + F.2) := by
  have hP := cellAt_paste (O := O) hT.le_head hT.head_le hT.left_cut hT.right_cut
    (fun z hz => by rw [hT.outside z hz, cellAt_cut, ite_eq_right (by omega)])
  refine ⟨fun z h1 h2 => ?_, fun z hz => by rw [hP, ite_eq_right (by omega)],
    fun h => by grind [paste, hT.left_cut h], fun h => by grind [paste, hT.right_cut h]⟩
  rw [hP]
  split_ifs with hz
  · exact hT.agree z hz.1 hz.2
  · rw [hO z h1 h2, hT.real z (by omega)]

private lemma agr_mid {n r s : ℕ} (hn : r + s = n) {W I : Tape} {F F₁ : ATape} (hW : Agr n W F)
    (h₁ : Tr r (cut r W) F I F₁) : Agr s (cut s (paste r W I)) F₁ := by
  obtain ⟨a, -, -, -⟩ := tr_paste h₁ (lo := F.2 - n) (hi := F.2 + n) hW
  have ⟨_, _⟩ : _ ∧ _ := ⟨h₁.le_head, h₁.head_le⟩
  exact Agr.cut fun z h1 h2 => a z (by omega) (by omega)

private lemma tr_comp {n r s : ℕ} (hn : r + s = n) {W I J : Tape} {F F₁ F₂ : ATape}
    (hW : Agr n W F) (h₁ : Tr r (cut r W) F I F₁) (h₂ : Tr s (cut s (paste r W I)) F₁ J F₂) :
    Tr n W F (paste s (paste r W I) J) F₂ := by
  have ⟨_, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨h₁.le_head, h₁.head_le, h₂.le_head, h₂.head_le⟩
  obtain ⟨a₁, o₁, l₁, r₁⟩ := tr_paste h₁ (lo := F.2 - n) (hi := F.2 + n) hW
  obtain ⟨a₂, o₂, l₂, r₂⟩ := tr_paste h₂ (lo := F.2 - n) (hi := F.2 + n) a₁
  exact ⟨by omega, by omega, fun z hz => (h₂.real z (by omega)).trans (h₁.real z (by omega)), a₂,
    fun z hz => (o₂ z (by omega)).trans (o₁ z (by omega)),
    fun hl => by linarith [l₁ (by omega), l₂ (by omega)],
    fun hr => by linarith [r₁ (by omega), r₂ (by omega)]⟩

/-! ### Correctness of the windowed simulation -/

/-- The windowed simulation of `n + 2` steps: the first half on cut windows, pasted back, then the
second half. -/
theorem sim_add_two (d : Desc) (n : ℕ) (w : Win) :
    sim d (n + 2) w =
      ⟨restore ((n + 2) / 2) (restore (firstHalf (n + 2)) w
          (sim d (firstHalf (n + 2)) (extract (firstHalf (n + 2)) w)).win)
        (sim d ((n + 2) / 2) (extract ((n + 2) / 2) (restore (firstHalf (n + 2)) w
          (sim d (firstHalf (n + 2)) (extract (firstHalf (n + 2)) w)).win))).win,
      (sim d (firstHalf (n + 2)) (extract (firstHalf (n + 2)) w)).out ++
        (sim d ((n + 2) / 2) (extract ((n + 2) / 2) (restore (firstHalf (n + 2)) w
          (sim d (firstHalf (n + 2)) (extract (firstHalf (n + 2)) w)).win))).out⟩ := by
  rw [sim]

private lemma exists_getElem?_of_length {α β : Type} {l : List α} {l' : List β} {k : ℕ} {a : α}
    (h : l'.length = l.length) (hk : l[k]? = some a) : ∃ b, l'[k]? = some b := by
  have : k < l.length := (List.getElem?_eq_some_iff.1 hk).1
  exact ⟨l'[k], List.getElem?_eq_getElem (by omega)⟩

private lemma length_extract (r : ℕ) (w : Win) :
    (extract r w).tapes.length = w.tapes.length :=
  List.length_map _

lemma length_restore (r : ℕ) (o i : Win) :
    (restore r o i).tapes.length = min o.tapes.length i.tapes.length :=
  List.length_zipWith

lemma getElem?_extract {r k : ℕ} {w : Win} {W : Tape} (h : w.tapes[k]? = some W) :
    (extract r w).tapes[k]? = some (cut r W) := by
  simp [extract, h]

private lemma getElem?_extract_eq_some {r k : ℕ} {w : Win} {W : Tape} :
    (extract r w).tapes[k]? = some W ↔ ∃ W₀, w.tapes[k]? = some W₀ ∧ cut r W₀ = W := by
  simp [extract]

private lemma getElem?_restore {r k : ℕ} {o i : Win} {W I : Tape} (hW : o.tapes[k]? = some W)
    (hI : i.tapes[k]? = some I) : (restore r o i).tapes[k]? = some (paste r W I) := by
  simp [restore, List.getElem?_zipWith, hW, hI]

/-- `n` steps from `c`, collecting the emitted symbols. -/
@[expose] def run (d : Desc) (x : List ℕ) (n : ℕ) (c : SCfg) : SCfg × List ℕ :=
  (stepOut d x)^[n] (c, [])

private lemma iterate_stepOut (d : Desc) (x : List ℕ) (n : ℕ) (c : SCfg) (o : List ℕ) :
    (stepOut d x)^[n] (c, o) = ((run d x n c).1, o ++ (run d x n c).2) := by
  induction n generalizing c o with
  | zero => simp [run]
  | succ n ih =>
    dsimp only [run]
    simp [Function.iterate_succ_apply, stepOut, ih]

lemma run_add (d : Desc) (x : List ℕ) (m n : ℕ) (c : SCfg) :
    run d x (m + n) c = ((run d x n (run d x m c).1).1,
      (run d x m c).2 ++ (run d x n (run d x m c).1).2) := by
  change (stepOut d x)^[m + n] (c, []) = _
  rw [add_comm, Function.iterate_add_apply]
  exact iterate_stepOut d x n _ _

lemma length_workTapes_run (d : Desc) (x : List ℕ) (n : ℕ) (c : SCfg) :
    (run d x n c).1.workTapes.length = c.workTapes.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_add]
    change (step d x (run d x n c).1).1.workTapes.length = _
    rw [step_eq_stepWith, stepWith_eq, length_applyTapes_eq, ih]

/-- A configuration as abstract tapes: the coded input, then the work tapes. -/
@[expose] def view (x : List ℕ) (c : SCfg) : List ATape :=
  (inCell x, (c.inputPos : ℤ)) :: c.workTapes.map realView

lemma length_view_run (d : Desc) (x : List ℕ) (n : ℕ) (c : SCfg) :
    (view x (run d x n c).1).length = (view x c).length := by
  simp [view, length_workTapes_run]

private lemma wstep_reads_eq (x : List ℕ) (q : Option ℕ) (p : ℕ) (i : Tape) (ws ts : List Tape)
    (hlen : (i :: ws).length = (view x ⟨q, p, ts⟩).length)
    (hagr : ∀ (k : ℕ) W F, (i :: ws)[k]? = some W → (view x ⟨q, p, ts⟩)[k]? = some F → Agr 1 W F) :
    Agr 1 i (inCell x, p) ∧
    (∀ (k : ℕ) W t, ws[k]? = some W → ts[k]? = some t → Agr 1 W (realView t)) ∧
    i.read = inCell x p ∧ ws.map Tape.read = ts.map Tape.read := by
  have hlen' : ws.length = ts.length := by simpa [view] using hlen
  have hi : Agr 1 i (inCell x, p) := hagr 0 i _ rfl rfl
  have hws : ∀ k W t, ws[k]? = some W → ts[k]? = some t → Agr 1 W (realView t) :=
    fun k W t hW ht => hagr (k + 1) W (realView t) (by simpa using hW) (by simp [view, ht])
  refine ⟨hi, hws, by simpa [cellAt_zero] using hi p (by simp) (by simp),
    List.ext_getElem? fun k => ?_⟩
  simp only [List.getElem?_map]
  rcases hW : ws[k]? with _ | W
  · simp [List.getElem?_eq_none_iff.2 (hlen'.symm.trans_le (List.getElem?_eq_none_iff.1 hW))]
  · obtain ⟨t, ht⟩ := exists_getElem?_of_length hlen'.symm hW
    simpa [realView, cellAt_zero, ht] using hws k W t hW ht t.head (by simp [realView])
      (by simp [realView])

private lemma covered_cut {r : ℕ} {t : Tape} {h : ℤ} {V : Set ℤ}
    (ht : ({ t with head := h } : Tape).Covered V) :
    ({ cut r t with head := h } : Tape).Covered V :=
  ⟨fun k hk => ht.left k (Nat.lt_min.1 (List.length_take ▸ hk)).2,
   fun k hk => ht.right k (Nat.lt_min.1 (List.length_take ▸ hk)).2⟩

private lemma covered_extract {r : ℕ} {V : ℕ → Set ℤ} {c : SCfg} {w : Win}
    (hcov : ∀ (k : ℕ) W t, w.tapes[k + 1]? = some W → c.workTapes[k]? = some t →
      ({ W with head := t.head } : Tape).Covered (V k)) :
    ∀ (k : ℕ) W t, (extract r w).tapes[k + 1]? = some W → c.workTapes[k]? = some t →
      ({ W with head := t.head } : Tape).Covered (V k) := fun k W t hW ht => by
  obtain ⟨W₀, hW₀, rfl⟩ := getElem?_extract_eq_some.1 hW
  exact covered_cut (hcov k W₀ t hW₀ ht)

private lemma covered_paste {r : ℕ} {O I : Tape} {F F' : ATape} {V : Set ℤ}
    (hT : Tr r (cut r O) F I F')
    (hO : ({ O with head := F.2 } : Tape).Covered V)
    (hI : ({ I with head := F'.2 } : Tape).Covered V) :
    ({ paste r O I with head := F'.2 } : Tape).Covered V := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · by_cases hki : k < I.left.length
    · exact hI.left k hki
    · have := hT.left_cut (by grind [paste])
      simpa [show F'.2 - 1 - k = F.2 - 1 - (r + (k - I.left.length) : ℕ) by omega] using
        hO.left (r + (k - I.left.length)) (by grind [paste])
  · by_cases hki : k < I.right.length
    · exact hI.right k hki
    · have := hT.right_cut (by grind [paste])
      simpa [show F'.2 + k = F.2 + (r + 1 + (k - I.right.length) : ℕ) by omega] using
        hO.right (r + 1 + (k - I.right.length)) (by grind [paste])

private lemma covered_restore {d : Desc} {x : List ℕ} {r : ℕ} {V : ℕ → Set ℤ}
    {c : SCfg} {w : Win}
    (htr : ∀ (k : ℕ) W F W' F', (extract r w).tapes[k]? = some W → (view x c)[k]? = some F →
      (sim d r (extract r w)).win.tapes[k]? = some W' →
      (view x (run d x r c).1)[k]? = some F' → Tr r W F W' F')
    (hcov₀ : ∀ (k : ℕ) W t, w.tapes[k + 1]? = some W → c.workTapes[k]? = some t →
      ({ W with head := t.head } : Tape).Covered (V k))
    (hcov₁ : ∀ (k : ℕ) W t, (sim d r (extract r w)).win.tapes[k + 1]? = some W →
      (run d x r c).1.workTapes[k]? = some t →
      ({ W with head := t.head } : Tape).Covered (V k)) :
    ∀ (k : ℕ) W t, (restore r w (sim d r (extract r w)).win).tapes[k + 1]? = some W →
      (run d x r c).1.workTapes[k]? = some t →
      ({ W with head := t.head } : Tape).Covered (V k) := by
  intro k W t hW ht
  obtain ⟨W₀, I, hW₀, hI, rfl⟩ := List.getElem?_zipWith_eq_some.1 hW
  obtain ⟨t₀, ht₀⟩ := exists_getElem?_of_length (length_workTapes_run d x r c).symm ht
  exact covered_paste (htr (k + 1) (cut r W₀) (realView t₀) I (realView t)
    (getElem?_extract hW₀) (by simp [view, ht₀]) hI (by simp [view, ht]))
    (hcov₀ k W₀ t₀ hW₀ ht₀) (hcov₁ k I t hI ht)

/-- The windowed simulation keeps the number of windows. -/
theorem length_sim (d : Desc) (n : ℕ) (w : Win) :
    (sim d n w).win.tapes.length = w.tapes.length := by
  fun_induction sim d n w with
  | case1 => rfl
  | case2 w => rcases w with ⟨q, _ | ⟨i, ws⟩⟩ <;> simp [wstep, stepWith_eq, length_applyTapes_eq]
  | case3 n w r₁ w₁ r₂ ih₁ ih₂ => grind [length_restore, length_extract]

private theorem sim_spec_covered (d : Desc) (x : List ℕ) (n : ℕ) (V : ℕ → Set ℤ)
    (c : SCfg) (w : Win) : w.state = c.state → w.tapes.length = (view x c).length →
    (∀ (k : ℕ) W F, w.tapes[k]? = some W → (view x c)[k]? = some F → Agr n W F) →
    (∀ (k : ℕ) W t, w.tapes[k + 1]? = some W → c.workTapes[k]? = some t →
      ({ W with head := t.head } : Tape).Covered (V k)) →
    (∀ j ≤ n, ∀ (k : ℕ) t, (run d x j c).1.workTapes[k]? = some t → t.head ∈ V k) →
    (sim d n w).out = (run d x n c).2 ∧ (sim d n w).win.state = (run d x n c).1.state ∧
    (∀ (k : ℕ) W F W' F', w.tapes[k]? = some W → (view x c)[k]? = some F →
      (sim d n w).win.tapes[k]? = some W' →
      (view x (run d x n c).1)[k]? = some F' → Tr n W F W' F') ∧
    ∀ (k : ℕ) W' t', (sim d n w).win.tapes[k + 1]? = some W' →
      (run d x n c).1.workTapes[k]? = some t' →
      ({ W' with head := t'.head } : Tape).Covered (V k) := by
  fun_induction sim d n w generalizing c with
  | case1 w => exact fun hq _ hagr hcov _ => ⟨rfl, hq, fun k W F W' F' hW hF hW' hF' =>
      Option.some.inj (hW.symm.trans hW') ▸ Option.some.inj (hF.symm.trans hF') ▸
        tr_zero (hagr k W F hW hF), hcov⟩
  | case2 w =>
    obtain ⟨st, _ | ⟨i, ws⟩⟩ := w <;> rcases c with ⟨q, p, ts⟩ <;>
      rintro (rfl : st = q) hlen hagr hcov hvis
    · simp [view] at hlen
    obtain ⟨hi, hws, hread, hreads⟩ := wstep_reads_eq x st p i ws ts hlen hagr
    set a := act d st (inputSymbol x p) (ts.map Tape.read) with ha
    obtain ⟨m, hm₁, hm₂⟩ := moveIn_eq i p (hread ▸ inPos_inCell ..) (inputSymbol x p) a.inputTape
    have hw : wstep d ⟨st, i :: ws⟩ = (⟨a.state, i.move m :: applyTapes ws a.workTapes⟩,
        a.output) := by rw [wstep_eq, hreads, hread, inSym_inCell, ← hm₁, hread]
    simp only [hw, run, Function.iterate_one, stepOut, step_eq_stepWith, stepWith_eq, ← ha,
      List.nil_append, true_and]
    refine ⟨fun k W F W' F' hW hF hW' hF' => ?_, fun k W' t' hW' ht' => ?_⟩
    · rcases k with _ | k
      · simp only [List.getElem?_cons_zero, view, Option.some.injEq] at hW hF hW' hF'
        subst hW hF hW' hF'
        exact hm₂.symm ▸ by simpa [Tape.apply, absApply] using tr_apply hi (none, m)
      · rw [List.getElem?_cons_succ] at hW
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [view] using hF)
        simp only [view, List.getElem?_cons_succ, List.getElem?_map, getElem?_applyTapes, hW, ht,
          Option.map_some, Option.some.injEq] at hW' hF'
        exact hW' ▸ hF' ▸ realView_apply t _ ▸ tr_apply (hws k W t hW ht) _
    · obtain ⟨W₀, hW₀, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [getElem?_applyTapes] using hW')
      obtain ⟨t₀, ht₀, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [getElem?_applyTapes] using ht')
      rw [Tape.head_apply, ← apply_with_head]
      exact (hcov k W₀ t₀ (by simpa using hW₀) ht₀).apply (hvis 0 (Nat.zero_le 1) k t₀ ht₀) _
        (by simpa [Tape.head_apply] using (hvis 1 le_rfl k (t₀.apply _)
          (by simp [run, stepOut, step_eq_stepWith, stepWith_eq, getElem?_applyTapes, ht₀, a])))
  | case3 n w r₁ w₁ r₂ ih₁ ih₂ =>
    intro hq hlen hagr hcov hvis
    have hrs : firstHalf (n + 2) + (n + 2) / 2 = n + 2 := Nat.sub_add_cancel (Nat.div_le_self _ 2)
    dsimp only [Nat.succ_eq_add_one, Nat.add_assoc, r₂, w₁, r₁] at hagr hvis ih₂ ⊢
    generalize firstHalf (n + 2) = r at hrs ih₁ ih₂ ⊢
    generalize (n + 2) / 2 = s at hrs ih₂ ⊢
    obtain ⟨o₁, q₁, t₁, c₁⟩ := ih₁ c hq (length_extract r w ▸ hlen)
      (fun k W F hW hF =>
        let ⟨W₀, hW₀, hE⟩ := getElem?_extract_eq_some.1 hW
        hE ▸ ((hagr k W₀ F hW₀ hF).mono (by omega)).cut)
      (covered_extract hcov) (fun j hj => hvis j (by omega))
    have hcov_w1 := covered_restore t₁ hcov c₁
    obtain ⟨o₂, q₂, t₂, c₂⟩ := ih₂ (run d x r c).1 q₁
      (by simp [length_extract, length_restore, length_sim, length_view_run, hlen])
      (fun k W F₁ hW hF₁ =>
        let ⟨_, hP, hE⟩ := getElem?_extract_eq_some.1 hW
        let ⟨W₀, I, hW₀, hI, hR⟩ := List.getElem?_zipWith_eq_some.1 hP
        let ⟨F, hF⟩ := exists_getElem?_of_length (length_view_run d x r c).symm hF₁
        hE ▸ hR ▸ agr_mid hrs (hagr k W₀ F hW₀ hF) (t₁ k _ F I F₁ (getElem?_extract hW₀) hF hI hF₁))
      (covered_extract hcov_w1)
      (fun j hj k t ht => hvis (r + j) (by omega) k t (by simpa only [run_add] using ht))
    rw [← hrs, run_add]
    refine ⟨o₁ ▸ o₂ ▸ rfl, q₂, fun k W F W' F' hW hF hW' hF' => ?_, covered_restore t₂ hcov_w1 c₂⟩
    obtain ⟨_, J, hP, hJ, rfl⟩ := List.getElem?_zipWith_eq_some.1 hW'
    obtain ⟨W₀, I, hW₀, hI, rfl⟩ := List.getElem?_zipWith_eq_some.1 hP
    obtain rfl := Option.some.inj (hW.symm.trans hW₀)
    obtain ⟨F₁, hF₁⟩ := exists_getElem?_of_length (length_view_run d x r c) hF
    exact tr_comp rfl (hrs ▸ hagr k W F hW hF) (t₁ k _ F I F₁ (getElem?_extract hW) hF hI hF₁)
      (t₂ k _ F₁ J F' (getElem?_extract (getElem?_restore hW hI)) hF₁ hJ hF')

/-- **Correctness of the windowed simulation.** If every window agrees with its tape within
distance `n` of the head, then `n` windowed steps emit the symbols and reach the state of `n`
steps, and the windows keep agreeing with the tapes. -/
theorem sim_spec (d : Desc) (x : List ℕ) (n : ℕ) : ∀ (c : SCfg) (w : Win),
    w.state = c.state → w.tapes.length = (view x c).length →
    (∀ (k : ℕ) W F, w.tapes[k]? = some W → (view x c)[k]? = some F → Agr n W F) →
    (sim d n w).out = (run d x n c).2 ∧ (sim d n w).win.state = (run d x n c).1.state ∧
    (sim d n w).win.tapes.length = w.tapes.length ∧
    ∀ (k : ℕ) W F W' F', w.tapes[k]? = some W → (view x c)[k]? = some F →
      (sim d n w).win.tapes[k]? = some W' →
      (view x (run d x n c).1)[k]? = some F' → Tr n W F W' F' := by
  intro c w hq hlen hagr
  obtain ⟨o, q, t, -⟩ := sim_spec_covered d x n (fun _ => Set.univ) c w hq hlen hagr
    (fun _ _ _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩) (fun _ _ _ _ _ => trivial)
  exact ⟨o, q, length_sim d n w, t⟩

/-- The input window of `initWin` agrees with the coded input everywhere. -/
lemma cellAt_initWin_input (x : List ℕ) (z : ℤ) :
    cellAt ⟨0, [some 0], x.map fun a => some (a + 1)⟩ (z - (1 : ℕ)) = inCell x z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [cellAt_of_neg _ (by omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [inCell, ne_of_lt hz, not_lt_of_gt hz]
  · rfl
  · rw [cellAt_of_nonneg _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_map]
    simp only [Nat.cast_one, Int.pred_toNat, inCell, ne_of_gt hz, ↓reduceIte, hz]
    cases x[z.toNat - 1]? <;> rfl

/-- **The windowed simulation computes the universal function**: started from the radius-`t`
windows of the initial configuration, `t` windowed steps give the output and the halting status
after `t` steps. -/
theorem universal_eq_sim (d : Desc) (x : List ℕ) (t : ℕ) :
    universal (d, x, t) = ((sim d t (extract t (initWin d x))).out,
      (sim d t (extract t (initWin d x))).win.state.isNone) := by
  obtain ⟨o, q, -, -⟩ := sim_spec d x t (init d) (extract t (initWin d x)) rfl
    (by simp [extract, initWin, view, init]) fun k W F hW hF => by
      rcases k with _ | k
      · simp only [extract, initWin, view, List.map_cons, List.getElem?_cons_zero,
          Option.some.injEq] at hW hF
        exact hW ▸ hF ▸ Agr.cut fun z _ _ => cellAt_initWin_input x z
      · simp only [extract, initWin, view, init, List.map_cons, List.map_replicate,
          List.getElem?_cons_succ] at hW hF
        rw [List.eq_of_mem_replicate (List.mem_of_getElem? hW),
          List.eq_of_mem_replicate (List.mem_of_getElem? hF)]
        exact Agr.cut fun _ _ _ => rfl
  exact Prod.ext o.symm (congrArg Option.isNone q.symm)

private lemma agr_block (x : List ℕ) (n : ℕ) (c : SCfg) (inW : Tape) (ws : List Tape)
    (hin_agr : ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ n → cellAt inW i = inCell x (c.inputPos + i))
    (hws_agr : ∀ (k : ℕ) W t, ws[k]? = some W → c.workTapes[k]? = some t →
      ∀ z : ℤ, cellAt W z = cellAt t z) :
    ∀ (k : ℕ) W F, (⟨c.state, inW :: ws.map (cut n)⟩ : Win).tapes[k]? = some W →
      (view x c)[k]? = some F → Agr n W F := by
  intro k W F hW hF
  rcases k with _ | k
  · simp only [view, List.getElem?_cons_zero, Option.some.injEq] at hW hF
    subst hW hF
    intro z h1 h2
    simpa only [add_sub_cancel] using hin_agr (z - c.inputPos) (by omega) (by omega)
  · simp only [view, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at hW hF
    obtain ⟨W₀, hW₀, rfl⟩ := hW
    obtain ⟨t₀, ht₀, rfl⟩ := hF
    exact Agr.cut fun z _ _ => hws_agr k W₀ t₀ hW₀ ht₀ (z - t₀.head)

private lemma sim_block_work_tr (d : Desc) (x : List ℕ) (n : ℕ) (c : SCfg) (inW : Tape)
    (ws : List Tape) (hws_len : ws.length = c.workTapes.length)
    (htr : ∀ (k : ℕ) W F W' F', (⟨c.state, inW :: ws.map (cut n)⟩ : Win).tapes[k]? = some W →
      (view x c)[k]? = some F → (sim d n ⟨c.state, inW :: ws.map (cut n)⟩).win.tapes[k]? = some W' →
      (view x (run d x n c).1)[k]? = some F' → Tr n W F W' F')
    {k : ℕ} {W t : Tape}
    (hW : (List.zipWith (paste n) ws
      (sim d n ⟨c.state, inW :: ws.map (cut n)⟩).win.tapes.tail)[k]? = some W)
    (ht : ((stepOut d x)^[n] (c, [])).1.workTapes[k]? = some t) :
    ∃ W₀ I t₀, ws[k]? = some W₀ ∧
      (sim d n ⟨c.state, inW :: ws.map (cut n)⟩).win.tapes[k + 1]? = some I ∧
      c.workTapes[k]? = some t₀ ∧ paste n W₀ I = W ∧
      Tr n (cut n W₀) (realView t₀) I (realView t) := by
  obtain ⟨W₀, I, hW₀, hI, rfl⟩ := List.getElem?_zipWith_eq_some.1 hW
  have hI' : (sim d n ⟨c.state, inW :: ws.map (cut n)⟩).win.tapes[k + 1]? = some I := by
    simpa only [List.getElem?_tail] using hI
  obtain ⟨t₀, ht₀⟩ := exists_getElem?_of_length hws_len.symm hW₀
  exact ⟨W₀, I, t₀, hW₀, hI', ht₀, rfl, htr (k + 1) (cut n W₀) (realView t₀) I (realView t)
    (by simp [hW₀]) (by simp [view, ht₀]) hI' (by simp [view, run, ht])⟩

/-- **Block correctness of the windowed simulation.** Starting from any configuration `c`, if `inW`
agrees with the coded input around `c.inputPos` within radius `n` (with at least `n` cells on its
left) and each `ws[k]` agrees with `c.workTapes[k]` at every offset, then `n` windowed steps emit
the same symbols, reach the same state, shift `inW.left.length` by the exact change in `inputPos`,
and after `paste n` recover every work tape cell of `(stepOut d x)^[n] (c, [])`. -/
theorem sim_block_spec (d : Desc) (x : List ℕ) (n : ℕ) (c : SCfg) (inW : Tape) (ws : List Tape)
    (hws_len : ws.length = c.workTapes.length) (hin_left : n ≤ inW.left.length)
    (hin_agr : ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ n → cellAt inW i = inCell x (c.inputPos + i))
    (hws_agr : ∀ (k : ℕ) W t, ws[k]? = some W → c.workTapes[k]? = some t →
      ∀ z : ℤ, cellAt W z = cellAt t z) :
    let out := (stepOut d x)^[n] (c, [])
    let ⟨⟨q, ws'⟩, emitted⟩ := sim d n ⟨c.state, inW :: ws.map (cut n)⟩
    emitted = out.2 ∧
    q = out.1.state ∧
    ws'.length = c.workTapes.length + 1 ∧
    ((ws'.headD ⟨0, [], []⟩).left.length : ℤ) + c.inputPos =
      inW.left.length + out.1.inputPos ∧
    ∀ (k : ℕ) W t, (List.zipWith (paste n) ws ws'.tail)[k]? = some W →
      out.1.workTapes[k]? = some t → ∀ z : ℤ, cellAt W z = cellAt t z := by
  obtain ⟨o, q, hlen, htr⟩ := sim_spec d x n c ⟨c.state, inW :: ws.map (cut n)⟩ rfl
    (by simp [view, hws_len]) (agr_block x n c inW ws hin_agr hws_agr)
  dsimp only
  have hlen' : (sim d n ⟨c.state, inW :: ws.map (cut n)⟩).win.tapes.length =
      c.workTapes.length + 1 := by
    simpa [hws_len] using hlen
  refine ⟨o, q, hlen', ?_, fun k W t hW ht z => ?_⟩
  · cases hws' : (sim d n ⟨c.state, inW :: ws.map (cut n)⟩).win.tapes with
    | nil => simp [hws'] at hlen'
    | cons W' tl =>
      exact (htr 0 inW (inCell x, c.inputPos) W' (inCell x, (run d x n c).1.inputPos)
        rfl rfl (by simp [hws']) rfl).left hin_left
  · obtain ⟨W₀, I, t₀, hW₀, _, ht₀, rfl, hT⟩ :=
      sim_block_work_tr d x n c inW ws hws_len htr hW ht
    have hp := (tr_paste hT (lo := t.head + z) (hi := t.head + z)
      (fun u _ _ => hws_agr k W₀ t₀ hW₀ ht₀ (u - t₀.head))).1 (t.head + z) le_rfl le_rfl
    simpa only [realView, add_sub_cancel_left] using hp

/-- **Space preservation of a windowed block step.** If each starting tape `ws[k]` is covered by
`V k` relative to `c.workTapes[k].head`, and every work-head position during the `n`-step run
stays in `V k`, then every pasted work tape stays covered by `V k`. -/
theorem sim_block_covered (d : Desc) (x : List ℕ) (n : ℕ) (V : ℕ → Set ℤ) (c : SCfg)
    (inW : Tape) (ws : List Tape)
    (hws_len : ws.length = c.workTapes.length)
    (hin_agr : ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ n → cellAt inW i = inCell x (c.inputPos + i))
    (hws_agr : ∀ (k : ℕ) W t, ws[k]? = some W → c.workTapes[k]? = some t →
      ∀ z : ℤ, cellAt W z = cellAt t z)
    (hcov : ∀ (k : ℕ) W t, ws[k]? = some W → c.workTapes[k]? = some t →
      ({ W with head := t.head } : Tape).Covered (V k))
    (hvis : ∀ j ≤ n, ∀ (k : ℕ) t, ((stepOut d x)^[j] (c, [])).1.workTapes[k]? = some t →
      t.head ∈ V k) :
    let out := (stepOut d x)^[n] (c, [])
    let ⟨⟨_, ws'⟩, _⟩ := sim d n ⟨c.state, inW :: ws.map (cut n)⟩
    ∀ (k : ℕ) W t, (List.zipWith (paste n) ws ws'.tail)[k]? = some W →
      out.1.workTapes[k]? = some t → ({ W with head := t.head } : Tape).Covered (V k) := by
  obtain ⟨_, _, htr, hcov_sim⟩ := sim_spec_covered d x n V c ⟨c.state, inW :: ws.map (cut n)⟩
    rfl (by simp [view, hws_len]) (agr_block x n c inW ws hin_agr hws_agr)
    (fun k W t hW ht => by
      obtain ⟨W₀, hW₀, rfl⟩ := Option.map_eq_some_iff.1 (by simpa using hW)
      exact covered_cut (hcov k W₀ t hW₀ ht)) hvis
  dsimp only
  intro k W t hW ht
  obtain ⟨W₀, I, t₀, hW₀, hI', ht₀, rfl, hT⟩ :=
    sim_block_work_tr d x n c inW ws hws_len htr hW ht
  exact covered_paste hT (hcov k W₀ t₀ hW₀ ht₀) (hcov_sim k I t hI' ht)

/-! ### Sizes of the windows

Facts about the shapes of the windows, the cells they hold, the state and the emitted symbols, for
the cost analysis of the windowed simulation. -/

private lemma act_cases (d : Desc) (q a : Option ℕ) (rs : List (Option ℕ)) :
    act d q a rs = ⟨.zero, [], none, none⟩ ∨ ∃ e ∈ d.table, act d q a rs = e.2 := by
  rcases q with _ | q
  · exact Or.inl rfl
  · cases h : d.table.find? (·.1 = ⟨q, a, rs⟩) with
    | none => exact Or.inl (by simp [act, h])
    | some e => exact Or.inr ⟨e, List.mem_of_find?_eq_some h, by simp [act, h]⟩

private lemma length_apply_le (t : Tape) (a : Option (Option ℕ) × SignType) :
    (t.apply a).left.length ≤ t.left.length + 1 ∧
      (t.apply a).right.length ≤ max t.right.length 1 + 1 := by
  obtain ⟨_ | o, _ | _ | _⟩ := a <;> simp [Tape.apply, Tape.move, Tape.write] <;> omega

/-- In `n` windowed steps, each window grows by at most `n` cells on each side, where the right
list, which holds the cell under the head, counts as at least one cell. -/
theorem length_sim_le (d : Desc) (n : ℕ) (w : Win) {k : ℕ} {W W' : Tape}
    (hW : w.tapes[k]? = some W) (hW' : (sim d n w).win.tapes[k]? = some W') :
    W'.left.length ≤ W.left.length + n ∧ W'.right.length ≤ max W.right.length 1 + n := by
  fun_induction sim d n w generalizing k W W' with
  | case1 w => exact Option.some.inj (hW.symm.trans hW') ▸ ⟨Nat.le_add_right _ _, by omega⟩
  | case2 w =>
    obtain ⟨q, _ | ⟨i, ws⟩⟩ := w
    · simp at hW
    rcases k with _ | k <;> simp only [wstep_eq, List.getElem?_cons_zero, List.getElem?_cons_succ,
      getElem?_applyTapes, Option.some.injEq] at hW hW'
    · subst hW hW'
      unfold moveIn
      split_ifs <;>
        first | omega | exact length_apply_le _ (none, .pos) | exact length_apply_le _ (none, .neg)
    · simp only [hW, Option.map_some, Option.some.injEq] at hW'
      exact hW' ▸ length_apply_le W _
  | case3 n w r₁ w₁ r₂ ih₁ ih₂ =>
    obtain ⟨P, J, hP, hJ, rfl⟩ := List.getElem?_zipWith_eq_some.1 hW'
    obtain ⟨W₀, I, hW₀, hI, rfl⟩ := List.getElem?_zipWith_eq_some.1 hP
    obtain rfl := Option.some.inj (hW.symm.trans hW₀)
    have h₁ := ih₁ (getElem?_extract hW) hI
    have h₂ := ih₂ (getElem?_extract (getElem?_restore hW hI)) hJ
    simp only [cut, paste, firstHalf, List.length_append, List.length_drop,
      List.length_take] at h₁ h₂ ⊢
    omega

/-- All cells of the window `t` satisfy `S`. -/
private def Cells (S : Option ℕ → Prop) (t : Tape) : Prop := ∀ o ∈ t.left ++ t.right, S o

private lemma cells_apply {S : Option ℕ → Prop} (h0 : S none) {t : Tape} (h : Cells S t)
    {a : Option (Option ℕ) × SignType} (ha : ∀ o, a.1 = some o → S o) : Cells S (t.apply a) := by
  rcases a with ⟨_ | o, _ | _ | _⟩ <;> rcases t with ⟨_, _ | ⟨x, l⟩, _ | ⟨y, r⟩⟩ <;>
    grind [Cells, Tape.apply, Tape.write, Tape.move, Tape.read]

/-- **The cells of the windows** after the windowed simulation come from the windows before it or
are written by a transition: a property of cells that holds for the blank, for every symbol
written by a transition and for all cells of the windows before, holds for all cells after. -/
theorem sim_cells (d : Desc) (S : Option ℕ → Prop) (h0 : S none)
    (htable : ∀ e ∈ d.table, ∀ a ∈ e.2.workTapes, ∀ o, a.1 = some o → S o) (n : ℕ) (w : Win)
    (hw : ∀ W ∈ w.tapes, ∀ o ∈ W.left ++ W.right, S o) :
    ∀ W ∈ (sim d n w).win.tapes, ∀ o ∈ W.left ++ W.right, S o := by
  change ∀ W ∈ (sim d n w).win.tapes, Cells S W
  change ∀ W ∈ w.tapes, Cells S W at hw
  fun_induction sim d n w with
  | case1 => exact hw
  | case2 w =>
    obtain ⟨q, _ | ⟨i, ws⟩⟩ := w
    · exact hw
    rw [wstep_eq]
    simp only [List.mem_cons, forall_eq_or_imp] at hw ⊢
    refine ⟨?_, fun W hW => ?_⟩
    · unfold moveIn
      split_ifs <;> first | exact hw.1 | exact cells_apply h0 hw.1 (a := (none, _)) (by simp)
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hW
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 (getElem?_applyTapes _ _ k ▸ hk)
      refine cells_apply h0 (hw.2 t (List.mem_of_getElem? ht)) fun o ho => ?_
      rcases act_cases d q (inSym i.read) (ws.map Tape.read) with h | ⟨e, he, h⟩
      · simp [h] at ho
      · rw [h, List.getD_eq_getElem?_getD] at ho
        cases ha : e.2.workTapes[k]? with
        | none => simp [ha] at ho
        | some a => exact htable e he a (List.mem_of_getElem? ha) o (by simpa [ha] using ho)
  | case3 n w r₁ w₁ r₂ ih₁ ih₂ =>
    have hr : ∀ {r w}, (∀ W ∈ w.tapes, Cells S W) → ∀ W ∈ (extract r w).tapes, Cells S W :=
      fun hw => List.forall_mem_map.2 fun W hW o ho =>
        hw W hW o (List.mem_append.2 ((List.mem_append.1 ho).imp List.mem_of_mem_take
          List.mem_of_mem_take))
    have hp : ∀ {r o i}, (∀ W ∈ o.tapes, Cells S W) → (∀ W ∈ i.tapes, Cells S W) →
        ∀ W ∈ (restore r o i).tapes, Cells S W := fun ho hi W hW o h => by
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hW
      obtain ⟨O, I, hO, hI, rfl⟩ := List.getElem?_zipWith_eq_some.1 hk
      have := ho O (List.mem_of_getElem? hO) o
      have := hi I (List.mem_of_getElem? hI) o
      grind [paste, List.mem_of_mem_drop]
    have h₁ : ∀ W ∈ w₁.tapes, Cells S W := hp hw (ih₁ (hr hw))
    exact hp h₁ (ih₂ (hr h₁))

/-- The state after the windowed simulation is the state before it, the halting state, or the next
state of a transition. -/
theorem sim_state (d : Desc) (T : Option ℕ → Prop) (h0 : T none)
    (htable : ∀ e ∈ d.table, T e.2.state) (n : ℕ) (w : Win) (hw : T w.state) :
    T (sim d n w).win.state := by
  fun_induction sim d n w with
  | case1 => exact hw
  | case2 w =>
    obtain ⟨q, _ | ⟨i, ws⟩⟩ := w
    · exact hw
    rcases act_cases d q (inSym i.read) (ws.map Tape.read) with h | ⟨e, he, h⟩
    · simpa [wstep_eq, h] using h0
    · simpa [wstep_eq, h] using htable e he
  | case3 n w r₁ w₁ r₂ ih₁ ih₂ => exact ih₂ (ih₁ hw)

/-- Every symbol emitted by the windowed simulation is the output of a transition. -/
theorem sim_output (d : Desc) (n : ℕ) (w : Win) :
    ∀ o ∈ (sim d n w).out, ∃ e ∈ d.table, e.2.output = some o := by
  fun_induction sim d n w with
  | case1 => simp
  | case2 w =>
    obtain ⟨q, _ | ⟨i, ws⟩⟩ := w
    · simp [wstep]
    rcases act_cases d q (inSym i.read) (ws.map Tape.read) with h | ⟨e, he, h⟩
    · simp [wstep_eq, h]
    · exact fun o ho => ⟨e, he, by simpa [wstep_eq, h] using ho⟩
  | case3 n w r₁ w₁ r₂ ih₁ ih₂ =>
    exact fun o ho => (List.mem_append.1 ho).elim (ih₁ o) (ih₂ o)

end Turing.MultiTapeTM.Universal.Windowed
