/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms

/-!
# Digits at a moved cursor

A cursor lives in the global registers of a counter program with calls. A line of a row may move
it along another row: an *up* procedure, called on the numbers `[ℓ, e]` of the line, moves the
cursor and returns one more than a token, or `0` and changes nothing if the line has no move
there; a *back* procedure, called on `[ℓ, e, u]` at the moved cursor with the token `u`, moves the
cursor back. These are the calling conventions of the move of a line along a lower row of the
capped descent (`lowUpBody`, `lowBackBody` in `Estimator/Program/LowerMove`). The token names the
start among the cursors that reach the same target, so the move need not be invertible as a map
of cursors.

Two digit procedures (`Turing.CounterProgram.WithCalls.Digits.DigitProc`) use such a move:

* `movedBody` moves the cursor, asks a digit procedure for the digit at the moved cursor, and
  moves back with the token. This is the operand at the far end of a move, for example the right
  factor of a product line read at the position reached by its left factor.
* `probeBody` moves the cursor and moves back at once, to test that the move succeeds, and then
  asks a digit procedure at the cursor it started from.

Both answer the zero digit if the move fails. While a call waits, they keep four registers: the
numbers of the line, the token and a digit. So a waiting frame costs `movedCost K` for a bound
`K` of these numbers, independent of the cursor and of the rest of the global registers. With
operands of budget `D * t + b` and moves of budget `nM`, the budget is
`D * t + (max b nM + movedCost K)`: nesting adds a constant per level.

The cursor is read from the global registers by `get` and written by `set`: a successful move
writes the moved cursor, and the move back restores the global registers exactly. The two move
procedures are assumed by their calls (`Turing.CounterProgram.WithCalls.Spec.Call`), at the global
registers of a digit request.

## Main definitions

* `Turing.CounterProgram.WithCalls.Digits.movedBody`,
  `Turing.CounterProgram.WithCalls.Digits.probeBody`: the bodies.
* `Turing.CounterProgram.WithCalls.Digits.MovedHyp`: the hypotheses on the move procedures.
* `Turing.CounterProgram.WithCalls.Digits.MovedOk`: global registers after a successful move.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.movedBody_digitProc`: the digit at the moved cursor.
* `Turing.CounterProgram.WithCalls.Digits.probeBody_digitProc`: the digit at the start cursor if
  the move succeeds, and zero otherwise.
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM

attribute [-simp] List.getD_eq_getElem?_getD

variable {P : WithCalls} {w : List Bool} {W G : ℕ} {σ : Type}

/-- The numbers that a digit at a moved cursor uses: the up and back procedures of the move, the
digit procedure that it asks, and the global registers that hold the numbers `ℓ` and `e` of the
line. -/
structure MovedIdx where
  /-- The move, on `[ℓ, e]`. -/
  up : ℕ
  /-- The move back, on `[ℓ, e, u]` with the token `u`. -/
  back : ℕ
  /-- The digit procedure that is asked. -/
  digit : ℕ
  /-- The global register of the first number `ℓ` of the line. -/
  lr : ℕ
  /-- The global register of the second number `e` of the line. -/
  er : ℕ

/-- Load the line into local registers `0` and `1`, move (local register `2` holds one more than
the token), ask the digit procedure (local register `3`) and move back with the token; the code
`6` of the zero digit if the move fails. -/
@[expose] def movedBody (a : MovedIdx) : Stmt :=
  .seq (.load 0 a.lr) <| .seq (.load 1 a.er) <| .seq (.call 2 a.up [.reg 0, .reg 1]) <|
  .ite (.reg 2) (.const 1) (.assign 0 (.const 6)) <|
  .seq (.call 3 a.digit []) <|
  .seq (.call 2 a.back [.reg 0, .reg 1, .sub (.reg 2) (.const 1)]) (.assign 0 (.reg 3))

/-- Load the line, move and move back, then ask the digit procedure at the cursor; the code `6` of
the zero digit if the move fails. -/
@[expose] def probeBody (a : MovedIdx) : Stmt :=
  .seq (.load 0 a.lr) <| .seq (.load 1 a.er) <| .seq (.call 2 a.up [.reg 0, .reg 1]) <|
  .ite (.reg 2) (.const 1) (.assign 0 (.const 6)) <|
  .seq (.call 2 a.back [.reg 0, .reg 1, .sub (.reg 2) (.const 1)]) (.call 0 a.digit [])

/-- The hypotheses on the move procedures, with the specification `S`, the place register `pl`,
the base global registers `Ok`, the cursor read by `get` and written by `set`, the move `mv` of
cursors, the line `[ℓ, e]`, a bound `K` of the numbers of the line and the tokens, the budget
`nM` of a move and the places up to `J`. At the global registers `write g pl j` with `j ≤ J` the
line is in its registers; the up procedure ends with the cursor moved by `mv` and one more than
the token, or with `0` and the global registers unchanged; after a move with token `u`, the back
procedure ends with the global registers it started from. -/
structure MovedHyp (S : Spec) (P : WithCalls) (w : List Bool) (W G : ℕ) (a : MovedIdx) (pl : ℕ)
    (Ok : List ℕ → Prop) (get : List ℕ → σ) (set : List ℕ → σ → List ℕ)
    (mv : σ → Option (ℕ × σ)) (ℓ e K nM J : ℕ) : Prop where
  line {g : List ℕ} (j : ℕ) : j ≤ J → Ok g →
    (write g pl j).getD a.lr 0 = ℓ ∧ (write g pl j).getD a.er 0 = e
  line_lt : ℓ < K ∧ e < K
  up {g : List ℕ} (j : ℕ) : j ≤ J → Ok g →
    S.Call P w W G a.up (write g pl j) [ℓ, e] nM fun g' v =>
      match mv (get g) with
      | none => g' = write g pl j ∧ v = 0
      | some (u, z) => g' = write (set g z) pl j ∧ v = u + 1 ∧ u < K
  back {g : List ℕ} {j u : ℕ} {z : σ} : j ≤ J → Ok g → mv (get g) = some (u, z) →
    S.Call P w W G a.back (write (set g z) pl j) [ℓ, e, u] nM fun g' v =>
      g' = write g pl j ∧ v ≤ K

/-- The base global registers after a successful move from base global registers with `Ok`. -/
@[expose] def MovedOk (Ok : List ℕ → Prop) (get : List ℕ → σ) (set : List ℕ → σ → List ℕ)
    (mv : σ → Option (ℕ × σ)) (g : List ℕ) : Prop :=
  ∃ g₀ u z, Ok g₀ ∧ mv (get g₀) = some (u, z) ∧ g = set g₀ z

variable {S : Spec} {a : MovedIdx} {pl : ℕ} {Ok : List ℕ → Prop} {get : List ℕ → σ}
  {set : List ℕ → σ → List ℕ} {mv : σ → Option (ℕ × σ)} {ℓ e K nM J : ℕ}

/-- The hypotheses hold on fewer base global registers. -/
theorem MovedHyp.mono {Ok' : List ℕ → Prop}
    (h : MovedHyp S P w W G a pl Ok get set mv ℓ e K nM J) (hOk : ∀ g, Ok' g → Ok g) :
    MovedHyp S P w W G a pl Ok' get set mv ℓ e K nM J where
  line j hj hg := h.line j hj (hOk _ hg)
  line_lt := h.line_lt
  up j hj hg := h.up j hj (hOk _ hg)
  back hj hg := h.back hj (hOk _ hg)

/-- The hypotheses hold at fewer places. -/
theorem MovedHyp.le {J' : ℕ} (h : MovedHyp S P w W G a pl Ok get set mv ℓ e K nM J)
    (hJ : J' ≤ J) : MovedHyp S P w W G a pl Ok get set mv ℓ e K nM J' where
  line j hj hg := h.line j (hj.trans hJ) hg
  line_lt := h.line_lt
  up j hj hg := h.up j (hj.trans hJ) hg
  back hj hg := h.back (hj.trans hJ) hg

/-- The global registers of a digit request fit: the up procedure runs from them. -/
theorem MovedHyp.width_write_le (h : MovedHyp S P w W G a pl Ok get set mv ℓ e K nM J)
    {g : List ℕ} (hg : Ok g) {j : ℕ} (hj : j ≤ J) : width (write g pl j) ≤ G := by
  obtain ⟨hS, hpre, -, -⟩ := h.up j hj hg
  obtain ⟨_, hr, -⟩ := hS hpre _ rfl
  exact hr.fits_start.1

/-- The hypotheses hold for any digit procedure: they do not mention it. -/
theorem MovedHyp.digit {d : ℕ} (h : MovedHyp S P w W G a pl Ok get set mv ℓ e K nM J) :
    MovedHyp S P w W G { a with digit := d } pl Ok get set mv ℓ e K nM J where
  line := h.line
  line_lt := h.line_lt
  up := h.up
  back := h.back

/-- The hypotheses can hold with base global registers: the move always fails, the up procedure
is the empty program `skip` on the line `[0, 0]`, and the places are bounded by `J = 0`. -/
example : MovedHyp (σ := ℕ) ⟨fun _ _ _ => True, fun _ g _ g' v => g' = g ∧ v = 0, fun _ _ _ => 0⟩
    ⟨[], []⟩ [] (width [0, 0]) (width [0, 0]) ⟨0, 0, 0, 0, 0⟩ 0 (· = [0, 0]) (fun _ => 0)
    (fun g _ => g) (fun _ => none) 0 0 1 0 0 where
  line j hj hg := by
    obtain rfl : j = 0 := by omega
    subst hg
    exact ⟨rfl, rfl⟩
  line_lt := by omega
  up j hj hg := by
    obtain rfl : j = 0 := by omega
    subst hg
    refine ⟨fun _ x hx => ⟨x, hx ▸ .skip ⟨le_rfl, le_rfl⟩, ?_⟩, trivial, le_rfl, fun _ _ h => h⟩
    subst hx
    exact ⟨rfl, rfl⟩
  back _ _ h := nomatch h

/-- The cost of a waiting frame of `movedBody` and `probeBody`: four registers with values at
most `K + 12`, plus one. -/
abbrev movedCost (K : ℕ) : ℕ := 4 * (2 * (encNat (K + 12)).length + 1) + 1

/-- A frame of at most four registers with values at most `K + 12`. -/
private theorem width_frame {K : ℕ} {r : List ℕ} (hl : r.length ≤ 4) (h : ∀ v ∈ r, v ≤ K + 12) :
    width r ≤ 4 * (2 * (encNat (K + 12)).length + 1) :=
  width_le_of_le h (Nat.mul_le_mul_right _ hl)

/-- A load to an explicit end state. -/
private theorem runs_load_to {i j n : ℕ} {g r r' : List ℕ} (h₁ : Fits W G (g, r))
    (h₂ : Fits W G (g, r')) (h : write r i (g.getD j 0) = r') :
    P.Runs w W G (.load i j) (g, r) n (g, r') := h ▸ .load h₁ (h ▸ h₂)

/-- A call that meets its specification, with the width of its value bounded. -/
private theorem runs_call_of_call {p m i n V : ℕ} {g r vals : List ℕ} {args : List Expr}
    {Q : List ℕ → ℕ → Prop} (hC : S.Call P w W G p g vals m Q)
    (hargs : args.map (·.eval r) = vals) (hfit : Fits W G (g, r)) (hn : width r + 1 + m ≤ n)
    (hV : ∀ g' v, Q g' v → v ≤ V) (hW : ∀ v ≤ V, width (write r i v) ≤ W) :
    ∃ g' v, P.Runs w W G (.call i p args) (g, r) n (g', write r i v) ∧ Q g' v := by
  obtain ⟨hS, hpre, hneed, hQ⟩ := hC
  subst hargs
  obtain ⟨⟨g', r'⟩, hr, hq⟩ := hS hpre _ rfl
  have hq' := hQ _ _ hq
  exact ⟨g', _, .call hfit hr ⟨hr.fits_end.1, hW _ (hV _ _ hq')⟩ (by omega), hq'⟩

/-- The first three statements of both bodies: load the line and move. If the move fails the
global registers are unchanged and local register `2` holds `0`; otherwise the cursor is moved and
local register `2` holds the token plus one. -/
private theorem runs_load_up (h : MovedHyp S P w W G a pl Ok get set mv ℓ e K nM J)
    (hW : 4 * (2 * (encNat (K + 12)).length + 1) ≤ W) {g : List ℕ} (hg : Ok g) {t n : ℕ}
    (ht : t ≤ J) (hn : movedCost K + nM ≤ n) :
    ∃ g' v, (∀ s x', P.Runs w W G s (g', [ℓ, e, v]) n x' →
      P.Runs w W G (.seq (.load 0 a.lr) (.seq (.load 1 a.er)
        (.seq (.call 2 a.up [.reg 0, .reg 1]) s))) (write g pl t, []) n x') ∧ width g' ≤ G ∧
      match mv (get g) with
      | none => g' = write g pl t ∧ v = 0
      | some (u, z) => g' = write (set g z) pl t ∧ v = u + 1 ∧ u < K := by
  obtain ⟨hℓ, he⟩ := h.line t ht hg
  obtain ⟨hℓK, heK⟩ := h.line_lt
  have hG := h.width_write_le hg ht
  have hcost : movedCost K = 4 * (2 * (encNat (K + 12)).length + 1) + 1 := rfl
  have hf : ∀ r : List ℕ, r.length ≤ 4 → (∀ v ∈ r, v ≤ K + 12) → Fits W G (write g pl t, r) :=
    fun r hl hr => ⟨hG, (width_frame hl hr).trans hW⟩
  have hl₁ : P.Runs w W G (.load 0 a.lr) (write g pl t, []) n (write g pl t, [ℓ]) :=
    runs_load_to (hf [] (by simp) (by simp)) (hf [ℓ] (by simp) (by bound_entries))
      (by simp [write, hℓ])
  have hl₂ : P.Runs w W G (.load 1 a.er) (write g pl t, [ℓ]) n (write g pl t, [ℓ, e]) :=
    runs_load_to (hf [ℓ] (by simp) (by bound_entries)) (hf [ℓ, e] (by simp) (by bound_entries))
      (by simp [write, he])
  have hw₂ : width [ℓ, e] ≤ 4 * (2 * (encNat (K + 12)).length + 1) :=
    width_frame (by simp) (by bound_entries)
  obtain ⟨g', v, hr, hq⟩ := runs_call_of_call (i := 2) (V := K + 12) (n := n)
    (args := [.reg 0, .reg 1]) (r := [ℓ, e]) (h.up t ht hg) rfl (hf _ (by simp) (by bound_entries))
    (by omega) (fun g' v hq => by split at hq <;> omega)
    (fun v hv => by simpa [write] using (width_frame (K := K) (r := [ℓ, e, v]) (by simp)
      (by bound_entries)).trans hW)
  refine ⟨g', v, fun _ _ hs => .seq hl₁ (.seq hl₂ (.seq (by simpa [write] using hr) hs)),
    hr.fits_end.1, hq⟩

/-- **The digit at a moved cursor.** If the body at `self` is `movedBody a`, the move procedures
meet `Turing.CounterProgram.WithCalls.Digits.MovedHyp` and the procedure at `a.digit` answers
the digits `y` at the global registers after a successful move, then `self` answers the digits
of `y` after the move `mv` of the cursor, or zero if it fails. -/
theorem movedBody_digitProc {self D b : ℕ} {y : List ℕ → ℕ → ℤ}
    (hb : P.body self = movedBody a) (h : MovedHyp S P w W G a pl Ok get set mv ℓ e K nM J)
    (hd : DigitProc P w W G pl a.digit (MovedOk Ok get set mv) y J D b)
    (hy : ∀ g, MovedOk Ok get set mv g → IsSignedStream (y g))
    (hW : 4 * (2 * (encNat (K + 12)).length + 1) ≤ W) :
    DigitProc P w W G pl self Ok (fun g j => (mv (get g)).elim 0 fun r => y (set g r.2) j) J D
      (max b nM + movedCost K) := by
  intro g hg t ht _ rfl
  rw [hb]
  obtain ⟨hℓK, heK⟩ := h.line_lt
  set n := D * t + (max b nM + movedCost K)
  have hcost : movedCost K = 4 * (2 * (encNat (K + 12)).length + 1) + 1 := rfl
  have hGt := h.width_write_le hg ht
  have hf : ∀ {g'} r, width g' ≤ G → r.length ≤ 4 → (∀ v ∈ r, v ≤ K + 12) → Fits W G (g', r) :=
    fun r hg' hl hr => ⟨hg', (width_frame hl hr).trans hW⟩
  obtain ⟨g₁, v, hr₁, hG₁, hq₁⟩ := runs_load_up h hW hg ht (n := n) (by omega)
  rcases hmv : mv (get g) with _ | ⟨u, z⟩
  · rw [hmv] at hq₁
    obtain ⟨rfl, rfl⟩ := hq₁
    have ha : P.Runs w W G (.assign 0 (.const 6)) (write g pl t, [ℓ, e, 0]) n
        (write g pl t, [6, e, 0]) :=
      runs_assign_eq (hf _ hG₁ (by simp) (by bound_entries))
        (hf _ hG₁ (by simp) (by bound_entries)) (by simp [write, Expr.eval])
    exact ⟨_, hr₁ _ _ (.ite_lt (by simp [List.getD_cons_succ, List.getD_cons_zero]) ha), rfl,
      by simp [List.getD_cons_zero, code, hmv]⟩
  rw [hmv] at hq₁
  obtain ⟨rfl, rfl, huK⟩ := hq₁
  have hm : MovedOk Ok get set mv (set g z) := ⟨g, u, z, hg, hmv, rfl⟩
  set c := code (y (set g z) t)
  have hc : c ≤ K + 12 := (code_le (hy _ hm t)).trans (by omega)
  have hw₃ := width_frame (K := K) (r := [ℓ, e, u + 1]) (by simp) (by bound_entries)
  have hw₄ := width_frame (K := K) (r := [ℓ, e, u + 1, c]) (by simp) (by bound_entries)
  have hdig : P.Runs w W G (.call 3 a.digit []) (write (set g z) pl t, [ℓ, e, u + 1]) n
      (write (set g z) pl t, [ℓ, e, u + 1, c]) := by
    have := hd.runs_call (i := 3) (r := [ℓ, e, u + 1]) (n := n) hm ht (hw₃.trans hW)
      (by simpa [write] using hw₄.trans hW) (by omega)
    simpa [write] using this
  obtain ⟨g₂, v₂, hr₂, hq₂⟩ := runs_call_of_call (i := 2) (V := K + 12) (n := n)
    (args := [.reg 0, .reg 1, .sub (.reg 2) (.const 1)]) (r := [ℓ, e, u + 1, c])
    (h.back (j := t) ht hg hmv)
    (by simp [Expr.eval, List.getD_cons_zero, List.getD_cons_succ])
    (hf _ hG₁ (by simp) (by bound_entries))
    (by omega) (fun g' v hq => by have := hq.2; omega)
    (fun v hv => by simpa [write] using (width_frame (K := K) (r := [ℓ, e, v, c]) (by simp)
      (by bound_entries)).trans hW)
  obtain ⟨rfl, hv₂⟩ := hq₂
  have ha : P.Runs w W G (.assign 0 (.reg 3)) (write g pl t, write [ℓ, e, u + 1, c] 2 v₂) n
      (write g pl t, [c, e, v₂, c]) :=
    have h₄ := hf (g' := write g pl t) [ℓ, e, v₂, c] hGt (by simp) (by bound_entries)
    runs_assign_eq (by simpa [write] using h₄) (hf _ hGt (by simp) (by bound_entries))
      (by simp [write, Expr.eval, List.getD_cons_succ, List.getD_cons_zero])
  refine ⟨_, hr₁ _ _ (.ite_ge (by simp [List.getD_cons_succ, List.getD_cons_zero])
    (.seq hdig (.seq hr₂ ha))), rfl, by simp [List.getD_cons_zero, c, hmv]⟩

/-- **The digit at the start cursor after a probe.** If the body at `self` is `probeBody a`, the
move procedures meet `Turing.CounterProgram.WithCalls.Digits.MovedHyp` and the procedure at
`a.digit` answers the digits `y` where the move succeeds, then `self` answers the digits of `y`
where the move succeeds, and zero elsewhere. -/
theorem probeBody_digitProc {self D b : ℕ} {y : List ℕ → ℕ → ℤ}
    (hb : P.body self = probeBody a) (h : MovedHyp S P w W G a pl Ok get set mv ℓ e K nM J)
    (hd : DigitProc P w W G pl a.digit (fun g => Ok g ∧ (mv (get g)).isSome) y J D b)
    (hy : ∀ g, Ok g → (mv (get g)).isSome → IsSignedStream (y g))
    (hW : 4 * (2 * (encNat (K + 12)).length + 1) ≤ W) :
    DigitProc P w W G pl self Ok (fun g j => (mv (get g)).elim 0 fun _ => y g j) J D
      (max b nM + movedCost K) := by
  intro g hg t ht _ rfl
  rw [hb]
  obtain ⟨hℓK, heK⟩ := h.line_lt
  have hcost : movedCost K = 4 * (2 * (encNat (K + 12)).length + 1) + 1 := rfl
  have hf : ∀ {g'} r, width g' ≤ G → r.length ≤ 4 → (∀ v ∈ r, v ≤ K + 12) → Fits W G (g', r) :=
    fun r hg' hl hr => ⟨hg', (width_frame hl hr).trans hW⟩
  have hGt := h.width_write_le hg ht
  obtain ⟨g₁, v, hr₁, hG₁, hq₁⟩ := runs_load_up h hW hg ht
    (n := D * t + (max b nM + movedCost K)) (by omega)
  rcases hmv : mv (get g) with _ | ⟨u, z⟩
  · rw [hmv] at hq₁
    obtain ⟨rfl, rfl⟩ := hq₁
    have ha : P.Runs w W G (.assign 0 (.const 6)) (write g pl t, [ℓ, e, 0])
        (D * t + (max b nM + movedCost K)) (write g pl t, [6, e, 0]) :=
      runs_assign_eq (hf _ hG₁ (by simp) (by bound_entries))
        (hf _ hG₁ (by simp) (by bound_entries)) (by simp [write, Expr.eval])
    exact ⟨_, hr₁ _ _ (.ite_lt (by simp [List.getD_cons_succ, List.getD_cons_zero]) ha), rfl,
      by simp [List.getD_cons_zero, code, hmv]⟩
  rw [hmv] at hq₁
  obtain ⟨rfl, rfl, huK⟩ := hq₁
  obtain ⟨g₂, v₂, hr₂, hq₂⟩ := runs_call_of_call (i := 2) (V := K + 12)
    (n := D * t + (max b nM + movedCost K)) (args := [.reg 0, .reg 1, .sub (.reg 2) (.const 1)])
    (r := [ℓ, e, u + 1]) (h.back (j := t) ht hg hmv)
    (by simp [Expr.eval, List.getD_cons_zero, List.getD_cons_succ])
    (hf _ hG₁ (by simp) (by bound_entries))
    (by have := width_frame (K := K) (r := [ℓ, e, u + 1]) (by simp) (by bound_entries); omega)
    (fun g' v hq => by have := hq.2; omega)
    (fun v hv => by simpa [write] using (width_frame (K := K) (r := [ℓ, e, v]) (by simp)
      (by bound_entries)).trans hW)
  obtain ⟨rfl, hv₂⟩ := hq₂
  have hs : (mv (get g)).isSome := by simp [hmv]
  have hc : code (y g t) ≤ K + 12 := (code_le (hy g hg hs t)).trans (by omega)
  have hdig := hd.runs_call (i := 0) (r := [ℓ, e, v₂]) (n := D * t + (max b nM + movedCost K))
    ⟨hg, hs⟩ ht (hf _ hGt (by simp) (by bound_entries)).2
    (by simpa [write] using (hf (g' := write g pl t) [code (y g t), e, v₂] hGt
      (by simp) (by bound_entries)).2)
    (by have := width_frame (K := K) (r := [ℓ, e, v₂]) (by simp) (by bound_entries); omega)
  refine ⟨_, hr₁ _ _ (.ite_ge (by simp [List.getD_cons_succ, List.getD_cons_zero])
    (.seq (by simpa [write] using hr₂) hdig)), ?_, ?_⟩
  · simp
  · simp [hmv, write, List.getD_cons_zero]

end Turing.CounterProgram.WithCalls.Digits
