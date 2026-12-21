/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.PredecessorTour
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsTriple

/-!
# Moves of levels as the move of a nested capped digit

The nested capped digit (`Turing.CounterProgram.WithCalls.cap_holdsAt`) calls a move procedure
specified by a move `up d` of cursors at each level `d`
(`Turing.CounterProgram.WithCalls.CapHyp`). This file derives these move hypotheses from a
family of moves `Mv d` that are partial bijections on the legal cursors `Lb`: if the procedure
makes the move `Mv d` in either direction at level `d`
(`Turing.CounterProgram.WithCalls.MovesAs`), it meets the hypotheses with
`up d := Mv d` on legal cursors (`Turing.CounterProgram.WithCalls.legalUp`). The level lives
in the global registers, as a part of `Cur d g x`, so a procedure that runs the tour of the level
held there makes a different move at each level, for example the capped move
`Turing.CounterProgram.WithCalls.Tour.capMove` of a different tour.

## Main definitions

* `Turing.CounterProgram.WithCalls.MovesAs`: a procedure makes the moves `Mv d` at level `d`.
* `Turing.CounterProgram.WithCalls.legalUp`: the forward moves on legal cursors.

## Main results

* `Turing.CounterProgram.WithCalls.MovesAs.up_pre`,
  `Turing.CounterProgram.WithCalls.MovesAs.up_post`,
  `Turing.CounterProgram.WithCalls.MovesAs.down_pre`,
  `Turing.CounterProgram.WithCalls.MovesAs.down_post`: the fields `up_pre`, `up_post`, `down_pre`
  and `down_post` of `Turing.CounterProgram.WithCalls.CapHyp`.
-/

public section

namespace Turing.CounterProgram.WithCalls

variable {σ : Type*}

/-- The procedure `M` makes the move `Mv d` at level `d < J`: from a cursor `x` at level `d`, on
the arguments `[e, a]` with `e ≤ 1` and `a < K`, its precondition holds within the budget `n`,
and it returns `Move.tok` and leaves the cursor `Move.cur` at level `d`, if that is legal. -/
@[expose] def MovesAs (SM : Spec) (M J K n : ℕ) (Cur : ℕ → List ℕ → σ → Prop) (Lb : σ → Prop)
    (Mv : ℕ → Move σ) : Prop :=
  ∀ {d g x e a}, Cur d g x → d < J → e ≤ 1 → a < K →
    (SM.pre M g [e, a] ∧ SM.need M g [e, a] ≤ n) ∧
    ∀ {g' v}, SM.post M g [e, a] g' v →
      (Lb (Move.cur x ((Mv d).go e a x)) → Cur d g' (Move.cur x ((Mv d).go e a x))) ∧
        v = Move.tok ((Mv d).go e a x)

/-- The forward moves `Mv d` on the legal cursors `Lb` only. -/
@[expose] noncomputable def legalUp (Lb : σ → Prop) (Mv : ℕ → Move σ) (d p : ℕ) (x : σ) :
    Option (ℕ × σ) :=
  open Classical in if Lb x then (Mv d).up p x else none

namespace MovesAs

variable {SM : Spec} {M J K n : ℕ} {Cur : ℕ → List ℕ → σ → Prop} {Lb : σ → Prop}
  {Mv : ℕ → Move σ} (hS : MovesAs SM M J K n Cur Lb Mv)
  (hL : ∀ {d g x}, Cur d g x → Lb x) (hMv : ∀ d < J, (Mv d).Valid K Lb)
include hS

theorem up_pre {d : ℕ} {g : List ℕ} {x : σ} {p : ℕ} (hx : Cur d g x) (hd : d < J) (hp : p < K) :
    SM.pre M g [0, p] ∧ SM.need M g [0, p] ≤ n :=
  (hS hx hd (Nat.zero_le 1) hp).1

include hL hMv in
theorem up_post {d : ℕ} {g : List ℕ} {x : σ} {p : ℕ} {g' : List ℕ} {v : ℕ} (hx : Cur d g x)
    (hd : d < J) (hp : p < K) (hpost : SM.post M g [0, p] g' v) :
    match legalUp Lb Mv d p x with
    | none => v = 0 ∧ Cur d g' x
    | some (q, y) => v = q + 1 ∧ q < K ∧ Cur d g' y := by
  have hLx := hL hx
  obtain ⟨hC, hv⟩ := (hS hx hd (Nat.zero_le 1) hp).2 hpost
  simp only [Move.go, ↓reduceIte] at hC hv
  simp only [legalUp, hLx, ↓reduceIte]
  cases hu : (Mv d).up p x with
  | none =>
    simp only [hu, Move.tok, Move.cur] at hC hv
    exact ⟨hv, hC hLx⟩
  | some r =>
    obtain ⟨q, y⟩ := r
    simp only [hu, Move.tok, Move.cur] at hC hv
    obtain ⟨hq, hy, -⟩ := (hMv d hd).up_eq hp hLx hu
    exact ⟨hv, hq, hC hy⟩

include hMv in
theorem down_pre {d : ℕ} {g : List ℕ} {x y : σ} {p q : ℕ} (hy : Cur d g y) (hd : d < J)
    (hp : p < K) (hu : legalUp Lb Mv d p x = some (q, y)) :
    SM.pre M g [1, q] ∧ SM.need M g [1, q] ≤ n := by
  by_cases hx : Lb x
  · simp only [legalUp, hx, ↓reduceIte] at hu
    exact (hS hy hd le_rfl ((hMv d hd).up_eq hp hx hu).1).1
  · simp [legalUp, hx] at hu

include hMv in
theorem down_post {d : ℕ} {g : List ℕ} {x y : σ} {p q : ℕ} {g' : List ℕ} {v : ℕ}
    (hy : Cur d g y) (hd : d < J) (hp : p < K) (hu : legalUp Lb Mv d p x = some (q, y))
    (hpost : SM.post M g [1, q] g' v) : Cur d g' x ∧ v ≤ K := by
  by_cases hx : Lb x
  · simp only [legalUp, hx, ↓reduceIte] at hu
    obtain ⟨hq, -, hdn⟩ := (hMv d hd).up_eq hp hx hu
    obtain ⟨hC, hv⟩ := (hS hy hd le_rfl hq).2 hpost
    simp only [Move.go, one_ne_zero, ↓reduceIte, hdn, Move.tok, Move.cur] at hC hv
    exact ⟨hC hx, by omega⟩
  · simp [legalUp, hx] at hu

end MovesAs

end Turing.CounterProgram.WithCalls
