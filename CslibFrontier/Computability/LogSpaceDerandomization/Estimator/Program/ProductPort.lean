/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.PortDigits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Moved
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Product

/-!
# The product of a product line as a counter program with calls

A product line of a descriptor reads its left row at the cursor `x` and its right row at the
position `z` that the port of the left row reaches from `x` (`Desc.lineDigits`): the product
of the two rows, or the zero stream if the port has no position. Here the core of this read, the
digits of the product of the two rows (`NumExpr.digits` of `.mul (.leaf false) (.leaf true)`),
is a digit procedure of a counter program with calls (`Turing.CounterProgram.WithCalls`), from

* the *up* and *back* procedures of a move (`Turing.CounterProgram.WithCalls.Digits.MovedHyp`),
  which move the cursor in the global registers through the port of the left row to its position,
  with a token, and back with the token, called on the numbers of the line in two global
  registers;
* digit procedures of the left row at the cursor and of the right row at the moved cursor.

The procedures are composed of `probeBody` (is there a position?), the product of digit streams
`prodBody`, and `movedBody` (the right row at the position, then back). The cursor is never kept
in a local register: every waiting frame has a width bounded by the token bound `K` and the place,
so with operands of budget `D * t + b` the product has budget
`D * t + (max b nM + 2 * movedCost K + 16 * D + 2000)`, where `nM` is the budget of a move
procedure. A product whose right row is again read through a product thus costs a constant more
per level.

The positions are those of the reads (`DescriptorRead.position`). For the reads built budget by
budget (`cappedReads`), they are the capped positions `cappedPos` (`cappedReads_position`,
`cappedPositionRead_ofTask`); at a row of correction kind, the left factor of a product, the move
is then the move of the line along the lower row (`lowUpBody`, `lowBackBody` in
`Estimator/Program/LowerMove`), whose calling conventions `MovedHyp` follows.

## Main definitions

* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.ProductPortIdx`: the numbers of
  the procedures.

## Main results

* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.productPort_digitProc`: the
  procedure answers the digits of the product of the left row at the cursor and the right row at the
  position of the left port.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Turing Turing.CounterProgram.WithCalls
  Turing.CounterProgram.WithCalls.Digits

/-- The numbers of the procedures of the product of a product line: the procedure itself, the
product of the two operands, the right operand at the moved cursor, the up and back procedures of
the move, the digit procedures of the left and the right row, and the global registers of the
numbers of the line. -/
structure ProductPortIdx where
  /-- The procedure itself: a probe of the move, then the product. -/
  self : ℕ
  /-- The product of the left row and the right operand. -/
  prod : ℕ
  /-- The right row at the moved cursor. -/
  mid : ℕ
  /-- The move through the left port, on the numbers of the line. -/
  up : ℕ
  /-- The move back, on the numbers of the line and the token. -/
  back : ℕ
  /-- The digits of the left row at the cursor. -/
  left : ℕ
  /-- The digits of the right row at the cursor. -/
  right : ℕ
  /-- The global register of the first number of the line. -/
  lr : ℕ
  /-- The global register of the second number of the line. -/
  er : ℕ

variable {m : ℕ} {P : Turing.CounterProgram.WithCalls} {w : List Bool} {W G : ℕ}

/-- **The product of a product line as a digit procedure.** Let the program have the bodies of
the product at the numbers `a`, up and back procedures that meet
`Turing.CounterProgram.WithCalls.Digits.MovedHyp` with the move `up` of cursors, whose targets
are the positions `read.position rL` of the left port, and digit procedures of the left row `rL`
at the cursor and of the right row `rR` at the cursor, with values in `[-1, 1]`. Then procedure
`a.self` answers the digits of the product of the left row at the cursor `x` and the right row at
the position of the left port, or zero if there is none, at the places up to `J'` with
`J' + 16 ≤ J`. -/
theorem productPort_digitProc {read : DescriptorRead m} {rL rR : RowCallData m} {a : ProductPortIdx}
    {pl J J' D b B ℓ e K nM : ℕ} {Ok : List ℕ → Prop} {get : List ℕ → ℕ}
    {set : List ℕ → ℕ → List ℕ} {up : ℕ → Option (ℕ × ℕ)} {S : Spec}
    (hself : P.body a.self = probeBody ⟨a.up, a.back, a.prod, a.lr, a.er⟩)
    (hprod : P.body a.prod = prodBody pl a.left a.mid)
    (hmid : P.body a.mid = movedBody ⟨a.up, a.back, a.right, a.lr, a.er⟩)
    (hM : MovedHyp S P w W G ⟨a.up, a.back, a.right, a.lr, a.er⟩ pl Ok get set up ℓ e K nM J)
    (hup : ∀ g, Ok g → (up (get g)).map Prod.snd = read.position rL (get g))
    (hget : ∀ g z, get (set g z) = z)
    (hL : DigitProc P w W G pl a.left (fun g => Ok g ∧ (up (get g)).isSome)
      (fun g j => (read.row rL (get g) j).val) J D b)
    (hR : DigitProc P w W G pl a.right (MovedOk Ok get set up)
      (fun g j => (read.row rR (get g) j).val) J D b)
    (hvL : ∀ g, Ok g → |streamVal fun j => (read.row rL (get g) j).val| ≤ 1)
    (hvR : ∀ g z, Ok g → read.position rL (get g) = some z →
      |streamVal fun j => (read.row rR z j).val| ≤ 1)
    (hWK : 4 * (2 * (MultiTapeTM.encNat (K + 12)).length + 1) ≤ W)
    (hW : 16 * (2 * B + 1) ≤ W) (hD : 8 ≤ D) (hB : J / 4 + 24 ≤ B) (hJ : J' + 16 ≤ J) :
    DigitProc P w W G pl a.self Ok (fun g j =>
      (((read.position rL (get g)).map fun z =>
        NumExpr.digits (fun b => if b then read.row rR z else read.row rL (get g))
          (.mul (.leaf false) (.leaf true)) j).getD zeroDig).val) J' D
      (max b nM + 2 * movedCost K + 16 * D + 2000) := by
  obtain ⟨xM, hxM⟩ : ∃ xM : List ℕ → ℕ → ℤ, xM = fun g j =>
      (up (get g)).elim 0 fun r => (read.row rR (get (set g r.2)) j).val := ⟨_, rfl⟩
  have hMs : ∀ g, IsSignedStream (xM g) := fun g j => by
    subst hxM
    dsimp only
    rcases up (get g) with _ | ⟨q, z⟩
    · simp [IsSignedDigit]
    · exact isSignedStream_val (read.row rR _) j
  have hMv : ∀ g, Ok g ∧ (up (get g)).isSome → |streamVal (xM g)| ≤ 1 := fun g hg => by
    obtain ⟨hg, hs⟩ := hg
    subst hxM
    have hpos := hup g hg
    rcases hu : up (get g) with _ | ⟨q, z⟩
    · simp [hu] at hs
    · rw [hu, Option.map_some] at hpos
      simpa [hu, hget] using hvR g z hg hpos.symm
  have hmidp := movedBody_digitProc hmid
    (hM.mono (Ok' := fun g => Ok g ∧ (up (get g)).isSome) fun _ h => h.1)
    (fun g ⟨g₀, u, z, h₀, hu, hg⟩ => hR g ⟨g₀, u, z, h₀.1, hu, hg⟩)
    (fun _ _ => isSignedStream_val _) hWK
  have hprodp := prodBody_digitProc (B := B) (J' := J') hprod
    (hL.mono (b' := max b nM + movedCost K) (by omega)) (hxM ▸ hmidp)
    (fun _ _ => isSignedStream_val _) (fun g _ => hMs g) (fun g hg => hvL g hg.1) hMv hD hW hB hJ
  have hself' := probeBody_digitProc hself ((hM.le (by omega : J' ≤ J)).digit (d := a.prod))
    hprodp (fun g hg hs => isSignedStream_diffDigit_mulApprox (isSignedStream_val _) (hMs g)
      (hvL g hg) (hMv g ⟨hg, hs⟩)) hWK
  have heq : ∀ g, Ok g → ∀ t,
      ((up (get g)).elim 0 fun _ =>
        diffDigit (mulApprox (fun j => (read.row rL (get g) j).val) (xM g)) t) =
      (((read.position rL (get g)).map fun z =>
        NumExpr.digits (fun b => if b then read.row rR z else read.row rL (get g))
          (.mul (.leaf false) (.leaf true)) t).getD zeroDig).val := by
    intro g hg t
    have hpos := hup g hg
    rcases hu : up (get g) with _ | ⟨q, z⟩
    · rw [hu] at hpos
      simp [← hpos, zeroDig]
    · rw [hu, Option.map_some] at hpos
      rw [← hpos, Option.map_some, Option.getD_some, Option.elim_some]
      simp only [NumExpr.digits, Bool.false_eq_true, ↓reduceIte, ofApprox, hxM, hu, hget,
        Option.elim_some]
      exact (toDig_val (isSignedStream_diffDigit_mulApprox (isSignedStream_val _)
        (isSignedStream_val _) (hvL g hg) (hvR g z hg hpos.symm) t)).symm
  exact fun g hg t ht => ((hself' g hg t ht).mono (by omega)).conseq (fun _ h => h) fun y hy =>
    ⟨hy.1, hy.2.trans (by beta_reduce; rw [heq g hg t])⟩

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
