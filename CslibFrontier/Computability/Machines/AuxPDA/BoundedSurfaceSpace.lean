/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.AuxPDA.BoundedSurface
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

/-!
# Native numeric queries on bounded AuxPDA surfaces

The finite surface encoding has one ternary digit per work-tape cell. The binary surface count
can therefore be computed within a budget covering the window radius and the binary input
length for a fixed machine. The same arithmetic supports field extraction and empty-stack
acceptance from a binary surface ID.
-/

public section

namespace Turing.AuxPDA

open MultiTapeTM MultiTapeTM.ComputableInSpace

private theorem workTapeRadix_inSpace {α : Type} {enc : α ↪ List Bool} {s budget : α → ℕ}
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => 3 ^ (2 * s x + 1)) enc encNat budget :=
  budget_natPow_constBase 3 (budget_natSucc (budget_natMul (budget_const 2) hs))
    (BigOLe.trans (.of_le_linear 2 1 fun _ => le_rfl) hRadius)

/-- Compute the exact surface count with a budget covering the radius and the binary input
length. The tape count, state count and stack alphabet size are fixed. -/
theorem boundedSurfaceCard_inSpace {α : Type} {enc : α ↪ List Bool}
    {n s budget : α → ℕ} (stackSize stateCount tapes : ℕ)
    (hn : ComputableInSpace n enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => boundedSurfaceCard stackSize stateCount tapes (n x) (s x))
      enc encNat budget := by
  have hwords := workTapeRadix_inSpace hs hRadius
  unfold boundedSurfaceCard
  fun_prop

/-- Framed binary encodings of the six surface digits. -/
enc_structure encBoundedSurfaceDigits : BoundedSurfaceDigits where
  inputPos : encNat, state : encNat, workPositions : encNat, workContents : encNat,
  top : encNat, output : encNat

/-- Decode a binary surface ID within a budget covering the ID and the window radius. -/
theorem boundedSurfaceDigits_inSpace {α : Type} {enc : α ↪ List Bool}
    {s index budget : α → ℕ} (stackSize stateCount tapes : ℕ)
    (hi : ComputableInSpace index enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => boundedSurfaceDigits stackSize stateCount tapes (s x) (index x))
      enc encBoundedSurfaceDigits budget := by
  have hwords := workTapeRadix_inSpace hs hRadius
  simp only [boundedSurfaceDigits]
  apply encBoundedSurfaceDigits_mk_budget <;> fun_prop

/-- Recognize an accepting empty-stack surface from its binary ID within the decoder's budget. -/
theorem boundedSurfaceDigits_acceptsEmpty_inSpace {α : Type} {enc : α ↪ List Bool}
    {s index budget : α → ℕ} (stackSize stateCount tapes : ℕ)
    (hi : ComputableInSpace index enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace
      (fun x => (boundedSurfaceDigits stackSize stateCount tapes (s x) (index x)).acceptsEmpty)
      enc encBool budget := by
  have hd := boundedSurfaceDigits_inSpace stackSize stateCount tapes hi hs hRadius
  have hstate := budget_natIsZero (encBoundedSurfaceDigits_state_budget hd)
  have hstack := budget_natIsZero (encBoundedSurfaceDigits_top_budget hd)
  have hout := budget_natEq (encBoundedSurfaceDigits_output_budget hd) (budget_const 1)
  exact budget_boolAnd (budget_boolAnd hstate hstack) hout

/-- Read a selected work-head offset within the supplied workspace budget. -/
theorem BoundedSurfaceDigits.workHead_inSpace {α : Type} {enc : α ↪ List Bool}
    {d : α → BoundedSurfaceDigits} {s budget : α → ℕ} {k : ℕ} (i : Fin k)
    (hd : ComputableInSpace d enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpace s enc encNat budget) :
    ComputableInSpace (fun x => (d x).workHead k (s x) i.val) enc encNat budget := by
  have hpos := encBoundedSurfaceDigits_workPositions_budget hd
  simp only [BoundedSurfaceDigits.workHead, Cslib.Radix.digit_eq_div_pow_mod]
  fun_prop

/-- Read a selected work symbol within the supplied workspace budget. Only powers whose exponent
is bounded by the window width are used to extract the ternary digit. -/
theorem BoundedSurfaceDigits.workSymbol_inSpace {α : Type} {enc : α ↪ List Bool}
    {d : α → BoundedSurfaceDigits} {s budget : α → ℕ} {k : ℕ} (i : Fin k)
    (hd : ComputableInSpace d enc encBoundedSurfaceDigits budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => (d x).workSymbol k (s x) i.val) enc encNat budget := by
  have hwords := workTapeRadix_inSpace hs hRadius
  have hcontents := encBoundedSurfaceDigits_workContents_budget hd
  have htape : ComputableInSpace (fun x =>
      Cslib.Radix.digit (3 ^ (2 * s x + 1)) (d x).workContents (k - 1 - i.val))
      enc encNat budget := by
    simp only [Cslib.Radix.digit_eq_div_pow_mod]
    fun_prop
  have hhead := BoundedSurfaceDigits.workHead_inSpace i hd hs
  have hpow := budget_natPow_constBase 3 (budget_natSub (budget_natMul (budget_const 2) hs) hhead)
    (BigOLe.trans (.of_le_linear 2 0 fun x => by
      simpa only [Nat.add_zero] using Nat.sub_le (2 * s x) ((d x).workHead k (s x) i.val)) hRadius)
  simp only [BoundedSurfaceDigits.workSymbol, Cslib.Radix.digit_eq_div_pow_mod] at htape ⊢
  exact budget_natMod (budget_natDiv htape hpow) (budget_const 3)

end Turing.AuxPDA
