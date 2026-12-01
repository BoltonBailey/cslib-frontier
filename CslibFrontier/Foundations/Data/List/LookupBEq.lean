/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Congruence of `List.lookup` and `List.contains` across lawful `BEq` instances

Provides `List.lookup_beq_congr` and `List.contains_beq_congr`, allowing callers to swap between
equivalent `BEq` instances (such as `List.instBEq`, `instBEqProd`, and `instBEqOfDecidableEq`)
whenever both satisfy `LawfulBEq`.
-/

public section

namespace List

/-- Looking up a key in an association list does not depend on which lawful `BEq` instance is
used. -/
theorem lookup_beq_congr {α β : Type} (inst₁ : BEq α) [hL₁ : @LawfulBEq α inst₁]
    (inst₂ : BEq α) [hL₂ : @LawfulBEq α inst₂] (k : α) (l : List (α × β)) :
    @List.lookup α β inst₁ k l = @List.lookup α β inst₂ k l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    have hbeq : @BEq.beq α inst₁ k hd.1 = @BEq.beq α inst₂ k hd.1 :=
      Bool.eq_iff_iff.mpr
        ((@beq_iff_eq α inst₁ hL₁ k hd.1).trans (@beq_iff_eq α inst₂ hL₂ k hd.1).symm)
    simp only [List.lookup, hbeq, ih]

/-- Membership tests via `List.contains` do not depend on which lawful `BEq` instance is used. -/
theorem contains_beq_congr {α : Type} (inst₁ : BEq α) [hL₁ : @LawfulBEq α inst₁]
    (inst₂ : BEq α) [hL₂ : @LawfulBEq α inst₂] (l : List α) (x : α) :
    @List.contains α inst₁ l x = @List.contains α inst₂ l x :=
  Bool.eq_iff_iff.mpr ((@List.contains_iff_mem α inst₁ _ _ _).trans
    (@List.contains_iff_mem α inst₂ _ _ _).symm)

end List
