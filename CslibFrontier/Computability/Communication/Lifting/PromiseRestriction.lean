/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.TagEnergy
import CslibFrontier.Foundations.Data.Finset.ExpectResample

/-!
# Fixing a small set of paired addresses

An eight-bit address can be viewed as four pairs or as two groups of four.
Interleaving takes the addresses on a selected set of coordinates from the
paired representation, and all other addresses from the grouped representation.
This preserves the uniform distribution. A single choice of the selected set
makes every block's expected smoothed influence small throughout a given family.
-/

public section

namespace Cslib.Communication.Lifting

open Finset BitString
open scoped BigOperators

/-- Each address consists of four pairs of bits. -/
abbrev PairedRow (ι : Type*) := (ι × Fin 4) × Bool → Bool

/-- Use the paired row on `I` and the grouped row elsewhere. -/
@[expose] def interleave {ι : Type*} [DecidableEq ι] (I : Finset ι) (a : PairedRow ι)
    (x : RowBit ι → Bool) (p : RowBit ι) : Bool :=
  if p.coord ∈ I then a ((p.coord, p.position), p.group) else x p

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def groupedRow (ι : Type*) : PairedRow ι ≃ (RowBit ι → Bool) where
  toFun a p := a ((p.coord, p.position), p.group)
  invFun x p := x ⟨p.1.1, p.2, p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Interleaving independent uniform rows yields a uniform row. -/
theorem expect_interleave (I : Finset ι) (f : (RowBit ι → Bool) → ℝ) :
    (𝔼 a, 𝔼 x, f (interleave I a x)) = 𝔼 y, f y := by
  let J : Finset (RowBit ι) := univ.filter fun p => p.coord ∈ I
  calc
    _ = 𝔼 a, 𝔼 x, f (J.piecewise a x) := by
      refine Fintype.expect_equiv (groupedRow ι) _ _ fun a => ?_
      refine expect_congr rfl fun x _ => congrArg f ?_
      funext p
      simp [interleave, piecewise, J, groupedRow]
    _ = _ := Fintype.expect_expect_piecewise J f

/-- A single small set of paired addresses makes every expected smoothed
influence at most `ξ` for every member of the given family. -/
theorem exists_interleave {T : Type*} (H : Finset T)
    (f : T → (RowBit ι → Bool) → ℝ) (hf : ∀ t ∈ H, ∀ x, f t x ∈ Set.Icc 0 1)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ I : Finset ι, (I.card : ℝ) * ξ ≤ 4 * (H.card : ℝ) ∧
      ∀ t ∈ H, ∀ i, (𝔼 a, tagInf (fun x => f t (interleave I a x)) i) ≤ ξ := by
  obtain ⟨I, hI, hinf⟩ := exists_small_blockInf RowBit.coord (θ := 3 / 4) (C := 4)
    (by norm_num [Set.mem_Icc]) (by norm_num) H f hf hξ.le
  refine ⟨I, hI, fun t ht i => le_trans ?_ (hinf t ht i)⟩
  exact le_of_eq (Fintype.expect_equiv (groupedRow ι) _ _ fun _ => rfl)

end Cslib.Communication.Lifting
