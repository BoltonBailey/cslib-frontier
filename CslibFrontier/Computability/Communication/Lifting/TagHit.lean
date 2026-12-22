/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.TagEnergy
public import CslibFrontier.Computability.Communication.Lifting.TagStep
import CslibFrontier.Computability.Communication.Lifting.TagFourth
import CslibFrontier.Computability.Communication.Lifting.RevealHit
import CslibFrontier.Foundations.Data.Finset.ExpectResample
import CslibFrontier.Foundations.Probability.CoordinateExpectation

/-!
# A one-sided hitting lemma for tagged bits

A row has two groups of four bits at each coordinate. A probe picks a group,
an offset and a proposed bit. This original lemma finds a row and a probe vector
in the supports of two bounded functions such that every proposed bit is correct.
Only the function on rows must have small smoothed influences.
-/

public section

namespace Cslib.Communication.Lifting

open Finset BitString
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Swapping each revealed bit with the row bit at its offset preserves the uniform law.
private theorem expect_tagMean (f : (RowBit ι → Bool) → ℝ) :
    (𝔼 u, tagMean f u) = 𝔼 x, f x := by
  let swap : (ι → Reveal) × (RowBit ι → Bool) → (ι → Reveal) × (RowBit ι → Bool) :=
    fun ⟨u, x⟩ => (fun i b => ⟨(u i b).position, x ⟨i, b, (u i b).position⟩⟩, fillRow u x)
  have hinv : Function.Involutive swap := by
    rintro ⟨u, x⟩
    apply Prod.ext
    · funext i b
      simp [swap, fillRow]
    · funext p
      rcases p with ⟨i, b, j⟩
      by_cases hj : j = (u i b).position <;> simp [swap, fillRow, hj]
  have h := Fintype.expect_equiv (hinv.toPerm swap)
    (fun p => f (fillRow p.1 p.2)) (fun p => f p.2) fun _ => rfl
  simp only [Fintype.expect_prod_type, Fintype.expect_const] at h
  exact h

private def outsideBlock (i : ι) : Finset (RowBit ι) := {p | p.coord ≠ i}

-- Resampling a reveal amounts to resampling its entire row block before revealing.
private theorem expect_tagMean_update (f : (RowBit ι → Bool) → ℝ) (u : ι → Reveal) (i : ι) :
    (𝔼 r, tagMean f (Function.update u i r)) =
      tagMean (fun x => 𝔼 z, f ((outsideBlock i).piecewise x z)) u := by
  let J := outsideBlock i
  have h (v : ι → Reveal) :
      tagMean f (Function.update u i (v i)) =
        𝔼 x, 𝔼 z, f (J.piecewise (fillRow u x) (fillRow v z)) := by
    let F (x) := f (fillRow (Function.update u i (v i)) x)
    have he : (𝔼 x, 𝔼 z, F (J.piecewise x z)) = 𝔼 x, F x := by
      exact Fintype.expect_expect_piecewise J F
    change (𝔼 x, F x) = _
    rw [← he]
    refine expect_congr rfl fun x _ => expect_congr rfl fun z _ => ?_
    apply congrArg f
    funext p
    by_cases hp : p.coord = i <;> simp [fillRow, piecewise, J, outsideBlock, hp]
  rw [← expect_pi_eval i (fun r => tagMean f (Function.update u i r))]
  simp only [h]
  rw [expect_comm]
  exact expect_congr rfl fun x _ => expect_tagMean (fun z => f (J.piecewise (fillRow u x) z))

/-- **One-sided hitting lemma.** If the squared smoothed influences of the row function
sum to less than the fourth power of the product of the densities divided by `2^256`,
then the supports contain a row and a probe vector agreeing in every coordinate. -/
theorem tag_hit (f : (RowBit ι → Bool) → ℝ) (g : (ι → Probe) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (hg : ∀ y, g y ∈ Set.Icc 0 1)
    (h : (2 : ℝ) ^ 256 * ∑ i, tagInf f i ^ 2 < (𝔼 x, f x) ^ 4 * (𝔼 y, g y) ^ 4) :
    ∃ x y, 0 < f x ∧ 0 < g y ∧ ∀ i,
      let ⟨side, ⟨d, bit⟩⟩ := y i
      x ⟨i, side, d⟩ = bit := by
  obtain ⟨u, b, x, hx, hb⟩ := exists_reveal_hit RowBit.coord (3 / 4) fillRow f g hf hg
    (expect_tagMean f) (expect_tagMean_update f) tagMean_fourth h
  refine ⟨fillRow u x, fun i => ⟨b i, u i (b i)⟩, hx, hb, ?_⟩
  exact fun i => by simp [fillRow]

end Cslib.Communication.Lifting
