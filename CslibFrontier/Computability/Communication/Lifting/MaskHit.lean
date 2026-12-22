/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.MaskLocal
public import CslibFrontier.Computability.Communication.Lifting.TagEnergy
import CslibFrontier.Computability.Communication.Lifting.MaskFourth
import CslibFrontier.Computability.Communication.Lifting.RevealHit
import CslibFrontier.Foundations.Data.Finset.ExpectResample
import CslibFrontier.Foundations.Probability.CoordinateExpectation

/-!
# A one-sided hitting lemma for masked probes

The two tags and a shared mask generate a uniform four-bit address. Resampling both tags
at one coordinate averages out that address block. Applying the fourth moment bound to
the fluctuation around this average gives an error controlled by the smoothed influence
of the block.
-/

public section

namespace Cslib.Communication.Lifting

open Finset BitString
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def outsideMask (i : ι) : Finset (ι × Fin 4) := {p | p.1 ≠ i}

private theorem expect_maskMean_update (f : (ι × Fin 4 → Bool) → ℝ) (u : ι → Reveal) (i : ι) :
    (𝔼 r, maskMean f (Function.update u i r)) =
      maskMean (fun x => 𝔼 z, f ((outsideMask i).piecewise x z)) u := by
  have h (r : Reveal) : maskMean f (Function.update u i r) =
      𝔼 w, 𝔼 s, f (putBlock i (maskRow r s) (maskFill u w)) := by
    unfold maskMean
    rw [← Fintype.expect_expect_update
      (fun w => f (maskFill (Function.update u i r) w)) i]
    refine expect_congr rfl fun w _ => expect_congr rfl fun s _ => congrArg f ?_
    funext p
    by_cases hp : p.1 = i <;> simp [putBlock, maskFill, hp]
  simp only [h]
  rw [expect_comm]
  refine expect_congr rfl fun w _ => ?_
  rw [expect_maskRow (fun t => f (putBlock i t (maskFill u w))),
    ← expect_pi_eval i (fun t => f (putBlock i t (maskFill u w)))]
  refine Fintype.expect_equiv (Equiv.curry ι (Fin 4) Bool).symm _ _ fun z => congrArg f ?_
  funext p
  by_cases hp : p.1 = i <;> simp [putBlock, piecewise, outsideMask, Function.uncurry, hp]

-- Remove one block at a time by averaging over the reveal and the shared mask.
private theorem expect_maskMean_aux (J : Finset ι) (f : (ι × Fin 4 → Bool) → ℝ)
    (hf : ∀ x y, (∀ p : ι × Fin 4, p.1 ∈ J → x p = y p) → f x = f y) :
    (𝔼 u, maskMean f u) = 𝔼 x, f x := by
  induction J using Finset.induction_on generalizing f with
  | empty =>
    have h (x) : f x = f (fun _ => false) := hf _ _ (by simp)
    simp only [maskMean, h, Fintype.expect_const]
  | @insert i J _ ih =>
    let F (x) := 𝔼 z, f ((outsideMask i).piecewise x z)
    have hF (x y) (hxy : ∀ p : ι × Fin 4, p.1 ∈ J → x p = y p) : F x = F y := by
      refine expect_congr rfl fun z _ => hf _ _ fun p hp => ?_
      by_cases h : p.1 = i
      · simp [outsideMask, piecewise, h]
      · simp [outsideMask, piecewise, h, hxy p ((mem_insert.mp hp).resolve_left h)]
    rw [← Fintype.expect_expect_update (maskMean f) i]
    simp only [expect_maskMean_update]
    refine (ih F hF).trans ?_
    exact Fintype.expect_expect_piecewise (outsideMask i) f

private theorem expect_maskMean (f : (ι × Fin 4 → Bool) → ℝ) :
    (𝔼 u, maskMean f u) = 𝔼 x, f x :=
  expect_maskMean_aux univ f fun _ _ h =>
    congrArg f (funext fun p => h p (mem_univ _))

/-- **One-sided hitting for four-bit addresses.** If the sum of the squared smoothed
influences is below the stated density threshold, then the supports contain a row and
a probe vector for which every masked read agrees with the proposed bit. -/
theorem mask_hit (f : (ι × Fin 4 → Bool) → ℝ) (g : (ι → Probe) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (hg : ∀ y, g y ∈ Set.Icc 0 1)
    (h : (2 : ℝ) ^ 256 * ∑ i, blockInf Prod.fst ((99 / 100 : ℝ) ^ 2) f i ^ 2 <
      (𝔼 x, f x) ^ 4 * (𝔼 y, g y) ^ 4) :
    ∃ x y, 0 < f x ∧ 0 < g y ∧ ∀ i,
      let ⟨side, ⟨d, bit⟩⟩ := y i
      maskRead (side, d) (fun j => x (i, j)) = bit := by
  obtain ⟨u, b, w, hx, hb⟩ := exists_reveal_hit Prod.fst ((99 / 100 : ℝ) ^ 2) maskFill f g hf hg
    (expect_maskMean f) (expect_maskMean_update f)
    (fun F => by simpa only [maskMean, noiseStability_eq_sum] using maskMean_fourth F) h
  refine ⟨maskFill u w, fun i => ⟨b i, u i (b i)⟩, hx, hb, ?_⟩
  exact fun i => maskRead_maskRow (u i) (w i) (b i)

end Cslib.Communication.Lifting
