/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.MaskLocal
public import CslibFrontier.Computability.Communication.Lifting.TagEnergy
import CslibFrontier.Computability.Communication.Lifting.MaskHit
import CslibFrontier.Computability.Communication.Lifting.TagHit
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Positivity

/-!
# Hitting a prescribed string within a column fiber

A column consists of a table and a probe vector. For any fixed table, flipping the proposed
bit of each probe by a prescribed bit permutes the fiber. The one-sided hitting lemma then
applies to the indicator of any sufficiently dense subset of the fiber.
-/

public section

namespace Cslib.Communication.Lifting

open Finset
open scoped BigOperators

variable {ι Y : Type*} [Fintype ι] [DecidableEq ι]

/-- All columns having table `y`, with arbitrary probe vectors. -/
@[expose] def probeColumns (y : (ι → Probe) → Y) :
    Finset (((ι → Probe) → Y) × (ι → Probe)) :=
  {y} ×ˢ univ

-- Flip the proposed bits by the target string before invoking a hitting lemma.
private theorem exists_column_hit {X : Type*} (f : X → ℝ) (read : X → ι → Bool → Fin 4 → Bool)
    (y : (ι → Probe) → Y) (W : Finset (((ι → Probe) → Y) × (ι → Probe)))
    (hw : W ⊆ probeColumns y) {c : ℕ} (hcard : (probeColumns y).card ≤ W.card * 2 ^ c)
    (z : ι → Bool)
    (hit : ∀ g : (ι → Probe) → ℝ, (∀ b, g b ∈ Set.Icc 0 1) → ((2 : ℝ) ^ c)⁻¹ ≤ (𝔼 b, g b) →
      ∃ x b, 0 < f x ∧ 0 < g b ∧ ∀ i,
        let ⟨side, ⟨d, bit⟩⟩ := b i
        read x i side d = bit) :
    ∃ x b, 0 < f x ∧ (y, b) ∈ W ∧ ∀ i,
      let ⟨side, ⟨d, bit⟩⟩ := b i
      (read x i side d ^^ bit) = z i := by
  let flip (b : ι → Probe) (i : ι) : Probe :=
    ⟨(b i).group, ⟨(b i).tag.position, (b i).tag.value ^^ z i⟩⟩
  have hinv (b : ι → Probe) : flip (flip b) = b := by
    funext i
    simp [flip]
  let P (b : ι → Probe) := (y, flip b) ∈ W
  let : DecidablePred P := fun _ => Classical.propDecidable _
  let g (b : ι → Probe) : ℝ := if P b then 1 else 0
  have hg (b) : g b ∈ Set.Icc 0 1 := by
    unfold g
    split <;> simp
  have heq : (univ.filter P).card = W.card := by
    refine card_bij' (fun b _ => (y, flip b)) (fun w _ => flip w.2)
      (fun b hb => (mem_filter.mp hb).2) ?_ (fun b _ => hinv b) ?_
    · rintro ⟨y', b⟩ hb
      obtain rfl : y' = y := mem_singleton.mp (mem_product.mp (hw hb)).1
      exact mem_filter.mpr ⟨mem_univ _, by simpa only [P, hinv] using hb⟩
    · rintro ⟨y', b⟩ hb
      obtain rfl : y' = y := mem_singleton.mp (mem_product.mp (hw hb)).1
      simp only [hinv]
  have hd : ((2 : ℝ) ^ c)⁻¹ ≤ 𝔼 b, g b := by
    have hs : (∑ b, g b) = ((univ.filter P).card : ℝ) := sum_boole P univ
    rw [expect_eq_sum_div_card, hs, heq, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    simp only [probeColumns, card_product, card_singleton, one_mul] at hcard
    exact_mod_cast hcard
  obtain ⟨x, b, hx, hb, hxb⟩ := hit g hg hd
  refine ⟨x, flip b, hx, ?_, fun i => ?_⟩
  · by_contra hmem
    simp [g, P, hmem] at hb
  · simp [flip, hxb]

/-- Every target string can be realized as the XOR of the sampled bits and proposed bits,
provided the row influences are small compared with the two densities. -/
theorem exists_probe_hit (f : (RowBit ι → Bool) → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1)
    (y : (ι → Probe) → Y) (W : Finset (((ι → Probe) → Y) × (ι → Probe)))
    (hw : W ⊆ probeColumns y) {c : ℕ} (hcard : (probeColumns y).card ≤ W.card * 2 ^ c)
    (h : (2 : ℝ) ^ 256 * ∑ i, tagInf f i ^ 2 < (𝔼 x, f x) ^ 4 * (((2 : ℝ) ^ c)⁻¹) ^ 4)
    (z : ι → Bool) :
    ∃ x b, 0 < f x ∧ (y, b) ∈ W ∧ ∀ i,
      let ⟨side, ⟨d, bit⟩⟩ := b i
      (x ⟨i, side, d⟩ ^^ bit) = z i := by
  refine exists_column_hit f (fun x i side d => x ⟨i, side, d⟩) y W hw hcard z ?_
  exact fun g hg hd => tag_hit f g hf hg (h.trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 4) (by positivity)))

/-- Every target string is attained by the XOR of the masked reads and proposed bits
under the influence bound for four-bit addresses. -/
theorem exists_mask_hit (f : (ι × Fin 4 → Bool) → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1)
    (y : (ι → Probe) → Y) (W : Finset (((ι → Probe) → Y) × (ι → Probe)))
    (hw : W ⊆ probeColumns y) {c : ℕ} (hcard : (probeColumns y).card ≤ W.card * 2 ^ c)
    (h : (2 : ℝ) ^ 256 * ∑ i, blockInf Prod.fst ((99 / 100 : ℝ) ^ 2) f i ^ 2 <
      (𝔼 x, f x) ^ 4 * (((2 : ℝ) ^ c)⁻¹) ^ 4)
    (z : ι → Bool) :
    ∃ x b, 0 < f x ∧ (y, b) ∈ W ∧ ∀ i,
      let ⟨side, ⟨d, bit⟩⟩ := b i
      (maskRead (side, d) (fun j => x (i, j)) ^^ bit) = z i := by
  refine exists_column_hit f (fun x i side d => maskRead (side, d) (fun j => x (i, j)))
    y W hw hcard z ?_
  exact fun g hg hd => mask_hit f g hf hg (h.trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 4) (by positivity)))

end Cslib.Communication.Lifting
