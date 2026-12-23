/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card
public import CslibFrontier.Foundations.Data.BitString.FinFlip

/-!
# The hypercube graph on `Fin (2 ^ m)`

The vertices are the numbers below `2 ^ m`, that is, the bit strings of length `m`, and two
vertices are adjacent when they differ in exactly one bit (`Cslib.Hypercube.graph`). The vertex
reached from `u` by flipping bit `i` is `Cslib.BitString.finFlip u i`.

## Main results

* `Cslib.Hypercube.card_filter_adj`: every vertex has exactly `m` neighbours.
* `Cslib.Hypercube.card_common_adj_le`: two distinct vertices have at most two common
  neighbours.
-/

@[expose] public section

namespace Cslib.Hypercube

open Finset Cslib.BitString

/-- The hypercube on `Fin (2 ^ m)`: two vertices are adjacent when they differ in one bit. -/
def graph (m : ℕ) : SimpleGraph (Fin (2 ^ m)) where
  Adj u v := ∃ i, v = finFlip u i
  symm := ⟨fun u v ⟨i, h⟩ => ⟨i, by rw [h, finFlip_finFlip]⟩⟩
  loopless := ⟨fun u ⟨i, h⟩ => finFlip_ne u i h.symm⟩

instance (m : ℕ) : DecidableRel (graph m).Adj := fun u v =>
  inferInstanceAs (Decidable (∃ i, v = finFlip u i))

/-- Every vertex of the hypercube has exactly `m` neighbours. -/
theorem card_filter_adj (m : ℕ) (u : Fin (2 ^ m)) :
    #(univ.filter ((graph m).Adj u)) = m := by
  have : univ.filter ((graph m).Adj u) = univ.image (finFlip u) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  rw [this, card_image_of_injective _ (finFlip_injective u)]
  simp

/-- If `u` and `v` are both adjacent to `w`, through bits `i` and `j`, then the bits in which `u`
and `v` differ are `i` and `j`. -/
private theorem xor_testBit_eq {m : ℕ} {u v w : Fin (2 ^ m)} {i j : Fin m}
    (hu : w = finFlip u i) (hv : w = finFlip v j) (b : ℕ) :
    (u.val.testBit b ^^ v.val.testBit b) = (decide (i.val = b) ^^ decide (j.val = b)) := by
  have h : u.val ^^^ 2 ^ i.val = v.val ^^^ 2 ^ j.val := congrArg Fin.val (hu.symm.trans hv)
  have := congrArg (fun x : ℕ => x.testBit b) h
  simp only [Nat.testBit_xor, Nat.testBit_two_pow] at this
  generalize u.val.testBit b = p at *
  generalize v.val.testBit b = q at *
  generalize decide (i.val = b) = x at *
  generalize decide (j.val = b) = y at *
  cases p <;> cases q <;> cases x <;> cases y <;> simp_all

/-- Two distinct vertices of the hypercube have at most two common neighbours. -/
theorem card_common_adj_le (m : ℕ) (u v : Fin (2 ^ m)) (huv : u ≠ v) :
    #(univ.filter fun w => (graph m).Adj u w ∧ (graph m).Adj v w) ≤ 2 := by
  by_contra! h
  obtain ⟨w₁, h₁, w₂, h₂, w₃, h₃, h12, h13, h23⟩ := Finset.two_lt_card.1 h
  simp only [mem_filter, mem_univ, true_and] at h₁ h₂ h₃
  obtain ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ := h₁
  obtain ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ := h₂
  obtain ⟨⟨i₃, hi₃⟩, ⟨j₃, hj₃⟩⟩ := h₃
  have hne : ∀ {w : Fin (2 ^ m)} {i j : Fin m}, w = finFlip u i → w = finFlip v j → i ≠ j :=
    fun hu hv hij => huv <| Fin.ext <| Nat.eq_of_testBit_eq fun b => by
      have := xor_testBit_eq hu hv b
      subst hij
      simpa using this
  have h12' : i₁ ≠ i₂ := fun h => h12 (by rw [hi₁, hi₂, h])
  have h13' : i₁ ≠ i₃ := fun h => h13 (by rw [hi₁, hi₃, h])
  have h23' : i₂ ≠ i₃ := fun h => h23 (by rw [hi₂, hi₃, h])
  have v12 : (i₁ : ℕ) ≠ i₂ := fun h => h12' (Fin.ext h)
  have v13 : (i₁ : ℕ) ≠ i₃ := fun h => h13' (Fin.ext h)
  have n2 : (j₂ : ℕ) ≠ i₂ := fun h => hne hi₂ hj₂ (Fin.ext h.symm)
  have n3 : (j₃ : ℕ) ≠ i₃ := fun h => hne hi₃ hj₃ (Fin.ext h.symm)
  have e2 := (xor_testBit_eq hi₁ hj₁ i₂.val).symm.trans (xor_testBit_eq hi₂ hj₂ i₂.val)
  have e3 := (xor_testBit_eq hi₁ hj₁ i₃.val).symm.trans (xor_testBit_eq hi₃ hj₃ i₃.val)
  have e2' : (j₁ : ℕ) = i₂ := by simpa [v12, n2] using e2
  have e3' : (j₁ : ℕ) = i₃ := by simpa [v13, n3] using e3
  exact h23' (Fin.ext (e2'.symm.trans e3'))

end Cslib.Hypercube
