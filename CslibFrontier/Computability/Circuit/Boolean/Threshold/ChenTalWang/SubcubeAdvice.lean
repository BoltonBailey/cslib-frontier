/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.LayerRecursion
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
import Mathlib.Tactic.Ring

/-!
# Advice for a subcube

For a subcube given by a partial assignment `ρ`, the advice `subcubeAdvice layer ρ K` records the
fixed part of the layer conditions: `a_k = #ρ_{Layer k} - 2 #ρ_{Layer (k+1)}` for `k < K` and
`a_K = #ρ_{Layer K}`, where `#ρ_L` counts the coordinates of `L` fixed to `1`. It depends only on
`ρ` and the layers, has absolute value at most `2m` (`abs_subcubeAdvice_le`), and with it the
layer conditions reduce to the free coordinates of `ρ` (`eval_layerPoly_subcubeAdvice`). This is
the choice of `a(X, r)` in the proof of [Chen, Tal, Wang, Lemma 5.1][ChenTalWang2026].

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.subcubeAdvice`: the advice `a(X, r)`.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.weightOn_eq_add_fixedWeight`
* `Cslib.Circuits.Boolean.ChenTalWang.abs_subcubeAdvice_le`
* `Cslib.Circuits.Boolean.ChenTalWang.eval_layerPoly_subcubeAdvice`

## References

* [L. Chen, A. Tal, Y. Wang, *ECCC TR26-039*, Lemma 5.1][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset MvPolynomial Cslib.BitString Cslib.BitString.PartialAssignment

variable {m : ℕ}

/-- Number of coordinates of `L` that `ρ` fixes to `1`. -/
private def fixedWeight (L : Finset (Fin m)) (ρ : PartialAssignment (Fin m)) : ℕ :=
  #{i ∈ L | ρ i = some true}

private theorem fixedWeight_le (L : Finset (Fin m)) (ρ : PartialAssignment (Fin m)) :
    fixedWeight L ρ ≤ m :=
  (card_filter_le _ _).trans ((card_le_univ L).trans (by simp))

/-- For `x` agreeing with a partial assignment `ρ`, the weight of `x` on `L` splits into the
weight on free coordinates `L ∩ ρ.free` plus the number of coordinates of `L` fixed to `true`. -/
theorem weightOn_eq_add_fixedWeight (L : Finset (Fin m)) (ρ : PartialAssignment (Fin m))
    (x : BitString m) (hx : ρ.Agrees x) :
    weightOn L x = weightOn (L ∩ ρ.free) x + #{i ∈ L | ρ i = some true} := by
  unfold weightOn
  rw [← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_filter, mem_union, mem_inter, mem_free]
    constructor
    · rintro ⟨hi, hxi⟩
      cases h : ρ i with
      | none => exact Or.inl ⟨⟨hi, rfl⟩, hxi⟩
      | some b =>
        right
        refine ⟨hi, ?_⟩
        rw [hx i b h] at hxi
        rw [hxi]
    · rintro (⟨⟨hi, _⟩, hxi⟩ | ⟨hi, hρ⟩)
      · exact ⟨hi, hxi⟩
      · exact ⟨hi, hx i true hρ⟩
  · rw [disjoint_left]
    intro i h1 h2
    simp only [mem_filter, mem_inter, mem_free] at h1 h2
    rw [h1.1.2] at h2
    exact absurd h2.2 (by simp)

/-- The advice `a(X, r)` of a subcube `ρ` for the layers `layer 0, …, layer K`. -/
def subcubeAdvice (layer : ℕ → Finset (Fin m)) (ρ : PartialAssignment (Fin m)) (K k : ℕ) : ℤ :=
  if k < K then (fixedWeight (layer k) ρ : ℤ) - 2 * fixedWeight (layer (k + 1)) ρ
  else fixedWeight (layer K) ρ

theorem abs_subcubeAdvice_le (layer : ℕ → Finset (Fin m)) (ρ : PartialAssignment (Fin m))
    (K k : ℕ) : |subcubeAdvice layer ρ K k| ≤ 2 * m := by
  have h1 := fixedWeight_le (layer k) ρ
  have h2 := fixedWeight_le (layer (k + 1)) ρ
  have h3 := fixedWeight_le (layer K) ρ
  unfold subcubeAdvice
  split_ifs <;> rw [abs_le] <;> constructor <;> omega

/-- **Subcube reduction.** For `x` in the subcube `ρ`, if the layer conditions hold on the free
coordinates `J` of `ρ` alone, the layer polynomial with advice `subcubeAdvice` computes the
indicator of `#x_{Layer 0} = s`. -/
theorem eval_layerPoly_subcubeAdvice (layer : ℕ → Finset (Fin m))
    (ρ : PartialAssignment (Fin m)) (w K : ℕ) (x : BitString m) (hx : ρ.Agrees x)
    (hK : weightOn (layer K ∩ ρ.free) x ≤ w)
    (hB : ∀ k < K,
      |(weightOn (layer k ∩ ρ.free) x : ℤ) - 2 * weightOn (layer (k + 1) ∩ ρ.free) x| ≤ w)
    (s : ℕ) :
    eval (fun i => bitVal (ZMod 2) (x i)) (layerPoly layer (subcubeAdvice layer ρ K) w K K s) =
      if weightOn (layer 0) x = s then 1 else 0 := by
  refine eval_layerPoly layer (subcubeAdvice layer ρ K) w K x ?_ (fun k hk => ?_) s
  · rw [weightOn_eq_add_fixedWeight _ ρ x hx, subcubeAdvice, fixedWeight]
    simp only [lt_irrefl, ↓reduceIte]
    rw [abs_le]
    constructor <;> push_cast <;> omega
  · have := hB k hk
    rw [LayerCondition, weightOn_eq_add_fixedWeight _ ρ x hx,
      weightOn_eq_add_fixedWeight (layer (k + 1)) ρ x hx, subcubeAdvice, fixedWeight, fixedWeight]
    simp only [hk, ↓reduceIte]
    convert this using 2
    push_cast
    ring

end Cslib.Circuits.Boolean.ChenTalWang
