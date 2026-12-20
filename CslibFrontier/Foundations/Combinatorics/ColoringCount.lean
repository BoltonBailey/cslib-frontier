/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Counting injective colorings on a finite set

A uniform map into `Fin K` must assign distinct colors on a specified subset. Colors outside
that subset are unconstrained.

## Main results

* `Cslib.card_filter_injOn_colorings` counts the colorings that are injective on the subset.
* `Cslib.colorful_prob_eq` gives the corresponding probability for a nonempty palette.
-/

public section

namespace Cslib

/-- Exact count of vertex colorings `χ : V → Fin K` that assign pairwise distinct colors to a fixed
set `S : Finset V`: `K.descFactorial S.card` choices on `S` and `K` arbitrary choices on each vertex
outside `S`. -/
theorem card_filter_injOn_colorings {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (K : ℕ) :
    (Finset.univ.filter fun χ : V → Fin K => Set.InjOn χ S).card =
      K.descFactorial S.card * K ^ (Fintype.card V - S.card) := by
  classical
  let e : (V → Fin K) ≃ (({v // v ∈ S} → Fin K) × ({v // v ∉ S} → Fin K)) :=
    Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin K)
  have heq : (Finset.univ.filter fun χ : V → Fin K => Set.InjOn χ S).card =
      ((Finset.univ.filter fun f : {v // v ∈ S} → Fin K => Function.Injective f) ×ˢ
        (Finset.univ : Finset ({v // v ∉ S} → Fin K))).card := by
    refine Finset.card_equiv e fun χ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true, e,
      Equiv.piEquivPiSubtypeProd_apply]
    exact ⟨fun h a b hab => Subtype.ext (h a.property b.property hab),
      fun h a ha b hb hab => congrArg Subtype.val (h (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)⟩
  rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_coe]
  congr 1
  rw [← Fintype.card_subtype,
    Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding {v // v ∈ S} (Fin K)),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]

/-- Exact probability that a fixed vertex set `S : Finset V` is colorful under a uniformly random
coloring `χ : V → Fin K` (`0 < K`): `K.descFactorial S.card / K ^ S.card`. -/
theorem colorful_prob_eq {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) {K : ℕ} (hK : 0 < K) :
    ((Finset.univ.filter fun χ : V → Fin K => Set.InjOn χ S).card : ℝ) /
      (Fintype.card (V → Fin K) : ℝ) =
      (K.descFactorial S.card : ℝ) / (K : ℝ) ^ S.card := by
  have hS : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [card_filter_injOn_colorings, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have hpow : (K : ℝ) ^ Fintype.card V =
      (K : ℝ) ^ S.card * (K : ℝ) ^ (Fintype.card V - S.card) := by
    rw [← pow_add, Nat.add_sub_of_le hS]
  rw [hpow, mul_div_mul_right _ _ (pow_ne_zero _ hKpos.ne')]

end Cslib
