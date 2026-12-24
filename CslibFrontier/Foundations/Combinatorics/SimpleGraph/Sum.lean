/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Sum.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Disjoint unions of simple graphs

Cancellation of isolated-vertex summands under graph isomorphism: an isomorphism
`(G ⊕g ⊥) ≃g (H ⊕g ⊥)` between graphs with no isolated vertices restricts to an isomorphism
`G ≃g H`.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.isoOfSumBot`: restriction of an isomorphism
  `(G ⊕g ⊥) ≃g (H ⊕g ⊥)` to `G ≃g H` when neither `G` nor `H` has isolated vertices.

## Main results

* `Cslib.ForMathlib.SimpleGraph.inl_isoOfSumBot`: on left-summand vertices, `isoOfSumBot`
  agrees with the original isomorphism after `Sum.inl`.
-/

public section

open _root_.SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

private theorem iso_sum_bot_inl_ne_inr {V W R₁ R₂ : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (ψ : (G ⊕g (⊥ : SimpleGraph R₁)) ≃g (H ⊕g (⊥ : SimpleGraph R₂)))
    (hG : ∀ v, ∃ u, G.Adj v u) {v : V} {r : R₂} (h : ψ (.inl v) = .inr r) : False := by
  obtain ⟨u, huv⟩ := hG v
  have hadj := ψ.map_adj_iff.2 ((sum_adj_inl (H := (⊥ : SimpleGraph R₁))).2 huv)
  cases h' : ψ (.inl u) <;> simp [h, h', SimpleGraph.sum_adj] at hadj

private def sumBotLeftFun {V W R₁ R₂ : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : ∀ v, ∃ u, G.Adj v u)
    (ψ : (G ⊕g (⊥ : SimpleGraph R₁)) ≃g (H ⊕g (⊥ : SimpleGraph R₂))) (v : V) : W :=
  match h : ψ (.inl v) with
  | .inl w => w
  | .inr _ => False.elim (iso_sum_bot_inl_ne_inr ψ hG h)

private theorem inl_sumBotLeftFun {V W R₁ R₂ : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : ∀ v, ∃ u, G.Adj v u)
    (ψ : (G ⊕g (⊥ : SimpleGraph R₁)) ≃g (H ⊕g (⊥ : SimpleGraph R₂))) (v : V) :
    Sum.inl (sumBotLeftFun hG ψ v) = ψ (.inl v) := by
  unfold sumBotLeftFun
  split
  next w hw => exact hw.symm
  next r hr => exact False.elim (iso_sum_bot_inl_ne_inr ψ hG hr)

/-- Restrict an isomorphism `(G ⊕g ⊥) ≃g (H ⊕g ⊥)` to an isomorphism `G ≃g H` when neither `G`
nor `H` has isolated vertices. -/
def isoOfSumBot {V W R₁ R₂ : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : ∀ v, ∃ u, G.Adj v u) (hH : ∀ w, ∃ u, H.Adj w u)
    (ψ : (G ⊕g (⊥ : SimpleGraph R₁)) ≃g (H ⊕g (⊥ : SimpleGraph R₂))) : G ≃g H where
  toFun := sumBotLeftFun hG ψ
  invFun := sumBotLeftFun hH ψ.symm
  left_inv v := Sum.inl.inj (by
    rw [inl_sumBotLeftFun, inl_sumBotLeftFun, ψ.symm_apply_apply])
  right_inv w := Sum.inl.inj (by
    rw [inl_sumBotLeftFun, inl_sumBotLeftFun, ψ.apply_symm_apply])
  map_rel_iff' {v₁ v₂} := by
    change H.Adj (sumBotLeftFun hG ψ v₁) (sumBotLeftFun hG ψ v₂) ↔ G.Adj v₁ v₂
    rw [← sum_adj_inl (H := (⊥ : SimpleGraph R₂)), inl_sumBotLeftFun, inl_sumBotLeftFun,
      ψ.map_adj_iff, sum_adj_inl]

/-- On every left-summand vertex `v`, `isoOfSumBot` recovers the image under `ψ`. -/
@[simp]
theorem inl_isoOfSumBot {V W R₁ R₂ : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : ∀ v, ∃ u, G.Adj v u) (hH : ∀ w, ∃ u, H.Adj w u)
    (ψ : (G ⊕g (⊥ : SimpleGraph R₁)) ≃g (H ⊕g (⊥ : SimpleGraph R₂))) (v : V) :
    Sum.inl (isoOfSumBot hG hH ψ v) = ψ (.inl v) :=
  inl_sumBotLeftFun hG ψ v

end Cslib.ForMathlib.SimpleGraph
