/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Wenger's Explicit Algebraic Bipartite Graph `H₂(F)`

Strictly zero-`Real`, zero-`Complex` formalization of R. Wenger's (1991) explicit algebraic
bipartite graph `H₂(F)` over any ring `F`, proving `q`-regularity (`|V| = 2 q^3`, `|E| = q^4`) over
every finite field and exact girth `8` (`C_3..C_7`-free with an explicit `C_8` copy) over every
field `F` of arbitrary characteristic.

## Main definitions

* `wengerC6Graph`: Wenger's algebraic bipartite graph `H₂(F)` on `Bool × (F × F × F)`.

## Main results

* `wengerC6Graph_card_deg_and_edges`: exact vertex count `2 q^3`, `q`-regularity, and edge count
  `q^4` over every finite field `F`.
* `wengerC6Graph_bipartite_and_exact_girth_eight`: bipartiteness, `egirth = 8`, `girth = 8`,
  `C_3..C_7`-freeness, and an explicit `C_8` copy over every field `F`.

## References

* R. Wenger, *Extremal graphs with no `C^4`'s, `C^6`'s, or `C^{10}`'s*, J. Combin. Theory Ser. B
  52:113–116, 1991.
* F. Lazebnik, V. A. Ustimenko, and A. J. Woldar, *A new series of dense graphs of high girth*,
  Bull. Amer. Math. Soc. 32:73–79, 1995.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.SimpleGraph.ErdosStoneMoonMoser

open scoped _root_.SimpleGraph

universe u

/-- R. Wenger's (1991) algebraic bipartite graph `H₂(F)` on `Bool × (F × F × F)`. -/
@[expose] def wengerC6Graph (F : Type u) [Ring F] :
    SimpleGraph (Bool × (F × F × F)) where
  Adj
    | (false, (p₀, p₁, p₂)), (true, (l₀, l₁, l₂)) =>
      l₁ + p₁ = p₀ * l₀ ∧ l₂ + p₂ = p₀ * l₁
    | (true, (l₀, l₁, l₂)), (false, (p₀, p₁, p₂)) =>
      l₁ + p₁ = p₀ * l₀ ∧ l₂ + p₂ = p₀ * l₁
    | _, _ => False
  symm := ⟨fun u v h => by
    rcases u with ⟨_ | _, _, _, _⟩ <;> rcases v with ⟨_ | _, _, _, _⟩ <;> exact h⟩
  loopless := ⟨fun u h => by rcases u with ⟨_ | _, _, _, _⟩ <;> exact h⟩

/-- Adjacency characterization between the point (`false`) and line (`true`) parts of
`wengerC6Graph F`. -/
@[simp] theorem wengerC6Graph_adj_false_true {F : Type u} [Ring F]
    (p₀ p₁ p₂ l₀ l₁ l₂ : F) :
    (wengerC6Graph F).Adj (false, (p₀, p₁, p₂)) (true, (l₀, l₁, l₂)) ↔
      l₁ + p₁ = p₀ * l₀ ∧ l₂ + p₂ = p₀ * l₁ :=
  Iff.rfl

/-- Adjacency characterization between the line (`true`) and point (`false`) parts of
`wengerC6Graph F`. -/
@[simp] theorem wengerC6Graph_adj_true_false {F : Type u} [Ring F]
    (l₀ l₁ l₂ p₀ p₁ p₂ : F) :
    (wengerC6Graph F).Adj (true, (l₀, l₁, l₂)) (false, (p₀, p₁, p₂)) ↔
      l₁ + p₁ = p₀ * l₀ ∧ l₂ + p₂ = p₀ * l₁ :=
  Iff.rfl

/-- Vertices in the same bipartition side of `wengerC6Graph F` are non-adjacent. -/
@[simp] theorem wengerC6Graph_adj_same {F : Type u} [Ring F] (b : Bool) (p q : F × F × F) :
    ¬ (wengerC6Graph F).Adj (b, p) (b, q) := by
  cases b <;> exact id

/-- Computable decidability of adjacency in `wengerC6Graph F`. -/
instance instDecidableRelWengerC6Graph (F : Type u) [Ring F] [DecidableEq F] :
    DecidableRel (wengerC6Graph F).Adj
  | (false, (p₀, p₁, p₂)), (true, (l₀, l₁, l₂)) =>
    inferInstanceAs (Decidable (l₁ + p₁ = p₀ * l₀ ∧ l₂ + p₂ = p₀ * l₁))
  | (true, (l₀, l₁, l₂)), (false, (p₀, p₁, p₂)) =>
    inferInstanceAs (Decidable (l₁ + p₁ = p₀ * l₀ ∧ l₂ + p₂ = p₀ * l₁))
  | (false, _), (false, _) => isFalse id
  | (true, _), (true, _) => isFalse id

private theorem wengerAdj_fst_eq_not {F : Type u} [Ring F] {u v : Bool × (F × F × F)}
    (h : (wengerC6Graph F).Adj u v) : v.fst = !u.fst := by
  rcases u with ⟨_ | _, _, _, _⟩ <;> rcases v with ⟨_ | _, _, _, _⟩
  · exact False.elim h
  · rfl
  · rfl
  · exact False.elim h

private theorem wenger_eq_of_common_true {F : Type u} [Ring F]
    {a₀ a₁ a₂ b₀ b₁ b₂ l₀ l₁ l₂ : F}
    (h₁ : (wengerC6Graph F).Adj (false, (a₀, a₁, a₂)) (true, (l₀, l₁, l₂)))
    (h₂ : (wengerC6Graph F).Adj (false, (b₀, b₁, b₂)) (true, (l₀, l₁, l₂)))
    (h0 : a₀ = b₀) : (a₀, a₁, a₂) = (b₀, b₁, b₂) := by
  subst h0
  have h11 : a₁ = b₁ := add_left_cancel (h₁.1.trans h₂.1.symm)
  have h12 : a₂ = b₂ := add_left_cancel (h₁.2.trans h₂.2.symm)
  subst h11
  subst h12
  rfl

private theorem wenger_eq_of_common_false {F : Type u} [Ring F]
    {p₀ p₁ p₂ x₀ x₁ x₂ y₀ y₁ y₂ : F}
    (h₁ : (wengerC6Graph F).Adj (false, (p₀, p₁, p₂)) (true, (x₀, x₁, x₂)))
    (h₂ : (wengerC6Graph F).Adj (false, (p₀, p₁, p₂)) (true, (y₀, y₁, y₂)))
    (h0 : x₀ = y₀) : (x₀, x₁, x₂) = (y₀, y₁, y₂) := by
  subst h0
  have h11 : x₁ = y₁ := add_right_cancel (h₁.1.trans h₂.1.symm)
  subst h11
  have h12 : x₂ = y₂ := add_right_cancel (h₁.2.trans h₂.2.symm)
  subst h12
  rfl

private theorem wenger_step_false {F : Type u} [Ring F] {p₀ p₁ p₂ : F} {v : Bool × (F × F × F)}
    (h : (wengerC6Graph F).Adj (false, (p₀, p₁, p₂)) v) :
    ∃ l₀ l₁ l₂, v = (true, (l₀, l₁, l₂)) ∧
      (wengerC6Graph F).Adj (false, (p₀, p₁, p₂)) (true, (l₀, l₁, l₂)) := by
  rcases v with ⟨_ | _, l₀, l₁, l₂⟩
  · exact False.elim h
  · exact ⟨l₀, l₁, l₂, rfl, h⟩

private theorem wenger_step_true {F : Type u} [Ring F] {l₀ l₁ l₂ : F} {v : Bool × (F × F × F)}
    (h : (wengerC6Graph F).Adj (true, (l₀, l₁, l₂)) v) :
    ∃ p₀ p₁ p₂, v = (false, (p₀, p₁, p₂)) ∧
      (wengerC6Graph F).Adj (false, (p₀, p₁, p₂)) (true, (l₀, l₁, l₂)) := by
  rcases v with ⟨_ | _, p₀, p₁, p₂⟩
  · exact ⟨p₀, p₁, p₂, rfl, h.symm⟩
  · exact False.elim h

/-- Exact vertex count `2 * q ^ 3`, exact `q`-regularity, and exact edge count `q ^ 4`
(`= (|V| / 2) ^ (4 / 3)`) of `wengerC6Graph F` over every finite field `F` (including
`char F = 2` and `char F = 3`). -/
theorem wengerC6Graph_card_deg_and_edges (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (Bool × (F × F × F)) = 2 * Fintype.card F ^ 3 ∧
    (∀ v : Bool × (F × F × F), (wengerC6Graph F).degree v = Fintype.card F) ∧
    (wengerC6Graph F).edgeFinset.card = Fintype.card F ^ 4 := by
  have hcardV : Fintype.card (Bool × (F × F × F)) = 2 * Fintype.card F ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_bool]
    ring
  have hdeg : ∀ v : Bool × (F × F × F), (wengerC6Graph F).degree v = Fintype.card F := by
    rintro ⟨b, p₀, p₁, p₂⟩
    rw [SimpleGraph.degree, ← Finset.card_univ (α := F)]
    refine Finset.card_bij (fun w _ => match w with | (_, (x, _, _)) => x)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · rintro ⟨b₁, x₁, y₁, z₁⟩ h₁ ⟨b₂, x₂, y₂, z₂⟩ h₂ heq
      have ha₁ := ((wengerC6Graph F).mem_neighborFinset _ _).mp h₁
      have ha₂ := ((wengerC6Graph F).mem_neighborFinset _ _).mp h₂
      have hb₁ : b₁ = !b := wengerAdj_fst_eq_not ha₁
      have hb₂ : b₂ = !b := wengerAdj_fst_eq_not ha₂
      subst hb₁
      subst hb₂
      cases b
      · exact congrArg (Prod.mk true) (wenger_eq_of_common_false ha₁ ha₂ heq)
      · exact congrArg (Prod.mk false) (wenger_eq_of_common_true ha₁.symm ha₂.symm heq)
    · intro t _
      cases b with
      | false =>
        exact ⟨(true, (t, p₀ * t - p₁, p₀ * (p₀ * t - p₁) - p₂)),
          ((wengerC6Graph F).mem_neighborFinset _ _).mpr ⟨sub_add_cancel _ _, sub_add_cancel _ _⟩,
          rfl⟩
      | true =>
        exact ⟨(false, (t, t * p₀ - p₁, t * p₁ - p₂)),
          ((wengerC6Graph F).mem_neighborFinset _ _).mpr ⟨add_sub_cancel _ _, add_sub_cancel _ _⟩,
          rfl⟩
  have hedge : (wengerC6Graph F).edgeFinset.card = Fintype.card F ^ 4 := by
    have htw := (wengerC6Graph F).sum_degrees_eq_twice_card_edges
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardV] at htw
    have : 2 * Fintype.card F ^ 3 * Fintype.card F = 2 * Fintype.card F ^ 4 := by ring
    omega
  exact ⟨hcardV, hdeg, hedge⟩

private theorem wengerC6Graph_shift_cycle_false (F : Type u) [Ring F] {k : ℕ}
    (h : SimpleGraph.cycleGraph (k + 2) ⊑ wengerC6Graph F) :
    ∃ g : Fin (k + 2) → Bool × (F × F × F),
      Function.Injective g ∧
      (∀ i : Fin (k + 2), (wengerC6Graph F).Adj (g i) (g (i + 1))) ∧
      ∃ p₀ p₁ p₂, g 0 = (false, (p₀, p₁, p₂)) := by
  obtain ⟨f⟩ := h
  have hedge : ∀ i : Fin (k + 2), (wengerC6Graph F).Adj (f i) (f (i + 1)) := fun i =>
    f.toHom.map_adj (Or.inr (add_sub_cancel_left i 1))
  rcases h0 : f 0 with ⟨_ | _, p₀, p₁, p₂⟩
  · exact ⟨f, f.injective, hedge, p₀, p₁, p₂, h0⟩
  · obtain ⟨q₀, q₁, q₂, h1, _⟩ := wenger_step_true (h0 ▸ hedge 0)
    exact ⟨fun i => f (i + 1), fun _ _ hij => add_right_cancel (f.injective hij),
      fun i => hedge (i + 1), q₀, q₁, q₂, by simpa only [zero_add] using h1⟩

private theorem wengerC6Graph_no_C4 (F : Type u) [Field F] :
    (SimpleGraph.cycleGraph 4).Free (wengerC6Graph F) := by
  intro hcopy
  obtain ⟨g, hg_inj, hg_adj, a₀, a₁, a₂, hp0⟩ := wengerC6Graph_shift_cycle_false F hcopy
  obtain ⟨x₀, x₁, x₂, hp1, e01⟩ := wenger_step_false (hp0 ▸ hg_adj 0)
  obtain ⟨b₀, b₁, b₂, hp2, e12⟩ := wenger_step_true (hp1 ▸ hg_adj 1)
  obtain ⟨y₀, y₁, y₂, hp3, e23⟩ := wenger_step_false (hp2 ▸ hg_adj 2)
  have e30 : (wengerC6Graph F).Adj (false, (a₀, a₁, a₂)) (true, (y₀, y₁, y₂)) :=
    (hp3 ▸ hp0 ▸ hg_adj 3).symm
  have hprod : (a₀ - b₀) * (x₀ - y₀) = 0 := by
    calc (a₀ - b₀) * (x₀ - y₀) = a₀ * x₀ - b₀ * x₀ + b₀ * y₀ - a₀ * y₀ := by ring
      _ = (x₁ + a₁) - (x₁ + b₁) + (y₁ + b₁) - (y₁ + a₁) := by rw [e01.1, e12.1, e23.1, e30.1]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hprod with hab | hxy
  · exact (by decide : (0 : Fin 4) ≠ 2) <| hg_inj <| by
      change g 0 = g (1 + 1)
      rw [hp0, hp2, wenger_eq_of_common_true e01 e12 (sub_eq_zero.mp hab)]
  · exact (by decide : (1 : Fin 4) ≠ 3) <| hg_inj <| by
      change g (0 + 1) = g (2 + 1)
      rw [hp1, hp3, wenger_eq_of_common_false e01 e30 (sub_eq_zero.mp hxy)]

private theorem wengerC6Graph_no_C6 (F : Type u) [Field F] :
    (SimpleGraph.cycleGraph 6).Free (wengerC6Graph F) := by
  intro hcopy
  obtain ⟨g, hg_inj, hg_adj, a₀, a₁, a₂, hp0⟩ := wengerC6Graph_shift_cycle_false F hcopy
  obtain ⟨x₀, x₁, x₂, hp1, e01⟩ := wenger_step_false (hp0 ▸ hg_adj 0)
  obtain ⟨b₀, b₁, b₂, hp2, e12⟩ := wenger_step_true (hp1 ▸ hg_adj 1)
  obtain ⟨y₀, y₁, y₂, hp3, e23⟩ := wenger_step_false (hp2 ▸ hg_adj 2)
  obtain ⟨c₀, c₁, c₂, hp4, e34⟩ := wenger_step_true (hp3 ▸ hg_adj 3)
  obtain ⟨z₀, z₁, z₂, hp5, e45⟩ := wenger_step_false (hp4 ▸ hg_adj 4)
  have e50 : (wengerC6Graph F).Adj (false, (a₀, a₁, a₂)) (true, (z₀, z₁, z₂)) :=
    (hp5 ▸ hp0 ▸ hg_adj 5).symm
  have hab : a₀ ≠ b₀ := fun h => (by decide : (0 : Fin 6) ≠ 2) <| hg_inj <| by
    change g 0 = g (1 + 1)
    rw [hp0, hp2, wenger_eq_of_common_true e01 e12 h]
  have hac : a₀ ≠ c₀ := fun h => (by decide : (0 : Fin 6) ≠ 4) <| hg_inj <| by
    change g 0 = g (3 + 1)
    rw [hp0, hp4, wenger_eq_of_common_true e50 e45 h]
  have hxz : x₀ ≠ z₀ := fun h => (by decide : (1 : Fin 6) ≠ 5) <| hg_inj <| by
    change g (0 + 1) = g (4 + 1)
    rw [hp1, hp5, wenger_eq_of_common_false e01 e50 h]
  have hA : a₀ * (x₀ - z₀) + b₀ * (y₀ - x₀) + c₀ * (z₀ - y₀) = 0 := by
    calc a₀ * (x₀ - z₀) + b₀ * (y₀ - x₀) + c₀ * (z₀ - y₀)
        = a₀ * x₀ - b₀ * x₀ + b₀ * y₀ - c₀ * y₀ + c₀ * z₀ - a₀ * z₀ := by ring
      _ = (x₁ + a₁) - (x₁ + b₁) + (y₁ + b₁) - (y₁ + c₁) + (z₁ + c₁) - (z₁ + a₁) := by
          rw [e01.1, e12.1, e23.1, e34.1, e45.1, e50.1]
      _ = 0 := by ring
  have hB : a₀ ^ 2 * (x₀ - z₀) + b₀ ^ 2 * (y₀ - x₀) + c₀ ^ 2 * (z₀ - y₀) = 0 := by
    have hdx : x₁ - z₁ = a₀ * (x₀ - z₀) := by
      calc x₁ - z₁ = (x₁ + a₁) - (z₁ + a₁) := by ring
        _ = a₀ * x₀ - a₀ * z₀ := by rw [e01.1, e50.1]
        _ = a₀ * (x₀ - z₀) := by ring
    have hdy : y₁ - x₁ = b₀ * (y₀ - x₀) := by
      calc y₁ - x₁ = (y₁ + b₁) - (x₁ + b₁) := by ring
        _ = b₀ * y₀ - b₀ * x₀ := by rw [e23.1, e12.1]
        _ = b₀ * (y₀ - x₀) := by ring
    have hdz : z₁ - y₁ = c₀ * (z₀ - y₀) := by
      calc z₁ - y₁ = (z₁ + c₁) - (y₁ + c₁) := by ring
        _ = c₀ * z₀ - c₀ * y₀ := by rw [e45.1, e34.1]
        _ = c₀ * (z₀ - y₀) := by ring
    calc a₀ ^ 2 * (x₀ - z₀) + b₀ ^ 2 * (y₀ - x₀) + c₀ ^ 2 * (z₀ - y₀)
        = a₀ * (x₁ - z₁) + b₀ * (y₁ - x₁) + c₀ * (z₁ - y₁) := by rw [hdx, hdy, hdz]; ring
      _ = a₀ * x₁ - b₀ * x₁ + b₀ * y₁ - c₀ * y₁ + c₀ * z₁ - a₀ * z₁ := by ring
      _ = (x₂ + a₂) - (x₂ + b₂) + (y₂ + b₂) - (y₂ + c₂) + (z₂ + c₂) - (z₂ + a₂) := by
          rw [e01.2, e12.2, e23.2, e34.2, e45.2, e50.2]
      _ = 0 := by ring
  have hzero : (a₀ - c₀) * (a₀ - b₀) * (x₀ - z₀) = 0 := by
    calc (a₀ - c₀) * (a₀ - b₀) * (x₀ - z₀)
        = (a₀ ^ 2 * (x₀ - z₀) + b₀ ^ 2 * (y₀ - x₀) + c₀ ^ 2 * (z₀ - y₀)) -
          (b₀ + c₀) * (a₀ * (x₀ - z₀) + b₀ * (y₀ - x₀) + c₀ * (z₀ - y₀)) := by ring
      _ = 0 := by rw [hB, hA]; ring
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr hab))
    (sub_ne_zero.mpr hxz) hzero

private def wengerC8Verts (F : Type u) [Ring F] : Fin 8 → Bool × (F × F × F)
  | ⟨0, _⟩ => (false, (0, 0, 0))
  | ⟨1, _⟩ => (true, (0, 0, 0))
  | ⟨2, _⟩ => (false, (-1, 0, 0))
  | ⟨3, _⟩ => (true, (1, -1, 1))
  | ⟨4, _⟩ => (false, (0, 1, -1))
  | ⟨5, _⟩ => (true, (0, -1, 1))
  | ⟨6, _⟩ => (false, (-1, 1, 0))
  | ⟨7, _⟩ => (true, (-1, 0, 0))

/-- Exact girth `8` (bipartite, `egirth = 8`, `girth = 8`, every `C_k` for `3 ≤ k ≤ 7` forbidden,
and explicit `C_8` copy present) of `wengerC6Graph F` over EVERY field `F` of arbitrary
characteristic (including `ZMod 2`, `ZMod 3`, and `ℚ`). -/
theorem wengerC6Graph_bipartite_and_exact_girth_eight (F : Type u) [Field F] :
    (wengerC6Graph F).IsBipartite ∧
    (wengerC6Graph F).egirth = 8 ∧
    (wengerC6Graph F).girth = 8 ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ 7 → (SimpleGraph.cycleGraph k).Free (wengerC6Graph F)) ∧
    SimpleGraph.cycleGraph 8 ⊑ wengerC6Graph F := by
  have hbip : (wengerC6Graph F).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun v => if v.fst then (1 : Fin 2) else 0) fun {u v} hadj => by
      have hne := wengerAdj_fst_eq_not hadj
      cases hu : u.fst <;> cases hv : v.fst <;> simp_all⟩
  have hodd : ∀ m : ℕ, 1 ≤ m → (SimpleGraph.cycleGraph (2 * m + 1)).Free (wengerC6Graph F) := by
    intro m hm hcopy
    obtain ⟨v, p, _, hlen⟩ := (SimpleGraph.cycleGraph_isContained_iff (by omega)).mp hcopy
    have heven := SimpleGraph.isBipartite_iff_forall_walk_even_length.mp hbip v p
    rw [hlen] at heven
    exact Nat.not_even_iff_odd.mpr ⟨m, rfl⟩ heven
  have hno37 : ∀ k : ℕ, 3 ≤ k → k ≤ 7 → (SimpleGraph.cycleGraph k).Free (wengerC6Graph F) := by
    intro k hk3 hk7
    match k with
    | 3 => exact hodd 1 (by omega)
    | 4 => exact wengerC6Graph_no_C4 F
    | 5 => exact hodd 2 (by omega)
    | 6 => exact wengerC6Graph_no_C6 F
    | 7 => exact hodd 3 (by omega)
  have hC8 : SimpleGraph.cycleGraph 8 ⊑ wengerC6Graph F := by
    refine ⟨⟨⟨wengerC8Verts F, ?_⟩, ?_⟩⟩
    · intro i j hadj
      have hstep : i = j + 1 ∨ j = i + 1 := by
        simpa only [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add, add_comm] using hadj
      rcases hstep with rfl | rfl
      · fin_cases j <;> (dsimp only [wengerC6Graph, wengerC8Verts]; constructor <;> ring)
      · fin_cases i <;> (dsimp only [wengerC6Graph, wengerC8Verts]; constructor <;> ring)
    · intro i j hij
      change wengerC8Verts F i = wengerC8Verts F j at hij
      fin_cases i <;> fin_cases j <;>
        simp only [wengerC8Verts, Prod.mk.injEq, reduceCtorEq, false_and, true_and, and_true,
          and_false, one_ne_zero, zero_ne_one, neg_eq_zero, zero_eq_neg] at hij ⊢
  have hegirth : (wengerC6Graph F).egirth = 8 := by
    apply le_antisymm
    · obtain ⟨_, _, hp, hlen⟩ :=
        (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 8)).mp hC8
      simpa only [hlen, Nat.cast_ofNat] using hp.egirth_le_length
    · rw [SimpleGraph.le_egirth]
      intro a w hw
      have h3 : 3 ≤ w.length := hw.three_le_length
      have h8 : 8 ≤ w.length := by
        by_contra hlt
        exact hno37 w.length h3 (by omega)
          ((SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < w.length)).mpr ⟨a, w, hw, rfl⟩)
      exact_mod_cast h8
  exact ⟨hbip, hegirth, by rw [SimpleGraph.girth, hegirth]; rfl, hno37, hC8⟩

end Cslib.SimpleGraph.ErdosStoneMoonMoser
