/-
Copyright (c) 2026 Samuel Schlesinger, Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Dan Borkhus
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GreedyColoring
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype

/-!
# Proper colorings as functions

Sampling and counting arguments for colorings ([LevinPeres2017], Sections 3.3.1 and 14.3–14.4)
work with arbitrary maps `x : V → Fin q`, proper or not, rather than with the bundled
`SimpleGraph.Coloring`. This file provides the predicate `SimpleGraph.IsProperColoring`, the finset
`SimpleGraph.properColorings` of proper `q`-colorings, and the colors allowed at a vertex,
`Cslib.ForMathlib.SimpleGraph.allowedColors`: those absent from its neighbors. At most `Δ` colors
are excluded (`SimpleGraph.sub_maxDegree_le_card_allowedColors`), and recoloring a vertex of a
proper coloring with an allowed color keeps it proper
(`SimpleGraph.IsProperColoring.update_of_mem`). The proper colorings agreeing with a fixed coloring
`b` off a vertex set `U`, `SimpleGraph.frozenColorings`, are the state spaces of the approximate
counting algorithm of [LevinPeres2017], Section 14.4.2.

For bundled `SimpleGraph.Coloring` over any finite color set `α`, when `G` has an edge the proper
colorings are equidistributed among the ordered pairs of distinct colors on that edge by permuting
colors (`SimpleGraph.recolorOfEquiv`), so `Fintype.card α * (Fintype.card α - 1)` divides
`Fintype.card (G.Coloring α)` (`SimpleGraph.mul_sub_dvd_card_coloring`). This elementary counting
statement is not registered as a cited theorem.

## Main definitions

* `SimpleGraph.IsProperColoring`: adjacent vertices have different colors.
* `Cslib.ForMathlib.SimpleGraph.allowedColors`: the colors absent from the neighbors of a vertex.
* `SimpleGraph.properColorings`: the finset of proper `q`-colorings.
* `SimpleGraph.frozenColorings`: the proper colorings agreeing with `b` off `U`.

## Main results

* `SimpleGraph.isProperColoring_iff_exists_coloring`: proper colorings are the
  `SimpleGraph.Coloring`s.
* `SimpleGraph.sub_maxDegree_le_card_allowedColors`: at least `q - Δ` colors are allowed.
* `SimpleGraph.properColorings_nonempty`: proper colorings exist when `Δ < q`.
* `SimpleGraph.IsProperColoring.update_of_mem`: recoloring with an allowed color.
* `SimpleGraph.frozenColorings_univ`, `SimpleGraph.frozenColorings_empty`,
  `SimpleGraph.frozenColorings_erase`: nothing frozen, everything frozen, and freezing one more
  vertex.
* `SimpleGraph.mul_sub_dvd_card_coloring`: if `G` has an edge,
  `Fintype.card α * (Fintype.card α - 1)` divides `Fintype.card (G.Coloring α)`.

## References

* [LevinPeres2017], Sections 3.1, 3.3.1 and 14.4.2.
-/

public section

namespace SimpleGraph

variable {V : Type*} {q : ℕ}

section Proper

variable (G : SimpleGraph V)

/-- `x` is a proper coloring of `G`: adjacent vertices have different colors. -/
def IsProperColoring (x : V → Fin q) : Prop :=
  ∀ u v, G.Adj u v → x u ≠ x v

theorem isProperColoring_iff {x : V → Fin q} :
    G.IsProperColoring x ↔ ∀ u v, G.Adj u v → x u ≠ x v :=
  Iff.rfl

/-- Proper colorings are the colorings of `G` in the sense of `SimpleGraph.Coloring`. -/
theorem isProperColoring_iff_exists_coloring {x : V → Fin q} :
    G.IsProperColoring x ↔ ∃ C : G.Coloring (Fin q), ⇑C = x :=
  ⟨fun h => ⟨Coloring.mk x fun {u v} huv => h u v huv, rfl⟩,
    fun ⟨C, hC⟩ _ _ huv => hC ▸ C.valid huv⟩

end Proper

end SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*} {q : ℕ} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The colors absent from the neighbors of `w` under the coloring `x` ([LevinPeres2017],
Section 3.3.1). -/
def allowedColors (x : V → Fin q) (w : V) : Finset (Fin q) :=
  Finset.univ \ (G.neighborFinset w).image x

theorem mem_allowedColors {x : V → Fin q} {w : V} {c : Fin q} :
    c ∈ allowedColors G x w ↔ ∀ u, G.Adj w u → x u ≠ c := by
  simp [allowedColors]

end Cslib.ForMathlib.SimpleGraph

namespace SimpleGraph

open Cslib.ForMathlib.SimpleGraph (allowedColors)

variable {V : Type*} {q : ℕ} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At most `Δ` colors are excluded. -/
theorem sub_maxDegree_le_card_allowedColors (x : V → Fin q) (w : V) :
    q - G.maxDegree ≤ (allowedColors G x w).card := by
  have h1 : ((G.neighborFinset w).image x).card ≤ G.maxDegree :=
    Finset.card_image_le.trans (G.degree_le_maxDegree w)
  have h2 := Finset.le_card_sdiff ((G.neighborFinset w).image x) Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h2
  rw [allowedColors]
  omega

end SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*} {q : ℕ} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem allowedColors_nonempty (hq : G.maxDegree < q) (x : V → Fin q) (w : V) :
    (allowedColors G x w).Nonempty := by
  rw [← Finset.card_pos]
  have := G.sub_maxDegree_le_card_allowedColors x w
  omega

/-- The allowed colors at `w` depend only on the colors of the neighbors of `w`. -/
theorem allowedColors_congr {x y : V → Fin q} {w : V} (h : ∀ u, G.Adj w u → x u = y u) :
    allowedColors G x w = allowedColors G y w := by
  ext c
  simp only [mem_allowedColors]
  exact forall_congr' fun u => imp_congr_right fun hu => by rw [h u hu]

end Cslib.ForMathlib.SimpleGraph

namespace SimpleGraph

open Cslib.ForMathlib.SimpleGraph (allowedColors colorable_of_maxDegree_lt)

variable {V : Type*} {q : ℕ} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

instance (x : V → Fin q) : Decidable (G.IsProperColoring x) :=
  decidable_of_iff _ (isProperColoring_iff G).symm

variable {G} in
theorem IsProperColoring.mem_allowedColors {x : V → Fin q} (hx : G.IsProperColoring x) (w : V) :
    x w ∈ allowedColors G x w :=
  (Cslib.ForMathlib.SimpleGraph.mem_allowedColors G).2 fun u hu => (hx w u hu).symm

variable [DecidableEq V]

/-- The proper `q`-colorings of `G`. -/
def properColorings (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : Finset (V → Fin q) :=
  Finset.univ.filter fun x => G.IsProperColoring x

theorem mem_properColorings {x : V → Fin q} : x ∈ G.properColorings q ↔ G.IsProperColoring x := by
  simp [properColorings]

/-- **Greedy coloring**: if `Δ < q`, proper `q`-colorings exist. -/
theorem properColorings_nonempty (hq : G.maxDegree < q) : (G.properColorings q).Nonempty := by
  obtain ⟨C⟩ := colorable_of_maxDegree_lt G hq
  exact ⟨C, (mem_properColorings G).2 fun u v huv => C.valid huv⟩

/-- The proper colorings agreeing with `b` off `U`, the state space `X_k` of [LevinPeres2017],
Section 14.4.2, when `U` is the set of the first `k` vertices. -/
def frozenColorings (q : ℕ) (U : Finset V) (b : V → Fin q) : Finset (V → Fin q) :=
  Finset.univ.filter fun x => G.IsProperColoring x ∧ ∀ u ∉ U, x u = b u

variable {G}

theorem mem_frozenColorings {U : Finset V} {b x : V → Fin q} :
    x ∈ frozenColorings G q U b ↔ G.IsProperColoring x ∧ ∀ u ∉ U, x u = b u := by
  simp [frozenColorings]

theorem mem_frozenColorings_self {U : Finset V} {b : V → Fin q} (hb : G.IsProperColoring b) :
    b ∈ frozenColorings G q U b :=
  mem_frozenColorings.2 ⟨hb, fun _ _ => rfl⟩

theorem frozenColorings_univ (b : V → Fin q) :
    frozenColorings G q Finset.univ b = G.properColorings q := by
  ext x
  simp [mem_frozenColorings, mem_properColorings]

/-- With every vertex frozen, only `b` itself remains. -/
theorem frozenColorings_empty {b : V → Fin q} (hb : G.IsProperColoring b) :
    frozenColorings G q ∅ b = {b} := by
  ext x
  simp only [mem_frozenColorings, Finset.notMem_empty, not_false_eq_true, forall_const,
    Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    exact funext h
  · rintro rfl
    exact ⟨hb, fun _ => rfl⟩

/-- Freezing one more vertex `v` at its color in `b` keeps the colorings with `x v = b v`. -/
theorem frozenColorings_erase (U : Finset V) (b : V → Fin q) (v : V) :
    frozenColorings G q (U.erase v) b = (frozenColorings G q U b).filter fun x => x v = b v := by
  ext x
  simp only [Finset.mem_filter, mem_frozenColorings, Finset.mem_erase, not_and_or, not_not,
    ne_eq]
  exact ⟨fun ⟨hx, hb⟩ => ⟨⟨hx, fun u hu => hb u (.inr hu)⟩, hb v (.inl rfl)⟩,
    fun ⟨⟨hx, hb⟩, hv⟩ => ⟨hx, fun u hu => hu.elim (· ▸ hv) (hb u)⟩⟩

/-- Recoloring a vertex of a proper coloring with an allowed color gives a proper coloring. -/
theorem IsProperColoring.update_of_mem {x : V → Fin q} (hx : G.IsProperColoring x) {w : V}
    {c : Fin q} (hc : c ∈ allowedColors G x w) : G.IsProperColoring (Function.update x w c) := by
  rw [Cslib.ForMathlib.SimpleGraph.mem_allowedColors] at hc
  intro u v huv
  rcases eq_or_ne u w with rfl | hu
  · simpa [Function.update_of_ne (G.ne_of_adj huv).symm] using (hc v huv).symm
  · rcases eq_or_ne v w with rfl | hv
    · simpa [Function.update_of_ne hu] using hc u huv.symm
    · simpa [Function.update_of_ne hu, Function.update_of_ne hv] using hx u v huv

section Divisibility

omit [DecidableEq V] [DecidableRel G.Adj]

/-- If `G` has an edge, then `Fintype.card α * (Fintype.card α - 1)` divides the number of proper
vertex colorings `G.Coloring α`.

Restricting a proper coloring to the endpoints of the edge gives an embedding `Bool ↪ α`, and
permuting colors via `SimpleGraph.recolorOfEquiv` and `Equiv.Perm.exists_extending_pair` places all
fibers in bijection. With fewer than two colors `Bool ↪ α` is empty, so there are no proper
colorings and the product divides `0`. This elementary counting statement is not registered as a
cited theorem. -/
theorem mul_sub_dvd_card_coloring {α : Type*} {u v : V} [Fintype α] (huv : G.Adj u v) :
    Fintype.card α * (Fintype.card α - 1) ∣ Fintype.card (G.Coloring α) := by
  classical
  let φ : G.Coloring α → (Bool ↪ α) := fun C =>
    ⟨fun b => bif b then C u else C v, by
      intro a b
      cases a <;> cases b <;> simp [C.valid huv, (C.valid huv).symm]⟩
  cases isEmpty_or_nonempty (Bool ↪ α) with
  | inl _ =>
    have := Function.isEmpty φ
    simp
  | inr h =>
    obtain ⟨e₀⟩ := h
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv φ), Fintype.card_sigma]
    have hfiber (e : Bool ↪ α) :
        Fintype.card {C // φ C = e} = Fintype.card {C // φ C = e₀} := by
      obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e e₀ e.injective e₀.injective
      have hφ (C : G.Coloring α) (b : Bool) : φ (G.recolorOfEquiv σ C) b = σ (φ C b) := by
        cases b <;> simp [φ]
      refine Fintype.card_congr ((G.recolorOfEquiv σ).subtypeEquiv fun C => ?_)
      simp only [Function.Embedding.ext_iff, hφ]
      exact ⟨fun h b => (congrArg σ (h b)).trans (hσ b),
        fun h b => σ.injective ((h b).trans (hσ b).symm)⟩
    simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_embedding_eq,
      Fintype.card_bool, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
    rw [mul_comm (Fintype.card α - 1)]
    exact dvd_mul_right _ _

-- One color admits no proper coloring of an edge (`1 * (1 - 1) = 0` forces `card = 0`).
private example : IsEmpty ((⊤ : SimpleGraph (Fin 2)).Coloring (Fin 1)) :=
  Fintype.card_eq_zero_iff.mp <| zero_dvd_iff.mp <| by
    simpa using mul_sub_dvd_card_coloring (G := (⊤ : SimpleGraph (Fin 2))) (α := Fin 1)
      (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by decide)

-- Exhibiting a single proper coloring forces at least `|α| * (|α| - 1)` colorings on `K₂`.
private example :
    2 ≤ Fintype.card ((⊤ : SimpleGraph (Fin 2)).Coloring Bool) ∧
      6 ≤ Fintype.card ((⊤ : SimpleGraph (Fin 2)).Coloring (Fin 3)) :=
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  ⟨Nat.le_of_dvd (Fintype.card_pos_iff.mpr ⟨Coloring.mk (· == 1) (by decide)⟩)
      (mul_sub_dvd_card_coloring hadj),
    Nat.le_of_dvd (Fintype.card_pos_iff.mpr ⟨Coloring.mk Fin.castSucc (by decide)⟩)
      (mul_sub_dvd_card_coloring hadj)⟩

-- The edge hypothesis is essential: an edgeless vertex has `3` proper `Fin 3`-colorings (`6 ∤ 3`).
private example : ¬ 3 * (3 - 1) ∣ Fintype.card ((⊥ : SimpleGraph (Fin 1)).Coloring (Fin 3)) := by
  have hcard : Fintype.card ((⊥ : SimpleGraph (Fin 1)).Coloring (Fin 3)) = 3 :=
    (Fintype.card_congr
      { toFun := fun C : (⊥ : SimpleGraph (Fin 1)).Coloring (Fin 3) => C 0
        invFun := fun c : Fin 3 => Coloring.mk (fun _ => c) (by simp)
        left_inv := fun C => DFunLike.ext _ _ fun x => congrArg C (Subsingleton.elim 0 x)
        right_inv := fun _ => rfl }).trans (Fintype.card_fin 3)
  omega

end Divisibility

end SimpleGraph
