/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.TuttePolynomialAndStanleyReciprocity.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Tactic.SumRing

/-!
# The multigraph Tutte polynomial, deletion–contraction, universal recipe, and evaluation atlas

Defines the corank–nullity Tutte polynomial `tuttePoly G : MvPolynomial (Fin 2) ℤ` on finite
edge-indexed multigraphs `EdgeGraph V E` and establishes its core algebraic properties:

* Deletion–contraction recurrences on empty graphs, loops, bridges, and ordinary edges
  (`tuttePoly_of_isEmpty`, `tuttePoly_of_isLoop`, `tuttePoly_of_isBridge`,
  `tuttePoly_of_isOrdinary`).
* Multiplicativity on disjoint unions (`tuttePoly_edgeDisjointUnion`) and invariance under
  reversing edge orientations (`tuttePoly_flipOrient`).
* Nonnegativity of all coefficients (`coeff_tuttePoly_nonneg`) and degree bounds in terms of
  graphic rank and nullity (`degree_bounds_of_coeff_tuttePoly_ne_zero`).
* The division-free universal Tutte–Grothendieck recipe (`tutteRecipeEval`, `eq_tutteRecipeEval`)
  over arbitrary commutative rings `R`.
* The classical evaluation atlas at `(1, 1)` (maximal spanning forests), `(2, 1)` (edge forests),
  `(1, 2)` (rank-spanning subsets), `(2, 2)` (`2 ^ |E|`), and `(0, 0)` (`0` for nonempty `E`).

## Main definitions

* `Cslib.Combinatorics.TuttePolynomial.tuttePoly`: corank–nullity polynomial `T_G(X, Y)`.
* `Cslib.Combinatorics.TuttePolynomial.tutteRecipeEval`: division-free homogenized
  Tutte–Grothendieck recipe evaluation over a commutative ring `R`.
* `Cslib.Combinatorics.TuttePolynomial.IsEdgeForest`, `IsMaxForest`, `IsRankSpanning`: acyclic
  forests, maximal spanning forests, and rank-spanning edge subsets, with computable `Decidable`
  instances.

## Main results

* `Cslib.Combinatorics.TuttePolynomial.tuttePoly_of_isEmpty`, `tuttePoly_of_isLoop`,
  `tuttePoly_of_isBridge`, `tuttePoly_of_isOrdinary`: deletion–contraction recurrences.
* `Cslib.Combinatorics.TuttePolynomial.tuttePoly_edgeDisjointUnion`, `tuttePoly_flipOrient`:
  disjoint-union multiplicativity and orientation invariance.
* `Cslib.Combinatorics.TuttePolynomial.coeff_tuttePoly_nonneg`,
  `degree_bounds_of_coeff_tuttePoly_ne_zero`: coefficient nonnegativity and rank/nullity bounds.
* `Cslib.Combinatorics.TuttePolynomial.eq_tutteRecipeEval`: universal Tutte–Grothendieck recipe
  theorem over an arbitrary commutative ring.
* `Cslib.Combinatorics.TuttePolynomial.eval_tuttePoly_one_one`, `eval_tuttePoly_two_one`,
  `eval_tuttePoly_one_two`, `eval_tuttePoly_two_two`, `eval_tuttePoly_zero_zero`: evaluation atlas.

## Implementation notes

* `tuttePoly` is defined directly by the corank–nullity sum so that all deletion–contraction
  identities hold unconditionally without needing an edge ordering, while coefficient
  nonnegativity, degree bounds, and the universal recipe follow by induction on `|E|`.
* `tutteRecipeEval` avoids division by homogenizing `α ^ n(G) * β ^ r(G) * T_G(x₀ / β, y₀ / α)`,
  making `eq_tutteRecipeEval` valid over arbitrary commutative rings including `ℤ` and `ZMod m`.
* `IsMaxForest` is represented as a `Prop`-valued structure with named fields `rank_eq` and
  `card_eq`.

## References

* [B. Bollobás, *Modern Graph Theory*, Chapter X][Bollobas1998]
* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][Stanley1999]
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.TuttePolynomial

open Finset

universe u

variable {V V₁ V₂ E E₁ E₂ : Type u}

/-- Corank–nullity definition of the multigraph Tutte polynomial `T_G(X, Y) ∈ ℤ[X, Y]`. -/
@[expose] noncomputable def tuttePoly [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) : MvPolynomial (Fin 2) ℤ :=
  ∑ A : Finset E,
    (MvPolynomial.X 0 - 1) ^ (edgeRank G univ - edgeRank G A) *
      (MvPolynomial.X 1 - 1) ^ (edgeNullity G A)

private theorem sum_finset_split_edge [Fintype E] [DecidableEq E] {M : Type*} [AddCommMonoid M]
    (e : E) (f : Finset E → M) :
    ∑ A : Finset E, f A =
      ∑ B : Finset {e' : E // e' ≠ e}, (f (liftDelSet B) + f (insert e (liftDelSet B))) := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun A : Finset E => e ∈ A), add_comm,
    Finset.sum_add_distrib]
  congr 1
  · refine (Finset.sum_bij (fun (B : Finset {e' : E // e' ≠ e}) _ => liftDelSet B)
      (fun B _ => mem_filter.mpr ⟨mem_univ _, not_mem_liftDelSet B⟩)
      (fun _ _ _ _ h => liftDelSet_injective h)
      (fun A hA => ⟨univ.filter fun y => y.val ∈ A, mem_univ _,
        liftDelSet_filter_of_notMem (mem_filter.mp hA).right⟩)
      (fun _ _ => rfl)).symm
  · refine (Finset.sum_bij (fun (B : Finset {e' : E // e' ≠ e}) _ => insert e (liftDelSet B))
      (fun B _ => mem_filter.mpr ⟨mem_univ _, mem_insert_self e _⟩)
      (fun _ _ _ _ h => insert_liftDelSet_injective h)
      (fun A hA => ⟨univ.filter fun y => y.val ∈ A, mem_univ _,
        insert_liftDelSet_filter_of_mem (mem_filter.mp hA).right⟩)
      (fun _ _ => rfl)).symm

attribute [scoped grind =] edgeNullity

/-- The empty edge set has nullity `0`. -/
@[simp, scoped grind =] theorem edgeNullity_empty [Fintype V] [DecidableEq V] (G : EdgeGraph V E) :
    edgeNullity G ∅ = 0 := by
  classical
  grind

/-- An edgeless multigraph has Tutte polynomial `1`. -/
@[simp, scoped grind =] theorem tuttePoly_of_isEmpty [Fintype V] [DecidableEq V] [Fintype E]
    [IsEmpty E] (G : EdgeGraph V E) :
    tuttePoly G = 1 := by
  classical
  let : Unique (Finset E) := ⟨⟨∅⟩, eq_empty_of_isEmpty⟩
  rw [tuttePoly, Fintype.sum_unique]
  simp [eq_empty_of_isEmpty]

/-- Nullity update when inserting a fresh edge `e ∉ A`. -/
theorem edgeNullity_insert [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (A : Finset E) {e : E} (he : e ∉ A) :
    edgeNullity G (insert e A) =
      if EdgeConn G A (G.ends e).fst (G.ends e).snd then edgeNullity G A + 1
      else edgeNullity G A := by
  have := card_insert_of_notMem he
  split_ifs <;> grind

/-- Nullity in `deleteEdge G e` equals nullity in `G` on `liftDelSet B`. -/
@[simp, scoped grind =] theorem edgeNullity_deleteEdge [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (e : E) (B : Finset {e' : E // e' ≠ e}) :
    edgeNullity (deleteEdge G e) B = edgeNullity G (liftDelSet B) := by
  classical
  grind

/-- Nullity in `contractEdge G e` equals nullity in `G` on `insert e (liftDelSet B)`. -/
theorem edgeNullity_contractEdge [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) {e : E} (hnl : ¬ IsLoop G e) (B : Finset {e' : E // e' ≠ e}) :
    edgeNullity (contractEdge G e) B = edgeNullity G (insert e (liftDelSet B)) := by
  have := edgeRank_contractEdge G hnl B
  have := card_insert_of_notMem (not_mem_liftDelSet B)
  grind

/-- Deleting a non-bridge decreases full nullity by `1`. -/
theorem edgeNullity_deleteEdge_univ_of_edgeConn [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) {e : E}
    (hc : EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd) :
    edgeNullity (deleteEdge G e) univ + 1 = edgeNullity G univ := by
  have h := edgeNullity_insert G (univ.erase e) (notMem_erase e univ)
  rw [insert_erase (mem_univ e)] at h
  grind

scoped grind_pattern edgeNullity_deleteEdge_univ_of_edgeConn => edgeNullity (deleteEdge G e) univ

/-- Deleting a bridge preserves full nullity. -/
theorem edgeNullity_deleteEdge_univ_of_isBridge [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : EdgeGraph V E) {e : E} (hbr : IsBridge G e) :
    edgeNullity G univ = edgeNullity (deleteEdge G e) univ := by
  have h := edgeNullity_insert G (univ.erase e) (notMem_erase e univ)
  rw [insert_erase (mem_univ e)] at h
  grind

scoped grind_pattern edgeNullity_deleteEdge_univ_of_isBridge => edgeNullity (deleteEdge G e) univ

/-- Contracting a non-loop edge preserves full nullity. -/
@[scoped grind =] theorem edgeNullity_contractEdge_univ [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : EdgeGraph V E) {e : E} (hnl : ¬ IsLoop G e) :
    edgeNullity (contractEdge G e) univ = edgeNullity G univ := by
  have h := edgeNullity_contractEdge G hnl (univ : Finset {e' : E // e' ≠ e})
  rwa [liftDelSet_univ, insert_erase (mem_univ e)] at h

/-- A loop multiplies the Tutte polynomial by `Y`. -/
theorem tuttePoly_of_isLoop [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) {e : E} (he : IsLoop G e) :
    tuttePoly G = MvPolynomial.X 1 * tuttePoly (deleteEdge G e) := by
  have hruniv := edgeRank_deleteEdge_univ_of_edgeConn G (edgeConn_of_isLoop he)
  rw [tuttePoly, tuttePoly, sum_finset_split_edge e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hconn : EdgeConn G (liftDelSet B) (G.ends e).fst (G.ends e).snd := edgeConn_of_isLoop he
  rw [edgeRank_insert, edgeNullity_insert G (liftDelSet B) (not_mem_liftDelSet B)]
  simp only [hconn, ↓reduceIte, ← hruniv, ← edgeRank_deleteEdge G e B,
    ← edgeNullity_deleteEdge G e B, pow_succ]
  ring

/-- A bridge multiplies the Tutte polynomial by `X`. -/
theorem tuttePoly_of_isBridge [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) {e : E} (he : IsBridge G e) :
    tuttePoly G = MvPolynomial.X 0 * tuttePoly (deleteEdge G e) := by
  have hruniv := edgeRank_deleteEdge_univ_of_isBridge G he
  rw [tuttePoly, tuttePoly, sum_finset_split_edge e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hnot := not_edgeConn_liftDelSet_of_isBridge G he B
  have hr1 : edgeRank G univ - edgeRank G (liftDelSet B) =
      (edgeRank (deleteEdge G e) univ - edgeRank (deleteEdge G e) B) + 1 := by grind
  have hr2 : edgeRank G univ - edgeRank G (insert e (liftDelSet B)) =
      edgeRank (deleteEdge G e) univ - edgeRank (deleteEdge G e) B := by grind
  have hn2 : edgeNullity G (insert e (liftDelSet B)) = edgeNullity (deleteEdge G e) B := by
    rw [edgeNullity_insert G (liftDelSet B) (not_mem_liftDelSet B)]
    simp [hnot]
  rw [hr1, hr2, hn2, ← edgeNullity_deleteEdge G e B, pow_succ]
  ring

/-- Deletion–contraction recurrence `T_G = T_{G \ e} + T_{G / e}` for every ordinary edge `e`. -/
theorem tuttePoly_of_isOrdinary [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) {e : E} (he : IsOrdinary G e) :
    tuttePoly G = tuttePoly (deleteEdge G e) + tuttePoly (contractEdge G e) := by
  have hr_del := edgeRank_deleteEdge_univ_of_edgeConn G (by_contra he.not_bridge)
  rw [tuttePoly, tuttePoly, tuttePoly, sum_finset_split_edge e, Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun B _ => ?_
  · simp [hr_del]
  · have hsub : edgeRank G univ - edgeRank G (insert e (liftDelSet B)) =
        edgeRank (contractEdge G e) univ - edgeRank (contractEdge G e) B := by
      have := edgeRank_contractEdge G he.not_loop B
      have := edgeRank_contractEdge_univ G he.not_loop
      omega
    rw [hsub, edgeNullity_contractEdge G he.not_loop B]

/-! ### Disjoint Union Multiplicativity and Orientation Invariance -/

section DisjointUnion

private def splitUnionEdges [Fintype E₁] [Fintype E₂] [DecidableEq E₁] [DecidableEq E₂] :
    Finset (E₁ ⊕ E₂) ≃ Finset E₁ × Finset E₂ where
  toFun A := (univ.filter fun e₁ => Sum.inl e₁ ∈ A, univ.filter fun e₂ => Sum.inr e₂ ∈ A)
  invFun p :=
    p.fst.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ p.snd.map ⟨Sum.inr, Sum.inr_injective⟩
  left_inv A := by
    ext e
    cases e <;> simp
  right_inv := fun ⟨A₁, A₂⟩ => by
    ext e <;> simp

private theorem edgeConn_edgeDisjointUnion_iff [Fintype E₁] [Fintype E₂]
    [DecidableEq E₁] [DecidableEq E₂]
    (G₁ : EdgeGraph V₁ E₁) (G₂ : EdgeGraph V₂ E₂) (A₁ : Finset E₁) (A₂ : Finset E₂)
    (x y : V₁ ⊕ V₂) :
    EdgeConn (edgeDisjointUnion G₁ G₂) (splitUnionEdges.symm (A₁, A₂)) x y ↔
      match x, y with
      | Sum.inl a, Sum.inl b => EdgeConn G₁ A₁ a b
      | Sum.inr a, Sum.inr b => EdgeConn G₂ A₂ a b
      | _, _ => False := by
  let A := splitUnionEdges.symm (A₁, A₂)
  let φ : V₁ ⊕ V₂ → Quotient (connSetoid G₁ A₁) ⊕ Quotient (connSetoid G₂ A₂) :=
    Sum.map (Quotient.mk _) (Quotient.mk _)
  have hφ_iff : ∀ u v, φ u = φ v ↔ match u, v with
      | Sum.inl a, Sum.inl b => EdgeConn G₁ A₁ a b
      | Sum.inr a, Sum.inr b => EdgeConn G₂ A₂ a b
      | _, _ => False := by
    rintro (a | a) (b | b) <;> simp [φ, Quotient.eq, connSetoid]
  constructor
  · intro h
    rw [← hφ_iff]
    refine Relation.eqvGen_le (r := EdgeAdj (edgeDisjointUnion G₁ G₂) A)
      (r' := fun u v => φ u = φ v) ?_ x y h
    rintro a b ⟨e₁ | e₂, he, h | h⟩
    · have he₁ : e₁ ∈ A₁ := by simpa [A, splitUnionEdges] using he
      simp only [edgeDisjointUnion_ends_inl, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact congrArg Sum.inl (Quotient.sound (edgeConn_of_mem he₁))
    · have he₁ : e₁ ∈ A₁ := by simpa [A, splitUnionEdges] using he
      simp only [edgeDisjointUnion_ends_inl, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact congrArg Sum.inl (Quotient.sound (edgeConn_of_mem he₁)).symm
    · have he₂ : e₂ ∈ A₂ := by simpa [A, splitUnionEdges] using he
      simp only [edgeDisjointUnion_ends_inr, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact congrArg Sum.inr (Quotient.sound (edgeConn_of_mem he₂))
    · have he₂ : e₂ ∈ A₂ := by simpa [A, splitUnionEdges] using he
      simp only [edgeDisjointUnion_ends_inr, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact congrArg Sum.inr (Quotient.sound (edgeConn_of_mem he₂)).symm
  · have hlift : ∀ {W F : Type u} (H : EdgeGraph W F) (B : Finset F)
        (iV : W → V₁ ⊕ V₂) (iE : F → E₁ ⊕ E₂),
        (∀ e ∈ B, iE e ∈ A) →
        (∀ e, (edgeDisjointUnion G₁ G₂).ends (iE e) = (iV (H.ends e).fst, iV (H.ends e).snd)) →
        ∀ u v, EdgeConn H B u v → EdgeConn (edgeDisjointUnion G₁ G₂) A (iV u) (iV v) := by
      intro W F H B iV iE hmem hends u v h
      induction h with
      | rel a b hab =>
        rcases hab with ⟨e, he, h1 | h2⟩
        · exact Relation.EqvGen.rel _ _ ⟨iE e, hmem e he, Or.inl (by rw [hends e, h1])⟩
        · exact Relation.EqvGen.rel _ _ ⟨iE e, hmem e he, Or.inr (by rw [hends e, h2])⟩
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    cases x <;> cases y
    · exact hlift G₁ A₁ Sum.inl Sum.inl (fun _ he => by simp [A, splitUnionEdges, he])
        (fun _ => by simp [edgeDisjointUnion]) _ _
    · exact False.elim
    · exact False.elim
    · exact hlift G₂ A₂ Sum.inr Sum.inr (fun _ he => by simp [A, splitUnionEdges, he])
        (fun _ => rfl) _ _

private theorem compCount_edgeDisjointUnion [Fintype V₁] [DecidableEq V₁] [Fintype E₁]
    [DecidableEq E₁] [Fintype V₂] [DecidableEq V₂] [Fintype E₂] [DecidableEq E₂]
    (G₁ : EdgeGraph V₁ E₁) (G₂ : EdgeGraph V₂ E₂) (A₁ : Finset E₁) (A₂ : Finset E₂) :
    compCount (edgeDisjointUnion G₁ G₂) (splitUnionEdges.symm (A₁, A₂)) =
      compCount G₁ A₁ + compCount G₂ A₂ := by
  have hconn := edgeConn_edgeDisjointUnion_iff G₁ G₂ A₁ A₂
  change Fintype.card _ = Fintype.card _ + Fintype.card _
  rw [← Fintype.card_sum]
  refine Fintype.card_congr
    { toFun := Quotient.lift (Sum.map (Quotient.mk _) (Quotient.mk _)) fun x y h => by
        have h' := (hconn x y).mp h
        cases x <;> cases y <;> simp only at h'
        · exact congrArg Sum.inl (Quotient.sound h')
        · exact congrArg Sum.inr (Quotient.sound h')
      invFun := Sum.elim
        (Quotient.lift (fun a => Quotient.mk _ (Sum.inl a))
          fun a b h => Quotient.sound ((hconn (Sum.inl a) (Sum.inl b)).mpr h))
        (Quotient.lift (fun a => Quotient.mk _ (Sum.inr a))
          fun a b h => Quotient.sound ((hconn (Sum.inr a) (Sum.inr b)).mpr h))
      left_inv := fun q => Quotient.inductionOn q fun x => by cases x <;> rfl
      right_inv := fun s => by
        cases s with
        | inl q₁ => exact Quotient.inductionOn q₁ fun _ => rfl
        | inr q₂ => exact Quotient.inductionOn q₂ fun _ => rfl }

/-- Multiplicativity of the Tutte polynomial on disjoint unions. -/
theorem tuttePoly_edgeDisjointUnion [Fintype V₁] [DecidableEq V₁] [Fintype E₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype E₂]
    (G₁ : EdgeGraph V₁ E₁) (G₂ : EdgeGraph V₂ E₂) :
    tuttePoly (edgeDisjointUnion G₁ G₂) = tuttePoly G₁ * tuttePoly G₂ := by
  classical
  have hrank (A₁ : Finset E₁) (A₂ : Finset E₂) :
      edgeRank (edgeDisjointUnion G₁ G₂) (splitUnionEdges.symm (A₁, A₂)) =
        edgeRank G₁ A₁ + edgeRank G₂ A₂ := by
    have := compCount_edgeDisjointUnion G₁ G₂ A₁ A₂
    have := Fintype.card_sum (α := V₁) (β := V₂)
    grind
  have hcardA (A₁ : Finset E₁) (A₂ : Finset E₂) :
      (splitUnionEdges.symm (A₁, A₂)).card = A₁.card + A₂.card := by
    have hdisj : Disjoint (A₁.map ⟨Sum.inl, Sum.inl_injective⟩)
        (A₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases mem_map.mp h1 with ⟨_, _, rfl⟩
      rcases mem_map.mp h2 with ⟨_, _, h⟩
      cases h
    simpa [splitUnionEdges] using card_union_of_disjoint hdisj
  have hnull (A₁ : Finset E₁) (A₂ : Finset E₂) :
      edgeNullity (edgeDisjointUnion G₁ G₂) (splitUnionEdges.symm (A₁, A₂)) =
        edgeNullity G₁ A₁ + edgeNullity G₂ A₂ := by
    have := hcardA A₁ A₂
    have := hrank A₁ A₂
    grind
  have huniv_eq : splitUnionEdges.symm (univ, univ) = (univ : Finset (E₁ ⊕ E₂)) := by
    ext e
    cases e <;> simp [splitUnionEdges]
  rw [tuttePoly, tuttePoly, tuttePoly, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv splitUnionEdges _ _ fun A => ?_
  have hA := splitUnionEdges.symm_apply_apply A
  set A₁ := (splitUnionEdges A).fst
  set A₂ := (splitUnionEdges A).snd
  have hrA := hA ▸ hrank A₁ A₂
  have hrU := huniv_eq ▸ hrank univ univ
  have hnA := hA ▸ hnull A₁ A₂
  have hsub : edgeRank (edgeDisjointUnion G₁ G₂) univ - edgeRank (edgeDisjointUnion G₁ G₂) A =
      (edgeRank G₁ univ - edgeRank G₁ A₁) + (edgeRank G₂ univ - edgeRank G₂ A₂) := by grind
  rw [hsub, hnA, pow_add, pow_add]
  ring

end DisjointUnion

/-- The Tutte polynomial is invariant under reversing edge orientations. -/
theorem tuttePoly_flipOrient [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (s : E → Bool) :
    tuttePoly (flipOrient G s) = tuttePoly G := by
  classical
  have hadj (A : Finset E) (u v : V) : EdgeAdj (flipOrient G s) A u v ↔ EdgeAdj G A u v := by
    simp only [EdgeAdj, flipOrient_ends]
    refine exists_congr fun e => and_congr_right fun _ => ?_
    cases s e
    · simp
    · simp only [↓reduceIte, Prod.ext_iff]
      tauto
  have hconn (A : Finset E) (u v : V) : EdgeConn (flipOrient G s) A u v ↔ EdgeConn G A u v :=
    ⟨Relation.EqvGen.mono (fun a b h => (hadj A a b).mp h) u v,
     Relation.EqvGen.mono (fun a b h => (hadj A a b).mpr h) u v⟩
  have hcomp (A : Finset E) : compCount (flipOrient G s) A = compCount G A :=
    compCount_eq_of_edgeConn_iff (hconn A)
  rw [tuttePoly, tuttePoly]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [edgeRank, edgeNullity, hcomp]

/-! ### Coefficient Nonnegativity, Degree Bounds, and Universal Recipe -/

private theorem edgeGraph_delCon_ind
    (P : ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F],
      EdgeGraph W F → Prop)
    (hEmpty : ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
      [IsEmpty F] (G : EdgeGraph W F), P G)
    (hLoop : ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
      (G : EdgeGraph W F) (e : F), IsLoop G e → P (deleteEdge G e) → P G)
    (hBridge : ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
      (G : EdgeGraph W F) (e : F), IsBridge G e → P (deleteEdge G e) → P G)
    (hOrd : ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
      (G : EdgeGraph W F) (e : F), IsOrdinary G e →
        P (deleteEdge G e) → P (contractEdge G e) → P G)
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : EdgeGraph V E) : P G := by
  suffices ∀ n : ℕ, ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F],
      Fintype.card F = n → ∀ (G : EdgeGraph W F), P G from
    this (Fintype.card E) rfl G
  intro n
  induction n with
  | zero =>
    intro W F _ _ _ _ hcard G
    have : IsEmpty F := Fintype.card_eq_zero_iff.mp hcard
    exact hEmpty G
  | succ n ih =>
    intro W F _ _ _ _ hcard G
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card F)
    have hcard' : Fintype.card {e' : F // e' ≠ e} = n := by grind [card_subtype_ne e]
    by_cases hloop : IsLoop G e
    · exact hLoop G e hloop (ih hcard' (deleteEdge G e))
    · by_cases hbr : IsBridge G e
      · exact hBridge G e hbr (ih hcard' (deleteEdge G e))
      · exact hOrd G e ⟨hloop, hbr⟩ (ih hcard' (deleteEdge G e)) (ih hcard' (contractEdge G e))

/-- Every coefficient of `tuttePoly G` is nonnegative. -/
theorem coeff_tuttePoly_nonneg [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (m : Fin 2 →₀ ℕ) :
    0 ≤ (tuttePoly G).coeff m := by
  classical
  refine edgeGraph_delCon_ind (fun G => ∀ m, 0 ≤ (tuttePoly G).coeff m)
    (fun G m => by
      simp only [tuttePoly_of_isEmpty, MvPolynomial.coeff_one]
      split_ifs <;> omega)
    (fun G e h ih m => by
      rw [tuttePoly_of_isLoop G h, MvPolynomial.coeff_X_mul']
      split_ifs
      · exact ih _
      · exact le_rfl)
    (fun G e h ih m => by
      rw [tuttePoly_of_isBridge G h, MvPolynomial.coeff_X_mul']
      split_ifs
      · exact ih _
      · exact le_rfl)
    (fun G e h ihd ihc m => by
      rw [tuttePoly_of_isOrdinary G h, AddMonoidAlgebra.coeff_add, add_apply]
      exact add_nonneg (ihd m) (ihc m))
    G m

/-- Nonzero monomials of `tuttePoly G` have `X`-degree `≤ edgeRank G univ` and `Y`-degree
`≤ edgeNullity G univ`. -/
theorem degree_bounds_of_coeff_tuttePoly_ne_zero
    [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) {m : Fin 2 →₀ ℕ} (hm : (tuttePoly G).coeff m ≠ 0) :
    m 0 ≤ edgeRank G univ ∧ m 1 ≤ edgeNullity G univ := by
  classical
  refine edgeGraph_delCon_ind
    (fun G => ∀ {m}, (tuttePoly G).coeff m ≠ 0 → m 0 ≤ edgeRank G univ ∧ m 1 ≤ edgeNullity G univ)
    (fun G m hm => by
      simp only [tuttePoly_of_isEmpty, MvPolynomial.coeff_one] at hm
      split_ifs at hm with h0
      · subst h0
        simp
      · exact absurd rfl hm)
    (fun G e hloop ih m hm => by
      have hc := edgeConn_of_isLoop hloop (A := univ.erase e)
      rw [tuttePoly_of_isLoop G hloop, MvPolynomial.coeff_X_mul'] at hm
      split_ifs at hm with hi
      · obtain ⟨hr, hn⟩ := ih hm
        have hpos : 1 ≤ m 1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at hr hn
        grind
      · exact absurd rfl hm)
    (fun G e hbr ih m hm => by
      rw [tuttePoly_of_isBridge G hbr, MvPolynomial.coeff_X_mul'] at hm
      split_ifs at hm with hi
      · obtain ⟨hr, hn⟩ := ih hm
        have hpos : 1 ≤ m 0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at hr hn
        grind
      · exact absurd rfl hm)
    (fun G e hord ihd ihc m hm => by
      have hc : EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd := by_contra hord.not_bridge
      rw [tuttePoly_of_isOrdinary G hord, AddMonoidAlgebra.coeff_add, add_apply] at hm
      by_cases h1 : (tuttePoly (deleteEdge G e)).coeff m ≠ 0
      · obtain ⟨hr, hn⟩ := ihd h1
        grind
      · have h2 : (tuttePoly (contractEdge G e)).coeff m ≠ 0 := by
          push Not at h1
          rwa [h1, zero_add] at hm
        obtain ⟨hr, hn⟩ := ihc h2
        grind)
    G hm

/-- Division-free homogenized Tutte–Grothendieck recipe evaluation over an arbitrary commutative
ring `R` (matching `α ^ n(G) * β ^ r(G) * T_G(x₀ / β, y₀ / α)` when `α, β` are invertible). -/
@[expose] noncomputable def tutteRecipeEval {R : Type*} [CommRing R]
    [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (α β x₀ y₀ : R) : R :=
  ∑ i ∈ range (edgeRank G univ + 1),
    ∑ j ∈ range (edgeNullity G univ + 1),
      ((tuttePoly G).coeff (Finsupp.single 0 i + Finsupp.single 1 j) : R) *
        x₀ ^ i * y₀ ^ j * α ^ (edgeNullity G univ - j) * β ^ (edgeRank G univ - i)

/-- Coefficient formula for multiplication by `X = MvPolynomial.X 0`. -/
@[simp, scoped grind =] theorem coeff_X_zero_mul_single {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin 2) R) (i j : ℕ) :
    (MvPolynomial.X 0 * p).coeff (Finsupp.single 0 i + Finsupp.single 1 j) =
      if i = 0 then 0 else p.coeff (Finsupp.single 0 (i - 1) + Finsupp.single 1 j) := by
  rw [MvPolynomial.coeff_X_mul']
  by_cases hi : i = 0
  · subst hi
    simp
  · have hsub : Finsupp.single 0 i + Finsupp.single 1 j - Finsupp.single (0 : Fin 2) 1 =
        Finsupp.single 0 (i - 1) + Finsupp.single 1 j := by
      ext a
      fin_cases a <;> simp
    simp [hi, hsub]

/-- Coefficient formula for multiplication by `Y = MvPolynomial.X 1`. -/
@[simp, scoped grind =] theorem coeff_X_one_mul_single {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin 2) R) (i j : ℕ) :
    (MvPolynomial.X 1 * p).coeff (Finsupp.single 0 i + Finsupp.single 1 j) =
      if j = 0 then 0 else p.coeff (Finsupp.single 0 i + Finsupp.single 1 (j - 1)) := by
  rw [MvPolynomial.coeff_X_mul']
  by_cases hj : j = 0
  · subst hj
    simp
  · have hsub : Finsupp.single 0 i + Finsupp.single 1 j - Finsupp.single (1 : Fin 2) 1 =
        Finsupp.single 0 i + Finsupp.single 1 (j - 1) := by
      ext a
      fin_cases a <;> simp
    simp [hj, hsub]

private theorem tutteRecipeEval_extend_bounds {R : Type*} [CommRing R]
    [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (α β x₀ y₀ : R) {r n : ℕ}
    (hr : edgeRank G univ ≤ r) (hn : edgeNullity G univ ≤ n) :
    ∑ i ∈ range (r + 1),
      ∑ j ∈ range (n + 1),
        ((tuttePoly G).coeff (Finsupp.single 0 i + Finsupp.single 1 j) : R) *
          x₀ ^ i * y₀ ^ j * α ^ (n - j) * β ^ (r - i) =
      α ^ (n - edgeNullity G univ) * β ^ (r - edgeRank G univ) *
        tutteRecipeEval G α β x₀ y₀ := by
  rw [tutteRecipeEval, Finset.mul_sum]
  symm
  refine Finset.sum_subset_zero_on_sdiff (range_mono (Nat.succ_le_succ hr)) ?_ ?_
  · intro i hi
    simp only [mem_sdiff, mem_range] at hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 : (tuttePoly G).coeff (Finsupp.single 0 i + Finsupp.single 1 j) = 0 := by
      by_contra hne
      have hdeg := (degree_bounds_of_coeff_tuttePoly_ne_zero G hne).left
      simp only [add_apply, Finsupp.single_eq_same] at hdeg
      omega
    simp [h0]
  · intro i hi
    have hi_le : i ≤ edgeRank G univ := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [Finset.mul_sum]
    refine Finset.sum_subset_zero_on_sdiff (range_mono (Nat.succ_le_succ hn)) ?_ ?_
    · intro j hj
      simp only [mem_sdiff, mem_range] at hj
      have h0 : (tuttePoly G).coeff (Finsupp.single 0 i + Finsupp.single 1 j) = 0 := by
        by_contra hne
        have hdeg := (degree_bounds_of_coeff_tuttePoly_ne_zero G hne).right
        simp only [add_apply, Finsupp.single_eq_same] at hdeg
        omega
      simp [h0]
    · intro j hj
      have hj_le : j ≤ edgeNullity G univ := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [show r - i = (r - edgeRank G univ) + (edgeRank G univ - i) by omega,
        show n - j = (n - edgeNullity G univ) + (edgeNullity G univ - j) by omega,
        pow_add, pow_add]
      ring

/-- **Universal Tutte–Grothendieck recipe theorem**: any multigraph invariant over any commutative
ring `R` obeying the empty, loop, bridge, and ordinary deletion–contraction recurrences equals
`tutteRecipeEval G α β x₀ y₀`. -/
theorem eq_tutteRecipeEval {R : Type*} [CommRing R] (α β x₀ y₀ : R)
    (inv : ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F],
      EdgeGraph W F → R)
    (hEmpty : ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
      [IsEmpty F] (G : EdgeGraph W F), inv G = 1)
    (hLoop : ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
      (G : EdgeGraph W F) (e : F), IsLoop G e → inv G = y₀ * inv (deleteEdge G e))
    (hBridge : ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
      (G : EdgeGraph W F) (e : F), IsBridge G e → inv G = x₀ * inv (deleteEdge G e))
    (hOrd : ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
      (G : EdgeGraph W F) (e : F), IsOrdinary G e →
        inv G = α * inv (deleteEdge G e) + β * inv (contractEdge G e))
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : EdgeGraph V E) :
    inv G = tutteRecipeEval G α β x₀ y₀ := by
  refine edgeGraph_delCon_ind (fun G => inv G = tutteRecipeEval G α β x₀ y₀)
    (fun G => by
      rw [hEmpty G, tutteRecipeEval, eq_empty_of_isEmpty (univ : Finset _)]
      simp [MvPolynomial.coeff_one])
    (fun G e hloop ih => by
      have hruniv := (edgeRank_deleteEdge_univ_of_edgeConn G (edgeConn_of_isLoop hloop)).symm
      have hnuniv := (edgeNullity_deleteEdge_univ_of_edgeConn G (edgeConn_of_isLoop hloop)).symm
      rw [hLoop G e hloop, ih, tutteRecipeEval, tutteRecipeEval,
        tuttePoly_of_isLoop G hloop, hruniv, hnuniv]
      conv_rhs => enter [2, i]; rw [Finset.sum_range_succ']
      sum_ring [coeff_X_one_mul_single, ↓reduceIte, Int.cast_zero, zero_mul, Nat.succ_ne_zero,
        Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_succ])
    (fun G e hbr ih => by
      have hruniv := edgeRank_deleteEdge_univ_of_isBridge G hbr
      have hnuniv := edgeNullity_deleteEdge_univ_of_isBridge G hbr
      rw [hBridge G e hbr, ih, tutteRecipeEval, tutteRecipeEval,
        tuttePoly_of_isBridge G hbr, hruniv, hnuniv]
      conv_rhs => rw [Finset.sum_range_succ']
      sum_ring [coeff_X_zero_mul_single, ↓reduceIte, Int.cast_zero, zero_mul, Nat.succ_ne_zero,
        Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_succ])
    (fun G e hord ihd ihc => by
      have hc : EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd := by_contra hord.not_bridge
      have hdel_eq := tutteRecipeEval_extend_bounds (deleteEdge G e) α β x₀ y₀
        (r := edgeRank G univ) (n := edgeNullity G univ) (by grind) (by grind)
      have hcon_eq := tutteRecipeEval_extend_bounds (contractEdge G e) α β x₀ y₀
        (r := edgeRank G univ) (n := edgeNullity G univ) (by grind) (by grind)
      rw [show edgeNullity G univ - edgeNullity (deleteEdge G e) univ = 1 by grind,
        show edgeRank G univ - edgeRank (deleteEdge G e) univ = 0 by grind,
        pow_one, pow_zero, mul_one] at hdel_eq
      rw [show edgeNullity G univ - edgeNullity (contractEdge G e) univ = 0 by grind,
        show edgeRank G univ - edgeRank (contractEdge G e) univ = 1 by grind,
        pow_zero, pow_one, one_mul] at hcon_eq
      rw [hOrd G e hord, ihd, ihc, ← hdel_eq, ← hcon_eq, tutteRecipeEval,
        tuttePoly_of_isOrdinary G hord]
      sum_ring [AddMonoidAlgebra.coeff_add, add_apply, Int.cast_add])
    G

/-! ### Forest Predicates and Evaluation Atlas -/

/-- An edge subset `A` is an acyclic forest when its rank equals its cardinality. -/
@[expose, scoped grind =] def IsEdgeForest [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : Prop :=
  edgeRank G A = A.card

/-- An edge subset `A` is a maximal (spanning) forest when its rank and cardinality both equal
`edgeRank G univ`. -/
structure IsMaxForest [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (A : Finset E) : Prop where
  /-- The subset attains full graphic matroid rank. -/
  rank_eq : edgeRank G A = edgeRank G univ
  /-- The subset has cardinality equal to the full graphic matroid rank. -/
  card_eq : A.card = edgeRank G univ

scoped grind_pattern IsMaxForest.rank_eq => IsMaxForest G A
scoped grind_pattern IsMaxForest.card_eq => IsMaxForest G A

/-- An edge subset `A` is rank-spanning when it attains full rank `edgeRank G univ`. -/
@[expose, scoped grind =] def IsRankSpanning [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (A : Finset E) : Prop :=
  edgeRank G A = edgeRank G univ

instance instDecidableIsEdgeForest [Fintype V] [DecidableEq V]
    (G : EdgeGraph V E) (A : Finset E) : Decidable (IsEdgeForest G A) :=
  inferInstanceAs (Decidable (edgeRank G A = A.card))

instance instDecidableIsMaxForest [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (A : Finset E) : Decidable (IsMaxForest G A) :=
  decidable_of_iff (edgeRank G A = edgeRank G univ ∧ A.card = edgeRank G univ)
    ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

instance instDecidableIsRankSpanning [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (A : Finset E) : Decidable (IsRankSpanning G A) :=
  inferInstanceAs (Decidable (edgeRank G A = edgeRank G univ))

private theorem eval_tuttePoly_eq_card_filter [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) (x y : ℤ) (P : Finset E → Prop) [DecidablePred P]
    (hterm : ∀ A : Finset E,
      (x - 1) ^ (edgeRank G univ - edgeRank G A) * (y - 1) ^ (edgeNullity G A) =
        if P A then 1 else 0) :
    MvPolynomial.eval ![x, y] (tuttePoly G) = ((univ.filter P).card : ℤ) := by
  classical
  rw [tuttePoly, map_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [map_mul, map_pow, map_sub, MvPolynomial.eval_X, map_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hterm A]
  split_ifs <;> simp

/-- `T_G(1, 1)` counts maximal spanning forests of `G`. -/
theorem eval_tuttePoly_one_one [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) :
    MvPolynomial.eval ![1, 1] (tuttePoly G) = ((univ.filter (IsMaxForest G)).card : ℤ) := by
  refine eval_tuttePoly_eq_card_filter G 1 1 (IsMaxForest G) fun A => ?_
  simp only [sub_self, zero_pow_eq]
  by_cases h : IsMaxForest G A
  · simp [h, show edgeRank G univ - edgeRank G A = 0 by grind,
      show edgeNullity G A = 0 by grind]
  · simp only [h, ↓reduceIte]
    by_cases h1 : edgeRank G univ - edgeRank G A = 0
    · simp [h1, show edgeNullity G A ≠ 0 from fun hn => h ⟨by grind, by grind⟩]
    · simp [h1]

/-- `T_G(2, 1)` counts all edge forests of `G`. -/
theorem eval_tuttePoly_two_one [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) :
    MvPolynomial.eval ![2, 1] (tuttePoly G) = ((univ.filter (IsEdgeForest G)).card : ℤ) := by
  refine eval_tuttePoly_eq_card_filter G 2 1 (IsEdgeForest G) fun A => ?_
  have hiff : edgeNullity G A = 0 ↔ IsEdgeForest G A := by grind
  rw [show (2 : ℤ) - 1 = 1 by decide, one_pow, one_mul, sub_self, zero_pow_eq]
  by_cases h : IsEdgeForest G A <;> simp [h, hiff]

/-- `T_G(1, 2)` counts all rank-spanning edge subsets of `G`. -/
theorem eval_tuttePoly_one_two [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) :
    MvPolynomial.eval ![1, 2] (tuttePoly G) = ((univ.filter (IsRankSpanning G)).card : ℤ) := by
  refine eval_tuttePoly_eq_card_filter G 1 2 (IsRankSpanning G) fun A => ?_
  have hiff : edgeRank G univ - edgeRank G A = 0 ↔ IsRankSpanning G A := by grind
  rw [show (2 : ℤ) - 1 = 1 by decide, one_pow, mul_one, sub_self, zero_pow_eq]
  by_cases h : IsRankSpanning G A <;> simp [h, hiff]

/-- `T_G(2, 2) = 2 ^ |E|`. -/
theorem eval_tuttePoly_two_two [Fintype V] [DecidableEq V] [Fintype E]
    (G : EdgeGraph V E) :
    MvPolynomial.eval ![2, 2] (tuttePoly G) = (2 : ℤ) ^ Fintype.card E := by
  classical
  rw [tuttePoly, map_sum]
  have hterm (A : Finset E) :
      MvPolynomial.eval ![2, 2]
        ((MvPolynomial.X 0 - 1) ^ (edgeRank G univ - edgeRank G A) *
          (MvPolynomial.X 1 - 1) ^ (edgeNullity G A)) = (1 : ℤ) := by
    simp [show (2 : ℤ) - 1 = 1 by decide]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul, mul_one]
  norm_cast

/-- `T_G(0, 0) = 0` whenever `E` is nonempty. -/
@[simp, scoped grind =] theorem eval_tuttePoly_zero_zero [Fintype V] [DecidableEq V] [Fintype E]
    [Nonempty E] (G : EdgeGraph V E) :
    MvPolynomial.eval ![0, 0] (tuttePoly G) = 0 := by
  classical
  suffices ∀ n : ℕ, 1 ≤ n →
      ∀ {W F : Type u} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F],
      Fintype.card F = n → ∀ (G : EdgeGraph W F),
      MvPolynomial.eval ![0, 0] (tuttePoly G) = 0 from
    this (Fintype.card E) Fintype.card_pos rfl G
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    intro W F _ _ _ _ hcard G
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card F)
    by_cases hloop : IsLoop G e
    · simp [tuttePoly_of_isLoop G hloop]
    · by_cases hbr : IsBridge G e
      · simp [tuttePoly_of_isBridge G hbr]
      · have hn1 : 1 ≤ n := by
          by_contra h0
          have herase : univ.erase e = (∅ : Finset F) :=
            card_eq_zero.mp (by rw [card_erase_of_mem (mem_univ e), card_univ]; omega)
          have hconn : EdgeConn G (univ.erase e) (G.ends e).fst (G.ends e).snd := by_contra hbr
          rw [herase, edgeConn_empty_iff] at hconn
          exact hloop hconn
        have hcard' : Fintype.card {e' : F // e' ≠ e} = n := by grind [card_subtype_ne e]
        rw [tuttePoly_of_isOrdinary G ⟨hloop, hbr⟩, map_add,
          ih hn1 hcard' (deleteEdge G e), ih hn1 hcard' (contractEdge G e), add_zero]

end Cslib.Combinatorics.TuttePolynomial
