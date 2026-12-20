/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Powerset
import CslibFrontier.Tactic.FinsetCard

/-!
# Johnson Graphs and Johnson Association Schemes

Combinatorial and group-theoretic foundations of the Johnson graphs `J(m, t)` and Johnson
association schemes: distance, regularity, pair-transitivity of `Equiv.Perm (Fin m)`,
constancy of association-scheme intersection numbers, complementation isomorphism
`J(m, t) ≃g J(m, m - t)`, the clique dichotomy into star cliques and top cliques, maximum and
maximal clique characterizations, and the full automorphism group
`Aut(J(m, t)) ≃* Equiv.Perm (Fin m)` away from the sole exceptional family `m = 2 * t ≥ 4`.

This module is an intermediate combinatorial prerequisite toward Babai's quasipolynomial-time
Graph Isomorphism framework ([Babai2017GraphIsomorphism], Version 2.1; background motivation only —
the quasipolynomial GI algorithm itself remains open and is tracked in
[issue #11385](https://github.com/cslib-community/cslib-frontier/issues/11385), and no paper
theorem locator is claimed here). For classical treatments of Johnson graphs and their
automorphism groups, see Brouwer, Cohen, and Neumaier (*Distance-Regular Graphs*, Springer, 1989)
and [DixonMortimer1996] (textbook locators not locally inspected).

## Conventions

* Ground set `Fin m`; vertices
  `Cslib.ForMathlib.SimpleGraph.JohnsonVertex m t := {s : Finset (Fin m) // s.card = t}`
  (cardinality `Nat.choose m t` directly via Mathlib's `Fintype.card_finset_len`).
* Adjacency in `Cslib.ForMathlib.SimpleGraph.johnsonGraph m t` is `(u.val ∩ v.val).card + 1 = t`
  (which already implies `u ≠ v`).
* Scheme color `Cslib.ForMathlib.SimpleGraph.johnsonColor m t u v := t - (u.val ∩ v.val).card`
  matches `SimpleGraph.dist` and equals `(u.val \ v.val).card`.
* `Cslib.ForMathlib.SimpleGraph.starClique A` (for `A.card + 1 = t`, cardinality `m - t + 1`) and
  `Cslib.ForMathlib.SimpleGraph.topClique B` (for `B.card = t + 1`, cardinality `t + 1`) carry no
  proof arguments and are strictly separated in size for `2 * t + 1 ≤ m`.
* `Equiv.Perm (Fin m)` acts on the left via `Cslib.ForMathlib.SimpleGraph.johnsonPermHom`;
  `Cslib.ForMathlib.SimpleGraph.johnsonGraphAutMulEquiv` is `noncomputable` (`MulEquiv.ofBijective`)
  with inverse `Cslib.ForMathlib.SimpleGraph.johnsonPermHom m t`.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.JohnsonVertex`: `t`-element subsets of `Fin m`.
* `Cslib.ForMathlib.SimpleGraph.johnsonGraph`: the Johnson graph `J(m, t)`.
* `Cslib.ForMathlib.SimpleGraph.johnsonColor`: the Johnson association scheme color (distance).
* `Cslib.ForMathlib.SimpleGraph.johnsonPermHom`: the canonical `Equiv.Perm (Fin m)` action on
  `J(m, t)`.
* `Cslib.ForMathlib.SimpleGraph.johnsonComplIso`: complementation isomorphism
  `J(m, t) ≃g J(m, m - t)` for `t ≤ m`.
* `Cslib.ForMathlib.SimpleGraph.starClique`, `Cslib.ForMathlib.SimpleGraph.topClique`: star (lower)
  and top (upper) cliques.
* `Cslib.ForMathlib.SimpleGraph.johnsonGraphAutMulEquiv`: the group isomorphism
  `(johnsonGraph m t ≃g johnsonGraph m t) ≃* Equiv.Perm (Fin m)` for `1 ≤ t`, `t + 1 ≤ m`, and
  `2 ≤ t → m ≠ 2 * t`.

## Main results

* `Cslib.ForMathlib.SimpleGraph.nonempty_johnsonVertex`: `Nonempty (JohnsonVertex m t) ↔ t ≤ m`.
* `Cslib.ForMathlib.SimpleGraph.johnsonGraph_connected`,
  `Cslib.ForMathlib.SimpleGraph.johnsonGraph_dist`,
  `Cslib.ForMathlib.SimpleGraph.johnsonGraph_degree`: connectedness, exact distance, and
  `t * (m - t)`-regularity.
* `Cslib.ForMathlib.SimpleGraph.johnsonPermHom_injective`,
  `Cslib.ForMathlib.SimpleGraph.exists_perm_pair_of_johnsonColor_eq`,
  `Cslib.ForMathlib.SimpleGraph.johnsonScheme_intersection_number_const`: faithfulness,
  pair-transitivity, and association-scheme regularity.
* `Cslib.ForMathlib.SimpleGraph.isClique_starClique`,
  `Cslib.ForMathlib.SimpleGraph.isClique_topClique`,
  `Cslib.ForMathlib.SimpleGraph.card_starClique`,
  `Cslib.ForMathlib.SimpleGraph.card_topClique`,
  `Cslib.ForMathlib.SimpleGraph.starClique_injective`,
  `Cslib.ForMathlib.SimpleGraph.johnsonGraph_clique_dichotomy`,
  `Cslib.ForMathlib.SimpleGraph.card_le_of_isClique_johnsonGraph`,
  `Cslib.ForMathlib.SimpleGraph.isClique_and_card_eq_iff_starClique`,
  `Cslib.ForMathlib.SimpleGraph.isMaximumClique_johnsonGraph_iff_starClique`,
  `Cslib.ForMathlib.SimpleGraph.maximal_clique_gt_iff_starClique`: clique classification and sharp
  maximality.
* `Cslib.ForMathlib.SimpleGraph.johnsonPermHom_surjective`: surjectivity of `johnsonPermHom` for
  `2 ≤ t → m ≠ 2 * t`.
-/

public section

open SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

/-! ### Johnson vertices, graph, and association scheme colors -/

/-- The vertex set of the Johnson graph `J(m, t)`: `t`-element subsets of `Fin m`. -/
abbrev JohnsonVertex (m t : ℕ) := {s : Finset (Fin m) // s.card = t}

/-- `J(m, t)` is nonempty iff `t ≤ m`. -/
theorem nonempty_johnsonVertex {m t : ℕ} : Nonempty (JohnsonVertex m t) ↔ t ≤ m :=
  ⟨fun ⟨u⟩ => by finset_card [u.property],
    fun ht => Fintype.card_pos_iff.mp (by simpa [JohnsonVertex] using Nat.choose_pos ht)⟩

/-- The Johnson graph `J(m, t)` on `t`-element subsets of `Fin m`, where two `t`-subsets are
adjacent iff their intersection has cardinality `t - 1` (written subtraction-free as
`(u.val ∩ v.val).card + 1 = t`, which implies `u ≠ v`). -/
def johnsonGraph (m t : ℕ) : SimpleGraph (JohnsonVertex m t) where
  Adj u v := (u.val ∩ v.val).card + 1 = t
  symm := ⟨fun u v h => Finset.inter_comm u.val v.val ▸ h⟩
  loopless := ⟨fun u h => by rw [Finset.inter_self, u.property] at h; omega⟩

/-- Characterization of adjacency in the Johnson graph `J(m, t)`. -/
@[simp] theorem johnsonGraph_adj_iff {m t : ℕ} (u v : JohnsonVertex m t) :
    (johnsonGraph m t).Adj u v ↔ (u.val ∩ v.val).card + 1 = t :=
  Iff.rfl

/-- Decidability of adjacency in the Johnson graph `J(m, t)`. -/
instance (m t : ℕ) : DecidableRel (johnsonGraph m t).Adj :=
  fun u v => decidable_of_iff' _ (johnsonGraph_adj_iff u v)

/-- The Johnson association scheme color (distance) `t - (u.val ∩ v.val).card`. -/
def johnsonColor (m t : ℕ) (u v : JohnsonVertex m t) : ℕ :=
  t - (u.val ∩ v.val).card

/-- The Johnson scheme color is symmetric. -/
theorem johnsonColor_comm {m t : ℕ} (u v : JohnsonVertex m t) :
    johnsonColor m t u v = johnsonColor m t v u :=
  congrArg (t - Finset.card ·) (Finset.inter_comm u.val v.val)

/-- The Johnson scheme color equals the cardinality of `u.val \ v.val`. -/
theorem johnsonColor_eq_card_sdiff {m t : ℕ} (u v : JohnsonVertex m t) :
    johnsonColor m t u v = (u.val \ v.val).card := by finset_card [johnsonColor, u.property]

/-- The diagonal color is `0`. -/
@[simp] theorem johnsonColor_self {m t : ℕ} (u : JohnsonVertex m t) : johnsonColor m t u u = 0 := by
  simp only [johnsonColor, Finset.inter_self, u.property, Nat.sub_self]

/-- Two `t`-subsets have Johnson color `0` iff they are equal. -/
@[simp] theorem johnsonColor_eq_zero_iff {m t : ℕ} (u v : JohnsonVertex m t) :
    johnsonColor m t u v = 0 ↔ u = v := by
  rw [johnsonColor_eq_card_sdiff, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun h => Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [u.property, v.property])),
    fun h => h ▸ Finset.Subset.refl _⟩

/-- Two `t`-subsets have Johnson color `1` iff they are adjacent in `J(m, t)`. -/
theorem johnsonColor_eq_one_iff {m t : ℕ} (u v : JohnsonVertex m t) :
    johnsonColor m t u v = 1 ↔ (johnsonGraph m t).Adj u v := by
  rw [johnsonGraph_adj_iff]
  finset_card [johnsonColor, u.property]

/-- Triangle inequality for the Johnson scheme color. -/
theorem johnsonColor_triangle {m t : ℕ} (u v w : JohnsonVertex m t) :
    johnsonColor m t u w ≤ johnsonColor m t u v + johnsonColor m t v w := by
  rw [johnsonColor_eq_card_sdiff, johnsonColor_eq_card_sdiff, johnsonColor_eq_card_sdiff]
  finset_card

private theorem inter_card_lt_of_ne {m t : ℕ} {u v : JohnsonVertex m t} (hne : u ≠ v) :
    (u.val ∩ v.val).card < t :=
  lt_of_le_of_ne ((Finset.card_le_card Finset.inter_subset_left).trans_eq u.property) fun heq =>
    hne ((johnsonColor_eq_zero_iff u v).mp (by simp [johnsonColor, heq]))

/-! ### Connectedness, distance, and degree -/

private def swapVertex {m t : ℕ} (u : JohnsonVertex m t) {x y : Fin m}
    (hx : x ∈ u.val) (hy : y ∉ u.val) : JohnsonVertex m t :=
  ⟨insert y (u.val.erase x), by finset_card [u.property]⟩

private theorem johnsonGraph_adj_swapVertex {m t : ℕ} (u : JohnsonVertex m t) {x y : Fin m}
    (hx : x ∈ u.val) (hy : y ∉ u.val) : (johnsonGraph m t).Adj u (swapVertex u hx hy) := by
  rw [johnsonGraph_adj_iff]
  change (u.val ∩ insert y (u.val.erase x)).card + 1 = t
  finset_card [u.property]

private theorem exists_walk_length_eq_johnsonColor {m t : ℕ} :
    ∀ d (u v : JohnsonVertex m t), johnsonColor m t u v = d →
      ∃ p : (johnsonGraph m t).Walk u v, p.length = d
  | 0, u, v, h => (johnsonColor_eq_zero_iff u v).mp h ▸ ⟨.nil, rfl⟩
  | d + 1, u, v, h => by
    obtain ⟨x, hx⟩ : (u.val \ v.val).Nonempty := by finset_card [johnsonColor, u.property]
    obtain ⟨y, hy⟩ : (v.val \ u.val).Nonempty := by
      finset_card [johnsonColor, u.property, v.property]
    rw [Finset.mem_sdiff] at hx hy
    obtain ⟨p, hp⟩ := exists_walk_length_eq_johnsonColor d (swapVertex u hx.1 hy.2) v (by
      change t - (insert y (u.val.erase x) ∩ v.val).card = d
      finset_card [johnsonColor, u.property])
    exact ⟨.cons (johnsonGraph_adj_swapVertex u hx.1 hy.2) p, by simp [hp]⟩

private theorem johnsonColor_le_walk_length {m t : ℕ} {u v : JohnsonVertex m t}
    (p : (johnsonGraph m t).Walk u v) : johnsonColor m t u v ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u₁ v₁ w₁ hadj _ ih =>
    have := (johnsonColor_eq_one_iff u₁ v₁).mpr hadj
    have := johnsonColor_triangle u₁ v₁ w₁
    simp only [Walk.length_cons]
    omega

/-- The Johnson graph `J(m, t)` is connected whenever `t ≤ m`. -/
theorem johnsonGraph_connected {m t : ℕ} (ht : t ≤ m) : (johnsonGraph m t).Connected where
  preconnected u v := ⟨(exists_walk_length_eq_johnsonColor _ u v rfl).choose⟩
  nonempty := nonempty_johnsonVertex.mpr ht

/-- Graph distance in `J(m, t)` coincides with the Johnson scheme color `t - |u ∩ v|`. -/
theorem johnsonGraph_dist {m t : ℕ} (u v : JohnsonVertex m t) :
    (johnsonGraph m t).dist u v = johnsonColor m t u v := by
  obtain ⟨p, hp⟩ := exists_walk_length_eq_johnsonColor (johnsonColor m t u v) u v rfl
  obtain ⟨q, hq⟩ := Reachable.exists_walk_length_eq_dist ⟨p⟩
  exact le_antisymm (hp ▸ dist_le p) (hq ▸ johnsonColor_le_walk_length q)

/-- Every vertex of the Johnson graph `J(m, t)` has degree `t * (m - t)`. -/
theorem johnsonGraph_degree {m t : ℕ} (u : JohnsonVertex m t) :
    (johnsonGraph m t).degree u = t * (m - t) := by
  rw [← card_neighborFinset_eq_degree]
  have hcard : (u.val ×ˢ u.valᶜ).card = ((johnsonGraph m t).neighborFinset u).card := by
    refine Finset.card_bij (fun p hp => swapVertex u (Finset.mem_product.mp hp).1
        (Finset.mem_compl.mp (Finset.mem_product.mp hp).2))
      (fun _ _ => (mem_neighborFinset _ _ _).mpr (johnsonGraph_adj_swapVertex u _ _))
      (fun ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ _ heq => by
        have hset := Finset.ext_iff.mp (congrArg Subtype.val heq)
        simp only [swapVertex, Finset.mem_insert, Finset.mem_erase] at hset
        have := Finset.mem_product.mp hp₁
        have := hset y₁
        have := hset x₁
        exact Prod.ext (by grind [Finset.mem_compl]) (by grind [Finset.mem_compl])) fun v hv => by
      rw [mem_neighborFinset, johnsonGraph_adj_iff] at hv
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
        (by finset_card [u.property] : (u.val \ v.val).card = 1)
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
        (by finset_card [v.property] : (v.val \ u.val).card = 1)
      refine ⟨(x, y), Finset.mem_product.mpr
          ⟨(Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1,
           Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).2⟩,
        Subtype.ext <| Finset.ext fun z => ?_⟩
      have hx' := Finset.ext_iff.mp hx z
      have hy' := Finset.ext_iff.mp hy z
      simp only [swapVertex, Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff,
        Finset.mem_singleton] at hx' hy' ⊢
      grind
  rw [← hcard, Finset.card_product, Finset.card_compl, Fintype.card_fin, u.property]

/-! ### Symmetric group action, complementation, and association scheme regularity -/

/-- The canonical group homomorphism `Equiv.Perm (Fin m) →* (johnsonGraph m t ≃g johnsonGraph m t)`
induced by the action of `S_m` on `t`-element subsets of `Fin m`. -/
def johnsonPermHom (m t : ℕ) :
    Equiv.Perm (Fin m) →* (johnsonGraph m t ≃g johnsonGraph m t) where
  toFun σ :=
    { toFun := fun u => ⟨u.val.map σ.toEmbedding, by simp [u.property]⟩
      invFun := fun u => ⟨u.val.map σ.symm.toEmbedding, by simp [u.property]⟩
      left_inv := fun u => Subtype.ext <| Finset.ext fun x => by simp [Finset.mem_map_equiv]
      right_inv := fun u => Subtype.ext <| Finset.ext fun x => by simp [Finset.mem_map_equiv]
      map_rel_iff' := fun {u v} => by
        simp only [johnsonGraph_adj_iff]
        change (u.val.map σ.toEmbedding ∩ v.val.map σ.toEmbedding).card + 1 = t ↔ _
        rw [← Finset.map_inter, Finset.card_map] }
  map_one' := RelIso.ext fun u => Subtype.ext (by simp [Finset.map_eq_image])
  map_mul' _ _ := RelIso.ext fun u => Subtype.ext (by
    simp [Finset.map_eq_image, Finset.image_image, Function.comp_def])

/-- Evaluation of `johnsonPermHom` on the underlying `Finset`. -/
@[simp] theorem johnsonPermHom_apply_val (m t : ℕ) (σ : Equiv.Perm (Fin m))
    (u : JohnsonVertex m t) : (johnsonPermHom m t σ u).val = u.val.map σ.toEmbedding := by
  rfl

/-- Every permutation in `S_m` preserves Johnson scheme colors. -/
@[simp] theorem johnsonColor_johnsonPermHom (m t : ℕ) (σ : Equiv.Perm (Fin m))
    (u v : JohnsonVertex m t) :
    johnsonColor m t (johnsonPermHom m t σ u) (johnsonPermHom m t σ v) = johnsonColor m t u v := by
  simp only [johnsonColor, johnsonPermHom_apply_val, ← Finset.map_inter, Finset.card_map]

/-- For `1 ≤ t` and `t + 1 ≤ m`, the `S_m`-action on `J(m, t)` is faithful. -/
theorem johnsonPermHom_injective {m t : ℕ} (ht : 1 ≤ t) (hm : t + 1 ≤ m) :
    Function.Injective (johnsonPermHom m t) := fun σ τ hst =>
  Equiv.ext fun x => by_contra fun hne => by
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq
      (by finset_card : t - 1 ≤ ((Finset.univ.erase x).erase (σ.symm (τ x))).card)
    have hx_not : x ∉ s := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hs_sub h))).1 rfl
    let u : JohnsonVertex m t := ⟨insert x s, by finset_card⟩
    have hmem : σ.symm (τ x) ∈ u.val := by
      rw [← Finset.mem_map_equiv, ← johnsonPermHom_apply_val, congrArg (fun φ => (φ u).val) hst,
        johnsonPermHom_apply_val, Finset.mem_map_equiv, Equiv.symm_apply_apply]
      exact Finset.mem_insert_self x s
    exact (Finset.mem_insert.mp hmem).elim (fun h => hne (by simpa using congrArg σ h.symm))
      fun h => (Finset.mem_erase.mp (hs_sub h)).1 rfl

/-- Complementation `u ↦ uᶜ` is a graph isomorphism `J(m, t) ≃g J(m, m - t)` for `t ≤ m`. -/
def johnsonComplIso {m t : ℕ} (ht : t ≤ m) :
    johnsonGraph m t ≃g johnsonGraph m (m - t) where
  toFun u := ⟨u.valᶜ, by finset_card [u.property]⟩
  invFun v := ⟨v.valᶜ, by finset_card [v.property]⟩
  left_inv u := Subtype.ext (compl_compl u.val)
  right_inv v := Subtype.ext (compl_compl v.val)
  map_rel_iff' {u v} := by
    simp only [johnsonGraph_adj_iff]
    change (u.valᶜ ∩ v.valᶜ).card + 1 = m - t ↔ (u.val ∩ v.val).card + 1 = t
    rw [← Finset.compl_union, Finset.card_compl, Fintype.card_fin]
    finset_card [u.property, v.property]

/-- Evaluation of `johnsonComplIso` on the underlying `Finset`. -/
@[simp] theorem johnsonComplIso_apply_val {m t : ℕ} (ht : t ≤ m) (u : JohnsonVertex m t) :
    (johnsonComplIso ht u).val = u.valᶜ := by
  rfl

private theorem johnsonComplIso_johnsonPermHom {m t : ℕ} (ht : t ≤ m) (σ : Equiv.Perm (Fin m))
    (u : JohnsonVertex m t) :
    johnsonComplIso ht (johnsonPermHom m t σ u) =
      johnsonPermHom m (m - t) σ (johnsonComplIso ht u) := by
  refine Subtype.ext (Finset.ext fun x => ?_)
  simp [Finset.mem_map_equiv]

private def pairTag {m t : ℕ} (u v : JohnsonVertex m t) (x : Fin m) : Bool × Bool :=
  (decide (x ∈ u.val), decide (x ∈ v.val))

private theorem card_pairTag_fiber {m t : ℕ} (u v : JohnsonVertex m t) (b : Bool × Bool) :
    Fintype.card {x : Fin m // pairTag u v x = b} = match b with
      | (false, false) => m - (2 * t - (u.val ∩ v.val).card)
      | (false, true) => johnsonColor m t u v
      | (true, false) => johnsonColor m t u v
      | (true, true) => (u.val ∩ v.val).card := by
  rw [Fintype.card_subtype]
  rcases b with ⟨_ | _, _ | _⟩ <;> dsimp only
  · rw [show Finset.univ.filter (pairTag u v · = (false, false)) = (u.val ∪ v.val)ᶜ from
      Finset.ext fun x => by simp [pairTag]]
    finset_card [u.property, v.property]
  · rw [johnsonColor_comm, johnsonColor_eq_card_sdiff]
    exact congrArg Finset.card (Finset.ext fun x => by simp [pairTag, and_comm])
  · rw [johnsonColor_eq_card_sdiff]
    exact congrArg Finset.card (Finset.ext fun x => by simp [pairTag])
  · exact congrArg Finset.card (Finset.ext fun x => by simp [pairTag])

/-- `Equiv.Perm (Fin m)` acts transitively on pairs of `t`-subsets of equal Johnson color. -/
theorem exists_perm_pair_of_johnsonColor_eq {m t : ℕ} {u v u' v' : JohnsonVertex m t}
    (h : johnsonColor m t u v = johnsonColor m t u' v') :
    ∃ σ : Equiv.Perm (Fin m), johnsonPermHom m t σ u = u' ∧ johnsonPermHom m t σ v = v' := by
  have hinter : (u.val ∩ v.val).card = (u'.val ∩ v'.val).card := by
    finset_card [johnsonColor, u.property, u'.property]
  let e : ∀ b, {x : Fin m // pairTag u v x = b} ≃ {x : Fin m // pairTag u' v' x = b} :=
    fun b => Fintype.equivOfCardEq (by rw [card_pairTag_fiber, card_pairTag_fiber, hinter, h])
  let σ : Equiv.Perm (Fin m) := (Equiv.sigmaFiberEquiv (pairTag u v)).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv (pairTag u' v')))
  have htag (x : Fin m) : pairTag u' v' (σ x) = pairTag u v x :=
    (e (pairTag u v x) ⟨x, rfl⟩).property
  refine ⟨σ, Subtype.ext <| Finset.ext fun y => ?_, Subtype.ext <| Finset.ext fun y => ?_⟩
  · rw [johnsonPermHom_apply_val, Finset.mem_map_equiv]
    simpa [pairTag] using (congrArg Prod.fst (htag (σ.symm y))).symm
  · rw [johnsonPermHom_apply_val, Finset.mem_map_equiv]
    simpa [pairTag] using (congrArg Prod.snd (htag (σ.symm y))).symm

/-- **Association scheme regularity of `𝒥(m, t)`**: the number of vertices `w` at Johnson colors
`a` from `u` and `b` from `v` depends only on `johnsonColor m t u v`, `a`, and `b`. -/
theorem johnsonScheme_intersection_number_const {m t : ℕ} {u v u' v' : JohnsonVertex m t}
    (h : johnsonColor m t u v = johnsonColor m t u' v') (a b : ℕ) :
    (Finset.univ.filter fun w => johnsonColor m t u w = a ∧ johnsonColor m t w v = b).card =
      (Finset.univ.filter fun w => johnsonColor m t u' w = a ∧ johnsonColor m t w v' = b).card := by
  obtain ⟨σ, rfl, rfl⟩ := exists_perm_pair_of_johnsonColor_eq h
  let φ := johnsonPermHom m t σ
  rw [← Finset.card_map φ.toEquiv.toEmbedding]
  congr 1
  ext w
  simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← johnsonColor_johnsonPermHom m t σ u (φ.toEquiv.symm w),
    ← johnsonColor_johnsonPermHom m t σ (φ.toEquiv.symm w) v,
    show johnsonPermHom m t σ (φ.toEquiv.symm w) = w from φ.apply_symm_apply w]

/-! ### Star cliques, top cliques, and clique dichotomy -/

/-- The star (lower) clique of `J(m, t)` determined by a subset `A ⊆ Fin m`:
all `t`-subsets containing `A` (a clique whenever `A.card + 1 = t`). -/
def starClique {m t : ℕ} (A : Finset (Fin m)) : Finset (JohnsonVertex m t) :=
  Finset.univ.filter fun u => A ⊆ u.val

/-- The top (upper) clique of `J(m, t)` determined by a subset `B ⊆ Fin m`:
all `t`-subsets contained in `B` (a clique whenever `B.card = t + 1`). -/
def topClique {m t : ℕ} (B : Finset (Fin m)) : Finset (JohnsonVertex m t) :=
  Finset.univ.filter fun u => u.val ⊆ B

/-- Membership in a star clique. -/
@[simp] theorem mem_starClique {m t : ℕ} {A : Finset (Fin m)} {u : JohnsonVertex m t} :
    u ∈ starClique A ↔ A ⊆ u.val := by
  simp only [starClique, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership in a top clique. -/
@[simp] theorem mem_topClique {m t : ℕ} {B : Finset (Fin m)} {u : JohnsonVertex m t} :
    u ∈ topClique B ↔ u.val ⊆ B := by
  simp only [topClique, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every star clique with `A.card + 1 = t` is a clique of `J(m, t)`. -/
theorem isClique_starClique {m t : ℕ} {A : Finset (Fin m)} (hA : A.card + 1 = t) :
    (johnsonGraph m t).IsClique (starClique (t := t) A : Set (JohnsonVertex m t)) :=
  fun u hu v hv hne => (johnsonGraph_adj_iff u v).mpr <| by
    have := inter_card_lt_of_ne hne
    finset_card [mem_starClique.mp hu, mem_starClique.mp hv]

/-- Every top clique with `B.card = t + 1` is a clique of `J(m, t)`. -/
theorem isClique_topClique {m t : ℕ} {B : Finset (Fin m)} (hB : B.card = t + 1) :
    (johnsonGraph m t).IsClique (topClique (t := t) B : Set (JohnsonVertex m t)) :=
  fun u hu v hv hne => (johnsonGraph_adj_iff u v).mpr <| by
    have := inter_card_lt_of_ne hne
    finset_card [mem_topClique.mp hu, mem_topClique.mp hv, u.property, v.property]

/-- Every star clique with `A.card + 1 = t` and `t ≤ m` has cardinality `m - t + 1`. -/
theorem card_starClique {m t : ℕ} (hm : t ≤ m) {A : Finset (Fin m)} (hA : A.card + 1 = t) :
    (starClique (t := t) A).card = m - t + 1 := by
  have hbij : Aᶜ.card = (starClique (t := t) A).card := Finset.card_bij
    (fun x hx => (⟨insert x A, by finset_card [Finset.mem_compl.mp hx]⟩ : JohnsonVertex m t))
    (fun x _ => mem_starClique.mpr (Finset.subset_insert x A))
    (fun x₁ hx₁ _ _ heq =>
      (Finset.mem_insert.mp (Subtype.mk.inj heq ▸ Finset.mem_insert_self x₁ A)).resolve_right
        (Finset.mem_compl.mp hx₁))
    (fun u hu => by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
        (by finset_card [mem_starClique.mp hu, u.property] : (u.val \ A).card = 1)
      refine ⟨x, Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2,
        Subtype.ext ?_⟩
      have hun := Finset.union_sdiff_of_subset (mem_starClique.mp hu)
      rwa [hx, Finset.union_comm, Finset.singleton_union] at hun)
  rw [← hbij]
  finset_card

/-- Every top clique with `B.card = t + 1` has cardinality `t + 1`. -/
theorem card_topClique {m t : ℕ} {B : Finset (Fin m)} (hB : B.card = t + 1) :
    (topClique (t := t) B).card = t + 1 := by
  have ht : t ≤ m := by finset_card
  let c := johnsonComplIso ht
  have hmap : (topClique (t := t) B).map c.toEquiv.toEmbedding = starClique (t := m - t) Bᶜ := by
    ext u
    simp only [Finset.mem_map_equiv, mem_topClique, mem_starClique]
    change u.valᶜ ⊆ B ↔ Bᶜ ⊆ u.val
    rw [← Finset.compl_subset_compl, compl_compl]
  rw [← Finset.card_map c.toEquiv.toEmbedding, hmap,
    card_starClique (Nat.sub_le m t) (by finset_card)]
  omega

/-- Distinct subsets with `card + 1 = t` determine distinct star cliques whenever `t + 1 ≤ m`. -/
theorem starClique_injective {m t : ℕ} (hm : t + 1 ≤ m)
    {A₁ A₂ : Finset (Fin m)} (hA₁ : A₁.card + 1 = t) (hA₂ : A₂.card + 1 = t)
    (heq : starClique (t := t) A₁ = starClique (t := t) A₂) : A₁ = A₂ := by
  refine Finset.eq_of_subset_of_card_le (fun x hx => by_contra fun hx₂ => ?_) (by omega)
  obtain ⟨y, hy⟩ : (A₂ᶜ.erase x).Nonempty := by finset_card
  rcases Finset.mem_erase.mp hy with ⟨hyx, hyc⟩
  let u : JohnsonVertex m t := ⟨insert y A₂, by finset_card [Finset.mem_compl.mp hyc]⟩
  have hu₁ : u ∈ starClique A₁ := heq ▸ mem_starClique.mpr (Finset.subset_insert y A₂)
  exact (Finset.mem_insert.mp (mem_starClique.mp hu₁ hx)).elim (fun h => hyx h.symm) hx₂

private theorem subset_union_of_not_inter_subset {m t : ℕ} {u v w : JohnsonVertex m t}
    (huv : (johnsonGraph m t).Adj u v) (huw : (johnsonGraph m t).Adj u w)
    (hvw : (johnsonGraph m t).Adj v w) (hnot : ¬ u.val ∩ v.val ⊆ w.val) :
    w.val ⊆ u.val ∪ v.val := by
  obtain ⟨a, ha_inter, ha_not⟩ := Finset.not_subset.mp hnot
  rcases Finset.mem_inter.mp ha_inter with ⟨hau, hav⟩
  rw [johnsonGraph_adj_iff] at huv huw hvw
  finset_card [u.property, v.property, w.property]

/-- **Clique dichotomy for Johnson graphs**: every clique `C` in `J(m, t)` (with `1 ≤ m` and
`t ≤ m`) is contained either in a star clique `starClique A` (`A.card + 1 = t`) or in a top clique
`topClique B` (`B.card = t + 1`). -/
theorem johnsonGraph_clique_dichotomy {m t : ℕ} (hm : 1 ≤ m) (ht : t ≤ m)
    {C : Finset (JohnsonVertex m t)}
    (hC : (johnsonGraph m t).IsClique (C : Set (JohnsonVertex m t))) :
    (∃ A : Finset (Fin m), A.card + 1 = t ∧ C ⊆ starClique A) ∨
    (∃ B : Finset (Fin m), B.card = t + 1 ∧ C ⊆ topClique B) := by
  by_cases hcard : C.card ≤ 1
  · rcases Nat.eq_zero_or_pos t with rfl | ht0
    · exact Or.inr ⟨{⟨0, hm⟩}, Finset.card_singleton _, fun u _ =>
        mem_topClique.mpr (by rw [Finset.card_eq_zero.mp u.property]; exact Finset.empty_subset _)⟩
    · left
      have : Nonempty (JohnsonVertex m t) := nonempty_johnsonVertex.mpr ht
      obtain ⟨u, hu⟩ := Finset.card_le_one_iff_subset_singleton.mp hcard
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (u.property ▸ ht0)
      exact ⟨u.val.erase x, by finset_card [u.property], fun v hv =>
        mem_starClique.mpr (Finset.mem_singleton.mp (hu hv) ▸ Finset.erase_subset x u.val)⟩
  · obtain ⟨u, hu, v, hv, huv_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
    have huv : (johnsonGraph m t).Adj u v := hC hu hv huv_ne
    have hdich : ∀ w ∈ C, u.val ∩ v.val ⊆ w.val ∨ w.val ⊆ u.val ∪ v.val := fun w hw =>
      if hwu : w = u then Or.inl (hwu ▸ Finset.inter_subset_left)
      else if hwv : w = v then Or.inl (hwv ▸ Finset.inter_subset_right)
      else if hsub : u.val ∩ v.val ⊆ w.val then Or.inl hsub
      else Or.inr (subset_union_of_not_inter_subset huv
        (hC hu hw (Ne.symm hwu)) (hC hv hw (Ne.symm hwv)) hsub)
    by_cases hall : ∀ w ∈ C, u.val ∩ v.val ⊆ w.val
    · exact Or.inl ⟨u.val ∩ v.val, (johnsonGraph_adj_iff u v).mp huv,
        fun w hw => mem_starClique.mpr (hall w hw)⟩
    · push Not at hall
      obtain ⟨w₂, hw₂, hnotA⟩ := hall
      have hw₂B : w₂.val ⊆ u.val ∪ v.val := (hdich w₂ hw₂).resolve_left hnotA
      have huv_c := (johnsonGraph_adj_iff u v).mp huv
      refine Or.inr ⟨u.val ∪ v.val, by finset_card [u.property, v.property], fun w₁ hw₁ =>
        mem_topClique.mpr (by_contra fun hnotB => ?_)⟩
      have hw₁A : u.val ∩ v.val ⊆ w₁.val := (hdich w₁ hw₁).resolve_right hnotB
      obtain ⟨x, hxw₁, hxB⟩ := Finset.not_subset.mp hnotB
      obtain ⟨a, haA, haw₂⟩ := Finset.not_subset.mp hnotA
      have hadj := (johnsonGraph_adj_iff w₁ w₂).mp (hC hw₁ hw₂ fun heq => hxB (hw₂B (heq ▸ hxw₁)))
      have := Finset.mem_inter.mp haA
      finset_card [w₁.property, w₂.property]

/-- Every clique of `J(m, t)` has cardinality at most `m - t + 1` whenever `2 * t ≤ m`. -/
theorem card_le_of_isClique_johnsonGraph {m t : ℕ} (hm : 2 * t ≤ m)
    {C : Finset (JohnsonVertex m t)}
    (hC : (johnsonGraph m t).IsClique (C : Set (JohnsonVertex m t))) : C.card ≤ m - t + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · obtain rfl : t = 0 := by omega
    exact (Finset.card_le_univ C).trans (by simp [JohnsonVertex])
  · rcases johnsonGraph_clique_dichotomy hm0 (by omega) hC with ⟨A, hA, hsub⟩ | ⟨B, hB, hsub⟩
    · exact (Finset.card_le_card hsub).trans_eq (card_starClique (by omega) hA)
    · exact ((Finset.card_le_card hsub).trans_eq (card_topClique hB)).trans (by omega)

/-- For `2 * t + 1 ≤ m`, a `Finset` of vertices is a clique of cardinality `m - t + 1`
iff it is a star clique `starClique A` with `A.card + 1 = t`. -/
theorem isClique_and_card_eq_iff_starClique {m t : ℕ} (hm : 2 * t + 1 ≤ m)
    (C : Finset (JohnsonVertex m t)) :
    ((johnsonGraph m t).IsClique (C : Set (JohnsonVertex m t)) ∧ C.card = m - t + 1) ↔
      ∃ A : Finset (Fin m), A.card + 1 = t ∧ C = starClique A := by
  refine ⟨fun ⟨hC, hcard⟩ => ?_, fun ⟨A, hA, hEq⟩ =>
    hEq ▸ ⟨isClique_starClique hA, card_starClique (by omega) hA⟩⟩
  rcases johnsonGraph_clique_dichotomy (by omega) (by omega) hC with ⟨A, hA, hsub⟩ | ⟨B, hB, hsub⟩
  · exact ⟨A, hA, Finset.eq_of_subset_of_card_le hsub
      (by rw [card_starClique (by omega) hA, hcard])⟩
  · exact absurd ((Finset.card_le_card hsub).trans_eq (card_topClique hB)) (by omega)

/-- For `1 ≤ t` and `2 * t + 1 ≤ m`, the maximum cliques of `J(m, t)` are precisely the star
cliques `starClique A` with `A.card + 1 = t`. -/
theorem isMaximumClique_johnsonGraph_iff_starClique {m t : ℕ} (ht : 1 ≤ t) (hm : 2 * t + 1 ≤ m)
    (C : Finset (JohnsonVertex m t)) :
    (johnsonGraph m t).IsMaximumClique C ↔
      ∃ A : Finset (Fin m), A.card + 1 = t ∧ C = starClique A := by
  rw [isMaximumClique_iff, ← isClique_and_card_eq_iff_starClique hm]
  refine ⟨fun ⟨hC, hmax⟩ =>
    ⟨hC, le_antisymm (card_le_of_isClique_johnsonGraph (by omega) hC) ?_⟩,
    fun ⟨hC, hcard⟩ => ⟨hC, fun D hD => hcard ▸ card_le_of_isClique_johnsonGraph (by omega) hD⟩⟩
  obtain ⟨A, -, hA⟩ :=
    Finset.exists_subset_card_eq (by finset_card : t - 1 ≤ (Finset.univ : Finset (Fin m)).card)
  exact card_starClique (by omega) (by omega : A.card + 1 = t) ▸
    hmax (starClique A) (isClique_starClique (by omega))

/-- Equivalently, for `2 * t + 1 ≤ m`, the maximal cliques of `J(m, t)` of cardinality strictly
greater than `t + 1` are precisely the star cliques `starClique A` with `A.card + 1 = t`. -/
theorem maximal_clique_gt_iff_starClique {m t : ℕ} (hm : 2 * t + 1 ≤ m)
    (C : Finset (JohnsonVertex m t)) :
    (Maximal (johnsonGraph m t).IsClique (C : Set (JohnsonVertex m t)) ∧ t + 1 < C.card) ↔
      ∃ A : Finset (Fin m), A.card + 1 = t ∧ C = starClique A := by
  rw [isMaximalClique_iff]
  refine ⟨fun ⟨⟨hC, hmax⟩, hgt⟩ => ?_, fun ⟨A, hA, hEq⟩ => ?_⟩
  · rcases johnsonGraph_clique_dichotomy (by omega) (by omega) hC with ⟨A, hA, hsub⟩ | ⟨B, hB, hsub⟩
    · exact ⟨A, hA, Finset.Subset.antisymm hsub (Finset.coe_subset.mp
        (hmax (starClique (t := t) A : Set _) (isClique_starClique hA)
          (Finset.coe_subset.mpr hsub)))⟩
    · exact absurd ((Finset.card_le_card hsub).trans_eq (card_topClique hB)) (by omega)
  · subst hEq
    refine ⟨⟨isClique_starClique hA, fun D hD hsub v hv => by_contra fun hvA => ?_⟩,
      card_starClique (by omega) hA ▸ (by omega)⟩
    have hle := card_le_of_isClique_johnsonGraph (by omega)
      (hD.subset (Finset.coe_insert v _ ▸ Set.insert_subset hv hsub))
    rw [Finset.card_insert_of_notMem hvA, card_starClique (by omega) hA] at hle
    omega

/-! ### Canonical automorphism reconstruction -/

private theorem johnsonGraph_adj_iff_starClique_inter_nonempty {m t : ℕ}
    (A₁ A₂ : JohnsonVertex m t) :
    (johnsonGraph m t).Adj A₁ A₂ ↔
      A₁ ≠ A₂ ∧
        (starClique (t := t + 1) A₁.val ∩ starClique (t := t + 1) A₂.val).Nonempty := by
  refine ⟨fun hadj => ⟨hadj.ne, ⟨⟨A₁.val ∪ A₂.val, by
      rw [johnsonGraph_adj_iff] at hadj
      finset_card [A₁.property, A₂.property]⟩,
    Finset.mem_inter.mpr ⟨mem_starClique.mpr Finset.subset_union_left,
      mem_starClique.mpr Finset.subset_union_right⟩⟩⟩, fun ⟨hne, ⟨u, hu⟩⟩ => ?_⟩
  rcases Finset.mem_inter.mp hu with ⟨hu₁, hu₂⟩
  have := inter_card_lt_of_ne hne
  exact (johnsonGraph_adj_iff A₁ A₂).mpr <| by
    finset_card [mem_starClique.mp hu₁, mem_starClique.mp hu₂, A₁.property, A₂.property, u.property]

private theorem starClique_image_exists {m t : ℕ} (hm : 2 * (t + 1) + 1 ≤ m)
    (φ : johnsonGraph m (t + 1) ≃g johnsonGraph m (t + 1)) (A : JohnsonVertex m t) :
    ∃ A' : JohnsonVertex m t,
      (starClique (t := t + 1) A.val).map φ.toEquiv.toEmbedding =
        starClique (t := t + 1) A'.val := by
  have hA : A.val.card + 1 = t + 1 := congrArg (· + 1) A.property
  obtain ⟨A', hA', hEq⟩ := (isClique_and_card_eq_iff_starClique hm _).mp
    ⟨fun x hx y hy hne => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
      exact φ.map_rel_iff.mpr (isClique_starClique hA hu hv (φ.injective.ne_iff.mp hne)),
      by rw [Finset.card_map, card_starClique (by omega) hA]⟩
  exact ⟨⟨A', by omega⟩, hEq⟩

private theorem induceStarAut_exists {m t : ℕ} (hm : 2 * (t + 1) + 1 ≤ m)
    (φ : johnsonGraph m (t + 1) ≃g johnsonGraph m (t + 1)) :
    ∃ ψ : johnsonGraph m t ≃g johnsonGraph m t, ∀ A : JohnsonVertex m t,
      (starClique (t := t + 1) A.val).map φ.toEquiv.toEmbedding =
        starClique (t := t + 1) (ψ A).val := by
  choose f hf using starClique_image_exists hm φ
  choose g hg using starClique_image_exists hm φ.symm
  have hcancel {ψ₁ ψ₂ : johnsonGraph m (t + 1) ≃g johnsonGraph m (t + 1)}
      {f₁ f₂ : JohnsonVertex m t → JohnsonVertex m t}
      (h₁ : ∀ A, (starClique (t := t + 1) A.val).map ψ₁.toEquiv.toEmbedding =
        starClique (t := t + 1) (f₁ A).val)
      (h₂ : ∀ A, (starClique (t := t + 1) A.val).map ψ₂.toEquiv.toEmbedding =
        starClique (t := t + 1) (f₂ A).val)
      (hinv : ∀ u, ψ₁.symm (ψ₂.symm u) = u) (A : JohnsonVertex m t) : f₂ (f₁ A) = A :=
    Subtype.ext <| starClique_injective (t := t + 1) (by omega)
      (congrArg (· + 1) (f₂ (f₁ A)).property) (congrArg (· + 1) A.property) <| by
        rw [← h₂ _, ← h₁ A]
        ext u
        simp only [Finset.mem_map_equiv, mem_starClique]
        exact iff_of_eq (congrArg (A.val ⊆ Subtype.val ·) (hinv u))
  have hfg := hcancel hf hg φ.symm_apply_apply
  refine ⟨⟨⟨f, g, hfg, hcancel hg hf φ.apply_symm_apply⟩, fun {A₁ A₂} => by
    dsimp only [Equiv.coe_fn_mk]
    rw [johnsonGraph_adj_iff_starClique_inter_nonempty,
      johnsonGraph_adj_iff_starClique_inter_nonempty, ← hf A₁, ← hf A₂, ← Finset.map_inter,
      Finset.map_nonempty, (Function.LeftInverse.injective hfg).ne_iff]⟩, hf⟩

private theorem mem_iff_exists_subset_card {m k : ℕ} (hk : 1 ≤ k)
    (u : JohnsonVertex m (k + 1)) (y : Fin m) :
    y ∈ u.val ↔ ∃ A : JohnsonVertex m k, A.val ⊆ u.val ∧ y ∈ A.val := by
  refine ⟨fun hy => ?_, fun ⟨_, hsub, hyA⟩ => hsub hyA⟩
  obtain ⟨z, hz⟩ : (u.val.erase y).Nonempty := by finset_card [u.property]
  rcases Finset.mem_erase.mp hz with ⟨hzy, _⟩
  exact ⟨⟨u.val.erase z, by finset_card [u.property]⟩, Finset.erase_subset z u.val,
    Finset.mem_erase.mpr ⟨hzy.symm, hy⟩⟩

private theorem johnsonPermHom_surjective_one (m : ℕ) :
    Function.Surjective (johnsonPermHom m 1) := fun φ => by
  choose f hf using fun i : Fin m =>
    Finset.card_eq_one.mp (φ ⟨{i}, Finset.card_singleton i⟩).property
  have hinj : Function.Injective f := fun i₁ i₂ h => Finset.singleton_injective <|
    congrArg Subtype.val <| φ.injective <| Subtype.ext ((hf i₁).trans (h ▸ (hf i₂).symm))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj),
    RelIso.ext fun u => Subtype.ext ?_⟩
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp u.property
  rw [show u = ⟨{i}, Finset.card_singleton i⟩ from Subtype.ext hi,
    johnsonPermHom_apply_val, Finset.map_singleton, hf i]
  rfl

private theorem johnsonPermHom_surjective_of_two_mul_lt {m : ℕ} :
    ∀ {t : ℕ}, 1 ≤ t → 2 * t + 1 ≤ m → Function.Surjective (johnsonPermHom m t)
  | 0, ht, _ => absurd ht (by omega)
  | 1, _, _ => johnsonPermHom_surjective_one m
  | t + 2, _, hm => fun φ => by
    obtain ⟨ψ, hψ⟩ := induceStarAut_exists hm φ
    obtain ⟨σ, hσ⟩ := johnsonPermHom_surjective_of_two_mul_lt (t := t + 1) (by omega) (by omega) ψ
    refine ⟨σ, RelIso.ext fun u => Subtype.ext <| Finset.ext fun y => ?_⟩
    change y ∈ u.val.map σ.toEmbedding ↔ y ∈ (φ u).val
    rw [Finset.mem_map_equiv, mem_iff_exists_subset_card (by omega) u,
      mem_iff_exists_subset_card (by omega) (φ u)]
    refine ψ.toEquiv.exists_congr fun A => and_congr ?_ ?_
    · simp only [RelIso.coe_fn_toEquiv]
      rw [← mem_starClique (u := φ u), ← hψ A, Finset.mem_map_equiv, mem_starClique]
      exact iff_of_eq (congrArg (A.val ⊆ Subtype.val ·) (φ.symm_apply_apply u)).symm
    · simp only [RelIso.coe_fn_toEquiv, ← hσ, johnsonPermHom_apply_val, Finset.mem_map_equiv]

/-- Every automorphism of `J(m, t)` is induced by a permutation of `Fin m` whenever
`2 ≤ t → m ≠ 2 * t` (the sole exceptional family is `m = 2 * t ≥ 4`, where complementation
gives a non-permutation automorphism). -/
theorem johnsonPermHom_surjective {m t : ℕ} (hne : 2 ≤ t → m ≠ 2 * t) :
    Function.Surjective (johnsonPermHom m t) := by
  by_cases htriv : t = 0 ∨ m ≤ t
  · refine fun φ => ⟨1, RelIso.ext fun u => Subtype.ext ?_⟩
    rcases htriv with rfl | hmt
    · exact (Finset.card_eq_zero.mp (johnsonPermHom m 0 1 u).property).trans
        (Finset.card_eq_zero.mp (φ u).property).symm
    · have hfull (w : JohnsonVertex m t) : w.val = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by finset_card [w.property])
      rw [hfull _, hfull _]
  · rcases eq_or_ne t 1 with rfl | ht1
    · exact johnsonPermHom_surjective_one m
    · by_cases hlo : 2 * t + 1 ≤ m
      · exact johnsonPermHom_surjective_of_two_mul_lt (by omega) hlo
      · have hne' : m ≠ 2 * t := hne (by omega)
        intro φ
        let c := johnsonComplIso (m := m) (t := t) (by omega)
        obtain ⟨σ, hσ⟩ := johnsonPermHom_surjective_of_two_mul_lt (m := m) (t := m - t)
          (by omega) (by omega) (c.symm.trans (φ.trans c))
        refine ⟨σ, RelIso.ext fun u => c.injective ?_⟩
        rw [johnsonComplIso_johnsonPermHom (by omega) σ u, hσ]
        exact congrArg (fun v => c (φ v)) (c.symm_apply_apply u)

/-- **Automorphism group of the Johnson graph `J(m, t)`**: for `1 ≤ t`, `t + 1 ≤ m`, and
`2 ≤ t → m ≠ 2 * t`, every graph automorphism of `J(m, t)` is induced by a unique permutation of
`Fin m`, yielding a group isomorphism `(johnsonGraph m t ≃g johnsonGraph m t) ≃* Equiv.Perm (Fin m)`
whose inverse is `johnsonPermHom m t`. -/
noncomputable def johnsonGraphAutMulEquiv {m t : ℕ} (ht : 1 ≤ t) (hm : t + 1 ≤ m)
    (hne : 2 ≤ t → m ≠ 2 * t) :
    (johnsonGraph m t ≃g johnsonGraph m t) ≃* Equiv.Perm (Fin m) :=
  (MulEquiv.ofBijective (johnsonPermHom m t)
    ⟨johnsonPermHom_injective ht hm, johnsonPermHom_surjective hne⟩).symm

/-- The inverse of `johnsonGraphAutMulEquiv` is `johnsonPermHom m t`. -/
@[simp] theorem johnsonGraphAutMulEquiv_symm_apply {m t : ℕ} (ht : 1 ≤ t) (hm : t + 1 ≤ m)
    (hne : 2 ≤ t → m ≠ 2 * t) (σ : Equiv.Perm (Fin m)) :
    (johnsonGraphAutMulEquiv ht hm hne).symm σ = johnsonPermHom m t σ := by
  rfl

/-- Applying `johnsonGraphAutMulEquiv` to `johnsonPermHom m t σ` recovers `σ`. -/
@[simp] theorem johnsonGraphAutMulEquiv_johnsonPermHom {m t : ℕ} (ht : 1 ≤ t) (hm : t + 1 ≤ m)
    (hne : 2 ≤ t → m ≠ 2 * t) (σ : Equiv.Perm (Fin m)) :
    johnsonGraphAutMulEquiv ht hm hne (johnsonPermHom m t σ) = σ :=
  (johnsonGraphAutMulEquiv ht hm hne).apply_symm_apply σ

/-! ### Sharpness witnesses at the `m = 2 * t` boundary -/

private example :
    let B : Finset (Fin 4) := {0, 1, 2}
    (johnsonGraph 4 2).IsClique (topClique (t := 2) B : Set (JohnsonVertex 4 2)) ∧
      (topClique (t := 2) B).card = 4 - 2 + 1 ∧
      ¬ ∃ A : Finset (Fin 4), A.card + 1 = 2 ∧ topClique (t := 2) B = starClique A := by
  dsimp only
  refine ⟨isClique_topClique (by decide), card_topClique (by decide), ?_⟩
  rintro ⟨A, hA, hEq⟩
  have hmem : ∀ s : Finset (Fin 4), s.card = 2 → s ⊆ ({0, 1, 2} : Finset (Fin 4)) → A ⊆ s :=
    fun s hs hsub =>
      mem_starClique.mp (hEq ▸ mem_topClique.mpr hsub : (⟨s, hs⟩ : JohnsonVertex 4 2) ∈ _)
  have h01 := hmem {0, 1} (by decide) (by decide)
  have h02 := hmem {0, 2} (by decide) (by decide)
  have h12 := hmem {1, 2} (by decide) (by decide)
  have hsub : A ⊆ ({0, 1} : Finset (Fin 4)) ∩ {0, 2} ∩ {1, 2} :=
    Finset.subset_inter (Finset.subset_inter h01 h02) h12
  rw [show (({0, 1} : Finset (Fin 4)) ∩ {0, 2} ∩ {1, 2}) = ∅ by decide, Finset.subset_empty] at hsub
  simp [hsub] at hA

private example :
    ∀ σ : Equiv.Perm (Fin 4),
      johnsonPermHom 4 2 σ ≠ johnsonComplIso (m := 4) (t := 2) (by omega) := by
  intro σ hσ
  have hval : ∀ u : JohnsonVertex 4 2, u.val.map σ.toEmbedding = u.valᶜ :=
    fun u => congrArg (fun φ => (φ u).val) hσ
  have h0 : σ 0 ≠ 0 := by
    have h := hval ⟨{0, 1}, by decide⟩
    have hmem : σ 0 ∈ ({0, 1} : Finset (Fin 4))ᶜ :=
      h ▸ Finset.mem_map_of_mem σ.toEmbedding (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)))
    intro heq
    rw [heq, Finset.mem_compl] at hmem
    exact hmem (by decide)
  let v : JohnsonVertex 4 2 := ⟨{0, σ 0}, Finset.card_pair h0.symm⟩
  have hmem : σ 0 ∈ v.valᶜ :=
    hval v ▸ Finset.mem_map_of_mem σ.toEmbedding (Finset.mem_insert_self 0 {σ 0})
  exact (Finset.mem_compl.mp hmem) (Finset.mem_insert_of_mem (Finset.mem_singleton_self (σ 0)))

end Cslib.ForMathlib.SimpleGraph
