/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.DeferredAcceptance
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Alon–Tarsi List Coloring, ERT Bipartite Separations, Galvin–Dinitz, and Thomassen's Inductive Step

Purely algebraic and combinatorial formalization (zero `Real` dependency, checked by
`assert_not_exists Real`) of three classical graph choosability results together with an inductive
list-coloring step after Thomassen:

1. **Alon–Tarsi orientation list coloring (`[AlonTarsi1992]`):** proves the all-`CommRing`
   coefficient identity `[∏_v X_v ^ arcOutdeg v] orientationPoly R D = #EE(D) - #EO(D)`
   (`coeff_arcOutdeg_orientationPoly`), derives `alon_tarsi_isSizeChoosable` via Mathlib's
   Combinatorial Nullstellensatz over `ℤ`, proves `bipartite_oddEulerianCount_eq_zero_and_choosable`
   for arbitrary bipartite orientations, and deduces exact choosability for cycles
   (`cycleGraph_even_isChoosable_two_and_odd_not`), `d`-degenerate graphs
   (`isChoosable_of_degenerate`), and Cartesian grids `SimpleGraph.pathGraph m □ pathGraph r`
   (`gridGraph_choosability`).
2. **Erdős–Rubin–Taylor bipartite separations (`[ErdosRubinTaylor1979]`):** proves the exact
   asymmetric threshold `IsChoosable (completeBipartiteGraph (Fin k) (Fin r)) k ↔ r < k ^ k` for
   all `k r : ℕ` (`bipCompleteGraph_isChoosable_iff_lt_pow`), the symmetric
   `(2 * k + 1).choose (k + 1)` non-choosability theorem
   (`erdos_rubin_taylor_choose_not_isChoosable`), and exact `ch(K_{2, r}) = 3` (`r ≥ 4`) and
   `ch(K_{3, 3}) = 3` (`bipCompleteGraph_two_four_and_three_three_exact`).
3. **Kernel-perfect list coloring, Kőnig, and Galvin's Dinitz theorem (`[Konig1916]`,
   `[GaleShapley1962]`, `[Galvin1995]`):** proves the Bondy–Boppana–Siegel kernel-perfect
   list-coloring lemma (`isSizeChoosable_of_isKernelPerfect`), Kőnig's bipartite edge-coloring
   theorem (`konig_bipartite_edgeColoring`), Galvin's `ch'(G) = Δ(G)` theorem on both bipartite
   edge sets and bipartite `SimpleGraph`s (`galvin_bipartite_list_edgeColoring`,
   `galvin_simpleGraph_edgeChoosable_maxDegree`, deriving the stable-matching kernel from
   `Cslib.Algorithms.Lean.StableMatching.IncompleteInstance.exists_isStable`), and Dinitz's
   `n × n` list Latin square theorem (`dinitz_list_latin_square`).
4. **Inductive `(1, 1, 3, 5)` list-coloring step after `[Thomassen1994]`:** this section is an
   inductive coloring step, not Thomassen's planar `5`-choosability or outerplanar
   `3`-choosability theorem. Neither graph planarity nor outerplanarity is defined or connected
   to `IsThomassenReducible` here (#13864). Instead, `IsThomassenReducible` packages Thomassen's
   chord-gluing and outer-vertex-deletion reductions as an inductive predicate,
   `thomassen_reducible_list_colorable` and
   `isChoosable_five_and_boundary_three_of_isThomassenReducible` establish the list-coloring
   step given a caller-supplied `IsThomassenReducible` witness, and
   `wheel_completeBipartite_octahedron_icosahedron_choosable` records concrete `5`-choosability
   witnesses for wheels `W_n` (`3 ≤ n`), `K_{2, m}`, the `4`-regular octahedron, and the
   `5`-regular icosahedron.

## Main definitions

* `Cslib.Combinatorics.Choosability.IsProperListColoring`: proper vertex coloring respecting lists.
* `Cslib.Combinatorics.Choosability.IsSizeChoosable`, `IsChoosable`: variable-size and uniform
  vertex choosability.
* `Cslib.Combinatorics.Choosability.GraphOrientation`, `orientationPoly`, `eulerianSubdigraphs`,
  `evenEulerianCount`, `oddEulerianCount`: orientations, graph polynomials, and Eulerian
  subdigraph parity counts.
* `Cslib.Combinatorics.Choosability.GraphOrientation.IsKernel`, `IsKernelPerfect`: digraph kernels
  and kernel-perfect orientations.
* `Cslib.Combinatorics.Choosability.bipMaxDegree`: maximum degree of a finite bipartite edge set.
* `Cslib.Combinatorics.Choosability.IsThomassenReducible`: inductive closure of the
  chord-gluing and outer-vertex-deletion reductions used as the caller-supplied witness for the
  `(1, 1, 3, 5)` list-coloring step (not a formalization of planarity or outerplanarity; #13864).
* `Cslib.Combinatorics.Choosability.wheelGraph`, `octahedronGraph`, `icosahedronGraph`: explicit
  concrete graphs used to instantiate `IsThomassenReducible`.

## Main results

* `Cslib.Combinatorics.Choosability.coeff_arcOutdeg_orientationPoly`:
  exact all-`CommRing` Alon–Tarsi coefficient identity.
* `Cslib.Combinatorics.Choosability.alon_tarsi_isSizeChoosable`: Alon–Tarsi orientation
  list-coloring theorem.
* `Cslib.Combinatorics.Choosability.bipartite_oddEulerianCount_eq_zero_and_choosable`:
  bipartite Alon–Tarsi corollary.
* `Cslib.Combinatorics.Choosability.isChoosable_of_degenerate`,
  `cycleGraph_even_isChoosable_two_and_odd_not`, `gridGraph_choosability`: choosability for
  degenerate graphs, cycles, and Cartesian grids.
* `Cslib.Combinatorics.Choosability.bipCompleteGraph_isChoosable_iff_lt_pow`,
  `erdos_rubin_taylor_choose_not_isChoosable`, `bipCompleteGraph_two_four_and_three_three_exact`:
  Erdős–Rubin–Taylor bipartite choosability thresholds and separations.
* `Cslib.Combinatorics.Choosability.isSizeChoosable_of_isKernelPerfect`:
  Bondy–Boppana–Siegel kernel-perfect list-coloring lemma.
* `Cslib.Combinatorics.Choosability.konig_bipartite_edgeColoring`: Kőnig's line-coloring theorem.
* `Cslib.Combinatorics.Choosability.galvin_bipartite_list_edgeColoring`,
  `galvin_simpleGraph_edgeChoosable_maxDegree`, `dinitz_list_latin_square`: Galvin's bipartite
  list edge-coloring theorem and Dinitz's list Latin square theorem.
* `Cslib.Combinatorics.Choosability.thomassen_reducible_list_colorable`,
  `isChoosable_five_and_boundary_three_of_isThomassenReducible`: inductive `(1, 1, 3, 5)`
  list-coloring step after `[Thomassen1994]` given a caller-supplied `IsThomassenReducible`
  witness (not Thomassen's planar `5`-choosability or outerplanar `3`-choosability theorem).
* `Cslib.Combinatorics.Choosability.wheel_completeBipartite_octahedron_icosahedron_choosable`:
  concrete `5`-choosability witnesses for wheels `W_n` (`3 ≤ n`), `K_{2, m}`, the `4`-regular
  octahedron, and the `5`-regular icosahedron.

## References

* [AlonTarsi1992]
* [ErdosRubinTaylor1979]
* [GaleShapley1962]
* [Galvin1995]
* [Konig1916]
* [Thomassen1994]
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Choosability

open scoped BigOperators

universe u

/-! ### 1. List coloring, Alon–Tarsi graph polynomial, & orientation choosability -/

/-- A proper list coloring of `G` assigning each `v : V` a color `c v ∈ L v` distinct on edges. -/
@[expose] def IsProperListColoring {V : Type u} {α : Type*} (G : SimpleGraph V)
    (L : V → Finset α) (c : V → α) : Prop :=
  (∀ v : V, c v ∈ L v) ∧ ∀ u v : V, G.Adj u v → c u ≠ c v

/-- Variable-size vertex choosability (`f`-choosability) over the canonical `ℕ` palette. -/
@[expose] def IsSizeChoosable {V : Type u} (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v : V, f v ≤ (L v).card) → ∃ c : V → ℕ, IsProperListColoring G L c

/-- Uniform `k`-choosability (`ch(G) ≤ k`). -/
@[expose] def IsChoosable {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsSizeChoosable G fun _ => k

/-- Polymorphic color-type lift from `ℕ` lists to any color type `α`. -/
theorem IsSizeChoosable.exists_listColoring {V : Type u} [Finite V] {α : Type*}
    {G : SimpleGraph V} {f : V → ℕ} (h : IsSizeChoosable G f)
    (L : V → Finset α) (hL : ∀ v : V, f v ≤ (L v).card) :
    ∃ c : V → α, IsProperListColoring G L c := by
  classical
  have := Fintype.ofFinite V
  let U : Finset α := Finset.univ.biUnion L
  rcases U.eq_empty_or_nonempty with hU0 | ⟨a₀, _⟩
  · have hL0 : ∀ v : V, L v = ∅ := fun v =>
      Finset.subset_empty.1 ((Finset.subset_biUnion_of_mem L (Finset.mem_univ v)).trans_eq hU0)
    have hf0 : ∀ v : V, f v ≤ (∅ : Finset ℕ).card := fun v => by
      have := hL v
      rwa [hL0 v, Finset.card_empty] at this
    obtain ⟨c0, hc0, _⟩ := h (fun _ => ∅) hf0
    exact ⟨fun v => False.elim (Finset.notMem_empty (c0 v) (hc0 v)),
      fun v => False.elim (Finset.notMem_empty (c0 v) (hc0 v)),
      fun u _ _ => False.elim (Finset.notMem_empty (c0 u) (hc0 u))⟩
  · let e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
    let L' : V → Finset ℕ := fun v =>
      (Finset.univ.filter fun k : Fin U.card => (e k).val ∈ L v).image Fin.val
    have hL'_card : ∀ v : V, (L' v).card = (L v).card := fun v => by
      rw [Finset.card_image_of_injective _ Fin.val_injective]
      refine Finset.card_bij (fun k _ => (e k).val) (fun _ hk => (Finset.mem_filter.1 hk).right)
        (fun k₁ _ k₂ _ heq => e.injective (Subtype.ext heq)) fun a ha => ?_
      have haU : a ∈ U := Finset.mem_biUnion.2 ⟨v, Finset.mem_univ v, ha⟩
      refine ⟨e.symm ⟨a, haU⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa using ha
      · simp
    obtain ⟨c', hc'mem, hc'adj⟩ := h L' fun v => (hL v).trans_eq (hL'_card v).symm
    have hex : ∀ v : V, ∃ k : Fin U.card, k.val = c' v ∧ (e k).val ∈ L v := fun v => by
      obtain ⟨k, hk, hkv⟩ := Finset.mem_image.1 (hc'mem v)
      exact ⟨k, hkv, (Finset.mem_filter.1 hk).right⟩
    let c : V → α := fun v => (e (hex v).choose).val
    refine ⟨c, fun v => (hex v).choose_spec.right, fun u v huv heq => ?_⟩
    have hk_eq : (hex u).choose = (hex v).choose := e.injective (Subtype.ext heq)
    have hc'_eq : c' u = c' v := by
      rw [← (hex u).choose_spec.left, ← (hex v).choose_spec.left, hk_eq]
    exact hc'adj u v huv hc'_eq

/-- Orientation of a simple graph `G` assigning every undirected edge exactly one direction. -/
structure GraphOrientation {V : Type u} (G : SimpleGraph V) where
  /-- Oriented adjacency predicate: `arc u v = true` means edge `{u, v}` is directed `u → v`. -/
  arc : V → V → Bool
  /-- No self-loops are oriented. -/
  arc_irrefl : ∀ v : V, arc v v = false
  /-- Each edge is oriented in at most one direction. -/
  arc_antisymm : ∀ u v : V, arc u v = true → arc v u = false
  /-- The underlying undirected graph of `arc` is `G`. -/
  adj_iff_arc : ∀ u v : V, G.Adj u v ↔ (arc u v = true ∨ arc v u = true)

/-- Directed arc finset of `D : GraphOrientation G`. -/
@[expose] def GraphOrientation.arcFinset {V : Type u} [Fintype V] {G : SimpleGraph V}
    (D : GraphOrientation G) : Finset (V × V) :=
  Finset.univ.filter fun e => D.arc e.fst e.snd = true

/-- Outdegree of `v` in `D : GraphOrientation G`. -/
@[expose] def GraphOrientation.arcOutdeg {V : Type u} [Fintype V] {G : SimpleGraph V}
    (D : GraphOrientation G) (v : V) : ℕ :=
  (Finset.univ.filter fun w : V => D.arc v w = true).card

/-- Spanning Eulerian subdigraphs `H ⊆ D.arcFinset` (`outdeg_H(v) = indeg_H(v)` at every `v`). -/
@[expose] def eulerianSubdigraphs {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : GraphOrientation G) : Finset (Finset (V × V)) :=
  D.arcFinset.powerset.filter fun H =>
    ∀ v : V, (H.filter fun e => e.fst = v).card = (H.filter fun e => e.snd = v).card

/-- Number of even spanning Eulerian subdigraphs of `D`. -/
@[expose] def evenEulerianCount {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : GraphOrientation G) : ℕ :=
  ((eulerianSubdigraphs D).filter fun H => H.card % 2 = 0).card

/-- Number of odd spanning Eulerian subdigraphs of `D`. -/
@[expose] def oddEulerianCount {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : GraphOrientation G) : ℕ :=
  ((eulerianSubdigraphs D).filter fun H => H.card % 2 = 1).card

/-- Oriented graph polynomial `∏_{(u, v) ∈ D} (X u - X v) ∈ MvPolynomial V R`. -/
@[expose] noncomputable def orientationPoly (R : Type*) [CommRing R] {V : Type u} [Fintype V]
    {G : SimpleGraph V} (D : GraphOrientation G) : MvPolynomial V R :=
  ∏ e ∈ D.arcFinset, (MvPolynomial.X e.fst - MvPolynomial.X e.snd)

private lemma GraphOrientation.card_arcFinset_filter_fst {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (D : GraphOrientation G) (v : V) :
    (D.arcFinset.filter fun e => e.fst = v).card = D.arcOutdeg v := by
  dsimp only [GraphOrientation.arcFinset, GraphOrientation.arcOutdeg]
  refine Finset.card_bij (fun e _ => e.snd)
    (fun e he => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Finset.mem_filter.1 he).right ▸ (Finset.mem_filter.1 (Finset.mem_filter.1 he).left).right⟩)
    (fun e₁ he₁ e₂ he₂ hsnd => Prod.ext
      ((Finset.mem_filter.1 he₁).right.trans (Finset.mem_filter.1 he₂).right.symm) hsnd)
    fun w hw => ⟨(v, w), Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).right⟩, rfl⟩, rfl⟩

private lemma card_filter_comp_eq_sum_fiber {α β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset α) (f : α → β) (p : β → Prop) [DecidablePred p] :
    (s.filter fun x => p (f x)).card =
      ∑ b ∈ Finset.univ.filter p, (s.filter fun x => f x = b).card := by
  have hfib := Finset.card_eq_sum_card_fiberwise (s := s.filter fun x => p (f x))
    (t := Finset.univ.filter p) (f := f)
    fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).right⟩
  rw [hfib]
  refine Finset.sum_congr rfl fun b hb => ?_
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.left.left, h.right⟩,
    fun h => ⟨⟨h.left, h.right.symm ▸ (Finset.mem_filter.1 hb).right⟩, h.right⟩⟩

private lemma coloring_fin2_eq_zero_or {V : Type u} {G : SimpleGraph V}
    (col : G.Coloring (Fin 2)) {u v : V} (h : G.Adj u v) :
    col u = 0 ∨ col v = 0 := by
  have hne : col u ≠ col v := col.valid h
  have hu : col u = 0 ∨ col u = 1 := by omega
  have hv : col v = 0 ∨ col v = 1 := by omega
  rcases hu with h0 | h1
  · exact Or.inl h0
  · rcases hv with h0 | h2
    · exact Or.inr h0
    · exact absurd (h1.trans h2.symm) hne

private lemma cycleGraph_adj_iff_mod {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔
      (u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val := by
  have : NeZero n := ⟨by omega⟩
  rw [SimpleGraph.cycleGraph_adj']
  have hiff (a b : Fin n) : (a - b : Fin n).val = 1 ↔ (b.val + 1) % n = a.val := by
    have h1 : (1 : Fin n).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    constructor
    · intro h
      have ha : a = b + 1 := by
        simpa [add_comm] using eq_add_of_sub_eq (Fin.ext (h.trans h1.symm))
      have hv := congrArg Fin.val ha
      simp only [Fin.val_add, h1] at hv
      exact hv.symm
    · intro h
      have ha : a = b + 1 := Fin.ext (by simp [Fin.val_add, h])
      rw [ha, add_sub_cancel_left, h1]
  rw [hiff u v, hiff v u, or_comm]

private lemma succ_mod_eq_cases {n k m : ℕ} (hk : k < n) (h : (k + 1) % n = m) :
    (k + 1 = m ∧ k + 1 < n) ∨ (k + 1 = n ∧ m = 0) := by
  by_cases hlt : k + 1 < n
  · exact Or.inl ⟨(Nat.mod_eq_of_lt hlt).symm.trans h, hlt⟩
  · have hEq : k + 1 = n := by omega
    rw [hEq, Nat.mod_self] at h
    exact Or.inr ⟨hEq, h.symm⟩

private lemma mul_add_inj_of_lt {n a₁ a₂ b₁ b₂ : ℕ} (hb₁ : b₁ < n) (hb₂ : b₂ < n)
    (h : a₁ * n + b₁ = a₂ * n + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hn : 0 < n := by omega
  have hdiv := congrArg (· / n) h
  rw [mul_comm a₁ n, mul_comm a₂ n, Nat.mul_add_div hn, Nat.mul_add_div hn,
    Nat.div_eq_of_lt hb₁, Nat.div_eq_of_lt hb₂] at hdiv
  have ha : a₁ = a₂ := by omega
  refine ⟨ha, ?_⟩
  subst ha
  omega

private lemma card_filter_insert_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    {T : Finset α} {a : α} (ha : a ∉ T) (f : α → β) (v : β) :
    ((insert a T).filter fun e => f e = v).card =
      (if f a = v then 1 else 0) + (T.filter fun e => f e = v).card := by
  rw [Finset.filter_insert]
  by_cases hv : f a = v
  · rw [ite_eq_left hv, ite_eq_left hv,
      Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.1 h).left)]
    omega
  · rw [ite_eq_right hv, ite_eq_right hv, zero_add]

private lemma insert_sdiff_insert_eq {α : Type*} [DecidableEq α] {S H : Finset α} {a : α}
    (ha : a ∉ S) : insert a S \ insert a H = S \ H := by
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_insert]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun rfl => h2 (Or.inl rfl)), fun h => h2 (Or.inr h)⟩,
    fun ⟨hS, hH⟩ => ⟨Or.inr hS, fun h => h.elim (fun hEq => ha (hEq ▸ hS)) hH⟩⟩

private lemma prod_sub_X_eq_sum_powerset (R : Type*) [CommRing R] {V : Type u} [Finite V]
    [DecidableEq V] (S : Finset (V × V)) :
    ∏ e ∈ S, (MvPolynomial.X e.fst - MvPolynomial.X e.snd : MvPolynomial V R) =
      ∑ H ∈ S.powerset, (-1 : R) ^ H.card •
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun v =>
            ((S \ H).filter fun e => e.fst = v).card + (H.filter fun e => e.snd = v).card)
          (1 : R) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
      pow_zero, one_smul, Finset.empty_sdiff, Finset.filter_empty, add_zero]
    have h0 : (Finsupp.equivFunOnFinite.symm fun _ : V => (0 : ℕ)) = 0 := by
      ext v
      simp
    rw [h0, MvPolynomial.monomial_zero']
    simp
  | insert e₀ S he₀ ih =>
    rw [Finset.prod_insert he₀, ih, sub_mul, Finset.mul_sum, Finset.mul_sum,
      Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun H₁ hH₁ H₂ hH₂ heq => by
        have h1 : e₀ ∉ H₁ := fun h => he₀ (Finset.mem_powerset.1 hH₁ h)
        have h2 : e₀ ∉ H₂ := fun h => he₀ (Finset.mem_powerset.1 hH₂ h)
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
          congrArg (fun T : Finset (V × V) => T.erase e₀) heq)]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun H hH => ?_
        have he₀H : e₀ ∉ H := fun h => he₀ (Finset.mem_powerset.1 hH h)
        have he₀_sdiff : e₀ ∉ S \ H := fun h => he₀ (Finset.mem_sdiff.1 h).left
        rw [mul_smul_comm, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        refine congrArg (fun m => (-1 : R) ^ H.card • MvPolynomial.monomial m (1 : R)) ?_
        ext v
        simp only [add_apply, Finsupp.single_apply, eq_comm (a := v)]
        change (if e₀.fst = v then 1 else 0) +
            (((S \ H).filter fun e => e.fst = v).card + (H.filter fun e => e.snd = v).card) =
          ((insert e₀ S \ H).filter fun e => e.fst = v).card + (H.filter fun e => e.snd = v).card
        rw [Finset.insert_sdiff_of_notMem S he₀H, card_filter_insert_eq he₀_sdiff Prod.fst v]
        omega
      · refine Finset.sum_congr rfl fun H hH => ?_
        have he₀H : e₀ ∉ H := fun h => he₀ (Finset.mem_powerset.1 hH h)
        rw [Finset.card_insert_of_notMem he₀H, pow_succ, mul_neg_one, neg_smul, mul_smul_comm,
          MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        refine congrArg (fun m => -((-1 : R) ^ H.card • MvPolynomial.monomial m (1 : R))) ?_
        ext v
        simp only [add_apply, Finsupp.single_apply, eq_comm (a := v)]
        change (if e₀.snd = v then 1 else 0) +
            (((S \ H).filter fun e => e.fst = v).card + (H.filter fun e => e.snd = v).card) =
          ((insert e₀ S \ insert e₀ H).filter fun e => e.fst = v).card +
            ((insert e₀ H).filter fun e => e.snd = v).card
        rw [insert_sdiff_insert_eq he₀, card_filter_insert_eq he₀H Prod.snd v]
        omega
    · rw [Finset.disjoint_left]
      intro H hH1 hH2
      obtain ⟨H', -, rfl⟩ := Finset.mem_image.1 hH2
      exact he₀ (Finset.mem_powerset.1 hH1 (Finset.mem_insert_self e₀ H'))

private lemma coeff_arcOutdeg_monomial_eq (R : Type*) [CommRing R] {V : Type u} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (D : GraphOrientation G)
    {H : Finset (V × V)} (hH : H ∈ D.arcFinset.powerset) :
    ((-1 : R) ^ H.card •
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun v =>
          ((D.arcFinset \ H).filter fun e => e.fst = v).card +
            (H.filter fun e => e.snd = v).card) (1 : R)).coeff
      (Finsupp.equivFunOnFinite.symm D.arcOutdeg) =
    if H ∈ eulerianSubdigraphs D then (-1 : R) ^ H.card else 0 := by
  rw [AddMonoidAlgebra.coeff_smul, smul_apply, MvPolynomial.coeff_monomial, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  have hiff :
      (Finsupp.equivFunOnFinite.symm fun v =>
        ((D.arcFinset \ H).filter fun e => e.fst = v).card +
          (H.filter fun e => e.snd = v).card) =
        Finsupp.equivFunOnFinite.symm D.arcOutdeg ↔ H ∈ eulerianSubdigraphs D := by
    rw [Equiv.apply_eq_iff_eq, funext_iff]
    simp only [eulerianSubdigraphs, Finset.mem_filter, hH, true_and]
    refine forall_congr' fun v => ?_
    have hsplit :
        ((D.arcFinset \ H).filter fun e => e.fst = v).card +
          (H.filter fun e => e.fst = v).card = D.arcOutdeg v := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.sdiff_disjoint),
        ← Finset.filter_union, Finset.sdiff_union_of_subset (Finset.mem_powerset.1 hH),
        D.card_arcFinset_filter_fst v]
    omega
  by_cases heul : H ∈ eulerianSubdigraphs D
  · rw [ite_eq_left (hiff.2 heul).symm, ite_eq_left heul]
  · rw [ite_eq_right (Ne.symm (mt hiff.1 heul)), ite_eq_right heul]

private lemma sum_neg_one_pow_card_eq_sub (R : Type*) [CommRing R] {α : Type*}
    (s : Finset (Finset α)) :
    ∑ H ∈ s, (-1 : R) ^ H.card =
      ((s.filter fun H => H.card % 2 = 0).card : R) -
        ((s.filter fun H => H.card % 2 = 1).card : R) := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun H => H.card % 2 = 0)
    (fun H => (-1 : R) ^ H.card)]
  have heven : ∑ H ∈ s.filter (fun H => H.card % 2 = 0), (-1 : R) ^ H.card =
      ((s.filter fun H => H.card % 2 = 0).card : R) := by
    have hpt : ∀ H ∈ s.filter (fun H => H.card % 2 = 0), (-1 : R) ^ H.card = 1 := fun H hH => by
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero (Finset.mem_filter.1 hH).right
      rw [hk, pow_mul, neg_one_sq, one_pow]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hodd : ∑ H ∈ s.filter (fun H => ¬ H.card % 2 = 0), (-1 : R) ^ H.card =
      -((s.filter fun H => H.card % 2 = 1).card : R) := by
    have hset : s.filter (fun H => ¬ H.card % 2 = 0) = s.filter (fun H => H.card % 2 = 1) := by
      ext H
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
    rw [hset]
    have hpt : ∀ H ∈ s.filter (fun H => H.card % 2 = 1), (-1 : R) ^ H.card = -1 := fun H hH => by
      have hmod : H.card % 2 = 1 := (Finset.mem_filter.1 hH).right
      have hdiv : H.card = 2 * (H.card / 2) + 1 := by omega
      rw [hdiv, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  rw [heven, hodd, sub_eq_add_neg]

/-- Exact all-`CommRing` Alon–Tarsi coefficient identity (`[AlonTarsi1992]`): the coefficient of
`∏_v X_v ^ (arcOutdeg v)` in `orientationPoly R D` equals `#EE(D) - #EO(D)`. -/
theorem coeff_arcOutdeg_orientationPoly (R : Type*) [CommRing R] {V : Type u} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (D : GraphOrientation G) :
    (orientationPoly R D).coeff (Finsupp.equivFunOnFinite.symm D.arcOutdeg) =
      (evenEulerianCount D : R) - (oddEulerianCount D : R) := by
  rw [orientationPoly, prod_sub_X_eq_sum_powerset R D.arcFinset, MvPolynomial.coeff_sum]
  rw [Finset.sum_congr rfl fun _ hH => coeff_arcOutdeg_monomial_eq R D hH, ← Finset.sum_filter]
  have hfilt_eq :
      D.arcFinset.powerset.filter (fun H => H ∈ eulerianSubdigraphs D) = eulerianSubdigraphs D := by
    ext H
    simp only [Finset.mem_filter, eulerianSubdigraphs]
    exact ⟨fun h => h.right, fun h => ⟨h.left, h⟩⟩
  rw [hfilt_eq, sum_neg_one_pow_card_eq_sub R (eulerianSubdigraphs D),
    evenEulerianCount, oddEulerianCount]

/-- Alon–Tarsi orientation list-coloring theorem (`[AlonTarsi1992]`): if an orientation `D` of `G`
has `evenEulerianCount D ≠ oddEulerianCount D`, then `G` is `(D.arcOutdeg + 1)`-choosable. -/
theorem alon_tarsi_isSizeChoosable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : GraphOrientation G) (hne : evenEulerianCount D ≠ oddEulerianCount D) :
    IsSizeChoosable G fun v => D.arcOutdeg v + 1 := by
  intro L hL
  let P : MvPolynomial V ℤ := orientationPoly ℤ D
  let t : V →₀ ℕ := Finsupp.equivFunOnFinite.symm D.arcOutdeg
  have ht : P.coeff t ≠ 0 := by
    rw [coeff_arcOutdeg_orientationPoly ℤ D]
    exact sub_ne_zero.2 (Nat.cast_injective.ne hne)
  have hdeg_le : P.totalDegree ≤ D.arcFinset.card := by
    dsimp only [P, orientationPoly]
    total_degree
  have ht_deg : t.degree = D.arcFinset.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := D.arcFinset)
      (t := (Finset.univ : Finset V)) (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
    rw [hfib, Finset.sum_congr rfl fun v _ => D.card_arcFinset_filter_fst v, Finsupp.degree_apply]
    refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv =>
      Finsupp.notMem_support_iff.1 hv).trans (Finset.sum_congr rfl fun _ _ => rfl)
  have ht' : P.totalDegree = t.degree :=
    le_antisymm (hdeg_le.trans_eq ht_deg.symm)
      (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 ht))
  let S : V → Finset ℤ := fun v => (L v).map ⟨Nat.cast, Nat.cast_injective⟩
  have htS : ∀ v : V, t v < (S v).card := fun v => by
    rw [Finset.card_map]
    have hLv := hL v
    dsimp only at hLv
    change D.arcOutdeg v < (L v).card
    omega
  obtain ⟨s, hsS, hsP⟩ :=
    MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero P t ht ht' S htS
  have hex : ∀ v : V, ∃ n ∈ L v, (n : ℤ) = s v := fun v => Finset.mem_map.1 (hsS v)
  let c : V → ℕ := fun v => (hex v).choose
  refine ⟨c, fun v => (hex v).choose_spec.left, fun u v huv hceq => ?_⟩
  have hsu : s u = s v := by
    dsimp only [c] at hceq
    rw [← (hex u).choose_spec.right, ← (hex v).choose_spec.right, hceq]
  apply hsP
  dsimp only [P, orientationPoly]
  rw [map_prod]
  rcases (D.adj_iff_arc u v).1 huv with harc | harc
  · exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ (u, v), harc⟩) (by simp [hsu])
  · exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ (v, u), harc⟩) (by simp [hsu])

/-- Every orientation of a finite bipartite graph has `oddEulerianCount D = 0` and
`1 ≤ evenEulerianCount D`, hence is `(D.arcOutdeg + 1)`-choosable (`[AlonTarsi1992]`). -/
theorem bipartite_oddEulerianCount_eq_zero_and_choosable {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) (D : GraphOrientation G) :
    oddEulerianCount D = 0 ∧ 1 ≤ evenEulerianCount D ∧
      IsSizeChoosable G fun v => D.arcOutdeg v + 1 := by
  obtain ⟨col⟩ := hbip
  have heven : ∀ H ∈ eulerianSubdigraphs D, H.card % 2 = 0 := by
    intro H hH
    have hHS : H ⊆ D.arcFinset := Finset.mem_powerset.1 (Finset.mem_filter.1 hH).left
    have hbal : ∀ v : V, (H.filter fun e => e.fst = v).card = (H.filter fun e => e.snd = v).card :=
      (Finset.mem_filter.1 hH).right
    let H01 : Finset (V × V) := H.filter fun e => col e.fst = 0
    let H10 : Finset (V × V) := H.filter fun e => col e.snd = 0
    have heq_card : H01.card = H10.card := by
      rw [card_filter_comp_eq_sum_fiber H Prod.fst (fun v => col v = 0),
        card_filter_comp_eq_sum_fiber H Prod.snd (fun v => col v = 0)]
      exact Finset.sum_congr rfl fun v _ => hbal v
    have hdisj : Disjoint H01 H10 := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      have harc : D.arc e.fst e.snd = true :=
        (Finset.mem_filter.1 (hHS (Finset.mem_filter.1 he1).left)).right
      exact col.valid ((D.adj_iff_arc e.fst e.snd).2 (Or.inl harc))
        ((Finset.mem_filter.1 he1).right.trans (Finset.mem_filter.1 he2).right.symm)
    have hunion : H01 ∪ H10 = H := by
      ext e
      simp only [Finset.mem_union, H01, H10, Finset.mem_filter]
      refine ⟨fun h => h.elim And.left And.left, fun he => ?_⟩
      have harc : D.arc e.fst e.snd = true := (Finset.mem_filter.1 (hHS he)).right
      exact (coloring_fin2_eq_zero_or col ((D.adj_iff_arc e.fst e.snd).2 (Or.inl harc))).imp
        (⟨he, ·⟩) (⟨he, ·⟩)
    have hcard : H.card = H01.card + H10.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    omega
  have hodd : oddEulerianCount D = 0 := by
    rw [oddEulerianCount, Finset.card_eq_zero]
    ext H
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hH h1
    have := heven H hH
    omega
  have hev : 1 ≤ evenEulerianCount D :=
    Finset.card_pos.2 ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨Finset.empty_mem_powerset _, fun _ => by simp⟩, by simp⟩⟩
  exact ⟨hodd, hev, alon_tarsi_isSizeChoosable D (by omega)⟩

private def rankOrientation {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj]
    (rank : V → ℕ) (hInj : Function.Injective rank) : GraphOrientation G where
  arc u v := decide (G.Adj u v ∧ rank v < rank u)
  arc_irrefl v := by simp
  arc_antisymm u v h := by
    have h' := of_decide_eq_true h
    simp only [decide_eq_false_iff_not, not_and, not_lt]
    intro _
    omega
  adj_iff_arc u v := by
    simp only [decide_eq_true_eq]
    constructor
    · intro huv
      have hne : rank u ≠ rank v := fun heq => G.ne_of_adj huv (hInj heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨huv.symm, hlt⟩
      · exact Or.inl ⟨huv, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact h
      · exact h.symm

/-- Every `d`-degenerate finite graph is `(d + 1)`-choosable. -/
theorem isChoosable_of_degenerate {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (rank : V → ℕ) (hInj : Function.Injective rank)
    (hdeg : ∀ v : V, (Finset.univ.filter fun u : V => G.Adj v u ∧ rank u < rank v).card ≤ d) :
    IsChoosable G (d + 1) := by
  classical
  let D := rankOrientation G rank hInj
  have hacyc : ∀ H ∈ eulerianSubdigraphs D, H = ∅ := by
    intro H hH
    by_contra hne
    have hHne : H.Nonempty := Finset.ne_empty_iff_nonempty.1 hne
    have hHS : H ⊆ D.arcFinset := Finset.mem_powerset.1 (Finset.mem_filter.1 hH).left
    have hbal : ∀ v : V, (H.filter fun e => e.fst = v).card = (H.filter fun e => e.snd = v).card :=
      (Finset.mem_filter.1 hH).right
    obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image (H.image Prod.fst) rank (hHne.image Prod.fst)
    obtain ⟨e, heH, rfl⟩ := Finset.mem_image.1 hvS
    have harc : D.arc e.fst e.snd = true := (Finset.mem_filter.1 (hHS heH)).right
    have hlt : rank e.snd < rank e.fst := (of_decide_eq_true harc).right
    have hindeg : 0 < (H.filter fun e' => e'.snd = e.snd).card :=
      Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨heH, rfl⟩⟩
    have houtdeg : 0 < (H.filter fun e' => e'.fst = e.snd).card := by rwa [hbal e.snd]
    obtain ⟨e', he'⟩ := Finset.card_pos.1 houtdeg
    have hge := hvmin e.snd (Finset.mem_image.2
      ⟨e', (Finset.mem_filter.1 he').left, (Finset.mem_filter.1 he').right⟩)
    omega
  have heul_eq : eulerianSubdigraphs D = {∅} := by
    ext H
    simp only [Finset.mem_singleton]
    exact ⟨hacyc H, fun h => h ▸ Finset.mem_filter.2
      ⟨Finset.empty_mem_powerset _, fun _ => by simp⟩⟩
  have hne : evenEulerianCount D ≠ oddEulerianCount D := by
    simp [evenEulerianCount, oddEulerianCount, heul_eq, Finset.filter_singleton]
  intro L hL
  refine alon_tarsi_isSizeChoosable D hne L fun v => ?_
  have hout : D.arcOutdeg v ≤ d := by
    dsimp only [GraphOrientation.arcOutdeg, D, rankOrientation]
    simpa only [decide_eq_true_eq] using hdeg v
  have hLv := hL v
  dsimp only at hLv ⊢
  omega

private lemma cycleGraph_even_isChoosable_two {m : ℕ} (hm : 2 ≤ m) :
    IsChoosable (SimpleGraph.cycleGraph (2 * m)) 2 := by
  have h2m_adj := cycleGraph_adj_iff_mod (show 3 ≤ 2 * m by omega)
  have hbip : (SimpleGraph.cycleGraph (2 * m)).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun i : Fin (2 * m) => (⟨i.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2))
      fun {u v} huv heq => by
        have hmod : u.val % 2 = v.val % 2 := congrArg Fin.val heq
        rcases (h2m_adj u v).1 huv with h | h
        · rcases succ_mod_eq_cases u.isLt h with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> omega
        · rcases succ_mod_eq_cases v.isLt h with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> omega⟩
  let D : GraphOrientation (SimpleGraph.cycleGraph (2 * m)) :=
    { arc := fun u v => decide ((u.val + 1) % (2 * m) = v.val)
      arc_irrefl := fun v => by
        simp only [decide_eq_false_iff_not]
        intro h
        rcases succ_mod_eq_cases v.isLt h with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> omega
      arc_antisymm := fun u v h => by
        have h' := of_decide_eq_true h
        simp only [decide_eq_false_iff_not]
        intro h2
        rcases succ_mod_eq_cases u.isLt h' with ⟨h1, _⟩ | ⟨h1, h1'⟩ <;>
          rcases succ_mod_eq_cases v.isLt h2 with ⟨h3, _⟩ | ⟨h3, h3'⟩ <;> omega
      adj_iff_arc := fun u v => by simpa only [decide_eq_true_eq] using h2m_adj u v }
  have hout (v : Fin (2 * m)) : D.arcOutdeg v = 1 := by
    dsimp only [GraphOrientation.arcOutdeg, D]
    have hset : (Finset.univ.filter fun w : Fin (2 * m) =>
        decide ((v.val + 1) % (2 * m) = w.val) = true) =
        {⟨(v.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_singleton, Fin.ext_iff]
      exact ⟨Eq.symm, Eq.symm⟩
    rw [hset, Finset.card_singleton]
  have hch := (bipartite_oddEulerianCount_eq_zero_and_choosable hbip D).right.right
  intro L hL
  refine hch L fun v => ?_
  dsimp only
  rw [hout v]
  exact hL v

private lemma cycleGraph_odd_not_isChoosable_two {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsChoosable (SimpleGraph.cycleGraph (2 * m + 1)) 2 := by
  have h2m1_adj := cycleGraph_adj_iff_mod (show 3 ≤ 2 * m + 1 by omega)
  intro hch
  obtain ⟨c, hcmem, hcadj⟩ := hch (fun _ => {0, 1}) fun _ => by
    change 2 ≤ ({0, 1} : Finset ℕ).card
    decide
  have hm0 : c ⟨0, by omega⟩ = 0 ∨ c ⟨0, by omega⟩ = 1 := by simpa using hcmem ⟨0, by omega⟩
  have hpar : ∀ k (hk : k < 2 * m + 1),
      c ⟨k, hk⟩ = if k % 2 = 0 then c ⟨0, by omega⟩ else 1 - c ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hk0 : k < 2 * m + 1 := by omega
      have hne := hcadj _ _ ((h2m1_adj ⟨k, hk0⟩ ⟨k + 1, hk⟩).2 (Or.inl (Nat.mod_eq_of_lt hk)))
      have hms : c ⟨k + 1, hk⟩ = 0 ∨ c ⟨k + 1, hk⟩ = 1 := by simpa using hcmem ⟨k + 1, hk⟩
      rw [ih hk0] at hne
      by_cases hke : k % 2 = 0
      · have hne' : ¬ (k + 1) % 2 = 0 := by omega
        rw [ite_eq_left hke] at hne
        rw [ite_eq_right hne']
        omega
      · have hke' : (k + 1) % 2 = 0 := by omega
        rw [ite_eq_right hke] at hne
        rw [ite_eq_left hke']
        omega
  have hlast := hpar (2 * m) (by omega)
  rw [ite_eq_left (show (2 * m) % 2 = 0 by omega)] at hlast
  exact hcadj _ _ ((h2m1_adj ⟨2 * m, by omega⟩ ⟨0, by omega⟩).2 (Or.inl (by simp))) hlast

private lemma cycleGraph_odd_isChoosable_three {m : ℕ} (hm : 2 ≤ m) :
    IsChoosable (SimpleGraph.cycleGraph (2 * m + 1)) 3 := by
  classical
  have h2m1_adj := cycleGraph_adj_iff_mod (show 3 ≤ 2 * m + 1 by omega)
  refine isChoosable_of_degenerate (SimpleGraph.cycleGraph (2 * m + 1)) (fun v => v.val)
    Fin.val_injective (d := 2) fun v => ?_
  have hsub :
      (Finset.univ.filter fun u : Fin (2 * m + 1) =>
        (SimpleGraph.cycleGraph (2 * m + 1)).Adj v u ∧ u.val < v.val) ⊆
      {⟨(v.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩,
       ⟨(v.val + 2 * m) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩} := by
    intro u hu
    have hadj := (Finset.mem_filter.1 hu).right.left
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    rcases (h2m1_adj v u).1 hadj with h | h
    · exact Or.inl h.symm
    · right
      rcases succ_mod_eq_cases u.isLt h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hEq : v.val + 2 * m = (2 * m + 1) + u.val := by omega
        rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt u.isLt]
      · rw [h2, zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Every even cycle `C_{2m}` (`2 ≤ m`) is `2`-choosable, while every odd cycle `C_{2m + 1}` is
`3`-choosable and not `2`-choosable (`[AlonTarsi1992]`, `[ErdosRubinTaylor1979]`). -/
theorem cycleGraph_even_isChoosable_two_and_odd_not {m : ℕ} (hm : 2 ≤ m) :
    IsChoosable (SimpleGraph.cycleGraph (2 * m)) 2 ∧
      ¬ IsChoosable (SimpleGraph.cycleGraph (2 * m + 1)) 2 ∧
      IsChoosable (SimpleGraph.cycleGraph (2 * m + 1)) 3 :=
  ⟨cycleGraph_even_isChoosable_two hm,
    cycleGraph_odd_not_isChoosable_two hm,
    cycleGraph_odd_isChoosable_three hm⟩

private lemma gridGraph_isChoosable_three (m r : ℕ) :
    IsChoosable ((SimpleGraph.pathGraph m).boxProd (SimpleGraph.pathGraph r)) 3 := by
  classical
  refine isChoosable_of_degenerate ((SimpleGraph.pathGraph m).boxProd (SimpleGraph.pathGraph r))
    (fun p => p.fst.val * r + p.snd.val) ?_ (d := 2) fun p => ?_
  · intro p q heq
    obtain ⟨h1, h2⟩ := mul_add_inj_of_lt p.snd.isLt q.snd.isLt heq
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · have hsub :
        (Finset.univ.filter fun u : Fin m × Fin r =>
          ((SimpleGraph.pathGraph m).boxProd (SimpleGraph.pathGraph r)).Adj p u ∧
            u.fst.val * r + u.snd.val < p.fst.val * r + p.snd.val) ⊆
        {⟨p.fst, ⟨p.snd.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.snd.isLt⟩⟩,
         ⟨⟨p.fst.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.fst.isLt⟩, p.snd⟩} := by
      intro u hu
      have hadj := (Finset.mem_filter.1 hu).right.left
      have hlt := (Finset.mem_filter.1 hu).right.right
      rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at hadj
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
      rcases hadj with ⟨h2 | h2, h1⟩ | ⟨h2 | h2, h1⟩
      · have hu2 := u.snd.isLt
        have hp2 := p.snd.isLt
        have : p.fst.val * r + p.snd.val < u.fst.val * r + u.snd.val := by
          rw [← h2, add_mul, one_mul]
          omega
        omega
      · exact Or.inr ⟨by omega, congrArg Fin.val h1.symm⟩
      · rw [h1] at hlt
        omega
      · exact Or.inl ⟨congrArg Fin.val h1.symm, by omega⟩
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma gridGraph_two_not_isChoosable_two {r : ℕ} (hr3 : 3 ≤ r) :
    ¬ IsChoosable ((SimpleGraph.pathGraph 2).boxProd (SimpleGraph.pathGraph r)) 2 := by
  intro hch
  let L : Fin 2 × Fin r → Finset ℕ := fun p =>
    match p.fst.val, p.snd.val with
    | 0, 0 => {1, 3}
    | 0, 1 => {1, 2}
    | 0, 2 => {2, 4}
    | 1, 0 => {2, 3}
    | 1, 1 => {1, 2}
    | 1, 2 => {1, 4}
    | _, _ => {0, 1}
  have hL : ∀ p : Fin 2 × Fin r, 2 ≤ (L p).card := fun ⟨⟨i, _⟩, ⟨j, _⟩⟩ => by
    rcases i with _ | _ | _ <;> rcases j with _ | _ | _ | _
    all_goals first
      | (dsimp only [L]
         decide)
      | (change 2 ≤ ({0, 1} : Finset ℕ).card
         decide)
  obtain ⟨c, hcmem, hcadj⟩ := hch L hL
  let p00 : Fin 2 × Fin r := (⟨0, by decide⟩, ⟨0, by omega⟩)
  let p01 : Fin 2 × Fin r := (⟨0, by decide⟩, ⟨1, by omega⟩)
  let p02 : Fin 2 × Fin r := (⟨0, by decide⟩, ⟨2, by omega⟩)
  let p10 : Fin 2 × Fin r := (⟨1, by decide⟩, ⟨0, by omega⟩)
  let p11 : Fin 2 × Fin r := (⟨1, by decide⟩, ⟨1, by omega⟩)
  let p12 : Fin 2 × Fin r := (⟨1, by decide⟩, ⟨2, by omega⟩)
  have hm00 : c p00 = 1 ∨ c p00 = 3 := by simpa [L, p00] using hcmem p00
  have hm01 : c p01 = 1 ∨ c p01 = 2 := by simpa [L, p01] using hcmem p01
  have hm02 : c p02 = 2 ∨ c p02 = 4 := by simpa [L, p02] using hcmem p02
  have hm10 : c p10 = 2 ∨ c p10 = 3 := by simpa [L, p10] using hcmem p10
  have hm11 : c p11 = 1 ∨ c p11 = 2 := by simpa [L, p11] using hcmem p11
  have hm12 : c p12 = 1 ∨ c p12 = 4 := by simpa [L, p12] using hcmem p12
  have hrow {i : Fin 2} {j₁ j₂ : Fin r} (hj : j₁.val + 1 = j₂.val) :
      c (i, j₁) ≠ c (i, j₂) :=
    hcadj (i, j₁) (i, j₂) (Or.inr ⟨SimpleGraph.pathGraph_adj.2 (Or.inl hj), rfl⟩)
  have hcol (j : Fin r) : c (⟨0, by decide⟩, j) ≠ c (⟨1, by decide⟩, j) :=
    hcadj _ _ (Or.inl ⟨SimpleGraph.pathGraph_adj.2 (Or.inl rfl), rfl⟩)
  rcases hm01 with h01 | h01
  · have h00 : c p00 = 3 := hm00.resolve_left (h01 ▸ hrow (i := ⟨0, by decide⟩) rfl)
    have h10 : c p10 = 2 := hm10.resolve_right (h00 ▸ (hcol ⟨0, by omega⟩).symm)
    exact hm11.elim (h01 ▸ (hcol ⟨1, by omega⟩).symm)
      (h10 ▸ (hrow (i := ⟨1, by decide⟩) rfl).symm)
  · have h02 : c p02 = 4 := hm02.resolve_left (h01 ▸ (hrow (i := ⟨0, by decide⟩) rfl).symm)
    have h12 : c p12 = 1 := hm12.resolve_right (h02 ▸ (hcol ⟨2, by omega⟩).symm)
    exact hm11.elim (h12 ▸ hrow (i := ⟨1, by decide⟩) rfl) (h01 ▸ (hcol ⟨1, by omega⟩).symm)

private lemma gridGraph_two_isChoosable_two {r : ℕ} (hr2 : r ≤ 2) :
    IsChoosable ((SimpleGraph.pathGraph 2).boxProd (SimpleGraph.pathGraph r)) 2 := by
  classical
  rcases r with _ | _ | _ | r
  · intro L _
    exact ⟨fun p => Fin.elim0 p.snd, fun p => Fin.elim0 p.snd, fun p _ _ => Fin.elim0 p.snd⟩
  · refine isChoosable_of_degenerate
      ((SimpleGraph.pathGraph 2).boxProd (SimpleGraph.pathGraph 1)) (fun p => p.fst.val)
      (fun p q h => Prod.ext (Fin.ext h) (Subsingleton.elim _ _)) (d := 1) fun p => ?_
    have hsub : (Finset.univ.filter fun u : Fin 2 × Fin 1 =>
        ((SimpleGraph.pathGraph 2).boxProd (SimpleGraph.pathGraph 1)).Adj p u ∧
          u.fst.val < p.fst.val) ⊆ {(0, 0)} := by
      intro u hu
      have hlt := (Finset.mem_filter.1 hu).right.right
      have hp := p.fst.isLt
      simp only [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
      refine ⟨by omega, ?_⟩
      have := u.snd.isLt
      omega
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  · have hbip : ((SimpleGraph.pathGraph 2).boxProd (SimpleGraph.pathGraph 2)).IsBipartite :=
      ⟨SimpleGraph.Coloring.mk
        (fun p : Fin 2 × Fin 2 => (⟨(p.fst.val + p.snd.val) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2))
        fun {p q} hpq heq => by
          have hmod : (p.fst.val + p.snd.val) % 2 = (q.fst.val + q.snd.val) % 2 :=
            congrArg Fin.val heq
          rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj,
            SimpleGraph.pathGraph_adj] at hpq
          rcases hpq with ⟨h2 | h2, h1⟩ | ⟨h2 | h2, h1⟩
          all_goals
            rw [h1] at hmod
            omega⟩
    let nxt : Fin 2 × Fin 2 → Fin 2 × Fin 2 := fun p =>
      match p with
      | (0, 0) => (0, 1)
      | (0, 1) => (1, 1)
      | (1, 1) => (1, 0)
      | _ => (0, 0)
    let D : GraphOrientation ((SimpleGraph.pathGraph 2).boxProd (SimpleGraph.pathGraph 2)) :=
      { arc := fun p q => decide (nxt p = q)
        arc_irrefl := by decide
        arc_antisymm := by decide
        adj_iff_arc := by
          intro p q
          rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
          revert p q
          decide }
    have hout : ∀ p : Fin 2 × Fin 2, D.arcOutdeg p = 1 := by decide
    have hch := (bipartite_oddEulerianCount_eq_zero_and_choosable hbip D).right.right
    intro L hL
    refine hch L fun p => ?_
    dsimp only
    rw [hout p]
    exact hL p
  · omega

/-- Every `m × r` grid `pathGraph m □ pathGraph r` is `3`-choosable, while `P_2 □ P_r` is
`2`-choosable iff `r ≤ 2`. -/
theorem gridGraph_choosability (m r : ℕ) :
    IsChoosable ((SimpleGraph.pathGraph m).boxProd (SimpleGraph.pathGraph r)) 3 ∧
      (IsChoosable ((SimpleGraph.pathGraph 2).boxProd (SimpleGraph.pathGraph r)) 2 ↔ r ≤ 2) :=
  ⟨gridGraph_isChoosable_three m r,
    ⟨fun h => by
      by_contra hgt
      exact gridGraph_two_not_isChoosable_two (by omega) h,
     gridGraph_two_isChoosable_two⟩⟩

/-! ### 2. Erdős–Rubin–Taylor bipartite separations (`χ = 2` vs. `ch > k`) -/

private lemma completeBipartiteGraph_colorable_two (a b : ℕ) :
    (completeBipartiteGraph (Fin a) (Fin b)).Colorable 2 :=
  ⟨SimpleGraph.Coloring.mk (fun x => match x with | Sum.inl _ => 0 | Sum.inr _ => 1)
    fun {x y} hxy => by cases x <;> cases y <;> simp [completeBipartiteGraph] at hxy ⊢⟩

private lemma completeBipartiteGraph_listColoring_of_left {k r : ℕ}
    (L : Fin k ⊕ Fin r → Finset ℕ) (cL : Fin k → ℕ)
    (hcL : ∀ i : Fin k, cL i ∈ L (Sum.inl i))
    (hR : ∀ j : Fin r, (L (Sum.inr j) \ Finset.univ.image cL).Nonempty) :
    ∃ c : Fin k ⊕ Fin r → ℕ, IsProperListColoring (completeBipartiteGraph (Fin k) (Fin r)) L c := by
  let c : Fin k ⊕ Fin r → ℕ := fun x => match x with
    | Sum.inl i => cL i
    | Sum.inr j => (hR j).choose
  refine ⟨c, fun x => ?_, fun x y hxy heq => ?_⟩
  · cases x with
    | inl i => exact hcL i
    | inr j => exact (Finset.mem_sdiff.1 (hR j).choose_spec).left
  · cases x <;> cases y <;> simp [completeBipartiteGraph] at hxy
    · dsimp only [c] at heq
      exact (Finset.mem_sdiff.1 (hR _).choose_spec).right
        (heq ▸ Finset.mem_image_of_mem cL (Finset.mem_univ _))
    · dsimp only [c] at heq
      exact (Finset.mem_sdiff.1 (hR _).choose_spec).right
        (heq.symm ▸ Finset.mem_image_of_mem cL (Finset.mem_univ _))

private lemma bipCompleteGraph_not_isChoosable_of_pow_le {k r : ℕ} (hr : k ^ k ≤ r) :
    ¬ IsChoosable (completeBipartiteGraph (Fin k) (Fin r)) k := by
  intro hch
  let e : Fin (k ^ k) ≃ (Fin k → Fin k) := (Fintype.equivFinOfCardEq (by simp)).symm
  let L : Fin k ⊕ Fin r → Finset ℕ := fun x => match x with
    | Sum.inl i => (Finset.range k).image fun t => i.val * k + t
    | Sum.inr j =>
        if hj : j.val < k ^ k then
          Finset.univ.image fun i : Fin k => i.val * k + (e ⟨j.val, hj⟩ i).val
        else Finset.range k
  have hL : ∀ x : Fin k ⊕ Fin r, k ≤ (L x).card := fun x => by
    cases x with
    | inl i =>
      dsimp only [L]
      rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
    | inr j =>
      dsimp only [L]
      split_ifs with hj
      · rw [Finset.card_image_of_injective _ (fun i₁ i₂ h =>
          Fin.ext (mul_add_inj_of_lt (e ⟨j.val, hj⟩ i₁).isLt (e ⟨j.val, hj⟩ i₂).isLt h).left),
          Finset.card_univ, Fintype.card_fin]
      · rw [Finset.card_range]
  obtain ⟨c, hcmem, hcadj⟩ := hch L hL
  have hex_f : ∀ i : Fin k, ∃ t : Fin k, i.val * k + t.val = c (Sum.inl i) := fun i => by
    obtain ⟨t, ht, hEq⟩ := Finset.mem_image.1 (hcmem (Sum.inl i))
    exact ⟨⟨t, Finset.mem_range.1 ht⟩, hEq⟩
  let f : Fin k → Fin k := fun i => (hex_f i).choose
  let j₀ : Fin r := ⟨(e.symm f).val, (e.symm f).isLt.trans_le hr⟩
  have hj₀_lt : j₀.val < k ^ k := (e.symm f).isLt
  have hmem_j₀ : c (Sum.inr j₀) ∈ L (Sum.inr j₀) := hcmem (Sum.inr j₀)
  simp only [L, hj₀_lt, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hmem_j₀
  obtain ⟨i, hiEq⟩ := hmem_j₀
  have he_eq : e ⟨j₀.val, hj₀_lt⟩ = f := by
    have : (⟨j₀.val, hj₀_lt⟩ : Fin (k ^ k)) = e.symm f := Fin.ext rfl
    rw [this, Equiv.apply_symm_apply]
  rw [he_eq] at hiEq
  exact hcadj (Sum.inl i) (Sum.inr j₀) (by simp [completeBipartiteGraph])
    (((hex_f i).choose_spec).symm.trans hiEq)

private lemma bipCompleteGraph_listColoring_of_shared {k r : ℕ}
    {L : Fin k ⊕ Fin r → Finset ℕ} (hL : ∀ x, k ≤ (L x).card)
    {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) {a : ℕ} (ha : a ∈ L (Sum.inl i₁) ∩ L (Sum.inl i₂)) :
    ∃ c : Fin k ⊕ Fin r → ℕ, IsProperListColoring (completeBipartiteGraph (Fin k) (Fin r)) L c := by
  have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i₁.isLt
  have hneL : ∀ i : Fin k, (L (Sum.inl i)).Nonempty := fun i =>
    Finset.card_pos.1 (hkpos.trans_le (hL (Sum.inl i)))
  let cL : Fin k → ℕ := fun i => if i = i₁ ∨ i = i₂ then a else (hneL i).choose
  have hcL_mem : ∀ i : Fin k, cL i ∈ L (Sum.inl i) := fun i => by
    dsimp only [cL]
    split_ifs with hi
    · rcases hi with rfl | rfl
      · exact (Finset.mem_inter.1 ha).left
      · exact (Finset.mem_inter.1 ha).right
    · exact (hneL i).choose_spec
  have hU_le : (Finset.univ.image cL).card ≤ k - 1 := by
    have hsub : Finset.univ.image cL ⊆ (Finset.univ.erase i₂).image cL := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      by_cases hi2 : i = i₂
      · subst hi2
        exact Finset.mem_image.2 ⟨i₁, Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, by simp [cL]⟩
      · exact Finset.mem_image.2 ⟨i, Finset.mem_erase.2 ⟨hi2, Finset.mem_univ _⟩, rfl⟩
    finset_card [Finset.univ.image cL, (Finset.univ.erase i₂).image cL, {i₂}]
  refine completeBipartiteGraph_listColoring_of_left L cL hcL_mem fun j => by
    finset_card [L (Sum.inr j), Finset.univ.image cL, hL (Sum.inr j)]

private lemma bipCompleteGraph_listColoring_of_disjoint {k r : ℕ} (hr : r < k ^ k)
    {L : Fin k ⊕ Fin r → Finset ℕ} (hL : ∀ x, k ≤ (L x).card)
    (hdisj : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → L (Sum.inl i₁) ∩ L (Sum.inl i₂) = ∅) :
    ∃ c : Fin k ⊕ Fin r → ℕ, IsProperListColoring (completeBipartiteGraph (Fin k) (Fin r)) L c := by
  have hsub_k : ∀ i : Fin k, ∃ S ⊆ L (Sum.inl i), S.card = k := fun i =>
    Finset.exists_subset_card_eq (hL (Sum.inl i))
  let L₀ : Fin k → Finset ℕ := fun i => (hsub_k i).choose
  have hL₀_sub : ∀ i : Fin k, L₀ i ⊆ L (Sum.inl i) := fun i => (hsub_k i).choose_spec.left
  have hL₀_disj : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → Disjoint (L₀ i₁) (L₀ i₂) := fun i₁ i₂ hne =>
    (Finset.disjoint_iff_inter_eq_empty.2 (hdisj i₁ i₂ hne)).mono (hL₀_sub i₁) (hL₀_sub i₂)
  let T : Finset (Fin k → ℕ) := Fintype.piFinset L₀
  have hL₀_card : ∀ i : Fin k, (L₀ i).card = k := fun i => (hsub_k i).choose_spec.right
  have hT_card : T.card = k ^ k := by
    rw [Fintype.card_piFinset]
    simp [hL₀_card]
  let bad : Fin r → Finset (Fin k → ℕ) := fun j =>
    T.filter fun f => L (Sum.inr j) ⊆ Finset.univ.image f
  have hbad_le : ∀ j : Fin r, (bad j).card ≤ 1 := fun j => by
    rw [Finset.card_le_one]
    intro f₁ hf₁ f₂ hf₂
    have hf₁T : f₁ ∈ T := (Finset.mem_filter.1 hf₁).left
    have hf₂T : f₂ ∈ T := (Finset.mem_filter.1 hf₂).left
    have heq₁ : L (Sum.inr j) = Finset.univ.image f₁ :=
      Finset.eq_of_subset_of_card_le (Finset.mem_filter.1 hf₁).right
        (Finset.card_image_le.trans (by simpa using hL (Sum.inr j)))
    have heq₂ : L (Sum.inr j) = Finset.univ.image f₂ :=
      Finset.eq_of_subset_of_card_le (Finset.mem_filter.1 hf₂).right
        (Finset.card_image_le.trans (by simpa using hL (Sum.inr j)))
    funext i
    have hf1_mem : f₁ i ∈ Finset.univ.image f₂ := by
      rw [← heq₂, heq₁]
      exact Finset.mem_image_of_mem f₁ (Finset.mem_univ i)
    obtain ⟨i', -, hi'⟩ := Finset.mem_image.1 hf1_mem
    have hi_eq : i' = i := by
      by_contra hne
      exact Finset.disjoint_left.1 (hL₀_disj i' i hne) (Fintype.mem_piFinset.1 hf₂T i')
        (hi'.symm ▸ Fintype.mem_piFinset.1 hf₁T i)
    exact hi'.symm.trans (by rw [hi_eq])
  have hunion_lt : (Finset.univ.biUnion bad).card < T.card :=
    calc (Finset.univ.biUnion bad).card
        ≤ ∑ j : Fin r, (bad j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin r, 1 := Finset.sum_le_sum fun j _ => hbad_le j
      _ = r := by simp
      _ < T.card := hT_card.symm ▸ hr
  have hsdiff_pos : 0 < (T \ Finset.univ.biUnion bad).card := by
    have := Finset.le_card_sdiff (Finset.univ.biUnion bad) T
    omega
  obtain ⟨f, hf⟩ := Finset.card_pos.1 hsdiff_pos
  have hfT : f ∈ T := (Finset.mem_sdiff.1 hf).left
  refine completeBipartiteGraph_listColoring_of_left L f
    (fun i => hL₀_sub i (Fintype.mem_piFinset.1 hfT i)) fun j =>
    Finset.sdiff_nonempty.2 fun hsub => (Finset.mem_sdiff.1 hf).right
      (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_filter.2 ⟨hfT, hsub⟩⟩)

/-- Unit-exact asymmetric `K_{k, r}` choosability threshold (`[ErdosRubinTaylor1979]`): `K_{k, r}`
is `2`-colorable, and `k`-choosable iff `r < k ^ k`. -/
theorem bipCompleteGraph_isChoosable_iff_lt_pow (k r : ℕ) :
    (completeBipartiteGraph (Fin k) (Fin r)).Colorable 2 ∧
      (IsChoosable (completeBipartiteGraph (Fin k) (Fin r)) k ↔ r < k ^ k) := by
  refine ⟨completeBipartiteGraph_colorable_two k r, ?_, ?_⟩
  · intro hch
    by_contra hge
    exact bipCompleteGraph_not_isChoosable_of_pow_le (Nat.le_of_not_lt hge) hch
  · intro hr L hL
    by_cases hshare : ∃ i₁ i₂ : Fin k, i₁ ≠ i₂ ∧ (L (Sum.inl i₁) ∩ L (Sum.inl i₂)).Nonempty
    · obtain ⟨i₁, i₂, hne, ⟨a, ha⟩⟩ := hshare
      exact bipCompleteGraph_listColoring_of_shared hL hne ha
    · push Not at hshare
      exact bipCompleteGraph_listColoring_of_disjoint hr hL hshare

/-- Erdős–Rubin–Taylor symmetric bipartite separation (`[ErdosRubinTaylor1979]`): for
`m = (2 * k + 1).choose (k + 1)`, `K_{m, m}` is `2`-colorable yet not `(k + 1)`-choosable. -/
theorem erdos_rubin_taylor_choose_not_isChoosable (k : ℕ) :
    let m := (2 * k + 1).choose (k + 1)
    (completeBipartiteGraph (Fin m) (Fin m)).Colorable 2 ∧
      ¬ IsChoosable (completeBipartiteGraph (Fin m) (Fin m)) (k + 1) := by
  intro m
  refine ⟨completeBipartiteGraph_colorable_two m m, fun hch => ?_⟩
  let 𝒮 : Finset (Finset ℕ) := (Finset.range (2 * k + 1)).powersetCard (k + 1)
  have h𝒮_card : 𝒮.card = m := by
    rw [Finset.card_powersetCard, Finset.card_range]
  let e : Fin m ≃ 𝒮 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, h𝒮_card])).symm
  let L : Fin m ⊕ Fin m → Finset ℕ := fun x => match x with
    | Sum.inl i => (e i).val
    | Sum.inr j => (e j).val
  have hL : ∀ x : Fin m ⊕ Fin m, k + 1 ≤ (L x).card := fun x => by
    cases x with
    | inl i => exact (Finset.mem_powersetCard.1 (e i).property).right.ge
    | inr j => exact (Finset.mem_powersetCard.1 (e j).property).right.ge
  obtain ⟨c, hcmem, hcadj⟩ := hch L hL
  let U : Finset ℕ := Finset.univ.image fun i : Fin m => c (Sum.inl i)
  have hU_sub : U ⊆ Finset.range (2 * k + 1) := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact (Finset.mem_powersetCard.1 (e i).property).left (hcmem (Sum.inl i))
  by_cases hUk : k + 1 ≤ U.card
  · obtain ⟨S, hSU, hScard⟩ := Finset.exists_subset_card_eq hUk
    have hSmem : S ∈ 𝒮 := Finset.mem_powersetCard.2 ⟨hSU.trans hU_sub, hScard⟩
    let j : Fin m := e.symm ⟨S, hSmem⟩
    have hcj : c (Sum.inr j) ∈ U := hSU (by simpa [L, j] using hcmem (Sum.inr j))
    obtain ⟨i, -, hiEq⟩ := Finset.mem_image.1 hcj
    exact hcadj (Sum.inl i) (Sum.inr j) (by simp [completeBipartiteGraph]) hiEq
  · have hcompl : k + 1 ≤ (Finset.range (2 * k + 1) \ U).card := by
      rw [Finset.card_sdiff_of_subset hU_sub, Finset.card_range]
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcompl
    have hSmem : S ∈ 𝒮 := Finset.mem_powersetCard.2 ⟨hSsub.trans Finset.sdiff_subset, hScard⟩
    let i : Fin m := e.symm ⟨S, hSmem⟩
    have hciS : c (Sum.inl i) ∈ S := by simpa [L, i] using hcmem (Sum.inl i)
    have hciU : c (Sum.inl i) ∈ U := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact (Finset.mem_sdiff.1 (hSsub hciS)).right hciU

private theorem completeBipartiteGraph_two_isChoosable_three (r : ℕ) :
    IsChoosable (completeBipartiteGraph (Fin 2) (Fin r)) 3 := by
  classical
  refine isChoosable_of_degenerate (completeBipartiteGraph (Fin 2) (Fin r))
    (fun x => match x with | Sum.inl i => i.val | Sum.inr j => 2 + j.val) ?_ (d := 2) fun x => ?_
  · intro x y heq
    cases x with
    | inl i =>
      cases y with
      | inl i' => exact congrArg Sum.inl (Fin.ext heq)
      | inr j =>
        dsimp only at heq
        have := i.isLt
        omega
    | inr j =>
      cases y with
      | inl i =>
        dsimp only at heq
        have := i.isLt
        omega
      | inr j' =>
        dsimp only at heq
        exact congrArg Sum.inr (Fin.ext (by omega))
  · cases x with
    | inl i =>
      have hemp : (Finset.univ.filter fun u : Fin 2 ⊕ Fin r =>
          (completeBipartiteGraph (Fin 2) (Fin r)).Adj (Sum.inl i) u ∧
            (match u with | Sum.inl i' => i'.val | Sum.inr j => 2 + j.val) < i.val) = ∅ := by
        ext u
        cases u with
        | inl i' => simp [completeBipartiteGraph]
        | inr j =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro _
          have := i.isLt
          omega
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le 2
    | inr j =>
      have hsub : (Finset.univ.filter fun u : Fin 2 ⊕ Fin r =>
          (completeBipartiteGraph (Fin 2) (Fin r)).Adj (Sum.inr j) u ∧
            (match u with | Sum.inl i' => i'.val | Sum.inr j' => 2 + j'.val) < 2 + j.val) ⊆
          {Sum.inl 0, Sum.inl 1} := by
        intro u hu
        cases u with
        | inl i => fin_cases i <;> simp
        | inr j' => exact False.elim (by simpa [completeBipartiteGraph] using
            (Finset.mem_filter.1 hu).right.left)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Exact choosability `ch(K_{2, r}) = 3` (`4 ≤ r`) and `ch(K_{3, 3}) = 3`
(`[ErdosRubinTaylor1979]`). -/
theorem bipCompleteGraph_two_four_and_three_three_exact :
    (∀ r : ℕ, 4 ≤ r → IsChoosable (completeBipartiteGraph (Fin 2) (Fin r)) 3 ∧
      ¬ IsChoosable (completeBipartiteGraph (Fin 2) (Fin r)) 2) ∧
    (IsChoosable (completeBipartiteGraph (Fin 3) (Fin 3)) 3 ∧
      ¬ IsChoosable (completeBipartiteGraph (Fin 3) (Fin 3)) 2) := by
  refine ⟨fun r hr => ⟨completeBipartiteGraph_two_isChoosable_three r, ?_⟩, ?_, ?_⟩
  · intro h2
    have hlt := (bipCompleteGraph_isChoosable_iff_lt_pow 2 r).right.1 h2
    omega
  · exact (bipCompleteGraph_isChoosable_iff_lt_pow 3 3).right.2 (by decide)
  · have hert := (erdos_rubin_taylor_choose_not_isChoosable 1).right
    change ¬ IsChoosable
      (completeBipartiteGraph (Fin ((2 * 1 + 1).choose 2)) (Fin ((2 * 1 + 1).choose 2))) 2
    exact hert

/-! ### 3. Kernel-perfect lemma, Gale–Shapley, Kőnig, & Galvin's Dinitz theorem -/

/-- A kernel `K ⊆ S` of the induced subdigraph `D[S]`: independent and out-absorbing. -/
@[expose] def GraphOrientation.IsKernel {V : Type u} {G : SimpleGraph V}
    (D : GraphOrientation G) (S K : Finset V) : Prop :=
  K ⊆ S ∧ (∀ u ∈ K, ∀ v ∈ K, D.arc u v = false) ∧
    ∀ u ∈ S, u ∉ K → ∃ v ∈ K, D.arc u v = true

/-- Every induced subdigraph `D[S]` admits a kernel. -/
@[expose] def GraphOrientation.IsKernelPerfect {V : Type u} {G : SimpleGraph V}
    (D : GraphOrientation G) : Prop :=
  ∀ S : Finset V, ∃ K : Finset V, D.IsKernel S K

private lemma kernelPerfect_sdiff_list_bound {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {D : GraphOrientation G} {S K : Finset V} {L : V → Finset ℕ} {a : ℕ}
    (hL : ∀ v ∈ S, (S.filter fun w => D.arc v w = true).card + 1 ≤ (L v).card)
    (hKS : K ⊆ S) (hKabs : ∀ u ∈ S.filter (fun v => a ∈ L v), u ∉ K → ∃ v ∈ K, D.arc u v = true) :
    ∀ v ∈ S \ K,
      ((S \ K).filter fun w => D.arc v w = true).card + 1 ≤ ((L v).erase a).card := by
  intro v hv
  have hvS : v ∈ S := (Finset.mem_sdiff.1 hv).left
  have hvK : v ∉ K := (Finset.mem_sdiff.1 hv).right
  have hsub : ((S \ K).filter fun w => D.arc v w = true) ⊆
      (S.filter fun w => D.arc v w = true) :=
    Finset.filter_subset_filter _ Finset.sdiff_subset
  by_cases hav : a ∈ L v
  · obtain ⟨w, hwK, hvw⟩ := hKabs v (Finset.mem_filter.2 ⟨hvS, hav⟩) hvK
    have hw1 : w ∈ S.filter fun w => D.arc v w = true :=
      Finset.mem_filter.2 ⟨hKS hwK, hvw⟩
    have hw2 : w ∉ (S \ K).filter fun w => D.arc v w = true := fun h =>
      (Finset.mem_sdiff.1 (Finset.mem_filter.1 h).left).right hwK
    have hL_v := hL v hvS
    finset_card
  · rw [Finset.erase_eq_of_notMem hav]
    exact (Nat.add_le_add_right (Finset.card_le_card hsub) 1).trans (hL v hvS)

/-- Bondy–Boppana–Siegel kernel-perfect list-coloring lemma (`[Galvin1995]`): every
kernel-perfect orientation `D` of `G` witnesses `(D.arcOutdeg + 1)`-choosability. -/
theorem isSizeChoosable_of_isKernelPerfect {V : Type u} [Fintype V]
    {G : SimpleGraph V} (D : GraphOrientation G) (hkp : D.IsKernelPerfect) :
    IsSizeChoosable G fun v => D.arcOutdeg v + 1 := by
  classical
  have hmain : ∀ n : ℕ, ∀ S : Finset V, S.card = n → ∀ L : V → Finset ℕ,
      (∀ v ∈ S, (S.filter fun w => D.arc v w = true).card + 1 ≤ (L v).card) →
      ∃ c : V → ℕ, (∀ v ∈ S, c v ∈ L v) ∧ ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hScard L hL
      rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
      · exact ⟨fun _ => 0, fun _ h => False.elim (Finset.notMem_empty _ h),
          fun _ h => False.elim (Finset.notMem_empty _ h)⟩
      · obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < (L v₀).card by
          have := hL v₀ hv₀
          omega)
        let Sa : Finset V := S.filter fun v => a ∈ L v
        have hv₀Sa : v₀ ∈ Sa := Finset.mem_filter.2 ⟨hv₀, ha⟩
        obtain ⟨K, hKSa, hKind, hKabs⟩ := hkp Sa
        have hKS : K ⊆ S := hKSa.trans (Finset.filter_subset _ S)
        have hKne : K.Nonempty := by
          by_cases hv₀K : v₀ ∈ K
          · exact ⟨v₀, hv₀K⟩
          · obtain ⟨w, hwK, _⟩ := hKabs v₀ hv₀Sa hv₀K
            exact ⟨w, hwK⟩
        have hlt : (S \ K).card < n := by
          rw [← hScard]
          finset_card
        obtain ⟨c', hc'mem, hc'adj⟩ := ih (S \ K).card hlt (S \ K) rfl (fun v => (L v).erase a)
          (kernelPerfect_sdiff_list_bound hL hKS hKabs)
        let c : V → ℕ := fun v => if v ∈ K then a else c' v
        refine ⟨c, fun v hv => ?_, fun u hu v hv huv => ?_⟩
        · dsimp only [c]
          split_ifs with hvK
          · exact (Finset.mem_filter.1 (hKSa hvK)).right
          · exact Finset.mem_of_mem_erase (hc'mem v (Finset.mem_sdiff.2 ⟨hv, hvK⟩))
        · dsimp only [c]
          by_cases huK : u ∈ K <;> by_cases hvK : v ∈ K <;> simp only [huK, hvK, ↓reduceIte]
          · rcases (D.adj_iff_arc u v).1 huv with h | h
            · rw [hKind u huK v hvK] at h
              exact False.elim (Bool.false_ne_true h)
            · rw [hKind v hvK u huK] at h
              exact False.elim (Bool.false_ne_true h)
          · intro hEq
            exact (Finset.mem_erase.1 (hc'mem v (Finset.mem_sdiff.2 ⟨hv, hvK⟩))).left hEq.symm
          · intro hEq
            exact (Finset.mem_erase.1 (hc'mem u (Finset.mem_sdiff.2 ⟨hu, huK⟩))).left hEq
          · exact hc'adj u (Finset.mem_sdiff.2 ⟨hu, huK⟩) v (Finset.mem_sdiff.2 ⟨hv, hvK⟩) huv
  intro L hL
  obtain ⟨c, hcmem, hcadj⟩ := hmain (Finset.univ : Finset V).card Finset.univ rfl L fun v _ => hL v
  exact ⟨c, fun v => hcmem v (Finset.mem_univ v),
    fun u v huv => hcadj u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩

/-- Maximum degree of a finite bipartite edge set `E : Finset (A × B)`. -/
@[expose] def bipMaxDegree {A B : Type u} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (E : Finset (A × B)) : ℕ :=
  max ((Finset.univ : Finset A).sup fun a => (E.filter fun e => e.fst = a).card)
      ((Finset.univ : Finset B).sup fun b => (E.filter fun e => e.snd = b).card)

private lemma exists_missing_color_of_insert_sup_le {α β : Type*} [Fintype β]
    [DecidableEq α] [DecidableEq β] {E : Finset α} {e₀ : α} (he₀ : e₀ ∉ E)
    (col : α → ℕ) (f : α → β) {Δ : ℕ}
    (hsup : ((Finset.univ : Finset β).sup fun y =>
      ((insert e₀ E).filter fun e => f e = y).card) ≤ Δ) :
    ∃ c < Δ, ∀ e ∈ E, f e = f e₀ → col e ≠ c := by
  have hle : ((insert e₀ E).filter fun e => f e = f e₀).card ≤ Δ :=
    Finset.sup_le_iff.1 hsup (f e₀) (Finset.mem_univ (f e₀))
  rw [Finset.filter_insert, ite_eq_left rfl,
    Finset.card_insert_of_notMem (fun h => he₀ (Finset.mem_filter.1 h).left)] at hle
  have hcard : ((E.filter fun e => f e = f e₀).image col).card < (Finset.range Δ).card := by
    rw [Finset.card_range]
    exact Finset.card_image_le.trans_lt (by omega)
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (show 0 <
      (Finset.range Δ \ (E.filter fun e => f e = f e₀).image col).card by
    have := Finset.le_card_sdiff ((E.filter fun e => f e = f e₀).image col) (Finset.range Δ)
    omega)
  exact ⟨c, Finset.mem_range.1 (Finset.mem_sdiff.1 hc).left, fun e he hfx hEq =>
    (Finset.mem_sdiff.1 hc).right (Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨he, hfx⟩, hEq⟩)⟩

private lemma bipEdgeColoring_insert {A B : Type u} [DecidableEq A] [DecidableEq B]
    {E : Finset (A × B)} {a₀ : A} {b₀ : B} (he₀ : (a₀, b₀) ∉ E) {Δ : ℕ}
    {col : A × B → ℕ} (hcol_lt : ∀ e ∈ E, col e < Δ)
    (hcol_prop : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂)
    {c : ℕ} (hc_lt : c < Δ)
    (hcA : ∀ e ∈ E, e.fst = a₀ → col e ≠ c) (hcB : ∀ e ∈ E, e.snd = b₀ → col e ≠ c) :
    ∃ col' : A × B → ℕ, (∀ e ∈ insert (a₀, b₀) E, col' e < Δ) ∧
      ∀ e₁ ∈ insert (a₀, b₀) E, ∀ e₂ ∈ insert (a₀, b₀) E, e₁ ≠ e₂ →
        (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col' e₁ ≠ col' e₂ := by
  refine ⟨fun e => if e = (a₀, b₀) then c else col e, fun e he => ?_,
    fun e₁ he₁ e₂ he₂ hne hsh => ?_⟩
  · rcases Finset.mem_insert.1 he with rfl | heE
    · simp [hc_lt]
    · have hne : e ≠ (a₀, b₀) := fun h => he₀ (h ▸ heE)
      simp [hne, hcol_lt e heE]
  · rcases Finset.mem_insert.1 he₁ with rfl | he₁E <;>
      rcases Finset.mem_insert.1 he₂ with rfl | he₂E
    · exact False.elim (hne rfl)
    · have hne2 : e₂ ≠ (a₀, b₀) := fun h => he₀ (h ▸ he₂E)
      simp only [↓reduceIte, hne2]
      exact hsh.elim (fun hf => (hcA e₂ he₂E hf.symm).symm) (fun hs => (hcB e₂ he₂E hs.symm).symm)
    · have hne1 : e₁ ≠ (a₀, b₀) := fun h => he₀ (h ▸ he₁E)
      simp only [↓reduceIte, hne1]
      exact hsh.elim (fun hf => hcA e₁ he₁E hf) (fun hs => hcB e₁ he₁E hs)
    · have hne1 : e₁ ≠ (a₀, b₀) := fun h => he₀ (h ▸ he₁E)
      have hne2 : e₂ ≠ (a₀, b₀) := fun h => he₀ (h ▸ he₂E)
      simp only [hne1, hne2, ↓reduceIte]
      exact hcol_prop e₁ he₁E e₂ he₂E hne hsh

private lemma option_choose_eq_some_iff {X Y : Type*} (R : X → Y → Prop)
    [DecidablePred fun x => ∃ y, R x y]
    (huniq : ∀ x y₁ y₂, R x y₁ → R x y₂ → y₁ = y₂) (x : X) (y : Y) :
    (if h : ∃ y', R x y' then some h.choose else none) = some y ↔ R x y := by
  constructor
  · intro h
    split_ifs at h with hex
    cases h
    exact hex.choose_spec
  · intro hxy
    have hex : ∃ y', R x y' := ⟨y, hxy⟩
    rw [dite_eq_left hex]
    exact congrArg some (huniq x hex.choose y hex.choose_spec hxy)

private lemma kempe_chain_equiv {A B : Type u}
    {E : Finset (A × B)} {a₀ : A} {b₀ : B} {col : A × B → ℕ} {cA cB : ℕ}
    (hcA_miss : ∀ e ∈ E, e.fst = a₀ → col e ≠ cA)
    (hcB_miss : ∀ e ∈ E, e.snd = b₀ → col e ≠ cB)
    (hcol_prop : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂)
    {nextB : A → Option B} {nextA : B → Option A}
    (hnextB_iff : ∀ a b, nextB a = some b ↔ (a, b) ∈ E ∧ col (a, b) = cB)
    (hnextA_iff : ∀ b a, nextA b = some a ↔ (a, b) ∈ E ∧ col (a, b) = cA) :
    let seqA : ℕ → Option A := fun k =>
      Nat.rec (some a₀) (fun _ prev => (prev.bind nextB).bind nextA) k
    let seqB : ℕ → Option B := fun k => (seqA k).bind nextB
    (∀ k : ℕ, seqB k ≠ some b₀) ∧
      ∀ a b, (a, b) ∈ E → (col (a, b) = cA ∨ col (a, b) = cB) →
        ((∃ k, seqA k = some a) ↔ (∃ k, seqB k = some b)) := by
  intro seqA seqB
  have hinjA {a₁ a₂ : A} {b : B} (h1 : (a₁, b) ∈ E) (h2 : (a₂, b) ∈ E)
      (hc : col (a₁, b) = col (a₂, b)) : a₁ = a₂ := by
    by_contra hne
    exact hcol_prop (a₁, b) h1 (a₂, b) h2 (fun h => hne (congrArg Prod.fst h)) (Or.inr rfl) hc
  have hinjB {a : A} {b₁ b₂ : B} (h1 : (a, b₁) ∈ E) (h2 : (a, b₂) ∈ E)
      (hc : col (a, b₁) = col (a, b₂)) : b₁ = b₂ := by
    by_contra hne
    exact hcol_prop (a, b₁) h1 (a, b₂) h2 (fun h => hne (congrArg Prod.snd h)) (Or.inl rfl) hc
  refine ⟨fun k hEq => ?_, fun a b hab hcol => ?_⟩
  · cases hA : seqA k with
    | none => simp [seqB, hA] at hEq
    | some a =>
      simp only [seqB, hA, Option.bind_some] at hEq
      have ⟨hab, hcol⟩ := (hnextB_iff a b₀).1 hEq
      exact hcB_miss (a, b₀) hab rfl hcol
  · rcases hcol with hc1 | hc2
    · have hA_eq : nextA b = some a := (hnextA_iff b a).2 ⟨hab, hc1⟩
      constructor
      · rintro ⟨k, hk⟩
        rcases k with _ | k
        · exact False.elim (hcA_miss (a, b) hab (Option.some.inj hk).symm hc1)
        · change (seqB k).bind nextA = some a at hk
          cases hB : seqB k with
          | none => simp [hB] at hk
          | some b' =>
            rw [hB, Option.bind_some] at hk
            have ⟨hE1, h1⟩ := (hnextA_iff b' a).1 hk
            exact ⟨k, hB.trans (congrArg some (hinjB hE1 hab (h1.trans hc1.symm)))⟩
      · rintro ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        change (seqB k).bind nextA = some a
        rw [hk, Option.bind_some, hA_eq]
    · have hB_eq : nextB a = some b := (hnextB_iff a b).2 ⟨hab, hc2⟩
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k, by simp [seqB, hk, hB_eq]⟩
      · rintro ⟨k, hk⟩
        cases hA : seqA k with
        | none => simp [seqB, hA] at hk
        | some a' =>
          simp only [seqB, hA, Option.bind_some] at hk
          have ⟨hE1, h1⟩ := (hnextB_iff a' b).1 hk
          exact ⟨k, hA.trans (congrArg some (hinjA hE1 hab (h1.trans hc2.symm)))⟩

private def swapColor (cA cB c : ℕ) : ℕ :=
  if c = cA then cB else if c = cB then cA else c

private lemma swapColor_injective {cA cB : ℕ} (hceq : cA ≠ cB) :
    Function.Injective (swapColor cA cB) :=
  (show Function.Involutive (swapColor cA cB) from fun x => by
    dsimp only [swapColor]
    by_cases h1 : x = cA
    · subst h1
      simp [Ne.symm hceq]
    · by_cases h2 : x = cB
      · subst h2
        simp
      · simp [h1, h2]).injective

private lemma kempe_swap_coloring_valid {A B : Type u}
    {E : Finset (A × B)} {Δ cA cB : ℕ} {col : A × B → ℕ}
    (hceq : cA ≠ cB) (hcA_lt : cA < Δ) (hcB_lt : cB < Δ)
    (hcol_lt : ∀ e ∈ E, col e < Δ)
    (hcol_prop : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂)
    {inKA : A → Prop} {inKB : B → Prop}
    (hKA_iff_KB : ∀ a b, (a, b) ∈ E → (col (a, b) = cA ∨ col (a, b) = cB) → (inKA a ↔ inKB b)) :
    let col1 : A × B → ℕ := fun e =>
      @ite ℕ (inKA e.fst) (Classical.propDecidable _) (swapColor cA cB (col e)) (col e)
    (∀ e ∈ E, col1 e < Δ) ∧
      ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col1 e₁ ≠ col1 e₂ := by
  intro col1
  have hswap_inj := swapColor_injective hceq
  have hpos : ∀ e, inKA e.fst → col1 e = swapColor cA cB (col e) := fun e h => by simp [col1, h]
  have hneg : ∀ e, ¬ inKA e.fst → col1 e = col e := fun e h => by simp [col1, h]
  have heq_of_ne : ∀ e, col e ≠ cA → col e ≠ cB → col1 e = col e := fun e h1 h2 => by
    rcases Classical.em (inKA e.fst) with hK | hK
    · rw [hpos e hK]
      simp [swapColor, h1, h2]
    · rw [hneg e hK]
  have hmem : ∀ e, (col e = cA ∨ col e = cB) → (col1 e = cA ∨ col1 e = cB) := fun e h => by
    rcases Classical.em (inKA e.fst) with hK | hK
    · rw [hpos e hK]
      rcases h with h | h <;> simp [swapColor, h, Ne.symm hceq]
    · rw [hneg e hK]
      exact h
  refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne hsh => ?_⟩
  · rcases Classical.em (inKA e.fst) with hK | hK
    · rw [hpos e hK]
      dsimp only [swapColor]
      split_ifs
      · exact hcB_lt
      · exact hcA_lt
      · exact hcol_lt e he
    · rw [hneg e hK]
      exact hcol_lt e he
  · have hne_old : col e₁ ≠ col e₂ := hcol_prop e₁ he₁ e₂ he₂ hne hsh
    rcases hsh with hfst | hsnd
    · rcases Classical.em (inKA e₁.fst) with hK | hK
      · rw [hpos e₁ hK, hpos e₂ (hfst ▸ hK)]
        exact hswap_inj.ne hne_old
      · rw [hneg e₁ hK, hneg e₂ (hfst ▸ hK)]
        exact hne_old
    · by_cases h1 : col e₁ = cA ∨ col e₁ = cB <;> by_cases h2 : col e₂ = cA ∨ col e₂ = cB
      · have hequiv : inKA e₁.fst ↔ inKA e₂.fst := by
          rw [hKA_iff_KB e₁.fst e₁.snd he₁ h1, hsnd, ← hKA_iff_KB e₂.fst e₂.snd he₂ h2]
        rcases Classical.em (inKA e₁.fst) with hK | hK
        · rw [hpos e₁ hK, hpos e₂ (hequiv.1 hK)]
          exact hswap_inj.ne hne_old
        · rw [hneg e₁ hK, hneg e₂ (mt hequiv.2 hK)]
          exact hne_old
      · push Not at h2
        rw [heq_of_ne e₂ h2.left h2.right]
        rcases hmem e₁ h1 with h | h <;> rw [h]
        · exact Ne.symm h2.left
        · exact Ne.symm h2.right
      · push Not at h1
        rw [heq_of_ne e₁ h1.left h1.right]
        rcases hmem e₂ h2 with h | h <;> rw [h]
        · exact h1.left
        · exact h1.right
      · push Not at h1 h2
        rw [heq_of_ne e₁ h1.left h1.right, heq_of_ne e₂ h2.left h2.right]
        exact hne_old

private lemma konig_insert_kempe_step {A B : Type u} [DecidableEq A] [DecidableEq B]
    {E : Finset (A × B)} {a₀ : A} {b₀ : B} (he₀ : (a₀, b₀) ∉ E) {Δ cA cB : ℕ}
    (hceq : cA ≠ cB) (hcA_lt : cA < Δ) (hcB_lt : cB < Δ)
    {col : A × B → ℕ} (hcol_lt : ∀ e ∈ E, col e < Δ)
    (hcol_prop : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂)
    (hcA_miss : ∀ e ∈ E, e.fst = a₀ → col e ≠ cA)
    (hcB_miss : ∀ e ∈ E, e.snd = b₀ → col e ≠ cB) :
    ∃ col' : A × B → ℕ, (∀ e ∈ insert (a₀, b₀) E, col' e < Δ) ∧
      ∀ e₁ ∈ insert (a₀, b₀) E, ∀ e₂ ∈ insert (a₀, b₀) E, e₁ ≠ e₂ →
        (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col' e₁ ≠ col' e₂ := by
  classical
  let nextB : A → Option B := fun a =>
    if h : ∃ b : B, (a, b) ∈ E ∧ col (a, b) = cB then some h.choose else none
  let nextA : B → Option A := fun b =>
    if h : ∃ a : A, (a, b) ∈ E ∧ col (a, b) = cA then some h.choose else none
  have hnextB_iff (a : A) (b : B) : nextB a = some b ↔ (a, b) ∈ E ∧ col (a, b) = cB :=
    option_choose_eq_some_iff (fun a b => (a, b) ∈ E ∧ col (a, b) = cB)
      (fun a b₁ b₂ h1 h2 => by
        by_contra hne
        exact hcol_prop (a, b₁) h1.left (a, b₂) h2.left
          (fun h => hne (congrArg Prod.snd h)) (Or.inl rfl) (h1.right.trans h2.right.symm)) a b
  have hnextA_iff (b : B) (a : A) : nextA b = some a ↔ (a, b) ∈ E ∧ col (a, b) = cA :=
    option_choose_eq_some_iff (fun b a => (a, b) ∈ E ∧ col (a, b) = cA)
      (fun b a₁ a₂ h1 h2 => by
        by_contra hne
        exact hcol_prop (a₁, b) h1.left (a₂, b) h2.left
          (fun h => hne (congrArg Prod.fst h)) (Or.inr rfl) (h1.right.trans h2.right.symm)) b a
  have ⟨hseqB_ne_b₀, hKA_iff_KB⟩ :=
    kempe_chain_equiv hcA_miss hcB_miss hcol_prop hnextB_iff hnextA_iff
  let seqA : ℕ → Option A := fun k =>
    Nat.rec (some a₀) (fun _ prev => (prev.bind nextB).bind nextA) k
  let col1 : A × B → ℕ := fun e =>
    @ite ℕ (∃ k : ℕ, seqA k = some e.fst) (Classical.propDecidable _)
      (swapColor cA cB (col e)) (col e)
  have ⟨hcol1_lt, hcol1_prop⟩ :=
    kempe_swap_coloring_valid hceq hcA_lt hcB_lt hcol_lt hcol_prop hKA_iff_KB
  have hcol1_missA : ∀ e ∈ E, e.fst = a₀ → col1 e ≠ cB := fun e he hfst => by
    have hK : ∃ k : ℕ, seqA k = some e.fst := ⟨0, congrArg some hfst.symm⟩
    have hpos : col1 e = swapColor cA cB (col e) := by simp [col1, hK]
    rw [hpos]
    dsimp only [swapColor]
    by_cases h : col e = cB
    · simp [h, Ne.symm hceq, hceq]
    · simp [hcA_miss e he hfst, h]
  have hcol1_missB : ∀ e ∈ E, e.snd = b₀ → col1 e ≠ cB := fun e he hsnd => by
    rcases Classical.em (∃ k : ℕ, seqA k = some e.fst) with hK | hK
    · have hpos : col1 e = swapColor cA cB (col e) := by simp [col1, hK]
      rw [hpos]
      dsimp only [swapColor]
      by_cases hc1 : col e = cA
      · obtain ⟨k, hk⟩ := (hKA_iff_KB e.fst e.snd he (Or.inl hc1)).1 hK
        exact False.elim (hseqB_ne_b₀ k (hsnd ▸ hk))
      · simp [hc1, hcB_miss e he hsnd]
    · have hneg : col1 e = col e := by simp [col1, hK]
      rw [hneg]
      exact hcB_miss e he hsnd
  exact bipEdgeColoring_insert he₀ hcol1_lt hcol1_prop hcB_lt hcol1_missA hcol1_missB

/-- Kőnig's line-coloring theorem (`[Konig1916]`) on a finite bipartite edge set `E`. -/
theorem konig_bipartite_edgeColoring {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (E : Finset (A × B)) :
    ∃ col : A × B → ℕ, (∀ e ∈ E, col e < bipMaxDegree E) ∧
      ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂ := by
  have hmain : ∀ E : Finset (A × B), ∀ Δ : ℕ, bipMaxDegree E ≤ Δ →
      ∃ col : A × B → ℕ, (∀ e ∈ E, col e < Δ) ∧
        ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂ := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      intro Δ _
      exact ⟨fun _ => 0, fun _ h => False.elim (Finset.notMem_empty _ h),
        fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    | insert e₀ E he₀ ih =>
      intro Δ hΔ
      rcases e₀ with ⟨a₀, b₀⟩
      have hΔ_E : bipMaxDegree E ≤ Δ := le_trans
        (max_le_max (Finset.sup_mono_fun fun _ _ => Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.subset_insert _ _)))
          (Finset.sup_mono_fun fun _ _ => Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.subset_insert _ _)))) hΔ
      obtain ⟨col, hcol_lt, hcol_prop⟩ := ih Δ hΔ_E
      obtain ⟨cA, hcA_lt, hcA_miss⟩ :=
        exists_missing_color_of_insert_sup_le he₀ col Prod.fst ((le_max_left _ _).trans hΔ)
      obtain ⟨cB, hcB_lt, hcB_miss⟩ :=
        exists_missing_color_of_insert_sup_le he₀ col Prod.snd ((le_max_right _ _).trans hΔ)
      by_cases hceq : cA = cB
      · subst hceq
        exact bipEdgeColoring_insert he₀ hcol_lt hcol_prop hcA_lt hcA_miss hcB_miss
      · exact konig_insert_kempe_step he₀ hceq hcA_lt hcB_lt hcol_lt hcol_prop hcA_miss hcB_miss
  exact hmain E (bipMaxDegree E) le_rfl

private lemma mem_filterMap_find_finRange_iff {m : ℕ} (cs : List ℕ)
    (P : Fin m → Prop) (f : Fin m → ℕ) (pred : Fin m → ℕ → Bool)
    (hpred : ∀ y c, pred y c = true ↔ P y ∧ f y = c)
    (hf_mem : ∀ x, P x → f x ∈ cs)
    (hf_inj : ∀ x₁ x₂, P x₁ → P x₂ → f x₁ = f x₂ → x₁ = x₂) (x : Fin m) :
    x ∈ (cs.filterMap fun c => (List.finRange m).find? fun y => pred y c) ↔ P x := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨c, -, hfind⟩
    have h := List.find?_some hfind
    exact ((hpred x c).1 h).left
  · intro hx
    refine ⟨f x, hf_mem x hx, ?_⟩
    have hsome : ((List.finRange m).find? fun y => pred y (f x)).isSome :=
      List.find?_isSome.2 ⟨x, List.mem_finRange x, (hpred x (f x)).2 ⟨hx, rfl⟩⟩
    obtain ⟨y, hyfind⟩ := Option.isSome_iff_exists.1 hsome
    have hyb := List.find?_some hyfind
    have ⟨hyP, hyf⟩ := (hpred y (f x)).1 hyb
    rwa [hf_inj y x hyP hx hyf] at hyfind

private lemma rel_of_idxOf_lt_filterMap_find {m : ℕ} {cs : List ℕ} {R : ℕ → ℕ → Prop}
    (hpw : cs.Pairwise R) (f : Fin m → ℕ) (pred : Fin m → ℕ → Bool)
    (hpred : ∀ y c, pred y c = true → f y = c) {x₁ x₂ : Fin m}
    (hx₁ : x₁ ∈ cs.filterMap fun c => (List.finRange m).find? fun y => pred y c)
    (hx₂ : x₂ ∈ cs.filterMap fun c => (List.finRange m).find? fun y => pred y c)
    (hlt : (cs.filterMap fun c => (List.finRange m).find? fun y => pred y c).idxOf x₁ <
      (cs.filterMap fun c => (List.finRange m).find? fun y => pred y c).idxOf x₂) :
    R (f x₁) (f x₂) := by
  have hpw_fm : ∀ {l : List ℕ}, l.Pairwise R →
      (l.filterMap fun c => (List.finRange m).find? fun y => pred y c).Pairwise
        fun a b => R (f a) (f b) := by
    intro l hl
    induction l with
    | nil => exact List.Pairwise.nil
    | cons c cs' ih =>
      rw [List.pairwise_cons] at hl
      rw [List.filterMap_cons]
      cases hf : (List.finRange m).find? fun y => pred y c with
      | none => exact ih hl.right
      | some a =>
        refine List.pairwise_cons.2 ⟨fun b hb => ?_, ih hl.right⟩
        obtain ⟨c', hc', hfb⟩ := List.mem_filterMap.1 hb
        have hfa := List.find?_some hf
        have hfb' := List.find?_some hfb
        rw [hpred a c hfa, hpred b c' hfb']
        exact hl.left c' hc'
  have h1 := List.pairwise_iff_getElem.1 (hpw_fm hpw) _ _
    (List.idxOf_lt_length_of_mem hx₁) (List.idxOf_lt_length_of_mem hx₂) hlt
  simpa only [List.getElem_idxOf] using h1

private def bipLineGraph {A B : Type u} (E : Finset (A × B)) : SimpleGraph {e // e ∈ E} where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ (e₁.val.fst = e₂.val.fst ∨ e₁.val.snd = e₂.val.snd)
  symm := ⟨fun _ _ h => ⟨h.left.symm, h.right.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.left rfl⟩

private def galvinOrientation {A B : Type u} [DecidableEq A] [DecidableEq B]
    (E : Finset (A × B)) (col : A × B → ℕ)
    (hcol_prop : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂) :
    GraphOrientation (bipLineGraph E) where
  arc e₁ e₂ := decide (e₁ ≠ e₂ ∧
    ((e₁.val.fst = e₂.val.fst ∧ col e₁.val < col e₂.val) ∨
     (e₁.val.snd = e₂.val.snd ∧ col e₂.val < col e₁.val)))
  arc_irrefl _ := by simp
  arc_antisymm e₁ e₂ h := by
    have h' := of_decide_eq_true h
    simp only [decide_eq_false_iff_not, not_and]
    intro _ hcases
    rcases h'.right with ⟨hf1, hlt1⟩ | ⟨hs1, hlt1⟩ <;>
      rcases hcases with ⟨hf2, hlt2⟩ | ⟨hs2, hlt2⟩
    · omega
    · exact h'.left (Subtype.ext (Prod.ext hf1 hs2.symm))
    · exact h'.left (Subtype.ext (Prod.ext hf2.symm hs1))
    · omega
  adj_iff_arc e₁ e₂ := by
    simp only [decide_eq_true_eq, bipLineGraph]
    constructor
    · rintro ⟨hne, hsh⟩
      have hne_val : e₁.val ≠ e₂.val := fun h => hne (Subtype.ext h)
      have hcne : col e₁.val ≠ col e₂.val :=
        hcol_prop e₁.val e₁.property e₂.val e₂.property hne_val hsh
      rcases hsh with hfst | hsnd
      · rcases lt_or_gt_of_ne hcne with hlt | hgt
        · exact Or.inl ⟨hne, Or.inl ⟨hfst, hlt⟩⟩
        · exact Or.inr ⟨hne.symm, Or.inl ⟨hfst.symm, hgt⟩⟩
      · rcases lt_or_gt_of_ne hcne with hlt | hgt
        · exact Or.inr ⟨hne.symm, Or.inr ⟨hsnd.symm, hlt⟩⟩
        · exact Or.inl ⟨hne, Or.inr ⟨hsnd, hgt⟩⟩
    · rintro (⟨hne, ⟨hf, _⟩ | ⟨hs, _⟩⟩ | ⟨hne, ⟨hf, _⟩ | ⟨hs, _⟩⟩)
      · exact ⟨hne, Or.inl hf⟩
      · exact ⟨hne, Or.inr hs⟩
      · exact ⟨hne.symm, Or.inl hf.symm⟩
      · exact ⟨hne.symm, Or.inr hs.symm⟩

private lemma galvin_partner_edge_rel {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {E : Finset (A × B)} {S : Finset {e // e ∈ E}}
    {eA : A ≃ Fin (Fintype.card A)} {eB : B ≃ Fin (Fintype.card B)}
    {μ : Cslib.Algorithms.Lean.StableMatching.PartialMatching (Fintype.card A) (Fintype.card B)}
    {m : ℕ} {cs : List ℕ} {R : ℕ → ℕ → Prop} (hpw : cs.Pairwise R)
    (f : Fin m → ℕ) (pred : Fin m → ℕ → Bool) (hpred : ∀ y c, pred y c = true → f y = c)
    {x₁ x₂ : Fin m} {pref : List (Fin m)}
    (hpref : pref = cs.filterMap fun c => (List.finRange m).find? fun y => pred y c)
    (hx₁ : x₁ ∈ pref) (hx₂ : x₂ ∈ pref) (hlt : pref.idxOf x₁ < pref.idxOf x₂)
    {p : Fin (Fintype.card A)} {r : Fin (Fintype.card B)}
    (hmem : (eA.symm p, eB.symm r) ∈ S.image Subtype.val) (hμ : μ p = some r) :
    ∃ e' ∈ S.filter (fun e => μ (eA e.val.fst) = some (eB e.val.snd)),
      e'.val = (eA.symm p, eB.symm r) ∧ R (f x₁) (f x₂) := by
  obtain ⟨e', he'S, he'val⟩ := Finset.mem_image.1 hmem
  rw [hpref] at hx₁ hx₂ hlt
  exact ⟨e', Finset.mem_filter.2 ⟨he'S, by
    simpa [congrArg Prod.fst he'val, congrArg Prod.snd he'val] using hμ⟩, he'val,
    rel_of_idxOf_lt_filterMap_find hpw f pred hpred hx₁ hx₂ hlt⟩

private lemma galvinOrientation_kernel_absorb {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {E : Finset (A × B)} {Δ : ℕ} {col : A × B → ℕ}
    {hcol_prop : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂}
    {S : Finset {e // e ∈ E}} (eA : A ≃ Fin (Fintype.card A)) (eB : B ≃ Fin (Fintype.card B))
    {I : Cslib.Algorithms.Lean.StableMatching.IncompleteInstance
      (Fintype.card A) (Fintype.card B)}
    (hI_prop : I.propPref = fun p => (List.range Δ).reverse.filterMap fun c =>
      (List.finRange (Fintype.card B)).find? fun r =>
        decide ((eA.symm p, eB.symm r) ∈ S.image Subtype.val ∧
          col (eA.symm p, eB.symm r) = c))
    (hI_recv : I.recvPref = fun r => (List.range Δ).filterMap fun c =>
      (List.finRange (Fintype.card A)).find? fun p =>
        decide ((eA.symm p, eB.symm r) ∈ S.image Subtype.val ∧
          col (eA.symm p, eB.symm r) = c))
    (hmem_propPref : ∀ p r, r ∈ I.propPref p ↔ (eA.symm p, eB.symm r) ∈ S.image Subtype.val)
    (hmem_recvPref : ∀ r p, p ∈ I.recvPref r ↔ (eA.symm p, eB.symm r) ∈ S.image Subtype.val)
    {μ : Cslib.Algorithms.Lean.StableMatching.PartialMatching (Fintype.card A) (Fintype.card B)}
    (hIR : I.IsIndividuallyRational μ) (hNoBlock : ∀ p r, ¬ I.IsBlockingPair μ p r) :
    ∀ e ∈ S, e ∉ S.filter (fun e => μ (eA e.val.fst) = some (eB e.val.snd)) →
      ∃ e' ∈ S.filter (fun e => μ (eA e.val.fst) = some (eB e.val.snd)),
        (galvinOrientation E col hcol_prop).arc e e' = true := by
  intro e heS heK
  let p : Fin (Fintype.card A) := eA e.val.fst
  let r : Fin (Fintype.card B) := eB e.val.snd
  have hμne : μ p ≠ some r := fun h => heK (Finset.mem_filter.2 ⟨heS, h⟩)
  have heES : (eA.symm p, eB.symm r) ∈ S.image Subtype.val := by
    simpa only [p, r, Equiv.symm_apply_apply, Prod.mk.eta] using
      Finset.mem_image_of_mem Subtype.val heS
  have hrP : r ∈ I.propPref p := (hmem_propPref p r).2 heES
  have hpR : p ∈ I.recvPref r := (hmem_recvPref r p).2 heES
  have hnb := hNoBlock p r
  simp only [Cslib.Algorithms.Lean.StableMatching.IncompleteInstance.IsBlockingPair,
    not_and_or, not_lt] at hnb
  rcases hnb with hple | hrle
  · cases hμp : μ p with
    | none =>
      rw [hμp] at hple
      exact absurd ((I.propRank_some_lt_none_iff p r).2 hrP) (not_lt_of_ge hple)
    | some r' =>
      have hr'P : r' ∈ I.propPref p := (hIR p r' hμp).left
      rw [hμp] at hple
      have hlt_rk : (I.propPref p).idxOf r' < (I.propPref p).idxOf r :=
        lt_of_le_of_ne hple fun heq => hμne
          (hμp.trans (congrArg some (Option.some_injective _ (I.eq_of_propRank_eq hrP heq.symm))))
      exact (galvin_partner_edge_rel (List.pairwise_reverse.2 List.pairwise_lt_range)
        (fun r => col (eA.symm p, eB.symm r)) _ (fun _ _ h => (of_decide_eq_true h).right)
        (congrFun hI_prop p) hr'P hrP hlt_rk ((hmem_propPref p r').1 hr'P) hμp).imp
        fun e' ⟨he'K, he'val, hclt⟩ =>
          have hclt' : col e.val < col e'.val := by simpa [p, r, he'val] using hclt
          ⟨he'K, decide_eq_true
            ⟨fun h => Nat.ne_of_lt hclt' (congrArg (fun x : {e // e ∈ E} => col x.val) h),
              Or.inl ⟨by simp [p, congrArg Prod.fst he'val], hclt'⟩⟩⟩
  · cases hμr : μ.symm r with
    | none =>
      rw [hμr] at hrle
      exact absurd ((I.recvRank_some_lt_none_iff r p).2 hpR) (not_lt_of_ge hrle)
    | some p' =>
      have hμp' : μ p' = some r := μ.eq_some_iff.1 hμr
      have hp'R : p' ∈ I.recvPref r := (hIR p' r hμp').right
      rw [hμr] at hrle
      have hlt_rk : (I.recvPref r).idxOf p' < (I.recvPref r).idxOf p :=
        lt_of_le_of_ne hrle fun heq => hμne
          ((Option.some_injective _ (I.eq_of_recvRank_eq hpR heq.symm)) ▸ hμp')
      exact (galvin_partner_edge_rel List.pairwise_lt_range
        (fun p => col (eA.symm p, eB.symm r)) _ (fun _ _ h => (of_decide_eq_true h).right)
        (congrFun hI_recv r) hp'R hpR hlt_rk ((hmem_recvPref r p').1 hp'R) hμp').imp
        fun e' ⟨he'K, he'val, hclt⟩ =>
          have hclt' : col e'.val < col e.val := by simpa [p, r, he'val] using hclt
          ⟨he'K, decide_eq_true
            ⟨fun h => Nat.ne_of_lt hclt' (congrArg (fun x : {e // e ∈ E} => col x.val) h.symm),
              Or.inr ⟨by simp [r, congrArg Prod.snd he'val], hclt'⟩⟩⟩

private lemma galvinOrientation_isKernelPerfect {A B : Type u} [Finite A] [Finite B]
    [DecidableEq A] [DecidableEq B] {E : Finset (A × B)} {Δ : ℕ} {col : A × B → ℕ}
    (hcol_lt : ∀ e ∈ E, col e < Δ)
    (hcol_prop : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂) :
    (galvinOrientation E col hcol_prop).IsKernelPerfect := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  intro S
  let ES : Finset (A × B) := S.image Subtype.val
  have hES_sub : ES ⊆ E := by
    intro x hx
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
    exact e.property
  let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let eB : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let I : Cslib.Algorithms.Lean.StableMatching.IncompleteInstance
      (Fintype.card A) (Fintype.card B) :=
    { propPref := fun p => (List.range Δ).reverse.filterMap fun c =>
        (List.finRange (Fintype.card B)).find? fun r =>
          decide ((eA.symm p, eB.symm r) ∈ ES ∧ col (eA.symm p, eB.symm r) = c)
      recvPref := fun r => (List.range Δ).filterMap fun c =>
        (List.finRange (Fintype.card A)).find? fun p =>
          decide ((eA.symm p, eB.symm r) ∈ ES ∧ col (eA.symm p, eB.symm r) = c) }
  have hmem_propPref (p : Fin (Fintype.card A)) (r : Fin (Fintype.card B)) :
      r ∈ I.propPref p ↔ (eA.symm p, eB.symm r) ∈ ES :=
    mem_filterMap_find_finRange_iff (List.range Δ).reverse
      (fun r => (eA.symm p, eB.symm r) ∈ ES) (fun r => col (eA.symm p, eB.symm r)) _
      (fun _ _ => decide_eq_true_iff)
      (fun _ h => List.mem_reverse.2 (List.mem_range.2 (hcol_lt _ (hES_sub h))))
      (fun r₁ r₂ h1 h2 hc => by
        by_contra hne
        exact hcol_prop _ (hES_sub h1) _ (hES_sub h2)
          (fun h => hne (eB.symm.injective (congrArg Prod.snd h))) (Or.inl rfl) hc) r
  have hmem_recvPref (r : Fin (Fintype.card B)) (p : Fin (Fintype.card A)) :
      p ∈ I.recvPref r ↔ (eA.symm p, eB.symm r) ∈ ES :=
    mem_filterMap_find_finRange_iff (List.range Δ)
      (fun p => (eA.symm p, eB.symm r) ∈ ES) (fun p => col (eA.symm p, eB.symm r)) _
      (fun _ _ => decide_eq_true_iff)
      (fun _ h => List.mem_range.2 (hcol_lt _ (hES_sub h)))
      (fun p₁ p₂ h1 h2 hc => by
        by_contra hne
        exact hcol_prop _ (hES_sub h1) _ (hES_sub h2)
          (fun h => hne (eA.symm.injective (congrArg Prod.fst h))) (Or.inr rfl) hc) p
  obtain ⟨μ, hIR, hNoBlock⟩ := I.exists_isStable
  refine ⟨S.filter fun e => μ (eA e.val.fst) = some (eB e.val.snd), Finset.filter_subset _ S,
    ?_, galvinOrientation_kernel_absorb eA eB rfl rfl hmem_propPref hmem_recvPref hIR hNoBlock⟩
  intro e₁ he₁ e₂ he₂
  by_contra hne_f
  have h' := of_decide_eq_true (Bool.eq_true_of_not_eq_false hne_f)
  have hμ1 : μ (eA e₁.val.fst) = some (eB e₁.val.snd) := (Finset.mem_filter.1 he₁).right
  have hμ2 : μ (eA e₂.val.fst) = some (eB e₂.val.snd) := (Finset.mem_filter.1 he₂).right
  rcases h'.right with ⟨hfst, _⟩ | ⟨hsnd, _⟩
  · rw [hfst] at hμ1
    exact h'.left (Subtype.ext (Prod.ext hfst
      (eB.injective (Option.some_injective _ (hμ1.symm.trans hμ2)))))
  · have h1s : μ.symm (eB e₁.val.snd) = some (eA e₁.val.fst) := μ.eq_some_iff.2 hμ1
    have h2s : μ.symm (eB e₂.val.snd) = some (eA e₂.val.fst) := μ.eq_some_iff.2 hμ2
    rw [hsnd] at h1s
    exact h'.left (Subtype.ext (Prod.ext
      (eA.injective (Option.some_injective _ (h1s.symm.trans h2s))) hsnd))

private lemma galvinOrientation_arcOutdeg_lt {A B : Type u} [DecidableEq A] [DecidableEq B]
    {E : Finset (A × B)} {Δ : ℕ} {col : A × B → ℕ}
    (hcol_lt : ∀ e ∈ E, col e < Δ)
    (hcol_prop : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂)
    (e : {e // e ∈ E}) :
    (galvinOrientation E col hcol_prop).arcOutdeg e + 1 ≤ Δ := by
  classical
  have hlt_e : col e.val < Δ := hcol_lt e.val e.property
  let Nout : Finset {e // e ∈ E} :=
    Finset.univ.filter fun e' => (galvinOrientation E col hcol_prop).arc e e' = true
  have hinj : Set.InjOn (fun e' : {e // e ∈ E} => col e'.val) Nout := by
    intro e₁ he₁ e₂ he₂ hcEq
    dsimp only at hcEq
    have h1 := of_decide_eq_true (Finset.mem_filter.1 (Finset.mem_coe.1 he₁)).right
    have h2 := of_decide_eq_true (Finset.mem_filter.1 (Finset.mem_coe.1 he₂)).right
    rcases h1.right with ⟨hf1, hlt1⟩ | ⟨hs1, hlt1⟩ <;>
      rcases h2.right with ⟨hf2, hlt2⟩ | ⟨hs2, hlt2⟩
    · by_contra hne
      exact hcol_prop e₁.val e₁.property e₂.val e₂.property (fun h => hne (Subtype.ext h))
        (Or.inl (hf1.symm.trans hf2)) hcEq
    · omega
    · omega
    · by_contra hne
      exact hcol_prop e₁.val e₁.property e₂.val e₂.property (fun h => hne (Subtype.ext h))
        (Or.inr (hs1.symm.trans hs2)) hcEq
  have himg_sub : Nout.image (fun e' : {e // e ∈ E} => col e'.val) ⊆
      (Finset.range Δ).erase (col e.val) := by
    intro k hk
    obtain ⟨e', he'N, rfl⟩ := Finset.mem_image.1 hk
    have h' := of_decide_eq_true (Finset.mem_filter.1 he'N).right
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_range.2 (hcol_lt e'.val e'.property)⟩
    rcases h'.right with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> omega
  have hmem_range : col e.val ∈ Finset.range Δ := Finset.mem_range.2 hlt_e
  have hcard_eq : (Nout.image fun e' : {e // e ∈ E} => col e'.val).card =
      (galvinOrientation E col hcol_prop).arcOutdeg e :=
    Finset.card_image_of_injOn hinj
  have hrange_card : (Finset.range Δ).card = Δ := Finset.card_range Δ
  finset_card

/-- Galvin's bipartite list edge-coloring theorem (`[Galvin1995]`) on `E : Finset (A × B)`. -/
theorem galvin_bipartite_list_edgeColoring {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {α : Type*} [Nonempty α]
    (E : Finset (A × B)) (L : A × B → Finset α)
    (hL : ∀ e ∈ E, bipMaxDegree E ≤ (L e).card) :
    ∃ c : A × B → α, (∀ e ∈ E, c e ∈ L e) ∧
      ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → c e₁ ≠ c e₂ := by
  classical
  obtain ⟨col, hcol_lt, hcol_prop⟩ := konig_bipartite_edgeColoring E
  let D := galvinOrientation E col hcol_prop
  have hch := isSizeChoosable_of_isKernelPerfect D
    (galvinOrientation_isKernelPerfect hcol_lt hcol_prop)
  obtain ⟨c_sub, hc_mem, hc_adj⟩ :=
    hch.exists_listColoring (fun e : {e // e ∈ E} => L e.val)
      fun e => (galvinOrientation_arcOutdeg_lt hcol_lt hcol_prop e).trans (hL e.val e.property)
  let c : A × B → α := fun e => if he : e ∈ E then c_sub ⟨e, he⟩ else ‹Nonempty α›.some
  refine ⟨c, fun e he => by simp [c, he, hc_mem ⟨e, he⟩],
    fun e₁ he₁ e₂ he₂ hne hsh => ?_⟩
  simp only [c, he₁, he₂, ↓reduceDIte]
  exact hc_adj ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ⟨fun h => hne (congrArg Subtype.val h), hsh⟩

private lemma bipMaxDegree_le_of_mapsTo {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {E : Finset (A × B)} {d : ℕ}
    (hA : ∀ a : A, ∃ T : Finset B, T.card ≤ d ∧ ∀ p ∈ E, p.fst = a → p.snd ∈ T)
    (hB : ∀ b : B, ∃ T : Finset A, T.card ≤ d ∧ ∀ p ∈ E, p.snd = b → p.fst ∈ T) :
    bipMaxDegree E ≤ d := by
  refine max_le (Finset.sup_le fun a _ => ?_) (Finset.sup_le fun b _ => ?_)
  · obtain ⟨T, hTd, hmaps⟩ := hA a
    exact (Finset.card_le_card_of_injOn Prod.snd
      (fun p hp => hmaps p (Finset.mem_filter.1 hp).left (Finset.mem_filter.1 hp).right)
      (fun _ h1 _ h2 hs => Prod.ext
        ((Finset.mem_filter.1 h1).right.trans (Finset.mem_filter.1 h2).right.symm) hs)).trans hTd
  · obtain ⟨T, hTd, hmaps⟩ := hB b
    exact (Finset.card_le_card_of_injOn Prod.fst
      (fun p hp => hmaps p (Finset.mem_filter.1 hp).left (Finset.mem_filter.1 hp).right)
      (fun _ h1 _ h2 hf => Prod.ext hf
        ((Finset.mem_filter.1 h1).right.trans (Finset.mem_filter.1 h2).right.symm))).trans hTd

private lemma exists_bipartite_edge_pair {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (part : G.Coloring (Fin 2))
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    ∃ p ∈ (Finset.univ.filter fun p : V × V => G.Adj p.fst p.snd ∧ part p.fst = 0),
      s(p.fst, p.snd) = e := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.1 he
    rcases coloring_fin2_eq_zero_or part hadj with hu0 | hv0
    · exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj, hu0⟩, rfl⟩
    · exact ⟨(v, u), Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj.symm, hv0⟩, Sym2.eq_swap⟩

/-- Galvin's theorem (`ch'(G) = Δ(G)`, `[Galvin1995]`) on every finite bipartite `SimpleGraph V`. -/
theorem galvin_simpleGraph_edgeChoosable_maxDegree {V : Type u} [Fintype V]
    {α : Type*} [Nonempty α] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (L : Sym2 V → Finset α)
    (hL : ∀ e ∈ G.edgeFinset, G.maxDegree ≤ (L e).card) :
    ∃ c : Sym2 V → α, (∀ e ∈ G.edgeFinset, c e ∈ L e) ∧
      ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset,
        e₁ ≠ e₂ → (∃ v : V, v ∈ e₁ ∧ v ∈ e₂) → c e₁ ≠ c e₂ := by
  classical
  obtain ⟨part⟩ := hbip
  let E : Finset (V × V) := Finset.univ.filter fun p => G.Adj p.fst p.snd ∧ part p.fst = 0
  have hpart_snd : ∀ p ∈ E, part p.snd = 1 := fun p hp => by
    have hne : part p.fst ≠ part p.snd := part.valid (Finset.mem_filter.1 hp).right.left
    have hp0 : part p.fst = 0 := (Finset.mem_filter.1 hp).right.right
    omega
  have hmax_le : bipMaxDegree E ≤ G.maxDegree :=
    bipMaxDegree_le_of_mapsTo
      (fun a => ⟨G.neighborFinset a,
        (G.card_neighborFinset_eq_degree a).trans_le (G.degree_le_maxDegree a),
        fun p hp hpa => (G.mem_neighborFinset a p.snd).2
          (hpa ▸ (Finset.mem_filter.1 hp).right.left)⟩)
      (fun b => ⟨G.neighborFinset b,
        (G.card_neighborFinset_eq_degree b).trans_le (G.degree_le_maxDegree b),
        fun p hp hpb => (G.mem_neighborFinset b p.fst).2
          (hpb ▸ (Finset.mem_filter.1 hp).right.left.symm)⟩)
  obtain ⟨c_pair, hc_mem, hc_prop⟩ :=
    galvin_bipartite_list_edgeColoring E (fun p => L s(p.fst, p.snd)) fun p hp =>
      hmax_le.trans (hL s(p.fst, p.snd) (G.mem_edgeFinset.2 (Finset.mem_filter.1 hp).right.left))
  let c : Sym2 V → α := fun e =>
    if he : e ∈ G.edgeFinset then c_pair (exists_bipartite_edge_pair part he).choose
    else ‹Nonempty α›.some
  refine ⟨c, fun e he => ?_, fun e₁ he₁ e₂ he₂ hne ⟨v, hv₁, hv₂⟩ => ?_⟩
  · simp only [c, he, ↓reduceDIte]
    have hspec := (exists_bipartite_edge_pair part he).choose_spec
    have hmem := hc_mem _ hspec.left
    rw [hspec.right] at hmem
    exact hmem
  · simp only [c, he₁, he₂, ↓reduceDIte]
    set p₁ := (exists_bipartite_edge_pair part he₁).choose
    set p₂ := (exists_bipartite_edge_pair part he₂).choose
    have hp₁E : p₁ ∈ E := (exists_bipartite_edge_pair part he₁).choose_spec.left
    have hp₁s : s(p₁.fst, p₁.snd) = e₁ := (exists_bipartite_edge_pair part he₁).choose_spec.right
    have hp₂E : p₂ ∈ E := (exists_bipartite_edge_pair part he₂).choose_spec.left
    have hp₂s : s(p₂.fst, p₂.snd) = e₂ := (exists_bipartite_edge_pair part he₂).choose_spec.right
    have hp_ne : p₁ ≠ p₂ := fun h => hne (hp₁s.symm.trans (by rw [h, hp₂s]))
    rw [← hp₁s, Sym2.mem_iff] at hv₁
    rw [← hp₂s, Sym2.mem_iff] at hv₂
    have hsh : p₁.fst = p₂.fst ∨ p₁.snd = p₂.snd := by
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h
      · exact Or.inl h
      · have h0 := (Finset.mem_filter.1 hp₁E).right.right
        have h1 := hpart_snd p₂ hp₂E
        rw [h] at h0
        exact False.elim (by omega)
      · have h1 := hpart_snd p₁ hp₁E
        have h0 := (Finset.mem_filter.1 hp₂E).right.right
        rw [h] at h1
        exact False.elim (by omega)
      · exact Or.inr h
    exact hc_prop p₁ hp₁E p₂ hp₂E hp_ne hsh

/-- Dinitz's conjecture (`[Galvin1995]`): every `n × n` array of lists of size `≥ n` admits a
Latin-square transversal. -/
theorem dinitz_list_latin_square {α : Type*} (n : ℕ)
    (L : Fin n → Fin n → Finset α) (hL : ∀ i j : Fin n, n ≤ (L i j).card) :
    ∃ M : Fin n → Fin n → α,
      (∀ i j : Fin n, M i j ∈ L i j) ∧
      (∀ (i j₁ j₂ : Fin n), j₁ ≠ j₂ → M i j₁ ≠ M i j₂) ∧
      (∀ (i₁ i₂ j : Fin n), i₁ ≠ i₂ → M i₁ j ≠ M i₂ j) := by
  classical
  rcases n with _ | n
  · exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · have hne0 : (L 0 0).Nonempty := Finset.card_pos.1 (by
      have := hL 0 0
      omega)
    have : Nonempty α := ⟨hne0.choose⟩
    let E : Finset (Fin (n + 1) × Fin (n + 1)) := Finset.univ
    have hmax : bipMaxDegree E ≤ n + 1 :=
      bipMaxDegree_le_of_mapsTo
        (fun _ => ⟨Finset.univ, by simp, fun _ _ _ => Finset.mem_univ _⟩)
        (fun _ => ⟨Finset.univ, by simp, fun _ _ _ => Finset.mem_univ _⟩)
    obtain ⟨c, hcmem, hcprop⟩ :=
      galvin_bipartite_list_edgeColoring E (fun p => L p.fst p.snd) fun p _ =>
        hmax.trans (hL p.fst p.snd)
    refine ⟨fun i j => c (i, j), fun i j => hcmem (i, j) (Finset.mem_univ _),
      fun i j₁ j₂ hne => hcprop (i, j₁) (Finset.mem_univ _) (i, j₂) (Finset.mem_univ _)
        (fun h => hne (congrArg Prod.snd h)) (Or.inl rfl),
      fun i₁ i₂ j hne => hcprop (i₁, j) (Finset.mem_univ _) (i₂, j) (Finset.mem_univ _)
        (fun h => hne (congrArg Prod.fst h)) (Or.inr rfl)⟩

/-! ### 4. Inductive `(1, 1, 3, 5)` list-coloring step after Thomassen & concrete witnesses -/

/-- Intermediate inductive predicate for the `(1, 1, 3, 5)` list-coloring step after
`[Thomassen1994]`, closing a vertex set `W` with boundary list `C` under triangle base cases,
chord gluing, and outer-vertex deletion. This is not a definition of planarity or outerplanarity:
neither topological notion is formalized here, and no theorem proves that every planar or
outerplanar graph satisfies `IsThomassenReducible` (#13864). The downstream step theorems
`thomassen_reducible_list_colorable` and
`isChoosable_five_and_boundary_three_of_isThomassenReducible` take an `IsThomassenReducible`
derivation as an explicit caller-supplied witness. -/
inductive IsThomassenReducible {V : Type u} [DecidableEq V] (G : SimpleGraph V) :
    Finset V → List V → Prop
  | triangle (v₀ v₁ v₂ : V) (h₀₁ : v₀ ≠ v₁) (h₀₂ : v₀ ≠ v₂) (h₁₂ : v₁ ≠ v₂) :
      IsThomassenReducible G {v₀, v₁, v₂} [v₀, v₁, v₂]
  | chordGlue {W W₁ W₂ : Finset V} {v₀ v₁ vᵢ vⱼ : V} {rest rest₁ rest₂ : List V}
      (h₁ : IsThomassenReducible G W₁ (v₀ :: v₁ :: rest₁))
      (h₂ : IsThomassenReducible G W₂ (vᵢ :: vⱼ :: rest₂))
      (hC_nodup : (v₀ :: v₁ :: rest).Nodup)
      (hW_union : W₁ ∪ W₂ = W) (hW_inter : W₁ ∩ W₂ = {vᵢ, vⱼ})
      (hadj : G.Adj vᵢ vⱼ) (hsep : ∀ u ∈ W₁ \ {vᵢ, vⱼ}, ∀ w ∈ W₂ \ {vᵢ, vⱼ}, ¬ G.Adj u w)
      (hC₁ : ∀ x ∈ rest₁, x ∈ rest) (hI₁ : ∀ x ∈ W₁, x ∉ (v₀ :: v₁ :: rest₁) →
        x ∈ W ∧ x ∉ (v₀ :: v₁ :: rest))
      (hC₂ : ∀ x ∈ rest₂, x ∈ rest) (hI₂ : ∀ x ∈ W₂, x ∉ (vᵢ :: vⱼ :: rest₂) →
        x ∈ W ∧ x ∉ (v₀ :: v₁ :: rest)) :
      IsThomassenReducible G W (v₀ :: v₁ :: rest)
  | vertexDelete {W' : Finset V} {v₀ v₁ v : V} {tail U : List V}
      (hsub : IsThomassenReducible G W' (v₀ :: v₁ :: tail ++ U.reverse))
      (hv_notMem : v ∉ W') (hC_nodup : (v₀ :: v₁ :: tail ++ [v]).Nodup)
      (hU_nodup : U.Nodup) (hU_sub : ∀ u ∈ U, u ∈ W')
      (hU_disj : ∀ u ∈ U, u ∉ (v₀ :: v₁ :: tail ++ [v]))
      (hNbh : ∀ w ∈ W', G.Adj v w →
        w = v₀ ∨ w = (v₁ :: tail).getLast (List.cons_ne_nil v₁ tail) ∨ w ∈ U) :
      IsThomassenReducible G (insert v W') (v₀ :: v₁ :: tail ++ [v])

private lemma isThomassenReducible_head_mem {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {W : Finset V} {v₀ v₁ : V} {rest : List V}
    (hNT : IsThomassenReducible G W (v₀ :: v₁ :: rest)) : v₀ ∈ W ∧ v₁ ∈ W := by
  generalize hC : (v₀ :: v₁ :: rest) = C at hNT
  induction hNT generalizing v₀ v₁ rest with
  | triangle a b c _ _ _ =>
    cases hC
    exact ⟨by simp, by simp⟩
  | chordGlue h₁ _ _ hW_union _ _ _ _ _ _ _ ih₁ _ =>
    cases hC
    have ⟨h0, h1⟩ := ih₁ rfl
    rw [← hW_union]
    exact ⟨Finset.mem_union_left _ h0, Finset.mem_union_left _ h1⟩
  | vertexDelete hsub _ _ _ _ _ _ ih =>
    cases hC
    have ⟨h0, h1⟩ := ih rfl
    exact ⟨Finset.mem_insert_of_mem h0, Finset.mem_insert_of_mem h1⟩

private lemma isThomassenReducible_exists_cons_cons {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} {W : Finset V} {C : List V} (hNT : IsThomassenReducible G W C) :
    ∃ v₀ v₁ : V, ∃ rest : List V, C = v₀ :: v₁ :: rest ∧ v₀ ≠ v₁ := by
  cases hNT with
  | triangle v₀ v₁ v₂ h₀₁ _ _ => exact ⟨v₀, v₁, [v₂], rfl, h₀₁⟩
  | chordGlue _ _ hC_nodup _ _ _ _ _ _ _ _ =>
    exact ⟨_, _, _, rfl, fun h => (List.nodup_cons.1 hC_nodup).left (h ▸ List.mem_cons_self)⟩
  | vertexDelete _ _ hC_nodup _ _ _ _ =>
    exact ⟨_, _, _, rfl, fun h => (List.nodup_cons.1 hC_nodup).left (h ▸ List.mem_cons_self)⟩

private lemma card_erase_two_ge {α : Type*} [DecidableEq α] (s : Finset α) (a b : α) :
    s.card - 2 ≤ ((s.erase a).erase b).card := by
  have h1 : s.card - 1 ≤ (s.erase a).card := Finset.pred_card_le_card_erase
  have h2 : (s.erase a).card - 1 ≤ ((s.erase a).erase b).card := Finset.pred_card_le_card_erase
  omega

private lemma thomassen_triangle_step {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {a b d : V} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    {L : V → Finset ℕ} {c₀ c₁ : ℕ} (hne : c₀ ≠ c₁) (hc₀ : c₀ ∈ L a) (hc₁ : c₁ ∈ L b)
    (h3 : 3 ≤ (L d).card) :
    ∃ c : V → ℕ, c a = c₀ ∧ c b = c₁ ∧ (∀ w ∈ ({a, b, d} : Finset V), c w ∈ L w) ∧
      ∀ u ∈ ({a, b, d} : Finset V), ∀ w ∈ ({a, b, d} : Finset V), G.Adj u w → c u ≠ c w := by
  have hcard_pos : 0 < (((L d).erase c₀).erase c₁).card := by
    have := card_erase_two_ge (L d) c₀ c₁
    omega
  obtain ⟨c₂, hc₂⟩ := Finset.card_pos.1 hcard_pos
  have hc₂_ne1 : c₂ ≠ c₁ := (Finset.mem_erase.1 hc₂).left
  have hc₂_er0 : c₂ ∈ (L d).erase c₀ := (Finset.mem_erase.1 hc₂).right
  have hc₂_ne0 : c₂ ≠ c₀ := (Finset.mem_erase.1 hc₂_er0).left
  have hc₂_mem : c₂ ∈ L d := (Finset.mem_erase.1 hc₂_er0).right
  let c : V → ℕ := fun x => if x = a then c₀ else if x = b then c₁ else c₂
  refine ⟨c, by simp [c], by simp [c, hab.symm], ?_, ?_⟩
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · simpa [c] using hc₀
    · simpa [c, hab.symm] using hc₁
    · simpa [c, had.symm, hbd.symm] using hc₂_mem
  · intro u hu w hw huw
    have hne_uw : u ≠ w := G.ne_of_adj huw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    · exact False.elim (hne_uw rfl)
    · simpa [c, hab.symm] using hne
    · simpa [c, had.symm, hbd.symm] using hc₂_ne0.symm
    · simpa [c, hab.symm] using hne.symm
    · exact False.elim (hne_uw rfl)
    · simpa [c, hab.symm, had.symm, hbd.symm] using hc₂_ne1.symm
    · simpa [c, had.symm, hbd.symm] using hc₂_ne0
    · simpa [c, hab.symm, had.symm, hbd.symm] using hc₂_ne1
    · exact False.elim (hne_uw rfl)

private lemma thomassen_chordGlue_step {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {W W₁ W₂ : Finset V} {a b vi vj : V} {L : V → Finset ℕ} {c₀ c₁ : ℕ}
    (ha1 : a ∈ W₁) (hb1 : b ∈ W₁) (hW_union : W₁ ∪ W₂ = W) (hW_inter : W₁ ∩ W₂ = {vi, vj})
    (hsep : ∀ u ∈ W₁ \ {vi, vj}, ∀ w ∈ W₂ \ {vi, vj}, ¬ G.Adj u w)
    {cf1 cf2 : V → ℕ} (hcf1_a : cf1 a = c₀) (hcf1_b : cf1 b = c₁)
    (hcf1_mem : ∀ w ∈ W₁, cf1 w ∈ L w)
    (hcf1_adj : ∀ u ∈ W₁, ∀ w ∈ W₁, G.Adj u w → cf1 u ≠ cf1 w)
    (hcf2_i : cf2 vi = cf1 vi) (hcf2_j : cf2 vj = cf1 vj)
    (hcf2_mem : ∀ w ∈ W₂, cf2 w ∈ L w)
    (hcf2_adj : ∀ u ∈ W₂, ∀ w ∈ W₂, G.Adj u w → cf2 u ≠ cf2 w) :
    ∃ c : V → ℕ, c a = c₀ ∧ c b = c₁ ∧ (∀ w ∈ W, c w ∈ L w) ∧
      ∀ u ∈ W, ∀ w ∈ W, G.Adj u w → c u ≠ c w := by
  let c : V → ℕ := fun x => if x ∈ W₁ then cf1 x else cf2 x
  have hc_on2 : ∀ x ∈ W₂, c x = cf2 x := by
    intro x hx2
    dsimp only [c]
    by_cases hx1 : x ∈ W₁
    · rw [ite_eq_left hx1]
      have hxint : x ∈ ({vi, vj} : Finset V) := hW_inter ▸ Finset.mem_inter.2 ⟨hx1, hx2⟩
      rcases Finset.mem_insert.1 hxint with rfl | hxj
      · exact hcf2_i.symm
      · rw [Finset.mem_singleton.1 hxj]
        exact hcf2_j.symm
    · rw [ite_eq_right hx1]
  refine ⟨c, by simp [c, ha1, hcf1_a], by simp [c, hb1, hcf1_b], ?_, ?_⟩
  · intro w hw
    rw [← hW_union] at hw
    rcases Finset.mem_union.1 hw with hw1 | hw2
    · simp [c, hw1, hcf1_mem w hw1]
    · rw [hc_on2 w hw2]
      exact hcf2_mem w hw2
  · intro u hu w hw huw
    rw [← hW_union] at hu hw
    have hmem_W2 : ∀ {x y : V}, x ∈ W₁ → y ∈ W₂ → y ∉ W₁ → G.Adj x y → x ∈ W₂ := by
      intro x y hx1 hy2 hy1 hxy
      by_contra hx2
      exact hsep x (Finset.mem_sdiff.2 ⟨hx1, fun h =>
          hx2 (Finset.mem_inter.1 (hW_inter.symm ▸ h)).right⟩)
        y (Finset.mem_sdiff.2 ⟨hy2, fun h =>
          hy1 (Finset.mem_inter.1 (hW_inter.symm ▸ h)).left⟩) hxy
    by_cases hu1 : u ∈ W₁ <;> by_cases hw1 : w ∈ W₁
    · simp only [c, hu1, hw1, ↓reduceIte]
      exact hcf1_adj u hu1 w hw1 huw
    · have hw2 : w ∈ W₂ := (Finset.mem_union.1 hw).resolve_left hw1
      have hu2 : u ∈ W₂ := hmem_W2 hu1 hw2 hw1 huw
      rw [hc_on2 u hu2, hc_on2 w hw2]
      exact hcf2_adj u hu2 w hw2 huw
    · have hu2 : u ∈ W₂ := (Finset.mem_union.1 hu).resolve_left hu1
      have hw2 : w ∈ W₂ := hmem_W2 hw1 hu2 hu1 huw.symm
      rw [hc_on2 u hu2, hc_on2 w hw2]
      exact hcf2_adj u hu2 w hw2 huw
    · have hu2 : u ∈ W₂ := (Finset.mem_union.1 hu).resolve_left hu1
      have hw2 : w ∈ W₂ := (Finset.mem_union.1 hw).resolve_left hw1
      rw [hc_on2 u hu2, hc_on2 w hw2]
      exact hcf2_adj u hu2 w hw2 huw

private lemma thomassen_vertexDelete_lists {V : Type u} [DecidableEq V]
    {W' : Finset V} {a b v : V} {tail U : List V} {L : V → Finset ℕ} {c₀ c₁ ca cb : ℕ}
    (hv_notMem : v ∉ W') (hU_sub : ∀ u ∈ U, u ∈ W')
    (hU_disj : ∀ u ∈ U, u ∉ (a :: b :: tail ++ [v]))
    (hc₀ : c₀ ∈ L a) (hc₁ : c₁ ∈ L b)
    (hOuter : ∀ x ∈ tail ++ [v], 3 ≤ (L x).card)
    (hInner : ∀ u ∈ insert v W', u ∉ (a :: b :: tail ++ [v]) → 5 ≤ (L u).card) :
    let L' : V → Finset ℕ := fun x => if x ∈ U then ((L x).erase ca).erase cb else L x
    c₀ ∈ L' a ∧ c₁ ∈ L' b ∧ (∀ x ∈ tail ++ U.reverse, 3 ≤ (L' x).card) ∧
      ∀ u ∈ W', u ∉ a :: b :: tail ++ U.reverse → 5 ≤ (L' u).card := by
  intro L'
  have ha_notU : a ∉ U := fun h => hU_disj a h List.mem_cons_self
  have hb_notU : b ∉ U := fun h => hU_disj b h (List.mem_cons_of_mem a List.mem_cons_self)
  refine ⟨by simpa [L', ha_notU] using hc₀, by simpa [L', hb_notU] using hc₁, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hxtail | hxUrev
    · have hxnotU : x ∉ U := fun h =>
        hU_disj x h (List.mem_cons_of_mem a (List.mem_cons_of_mem b
          (List.mem_append.2 (Or.inl hxtail))))
      simpa [L', hxnotU] using hOuter x (List.mem_append.2 (Or.inl hxtail))
    · have hxU : x ∈ U := List.mem_reverse.1 hxUrev
      have hx5 : 5 ≤ (L x).card :=
        hInner x (Finset.mem_insert_of_mem (hU_sub x hxU)) (hU_disj x hxU)
      dsimp only [L']
      rw [ite_eq_left hxU]
      have := card_erase_two_ge (L x) ca cb
      omega
  · intro u huW' huC'
    have hunotU : u ∉ U := fun huU =>
      huC' (List.mem_cons_of_mem a (List.mem_cons_of_mem b
        (List.mem_append.2 (Or.inr (List.mem_reverse.2 huU)))))
    have hune_v : u ≠ v := fun hEq => hv_notMem (hEq ▸ huW')
    have hunotC : u ∉ a :: b :: tail ++ [v] := by
      intro hmem
      rcases List.mem_cons.1 hmem with rfl | hmem1
      · exact huC' List.mem_cons_self
      · rcases List.mem_cons.1 hmem1 with rfl | hmem2
        · exact huC' (List.mem_cons_of_mem a List.mem_cons_self)
        · rcases List.mem_append.1 hmem2 with htail | hv1
          · exact huC' (List.mem_cons_of_mem a (List.mem_cons_of_mem b
              (List.mem_append.2 (Or.inl htail))))
          · exact hune_v (List.mem_singleton.1 hv1)
    simpa [L', hunotU] using hInner u (Finset.mem_insert_of_mem huW') hunotC

private lemma thomassen_vertexDelete_extend {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {W' : Finset V} {a b v : V} {tail U : List V} {L : V → Finset ℕ} {c₀ c₁ ca cb : ℕ}
    (hv_notMem : v ∉ W') (hC_nodup : (a :: b :: tail ++ [v]).Nodup)
    (hNbh : ∀ w ∈ W', G.Adj v w →
      w = a ∨ w = (b :: tail).getLast (List.cons_ne_nil b tail) ∨ w ∈ U)
    (hca_ne0 : ca ≠ c₀) (hca_mem : ca ∈ L v)
    (hcb_ne0 : cb ≠ c₀) (hcb_ne_a : cb ≠ ca) (hcb_mem : cb ∈ L v)
    {c' : V → ℕ} (hc'_a : c' a = c₀) (hc'_b : c' b = c₁)
    (hc'_mem : ∀ w ∈ W', c' w ∈ if w ∈ U then ((L w).erase ca).erase cb else L w)
    (hc'_adj : ∀ u ∈ W', ∀ w ∈ W', G.Adj u w → c' u ≠ c' w) :
    ∃ c : V → ℕ, c a = c₀ ∧ c b = c₁ ∧ (∀ w ∈ insert v W', c w ∈ L w) ∧
      ∀ u ∈ insert v W', ∀ w ∈ insert v W', G.Adj u w → c u ≠ c w := by
  let wlast : V := (b :: tail).getLast (List.cons_ne_nil b tail)
  let cv : ℕ := if c' wlast = ca then cb else ca
  let c : V → ℕ := fun x => if x = v then cv else c' x
  have ha_ne_v : a ≠ v := fun h =>
    (List.nodup_cons.1 hC_nodup).left
      (h ▸ List.mem_cons_of_mem b (List.mem_append.2 (Or.inr List.mem_cons_self)))
  have hb_ne_v : b ≠ v := fun h =>
    (List.nodup_cons.1 (List.nodup_cons.1 hC_nodup).right).left
      (h ▸ List.mem_append.2 (Or.inr List.mem_cons_self))
  have hcv_mem : cv ∈ L v := by
    dsimp only [cv]
    by_cases h : c' wlast = ca <;> simp [h, hca_mem, hcb_mem]
  have hcv_ne : ∀ w ∈ W', G.Adj v w → cv ≠ c' w := by
    intro w hwW' hvw
    rcases hNbh w hwW' hvw with rfl | rfl | hwU
    · rw [hc'_a]
      dsimp only [cv]
      split_ifs <;> assumption
    · dsimp only [cv, wlast]
      by_cases h : c' ((b :: tail).getLast (List.cons_ne_nil b tail)) = ca
      · rw [ite_eq_left h, h]
        exact hcb_ne_a
      · rw [ite_eq_right h]
        exact Ne.symm h
    · have hcw := hc'_mem w hwW'
      rw [ite_eq_left hwU] at hcw
      have hne_b : c' w ≠ cb := (Finset.mem_erase.1 hcw).left
      have hne_a : c' w ≠ ca := (Finset.mem_erase.1 (Finset.mem_erase.1 hcw).right).left
      dsimp only [cv]
      split_ifs
      · exact hne_b.symm
      · exact hne_a.symm
  refine ⟨c, by simp [c, ha_ne_v, hc'_a], by simp [c, hb_ne_v, hc'_b], ?_, ?_⟩
  · intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hwW'
    · simpa [c] using hcv_mem
    · have hw_ne : w ≠ v := fun h => hv_notMem (h ▸ hwW')
      have hsub : (if w ∈ U then ((L w).erase ca).erase cb else L w) ⊆ L w := by
        split_ifs
        · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        · exact Finset.Subset.refl _
      simpa [c, hw_ne] using hsub (hc'_mem w hwW')
  · intro u hu w hw huw
    by_cases huv : u = v <;> by_cases hwv : w = v
    · rw [huv, hwv] at huw
      exact False.elim (G.loopless.irrefl v huw)
    · subst huv
      have hwW' : w ∈ W' := (Finset.mem_insert.1 hw).resolve_left hwv
      simpa [c, hwv] using hcv_ne w hwW' huw
    · subst hwv
      have huW' : u ∈ W' := (Finset.mem_insert.1 hu).resolve_left huv
      simpa [c, huv] using (hcv_ne u huW' huw.symm).symm
    · have huW' : u ∈ W' := (Finset.mem_insert.1 hu).resolve_left huv
      have hwW' : w ∈ W' := (Finset.mem_insert.1 hw).resolve_left hwv
      simpa [c, huv, hwv] using hc'_adj u huW' w hwW' huw

/-- Intermediate inductive `(1, 1, 3, 5)` list-coloring step after `[Thomassen1994]` for a graph
with a caller-supplied `IsThomassenReducible` witness; this is not Thomassen's planar
`5`-choosability theorem, as neither planarity nor the existence of an `IsThomassenReducible`
derivation for planar graphs is formalized here (#13864). -/
theorem thomassen_reducible_list_colorable {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} {W : Finset V} {v₀ v₁ : V} {rest : List V}
    (hNT : IsThomassenReducible G W (v₀ :: v₁ :: rest))
    (L : V → Finset ℕ) {c₀ c₁ : ℕ} (hne : c₀ ≠ c₁) (hc₀ : c₀ ∈ L v₀) (hc₁ : c₁ ∈ L v₁)
    (hOuter : ∀ v ∈ rest, 3 ≤ (L v).card)
    (hInner : ∀ u ∈ W, u ∉ (v₀ :: v₁ :: rest) → 5 ≤ (L u).card) :
    ∃ c : V → ℕ, c v₀ = c₀ ∧ c v₁ = c₁ ∧ (∀ w ∈ W, c w ∈ L w) ∧
      ∀ u ∈ W, ∀ w ∈ W, G.Adj u w → c u ≠ c w := by
  generalize hC : (v₀ :: v₁ :: rest) = C at hNT
  induction hNT generalizing v₀ v₁ rest L c₀ c₁ with
  | triangle a b d hab had hbd =>
    cases hC
    exact thomassen_triangle_step hab had hbd hne hc₀ hc₁ (hOuter d List.mem_cons_self)
  | @chordGlue W W₁ W₂ a b vi vj rest' rest₁ rest₂ h₁ h₂ _ hW_union hW_inter hadj hsep
      hC₁ hI₁ hC₂ hI₂ ih₁ ih₂ =>
    cases hC
    obtain ⟨cf1, hcf1_a, hcf1_b, hcf1_mem, hcf1_adj⟩ :=
      ih₁ L hne hc₀ hc₁ (fun v hv => hOuter v (hC₁ v hv))
        (fun u hu1 huC1 => hInner u (hI₁ u hu1 huC1).left (hI₁ u hu1 huC1).right) rfl
    have hvi1 : vi ∈ W₁ :=
      (Finset.mem_inter.1 (hW_inter.symm ▸ Finset.mem_insert_self vi {vj})).left
    have hvj1 : vj ∈ W₁ := (Finset.mem_inter.1
      (hW_inter.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self vj))).left
    obtain ⟨cf2, hcf2_i, hcf2_j, hcf2_mem, hcf2_adj⟩ :=
      ih₂ L (hcf1_adj vi hvi1 vj hvj1 hadj) (hcf1_mem vi hvi1) (hcf1_mem vj hvj1)
        (fun v hv => hOuter v (hC₂ v hv))
        (fun u hu2 huC2 => hInner u (hI₂ u hu2 huC2).left (hI₂ u hu2 huC2).right) rfl
    have ⟨ha1, hb1⟩ := isThomassenReducible_head_mem h₁
    exact thomassen_chordGlue_step ha1 hb1 hW_union hW_inter hsep
      hcf1_a hcf1_b hcf1_mem hcf1_adj hcf2_i hcf2_j hcf2_mem hcf2_adj
  | @vertexDelete W' a b v tail U hsub hv_notMem hC_nodup _ hU_sub hU_disj hNbh ih =>
    cases hC
    have hLv3 : 3 ≤ (L v).card := hOuter v (List.mem_append.2 (Or.inr List.mem_cons_self))
    obtain ⟨ca, hca⟩ := Finset.card_pos.1 (show 0 < ((L v).erase c₀).card by
      have := Finset.pred_card_le_card_erase (s := L v) (a := c₀)
      omega)
    obtain ⟨cb, hcb⟩ := Finset.card_pos.1 (show 0 < (((L v).erase c₀).erase ca).card by
      have := card_erase_two_ge (L v) c₀ ca
      omega)
    have hcb_er0 : cb ∈ (L v).erase c₀ := (Finset.mem_erase.1 hcb).right
    have ⟨hc₀', hc₁', hOuter', hInner'⟩ :=
      thomassen_vertexDelete_lists (ca := ca) (cb := cb) hv_notMem hU_sub hU_disj
        hc₀ hc₁ hOuter hInner
    obtain ⟨c', hc'_a, hc'_b, hc'_mem, hc'_adj⟩ := ih _ hne hc₀' hc₁' hOuter' hInner' rfl
    exact thomassen_vertexDelete_extend hv_notMem hC_nodup hNbh
      (Finset.mem_erase.1 hca).left (Finset.mem_erase.1 hca).right
      (Finset.mem_erase.1 hcb_er0).left (Finset.mem_erase.1 hcb).left
      (Finset.mem_erase.1 hcb_er0).right hc'_a hc'_b hc'_mem hc'_adj

/-- Intermediate step after `[Thomassen1994]`, not Thomassen's planar `5`-choosability or
outerplanar `3`-choosability theorem: given a caller-supplied witness
`IsThomassenReducible G' Finset.univ C`, every spanning subgraph `G ≤ G'` is `5`-choosable, and
is `3`-choosable when every vertex lies on the boundary list `C`. Neither planarity nor
outerplanarity is defined or proved to imply `IsThomassenReducible` here (#13864). -/
theorem isChoosable_five_and_boundary_three_of_isThomassenReducible
    {V : Type u} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} (hle : G ≤ G') {C : List V}
    (hNT : IsThomassenReducible G' Finset.univ C) :
    IsChoosable G 5 ∧ ((∀ w : V, w ∈ C) → IsChoosable G 3) := by
  obtain ⟨v₀, v₁, rest, rfl, _⟩ := isThomassenReducible_exists_cons_cons hNT
  have hfrom {k : ℕ} (hk : 3 ≤ k)
      (hIn : ∀ L : V → Finset ℕ, (∀ v, k ≤ (L v).card) →
        ∀ u ∈ (Finset.univ : Finset V), u ∉ v₀ :: v₁ :: rest → 5 ≤ (L u).card) :
      IsChoosable G k := by
    intro L hL
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.1 (show 0 < (L v₀).card by
      have := hL v₀
      dsimp only at this
      omega)
    obtain ⟨c₁, hc₁er⟩ := Finset.card_pos.1 (show 0 < ((L v₁).erase c₀).card by
      have := Finset.pred_card_le_card_erase (s := L v₁) (a := c₀)
      have := hL v₁
      dsimp only at this
      omega)
    obtain ⟨c, _, _, hcmem, hcadj⟩ := thomassen_reducible_list_colorable hNT L
      (Finset.mem_erase.1 hc₁er).left.symm hc₀ (Finset.mem_erase.1 hc₁er).right
      (fun v _ => by
        have := hL v
        dsimp only at this
        omega) (hIn L hL)
    exact ⟨c, fun v => hcmem v (Finset.mem_univ v),
      fun u v huv => hcadj u (Finset.mem_univ u) v (Finset.mem_univ v) (hle huv)⟩
  exact ⟨hfrom (by omega) fun _ hL u _ _ => hL u,
    fun hAll => hfrom le_rfl fun _ _ u _ huC => False.elim (huC (hAll u))⟩

/-- Wheel graph `W_n` on `Option (Fin n)` with hub `none` and rim `cycleGraph n`. -/
@[expose] def wheelGraph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj x y := match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some i, some j => (SimpleGraph.cycleGraph n).Adj i j
  symm := ⟨fun x y => by cases x <;> cases y <;> simp [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun x => by cases x <;> simp⟩

/-- `4`-regular octahedron graph `K_{2,2,2}` on `Fin 6`. -/
@[expose] def octahedronGraph : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ i.val + 3 ≠ j.val ∧ j.val + 3 ≠ i.val
  symm := ⟨fun _ _ ⟨h₁, h₂, h₃⟩ => ⟨h₁.symm, h₃, h₂⟩⟩
  loopless := ⟨fun _ ⟨h₁, _, _⟩ => h₁ rfl⟩

private instance : DecidableRel octahedronGraph.Adj := fun i j => by
  unfold octahedronGraph
  infer_instance

/-- `5`-regular icosahedron graph (`12` vertices, `30` edges) on `Fin 12`. -/
@[expose] def icosahedronGraph : SimpleGraph (Fin 12) :=
  SimpleGraph.fromRel fun i j =>
    (i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ 5) ∨
    (i.val = 11 ∧ 6 ≤ j.val ∧ j.val ≤ 10) ∨
    (1 ≤ i.val ∧ i.val ≤ 5 ∧ j.val = 1 + i.val % 5) ∨
    (6 ≤ i.val ∧ i.val ≤ 10 ∧ j.val = 6 + (i.val - 5) % 5) ∨
    (1 ≤ i.val ∧ i.val ≤ 5 ∧ (j.val = i.val + 5 ∨ j.val = 6 + (i.val + 3) % 5))

/-- Computable decidability of adjacency for `icosahedronGraph`. -/
instance instDecidableRelIcosahedronGraphAdj : DecidableRel icosahedronGraph.Adj := fun i j => by
  unfold icosahedronGraph SimpleGraph.fromRel
  infer_instance

private def wheelFanW (n k : ℕ) : Finset (Option (Fin n)) :=
  insert none ((Finset.univ.filter fun i : Fin n => i.val ≤ k).image some)

private lemma none_mem_wheelFanW (n k : ℕ) : none ∈ wheelFanW n k :=
  Finset.mem_insert_self none _

private lemma some_mem_wheelFanW {n k : ℕ} (i : Fin n) :
    some i ∈ wheelFanW n k ↔ i.val ≤ k := by
  simp [wheelFanW]

private def wheelMkMid (n m : ℕ) : List (Option (Fin n)) :=
  (List.range m).map fun i => if h : i + 2 < n then some ⟨i + 2, h⟩ else none

private def wheelFanRest (n k : ℕ) : List (Option (Fin n)) :=
  wheelMkMid n (k - 1) ++ [none]

private lemma wheelMkMid_mem {n m : ℕ} (hm : m + 1 < n) (x : Option (Fin n)) :
    x ∈ wheelMkMid n m ↔ ∃ i : Fin n, x = some i ∧ 2 ≤ i.val ∧ i.val < m + 2 := by
  dsimp only [wheelMkMid]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hlt : i + 2 < n := by omega
    simp only [hlt, ↓reduceDIte]
    exact ⟨⟨i + 2, hlt⟩, rfl, Nat.le_add_left 2 i, Nat.add_lt_add_right hi 2⟩
  · rintro ⟨i, rfl, hge, hlt⟩
    refine ⟨i.val - 2, by omega, ?_⟩
    have hlt2 : i.val - 2 + 2 < n := by omega
    simp only [hlt2, ↓reduceDIte]
    congr 1
    exact Fin.ext (Nat.sub_add_cancel hge)

private lemma wheelMkMid_nodup {n m : ℕ} (hm : m + 1 < n) : (wheelMkMid n m).Nodup := by
  refine List.Nodup.map_on ?_ List.nodup_range
  intro a ha b hb hEq
  have hltA : a + 2 < n := by
    have := List.mem_range.1 ha
    omega
  have hltB : b + 2 < n := by
    have := List.mem_range.1 hb
    omega
  simp only [hltA, hltB, ↓reduceDIte, Option.some.injEq, Fin.ext_iff] at hEq
  omega

private lemma wheelList_nodup {n m : ℕ} (hn : 3 ≤ n) (hm : m + 1 < n) (w : Option (Fin n))
    (hw0 : w ≠ some ⟨0, by omega⟩) (hw1 : w ≠ some ⟨1, by omega⟩) (hwm : w ∉ wheelMkMid n m) :
    (some ⟨0, by omega⟩ :: some ⟨1, by omega⟩ :: wheelMkMid n m ++ [w]).Nodup := by
  rw [List.cons_append, List.cons_append, List.nodup_cons, List.nodup_cons, List.nodup_append]
  refine ⟨?_, ?_, wheelMkMid_nodup hm, List.nodup_singleton _, fun x hx y hy hEq => ?_⟩
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
    refine ⟨fun h => by
        have := congrArg Fin.val (Option.some.inj h)
        dsimp only at this
        omega,
      fun h => by
        obtain ⟨i, hEq, hge, _⟩ := (wheelMkMid_mem hm _).1 h
        have := congrArg Fin.val (Option.some.inj hEq)
        dsimp only at this
        omega,
      hw0.symm⟩
  · simp only [List.mem_append, List.mem_singleton, not_or]
    refine ⟨fun h => by
        obtain ⟨i, hEq, hge, _⟩ := (wheelMkMid_mem hm _).1 h
        have := congrArg Fin.val (Option.some.inj hEq)
        dsimp only at this
        omega,
      hw1.symm⟩
  · subst hEq
    exact hwm (List.mem_singleton.1 hy ▸ hx)

private lemma wheelFan_mem {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n)
    (x : Option (Fin n)) :
    x ∈ some ⟨0, by omega⟩ :: some ⟨1, by omega⟩ :: wheelFanRest n k ↔ x ∈ wheelFanW n k := by
  dsimp only [wheelFanRest]
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
  rw [wheelMkMid_mem (by omega)]
  cases x with
  | none => simp [none_mem_wheelFanW]
  | some i =>
    rw [some_mem_wheelFanW]
    simp only [Option.some.injEq, Fin.ext_iff, reduceCtorEq, or_false]
    constructor
    · rintro (h0 | h1 | ⟨j, hEq, _, hlt⟩) <;> omega
    · intro hle
      by_cases h0 : i.val = 0
      · exact Or.inl h0
      · by_cases h1 : i.val = 1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨i, rfl, by omega, by omega⟩)

private lemma wheelFan_sep {n k : ℕ} (hn : 3 ≤ n) (hkn : k + 1 ≤ n - 2)
    {u w : Option (Fin n)} (hu : u ∈ wheelFanW n k \ {none, some ⟨k, by omega⟩})
    (hw : w ∈ ({none, some ⟨k, by omega⟩, some ⟨k + 1, by omega⟩} : Finset (Option (Fin n))) \
      {none, some ⟨k, by omega⟩}) :
    ¬ (wheelGraph n).Adj u w := by
  have hcycle_adj := cycleGraph_adj_iff_mod hn
  let vk : Option (Fin n) := some ⟨k, by omega⟩
  let vk1 : Option (Fin n) := some ⟨k + 1, by omega⟩
  have huW : u ∈ wheelFanW n k := (Finset.mem_sdiff.1 hu).left
  have huN : u ∉ ({none, vk} : Finset (Option (Fin n))) := (Finset.mem_sdiff.1 hu).right
  have hwN := (Finset.mem_sdiff.1 hw).right
  have hw_eq : w = vk1 := by
    rcases Finset.mem_insert.1 (Finset.mem_sdiff.1 hw).left with rfl | hwW'
    · exact False.elim (hwN (Finset.mem_insert_self _ _))
    · rcases Finset.mem_insert.1 hwW' with rfl | hw1
      · exact False.elim (hwN (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      · exact Finset.mem_singleton.1 hw1
  subst hw_eq
  cases u with
  | none => exact False.elim (huN (Finset.mem_insert_self _ _))
  | some i =>
    have hi_le : i.val ≤ k := (some_mem_wheelFanW i).1 huW
    have hi_ne : i.val ≠ k := fun h =>
      huN (Finset.mem_insert_of_mem (Finset.mem_singleton.2 (congrArg some (Fin.ext h))))
    change ¬ (SimpleGraph.cycleGraph n).Adj i ⟨k + 1, by omega⟩
    rw [hcycle_adj]
    simp only [not_or]
    refine ⟨?_, ?_⟩
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega

private lemma wheelFan_step {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n - 2)
    (h1 : IsThomassenReducible (wheelGraph n) (wheelFanW n k)
      (some ⟨0, by omega⟩ :: some ⟨1, by omega⟩ :: wheelFanRest n k)) :
    IsThomassenReducible (wheelGraph n) (wheelFanW n (k + 1))
      (some ⟨0, by omega⟩ :: some ⟨1, by omega⟩ :: wheelFanRest n (k + 1)) := by
  let vk : Option (Fin n) := some ⟨k, by omega⟩
  let vk1 : Option (Fin n) := some ⟨k + 1, by omega⟩
  have h2 : IsThomassenReducible (wheelGraph n) {none, vk, vk1} [none, vk, vk1] :=
    IsThomassenReducible.triangle none vk vk1 (by simp [vk]) (by simp [vk1]) fun h => by
      have := congrArg Fin.val (Option.some.inj h)
      dsimp only [vk, vk1] at this
      omega
  have hnodup : (some ⟨0, by omega⟩ :: some ⟨1, by omega⟩ :: wheelFanRest n (k + 1)).Nodup :=
    wheelList_nodup hn (by omega) none (by simp) (by simp) fun h => by
      obtain ⟨_, hEq, _, _⟩ := (wheelMkMid_mem (by omega) none).1 h
      cases hEq
  refine IsThomassenReducible.chordGlue h1 h2 hnodup ?_ ?_ trivial
    (fun _ hu _ hw => wheelFan_sep hn hkn hu hw) ?_ ?_ ?_ ?_
  · ext x
    cases x with
    | none => simp [none_mem_wheelFanW]
    | some i =>
      simp only [Finset.mem_union, some_mem_wheelFanW, Finset.mem_insert, Finset.mem_singleton,
        vk, vk1, Option.some.injEq, Fin.ext_iff, reduceCtorEq, false_or]
      omega
  · ext x
    cases x with
    | none => simp [none_mem_wheelFanW]
    | some i =>
      simp only [Finset.mem_inter, some_mem_wheelFanW, Finset.mem_insert, Finset.mem_singleton,
        vk, vk1, Option.some.injEq, Fin.ext_iff, reduceCtorEq, false_or]
      omega
  · intro x hx
    dsimp only [wheelFanRest] at hx ⊢
    rcases List.mem_append.1 hx with hxm | hxnone
    · refine List.mem_append.2 (Or.inl ?_)
      rw [Nat.add_sub_cancel, wheelMkMid_mem (by omega)]
      obtain ⟨i, rfl, h2, hlt⟩ := (wheelMkMid_mem (by omega) x).1 hxm
      exact ⟨i, rfl, h2, by omega⟩
    · exact List.mem_append.2 (Or.inr hxnone)
  · intro x hxW hxC
    exact False.elim (hxC ((wheelFan_mem hn hk1 (by omega) x).2 hxW))
  · intro x hx
    have hx_eq : x = vk1 := List.mem_singleton.1 hx
    subst hx_eq
    dsimp only [wheelFanRest]
    refine List.mem_append.2 (Or.inl ?_)
    rw [Nat.add_sub_cancel, wheelMkMid_mem (by omega)]
    exact ⟨⟨k + 1, by omega⟩, rfl, Nat.succ_le_succ hk1, Nat.lt_succ_self (k + 1)⟩
  · intro x hxW hxC
    rcases Finset.mem_insert.1 hxW with rfl | hxW'
    · exact False.elim (hxC List.mem_cons_self)
    · rcases Finset.mem_insert.1 hxW' with rfl | hx1
      · exact False.elim (hxC (List.mem_cons_of_mem _ List.mem_cons_self))
      · rw [Finset.mem_singleton.1 hx1] at hxC
        exact False.elim (hxC (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

private lemma wheelFan_isThomassenReducible {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) :
    IsThomassenReducible (wheelGraph n) (wheelFanW n k)
      (some ⟨0, by omega⟩ :: some ⟨1, by omega⟩ :: wheelFanRest n k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      let v0 : Option (Fin n) := some ⟨0, by omega⟩
      let v1 : Option (Fin n) := some ⟨1, by omega⟩
      have hW : wheelFanW n 1 = {v0, v1, none} := by
        ext x
        cases x with
        | none => simp [none_mem_wheelFanW]
        | some i =>
          rw [some_mem_wheelFanW]
          simp only [v0, v1, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
            Fin.ext_iff, reduceCtorEq, or_false]
          omega
      rw [hW]
      exact IsThomassenReducible.triangle v0 v1 none
        (fun h => by
          have := congrArg Fin.val (Option.some.inj h)
          dsimp only [v0, v1] at this
          omega)
        (by simp [v0]) (by simp [v1])
    · exact wheelFan_step hn (by omega) hkn (ih (by omega) (by omega))

private lemma wheelMkMid_getLast {n : ℕ} (hn : 3 ≤ n) :
    (some ⟨1, by omega⟩ :: wheelMkMid n (n - 3)).getLast (List.cons_ne_nil _ _) =
      some ⟨n - 2, by omega⟩ := by
  by_cases hn3 : n = 3
  · subst hn3
    rfl
  · have hm_eq : n - 3 = (n - 4) + 1 := by omega
    have hmid : wheelMkMid n (n - 3) = wheelMkMid n (n - 4) ++ [some ⟨n - 2, by omega⟩] := by
      dsimp only [wheelMkMid]
      rw [hm_eq, List.range_succ, List.map_append, List.map_singleton]
      have hlt : n - 4 + 2 < n := by omega
      simp only [hlt, ↓reduceDIte]
      have hval : n - 4 + 2 = n - 2 := by omega
      simp [hval]
    simp only [hmid, ← List.cons_append, List.getLast_append_singleton]

private lemma wheelGraph_adj_vLast {n : ℕ} (hn : 3 ≤ n) {w : Option (Fin n)}
    (hadj : (wheelGraph n).Adj (some ⟨n - 1, by omega⟩) w) :
    w = some ⟨0, by omega⟩ ∨ w = some ⟨n - 2, by omega⟩ ∨ w ∈ ([none] : List (Option (Fin n))) := by
  cases w with
  | none => exact Or.inr (Or.inr List.mem_cons_self)
  | some i =>
    have hadj' : (SimpleGraph.cycleGraph n).Adj ⟨n - 1, by omega⟩ i := hadj
    rw [cycleGraph_adj_iff_mod hn] at hadj'
    rcases hadj' with h1 | h2
    · dsimp only at h1
      have hEq : n - 1 + 1 = n := by omega
      rw [hEq, Nat.mod_self] at h1
      exact Or.inl (congrArg some (Fin.ext h1.symm))
    · dsimp only at h2
      rcases succ_mod_eq_cases i.isLt h2 with ⟨h1, _⟩ | ⟨_, h0⟩
      · exact Or.inr (Or.inl (congrArg some (Fin.ext (by
          dsimp only
          omega))))
      · omega

private lemma wheelGraph_isChoosable_five (n : ℕ) (hn : 3 ≤ n) :
    IsChoosable (wheelGraph n) 5 := by
  let v0 : Option (Fin n) := some ⟨0, by omega⟩
  let v1 : Option (Fin n) := some ⟨1, by omega⟩
  let vLast : Option (Fin n) := some ⟨n - 1, by omega⟩
  have hW_eq : insert vLast (wheelFanW n (n - 2)) = Finset.univ := by
    ext x
    cases x with
    | none => simp [none_mem_wheelFanW]
    | some i =>
      simp only [Finset.mem_insert, some_mem_wheelFanW, vLast, Option.some.injEq, Fin.ext_iff,
        Finset.mem_univ, iff_true]
      have := i.isLt
      omega
  have hC_nodup : (v0 :: v1 :: wheelMkMid n (n - 3) ++ [vLast]).Nodup :=
    wheelList_nodup hn (by omega) vLast
      (fun h => by
        have := congrArg Fin.val (Option.some.inj h)
        dsimp only [vLast] at this
        omega)
      (fun h => by
        have := congrArg Fin.val (Option.some.inj h)
        dsimp only [vLast] at this
        omega)
      fun h => by
        obtain ⟨i, hEq, _, hlt⟩ := (wheelMkMid_mem (by omega) vLast).1 h
        have := congrArg Fin.val (Option.some.inj hEq)
        dsimp only [vLast] at this
        omega
  have hNT_wheel : IsThomassenReducible (wheelGraph n) Finset.univ
      (v0 :: v1 :: wheelMkMid n (n - 3) ++ [vLast]) := by
    rw [← hW_eq]
    refine IsThomassenReducible.vertexDelete (U := [none]) ?_ ?_ hC_nodup
      (List.nodup_singleton _) ?_ ?_ ?_
    · simpa [wheelFanRest, show n - 2 - 1 = n - 3 by omega] using
        wheelFan_isThomassenReducible hn (by omega) le_rfl
    · rw [some_mem_wheelFanW]
      dsimp only
      omega
    · intro u hu
      rw [List.mem_singleton.1 hu]
      exact none_mem_wheelFanW n (n - 2)
    · intro u hu
      rw [List.mem_singleton.1 hu]
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
        not_or]
      refine ⟨by simp [v0], by simp [v1], ?_, by simp [vLast]⟩
      intro h
      obtain ⟨_, hEq, _, _⟩ := (wheelMkMid_mem (by omega) none).1 h
      cases hEq
    · intro w _ hadj
      rw [wheelMkMid_getLast hn]
      exact wheelGraph_adj_vLast hn hadj
  exact (isChoosable_five_and_boundary_three_of_isThomassenReducible le_rfl hNT_wheel).left

private lemma thomassen_glueTri {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {W W₂ : Finset V} {vᵢ vⱼ : V} {rest₂ : List V}
    (v₀ v₁ v₂ : V) (rest : List V)
    (h₂ : IsThomassenReducible G W₂ (vᵢ :: vⱼ :: rest₂))
    (h : v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₁ ≠ v₂ ∧
      (v₀ :: v₁ :: rest).Nodup ∧ ({v₀, v₁, v₂} : Finset V) ∪ W₂ = W ∧
      ({v₀, v₁, v₂} : Finset V) ∩ W₂ = {vᵢ, vⱼ} ∧ G.Adj vᵢ vⱼ ∧
      (∀ u ∈ ({v₀, v₁, v₂} : Finset V) \ {vᵢ, vⱼ}, ∀ w ∈ W₂ \ {vᵢ, vⱼ}, ¬ G.Adj u w) ∧
      v₂ ∈ rest ∧ (∀ x ∈ rest₂, x ∈ rest) ∧
      (∀ x ∈ W₂, x ∉ (vᵢ :: vⱼ :: rest₂) → x ∈ W ∧ x ∉ (v₀ :: v₁ :: rest))) :
    IsThomassenReducible G W (v₀ :: v₁ :: rest) := by
  rcases h with ⟨h₀₁, h₀₂, h₁₂, hnodup, hunion, hinter, hadj, hsep, hv₂, hC₂, hI₂⟩
  exact IsThomassenReducible.chordGlue
    (IsThomassenReducible.triangle v₀ v₁ v₂ h₀₁ h₀₂ h₁₂) h₂
    hnodup hunion hinter hadj hsep
    (fun _ hx => List.mem_singleton.1 hx ▸ hv₂)
    (fun x hx hnot => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
      rcases hnot with ⟨hn0, hn1, hn2⟩
      rcases hx with rfl | rfl | rfl
      · exact False.elim (hn0 rfl)
      · exact False.elim (hn1 rfl)
      · exact False.elim (hn2 rfl))
    hC₂ hI₂

private lemma thomassen_delVert {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {W W' : Finset V} {v₀ v₁ : V} (v : V) (tail U : List V)
    (hsub : IsThomassenReducible G W' (v₀ :: v₁ :: tail ++ U.reverse))
    (h : insert v W' = W ∧ v ∉ W' ∧ (v₀ :: v₁ :: tail ++ [v]).Nodup ∧
      U.Nodup ∧ (∀ u ∈ U, u ∈ W') ∧ (∀ u ∈ U, u ∉ (v₀ :: v₁ :: tail ++ [v])) ∧
      (∀ w ∈ W', G.Adj v w →
        w = v₀ ∨ w = (v₁ :: tail).getLast (List.cons_ne_nil v₁ tail) ∨ w ∈ U)) :
    IsThomassenReducible G W (v₀ :: v₁ :: tail ++ [v]) := by
  rcases h with ⟨hW, hv, hC, hU, hUsub, hUdisj, hNbh⟩
  rw [← hW]
  exact IsThomassenReducible.vertexDelete hsub hv hC hU hUsub hUdisj hNbh

/-- Concrete `5`-choosability witnesses for four specific graphs and families, not a general
planar `5`-choosability theorem: wheels `W_n` (`3 ≤ n`), the `4`-regular octahedron, and the
`5`-regular icosahedron via explicit `IsThomassenReducible` derivations (after `[Thomassen1994]`),
together with `K_{2, m}` directly from its `3`-choosability. Planarity is not defined or used
here (#13864). -/
theorem wheel_completeBipartite_octahedron_icosahedron_choosable :
    (∀ n : ℕ, 3 ≤ n → IsChoosable (wheelGraph n) 5) ∧
    (∀ m : ℕ, IsChoosable (completeBipartiteGraph (Fin 2) (Fin m)) 5) ∧
    IsChoosable octahedronGraph 5 ∧
    ((∀ v : Fin 12, icosahedronGraph.degree v = 5) ∧ IsChoosable icosahedronGraph 5) := by
  refine ⟨wheelGraph_isChoosable_five, ?_, ?_, ?_, ?_⟩
  · intro m L hL
    exact completeBipartiteGraph_two_isChoosable_three m L fun v => by
      have := hL v
      dsimp only at this ⊢
      omega
  · exact (isChoosable_five_and_boundary_three_of_isThomassenReducible le_rfl (show
      IsThomassenReducible octahedronGraph Finset.univ [0, 1, 2] from
      thomassen_delVert (2 : Fin 6) [] [4, 3]
        (thomassen_delVert (W := ({0, 1, 3, 4, 5} : Finset (Fin 6))) 4 [3] [5]
          (thomassen_glueTri (W := ({0, 1, 3, 5} : Finset (Fin 6))) 0 1 5 [3, 5]
            (IsThomassenReducible.triangle (1 : Fin 6) 5 3 (by decide) (by decide) (by decide))
            (by repeat first | refine ⟨by decide, ?_⟩ | decide))
          (by repeat first | refine ⟨by decide, ?_⟩ | decide))
        (by repeat first | refine ⟨by decide, ?_⟩ | decide))).left
  · decide
  · exact (isChoosable_five_and_boundary_three_of_isThomassenReducible le_rfl (show
      IsThomassenReducible icosahedronGraph Finset.univ [0, 1, 2] from
      thomassen_delVert (2 : Fin 12) [] [3, 7, 6]
        (thomassen_delVert (W := ({0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12)))
          3 [6, 7] [4, 8]
          (thomassen_delVert (W := ({0, 1, 4, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12)))
            4 [6, 7, 8] [5, 9]
            (thomassen_glueTri (W := ({0, 1, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12)))
              0 1 5 [6, 7, 8, 9, 5]
              (thomassen_delVert (W := ({1, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12)))
                6 [9, 8, 7] [10, 11]
                (thomassen_glueTri (W := ({1, 5, 7, 8, 9, 10, 11} : Finset (Fin 12)))
                  1 5 10 [9, 8, 7, 11, 10]
                  (thomassen_glueTri (W := ({5, 7, 8, 9, 10, 11} : Finset (Fin 12)))
                    5 10 9 [11, 7, 8, 9]
                    (thomassen_glueTri (W := ({7, 8, 9, 10, 11} : Finset (Fin 12)))
                      9 10 11 [11, 7, 8]
                      (thomassen_glueTri (W := ({7, 8, 9, 11} : Finset (Fin 12)))
                        9 11 8 [7, 8]
                        (IsThomassenReducible.triangle (11 : Fin 12) 8 7
                          (by decide) (by decide) (by decide))
                        (by repeat first | refine ⟨by decide, ?_⟩ | decide))
                      (by repeat first | refine ⟨by decide, ?_⟩ | decide))
                    (by repeat first | refine ⟨by decide, ?_⟩ | decide))
                  (by repeat first | refine ⟨by decide, ?_⟩ | decide))
                (by repeat first | refine ⟨by decide, ?_⟩ | decide))
              (by repeat first | refine ⟨by decide, ?_⟩ | decide))
            (by repeat first | refine ⟨by decide, ?_⟩ | decide))
          (by repeat first | refine ⟨by decide, ?_⟩ | decide))
        (by repeat first | refine ⟨by decide, ?_⟩ | decide))).left

end Cslib.Combinatorics.Choosability
