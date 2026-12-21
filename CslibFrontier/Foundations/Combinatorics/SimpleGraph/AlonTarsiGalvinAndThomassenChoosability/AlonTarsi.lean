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

import CslibFrontier.Foundations.Data.MvPolynomial.MonomialProd
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Alon–Tarsi Graph Polynomial and Orientation List Coloring

Purely algebraic and combinatorial formalization (zero `Real` dependency) of vertex list coloring,
graph orientations, the Alon–Tarsi polynomial method `[AlonTarsi1992]`, and its consequences for
bipartite graphs, `d`-degenerate graphs, cycles, and Cartesian grids.

## Main definitions

* `Cslib.Combinatorics.Choosability.IsProperListColoring`: proper vertex coloring respecting lists.
* `Cslib.Combinatorics.Choosability.IsSizeChoosable`, `IsChoosable`: variable-size and uniform
  vertex choosability.
* `Cslib.Combinatorics.Choosability.GraphOrientation`, `orientationPoly`, `eulerianSubdigraphs`,
  `evenEulerianCount`, `oddEulerianCount`: orientations, graph polynomials, and Eulerian
  subdigraph parity counts.

## Main results

* `Cslib.Combinatorics.Choosability.IsSizeChoosable.exists_listColoring`: polymorphic color-type
  lift from `ℕ` lists to any color type `α`.
* `Cslib.Combinatorics.Choosability.coeff_arcOutdeg_orientationPoly`: exact all-`CommRing`
  Alon–Tarsi coefficient identity.
* `Cslib.Combinatorics.Choosability.alon_tarsi_isSizeChoosable`: Alon–Tarsi orientation
  list-coloring theorem.
* `Cslib.Combinatorics.Choosability.bipartite_oddEulerianCount_eq_zero_and_choosable`:
  bipartite Alon–Tarsi corollary.
* `Cslib.Combinatorics.Choosability.isChoosable_of_degenerate`,
  `cycleGraph_even_isChoosable_two_and_odd_not`, `gridGraph_choosability`: choosability for
  degenerate graphs, cycles, and Cartesian grids.

## References

* [AlonTarsi1992]
* [ErdosRubinTaylor1979]
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Choosability

open scoped BigOperators

universe u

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

/-- Variable-size choosability is monotone in the list-size lower bound. -/
theorem IsSizeChoosable.mono {V : Type u} {G : SimpleGraph V} {f g : V → ℕ}
    (h : IsSizeChoosable G f) (hfg : ∀ v : V, f v ≤ g v) : IsSizeChoosable G g :=
  fun L hL => h L fun v => (hfg v).trans (hL v)

/-- Polymorphic color-type lift from `ℕ` lists to any color type `α`. -/
theorem IsSizeChoosable.exists_listColoring {V : Type u} [Finite V] {α : Type*}
    {G : SimpleGraph V} {f : V → ℕ} (h : IsSizeChoosable G f)
    (L : V → Finset α) (hL : ∀ v : V, f v ≤ (L v).card) :
    ∃ c : V → α, IsProperListColoring G L c := by
  classical
  have := Fintype.ofFinite V
  let U : Finset α := Finset.univ.biUnion L
  let e := Fintype.equivFin U
  let code (a : α) : ℕ := if ha : a ∈ U then (e ⟨a, ha⟩).val else 0
  have hinj : Set.InjOn code U := fun a ha b hb hEq => by
    simp only [code, Finset.mem_coe.mp ha, Finset.mem_coe.mp hb, ↓reduceDIte] at hEq
    exact congrArg Subtype.val (e.injective (Fin.ext hEq))
  obtain ⟨c', hc'mem, hc'adj⟩ := h (fun v => (L v).image code) fun v => by
    simpa [Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2
      (Finset.subset_biUnion_of_mem L (Finset.mem_univ v))))] using hL v
  choose c hcL hcc using fun v => Finset.mem_image.1 (hc'mem v)
  exact ⟨c, hcL, fun u v huv hEq => hc'adj u v huv (by rw [← hcc u, ← hcc v, hEq])⟩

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
    (D.arcFinset.filter fun e => e.fst = v).card = D.arcOutdeg v :=
  Finset.card_nbij' Prod.snd (v, ·)
    (fun _ he => by grind [arcFinset])
    (fun _ hw => by simpa [arcFinset] using hw)
    (fun _ he => Prod.ext (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2.symm rfl) (fun _ _ => rfl)

private lemma sum_neg_one_pow_card_eq_sub (R : Type*) [CommRing R] {α : Type*}
    (s : Finset (Finset α)) :
    ∑ H ∈ s, (-1 : R) ^ H.card =
      ((s.filter fun H => H.card % 2 = 0).card : R) -
        ((s.filter fun H => H.card % 2 = 1).card : R) := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun H => H.card % 2 = 0),
    show s.filter (fun H => ¬ H.card % 2 = 0) = s.filter (fun H => H.card % 2 = 1) from
      Finset.filter_congr fun _ _ => by omega,
    Finset.sum_congr rfl fun H hH => (Nat.even_iff.2 (Finset.mem_filter.1 hH).2).neg_one_pow,
    Finset.sum_congr rfl fun H hH => (Nat.odd_iff.2 (Finset.mem_filter.1 hH).2).neg_one_pow]
  simp [sub_eq_add_neg]

/-- Exact all-`CommRing` Alon–Tarsi coefficient identity (`[AlonTarsi1992]`): the coefficient of
`∏_v X_v ^ (arcOutdeg v)` in `orientationPoly R D` equals `#EE(D) - #EO(D)`. -/
theorem coeff_arcOutdeg_orientationPoly (R : Type*) [CommRing R] {V : Type u} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (D : GraphOrientation G) :
    (orientationPoly R D).coeff (Finsupp.equivFunOnFinite.symm D.arcOutdeg) =
      (evenEulerianCount D : R) - (oddEulerianCount D : R) := by
  rw [orientationPoly, Finset.prod_sub, MvPolynomial.coeff_sum,
    Finset.sum_congr rfl (g := fun H => if H ∈ eulerianSubdigraphs D then (-1 : R) ^ H.card else 0)
      fun H hH => ?_,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 (show eulerianSubdigraphs D ⊆ D.arcFinset.powerset from
      Finset.filter_subset _ _),
    sum_neg_one_pow_card_eq_sub, evenEulerianCount, oddEulerianCount]
  rw [mul_assoc, MvPolynomial.prod_X_eq_monomial_count, MvPolynomial.prod_X_eq_monomial_count,
    MvPolynomial.monomial_mul_monomial, mul_one, ← map_one MvPolynomial.C, ← map_neg, ← map_pow,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, mul_ite, mul_one, mul_zero]
  refine if_congr (eq_comm.trans (Finsupp.ext_iff.trans ?_)) rfl rfl
  simp only [add_apply, eulerianSubdigraphs, Finset.mem_filter, hH, true_and]
  refine forall_congr' fun v => ?_
  change ((D.arcFinset \ H).filter (·.fst = v)).card + (H.filter (·.snd = v)).card =
      D.arcOutdeg v ↔ _
  have hsplit : ((D.arcFinset \ H).filter (·.fst = v)).card + (H.filter (·.fst = v)).card =
      D.arcOutdeg v := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.sdiff_disjoint),
      ← Finset.filter_union, Finset.sdiff_union_of_subset (Finset.mem_powerset.1 hH),
      D.card_arcFinset_filter_fst]
  omega

/-- Alon–Tarsi orientation list-coloring theorem (`[AlonTarsi1992]`): if an orientation `D` of `G`
has `evenEulerianCount D ≠ oddEulerianCount D`, then `G` is `(D.arcOutdeg + 1)`-choosable. -/
theorem alon_tarsi_isSizeChoosable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : GraphOrientation G) (hne : evenEulerianCount D ≠ oddEulerianCount D) :
    IsSizeChoosable G fun v => D.arcOutdeg v + 1 := fun L hL => by
  let t : V →₀ ℕ := Finsupp.equivFunOnFinite.symm D.arcOutdeg
  have ht : (orientationPoly ℤ D).coeff t ≠ 0 :=
    (coeff_arcOutdeg_orientationPoly ℤ D).symm ▸ sub_ne_zero.2 (Nat.cast_injective.ne hne)
  have ht_deg : t.degree = D.arcFinset.card := by
    rw [Finsupp.degree_apply,
      Finset.sum_subset (Finset.subset_univ _) fun _ _ hv => Finsupp.notMem_support_iff.1 hv,
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) fun _ _ => Finset.mem_univ _]
    exact Finset.sum_congr rfl fun v _ => (D.card_arcFinset_filter_fst v).symm
  have ht' : (orientationPoly ℤ D).totalDegree = t.degree :=
    le_antisymm ((by unfold orientationPoly; total_degree :
        (orientationPoly ℤ D).totalDegree ≤ _).trans_eq ht_deg.symm)
      (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 ht))
  obtain ⟨s, hsS, hsP⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero _ t ht ht'
    (fun v => (L v).map ⟨Nat.cast, Nat.cast_injective⟩)
    fun v => (Finset.card_map _).symm ▸ Nat.lt_of_succ_le (hL v)
  choose c hcL hcs using fun v => Finset.mem_map.1 (hsS v)
  refine ⟨c, hcL, fun u v huv hceq => hsP ?_⟩
  rw [orientationPoly, map_prod]
  exact ((D.adj_iff_arc u v).1 huv).elim
    (fun h => Finset.prod_eq_zero (i := (u, v)) (by simp [GraphOrientation.arcFinset, h])
      (by simp [← hcs u, ← hcs v, hceq]))
    (fun h => Finset.prod_eq_zero (i := (v, u)) (by simp [GraphOrientation.arcFinset, h])
      (by simp [← hcs u, ← hcs v, hceq]))

/-- Every orientation of a finite bipartite graph has `oddEulerianCount D = 0` and
`1 ≤ evenEulerianCount D`, hence is `(D.arcOutdeg + 1)`-choosable (`[AlonTarsi1992]`). -/
theorem bipartite_oddEulerianCount_eq_zero_and_choosable {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) (D : GraphOrientation G) :
    oddEulerianCount D = 0 ∧ 1 ≤ evenEulerianCount D ∧
      IsSizeChoosable G fun v => D.arcOutdeg v + 1 := by
  obtain ⟨col⟩ := hbip
  have heven : ∀ H ∈ eulerianSubdigraphs D, H.card % 2 = 0 := fun H hH => by
    obtain ⟨hHS, hbal⟩ := Finset.mem_filter.1 hH
    let V0 : Finset V := Finset.univ.filter (col · = 0)
    have hadj {e : V × V} (he : e ∈ H) : col e.1 ≠ col e.2 :=
      col.valid <| (D.adj_iff_arc ..).2
        (.inl (Finset.mem_filter.1 (Finset.mem_powerset.1 hHS he)).2)
    have heq : (H.filter (·.1 ∈ V0)).card = (H.filter (·.2 ∈ V0)).card := by
      rw [← Finset.sum_card_fiberwise_eq_card_filter, ← Finset.sum_card_fiberwise_eq_card_filter]
      exact Finset.sum_congr rfl fun v _ => hbal v
    have hmem0 (v : V) : v ∈ V0 ↔ col v = 0 := by simp [V0]
    have hcard : H.card = (H.filter (·.1 ∈ V0)).card + (H.filter (·.2 ∈ V0)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun e he h1 h2 =>
          hadj he (((hmem0 _).1 h1).trans ((hmem0 _).1 h2).symm)),
        ← Finset.filter_or, Finset.filter_true_of_mem fun e he => by
          have := hadj he
          simpa only [hmem0] using (show col e.1 = 0 ∨ col e.2 = 0 by omega)]
    omega
  have hodd : oddEulerianCount D = 0 := Finset.card_eq_zero.2 <|
    Finset.filter_eq_empty_iff.2 fun H hH => by have := heven H hH; omega
  have hev : 1 ≤ evenEulerianCount D := Finset.card_pos.2 ⟨∅, by simp [eulerianSubdigraphs]⟩
  exact ⟨hodd, hev, alon_tarsi_isSizeChoosable D (by omega)⟩

private def rankOrientation {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj]
    (rank : V → ℕ) (hInj : Function.Injective rank) : GraphOrientation G where
  arc u v := decide (G.Adj u v ∧ rank v < rank u)
  arc_irrefl _ := by simp
  arc_antisymm _ _ h := by
    have := (of_decide_eq_true h).2
    simp only [decide_eq_false_iff_not, not_and]
    intro _
    omega
  adj_iff_arc u v := by
    simp only [decide_eq_true_eq]
    refine ⟨fun huv => ?_, fun h => h.elim And.left fun h => h.1.symm⟩
    rcases lt_or_gt_of_ne (hInj.ne (G.ne_of_adj huv)) with hlt | hgt
    · exact Or.inr ⟨huv.symm, hlt⟩
    · exact Or.inl ⟨huv, hgt⟩

/-- Every `d`-degenerate finite graph is `(d + 1)`-choosable. -/
theorem isChoosable_of_degenerate {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (rank : V → ℕ) (hInj : Function.Injective rank)
    (hdeg : ∀ v : V, (Finset.univ.filter fun u : V => G.Adj v u ∧ rank u < rank v).card ≤ d) :
    IsChoosable G (d + 1) := by
  classical
  let D := rankOrientation G rank hInj
  have heul_eq : eulerianSubdigraphs D = {∅} := Finset.ext fun H =>
    ⟨fun hH => Finset.mem_singleton.2 <| by_contra fun hne => by
      obtain ⟨hHS, hbal⟩ := Finset.mem_filter.1 hH
      obtain ⟨_, hvS, hvmin⟩ := Finset.exists_min_image (H.image Prod.fst) rank
        ((Finset.ne_empty_iff_nonempty.1 hne).image _)
      obtain ⟨e, heH, rfl⟩ := Finset.mem_image.1 hvS
      have hlt := (of_decide_eq_true (Finset.mem_filter.1 (Finset.mem_powerset.1 hHS heH)).2).2
      obtain ⟨e', he'⟩ := Finset.card_pos.1 <|
        (hbal e.2).symm ▸ Finset.card_pos.2 ⟨e, by simp [heH]⟩
      obtain ⟨he'H, he'1⟩ := Finset.mem_filter.1 he'
      have := hvmin e.2 (Finset.mem_image.2 ⟨e', he'H, he'1⟩)
      omega,
     fun h => by simp [Finset.mem_singleton.1 h, eulerianSubdigraphs]⟩
  exact (alon_tarsi_isSizeChoosable D (by
    simp [evenEulerianCount, oddEulerianCount, heul_eq, Finset.filter_singleton])).mono fun v =>
      Nat.add_le_add_right (by
        simpa only [GraphOrientation.arcOutdeg, D, rankOrientation, decide_eq_true_eq]
          using hdeg v) 1

private lemma cycleGraph_even_isChoosable_two {m : ℕ} (hm : 2 ≤ m) :
    IsChoosable (SimpleGraph.cycleGraph (2 * m)) 2 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have h1val : (1 : Fin (2 * m)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hsucc (a b : Fin (2 * m)) : b = a + 1 ↔ (b - a).val = 1 :=
    ⟨fun h => by rw [h, add_sub_cancel_left, h1val], fun h => by
      simpa [add_comm] using eq_add_of_sub_eq (Fin.ext (h.trans h1val.symm))⟩
  let D : GraphOrientation (SimpleGraph.cycleGraph (2 * m)) :=
    { arc := fun u v => decide (v = u + 1)
      arc_irrefl := fun v => decide_eq_false fun h => by
        have := (hsucc v v).1 h
        simp at this
      arc_antisymm := fun u v h => decide_eq_false fun h' => by
        have h1v := congrArg Fin.val (of_decide_eq_true h)
        have h2v := congrArg Fin.val h'
        simp only [Fin.val_add_eq_ite, h1val] at h1v h2v
        split_ifs at h1v h2v <;> omega
      adj_iff_arc := fun u v => by
        rw [SimpleGraph.cycleGraph_adj', decide_eq_true_eq, decide_eq_true_eq,
          hsucc, hsucc, or_comm] }
  exact (bipartite_oddEulerianCount_eq_zero_and_choosable
    (SimpleGraph.IsBipartite.cycleGraph_of_even (even_two_mul m)) D).2.2.mono fun v => by
      simp [GraphOrientation.arcOutdeg, D, Finset.filter_eq']

private lemma cycleGraph_odd_not_isChoosable_two {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsChoosable (SimpleGraph.cycleGraph (2 * m + 1)) 2 := fun hch => by
  obtain ⟨c, _, hcadj⟩ :=
    hch.exists_listColoring (α := Fin 2) (fun _ => Finset.univ) fun _ => by simp
  have hle := (SimpleGraph.Coloring.mk c fun huv => hcadj _ _ huv).colorable.chromaticNumber_le
  rw [SimpleGraph.chromaticNumber_cycleGraph_of_odd (2 * m + 1) (by omega) ⟨m, rfl⟩] at hle
  exact absurd hle (by decide)

private lemma cycleGraph_odd_isChoosable_three {m : ℕ} (hm : 2 ≤ m) :
    IsChoosable (SimpleGraph.cycleGraph (2 * m + 1)) 3 := by
  classical
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  have h1val : (1 : Fin (2 * m + 1)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  refine isChoosable_of_degenerate (SimpleGraph.cycleGraph (2 * m + 1)) Fin.val
    Fin.val_injective (d := 2) fun v =>
      (Finset.card_le_card (t := {v - 1, v + 1}) fun u hu => ?_).trans Finset.card_le_two
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact (SimpleGraph.cycleGraph_adj'.1 (Finset.mem_filter.1 hu).2.1).imp
    (fun h => eq_sub_of_add_eq' (eq_add_of_sub_eq (Fin.ext (h.trans h1val.symm))).symm)
    (fun h => by simpa [add_comm] using eq_add_of_sub_eq (Fin.ext (h.trans h1val.symm)))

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
    (fun p => (finProdFinEquiv p).val) (Fin.val_injective.comp finProdFinEquiv.injective) (d := 2)
    fun p => (Finset.card_le_card (t :=
      {⟨p.1, ⟨p.2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2.isLt⟩⟩,
       ⟨⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.1.isLt⟩, p.2⟩}) fun u hu => ?_).trans
      Finset.card_le_two
  obtain ⟨hadj, hlt⟩ := (Finset.mem_filter.1 hu).2
  change u.2.val + r * u.1.val < p.2.val + r * p.1.val at hlt
  rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at hadj
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
  rcases hadj with ⟨h2 | h2, h1⟩ | ⟨h2 | h2, h1⟩
  · rw [← h2, mul_add, mul_one] at hlt
    omega
  · exact Or.inr ⟨by omega, congrArg Fin.val h1.symm⟩
  · grind [Fin.ext_iff]
  · exact Or.inl ⟨congrArg Fin.val h1.symm, by omega⟩

private lemma gridGraph_two_not_isChoosable_two {r : ℕ} (hr3 : 3 ≤ r) :
    ¬ IsChoosable ((SimpleGraph.pathGraph 2).boxProd (SimpleGraph.pathGraph r)) 2 := fun hch => by
  let L (p : Fin 2 × Fin r) : Finset ℕ := match p.1.val, p.2.val with
    | 0, 0 => {1, 3} | 0, 1 => {1, 2} | 0, 2 => {2, 4}
    | 1, 0 => {2, 3} | 1, 1 => {1, 2} | 1, 2 => {1, 4} | _, _ => {0, 1}
  obtain ⟨c, hcmem, hcadj⟩ := hch L fun ⟨⟨i, _⟩, ⟨j, _⟩⟩ => by
    rcases i with _ | _ | _ <;> rcases j with _ | _ | _ | _ <;> simp [L]
  let pt (i : Fin 2) (j : Fin 3) : Fin 2 × Fin r := (i, ⟨j.val, by omega⟩)
  have hmem (i : Fin 2) (j : Fin 3) := hcmem (pt i j)
  have hrow (i : Fin 2) {j₁ j₂ : Fin 3} (hj : j₁.val + 1 = j₂.val) : c (pt i j₁) ≠ c (pt i j₂) :=
    hcadj _ _ (.inr ⟨SimpleGraph.pathGraph_adj.2 (.inl hj), rfl⟩)
  have hcol (j : Fin 3) : c (pt 0 j) ≠ c (pt 1 j) :=
    hcadj _ _ (.inl ⟨SimpleGraph.pathGraph_adj.2 (.inl rfl), rfl⟩)
  grind [hmem 0 0, hmem 0 1, hmem 0 2, hmem 1 0, hmem 1 1, hmem 1 2, hcol 0, hcol 1, hcol 2,
    hrow 0 (j₁ := 0) (j₂ := 1) rfl, hrow 0 (j₁ := 1) (j₂ := 2) rfl,
    hrow 1 (j₁ := 0) (j₂ := 1) rfl, hrow 1 (j₁ := 1) (j₂ := 2) rfl]

private lemma gridGraph_two_isChoosable_two {r : ℕ} (hr2 : r ≤ 2) :
    IsChoosable ((SimpleGraph.pathGraph 2).boxProd (SimpleGraph.pathGraph r)) 2 := by
  match r with
  | 0 => exact fun _ _ => ⟨fun p => p.2.elim0, fun p => p.2.elim0, fun p _ _ => p.2.elim0⟩
  | 1 =>
    classical
    exact isChoosable_of_degenerate _ (fun p => p.1.val)
      (fun p q h => Prod.ext (Fin.ext h) (Fin.ext (by omega))) (d := 1) fun p =>
      (Finset.card_le_card (t := {(0, 0)}) fun u hu => by
        have := (Finset.mem_filter.1 hu).2.2
        simp only [Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
        omega).trans_eq (Finset.card_singleton _)
  | 2 =>
    intro L hL
    let e : Fin 2 × Fin 2 ≃ Fin 4 :=
      { toFun := fun | (0, 0) => 0 | (0, 1) => 1 | (1, 1) => 2 | (1, 0) => 3
        invFun := fun | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 1) | 3 => (1, 0)
        left_inv := by decide
        right_inv := by decide }
    obtain ⟨c, hcmem, hcadj⟩ := cycleGraph_even_isChoosable_two (m := 2) le_rfl
      (fun w => L (e.symm w)) fun w => hL (e.symm w)
    refine ⟨fun v => c (e v), fun v => by simpa using hcmem (e v),
      fun u v huv => hcadj (e u) (e v) ?_⟩
    rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at huv
    rw [SimpleGraph.cycleGraph_adj]
    revert u v huv
    decide
  | _ + 3 => omega

/-- Every `m × r` grid `pathGraph m □ pathGraph r` is `3`-choosable, while `P_2 □ P_r` is
`2`-choosable iff `r ≤ 2`. -/
theorem gridGraph_choosability (m r : ℕ) :
    IsChoosable ((SimpleGraph.pathGraph m).boxProd (SimpleGraph.pathGraph r)) 3 ∧
      (IsChoosable ((SimpleGraph.pathGraph 2).boxProd (SimpleGraph.pathGraph r)) 2 ↔ r ≤ 2) :=
  ⟨gridGraph_isChoosable_three m r,
    ⟨fun h => by_contra fun hgt => gridGraph_two_not_isChoosable_two (by omega) h,
     gridGraph_two_isChoosable_two⟩⟩

end Cslib.Combinatorics.Choosability
