/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Matroid.NashWilliamsAndRadoTransversal.Defs

import CslibFrontier.Algorithms.Lean.Matroid.Intersection
import CslibFrontier.Algorithms.Lean.Matroid.Union
import CslibFrontier.Foundations.Combinatorics.Matroid.Graphic
import CslibFrontier.Foundations.Combinatorics.Matroid.NashWilliamsAndRadoTransversal.GraphPartitions
import CslibFrontier.Foundations.Combinatorics.Matroid.NashWilliamsAndRadoTransversal.WeightOpt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frank's Pure-`ℤ` Weighted Matroid Intersection Duality, Rado's Transversal Theorem,
and Nash-Williams's Spanning-Tree Packing and Exact Graph Arboricity Theorems

Strictly zero-`Real` (`assert_not_exists Real`), zero-LP matroid and finite-graph min–max duality
theorems over `ℕ`, `ℕ∞`, and `ℤ`, stated directly on Mathlib's `Matroid` (with arbitrary ground set
`M.E`; elements outside `M.E` lie in no independent set and behave as loops) and `SimpleGraph`.

Core public definitions (`IsWeightOpt`, `IsCardWeightOpt`, `maxIndepWeight`, `partitionCrossEdges`,
`inducedEdgeFinset`, `graphArboricity`) are re-exported from
`NashWilliamsAndRadoTransversal.Defs`; pure-`Foundations` support lemmas live in the privately
imported submodules `NashWilliamsAndRadoTransversal.WeightOpt` and
`NashWilliamsAndRadoTransversal.GraphPartitions`.

## Main results

* `Cslib.Combinatorics.MatroidDuality.frank_card_weighted_matroid_intersection`,
  `Cslib.Combinatorics.MatroidDuality.frank_weighted_matroid_intersection`,
  `Cslib.Combinatorics.MatroidDuality.frank_maxWeight_eq_min_optSum`: fixed-cardinality and
  unconstrained pure-`ℤ` weight splitting and strong integer min–max duality ([Frank1981];
  [Edmonds1970]; [Krogdahl1977]; [Schrijver2003]).
* `Cslib.Combinatorics.MatroidDuality.rado_partial_transversal_minmax`,
  `Cslib.Combinatorics.MatroidDuality.rado_transversal_iff`,
  `Cslib.Combinatorics.MatroidDuality.rado_weighted_transversal_duality`: Rado–Ore defect
  min–max, Rado's transversal `iff` criterion, and pure-`ℤ` weighted Rado transversal potential
  duality ([Rado1942]; [Ore1955]; [Frank1981]; [Schrijver2003]).
* `Cslib.Combinatorics.MatroidDuality.nash_williams_spanning_tree_packing_iff`,
  `Cslib.Combinatorics.MatroidDuality.tutte_nash_williams_of_two_mul_edgeCut_le`,
  `Cslib.Combinatorics.MatroidDuality.spanning_tree_packing_completeGraph_iff`: simple-graph
  Nash-Williams–Tutte tree-packing `iff`, `2k`-edge-connected corollary, and `K_n` threshold
  `k ≤ n / 2` ([NashWilliams1961]; [Tutte1961]; [Edmonds1965Lehman]).
* `Cslib.Combinatorics.MatroidDuality.nash_williams_arboricity_iff`,
  `Cslib.Combinatorics.MatroidDuality.graphArboricity_le_iff`,
  `Cslib.Combinatorics.MatroidDuality.graphArboricity_completeGraph`,
  `Cslib.Combinatorics.MatroidDuality.graphArboricity_completeBipartiteGraph`,
  `Cslib.Combinatorics.MatroidDuality.graphArboricity_le_three_of_planar_density`: Nash-Williams
  exact graph arboricity `iff` and closed-form evaluations for complete, complete bipartite, and
  planar-density graphs ([NashWilliams1964]).

## References

(Publication metadata and DOIs are verified in `references.bib`; exact internal theorem numbers and
page locators inside paywalled primary PDFs have not been directly inspected and are marked
`unverified` in the results registry.)

* [J. Edmonds, *Lehman's Switching Game and a Theorem of Tutte and
  Nash-Williams*][Edmonds1965Lehman] (*J. Res. Nat. Bur. Standards Sect. B* 69B(1–2), 1965,
  pp. 73–77)
* [J. Edmonds, *Submodular Functions, Matroids, and Certain Polyhedra*][Edmonds1970]
* [A. Frank, *A Weighted Matroid Intersection Algorithm*][Frank1981] (*J. Algorithms* 2(4), 1981,
  pp. 328–336)
* [S. Krogdahl, *The Dependence Graph for Bases in Matroids*][Krogdahl1977] (*Discrete Math.*
  19(1), 1977, pp. 47–59)
* [C. St. J. A. Nash-Williams, *Edge-Disjoint Spanning Trees of Finite Graphs*][NashWilliams1961]
  (*J. London Math. Soc.* s1-36(1), 1961, pp. 445–450)
* [C. St. J. A. Nash-Williams, *Decomposition of Finite Graphs into Forests*][NashWilliams1964]
  (*J. London Math. Soc.* s1-39(1), 1964, p. 12)
* [Ø. Ore, *Graphs and Matching Theorems*][Ore1955] (*Duke Math. J.* 22, 1955, pp. 625–639)
* [R. Rado, *A Theorem on Independence Relations*][Rado1942] (*Quart. J. Math.* os-13(1), 1942,
  pp. 83–89)
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003]
* [W. T. Tutte, *On the Problem of Decomposing a Graph into n Connected Factors*][Tutte1961]
  (*J. London Math. Soc.* s1-36(1), 1961, pp. 221–230)
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.MatroidDuality

open scoped BigOperators symmDiff
open Cslib.ForMathlib.SimpleGraph (cycleMatroid cycleMatroid_ground cycleMatroid_eRk)
open Cslib.Algorithms.Lean.Matroid (IsCommonIndep card_exchange indep_exchange_chain IsExchSource
  IsExchSink IsExchArc IsExchWalk IsExchAugWalk isExchWalk_parity isExchArc_swap
  symmDiff_of_alt_walk exists_separator_of_not_exists_exchAugWalk unitPartitionMatroid
  unitPartitionMatroid_indep_iff unitPartitionMatroid_eRk exists_commonIndep_card_eq_eRk_add_eRk
  exists_disjoint_isBase_iff exists_partition_indep_const_iff)

universe u v

/-! ### Krogdahl sorted exchange and weighted exchange walks -/

section WalkCosts

private theorem exists_min_bdd_pair {α : Type*} (P : α → Prop) (f : α → ℤ) (g : α → ℕ)
    (lb : ℤ) (hne : ∃ a, P a) (hlb : ∀ a, P a → lb ≤ f a) :
    ∃ a, P a ∧ (∀ b, P b → f a ≤ f b) ∧ (∀ b, P b → f b = f a → g a ≤ g b) := by
  let key (x : α) : ℕ ×ₗ ℕ := toLex ((f x - lb).toNat, g x)
  obtain ⟨a, ha, hmin⟩ := (InvImage.wf key wellFounded_lt).has_min {x | P x} hne
  refine ⟨a, ha, fun b hb => by_contra fun h => ?_, fun b hb heq => by_contra fun h => ?_⟩
  · have h1 := hlb b hb
    exact hmin b hb (Prod.Lex.toLex_lt_toLex.mpr (.inl (by omega)))
  · exact hmin b hb (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨by rw [heq], by omega⟩))

private theorem krogdahl_weighted_sorted_exchange {E : Type u} [DecidableEq E]
    (M : Matroid E) (u : E → ℤ) {I : Finset E}
    {y₀ : E} (hy₀_ind : M.Indep ((insert y₀ I : Finset E) : Set E))
    (hswap_le : ∀ x ∈ I, ∀ y ∉ I,
      M.Indep ((insert y (I.erase x) : Finset E) : Set E) → u y ≤ u x)
    {t : ℕ} (x y : Fin t → E) (hx_inj : Function.Injective x) (hy_inj : Function.Injective y)
    (hxI : ∀ i : Fin t, x i ∈ I) (hy_not : ∀ i : Fin t, y i ∉ insert y₀ I)
    (hy_dep : ∀ i : Fin t, ¬ M.Indep ((insert (y i) I : Finset E) : Set E))
    (hdiag : ∀ i : Fin t, M.Indep ((insert (y i) (I.erase (x i)) : Finset E) : Set E))
    (htight : ∀ i : Fin t, u (x i) = u (y i))
    (hno_zero_chord : ∀ i j : Fin t, u (x i) = u (x j) → i < j →
      ¬ M.Indep ((insert (y j) (I.erase (x i)) : Finset E) : Set E)) :
    M.Indep (((insert y₀ I \ Finset.univ.image x) ∪ Finset.univ.image y : Finset E) : Set E) := by
  let key (i : Fin t) : ℤ ×ₗ ℕ := toLex (u (x i), i.val)
  have hkey_inj : Function.Injective key := fun _ _ hab =>
    Fin.ext (congrArg (fun p : ℤ ×ₗ ℕ => (ofLex p).2) hab)
  let π : Equiv.Perm (Fin t) := Tuple.sort key
  have hπ_mono : StrictMono (key ∘ π) :=
    (Tuple.monotone_sort key).strictMono_of_injective (hkey_inj.comp π.injective)
  have himg_comp (f : Fin t → E) : Finset.univ.image (f ∘ π) = Finset.univ.image f := by
    rw [← Finset.image_image, Finset.image_univ_of_surjective π.surjective]
  have hchord : ∀ a b : Fin t, a < b →
      ¬ M.Indep ((insert (y (π b)) (I.erase (x (π a))) : Finset E) : Set E) := by
    intro a b hab hind
    have hsw := htight (π b) ▸ hswap_le (x (π a)) (hxI (π a)) (y (π b))
      (fun h => hy_not (π b) (Finset.mem_insert_of_mem h)) hind
    rcases Prod.Lex.toLex_lt_toLex.mp (hπ_mono hab) with hlt | ⟨hw_eq, htie⟩
    · omega
    · exact hno_zero_chord (π a) (π b) hw_eq htie hind
  simpa only [himg_comp] using indep_exchange_chain (x := x ∘ π) (y := y ∘ π) hy₀_ind
    (fun a => hxI (π a)) (hx_inj.comp π.injective) (fun a => hy_not (π a))
    (hy_inj.comp π.injective) (fun a => hy_dep (π a)) (fun a => hdiag (π a)) hchord

private theorem take_succ_ne_nil {α : Type*} {p : List α} {j : ℕ} (hj : j < p.length) :
    p.take (j + 1) ≠ [] :=
  List.ne_nil_of_length_pos (List.length_take.symm ▸ Nat.lt_min.mpr ⟨Nat.succ_pos j, by omega⟩)

private theorem drop_ne_nil {α : Type*} {p : List α} {j : ℕ} (hj : j < p.length) :
    p.drop j ≠ [] :=
  mt List.drop_eq_nil_iff.mp (by omega)

private theorem getLast_take_succ {α : Type*} {p : List α} {j : ℕ} (hj : j < p.length) :
    (p.take (j + 1)).getLast (take_succ_ne_nil hj) = p[j]'hj := by
  simp [List.getLast_eq_getElem, Nat.min_eq_left (Nat.succ_le_of_lt hj)]

private theorem isChain_append_of_arc {α : Type*} {R : α → α → Prop} {p q : List α}
    (hp : List.IsChain R p) (hq : List.IsChain R q)
    (hpne : p ≠ []) (hqne : q ≠ []) (harc : R (p.getLast hpne) (q.head hqne)) :
    List.IsChain R (p ++ q) :=
  List.IsChain.append hp hq fun _ hx _ hy => by
    rw [Option.mem_def, List.getLast?_eq_some_getLast hpne, Option.some.injEq] at hx
    rw [Option.mem_def, List.head?_eq_some_head hqne, Option.some.injEq] at hy
    exact hx ▸ hy ▸ harc

variable {E : Type u} [DecidableEq E]

private def exchArcCost (I : Finset E) (w₁ w₂ : E → ℤ) (u v : E) : ℤ :=
  if u ∈ I then w₁ u - w₁ v else w₂ v - w₂ u

private def walkArcCost (I : Finset E) (w₁ w₂ : E → ℤ) : List E → ℤ
  | [] | [_] => 0
  | u :: v :: t => exchArcCost I w₁ w₂ u v + walkArcCost I w₁ w₂ (v :: t)

private def srcCost (I : Finset E) (w₁ w₂ : E → ℤ) : List E → ℤ
  | [] => 0
  | y :: t => -w₁ y + walkArcCost I w₁ w₂ (y :: t)

private def augCost (I : Finset E) (w₁ w₂ : E → ℤ) (p : List E) : ℤ :=
  srcCost I w₁ w₂ p - (p.getLast?.map w₂).getD 0

private theorem srcCost_eq (I : Finset E) (w₁ w₂ : E → ℤ) {p : List E} (hne : p ≠ []) :
    srcCost I w₁ w₂ p = -w₁ (p.head hne) + walkArcCost I w₁ w₂ p :=
  match p, hne with | _ :: _, _ => rfl

private theorem augCost_eq (I : Finset E) (w₁ w₂ : E → ℤ) {p : List E} (hne : p ≠ []) :
    augCost I w₁ w₂ p = srcCost I w₁ w₂ p - w₂ (p.getLast hne) := by
  simp [augCost, List.getLast?_eq_some_getLast hne]

private theorem walkArcCost_append_cons (I : Finset E) (w₁ w₂ : E → ℤ)
    {p : List E} (hne : p ≠ []) (v : E) (t : List E) :
    walkArcCost I w₁ w₂ (p ++ v :: t) =
      walkArcCost I w₁ w₂ p + exchArcCost I w₁ w₂ (p.getLast hne) v +
        walkArcCost I w₁ w₂ (v :: t) := by
  match p with
  | [] => exact absurd rfl hne
  | [_] => simp [walkArcCost]
  | _ :: w :: rest =>
    have ih := walkArcCost_append_cons I w₁ w₂ (List.cons_ne_nil w rest) v t
    simp only [List.cons_append, walkArcCost, List.getLast_cons (List.cons_ne_nil w rest)] at ih ⊢
    linarith

private theorem srcCost_take_add_drop (I : Finset E) (w₁ w₂ : E → ℤ)
    {p : List E} {j : ℕ} (hj : j < p.length) :
    srcCost I w₁ w₂ p = srcCost I w₁ w₂ (p.take (j + 1)) + walkArcCost I w₁ w₂ (p.drop j) := by
  match j, p with
  | 0, [] => exact absurd hj (Nat.not_lt_zero _)
  | 0, _ :: _ => simp [srcCost, walkArcCost]
  | k + 1, p =>
    have hne := take_succ_ne_nil (p := p) (j := k) (by omega)
    have h1 := walkArcCost_append_cons I w₁ w₂ hne (p[k + 1]'hj) (p.drop (k + 2))
    have h2 := walkArcCost_append_cons I w₁ w₂ hne (p[k + 1]'hj) []
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop] at h1
    rw [← List.take_succ_eq_append_getElem hj, walkArcCost, add_zero] at h2
    rw [srcCost_eq I w₁ w₂ (List.ne_nil_of_length_pos (by omega)),
      srcCost_eq I w₁ w₂ (take_succ_ne_nil hj), List.head_take]
    linarith

private theorem srcCost_take_succ (I : Finset E) (w₁ w₂ : E → ℤ)
    {p : List E} {r : ℕ} (hr : r + 1 < p.length) :
    srcCost I w₁ w₂ (p.take (r + 2)) =
      srcCost I w₁ w₂ (p.take (r + 1)) +
        exchArcCost I w₁ w₂ (p[r]'(by omega)) (p[r + 1]'hr) := by
  have hne := take_succ_ne_nil (p := p) (j := r) (by omega)
  have h := walkArcCost_append_cons I w₁ w₂ hne (p[r + 1]'hr) []
  rw [← List.take_succ_eq_append_getElem hr, getLast_take_succ (by omega), walkArcCost,
    add_zero] at h
  rw [srcCost_eq I w₁ w₂ (take_succ_ne_nil hr), srcCost_eq I w₁ w₂ hne,
    List.head_take, List.head_take]
  linarith

end WalkCosts

section ExchangeWalks

variable {E : Type u} [Fintype E] [DecidableEq E]

private def SrcWalk (M₁ M₂ : Matroid E) (I : Finset E) (v : E) (q : List E) : Prop :=
  ∃ hne : q ≠ [], IsExchSource M₁ Finset.univ I (q.head hne) ∧
    q.getLast hne = v ∧ List.IsChain (IsExchArc M₁ M₂ Finset.univ I) q

private structure IsMinAugWalk (M₁ M₂ : Matroid E) (I : Finset E) (w₁ w₂ : E → ℤ)
    (p : List E) : Prop where
  aug : IsExchAugWalk M₁ M₂ Finset.univ I p
  min_cost : ∀ q : List E, IsExchAugWalk M₁ M₂ Finset.univ I q →
    augCost I w₁ w₂ p ≤ augCost I w₁ w₂ q
  min_len : ∀ q : List E, IsExchAugWalk M₁ M₂ Finset.univ I q →
    augCost I w₁ w₂ q = augCost I w₁ w₂ p → p.length ≤ q.length

section WalkProps

variable {M₁ M₂ : Matroid E} {I : Finset E} {w₁ w₂ : E → ℤ}

private theorem SrcWalk.snoc {u v : E} {q : List E}
    (hq : SrcWalk M₁ M₂ I u q) (harc : IsExchArc M₁ M₂ Finset.univ I u v) :
    SrcWalk M₁ M₂ I v (q ++ [v]) ∧
      srcCost I w₁ w₂ (q ++ [v]) = srcCost I w₁ w₂ q + exchArcCost I w₁ w₂ u v := by
  obtain ⟨hqne, hq1, hqlast, hqch⟩ := hq
  have hne' : q ++ [v] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  refine ⟨⟨hne', by rwa [List.head_append_of_ne_nil hqne], by simp,
    isChain_append_of_arc hqch (List.isChain_singleton v) hqne (List.cons_ne_nil _ _)
      (by rwa [hqlast, List.head_cons])⟩, ?_⟩
  rw [srcCost_eq I w₁ w₂ hne', srcCost_eq I w₁ w₂ hqne, List.head_append_of_ne_nil hqne,
    walkArcCost_append_cons I w₁ w₂ hqne v [], walkArcCost, add_zero, hqlast, add_assoc]

private theorem exchArcCost_nonneg {k : ℕ}
    (hOpt₁ : IsCardWeightOpt M₁ w₁ k I) (hOpt₂ : IsCardWeightOpt M₂ w₂ k I)
    {u v : E} (harc : IsExchArc M₁ M₂ Finset.univ I u v) : 0 ≤ exchArcCost I w₁ w₂ u v := by
  rcases harc with ⟨huI, hvI, hind₁⟩ | ⟨huI, hvI, hind₂⟩
  · simp only [exchArcCost, huI, ↓reduceIte]
    linarith [isCardWeightOpt_swap_le hOpt₁ huI (Finset.mem_sdiff.mp hvI).2 hind₁]
  · simp only [exchArcCost, (Finset.mem_sdiff.mp huI).2, ↓reduceIte]
    linarith [isCardWeightOpt_swap_le hOpt₂ hvI (Finset.mem_sdiff.mp huI).2 hind₂]

private theorem walkArcCost_nonneg {k : ℕ}
    (hOpt₁ : IsCardWeightOpt M₁ w₁ k I) (hOpt₂ : IsCardWeightOpt M₂ w₂ k I)
    {p : List E} (hch : List.IsChain (IsExchArc M₁ M₂ Finset.univ I) p) :
    0 ≤ walkArcCost I w₁ w₂ p := by
  match p with
  | [] | [_] => exact le_rfl
  | u :: v :: t =>
    rw [List.isChain_cons_cons] at hch
    exact add_nonneg (exchArcCost_nonneg hOpt₁ hOpt₂ hch.1)
      (walkArcCost_nonneg hOpt₁ hOpt₂ hch.2)

private theorem walkArcCost_reverse {p : List E}
    (hch : List.IsChain (IsExchArc M₁ M₂ Finset.univ I) p) :
    walkArcCost I w₂ w₁ p.reverse = walkArcCost I w₁ w₂ p := by
  match p with
  | [] | [_] => rfl
  | u :: v :: t =>
    rw [List.isChain_cons_cons] at hch
    have hne : (v :: t).reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)
    have hswap : exchArcCost I w₂ w₁ v u = exchArcCost I w₁ w₂ u v := by
      rcases hch.1 with ⟨huI, hvI, _⟩ | ⟨huI, hvI, _⟩
      · simp [exchArcCost, huI, (Finset.mem_sdiff.mp hvI).2]
      · simp [exchArcCost, (Finset.mem_sdiff.mp huI).2, hvI]
    rw [List.reverse_cons, walkArcCost_append_cons I w₂ w₁ hne u [], walkArcCost, add_zero,
      List.getLast_reverse, List.head_cons, hswap, walkArcCost_reverse hch.2, walkArcCost, add_comm]

private theorem augCost_reverse {p : List E} (hp : IsExchAugWalk M₁ M₂ Finset.univ I p) :
    augCost I w₂ w₁ p.reverse = augCost I w₁ w₂ p := by
  obtain ⟨hne, _, _, _, hch⟩ := hp
  have hne' : p.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
  rw [augCost_eq I w₂ w₁ hne', srcCost_eq I w₂ w₁ hne', augCost_eq I w₁ w₂ hne,
    srcCost_eq I w₁ w₂ hne, List.head_reverse, List.getLast_reverse, walkArcCost_reverse hch]
  ring

private theorem augWalk_splice_drop {p q : List E}
    (hp : IsExchAugWalk M₁ M₂ Finset.univ I p) {j : ℕ} (hj : j < p.length)
    (hq : SrcWalk M₁ M₂ I (p[j]'hj) q) :
    ∃ s : List E, IsExchAugWalk M₁ M₂ Finset.univ I s ∧
      s.length = q.length + (p.length - j - 1) ∧
      augCost I w₁ w₂ s =
        srcCost I w₁ w₂ q + walkArcCost I w₁ w₂ (p.drop j) - w₂ (p.getLast hp.1) := by
  obtain ⟨hne, _, hX2, _, hch⟩ := hp
  obtain ⟨hqne, hq1, hqlast, hqch⟩ := hq
  have hsplice : ∀ (r : List E) (hrne : r ≠ []), q.getLast hqne = r.head hrne →
      List.IsChain (IsExchArc M₁ M₂ Finset.univ I) r →
      (q ++ r.tail).getLast (List.append_ne_nil_of_left_ne_nil hqne _) = r.getLast hrne ∧
        List.IsChain (IsExchArc M₁ M₂ Finset.univ I) (q ++ r.tail) ∧
        walkArcCost I w₁ w₂ (q ++ r.tail) = walkArcCost I w₁ w₂ q + walkArcCost I w₁ w₂ r := by
    rintro (_ | ⟨a, _ | ⟨b, t⟩⟩) hrne hjoin hrch
    · exact absurd rfl hrne
    · exact ⟨by simpa using hjoin, by simpa using hqch, by simp [walkArcCost]⟩
    · rw [List.isChain_cons_cons] at hrch
      refine ⟨by simp [List.getLast_append_of_ne_nil _ (List.cons_ne_nil b t)],
        isChain_append_of_arc hqch hrch.2 hqne (List.cons_ne_nil _ _)
          (by simpa [hjoin] using hrch.1), ?_⟩
      simp only [List.tail_cons, walkArcCost_append_cons I w₁ w₂ hqne b t, hjoin, List.head_cons,
        walkArcCost]
      ring
  obtain ⟨hlast, hsch, hcost⟩ := hsplice (p.drop j) (drop_ne_nil hj)
    (by simpa [List.head_drop] using hqlast) (hch.drop j)
  have hsne : q ++ (p.drop j).tail ≠ [] := List.append_ne_nil_of_left_ne_nil hqne _
  refine ⟨q ++ (p.drop j).tail,
    ⟨hsne, by rwa [List.head_append_of_ne_nil hqne], by rwa [hlast, List.getLast_drop],
      fun _ _ => Finset.mem_univ _, hsch⟩,
    by simp only [List.length_append, List.length_tail, List.length_drop], ?_⟩
  rw [augCost_eq I w₁ w₂ hsne, srcCost_eq I w₁ w₂ hsne, srcCost_eq I w₁ w₂ hqne,
    List.head_append_of_ne_nil hqne, hlast, List.getLast_drop, hcost]
  ring

private theorem IsMinAugWalk.not_shorter_le {p q : List E}
    (hMin : IsMinAugWalk M₁ M₂ I w₁ w₂ p) (hq : IsExchAugWalk M₁ M₂ Finset.univ I q)
    (hcost : augCost I w₁ w₂ q ≤ augCost I w₁ w₂ p) (hlen : q.length < p.length) : False :=
  Nat.not_le.mpr hlen (hMin.min_len q hq (le_antisymm hcost (hMin.min_cost q hq)))

private theorem IsMinAugWalk.reverse {p : List E} (hMin : IsMinAugWalk M₁ M₂ I w₁ w₂ p) :
    IsMinAugWalk M₂ M₁ I w₂ w₁ p.reverse := by
  refine ⟨hMin.aug.reverse, fun q hq => ?_, fun q hq hceq => ?_⟩
  · rw [augCost_reverse hMin.aug, ← augCost_reverse hq]
    exact hMin.min_cost q.reverse hq.reverse
  · rw [augCost_reverse hMin.aug, ← augCost_reverse hq] at hceq
    simpa only [List.length_reverse] using hMin.min_len q.reverse hq.reverse hceq

private theorem IsMinAugWalk.nodup {k : ℕ} {p : List E}
    (hOpt₁ : IsCardWeightOpt M₁ w₁ k I) (hOpt₂ : IsCardWeightOpt M₂ w₂ k I)
    (hMin : IsMinAugWalk M₁ M₂ I w₁ w₂ p) : p.Nodup := by
  obtain ⟨hne, hX1, _, _, hch⟩ := hMin.aug
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  by_contra hne_ij
  have hne_val : i ≠ j := fun h => hne_ij (Fin.ext h)
  wlog hij : i < j generalizing i j
  · exact this j hj i hi heq.symm (Ne.symm hne_ij) hne_val.symm (by omega)
  obtain ⟨s, hs, hslen, hscost⟩ := augWalk_splice_drop (w₁ := w₁) (w₂ := w₂)
    hMin.aug hj ⟨take_succ_ne_nil hi, by rwa [List.head_take],
      by simpa only [getLast_take_succ hi] using heq, hch.take (i + 1)⟩
  have hpre := srcCost_take_add_drop I w₁ w₂ (p := p.take (j + 1)) (j := i) (by
    rw [List.length_take]
    omega)
  rw [List.take_take, Nat.min_eq_left (by omega)] at hpre
  refine hMin.not_shorter_le hs ?_ (by
    rw [hslen, List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hi)]
    omega)
  rw [hscost, augCost_eq I w₁ w₂ hne, srcCost_take_add_drop I w₁ w₂ hj]
  linarith [walkArcCost_nonneg hOpt₁ hOpt₂ ((hch.take (j + 1)).drop i)]

private theorem IsMinAugWalk.no_intermediate_X₁ {k : ℕ}
    (hOpt₁ : IsCardWeightOpt M₁ w₁ k I) (hOpt₂ : IsCardWeightOpt M₂ w₂ k I) {p : List E}
    (hMin : IsMinAugWalk M₁ M₂ I w₁ w₂ p)
    {idx : ℕ} (hidx : idx + 1 < p.length) (hxI : p[idx] ∈ I) (hy_notI : p[idx + 1] ∉ I) :
    ¬ M₁.Indep ((insert (p[idx + 1]'hidx) I : Finset E) : Set E) := by
  intro hind
  obtain ⟨hne, hX1, hX2, _, hch⟩ := hMin.aug
  have hstep := srcCost_take_succ I w₁ w₂ hidx
  simp only [exchArcCost, hxI, ↓reduceIte] at hstep
  have hhd_le : w₁ (p.head hne) ≤ w₁ (p[idx]'(by omega)) :=
    isCardWeightOpt_swap_le hOpt₁ hxI (Finset.mem_sdiff.mp hX1.1).2
      (hX1.2.subset (Finset.coe_subset.mpr
        (Finset.insert_subset_insert _ (Finset.erase_subset _ I))))
  refine hMin.not_shorter_le
    ⟨drop_ne_nil hidx,
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa only [List.head_drop] using hy_notI⟩,
        by simpa only [List.head_drop] using hind⟩,
      by rwa [List.getLast_drop], fun _ _ => Finset.mem_univ _, hch.drop (idx + 1)⟩ ?_
    (by
      rw [List.length_drop]
      omega)
  rw [augCost_eq I w₁ w₂ (drop_ne_nil hidx), srcCost_eq I w₁ w₂ (drop_ne_nil hidx),
    augCost_eq I w₁ w₂ hne, List.head_drop, List.getLast_drop, srcCost_take_add_drop I w₁ w₂ hidx,
    hstep, srcCost_eq I w₁ w₂ (take_succ_ne_nil (by omega)), List.head_take]
  linarith [walkArcCost_nonneg hOpt₁ hOpt₂ (hch.take (idx + 1))]

private theorem IsMinAugWalk.no_zero_shortcut {delta : E → ℤ} {p : List E}
    (hMin : IsMinAugWalk M₁ M₂ I w₁ w₂ p)
    (hpref_delta : ∀ j (hj : j < p.length), delta (p[j]'hj) = srcCost I w₁ w₂ (p.take (j + 1)))
    {a b : ℕ} (hab : a + 1 < b) (hb : b < p.length)
    (harc : IsExchArc M₁ M₂ Finset.univ I (p[a]'(by omega)) (p[b]'hb)) :
    delta (p[a]'(by omega)) + exchArcCost I w₁ w₂ (p[a]'(by omega)) (p[b]'hb) ≠
      delta (p[b]'hb) := by
  intro heq
  obtain ⟨hne, hX1, _, _, hch⟩ := hMin.aug
  have ha : a < p.length := by omega
  obtain ⟨hqb, hqcost⟩ := SrcWalk.snoc (w₁ := w₁) (w₂ := w₂)
    ⟨take_succ_ne_nil ha, by rwa [List.head_take], getLast_take_succ ha, hch.take (a + 1)⟩ harc
  obtain ⟨s, hs, hslen, hscost⟩ := augWalk_splice_drop (w₁ := w₁) (w₂ := w₂) hMin.aug hb hqb
  refine hMin.not_shorter_le hs ?_ (by
    rw [hslen, List.length_append, List.length_take, List.length_singleton,
      Nat.min_eq_left (Nat.succ_le_of_lt ha)]
    omega)
  rw [hscost, hqcost, augCost_eq I w₁ w₂ hne, srcCost_take_add_drop I w₁ w₂ hb,
    ← hpref_delta a ha, ← hpref_delta b hb]
  linarith

end WalkProps

section DualPotentials

variable {M₁ M₂ : Matroid E} {w₁ w₂ : E → ℤ} {k : ℕ} {I : Finset E}
  (hOpt₁ : IsCardWeightOpt M₁ w₁ k I) (hOpt₂ : IsCardWeightOpt M₂ w₂ k I)
include hOpt₁ hOpt₂

private theorem frank_augment_half {delta : E → ℤ} {p : List E}
    (hMin : IsMinAugWalk M₁ M₂ I w₁ w₂ p)
    (hw₁'_swap : ∀ x ∈ I, ∀ y ∉ I, M₁.Indep ((insert y (I.erase x) : Finset E) : Set E) →
      w₁ y + delta y ≤ w₁ x + delta x)
    (hw₁'_X₁ : ∀ y ∉ I, M₁.Indep ((insert y I : Finset E) : Set E) → w₁ y + delta y ≤ 0)
    (hpref_delta : ∀ j (hj : j < p.length), delta (p[j]'hj) = srcCost I w₁ w₂ (p.take (j + 1))) :
    IsCardWeightOpt M₁ (fun v => w₁ v + delta v) (k + 1) (I ∆ p.toFinset) := by
  let w₁' (v : E) : ℤ := w₁ v + delta v
  obtain ⟨hne, hX1, hX2, _, hch⟩ := hMin.aug
  have hpar := isExchWalk_parity hch hne (Finset.mem_sdiff.mp hX1.1).2
  have hlen_pos : 0 < p.length := List.length_pos_of_ne_nil hne
  have hodd : (p.length - 1) % 2 ≠ 1 := fun h =>
    (Finset.mem_sdiff.mp hX2.1).2 (List.getLast_eq_getElem hne ▸ (hpar _ _).mpr h)
  have hlen : p.length = 2 * ((p.length - 1) / 2) + 1 := by omega
  obtain ⟨hsymm, hy₀_notI, hxI, hx_inj, hy_not, hy_inj⟩ :=
    symmDiff_of_alt_walk hlen (hMin.nodup hOpt₁ hOpt₂) hpar
  let t : ℕ := (p.length - 1) / 2
  let y₀ : E := p[0]'hlen_pos
  let x (i : Fin t) : E := p[2 * i.val + 1]'(by omega)
  let y (i : Fin t) : E := p[2 * i.val + 2]'(by omega)
  have hy_notI (i : Fin t) : y i ∉ I := fun h => hy_not i (Finset.mem_insert_of_mem h)
  have htight (i : Fin t) : w₁' (x i) = w₁' (y i) := by
    have hstep := srcCost_take_succ I w₁ w₂ (p := p) (r := 2 * i.val + 1) (by omega)
    simp only [exchArcCost, show p[2 * i.val + 1]'(by omega) ∈ I from hxI i, ↓reduceIte] at hstep
    linarith [hpref_delta (2 * i.val + 1) (by omega), hpref_delta (2 * i.val + 2) (by omega)]
  have hno_chord : ∀ i j : Fin t, w₁' (x i) = w₁' (x j) → i < j →
      ¬ M₁.Indep ((insert (y j) (I.erase (x i)) : Finset E) : Set E) := fun i j hw hij hind =>
    hMin.no_zero_shortcut hpref_delta (a := 2 * i.val + 1) (b := 2 * j.val + 2)
      (by omega) (by omega)
      (.inl ⟨hxI i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_notI j⟩, hind⟩)
      (by
        simp only [exchArcCost, show p[2 * i.val + 1]'(by omega) ∈ I from hxI i, ↓reduceIte]
        have := hw.trans (htight j)
        dsimp only [w₁', x, y] at this
        linarith)
  have hI'_ind := krogdahl_weighted_sorted_exchange M₁ w₁'
    (by simpa only [y₀, ← List.head_eq_getElem hne] using hX1.2) hw₁'_swap x y hx_inj hy_inj
    hxI hy_not
    (fun i => hMin.no_intermediate_X₁ hOpt₁ hOpt₂ (idx := 2 * i.val + 1) (by omega)
      (hxI i) (hy_notI i))
    (fun i => (List.IsChain.getElem hch (2 * i.val + 1) (by omega)).elim
      (fun h => h.2.2) (fun h => absurd (hxI i) (Finset.mem_sdiff.mp h.1).2))
    htight hno_chord
  have hw₁'_y0 : w₁' y₀ = 0 := by
    have hd0 := hpref_delta 0 hlen_pos
    rw [List.take_one, List.head?_eq_some_head hne, Option.toList_some, srcCost, walkArcCost,
      add_zero, List.head_eq_getElem hne] at hd0
    linarith
  have hsum_I' : ∑ e ∈ I ∆ p.toFinset, w₁' e = ∑ e ∈ I, w₁' e := by
    have hdisj : Disjoint (insert y₀ I \ Finset.univ.image x) (Finset.univ.image y) :=
      Finset.disjoint_left.mpr fun _ hz1 hz2 => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz2
        exact hy_not i (Finset.mem_sdiff.mp hz1).1
    have hxy : ∑ i : Fin t, w₁' (y i) = ∑ e ∈ Finset.univ.image x, w₁' e := by
      rw [Finset.sum_image fun _ _ _ _ h => hx_inj h]
      exact Finset.sum_congr rfl fun i _ => (htight i).symm
    rw [hsymm, Finset.sum_union hdisj, Finset.sum_image fun _ _ _ _ h => hy_inj h, hxy,
      Finset.sum_sdiff (Finset.image_subset_iff.mpr fun i _ => Finset.mem_insert_of_mem (hxI i)),
      Finset.sum_insert hy₀_notI, hw₁'_y0, zero_add]
  rw [← hOpt₁.2.1]
  exact isCardWeightOpt_succ_of_swap_and_source M₁ w₁' hOpt₁.1 hw₁'_swap hw₁'_X₁
    (hsymm.symm ▸ hI'_ind)
    (by rw [hsymm, card_exchange hxI hx_inj hy_not hy_inj, Finset.card_insert_of_notMem hy₀_notI])
    hsum_I'.ge

private theorem exists_minAugWalk (hex : ∃ p : List E, IsExchAugWalk M₁ M₂ Finset.univ I p) :
    ∃ pStar : List E, IsMinAugWalk M₁ M₂ I w₁ w₂ pStar := by
  obtain ⟨pInit, hpInit⟩ := hex
  have hE : (Finset.univ : Finset E).Nonempty := ⟨pInit.head hpInit.1, Finset.mem_univ _⟩
  let B₁ := Finset.univ.sup' hE w₁
  let B₂ := Finset.univ.sup' hE w₂
  obtain ⟨pStar, hp, hcost, hlen⟩ := exists_min_bdd_pair (IsExchAugWalk M₁ M₂ Finset.univ I)
    (augCost I w₁ w₂) List.length (-(B₁ + B₂)) ⟨pInit, hpInit⟩ fun q ⟨hqne, _, _, _, hqch⟩ => by
      rw [augCost_eq I w₁ w₂ hqne, srcCost_eq I w₁ w₂ hqne]
      linarith [Finset.le_sup' w₁ (Finset.mem_univ (q.head hqne)),
        Finset.le_sup' w₂ (Finset.mem_univ (q.getLast hqne)), walkArcCost_nonneg hOpt₁ hOpt₂ hqch]
  exact ⟨pStar, hp, hcost, hlen⟩

private theorem exists_minSrcWalk {v : E} (hv : ∃ q, SrcWalk M₁ M₂ I v q) :
    ∃ q, SrcWalk M₁ M₂ I v q ∧ ∀ r, SrcWalk M₁ M₂ I v r → srcCost I w₁ w₂ q ≤ srcCost I w₁ w₂ r :=
  let hE : (Finset.univ : Finset E).Nonempty := ⟨v, Finset.mem_univ v⟩
  let ⟨q, hq, hcost, _⟩ := exists_min_bdd_pair (SrcWalk M₁ M₂ I v) (srcCost I w₁ w₂) (fun _ => 0)
    (-(Finset.univ.sup' hE w₁)) hv fun r ⟨hrne, _, _, hrch⟩ => by
      rw [srcCost_eq I w₁ w₂ hrne]
      linarith [Finset.le_sup' w₁ (Finset.mem_univ (r.head hrne)),
        walkArcCost_nonneg hOpt₁ hOpt₂ hrch]
  ⟨q, hq, hcost⟩

private noncomputable def minSrcCost (v : E) (hv : ∃ q, SrcWalk M₁ M₂ I v q) : ℤ :=
  srcCost I w₁ w₂ (exists_minSrcWalk hOpt₁ hOpt₂ hv).choose

private noncomputable def dualPot (C : ℤ) (v : E) : ℤ :=
  letI : Decidable (∃ q, SrcWalk M₁ M₂ I v q) := Classical.dec _
  if hv : ∃ q, SrcWalk M₁ M₂ I v q then min (minSrcCost hOpt₁ hOpt₂ v hv) C else C

private theorem dualPot_tri (C : ℤ) {u v : E} (harc : IsExchArc M₁ M₂ Finset.univ I u v) :
    dualPot hOpt₁ hOpt₂ C v ≤ dualPot hOpt₁ hOpt₂ C u + exchArcCost I w₁ w₂ u v := by
  have hnn := exchArcCost_nonneg hOpt₁ hOpt₂ harc
  by_cases hu : ∃ q, SrcWalk M₁ M₂ I u q
  · obtain ⟨hq', hcost'⟩ :=
      (exists_minSrcWalk hOpt₁ hOpt₂ hu).choose_spec.1.snoc (w₁ := w₁) (w₂ := w₂) harc
    have hv : ∃ r, SrcWalk M₁ M₂ I v r := ⟨_, hq'⟩
    have htri : minSrcCost hOpt₁ hOpt₂ v hv ≤
        minSrcCost hOpt₁ hOpt₂ u hu + exchArcCost I w₁ w₂ u v :=
      ((exists_minSrcWalk hOpt₁ hOpt₂ hv).choose_spec.2 _ hq').trans_eq hcost'
    simp only [dualPot, hu, hv, ↓reduceDIte]
    rcases min_choice (minSrcCost hOpt₁ hOpt₂ u hu) C with h | h <;> rw [h]
    · exact (min_le_left _ _).trans htri
    · exact (min_le_right _ _).trans (by linarith)
  · simp only [dualPot, hu, ↓reduceDIte]
    split_ifs
    · exact (min_le_right _ _).trans (by linarith)
    · linarith

private theorem dualPot_endpoints_and_prefix {pStar : List E}
    (hMin : IsMinAugWalk M₁ M₂ I w₁ w₂ pStar) (B₂ : ℤ) (hB₂ : ∀ v, w₂ v ≤ B₂) :
    let D := augCost I w₁ w₂ pStar
    let delta := dualPot hOpt₁ hOpt₂ (D + B₂)
    (∀ y ∉ I, M₁.Indep ((insert y I : Finset E) : Set E) → w₁ y + delta y ≤ 0) ∧
    (∀ y ∉ I, M₂.Indep ((insert y I : Finset E) : Set E) → w₂ y + (D - delta y) ≤ 0) ∧
    (∀ j (hj : j < pStar.length),
      delta (pStar[j]'hj) = srcCost I w₁ w₂ (pStar.take (j + 1))) := by
  intro D delta
  refine ⟨fun y hy hind => ?_, fun y hy hind => ?_, fun j hj => ?_⟩
  · have hy1 : SrcWalk M₁ M₂ I y [y] :=
      ⟨List.cons_ne_nil _ _, ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩, hind⟩, rfl,
        List.isChain_singleton y⟩
    have hyR : ∃ q, SrcWalk M₁ M₂ I y q := ⟨[y], hy1⟩
    simp only [delta, dualPot, hyR, ↓reduceDIte]
    linarith [min_le_left (minSrcCost hOpt₁ hOpt₂ y hyR) (D + B₂),
      show minSrcCost hOpt₁ hOpt₂ y hyR ≤ -w₁ y by
        simpa [minSrcCost, srcCost, walkArcCost] using
          (exists_minSrcWalk hOpt₁ hOpt₂ hyR).choose_spec.2 [y] hy1]
  · have hm₂_le := hB₂ y
    by_cases hyR : ∃ q, SrcWalk M₁ M₂ I y q
    · obtain ⟨⟨hqne, hq1, hqlast, hqch⟩, _⟩ := (exists_minSrcWalk hOpt₁ hOpt₂ hyR).choose_spec
      have hD_le := hMin.min_cost _ ⟨hqne, hq1,
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqlast.symm ▸ hy⟩, hqlast.symm ▸ hind⟩,
        fun _ _ => Finset.mem_univ _, hqch⟩
      rw [augCost_eq I w₁ w₂ hqne, hqlast] at hD_le
      simp only [delta, dualPot, hyR, ↓reduceDIte]
      have hmin : D + w₂ y ≤ min (minSrcCost hOpt₁ hOpt₂ y hyR) (D + B₂) :=
        le_min (by
          dsimp only [minSrcCost]
          linarith) (by linarith)
      linarith
    · simp only [delta, dualPot, hyR, ↓reduceDIte]
      linarith
  · obtain ⟨hne, hX1, _, _, hch⟩ := hMin.aug
    have htk_src : SrcWalk M₁ M₂ I (pStar[j]'hj) (pStar.take (j + 1)) :=
      ⟨take_succ_ne_nil hj, by rwa [List.head_take], getLast_take_succ hj, hch.take (j + 1)⟩
    have hjR : ∃ q, SrcWalk M₁ M₂ I (pStar[j]'hj) q := ⟨_, htk_src⟩
    have hd_upper := (exists_minSrcWalk hOpt₁ hOpt₂ hjR).choose_spec.2 _ htk_src
    obtain ⟨s, hs, _, hscost⟩ := augWalk_splice_drop (w₁ := w₁) (w₂ := w₂)
      hMin.aug hj (exists_minSrcWalk hOpt₁ hOpt₂ hjR).choose_spec.1
    have h1 := hMin.min_cost s hs
    rw [hscost, augCost_eq I w₁ w₂ hne, srcCost_take_add_drop I w₁ w₂ hj] at h1
    have hd_eq : minSrcCost hOpt₁ hOpt₂ (pStar[j]'hj) hjR =
        srcCost I w₁ w₂ (pStar.take (j + 1)) := by
      dsimp only [minSrcCost]
      linarith
    have hle_C : srcCost I w₁ w₂ (pStar.take (j + 1)) ≤ D + B₂ := by
      rw [show D = augCost I w₁ w₂ pStar from rfl, augCost_eq I w₁ w₂ hne,
        srcCost_take_add_drop I w₁ w₂ hj]
      linarith [walkArcCost_nonneg hOpt₁ hOpt₂ (hch.drop j), hB₂ (pStar.getLast hne)]
    simp only [delta, dualPot, hjR, ↓reduceDIte, hd_eq, min_eq_left hle_C]

private theorem frank_augment_or_separator :
    (∃ U : Finset E,
      (I.card : ℕ∞) = M₁.eRk (U : Set E) + M₂.eRk ((Finset.univ \ U : Finset E) : Set E)) ∨
      ∃ (I' : Finset E) (w₁' w₂' : E → ℤ),
        (∀ e : E, w₁' e + w₂' e = w₁ e + w₂ e) ∧
        IsCardWeightOpt M₁ w₁' (k + 1) I' ∧
        IsCardWeightOpt M₂ w₂' (k + 1) I' := by
  by_cases hex : ∃ p : List E, IsExchAugWalk M₁ M₂ Finset.univ I p
  · right
    obtain ⟨pStar, hMin⟩ := exists_minAugWalk hOpt₁ hOpt₂ hex
    let hE : (Finset.univ : Finset E).Nonempty := ⟨pStar.head hMin.aug.1, Finset.mem_univ _⟩
    let B₂ := Finset.univ.sup' hE w₂
    let D := augCost I w₁ w₂ pStar
    let delta := dualPot hOpt₁ hOpt₂ (D + B₂)
    obtain ⟨hw₁'_X₁, hw₂'_X₂, hpref_delta⟩ := dualPot_endpoints_and_prefix hOpt₁ hOpt₂ hMin B₂
      fun v => Finset.le_sup' w₂ (Finset.mem_univ v)
    have h1 := frank_augment_half hOpt₁ hOpt₂ hMin
      (fun x hx y hy hind => by
        have h := dualPot_tri hOpt₁ hOpt₂ (D + B₂)
          (.inl ⟨hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩, hind⟩)
        simp only [exchArcCost, hx, ↓reduceIte] at h
        linarith)
      hw₁'_X₁ hpref_delta
    have hpref_rev : ∀ j (hj : j < pStar.reverse.length),
        D - delta (pStar.reverse[j]'hj) = srcCost I w₂ w₁ (pStar.reverse.take (j + 1)) := by
      intro j hj
      have hj_len : j < pStar.length := by simpa using hj
      let j' : ℕ := pStar.length - 1 - j
      have hj' : j' < pStar.length := by omega
      obtain ⟨hne, _, _, _, hch⟩ := hMin.aug
      dsimp only [D, delta]
      rw [List.getElem_reverse, hpref_delta j' hj', List.take_reverse,
        show pStar.length - (j + 1) = j' by omega,
        srcCost_eq I w₂ w₁ (List.reverse_ne_nil_iff.mpr (drop_ne_nil hj')),
        List.head_reverse, List.getLast_drop, walkArcCost_reverse (hch.drop j'),
        augCost_eq I w₁ w₂ hne, srcCost_take_add_drop I w₁ w₂ hj']
      ring
    have h2_shift := frank_augment_half hOpt₂ hOpt₁ (delta := fun v => D - delta v) hMin.reverse
      (fun x hx y hy hind => by
        have h := dualPot_tri hOpt₁ hOpt₂ (D + B₂)
          (.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩, hx, hind⟩)
        simp only [exchArcCost, hy, ↓reduceIte] at h
        linarith)
      hw₂'_X₂ hpref_rev
    rw [List.toFinset_reverse] at h2_shift
    exact ⟨I ∆ pStar.toFinset, fun v => w₁ v + delta v, fun v => w₂ v - delta v, fun _ => by ring,
      h1, isCardWeightOpt_add_const D ((show (fun v => w₂ v + (D - delta v)) =
        (fun v => (w₂ v - delta v) + D) from funext fun _ => by ring) ▸ h2_shift)⟩
  · obtain ⟨U, _, hsep⟩ := exists_separator_of_not_exists_exchAugWalk
      (Finset.subset_univ I) ⟨hOpt₁.1, hOpt₂.1⟩ hex
    exact Or.inl ⟨U, hsep⟩

end DualPotentials

end ExchangeWalks

/-! ### Frank's weighted two-matroid intersection theorems -/

private theorem frank_card_weighted_matroid_intersection_finite {E : Type u} [Finite E]
    (M₁ M₂ : Matroid E) (w : E → ℤ) {k : ℕ}
    (hk : ∃ I₀ : Finset E, M₁.Indep (I₀ : Set E) ∧ M₂.Indep (I₀ : Set E) ∧ I₀.card = k) :
    ∃ (I : Finset E) (w₁ w₂ : E → ℤ),
      (∀ e : E, w₁ e + w₂ e = w e) ∧ IsCardWeightOpt M₁ w₁ k I ∧ IsCardWeightOpt M₂ w₂ k I := by
  let _ : Fintype E := Fintype.ofFinite E
  let _ : DecidableEq E := Classical.typeDecidableEq E
  induction k with
  | zero =>
    have h0 (M : Matroid E) (v : E → ℤ) : IsCardWeightOpt M v 0 ∅ :=
      ⟨(Finset.coe_empty (α := E)).symm ▸ M.empty_indep, rfl,
        fun J _ hJ => by rw [Finset.card_eq_zero.mp hJ]⟩
    exact ⟨∅, w, fun _ => 0, fun e => add_zero (w e), h0 M₁ w, h0 M₂ _⟩
  | succ k ih =>
    obtain ⟨I₀, hI₀1, hI₀2, hI₀_card⟩ := hk
    obtain ⟨e₀, he₀⟩ : I₀.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨I, w₁, w₂, hw_sum, hOpt₁, hOpt₂⟩ := ih
      ⟨I₀.erase e₀, hI₀1.subset (Finset.coe_subset.mpr (Finset.erase_subset e₀ I₀)),
        hI₀2.subset (Finset.coe_subset.mpr (Finset.erase_subset e₀ I₀)),
        (Finset.card_erase_of_mem he₀).trans (by omega)⟩
    rcases frank_augment_or_separator hOpt₁ hOpt₂ with ⟨U, hsep⟩ |
        ⟨I', w₁', w₂', hw'_sum, hOpt₁', hOpt₂'⟩
    · have hle := IsCommonIndep.card_le_eRk_add_eRk (M₁ := M₁) (M₂ := M₂) ⟨hI₀1, hI₀2⟩
        (Finset.subset_univ I₀) U
      rw [← hsep, Nat.cast_le, hOpt₁.2.1] at hle
      omega
    · exact ⟨I', w₁', w₂', fun e => (hw'_sum e).trans (hw_sum e), hOpt₁', hOpt₂'⟩

/-- **Frank's Fixed-Cardinality Pure-`ℤ` Weighted Matroid Intersection Theorem** ([Frank1981];
[Edmonds1970]; [Schrijver2003]): for matroids `M₁, M₂ : Matroid E` with finite common ground set
`(M₁.E ∩ M₂.E).Finite` (allowing `M₁.E` and `M₂.E` individually to be infinite) admitting a common
independent set of size `k`, and every integer weight function `w : E → ℤ`, there exist a common
`k`-element independent set `I` and an exact integer weight splitting `w = w₁ + w₂` such that `I`
simultaneously maximizes `w₁` over `k`-element independent sets of `M₁` and `w₂` over `k`-element
independent sets of `M₂`. -/
theorem frank_card_weighted_matroid_intersection {E : Type u}
    (M₁ M₂ : Matroid E) (hfin : (M₁.E ∩ M₂.E).Finite) (w : E → ℤ) {k : ℕ}
    (hk : ∃ I₀ : Finset E, M₁.Indep (I₀ : Set E) ∧ M₂.Indep (I₀ : Set E) ∧ I₀.card = k) :
    ∃ (I : Finset E) (w₁ w₂ : E → ℤ),
      (∀ e : E, w₁ e + w₂ e = w e) ∧
      IsCardWeightOpt M₁ w₁ k I ∧
      IsCardWeightOpt M₂ w₂ k I := by
  let _ : DecidableEq E := Classical.typeDecidableEq E
  let S : Finset E := hfin.toFinset
  let emb : S ↪ E := Function.Embedding.subtype (· ∈ S)
  obtain ⟨I₀, hI₀1, hI₀2, hI₀c⟩ := hk
  have hI₀_map : (I₀.subtype (· ∈ S)).map emb = I₀ :=
    Finset.subtype_map_of_mem fun e he =>
      hfin.mem_toFinset.mpr ⟨hI₀1.subset_ground he, hI₀2.subset_ground he⟩
  obtain ⟨I, u₁, u₂, hu_sum, hOpt₁, hOpt₂⟩ :=
    frank_card_weighted_matroid_intersection_finite
      (M₁.comap (Subtype.val : S → E)) (M₂.comap (Subtype.val : S → E)) (w ∘ Subtype.val)
      ⟨I₀.subtype (· ∈ S), (comap_subtype_indep_iff M₁ _).mpr (hI₀_map.symm ▸ hI₀1),
        (comap_subtype_indep_iff M₂ _).mpr (hI₀_map.symm ▸ hI₀2), by
          rw [← Finset.card_map emb, hI₀_map, hI₀c]⟩
  obtain ⟨w₁, w₂, hsum, hw₁_in, hw₁_out, hw₂_in, hw₂_out⟩ :=
    exists_ext_split hfin w u₁ u₂ hu_sum (-2 * ∑ s : S, |u₁ s|) (-2 * ∑ s : S, |u₂ s|)
  exact ⟨I.map emb, w₁, w₂, hsum,
    isCardWeightOpt_push_subtype M₁ hw₁_in (fun e he₁ heS => (hw₁_out e he₁ heS).le) hOpt₁,
    isCardWeightOpt_push_subtype M₂ hw₂_in (fun e he₂ heS => (hw₂_out e he₂ heS).le) hOpt₂⟩

/-- **Frank's Unconstrained Pure-`ℤ` Weighted Two-Matroid Intersection Weight-Splitting Theorem**
([Frank1981]; [Edmonds1970]; [Schrijver2003]): for any two matroids `M₁, M₂ : Matroid E` with
finite common ground set `(M₁.E ∩ M₂.E).Finite` (allowing `M₁.E` and `M₂.E` individually to be
infinite) and any signed integer weights `w : E → ℤ`, there exist `I : Finset E` and
`w₁ w₂ : E → ℤ` with `w = w₁ + w₂` such that `I` is simultaneously `w₁`-optimal in `M₁` and
`w₂`-optimal in `M₂`. -/
theorem frank_weighted_matroid_intersection {E : Type u}
    (M₁ M₂ : Matroid E) (hfin : (M₁.E ∩ M₂.E).Finite) (w : E → ℤ) :
    ∃ (I : Finset E) (w₁ w₂ : E → ℤ),
      (∀ e : E, w₁ e + w₂ e = w e) ∧
      IsWeightOpt M₁ w₁ I ∧
      IsWeightOpt M₂ w₂ I := by
  let _ : DecidableEq E := Classical.typeDecidableEq E
  let S : Finset E := hfin.toFinset
  let free : Matroid (Fin (S.card + 2)) := Matroid.freeOn Set.univ
  let I₀ : Finset (S ⊕ Fin (S.card + 2)) :=
    (∅ : Finset S).disjSum ((Finset.univ : Finset (Fin (S.card + 2))).erase (Fin.last (S.card + 1)))
  have hI₀_ind (N : Matroid S) : (N.sum free).Indep (I₀ : Set (S ⊕ Fin (S.card + 2))) :=
    (sum_freeOn_indep_iff N I₀).mpr (by
      simpa only [I₀, Finset.toLeft_disjSum, Finset.coe_empty] using N.empty_indep)
  obtain ⟨T, u₁, u₂, hu_sum, hOpt₁, hOpt₂⟩ :=
    frank_card_weighted_matroid_intersection_finite ((M₁.comap Subtype.val).sum free)
      ((M₂.comap Subtype.val).sum free) (Sum.elim (w ∘ Subtype.val) fun _ => 0) (k := S.card + 1)
      ⟨I₀, hI₀_ind _, hI₀_ind _, by simp [I₀]⟩
  have hT_card : T.toLeft.card + T.toRight.card = S.card + 1 :=
    Finset.card_toLeft_add_card_toRight.trans hOpt₁.2.1
  have hI_le : T.toLeft.card ≤ S.card := by
    simpa only [Fintype.card_coe] using Finset.card_le_univ T.toLeft
  obtain ⟨d₀, hd₀⟩ : T.toRight.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨d₁, hd₁⟩ : T.toRightᶜ.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_compl, Fintype.card_fin]
    omega)
  have hswap_eq : ∀ d ∈ T.toRight, ∀ d' ∈ T.toRightᶜ, u₁ (.inr d) = u₁ (.inr d') := by
    intro d hd d' hd'
    have hT'_left : (insert (Sum.inr d') (T.erase (Sum.inr d))).toLeft = T.toLeft :=
      Finset.ext fun _ => by simp [Finset.mem_toLeft, Finset.mem_erase]
    have hsw {N : Matroid S} {v : _ → ℤ} (hO : IsCardWeightOpt (N.sum free) v (S.card + 1) T) :
        v (.inr d') ≤ v (.inr d) :=
      isCardWeightOpt_swap_le hO (Finset.mem_toRight.mp hd)
        (mt Finset.mem_toRight.mpr (Finset.mem_compl.mp hd'))
        ((sum_freeOn_indep_iff _ _).mpr (hT'_left.symm ▸ (sum_freeOn_indep_iff _ T).mp hO.1))
    linarith [hsw hOpt₁, hsw hOpt₂, show u₁ (.inr d) + u₂ (.inr d) = 0 from hu_sum (.inr d),
      show u₁ (.inr d') + u₂ (.inr d') = 0 from hu_sum (.inr d')]
  let c : ℤ := u₁ (.inr d₀)
  have hu₁_inr (d : Fin (S.card + 2)) : u₁ (.inr d) = c :=
    if hd : d ∈ T.toRight then (hswap_eq d hd d₁ hd₁).trans (hswap_eq d₀ hd₀ d₁ hd₁).symm
    else (hswap_eq d₀ hd₀ d (Finset.mem_compl.mpr hd)).symm
  have hu₂_inr (d : Fin (S.card + 2)) : u₂ (.inr d) = -c := by
    linarith [show u₁ (.inr d) + u₂ (.inr d) = 0 from hu_sum (.inr d), hu₁_inr d]
  obtain ⟨w₁, w₂, hsum, hw₁_in, hw₁_out, hw₂_in, hw₂_out⟩ :=
    exists_ext_split hfin w (fun x => u₁ (.inl x) - c) (fun x => u₂ (.inl x) - (-c))
      (fun x => by linarith [show u₁ (.inl x) + u₂ (.inl x) = w x.val from hu_sum (.inl x)]) 0 0
  have hk_le : S.card + 1 ≤ Fintype.card (Fin (S.card + 2)) := by
    rw [Fintype.card_fin]
    omega
  exact ⟨T.toLeft.map (Function.Embedding.subtype (· ∈ S)), w₁, w₂, hsum,
    isWeightOpt_of_sum_freeOn M₁ (Nat.le_succ S.card) hk_le hw₁_in
      (fun e he₁ heS => (hw₁_out e he₁ heS).le) hOpt₁ hu₁_inr,
    isWeightOpt_of_sum_freeOn M₂ (Nat.le_succ S.card) hk_le hw₂_in
      (fun e he₂ heS => (hw₂_out e he₂ heS).le) hOpt₂ hu₂_inr⟩

/-- **Strong integer min–max duality for weighted two-matroid intersection** ([Frank1981];
[Edmonds1970]; [Schrijver2003]):
`max_{I ∈ ℐ₁ ∩ ℐ₂} w(I) = min_{w = w₁ + w₂} (maxIndepWeight M₁ w₁ + maxIndepWeight M₂ w₂)`, with
both primal maximum and integer dual minimum attained simultaneously. -/
theorem frank_maxWeight_eq_min_optSum {E : Type u}
    (M₁ M₂ : Matroid E) [M₁.Finite] [M₂.Finite] (w : E → ℤ) :
    (∀ (J : Finset E) (u₁ u₂ : E → ℤ),
      M₁.Indep (J : Set E) → M₂.Indep (J : Set E) → (∀ e : E, u₁ e + u₂ e = w e) →
      ∑ e ∈ J, w e ≤ maxIndepWeight M₁ u₁ + maxIndepWeight M₂ u₂) ∧
    ∃ (I : Finset E) (w₁ w₂ : E → ℤ),
      M₁.Indep (I : Set E) ∧ M₂.Indep (I : Set E) ∧ (∀ e : E, w₁ e + w₂ e = w e) ∧
      ∑ e ∈ I, w e = maxIndepWeight M₁ w₁ + maxIndepWeight M₂ w₂ := by
  refine ⟨fun J u₁ u₂ hJ₁ hJ₂ hsum => ?_, ?_⟩
  · have hsplit : ∑ e ∈ J, w e = (∑ e ∈ J, u₁ e) + ∑ e ∈ J, u₂ e :=
      (Finset.sum_congr rfl fun e _ => (hsum e).symm).trans (Finset.sum_add_distrib)
    linarith [sum_le_maxIndepWeight u₁ hJ₁, sum_le_maxIndepWeight u₂ hJ₂]
  · obtain ⟨I, w₁, w₂, hsum, hOpt₁, hOpt₂⟩ :=
      frank_weighted_matroid_intersection M₁ M₂ (M₁.ground_finite.inter_of_left M₂.E) w
    refine ⟨I, w₁, w₂, hOpt₁.1, hOpt₂.1, hsum, ?_⟩
    rw [maxIndepWeight_eq_of_isWeightOpt hOpt₁, maxIndepWeight_eq_of_isWeightOpt hOpt₂,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => (hsum e).symm

/-! ### Rado's matroid transversal theorems and weighted potential duality -/

/-- **Rado–Ore Defect Matroid Transversal Min–Max Theorem** ([Rado1942]; [Ore1955];
[Schrijver2003]): for any matroid `M : Matroid E` (with arbitrary ground set `M.E`) and finite
family of finite sets `A : ι → Finset E`, the maximum domain size `J₀.card` of an injective
`M`-independent partial transversal `f : J₀ → E` (`f j ∈ A j.val`) equals
`min_{K ⊆ ι} (M.eRk (⋃ i ∈ K, A i) + (|ι| - |K|))`. -/
theorem rado_partial_transversal_minmax {E : Type u} {ι : Type v} [Fintype ι]
    (M : Matroid E) (A : ι → Finset E) :
    (∀ (J : Finset ι) (f : J → E) (K : Finset ι),
      Function.Injective f → (∀ j : J, f j ∈ A j.val) →
      M.Indep (Set.range f) →
      (J.card : ℕ∞) ≤ M.eRk (⋃ i ∈ K, (A i : Set E)) +
        ((Fintype.card ι - K.card : ℕ) : ℕ∞)) ∧
    ∃ (J₀ K : Finset ι) (f : J₀ → E),
      Function.Injective f ∧ (∀ j : J₀, f j ∈ A j.val) ∧
      M.Indep (Set.range f) ∧
      (J₀.card : ℕ∞) = M.eRk (⋃ i ∈ K, (A i : Set E)) +
        ((Fintype.card ι - K.card : ℕ) : ℕ∞) := by
  classical
  refine ⟨fun J f K => rado_partial_transversal_weak M A J f K, ?_⟩
  let inc : Finset (ι × E) := Finset.univ.biUnion fun i => (A i).image (Prod.mk i)
  have hmem_inc : ∀ p : ι × E, p ∈ inc ↔ p.snd ∈ A p.fst := fun ⟨i, e⟩ => by
    simp only [inc, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, he, hi, heq⟩ => hi ▸ heq ▸ he, fun he => ⟨i, e, he, rfl, rfl⟩⟩
  obtain ⟨S, U, _, hmax, hsep⟩ := exists_commonIndep_card_eq_eRk_add_eRk
    (M.comap (Prod.snd : ι × E → E)) (unitPartitionMatroid (Prod.fst : ι × E → ι)) inc
  obtain ⟨J₀, f, hJ₀_card, hf_inj, hfA, hInd, _⟩ := commonIndep_to_partialTransversal M A
    (fun p hp => (hmem_inc p).mp (hmax.1 hp))
    (unitPartitionMatroid_indep_iff.mp hmax.2.1.indep_right) hmax.2.1.indep_left
  let K : Finset ι := Finset.univ.filter fun i => ∀ e ∈ A i, (i, e) ∈ U
  have hrk₁ : M.eRk (⋃ i ∈ K, (A i : Set E)) ≤ (M.comap Prod.snd).eRk (U : Set (ι × E)) := by
    rw [Matroid.eRk_comap]
    exact M.eRk_mono fun e he => by
      obtain ⟨i, hiK, heA⟩ := Set.mem_iUnion₂.mp he
      exact ⟨(i, e), (Finset.mem_filter.mp hiK).2 e heA, rfl⟩
  have hrk₂ : ((Fintype.card ι - K.card : ℕ) : ℕ∞) ≤
      (unitPartitionMatroid Prod.fst).eRk ((inc \ U : Finset (ι × E)) : Set (ι × E)) := by
    rw [← Finset.card_compl, ← Set.encard_coe_eq_coe_finsetCard, unitPartitionMatroid_eRk]
    refine Set.encard_mono fun i hiKc => ?_
    have hiK : i ∉ K := Finset.mem_compl.mp hiKc
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hiK
    obtain ⟨e, heA, heU⟩ := hiK
    exact ⟨(i, e), Finset.mem_sdiff.mpr ⟨(hmem_inc (i, e)).mpr heA, heU⟩, rfl⟩
  exact ⟨J₀, K, f, hf_inj, hfA, hInd,
    le_antisymm (rado_partial_transversal_weak M A J₀ f K hf_inj hfA hInd)
      ((add_le_add hrk₁ hrk₂).trans_eq (hsep.symm.trans (by rw [hJ₀_card])))⟩

/-- **Rado's Matroid Transversal Theorem** ([Rado1942]): for a finite index type `ι`, a matroid
`M : Matroid E` (with arbitrary ground set `M.E`), and a family `A : ι → Finset E`, `A` admits an
injective `M`-independent transversal `f : ι → E` (`∀ i, f i ∈ A i`) if and only if
`(J.card : ℕ∞) ≤ M.eRk (⋃ i ∈ J, A i)` for every `J : Finset ι`. -/
theorem rado_transversal_iff {E : Type u} {ι : Type v} [Finite ι]
    (M : Matroid E) (A : ι → Finset E) :
    (∃ f : ι → E, Function.Injective f ∧ (∀ i : ι, f i ∈ A i) ∧ M.Indep (Set.range f)) ↔
      ∀ J : Finset ι, (J.card : ℕ∞) ≤ M.eRk (⋃ i ∈ J, (A i : Set E)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  constructor
  · rintro ⟨f, hf_inj, hfA, hInd⟩ J
    rw [← Set.encard_coe_eq_coe_finsetCard, ← hf_inj.encard_image (J : Set ι)]
    exact (hInd.subset (Set.image_subset_range f _)).encard_le_eRk_of_subset
      fun _ ⟨i, hiJ, hi⟩ => hi ▸ Set.mem_iUnion₂.mpr ⟨i, hiJ, hfA i⟩
  · intro hall
    obtain ⟨J₀, K, f, hf_inj, hfA, hInd, hJ₀_eq⟩ := (rado_partial_transversal_minmax M A).2
    have hle : (Fintype.card ι : ℕ∞) ≤ (J₀.card : ℕ∞) := by
      rw [hJ₀_eq]
      conv_lhs => rw [← Nat.add_sub_cancel' (Finset.card_le_univ K), Nat.cast_add]
      exact add_le_add (hall K) le_rfl
    have hJ₀_univ : J₀ = Finset.univ :=
      Finset.eq_univ_of_card J₀ (le_antisymm (Finset.card_le_univ J₀) (Nat.cast_le.mp hle))
    have hrange : Set.range (fun i : ι => f ⟨i, hJ₀_univ ▸ Finset.mem_univ i⟩) = Set.range f :=
      Set.ext fun _ => ⟨fun ⟨i, hi⟩ => ⟨⟨i, hJ₀_univ ▸ Finset.mem_univ i⟩, hi⟩,
        fun ⟨j, hj⟩ => ⟨j.val, hj⟩⟩
    exact ⟨fun i => f ⟨i, hJ₀_univ ▸ Finset.mem_univ i⟩,
      fun _ _ h => congrArg Subtype.val (hf_inj h),
      fun i => hfA ⟨i, hJ₀_univ ▸ Finset.mem_univ i⟩, hrange.symm ▸ hInd⟩

private def posSup {α : Type*} (S : Finset α) (f : α → ℤ) : ℤ :=
  (insert (0 : ℤ) (S.image f)).max' (Finset.insert_nonempty 0 _)

private theorem posSup_nonneg {α : Type*} (S : Finset α) (f : α → ℤ) : 0 ≤ posSup S f :=
  Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

private theorem le_posSup {α : Type*} {S : Finset α} {f : α → ℤ} {a : α} (ha : a ∈ S) :
    f a ≤ posSup S f :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f ha))

private theorem exists_mem_eq_posSup {α : Type*} {S : Finset α} {f : α → ℤ}
    (hpos : 0 < posSup S f) : ∃ a ∈ S, posSup S f = f a := by
  have hmem := (Finset.mem_insert.mp (Finset.max'_mem _ _)).resolve_left hpos.ne'
  obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hmem
  exact ⟨a, ha, heq.symm⟩

private theorem sum_le_maxIndepWeight_of_pick {α β : Type*} [DecidableEq β]
    {N : Matroid β} [N.Finite] {T : Finset α} {f : α → ℤ} {w : β → ℤ}
    (hf : ∀ x ∈ T, 0 ≤ f x) (pick : {x // x ∈ T.filter fun x => 0 < f x} → β)
    (hinj : Function.Injective pick) (heq : ∀ x, w (pick x) = f x.val)
    (hind : N.Indep ((Finset.univ.image pick : Finset β) : Set β)) :
    ∑ x ∈ T, f x ≤ maxIndepWeight N w := by
  have hfilt : ∑ x ∈ T.filter fun x => 0 < f x, f x = ∑ x ∈ T, f x :=
    Finset.sum_subset (Finset.filter_subset _ T) fun x hxT hxnot =>
      le_antisymm (not_lt.mp fun h => hxnot (Finset.mem_filter.mpr ⟨hxT, h⟩)) (hf x hxT)
  have himg : ∑ q ∈ Finset.univ.image pick, w q = ∑ x ∈ T.filter fun x => 0 < f x, f x := by
    rw [Finset.sum_image fun _ _ _ _ h => hinj h, Finset.sum_congr rfl fun x _ => heq x]
    simpa only [Finset.univ_eq_attach] using (T.filter fun x => 0 < f x).sum_attach f
  rw [← hfilt, ← himg]
  exact sum_le_maxIndepWeight w hind

/-- **Weighted Rado Transversal Pure-`ℤ` Potential Duality** ([Rado1942]; [Frank1981];
[Schrijver2003]): for a finite matroid `M : Matroid E` (with arbitrary ground set `M.E`), finite
family `A : ι → Finset E`, and arbitrary incidence weights `w : ι → E → ℤ`, weak and strong duality
hold between injective `M`-independent partial transversals and non-negative index potentials
`p : ι → ℤ` (`p ≥ 0`) paired with element potentials `u : E → ℤ` satisfying `w i e ≤ p i + u e`
for all `e ∈ A i`. -/
theorem rado_weighted_transversal_duality {E : Type u} {ι : Type v} [Fintype ι]
    (M : Matroid E) [M.Finite] (A : ι → Finset E) (w : ι → E → ℤ) :
    (∀ (J' : Finset ι) (f' : J' → E) (p' : ι → ℤ) (u' : E → ℤ),
      Function.Injective f' → (∀ j : J', f' j ∈ A j.val) → M.Indep (Set.range f') →
      (∀ i : ι, 0 ≤ p' i) → (∀ i : ι, ∀ e ∈ A i, w i e ≤ p' i + u' e) →
      (∑ j : J', w j.val (f' j)) ≤ (∑ i : ι, p' i) + maxIndepWeight M u') ∧
    ∃ (J : Finset ι) (f : J → E) (p : ι → ℤ) (u : E → ℤ),
      Function.Injective f ∧ (∀ j : J, f j ∈ A j.val) ∧ M.Indep (Set.range f) ∧
      (∀ i : ι, 0 ≤ p i) ∧ (∀ i : ι, ∀ e ∈ A i, w i e ≤ p i + u e) ∧
      (∑ j : J, w j.val (f j)) = (∑ i : ι, p i) + maxIndepWeight M u := by
  classical
  refine ⟨fun J' f' p' u' => rado_weighted_weak M A w J' f' p' u', ?_⟩
  let M₁ : Matroid (ι × E) :=
    (unitPartitionMatroid (Prod.fst : ι × E → ι)).restrict {q : ι × E | q.snd ∈ A q.fst}
  let M₂ : Matroid (ι × E) := M.comap (Prod.snd : ι × E → E)
  have : M₁.Finite := ⟨(Set.finite_iUnion fun i : ι => (A i).finite_toSet.image (Prod.mk i)).subset
    fun ⟨i, e⟩ he => Set.mem_iUnion.mpr ⟨i, e, he, rfl⟩⟩
  have : M₂.Finite := ⟨(Set.finite_univ.prod M.ground_finite).subset fun _ hq =>
    ⟨Set.mem_univ _, hq⟩⟩
  obtain ⟨S, w₁, w₂, hS₁, hS₂, hw_split, hS_opt⟩ :=
    (frank_maxWeight_eq_min_optSum M₁ M₂ fun q : ι × E => w q.1 q.2).2
  rcases Matroid.restrict_indep_iff.mp hS₁ with ⟨hS₁_part, hS₁_sub⟩
  obtain ⟨J, f, _, hf_inj, hfA, hInd, hf_sum⟩ := commonIndep_to_partialTransversal M A
    (fun _ hq => hS₁_sub hq) (unitPartitionMatroid_indep_iff.mp hS₁_part) hS₂
  let p (i : ι) : ℤ := posSup (A i) fun e => w₁ (i, e)
  let fib (e : E) : Finset ι := Finset.univ.filter fun i : ι => e ∈ A i
  let u (e : E) : ℤ := posSup (fib e) fun i => w₂ (i, e)
  have hcov (i : ι) (e : E) (heA : e ∈ A i) : w i e ≤ p i + u e := by
    have h1 : w₁ (i, e) ≤ p i := le_posSup heA
    have h2 : w₂ (i, e) ≤ u e := le_posSup (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heA⟩)
    linarith [hw_split (i, e)]
  have hp_sum_le : (∑ i : ι, p i) ≤ maxIndepWeight M₁ w₁ := by
    have hex (i : {x // x ∈ Finset.univ.filter fun i => 0 < p i}) :
        ∃ e ∈ A i.val, p i.val = w₁ (i.val, e) :=
      exists_mem_eq_posSup (Finset.mem_filter.mp i.property).2
    refine sum_le_maxIndepWeight_of_pick (fun i _ => posSup_nonneg _ _)
      (fun i => (i.val, (hex i).choose)) (fun _ _ h => Subtype.ext (congrArg Prod.fst h))
      (fun i => (hex i).choose_spec.2.symm) ?_
    rw [Matroid.restrict_indep_iff, unitPartitionMatroid_indep_iff]
    refine ⟨fun _ hq₁ _ hq₂ hfst => ?_, fun _ hq => ?_⟩
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq₁
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq₂
      rw [Subtype.ext hfst]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      exact (hex i).choose_spec.1
  have hu_opt_le : maxIndepWeight M u ≤ maxIndepWeight M₂ w₂ :=
    maxIndepWeight_le_iff.mpr fun K hK => by
      have hex (e : {x // x ∈ K.filter fun e => 0 < u e}) :
          ∃ i ∈ fib e.val, u e.val = w₂ (i, e.val) :=
        exists_mem_eq_posSup (Finset.mem_filter.mp e.property).2
      refine sum_le_maxIndepWeight_of_pick (fun e _ => posSup_nonneg _ _)
        (fun e => ((hex e).choose, e.val)) (fun _ _ h => Subtype.ext (congrArg Prod.snd h))
        (fun e => (hex e).choose_spec.2.symm) ?_
      rw [Matroid.comap_indep_iff]
      refine ⟨hK.subset fun _ ⟨_, hq, he⟩ => ?_, fun _ hq₁ _ hq₂ hsnd => ?_⟩
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
        exact he ▸ (Finset.mem_filter.mp x.property).1
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq₁
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq₂
        rw [Subtype.ext hsnd]
  exact ⟨J, f, p, u, hf_inj, hfA, hInd, fun i => posSup_nonneg _ _, hcov,
    by linarith [rado_weighted_weak M A w J f p u hf_inj hfA hInd (fun i => posSup_nonneg _ _) hcov,
      hf_sum w]⟩

/-! ### Nash-Williams spanning-tree packing and exact graph arboricity -/

private theorem mul_sub_one_split {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ) :
    k * (Fintype.card V - 1) =
      k * (Fintype.card V - Fintype.card H.ConnectedComponent) +
        k * (Fintype.card H.ConnectedComponent - 1) := by
  have hc_le_V : Fintype.card H.ConnectedComponent ≤ Fintype.card V :=
    Fintype.card_le_of_surjective H.connectedComponentMk Quot.exists_rep
  have hc_pos : 1 ≤ Fintype.card H.ConnectedComponent := Fintype.card_pos
  rw [← Nat.mul_add]
  congr 1
  omega

/-- **Simple-graph case of the Nash-Williams–Tutte Edge-Disjoint Spanning-Tree Packing Theorem**
([NashWilliams1961]; [Tutte1961]; [Edmonds1965Lehman]); the source theorem allows multigraphs,
whose statement is open (#12271): a finite nonempty simple graph `G` contains `k` pairwise
edge-disjoint spanning trees if and only if every vertex partition
`P : Finpartition (Finset.univ : Finset V)` has at least `k * (P.parts.card - 1)` crossing edges
in `G`. -/
theorem nash_williams_spanning_tree_packing_iff {V : Type u} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (∃ T : Fin k → SimpleGraph V,
        (∀ i : Fin k, T i ≤ G ∧ (T i).IsTree) ∧
        Pairwise fun i j => Disjoint (T i).edgeSet (T j).edgeSet) ↔
      ∀ P : Finpartition (Finset.univ : Finset V),
        k * (P.parts.card - 1) ≤ (partitionCrossEdges G P).card := by
  cases k with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_le, implies_true, iff_true]
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k' =>
    by_cases hGconn : G.Connected
    · have heRank : (cycleMatroid G).eRank = ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
        rw [Matroid.eRank_def, cycleMatroid_ground, cycleMatroid_eRk,
          SimpleGraph.fromEdgeSet_edgeSet, inf_idem, Nat.card_eq_fintype_card,
          SimpleGraph.card_connectedComponent_eq_one_iff.mpr hGconn]
      rw [exists_disjoint_spanningTree_iff_isBase hGconn,
        exists_disjoint_isBase_iff (cycleMatroid G) (Set.toFinite _), cycleMatroid_ground, heRank]
      constructor
      · intro hmat P
        let T := G.edgeFinset \ partitionCrossEdges G P
        let H := SimpleGraph.fromEdgeSet (T : Set (Sym2 V))
        have hT_sub : (T : Set (Sym2 V)) ⊆ G.edgeSet :=
          G.coe_edgeFinset ▸ Finset.coe_subset.mpr Finset.sdiff_subset
        have hsdiff_eq : G.edgeSet \ (T : Set (Sym2 V)) =
            (partitionCrossEdges G P : Set (Sym2 V)) := by
          rw [← G.coe_edgeFinset, ← Finset.coe_sdiff]
          exact Finset.coe_inj.mpr
            (Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ G.edgeFinset))
        have hm := hmat (T : Set (Sym2 V)) hT_sub
        rw [hsdiff_eq, Set.encard_coe_eq_coe_finsetCard, cycleMatroid_eRk_finset G hT_sub] at hm
        have hm_nat : (k' + 1) * (Fintype.card V - 1) ≤ (partitionCrossEdges G P).card +
            (k' + 1) * (Fintype.card V - Fintype.card H.ConnectedComponent) := by
          exact_mod_cast hm
        have hmul : (k' + 1) * (P.parts.card - 1) ≤
            (k' + 1) * (Fintype.card H.ConnectedComponent - 1) :=
          Nat.mul_le_mul_left (k' + 1)
            (Nat.sub_le_sub_right (card_parts_le_card_connectedComponent_intra G P) 1)
        have hlin := mul_sub_one_split H (k' + 1)
        omega
      · intro hpart T hTG
        let Tf : Finset (Sym2 V) := (Set.toFinite T).toFinset
        have hTf : (Tf : Set (Sym2 V)) = T := (Set.toFinite T).coe_toFinset
        let H := SimpleGraph.fromEdgeSet (Tf : Set (Sym2 V))
        have hcross_le : (partitionCrossEdges G (componentFinpartition H)).card ≤
            (G.edgeFinset \ Tf).card :=
          Finset.card_le_card fun _ he => Finset.mem_sdiff.mpr
            ⟨(mem_partitionCrossEdges.mp he).1, fun heT =>
              notMem_edgeSet_of_mem_partitionCrossEdges_componentFinpartition G H he
                (by rwa [Cslib.ForMathlib.SimpleGraph.edgeSet_fromEdgeSet_of_subset
                  (hTf.symm ▸ hTG)])⟩
        have hp_le := hpart (componentFinpartition H)
        rw [card_parts_componentFinpartition H] at hp_le
        have hlin := mul_sub_one_split H (k' + 1)
        rw [← hTf, ← G.coe_edgeFinset, ← Finset.coe_sdiff, Set.encard_coe_eq_coe_finsetCard,
          cycleMatroid_eRk_finset G (hTf.symm ▸ hTG)]
        exact_mod_cast (show (k' + 1) * (Fintype.card V - 1) ≤ (G.edgeFinset \ Tf).card +
            (k' + 1) * (Fintype.card V - Fintype.card H.ConnectedComponent) by omega)
    · exact ⟨fun ⟨T, hT, _⟩ => absurd ((hT 0).2.connected.mono (hT 0).1) hGconn,
        fun hpart => absurd (connected_of_nonempty_partitionCrossEdges fun P hP2 =>
          Finset.card_pos.mp
            (lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos k') (by omega)) (hpart P))) hGconn⟩

/-- **Simple-graph case of the Tutte–Nash-Williams `2k`-Edge-Connected Theorem**
([NashWilliams1961]; [Tutte1961]; the multigraph statement is open in #12271): if every proper
nonempty vertex subset `S ⊂ V` has at least `2 * k` boundary edges
`{e ∈ G.edgeFinset | ∃ u ∈ S, ∃ w ∈ Sᶜ, e = s(u, w)}`, then `G` contains `k` pairwise
edge-disjoint spanning trees. -/
theorem tutte_nash_williams_of_two_mul_edgeCut_le {V : Type u} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      2 * k ≤ (G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ w ∈ Sᶜ, e = s(u, w)).card) :
    ∃ T : Fin k → SimpleGraph V,
      (∀ i : Fin k, T i ≤ G ∧ (T i).IsTree) ∧
      Pairwise fun i j => Disjoint (T i).edgeSet (T j).edgeSet :=
  (nash_williams_spanning_tree_packing_iff G k).mpr
    (partitionCrossEdges_ge_of_two_mul_edgeCut_le G k hcut)

/-- Exact spanning-tree packing threshold of `K_n` (`2 ≤ n`): `K_n` has `k` pairwise edge-disjoint
spanning trees if and only if `k ≤ n / 2`. -/
theorem spanning_tree_packing_completeGraph_iff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (∃ T : Fin k → SimpleGraph (Fin n),
        (∀ i : Fin k, (T i).IsTree) ∧
        Pairwise fun i j => Disjoint (T i).edgeSet (T j).edgeSet) ↔
      k ≤ n / 2 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hnw := nash_williams_spanning_tree_packing_iff (⊤ : SimpleGraph (Fin n)) k
  simp only [le_top, true_and] at hnw
  exact hnw.trans (partitionCrossEdges_completeGraph_iff hn k)

/-- **Nash-Williams Exact Graph Arboricity Theorem** ([NashWilliams1964]): the edges of a finite
simple graph `G` can be partitioned into `k` acyclic subgraphs (forests) if and only if
`(inducedEdgeFinset G S).card ≤ k * (S.card - 1)` for every `S : Finset V` with `2 ≤ S.card`. -/
theorem nash_williams_arboricity_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (∃ F : Fin k → SimpleGraph V,
        (∀ i : Fin k, F i ≤ G ∧ (F i).IsAcyclic) ∧
        (Pairwise fun i j => Disjoint (F i).edgeSet (F j).edgeSet) ∧
        (⋃ i : Fin k, (F i).edgeSet) = G.edgeSet) ↔
      ∀ S : Finset V, 2 ≤ S.card → (inducedEdgeFinset G S).card ≤ k * (S.card - 1) := by
  rw [exists_forest_partition_iff_cycleMatroid,
    exists_partition_indep_const_iff (cycleMatroid G) k G.edgeFinset]
  constructor
  · intro hmat S hS2
    have hT_set : (inducedEdgeFinset G S : Set (Sym2 V)) ⊆ G.edgeSet :=
      G.coe_edgeFinset ▸ Finset.coe_subset.mpr Finset.inter_subset_left
    have hc_ge :=
      card_connectedComponent_inducedEdgeFinset_ge G (Finset.card_pos.mp (by omega : 0 < S.card))
    have hS_le_V : S.card ≤ Fintype.card V := Finset.card_le_univ S
    have hm := hmat (inducedEdgeFinset G S) Finset.inter_subset_left
    rw [cycleMatroid_eRk_finset G hT_set] at hm
    have hm_nat : (inducedEdgeFinset G S).card ≤ k * (Fintype.card V -
        Fintype.card (SimpleGraph.fromEdgeSet
          (inducedEdgeFinset G S : Set (Sym2 V))).ConnectedComponent) := by
      exact_mod_cast hm
    exact hm_nat.trans (Nat.mul_le_mul_left k (by omega))
  · intro hall T hTG
    let H := SimpleGraph.fromEdgeSet (T : Set (Sym2 V))
    let P := componentFinpartition H
    let P₂ := P.parts.filter fun C => 2 ≤ C.card
    have hT_sub : T ⊆ P₂.biUnion (inducedEdgeFinset G) := by
      intro e
      induction e using Sym2.ind with
      | _ u w =>
        intro heT
        have heG : s(u, w) ∈ G.edgeFinset := hTG heT
        have hne : u ≠ w := (SimpleGraph.mem_edgeFinset.mp heG).ne
        obtain ⟨C, hCP, hallC⟩ := exists_part_componentFinpartition_of_adj H
          ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨heT, hne⟩)
        exact Finset.mem_biUnion.mpr
          ⟨C, Finset.mem_filter.mpr ⟨hCP, Finset.one_lt_card.mpr
            ⟨u, hallC u (Sym2.mem_mk_left u w), w, hallC w (Sym2.mem_mk_right u w), hne⟩⟩,
            mem_inducedEdgeFinset.mpr ⟨heG, hallC⟩⟩
    have hrk_sum : Fintype.card V - Fintype.card H.ConnectedComponent = ∑ C ∈ P₂, (C.card - 1) := by
      rw [← card_parts_componentFinpartition H, ← Finset.card_univ, ← sum_card_parts_sub_one P]
      exact (Finset.sum_subset (Finset.filter_subset _ P.parts) fun C hCP hnot => by
        have : ¬ 2 ≤ C.card := fun h2 => hnot (Finset.mem_filter.mpr ⟨hCP, h2⟩)
        omega).symm
    rw [cycleMatroid_eRk_finset G fun _ he => SimpleGraph.mem_edgeFinset.mp (hTG he)]
    exact_mod_cast
      calc T.card ≤ ∑ C ∈ P₂, (inducedEdgeFinset G C).card :=
            (Finset.card_le_card hT_sub).trans Finset.card_biUnion_le
        _ ≤ ∑ C ∈ P₂, k * (C.card - 1) :=
            Finset.sum_le_sum fun C hC => hall C (Finset.mem_filter.mp hC).2
        _ = k * ∑ C ∈ P₂, (C.card - 1) := (Finset.mul_sum _ _ _).symm
        _ = k * (Fintype.card V - Fintype.card H.ConnectedComponent) := by rw [hrk_sum]

/-- `G` decomposes into `k` forests if and only if `graphArboricity G ≤ k`. -/
theorem graphArboricity_le_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    graphArboricity G ≤ k ↔
      ∃ F : Fin k → SimpleGraph V,
        (∀ i : Fin k, F i ≤ G ∧ (F i).IsAcyclic) ∧
        (Pairwise fun i j => Disjoint (F i).edgeSet (F j).edgeSet) ∧
        (⋃ i : Fin k, (F i).edgeSet) = G.edgeSet :=
  (graphArboricity_le_iff_inducedEdgeFinset G k).trans (nash_williams_arboricity_iff G k).symm

/-- Exact arboricity of complete graphs: `K_n` has arboricity `⌈n / 2⌉ = (n + 1) / 2` for
`2 ≤ n`. -/
theorem graphArboricity_completeGraph (n : ℕ) (hn : 2 ≤ n) :
    graphArboricity (⊤ : SimpleGraph (Fin n)) = (n + 1) / 2 := by
  refine le_antisymm ?_ ?_
  · rw [graphArboricity_le_iff_inducedEdgeFinset]
    intro S hS2
    have hS_le : S.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
    have hmul : 2 * (inducedEdgeFinset (⊤ : SimpleGraph (Fin n)) S).card ≤
        2 * (((n + 1) / 2) * (S.card - 1)) :=
      (two_mul_card_inducedEdgeFinset_top S).trans_le
        ((Nat.mul_le_mul_right _ (by omega : S.card ≤ 2 * ((n + 1) / 2))).trans_eq (by ring))
    omega
  · have hle := (graphArboricity_le_iff_inducedEdgeFinset (⊤ : SimpleGraph (Fin n)) _).mp le_rfl
      Finset.univ ((Finset.card_univ.trans (Fintype.card_fin n)).symm ▸ hn)
    have h2e := two_mul_card_inducedEdgeFinset_top (Finset.univ : Finset (Fin n))
    rw [Finset.card_univ, Fintype.card_fin] at hle h2e
    have h2k : n ≤ 2 * graphArboricity (⊤ : SimpleGraph (Fin n)) :=
      Nat.le_of_mul_le_mul_right
        (h2e.symm.trans_le ((Nat.mul_le_mul_left 2 hle).trans_eq (by ring))) (by omega)
    omega

private theorem card_inducedEdgeFinset_completeBipartiteGraph {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (S : Finset (Fin m ⊕ Fin n)) :
    (inducedEdgeFinset (completeBipartiteGraph (Fin m) (Fin n)) S).card =
      S.toLeft.card * S.toRight.card := by
  let f : Fin m × Fin n → Sym2 (Fin m ⊕ Fin n) := fun p => s(Sum.inl p.1, Sum.inr p.2)
  have hf_inj : Function.Injective f := fun _ _ h => by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · cases h1
  have himg : (S.toLeft ×ˢ S.toRight).image f =
      inducedEdgeFinset (completeBipartiteGraph (Fin m) (Fin n)) S := by
    ext e
    induction e using Sym2.ind with
    | _ u w =>
      simp only [f, Finset.mem_image, Finset.mem_product, Finset.mem_toLeft, Finset.mem_toRight,
        mem_inducedEdgeFinset, SimpleGraph.mem_edgeFinset, Sym2.mem_iff, forall_eq_or_imp,
        forall_eq, Prod.exists, Sym2.eq_iff]
      rcases u with i | j <;> rcases w with i' | j' <;> simp [and_comm]
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_product]

/-- Exact arboricity of complete bipartite graphs: `completeBipartiteGraph (Fin m) (Fin n)` has
arboricity `⌈m n / (m + n - 1)⌉ = (m * n + m + n - 2) / (m + n - 1)` for `1 ≤ m, 1 ≤ n`. -/
theorem graphArboricity_completeBipartiteGraph (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    graphArboricity (completeBipartiteGraph (Fin m) (Fin n)) =
      (m * n + m + n - 2) / (m + n - 1) := by
  let kOpt := (m * n + m + n - 2) / (m + n - 1)
  refine le_antisymm ?_ ?_
  · rw [graphArboricity_le_iff_inducedEdgeFinset]
    intro S hS2
    rw [card_inducedEdgeFinset_completeBipartiteGraph S, ← Finset.card_toLeft_add_card_toRight]
    set a := S.toLeft.card
    set b := S.toRight.card
    have ha_le : a ≤ m := by simpa only [Fintype.card_fin] using Finset.card_le_univ S.toLeft
    have hb_le : b ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S.toRight
    by_cases hab0 : a = 0 ∨ b = 0
    · rcases hab0 with h | h <;> simp [h]
    · have hdom : a * b * (m + n - 1) ≤ m * n * (a + b - 1) := by
        zify [show 1 ≤ m + n by omega, show 1 ≤ a + b by omega]
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ a by omega)
            (mul_nonneg (show (0 : ℤ) ≤ n - b by omega) (show (0 : ℤ) ≤ a - 1 by omega)),
          mul_nonneg (show (0 : ℤ) ≤ b by omega)
            (mul_nonneg (show (0 : ℤ) ≤ m - a by omega) (show (0 : ℤ) ≤ b - 1 by omega)),
          mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ m - a by omega) (show (0 : ℤ) ≤ n - b by omega))
            (show (0 : ℤ) ≤ a + b - 1 by omega)]
      have hmn_le : m * n ≤ kOpt * (m + n - 1) :=
        (ceilDiv_le_iff (by omega)).mp
          (by simpa only [show m * n + (m + n - 1) - 1 = m * n + m + n - 2 by omega] using le_rfl)
      exact Nat.le_of_mul_le_mul_right
        (hdom.trans ((Nat.mul_le_mul_right _ hmn_le).trans_eq (by ring))) (by omega)
  · have hle := (graphArboricity_le_iff_inducedEdgeFinset
        (completeBipartiteGraph (Fin m) (Fin n)) _).mp le_rfl Finset.univ (by
      rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega)
    rw [card_inducedEdgeFinset_completeBipartiteGraph,
      show (Finset.univ : Finset (Fin m ⊕ Fin n)).toLeft = Finset.univ from
        Finset.ext fun _ => by simp,
      show (Finset.univ : Finset (Fin m ⊕ Fin n)).toRight = Finset.univ from
        Finset.ext fun _ => by simp,
      Finset.card_univ, Finset.card_univ, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin] at hle
    rw [show m * n + m + n - 2 = m * n + (m + n - 1) - 1 by omega]
    exact (ceilDiv_le_iff (by omega)).mpr hle

/-- Planar-density arboricity bound: any finite simple graph `G` satisfying
`(inducedEdgeFinset G S).card ≤ 3 * S.card - 6` for every `S : Finset V` with `3 ≤ S.card` has
`graphArboricity G ≤ 3`. -/
theorem graphArboricity_le_three_of_planar_density {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hplanar : ∀ S : Finset V, 3 ≤ S.card → (inducedEdgeFinset G S).card ≤ 3 * S.card - 6) :
    graphArboricity G ≤ 3 := by
  rw [graphArboricity_le_iff_inducedEdgeFinset]
  intro S hS2
  by_cases hS3 : 3 ≤ S.card
  · have := hplanar S hS3
    omega
  · have hle : (inducedEdgeFinset G S).card ≤ (inducedEdgeFinset (⊤ : SimpleGraph V) S).card :=
      Finset.card_le_card
        (Finset.inter_subset_inter_right (SimpleGraph.edgeFinset_mono (le_top : G ≤ ⊤)))
    have h2e := two_mul_card_inducedEdgeFinset_top S
    have hS2' : S.card = 2 := by omega
    rw [hS2'] at h2e
    omega

end Cslib.Combinatorics.MatroidDuality
