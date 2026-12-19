/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Omega.ParityGameDeterminacy
public import CslibFrontier.Computability.Automata.Omega.UniversalTrees.Basic
public import CslibFrontier.Computability.Automata.Omega.UniversalTrees.JLTree
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Foundations.Data.List.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# Universal-tree progress measures and deterministic value iteration

Formalizes `TreeMeasure`, universal-tree progress measures (`ParityGame.IsTreeProgressMeasure`),
exact completeness for `ParityGame.winEven` (`ParityGame.mem_winEven_iff_treeProgressMeasure`),
choice-free monotone value iteration (`ParityGame.treeValueIter`) with its combinatorial
lifted-vertex out-degree sum bound (`ParityGame.treeValueIter_correct_and_edgeWork`), and the
quasipolynomial solver instantiation on `jlTree` (`ParityGame.quasiPoly_solver_bound`) under
strict `0 ℝ / 0 ℂ`.

## Main definitions

* `Cslib.Automata.Omega.TreeMeasure`, `Cslib.Automata.Omega.OrdTree.decodeVal`: `T`-valued
  progress measures and their leaf-tuple decoding.
* `Cslib.Automata.Omega.ParityGame.IsTreeProgressMeasure`,
  `Cslib.Automata.Omega.ParityGame.outDeg`, `Cslib.Automata.Omega.ParityGame.edgeCount`,
  `Cslib.Automata.Omega.ParityGame.liftEdge`, `Cslib.Automata.Omega.ParityGame.targetVal`,
  `Cslib.Automata.Omega.ParityGame.treeValueIterFrom`,
  `Cslib.Automata.Omega.ParityGame.treeValueIter`: universal-tree progress measures and
  deterministic choice-free monotone value iteration.

## Main results

* `Cslib.Automata.Omega.ParityGame.mem_winEven_iff_treeProgressMeasure`: completeness of
  universal-tree progress measures.
* `Cslib.Automata.Omega.ParityGame.treeValueIter_correct_and_edgeWork`: exact correctness and
  combinatorial lifted-vertex out-degree sum bound for `ParityGame.treeValueIter`.
* `Cslib.Automata.Omega.ParityGame.quasiPoly_solver_bound`: quasipolynomial lift-trace solver
  bound on `jlTree`.

## References

* [JurdzinskiLazic2017]
* [CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]
* [Jurdzinski2000]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Automata.Omega

open Finset
open scoped BigOperators

/-- `T`-valued progress measure (`k < T.leaves.length` for leaf `k`, `T.leaves.length` for `⊤`). -/
abbrev TreeMeasure (V : Type*) {h : ℕ} (T : OrdTree h) : Type _ :=
  V → Fin (T.leaves.length + 1)

/-- Decode a `TreeMeasure` entry as `Option (Fin h → ℕ)` (`none` when `k = T.leaves.length`). -/
@[expose] def OrdTree.decodeVal {h : ℕ} (T : OrdTree h) (k : Fin (T.leaves.length + 1)) :
    Option (Fin h → ℕ) :=
  if hk : k.val < T.leaves.length then some (T.leaves[k.val]'hk) else none

namespace ParityGame

/-- `μ` is a valid `T`-progress measure for `G`. -/
@[expose] def IsTreeProgressMeasure {V : Type*} (G : ParityGame V) {h : ℕ} (T : OrdTree h)
    (μ : TreeMeasure V T) : Prop :=
  ∀ u : V,
    if G.owner u = true then
      ∃ v : V, G.adj u v ∧ ProgStep (G.prio u) (T.decodeVal (μ u)) (T.decodeVal (μ v))
    else
      ∀ v : V, G.adj u v → ProgStep (G.prio u) (T.decodeVal (μ u)) (T.decodeVal (μ v))

private theorem decodeVal_of_lt {h : ℕ} (T : OrdTree h) {k : Fin (T.leaves.length + 1)}
    (hk : k.val < T.leaves.length) : T.decodeVal k = some (T.leaves[k.val]'hk) :=
  dite_eq_left hk

private theorem decodeVal_of_ge {h : ℕ} (T : OrdTree h) {k : Fin (T.leaves.length + 1)}
    (hk : ¬ k.val < T.leaves.length) : T.decodeVal k = none :=
  dite_eq_right hk

private theorem tupleLtAbove_trans_le {h : ℕ} {p : ℕ} {x y z : Fin h → ℕ}
    (hxy : tupleLtAbove p x y) (hyz : tupleLeAbove p y z) : tupleLtAbove p x z := by
  obtain ⟨i, hi, hlt, hhi⟩ := hxy
  rcases hyz with hEq | ⟨j, hj, hltj, hhij⟩
  · refine ⟨i, hi, hEq i hi ▸ hlt, fun k hk => (hhi k hk).trans (hEq k ?_)⟩
    change i.val < k.val at hk
    omega
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact ⟨j, hj, hhi j hij ▸ hltj, fun k hk => (hhi k (lt_trans hij hk)).trans (hhij k hk)⟩
    · exact ⟨i, hi, lt_trans hlt hltj, fun k hk => (hhi k hk).trans (hhij k hk)⟩
    · exact ⟨i, hi, hhij i hji ▸ hlt, fun k hk => (hhi k hk).trans (hhij k (lt_trans hji hk))⟩

private theorem tupleLeAbove_trans_lt {h : ℕ} {p : ℕ} {x y z : Fin h → ℕ}
    (hxy : tupleLeAbove p x y) (hyz : tupleLtAbove p y z) : tupleLtAbove p x z := by
  rcases hxy with hEq | hLt
  · obtain ⟨i, hi, hlt, hhi⟩ := hyz
    refine ⟨i, hi, hEq i hi ▸ hlt, fun k hk => (hEq k ?_).trans (hhi k hk)⟩
    change i.val < k.val at hk
    omega
  · exact tupleLtAbove_trans_le hLt (Or.inr hyz)

private theorem tupleLeAbove_trans {h : ℕ} {p : ℕ} {x y z : Fin h → ℕ}
    (hxy : tupleLeAbove p x y) (hyz : tupleLeAbove p y z) : tupleLeAbove p x z := by
  rcases hxy with hEq | hLt
  · rcases hyz with hEq' | hLt'
    · exact Or.inl fun i hi => (hEq i hi).trans (hEq' i hi)
    · exact Or.inr (tupleLeAbove_trans_lt (Or.inl hEq) hLt')
  · exact Or.inr (tupleLtAbove_trans_le hLt hyz)

private theorem treeProgressMeasure_play_fin {V : Type*} (G : ParityGame V) {h : ℕ}
    {T : OrdTree h} {μ : TreeMeasure V T} {σ : PosStrategy V} {τ : HistStrategy V} {v₀ : V}
    (hμ : G.IsTreeProgressMeasure T μ) (hσ_adj : ∀ u : V, G.adj u (σ u))
    (hσ_prog : ∀ u : V, G.owner u = true →
      G.adj u (σ u) ∧ ProgStep (G.prio u) (T.decodeVal (μ u)) (T.decodeVal (μ (σ u))))
    (hτ : G.IsLegalHist false τ) (hv₀ : (μ v₀).val < T.leaves.length) :
    ∀ k : ℕ,
      (μ (G.playOf (PosStrategy.toHist σ) τ v₀ k)).val < T.leaves.length ∧
      ProgStep (G.prio (G.playOf (PosStrategy.toHist σ) τ v₀ k))
        (T.decodeVal (μ (G.playOf (PosStrategy.toHist σ) τ v₀ k)))
        (T.decodeVal (μ (G.playOf (PosStrategy.toHist σ) τ v₀ (k + 1)))) := by
  let π := G.playOf (PosStrategy.toHist σ) τ v₀
  have hstep : ∀ k : ℕ,
      ProgStep (G.prio (π k)) (T.decodeVal (μ (π k))) (T.decodeVal (μ (π (k + 1)))) := fun k => by
    have hadj := G.playOf_adj (fun _ _ => hσ_adj _) hτ v₀ k
    by_cases ho : G.owner (π k) = true
    · have hnxt : π (k + 1) = σ (π k) :=
        (G.playOf_succ (PosStrategy.toHist σ) τ v₀ k).trans (ite_eq_left ho)
      rw [hnxt]
      exact (hσ_prog (π k) ho).2
    · exact (ite_eq_right ho ▸ hμ (π k)) (π (k + 1)) hadj
  have hfin : ∀ k : ℕ, (μ (π k)).val < T.leaves.length := fun k => by
    induction k with
    | zero => exact hv₀
    | succ k ih =>
      by_contra hge
      have hs := hstep k
      rw [decodeVal_of_lt T ih, decodeVal_of_ge T hge] at hs
      exact hs
  exact fun k => ⟨hfin k, hstep k⟩

private theorem winEven_of_treeProgressMeasure {V : Type*} [Finite V] (G : ParityGame V)
    {h : ℕ} {T : OrdTree h} {μ : TreeMeasure V T} {v₀ : V}
    (hμ : G.IsTreeProgressMeasure T μ) (hv₀ : (μ v₀).val < T.leaves.length) :
    v₀ ∈ G.winEven := by
  classical
  have hex_E : ∀ u : V, ∃ v : V,
      (G.owner u = true → G.adj u v ∧
        ProgStep (G.prio u) (T.decodeVal (μ u)) (T.decodeVal (μ v))) ∧
      G.adj u v := fun u => by
    by_cases ho : G.owner u = true
    · obtain ⟨v, hadj, hps⟩ := by simpa only [ho, ↓reduceIte] using hμ u
      exact ⟨v, fun _ => ⟨hadj, hps⟩, hadj⟩
    · obtain ⟨v, hadj⟩ := G.sinkFree u
      exact ⟨v, fun h => absurd h ho, hadj⟩
  choose σ hσ_prog hσ_adj using hex_E
  refine ⟨PosStrategy.toHist σ, fun _ _ => hσ_adj _, fun τ hτ => ?_⟩
  let π := G.playOf (PosStrategy.toHist σ) τ v₀
  have hplay := G.treeProgressMeasure_play_fin hμ hσ_adj hσ_prog hτ hv₀
  let B : ℕ := (univ.sup fun j : Fin T.leaves.length => univ.sup fun i : Fin h => T.leaves[j] i) + 1
  let tup (k : ℕ) : Fin h → ℕ := T.leaves[(μ (π k)).val]'(hplay k).1
  refine G.evenWinsPlay_of_bounded_progStep (B := B) tup (fun k i => Nat.lt_succ_of_le <|
    le_trans (le_sup (mem_univ i)) (le_sup
      (f := fun j : Fin T.leaves.length => univ.sup fun i' : Fin h => T.leaves[j] i')
      (mem_univ ⟨(μ (π k)).val, (hplay k).1⟩))) fun k => ?_
  have hs := (hplay k).2
  have hdk : T.decodeVal (μ (π k)) = some (tup k) := decodeVal_of_lt T (hplay k).1
  have hdn : T.decodeVal (μ (π (k + 1))) = some (tup (k + 1)) := decodeVal_of_lt T (hplay (k + 1)).1
  rwa [hdk, hdn] at hs

private theorem idxOf_lt_of_lt_pairwise_le {L : List ℕ} (hpw : L.Pairwise (· ≤ ·))
    {a b : ℕ} (ha : a ∈ L) (hb : b ∈ L) (hab : a < b) :
    L.idxOf a < L.idxOf b := by
  by_contra hge
  have ha_lt := List.idxOf_lt_length_of_mem ha
  have hb_lt := List.idxOf_lt_length_of_mem hb
  rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
  · have hle := (List.pairwise_iff_getElem.mp hpw) _ _ hb_lt ha_lt hlt
    rw [List.getElem_idxOf hb_lt, List.getElem_idxOf ha_lt] at hle
    omega
  · have hEq : L[L.idxOf b]'hb_lt = L[L.idxOf a]'ha_lt := by congr 1
    rw [List.getElem_idxOf hb_lt, List.getElem_idxOf ha_lt] at hEq
    omega

private def TupleTreeMap {h : ℕ} (F : Finset (Fin h → ℕ)) (S : OrdTree h)
    (φ : (Fin h → ℕ) → (Fin h → ℕ)) : Prop :=
  S.WellTrimmed ∧ S.leafCount = F.card ∧ (∀ x ∈ F, φ x ∈ S.leaves) ∧
  ∀ (p : ℕ), ∀ x ∈ F, ∀ y ∈ F,
    (tupleEqAbove p x y → tupleEqAbove p (φ x) (φ y)) ∧
    (tupleLtAbove p x y → tupleLtAbove p (φ x) (φ y))

private theorem exists_tree_of_tuples :
    ∀ {h : ℕ} (F : Finset (Fin h → ℕ)), F.Nonempty →
      ∃ (S : OrdTree h) (φ : (Fin h → ℕ) → (Fin h → ℕ)), TupleTreeMap F S φ
  | 0, F, ⟨x₀, hx₀⟩ =>
    ⟨.leaf, fun _ i => i.elim0, trivial,
      by simp [eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun _ _ => funext fun i => i.elim0⟩,
        OrdTree.leafCount],
      fun _ _ => List.mem_singleton_self _,
      fun _ _ _ _ _ => ⟨fun _ i => i.elim0, fun ⟨i, _⟩ => i.elim0⟩⟩
  | h + 1, F, _ => by
    classical
    let Tset : Finset ℕ := F.image (· (Fin.last h))
    let tops : List ℕ := Tset.sort (· ≤ ·)
    let fiber (t : ℕ) : Finset (Fin h → ℕ) := (F.filter fun x => x (Fin.last h) = t).image Fin.init
    have hmem_fib : ∀ z ∈ F, Fin.init z ∈ fiber (z (Fin.last h)) := fun z hz =>
      mem_image.mpr ⟨z, mem_filter.mpr ⟨hz, rfl⟩, rfl⟩
    have hfiber_ne : ∀ t ∈ Tset, (fiber t).Nonempty := fun t ht => by
      obtain ⟨x, hxF, rfl⟩ := mem_image.mp ht
      exact ⟨Fin.init x, hmem_fib x hxF⟩
    have hfiber_card (t : ℕ) : (fiber t).card = (F.filter fun x => x (Fin.last h) = t).card :=
      card_image_of_injOn fun x hx y hy hxy => by
        rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, hxy,
          (mem_filter.mp hx).2, (mem_filter.mp hy).2]
    have hex : ∀ t : ℕ, ∃ S φ, t ∈ Tset → TupleTreeMap (fiber t) S φ := fun t => by
      by_cases ht : t ∈ Tset
      · obtain ⟨S, φ, hS⟩ := exists_tree_of_tuples (fiber t) (hfiber_ne t ht)
        exact ⟨S, φ, fun _ => hS⟩
      · exact ⟨jlTree 0 h, id, fun hh => absurd hh ht⟩
    choose childOf φSub hchild using hex
    have hmem : ∀ t : ℕ, t ∈ tops ↔ t ∈ Tset := fun t => mem_sort (· ≤ ·)
    refine ⟨.node (tops.map childOf),
      fun x => Fin.snoc (φSub (x (Fin.last h)) (Fin.init x)) (tops.idxOf (x (Fin.last h))),
      ?_, ?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      exact ⟨(hchild t ((hmem t).mp ht)).2.1 ▸ (hfiber_ne t ((hmem t).mp ht)).card_pos,
        (hchild t ((hmem t).mp ht)).1⟩
    · change ((tops.map childOf).map OrdTree.leafCount).sum = F.card
      rw [List.map_map, List.map_congr_left fun t ht => by
        rw [Function.comp_apply, (hchild t ((hmem t).mp ht)).2.1, hfiber_card t],
        (Tset.sort_nodup (· ≤ ·)).sum_map_eq_sum_of_mem_iff hmem]
      exact (card_eq_sum_card_fiberwise fun x hx => mem_image_of_mem (· (Fin.last h)) hx).symm
    · intro x hx
      have ht_mem := (hmem _).mpr (mem_image_of_mem (· (Fin.last h)) hx)
      have hidx_lt := List.idxOf_lt_length_of_mem ht_mem
      refine (OrdTree.mem_leaves_node_iff (tops.map childOf) _).mpr
        ⟨⟨tops.idxOf (x (Fin.last h)), List.length_map childOf ▸ hidx_lt⟩,
          φSub (x (Fin.last h)) (Fin.init x), ?_, rfl⟩
      simp only [Fin.getElem_fin, List.getElem_map, List.getElem_idxOf hidx_lt]
      exact (hchild _ (mem_image_of_mem (· (Fin.last h)) hx)).2.2.1 _ (hmem_fib x hx)
    · intro p x hx y hy
      have hxT := mem_image_of_mem (· (Fin.last h)) hx
      have hboth := OrdTree.snoc_tupleEq_and_lt p
        (x := Fin.init x) (y := Fin.init y)
        (x' := φSub (x (Fin.last h)) (Fin.init x)) (y' := φSub (y (Fin.last h)) (Fin.init y))
        (congrArg tops.idxOf)
        (idxOf_lt_of_lt_pairwise_le (pairwise_sort Tset (· ≤ ·)) ((hmem _).mpr hxT)
          ((hmem _).mpr (mem_image_of_mem (· (Fin.last h)) hy)))
        fun heq => by
          rw [← heq]
          exact (hchild _ hxT).2.2.2 p _ (hmem_fib x hx) _ (heq.symm ▸ hmem_fib y hy)
      exact ⟨fun hEq => hboth.1 ((Fin.snoc_init_self x).symm ▸ (Fin.snoc_init_self y).symm ▸ hEq),
        fun hLt => hboth.2 ((Fin.snoc_init_self x).symm ▸ (Fin.snoc_init_self y).symm ▸ hLt)⟩

private theorem treeProgressMeasure_of_smallProgressMeasure {V : Type*} [Fintype V]
    (G : ParityGame V) {h : ℕ} {T : OrdTree h} (hUniv : IsUniversalTree (Fintype.card V) h T)
    {μ₀ : SmallMeasure V h} {v : V} (hμ₀ : G.IsSmallProgressMeasure h μ₀) (hv₀ : (μ₀ v).isSome) :
    ∃ μ : TreeMeasure V T, G.IsTreeProgressMeasure T μ ∧ (μ v).val < T.leaves.length := by
  classical
  let W : Finset V := univ.filter fun u : V => (μ₀ u).isSome
  have hvW : v ∈ W := mem_filter.mpr ⟨mem_univ v, hv₀⟩
  let valOf (u : V) : Fin h → ℕ := (μ₀.valAt u).getD (fun _ => 0)
  have hvalAt_eq : ∀ u ∈ W, μ₀.valAt u = some (valOf u) := fun u hu => by
    cases hmu : μ₀ u <;> simp_all [W, SmallMeasure.valAt, valOf]
  have hvalAt_none : ∀ u ∉ W, μ₀.valAt u = none := fun u hu => by
    cases hmu : μ₀ u <;> simp_all [W, SmallMeasure.valAt]
  obtain ⟨S, φ, hS_wt, hS_cnt, hφ_mem, hφ_ord⟩ :=
    exists_tree_of_tuples (W.image valOf) ⟨valOf v, mem_image_of_mem valOf hvW⟩
  obtain ⟨g, hg⟩ :=
    (hUniv S hS_wt (hS_cnt ▸ le_trans card_image_le (card_le_univ W))).exists_leaf_map
  have hex_idx : ∀ u : V, ∃ i : Fin S.leaves.length, u ∈ W → S.leaves[i] = φ (valOf u) :=
    fun u => by
      have hw : (if u ∈ W then u else v) ∈ W := by split_ifs <;> assumption
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (hφ_mem _ (mem_image_of_mem valOf hw))
      exact ⟨⟨i, hi⟩, fun hu => by simpa [hu] using heq⟩
  choose idx hidx using hex_idx
  let μ : TreeMeasure V T := fun u =>
    if u ∈ W then ⟨(g (idx u)).val, Nat.lt_succ_of_lt (g _).isLt⟩
    else ⟨T.leaves.length, Nat.lt_succ_self _⟩
  have hpres : ∀ (p : ℕ) (u w : V), ProgStep p (μ₀.valAt u) (μ₀.valAt w) →
      ProgStep p (T.decodeVal (μ u)) (T.decodeVal (μ w)) := fun p u w hps => by
    by_cases hu : u ∈ W
    · by_cases hw : w ∈ W
      · rw [hvalAt_eq u hu, hvalAt_eq w hw] at hps
        simp only [μ, hu, hw, ↓reduceIte]
        rw [decodeVal_of_lt T (g (idx u)).isLt, decodeVal_of_lt T (g (idx w)).isLt]
        have h1 := hφ_ord p _ (mem_image_of_mem valOf hw) _ (mem_image_of_mem valOf hu)
        have h2 := hg p (idx w) (idx u)
        rw [hidx w hw, hidx u hu] at h2
        dsimp only [ProgStep] at hps ⊢
        split_ifs at hps ⊢
        · exact hps.imp (h2.1 ∘ h1.1) (h2.2 ∘ h1.2)
        · exact h2.2 (h1.2 hps)
      · rw [hvalAt_eq u hu, hvalAt_none w hw] at hps
        exact hps.elim
    · simp only [μ, hu, ↓reduceIte]
      rw [decodeVal_of_ge T (Nat.lt_irrefl _)]
      trivial
  refine ⟨μ, fun u => ?_, ?_⟩
  · have hu := hμ₀.2 u
    split_ifs at hu ⊢
    · obtain ⟨w, hadj, hps⟩ := hu
      exact ⟨w, hadj, hpres (G.prio u) u w hps⟩
    · exact fun w hadj => hpres (G.prio u) u w (hu w hadj)
  · simp only [μ, hvW, ↓reduceIte]
    exact (g _).isLt

/-- Universal-tree progress-measure completeness theorem
([JurdzinskiLazic2017], [CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]). -/
theorem mem_winEven_iff_treeProgressMeasure {V : Type*} [Fintype V] (G : ParityGame V)
    {h : ℕ} (hPrio : ∀ u : V, G.prio u < 2 * h) {T : OrdTree h}
    (hUniv : IsUniversalTree (Fintype.card V) h T) (v : V) :
    v ∈ G.winEven ↔
      ∃ μ : TreeMeasure V T, G.IsTreeProgressMeasure T μ ∧ (μ v).val < T.leaves.length := by
  constructor
  · intro hv
    obtain ⟨μ₀, hμ₀, hv₀⟩ := (G.mem_winEven_iff_smallProgressMeasure hPrio v).mp hv
    exact G.treeProgressMeasure_of_smallProgressMeasure hUniv hμ₀ hv₀
  · rintro ⟨μ, hμ, hv⟩
    exact G.winEven_of_treeProgressMeasure hμ hv

/-- Out-degree of vertex `u` in a finite parity game. -/
@[expose] def outDeg {V : Type*} [Fintype V] (G : ParityGame V) [DecidableRel G.adj] (u : V) : ℕ :=
  (univ.filter fun v : V => G.adj u v).card

/-- Total number of directed edges `∑ u, G.outDeg u` in `G`. -/
@[expose] def edgeCount {V : Type*} [Fintype V] (G : ParityGame V) [DecidableRel G.adj] : ℕ :=
  ∑ u : V, G.outDeg u

/-- Least `a : Fin (T.leaves.length + 1)` obeying `ProgStep p (T.decodeVal a) (T.decodeVal b)`. -/
@[expose] def liftEdge {h : ℕ} (T : OrdTree h) (p : ℕ)
    (b : Fin (T.leaves.length + 1)) : Fin (T.leaves.length + 1) :=
  match (List.finRange T.leaves.length).find? fun a =>
      progStepBool p (some T.leaves[a]) (T.decodeVal b) with
  | some a => ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
  | none => ⟨T.leaves.length, Nat.lt_succ_self T.leaves.length⟩

/-- Single-vertex Bellman/Jurdziński target update on `T` at vertex `u` (`100%` choice-free). -/
@[expose] def targetVal {V : Type*} [Fintype V] (G : ParityGame V) [DecidableRel G.adj]
    {h : ℕ} (T : OrdTree h) (μ : TreeMeasure V T) (u : V) : Fin (T.leaves.length + 1) :=
  let nbrs := univ.filter fun v : V => G.adj u v
  have hne : nbrs.Nonempty := (G.sinkFree u).imp fun v hv => mem_filter.mpr ⟨mem_univ v, hv⟩
  if G.owner u = true then
    nbrs.inf' hne fun v => liftEdge T (G.prio u) (μ v)
  else
    nbrs.sup' hne fun v => liftEdge T (G.prio u) (μ v)

private theorem potential_lt_of_update {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (μ : V → Fin (n + 1)) {u : V} {x : Fin (n + 1)} (hlt : μ u < x) :
    (∑ w : V, (n - (Function.update μ u x w).val)) < ∑ w : V, (n - (μ w).val) := by
  refine sum_lt_sum (fun w _ => ?_) ⟨u, mem_univ u, ?_⟩
  · by_cases hwu : w = u
    · subst hwu
      rw [Function.update_self]
      exact Nat.sub_le_sub_left (Nat.le_of_lt hlt) n
    · rw [Function.update_of_ne hwu]
  · rw [Function.update_self]
    have hx : x.val ≤ n := Nat.lt_succ_iff.mp x.isLt
    have hltv : (μ u).val < x.val := hlt
    omega

/-- Computable monotone value-iteration loop returning the least valid `T`-progress measure above
`μ` and the exact trace of lifted vertices. -/
@[expose] def treeValueIterFrom {V : Type*} [Fintype V] [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {h : ℕ} (T : OrdTree h) (vList : List V)
    (μ : TreeMeasure V T) : TreeMeasure V T × List V :=
  match _hfind : vList.find? fun u => decide (μ u < G.targetVal T μ u) with
  | none => (μ, [])
  | some u =>
    let res := G.treeValueIterFrom T vList (Function.update μ u (G.targetVal T μ u))
    (res.1, u :: res.2)
termination_by ∑ w : V, (T.leaves.length - (μ w).val)
decreasing_by
  have hdec : decide (μ u < G.targetVal T μ u) = true :=
    List.find?_some (p := fun u => decide (μ u < G.targetVal T μ u)) _hfind
  exact potential_lt_of_update μ (of_decide_eq_true hdec)

/-- Deterministic choice-free universal-tree value-iteration solver ([JurdzinskiLazic2017]). -/
@[expose] def treeValueIter {V : Type*} [Fintype V] [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {h : ℕ} (T : OrdTree h) (vList : List V) : TreeMeasure V T × List V :=
  G.treeValueIterFrom T vList fun _ => ⟨0, Nat.zero_lt_succ T.leaves.length⟩

private theorem leaves_tupleLtAbove_of_lt {h : ℕ} (T : OrdTree h)
    {i j : Fin T.leaves.length} (hij : i < j) :
    tupleLtAbove 0 T.leaves[i] T.leaves[j] :=
  (List.pairwise_iff_getElem.mp T.leaves_length_and_sorted.2) i.val j.val i.isLt j.isLt hij

private theorem progStep_mono_left {h : ℕ} (T : OrdTree h) (p : ℕ)
    {a₁ a₂ b : Fin (T.leaves.length + 1)} (ha : a₁ ≤ a₂)
    (hstep : ProgStep p (T.decodeVal a₁) (T.decodeVal b)) :
    ProgStep p (T.decodeVal a₂) (T.decodeVal b) := by
  by_cases ha₂ : a₂.val < T.leaves.length
  · have ha₁ : a₁.val < T.leaves.length := lt_of_le_of_lt ha ha₂
    by_cases hb : b.val < T.leaves.length
    · rw [decodeVal_of_lt T ha₁, decodeVal_of_lt T hb] at hstep
      rw [decodeVal_of_lt T ha₂, decodeVal_of_lt T hb]
      rcases lt_or_eq_of_le ha with hlt | rfl
      · have hord := tupleLeAbove_mono (Nat.zero_le p)
          (Or.inr (leaves_tupleLtAbove_of_lt T (i := ⟨a₁.val, ha₁⟩) (j := ⟨a₂.val, ha₂⟩) hlt))
        dsimp only [ProgStep] at hstep ⊢
        split_ifs at hstep ⊢
        · exact tupleLeAbove_trans hstep hord
        · exact tupleLtAbove_trans_le hstep hord
      · exact hstep
    · rw [decodeVal_of_lt T ha₁, decodeVal_of_ge T hb] at hstep
      exact hstep.elim
  · rw [decodeVal_of_ge T ha₂]
    trivial

private theorem progStep_anti_right {h : ℕ} (T : OrdTree h) (p : ℕ)
    {a b₁ b₂ : Fin (T.leaves.length + 1)} (hb : b₁ ≤ b₂)
    (hstep : ProgStep p (T.decodeVal a) (T.decodeVal b₂)) :
    ProgStep p (T.decodeVal a) (T.decodeVal b₁) := by
  by_cases ha : a.val < T.leaves.length
  · by_cases hb₂ : b₂.val < T.leaves.length
    · have hb₁ : b₁.val < T.leaves.length := lt_of_le_of_lt hb hb₂
      rw [decodeVal_of_lt T ha, decodeVal_of_lt T hb₂] at hstep
      rw [decodeVal_of_lt T ha, decodeVal_of_lt T hb₁]
      rcases lt_or_eq_of_le hb with hlt | rfl
      · have hord := tupleLeAbove_mono (Nat.zero_le p)
          (Or.inr (leaves_tupleLtAbove_of_lt T (i := ⟨b₁.val, hb₁⟩) (j := ⟨b₂.val, hb₂⟩) hlt))
        dsimp only [ProgStep] at hstep ⊢
        split_ifs at hstep ⊢
        · exact tupleLeAbove_trans hord hstep
        · exact tupleLeAbove_trans_lt hord hstep
      · exact hstep
    · rw [decodeVal_of_lt T ha, decodeVal_of_ge T hb₂] at hstep
      exact hstep.elim
  · rw [decodeVal_of_ge T ha]
    trivial

private theorem progStep_liftEdge {h : ℕ} (T : OrdTree h) (p : ℕ)
    (b : Fin (T.leaves.length + 1)) :
    ProgStep p (T.decodeVal (liftEdge T p b)) (T.decodeVal b) := by
  dsimp only [liftEdge]
  cases hf : (List.finRange T.leaves.length).find? fun a =>
      progStepBool p (some T.leaves[a]) (T.decodeVal b) with
  | none =>
    rw [decodeVal_of_ge T (k := ⟨T.leaves.length, _⟩) (Nat.lt_irrefl _)]
    trivial
  | some a =>
    have hpb := List.find?_some hf
    rw [decodeVal_of_lt T (k := ⟨a.val, _⟩) a.isLt]
    exact (progStepBool_eq_true_iff _ _ _).mp hpb

private theorem liftEdge_le_iff {h : ℕ} (T : OrdTree h) (p : ℕ)
    (a b : Fin (T.leaves.length + 1)) :
    liftEdge T p b ≤ a ↔ ProgStep p (T.decodeVal a) (T.decodeVal b) := by
  constructor
  · exact fun hle => progStep_mono_left T p hle (progStep_liftEdge T p b)
  · intro hps
    dsimp only [liftEdge]
    cases hf : (List.finRange T.leaves.length).find? fun x =>
        progStepBool p (some T.leaves[x]) (T.decodeVal b) with
    | none =>
      by_cases ha : a.val < T.leaves.length
      · have hnone := List.find?_eq_none.mp hf ⟨a.val, ha⟩ (List.mem_finRange _)
        rw [decodeVal_of_lt T ha] at hps
        exact (hnone ((progStepBool_eq_true_iff _ _ _).mpr hps)).elim
      · change T.leaves.length ≤ a.val
        omega
    | some x =>
      change x.val ≤ a.val
      by_contra hlt
      have ha_lt : a.val < T.leaves.length := lt_of_lt_of_le (not_le.mp hlt) (Nat.le_of_lt x.isLt)
      rw [decodeVal_of_lt T ha_lt] at hps
      have hps' := (progStepBool_eq_true_iff _ _ _).mpr hps
      obtain ⟨_, i, hi, hxi, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hf
      simp only [List.getElem_finRange] at hxi
      have hix : i = x.val := congrArg Fin.val hxi
      have hfalse := hbefore a.val (by omega)
      simp only [List.getElem_finRange, Fin.getElem_fin, Fin.val_cast, hps', Bool.not_true,
        Bool.false_eq_true] at hfalse

private theorem liftEdge_mono {h : ℕ} (T : OrdTree h) (p : ℕ)
    {b₁ b₂ : Fin (T.leaves.length + 1)} (hb : b₁ ≤ b₂) :
    liftEdge T p b₁ ≤ liftEdge T p b₂ :=
  (liftEdge_le_iff T p _ b₁).mpr (progStep_anti_right T p hb (progStep_liftEdge T p b₂))

private theorem targetVal_le_iff {V : Type*} [Fintype V] (G : ParityGame V) [DecidableRel G.adj]
    {h : ℕ} (T : OrdTree h) (μ : TreeMeasure V T) (u : V) :
    G.targetVal T μ u ≤ μ u ↔
      if G.owner u = true then
        ∃ v : V, G.adj u v ∧ ProgStep (G.prio u) (T.decodeVal (μ u)) (T.decodeVal (μ v))
      else
        ∀ v : V, G.adj u v → ProgStep (G.prio u) (T.decodeVal (μ u)) (T.decodeVal (μ v)) := by
  have hne : (univ.filter fun v : V => G.adj u v).Nonempty :=
    (G.sinkFree u).imp fun v hv => mem_filter.mpr ⟨mem_univ v, hv⟩
  by_cases ho : G.owner u = true
  · have hEq : G.targetVal T μ u =
        (univ.filter fun v : V => G.adj u v).inf' hne fun v => liftEdge T (G.prio u) (μ v) := by
      simp only [targetVal, ho, ↓reduceIte]
    rw [hEq, ite_eq_left ho, inf'_le_iff]
    simp only [mem_filter, mem_univ, true_and, liftEdge_le_iff]
  · have hEq : G.targetVal T μ u =
        (univ.filter fun v : V => G.adj u v).sup' hne fun v => liftEdge T (G.prio u) (μ v) := by
      simp only [targetVal, ho]
      rfl
    rw [hEq, ite_eq_right ho, sup'_le_iff]
    simp only [mem_filter, mem_univ, true_and, liftEdge_le_iff]

private theorem targetVal_mono {V : Type*} [Fintype V] (G : ParityGame V) [DecidableRel G.adj]
    {h : ℕ} (T : OrdTree h) {μ₁ μ₂ : TreeMeasure V T} (hμ : ∀ w, μ₁ w ≤ μ₂ w) (u : V) :
    G.targetVal T μ₁ u ≤ G.targetVal T μ₂ u := by
  have hne : (univ.filter fun v : V => G.adj u v).Nonempty :=
    (G.sinkFree u).imp fun v hv => mem_filter.mpr ⟨mem_univ v, hv⟩
  by_cases ho : G.owner u = true
  · dsimp only [targetVal]
    rw [ite_eq_left ho, ite_eq_left ho]
    exact le_inf' hne _ fun v hv => le_trans (inf'_le _ hv) (liftEdge_mono T (G.prio u) (hμ v))
  · dsimp only [targetVal]
    rw [ite_eq_right ho, ite_eq_right ho]
    exact sup'_le hne _ fun v hv =>
      le_trans (liftEdge_mono T (G.prio u) (hμ v))
        (le_sup' (f := fun v => liftEdge T (G.prio u) (μ₂ v)) hv)

private theorem treeValueIterFrom_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : ParityGame V) [DecidableRel G.adj] {h : ℕ} (T : OrdTree h)
    (vList : List V) (hvList : ∀ u : V, u ∈ vList) (μ : TreeMeasure V T) :
    let res := G.treeValueIterFrom T vList μ
    G.IsTreeProgressMeasure T res.1 ∧
    (∀ w : V, μ w ≤ res.1 w) ∧
    (∀ ν : TreeMeasure V T, G.IsTreeProgressMeasure T ν → (∀ w, μ w ≤ ν w) →
      ∀ w, res.1 w ≤ ν w) ∧
    (∀ w : V, res.2.count w ≤ (res.1 w).val - (μ w).val) := by
  fun_induction G.treeValueIterFrom T vList μ with
  | case1 μ hf =>
    refine ⟨fun u => (G.targetVal_le_iff T μ u).mp ?_, fun _ => le_rfl,
      fun _ _ hle => hle, fun _ => Nat.zero_le _⟩
    have hnot := List.find?_eq_none.mp hf u (hvList u)
    exact not_lt.mp fun hlt => hnot (decide_eq_true hlt)
  | case2 μ u hf res ih =>
    have hlt : μ u < G.targetVal T μ u :=
      of_decide_eq_true (List.find?_some (p := fun u => decide (μ u < G.targetVal T μ u)) hf)
    obtain ⟨hpm, hge, hmin, hcnt⟩ := ih
    refine ⟨hpm, fun w => ?_, fun ν hν hle => ?_, fun w => ?_⟩
    · refine le_trans ?_ (hge w)
      by_cases hwu : w = u
      · subst hwu
        rw [Function.update_self]
        exact Nat.le_of_lt hlt
      · rw [Function.update_of_ne hwu]
    · refine hmin ν hν fun w => ?_
      by_cases hwu : w = u
      · subst hwu
        rw [Function.update_self]
        exact le_trans (G.targetVal_mono T hle w) ((G.targetVal_le_iff T ν w).mpr (hν w))
      · rw [Function.update_of_ne hwu]
        exact hle w
    · have hcw := hcnt w
      by_cases hwu : w = u
      · subst hwu
        rw [List.count_cons_self]
        have h2 := hge w
        rw [Function.update_self] at h2 hcw
        dsimp only [res]
        omega
      · rw [List.count_cons_of_ne (Ne.symm hwu)]
        simpa only [Function.update_of_ne hwu] using hcw

private theorem list_sum_map_eq_sum_count {V : Type*} [Fintype V] [DecidableEq V]
    (L : List V) (f : V → ℕ) :
    (L.map f).sum = ∑ w : V, L.count w * f w := by
  rw [Finset.sum_list_map_count]
  simp only [nsmul_eq_mul, Nat.cast_id]
  refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
  rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hw), Nat.zero_mul]

/-- Exact correctness and combinatorial lifted-vertex out-degree sum bound
`(res.2.map G.outDeg).sum ≤ G.edgeCount * T.leafCount` for universal-tree value iteration
([JurdzinskiLazic2017]) — bounding the out-degree sum along the lifting trace `res.2`, not literal
scan steps in `treeValueIterFrom`/`liftEdge` nor a `WordRAM`/`MultiTapeTM` runtime bound. -/
theorem treeValueIter_correct_and_edgeWork {V : Type*} [Fintype V] [DecidableEq V]
    (G : ParityGame V) [DecidableRel G.adj] {h : ℕ} (hPrio : ∀ u : V, G.prio u < 2 * h)
    {T : OrdTree h} (hUniv : IsUniversalTree (Fintype.card V) h T)
    (vList : List V) (hvList : ∀ u : V, u ∈ vList) :
    let res := G.treeValueIter T vList
    G.IsTreeProgressMeasure T res.1 ∧
    (∀ v : V, (res.1 v).val < T.leaves.length ↔ v ∈ G.winEven) ∧
    res.2.length ≤ Fintype.card V * T.leafCount ∧
    (res.2.map G.outDeg).sum ≤ G.edgeCount * T.leafCount := by
  let μ₀ : TreeMeasure V T := fun _ => ⟨0, Nat.zero_lt_succ T.leaves.length⟩
  obtain ⟨hpm, _, hmin, hcnt⟩ := G.treeValueIterFrom_spec T vList hvList μ₀
  have hlen_eq : T.leaves.length = T.leafCount := T.leaves_length_and_sorted.1
  have hcnt_le : ∀ w : V, (G.treeValueIter T vList).2.count w ≤ T.leafCount := fun w => by
    have h1 : (G.treeValueIter T vList).2.count w ≤ ((G.treeValueIter T vList).1 w).val - 0 :=
      hcnt w
    have h2 := Nat.lt_succ_iff.mp ((G.treeValueIter T vList).1 w).isLt
    omega
  refine ⟨hpm, fun v => ?_, ?_, ?_⟩
  · constructor
    · exact fun hv => (G.mem_winEven_iff_treeProgressMeasure hPrio hUniv v).mpr ⟨_, hpm, hv⟩
    · intro hv
      obtain ⟨ν, hν, hvν⟩ := (G.mem_winEven_iff_treeProgressMeasure hPrio hUniv v).mp hv
      exact lt_of_le_of_lt (hmin ν hν (fun _ => Nat.zero_le _) v) hvν
  · have hlen : (G.treeValueIter T vList).2.length =
        ∑ w : V, (G.treeValueIter T vList).2.count w := by
      simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_one] using
        list_sum_map_eq_sum_count (G.treeValueIter T vList).2 (fun _ => 1)
    rw [hlen]
    calc ∑ w : V, (G.treeValueIter T vList).2.count w
        ≤ ∑ _w : V, T.leafCount := sum_le_sum fun w _ => hcnt_le w
      _ = Fintype.card V * T.leafCount := by
          simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
  · rw [list_sum_map_eq_sum_count]
    calc ∑ w : V, (G.treeValueIter T vList).2.count w * G.outDeg w
        ≤ ∑ w : V, T.leafCount * G.outDeg w :=
          sum_le_sum fun w _ => Nat.mul_le_mul_right _ (hcnt_le w)
      _ = T.leafCount * ∑ w : V, G.outDeg w := (mul_sum univ _ _).symm
      _ = G.edgeCount * T.leafCount := Nat.mul_comm _ _

end ParityGame

/-- Quasipolynomial combinatorial lifted-vertex out-degree sum bound for deterministic
universal-tree value iteration on `jlTree` ([JurdzinskiLazic2017]): bounds
`(res.2.map G.outDeg).sum` along the lifting trace `res.2` (not literal scan steps inside
`treeValueIterFrom`/`liftEdge` nor a `WordRAM`/`MultiTapeTM` runtime bound). -/
theorem ParityGame.quasiPoly_solver_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : ParityGame V) [DecidableRel G.adj] {h : ℕ}
    (hPrio : ∀ u : V, G.prio u < 2 * h) (vList : List V) (hvList : ∀ u : V, u ∈ vList) :
    let res := G.treeValueIter (jlTree (Fintype.card V) h) vList
    (∀ v : V, (res.1 v).val < (jlTree (Fintype.card V) h).leaves.length ↔ v ∈ G.winEven) ∧
    (res.2.map G.outDeg).sum ≤
      G.edgeCount * (Fintype.card V * Nat.choose (Nat.log 2 (Fintype.card V) + h) h) ∧
    (res.2.map G.outDeg).sum ≤ G.edgeCount * Fintype.card V ^ (Nat.log 2 h + 2) := by
  have hUniv := (jlTree_isUniversalTree (Fintype.card V) h).2
  obtain ⟨_, hwin, _, hwork⟩ := G.treeValueIter_correct_and_edgeWork hPrio hUniv vList hvList
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    have hE : G.edgeCount = 0 := by simp [ParityGame.edgeCount]
    have hsum0 : ((G.treeValueIter (jlTree (Fintype.card V) h) vList).2.map G.outDeg).sum = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [hE] using hwork)
    exact ⟨hwin, by simp [hsum0], by simp [hsum0]⟩
  · have hn : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hV
    obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp hn
    have hh : 1 ≤ h := by
      have := hPrio u₀
      omega
    exact ⟨hwin,
      le_trans hwork (Nat.mul_le_mul_left _ (jlTree_leafCount_le_choose hn h)),
      le_trans hwork
        (Nat.mul_le_mul_left _ ((jlTree_leafCount_quasipoly_and_logPoly _ h).1 hh))⟩

end Cslib.Automata.Omega
