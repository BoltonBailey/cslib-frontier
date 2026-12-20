/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Separator
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Tactic.FinsetCard

/-!
# Vertex connectivity and internally disjoint paths in simple graphs

Pure graph-theoretic notions and structural facts for vertex connectivity and Menger's theorem in
`SimpleGraph V`:

* `SimpleGraph.InternallyDisjoint`: pairwise internally vertex-disjoint `u`–`v` walks.
* `Cslib.ForMathlib.SimpleGraph.IsVertexConnected`: `k`-vertex-connectedness (`|V| > k` and `G - X`
  is connected whenever `|X| < k`; [Diestel2025], §1.4).
* Weak duality for vertex-disjoint `A`–`B` paths and internally disjoint `u`–`v` paths.
* Equivalence between `IsVertexConnected k` and having no `u`–`v` vertex separator of fewer than
  `k` vertices (together with `|V| > k`), and the path-to-connectivity half of global Menger's
  theorem ([Diestel2025], Theorem 3.3.6 (i)), including the `Finset` / injective path-family
  equivalence for handling adjacent vertices.

## Main definitions

* `SimpleGraph.InternallyDisjoint`: pairwise internally vertex-disjoint `u`–`v` walks.
* `Cslib.ForMathlib.SimpleGraph.IsVertexConnected`: `k`-vertex-connected simple graphs.

## Main results

* `SimpleGraph.card_le_card_of_disjoint_of_isSeparator`,
  `SimpleGraph.card_le_card_of_internallyDisjoint_of_isVertexSeparator`: weak duality for `A`–`B`
  paths and `u`–`v` paths.
* `Cslib.ForMathlib.SimpleGraph.isVertexConnected_zero`,
  `Cslib.ForMathlib.SimpleGraph.isVertexConnected_one`: `0`- and `1`-connectivity.
* `SimpleGraph.isVertexConnected_iff_forall_isVertexSeparator`: characterization by minimum vertex
  separator size.
* `SimpleGraph.card_gt_of_injective_internallyDisjoint`,
  `SimpleGraph.isVertexConnected_of_forall_exists_internallyDisjoint`,
  `SimpleGraph.isVertexConnected_of_nontrivial_of_forall_exists_injective_internallyDisjoint`:
  deducing `IsVertexConnected k` from internally disjoint path families.
* `SimpleGraph.exists_injective_internallyDisjoint_iff_exists_finset`: converting between
  injective indexed families and `Finset`s of internally disjoint paths.

## References

* [R. Diestel, *Graph Theory*][Diestel2025], §1.4 and §3.3 (Corollary 3.3.5 (i), Theorem 3.3.6 (i))
-/

public section

namespace SimpleGraph

open Cslib.ForMathlib.SimpleGraph

variable {V : Type*}

/-- A family `W` of `u`–`v` walks is pairwise *internally disjoint* if distinct walks share no
vertex other than `u` and `v`. -/
@[expose] def InternallyDisjoint {G : SimpleGraph V} {u v : V} {ι : Type*}
    (W : ι → G.Walk u v) : Prop :=
  Pairwise fun i j => ∀ x ∈ (W i).support, x ∈ (W j).support → x = u ∨ x = v

/-- **Weak duality for vertex-disjoint `A`–`B` paths**: `k` pairwise vertex-disjoint `A`–`B`
walks need at least `k` vertices in every `A`–`B` separator. -/
theorem card_le_card_of_disjoint_of_isSeparator {G : SimpleGraph V} {A B : Set V} {k : ℕ}
    {a b : Fin k → V} (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B)
    (W : ∀ i, G.Walk (a i) (b i))
    (hdisj : Pairwise fun i j => (W i).support.Disjoint (W j).support)
    {Y : Finset V} (hY : IsSeparator G A B ↑Y) : k ≤ Y.card := by
  choose v hv hvY using fun i => hY.exists_mem_support (ha i) (hb i) (W i)
  have hinj : Function.Injective fun i => (⟨v i, Finset.mem_coe.mp (hvY i)⟩ : Y) :=
    fun i j hij => by_contra fun hne =>
      hdisj hne (hv i) ((show v i = v j from congrArg Subtype.val hij) ▸ hv j)
  simpa using Fintype.card_le_of_injective _ hinj

/-- **Weak duality, undirected vertex form**: `k` pairwise internally disjoint `u`–`v` paths
force every `u`–`v` separator to have at least `k` vertices. -/
theorem card_le_card_of_internallyDisjoint_of_isVertexSeparator {G : SimpleGraph V} {u v : V}
    {k : ℕ} {W : Fin k → G.Walk u v} (hdisj : InternallyDisjoint W)
    {T : Finset V} (hT : G.IsVertexSeparator u v T) : k ≤ T.card := by
  rw [isVertexSeparator_iff_forall_walk] at hT
  choose x hx hxT using fun i => hT.2.2 (W i)
  have hinj : Function.Injective fun i => (⟨x i, hxT i⟩ : T) := fun i j hij =>
    by_contra fun hne =>
      (hdisj hne (x i) (hx i) ((show x i = x j from congrArg Subtype.val hij) ▸ hx j)).elim
        (fun h => hT.1 (h ▸ hxT i)) (fun h => hT.2.1 (h ▸ hxT i))
  simpa using Fintype.card_le_of_injective _ hinj

end SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*}

/-- A graph `G` is `k`-vertex-connected (`k : ℕ`) if it has more than `k` vertices and `G - X` is
connected for every vertex set `X` with fewer than `k` vertices ([Diestel2025], §1.4). -/
@[expose] def IsVertexConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  (k : ℕ∞) < ENat.card V ∧ ∀ X : Set V, X.encard < k → (G.induce Xᶜ).Connected

namespace IsVertexConnected

theorem card_gt {G : SimpleGraph V} {k : ℕ} (h : IsVertexConnected G k) :
    (k : ℕ∞) < ENat.card V :=
  h.1

theorem nonempty {G : SimpleGraph V} {k : ℕ} (h : IsVertexConnected G k) : Nonempty V := by
  rw [← not_isEmpty_iff, ← ENat.card_eq_zero_iff_empty, ← ne_eq, ← pos_iff_ne_zero]
  exact lt_of_le_of_lt zero_le h.1

theorem nontrivial {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (h : IsVertexConnected G k) :
    Nontrivial V := by
  rw [← ENat.one_lt_card_iff_nontrivial]
  exact lt_of_le_of_lt (by exact_mod_cast hk) h.1

theorem connected {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (h : IsVertexConnected G k) :
    G.Connected :=
  G.induceUnivIso.connected_iff.mp
    (Set.compl_empty (α := V) ▸ h.2 ∅ (by simpa using show 0 < k from hk))

theorem anti {G : SimpleGraph V} {k l : ℕ} (hkl : k ≤ l) (h : IsVertexConnected G l) :
    IsVertexConnected G k :=
  ⟨lt_of_le_of_lt (by exact_mod_cast hkl) h.1,
    fun X hX => h.2 X (lt_of_lt_of_le hX (by exact_mod_cast hkl))⟩

theorem mono {G H : SimpleGraph V} (hGH : G ≤ H) {k : ℕ} (h : IsVertexConnected G k) :
    IsVertexConnected H k :=
  ⟨h.1, fun X hX => (h.2 X hX).mono fun _ _ hadj => hGH hadj⟩

end IsVertexConnected

@[simp]
theorem isVertexConnected_zero {G : SimpleGraph V} : IsVertexConnected G 0 ↔ Nonempty V := by
  simp [IsVertexConnected, pos_iff_ne_zero, ENat.card_eq_zero_iff_empty, not_isEmpty_iff]

theorem isVertexConnected_one {G : SimpleGraph V} :
    IsVertexConnected G 1 ↔ Nontrivial V ∧ G.Connected := by
  refine ⟨fun h => ⟨h.nontrivial le_rfl, h.connected le_rfl⟩,
    fun ⟨_, hc⟩ => ⟨by simp, fun X hX => ?_⟩⟩
  obtain rfl : X = ∅ := by simpa [Order.lt_one_iff] using hX
  exact Set.compl_empty ▸ G.induceUnivIso.connected_iff.mpr hc

end Cslib.ForMathlib.SimpleGraph

namespace SimpleGraph

open Cslib.ForMathlib.SimpleGraph

variable {V : Type*}

/-- A graph `G` is `k`-vertex-connected iff `|V| > k` and no two distinct vertices are separated
by fewer than `k` vertices. -/
theorem isVertexConnected_iff_forall_isVertexSeparator {G : SimpleGraph V} {k : ℕ} :
    IsVertexConnected G k ↔
      (k : ℕ∞) < ENat.card V ∧
        ∀ ⦃u v : V⦄, u ≠ v → ∀ T : Finset V, G.IsVertexSeparator u v T → k ≤ T.card := by
  refine ⟨fun h => ⟨h.1, fun u v _ T hT => by_contra fun hTk => ?_⟩,
    fun ⟨hcard, hsep⟩ => ⟨hcard, fun X hX => ?_⟩⟩
  · obtain ⟨hu, hv, hnr⟩ := isVertexSeparator_iff_not_reachable_induce.mp hT
    exact hnr ((h.2 T
      (by simpa [Set.encard_coe_eq_coe_finsetCard] using lt_of_not_ge hTk)).preconnected
      ⟨u, hu⟩ ⟨v, hv⟩)
  · have hfin : X.Finite := Set.encard_lt_top_iff.mp (hX.trans_le le_top)
    let T := hfin.toFinset
    have hTX : (T : Set V) = X := hfin.coe_toFinset
    have hTcard : T.card < k :=
      Nat.cast_lt.mp (Set.encard_coe_eq_coe_finsetCard T ▸ hTX.symm ▸ hX)
    have : Nonempty (Xᶜ : Set V) := (Set.ne_empty_iff_nonempty.mp fun h =>
      lt_irrefl _ ((Set.encard_univ V ▸ Set.compl_empty_iff.mp h ▸ hX).trans hcard)).to_subtype
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => (eq_or_ne u v).elim
      (fun h => (Subtype.ext h : (⟨u, hu⟩ : (Xᶜ : Set V)) = ⟨v, hv⟩) ▸ .rfl) fun huv =>
      by_contra fun hnr => not_le_of_gt hTcard <| hsep huv T <|
        isVertexSeparator_iff_not_reachable_induce.mpr
          ⟨fun h => hu (hTX ▸ h), fun h => hv (hTX ▸ h), fun hr =>
            hnr (hr.map (⟨fun y => ⟨y.val, hTX ▸ y.property⟩, id⟩ :
              G.induce (T : Set V)ᶜ →g G.induce Xᶜ))⟩⟩

/-- A `u`–`v` path (`u ≠ v`) whose support is not `[u, v]` contains an internal vertex `∉ {u, v}`.
-/
theorem exists_internal_mem_support_of_support_ne {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    {w : G.Walk u v} (hw : w.IsPath) (hs : w.support ≠ [u, v]) :
    ∃ x ∈ w.support, x ≠ u ∧ x ≠ v := by
  rcases w with _ | @⟨_, w₁, _, _, _ | @⟨_, _, _, _, q⟩⟩
  · exact absurd rfl huv
  · exact absurd rfl hs
  · have hnd := hw.support_nodup
    simp only [Walk.support_cons, List.nodup_cons] at hnd
    exact ⟨w₁, by simp, fun h => hnd.1 (h ▸ by simp),
      fun h => hnd.2.1 (h ▸ Walk.end_mem_support q)⟩

/-- If two distinct vertices `u ≠ v` are joined by `k` distinct pairwise internally disjoint paths,
then `G` has strictly more than `k` vertices. -/
theorem card_gt_of_injective_internallyDisjoint {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    {k : ℕ} {W : Fin k → G.Walk u v} (hinj : Function.Injective W) (hW : ∀ i, (W i).IsPath)
    (hdisj : InternallyDisjoint W) : (k : ℕ∞) < ENat.card V := by
  classical
  let I : Finset (Fin k) := Finset.univ.filter fun i => (W i).support ≠ [u, v]
  have hIcard : k - 1 ≤ I.card := by
    have hsub : (Finset.univ \ I).card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
      simp only [I, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
        not_not] at hi hj
      exact hinj (Walk.ext_support (hi.trans hj.symm))
    finset_card
  choose x hxm hxu hxv using fun i (hi : i ∈ I) =>
    exists_internal_mem_support_of_support_ne huv (hW i) (Finset.mem_filter.mp hi).2
  let img := I.attach.image fun i => x i.val i.property
  have hxinj : Function.Injective fun i : I => x i.val i.property := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ (hij : x i hi = x j hj)
    exact by_contra fun hne => (hdisj (hne ∘ Subtype.ext) _ (hxm i hi)
      (hij ▸ hxm j hj)).elim (hxu i hi) (hxv i hi)
  have hScard : k < (insert u (insert v img)).card := by
    finset_card [Finset.card_image_of_injective _ hxinj, I.card_attach,
      (by simp [img, hxu] : u ∉ img), (by simp [img, hxv] : v ∉ img)]
  exact (mod_cast hScard : (k : ℕ∞) < (insert u (insert v img)).card).trans_le
    (Set.encard_coe_eq_coe_finsetCard _ ▸ Set.encard_le_card)

/-- If `|V| > k` and every pair of distinct vertices has `k` pairwise internally disjoint paths,
then `G` is `k`-vertex-connected. -/
theorem isVertexConnected_of_forall_exists_internallyDisjoint {G : SimpleGraph V} {k : ℕ}
    (hcard : (k : ℕ∞) < ENat.card V)
    (hpaths : ∀ ⦃u v : V⦄, u ≠ v →
      ∃ W : Fin k → G.Walk u v, (∀ i, (W i).IsPath) ∧ InternallyDisjoint W) :
    IsVertexConnected G k :=
  isVertexConnected_iff_forall_isVertexSeparator.mpr ⟨hcard, fun _ _ huv _ hT =>
    let ⟨_, _, hdisj⟩ := hpaths huv
    card_le_card_of_internallyDisjoint_of_isVertexSeparator hdisj hT⟩

/-- In a graph with at least two vertices, having `k` distinct pairwise internally disjoint paths
between every pair of distinct vertices implies `G` is `k`-vertex-connected. -/
theorem isVertexConnected_of_nontrivial_of_forall_exists_injective_internallyDisjoint
    [Nontrivial V] {G : SimpleGraph V} {k : ℕ}
    (hpaths : ∀ ⦃u v : V⦄, u ≠ v →
      ∃ W : Fin k → G.Walk u v,
        Function.Injective W ∧ (∀ i, (W i).IsPath) ∧ InternallyDisjoint W) :
    IsVertexConnected G k := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨W, hinj, hW, hdisj⟩ := hpaths huv
  exact isVertexConnected_of_forall_exists_internallyDisjoint
    (card_gt_of_injective_internallyDisjoint huv hinj hW hdisj)
    fun _ _ hab => let ⟨W', _, hW', hdisj'⟩ := hpaths hab; ⟨W', hW', hdisj'⟩

/-- If `u` and `v` are distinct and non-adjacent, pairwise internally disjoint `u`–`v` paths are
automatically distinct. -/
theorem injective_of_internallyDisjoint_of_not_adj {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hadj : ¬ G.Adj u v) {ι : Type*} {W : ι → G.Walk u v} (hW : ∀ i, (W i).IsPath)
    (hdisj : InternallyDisjoint W) : Function.Injective W := by
  intro i j hij
  by_contra hne
  have hs : (W i).support ≠ [u, v] := by
    rcases hw : W i with _ | @⟨_, _, _, h₁, _ | @⟨_, _, _, _, _⟩⟩
    · exact (huv rfl).elim
    · exact (hadj h₁).elim
    · simp [Walk.support_cons]
  obtain ⟨x, hxm, hxu, hxv⟩ := exists_internal_mem_support_of_support_ne huv (hW i) hs
  exact (hdisj hne x hxm (hij ▸ hxm)).elim hxu hxv

/-- Equivalence between an injective `Fin k`-indexed family and a `k`-element `Finset` of
internally disjoint `u`–`v` paths. -/
theorem exists_injective_internallyDisjoint_iff_exists_finset {G : SimpleGraph V} {u v : V}
    {k : ℕ} :
    (∃ W : Fin k → G.Walk u v,
        Function.Injective W ∧ (∀ i, (W i).IsPath) ∧ InternallyDisjoint W) ↔
      ∃ P : Finset (G.Walk u v), P.card = k ∧ (∀ w ∈ P, w.IsPath) ∧
        (P : Set (G.Walk u v)).Pairwise
          (fun w₁ w₂ => ∀ x ∈ w₁.support, x ∈ w₂.support → x = u ∨ x = v) := by
  classical
  refine ⟨fun ⟨W, hinj, hW, hdisj⟩ =>
    ⟨Finset.univ.image W, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin], by simpa using hW, fun w₁ hw₁ w₂ hw₂ hne => ?_⟩,
    fun ⟨P, hPcard, hW, hdisj⟩ => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw₁)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw₂)
    exact hdisj fun h => hne (congrArg W h)
  · let e := (P.equivFinOfCardEq hPcard).symm
    exact ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h),
      fun i => hW _ (e i).property,
      fun _ _ hij => hdisj (e _).property (e _).property fun h => hij (e.injective (Subtype.ext h))⟩

/-- A simple `u`–`v` path containing the edge `s(u, v)` must be the single-edge walk `[u, v]`. -/
theorem support_eq_pair_of_mem_edges_of_isPath {G : SimpleGraph V} {u v : V} {w : G.Walk u v}
    (hw : w.IsPath) (he : s(u, v) ∈ w.edges) : w.support = [u, v] := by
  rcases w with _ | @⟨_, w₁, _, h₁, _ | @⟨_, w₂, _, h₂, q⟩⟩
  · simp at he
  · rfl
  · exfalso
    have hnd := hw.support_nodup
    simp only [Walk.support_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with he | he
    · exact (Sym2.eq_iff.mp he).elim (fun ⟨_, hvw⟩ => hnd.2.1 (hvw ▸ Walk.end_mem_support q))
        fun ⟨huw, _⟩ => G.ne_of_adj h₁ huw
    · exact hnd.1 (Walk.fst_mem_support_of_mem_edges _ he)

/-- Distinct pairwise internally disjoint paths between `u` and `v` are pairwise edge-disjoint. -/
theorem edgeDisjoint_of_injective_internallyDisjoint {G : SimpleGraph V} {u v : V} {ι : Type*}
    {W : ι → G.Walk u v} (hinj : Function.Injective W) (hW : ∀ i, (W i).IsPath)
    (hdisj : InternallyDisjoint W) :
    Pairwise fun i j => ∀ e ∈ (W i).edges, e ∉ (W j).edges := by
  intro i j hij e hei hej
  induction e using Sym2.ind with
  | _ x y =>
    have hx := hdisj hij x (Walk.fst_mem_support_of_mem_edges _ hei)
      (Walk.fst_mem_support_of_mem_edges _ hej)
    have hy := hdisj hij y (Walk.snd_mem_support_of_mem_edges _ hei)
      (Walk.snd_mem_support_of_mem_edges _ hej)
    have heuv : s(x, y) = s(u, v) := by
      have hxy : x ≠ y := G.ne_of_adj (Walk.adj_of_mem_edges _ hei)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hxy | rfl | exact Sym2.eq_swap
    exact hij <| hinj <| Walk.ext_support <|
      (support_eq_pair_of_mem_edges_of_isPath (hW i) (heuv ▸ hei)).trans
      (support_eq_pair_of_mem_edges_of_isPath (hW j) (heuv ▸ hej)).symm

/-- A vertex outside a component of `G - v` can reach `v` while avoiding that component,
provided it could reach `v` in `G`. In particular, all such vertices lie in the same
component of the complement if `G` is connected. -/
theorem Reachable.avoiding_component_after_delete {G : SimpleGraph V} {u v : V}
    (h : G.Reachable u v) (C : (G.induce {w | w ≠ v}).ConnectedComponent)
    (hu : u ∉ Subtype.val '' C.supp) :
    (G.induce (Subtype.val '' C.supp)ᶜ).Reachable
      ⟨u, hu⟩ ⟨v, fun ⟨x, _, hx⟩ => x.property hx⟩ := by
  let A := (Subtype.val '' C.supp)ᶜ
  have hv : v ∈ A := fun ⟨x, _, hx⟩ => x.property hx
  obtain ⟨p⟩ := h
  suffices ∀ {a b} (p : G.Walk a b) (ha : a ∈ A), b = v →
      (G.induce A).Reachable ⟨a, ha⟩ ⟨v, hv⟩ from this p hu rfl
  intro a b p
  induction p with
  | nil => exact fun _ h => h ▸ .rfl
  | @cons a b _ hab _ ih =>
    intro ha hc
    rcases eq_or_ne a v with rfl | hav
    · exact .rfl
    · have hb : b ∈ A := by
        rintro ⟨y, hy, rfl⟩
        exact ha ⟨⟨a, hav⟩,
          (C.mem_supp_congr_adj (show (G.induce {w | w ≠ v}).Adj ⟨a, hav⟩ y from hab)).mpr hy, rfl⟩
      exact (Adj.reachable (show (G.induce A).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)).trans (ih hb hc)

end SimpleGraph
