/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic

/-!
# Tree partitions and tree-partition-width

A *tree partition* of a simple graph `G` on `V` is a tree `T` on an index type `ι` together with a
finite *bag* `bag t ⊆ V` for every node `t`, such that

1. every vertex lies in some bag;
2. distinct bags are pairwise disjoint;
3. the endpoints of every edge of `G` lie either in the same bag or in adjacent bags of `T`

[Seese1985], [Wood2009]. The *width* of a tree partition with finitely many
nodes is the largest bag size, and the *tree-partition-width*
`Cslib.ForMathlib.SimpleGraph.treePartitionWidth G` is the least width of a tree partition of `G`
with finitely many nodes. Following
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic`, we minimize over
`Fin n`-indexed tree partitions in `ℕ∞` (`Cslib.ForMathlib.SimpleGraph.etreePartitionWidth`, equal
to `⊤` iff `V` is infinite) and truncate to `ℕ`.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.TreePartition G ι`: a tree partition of `G` indexed by a tree on
  `ι`.
* `Cslib.ForMathlib.SimpleGraph.TreePartition.width`: maximum bag cardinality on a finite index
  type.
* `Cslib.ForMathlib.SimpleGraph.TreePartition.reindex`,
  `Cslib.ForMathlib.SimpleGraph.TreePartition.comap`,
  `Cslib.ForMathlib.SimpleGraph.TreePartition.singleBag`,
  `Cslib.ForMathlib.SimpleGraph.TreePartition.ofIsTree`: index transport, pullback along injective
  graph homomorphisms, the single-bag partition, and the singleton-bag partition of a tree.
* `Cslib.ForMathlib.SimpleGraph.etreePartitionWidth`,
  `Cslib.ForMathlib.SimpleGraph.treePartitionWidth`: extended (`ℕ∞`) and truncated (`ℕ`)
  tree-partition-width.
* `Cslib.ForMathlib.SimpleGraph.TreePartition.toTreeDecomposition`: the tree decomposition of width
  at most `2 * P.width - 1` obtained by uniting each bag with its parent bag in the rooted index
  tree.

## Main results

* `Cslib.ForMathlib.SimpleGraph.etreePartitionWidth_le_of_hom`,
  `Cslib.ForMathlib.SimpleGraph.treePartitionWidth_le_of_hom`,
  `Cslib.ForMathlib.SimpleGraph.treePartitionWidth_mono`,
  `Cslib.ForMathlib.SimpleGraph.Iso.treePartitionWidth_eq`: monotonicity under injective
  homomorphisms and subgraphs, and isomorphism invariance.
* `Cslib.ForMathlib.SimpleGraph.treePartitionWidth_eq_zero_iff`: for finite `V`,
  `treePartitionWidth G = 0` iff `IsEmpty V`.
* `Cslib.ForMathlib.SimpleGraph.treePartitionWidth_le_one_iff`,
  `Cslib.ForMathlib.SimpleGraph.IsTree.treePartitionWidth_eq_one`: a finite graph has
  tree-partition-width at most `1` iff it is acyclic (a forest), and every finite tree has
  tree-partition-width `1`.
* `Cslib.ForMathlib.SimpleGraph.treewidth_le_two_mul_treePartitionWidth_sub_one`: Seese's bound
  `G.treewidth ≤ 2 * treePartitionWidth G - 1` (`G.treewidth + 1 ≤ 2 * treePartitionWidth G` when
  `V` is nonempty) [Seese1985], [Wood2009].
* `Cslib.ForMathlib.SimpleGraph.treePartitionWidth_top`:
  `treePartitionWidth (⊤ : SimpleGraph V) = (|V| + 1) / 2`, witnessing tightness of Seese's bound
  on complete graphs.

## References

* [D. Seese, *Tree-partite graphs and the complexity of algorithms*][Seese1985]
* [D. R. Wood, *On tree-partition-width*][Wood2009]
-/

public section

namespace Cslib.ForMathlib.SimpleGraph

open _root_.SimpleGraph

universe uV uW uι uκ

variable {V : Type uV} {W : Type uW} {ι : Type uι} {κ : Type uκ}

/-- A *tree partition* of a simple graph `G` indexed by a tree on `ι`: pairwise disjoint finite bags
covering `V` such that every edge of `G` lies within a single bag or between adjacent bags of the
index tree [Seese1985], [Wood2009]. -/
structure TreePartition (G : SimpleGraph V) (ι : Type uι) where
  /-- The index tree. -/
  tree : SimpleGraph ι
  /-- The index graph is a tree. -/
  isTree : tree.IsTree
  /-- The finite bag of vertices assigned to each tree node. -/
  bag : ι → Finset V
  /-- Every vertex belongs to at least one bag. -/
  exists_mem_bag (v : V) : ∃ t, v ∈ bag t
  /-- Distinct nodes have pairwise disjoint bags. -/
  pairwise_disjoint : Pairwise fun s t => Disjoint (bag s) (bag t)
  /-- Every edge of `G` has endpoints in the same bag or in adjacent bags of `tree`. -/
  adj_or_eq ⦃u v : V⦄ : G.Adj u v → ∀ s t, u ∈ bag s → v ∈ bag t → s = t ∨ tree.Adj s t

namespace TreePartition

variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- Two bags sharing a vertex are equal. -/
theorem eq_of_mem_bag (P : TreePartition G ι) {s t : ι} {v : V}
    (hs : v ∈ P.bag s) (ht : v ∈ P.bag t) : s = t :=
  Classical.byContradiction fun hne => Finset.disjoint_left.mp (P.pairwise_disjoint hne) hs ht

/-- The width of a tree partition with finitely many nodes: the largest bag cardinality. -/
def width [Fintype ι] (P : TreePartition G ι) : ℕ :=
  Finset.univ.sup fun t => (P.bag t).card

theorem width_le_iff [Fintype ι] (P : TreePartition G ι) {k : ℕ} :
    P.width ≤ k ↔ ∀ t, (P.bag t).card ≤ k := by
  simp [width]

theorem card_bag_le [Fintype ι] (P : TreePartition G ι) (t : ι) :
    (P.bag t).card ≤ P.width :=
  P.width_le_iff.mp le_rfl t

/-- Finitely many finite bags cover `V`, so a graph admitting a tree partition over a finite index
type has a finite vertex type. -/
theorem finite [Finite ι] (P : TreePartition G ι) : Finite V :=
  Set.finite_univ_iff.mp <| (Set.finite_iUnion fun t => (P.bag t).finite_toSet).subset fun v _ =>
    (P.exists_mem_bag v).elim fun t ht => Set.mem_iUnion.mpr ⟨t, ht⟩

/-- Transport a tree partition along an equivalence of index types. -/
def reindex (P : TreePartition G ι) (e : ι ≃ κ) : TreePartition G κ where
  tree := P.tree.comap e.symm
  isTree := (Iso.comap e.symm P.tree).symm.isTree_iff.mp P.isTree
  bag := P.bag ∘ e.symm
  exists_mem_bag v := let ⟨t, ht⟩ := P.exists_mem_bag v; ⟨e t, by simpa using ht⟩
  pairwise_disjoint _ _ hab := P.pairwise_disjoint fun h => hab (e.symm.injective h)
  adj_or_eq _ _ huv a b hu hv :=
    (P.adj_or_eq huv (e.symm a) (e.symm b) hu hv).imp (fun h => e.symm.injective h) id

@[simp]
theorem reindex_bag (P : TreePartition G ι) (e : ι ≃ κ) (a : κ) :
    (P.reindex e).bag a = P.bag (e.symm a) := by
  unfold reindex
  rfl

@[simp]
theorem width_reindex [Fintype ι] [Fintype κ] (P : TreePartition G ι) (e : ι ≃ κ) :
    (P.reindex e).width = P.width :=
  le_antisymm ((P.reindex e).width_le_iff.mpr fun _ => P.card_bag_le _)
    (P.width_le_iff.mpr fun t => by simpa using (P.reindex e).card_bag_le (e t))

/-- Pull a tree partition of `G` back along an injective graph homomorphism `H →g G`. -/
noncomputable def comap (P : TreePartition G ι) (f : H →g G) (hf : Function.Injective f) :
    TreePartition H ι where
  tree := P.tree
  isTree := P.isTree
  bag t := (P.bag t).preimage f hf.injOn
  exists_mem_bag v := let ⟨t, ht⟩ := P.exists_mem_bag (f v); ⟨t, by simpa using ht⟩
  pairwise_disjoint _ _ hst := Finset.disjoint_left.mpr fun _ hvs hvt =>
    Finset.disjoint_left.mp (P.pairwise_disjoint hst)
      (Finset.mem_preimage.mp hvs) (Finset.mem_preimage.mp hvt)
  adj_or_eq _ _ huv s t hu hv :=
    P.adj_or_eq (f.map_rel huv) s t (Finset.mem_preimage.mp hu) (Finset.mem_preimage.mp hv)

@[simp]
theorem mem_comap_bag (P : TreePartition G ι) (f : H →g G) (hf : Function.Injective f)
    {t : ι} {v : W} : v ∈ (P.comap f hf).bag t ↔ f v ∈ P.bag t := by
  simp only [comap, Finset.mem_preimage]

theorem width_comap_le [Fintype ι] (P : TreePartition G ι) (f : H →g G)
    (hf : Function.Injective f) : (P.comap f hf).width ≤ P.width :=
  (P.comap f hf).width_le_iff.mpr fun t =>
    (Finset.card_le_card_of_injOn f (fun _ => (P.mem_comap_bag f hf).mp) hf.injOn).trans
      (P.card_bag_le t)

/-- The single-bag tree partition of a finite graph, of width `Fintype.card V`. -/
def singleBag [Fintype V] (G : SimpleGraph V) : TreePartition G (Fin 1) where
  tree := ⊥
  isTree := IsTree.of_subsingleton
  bag _ := Finset.univ
  exists_mem_bag _ := ⟨0, Finset.mem_univ _⟩
  pairwise_disjoint i j hij := absurd (Subsingleton.elim i j) hij
  adj_or_eq _ _ _ i j _ _ := Or.inl (Subsingleton.elim i j)

@[simp]
theorem width_singleBag [Fintype V] (G : SimpleGraph V) :
    (singleBag G).width = Fintype.card V := by
  simp [singleBag, width]

/-- Every tree is a singleton-bag tree partition of itself [Wood2009]. -/
def ofIsTree (hG : G.IsTree) : TreePartition G V where
  tree := G
  isTree := hG
  bag v := {v}
  exists_mem_bag v := ⟨v, Finset.mem_singleton_self v⟩
  pairwise_disjoint _ _ hst := Finset.disjoint_singleton.mpr hst
  adj_or_eq _ _ huv s t hu hv :=
    Or.inr (by rwa [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at huv)

@[simp]
theorem width_ofIsTree [Fintype V] (hG : G.IsTree) : (ofIsTree hG).width = 1 := by
  have : Nonempty V := hG.connected.nonempty
  exact le_antisymm ((ofIsTree hG).width_le_iff.mpr fun v => by simp [ofIsTree])
    (by simpa [ofIsTree] using (ofIsTree hG).card_bag_le (Classical.arbitrary V))

/-- Pairing each bag of a tree partition `P` with its parent bag in the index tree (rooted at an
arbitrary node) yields a tree decomposition of `G` on the same index tree, of width at most
`2 * P.width - 1` [Seese1985]. -/
noncomputable def toTreeDecomposition [DecidableEq V] (P : TreePartition G ι) :
    G.TreeDecomposition ι :=
  let r : ι := P.isTree.connected.nonempty.some
  let par : ι → ι := P.isTree.parent r
  { tree := P.tree
    isTree := P.isTree
    bag := fun t => P.bag t ∪ P.bag (par t)
    exists_mem_bag := fun v => let ⟨t, ht⟩ := P.exists_mem_bag v; ⟨t, Finset.mem_union_left _ ht⟩
    exists_adj_mem_bag := fun {u v} hadj => by
      obtain ⟨s, hs⟩ := P.exists_mem_bag u
      obtain ⟨t, ht⟩ := P.exists_mem_bag v
      rcases P.adj_or_eq hadj s t hs ht with rfl | hadjT
      · exact ⟨s, Finset.mem_union_left _ hs, Finset.mem_union_left _ ht⟩
      · rcases (P.isTree.adj_iff_parent r).mp hadjT with ⟨_, hpar⟩ | ⟨_, hpar⟩
        · exact ⟨s, Finset.mem_union_left _ hs, Finset.mem_union_right _ (by rwa [show par s = t
            from hpar])⟩
        · exact ⟨t, Finset.mem_union_right _ (by rwa [show par t = s from hpar]),
            Finset.mem_union_left _ ht⟩
    preconnected_bag := fun v ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ => by
      obtain ⟨i₀, hi₀⟩ := P.exists_mem_bag v
      have hreach : ∀ k (hk : v ∈ P.bag k ∪ P.bag (par k)),
          (P.tree.induce {t | v ∈ P.bag t ∪ P.bag (par t)}).Reachable
            ⟨k, hk⟩ ⟨i₀, Finset.mem_union_left _ hi₀⟩ := fun k hk => by
        rcases Finset.mem_union.mp hk with h1 | h2
        · cases P.eq_of_mem_bag h1 hi₀
          exact Reachable.refl _
        · have hpar : par k = i₀ := P.eq_of_mem_bag h2 hi₀
          by_cases hkr : k = r
          · rw [hkr, show par r = r from P.isTree.parent_self r] at hpar
            have hki : k = i₀ := hkr.trans hpar
            cases hki
            exact Reachable.refl _
          · have hadj : P.tree.Adj k i₀ := hpar ▸ P.isTree.adj_parent r hkr
            exact Adj.reachable hadj
      exact (hreach i₁ hi₁).trans (hreach i₂ hi₂).symm }

theorem width_toTreeDecomposition_le [DecidableEq V] [Fintype ι] (P : TreePartition G ι) :
    P.toTreeDecomposition.width ≤ 2 * P.width - 1 :=
  P.toTreeDecomposition.width_le_iff.mpr fun t =>
    (Finset.card_union_le _ _).trans <|
      (Nat.add_le_add (P.card_bag_le t) (P.card_bag_le _)).trans (by omega)

end TreePartition

/-! ### Tree-partition-width -/

variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- The extended tree-partition-width of `G` in `ℕ∞`: the infimum of `P.width` over all tree
partitions of `G` on `Fin n`, or `⊤` when `V` is infinite. -/
noncomputable def etreePartitionWidth (G : SimpleGraph V) : ℕ∞ :=
  ⨅ P : Σ n : ℕ, TreePartition G (Fin n), (P.2.width : ℕ∞)

theorem etreePartitionWidth_le_width [Fintype ι] (P : TreePartition G ι) :
    etreePartitionWidth G ≤ P.width :=
  (iInf_le _ ⟨_, P.reindex (Fintype.equivFin ι)⟩).trans_eq (by simp)

theorem exists_width_eq_etreePartitionWidth (h : etreePartitionWidth G ≠ ⊤) :
    ∃ n, ∃ P : TreePartition G (Fin n), (P.width : ℕ∞) = etreePartitionWidth G :=
  have : Nonempty (Σ n : ℕ, TreePartition G (Fin n)) :=
    not_isEmpty_iff.mp fun _ => h (iInf_of_empty _)
  let ⟨⟨n, P⟩, hP⟩ := ciInf_mem fun P : Σ n : ℕ, TreePartition G (Fin n) => (P.2.width : ℕ∞)
  ⟨n, P, hP⟩

theorem le_etreePartitionWidth_iff {k : ℕ∞} :
    k ≤ etreePartitionWidth G ↔ ∀ n (P : TreePartition G (Fin n)), k ≤ P.width :=
  ⟨fun h _ P => h.trans (etreePartitionWidth_le_width P), fun h => le_iInf fun P => h _ P.2⟩

theorem etreePartitionWidth_le_card [Fintype V] : etreePartitionWidth G ≤ Fintype.card V :=
  (etreePartitionWidth_le_width (TreePartition.singleBag G)).trans_eq (by simp)

theorem etreePartitionWidth_ne_top [Finite V] : etreePartitionWidth G ≠ ⊤ := by
  cases nonempty_fintype V
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) etreePartitionWidth_le_card

/-- `etreePartitionWidth G = ⊤` if and only if `V` is infinite. -/
theorem etreePartitionWidth_eq_top_iff : etreePartitionWidth G = ⊤ ↔ Infinite V :=
  ⟨fun h => Classical.byContradiction fun hV =>
      @etreePartitionWidth_ne_top _ _ (not_infinite_iff_finite.mp hV) h,
    fun h => iInf_eq_top.mpr fun P => absurd P.2.finite (not_finite_iff_infinite.mpr h)⟩

/-- The *tree-partition-width* of `G` [Seese1985], [Wood2009]: the minimum width of a tree
partition of `G` with finitely many nodes (truncated to `0` when `V` is infinite). -/
noncomputable def treePartitionWidth (G : SimpleGraph V) : ℕ :=
  (etreePartitionWidth G).toNat

theorem coe_treePartitionWidth [Finite V] :
    (treePartitionWidth G : ℕ∞) = etreePartitionWidth G :=
  ENat.natCast_toNat etreePartitionWidth_ne_top

theorem treePartitionWidth_le_width [Finite V] [Fintype ι] (P : TreePartition G ι) :
    treePartitionWidth G ≤ P.width :=
  ENat.natCast_le_natCast.mp (coe_treePartitionWidth.trans_le (etreePartitionWidth_le_width P))

theorem exists_width_eq_treePartitionWidth [Finite V] :
    ∃ n, ∃ P : TreePartition G (Fin n), P.width = treePartitionWidth G :=
  let ⟨n, P, hP⟩ := exists_width_eq_etreePartitionWidth (G := G) etreePartitionWidth_ne_top
  ⟨n, P, ENat.natCast_inj.mp (hP.trans coe_treePartitionWidth.symm)⟩

theorem le_treePartitionWidth_iff [Finite V] {k : ℕ} :
    k ≤ treePartitionWidth G ↔ ∀ n (P : TreePartition G (Fin n)), k ≤ P.width :=
  ⟨fun h _ P => h.trans (treePartitionWidth_le_width P), fun h =>
    (exists_width_eq_treePartitionWidth (G := G)).elim fun n ⟨P, hP⟩ => hP ▸ h n P⟩

theorem treePartitionWidth_le_iff [Finite V] {k : ℕ} :
    treePartitionWidth G ≤ k ↔ ∃ n, ∃ P : TreePartition G (Fin n), P.width ≤ k :=
  ⟨fun h => (exists_width_eq_treePartitionWidth (G := G)).elim fun n ⟨P, hP⟩ =>
      ⟨n, P, hP.trans_le h⟩,
    fun ⟨_, P, hP⟩ => (treePartitionWidth_le_width P).trans hP⟩

theorem treePartitionWidth_le_card [Fintype V] : treePartitionWidth G ≤ Fintype.card V :=
  (treePartitionWidth_le_width (TreePartition.singleBag G)).trans_eq
    (TreePartition.width_singleBag G)

/-- Extended tree-partition-width does not increase along injective graph homomorphisms. -/
theorem etreePartitionWidth_le_of_hom (f : H →g G) (hf : Function.Injective f) :
    etreePartitionWidth H ≤ etreePartitionWidth G :=
  le_etreePartitionWidth_iff.mpr fun _ P =>
    (etreePartitionWidth_le_width (P.comap f hf)).trans
      (ENat.natCast_le_natCast.mpr (P.width_comap_le f hf))

/-- Tree-partition-width does not increase along injective homomorphisms into a finite graph. -/
theorem treePartitionWidth_le_of_hom [Finite V] (f : H →g G) (hf : Function.Injective f) :
    treePartitionWidth H ≤ treePartitionWidth G :=
  ENat.toNat_le_toNat (etreePartitionWidth_le_of_hom f hf) etreePartitionWidth_ne_top

/-- Tree-partition-width is monotone under taking subgraphs. -/
theorem treePartitionWidth_mono [Finite V] {G' : SimpleGraph V} (h : G' ≤ G) :
    treePartitionWidth G' ≤ treePartitionWidth G :=
  treePartitionWidth_le_of_hom (Hom.ofLE h) Function.injective_id

theorem Iso.etreePartitionWidth_eq (e : G ≃g H) :
    etreePartitionWidth G = etreePartitionWidth H :=
  le_antisymm (etreePartitionWidth_le_of_hom e.toHom e.injective)
    (etreePartitionWidth_le_of_hom e.symm.toHom e.symm.injective)

theorem Iso.treePartitionWidth_eq (e : G ≃g H) :
    treePartitionWidth G = treePartitionWidth H :=
  congrArg ENat.toNat (Iso.etreePartitionWidth_eq e)

/-! ### Basic characterizations and Seese's treewidth lower bound -/

/-- A finite graph has tree-partition-width `0` if and only if its vertex type is empty. -/
theorem treePartitionWidth_eq_zero_iff [Finite V] : treePartitionWidth G = 0 ↔ IsEmpty V := by
  cases nonempty_fintype V
  exact ⟨fun h => ⟨fun v =>
      let ⟨_, P, hP⟩ := exists_width_eq_treePartitionWidth (G := G)
      let ⟨t, ht⟩ := P.exists_mem_bag v
      (Finset.card_pos.mpr ⟨v, ht⟩).not_ge ((P.card_bag_le t).trans (hP.trans h).le)⟩,
    fun _ => Nat.eq_zero_of_le_zero <| treePartitionWidth_le_card.trans (by simp)⟩

theorem treePartitionWidth_pos [Finite V] [Nonempty V] : 0 < treePartitionWidth G :=
  Nat.pos_of_ne_zero fun h => not_isEmpty_of_nonempty V (treePartitionWidth_eq_zero_iff.mp h)

/-- **Forests are the graphs of tree-partition-width at most `1`**: for finite `V`,
`treePartitionWidth G ≤ 1` if and only if `G` is acyclic. -/
theorem treePartitionWidth_le_one_iff [Finite V] : treePartitionWidth G ≤ 1 ↔ G.IsAcyclic := by
  cases nonempty_fintype V
  refine ⟨fun h => ?_, fun hG => (isEmpty_or_nonempty V).elim
    (fun hE => (treePartitionWidth_eq_zero_iff.mpr hE).le.trans (Nat.zero_le 1)) fun _ =>
      let ⟨_, hGT, _, hT⟩ := (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top hG
      (treePartitionWidth_mono hGT).trans <|
        (treePartitionWidth_le_width (TreePartition.ofIsTree hT)).trans_eq
          (TreePartition.width_ofIsTree hT)⟩
  obtain ⟨_, P, hP⟩ := treePartitionWidth_le_iff.mp h
  choose f hf using P.exists_mem_bag
  have hfi : Function.Injective f := fun u v huv =>
    Finset.card_le_one.mp ((P.card_bag_le (f u)).trans hP) u (hf u) v (huv ▸ hf v)
  exact fun _ c hc => P.isTree.isAcyclic (c.map ⟨f, fun hadj =>
    (P.adj_or_eq hadj _ _ (hf _) (hf _)).resolve_left fun heq => hadj.ne (hfi heq)⟩) (hc.map hfi)

/-- Every finite tree has tree-partition-width `1` [Wood2009]. -/
theorem IsTree.treePartitionWidth_eq_one [Finite V] (hG : G.IsTree) :
    treePartitionWidth G = 1 :=
  have := hG.connected.nonempty
  le_antisymm (treePartitionWidth_le_one_iff.mpr hG.isAcyclic) treePartitionWidth_pos

/-- **Seese's treewidth bound**: for every finite simple graph `G`,
`G.treewidth ≤ 2 * treePartitionWidth G - 1` [Seese1985], [Wood2009]. -/
theorem treewidth_le_two_mul_treePartitionWidth_sub_one [Finite V] (G : SimpleGraph V) :
    G.treewidth ≤ 2 * treePartitionWidth G - 1 := by
  classical
  obtain ⟨_, P, hP⟩ := exists_width_eq_treePartitionWidth (G := G)
  exact (treewidth_le_width P.toTreeDecomposition).trans (hP ▸ P.width_toTreeDecomposition_le)

/-- Nonempty form of Seese's bound: `G.treewidth + 1 ≤ 2 * treePartitionWidth G`
[Seese1985], [Wood2009]. -/
theorem treewidth_add_one_le_two_mul_treePartitionWidth [Finite V] [Nonempty V]
    (G : SimpleGraph V) : G.treewidth + 1 ≤ 2 * treePartitionWidth G :=
  Nat.add_le_of_le_sub (Nat.mul_pos two_pos treePartitionWidth_pos)
    (treewidth_le_two_mul_treePartitionWidth_sub_one G)

/-- **Tree-partition-width of complete graphs**: `treePartitionWidth (⊤ : SimpleGraph V)` is
`⌈|V| / 2⌉ = (Fintype.card V + 1) / 2`, witnessing tightness of Seese's bound for every even `|V|`.
-/
theorem treePartitionWidth_top [Fintype V] :
    treePartitionWidth (⊤ : SimpleGraph V) = (Fintype.card V + 1) / 2 := by
  classical
  set N := Fintype.card V
  set m := (N + 1) / 2
  refine le_antisymm ?_ (le_treePartitionWidth_iff.mpr fun _ P => ?_)
  · obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := m)
      ((Finset.card_univ (α := V)).symm ▸ by omega)
    let P₀ : TreePartition (⊤ : SimpleGraph V) Bool :=
      { tree := ⊤
        isTree := ⟨connected_top, fun _ c hc => by
          have := hc.three_le_length
          have := hc.support_nodup.length_le_card
          rw [List.length_tail, Walk.length_support, Fintype.card_bool] at this
          omega⟩
        bag := fun t => if t then A else Aᶜ
        exists_mem_bag := fun v =>
          if hv : v ∈ A then ⟨true, by simp [hv]⟩ else ⟨false, by simp [hv]⟩
        pairwise_disjoint := fun s t hst => by
          cases s <;> cases t <;> simp [disjoint_compl_right, disjoint_compl_left] at hst ⊢
        adj_or_eq := fun _ _ _ s t _ _ => em (s = t) }
    refine (treePartitionWidth_le_width P₀).trans (P₀.width_le_iff.mpr fun t => ?_)
    cases t <;> simp only [P₀, Bool.false_eq_true, ↓reduceIte, Finset.card_compl, hA] <;> omega
  · let S := Finset.univ.filter fun t => (P.bag t).Nonempty
    have hadjS {s t} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) : P.tree.Adj s t :=
      let ⟨u, hu⟩ := (Finset.mem_filter.1 hs).2
      let ⟨v, hv⟩ := (Finset.mem_filter.1 ht).2
      (P.adj_or_eq (fun huv : u = v => hst (P.eq_of_mem_bag hu (huv ▸ hv)))
        _ _ hu hv).resolve_left hst
    have hScard : S.card ≤ 2 := by
      by_contra hgt
      obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S.card)
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hT3
      exact absurd (congrArg Walk.length ((P.isTree.existsUnique_path a c).unique
        (show (Walk.cons (hadjS (hTS (by simp)) (hTS (by simp)) hab)
          (.cons (hadjS (hTS (by simp)) (hTS (by simp)) hbc) .nil)).IsPath from
            .cons (.cons .nil (by simp [hbc])) (by simp [hab, hac]))
        (show (Walk.cons (hadjS (hTS (by simp)) (hTS (by simp)) hac) .nil).IsPath from
          .cons .nil (by simp [hac])))) (by simp)
    have h2 : N ≤ 2 * P.width := (Finset.card_le_card (t := S.biUnion P.bag) fun v _ =>
      let ⟨t, ht⟩ := P.exists_mem_bag v
      Finset.mem_biUnion.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, v, ht⟩, ht⟩).trans <|
      Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun t _ => P.card_bag_le t).trans <|
      by simpa using Nat.mul_le_mul_right P.width hScard
    omega

end Cslib.ForMathlib.SimpleGraph
