/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.CompressionBlocks
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weight-capped compressions of multigraphs

`CslibFrontier/Computability/Circuit/Frontier/Layouts/Compression.lean` compresses a multigraph of
maximum degree `d` by merging adjacent blocks while bounding the cuts and their ordered prefixes.
The merge does not constrain block weights. Some quotient partitions also need to balance vertex
weights—such as input reads in a 3-way tensor cut, or vertex and boundary counts in recursive
carving bisections—blocks cannot be allowed to absorb a macroscopic fraction of the total weight.

`CappedCompression G w d M` adds a weight cap `M` on `(B.map w).sum` for a vertex weight
`w : V → ℕ`. Merging terminates at a *weight-saturated* compression (`Saturated`): any two distinct
blocks joined by an edge either have more than `d` edges leaving their union, or have combined
weight strictly above `M`.

For budget `d = 3`, call a block *heavy* when its weight exceeds `M / 2`. At most
`2 (∑ v, w v) / (M + 1)` blocks are heavy, and every non-heavy block of quotient degree `1` or `2`
must send every incident quotient edge to a heavy block (otherwise it could merge with its
neighbour, since `2 + 3 - 2 = 3`). Because each heavy block has quotient degree at most `3`, at
most `4` times as many blocks have quotient degree `1` or `2` as there are heavy blocks
(`Saturated.card_deg_one_two_mul_le`). Together with the cycle-rank and minimum-degree-two Euler
counts on connected blocks, this bounds the number of degree-three quotient blocks up to
`O((∑ w) / M)`.

## Main definitions

* `Cslib.Circuits.Frontier.Multigraph.CappedCompression`: a partition into nonempty connected
  blocks of cut at most `d` and weight at most `M`.
* `Cslib.Circuits.Frontier.Multigraph.CappedCompression.Saturated`: no weight-valid merge applies.
* `Cslib.Circuits.Frontier.Multigraph.CompressionBlocks.quotient`: the loopless quotient multigraph
  on the blocks.

## Main results

* `Cslib.Circuits.Frontier.Multigraph.CappedCompression.exists_saturated`: merging terminates when
  every single vertex has degree at most `d` and weight at most `M`.
* `Cslib.Circuits.Frontier.Multigraph.CappedCompression.Saturated.card_deg_one_two_mul_le`,
  `Cslib.Circuits.Frontier.Multigraph.CappedCompression.Saturated.mul_card_deg_one_two_le`: the
  number of degree-`1` and degree-`2` blocks is `O((∑ v, w v) / M)`.
* `Cslib.Circuits.Frontier.Multigraph.CappedCompression.card_deg_three_le_of_connected`: in a
  connected subcubic multigraph, `#Q₃ ≤ 2 β₁ + #Q₁`.
* `Cslib.Circuits.Frontier.Multigraph.CappedCompression.exists_unit_quotient` bounds the order
  of a connected quotient by the cycle rank and the number of marked vertices.
* `Cslib.Circuits.Frontier.Multigraph.CappedCompression.card_deg_three_add_le_of_two_le_deg`: in a
  loopless multigraph of minimum degree at least `2` with `2 |E| + b = 3 |V|`,
  `#Q₃ + b ≤ |V| + #Q₁`.
-/

public section

namespace Cslib.Circuits.Frontier.Multigraph

open Set

variable {V E : Type*}

/-- A *weight-capped compression* of `G` with vertex weights `w`, cut budget `d`, and block-weight
cap `M`. Each block lists its vertices without duplicates, induces a connected subgraph, has at
most `d` edges leaving it, and has total weight at most `M`. -/
structure CappedCompression (G : Multigraph V E) (w : V → ℕ) (d M : ℕ)
    extends CompressionBlocks G d where
  /-- Each block induces a connected subgraph of `G`. -/
  connected : ∀ B ∈ blocks, (G.induce {v | v ∈ B}).toSimpleGraph.Connected
  /-- Each block has total `w`-weight at most `M`. -/
  weight_le : ∀ B ∈ blocks, (B.map w).sum ≤ M

namespace CappedCompression

open CompressionBlocks

variable {G : Multigraph V E} {w : V → ℕ} {d M : ℕ}

/-- Singletons form a valid weight-capped compression when `G.MaxDegreeLE d` and `w v ≤ M`. -/
private def singletons [Fintype V] [DecidableEq V] [Finite E] (hG : G.MaxDegreeLE d)
    (hw : ∀ v, w v ≤ M) : CappedCompression G w d M where
  toCompressionBlocks := CompressionBlocks.singletons hG
  connected := by
    simp only [CompressionBlocks.blocks_singletons, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index,
      forall_apply_eq_imp_iff]
    intro v
    exact { preconnected := fun ⟨_, ha⟩ ⟨_, hb⟩ => by
              simp only [mem_ofPred_eq, List.mem_singleton] at ha hb
              subst ha hb
              exact .refl _
            nonempty := ⟨⟨v, List.mem_singleton_self v⟩⟩ }
  weight_le := by
    simp only [CompressionBlocks.blocks_singletons, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index,
      forall_apply_eq_imp_iff, List.map_singleton, List.sum_singleton]
    exact hw

/-- If two connected vertex sets are joined by an edge, their union induces a connected
subgraph. -/
private theorem connected_union_of_edgeCut_inter {S T : Set V}
    (hS : (G.induce S).toSimpleGraph.Connected) (hT : (G.induce T).toSimpleGraph.Connected)
    (hjoin : (G.edgeCut S ∩ G.edgeCut T).Nonempty) :
    (G.induce (S ∪ T)).toSimpleGraph.Connected := by
  obtain ⟨e, heS, heT⟩ := hjoin
  let inL : (G.induce S).toSimpleGraph →g (G.induce (S ∪ T)).toSimpleGraph :=
    ⟨fun x => ⟨x.val, Or.inl x.property⟩, fun hab => by
      rw [toSimpleGraph_induce] at hab ⊢
      exact hab⟩
  let inR : (G.induce T).toSimpleGraph →g (G.induce (S ∪ T)).toSimpleGraph :=
    ⟨fun x => ⟨x.val, Or.inr x.property⟩, fun hab => by
      rw [toSimpleGraph_induce] at hab ⊢
      exact hab⟩
  obtain ⟨a₀, b₀, hab₀⟩ : ∃ (a : S) (b : T),
      (G.induce (S ∪ T)).toSimpleGraph.Reachable (inL a) (inR b) := by
    by_cases hsS : G.src e ∈ S <;> by_cases hsT : G.src e ∈ T
    · exact ⟨⟨G.src e, hsS⟩, ⟨G.src e, hsT⟩, .refl _⟩
    · have htT : G.tgt e ∈ T := by_contra fun ht => heT (iff_of_false hsT ht)
      exact ⟨⟨G.src e, hsS⟩, ⟨G.tgt e, htT⟩,
        (G.induce (S ∪ T)).reachable_src_tgt ⟨e, Or.inl hsS, Or.inr htT⟩⟩
    · have htS : G.tgt e ∈ S := by_contra fun ht => heS (iff_of_false hsS ht)
      exact ⟨⟨G.tgt e, htS⟩, ⟨G.src e, hsT⟩,
        ((G.induce (S ∪ T)).reachable_src_tgt ⟨e, Or.inr hsT, Or.inl htS⟩).symm⟩
    · exact ⟨⟨G.tgt e, by_contra fun ht => heS (iff_of_false hsS ht)⟩,
        ⟨G.tgt e, by_contra fun ht => heT (iff_of_false hsT ht)⟩, .refl _⟩
  have reach_a₀ (z : {v // v ∈ S ∪ T}) : (G.induce (S ∪ T)).toSimpleGraph.Reachable (inL a₀) z :=
    z.property.elim (fun h => (hS.preconnected a₀ ⟨z.val, h⟩).map inL)
      fun h => hab₀.trans ((hT.preconnected b₀ ⟨z.val, h⟩).map inR)
  exact { preconnected := fun x y => (reach_a₀ x).symm.trans (reach_a₀ y), nonempty := ⟨inL a₀⟩ }

variable (c : CappedCompression G w d M)

/-- Merging two distinct blocks joined by an edge whose union satisfies both the cut budget and the
weight cap strictly decreases the number of blocks. -/
private theorem exists_merge {B B' : List V} (hB : B ∈ c.blocks) (hB' : B' ∈ c.blocks)
    (hne : B ≠ B') (hjoin : (G.edgeCut {v | v ∈ B} ∩ G.edgeCut {v | v ∈ B'}).Nonempty)
    (hcut : (G.edgeCut ({v | v ∈ B} ∪ {v | v ∈ B'})).ncard ≤ d)
    (hwt : (B.map w).sum + (B'.map w).sum ≤ M) :
    ∃ c' : CappedCompression G w d M, c'.blocks.card < c.blocks.card := by
  classical
  let merged := c.toCompressionBlocks.merge hB hB' hne hcut
  have hall {P : List V → Prop} (h₁ : P (B ++ B')) (h₂ : ∀ C ∈ c.blocks, P C) :
      ∀ C ∈ merged.blocks, P C := by
    simp only [merged, CompressionBlocks.blocks_merge, Finset.mem_insert, Finset.mem_erase]
    rintro C (rfl | ⟨-, -, hC⟩)
    exacts [h₁, h₂ C hC]
  have hconnected : (G.induce {v | v ∈ B ++ B'}).toSimpleGraph.Connected :=
    (show {v | v ∈ B ++ B'} = {v | v ∈ B} ∪ {v | v ∈ B'} by
      simp only [List.mem_append, Set.ofPred_or]) ▸
      connected_union_of_edgeCut_inter (c.connected B hB) (c.connected B' hB') hjoin
  refine ⟨⟨merged, hall hconnected c.connected,
    hall (by simpa [List.map_append, List.sum_append] using hwt) c.weight_le⟩, ?_⟩
  change merged.blocks.card < c.blocks.card
  rw [show merged.blocks = _ from c.toCompressionBlocks.blocks_merge hB hB' hne hcut]
  exact Nat.lt_of_succ_le (c.card_insert_append_erase_add_one hB hB' hne).le

/-- A weight-capped compression is *saturated* when any two distinct blocks joined by an edge
either exceed the cut budget `d` or exceed the weight cap `M` upon merging. -/
def Saturated : Prop :=
  ∀ B ∈ c.blocks, ∀ B' ∈ c.blocks, B ≠ B' →
    (G.edgeCut {v | v ∈ B} ∩ G.edgeCut {v | v ∈ B'}).Nonempty →
      d < (G.edgeCut ({v | v ∈ B} ∪ {v | v ∈ B'})).ncard ∨
        M < (B.map w).sum + (B'.map w).sum

/-- **Merging terminates.** Every finite multigraph of maximum degree `d` with vertex weights
bounded by `M` admits a saturated weight-capped compression. -/
theorem exists_saturated [Finite V] [Finite E] (hG : G.MaxDegreeLE d) (hw : ∀ v, w v ≤ M) :
    ∃ c : CappedCompression G w d M, c.Saturated := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨c, -, hmin⟩ := (measure fun c : CappedCompression G w d M => c.blocks.card).wf.has_min
    univ ⟨singletons hG hw, trivial⟩
  refine ⟨c, fun B hB B' hB' hne hjoin => ?_⟩
  by_contra! h
  obtain ⟨c', hc'⟩ := c.exists_merge hB hB' hne hjoin h.1 h.2
  exact hmin c' trivial hc'

/-! ### The quotient and block weights -/

/-- The total `w`-weight of a block. -/
@[expose] def blockWeight (B : c.blocks) : ℕ :=
  (B.val.map w).sum

/-- Every block has `blockWeight` at most `M`. -/
theorem blockWeight_le (B : c.blocks) : c.blockWeight B ≤ M :=
  c.weight_le B.val B.property

/-- Summing `blockWeight` over a set of blocks equals summing `w` over the vertices in their
preimage. -/
theorem sum_blockWeight_eq [Fintype V] [DecidableEq V] (S : Finset c.blocks) :
    ∑ B ∈ S, c.blockWeight B = ∑ v ∈ Finset.univ.filter (fun v => c.blockOf v ∈ S), w v := by
  classical
  have hB (B : c.blocks) : c.blockWeight B =
      ∑ v ∈ Finset.univ.filter (fun v => c.blockOf v = B), w v :=
    (c.nodup B.val B.property).sum_map_eq_sum_of_mem_iff fun v => by
      simp [c.mem_iff_blockOf_eq]
  simp_rw [hB]
  rw [← Finset.sum_biUnion fun B _ B' _ hne => Finset.disjoint_left.mpr fun v hv hv' =>
    hne ((Finset.mem_filter.mp hv).2.symm.trans (Finset.mem_filter.mp hv').2)]
  exact congrArg (Finset.sum · w) (Finset.ext fun _ => by simp)

/-- The block weights sum to the total vertex weight. -/
theorem sum_blockWeight_univ [Fintype V] :
    ∑ B : c.blocks, c.blockWeight B = ∑ v : V, w v := by
  classical
  simpa using c.sum_blockWeight_eq Finset.univ

/-! ### Euler and degree counts for budget three -/

section DegreeThree

variable {c : CappedCompression G w 3 M}

/-- **Low-degree blocks are scarce.** In a saturated budget-`3` compression with weight cap `M`,
every block of quotient degree `1` or `2` is either heavy (`M / 2 < blockWeight B`) or sends an
external edge to a heavy block. Since each heavy block has quotient degree at most `3`,
`(M / 2 + 1) * #{B | deg_Q(B) ∈ {1, 2}} ≤ 4 * ∑ v, w v`. -/
theorem Saturated.card_deg_one_two_mul_le [Fintype V] [Finite E] (hc : c.Saturated) :
    (M / 2 + 1) * (Finset.univ.filter fun B : c.blocks =>
        1 ≤ (c.quotient.incidenceSet B).ncard ∧ (c.quotient.incidenceSet B).ncard ≤ 2).card ≤
      4 * ∑ v : V, w v := by
  classical
  have := Fintype.ofFinite E
  set H : Finset c.blocks := Finset.univ.filter fun B => M / 2 < c.blockWeight B
  set L : Finset c.blocks := Finset.univ.filter fun B =>
    1 ≤ (c.quotient.incidenceSet B).ncard ∧ (c.quotient.incidenceSet B).ncard ≤ 2
  have hLH : (L \ H).card ≤ 3 * H.card := by
    have hex (B : c.blocks) (hB : B ∈ L \ H) :
        ∃ e : c.external, e ∈ c.quotient.incidenceSet B ∧
          ∃ B' ∈ H, e ∈ c.quotient.incidenceSet B' := by
      simp only [L, H, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt] at hB
      obtain ⟨e, he⟩ := nonempty_of_ncard_ne_zero (by omega : (c.quotient.incidenceSet B).ncard ≠ 0)
      set B' : c.blocks := if c.quotient.src e = B then c.quotient.tgt e else c.quotient.src e
      obtain ⟨hne, heB'⟩ : B' ≠ B ∧ e ∈ c.quotient.incidenceSet B' := by
        dsimp only [B']
        split_ifs with hs
        exacts [⟨fun h => c.quotient_loopless e (hs.trans h.symm), Or.inr rfl⟩, ⟨hs, Or.inl rfl⟩]
      have hjoin : (G.edgeCut {v | v ∈ B.val} ∩ G.edgeCut {v | v ∈ B'.val}).Nonempty :=
        ⟨e.val, (c.edgeCut_block B).symm ▸ mem_image_of_mem Subtype.val he,
          (c.edgeCut_block B').symm ▸ mem_image_of_mem Subtype.val heB'⟩
      refine ⟨e, he, B', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heB'⟩
      rcases hc B.val B.property B'.val B'.property (fun h => hne (Subtype.ext h.symm)) hjoin with
        hcut | hwt
      · have hu := G.ncard_edgeCut_union_add (c.disjoint_of_ne hne.symm) (toFinite _) (toFinite _)
        have hdB := (c.ncard_incidenceSet_quotient B).symm.trans_le hB.1.2
        have hdB' := c.ncard_edgeCut_le B'.val B'.property
        have hjpos := hjoin.ncard_pos
        omega
      · change M < c.blockWeight B + c.blockWeight B' at hwt
        omega
    choose f hfB hfH using hex
    let incH : Finset c.external := H.biUnion fun B' => (c.quotient.incidenceSet B').toFinset
    have hmaps (B) (hB : B ∈ L \ H) : f B hB ∈ incH :=
      let ⟨B', hB'H, heB'⟩ := hfH B hB
      Finset.mem_biUnion.mpr ⟨B', hB'H, Set.mem_toFinset.mpr heB'⟩
    have hinj' (B₁) (h₁ : B₁ ∈ L \ H) (B₂) (h₂ : B₂ ∈ L \ H) (heq : f B₁ h₁ = f B₂ h₂) :
        B₁ = B₂ := by
      obtain ⟨B', hB'H, heB'⟩ := hfH B₁ h₁
      have hB'1 : B' ≠ B₁ := fun h => (Finset.mem_sdiff.mp h₁).2 (h ▸ hB'H)
      have hB'2 : B' ≠ B₂ := fun h => (Finset.mem_sdiff.mp h₂).2 (h ▸ hB'H)
      rcases heB' with hs' | ht'
      · exact ((hfB B₁ h₁).resolve_left fun h => hB'1 (hs'.symm.trans h)).symm.trans
          ((heq ▸ hfB B₂ h₂).resolve_left fun h => hB'2 (hs'.symm.trans h))
      · exact ((hfB B₁ h₁).resolve_right fun h => hB'1 (ht'.symm.trans h)).symm.trans
          ((heq ▸ hfB B₂ h₂).resolve_right fun h => hB'2 (ht'.symm.trans h))
    have hcard_le : (L \ H).card ≤ incH.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective
        (fun x : {B // B ∈ L \ H} => (⟨f x.val x.property, hmaps x.val x.property⟩ : incH))
        fun x y h => Subtype.ext (hinj' x.val x.property y.val y.property (congrArg Subtype.val h))
    refine hcard_le.trans ((Finset.card_biUnion_le_card_mul _ _ 3 fun B' _ => by
      rw [← Set.ncard_eq_toFinset_card']
      exact c.quotient_maxDegreeLE B').trans_eq (Nat.mul_comm _ _))
  have hL_le : L.card ≤ 4 * H.card := by finset_card
  have hH_wt : (M / 2 + 1) * H.card ≤ ∑ v : V, w v := by
    rw [← c.sum_blockWeight_univ, mul_comm, ← smul_eq_mul]
    exact (H.card_nsmul_le_sum _ _ fun B hB => (Finset.mem_filter.mp hB).2).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  have := Nat.mul_le_mul_left (M / 2 + 1) hL_le
  linarith

/-- **Low-degree blocks are scarce**, with the weight cap itself as the factor:
`M * #{B | deg_Q(B) ∈ {1, 2}} ≤ 8 * ∑ v, w v`. -/
theorem Saturated.mul_card_deg_one_two_le [Fintype V] [Finite E] (hc : c.Saturated) :
    M * (Finset.univ.filter fun B : c.blocks =>
        1 ≤ (c.quotient.incidenceSet B).ncard ∧ (c.quotient.incidenceSet B).ncard ≤ 2).card ≤
      8 * ∑ v : V, w v := by
  have := hc.card_deg_one_two_mul_le
  have := Nat.mul_le_mul_right (Finset.univ.filter fun B : c.blocks =>
    1 ≤ (c.quotient.incidenceSet B).ncard ∧ (c.quotient.incidenceSet B).ncard ≤ 2).card
    (show M ≤ 2 * (M / 2 + 1) by omega)
  linarith

/-- Sum a bound on the number of vertices minus internal edges of each block. -/
private theorem external_bound [Finite V] [Finite E] {d : ℕ} (c : CappedCompression G w d M)
    (cost : c.blocks → ℕ)
    (hcost : ∀ B : c.blocks, {v | v ∈ B.val}.ncard ≤
      Nat.card {e // G.src e ∈ ({v | v ∈ B.val} : Set V) ∧ G.tgt e ∈ ({v | v ∈ B.val} : Set V)} +
        cost B) :
    Nat.card c.external + Nat.card V ≤ Nat.card E + ∑ B, cost B := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  let intEdges (B : c.blocks) : Finset E :=
    Finset.univ.filter fun e => G.src e ∈ B.val ∧ G.tgt e ∈ B.val
  have hdisj : (↑(Finset.univ : Finset c.blocks) : Set c.blocks).PairwiseDisjoint intEdges :=
    fun B₁ _ B₂ _ hne => Finset.disjoint_left.mpr fun _ he₁ he₂ =>
      hne ((c.mem_iff_blockOf_eq.mp (Finset.mem_filter.mp he₁).2.1).symm.trans
        (c.mem_iff_blockOf_eq.mp (Finset.mem_filter.mp he₂).2.1))
  have hunion : (Finset.univ.biUnion intEdges : Set E) = c.externalᶜ := by
    rw [c.compl_external]
    ext e
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and, intEdges,
      Finset.mem_filter, mem_ofPred_eq]
    exact ⟨fun ⟨B, hs, ht⟩ => ⟨B.val, B.property, hs, ht⟩,
      fun ⟨B, hB, hs, ht⟩ => ⟨⟨B, hB⟩, hs, ht⟩⟩
  have hint_card : ∑ B : c.blocks, (intEdges B).card = Nat.card E - Nat.card c.external := by
    rw [← Finset.card_biUnion hdisj, ← ncard_coe_finset, hunion]
    have h1 := ncard_add_ncard_compl c.external
    rw [Nat.card_coe_set_eq]
    omega
  have hv_sum : ∑ B : c.blocks, {v | v ∈ B.val}.ncard = Nat.card V := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := c.blockOf) (t := Finset.univ) fun _ _ =>
        Finset.mem_coe.2 (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← c.preimage_blockOf_singleton, ← ncard_coe_finset]
    exact congrArg Set.ncard (Set.ext fun _ => by simp)
  have hsum := Finset.sum_le_sum fun (B : c.blocks) (_ : B ∈ Finset.univ) =>
    (show Nat.card {e // G.src e ∈ {v | v ∈ B.val} ∧ G.tgt e ∈ {v | v ∈ B.val}} =
        (intEdges B).card by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine congrArg Finset.card (Finset.ext fun _ => ?_)
      simp [intEdges]) ▸ hcost B
  rw [hv_sum, Finset.sum_add_distrib, hint_card] at hsum
  have hle : Nat.card c.external ≤ Nat.card E := Finite.card_subtype_le _
  omega

private theorem quotient_connected (c : CompressionBlocks G d)
    (hconn : G.toSimpleGraph.Connected) : c.quotient.toSimpleGraph.Connected := by
  obtain ⟨v⟩ := hconn.nonempty
  have : Nonempty c.blocks := ⟨c.blockOf v⟩
  refine ⟨fun A B => SimpleGraph.ConnectedComponent.exact <| by_contra fun ha => ?_⟩
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (c.ne_nil _ A.property)
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (c.ne_nil _ B.property)
  have h := Multigraph.edgeCut_nonempty hconn
    (S := c.blockOf ⁻¹' c.quotient.component B) (u := z) (v := u)
    (by rw [mem_preimage, c.mem_iff_blockOf_eq.mp hz]; exact c.quotient.mem_component_self B)
    (by rwa [mem_preimage, c.mem_iff_blockOf_eq.mp hu])
  rw [c.edgeCut_preimage, c.quotient.edgeCut_component, image_empty] at h
  exact not_nonempty_empty h

/-- Contracting connected blocks never increases the cycle rank, even with loops. -/
private theorem quotient_cycleRank_le [Finite V] [Finite E] {d : ℕ}
    (c : CappedCompression G w d M) (hconn : G.toSimpleGraph.Connected) :
    c.quotient.cycleRank ≤ G.cycleRank := by
  have h := c.external_bound (fun _ => 1) fun B => by
    simpa only [Nat.card_coe_set_eq] using
      (G.induce {v | v ∈ B.val}).card_le_card_add_one_of_connected (c.connected B.val B.property)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card] at h
  rw [c.quotient.cycleRank_eq_card_add_one_sub
    (quotient_connected c.toCompressionBlocks hconn), G.cycleRank_eq_card_add_one_sub hconn]
  omega

/-- Partition `c.blocks` by quotient degree `0, 1, 2, 3`, and relate `2 * |c.external|` to the
degree counts. -/
private theorem degree_partition_identities [Finite V] [Finite E] :
    let q0 := (Finset.univ.filter fun B : c.blocks => (c.quotient.incidenceSet B).ncard = 0).card
    let q1 := (Finset.univ.filter fun B : c.blocks => (c.quotient.incidenceSet B).ncard = 1).card
    let q2 := (Finset.univ.filter fun B : c.blocks => (c.quotient.incidenceSet B).ncard = 2).card
    let q3 := (Finset.univ.filter fun B : c.blocks => (c.quotient.incidenceSet B).ncard = 3).card
    (Finset.univ.filter fun B : c.blocks => 0 < (c.quotient.incidenceSet B).ncard).card =
      q1 + q2 + q3 ∧
    Nat.card c.blocks = q0 + q1 + q2 + q3 ∧
    2 * Nat.card c.external = q1 + 2 * q2 + 3 * q3 := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  dsimp only
  have hsum_deg := c.quotient.sum_ncard_incidenceSet c.quotient_loopless
  have hpt : ∀ k ≤ 3,
      ((if 0 < k then 1 else 0) =
        (if k = 1 then 1 else 0) + (if k = 2 then 1 else 0) + (if k = 3 then 1 else 0)) ∧
      ((1 : ℕ) = (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) +
        (if k = 2 then 1 else 0) + (if k = 3 then 1 else 0)) ∧
      k = (if k = 1 then 1 else 0) + 2 * (if k = 2 then 1 else 0) +
        3 * (if k = 3 then 1 else 0) := by
    decide
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Finset.sum_add_distrib, ← Finset.card_filter] using
      Finset.sum_congr (s₁ := (Finset.univ : Finset c.blocks)) rfl fun B _ =>
        (hpt _ (c.quotient_maxDegreeLE B)).1
  · simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Finset.sum_add_distrib, ← Finset.card_filter, ← Nat.card_eq_fintype_card] using
      Finset.sum_congr (s₁ := (Finset.univ : Finset c.blocks)) rfl fun B _ =>
        (hpt _ (c.quotient_maxDegreeLE B)).2.1
  · have h := Finset.sum_congr (s₁ := (Finset.univ : Finset c.blocks)) rfl fun B _ =>
      (hpt _ (c.quotient_maxDegreeLE B)).2.2
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter] at h
    omega

/-- In a connected subcubic graph, the number of degree-three blocks is at most
twice the cycle rank plus the number of leaves. -/
theorem card_deg_three_le_of_connected [Finite V] [Finite E]
    (hconn : G.toSimpleGraph.Connected) :
    (Finset.univ.filter fun B : c.blocks => (c.quotient.incidenceSet B).ncard = 3).card ≤
      2 * G.cycleRank +
        (Finset.univ.filter fun B : c.blocks => (c.quotient.incidenceSet B).ncard = 1).card := by
  classical
  have hint := c.quotient_cycleRank_le hconn
  unfold cycleRank at hint ⊢
  obtain ⟨hcard, htotal, hdeg⟩ := c.degree_partition_identities
  by_cases two : 1 < Nat.card c.blocks
  case neg => omega
  have hpos (B : c.blocks) := (c.incidenceSet_quotient_nonempty hconn two B).ncard_pos
  simp only [hpos, Finset.filter_true, Finset.card_univ, ← Nat.card_eq_fintype_card] at hcard
  omega

/-- **Compression preserving individual marks.** A connected subcubic graph admits a
connected quotient of order at most twice the cycle rank plus eight times the mark count,
allowing one vertex even for an unmarked tree. The cycle rank does not increase.
Each block contains at most one mark, so a layout of the quotient can separate any exact
number of marks without expanding a block. -/
theorem exists_unit_quotient [Fintype V] [Finite E] (hconn : G.toSimpleGraph.Connected)
    (hdeg : G.MaxDegreeLE 3) (hw : ∀ v, w v ≤ 1) :
    ∃ c : CappedCompression G w 3 1, c.quotient.toSimpleGraph.Connected ∧
      c.quotient.cycleRank ≤ G.cycleRank ∧
      Nat.card c.blocks ≤ max 1 (2 * G.cycleRank + 8 * ∑ v, w v) := by
  classical
  obtain ⟨c, hc⟩ := exists_saturated hdeg hw
  refine ⟨c, quotient_connected c.toCompressionBlocks hconn, c.quotient_cycleRank_le hconn, ?_⟩
  by_cases two : 1 < Nat.card c.blocks
  case neg => omega
  have hpos (B : c.blocks) := (c.incidenceSet_quotient_nonempty hconn two B).ncard_pos
  have hcard := c.degree_partition_identities.1
  simp only [hpos, Finset.filter_true, Finset.card_univ, ← Nat.card_eq_fintype_card] at hcard
  have hlow := hc.card_deg_one_two_mul_le
  simp only [show ∀ k : ℕ, (1 ≤ k ∧ k ≤ 2) ↔ k = 1 ∨ k = 2 by omega, Finset.filter_or] at hlow
  rw [Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (by intros; omega))] at hlow
  have hhigh := c.card_deg_three_le_of_connected hconn
  omega

/-- **Degree-three count under minimum degree two.** When `G` is loopless with minimum degree at
least `2` and `2 * |E| + b = 3 * |V|` (for instance `G = H.induce X` inside a loopless cubic
multigraph `H` with `b = |H.edgeCut X|` and greedy-flip minimum degree `≥ 2`),
`#Q₃ + b ≤ |V| + #Q₁`. -/
theorem card_deg_three_add_le_of_two_le_deg [Finite V] [Finite E] (hloop : G.Loopless)
    (hmin : ∀ v : V, 2 ≤ (G.incidenceSet v).ncard) {b : ℕ}
    (hhand : 2 * Nat.card E + b = 3 * Nat.card V) :
    (Finset.univ.filter fun B : c.blocks => (c.quotient.incidenceSet B).ncard = 3).card + b ≤
      Nat.card V +
        (Finset.univ.filter fun B : c.blocks => (c.quotient.incidenceSet B).ncard = 1).card := by
  classical
  have := Fintype.ofFinite V
  have hint := c.external_bound
      (fun B => if 0 < (c.quotient.incidenceSet B).ncard then 1 else 0) fun B => by
    split
    · simpa only [Nat.card_coe_set_eq] using
        (G.induce {v | v ∈ B.val}).card_le_card_add_one_of_connected (c.connected B.val B.property)
    rename_i h
    have hclosed := G.edgeCut_eq_empty_iff.mp <| (ncard_eq_zero (hs := toFinite _)).mp <|
      (c.ncard_incidenceSet_quotient B).symm.trans (by omega)
    have hdeg (v : {v | v ∈ B.val}) :
        (G.incidenceSet v.val).ncard = ((G.induce {v | v ∈ B.val}).incidenceSet v).ncard := by
      rw [← ncard_image_of_injective _ Subtype.val_injective]
      refine congrArg Set.ncard (Set.ext fun e => ⟨fun he => ?_, fun ⟨e', he', h⟩ =>
        h ▸ he'.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩)
      exact ⟨⟨e, he.elim (fun h => ⟨h ▸ v.property, (hclosed e).mp (h ▸ v.property)⟩)
        fun h => ⟨(hclosed e).mpr (h ▸ v.property), h ▸ v.property⟩⟩,
        he.imp Subtype.ext Subtype.ext, rfl⟩
    have hhs := (G.induce {v | v ∈ B.val}).sum_ncard_incidenceSet (hloop.induce _)
    simp only [← hdeg] at hhs
    have h2 : 2 * {v | v ∈ B.val}.ncard ≤ ∑ v : {v | v ∈ B.val}, (G.incidenceSet v.val).ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm,
        ← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun v _ => hmin v.val
    rw [Nat.add_zero]
    omega
  rw [← Finset.card_filter] at hint
  obtain ⟨hpos, _, hdeg⟩ := c.degree_partition_identities
  omega

end DegreeThree

end CappedCompression

end Cslib.Circuits.Frontier.Multigraph
