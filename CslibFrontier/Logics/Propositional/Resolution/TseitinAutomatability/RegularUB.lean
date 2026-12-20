/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multigraph
import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice
public import CslibFrontier.Logics.Propositional.Resolution.Regular.DAG
import CslibFrontier.Logics.Propositional.Resolution.TseitinAutomatability.RegularUB.DAGBuilder
public import CslibFrontier.Logics.Propositional.Tseitin

/-!
# Treewidth-parameterized regular Resolution upper bounds for Tseitin formulas

Dynamic-programming construction over a `SimpleGraph.NiceTreeDecomposition` building a
**regular** Resolution refutation (`Cslib.Logic.PL.CNF.ResolutionDAG` with `IsRegular`) of any
unsatisfiable Tseitin formula `Cslib.Logic.PL.CNF.tseitinFormula ends χ` after
[ItsyksonSmirnov2026] and [AlekhnovichRazborov2008]:

* For every subtree `T` of a `NiceTreeDecomposition` `N` of `Multigraph.toSimpleGraph ends`, let
  `U_T := T.subtreeVerts \ T.bag` be the forgotten vertices strictly below `T`, and let
  `∂(T) := Multigraph.edgeCut ends U_T` be the boundary edge cut leaving `U_T`.
* Bottom-up along `T`, the construction maintains a regular Resolution DAG prefix whose paths only
  resolve edges strictly internal to `U_T`, together with a derived subclause of
  `Clause.exclude (∂(T)) α` for every wrong-parity assignment `α` on `∂(T)`:
  - `leaf` and `introduce` add zero steps.
  - `join left right` adds zero resolution steps: disjointness of `U_left` and `U_right` forces
    `∂(left)` and `∂(right)` to be disjoint, so any wrong-parity assignment on `∂(left) ∪ ∂(right)`
    already has wrong parity on one child.
  - `forget v child` adds the vertex axioms `parityOnEq (incidence ends v) (χ v)` (at most `2 ^ Δ`
    clauses) and eliminates the shared edges `I = ∂(child) ∩ incidence ends v` by a binary
    resolution tree for each wrong-parity assignment on `∂(child) ∆ incidence ends v`, adding at
    most `2 ^ #(∂(child) ∪ incidence ends v)` resolution steps. Every edge in `∂(child) ∪ inc(v)`
    is incident to `child.bag`, so `#(∂(child) ∪ inc(v)) ≤ (N.width + 1) * Δ`.
* At the root of `N` (`N.bag_root : N.tree.bag = ∅`), `U_root = Finset.univ`, `∂(root) = ∅`, and
  odd total charge forces the unique assignment on `∅` to yield a node deriving `[]` with width
  at most `(N.width + 1) * Δ` and total DAG size at most
  `2 * Fintype.card V * 2 ^ ((N.width + 1) * Δ)`.

### Source → Lean mapping

* **Canonical models:** `Cslib.Logic.PL.CNF.tseitinFormula ends χ` over finite multigraphs
  `ends : E → Sym2 V` (`Cslib.Multigraph.incidence`, `Cslib.Multigraph.toSimpleGraph ends`) with
  odd total charge `parityOn Finset.univ χ = true`; `SimpleGraph.NiceTreeDecomposition` and
  `SimpleGraph.treewidth`; regular Resolution (`CNF.ResolutionDAG` with `IsRegular` /
  `CNF.RegularRefutableInSize`); and general Resolution width (`CNF.RefutableInWidth`).
* **Exact proved constants and degree dependence:** parameterized first by the exact active edge
  boundary `maxForgetBoundary ends N.tree` (size `≤ 2 * |V| * 2 ^ maxForgetBoundary ends N.tree`,
  width `≤ maxForgetBoundary ends N.tree`), specializing via `maxForgetBoundary ≤ (tw(G) + 1) * Δ`
  (where `Δ` bounds non-loop vertex degree `(incidence ends v).card`) to regular DAG size
  `≤ 2 * |V| * 2 ^ ((tw(G) + 1) * Δ)` and clause width `≤ (tw(G) + 1) * Δ`.

## Main definitions

* `Cslib.Logic.PL.Tseitin.forgottenVerts`: vertices strictly forgotten in a `NiceTree` subtree.
* `Cslib.Logic.PL.Tseitin.maxForgetBoundary`: maximum active edge-boundary cardinality across all
  `forget` nodes of a `NiceTree`.

## Main results

* `Cslib.Logic.PL.Tseitin.regularRefutableInSize_and_width_of_niceTreeDecomposition`
* `Cslib.Logic.PL.Tseitin.regularRefutableInSize_of_niceTreeDecomposition`
* `Cslib.Logic.PL.Tseitin.regularRefutableInSize_of_treewidth`
* `Cslib.Logic.PL.Tseitin.refutableInWidth_of_treewidth`

## References

* [D. Itsykson, P. Smirnov, *Resolution Is Automatable on Tseitin Formulas*,
  ECCC TR26-332][ItsyksonSmirnov2026]
* [M. Alekhnovich, A. A. Razborov, *Resolution Is Not Automatizable Unless W[P] Is
  Tractable*][AlekhnovichRazborov2008]
* [M. Cygan et al., *Parameterized Algorithms*][CyganEtAl2015]
-/

public section

namespace Cslib.Logic.PL.Tseitin

open Finset SimpleGraph Cslib.Multigraph

/-! ### 2. Nice tree decomposition invariants and bottom-up DP refutation -/

section NiceTreeVerts

variable {V : Type*} [DecidableEq V]

/-- Vertices strictly forgotten inside subtree `T`: vertices occurring in `T` but not in `T.bag`. -/
@[expose] def forgottenVerts (T : NiceTree V) : Finset V :=
  T.subtreeVerts \ T.bag

/-- Subtree separation invariant: every neighbor of a vertex in `forgottenVerts T` lies in
`T.subtreeVerts`, and every edge inside `T.subtreeVerts` is covered by `T`. -/
private def SubtreeValid (G : SimpleGraph V) (T : NiceTree V) : Prop :=
  T.LocalValid ∧
    (∀ u ∈ forgottenVerts T, ∀ v : V, G.Adj u v → v ∈ T.subtreeVerts) ∧
    (∀ u v : V, G.Adj u v → u ∈ T.subtreeVerts → v ∈ T.subtreeVerts → T.CoversFinset {u, v})

private theorem subtreeValid_of_niceTreeDecomposition {G : SimpleGraph V}
    (N : G.NiceTreeDecomposition) : SubtreeValid G N.tree :=
  ⟨N.localValid, fun _ _ v _ => N.exists_mem_bag v, fun _ _ huv _ _ => N.exists_adj_mem_bag huv⟩

private theorem forgottenVerts_introduce {v : V} {child : NiceTree V}
    (hv : v ∉ child.subtreeVerts) :
    forgottenVerts (.introduce v child) = forgottenVerts child := by
  ext x
  simp only [forgottenVerts, NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff,
    Finset.mem_insert]
  grind

private theorem forgottenVerts_forget {v : V} {child : NiceTree V} (hv : v ∈ child.bag) :
    forgottenVerts (.forget v child) = insert v (forgottenVerts child) := by
  have hvsub := child.bag_subset_subtreeVerts hv
  ext x
  simp only [forgottenVerts, NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff,
    Finset.mem_erase, Finset.mem_insert]
  grind

private theorem forgottenVerts_join {left right : NiceTree V}
    (hbag : left.bag = right.bag) :
    forgottenVerts (.join left right) = forgottenVerts left ∪ forgottenVerts right := by
  rw [forgottenVerts, forgottenVerts, forgottenVerts, NiceTree.subtreeVerts, NiceTree.bag,
    Finset.union_sdiff_distrib, ← hbag]

private theorem subtreeValid_introduce {G : SimpleGraph V} {v : V} {child : NiceTree V}
    (h : SubtreeValid G (.introduce v child)) : SubtreeValid G child := by
  obtain ⟨⟨hvsub, hloc⟩, hclosed, hcov⟩ := h
  refine ⟨hloc, fun u hu w huw => ?_, fun a b hab ha hb => ?_⟩
  · have hw := hclosed u ((forgottenVerts_introduce hvsub).symm ▸ hu) w huw
    rcases Finset.mem_insert.1 hw with rfl | hwc
    · rcases hcov u w huw (Finset.mem_insert_of_mem (Finset.mem_sdiff.1 hu).1)
          (Finset.mem_insert_self w _) with hbag | hch
      · have h1 := hbag (Finset.mem_insert_self u _)
        have h2 := Finset.mem_sdiff.1 hu
        simp only [Finset.mem_insert] at h1
        grind
      · exact absurd (NiceTree.coversFinset_subset_subtreeVerts hch (by simp)) hvsub
    · exact hwc
  · rcases hcov a b hab (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) with hbag | hch
    · refine NiceTree.coversFinset_of_subset_bag fun z hz => ?_
      have := hbag hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at this hz
      grind
    · exact hch

private theorem subtreeValid_forget {G : SimpleGraph V} {v : V} {child : NiceTree V}
    (h : SubtreeValid G (.forget v child)) : SubtreeValid G child := by
  obtain ⟨⟨hvbag, hloc⟩, hclosed, hcov⟩ := h
  refine ⟨hloc,
    fun u hu w huw =>
      hclosed u ((forgottenVerts_forget hvbag).symm ▸ Finset.mem_insert_of_mem hu) w huw,
    fun a b hab ha hb => (hcov a b hab ha hb).elim
      (fun hbag => NiceTree.coversFinset_of_subset_bag (hbag.trans (Finset.erase_subset v _))) id⟩

private theorem subtreeValid_join_left {G : SimpleGraph V} {left right : NiceTree V}
    (h : SubtreeValid G (.join left right)) : SubtreeValid G left := by
  obtain ⟨⟨hbag, hdisj, hlocL, _⟩, hclosed, hcov⟩ := h
  refine ⟨hlocL, fun u hu w huw => ?_, fun a b hab ha hb => ?_⟩
  · have hw := hclosed u ((forgottenVerts_join hbag).symm ▸ Finset.mem_union_left _ hu) w huw
    rcases hcov u w huw (Finset.mem_union_left _ (Finset.mem_sdiff.1 hu).1) hw with hb | hcL | hcR
    · exact absurd (hb (by simp)) (Finset.mem_sdiff.1 hu).2
    · exact NiceTree.coversFinset_subset_subtreeVerts hcL (by simp)
    · exact absurd (NiceTree.coversFinset_subset_subtreeVerts hcR (by simp))
        (Finset.disjoint_left.1 hdisj hu)
  · rcases hcov a b hab (Finset.mem_union_left _ ha) (Finset.mem_union_left _ hb) with
      hbag' | hcL | hcR
    · exact NiceTree.coversFinset_of_subset_bag hbag'
    · exact hcL
    · refine NiceTree.coversFinset_of_subset_bag fun z hz => by_contra fun hzbag => ?_
      have hzL : z ∈ left.subtreeVerts := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        grind
      exact Finset.disjoint_left.1 hdisj (Finset.mem_sdiff.2 ⟨hzL, hzbag⟩)
        (NiceTree.coversFinset_subset_subtreeVerts hcR hz)

private theorem subtreeValid_join_right {G : SimpleGraph V} {left right : NiceTree V}
    (h : SubtreeValid G (.join left right)) : SubtreeValid G right := by
  obtain ⟨⟨hbag, hdisj, hlocL, hlocR⟩, hclosed, hcov⟩ := h
  have hsub_comm : (NiceTree.join right left).subtreeVerts =
      (NiceTree.join left right).subtreeVerts := Finset.union_comm _ _
  have hfg_comm : forgottenVerts (.join right left) = forgottenVerts (.join left right) := by
    rw [forgottenVerts_join hbag.symm, forgottenVerts_join hbag, Finset.union_comm]
  refine subtreeValid_join_left ⟨⟨hbag.symm, NiceTree.disjoint_join_right hbag hdisj, hlocR, hlocL⟩,
    fun u hu w huw => hsub_comm ▸ hclosed u (hfg_comm ▸ hu) w huw, fun a b hab ha hb => ?_⟩
  rcases hcov a b hab (hsub_comm ▸ ha) (hsub_comm ▸ hb) with hb' | hcL | hcR
  · exact Or.inl (hbag ▸ hb')
  · exact Or.inr (Or.inr hcL)
  · exact Or.inr (Or.inl hcR)

end NiceTreeVerts

section NiceTreeDP

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Edges with both distinct endpoints inside `forgottenVerts T`. -/
private def internalEdges (ends : E → Sym2 V) (T : NiceTree V) : Finset E :=
  Finset.univ.filter fun e =>
    ∃ a ∈ forgottenVerts T, ∃ b ∈ forgottenVerts T, a ≠ b ∧ ends e = s(a, b)

omit [Fintype V] [DecidableEq E] in
private theorem internalEdges_subset_of_subset {ends : E → Sym2 V} {T₁ T₂ : NiceTree V}
    (hU : forgottenVerts T₁ ⊆ forgottenVerts T₂) :
    internalEdges ends T₁ ⊆ internalEdges ends T₂ := by
  intro e he
  obtain ⟨-, a, ha, b, hb, hne, hab⟩ := Finset.mem_filter.1 he
  exact Finset.mem_filter.2 ⟨Finset.mem_univ e, a, hU ha, b, hU hb, hne, hab⟩

omit [Fintype E] in
private theorem parityOn_filter_bool (S : Finset E) (α : E → Bool) :
    parityOn S (fun e => decide (e ∈ S.filter fun x => α x = true)) = parityOn S α :=
  parityOn_congr fun _ he => by simp [he]

/-- Maximum active edge-boundary cardinality `#(edgeCut ends (forgottenVerts child) ∪ inc v)`
across all `forget v child` nodes of a `NiceTree`. -/
@[expose] def maxForgetBoundary (ends : E → Sym2 V) : NiceTree V → ℕ
  | .leaf => 0
  | .introduce _ child => maxForgetBoundary ends child
  | .forget v child =>
      max ((edgeCut ends (forgottenVerts child) ∪ incidence ends v).card)
        (maxForgetBoundary ends child)
  | .join left right => max (maxForgetBoundary ends left) (maxForgetBoundary ends right)

/-- Every edge leaving `forgottenVerts T` is incident to a vertex in `T.bag`. -/
private theorem edgeCut_forgottenVerts_subset_biUnion_bag {ends : E → Sym2 V} {T : NiceTree V}
    (hT : SubtreeValid (toSimpleGraph ends) T) :
    edgeCut ends (forgottenVerts T) ⊆ T.bag.biUnion (incidence ends) := by
  intro e he
  obtain ⟨a, ha, b, hb, hab⟩ := mem_edgeCut.1 he
  have hne : a ≠ b := fun h => Finset.mem_compl.1 hb (h ▸ ha)
  have hb_sub := hT.2.1 a ha b (toSimpleGraph_adj.2 ⟨hne, e, hab⟩)
  have hb_bag : b ∈ T.bag :=
    by_contra fun hnot => Finset.mem_compl.1 hb (Finset.mem_sdiff.2 ⟨hb_sub, hnot⟩)
  exact Finset.mem_biUnion.2 ⟨b, hb_bag, (mem_incidence_of_ends_eq hab).2 ⟨Or.inr rfl, hne⟩⟩

/-- `maxForgetBoundary ends T` is bounded by `(T.width + 1) * Δ` when every vertex has at most `Δ`
non-loop incident edges. -/
private theorem maxForgetBoundary_le {ends : E → Sym2 V} {Δ : ℕ}
    (hΔ : ∀ v : V, (incidence ends v).card ≤ Δ) {T : NiceTree V}
    (hT : SubtreeValid (toSimpleGraph ends) T) :
    maxForgetBoundary ends T ≤ (T.width + 1) * Δ := by
  have hmax : ∀ T' : NiceTree V, SubtreeValid (toSimpleGraph ends) T' →
      maxForgetBoundary ends T' ≤ T'.maxBagCard * Δ := by
    intro T'
    induction T' with
    | leaf => exact fun _ => by simp [maxForgetBoundary]
    | introduce v child ih =>
      exact fun h' =>
        (ih (subtreeValid_introduce h')).trans (Nat.mul_le_mul_right Δ (le_max_right _ _))
    | forget v child ih =>
      intro h'
      have hchv := subtreeValid_forget h'
      have hcard : (edgeCut ends (forgottenVerts child) ∪ incidence ends v).card ≤
          child.bag.card * Δ :=
        (Finset.card_le_card <| Finset.union_subset (edgeCut_forgottenVerts_subset_biUnion_bag hchv)
            (Finset.subset_biUnion_of_mem (incidence ends) h'.1.1)).trans
          (Finset.card_biUnion_le_card_mul child.bag (incidence ends) Δ fun u _ => hΔ u)
      exact max_le
        (hcard.trans
          (Nat.mul_le_mul_right Δ (child.card_bag_le_maxBagCard.trans (le_max_right _ _))))
        ((ih hchv).trans (Nat.mul_le_mul_right Δ (le_max_right _ _)))
    | join left right ihL ihR =>
      exact fun h' => max_le
        ((ihL (subtreeValid_join_left h')).trans
          (Nat.mul_le_mul_right Δ ((le_max_left _ _).trans (le_max_right _ _))))
        ((ihR (subtreeValid_join_right h')).trans
          (Nat.mul_le_mul_right Δ ((le_max_right _ _).trans (le_max_right _ _))))
  refine (hmax T hT).trans (Nat.mul_le_mul_right Δ ?_)
  dsimp only [NiceTree.width]
  omega

private theorem exists_regDAGState_join (ends : E → Sym2 V) (χ : V → Bool) (B : ℕ)
    {left right : NiceTree V} (hT : SubtreeValid (toSimpleGraph ends) (.join left right))
    {SL SR : RegDAGState (CNF.tseitinFormula ends χ)}
    (hszL : SL.size ≤ 2 * (forgottenVerts left).card * 2 ^ B)
    (hregL : SL.RegularIn (internalEdges ends left)) (hwL : SL.WidthLe B)
    (htabL : ∀ α : E → Bool,
      parityOn (edgeCut ends (forgottenVerts left)) α ≠ parityOn (forgottenVerts left) χ →
        ∃ i : Fin SL.size,
          ∀ l ∈ dagClause SL.step i, l ∈ Clause.exclude (edgeCut ends (forgottenVerts left)) α)
    (hszR : SR.size ≤ 2 * (forgottenVerts right).card * 2 ^ B)
    (hregR : SR.RegularIn (internalEdges ends right)) (hwR : SR.WidthLe B)
    (htabR : ∀ α : E → Bool,
      parityOn (edgeCut ends (forgottenVerts right)) α ≠ parityOn (forgottenVerts right) χ →
        ∃ i : Fin SR.size,
          ∀ l ∈ dagClause SR.step i, l ∈ Clause.exclude (edgeCut ends (forgottenVerts right)) α) :
    ∃ S : RegDAGState (CNF.tseitinFormula ends χ),
      S.size ≤ 2 * (forgottenVerts (.join left right)).card * 2 ^ B ∧
      S.RegularIn (internalEdges ends (.join left right)) ∧
      S.WidthLe B ∧
      ∀ α : E → Bool,
        parityOn (edgeCut ends (forgottenVerts (.join left right))) α ≠
          parityOn (forgottenVerts (.join left right)) χ →
          ∃ i : Fin S.size,
            ∀ l ∈ dagClause S.step i,
              l ∈ Clause.exclude (edgeCut ends (forgottenVerts (.join left right))) α := by
  obtain ⟨hbag, hdisj, -, -⟩ := hT.1
  have hUdisj : Disjoint (forgottenVerts left) (forgottenVerts right) :=
    hdisj.mono_right Finset.sdiff_subset
  have hUeq := forgottenVerts_join hbag
  have hcut_disj : Disjoint (edgeCut ends (forgottenVerts left))
      (edgeCut ends (forgottenVerts right)) := Finset.disjoint_left.2 fun e heL heR => by
    obtain ⟨a, haL, b, hbNotL, hab⟩ := mem_edgeCut.1 heL
    have hne : a ≠ b := fun h => Finset.mem_compl.1 hbNotL (h ▸ haL)
    have hbLsub := (subtreeValid_join_left hT).2.1 a haL b (toSimpleGraph_adj.2 ⟨hne, e, hab⟩)
    rw [mem_edgeCut_of_ends_eq hab] at heR
    have haNotR : a ∉ forgottenVerts right := Finset.disjoint_left.1 hUdisj haL
    exact Finset.disjoint_left.1 (NiceTree.disjoint_join_right hbag hdisj) (by tauto) hbLsub
  have hcut_eq : edgeCut ends (forgottenVerts (.join left right)) =
      edgeCut ends (forgottenVerts left) ∪ edgeCut ends (forgottenVerts right) := by
    rw [hUeq, ← hUdisj.symmDiff_eq_sup, edgeCut_symmDiff, hcut_disj.symmDiff_eq_sup]
  have hint_sub : internalEdges ends left ∪ internalEdges ends right ⊆
      internalEdges ends (.join left right) :=
    Finset.union_subset
      (internalEdges_subset_of_subset (hUeq ▸ Finset.subset_union_left))
      (internalEdges_subset_of_subset (hUeq ▸ Finset.subset_union_right))
  refine ⟨SL.append SR, ?_, (SL.append_regularIn hregL hregR).mono hint_sub,
    SL.append_widthLe hwL hwR, fun α hne => ?_⟩
  · change SL.size + SR.size ≤ _
    rw [hUeq, Finset.card_union_of_disjoint hUdisj, Nat.mul_add, Nat.add_mul]
    omega
  · rw [hcut_eq, hUeq, parityOn_union hcut_disj, parityOn_union hUdisj] at hne
    by_cases hL : parityOn (edgeCut ends (forgottenVerts left)) α ≠
        parityOn (forgottenVerts left) χ
    · obtain ⟨i, hi⟩ := htabL α hL
      refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩, fun l hl => ?_⟩
      have hmem := Clause.mem_exclude.1
        (hi l (dagClause_appendStep_left SL.step SR.step ⟨i.val, _⟩ i.isLt ▸ hl))
      exact Clause.mem_exclude.2 ⟨hcut_eq ▸ Finset.mem_union_left _ hmem.1, hmem.2⟩
    · have hR : parityOn (edgeCut ends (forgottenVerts right)) α ≠
          parityOn (forgottenVerts right) χ := fun hR' => hne (by simp_all)
      obtain ⟨j, hj⟩ := htabR α hR
      refine ⟨⟨SL.size + j.val, Nat.add_lt_add_left j.isLt SL.size⟩, fun l hl => ?_⟩
      have hmem :=
        Clause.mem_exclude.1 (hj l (dagClause_appendStep_right_add SL.step SR.step j ▸ hl))
      exact Clause.mem_exclude.2 ⟨hcut_eq ▸ Finset.mem_union_right _ hmem.1, hmem.2⟩

private theorem exists_forget_leaf_node (ends : E → Sym2 V) (χ : V → Bool)
    {v : V} {child : NiceTree V} (hvbag : v ∈ child.bag)
    {S₀ S₁ : RegDAGState (CNF.tseitinFormula ends χ)} (hex1 : S₀.Extends S₁)
    (hreg₀ : S₀.RegularIn (internalEdges ends child))
    (htab₀ : ∀ α : E → Bool,
      parityOn (edgeCut ends (forgottenVerts child)) α ≠ parityOn (forgottenVerts child) χ →
        ∃ i : Fin S₀.size,
          ∀ l ∈ dagClause S₀.step i, l ∈ Clause.exclude (edgeCut ends (forgottenVerts child)) α)
    (hax_nodes : ∀ c ∈ CNF.parityOnEq (incidence ends v) (χ v),
      ∃ i : Fin S₁.size, dagClause S₁.step i = c ∧ ∀ vs, StatePath S₁ i vs → vs = [])
    (β : E → Bool)
    (hne : parityOn (symmDiff (edgeCut ends (forgottenVerts child)) (incidence ends v)) β ≠
      parityOn (forgottenVerts (.forget v child)) χ) :
    let A := edgeCut ends (forgottenVerts child)
    let C := incidence ends v
    let I := A ∩ C
    let D := symmDiff A C
    ∃ i : Fin S₁.size,
      (∀ l ∈ dagClause S₁.step i, l ∈ Clause.exclude D β ∨ ∃ e ∈ I.toList, l = (e, !β e)) ∧
      (∀ vs, StatePath S₁ i vs → ∀ x ∈ I, x ∉ vs) := by
  intro A C I D
  have hI_disj_int : Disjoint I (internalEdges ends child) :=
    Finset.disjoint_left.2 fun e heI heInt => by
    obtain ⟨-, a, ha, b, hb, _, hab⟩ := Finset.mem_filter.1 heInt
    exact ((mem_edgeCut_of_ends_eq hab).1 (Finset.mem_inter.1 heI).1).1 ha hb
  rw [parityOn_symmDiff, forgottenVerts_forget hvbag, parityOn_insert
    (show v ∉ forgottenVerts child from Finset.notMem_sdiff_of_mem_right hvbag)] at hne
  have hsplit (l : Literal E) (hl : l.1 ∈ A ∪ C) (hval : l.2 = !β l.1) :
      l ∈ Clause.exclude D β ∨ ∃ e ∈ I.toList, l = (e, !β e) := by
    by_cases hI : l.1 ∈ I
    · exact .inr ⟨l.1, Finset.mem_toList.2 hI, Prod.ext rfl hval⟩
    · refine .inl (Clause.mem_exclude.2 ⟨?_, hval⟩)
      simp only [I, D, Finset.mem_union, Finset.mem_inter, Finset.mem_symmDiff] at hl hI ⊢
      grind
  by_cases hA : parityOn A β ≠ parityOn (forgottenVerts child) χ
  · obtain ⟨i₀, hi₀⟩ := htab₀ β hA
    exact ⟨⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt hex1.size_le⟩,
      fun l hl =>
        let hm := Clause.mem_exclude.1 (hi₀ l (hex1.clause_eq i₀ ▸ hl))
        hsplit l (Finset.mem_union_left _ hm.1) hm.2,
      fun vs hp x hx hxv => Finset.disjoint_left.1 hI_disj_int hx
        ((hreg₀ i₀ vs (hex1.path_eq i₀ vs hp)).2 x hxv)⟩
  · have hC : parityOn C β ≠ χ v := fun hC' => hne (by simp_all [A, C, Bool.xor_comm])
    let Sβ : Finset E := C.filter fun e => β e = true
    obtain ⟨i₁, hcl₁, hp₁⟩ := hax_nodes _ (by
      simp only [CNF.parityOnEq, List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_powerset]
      exact ⟨Sβ, ⟨Finset.filter_subset _ _, by rwa [parityOn_filter_bool]⟩, rfl⟩)
    exact ⟨i₁,
      fun l hl =>
        let hm := Clause.mem_exclude.1 (hcl₁ ▸ hl)
        hsplit l (Finset.mem_union_right _ hm.1) (by simpa [Sβ, hm.1] using hm.2),
      fun vs hp x _ hxv => by simp [hp₁ vs hp] at hxv⟩

omit [Fintype E] in
private theorem exists_elim_badD_list {φ : CNF E} (glob D I : Finset E) (B : ℕ)
    (target : Bool) (hD_disj_I : Disjoint D I) (hI_sub : I ⊆ glob) (hcard_DI : D.card + I.card ≤ B)
    (S₁ : RegDAGState φ) (hreg1 : S₁.RegularIn glob) (hw1 : S₁.WidthLe B)
    (hleaf_any : ∀ β : E → Bool, parityOn D β ≠ target →
      ∃ i : Fin S₁.size,
        (∀ l ∈ dagClause S₁.step i, l ∈ Clause.exclude D β ∨ ∃ e ∈ I.toList, l = (e, !β e)) ∧
        (∀ vs, StatePath S₁ i vs → ∀ x ∈ I, x ∉ vs)) :
    ∀ (Ks : List (Finset E)), (∀ K ∈ Ks, parityOn D (fun e => decide (e ∈ K)) ≠ target) →
      ∃ S₂ : RegDAGState φ,
        S₁.Extends S₂ ∧
        S₂.size ≤ S₁.size + Ks.length * 2 ^ I.card ∧
        S₂.RegularIn glob ∧
        S₂.WidthLe B ∧
        ∀ K ∈ Ks, ∃ i : Fin S₂.size,
          ∀ l ∈ dagClause S₂.step i, l ∈ Clause.exclude D (fun e => decide (e ∈ K)) := by
  intro Ks
  induction Ks with
  | nil => exact fun _ => ⟨S₁, .refl S₁, by simp, hreg1, hw1, fun _ h => nomatch h⟩
  | cons K rest ihK =>
    intro hKs
    obtain ⟨Sa, hexa, hsza, hrega, hwa, hta⟩ :=
      ihK fun K' hK' => hKs K' (List.mem_cons_of_mem K hK')
    let αK : E → Bool := fun e => decide (e ∈ K)
    let baseK : Finset (Literal E) := (Clause.exclude D αK).toFinset
    have hwbK : baseK.card + I.toList.length ≤ B :=
      (Finset.length_toList I).symm ▸ (Nat.add_le_add_right
        ((List.toFinset_card_le _).trans (Clause.length_exclude D αK).le) I.card).trans hcard_DI
    obtain ⟨Sb, iK, hexb, hszb, hregb, hwb, hclK, -⟩ :=
      exists_elim_list glob I B I.toList baseK I.nodup_toList
        (fun e he => hI_sub (Finset.mem_toList.1 he)) (fun e he => Finset.mem_toList.1 he)
        hwbK Sa αK hrega hwa (fun β hβ => by
          have hβD : parityOn D β = parityOn D αK :=
            parityOn_congr fun e heD => hβ e fun heI =>
              Finset.disjoint_left.1 hD_disj_I heD (Finset.mem_toList.1 heI)
          obtain ⟨j, hjc, hjp⟩ := hleaf_any β (hβD ▸ hKs K List.mem_cons_self)
          refine ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hexa.size_le⟩, fun l hl => ?_,
            fun vs hp x hx => hjp vs (hexa.path_eq j vs hp) x hx⟩
          refine (hjc l (hexa.clause_eq j ▸ hl)).imp (fun hd => ?_) id
          have hm := Clause.mem_exclude.1 hd
          exact List.mem_toFinset.2 (Clause.mem_exclude.2 ⟨hm.1,
            (hβ l.1 fun heI =>
              Finset.disjoint_left.1 hD_disj_I hm.1 (Finset.mem_toList.1 heI)) ▸ hm.2⟩))
    refine ⟨Sb, hexa.trans hexb,
      by simp only [List.length_cons, Nat.add_mul, one_mul, Finset.length_toList] at hszb ⊢; omega,
      hregb, hwb, fun K' hK' => ?_⟩
    · rcases List.mem_cons.1 hK' with rfl | hK'r
      · exact ⟨iK, fun l hl => List.mem_toFinset.1 (hclK l hl)⟩
      · obtain ⟨j, hj⟩ := hta K' hK'r
        exact ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hexb.size_le⟩,
          fun l hl => hj l (hexb.clause_eq j ▸ hl)⟩

private theorem edgeCut_forget_eq (ends : E → Sym2 V) {v : V} {child : NiceTree V}
    (hvbag : v ∈ child.bag) :
    edgeCut ends (forgottenVerts (.forget v child)) =
      symmDiff (edgeCut ends (forgottenVerts child)) (incidence ends v) := by
  have hdisj : Disjoint (forgottenVerts child) {v} :=
    Finset.disjoint_singleton_right.2 (Finset.notMem_sdiff_of_mem_right hvbag)
  rw [forgottenVerts_forget hvbag, ← Finset.union_singleton, ← hdisj.symmDiff_eq_sup,
    edgeCut_symmDiff, edgeCut_singleton]

private theorem forget_internalEdges_subset (ends : E → Sym2 V) {v : V} {child : NiceTree V}
    (hvbag : v ∈ child.bag) :
    internalEdges ends child ⊆ internalEdges ends (.forget v child) ∧
      edgeCut ends (forgottenVerts child) ∩ incidence ends v ⊆
        internalEdges ends (.forget v child) := by
  have hUeq := forgottenVerts_forget hvbag
  refine ⟨internalEdges_subset_of_subset (hUeq ▸ Finset.subset_insert _ _), fun e he => ?_⟩
  obtain ⟨heA, heC⟩ := Finset.mem_inter.1 he
  obtain ⟨a, ha, b, _, hab⟩ := mem_edgeCut.1 heA
  rw [mem_incidence_of_ends_eq hab] at heC
  rcases heC.1 with rfl | rfl
  · exact absurd ha (Finset.notMem_sdiff_of_mem_right hvbag)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ e, a, hUeq ▸ Finset.mem_insert_of_mem ha,
      v, hUeq ▸ Finset.mem_insert_self v _, heC.2, hab⟩

private theorem exists_regDAGState_forget (ends : E → Sym2 V) (χ : V → Bool) (B : ℕ)
    {v : V} {child : NiceTree V} (hvbag : v ∈ child.bag)
    (hB_here : (edgeCut ends (forgottenVerts child) ∪ incidence ends v).card ≤ B)
    {S₀ : RegDAGState (CNF.tseitinFormula ends χ)}
    (hsz₀ : S₀.size ≤ 2 * (forgottenVerts child).card * 2 ^ B)
    (hreg₀ : S₀.RegularIn (internalEdges ends child)) (hw₀ : S₀.WidthLe B)
    (htab₀ : ∀ α : E → Bool,
      parityOn (edgeCut ends (forgottenVerts child)) α ≠ parityOn (forgottenVerts child) χ →
        ∃ i : Fin S₀.size,
          ∀ l ∈ dagClause S₀.step i, l ∈ Clause.exclude (edgeCut ends (forgottenVerts child)) α) :
    ∃ S : RegDAGState (CNF.tseitinFormula ends χ),
      S.size ≤ 2 * (forgottenVerts (.forget v child)).card * 2 ^ B ∧
      S.RegularIn (internalEdges ends (.forget v child)) ∧
      S.WidthLe B ∧
      ∀ α : E → Bool,
        parityOn (edgeCut ends (forgottenVerts (.forget v child))) α ≠
          parityOn (forgottenVerts (.forget v child)) χ →
          ∃ i : Fin S.size,
            ∀ l ∈ dagClause S.step i,
              l ∈ Clause.exclude (edgeCut ends (forgottenVerts (.forget v child))) α := by
  have hvNotU : v ∉ forgottenVerts child := Finset.notMem_sdiff_of_mem_right hvbag
  let A : Finset E := edgeCut ends (forgottenVerts child)
  let C : Finset E := incidence ends v
  let I : Finset E := A ∩ C
  let D : Finset E := symmDiff A C
  have hD_eq : edgeCut ends (forgottenVerts (.forget v child)) = D := edgeCut_forget_eq ends hvbag
  have hD_disj_I : Disjoint D I := disjoint_symmDiff_inf A C
  have hcard_DI : D.card + I.card = (A ∪ C).card :=
    (Finset.card_union_of_disjoint hD_disj_I).symm.trans
      (congrArg Finset.card (symmDiff_sup_inf A C))
  obtain ⟨hint_sub, hI_sub⟩ := forget_internalEdges_subset ends hvbag
  obtain ⟨S₁, hex1, _, hreg1, hw1, hax_nodes⟩ :=
    exists_add_axioms (internalEdges ends (.forget v child)) B S₀
      (hreg₀.mono hint_sub) hw₀ (CNF.parityOnEq C (χ v))
      (fun _ hc => CNF.mem_tseitinFormula.2 ⟨v, hc⟩)
      (fun c hc => (List.toFinset_card_le c).trans <|
        (CNF.length_of_mem_parityOnEq hc).trans_le <|
          (Finset.card_le_card Finset.subset_union_right).trans hB_here)
  let badD : Finset (Finset E) :=
    D.powerset.filter fun K =>
      parityOn D (fun e => decide (e ∈ K)) ≠ parityOn (forgottenVerts (.forget v child)) χ
  have hbadD_card : badD.card ≤ 2 ^ D.card :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_powerset D)
  obtain ⟨S₂, _, hsz₂, hreg₂, hw₂, htab₂⟩ :=
    exists_elim_badD_list (internalEdges ends (.forget v child)) D I B
      (parityOn (forgottenVerts (.forget v child)) χ) hD_disj_I hI_sub (hcard_DI.trans_le hB_here)
      S₁ hreg1 hw1 (exists_forget_leaf_node ends χ hvbag hex1 hreg₀ htab₀ hax_nodes)
      badD.toList (fun _ hK => (Finset.mem_filter.1 (Finset.mem_toList.1 hK)).2)
  refine ⟨S₂, ?_, hreg₂, hw₂, fun α hne => ?_⟩
  · have hC_le : (CNF.parityOnEq C (χ v)).length ≤ 2 ^ B :=
      (CNF.length_parityOnEq_le C (χ v)).trans
        (Nat.pow_le_pow_right two_pos
          ((Finset.card_le_card Finset.subset_union_right).trans hB_here))
    have hDI_le : badD.card * 2 ^ I.card ≤ 2 ^ B := by
      calc badD.card * 2 ^ I.card ≤ 2 ^ D.card * 2 ^ I.card := by gcongr
        _ = 2 ^ (A ∪ C).card := by rw [← pow_add, hcard_DI]
        _ ≤ 2 ^ B := by gcongr
    rw [forgottenVerts_forget hvbag, Finset.card_insert_of_notMem hvNotU, Nat.mul_add, Nat.add_mul]
    rw [Finset.length_toList] at hsz₂
    omega
  · let Kα : Finset E := D.filter fun e => α e = true
    obtain ⟨i, hi⟩ := htab₂ Kα (Finset.mem_toList.2 <| Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), by rwa [parityOn_filter_bool, ← hD_eq]⟩)
    exact ⟨i, fun l hl =>
      let hm := Clause.mem_exclude.1 (hi l hl)
      Clause.mem_exclude.2 ⟨hD_eq.symm ▸ hm.1, by simpa [Kα, hm.1] using hm.2⟩⟩

/-- Bottom-up dynamic programming along `T : NiceTree V`: builds a regular Resolution DAG prefix
of size at most `2 * #(forgottenVerts T) * 2 ^ B` and clause width at most `B` (for
`maxForgetBoundary ends T ≤ B`) deriving a subclause of
`Clause.exclude (edgeCut ends (forgottenVerts T)) α` for every wrong-parity assignment `α`. -/
private theorem exists_regDAGState_of_niceTree (ends : E → Sym2 V) (χ : V → Bool) (B : ℕ) :
    ∀ (T : NiceTree V), SubtreeValid (toSimpleGraph ends) T → maxForgetBoundary ends T ≤ B →
      ∃ S : RegDAGState (CNF.tseitinFormula ends χ),
        S.size ≤ 2 * (forgottenVerts T).card * 2 ^ B ∧
        S.RegularIn (internalEdges ends T) ∧
        S.WidthLe B ∧
        ∀ α : E → Bool,
          parityOn (edgeCut ends (forgottenVerts T)) α ≠ parityOn (forgottenVerts T) χ →
            ∃ i : Fin S.size,
              ∀ l ∈ dagClause S.step i, l ∈ Clause.exclude (edgeCut ends (forgottenVerts T)) α := by
  intro T
  induction T with
  | leaf =>
    exact fun _ _ => ⟨.empty _, by simp [RegDAGState.empty], RegDAGState.empty_regularIn _ _,
      RegDAGState.empty_widthLe _ _, fun _ hne => by
        simp [forgottenVerts, NiceTree.subtreeVerts, NiceTree.bag, parityOn] at hne⟩
  | introduce v child ih =>
    intro hT hB
    obtain ⟨S, hsz, hreg, hw, htab⟩ := ih (subtreeValid_introduce hT) hB
    have hf := forgottenVerts_introduce hT.1.1
    exact ⟨S, by rwa [hf], by simpa only [internalEdges, hf] using hreg, hw,
      by simpa only [hf] using htab⟩
  | join left right ihL ihR =>
    intro hT hB
    obtain ⟨SL, hszL, hregL, hwL, htabL⟩ :=
      ihL (subtreeValid_join_left hT) ((le_max_left _ _).trans hB)
    obtain ⟨SR, hszR, hregR, hwR, htabR⟩ :=
      ihR (subtreeValid_join_right hT) ((le_max_right _ _).trans hB)
    exact exists_regDAGState_join ends χ B hT hszL hregL hwL htabL hszR hregR hwR htabR
  | forget v child ih =>
    intro hT hB
    obtain ⟨S₀, hsz₀, hreg₀, hw₀, htab₀⟩ :=
      ih (subtreeValid_forget hT) ((le_max_right _ _).trans hB)
    exact exists_regDAGState_forget ends χ B hT.1.1 ((le_max_left _ _).trans hB)
      hsz₀ hreg₀ hw₀ htab₀

omit [Fintype E] in
/-- Convert a `RegDAGState` with width bound `w` and a node deriving `[]` into a single regular
`CNF.ResolutionDAG` preserving exact size and per-node clause width. -/
private theorem resolutionDAG_of_state {φ : CNF E} {S : RegDAGState φ}
    {A : Finset E} {w : ℕ} (hreg : S.RegularIn A) (hw : S.WidthLe w) {root : Fin S.size}
    (hroot : dagClause S.step root = []) :
    ∃ P : CNF.ResolutionDAG φ,
      P.IsRegular ∧ P.size = S.size ∧ ∀ i : Fin P.size, (P.clause i).width ≤ w := by
  let P : CNF.ResolutionDAG φ :=
    { size := S.size, step := S.step, valid := S.valid, root := root, root_eq_nil := hroot }
  have hpath : ∀ (i : Fin P.size) (vs : List E), P.DAGPath i vs → StatePath S i vs :=
    fun i vs hp => by
    induction hp with
    | mem hm => exact .mem hm
    | resolve_left hm _ ih => exact .resolve_left hm ih
    | resolve_right hm _ ih => exact .resolve_right hm ih
  exact ⟨P, fun vs hp => (hreg root vs (hpath root vs hp)).1, rfl, hw⟩

/-- **Regular Resolution upper bound from any `NiceTreeDecomposition`** (sharper edge-boundary
parameterization): every odd-charge Tseitin formula admits a single regular Resolution refutation
`P` of size at most `2 * |V| * 2 ^ maxForgetBoundary ends N.tree` in which every derived clause has
width at most `maxForgetBoundary ends N.tree`. -/
theorem regularRefutableInSize_and_width_of_niceTreeDecomposition {ends : E → Sym2 V}
    {χ : V → Bool} (hodd : parityOn Finset.univ χ = true)
    (N : (toSimpleGraph ends).NiceTreeDecomposition) :
    ∃ P : (CNF.tseitinFormula ends χ).ResolutionDAG,
      P.IsRegular ∧
      P.size ≤ 2 * Fintype.card V * 2 ^ maxForgetBoundary ends N.tree ∧
      ∀ i : Fin P.size, (P.clause i).width ≤ maxForgetBoundary ends N.tree := by
  obtain ⟨S, hsz, hreg, hw, htab⟩ :=
    exists_regDAGState_of_niceTree ends χ (maxForgetBoundary ends N.tree) N.tree
      (subtreeValid_of_niceTreeDecomposition N) le_rfl
  have hUuniv : forgottenVerts N.tree = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun v => by simp [forgottenVerts, N.bag_root, N.exists_mem_bag v]
  have hcut_empty : edgeCut ends (forgottenVerts N.tree) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.2 fun _ => by simp [hUuniv, mem_edgeCut]
  have hne : parityOn (edgeCut ends (forgottenVerts N.tree)) (fun _ => false) ≠
      parityOn (forgottenVerts N.tree) χ := by
    rw [hcut_empty, hUuniv, hodd]
    simp [parityOn]
  obtain ⟨root, hroot⟩ := htab (fun _ => false) hne
  have hnil : dagClause S.step root = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
    simpa [hcut_empty] using (Clause.mem_exclude.1 (hroot l hl)).1
  obtain ⟨P, hPreg, hPsize, hPw⟩ := resolutionDAG_of_state hreg hw hnil
  exact ⟨P, hPreg, hPsize.le.trans (by simpa [hUuniv] using hsz), hPw⟩

/-- **Regular Resolution upper bound from any `NiceTreeDecomposition`** in terms of `N.width` and
maximum non-loop vertex degree `Δ`. -/
theorem regularRefutableInSize_of_niceTreeDecomposition {ends : E → Sym2 V} {χ : V → Bool}
    (hodd : parityOn Finset.univ χ = true) {Δ : ℕ}
    (hΔ : ∀ v : V, (incidence ends v).card ≤ Δ)
    (N : (toSimpleGraph ends).NiceTreeDecomposition) :
    (CNF.tseitinFormula ends χ).RegularRefutableInSize
      (2 * Fintype.card V * 2 ^ ((N.width + 1) * Δ)) := by
  have hB : maxForgetBoundary ends N.tree ≤ (N.width + 1) * Δ :=
    maxForgetBoundary_le hΔ (subtreeValid_of_niceTreeDecomposition N)
  obtain ⟨P, hreg, hsz, -⟩ := regularRefutableInSize_and_width_of_niceTreeDecomposition hodd N
  exact ⟨P, hreg, hsz.trans (by gcongr)⟩

/-- **Treewidth-parameterized regular Resolution upper bound** after
[ItsyksonSmirnov2026] and [AlekhnovichRazborov2008] for every odd-charge Tseitin formula
on a finite multigraph with maximum non-loop degree `Δ`:
`RegularRefutableInSize (CNF.tseitinFormula ends χ) (2 * |V| * 2 ^ ((tw(G) + 1) * Δ))`. -/
theorem regularRefutableInSize_of_treewidth {ends : E → Sym2 V} {χ : V → Bool}
    (hodd : parityOn Finset.univ χ = true) {Δ : ℕ}
    (hΔ : ∀ v : V, (incidence ends v).card ≤ Δ) :
    (CNF.tseitinFormula ends χ).RegularRefutableInSize
      (2 * Fintype.card V * 2 ^ (((toSimpleGraph ends).treewidth + 1) * Δ)) := by
  obtain ⟨_, D, hD⟩ := SimpleGraph.exists_width_eq_treewidth (G := toSimpleGraph ends)
  obtain ⟨N, hNw, -⟩ := D.exists_niceTreeDecomposition
  refine (regularRefutableInSize_of_niceTreeDecomposition hodd hΔ N).mono ?_
  have : N.width ≤ (toSimpleGraph ends).treewidth := by omega
  gcongr

/-- **Treewidth-parameterized Resolution width upper bound** after
[ItsyksonSmirnov2026]: every odd-charge Tseitin formula on a
finite multigraph with maximum non-loop degree `Δ` is
refutable in width at most `(tw(G) + 1) * Δ`. -/
theorem refutableInWidth_of_treewidth {ends : E → Sym2 V} {χ : V → Bool}
    (hodd : parityOn Finset.univ χ = true) {Δ : ℕ}
    (hΔ : ∀ v : V, (incidence ends v).card ≤ Δ) :
    (CNF.tseitinFormula ends χ).RefutableInWidth
      (((toSimpleGraph ends).treewidth + 1) * Δ) := by
  obtain ⟨_, D, hD⟩ := SimpleGraph.exists_width_eq_treewidth (G := toSimpleGraph ends)
  obtain ⟨N, hNw, -⟩ := D.exists_niceTreeDecomposition
  have hB : maxForgetBoundary ends N.tree ≤ (N.width + 1) * Δ :=
    maxForgetBoundary_le hΔ (subtreeValid_of_niceTreeDecomposition N)
  obtain ⟨P, -, -, hw⟩ := regularRefutableInSize_and_width_of_niceTreeDecomposition hodd N
  refine (P.refutableInWidth hw).mono (hB.trans ?_)
  have : N.width ≤ (toSimpleGraph ends).treewidth := by omega
  gcongr

end NiceTreeDP

end Cslib.Logic.PL.Tseitin
