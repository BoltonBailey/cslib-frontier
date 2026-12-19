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
import CslibFrontier.Foundations.Data.Finset.CardCover
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

private theorem forgottenVerts_leaf : forgottenVerts (.leaf : NiceTree V) = ∅ := by
  simp [forgottenVerts, NiceTree.subtreeVerts, NiceTree.bag]

private theorem forgottenVerts_introduce {v : V} {child : NiceTree V}
    (hv : v ∉ child.subtreeVerts) :
    forgottenVerts (.introduce v child) = forgottenVerts child := by
  ext x
  simp only [forgottenVerts, NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff,
    Finset.mem_insert]
  constructor
  · rintro ⟨rfl | h1, h2⟩
    · exact absurd (Or.inl rfl) h2
    · exact ⟨h1, fun hb => h2 (Or.inr hb)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨Or.inr h1, ?_⟩
    rintro (rfl | hb)
    · exact hv h1
    · exact h2 hb

private theorem forgottenVerts_forget {v : V} {child : NiceTree V} (hv : v ∈ child.bag) :
    forgottenVerts (.forget v child) = insert v (forgottenVerts child) := by
  ext x
  simp only [forgottenVerts, NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff,
    Finset.mem_erase, Finset.mem_insert]
  constructor
  · rintro ⟨hsub, hnot⟩
    by_cases hxv : x = v
    · exact Or.inl hxv
    · exact Or.inr ⟨hsub, fun hb => hnot ⟨hxv, hb⟩⟩
  · rintro (rfl | ⟨hsub, hnot⟩)
    · exact ⟨child.bag_subset_subtreeVerts hv, fun h => h.1 rfl⟩
    · exact ⟨hsub, fun h => hnot h.2⟩

private theorem notMem_forgottenVerts_of_mem_bag {v : V} {T : NiceTree V} (hv : v ∈ T.bag) :
    v ∉ forgottenVerts T := fun h => (Finset.mem_sdiff.1 h).2 hv

private theorem forgottenVerts_join {left right : NiceTree V}
    (hbag : left.bag = right.bag) :
    forgottenVerts (.join left right) = forgottenVerts left ∪ forgottenVerts right := by
  ext x
  simp only [forgottenVerts, NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff,
    Finset.mem_union]
  rw [← hbag]
  tauto

private theorem disjoint_forgottenVerts_join {left right : NiceTree V}
    (hdisj : Disjoint (left.subtreeVerts \ left.bag) right.subtreeVerts) :
    Disjoint (forgottenVerts left) (forgottenVerts right) :=
  hdisj.mono_right Finset.sdiff_subset

private theorem subtreeValid_introduce {G : SimpleGraph V} {v : V} {child : NiceTree V}
    (h : SubtreeValid G (.introduce v child)) : SubtreeValid G child := by
  obtain ⟨⟨hvsub, hloc⟩, hclosed, hcov⟩ := h
  refine ⟨hloc, fun u hu w huw => ?_, fun a b hab ha hb => ?_⟩
  · have hu' : u ∈ forgottenVerts (.introduce v child) := by
      rwa [forgottenVerts_introduce hvsub]
    have hw := hclosed u hu' w huw
    simp only [NiceTree.subtreeVerts, Finset.mem_insert] at hw
    rcases hw with rfl | hwc
    · have hpair := hcov u w huw (Finset.mem_insert_of_mem (Finset.mem_sdiff.1 hu).1)
        (Finset.mem_insert_self w _)
      rcases hpair with hbag | hch
      · have hubag := hbag (Finset.mem_insert_self u _)
        rcases Finset.mem_insert.1 hubag with rfl | hb
        · exact absurd (Finset.mem_sdiff.1 hu).1 hvsub
        · exact absurd hb (Finset.mem_sdiff.1 hu).2
      · exact absurd (NiceTree.coversFinset_subset_subtreeVerts hch
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))) hvsub
    · exact hwc
  · rcases hcov a b hab (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) with hbag | hch
    · refine NiceTree.coversFinset_of_subset_bag fun z hz => ?_
      rcases Finset.mem_insert.1 (hbag hz) with rfl | hzb
      · rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact absurd ha hvsub
        · exact absurd (Finset.mem_singleton.1 hz' ▸ hb) hvsub
      · exact hzb
    · exact hch

private theorem subtreeValid_forget {G : SimpleGraph V} {v : V} {child : NiceTree V}
    (h : SubtreeValid G (.forget v child)) : SubtreeValid G child := by
  obtain ⟨⟨hvbag, hloc⟩, hclosed, hcov⟩ := h
  refine ⟨hloc, fun u hu w huw => ?_, fun a b hab ha hb => ?_⟩
  · have hu' : u ∈ forgottenVerts (.forget v child) :=
      (forgottenVerts_forget hvbag).symm ▸ Finset.mem_insert_of_mem hu
    exact hclosed u hu' w huw
  · rcases hcov a b hab ha hb with hbag | hch
    · exact NiceTree.coversFinset_of_subset_bag (hbag.trans (Finset.erase_subset v _))
    · exact hch

private theorem subtreeValid_join_left {G : SimpleGraph V} {left right : NiceTree V}
    (h : SubtreeValid G (.join left right)) : SubtreeValid G left := by
  obtain ⟨⟨hbag, hdisj, hlocL, _⟩, hclosed, hcov⟩ := h
  refine ⟨hlocL, fun u hu w huw => ?_, fun a b hab ha hb => ?_⟩
  · have hu' : u ∈ forgottenVerts (.join left right) :=
      (forgottenVerts_join hbag).symm ▸ Finset.mem_union_left _ hu
    have hw := hclosed u hu' w huw
    rcases hcov u w huw (Finset.mem_union_left _ (Finset.mem_sdiff.1 hu).1) hw with hb | hcL | hcR
    · exact absurd (hb (Finset.mem_insert_self u _)) (Finset.mem_sdiff.1 hu).2
    · exact NiceTree.coversFinset_subset_subtreeVerts hcL
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    · exact absurd (NiceTree.coversFinset_subset_subtreeVerts hcR (Finset.mem_insert_self u _))
        (Finset.disjoint_left.1 hdisj hu)
  · rcases hcov a b hab (Finset.mem_union_left _ ha) (Finset.mem_union_left _ hb) with
      hbag' | hcL | hcR
    · exact NiceTree.coversFinset_of_subset_bag hbag'
    · exact hcL
    · refine NiceTree.coversFinset_of_subset_bag fun z hz => by_contra fun hzbag => ?_
      have hzL : z ∈ left.subtreeVerts := by
        rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact ha
        · exact Finset.mem_singleton.1 hz' ▸ hb
      exact Finset.disjoint_left.1 hdisj (Finset.mem_sdiff.2 ⟨hzL, hzbag⟩)
        (NiceTree.coversFinset_subset_subtreeVerts hcR hz)

private theorem subtreeValid_join_symm {G : SimpleGraph V} {left right : NiceTree V}
    (h : SubtreeValid G (.join left right)) : SubtreeValid G (.join right left) := by
  obtain ⟨⟨hbag, hdisj, hlocL, hlocR⟩, hclosed, hcov⟩ := h
  have hsub_comm : (NiceTree.join right left).subtreeVerts =
      (NiceTree.join left right).subtreeVerts := Finset.union_comm _ _
  have hfg_comm : forgottenVerts (.join right left) = forgottenVerts (.join left right) := by
    rw [forgottenVerts_join hbag.symm, forgottenVerts_join hbag, Finset.union_comm]
  refine ⟨⟨hbag.symm, NiceTree.disjoint_join_right hbag hdisj, hlocR, hlocL⟩,
    fun u hu w huw => hsub_comm ▸ hclosed u (hfg_comm ▸ hu) w huw, fun a b hab ha hb => ?_⟩
  rcases hcov a b hab (hsub_comm ▸ ha) (hsub_comm ▸ hb) with hb' | hcL | hcR
  · exact Or.inl (hbag ▸ hb')
  · exact Or.inr (Or.inr hcL)
  · exact Or.inr (Or.inl hcR)

private theorem subtreeValid_join_right {G : SimpleGraph V} {left right : NiceTree V}
    (h : SubtreeValid G (.join left right)) : SubtreeValid G right :=
  subtreeValid_join_left (subtreeValid_join_symm h)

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
  have hadj : (toSimpleGraph ends).Adj a b :=
    (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e, hab⟩, hne⟩
  have hb_sub : b ∈ T.subtreeVerts := hT.2.1 a ha b hadj
  have hb_bag : b ∈ T.bag := by
    by_contra hnot
    exact Finset.mem_compl.1 hb (Finset.mem_sdiff.2 ⟨hb_sub, hnot⟩)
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
      intro h'
      have hch := ih (subtreeValid_introduce h')
      have hle : child.maxBagCard ≤ (NiceTree.introduce v child).maxBagCard :=
        le_max_right _ _
      exact hch.trans (Nat.mul_le_mul_right Δ hle)
    | forget v child ih =>
      intro h'
      have hchv := subtreeValid_forget h'
      have hch := ih hchv
      have hle_ch : child.maxBagCard ≤ (NiceTree.forget v child).maxBagCard := le_max_right _ _
      have hsub : edgeCut ends (forgottenVerts child) ∪ incidence ends v ⊆
          child.bag.biUnion (incidence ends) :=
        Finset.union_subset (edgeCut_forgottenVerts_subset_biUnion_bag hchv)
          (Finset.subset_biUnion_of_mem (incidence ends) h'.1.1)
      have hcard : (edgeCut ends (forgottenVerts child) ∪ incidence ends v).card ≤
          child.bag.card * Δ :=
        Finset.card_le_card_mul_of_forall_exists (incidence ends)
          (fun _ he => Finset.mem_biUnion.mp (hsub he)) fun u _ => hΔ u
      have hbag_le : child.bag.card ≤ child.maxBagCard := child.card_bag_le_maxBagCard
      simp only [maxForgetBoundary]
      exact max_le (hcard.trans (Nat.mul_le_mul_right Δ (hbag_le.trans hle_ch)))
        (hch.trans (Nat.mul_le_mul_right Δ hle_ch))
    | join left right ihL ihR =>
      intro h'
      have hL := ihL (subtreeValid_join_left h')
      have hR := ihR (subtreeValid_join_right h')
      have hleL : left.maxBagCard ≤ (NiceTree.join left right).maxBagCard :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hleR : right.maxBagCard ≤ (NiceTree.join left right).maxBagCard :=
        (le_max_right _ _).trans (le_max_right _ _)
      simp only [maxForgetBoundary]
      exact max_le (hL.trans (Nat.mul_le_mul_right Δ hleL))
        (hR.trans (Nat.mul_le_mul_right Δ hleR))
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
    disjoint_forgottenVerts_join hdisj
  have hUeq : forgottenVerts (.join left right) = forgottenVerts left ∪ forgottenVerts right :=
    forgottenVerts_join hbag
  have hcut_disj : Disjoint (edgeCut ends (forgottenVerts left))
      (edgeCut ends (forgottenVerts right)) := by
    rw [Finset.disjoint_left]
    intro e heL heR
    obtain ⟨a, haL, b, hbNotL, hab⟩ := mem_edgeCut.1 heL
    have hne : a ≠ b := fun h => Finset.mem_compl.1 hbNotL (h ▸ haL)
    have hadj : (toSimpleGraph ends).Adj a b :=
      (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e, hab⟩, hne⟩
    have hbLsub : b ∈ left.subtreeVerts := (subtreeValid_join_left hT).2.1 a haL b hadj
    rw [mem_edgeCut_of_ends_eq hab] at heR
    have haNotR : a ∉ forgottenVerts right := Finset.disjoint_left.1 hUdisj haL
    have hbR : b ∈ forgottenVerts right := by tauto
    exact Finset.disjoint_left.1 (NiceTree.disjoint_join_right hbag hdisj) hbR hbLsub
  have hcut_eq : edgeCut ends (forgottenVerts (.join left right)) =
      edgeCut ends (forgottenVerts left) ∪ edgeCut ends (forgottenVerts right) := by
    have hsd : forgottenVerts left ∪ forgottenVerts right =
        symmDiff (forgottenVerts left) (forgottenVerts right) :=
      hUdisj.symmDiff_eq_sup.symm
    rw [hUeq, hsd, edgeCut_symmDiff]
    exact hcut_disj.symmDiff_eq_sup
  have hint_sub : internalEdges ends left ∪ internalEdges ends right ⊆
      internalEdges ends (.join left right) :=
    Finset.union_subset
      (internalEdges_subset_of_subset (hUeq ▸ Finset.subset_union_left))
      (internalEdges_subset_of_subset (hUeq ▸ Finset.subset_union_right))
  refine ⟨SL.append SR, ?_, (SL.append_regularIn hregL hregR).mono hint_sub,
    SL.append_widthLe hwL hwR, fun α hne => ?_⟩
  · change SL.size + SR.size ≤ _
    rw [hUeq, Finset.card_union_of_disjoint hUdisj]
    nlinarith
  · rw [hcut_eq, hUeq, parityOn_union hcut_disj, parityOn_union hUdisj] at hne
    by_cases hL : parityOn (edgeCut ends (forgottenVerts left)) α ≠
        parityOn (forgottenVerts left) χ
    · obtain ⟨i, hi⟩ := htabL α hL
      refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩, fun l hl => ?_⟩
      dsimp only [RegDAGState.append] at hl
      rw [dagClause_appendStep_left SL.step SR.step _ i.isLt] at hl
      have hmem := Clause.mem_exclude.1 (hi l hl)
      exact Clause.mem_exclude.2 ⟨hcut_eq ▸ Finset.mem_union_left _ hmem.1, hmem.2⟩
    · push Not at hL
      have hR : parityOn (edgeCut ends (forgottenVerts right)) α ≠
          parityOn (forgottenVerts right) χ := fun hR' => hne (by rw [hL, hR'])
      obtain ⟨j, hj⟩ := htabR α hR
      refine ⟨⟨SL.size + j.val, Nat.add_lt_add_left j.isLt SL.size⟩, fun l hl => ?_⟩
      dsimp only [RegDAGState.append] at hl
      rw [dagClause_appendStep_right_add SL.step SR.step j] at hl
      have hmem := Clause.mem_exclude.1 (hj l hl)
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
  have hvNotU : v ∉ forgottenVerts child := notMem_forgottenVerts_of_mem_bag hvbag
  have hUeq : forgottenVerts (.forget v child) = insert v (forgottenVerts child) :=
    forgottenVerts_forget hvbag
  have hI_disj_int : Disjoint I (internalEdges ends child) := by
    rw [Finset.disjoint_left]
    intro e heI heInt
    obtain ⟨heA, _⟩ := Finset.mem_inter.1 heI
    obtain ⟨-, a, ha, b, hb, _, hab⟩ := Finset.mem_filter.1 heInt
    rw [mem_edgeCut_of_ends_eq hab] at heA
    exact heA.1 ha hb
  have hpar_D : parityOn D β = (parityOn A β ^^ parityOn C β) := parityOn_symmDiff A C β
  have hpar_U : parityOn (forgottenVerts (.forget v child)) χ =
      (χ v ^^ parityOn (forgottenVerts child) χ) := by
    rw [hUeq, parityOn_insert hvNotU]
  rw [hpar_D, hpar_U] at hne
  by_cases hA : parityOn A β ≠ parityOn (forgottenVerts child) χ
  · obtain ⟨i₀, hi₀⟩ := htab₀ β hA
    let i₁ : Fin S₁.size := ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt hex1.size_le⟩
    refine ⟨i₁, fun l hl => ?_, fun vs hp x hx hxv => ?_⟩
    · rw [hex1.clause_eq i₀] at hl
      have hmem := Clause.mem_exclude.1 (hi₀ l hl)
      by_cases hlC : l.1 ∈ C
      · exact Or.inr ⟨l.1, Finset.mem_toList.2 (Finset.mem_inter.2 ⟨hmem.1, hlC⟩),
          Prod.ext rfl hmem.2⟩
      · exact Or.inl (Clause.mem_exclude.2
          ⟨Finset.mem_symmDiff.2 (Or.inl ⟨hmem.1, hlC⟩), hmem.2⟩)
    · exact Finset.disjoint_left.1 hI_disj_int hx ((hreg₀ i₀ vs (hex1.path_eq i₀ vs hp)).2 x hxv)
  · push Not at hA
    have hC : parityOn C β ≠ χ v := fun hC' => hne (by rw [hA, hC', Bool.xor_comm])
    let Sβ : Finset E := C.filter fun e => β e = true
    have hSβ_mem : Clause.exclude C (fun e => decide (e ∈ Sβ)) ∈ CNF.parityOnEq C (χ v) := by
      simp only [CNF.parityOnEq, List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_powerset]
      refine ⟨Sβ, ⟨Finset.filter_subset _ _, ?_⟩, rfl⟩
      rwa [parityOn_filter_bool]
    obtain ⟨i₁, hcl₁, hp₁⟩ := hax_nodes _ hSβ_mem
    refine ⟨i₁, fun l hl => ?_, fun vs hp x _ hxv => by simp [hp₁ vs hp] at hxv⟩
    rw [hcl₁] at hl
    have hmem := Clause.mem_exclude.1 hl
    have hval : decide (l.1 ∈ Sβ) = β l.1 := by simp [Sβ, hmem.1]
    rw [hval] at hmem
    by_cases hlA : l.1 ∈ A
    · exact Or.inr ⟨l.1, Finset.mem_toList.2 (Finset.mem_inter.2 ⟨hlA, hmem.1⟩),
        Prod.ext rfl hmem.2⟩
    · exact Or.inl (Clause.mem_exclude.2
        ⟨Finset.mem_symmDiff.2 (Or.inr ⟨hmem.1, hlA⟩), hmem.2⟩)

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
  | nil =>
    intro _
    exact ⟨S₁, RegDAGState.Extends.refl S₁, by simp, hreg1, hw1, fun _ h => by cases h⟩
  | cons K rest ihK =>
    intro hKs
    obtain ⟨Sa, hexa, hsza, hrega, hwa, hta⟩ :=
      ihK fun K' hK' => hKs K' (List.mem_cons_of_mem K hK')
    let αK : E → Bool := fun e => decide (e ∈ K)
    let baseK : Finset (Literal E) := (Clause.exclude D αK).toFinset
    have hbase_card : baseK.card ≤ D.card :=
      (List.toFinset_card_le _).trans (Clause.length_exclude D αK).le
    have hwbK : baseK.card + I.toList.length ≤ B := by
      rw [Finset.length_toList]
      omega
    obtain ⟨Sb, iK, hexb, hszb, hregb, hwb, hclK, -⟩ :=
      exists_elim_list glob I B I.toList baseK I.nodup_toList
        (fun e he => hI_sub (Finset.mem_toList.1 he))
        (fun e he => Finset.mem_toList.1 he)
        hwbK Sa αK hrega hwa (fun β hβ => by
          have hβD : parityOn D β = parityOn D αK :=
            parityOn_congr fun e heD => hβ e fun heI =>
              Finset.disjoint_left.1 hD_disj_I heD (Finset.mem_toList.1 heI)
          obtain ⟨j, hjc, hjp⟩ := hleaf_any β (hβD ▸ hKs K List.mem_cons_self)
          let j' : Fin Sa.size := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hexa.size_le⟩
          refine ⟨j', fun l hl => ?_, fun vs hp x hx => hjp vs (hexa.path_eq j vs hp) x hx⟩
          rw [hexa.clause_eq j] at hl
          rcases hjc l hl with hd | hi
          · left
            have hm := Clause.mem_exclude.1 hd
            have heq : β l.1 = αK l.1 := hβ l.1 fun heI =>
              Finset.disjoint_left.1 hD_disj_I hm.1 (Finset.mem_toList.1 heI)
            exact List.mem_toFinset.2 (Clause.mem_exclude.2 ⟨hm.1, heq ▸ hm.2⟩)
          · exact Or.inr hi)
    refine ⟨Sb, hexa.trans hexb, ?_, hregb, hwb, fun K' hK' => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, one_mul, Finset.length_toList] at hszb ⊢
      omega
    · rcases List.mem_cons.1 hK' with rfl | hK'r
      · exact ⟨iK, fun l hl => List.mem_toFinset.1 (hclK l hl)⟩
      · obtain ⟨j, hj⟩ := hta K' hK'r
        refine ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hexb.size_le⟩, fun l hl => ?_⟩
        rw [hexb.clause_eq j] at hl
        exact hj l hl

private theorem edgeCut_forget_eq (ends : E → Sym2 V) {v : V} {child : NiceTree V}
    (hvbag : v ∈ child.bag) :
    edgeCut ends (forgottenVerts (.forget v child)) =
      symmDiff (edgeCut ends (forgottenVerts child)) (incidence ends v) := by
  have hvNotU := notMem_forgottenVerts_of_mem_bag hvbag
  have hsd : insert v (forgottenVerts child) = symmDiff (forgottenVerts child) {v} := by
    ext x
    by_cases hxv : x = v <;> simp [Finset.mem_symmDiff, hxv, hvNotU]
  rw [forgottenVerts_forget hvbag, hsd, edgeCut_symmDiff, edgeCut_singleton]

omit [Fintype E] in
private theorem symmDiff_inter_card (A C : Finset E) :
    Disjoint (symmDiff A C) (A ∩ C) ∧ (symmDiff A C).card + (A ∩ C).card = (A ∪ C).card := by
  have hdisj : Disjoint (symmDiff A C) (A ∩ C) := Finset.disjoint_left.2 fun e heD heI =>
    (Finset.mem_symmDiff.1 heD).elim (fun h => h.2 (Finset.mem_inter.1 heI).2)
      (fun h => h.2 (Finset.mem_inter.1 heI).1)
  refine ⟨hdisj, ?_⟩
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext e
  simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
  tauto

private theorem forget_internalEdges_subset (ends : E → Sym2 V) {v : V} {child : NiceTree V}
    (hvbag : v ∈ child.bag) :
    internalEdges ends child ⊆ internalEdges ends (.forget v child) ∧
      edgeCut ends (forgottenVerts child) ∩ incidence ends v ⊆
        internalEdges ends (.forget v child) := by
  have hvNotU : v ∉ forgottenVerts child := notMem_forgottenVerts_of_mem_bag hvbag
  have hUeq : forgottenVerts (.forget v child) = insert v (forgottenVerts child) :=
    forgottenVerts_forget hvbag
  refine ⟨internalEdges_subset_of_subset (hUeq ▸ Finset.subset_insert _ _), fun e he => ?_⟩
  obtain ⟨heA, heC⟩ := Finset.mem_inter.1 he
  obtain ⟨a, ha, b, _, hab⟩ := mem_edgeCut.1 heA
  rw [mem_incidence_of_ends_eq hab] at heC
  rcases heC.1 with rfl | rfl
  · exact absurd ha hvNotU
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
  have hvNotU : v ∉ forgottenVerts child := notMem_forgottenVerts_of_mem_bag hvbag
  have hUeq : forgottenVerts (.forget v child) = insert v (forgottenVerts child) :=
    forgottenVerts_forget hvbag
  let A : Finset E := edgeCut ends (forgottenVerts child)
  let C : Finset E := incidence ends v
  let I : Finset E := A ∩ C
  let D : Finset E := symmDiff A C
  have hD_eq : edgeCut ends (forgottenVerts (.forget v child)) = D := edgeCut_forget_eq ends hvbag
  obtain ⟨hD_disj_I, hcard_DI⟩ := symmDiff_inter_card A C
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
  have hbadD_card : badD.card ≤ 2 ^ D.card := by
    rw [← Finset.card_powerset]
    exact Finset.card_filter_le _ _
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
      calc badD.card * 2 ^ I.card
          ≤ 2 ^ D.card * 2 ^ I.card := Nat.mul_le_mul_right _ hbadD_card
        _ = 2 ^ (D.card + I.card) := (pow_add 2 _ _).symm
        _ = 2 ^ (A ∪ C).card := by rw [hcard_DI]
        _ ≤ 2 ^ B := Nat.pow_le_pow_right two_pos hB_here
    rw [hUeq, Finset.card_insert_of_notMem hvNotU]
    rw [Finset.length_toList] at hsz₂
    calc S₂.size ≤ S₀.size + (CNF.parityOnEq C (χ v)).length + badD.card * 2 ^ I.card := by omega
      _ ≤ 2 * (forgottenVerts child).card * 2 ^ B + 2 ^ B + 2 ^ B := by omega
      _ = 2 * ((forgottenVerts child).card + 1) * 2 ^ B := by ring
  · let Kα : Finset E := D.filter fun e => α e = true
    have hKα_mem : Kα ∈ badD.toList := by
      rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      rwa [parityOn_filter_bool, ← hD_eq]
    obtain ⟨i, hi⟩ := htab₂ Kα hKα_mem
    refine ⟨i, fun l hl => ?_⟩
    have hm := Clause.mem_exclude.1 (hi l hl)
    have hval : decide (l.1 ∈ Kα) = α l.1 := by simp [Kα, hm.1]
    exact Clause.mem_exclude.2 ⟨hD_eq.symm ▸ hm.1, hval ▸ hm.2⟩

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
    intro _ _
    refine ⟨RegDAGState.empty _, by simp [RegDAGState.empty],
      RegDAGState.empty_regularIn _ _, RegDAGState.empty_widthLe _ _, fun α hne => ?_⟩
    simp [forgottenVerts_leaf, parityOn] at hne
  | introduce v child ih =>
    intro hT hB
    obtain ⟨S, hsz, hreg, hw, htab⟩ := ih (subtreeValid_introduce hT) hB
    have hf : forgottenVerts (.introduce v child) = forgottenVerts child :=
      forgottenVerts_introduce hT.1.1
    have hint : internalEdges ends (.introduce v child) = internalEdges ends child := by
      simp [internalEdges, hf]
    exact ⟨S, by rwa [hf], by rwa [hint], hw, by simpa only [hf] using htab⟩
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
    { size := S.size
      step := S.step
      valid := S.valid
      root := root
      root_eq_nil := hroot }
  have hpath : ∀ (i : Fin P.size) (vs : List E), P.DAGPath i vs → StatePath S i vs := by
    intro i vs hp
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
  have hUuniv : forgottenVerts N.tree = Finset.univ := by
    ext v
    simp [forgottenVerts, N.bag_root, N.exists_mem_bag v]
  have hcut_empty : edgeCut ends (forgottenVerts N.tree) = ∅ := by
    rw [hUuniv]
    ext e
    simp [mem_edgeCut]
  have hne : parityOn (edgeCut ends (forgottenVerts N.tree)) (fun _ => false) ≠
      parityOn (forgottenVerts N.tree) χ := by
    rw [hcut_empty, hUuniv, hodd]
    simp [parityOn]
  obtain ⟨root, hroot⟩ := htab (fun _ => false) hne
  have hnil : dagClause S.step root = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro l hl
    have hm := Clause.mem_exclude.1 (hroot l hl)
    rw [hcut_empty] at hm
    exact Finset.notMem_empty l.1 hm.1
  have hsz_le : S.size ≤ 2 * Fintype.card V * 2 ^ maxForgetBoundary ends N.tree := by
    simpa [hUuniv] using hsz
  obtain ⟨P, hPreg, hPsize, hPw⟩ := resolutionDAG_of_state hreg hw hnil
  exact ⟨P, hPreg, hPsize.le.trans hsz_le, hPw⟩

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
  exact ⟨P, hreg, hsz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hB))⟩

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
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right Δ (by omega)))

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
  exact (P.refutableInWidth hw).mono
    (hB.trans (Nat.mul_le_mul_right Δ (by omega)))

end NiceTreeDP

end Cslib.Logic.PL.Tseitin
