/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeCore

/-!
# Subtree Good-Seed Existence and Canonical Multi-Level Tree Construction

This file formalizes good-seed existence (`exists_goodSubtreeSeeds`, `exists_allGoodSeeds`,
`exists_allGoodSeeds_localized`) and canonical bottom-up tree construction (`buildTreeFromSeeds`)
for the subconstant-redundancy dictionary tree of Tianxiao Li, Jingxun Liang, Huacheng Yu, and
Renfei Zhou, *Dynamic Dictionary with Subconstant Wasted Bits per Key*
([LiLiangYuZhou2024, Sections 5.2 and 5.5];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 27–30 and 34 /
printed pp. 26–29 and 33).

## Main definitions

* `TreeSchedule.canonicalStoreLvl`: canonical bottom-up storage-level selection.
* `TreeSchedule.buildTreeFromSeeds`: full-tree construction from a good `SeedAssignment`.

## Main results

* `TreeSchedule.exists_goodSubtreeSeeds`, `TreeSchedule.exists_allGoodSeeds`,
  `TreeSchedule.exists_allGoodSeeds_localized`: existence of good subtree/forest seed
  assignments under `ConcentrationReady` across both `DoubleTabulation` and small-node
  `trinomialPolyHash` (deterministic existence step toward `#5349`; uniform seed sampling and
  failed-seed rejection follow in the probabilistic rehashing model).
* `TreeSchedule.wellFormedPadded_buildTreeFromSeeds`: `WellFormedPadded` for `buildTreeFromSeeds`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.SubconstantRedundancy

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Finset
open scoped TreeSchedule TreeSchedule.SeedAssignment

namespace TreeSchedule

variable (P : TreeSchedule)

/-! ## Section 1: Good-seed existence on subtrees (`exists_goodSubtreeSeeds`) -/

/-- Update `base : P.SeedAssignment` only at level `L` on nodes satisfying `InSubtree ℓ₀ u₀ L v`. -/
private def updateSeedsAtLevel {P : TreeSchedule} (base : P.SeedAssignment) (ℓ₀ : ℕ)
    (u₀ : Fin (P.numNodes ℓ₀)) (L : ℕ) (hL : L ≤ P.depth)
    (f : ∀ v : Fin (P.numNodes L), P.InSubtree ℓ₀ u₀ L v → P.NodeSeed L) : P.SeedAssignment where
  seed j hj v :=
    if h_eq : j = L then
      Eq.ndrec
        (motive := fun m => Fin (P.numNodes m) → P.NodeSeed m)
        (fun v' => if hsub : P.InSubtree ℓ₀ u₀ L v' then f v' hsub else base.seed L hL v')
        h_eq.symm v
    else base.seed j hj v

private theorem updateSeedsAtLevel_ne {P : TreeSchedule} (base : P.SeedAssignment) (ℓ₀ : ℕ)
    (u₀ : Fin (P.numNodes ℓ₀)) {L : ℕ} (hL : L ≤ P.depth)
    (f : ∀ v : Fin (P.numNodes L), P.InSubtree ℓ₀ u₀ L v → P.NodeSeed L)
    {j : ℕ} (hj : j ≤ P.depth) (v : Fin (P.numNodes j)) (hne : j ≠ L) :
    (updateSeedsAtLevel base ℓ₀ u₀ L hL f).seed j hj v = base.seed j hj v := by
  simp [updateSeedsAtLevel, hne]

private theorem updateSeedsAtLevel_outside {P : TreeSchedule} (base : P.SeedAssignment) (ℓ₀ : ℕ)
    (u₀ : Fin (P.numNodes ℓ₀)) {L : ℕ} (hL : L ≤ P.depth)
    (f : ∀ v : Fin (P.numNodes L), P.InSubtree ℓ₀ u₀ L v → P.NodeSeed L)
    {j : ℕ} (hj : j ≤ P.depth) (v : Fin (P.numNodes j)) (hnot : ¬ P.InSubtree ℓ₀ u₀ j v) :
    (updateSeedsAtLevel base ℓ₀ u₀ L hL f).seed j hj v = base.seed j hj v := by
  by_cases h_eq : j = L
  · subst h_eq
    simp [updateSeedsAtLevel, hnot]
  · simp [updateSeedsAtLevel, h_eq]

private theorem updateSeedsAtLevel_self {P : TreeSchedule} (base : P.SeedAssignment) (ℓ₀ : ℕ)
    (u₀ : Fin (P.numNodes ℓ₀)) {L : ℕ} (hL : L ≤ P.depth)
    (f : ∀ v : Fin (P.numNodes L), P.InSubtree ℓ₀ u₀ L v → P.NodeSeed L)
    (v : Fin (P.numNodes L)) (hsub : P.InSubtree ℓ₀ u₀ L v) :
    (updateSeedsAtLevel base ℓ₀ u₀ L hL f).seed L hL v = f v hsub := by
  simp [updateSeedsAtLevel, hsub]

/-- **Subtree good-seed existence** on a single set `S` (deterministic existence step toward
`Algorithm 4` subtree reconstruction under `#5349`; uniform sampling and failed-seed rejection
follow in the probabilistic rehashing model): whenever `#S ∈ [nLow 0, nHigh 0]` and all strict
ancestors `j < ℓ₀` of `u₀` have good seeds in `base` on `S`, there exists `seeds'` agreeing with
`base` outside `InSubtree ℓ₀ u₀` whose every node in `InSubtree ℓ₀ u₀` satisfies `IsGoodNodeSeed`
on `S`. -/
theorem exists_goodSubtreeSeeds {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (base : P.SeedAssignment) {S : Finset (Fin P.paddedUniv)}
    (hcard0 : P.nLow 0 ≤ #S ∧ #S ≤ P.nHigh 0) {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth)
    (u₀ : Fin (P.numNodes ℓ₀))
    (hanc₀ : ∀ (j : ℕ) (hj : j < ℓ₀),
      P.IsGoodNodeSeed j (base.seed j (hj.le.trans hℓ₀) (P.ancestorAt hj.le u₀))
        (base.primSetAt S j (hj.le.trans hℓ₀) (P.ancestorAt hj.le u₀))) :
    ∃ seeds' : P.SeedAssignment,
      (∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
        ¬ P.InSubtree ℓ₀ u₀ j v → seeds'.seed j hj v = base.seed j hj v) ∧
      (∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
        P.InSubtree ℓ₀ u₀ j v →
          P.IsGoodNodeSeed j (seeds'.seed j hj v) (seeds'.primSetAt S j hj v)) := by
  have hstep : ∀ (t : ℕ) (ht : ℓ₀ + t ≤ P.depth + 1),
      ∃ s : P.SeedAssignment,
        (∀ j hj v, ¬ P.InSubtree ℓ₀ u₀ j v → s.seed j hj v = base.seed j hj v) ∧
        (∀ j hj v, P.InSubtree ℓ₀ u₀ j v → j < ℓ₀ + t →
          P.IsGoodNodeSeed j (s.seed j hj v) (s.primSetAt S j hj v)) := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨base, fun _ _ _ _ => rfl, fun _ _ _ ⟨_, _⟩ _ => by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨s_t, hout_t, hgood_t⟩ := ih (by omega)
      have ht1 : ℓ₀ + t ≤ P.depth := by omega
      have hex_L (v : Fin (P.numNodes (ℓ₀ + t))) (hv : P.InSubtree ℓ₀ u₀ (ℓ₀ + t) v) :
          ∃ g : P.NodeSeed (ℓ₀ + t),
            P.IsGoodNodeSeed (ℓ₀ + t) g (s_t.primSetAt S (ℓ₀ + t) ht1 v) :=
        let ⟨hlo, hhi⟩ := s_t.card_primSetAt_bounds_of_ancestorsGood hcard0 ht1 v
          (SeedAssignment.ancestorsGood_of_subtree_and_base ht1 hv
            (fun j hj w => hout_t j _ w fun ⟨hge, _⟩ => Nat.not_le_of_lt hj hge)
            (fun j hj w hw => hgood_t j _ w hw hj) hanc₀)
        P.exists_isGoodNodeSeed hcr ht1 _ hlo hhi
      refine ⟨updateSeedsAtLevel s_t ℓ₀ u₀ (ℓ₀ + t) ht1 fun v hv => Classical.choose (hex_L v hv),
        fun j hj v hnot =>
          (updateSeedsAtLevel_outside _ _ _ _ _ _ _ hnot).trans (hout_t j hj v hnot),
        fun j hj v hsub hjle => ?_⟩
      rw [SeedAssignment.primSetAt_congr_ancestors S hj v fun i hi =>
        updateSeedsAtLevel_ne s_t ℓ₀ u₀ ht1 _ (hi.le.trans hj) _ (by omega)]
      rcases eq_or_ne j (ℓ₀ + t) with rfl | hjL
      · rw [updateSeedsAtLevel_self (hsub := hsub)]
        exact Classical.choose_spec (hex_L v hsub)
      · rw [updateSeedsAtLevel_ne s_t ℓ₀ u₀ ht1 _ hj v hjL]
        exact hgood_t j hj v hsub (by omega)
  obtain ⟨s, hout, hgood⟩ := hstep (P.depth + 1 - ℓ₀) (by omega)
  exact ⟨s, hout, fun j hj v hsub => hgood j hj v hsub (by omega)⟩

/-- **Global good-seed existence** for any `S` with `#S ∈ [nLow 0, nHigh 0]`. -/
theorem exists_allGoodSeeds {P : TreeSchedule} (hcr : P.ConcentrationReady)
    {S : Finset (Fin P.paddedUniv)} (hcard0 : P.nLow 0 ≤ #S ∧ #S ≤ P.nHigh 0) :
    ∃ seeds : P.SeedAssignment, seeds.AllGoodSeeds S := by
  obtain ⟨seeds, _, hgood⟩ := exists_goodSubtreeSeeds hcr ⟨fun _ _ _ => default⟩ hcard0
    (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ fun _ hj => absurd hj (Nat.not_lt_zero _)
  exact ⟨seeds, hcard0, fun ℓ hℓ v => hgood ℓ hℓ v ⟨Nat.zero_le ℓ, Subsingleton.elim _ _⟩⟩

/-- **Post-update localized good-seed existence**: if `base.AllGoodSeeds S`, `S'` agrees with `S`
off `u₀`, `#S' ∈ [nLow 0, nHigh 0]`, and all strict ancestors `j < ℓ₀` of `u₀` remain good on `S'`,
then a replacement seed assignment `seeds'` exists agreeing with `base` outside `InSubtree ℓ₀ u₀`
and satisfying `seeds'.AllGoodSeeds S'`. -/
theorem exists_allGoodSeeds_localized {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (base : P.SeedAssignment) {S S' : Finset (Fin P.paddedUniv)}
    (hbase : base.AllGoodSeeds S) (hcard0' : P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0)
    {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) (u₀ : Fin (P.numNodes ℓ₀))
    (hdiff : ∀ x : Fin P.paddedUniv, (x ∈ S' ↔ x ∈ S) ∨ base.nodeAt ℓ₀ hℓ₀ x = u₀)
    (hbelow : ∀ (j : ℕ) (hj : j < ℓ₀),
      P.IsGoodNodeSeed j (base.seed j (hj.le.trans hℓ₀) (P.ancestorAt hj.le u₀))
        (base.primSetAt S' j (hj.le.trans hℓ₀) (P.ancestorAt hj.le u₀))) :
    ∃ seeds' : P.SeedAssignment,
      (∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
        ¬ P.InSubtree ℓ₀ u₀ j v → seeds'.seed j hj v = base.seed j hj v) ∧
      seeds'.AllGoodSeeds S' := by
  obtain ⟨seeds', hout, hsub_good⟩ := exists_goodSubtreeSeeds hcr base hcard0' hℓ₀ u₀ hbelow
  refine ⟨seeds', hout, hcard0', fun j hj w => ?_⟩
  by_cases hsub : P.InSubtree ℓ₀ u₀ j w
  · exact hsub_good j hj w hsub
  · rw [hout j hj w hsub, SeedAssignment.primSetAt_congr_ancestors S' hj w fun i hi =>
      hout i (hi.le.trans hj) _ (P.not_inSubtree_ancestor_of_not_inSubtree hi.le hsub)]
    by_cases hanc : ∃ hjlt : j < ℓ₀, w = P.ancestorAt hjlt.le u₀
    · obtain ⟨hjlt, rfl⟩ := hanc
      exact hbelow j hjlt
    · simpa only [SeedAssignment.primSetAt, base.activeAt_eq_of_off_subtree_diff hℓ₀ hdiff hj w
        hsub fun hjlt heq => hanc ⟨hjlt, heq⟩] using hbase.2 j hj w

/-! ## Section 2: Canonical bottom-up storage levels and `buildTreeFromSeeds` -/

private abbrev CanonicalStoreLvlInv {P : TreeSchedule} (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (m : ℕ) (lvl : Fin P.paddedUniv → ℕ) : Prop :=
  (∀ x, x ∉ S → lvl x = 0) ∧
  (∀ x ∈ S, lvl x = 0 ∨ (m ≤ lvl x ∧ lvl x ≤ P.depth)) ∧
  (m = 1 → ∀ x ∈ S, 1 ≤ lvl x ∧ lvl x ≤ P.depth) ∧
  (∀ j, m ≤ j → 2 ≤ j → (hlt : j < P.depth) → ∀ u : Fin (P.numNodes j),
    ((seeds.activeAt S j hlt.le u).filter fun x => lvl x = j).card = P.tableCap j) ∧
  (∀ u : Fin (P.numNodes P.depth),
    ((seeds.activeAt S P.depth le_rfl u).filter fun x => lvl x = P.depth).card =
      P.nLow P.depth) ∧
  (2 ≤ m → ∀ (hm : m ≤ P.depth) (u : Fin (P.numNodes m)),
    ((seeds.activeAt S m hm u).filter fun x => m ≤ lvl x).card = P.nLow m)

private theorem canonicalStoreLvlAux_zero {P : TreeSchedule} (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (hgood : seeds.AllGoodSeeds S) :
    let chosen : Fin (P.numNodes P.depth) → Finset (Fin P.paddedUniv) := fun u =>
      takeFinset (seeds.activeAt S P.depth le_rfl u) (P.nLow P.depth)
        (seeds.load_bounds_of_allGoodSeeds hgood le_rfl u).1
    CanonicalStoreLvlInv seeds S P.depth fun x =>
      if x ∈ S ∧ x ∈ chosen (seeds.nodeAt P.depth le_rfl x) then P.depth else 0 := by
  intro chosen
  let lvl : Fin P.paddedUniv → ℕ := fun x =>
    if x ∈ S ∧ x ∈ chosen (seeds.nodeAt P.depth le_rfl x) then P.depth else 0
  have hleaf (u : Fin (P.numNodes P.depth)) :
      ((seeds.activeAt S P.depth le_rfl u).filter fun x => lvl x = P.depth) = chosen u :=
    Finset.ext fun x => by grind
  refine ⟨fun x hx => ite_eq_right fun h => hx h.1, fun x _ => by grind,
    fun _ => by grind, fun _ _ _ _ => by omega, fun u => (congrArg card (hleaf u)).trans
      (card_takeFinset ..), fun _ _ u => by
      rw [filter_congr (p := fun x => P.depth ≤ lvl x) (q := fun x => lvl x = P.depth)
        fun x _ => by grind, hleaf u, card_takeFinset]⟩

private theorem canonicalStoreLvlAux_succ_one {P : TreeSchedule} (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) {m : ℕ} (hm : m = 1) {lvl_next : Fin P.paddedUniv → ℕ}
    (hnext : CanonicalStoreLvlInv seeds S (m + 1) lvl_next) (hml : m ≤ P.depth) :
    CanonicalStoreLvlInv seeds S m fun x =>
      if lvl_next x ≠ 0 then lvl_next x else if x ∈ S then 1 else 0 := by
  subst hm
  obtain ⟨hout_n, hb_n, _, hinner_n, hleaf_n, _⟩ := hnext
  let lvl : Fin P.paddedUniv → ℕ := fun x =>
    if lvl_next x ≠ 0 then lvl_next x else if x ∈ S then 1 else 0
  have hgt1 (x) (j : ℕ) (hj2 : 2 ≤ j) : lvl x = j ↔ lvl_next x = j := by grind
  have hb1 (x) (hx : x ∈ S) : 1 ≤ lvl x ∧ lvl x ≤ P.depth := by grind [hb_n x hx]
  refine ⟨fun x hx => by grind [hout_n x hx], fun x hx => Or.inr (hb1 x hx), fun _ => hb1,
    fun j _ hj2 hlt u => (congrArg card (filter_congr fun x _ => hgt1 x j hj2)).trans
      (hinner_n j hj2 hj2 hlt u),
    fun u => (congrArg card (filter_congr fun x _ => hgt1 x P.depth P.two_le_depth)).trans
      (hleaf_n u), fun _ => by omega⟩

private theorem canonicalStoreLvlAux_children_card {P : TreeSchedule} {seeds : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {m : ℕ} (hm1 : 1 ≤ m) (hmlt : m < P.depth)
    {lvl_next : Fin P.paddedUniv → ℕ}
    (hnext : CanonicalStoreLvlInv seeds S (m + 1) lvl_next) (u : Fin (P.numNodes m)) :
    ((seeds.activeAt S m hmlt.le u).filter fun x => m + 1 ≤ lvl_next x).card =
      P.branchFactor m * P.nLow (m + 1) := by
  rw [TreeState.activeAt_filter_card_eq_sum_children seeds S hmlt u]
  simp only [hnext.2.2.2.2.2 (by omega) hmlt, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    branchFactor]

private theorem canonicalStoreLvlAux_rem_ge {P : TreeSchedule} (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (hgood : seeds.AllGoodSeeds S)
    {m : ℕ} (hm2 : 2 ≤ m) (hmlt : m < P.depth) {lvl_next : Fin P.paddedUniv → ℕ}
    (hnext : CanonicalStoreLvlInv seeds S (m + 1) lvl_next) (u : Fin (P.numNodes m)) :
    P.tableCap m ≤ ((seeds.activeAt S m hmlt.le u).filter fun x => lvl_next x = 0).card := by
  have hpart := card_filter_add_card_filter_not (s := seeds.activeAt S m hmlt.le u)
    (p := fun x => lvl_next x = 0)
  rw [filter_congr (p := fun x => ¬ lvl_next x = 0) (q := fun x => m + 1 ≤ lvl_next x) fun x hx =>
        by rcases hnext.2.1 x (SeedAssignment.mem_activeAt_iff.mp hx).1 with h0 | ⟨hge, _⟩ <;>
          omega,
    canonicalStoreLvlAux_children_card (by omega) hmlt hnext u] at hpart
  have := (seeds.load_bounds_of_allGoodSeeds hgood hmlt.le u).1
  have := P.tableCap_add_branchFactor_mul_nLow_succ hm2 hmlt
  omega

private theorem canonicalStoreLvlAux_succ_ge_two {P : TreeSchedule} (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (hgood : seeds.AllGoodSeeds S)
    {m : ℕ} (hm2 : 2 ≤ m) (hmlt : m < P.depth) {lvl_next : Fin P.paddedUniv → ℕ}
    (hnext : CanonicalStoreLvlInv seeds S (m + 1) lvl_next) :
    let chosen : Fin (P.numNodes m) → Finset (Fin P.paddedUniv) := fun u =>
      takeFinset ((seeds.activeAt S m hmlt.le u).filter fun x => lvl_next x = 0) (P.tableCap m)
        (canonicalStoreLvlAux_rem_ge seeds S hgood hm2 hmlt hnext u)
    CanonicalStoreLvlInv seeds S m fun x =>
      if lvl_next x ≠ 0 then lvl_next x
      else if x ∈ S ∧ x ∈ chosen (seeds.nodeAt m hmlt.le x) then m else 0 := by
  intro chosen
  have ⟨hout_n, hb_n, _, hinner_n, hleaf_n, _⟩ := hnext
  let lvl : Fin P.paddedUniv → ℕ := fun x =>
    if lvl_next x ≠ 0 then lvl_next x
    else if x ∈ S ∧ x ∈ chosen (seeds.nodeAt m hmlt.le x) then m else 0
  have hgt_m (x) (j : ℕ) (hgt : m < j) : lvl x = j ↔ lvl_next x = j := by grind
  have heq_m (u : Fin (P.numNodes m)) :
      ((seeds.activeAt S m hmlt.le u).filter fun x => lvl x = m) = chosen u :=
    Finset.ext fun x => by grind [hb_n x]
  refine ⟨fun x hx => by grind [hout_n x hx], fun x hx => by grind [hb_n x hx],
    fun _ => by omega, fun j hmj hj2 hlt u => by
      rcases eq_or_ne j m with rfl | hjm
      · rw [heq_m u, card_takeFinset]
      · exact (congrArg card (filter_congr fun x _ => hgt_m x j (by omega))).trans
          (hinner_n j (by omega) hj2 hlt u),
    fun u => (congrArg card (filter_congr fun x _ => hgt_m x P.depth (by omega))).trans
      (hleaf_n u), fun _ hm' u => ?_⟩
  have hsplit : ((seeds.activeAt S m hm' u).filter fun x => m ≤ lvl x) =
      chosen u ∪ ((seeds.activeAt S m hmlt.le u).filter fun x => m + 1 ≤ lvl_next x) :=
    Finset.ext fun x => by grind [hb_n x, heq_m u]
  rw [hsplit, card_union_of_disjoint (Finset.disjoint_left.mpr fun x hch hflt => by grind),
    card_takeFinset, canonicalStoreLvlAux_children_card (by omega) hmlt hnext u,
    P.tableCap_add_branchFactor_mul_nLow_succ hm2 hmlt]

/-- Bottom-up canonical storage-level construction for `(seeds, S, hgood)`. -/
private noncomputable def canonicalStoreLvlAux {P : TreeSchedule} (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (hgood : seeds.AllGoodSeeds S) :
    ∀ (k m : ℕ), m + k = P.depth → 1 ≤ m → m ≤ P.depth →
      { lvl : Fin P.paddedUniv → ℕ // CanonicalStoreLvlInv seeds S m lvl }
  | 0, m, hsum, _, _ =>
    let hm : m = P.depth := by omega
    hm ▸
      let chosen : Fin (P.numNodes P.depth) → Finset (Fin P.paddedUniv) := fun u =>
        takeFinset (seeds.activeAt S P.depth le_rfl u) (P.nLow P.depth)
          (seeds.load_bounds_of_allGoodSeeds hgood le_rfl u).1
      ⟨fun x => if x ∈ S ∧ x ∈ chosen (seeds.nodeAt P.depth le_rfl x) then P.depth else 0,
        canonicalStoreLvlAux_zero seeds S hgood⟩
  | k + 1, m, hsum, h1m, hml =>
    have hmlt : m < P.depth := by omega
    let prev := canonicalStoreLvlAux seeds S hgood k (m + 1) (by omega) (by omega) hmlt
    if hm_eq1 : m = 1 then
      ⟨fun x => if prev.val x ≠ 0 then prev.val x else if x ∈ S then 1 else 0,
        canonicalStoreLvlAux_succ_one seeds S hm_eq1 prev.property hml⟩
    else
      have hm2 : 2 ≤ m := by omega
      let chosen : Fin (P.numNodes m) → Finset (Fin P.paddedUniv) := fun u =>
        takeFinset ((seeds.activeAt S m hmlt.le u).filter fun x => prev.val x = 0) (P.tableCap m)
          (canonicalStoreLvlAux_rem_ge seeds S hgood hm2 hmlt prev.property u)
      ⟨fun x => if prev.val x ≠ 0 then prev.val x
          else if x ∈ S ∧ x ∈ chosen (seeds.nodeAt m hmlt.le x) then m else 0,
        canonicalStoreLvlAux_succ_ge_two seeds S hgood hm2 hmlt prev.property⟩

/-- Canonical bottom-up storage-level function `Fin P.paddedUniv → ℕ` for `(seeds, S, hgood)`. -/
noncomputable def canonicalStoreLvl {P : TreeSchedule} (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (hgood : seeds.AllGoodSeeds S) : Fin P.paddedUniv → ℕ :=
  (canonicalStoreLvlAux seeds S hgood (P.depth - 1) 1 (by have := P.two_le_depth; omega)
    le_rfl (Nat.one_le_of_lt P.two_le_depth)).val

theorem validStoreLvl_canonicalStoreLvl {P : TreeSchedule} (seeds : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (hgood : seeds.AllGoodSeeds S) :
    ValidStoreLvl seeds S (canonicalStoreLvl seeds S hgood) := by
  let res := canonicalStoreLvlAux seeds S hgood (P.depth - 1) 1
    (by have := P.two_le_depth; omega) le_rfl (Nat.one_le_of_lt P.two_le_depth)
  exact
    { bounds := res.property.2.2.1 rfl
      outside := res.property.1
      inner_card := fun ℓ h2 hlt u => res.property.2.2.2.1 ℓ (by omega) h2 hlt u
      leaf_card := res.property.2.2.2.2.1 }

private noncomputable def nodePayloadOf {P : TreeSchedule} (d : P.PaddedDict)
    (seeds : P.SeedAssignment) (ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) (k : Fin (2 ^ P.idBits ℓ)) :
    Fin (P.quotUniv ℓ) × Fin P.valBound :=
  if h : ∃ x ∈ seeds.activeAt (P.paddedDom d) ℓ hℓ u, seeds.idAt ℓ h1 hℓ x = k then
    let x := Classical.choose h
    (seeds.quotAt ℓ h1 hℓ x, (d x).getD ⟨0, P.val_pos⟩)
  else
    (⟨0, P.quotUniv_pos ℓ⟩, ⟨0, P.val_pos⟩)

private theorem nodePayloadOf_eq {P : TreeSchedule} {d : P.PaddedDict}
    {seeds : P.SeedAssignment} (hgood : seeds.AllGoodSeeds (P.paddedDom d))
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    {x : Fin P.paddedUniv} {v : Fin P.valBound} (hdx : d x = some v)
    (hnx : seeds.nodeAt ℓ hℓ x = u) :
    nodePayloadOf d seeds ℓ h1 hℓ u (seeds.idAt ℓ h1 hℓ x) =
      (seeds.quotAt ℓ h1 hℓ x, v) := by
  have hx_act : x ∈ seeds.activeAt (P.paddedDom d) ℓ hℓ u :=
    SeedAssignment.mem_activeAt_iff.mpr ⟨by simp [hdx], hnx⟩
  have h : ∃ y ∈ seeds.activeAt (P.paddedDom d) ℓ hℓ u,
      seeds.idAt ℓ h1 hℓ y = seeds.idAt ℓ h1 hℓ x := ⟨x, hx_act, rfl⟩
  simp only [nodePayloadOf, dite_eq_left h,
    seeds.injOn_idAt_activeAt hgood h1 hℓ u (Classical.choose_spec h).1 hx_act
      (Classical.choose_spec h).2, hdx, Option.getD_some]

private noncomputable def waitPrevIdOf {P : TreeSchedule} (S : Finset (Fin P.paddedUniv))
    (seeds : P.SeedAssignment) (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (u : Fin (P.numNodes ℓ)) (k : Fin (2 ^ P.idBits ℓ)) : Fin (2 ^ P.idBits (ℓ - 1)) :=
  if h : ∃ x ∈ seeds.activeAt S ℓ hℓ u, seeds.idAt ℓ (by omega) hℓ x = k then
    seeds.idAt (ℓ - 1) (by omega) (by omega) (Classical.choose h)
  else
    ⟨0, Nat.two_pow_pos _⟩

private theorem waitPrevIdOf_eq {P : TreeSchedule} {S : Finset (Fin P.paddedUniv)}
    {seeds : P.SeedAssignment} (hgood : seeds.AllGoodSeeds S)
    {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    {x : Fin P.paddedUniv} (hx : x ∈ seeds.activeAt S ℓ hℓ u) :
    waitPrevIdOf S seeds ℓ h2 hℓ u (seeds.idAt ℓ (by omega) hℓ x) =
      seeds.idAt (ℓ - 1) (by omega) (by omega) x := by
  have h : ∃ y ∈ seeds.activeAt S ℓ hℓ u,
      seeds.idAt ℓ (by omega) hℓ y = seeds.idAt ℓ (by omega) hℓ x := ⟨x, hx, rfl⟩
  dsimp only [waitPrevIdOf]
  rw [dite_eq_left h,
    seeds.injOn_idAt_activeAt hgood (by omega) hℓ u (Classical.choose_spec h).1 hx
      (Classical.choose_spec h).2]

/-- Construct a single `RootNode` from `(d, seeds, storeLvl)`. -/
noncomputable def buildRootOfStoreLvl {P : TreeSchedule} (d : P.PaddedDict)
    (seeds : P.SeedAssignment) (storeLvl : Fin P.paddedUniv → ℕ)
    (u₁ : Fin (P.numNodes 1)) : P.RootNode :=
  let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  { seed := seeds.seed 1 h1d u₁
    table := StorageTable.ofFinset
      (((seeds.activeAt (P.paddedDom d) 1 h1d u₁).filter fun x => storeLvl x = 1).image
        (seeds.idAt 1 le_rfl h1d))
      (P.quotUniv_pos 1) P.val_pos
      (nodePayloadOf d seeds 1 le_rfl h1d u₁) }

@[simp]
theorem seed_buildRootOfStoreLvl {P : TreeSchedule} (d : P.PaddedDict)
    (seeds : P.SeedAssignment) (storeLvl : Fin P.paddedUniv → ℕ)
    (u₁ : Fin (P.numNodes 1)) :
    (buildRootOfStoreLvl d seeds storeLvl u₁).seed =
      seeds.seed 1 (Nat.one_le_of_lt P.two_le_depth) u₁ := by
  rfl

@[simp]
theorem dom_buildRootOfStoreLvl {P : TreeSchedule} (d : P.PaddedDict)
    (seeds : P.SeedAssignment) (hgood : seeds.AllGoodSeeds (P.paddedDom d))
    {storeLvl : Fin P.paddedUniv → ℕ} (hvsl : ValidStoreLvl seeds (P.paddedDom d) storeLvl)
    (u₁ : Fin (P.numNodes 1)) :
    (buildRootOfStoreLvl d seeds storeLvl u₁).table.tableMeta.dom =
      ((seeds.activeAt (P.paddedDom d) 1 (Nat.one_le_of_lt P.two_le_depth) u₁).filter
        fun x => storeLvl x = 1).image
        (seeds.idAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth)) := by
  dsimp only [buildRootOfStoreLvl]
  exact StorageTable.dom_ofFinset _ (hvsl.root_card_le hgood u₁) _ _ _

theorem query_buildRootOfStoreLvl {P : TreeSchedule} {d : P.PaddedDict}
    {seeds : P.SeedAssignment} (hgood : seeds.AllGoodSeeds (P.paddedDom d))
    {storeLvl : Fin P.paddedUniv → ℕ} (hvsl : ValidStoreLvl seeds (P.paddedDom d) storeLvl)
    (u₁ : Fin (P.numNodes 1)) {x : Fin P.paddedUniv} {v : Fin P.valBound}
    (hdx : d x = some v)
    (hnx : seeds.nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) x = u₁) (hsl : storeLvl x = 1) :
    (buildRootOfStoreLvl d seeds storeLvl u₁).table.query
      (seeds.idAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x) =
      some (seeds.quotAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x, v) := by
  dsimp only [buildRootOfStoreLvl]
  rw [StorageTable.query_ofFinset _ (hvsl.root_card_le hgood u₁),
    ite_eq_left (mem_image_of_mem _ (mem_filter.mpr
      ⟨SeedAssignment.mem_activeAt_iff.mpr ⟨by simp [hdx], hnx⟩, hsl⟩)),
    nodePayloadOf_eq hgood le_rfl (Nat.one_le_of_lt P.two_le_depth) u₁ hdx hnx]

private noncomputable def buildWaitOfStoreLvl {P : TreeSchedule} (S : Finset (Fin P.paddedUniv))
    (seeds : P.SeedAssignment) (hgood : seeds.AllGoodSeeds S)
    {storeLvl : Fin P.paddedUniv → ℕ} (hvsl : ValidStoreLvl seeds S storeLvl)
    (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    WaitingList (P.idBits ℓ) (P.idBits (ℓ - 1)) (P.waitCap ℓ) :=
  WaitingList.ofFinset
    (((seeds.activeAt S ℓ hℓ u).filter fun x => storeLvl x < ℓ).image
      (seeds.idAt ℓ (by omega) hℓ))
    (hvsl.wait_card_le hgood h2 hℓ u)
    (waitPrevIdOf S seeds ℓ h2 hℓ u)

/-- Construct a single `InnerNode ℓ` from `(d, seeds, hgood, storeLvl)`. -/
noncomputable def buildInnerOfStoreLvl {P : TreeSchedule} (d : P.PaddedDict)
    (seeds : P.SeedAssignment) (hgood : seeds.AllGoodSeeds (P.paddedDom d))
    {storeLvl : Fin P.paddedUniv → ℕ} (hvsl : ValidStoreLvl seeds (P.paddedDom d) storeLvl)
    (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (u : Fin (P.numNodes ℓ)) : P.InnerNode ℓ :=
  let S_id := ((seeds.activeAt (P.paddedDom d) ℓ hlt.le u).filter fun x => storeLvl x = ℓ).image
    (seeds.idAt ℓ (by omega) hlt.le)
  { seed := seeds.seed ℓ hlt.le u
    wait := buildWaitOfStoreLvl (P.paddedDom d) seeds hgood hvsl ℓ h2 hlt.le u
    table := StorageTable.ofFinset S_id (P.quotUniv_pos ℓ) P.val_pos
      (nodePayloadOf d seeds ℓ (by omega) hlt.le u) }

@[simp]
theorem seed_buildInnerOfStoreLvl {P : TreeSchedule} (d : P.PaddedDict)
    (seeds : P.SeedAssignment) (hgood : seeds.AllGoodSeeds (P.paddedDom d))
    {storeLvl : Fin P.paddedUniv → ℕ} (hvsl : ValidStoreLvl seeds (P.paddedDom d) storeLvl)
    (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (u : Fin (P.numNodes ℓ)) :
    (buildInnerOfStoreLvl d seeds hgood hvsl ℓ h2 hlt u).seed = seeds.seed ℓ hlt.le u := by
  rfl

@[simp]
theorem dom_buildInnerOfStoreLvl {P : TreeSchedule} (d : P.PaddedDict)
    (seeds : P.SeedAssignment) (hgood : seeds.AllGoodSeeds (P.paddedDom d))
    {storeLvl : Fin P.paddedUniv → ℕ} (hvsl : ValidStoreLvl seeds (P.paddedDom d) storeLvl)
    (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (u : Fin (P.numNodes ℓ)) :
    (buildInnerOfStoreLvl d seeds hgood hvsl ℓ h2 hlt u).table.tableMeta.dom =
      ((seeds.activeAt (P.paddedDom d) ℓ hlt.le u).filter fun x => storeLvl x = ℓ).image
        (seeds.idAt ℓ (by omega) hlt.le) := by
  dsimp only [buildInnerOfStoreLvl]
  exact StorageTable.dom_ofFinset _ (card_image_le.trans_eq (hvsl.inner_card ℓ h2 hlt u)) _ _ _

theorem card_dom_buildInnerOfStoreLvl {P : TreeSchedule} (d : P.PaddedDict)
    (seeds : P.SeedAssignment) (hgood : seeds.AllGoodSeeds (P.paddedDom d))
    {storeLvl : Fin P.paddedUniv → ℕ} (hvsl : ValidStoreLvl seeds (P.paddedDom d) storeLvl)
    (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (u : Fin (P.numNodes ℓ)) :
    (buildInnerOfStoreLvl d seeds hgood hvsl ℓ h2 hlt u).table.tableMeta.dom.card =
      P.tableCap ℓ := by
  rw [dom_buildInnerOfStoreLvl, card_image_of_injOn
    ((seeds.injOn_idAt_activeAt hgood (by omega) hlt.le u).mono (filter_subset _ _)),
    hvsl.inner_card ℓ h2 hlt u]

theorem query_buildInnerOfStoreLvl {P : TreeSchedule} {d : P.PaddedDict}
    {seeds : P.SeedAssignment} (hgood : seeds.AllGoodSeeds (P.paddedDom d))
    {storeLvl : Fin P.paddedUniv → ℕ} (hvsl : ValidStoreLvl seeds (P.paddedDom d) storeLvl)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (u : Fin (P.numNodes ℓ))
    {x : Fin P.paddedUniv} {v : Fin P.valBound} (hdx : d x = some v)
    (hnx : seeds.nodeAt ℓ hlt.le x = u) (hsl : storeLvl x = ℓ) :
    (buildInnerOfStoreLvl d seeds hgood hvsl ℓ h2 hlt u).table.query
      (seeds.idAt ℓ h1 hlt.le x) =
      some (seeds.quotAt ℓ h1 hlt.le x, v) := by
  dsimp only [buildInnerOfStoreLvl]
  rw [StorageTable.query_ofFinset _ (card_image_le.trans_eq (hvsl.inner_card ℓ h2 hlt u)),
    ite_eq_left (mem_image_of_mem _ (mem_filter.mpr
      ⟨SeedAssignment.mem_activeAt_iff.mpr ⟨by simp [hdx], hnx⟩, hsl⟩)),
    nodePayloadOf_eq hgood h1 hlt.le u hdx hnx]

@[simp]
theorem wait_dom_buildInnerOfStoreLvl {P : TreeSchedule} (d : P.PaddedDict)
    (seeds : P.SeedAssignment) (hgood : seeds.AllGoodSeeds (P.paddedDom d))
    {storeLvl : Fin P.paddedUniv → ℕ} (hvsl : ValidStoreLvl seeds (P.paddedDom d) storeLvl)
    (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (u : Fin (P.numNodes ℓ)) :
    (buildInnerOfStoreLvl d seeds hgood hvsl ℓ h2 hlt u).wait.dom =
      ((seeds.activeAt (P.paddedDom d) ℓ hlt.le u).filter fun x => storeLvl x < ℓ).image
        (seeds.idAt ℓ (by omega) hlt.le) :=
  WaitingList.dom_ofFinset ..

theorem wait_lookup_buildInnerOfStoreLvl {P : TreeSchedule} {d : P.PaddedDict}
    {seeds : P.SeedAssignment} (hgood : seeds.AllGoodSeeds (P.paddedDom d))
    {storeLvl : Fin P.paddedUniv → ℕ} (hvsl : ValidStoreLvl seeds (P.paddedDom d) storeLvl)
    {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (u : Fin (P.numNodes ℓ))
    {x : Fin P.paddedUniv} (hx : x ∈ seeds.activeAt (P.paddedDom d) ℓ hlt.le u)
    (hsl : storeLvl x < ℓ) :
    (buildInnerOfStoreLvl d seeds hgood hvsl ℓ h2 hlt u).wait.lookup
      (seeds.idAt ℓ (by omega) hlt.le x) =
      some (seeds.idAt (ℓ - 1) (by omega) (by omega) x) := by
  dsimp only [buildInnerOfStoreLvl, buildWaitOfStoreLvl]
  rw [WaitingList.lookup_ofFinset,
    ite_eq_left (mem_image_of_mem _ (mem_filter.mpr ⟨hx, hsl⟩)),
    waitPrevIdOf_eq hgood h2 hlt.le u hx]

private noncomputable def buildLeafOfStoreLvl {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (d : P.PaddedDict) (seeds : P.SeedAssignment) (hgood : seeds.AllGoodSeeds (P.paddedDom d))
    {storeLvl : Fin P.paddedUniv → ℕ} (hvsl : ValidStoreLvl seeds (P.paddedDom d) storeLvl)
    (u : Fin (P.numNodes P.depth)) : P.LeafNode :=
  let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  let S_id := ((seeds.activeAt (P.paddedDom d) P.depth le_rfl u).filter
    fun x => storeLvl x = P.depth).image (seeds.idAt P.depth h1d le_rfl)
  have hcard : S_id.card = P.nLow P.depth := by
    rw [card_image_of_injOn ((seeds.injOn_idAt_activeAt hgood h1d le_rfl u).mono
      (filter_subset _ _)), hvsl.leaf_card u]
  LeafNode.ofFinset scheme (seeds.seed P.depth le_rfl u)
    (buildWaitOfStoreLvl (P.paddedDom d) seeds hgood hvsl P.depth P.two_le_depth le_rfl u)
    S_id hcard (nodePayloadOf d seeds P.depth h1d le_rfl u)

/-- Build a full `TreeState` from any `d : P.PaddedDict`, `sentCount : ℕ`, and `seeds` satisfying
`seeds.AllGoodSeeds (P.paddedDom d)`. -/
noncomputable def buildTreeFromSeeds
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (d : P.PaddedDict) (sentCount : ℕ) (seeds : P.SeedAssignment)
    (hgood : seeds.AllGoodSeeds (P.paddedDom d)) : P.TreeState :=
  let storeLvl := canonicalStoreLvl seeds (P.paddedDom d) hgood
  let hvsl := validStoreLvl_canonicalStoreLvl seeds (P.paddedDom d) hgood
  { topSeed := seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩
    roots := buildRootOfStoreLvl d seeds storeLvl
    inner := fun ℓ h2 hlt u => buildInnerOfStoreLvl d seeds hgood hvsl ℓ h2 hlt u
    leaves := buildLeafOfStoreLvl scheme d seeds hgood hvsl
    sentCount := sentCount }

@[simp]
theorem seeds_buildTreeFromSeeds {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (d : P.PaddedDict) (sentCount : ℕ) (seeds : P.SeedAssignment)
    (hgood : seeds.AllGoodSeeds (P.paddedDom d)) :
    (P.buildTreeFromSeeds scheme d sentCount seeds hgood).seeds = seeds := by
  ext ℓ hℓ u
  rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ (2 ≤ ℓ ∧ ℓ < P.depth) ∨ ℓ = P.depth) with
    rfl | rfl | ⟨h2, hlt⟩ | rfl
  · exact (TreeState.seeds_zero ..).trans
      (congrArg (seeds.seed 0 (Nat.zero_le _)) (Subsingleton.elim ⟨0, P.numNodes_pos 0⟩ u))
  · simp [buildTreeFromSeeds]
  · simp [TreeState.seeds_inner _ h2 hlt hℓ, buildTreeFromSeeds]
  · simp [buildTreeFromSeeds, buildLeafOfStoreLvl]

@[simp]
theorem sentCount_buildTreeFromSeeds {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (d : P.PaddedDict) (sentCount : ℕ) (seeds : P.SeedAssignment)
    (hgood : seeds.AllGoodSeeds (P.paddedDom d)) :
    (P.buildTreeFromSeeds scheme d sentCount seeds hgood).sentCount = sentCount := by
  rfl

/-- **`buildTreeFromSeeds` establishes `WellFormedPadded`**. -/
theorem wellFormedPadded_buildTreeFromSeeds {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (d : P.PaddedDict) (sentCount : ℕ) (seeds : P.SeedAssignment)
    (hgood : seeds.AllGoodSeeds (P.paddedDom d)) :
    (P.buildTreeFromSeeds scheme d sentCount seeds hgood).WellFormedPadded scheme d
      (canonicalStoreLvl seeds (P.paddedDom d) hgood) := by
  set st := P.buildTreeFromSeeds scheme d sentCount seeds hgood
  have hvsl := validStoreLvl_canonicalStoreLvl seeds (P.paddedDom d) hgood
  have hseeds : st.seeds = seeds := P.seeds_buildTreeFromSeeds scheme d sentCount seeds hgood
  refine
    { goodSeeds := by simpa [hseeds] using hgood
      storeLvl_bounds := hvsl.bounds, storeLvl_outside := hvsl.outside
      dom_eq := fun ℓ h1 hℓ u => by
        rw [hseeds]
        rcases (by omega : ℓ = 1 ∨ (2 ≤ ℓ ∧ ℓ < P.depth) ∨ ℓ = P.depth) with rfl | ⟨h2, hlt⟩ | rfl
        · simp [st, buildTreeFromSeeds, dom_buildRootOfStoreLvl d seeds hgood hvsl u]
        · simp [st, TreeState.nodeDom_inner _ h1 h2 hlt hℓ, buildTreeFromSeeds]
        · simp [st, buildTreeFromSeeds, buildLeafOfStoreLvl]
      query_eq_of_storeLvl := fun ℓ h1 hℓ u x v hdx hnx hslx => by
        rw [hseeds] at hnx ⊢
        rcases (by omega : ℓ = 1 ∨ (2 ≤ ℓ ∧ ℓ < P.depth) ∨ ℓ = P.depth) with rfl | ⟨h2, hlt⟩ | rfl
        · exact (TreeState.nodeQuery_one ..).trans
            (query_buildRootOfStoreLvl hgood hvsl u hdx hnx hslx)
        · exact (TreeState.nodeQuery_inner scheme st h1 h2 hlt hℓ u _).trans
            (query_buildInnerOfStoreLvl hgood hvsl h1 h2 hlt u hdx hnx hslx)
        · simp only [TreeState.nodeQuery_depth, st, buildTreeFromSeeds, buildLeafOfStoreLvl,
            LeafNode.query_ofFinset, nodePayloadOf_eq hgood h1 le_rfl u hdx hnx]
          exact ite_eq_left (mem_image_of_mem _ (mem_filter.mpr
            ⟨SeedAssignment.mem_activeAt_iff.mpr ⟨by simp [hdx], hnx⟩, hslx⟩))
      inner_full := fun ℓ h2 hlt u => card_dom_buildInnerOfStoreLvl d seeds hgood hvsl ℓ h2 hlt u
      wait_dom_eq := fun ℓ h2 hℓ u => by
        rw [hseeds]
        rcases lt_or_eq_of_le hℓ with hlt | rfl
        · simp [st, TreeState.nodeWait_inner _ h2 hlt hℓ, buildTreeFromSeeds]
        · simp [st, buildTreeFromSeeds, buildLeafOfStoreLvl, buildWaitOfStoreLvl]
      wait_lookup_eq := fun ℓ h2 hℓ u x hx hslx => by
        rw [hseeds] at hx ⊢
        rcases lt_or_eq_of_le hℓ with hlt | rfl
        · exact (TreeState.nodeWait_inner st h2 hlt hℓ u ▸
            wait_lookup_buildInnerOfStoreLvl hgood hvsl h2 hlt u hx hslx)
        · simp only [TreeState.nodeWait_depth, st, buildTreeFromSeeds, buildLeafOfStoreLvl,
            buildWaitOfStoreLvl, LeafNode.wait_ofFinset, WaitingList.lookup_ofFinset,
            waitPrevIdOf_eq hgood P.two_le_depth le_rfl u hx]
          exact ite_eq_left (mem_image_of_mem _ (mem_filter.mpr ⟨hx, hslx⟩)) }

end TreeSchedule

end Cslib.DataStructure.Dictionary.SubconstantRedundancy
