/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotIntervalBundling
import CslibFrontier.DataStructure.SplayTree.Geometry.UniformGridCounting
import CslibFrontier.Foundations.Data.Finset.InteriorCharge
import CslibFrontier.Foundations.Data.Finset.OffDiag
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting pairs in a coarsening's bundles

A bundle pair is ordered by its child source band. Interior pairs in each parent-vertex and
source-band class charge to fine-grid contacts, while the two extremes of each class account for
the remaining pairs. Summing bundle sizes yields a coarse parent family controlling the child
family size up to the fine contact budget and boundary pairs.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.exists_coarseParentFamily_card_bound`: existence of an
  admissible coarse parent subfamily controlling the child family size.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib

/-! ### Parent bundling across source vertices -/

private structure ParentBundling {n : ℕ} (X : List (Fin n)) (D d : ℕ)
    (G : History n) (E : Finset (Point n)) where
  atVertex : ∀ v, IntervalBundling (E.filter fun p => sourceVertex X (D * d) G p = v)
    (extendedRepresentativeLeft X (D * d)) extendedRepresentativeRight
  retained : ∀ v, IsCoarseRightwardFamily X (D * d) G (atVertex v).representatives
  source_inj : ∀ v c, Set.InjOn (sourceBand G D) ((atVertex v).bundle c)

namespace ParentBundling

variable {n : ℕ} {X : List (Fin n)} {D d : ℕ} {G : History n} {E : Finset (Point n)}

private def assigned (B : ParentBundling X D d G E) (p : Point n) : Point n :=
  (B.atVertex (sourceVertex X (D * d) G p)).assign p

private def representatives (B : ParentBundling X D d G E) : Finset (Point n) :=
  E.image B.assigned

private theorem assigned_mem_atVertex (B : ParentBundling X D d G E)
    {v : ℕ × ℕ} {p : Point n} (hp : p ∈ E) (hv : sourceVertex X (D * d) G p = v) :
    B.assigned p ∈ (B.atVertex v).representatives := by
  subst hv
  exact (B.atVertex _).assign_mem p (Finset.mem_filter.mpr ⟨hp, rfl⟩)

private theorem assigned_vertex (B : ParentBundling X D d G E) {p : Point n} (hp : p ∈ E) :
    sourceVertex X (D * d) G (B.assigned p) = sourceVertex X (D * d) G p :=
  (Finset.mem_filter.mp ((B.atVertex _).representatives_subset
    (B.assigned_mem_atVertex hp rfl))).2

private theorem representative_atVertex (B : ParentBundling X D d G E)
    {c : Point n} (hc : c ∈ B.representatives) :
    c ∈ (B.atVertex (sourceVertex X (D * d) G c)).representatives := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
  rw [B.assigned_vertex hp]
  exact B.assigned_mem_atVertex hp rfl

private theorem admissible (B : ParentBundling X D d G E) :
    IsCoarseRightwardFamily X (D * d) G B.representatives where
  width_pos := (B.retained (0, 0)).width_pos
  subset_strictlyVisible := fun _ hp =>
    (B.retained _).subset_strictlyVisible (B.representative_atVertex hp)
  rightward := fun p hp => (B.retained _).rightward p (B.representative_atVertex hp)
  source_empty := fun p hp => (B.retained _).source_empty p (B.representative_atVertex hp)
  receipt_after := fun p hp => (B.retained _).receipt_after p (B.representative_atVertex hp)
  rays_disjoint := fun p hp q hq hne hv => (B.retained _).rays_disjoint p
    (B.representative_atVertex hp) q (hv ▸ B.representative_atVertex hq) hne hv
  key_band_inj := fun p hp q hq hv hb => (B.retained _).key_band_inj p
    (B.representative_atVertex hp) q (hv ▸ B.representative_atVertex hq) hv hb

private def members (B : ParentBundling X D d G E) (c : Point n) : Finset (Point n) :=
  E.filter fun p => B.assigned p = c

private theorem mem_local_bundle_at {B : ParentBundling X D d G E} {v : ℕ × ℕ}
    {x c : Point n} (hx : x ∈ E) (hxc : B.assigned x = c)
    (hcv : sourceVertex X (D * d) G c = v) :
    x ∈ (B.atVertex v).bundle c := by
  subst hcv
  have hv := (B.assigned_vertex hx).symm.trans (congrArg _ hxc)
  exact IntervalBundling.mem_bundle.mpr ⟨Finset.mem_filter.mpr ⟨hx, hv⟩,
    (congrArg (fun u => (B.atVertex u).assign x) hv).symm.trans hxc⟩

private theorem source_inj_members (B : ParentBundling X D d G E) (c : Point n) :
    Set.InjOn (sourceBand G D) (↑(B.members c) : Set (Point n)) := fun _ hp _ hq h =>
  B.source_inj _ c (mem_local_bundle_at (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2 rfl)
    (mem_local_bundle_at (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2 rfl) h

private def pairs (B : ParentBundling X D d G E) : Finset (Point n × Point n) :=
  (E ×ˢ E).filter fun pq => B.assigned pq.1 = B.assigned pq.2 ∧
    sourceBand G D pq.1 < sourceBand G D pq.2

private theorem mem_pairs {B : ParentBundling X D d G E} {pq : Point n × Point n} :
    pq ∈ B.pairs ↔ pq.1 ∈ E ∧ pq.2 ∈ E ∧ B.assigned pq.1 = B.assigned pq.2 ∧
      sourceBand G D pq.1 < sourceBand G D pq.2 := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, and_assoc]

private theorem same_parent_vertex (B : ParentBundling X D d G E) {pq : Point n × Point n}
    (hpq : pq ∈ B.pairs) :
    sourceVertex X (D * d) G pq.1 = sourceVertex X (D * d) G pq.2 := by
  obtain ⟨hp, hq, heq, _⟩ := mem_pairs.mp hpq
  exact (B.assigned_vertex hp).symm.trans ((congrArg _ heq).trans (B.assigned_vertex hq))

private theorem mul_card_le (B : ParentBundling X D d G E) (k : ℕ) :
    k * E.card ≤ k * k * B.representatives.card + 4 * B.pairs.card := by
  classical
  have hpairs : B.pairs.card = ∑ c ∈ B.representatives, (B.members c).card.choose 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Point n × Point n => B.assigned p.2)
      (t := B.representatives) fun p hp => Finset.mem_image.mpr ⟨p.2, (mem_pairs.mp hp).2.1, rfl⟩]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.card_offDiag_filter_lt (B.members c) (sourceBand G D) (B.source_inj_members c)]
    refine congrArg Finset.card (Finset.ext fun p => ?_)
    simp only [Finset.mem_filter, mem_pairs, Finset.mem_offDiag, members]
    grind
  have hpt (q : ℕ) : k * q ≤ k * k + 4 * q.choose 2 := by
    rcases le_or_gt q k with hq | hq
    · exact (Nat.mul_le_mul_left k hq).trans (Nat.le_add_right _ _)
    · rcases Nat.lt_or_ge q 2 with hq2 | hq2
      · obtain rfl : k = 0 := by omega
        simp
      · have hc := Nat.add_one_mul_choose_eq (q - 1) 1
        simp only [Nat.choose_one_right, Nat.sub_add_cancel (show 1 ≤ q by omega)] at hc
        change q * (q - 1) = q.choose 2 * 2 at hc
        have : k * q ≤ 2 * (q * (q - 1)) := by
          rw [Nat.mul_comm k q, ← Nat.mul_left_comm]
          exact Nat.mul_le_mul_left q (by omega)
        omega
  rw [← (Finset.card_eq_sum_card_image B.assigned E).symm, hpairs, Finset.mul_sum]
  refine (Finset.sum_le_sum fun c _ => hpt _).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, ← Finset.mul_sum, Nat.mul_comm]
  rfl

private def pairClass (X : List (Fin n)) (D d : ℕ) (G : History n)
    (pq : Point n × Point n) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (sourceVertex X (D * d) G pq.2, sourceBand G D pq.1 % d, sourceBand G D pq.2 % d)

private def pairRank (B : ParentBundling X D d G E) (pq : Point n × Point n) : ℤ :=
  extendedRepresentativeRight (B.assigned pq.2)

private theorem child_bands_eq_of_pairClass_eq (B : ParentBundling X D d G E)
    {a b : Point n × Point n} (ha : a ∈ B.pairs) (hb : b ∈ B.pairs)
    (h : pairClass X D d G a = pairClass X D d G b) :
    sourceBand G D a.1 = sourceBand G D b.1 ∧ sourceBand G D a.2 = sourceBand G D b.2 := by
  have hp : sourceBand G (D * d) a.1 = sourceBand G (D * d) b.1 :=
    congrArg Prod.fst ((B.same_parent_vertex ha).trans
      ((congrArg Prod.fst h).trans (B.same_parent_vertex hb).symm))
  have hq : sourceBand G (D * d) a.2 = sourceBand G (D * d) b.2 := congrArg (fun z => z.1.1) h
  rw [sourceBand_mul, sourceBand_mul] at hp hq
  exact ⟨Nat.ext_div_mod hp (congrArg (fun z => z.2.1) h),
    Nat.ext_div_mod hq (congrArg (fun z => z.2.2) h)⟩

private theorem pair_eq_of_child_bands_eq_assigned_eq (B : ParentBundling X D d G E)
    {a b : Point n × Point n} (ha : a ∈ B.pairs) (hb : b ∈ B.pairs)
    (h₁ : sourceBand G D a.1 = sourceBand G D b.1)
    (h₂ : sourceBand G D a.2 = sourceBand G D b.2)
    (hc : B.assigned a.2 = B.assigned b.2) : a = b := by
  obtain ⟨ha₁, ha₂, haeq, _⟩ := mem_pairs.mp ha
  obtain ⟨hb₁, hb₂, hbeq, _⟩ := mem_pairs.mp hb
  exact Prod.ext
    (B.source_inj_members _ (Finset.mem_filter.mpr ⟨ha₁, haeq⟩)
      (Finset.mem_filter.mpr ⟨hb₁, hbeq.trans hc.symm⟩) h₁)
    (B.source_inj_members _ (Finset.mem_filter.mpr ⟨ha₂, rfl⟩)
      (Finset.mem_filter.mpr ⟨hb₂, hc.symm⟩) h₂)

private def contactCharge (G : History n) (D : ℕ)
    (pq : Point n × Point n) (w : Point n) : Prop :=
  w.1 = pq.2.1 ∧ uniformTimeBand D w.2 = sourceBand G D pq.1

private theorem contactCharge_unique (B : ParentBundling X D d G E) [NeZero d]
    (hE : IsCoarseRightwardFamily X D G E) (hF : IsParentFilteredFamily X D d G E)
    {a b : Point n × Point n} (ha : a ∈ B.pairs) (hb : b ∈ B.pairs)
    {w : Point n} (hwa : contactCharge G D a w) (hwb : contactCharge G D b w) : a = b := by
  have hca : sourceBand G D a.1 = sourceBand G D b.1 := hwa.2.symm.trans hwb.2
  have hpar : sourceBand G (D * d) a.2 = sourceBand G (D * d) b.2 :=
    (congrArg Prod.fst (B.same_parent_vertex ha)).symm.trans
      ((by simpa only [sourceBand_mul] using congrArg (· / d) hca :
        sourceBand G (D * d) a.1 = sourceBand G (D * d) b.1).trans
        (congrArg Prod.fst (B.same_parent_vertex hb)))
  have hW := Nat.mul_pos hE.width_pos (NeZero.pos d)
  have hinfo {p : Point n} (hp : p ∈ E) : p ∈ G ∧
      colHeightBelow G p.1 p.2 ≤ uniformBandLast (D * d) (sourceBand G (D * d) p) ∧
      uniformBandLast (D * d) (sourceBand G (D * d) p) < p.2 := by
    obtain ⟨hpG, _, _, _, _, hpPos, _⟩ := mem_strictlyVisible.mp (hE.subset_strictlyVisible hp)
    exact ⟨hpG, ((uniformTimeBand_eq_iff hW hpPos).mp rfl).2,
      (uniformBandLast_lt_first (hF.receipt_after p hp)).trans_le
        ((uniformTimeBand_eq_iff hW (by omega)).mp rfl).1⟩
  obtain ⟨haG, hAs, hAp⟩ := hinfo (mem_pairs.mp ha).2.1
  obtain ⟨hbG, hBs, hBp⟩ := hinfo (mem_pairs.mp hb).2.1
  have hq := outgoing_point_eq_of_key_eq haG hbG hAs (hpar ▸ hBs) hAp (hpar ▸ hBp)
    (hwa.1.symm.trans hwb.1)
  exact B.pair_eq_of_child_bands_eq_assigned_eq ha hb hca
    (congrArg (sourceBand G D) hq) (congrArg B.assigned hq)

private theorem exists_contactCharge (B : ParentBundling X D d G E) [NeZero d]
    (hG : WeaklyVisible X G) (hE : IsCoarseRightwardFamily X D G E)
    (hF : IsParentFilteredFamily X D d G E)
    {p : Point n × Point n} (hp : p ∈ B.pairs)
    (hprev : ∃ a ∈ B.pairs,
      pairClass X D d G a = pairClass X D d G p ∧ B.pairRank a < B.pairRank p)
    (hnext : ∃ b ∈ B.pairs,
      pairClass X D d G b = pairClass X D d G p ∧ B.pairRank p < B.pairRank b) :
    ∃ w ∈ G, contactCharge G D p w := by
  obtain ⟨a, ha, haLab, haRank⟩ := hprev
  obtain ⟨b, hb, hbLab, hbRank⟩ := hnext
  obtain ⟨ha₁, ha₂, hae, _⟩ := mem_pairs.mp ha
  obtain ⟨hp₁, hp₂, hpe, hpl⟩ := mem_pairs.mp hp
  obtain ⟨hb₁, hb₂, hbe, _⟩ := mem_pairs.mp hb
  obtain ⟨has₁, _⟩ := B.child_bands_eq_of_pairClass_eq ha hp haLab
  obtain ⟨hbs₁, hbs₂⟩ := B.child_bands_eq_of_pairClass_eq hb hp hbLab
  let v := sourceVertex X (D * d) G p.2
  have htb {q : Point n} (hq : q ∈ E) {u : ℕ} (hu : sourceBand G D q = u) :=
    (uniformTimeBand_eq_iff hE.width_pos
      (strictlyVisible_strictRecord (hE.subset_strictlyVisible hq)).2.1).mp hu
  have hA := htb ha₁ has₁
  have hB := htb hb₁ hbs₁
  have hAparent : sourceVertex X (D * d) G a.1 = v :=
    (B.same_parent_vertex ha).trans (congrArg Prod.fst haLab)
  have hBparent : sourceVertex X (D * d) G b.1 = v :=
    (B.same_parent_vertex hb).trans (congrArg Prod.fst hbLab)
  have hnorig : NoOriginalInSlab X (uniformBandLast D (sourceBand G D p.1))
      (colHeightBelow G p.2.1 p.2.2) a.1.1 b.1.1 := fun q hq hlo hhi hkey => by
    have htime : uniformTimeBand (D * d) q.2 = sourceBand G (D * d) a.1 := le_antisymm
      ((uniformTimeBand_monotone (D * d) hhi :
          uniformTimeBand (D * d) q.2 ≤ sourceBand G (D * d) p.2).trans_eq
        (congrArg Prod.fst hAparent).symm)
      (uniformTimeBand_monotone (D * d) (hA.2.trans hlo.le))
    exact (sameEmptyGap_iff_no_occupied_between _ _ _ _).mp
      (sameEmptyGap_of_sourceVertex_eq (hF.source_empty a.1 ha₁) (hF.source_empty b.1 hb₁)
        (hAparent.trans hBparent.symm)) _
      ((uniformKeyBand_monotone (D * d)).image_uIcc_subset ⟨q.1, hkey, rfl⟩)
      (Finset.mem_image.mpr ⟨q, hq, Prod.ext rfl htime⟩)
  have hpos : 0 < uniformBandFirst D (sourceBand G D p.1) := Nat.cast_pos.mpr (Nat.succ_pos _)
  obtain ⟨t, htlo, hthi, htmem⟩ := exists_touch_of_interior_shared_bundle hG
    (B.atVertex v) (sourceBand G D) (fun x hx y hy hxy =>
      extendedRepresentative_disjoint_of_same_parent_child hE hF
        (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
    (mem_local_bundle_at ha₁ hae ((B.assigned_vertex ha₂).trans (congrArg Prod.fst haLab)))
    (mem_local_bundle_at hp₁ hpe (B.assigned_vertex hp₂))
    (mem_local_bundle_at hb₁ hbe ((B.assigned_vertex hb₂).trans (congrArg Prod.fst hbLab)))
    (mem_local_bundle_at hp₂ rfl (B.assigned_vertex hp₂))
    (mem_local_bundle_at hb₂ rfl ((B.assigned_vertex hb₂).trans (congrArg Prod.fst hbLab)))
    haRank hbRank has₁ hbs₂.symm hpos hA.1 hB.1 hA.2 hB.2
    ((uniformBandLast_lt_first hpl).trans_le (htb hp₂ rfl).1) hnorig
  exact ⟨(p.2.1, t), htmem, rfl,
    (uniformTimeBand_eq_iff hE.width_pos (hpos.trans_le htlo)).mpr ⟨htlo, hthi⟩⟩

private theorem card_pairs_le (B : ParentBundling X D d G E) [NeZero d]
    (hG : WeaklyVisible X G) (hE : IsCoarseRightwardFamily X D G E)
    (hF : IsParentFilteredFamily X D d G E) :
    B.pairs.card ≤ G.card +
      2 * ((E.image (sourceVertex X (D * d) G)).card * (d * d)) := by
  classical
  have hinj : Set.InjOn (fun pq => (pairClass X D d G pq, B.pairRank pq))
      (↑B.pairs : Set (Point n × Point n)) := fun a ha b hb heq => by
    obtain ⟨h₁, h₂⟩ := B.child_bands_eq_of_pairClass_eq ha hb (congrArg Prod.fst heq)
    have hass : B.assigned a.2 = B.assigned b.2 := by_contra fun hne => by
      have haE := (mem_pairs.mp ha).2.1
      have hbE := (mem_pairs.mp hb).2.1
      have hv := (B.assigned_vertex haE).trans
        ((congrArg (fun z => z.1.1) heq).trans (B.assigned_vertex hbE).symm)
      have hr : extendedRepresentativeRight (B.assigned a.2) =
          extendedRepresentativeRight (B.assigned b.2) := congrArg Prod.snd heq
      rcases (B.atVertex _).representatives_disjoint _
          (B.representative_atVertex (Finset.mem_image.mpr ⟨a.2, haE, rfl⟩)) _
          (hv ▸ B.representative_atVertex (Finset.mem_image.mpr ⟨b.2, hbE, rfl⟩)) hne with h | h
      · exact not_le_of_gt (extendedRepresentative_proper X _ (B.assigned b.2)) (hr ▸ h)
      · exact not_le_of_gt (extendedRepresentative_proper X _ (B.assigned a.2)) (hr.symm ▸ h)
    exact B.pair_eq_of_child_bands_eq_assigned_eq ha hb h₁ h₂ hass
  simpa only [Finset.card_product, Finset.card_range] using
    Finset.card_le_of_interior_charge B.pairs
      ((E.image (sourceVertex X (D * d) G)) ×ˢ (Finset.range d ×ˢ Finset.range d)) G
      (pairClass X D d G) B.pairRank (contactCharge G D) (fun p hp =>
        Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p.2, (mem_pairs.mp hp).2.1, rfl⟩,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos d)),
            Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos d))⟩⟩)
      hinj (fun _ hp => B.exists_contactCharge hG hE hF hp)
      (fun _ ha _ hb _ => B.contactCharge_unique hE hF ha hb)

end ParentBundling

/-- Starting from the rightward points left by the concrete grid filters, bundling retains an actual
admissible parent subfamily whose size controls the child family up to the fine contact budget and
two boundary pairs per parent vertex and child-band pair. -/
theorem exists_coarseParentFamily_card_bound {n : ℕ} {X : List (Fin n)} {D d : ℕ} [NeZero d]
    {G : History n} {E : Finset (Point n)}
    (hG : WeaklyVisible X G) (hE : IsCoarseRightwardFamily X D G E)
    (hF : IsParentFilteredFamily X D d G E) (k : ℕ) :
    ∃ E' ⊆ E, IsCoarseRightwardFamily X (D * d) G E' ∧
      k * E.card ≤ k * k * E'.card +
        4 * (G.card + 2 * ((E.image (sourceVertex X (D * d) G)).card *
          (d * d))) := by
  have hex (v : ℕ × ℕ) := exists_parent_intervalBundling
    (E := E.filter fun p => sourceVertex X (D * d) G p = v) (hE.mono (Finset.filter_subset _ _))
    (hF.mono (Finset.filter_subset _ _))
    fun _ hp _ hq => (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
  choose atV hfam hsrc using hex
  let B : ParentBundling X D d G E := ⟨atV, hfam, hsrc⟩
  have hpairs := B.card_pairs_le hG hE hF
  exact ⟨B.representatives,
    fun _ hp => (Finset.mem_filter.mp ((B.atVertex _).representatives_subset
      (B.representative_atVertex hp))).1,
    B.admissible, (B.mul_card_le k).trans (by gcongr)⟩

end Cslib.DataStructure.SplayTree.Geometry
