/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.MonotoneForest.Segments
import CslibFrontier.Tactic.FinsetCard

/-!
# Monotone forests for sparse two-corner circuits

The corner demands divide the clean gates into OR forests at the false corner and AND
forests at the true corner. The roots and the raw inputs read by stop gates share one
port budget. Agreement on those inputs and the forest conditions preserves the output.

The forest decomposition and port budget are original to this development.
-/

public section

namespace Cslib.MCSP.MonotoneForest

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.Restrictions Cslib.MCSP.Restrictions.CornerCertificates
open Cslib.MCSP.TwoCornerStructure

variable {n g : ℕ}

/-! ### Segment leaf bounds -/

/-- Monotone forest operation for a corner demand. -/
abbrev branchOp (b : Bool) : Op := bif b then .and else .or

private noncomputable def segmentHits (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  open scoped Classical in
  (bypassStarts p root b).filter fun t => AltNeed p root (bypassStarts p root b) b (.gate t)

private def cleanAt (p : Program signature n g) (root : Wire n g) (b : Bool) (k : Fin g) : Prop :=
  NeedCorner p root b (.gate k, b) ∧
  ¬ AltNeed p root (bypassStarts p root b) b (.gate k) ∧ ¬ CutNode p root k

private noncomputable def cleanChildren (p : Program signature n g) (root : Wire n g)
    (b : Bool) (k : Fin g) : Finset (Wire n g) :=
  (reqCorner p root b k).image Prod.fst

private noncomputable def branchingNodes (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  open scoped Classical in
  Finset.univ.filter fun k => cleanAt p root b k ∧ (p.lines k).op = branchOp b

private noncomputable def linearNodes (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  open scoped Classical in
  Finset.univ.filter fun k => cleanAt p root b k ∧ (p.lines k).op = segmentOp b

private noncomputable def droppedAt (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  Finset.univ \ altNeedInputs p root (bypassStarts p root b) b

private noncomputable def entryAt (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  open scoped Classical in
  Finset.univ.filter fun w =>
    AltNeed p root (bypassStarts p root b) b w ∧
      ∃ k : Fin g, ¬ CutNode p root k ∧ ¬ AltNeed p root (bypassStarts p root b) b (.gate k) ∧
        (w, b) ∈ reqCorner p root b k

private noncomputable def segmentLeaves (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  (droppedAt p root b).image Wire.input ∪
    (cornerCutNodes p root b).image Wire.gate ∪ entryAt p root b

private theorem cleanAt_ops {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ badGates p root) (b : Bool) :
    (p.lines k).op = branchOp b ∨ (p.lines k).op = segmentOp b := by
  cases b
  · exact (not_bad_structure p root hk).1.symm
  · exact (not_bad_structure p root hk).1

open scoped Classical in
private def PureStep (p : Program signature n g) (root : Wire n g) (b : Bool)
    (u v : Wire n g) : Prop :=
  let S := bypassStarts p root b
  ∃ k : Fin g, u = .gate k ∧ AltNeed p root S b (.gate k) ∧
    ¬ NeedCorner p root b (.gate k, cornerValue p b (.gate k)) ∧
    cornerValue p b (.gate k) = b ∧ (p.lines k).op = segmentOp b ∧ k ∉ S ∧
    ∃ a ∈ selectedPins (p.lines k).op (fun s => cornerValue p b ((p.lines k).wires s)),
      (p.lines k).wires a = v

private theorem pureStep_det {p : Program signature n g} {root u v₁ v₂ : Wire n g} {b : Bool}
    (h₁ : PureStep p root b u v₁) (h₂ : PureStep p root b u v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨k₁, hEq₁, _, _, hVal, hOp, _, a₁, ha₁, rfl⟩
  rcases h₂ with ⟨k₂, hEq₂, _, _, _, _, _, a₂, ha₂, rfl⟩
  cases hEq₁.symm.trans hEq₂
  have hCard : (selectedPins (p.lines k₁).op
      (fun s => cornerValue p b ((p.lines k₁).wires s))).card ≤ 1 := by
    refine op_selectedPins_card_le_one _ _ ?_
    rw [← cornerValue_gate, hVal, hOp]
    cases b <;> simp
  rw [Finset.card_le_one.mp hCard a₁ ha₁ a₂ ha₂]

private theorem alt_gate_op_of_not_needed {p : Program signature n g} {root : Wire n g}
    {b : Bool} (hCorners : ∀ v, cornerValue p v root = true)
    {k : Fin g} (hk : AltNeed p root (bypassStarts p root b) b (.gate k))
    (hNot : ¬ NeedCorner p root b (.gate k, cornerValue p b (.gate k))) :
    (p.lines k).op = segmentOp b := by
  have hCut : k ∉ CutGate p root := fun h =>
    altNeed_disjoint_cut (hCorners b) hk hNot (ReachesCut.hit h)
  have contra (h : NeedCorner p root b (.gate k, b)) : False :=
    hNot ((needCorner_eq_cornerValue (hCorners b) h).symm ▸ h)
  rcases four_way_of_not_badFlip (hCorners false) (hCorners true) (not_badFlip_of_not_cutGate hCut)
    with ⟨hOp, hF, hT⟩ | ⟨hOp, hF, hT⟩ | ⟨hOp, _, hT⟩ | ⟨hOp, hF, _⟩ <;>
    cases b <;>
    first | exact hOp | exact (contra hF).elim | exact (contra hT).elim

private theorem selected_wire_mismatch {p : Program signature n g} {b : Bool}
    {k : Fin g} {a : Fin (signature.Arity (p.lines k).op)}
    (ha : a ∈ selectedPins (p.lines k).op (fun s => cornerValue p b ((p.lines k).wires s)))
    (h : cornerValue p b ((p.lines k).wires a) ≠ cornerValue p b (.gate k)) :
    (p.lines k).op = .not := by
  suffices ∀ (op : Op) (v : Fin (signature.Arity op) → Bool) (a : Fin (signature.Arity op)),
      a ∈ selectedPins op v → v a ≠ interpretation op v → op = .not from
    this _ _ _ ha (by simpa only [← cornerValue_gate] using h)
  intro op v a ha hne
  cases op with
  | const _ => simp [selectedPins] at ha
  | not => rfl
  | and | or =>
    fin_cases a <;> cases hv0 : v 0 <;> cases hv1 : v 1 <;> simp_all [selectedPins, interpretation]

open scoped Classical in
private theorem altNeed_pureReach {p : Program signature n g} {root : Wire n g} {b : Bool}
    (hCorners : ∀ v, cornerValue p v root = true)
    {u : Wire n g} (hu : AltNeed p root (bypassStarts p root b) b u) :
    ¬ NeedCorner p root b (u, cornerValue p b u) →
      ∃ r ∈ segmentHits p root b,
        Relation.ReflTransGen (PureStep p root b) (sideChild p r) u ∧ cornerValue p b u = b := by
  induction hu with
  | output => exact fun hNot => (hNot ((hCorners b).symm ▸ NeedCorner.output)).elim
  | @branchS r hr hrS =>
    exact fun _ => ⟨r, Finset.mem_filter.mpr ⟨hrS, hr⟩, .refl,
      goodDual_sideChild_cornerValue (hCorners b) (mem_topsAt.mp (Finset.mem_sdiff.mp hrS).1).1⟩
  | @branchRest k hk hkS a ha ih =>
    intro hNot
    have hkNot : ¬ NeedCorner p root b (.gate k, cornerValue p b (.gate k)) :=
      fun h => hNot (needCorner_child_of_reqCorner (corner_arg_mem_reqCorner h ha))
    obtain ⟨r, hr, hReach, hVal⟩ := ih hkNot
    have hOp := alt_gate_op_of_not_needed hCorners hk hkNot
    have hw : cornerValue p b ((p.lines k).wires a) = b := by
      by_contra hNe
      have hNotOp := selected_wire_mismatch ha (fun he => hNe (he.trans hVal))
      cases b <;> simp [hOp] at hNotOp
    exact ⟨r, hr, hReach.tail ⟨k, rfl, hk, hkNot, hVal, hOp, hkS, a, ha, rfl⟩, hw⟩

private noncomputable def badNotWires (p : Program signature n g) (root : Wire n g) :
    Finset (Wire n g) :=
  gateTargets p (badNot p root)

private theorem entry_routes_to_hit_or_badNot {p : Program signature n g} {root : Wire n g}
    {b : Bool} (hCorners : ∀ v, cornerValue p v root = true)
    {w : Wire n g} (hw : w ∈ entryAt p root b) :
    (∃ r ∈ segmentHits p root b, Relation.ReflTransGen (PureStep p root b) (sideChild p r) w) ∨
      w ∈ badNotWires p root := by
  classical
  obtain ⟨hwAlt, k, hkNotC, hkNotAlt, hkReq⟩ := (Finset.mem_filter.mp hw).2
  have hwVal := (needCorner_eq_cornerValue (hCorners b) (needCorner_child_of_reqCorner hkReq)).symm
  cases hwAlt with
  | output =>
    obtain rfl : b = true := hwVal.symm.trans (hCorners b)
    exact (root_notMem_allArgs p root
      (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, reqCorner_subset_req hkReq⟩)).elim
  | @branchS r hr hrS => exact Or.inl ⟨r, Finset.mem_filter.mpr ⟨hrS, hr⟩, .refl⟩
  | @branchRest j hj hjS a ha =>
    by_cases hNj : NeedCorner p root b (.gate j, cornerValue p b (.gate j))
    · by_cases hVal : cornerValue p b (.gate j) = b
      · have hjReq : ((p.lines j).wires a, b) ∈ reqCorner p root b j := by
          simpa [hVal, hwVal] using corner_arg_mem_reqCorner hNj ha
        exact (hkNotAlt (req_unique_parent
          (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode hkNotC))
          (reqCorner_subset_req hkReq) (reqCorner_subset_req hjReq) ▸ hj)).elim
      · have hOp := selected_wire_mismatch ha (by simpa only [hwVal] using Ne.symm hVal)
        have hjBad : j ∈ badGates p root := by
          by_contra hnb
          rcases (not_bad_structure p root hnb).1 with h | h <;> simp [hOp] at h
        exact Or.inr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hjBad, hOp⟩,
          Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
    · obtain ⟨r, hr, hReach, hVal⟩ := altNeed_pureReach hCorners hj hNj
      exact Or.inl ⟨r, hr, hReach.tail ⟨j, rfl, hj, hNj, hVal,
        alt_gate_op_of_not_needed hCorners hj hNj, hjS, a, ha, rfl⟩⟩

private theorem card_altEntry_le_hits {p : Program signature n g} {root : Wire n g} (b : Bool)
    (hCorners : ∀ v, cornerValue p v root = true) :
    (entryAt p root b).card ≤ (segmentHits p root b).card + (badNot p root).card := by
  classical
  let fromPure := (entryAt p root b).filter fun w =>
    ∃ r ∈ segmentHits p root b, Relation.ReflTransGen (PureStep p root b) (sideChild p r) w
  have hSub : entryAt p root b ⊆ fromPure ∪ badNotWires p root := fun w hw =>
    (entry_routes_to_hit_or_badNot hCorners hw).elim
      (fun h => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h⟩))
      (Finset.mem_union_right _)
  have hNoStep {w₁ w₂ : Wire n g} (hw₁ : w₁ ∈ entryAt p root b)
      (h : Relation.ReflTransGen (PureStep p root b) w₁ w₂) : w₁ = w₂ :=
    (Relation.ReflTransGen.cases_head h).elim id fun ⟨_, ⟨_, hEq, _, hNot, _⟩, _⟩ => by
      subst hEq
      obtain ⟨_, _, _, _, hReq⟩ := (Finset.mem_filter.mp hw₁).2
      have hN := needCorner_child_of_reqCorner hReq
      exact (hNot (needCorner_eq_cornerValue (hCorners b) hN ▸ hN)).elim
  choose rOf hrProp using fun (w : Wire n g) (hw : w ∈ fromPure) => (Finset.mem_filter.mp hw).2
  have hCount : fromPure.card ≤ (segmentHits p root b).card := by
    refine Finset.card_le_card_of_injective
      (f := fun ⟨w, hw⟩ => ⟨rOf w hw, (hrProp w hw).1⟩) ?_
    intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
    apply Subtype.ext
    have hEq : rOf w₁ hw₁ = rOf w₂ hw₂ := congrArg Subtype.val h
    have hDet : Relator.RightUnique (PureStep p root b) := fun {_ _ _} hA hB => pureStep_det hA hB
    exact (Relation.ReflTransGen.total_of_right_unique hDet
      (hrProp w₁ hw₁).2 (hEq ▸ (hrProp w₂ hw₂).2)).elim
      (hNoStep (Finset.mem_filter.mp hw₁).1)
      (fun h₂₁ => (hNoStep (Finset.mem_filter.mp hw₂).1 h₂₁).symm)
  exact ((Finset.card_le_card hSub).trans (Finset.card_union_le ..)).trans <|
    add_le_add hCount <| Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum (g := fun _ => 1) fun k hk =>
        Finset.card_image_le.trans (by simp [(Finset.mem_filter.mp hk).2])).trans (by simp)

private theorem dual_gate_of_segment_op {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hFlip : k ∉ badFlip p root) (hNeed : NeedCorner p root b (.gate k, b))
    (hWrongOp : (p.lines k).op ≠ branchOp b) :
    (IsDualAND p root k ∨ IsDualOR p root k) ∧ (p.lines k).op = segmentOp b := by
  rcases four_way_of_not_badFlip h0 h1 hFlip with h | h | h | h <;> cases b <;>
    first | exact ⟨Or.inl h, h.1⟩ | exact ⟨Or.inr h, h.1⟩ | exact (hWrongOp h.1).elim |
      exact (h.2.1 hNeed).elim | exact (h.2.2 hNeed).elim

private theorem reqCorner_wire {p : Program signature n g} {root : Wire n g} {b : Bool}
    {k : Fin g} {key : Wire n g × Bool}
    (h : NeedCorner p root b (.gate k, cornerValue p b (.gate k)))
    (hReq : key ∈ reqCorner p root b k) :
    ∃ a : Fin (signature.Arity (p.lines k).op), (p.lines k).wires a = key.1 := by
  simp only [reqCorner, h, ite_true, cornerArguments] at hReq
  obtain ⟨a, _, he⟩ := Finset.mem_image.mp hReq
  exact ⟨a, congrArg Prod.fst he⟩

private theorem cleanAt_props {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : cleanAt p root b k) :
    ((p.lines k).op = branchOp b → (cleanChildren p root b k).card = 2) ∧
      ((p.lines k).op = segmentOp b →
        k ∈ goodDual p root ∧ (cleanChildren p root b k).card = 1) := by
  classical
  have hkNotC := not_cutGate_of_not_cutNode hk.2.2
  have hbf := not_badFlip_of_not_cutGate hkNotC
  have hnb := (not_s0_s1_of_not_badFlip hbf).1
  have hb : cornerValue p b root = true := by cases b <;> assumption
  have hg : NeedCorner p root b (.gate k, cornerValue p b (.gate k)) := by
    simpa only [(needCorner_eq_cornerValue hb hk.1).symm] using hk.1
  refine ⟨fun hOp => ?_, fun hOp => ?_⟩
  · have hSet : cleanChildren p root b k = Finset.univ.image (p.lines k).wires := by
      ext w
      simp only [cleanChildren, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, hr, h⟩ => let ⟨a, ha⟩ := reqCorner_wire hg hr; ⟨a, ha.trans h⟩,
        fun ⟨a, ha⟩ => ⟨_, reqCorner_mem_of_noncontrolling hb hOp hk.1 a, ha⟩⟩
    rw [hSet, Finset.card_image_of_injective _ fun a₁ a₂ he =>
      by_contra fun hNe => (not_bad_structure p root hnb).2.2.2 a₁ a₂ hNe he,
      Finset.card_univ, Fintype.card_fin, hOp]
    cases b <;> rfl
  · have hGood := goodDual_iff.mpr
      ⟨(dual_gate_of_segment_op h0 h1 hbf hk.1 (by cases b <;> simp [hOp])).1,
        cutGate_not_otherBad hkNotC⟩
    obtain ⟨_, hSingleton, _⟩ := req_one hb hOp hk.1
    exact ⟨hGood, by rw [cleanChildren, hSingleton, Finset.image_singleton, Finset.card_singleton]⟩

private theorem cleanChild_req_at {p : Program signature n g} {root : Wire n g}
    {b : Bool} (hb : cornerValue p b root = true)
    {k : Fin g} {w : Wire n g} (hk : cleanAt p root b k)
    (hw : w ∈ cleanChildren p root b k) : (w, b) ∈ reqCorner p root b k := by
  obtain ⟨⟨w₀, v⟩, hReq, rfl⟩ := Finset.mem_image.mp hw
  have hnb := not_badGates_of_not_cutGate (not_cutGate_of_not_cutNode hk.2.2)
  have hVal := (needCorner_eq_cornerValue hb hk.1).symm
  have hg : NeedCorner p root b (.gate k, cornerValue p b (.gate k)) := by
    simpa only [hVal] using hk.1
  have hReq' := hReq
  simp only [reqCorner, hg, ite_true, cornerArguments] at hReq'
  obtain ⟨a, ha, hEq⟩ := Finset.mem_image.mp hReq'
  obtain rfl : v = b := by
    by_contra hNe
    have hOp := selected_wire_mismatch ha
      (fun he => hNe ((congrArg Prod.snd hEq).symm.trans (he.trans hVal)))
    rcases (not_bad_structure p root hnb).1 with h | h <;> simp [hOp] at h
  exact hReq

private theorem requested_segment_wire {p : Program signature n g} {root : Wire n g} {b : Bool}
    (hb : cornerValue p b root = true) {k : Fin g} {w : Wire n g}
    (hkCut : ¬ CutNode p root k) (hReq : (w, b) ∈ reqCorner p root b k)
    (hAltSource : AltNeed p root (bypassStarts p root b) b w →
      ¬ AltNeed p root (bypassStarts p root b) b (.gate k)) :
    w ∈ segmentLeaves p root b ∨ ∃ j : Fin g, w = .gate j ∧ cleanAt p root b j := by
  classical
  by_cases hAlt : AltNeed p root (bypassStarts p root b) b w
  · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hAlt, k, hkCut, hAltSource hAlt, hReq⟩))
  · have hNeed := needCorner_child_of_reqCorner hReq
    cases w with
    | input i =>
      exact Or.inl <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
        Finset.mem_image_of_mem _ <| Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun hi => hAlt (Finset.mem_filter.mp hi).2⟩
    | gate j =>
      by_cases hj : CutNode p root j
      · exact Or.inl <| Finset.mem_union_left _ <| Finset.mem_union_right _ <|
          Finset.mem_image_of_mem _ <| Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hj, (needCorner_eq_cornerValue hb hNeed).symm⟩
      · exact Or.inr ⟨j, rfl, hNeed, hAlt, hj⟩

private theorem card_segment_graph {p : Program signature n g} {root : Wire n g}
    (b : Bool) (hCorners : ∀ v, cornerValue p v root = true) :
    (branchingNodes p root b).card + (segmentHits p root b).card ≤
      (segmentLeaves p root b).card := by
  classical
  let A := branchingNodes p root b
  let O := linearNodes p root b
  let hits := segmentHits p root b
  let leaves := segmentLeaves p root b
  let edgeWires := (A ∪ O).biUnion (cleanChildren p root b)
  let hitWires := hits.image (dualChild p)
  have hClean {k : Fin g} (hk : k ∈ A ∪ O) : cleanAt p root b k :=
    (Finset.mem_union.mp hk).elim (fun h => (Finset.mem_filter.mp h).2.1)
      (fun h => (Finset.mem_filter.mp h).2.1)
  have hHit {t : Fin g} (ht : t ∈ hits) :
      t ∈ goodDual p root ∧ ¬ CutNode p root t ∧
        AltNeed p root (bypassStarts p root b) b (.gate t) :=
    let h := Finset.mem_filter.mp ht
    let htG := mem_topsAt.mp (Finset.mem_sdiff.mp h.1).1
    ⟨htG.1, htG.2.2.1, h.2⟩
  have hUnique {k j : Fin g} {w : Wire n g} (hk : ¬ CutNode p root k)
      (hkReq : (w, b) ∈ reqCorner p root b k) (hjReq : (w, b) ∈ reqCorner p root b j) : k = j :=
    req_unique_parent (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode hk))
      (reqCorner_subset_req hkReq) (reqCorner_subset_req hjReq)
  have hAO : Disjoint A O := Finset.disjoint_left.mpr fun k ha ho => by
    cases b <;> cases (Finset.mem_filter.mp ha).2.2.symm.trans (Finset.mem_filter.mp ho).2.2
  have hEdgesCard : edgeWires.card = 2 * A.card + O.card := by
    rw [Finset.card_biUnion fun k hk j hj hne => Finset.disjoint_left.mpr fun _ hwk hwj =>
        hne (hUnique (hClean hk).2.2 (cleanChild_req_at (hCorners b) (hClean hk) hwk)
          (cleanChild_req_at (hCorners b) (hClean hj) hwj)),
      Finset.sum_union hAO,
      Finset.sum_congr rfl fun k hk =>
        (cleanAt_props (hCorners false) (hCorners true) (Finset.mem_filter.mp hk).2.1).1
          (Finset.mem_filter.mp hk).2.2,
      Finset.sum_congr rfl fun k hk =>
        ((cleanAt_props (hCorners false) (hCorners true) (Finset.mem_filter.mp hk).2.1).2
          (Finset.mem_filter.mp hk).2.2).2]
    simp [mul_comm]
  have hHitCard : hitWires.card = hits.card :=
    Finset.card_image_of_injOn fun k hk j hj he =>
      hUnique (hHit hk).2.1 (dualChild_req_at (hCorners b) (hHit hk).1)
        (he.symm ▸ dualChild_req_at (hCorners b) (hHit hj).1)
  have hDisjoint : Disjoint edgeWires hitWires :=
    Finset.disjoint_left.mpr fun w hE hH => by
      obtain ⟨k, hk, hv⟩ := Finset.mem_biUnion.mp hE
      obtain ⟨t, ht, hEq⟩ := Finset.mem_image.mp hH
      have hc := hClean hk
      cases hUnique hc.2.2 (cleanChild_req_at (hCorners b) hc hv)
        (hEq ▸ dualChild_req_at (hCorners b) (hHit ht).1)
      exact hc.2.1 (hHit ht).2.2
  have hToTarget {k : Fin g} {w : Wire n g} (hkCut : ¬ CutNode p root k)
      (hReq : (w, b) ∈ reqCorner p root b k)
      (hAlt : AltNeed p root (bypassStarts p root b) b w →
        ¬ AltNeed p root (bypassStarts p root b) b (.gate k)) :
      w ∈ (A ∪ O).image Wire.gate ∪ leaves := by
    rcases requested_segment_wire (hCorners b) hkCut hReq hAlt with hw | ⟨j, rfl, hj⟩
    · exact Finset.mem_union_right _ hw
    · exact Finset.mem_union_left _ <| Finset.mem_image_of_mem _ <|
        (cleanAt_ops (not_badGates_of_not_cutGate (not_cutGate_of_not_cutNode hj.2.2)) b).elim
          (fun ha => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, ha⟩))
          (fun ho => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, ho⟩))
  have hCover : edgeWires ∪ hitWires ⊆ (A ∪ O).image Wire.gate ∪ leaves := Finset.union_subset
    (Finset.biUnion_subset.mpr fun k hk w hw =>
      hToTarget (hClean hk).2.2 (cleanChild_req_at (hCorners b) (hClean hk) hw) fun _ =>
        (hClean hk).2.1)
    (Finset.image_subset_iff.mpr fun t ht =>
      hToTarget (hHit ht).2.1 (dualChild_req_at (hCorners b) (hHit ht).1) fun hAlt =>
        (altNeed_avoids_chain (hCorners false) (hCorners true) hAlt
          (BelowDualChain.direct (Finset.mem_filter.mp ht).1)).elim)
  change A.card + hits.card ≤ leaves.card
  finset_card [edgeWires, hitWires, (A ∪ O).image Wire.gate, leaves, A, O]

open scoped Classical in
private theorem exists_segment_bottom {p : Program signature n g} {root : Wire n g}
    (b : Bool) (hCorners : ∀ v, cornerValue p v root = true) :
    let S1 := bypassStarts p root b
    let A1 := branchingNodes p root b
    let leaves := segmentLeaves p root b
    ∀ t ∈ S1, ∃ k : Fin g,
      SegAnc p root t k ∧ k ∈ goodDual p root ∧ ¬ CutNode p root k ∧
        (p.lines k).op = segmentOp b ∧ dualChild p k ∈ A1.image Wire.gate ∪ leaves := by
  intro S1 A1 leaves t htS1
  have hSegOpOR {u v : Fin g} (hu : (p.lines u).op = segmentOp b) (hA : SegAnc p root u v) :
      (p.lines v).op = segmentOp b :=
    hA.rec hu fun _ hab ih => (ih.symm.trans hab.2.2.2.2.1).symm
  have htG := mem_topsAt.mp (Finset.mem_sdiff.mp htS1).1
  let segSet := Finset.univ.filter fun k : Fin g =>
    SegAnc p root t k ∧ (k = t ∨ cleanAt p root b k)
  obtain ⟨k, hkSeg, hkMin⟩ := Finset.exists_min_image segSet Fin.val
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl, Or.inl rfl⟩⟩
  obtain ⟨hkAnc, hkState⟩ := (Finset.mem_filter.mp hkSeg).2
  have hkOp : (p.lines k).op = segmentOp b := hSegOpOR htG.2.1 hkAnc
  obtain ⟨hkG, hkNotC⟩ : k ∈ goodDual p root ∧ ¬ CutNode p root k :=
    hkState.elim (fun h => h ▸ ⟨htG.1, htG.2.2.1⟩)
      (fun h => ⟨((cleanAt_props (hCorners false) (hCorners true) h).2 hkOp).1, h.2.2⟩)
  refine ⟨k, hkAnc, hkG, hkNotC, hkOp, ?_⟩
  rcases requested_segment_wire (hCorners b) hkNotC (dualChild_req_at (hCorners b) hkG)
      (fun hAlt => (hkState.elim (fun h => (altNeed_avoids_chain (hCorners false) (hCorners true)
        (h ▸ hAlt) (BelowDualChain.direct htS1)).elim) id).2.1) with hw | ⟨j, hChild, hjClean⟩
  · exact Finset.mem_union_right _ hw
  · rw [hChild]
    rcases cleanAt_ops (not_badGates_of_not_cutGate (not_cutGate_of_not_cutNode hjClean.2.2)) b with
      hjBranch | hjSeg
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjClean, hjBranch⟩))
    · exfalso
      have hjG := ((cleanAt_props (hCorners false) (hCorners true) hjClean).2 hjSeg).1
      have hLe := hkMin j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,
          hkAnc.tail ⟨hkG, hjG, hkNotC, hjClean.2.2, hkOp.trans hjSeg.symm, hChild⟩,
          Or.inr hjClean⟩)
      have hPre := dualChild_precedes (p := p) (k := k)
        (not_bad_structure p root
          (not_badGates_of_not_cutGate (not_cutGate_of_not_cutNode hkNotC))).1
      rw [hChild, Wire.toNat_gate, Wire.toNat_gate] at hPre
      omega

private theorem card_segment_starts {p : Program signature n g} {root : Wire n g}
    (b : Bool) (hCorners : ∀ v, cornerValue p v root = true) :
    (bypassStarts p root b).card ≤
      ((branchingNodes p root b).image Wire.gate ∪ segmentLeaves p root b).card := by
  classical
  choose botOf hBot using exists_segment_bottom b hCorners (p := p) (root := root)
  refine Finset.card_le_card_of_injective
    (f := fun ⟨t, ht⟩ => ⟨dualChild p (botOf t ht), (hBot t ht).2.2.2.2⟩) ?_
  intro ⟨t1, ht1⟩ ⟨t2, ht2⟩ he
  obtain ⟨hAnc1, hkG1, hkNotC1, _, _⟩ := hBot t1 ht1
  obtain ⟨hAnc2, hkG2, _, _, _⟩ := hBot t2 ht2
  have hEq : dualChild p (botOf t1 ht1) = dualChild p (botOf t2 ht2) := congrArg Subtype.val he
  have hBotEq : botOf t1 ht1 = botOf t2 ht2 :=
    req_unique_parent (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode hkNotC1))
      (reqCorner_subset_req (hEq ▸ dualChild_req_at (hCorners b) hkG1))
      (reqCorner_subset_req (dualChild_req_at (hCorners b) hkG2))
  exact Subtype.ext <| segTop_anc_unique (hCorners false) (hCorners true)
    (Finset.mem_sdiff.mp ht1).1 (Finset.mem_sdiff.mp ht2).1 (hBotEq ▸ hAnc1) hAnc2

open scoped Classical in
private theorem card_segment_tops_exact {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) (b : Bool) :
    let p := c.program
    let root := c.outputs 0
    (topsAt p root b).card ≤ (badTopsAt p root b).card + 3 * B +
      2 * (cornerCutNodes p root b).card + (dualCutNodes p root).card + 2 * (badNot p root).card
        := by
  intro p root
  have hCorners (v : Bool) : cornerValue p v root = true :=
    (congrFun (hc _) 0).trans (by cases v <;> assumption)
  have hLeaves : (segmentLeaves p root b).card ≤ (droppedAt p root b).card +
      (cornerCutNodes p root b).card + (entryAt p root b).card :=
    (Finset.card_union_le ..).trans <| add_le_add
      ((Finset.card_union_le ..).trans (add_le_add Finset.card_image_le Finset.card_image_le))
      le_rfl
  have hGraph := card_segment_graph b hCorners
  have hStarts := (card_segment_starts b hCorners).trans <|
    (Finset.card_union_le ..).trans (add_le_add Finset.card_image_le le_rfl)
  have hDrop : (droppedAt p root b).card ≤ B :=
    card_altNeed_compl_le_of_sparse c hc hSparse hf0 hf1 _ b fun _ ht =>
      let ⟨hGood, hOp, _, _⟩ := mem_topsAt.mp (Finset.mem_sdiff.mp ht).1
      ⟨hGood, hOp⟩
  have hEntry := card_altEntry_le_hits b hCorners
  have hHit : (segmentHits p root b).card ≤ B + (dualCutNodes p root).card :=
    card_segment_hits c hc hSparse hf0 hf1 b
  have hSplit : (topsAt p root b).card ≤
      (badTopsAt p root b).card + (bypassStarts p root b).card :=
    Nat.add_comm _ _ ▸ Finset.card_le_card_sdiff_add_card
  omega

/-! ### Monotone forests -/

/-- A clean monotone gate demanded at the given corner. -/
@[expose] def forestGate (p : Program signature n g) (root : Wire n g) (b : Bool)
    (k : Fin g) : Prop :=
  k ∉ StopGate p root ∧ (p.lines k).op = branchOp b ∧ NeedCorner p root b (.gate k, b)

open scoped Classical in
/-- Wires directly referenced by `StopGate`. -/
@[expose] noncomputable def stopTargets (p : Program signature n g) (root : Wire n g) :
    Finset (Wire n g) :=
  gateTargets p (StopGate p root)

open scoped Classical in
/-- Raw inputs directly read by a stop gate. -/
@[expose] noncomputable def stopInputs (p : Program signature n g) (root : Wire n g) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => (.input i : Wire n g) ∈ stopTargets p root

open scoped Classical in
theorem stopInput_mem_of_wire {p : Program signature n g} {root : Wire n g}
    {k : Fin g} (hk : k ∈ StopGate p root) (a : Fin (signature.Arity (p.lines k).op))
    {i : Fin n} (ha : (p.lines k).wires a = .input i) : i ∈ stopInputs p root :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr
    ⟨k, hk, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩⟩⟩

open scoped Classical in
private noncomputable def enteredRoots (p : Program signature n g) (root : Wire n g) (b : Bool) :
    Finset (Fin g) :=
  Finset.univ.filter fun k => EnteredByOtherBad p root k ∧ forestGate p root b k

open scoped Classical in
private noncomputable def stopRoots (p : Program signature n g) (root : Wire n g) (b : Bool) :
    Finset (Fin g) :=
  Finset.univ.filter fun k => forestGate p root b k ∧ (.gate k : Wire n g) ∈ stopTargets p root

/-- Roots of the clean monotone components demanded at the given corner. -/
noncomputable def forestRoots (p : Program signature n g) (root : Wire n g)
    (b : Bool) : Finset (Fin g) :=
  topsAt p root (!b) ∪ enteredRoots p root b ∪ stopRoots p root b

/-- Roots of the clean disjunction components. -/
noncomputable abbrev ORRoot (p : Program signature n g) (root : Wire n g) :=
  forestRoots p root false

/-- Roots of the clean conjunction components. -/
noncomputable abbrev ANDRoot (p : Program signature n g) (root : Wire n g) :=
  forestRoots p root true

private theorem forestRoot_is_gate {p : Program signature n g} {root : Wire n g} {b : Bool}
    {r : Fin g} (hr : r ∈ forestRoots p root b) : forestGate p root b r := by
  classical
  rcases Finset.mem_union.mp hr with hL | hStop
  · rcases Finset.mem_union.mp hL with hSeg | hEnt
    · obtain ⟨hGood, hOp, hCut, _⟩ := mem_topsAt.mp hSeg
      exact ⟨not_stopGate_of_not_cutNode hCut, by cases b <;> exact hOp, goodDual_needed hGood⟩
    · exact (Finset.mem_filter.mp hEnt).2.2
  · exact (Finset.mem_filter.mp hStop).2.1

private theorem forestGate_incompatible {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (h0 : forestGate p root false k) (h1 : forestGate p root true k) : False := by
  cases h0.2.1.symm.trans h1.2.1

open scoped Classical in
/-- The number of stop inputs and forest roots together is at most 6B plus 84 times the slack. -/
theorem card_stopInputs_and_roots_le_ports {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    (stopInputs c.program (c.outputs 0)).card +
      (ORRoot c.program (c.outputs 0)).card + (ANDRoot c.program (c.outputs 0)).card ≤
        6 * B + 84 * slack c.program (c.outputs 0) := by
  set p := c.program
  set root := c.outputs 0
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  have hEntered : (enteredRoots p root false).card + (enteredRoots p root true).card ≤
      (Finset.univ.filter (EnteredByOtherBad p root)).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hF hT =>
      forestGate_incompatible (Finset.mem_filter.mp hF).2.2 (Finset.mem_filter.mp hT).2.2)]
    exact Finset.card_le_card fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_union.mp h).elim (fun h => (Finset.mem_filter.mp h).2.1)
        (fun h => (Finset.mem_filter.mp h).2.1)⟩
  have hJoint : (stopInputs p root).card + (stopRoots p root false).card +
      (stopRoots p root true).card ≤ (stopTargets p root).card := by
    have hSD : Disjoint (stopRoots p root false) (stopRoots p root true) :=
      Finset.disjoint_left.mpr fun _ hF hT =>
        forestGate_incompatible (Finset.mem_filter.mp hF).2.1 (Finset.mem_filter.mp hT).2.1
    rw [add_assoc, ← Finset.card_union_of_disjoint hSD,
      ← Finset.card_image_of_injective _
        (fun _ _ h => Wire.input.inj h : Function.Injective (Wire.input : Fin n → Wire n c.size)),
      ← Finset.card_image_of_injective _
        (fun _ _ h => Wire.gate.inj h :
          Function.Injective (Wire.gate : Fin c.size → Wire n c.size)),
      ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hi hg => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨_, _, hk⟩ := Finset.mem_image.mp hg
        cases hk)]
    exact Finset.card_le_card <| Finset.union_subset
      (Finset.image_subset_iff.mpr fun _ h => (Finset.mem_filter.mp h).2)
      (Finset.image_subset_iff.mpr fun _ h => (Finset.mem_union.mp h).elim
        (fun h => (Finset.mem_filter.mp h).2.2) (fun h => (Finset.mem_filter.mp h).2.2))
  have hRoot (b : Bool) : (forestRoots p root b).card ≤
      (topsAt p root (!b)).card + (enteredRoots p root b).card + (stopRoots p root b).card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _)
  have hStop : (stopTargets p root).card ≤ 2 * (StopGate p root).card :=
    card_gateTargets_le p (StopGate p root)
  have hExOR := card_segment_tops_exact c hc hSparse hf0 hf1 true
  have hExAND := card_segment_tops_exact c hc hSparse hf0 hf1 false
  have hPureBoth := card_badTopsAt_add_le_tight p root h0 h1
  have hCutBoth := card_cutNode_add_badNot_le_tight p root h0 h1
  have hEBTight := card_enteredByOtherBad_le_tight p root h0 h1
  have hDualCut := card_dualCutNodes_le p root h0 h1
  have hCornerCut := card_cornerCutNodes_add p root
  have hSGTight := card_stopGate_add_badNot_le_tight p root h0 h1
  have hBadAddSh : (badGates p root).card + shared p root ≤ slack p root := by
    simpa only [slack, Nat.add_comm] using
      Nat.add_le_add_right (card_badGates_le p root) (shared p root)
  have hRoot0 := hRoot false
  have hRoot1 := hRoot true
  simp only [Bool.not_false, Bool.not_true] at hRoot0 hRoot1
  dsimp only [ORRoot, ANDRoot, p, root] at *
  omega

/-- Gate membership in the monotone component rooted at r for the given corner. -/
inductive ForestMember (p : Program signature n g) (root : Wire n g)
    (b : Bool) (r : Fin g) : Fin g → Prop where
  | self (hr : r ∈ forestRoots p root b) : ForestMember p root b r r
  | child {k j : Fin g} (hk : ForestMember p root b r k) (hj : forestGate p root b j)
      (hjNotRoot : j ∉ forestRoots p root b) (hWire : ∃ a, (p.lines k).wires a = .gate j) :
      ForestMember p root b r j

open scoped Classical in
/-- Raw input coordinates read within a monotone component. -/
@[expose] noncomputable def forestInputs (p : Program signature n g) (root : Wire n g)
    (b : Bool) (r : Fin g) : Finset (Fin n) :=
  Finset.univ.filter fun i =>
    ∃ k, ForestMember p root b r k ∧ ∃ a, (p.lines k).wires a = .input i

/-- Raw inputs of a clean disjunction component. -/
noncomputable abbrev orInputs (p : Program signature n g) (root : Wire n g) (r : Fin g) :=
  forestInputs p root false r

/-- Raw inputs of a clean conjunction component. -/
noncomputable abbrev andInputs (p : Program signature n g) (root : Wire n g) (r : Fin g) :=
  forestInputs p root true r

private theorem forest_member_gate {p : Program signature n g} {root : Wire n g} {b : Bool}
    {r k : Fin g} (hk : ForestMember p root b r k) : forestGate p root b k := by
  cases hk with
  | self hr => exact forestRoot_is_gate hr
  | child _ hj _ _ => exact hj

private theorem ForestMember_le {p : Program signature n g} {root : Wire n g} {b : Bool}
    {r k : Fin g} (hk : ForestMember p root b r k) : k.val ≤ r.val ∧ (k ≠ r → k.val < r.val) := by
  induction hk with
  | self _ => exact ⟨le_rfl, fun h => (h rfl).elim⟩
  | @child k j _ _ _ hWire ih =>
    obtain ⟨a, ha⟩ := hWire
    have hLt := p.lt_of_lines_wires_eq_gate k a j ha
    exact ⟨le_trans hLt.le ih.1, fun _ => Nat.lt_of_lt_of_le hLt ih.1⟩

private theorem forestGate_absorbs {p : Program signature n g} {root : Wire n g} {b : Bool}
    {k : Fin g} (hk : forestGate p root b k) (y : BitString n)
    {a : Fin (signature.Arity (p.lines k).op)}
    (hy : p.trace interpretation y ((p.lines k).wires a) = !b) :
    p.trace interpretation y (.gate k) = !b :=
  (p.trace_gate interpretation y k).trans
    (segmentOp_eval_of_arg_eq (b := !b) (by cases b <;> exact hk.2.1) _ hy)

private theorem ForestMember_sound {p : Program signature n g} {root : Wire n g} {b : Bool}
    {r k : Fin g} (hk : ForestMember p root b r k) (y : BitString n)
    (hy : p.trace interpretation y (.gate k) = !b) :
    p.trace interpretation y (.gate r) = !b := by
  induction hk with
  | self _ => exact hy
  | @child _ _ hkPar _ _ hWire ih =>
    obtain ⟨a, ha⟩ := hWire
    exact ih (forestGate_absorbs (forest_member_gate hkPar) y (ha.symm ▸ hy))

open scoped Classical in
private theorem forestInputs_sound {p : Program signature n g} {root : Wire n g} {b : Bool}
    {r : Fin g} {i : Fin n} (hi : i ∈ forestInputs p root b r)
    (y : BitString n) (hy : y i = !b) : p.trace interpretation y (.gate r) = !b := by
  obtain ⟨k, hk, a, ha⟩ := (Finset.mem_filter.mp hi).2
  exact ForestMember_sound hk y (forestGate_absorbs (forest_member_gate hk) y (by rwa [ha]))

private theorem forestGate_goodDual {p : Program signature n g} {root : Wire n g} {b : Bool}
    {k : Fin g} (hk : forestGate p root b k) (hOpp : NeedCorner p root (!b) (.gate k, !b)) :
    k ∈ goodDual p root :=
  goodDual_iff.mpr ⟨by
      cases b
      · exact Or.inr ⟨hk.2.1, hk.2.2, hOpp⟩
      · exact Or.inl ⟨hk.2.1, hOpp, hk.2.2⟩,
    stopGate_not_otherBad hk.1⟩

private theorem forest_root_of_stop_target {p : Program signature n g} {root : Wire n g}
    {b : Bool} {k : Fin g} (hk : forestGate p root b k)
    (ht : (.gate k : Wire n g) ∈ stopTargets p root) : k ∈ forestRoots p root b := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, ht⟩)

private theorem forest_root_of_dual_top {p : Program signature n g} {root : Wire n g}
    {b : Bool} {k : Fin g} (hk : forestGate p root b k) (hg : k ∈ goodDual p root)
    (hCut : ¬ CutNode p root k) (hPred : ¬∃ j, segEdge p root j k) : k ∈ forestRoots p root b := by
  classical
  cases b <;> exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_filter.mpr ⟨hg, hk.2.1, hCut, hPred⟩))

private theorem forest_nonroot_not_cut {p : Program signature n g} {root : Wire n g}
    {b : Bool} {k : Fin g} (hk : forestGate p root b k) (hRoot : k ∉ forestRoots p root b) :
    ¬ CutNode p root k := by
  classical
  rintro (hStop | hEntered)
  · exact hk.1 hStop
  · exact hRoot (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEntered, hk⟩)))

open scoped Classical in
private theorem interior_parent {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {r j : Fin g} (hjMem : ForestMember p root b r j) (hne : j ≠ r)
    {k : Fin g} {a : Fin (signature.Arity (p.lines k).op)}
    (hWire : (p.lines k).wires a = .gate j) : ForestMember p root b r k := by
  have hb : cornerValue p b root = true := by cases b <;> assumption
  cases hjMem with
  | self => exact (hne rfl).elim
  | @child parent _ hParent hj hjNotRoot hParentWire =>
    obtain ⟨port, hPort⟩ := hParentWire
    have hkNotStop : k ∉ StopGate p root := fun hkS =>
      hjNotRoot (forest_root_of_stop_target hj (Finset.mem_biUnion.mpr
        ⟨k, hkS, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hWire⟩⟩))
    obtain ⟨v, hReq⟩ := wire_in_req_of_not_badGates
      (not_badGates_of_not_cutGate fun hc => hkNotStop (cutGate_subset_stopGate _ _ hc)) a
    rw [hWire] at hReq
    have hParentGate := forest_member_gate hParent
    have hParentReq : ((.gate j : Wire n g), b) ∈ req p root parent :=
      hPort ▸ reqCorner_subset_req (reqCorner_mem_of_noncontrolling hb hParentGate.2.1
        hParentGate.2.2 port)
    have hParentNoRep := stopGate_not_hasRepeat hParentGate.1
    by_cases hv : v = b
    · subst v
      rwa [← req_unique_parent hParentNoRep hParentReq hReq]
    · obtain rfl : v = !b := by cases b <;> cases v <;> simp_all
      have hjOpp : NeedCorner p root (!b) (.gate j, !b) := by
        have hSame := needCorner_eq_cornerValue hb hj.2.2
        cases b <;> rcases Finset.mem_union.mp hReq with hF | hT
        · cases (needCorner_eq_cornerValue hb (needCorner_child_of_reqCorner hF)).trans hSame.symm
        · exact needCorner_child_of_reqCorner hT
        · exact needCorner_child_of_reqCorner hF
        · cases (needCorner_eq_cornerValue hb (needCorner_child_of_reqCorner hT)).trans hSame.symm
      have hjGood := forestGate_goodDual hj hjOpp
      obtain ⟨u, huGood, _, huNotCut, _, _, hDualChild⟩ : ∃ u, segEdge p root u j := by
        by_contra hNoParent
        exact hjNotRoot (forest_root_of_dual_top hj hjGood
          (forest_nonroot_not_cut hj hjNotRoot) hNoParent)
      have hEqParent : parent = u := req_unique_parent hParentNoRep hParentReq
        (hDualChild ▸ reqCorner_subset_req (dualChild_req_at hb huGood))
      have hEqOther : u = k :=
        req_unique_parent (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode huNotCut))
          (hDualChild ▸ reqCorner_subset_req
            (dualChild_req_at (b := !b) (by cases b <;> assumption) huGood)) hReq
      rwa [← hEqOther, ← hEqParent]

private theorem forest_root_of_segment_parent {p : Program signature n g} {root : Wire n g}
    {b : Bool} (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k j : Fin g} (hk : forestGate p root b k) (hRoot : k ∉ forestRoots p root b)
    (hjG : j ∈ goodDual p root) (hjOp : (p.lines j).op = segmentOp b)
    (hjReq : (.gate k, b) ∈ reqCorner p root b j)
    (hjCount : (reqCorner p root b j).card ≤ 1) : False := by
  have hb : cornerValue p b root = true := by cases b <;> assumption
  have he : (.gate k : Wire n g) = dualChild p j :=
    congrArg Prod.fst (Finset.card_le_one.mp hjCount _ hjReq _ (dualChild_req_at hb hjG))
  have hOpp := needCorner_child_of_reqCorner
    (he.symm ▸ dualChild_req_at (b := !b) (by cases b <;> assumption) hjG)
  refine hRoot (forest_root_of_dual_top hk (forestGate_goodDual hk hOpp)
    (forest_nonroot_not_cut hk hRoot) ?_)
  rintro ⟨u, hEdge⟩
  have hEq := req_unique_parent (cutGate_not_hasRepeat (not_cutGate_of_not_cutNode hEdge.2.2.1))
    (reqCorner_subset_req (hEdge.2.2.2.2.2 ▸ dualChild_req_at hb hEdge.1))
    (reqCorner_subset_req hjReq)
  have hOps := hEdge.2.2.2.2.1.trans hk.2.1
  rw [hEq, hjOp] at hOps
  cases b <;> cases hOps

open scoped Classical in
private theorem exists_forest_member {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : forestGate p root b k) :
    ∃ r ∈ forestRoots p root b, ForestMember p root b r k := by
  induction hd : g - k.val using Nat.strong_induction_on generalizing k with
  | ind d ih =>
    by_cases hRoot : k ∈ forestRoots p root b
    · exact ⟨k, hRoot, ForestMember.self hRoot⟩
    · have hNotRoot : (.gate k : Wire n g) ≠ root := by
        rintro rfl
        cases b
        · have hVal := (needCorner_eq_cornerValue h0 hk.2.2).symm
          simp [h0] at hVal
        · exact (not_s0_s1_of_not_badFlip (not_badFlip_of_not_cutGate
            fun h => hk.1 (cutGate_subset_stopGate _ _ h))).2.1 NeedCorner.output
      obtain ⟨j, hjNeed, hjReq⟩ := needCorner_parent_of_ne hk.2.2
        (fun h => hNotRoot (congrArg Prod.fst h))
      obtain ⟨a, ha⟩ := reqCorner_wire hjNeed hjReq
      have hjNotStop : j ∉ StopGate p root := fun h =>
        hRoot (forest_root_of_stop_target hk (Finset.mem_biUnion.mpr
          ⟨j, h, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩⟩))
      have hFlip := not_badFlip_of_not_cutGate (fun h => hjNotStop (cutGate_subset_stopGate _ _ h))
      have hjVal : cornerValue p b (.gate j) = b := by
        cases b <;> by_contra hNe
        · exact (not_s0_s1_of_not_badFlip hFlip).2.1
            (by simpa [Bool.eq_true_of_not_eq_false hNe] using hjNeed)
        · exact (not_s0_s1_of_not_badFlip hFlip).2.2
            (by simpa [Bool.eq_false_iff.mpr hNe] using hjNeed)
      have hjN : NeedCorner p root b (.gate j, b) := by simpa only [hjVal] using hjNeed
      by_cases hjOp : (p.lines j).op = branchOp b
      · have hkLt := p.lt_of_lines_wires_eq_gate j a k ha
        obtain ⟨r, hr, hMem⟩ := ih (g - j.val) (hd ▸ Nat.sub_lt_sub_left k.isLt hkLt)
          ⟨hjNotStop, hjOp, hjN⟩ rfl
        exact ⟨r, hr, ForestMember.child hMem hk hRoot ⟨a, ha⟩⟩
      · obtain ⟨hDual, hOp⟩ := dual_gate_of_segment_op h0 h1 hFlip hjN hjOp
        have hGood := goodDual_iff.mpr ⟨hDual, stopGate_not_otherBad hjNotStop⟩
        have hb : cornerValue p b root = true := by cases b <;> assumption
        obtain ⟨_, hSingleton, _⟩ := req_one hb hOp hjN
        exact (forest_root_of_segment_parent h0 h1 hk hRoot hGood hOp hjReq
          (by rw [hSingleton, Finset.card_singleton])).elim

private def Interior (p : Program signature n g) (root : Wire n g) (b : Bool) (k : Fin g) : Prop :=
  ∃ r ∈ forestRoots p root b, ForestMember p root b r k ∧ k ≠ r

private def OutsideInteriors (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  ∀ b, ¬ Interior p root b k

private abbrev GateTraceEq (p : Program signature n g) (x y : BitString n) (k : Fin g) :=
  p.trace interpretation y (.gate k) = p.trace interpretation x (.gate k)

private theorem outside_gate_is_stop {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : OutsideInteriors p root k) (hNoRoot : ∀ b, k ∉ forestRoots p root b) :
    k ∈ StopGate p root := by
  by_contra hNot
  have hMem : ∃ b, forestGate p root b k := by
    rcases four_way_of_not_badFlip h0 h1
        (not_badFlip_of_not_cutGate fun h => hNot (cutGate_subset_stopGate _ _ h)) with
      h | h | h | h
    · exact ⟨true, hNot, h.1, h.2.2⟩
    · exact ⟨false, hNot, h.1, h.2.1⟩
    · exact ⟨true, hNot, h.1, h.2.2⟩
    · exact ⟨false, hNot, h.1, h.2.1⟩
  obtain ⟨b, hb⟩ := hMem
  obtain ⟨r, hr, hkMem⟩ := exists_forest_member h0 h1 hb
  exact (eq_or_ne k r).elim (fun he => hNoRoot b (he ▸ hr)) (fun he => hk b ⟨r, hr, hkMem, he⟩)

private theorem trace_eq_of_forest_rules {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (x y : BitString n)
    (hStop : ∀ k ∈ StopGate p root,
      (∀ a i, (p.lines k).wires a = .input i → y i = x i) ∨ GateTraceEq p x y k)
    (hRoots : ∀ b k, k ∈ forestRoots p root b →
      (∀ j : Fin g, j.val < k.val → OutsideInteriors p root j → GateTraceEq p x y j) →
      GateTraceEq p x y k) :
    p.trace interpretation y root = p.trace interpretation x root := by
  classical
  have hMain (k : Fin g) (hOut : OutsideInteriors p root k) : GateTraceEq p x y k := by
    induction hk : k.val using Nat.strong_induction_on generalizing k with
    | ind m ih =>
      subst hk
      have hPrev (u : Fin g) (hu : u.val < k.val) := ih u.val hu u
      by_cases hRoot : ∃ b, k ∈ forestRoots p root b
      · obtain ⟨b, hr⟩ := hRoot
        exact hRoots b k hr fun u hu huOut => hPrev u hu huOut rfl
      · have hkNoRoot : ∀ b, k ∉ forestRoots p root b := fun b h => hRoot ⟨b, h⟩
        rcases hStop k (outside_gate_is_stop h0 h1 hOut hkNoRoot) with hArgs | hEq
        · rw [GateTraceEq, p.trace_gate, p.trace_gate]
          congr 1
          funext a
          cases hWire : (p.lines k).wires a with
          | input i => simpa using hArgs a i hWire
          | gate u =>
            refine hPrev u (p.lt_of_lines_wires_eq_gate k a u hWire) ?_ rfl
            exact fun b ⟨r, hr, hMem, hNe⟩ =>
              (eq_or_ne k r).elim (fun he => hkNoRoot b (he ▸ hr))
                (fun he => hOut b ⟨r, hr, interior_parent h0 h1 hMem hNe hWire, he⟩)
        · exact hEq
  cases hRoot : root with
  | input i => simp [hRoot] at h0
  | gate k =>
    refine hMain k fun b ⟨r, hr, hMem, hne⟩ => ?_
    have hLt := (ForestMember_le hMem).2 hne
    have hPre := needCorner_precedes_root (forestRoot_is_gate hr).2.2
    rw [hRoot, Wire.toNat_gate, Wire.toNat_gate] at hPre
    omega

private theorem forest_trace_eq_of_input_agreement {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (x y : BitString n) {b : Bool} {r : Fin g} (hr : r ∈ forestRoots p root b)
    (hAgree : ∀ i ∈ forestInputs p root b r, y i = x i)
    (hPrev : ∀ j : Fin g, j.val < r.val → OutsideInteriors p root j → GateTraceEq p x y j) :
    GateTraceEq p x y r := by
  classical
  have hInner (j : Fin g) (hjMem : ForestMember p root b r j) : GateTraceEq p x y j := by
    induction hj : j.val using Nat.strong_induction_on generalizing j with
    | ind m ih =>
      subst hj
      rw [GateTraceEq, p.trace_gate, p.trace_gate]
      congr 1
      funext a
      cases hWire : (p.lines j).wires a with
      | input i =>
        simpa using hAgree i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hjMem, a, hWire⟩)
      | gate u =>
        have huLt := p.lt_of_lines_wires_eq_gate j a u hWire
        by_cases huForest : forestGate p root b u ∧ u ∉ forestRoots p root b
        · exact ih u.val huLt u (ForestMember.child hjMem huForest.1 huForest.2 ⟨a, hWire⟩) rfl
        · refine hPrev u (lt_of_lt_of_le huLt (ForestMember_le hjMem).1) ?_
          intro b' ⟨r', _, hMem, hne⟩
          by_cases hSame : b' = b
          · subst b'
            exact huForest ⟨forest_member_gate hMem,
              by cases hMem <;> first | exact (hne rfl).elim | assumption⟩
          · have hOp := (forest_member_gate hjMem).2.1.symm.trans
              (forest_member_gate (interior_parent h0 h1 hMem hne hWire)).2.1
            cases b <;> cases b' <;> first | exact hSame rfl | cases hOp
  exact hInner r (ForestMember.self hr)

open scoped Classical in
/-- Agreement at the stop gates and absorbing inputs of the forests preserves the output. -/
theorem stopReaders_perturbation_invariant {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (x y : BitString n)
    (hStop : ∀ k ∈ StopGate p root,
      (∀ a i, (p.lines k).wires a = .input i → y i = x i) ∨
      p.trace interpretation y (.gate k) = p.trace interpretation x (.gate k))
    (hForest : ∀ b r, r ∈ forestRoots p root b →
      (∃ i ∈ forestInputs p root b r, x i = !b ∧ y i = !b) ∨
      (∀ i ∈ forestInputs p root b r, y i = x i)) :
    p.trace interpretation y root = p.trace interpretation x root :=
  trace_eq_of_forest_rules h0 h1 x y hStop fun b r hr hPrev =>
    (hForest b r hr).elim
      (fun ⟨_, hi, hx, hy⟩ => (forestInputs_sound hi y hy).trans (forestInputs_sound hi x hx).symm)
      (fun hAgree => forest_trace_eq_of_input_agreement h0 h1 x y hr hAgree hPrev)

end Cslib.MCSP.MonotoneForest
