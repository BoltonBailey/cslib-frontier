/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.TwoCornerStructure
import CslibFrontier.Tactic.FinsetCard
/-!
# Cut gates and dual segments for two-corner circuits

The cut isolates exceptional gates in the two demands. Outside the cut, the dual-child
edges give monochromatic segments. The alternate demand at either corner follows the
side child at eligible segment tops, preserving acceptance while omitting some inputs.

The cut decomposition and segment counts are original to this development.
-/

public section

namespace Cslib.MCSP.MonotoneForest

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.Restrictions Cslib.MCSP.Restrictions.CornerCertificates
open Cslib.MCSP.TwoCornerStructure


variable {n g : ℕ}
/-! ### Helper lemmas on `Op`, arities, and `selectedPins` -/
private theorem op_card_wires_le (op : Op) (wires : Fin (signature.Arity op) → Wire n g) :
    (Finset.univ.image wires).card ≤ 2 := by
  have h1 : (Finset.univ.image wires).card ≤
      (Finset.univ : Finset (Fin (signature.Arity op))).card := Finset.card_image_le
  have h2 : (Finset.univ : Finset (Fin (signature.Arity op))).card = signature.Arity op := by
    simp
  have h3 : signature.Arity op ≤ 2 := by
    cases op <;> simp
  omega
/-- A gate selects at most one pin unless both inputs are needed to certify its value. -/
theorem op_selectedPins_card_le_one (op : Op) (v : Fin (signature.Arity op) → Bool)
    (h : ¬ (op = .and ∧ interpretation op v = true) ∧
      ¬ (op = .or ∧ interpretation op v = false)) :
    (selectedPins op v).card ≤ 1 := by
  cases op with
  | const b => simp [selectedPins]
  | not =>
    have h1 : (selectedPins .not v).card ≤
        (Finset.univ : Finset (Fin (signature.Arity .not))).card := Finset.card_le_univ _
    simpa [signature] using h1
  | and =>
    have hF : interpretation .and v = false :=
      Bool.eq_false_iff.mpr fun hT => h.1 ⟨rfl, hT⟩
    cases h0 : v 0 with
    | false => simp [selectedPins, h0]
    | true =>
      have h1 : v 1 = false := by
        cases h1' : v 1 <;> simp_all [interpretation]
      simp [selectedPins, h0, h1]
  | or =>
    have hT : interpretation .or v = true :=
      Bool.eq_true_of_not_eq_false fun hF => h.2 ⟨rfl, hF⟩
    cases h0 : v 0 with
    | true => simp [selectedPins, h0]
    | false =>
      have h1 : v 1 = true := by
        cases h1' : v 1 <;> simp_all [interpretation]
      simp [selectedPins, h0, h1]
private theorem op_argStates_snd_eq (op : Op) (hOp : op = .and ∨ op = .or)
    (wires : Fin (signature.Arity op) → Wire n g) (v : Fin (signature.Arity op) → Bool)
    {key : Wire n g × Bool}
    (hKey : key ∈ argumentStates op wires v) :
    key.2 = interpretation op v := by
  rcases hOp with rfl | rfl
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hKey
    cases hv0 : v 0 <;> cases hv1 : v 1 <;> fin_cases a <;>
      simp [selectedPins, interpretation, hv0, hv1] at ha ⊢
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hKey
    cases hv0 : v 0 <;> cases hv1 : v 1 <;> fin_cases a <;>
      simp [selectedPins, interpretation, hv0, hv1] at ha ⊢
open scoped Classical in
/-- Every input wire of a non-anomalous gate appears in its two-corner requests. -/
theorem wire_in_req_of_not_badGates {p : Program signature n g} {root : Wire n g}
    {k : Fin g} (hnb : k ∉ badGates p root) (a : Fin (signature.Arity (p.lines k).op)) :
    ∃ v : Bool, ((p.lines k).wires a, v) ∈ req p root k := by
  classical
  have hS := not_bad_structure p root hnb
  have hInj : Function.Injective (p.lines k).wires := by
    intro x y hxy
    by_contra hne
    exact hS.2.2.2 x y hne hxy
  have hCardWires : (Finset.univ.image (p.lines k).wires).card = 2 := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
    rcases hS.1 with hOp | hOp <;> rw [hOp]
  have hSubWires : (req p root k).image Prod.fst ⊆ Finset.univ.image (p.lines k).wires := by
    intro w hw
    obtain ⟨key, hKey, rfl⟩ := Finset.mem_image.mp hw
    rcases Finset.mem_union.mp hKey with hL | hR
    · by_cases hg : NeedCorner p root false (.gate k, cornerValue p false (.gate k))
      · simp only [reqCorner, hg, ite_true, cornerArguments] at hL
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hL
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
      · simp [reqCorner, hg] at hL
    · by_cases hg : NeedCorner p root true (.gate k, cornerValue p true (.gate k))
      · simp only [reqCorner, hg, ite_true, cornerArguments] at hR
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hR
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
      · simp [reqCorner, hg] at hR
  have hSndVal : ∀ key ∈ req p root k, key.2 ∈ valSet p root k := by
    intro key hKey
    have hVal : Need p root (.gate k, key.2) := by
      rcases Finset.mem_union.mp hKey with hL | hR
      · by_cases hg : NeedCorner p root false (.gate k, cornerValue p false (.gate k))
        · simp only [reqCorner, hg, ite_true, cornerArguments] at hL
          have hEq := op_argStates_snd_eq (p.lines k).op hS.1 (p.lines k).wires
            (fun s => cornerValue p false ((p.lines k).wires s)) hL
          rw [← cornerValue_gate] at hEq
          exact Or.inl (hEq ▸ hg)
        · simp [reqCorner, hg] at hL
      · by_cases hg : NeedCorner p root true (.gate k, cornerValue p true (.gate k))
        · simp only [reqCorner, hg, ite_true, cornerArguments] at hR
          have hEq := op_argStates_snd_eq (p.lines k).op hS.1 (p.lines k).wires
            (fun s => cornerValue p true ((p.lines k).wires s)) hR
          rw [← cornerValue_gate] at hEq
          exact Or.inr (hEq ▸ hg)
        · simp [reqCorner, hg] at hR
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hVal⟩
  have hFstGe2 : 2 ≤ ((req p root k).image Prod.fst).card := by
    by_contra hLt
    have hLe1 : ((req p root k).image Prod.fst).card ≤ 1 := by omega
    have hProd : req p root k ⊆ ((req p root k).image Prod.fst) ×ˢ (valSet p root k) := by
      intro key hKey
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨key, hKey, rfl⟩, hSndVal key hKey⟩
    have hCardLe := (Finset.card_le_card hProd).trans_eq (Finset.card_product _ _)
    have hMul : ((req p root k).image Prod.fst).card * (valSet p root k).card ≤
        1 * (valSet p root k).card := Nat.mul_le_mul_right _ hLe1
    omega
  have hEq : (req p root k).image Prod.fst = Finset.univ.image (p.lines k).wires :=
    Finset.eq_of_subset_of_card_le hSubWires (by rw [hCardWires]; exact hFstGe2)
  have hMem : (p.lines k).wires a ∈ (req p root k).image Prod.fst := by
    rw [hEq]; exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  obtain ⟨key, hKey, hFst⟩ := Finset.mem_image.mp hMem
  exact ⟨key.2, hFst ▸ by cases key; exact hKey⟩
/-- A selected pin of a demanded gate contributes its wire and value to the corner requests. -/
theorem corner_arg_mem_reqCorner {p : Program signature n g} {root : Wire n g} {b : Bool}
    {k : Fin g} (hk : NeedCorner p root b (.gate k, cornerValue p b (.gate k)))
    {a : Fin (signature.Arity (p.lines k).op)}
    (ha : a ∈ selectedPins (p.lines k).op (fun s => cornerValue p b ((p.lines k).wires s))) :
    ((p.lines k).wires a, cornerValue p b ((p.lines k).wires a)) ∈ reqCorner p root b k := by
  classical
  simp only [reqCorner, hk, ite_true, cornerArguments]
  exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
/-! ### Cut gates and segment endpoints -/
/-- Wire–value states requested at two or more distinct gates. -/
private noncomputable def repeatStates (p : Program signature n g) (root : Wire n g) :
    Finset (Wire n g × Bool) := open scoped Classical in
  (allArgs p root).filter fun key =>
    2 ≤ (Finset.univ.filter fun k : Fin g => key ∈ req p root k).card
/-- Membership criterion for `repeatStates`: requested by two distinct gates `k1 ≠ k2`. -/
private theorem mem_repeatStates_of_ne {p : Program signature n g} {root : Wire n g}
    {k1 k2 : Fin g} (hne : k1 ≠ k2) {key : Wire n g × Bool}
    (h1 : key ∈ req p root k1) (h2 : key ∈ req p root k2) :
    key ∈ repeatStates p root := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨k1, Finset.mem_univ _, h1⟩, ?_⟩
  have hSub : ({k1, k2} : Finset (Fin g)) ⊆ Finset.univ.filter fun k => key ∈ req p root k := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
  simpa [hne] using Finset.card_le_card hSub
/-- Every repeated state contributes at least once to `shared p root`. -/
private theorem card_repeatStates_le_shared (p : Program signature n g) (root : Wire n g) :
    (repeatStates p root).card ≤ shared p root := by
  classical
  let count (key : Wire n g × Bool) := (Finset.univ.filter fun k : Fin g => key ∈ req p root k).card
  have hSum : ∑ key ∈ allArgs p root, count key = ∑ k : Fin g, (req p root k).card := by
    have h1 : ∑ key ∈ allArgs p root, count key =
        ∑ key ∈ allArgs p root, ∑ k : Fin g, if key ∈ req p root k then 1 else 0 := by
      refine Finset.sum_congr rfl fun key _ => ?_
      dsimp only [count]
      rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hSub : req p root k ⊆ allArgs p root :=
      Finset.subset_biUnion_of_mem _ (Finset.mem_univ k)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSub]
  have hOne : ∀ key ∈ allArgs p root, 1 ≤ count key := by
    intro key hKey
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hKey
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  have hTwo : ∀ key ∈ repeatStates p root, 2 ≤ count key :=
    fun key hKey => (Finset.mem_filter.mp hKey).2
  have hSub : repeatStates p root ⊆ allArgs p root := Finset.filter_subset _ _
  have hSplit := Finset.sum_sdiff hSub (f := count)
  have hRest : (allArgs p root \ repeatStates p root).card ≤
      ∑ key ∈ allArgs p root \ repeatStates p root, count key := by
    calc
      _ = ∑ _key ∈ allArgs p root \ repeatStates p root, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun key hKey => hOne key (Finset.mem_sdiff.mp hKey).1
  have hRep : 2 * (repeatStates p root).card ≤ ∑ key ∈ repeatStates p root, count key := by
    calc
      2 * (repeatStates p root).card = ∑ _key ∈ repeatStates p root, 2 := by
        simp [Finset.sum_const, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hTwo
  have hAllCard : (repeatStates p root).card + (allArgs p root \ repeatStates p root).card =
      (allArgs p root).card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card hSub
  unfold shared
  omega

open scoped Classical in
/-- Gate `k` requests a state belonging to `repeatStates p root`. -/
def HasRepeat (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  ∃ s ∈ req p root k, s ∈ repeatStates p root
open scoped Classical in
/-- Clean dual gate `k` whose `dualChild` is a gate in `otherBad p root`. -/
@[expose] def EnteredByOtherBad (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  k ∈ goodDual p root ∧ ∃ j ∈ otherBad p root, dualChild p k = .gate j
/-- Direct argument wires of a collection of gates. -/
@[expose] noncomputable def gateTargets (p : Program signature n g) (gates : Finset (Fin g)) :
    Finset (Wire n g) :=
  gates.biUnion fun k => Finset.univ.image (p.lines k).wires

/-- Direct argument wires of gates with unused request capacity. -/
private noncomputable abbrev badGatesTargets (p : Program signature n g) (root : Wire n g) :=
  gateTargets p (badGates p root)

open scoped Classical in
/-- NOT gates with unused request capacity (arity one saves one target per gate). -/
@[expose] noncomputable def badNot (p : Program signature n g) (root : Wire n g) : Finset (Fin g) :=
  open scoped Classical in (badGates p root).filter fun m => (p.lines m).op = .not
open scoped Classical in
/-- Base local-anomaly gates: `otherBad` or requesting a repeated state. -/
@[expose] noncomputable def CutGate (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  otherBad p root ∪ Finset.univ.filter (HasRepeat p root)
open scoped Classical in
/-- Stop gates: `CutGate` plus gates whose wires are targeted by `badGates`. -/
@[expose] noncomputable def StopGate (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  CutGate p root ∪
    Finset.univ.filter fun k => (.gate k : Wire n g) ∈ gateTargets p (badGates p root)
open scoped Classical in
/-- Full local cut condition blocking segment membership. -/
@[expose] def CutNode (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  k ∈ StopGate p root ∨ EnteredByOtherBad p root k
open scoped Classical in
/-- Cut endpoints carrying the value requested by the indicated corner. -/
@[expose] noncomputable def cornerCutNodes (p : Program signature n g) (root : Wire n g) (b :
    Bool) :
    Finset (Fin g) :=
  Finset.univ.filter fun k => CutNode p root k ∧ cornerValue p b (.gate k) = b
open scoped Classical in
/-- These are the only cut endpoints that can be used with both corner values. -/
@[expose] noncomputable def dualCutNodes (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  cornerCutNodes p root false ∩ cornerCutNodes p root true
open scoped Classical in
private theorem cornerCutNodes_subset (p : Program signature n g) (root : Wire n g) (b : Bool) :
    cornerCutNodes p root b ⊆ Finset.univ.filter (CutNode p root) :=
  fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
open scoped Classical in
/-- Counting the cut at both corners charges dual cut gates twice. -/
theorem card_cornerCutNodes_add (p : Program signature n g) (root : Wire n g) :
    (cornerCutNodes p root false).card + (cornerCutNodes p root true).card ≤
      (Finset.univ.filter (CutNode p root)).card + (dualCutNodes p root).card := by
  rw [← Finset.card_union_add_card_inter]
  exact Nat.add_le_add_right (Finset.card_le_card
    (Finset.union_subset (cornerCutNodes_subset p root false)
      (cornerCutNodes_subset p root true))) _
open scoped Classical in
private theorem card_hasRepeat_le (p : Program signature n g) (root : Wire n g) :
    (Finset.univ.filter (HasRepeat p root)).card ≤ 2 * shared p root := by
  classical
  let V := Finset.univ.filter (HasRepeat p root)
  have hInter : ∀ k ∈ V, 1 ≤ (req p root k ∩ repeatStates p root).card := by
    intro k hk
    obtain ⟨s, hs1, hs2⟩ := (Finset.mem_filter.mp hk).2
    exact Finset.card_pos.mpr ⟨s, Finset.mem_inter.mpr ⟨hs1, hs2⟩⟩
  have hMul := mul_card_le_of_inter_req p root V (repeatStates p root) 1 hInter
  have hRep := card_repeatStates_le_shared p root
  rw [one_mul] at hMul
  dsimp only [V] at hMul
  omega
/-- Each gate contributes at most two direct argument wires. -/
theorem card_gateTargets_le (p : Program signature n g) (gates : Finset (Fin g)) :
    (gateTargets p gates).card ≤ 2 * gates.card := by
  calc
    (gateTargets p gates).card ≤ ∑ k ∈ gates, (Finset.univ.image (p.lines k).wires).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ gates, 2 := Finset.sum_le_sum fun k _ => op_card_wires_le _ _
    _ = _ := by simp [Nat.mul_comm]

private theorem card_gateIndices_le (wires : Finset (Wire n g)) :
    (Finset.univ.filter fun k : Fin g => (.gate k : Wire n g) ∈ wires).card ≤ wires.card :=
  Finset.card_le_card_of_injOn Wire.gate (fun _ hk => (Finset.mem_filter.mp hk).2)
    (fun _ _ _ _ h => Wire.gate.inj h)

open scoped Classical in
private theorem card_badGatesTargets_add_badNot_le (p : Program signature n g) (root : Wire n g) :
    (badGatesTargets p root).card + (badNot p root).card ≤ 2 * (badGates p root).card := by
  classical
  have hNotSub : badNot p root ⊆ badGates p root := Finset.filter_subset _ _
  have hSplit : (badNot p root).card + (badGates p root \ badNot p root).card =
      (badGates p root).card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card hNotSub
  have hBound (m : Fin g) : (Finset.univ.image (p.lines m).wires).card ≤
      if m ∈ badNot p root then 1 else 2 := by
    by_cases hm : m ∈ badNot p root
    · simp only [hm, ite_true]
      have hOp : (p.lines m).op = .not := (Finset.mem_filter.mp hm).2
      refine Finset.card_image_le.trans ?_
      simp [hOp]
    · simp only [hm, ite_false]
      exact op_card_wires_le _ _
  have hSplitSum : (∑ m ∈ badGates p root, if m ∈ badNot p root then 1 else 2) =
      (∑ _m ∈ badNot p root, 1) + ∑ _m ∈ badGates p root \ badNot p root, 2 := by
    rw [← Finset.sum_sdiff hNotSub (f := fun m => if m ∈ badNot p root then 1 else 2), add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun m hm => by simp [hm]
    · exact Finset.sum_congr rfl fun m hm => by simp [(Finset.mem_sdiff.mp hm).2]
  have hCalc : (badGatesTargets p root).card + (badNot p root).card ≤
      ((∑ _m ∈ badNot p root, 1) + ∑ _m ∈ badGates p root \ badNot p root, 2) +
        (badNot p root).card := by
    calc
      (badGatesTargets p root).card + (badNot p root).card ≤
          (∑ m ∈ badGates p root, (Finset.univ.image (p.lines m).wires).card) +
            (badNot p root).card := add_le_add Finset.card_biUnion_le le_rfl
      _ ≤ (∑ m ∈ badGates p root, if m ∈ badNot p root then 1 else 2) + (badNot p root).card :=
        add_le_add (Finset.sum_le_sum fun m _ => hBound m) le_rfl
      _ = _ := by rw [hSplitSum]
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hCalc
  omega
open scoped Classical in
/-- Charge an anomaly read by a good dual gate at both corners. -/
theorem card_enteredByOtherBad_le_tight (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    2 * (Finset.univ.filter (EnteredByOtherBad p root)).card ≤
      4 * (badGates p root).card + 5 * shared p root := by
  classical
  let V := Finset.univ.filter (EnteredByOtherBad p root)
  let ST := (dualOtherBad p root).image fun j : Fin g => ((.gate j : Wire n g), true)
  let SF := (dualOtherBad p root).image fun j : Fin g => ((.gate j : Wire n g), false)
  have hST : ST.card ≤ (dualOtherBad p root).card := Finset.card_image_le
  have hSF : SF.card ≤ (dualOtherBad p root).card := Finset.card_image_le
  have hST_bool : ∀ s ∈ ST, s.2 = true := fun s hs => by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs; rfl
  have hSF_bool : ∀ s ∈ SF, s.2 = false := fun s hs => by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs; rfl
  have hMemBoth : ∀ k ∈ V,
      1 ≤ (req p root k ∩ ST).card ∧ 1 ≤ (req p root k ∩ SF).card := by
    intro k hk
    obtain ⟨hkG, j, hjB, hjD⟩ := (Finset.mem_filter.mp hk).2
    have hReqT := dualChild_req_at h1 hkG
    have hReqF := dualChild_req_at h0 hkG
    rw [hjD] at hReqT hReqF
    have hMemT := reqCorner_subset_req hReqT
    have hMemF := reqCorner_subset_req hReqF
    have hjV0 := (needCorner_eq_cornerValue h0 (needCorner_child_of_reqCorner hReqF)).symm
    have hjV1 := (needCorner_eq_cornerValue h1 (needCorner_child_of_reqCorner hReqT)).symm
    have hjDualOB : j ∈ dualOtherBad p root := Finset.mem_filter.mpr ⟨hjB, hjV0, hjV1⟩
    exact ⟨Finset.card_pos.mpr ⟨(.gate j, true),
        Finset.mem_inter.mpr ⟨hMemT, Finset.mem_image.mpr ⟨j, hjDualOB, rfl⟩⟩⟩,
      Finset.card_pos.mpr ⟨(.gate j, false),
        Finset.mem_inter.mpr ⟨hMemF, Finset.mem_image.mpr ⟨j, hjDualOB, rfl⟩⟩⟩⟩
  have hSumT := sum_card_inter_req_le_bool p root true V ST hST_bool
  have hSumF := sum_card_inter_req_le_bool p root false V SF hSF_bool
  have hV_leT : V.card ≤ ∑ k ∈ V, (req p root k ∩ ST).card := by
    calc
      V.card = ∑ _k ∈ V, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun k hk => (hMemBoth k hk).1
  have hV_leF : V.card ≤ ∑ k ∈ V, (req p root k ∩ SF).card := by
    calc
      V.card = ∑ _k ∈ V, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun k hk => (hMemBoth k hk).2
  have hShAdd := sharedBool_add p root
  have hDualOB := card_dualOtherBad_le_tight p root h0 h1
  dsimp only [V] at hV_leT hV_leF hSumT hSumF
  omega
open scoped Classical in
/-- The stop-gate budget counts unary anomalies together with their target wires. -/
theorem card_stopGate_add_badNot_le_tight (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (StopGate p root).card + (badNot p root).card ≤
      11 * (badGates p root).card + 7 * shared p root := by
  classical
  let gateTargets := Finset.univ.filter fun k : Fin g =>
    (.gate k : Wire n g) ∈ badGatesTargets p root
  have hGT : gateTargets.card ≤ (badGatesTargets p root).card :=
    card_gateIndices_le _
  have hU : (StopGate p root).card ≤ (CutGate p root).card + gateTargets.card :=
    Finset.card_union_le ..
  have hCG : (CutGate p root).card ≤ (otherBad p root).card +
      (Finset.univ.filter (HasRepeat p root)).card := Finset.card_union_le ..
  have hOther := card_otherBad_le_tight p root h0 h1
  have hRepeat := card_hasRepeat_le p root
  have hBT := card_badGatesTargets_add_badNot_le p root
  omega
open scoped Classical in
/-- Bound the doubled cut-node and unary-anomaly budgets together. -/
theorem card_cutNode_add_badNot_le_tight (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    2 * (Finset.univ.filter (CutNode p root)).card + 2 * (badNot p root).card ≤
      26 * (badGates p root).card + 19 * shared p root := by
  classical
  have hSub : Finset.univ.filter (CutNode p root) ⊆
      StopGate p root ∪ Finset.univ.filter (EnteredByOtherBad p root) := by
    intro k hk
    rcases (Finset.mem_filter.mp hk).2 with hS | hE
    · exact Finset.mem_union_left _ hS
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩)
  have hU := (Finset.card_le_card hSub).trans (Finset.card_union_le ..)
  have hSG := card_stopGate_add_badNot_le_tight p root h0 h1
  have hEB := card_enteredByOtherBad_le_tight p root h0 h1
  omega
open scoped Classical in
/-- A cut endpoint carrying both corner values is a dual anomaly, a repeat
reader, a target of a bad gate, or a good dual reader of an anomaly. -/
theorem card_dualCutNodes_le (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    2 * (dualCutNodes p root).card ≤
      12 * (badGates p root).card + 13 * shared p root := by
  let repeatedReaders := Finset.univ.filter (HasRepeat p root)
  let targets := Finset.univ.filter fun k : Fin g => (.gate k : Wire n g) ∈ badGatesTargets p root
  let entered := Finset.univ.filter (EnteredByOtherBad p root)
  have hSub : dualCutNodes p root ⊆ dualOtherBad p root ∪ repeatedReaders ∪ targets ∪ entered := by
    intro k hk
    obtain ⟨hf,ht⟩ := Finset.mem_inter.mp hk
    obtain ⟨hc,hf⟩ := (Finset.mem_filter.mp hf).2
    have ht := (Finset.mem_filter.mp ht).2.2
    rcases hc with hStop | hE
    · rcases Finset.mem_union.mp hStop with hCut | hT
      · rcases Finset.mem_union.mp hCut with hOther | hR
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hOther,hf,ht⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hR))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hT)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hE⟩)
  have hTargets : targets.card ≤ (badGatesTargets p root).card :=
    card_gateIndices_le _
  have hDual := card_dualOtherBad_le_tight p root h0 h1
  have hRepeat : repeatedReaders.card ≤ 2 * shared p root := card_hasRepeat_le p root
  have hBadTargets : (badGatesTargets p root).card ≤ 2 * (badGates p root).card :=
    card_gateTargets_le p (badGates p root)
  have hEntered : 2 * entered.card ≤ 4 * (badGates p root).card + 5 * shared p root :=
    card_enteredByOtherBad_le_tight p root h0 h1
  finset_card [dualCutNodes p root, dualOtherBad p root, repeatedReaders, targets, entered]
open scoped Classical in
/-- A gate outside the stop set lies outside the anomaly set. -/
theorem stopGate_not_otherBad {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ StopGate p root) : k ∉ otherBad p root :=
  fun h => hk (Finset.mem_union_left _ (Finset.mem_union_left _ h))
open scoped Classical in
/-- A gate outside the stop set has no repeated request. -/
theorem stopGate_not_hasRepeat {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ StopGate p root) : ¬ HasRepeat p root k :=
  fun h => hk (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
open scoped Classical in
/-- A gate outside the cut set lies outside the anomaly set. -/
theorem cutGate_not_otherBad {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ CutGate p root) : k ∉ otherBad p root :=
  fun h => hk (Finset.mem_union_left _ h)
open scoped Classical in
/-- A gate outside the cut set has no repeated request. -/
theorem cutGate_not_hasRepeat {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ CutGate p root) : ¬ HasRepeat p root k :=
  fun h => hk (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
open scoped Classical in
/-- Every cut gate is a stop gate. -/
theorem cutGate_subset_stopGate (p : Program signature n g) (root : Wire n g) :
    CutGate p root ⊆ StopGate p root := Finset.subset_union_left
open scoped Classical in
/-- A gate outside the cut set is free of flip anomalies. -/
theorem not_badFlip_of_not_cutGate {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ CutGate p root) : k ∉ badFlip p root :=
  not_badFlip_of_not_otherBad (cutGate_not_otherBad hk)
open scoped Classical in
/-- A gate outside the cut set is free of unused-capacity anomalies. -/
theorem not_badGates_of_not_cutGate {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ CutGate p root) : k ∉ badGates p root :=
  (not_s0_s1_of_not_badFlip (not_badFlip_of_not_cutGate hk)).1
open scoped Classical in
/-- A gate outside the full cut is outside the cut-gate set. -/
theorem not_cutGate_of_not_cutNode {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : ¬ CutNode p root k) : k ∉ CutGate p root :=
  fun h => hk (Or.inl (cutGate_subset_stopGate p root h))
open scoped Classical in
/-- A gate outside the full cut is outside the stop set. -/
theorem not_stopGate_of_not_cutNode {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : ¬ CutNode p root k) : k ∉ StopGate p root :=
  fun h => hk (Or.inl h)
open scoped Classical in
/-- A state requested by a gate with no repeat has a unique requesting gate. -/
theorem req_unique_parent {p : Program signature n g} {root : Wire n g}
    {k1 k2 : Fin g} (h1 : ¬ HasRepeat p root k1) {key : Wire n g × Bool}
    (hm1 : key ∈ req p root k1) (hm2 : key ∈ req p root k2) : k1 = k2 := by
  by_contra hne
  exact h1 ⟨key, hm1, mem_repeatStates_of_ne hne hm1 hm2⟩
/-! ### Monochromatic dual segments -/
open scoped Classical in
/-- Clean monochromatic `dualChild` step inside `goodDual` avoiding `CutNode`. -/
@[expose] def segEdge (p : Program signature n g) (root : Wire n g) (k j : Fin g) : Prop :=
  k ∈ goodDual p root ∧ j ∈ goodDual p root ∧
  ¬ CutNode p root k ∧ ¬ CutNode p root j ∧
  (p.lines k).op = (p.lines j).op ∧ dualChild p k = .gate j
/-- Reflexive-transitive closure of `segEdge`. -/
@[expose] def SegAnc (p : Program signature n g) (root : Wire n g) (t k : Fin g) : Prop :=
  Relation.ReflTransGen (segEdge p root) t k
/-- Gate operation at a dual segment top bypassed by the given corner. -/
abbrev segmentOp (b : Bool) : Op := bif b then .or else .and

/-- Tops of the dual segments bypassed from the indicated corner. -/
@[expose] noncomputable def topsAt (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  open scoped Classical in
  (goodDual p root).filter fun k =>
    (p.lines k).op = segmentOp b ∧ ¬ CutNode p root k ∧ ¬ ∃ u, segEdge p root u k

/-- A top is a good dual gate of the segment opcode with no predecessor in the segment. -/
theorem mem_topsAt {p : Program signature n g} {root : Wire n g} {b : Bool} {t : Fin g} :
    t ∈ topsAt p root b ↔ t ∈ goodDual p root ∧ (p.lines t).op = segmentOp b ∧
      ¬ CutNode p root t ∧ ¬ ∃ u, segEdge p root u t := by
  classical
  exact Finset.mem_filter

private theorem segEdge_unique_parent {p : Program signature n g} {root : Wire n g}
    (_h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k1 k2 j : Fin g} (h1E : segEdge p root k1 j) (h2E : segEdge p root k2 j) : k1 = k2 := by
  have hMem1 : ((.gate j : Wire n g), true) ∈ req p root k1 :=
    Finset.mem_union_right _ (h1E.2.2.2.2.2 ▸ (dualChild_req_at h1 h1E.1))
  have hMem2 : ((.gate j : Wire n g), true) ∈ req p root k2 :=
    Finset.mem_union_right _ (h2E.2.2.2.2.2 ▸ (dualChild_req_at h1 h2E.1))
  exact req_unique_parent (stopGate_not_hasRepeat (not_stopGate_of_not_cutNode h1E.2.2.1))
    hMem1 hMem2
/-- A gate reached by segment steps has at most one segment top. -/
theorem segTop_anc_unique {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {b1 b2 : Bool} {t1 t2 k : Fin g}
    (ht1 : t1 ∈ topsAt p root b1) (ht2 : t2 ∈ topsAt p root b2)
    (h1A : SegAnc p root t1 k) (h2A : SegAnc p root t2 k) : t1 = t2 := by
  have h : ∀ a k, SegAnc p root a k → ∀ b, SegAnc p root b k →
      (¬ ∃ u, segEdge p root u a) → (¬ ∃ u, segEdge p root u b) → a = b := by
    intro a k ha
    induction ha with
    | refl =>
      intro b hb hna _
      rcases Relation.ReflTransGen.cases_tail hb with rfl | ⟨c, _, hc⟩
      · rfl
      · exact (hna ⟨c, hc⟩).elim
    | @tail u v _ huv ih =>
      intro b hb hna hnb
      rcases Relation.ReflTransGen.cases_tail hb with rfl | ⟨u2, hu2b, hu2v⟩
      · exact (hnb ⟨u, huv⟩).elim
      · have hEq : u = u2 := segEdge_unique_parent h0 h1 huv hu2v
        subst hEq
        exact ih b hu2b hna hnb
  exact h t1 k h1A t2 h2A (mem_topsAt.mp ht1).2.2.2 (mem_topsAt.mp ht2).2.2.2

/-! ### Alternate corner demands -/
/-- Demand traced from one corner, following the side child through each gate in `S`. -/
inductive AltNeed (p : Program signature n g) (root : Wire n g) (S : Finset (Fin g))
    (b : Bool) : Wire n g → Prop where
  | output : AltNeed p root S b root
  | branchS {k : Fin g} (hk : AltNeed p root S b (.gate k)) (hkS : k ∈ S) :
      AltNeed p root S b (sideChild p k)
  | branchRest {k : Fin g} (hk : AltNeed p root S b (.gate k)) (hkS : k ∉ S)
      {a : Fin (signature.Arity (p.lines k).op)}
      (ha : a ∈ selectedPins (p.lines k).op (fun s => cornerValue p b ((p.lines k).wires s))) :
      AltNeed p root S b ((p.lines k).wires a)

/-- Input coordinates visited by the alternative demand from corner `b`. -/
@[expose] noncomputable def altNeedInputs (p : Program signature n g) (root : Wire n g)
    (S : Finset (Fin g)) (b : Bool) : Finset (Fin n) :=
  open scoped Classical in Finset.univ.filter fun i => AltNeed p root S b (.input i)

/-- An absorbing argument fixes a segment gate to its corner value. -/
theorem segmentOp_eval_of_arg_eq {op : Op} {b : Bool} (hop : op = segmentOp b)
    (v : Fin (signature.Arity op) → Bool) {a : Fin (signature.Arity op)}
    (ha : v a = b) : interpretation op v = b := by
  cases b
  · change op = .and at hop
    subst op
    change (v 0 && v 1) = false
    fin_cases a <;> simp_all
  · change op = .or at hop
    subst op
    change (v 0 || v 1) = true
    fin_cases a <;> simp_all

private theorem altNeed_sound (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    (S : Finset (Fin g)) (b : Bool)
    (hS : ∀ k ∈ S, k ∈ goodDual p root ∧ (p.lines k).op = segmentOp b)
    (y : BitString n) (hAgree : ∀ i ∈ altNeedInputs p root S b, y i = b) :
    p.trace interpretation y root = true := by
  classical
  have hb : cornerValue p b root = true := by cases b <;> assumption
  have hTrace : ∀ w, AltNeed p root S b w → p.trace interpretation y w = cornerValue p b w := by
    intro w
    refine p.wire_induction (P := fun w => AltNeed p root S b w →
      p.trace interpretation y w = cornerValue p b w) ?_ ?_ w
    · intro i hi
      rw [cornerValue_input]
      exact hAgree i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    · intro k ih hk
      by_cases hkS : k ∈ S
      · obtain ⟨hkG, hOp⟩ := hS k hkS
        have hBinary : (p.lines k).op = .and ∨ (p.lines k).op = .or := by
          cases b
          · exact Or.inl hOp
          · exact Or.inr hOp
        have hSide := goodDual_sideChild_cornerValue (b := b) (by cases b <;> assumption) hkG
        obtain ⟨a, ha⟩ := sideChild_is_wire hBinary
        have hArg : AltNeed p root S b ((p.lines k).wires a) := by
          rw [ha]
          exact AltNeed.branchS hk hkS
        have hChild := ih a hArg
        rw [ha, hSide] at hChild
        have hGate : cornerValue p b (.gate k) = b := by
          rw [cornerValue_gate]
          apply segmentOp_eval_of_arg_eq hOp (a := a)
          rwa [ha]
        rw [p.trace_gate, hGate]
        apply segmentOp_eval_of_arg_eq hOp (a := a)
        rwa [ha]
      · rw [p.trace_gate, cornerValue_gate]
        apply agrees_of_selectedPins
        intro a ha
        exact ih a (AltNeed.branchRest hk hkS ha)
  exact (hTrace root AltNeed.output).trans hb

/-! ### Side-child cut paths and dual-chain bounds -/
/-- A wire reaches a cut gate by following selected pins outside the demand at corner `b`. -/
inductive ReachesCut (p : Program signature n g) (root : Wire n g) (b : Bool) : Wire n g → Prop
  where
  | hit {k : Fin g} (hk : k ∈ CutGate p root) : ReachesCut p root b (.gate k)
  | step {k : Fin g} (hNotNeed : ¬ NeedCorner p root b (.gate k, cornerValue p b (.gate k)))
      (hNotCut : k ∉ CutGate p root)
      {a : Fin (signature.Arity (p.lines k).op)}
      (ha : a ∈ selectedPins (p.lines k).op (fun s => cornerValue p b ((p.lines k).wires s)))
      (hChild : ReachesCut p root b ((p.lines k).wires a)) : ReachesCut p root b (.gate k)

private inductive CleanPath (p : Program signature n g) (root : Wire n g) (b : Bool) (m : Fin g) :
    ℕ → Wire n g → Prop where
  | base (hm : m ∈ CutGate p root) : CleanPath p root b m 0 (.gate m)
  | step {d : ℕ} {k : Fin g} {w : Wire n g}
      (hNotNeed : ¬ NeedCorner p root b (.gate k, cornerValue p b (.gate k)))
      (hNotCut : k ∉ CutGate p root)
      (hMem : (w, !b) ∈ reqCorner p root (!b) k)
      (hPrev : CleanPath p root b m d w) : CleanPath p root b m (d + 1) (.gate k)

private theorem other_req_of_cut_path {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hNotN : ¬ NeedCorner p root b (.gate k, cornerValue p b (.gate k)))
    (hNotC : k ∉ CutGate p root) (a : Fin (signature.Arity (p.lines k).op)) :
    ((p.lines k).wires a, !b) ∈ reqCorner p root (!b) k := by
  have hbf := not_badFlip_of_not_cutGate hNotC
  cases b
  · rcases four_way_of_not_badFlip h0 h1 hbf with hDA | hDO | hPA | hPO
    · exact (hNotN ((needCorner_eq_cornerValue h0 hDA.2.1).symm ▸ hDA.2.1)).elim
    · exact (hNotN ((needCorner_eq_cornerValue h0 hDO.2.1).symm ▸ hDO.2.1)).elim
    · exact (pureAND1_children h1 hPA a).1
    · exact (hNotN ((needCorner_eq_cornerValue h0 hPO.2.1).symm ▸ hPO.2.1)).elim
  · rcases four_way_of_not_badFlip h0 h1 hbf with hDA | hDO | hPA | hPO
    · exact (hNotN ((needCorner_eq_cornerValue h1 hDA.2.2).symm ▸ hDA.2.2)).elim
    · exact (hNotN ((needCorner_eq_cornerValue h1 hDO.2.2).symm ▸ hDO.2.2)).elim
    · exact (hNotN ((needCorner_eq_cornerValue h1 hPA.2.2).symm ▸ hPA.2.2)).elim
    · exact (pureOR0_children h0 hPO a).1

private theorem reachesCut_to_cleanPath {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {w : Wire n g} (h : ReachesCut p root b w) : ∃ m d, CleanPath p root b m d w := by
  induction h with
  | @hit k hk => exact ⟨k, 0, .base hk⟩
  | @step k hNotN hNotC a _ _ ih =>
    obtain ⟨m, d, hd⟩ := ih
    exact ⟨m, d + 1, .step hNotN hNotC (other_req_of_cut_path h0 h1 hNotN hNotC a) hd⟩

private theorem cleanPath_unique {p : Program signature n g} {root : Wire n g}
    {b : Bool} {m : Fin g} :
    ∀ d {w1 w2}, CleanPath p root b m d w1 → CleanPath p root b m d w2 → w1 = w2 := by
  intro d
  induction d with
  | zero =>
    intro w1 w2 h1 h2
    cases h1; cases h2; rfl
  | succ d ih =>
    intro w1 w2 h1 h2
    cases h1 with
    | @step _ k1 u1 _ hk1 hr1 hp1 =>
      cases h2 with
      | @step _ k2 u2 _ _ hr2 hp2 =>
        have hu : u1 = u2 := ih hp1 hp2
        subst hu
        have hEq : k1 = k2 := req_unique_parent (cutGate_not_hasRepeat hk1)
          (reqCorner_subset_req hr1) (reqCorner_subset_req hr2)
        subst hEq; rfl

/-- Segment tops excluded from the bypass by a side-child cut. -/
@[expose] noncomputable def badTopsAt (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  open scoped Classical in
  (topsAt p root b).filter fun t => ReachesCut p root b (sideChild p t)

private theorem cleanPath_base_need {p : Program signature n g} {root : Wire n g}
    {b : Bool} {m : Fin g} {d : ℕ} {w : Wire n g} :
    CleanPath p root b m d w → NeedCorner p root (!b) (w, !b) →
      NeedCorner p root (!b) (.gate m, !b)
  | .base _, h => h
  | .step _ _ hMem hPrev, _ => cleanPath_base_need hPrev (needCorner_child_of_reqCorner hMem)

private theorem cleanPath_base_cut {p : Program signature n g} {root : Wire n g}
    {b : Bool} {m : Fin g} {d : ℕ} {w : Wire n g} (h : CleanPath p root b m d w) :
    m ∈ CutGate p root := by
  induction h with
  | base hm => exact hm
  | step _ _ _ _ ih => exact ih

private theorem cleanPath_at_depth {p : Program signature n g} {root : Wire n g}
    {b : Bool} {m : Fin g} {d : ℕ} {w : Wire n g} (h : CleanPath p root b m d w) :
    ∀ kDepth, kDepth < d → ∃ k u,
      ¬ NeedCorner p root b (.gate k, cornerValue p b (.gate k)) ∧
        (u, !b) ∈ reqCorner p root (!b) k ∧ CleanPath p root b m kDepth u := by
  induction h with
  | base _ => intro _ hLt; omega
  | @step d k u hNot _ hReq hPrev ih =>
    intro kDepth hLt
    by_cases hEq : kDepth = d
    · subst kDepth
      exact ⟨k, u, hNot, hReq, hPrev⟩
    · exact ih kDepth (by omega)

private noncomputable def badPathStarts (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  CutGate p root \ (bif b then S0 p root else S1 p root)

private theorem top_side_req {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {t : Fin g} (ht : t ∈ topsAt p root b) :
    (sideChild p t, !b) ∈ reqCorner p root (!b) t := by
  obtain ⟨hg, hop, _, _⟩ := mem_topsAt.mp ht
  have hb : cornerValue p b root = true := by cases b <;> assumption
  have hOpp : cornerValue p (!b) root = true := by cases b <;> assumption
  have hOp : (p.lines t).op = (bif !b then .and else .or) := by cases b <;> exact hop
  have hReq := dual_children_requests hOpp (by simpa only [Bool.not_not] using hb) hOp
    (goodDual_needed hg)
    (by simpa only [Bool.not_not] using goodDual_needed (b := b) hg)
  exact hReq.2.2.2

private theorem top_not_cut_needed {p : Program signature n g} {root : Wire n g} {b : Bool}
    {t : Fin g} (ht : t ∈ topsAt p root b) :
    ¬ CutNode p root t ∧ NeedCorner p root b (.gate t, b) :=
  ⟨(mem_topsAt.mp ht).2.2.1, goodDual_needed (mem_topsAt.mp ht).1⟩

private theorem cleanPath_start_mem {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {t m : Fin g} {d : ℕ} (ht : t ∈ topsAt p root b)
    (hPath : CleanPath p root b m d (sideChild p t)) : m ∈ badPathStarts p root b := by
  classical
  have hNeed := cleanPath_base_need hPath
    (needCorner_child_of_reqCorner (top_side_req h0 h1 ht))
  refine Finset.mem_sdiff.mpr ⟨cleanPath_base_cut hPath, ?_⟩
  cases b
  · intro hm
    have ht := (needCorner_eq_cornerValue h1 hNeed).symm
    have hf := (needCorner_eq_cornerValue h1 (Finset.mem_filter.mp hm).2).symm
    rw [ht] at hf
    cases hf
  · intro hm
    have hf := (needCorner_eq_cornerValue h0 hNeed).symm
    have ht := (needCorner_eq_cornerValue h0 (Finset.mem_filter.mp hm).2).symm
    rw [hf] at ht
    cases ht

private theorem cleanPath_top_unique_of_le {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {a t m : Fin g} {da dt : ℕ} (ha : a ∈ topsAt p root b) (ht : t ∈ topsAt p root b)
    (hA : CleanPath p root b m da (sideChild p a))
    (hT : CleanPath p root b m dt (sideChild p t)) (hle : da ≤ dt) : a = t := by
  have haCut := top_not_cut_needed ha
  have haNoRepeat := cutGate_not_hasRepeat (not_cutGate_of_not_cutNode haCut.1)
  have haReq := top_side_req h0 h1 ha
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · obtain ⟨k, w, hkNot, hkReq, hkPath⟩ := cleanPath_at_depth hT da hlt
    have he := cleanPath_unique da hkPath hA
    rw [he] at hkReq
    have hh := req_unique_parent haNoRepeat (reqCorner_subset_req haReq)
      (reqCorner_subset_req hkReq)
    subst k
    have hb : cornerValue p b root = true := by cases b <;> assumption
    have hSideVal := (needCorner_eq_cornerValue hb haCut.2).symm
    exact (hkNot (by simpa only [hSideVal] using haCut.2)).elim
  · subst dt
    have he := cleanPath_unique da hA hT
    rw [he] at haReq
    exact req_unique_parent haNoRepeat (reqCorner_subset_req haReq)
      (reqCorner_subset_req (top_side_req h0 h1 ht))

private theorem card_badTopsAt_le (p : Program signature n g) (root : Wire n g) (b : Bool)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (badTopsAt p root b).card ≤ (badPathStarts p root b).card := by
  classical
  have hEx : ∀ t ∈ badTopsAt p root b,
      ∃ m, m ∈ badPathStarts p root b ∧ ∃ d, CleanPath p root b m d (sideChild p t) := by
    intro t ht
    obtain ⟨hTop, hReach⟩ := Finset.mem_filter.mp ht
    obtain ⟨m, d, hd⟩ := reachesCut_to_cleanPath h0 h1 hReach
    exact ⟨m, cleanPath_start_mem h0 h1 hTop hd, d, hd⟩
  choose mOf hm using hEx
  refine Finset.card_le_card_of_injective
    (f := fun t => ⟨mOf t t.property, (hm t t.property).1⟩) ?_
  intro ⟨t1, ht1⟩ ⟨t2, ht2⟩ he
  apply Subtype.ext
  have he' : mOf t1 ht1 = mOf t2 ht2 := congrArg Subtype.val he
  obtain ⟨d1, hp1⟩ := (hm t1 ht1).2
  obtain ⟨d2, hp2⟩ := (hm t2 ht2).2
  rw [← he'] at hp2
  have hTop1 := (Finset.mem_filter.mp ht1).1
  have hTop2 := (Finset.mem_filter.mp ht2).1
  rcases le_total d1 d2 with hle | hle
  · exact cleanPath_top_unique_of_le h0 h1 hTop1 hTop2 hp1 hp2 hle
  · exact (cleanPath_top_unique_of_le h0 h1 hTop2 hTop1 hp2 hp1 hle).symm

open scoped Classical in
/-- The discarded tops at both corners share a single cut-gate budget. -/
theorem card_badTopsAt_add_le_tight (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (badTopsAt p root true).card + (badTopsAt p root false).card ≤
      10 * (badGates p root).card + 11 * shared p root := by
  classical
  have hSub (S : Finset (Fin g)) : CutGate p root \ S ⊆
      (otherBad p root \ S) ∪ Finset.univ.filter (HasRepeat p root) := by
    intro k hk
    obtain ⟨hkC, hkS⟩ := Finset.mem_sdiff.mp hk
    rcases Finset.mem_union.mp hkC with hOB | hR
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hOB, hkS⟩)
    · exact Finset.mem_union_right _ hR
  have hP0 := (card_badTopsAt_le p root true h0 h1).trans
    ((Finset.card_le_card (hSub (S0 p root))).trans (Finset.card_union_le ..))
  have hP1 := (card_badTopsAt_le p root false h0 h1).trans
    ((Finset.card_le_card (hSub (S1 p root))).trans (Finset.card_union_le ..))
  have hOB := card_otherBad_sdiff_S0_add_S1_le_tight p root h0 h1
  have hHR := card_hasRepeat_le p root
  omega
/-- Segment tops whose side-child traces allow a corner bypass. -/
@[expose] noncomputable def bypassStarts (p : Program signature n g) (root : Wire n g) (b : Bool) :=
  topsAt p root b \ badTopsAt p root b

private theorem top_side_not_reaches_cut {p : Program signature n g} {root : Wire n g}
    {b : Bool} {k : Fin g} (hk : k ∈ bypassStarts p root b) :
    ¬ ReachesCut p root b (sideChild p k) := by
  classical
  intro hReach
  obtain ⟨hTop, hNot⟩ := Finset.mem_sdiff.mp hk
  apply hNot
  exact Finset.mem_filter.mpr ⟨hTop, hReach⟩

/-- Outside the original corner demand, the bypass trace cannot reach a cut gate. -/
theorem altNeed_disjoint_cut {p : Program signature n g} {root : Wire n g} {b : Bool}
    (hb : cornerValue p b root = true)
    {w : Wire n g} (hw : AltNeed p root (bypassStarts p root b) b w)
    (hNot : ¬ NeedCorner p root b (w, cornerValue p b w)) :
    ¬ ReachesCut p root b w := by
  intro hReach
  induction hw with
  | output => exact hNot (hb.symm ▸ NeedCorner.output)
  | @branchS k _ hkS => exact top_side_not_reaches_cut hkS hReach
  | @branchRest k _ _ a ha ih =>
    have hkNot : ¬ NeedCorner p root b (.gate k, cornerValue p b (.gate k)) :=
      fun hk => hNot (needCorner_child_of_reqCorner (corner_arg_mem_reqCorner hk ha))
    have hkCut : k ∉ CutGate p root := fun hx => ih hkNot (ReachesCut.hit hx)
    exact ih hkNot (ReachesCut.step hkNot hkCut ha hReach)

/-- Strictly below `S` along clean `goodDual` `dualChild` edges. -/
inductive BelowDualChain (p : Program signature n g) (root : Wire n g) (S : Finset (Fin g)) :
    Wire n g → Prop where
  | direct {t : Fin g} (ht : t ∈ S) : BelowDualChain p root S (dualChild p t)
  | step {k : Fin g} (hkPrev : BelowDualChain p root S (.gate k))
      (hkG : k ∈ goodDual p root) (hkC : ¬ CutNode p root k) :
      BelowDualChain p root S (dualChild p k)
private theorem belowChain_parent {p : Program signature n g} {root : Wire n g}
    {b : Bool} {w : Wire n g} (hw : BelowDualChain p root (bypassStarts p root b) w) :
    ∃ k, k ∈ goodDual p root ∧ ¬ CutNode p root k ∧ dualChild p k = w ∧
      (k ∈ bypassStarts p root b ∨ BelowDualChain p root (bypassStarts p root b) (.gate k)) := by
  cases hw with
  | @direct t ht =>
    have hTop := (Finset.mem_sdiff.mp ht).1
    have hg := (mem_topsAt.mp hTop).1
    exact ⟨t, hg, (top_not_cut_needed hTop).1, rfl, Or.inl ht⟩
  | @step k hkPrev hkGood hkCut =>
    exact ⟨k, hkGood, hkCut, rfl, Or.inr hkPrev⟩

/-- The bypass avoids the interiors of the retained dual segments. -/
theorem altNeed_avoids_chain {p : Program signature n g} {root : Wire n g} {b : Bool}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {w : Wire n g} (hw : AltNeed p root (bypassStarts p root b) b w) :
    ¬ BelowDualChain p root (bypassStarts p root b) w := by
  have hb : cornerValue p b root = true := by cases b <;> assumption
  induction hw with
  | output =>
    intro hBelow
    obtain ⟨k, hkGood, _, hEq, _⟩ := belowChain_parent hBelow
    have hReq := dualChild_req_at h0 hkGood
    rw [hEq] at hReq
    have hFalse := needCorner_eq_cornerValue h0 (needCorner_child_of_reqCorner hReq)
    rw [h0] at hFalse
    cases hFalse
  | @branchS k _ hkS ih =>
    intro hBelow
    obtain ⟨j, hjGood, _, he, hjKind⟩ := belowChain_parent hBelow
    have hkTop := (Finset.mem_sdiff.mp hkS).1
    have hkSide := top_side_req h0 h1 hkTop
    have hkNotR := cutGate_not_hasRepeat (not_cutGate_of_not_cutNode (top_not_cut_needed hkTop).1)
    have hjReq := dualChild_req_at (b := !b) (by cases b <;> assumption) hjGood
    rw [he] at hjReq
    have heGate := req_unique_parent hkNotR (reqCorner_subset_req hkSide)
      (reqCorner_subset_req hjReq)
    subst j
    rcases hjKind with _ | hPrev
    · have hnb := (not_s0_s1_of_not_badFlip
        (not_badFlip_of_not_otherBad (goodDual_iff.mp hjGood).2)).1
      exact (dualChild_ne_sideChild hnb) he
    · exact ih hPrev
  | @branchRest k hk hkS a ha ih =>
    intro hBelow
    obtain ⟨j, hjGood, hjCut, he, hjKind⟩ := belowChain_parent hBelow
    have hjNotR := cutGate_not_hasRepeat (not_cutGate_of_not_cutNode hjCut)
    by_cases hkN : NeedCorner p root b (.gate k, cornerValue p b (.gate k))
    · have hjReq := dualChild_req_at (b := b) (by cases b <;> assumption) hjGood
      rw [he] at hjReq
      have hVal := (needCorner_eq_cornerValue hb (needCorner_child_of_reqCorner hjReq)).symm
      have hkReq := corner_arg_mem_reqCorner hkN ha
      rw [hVal] at hkReq
      have hEq := req_unique_parent hjNotR (reqCorner_subset_req hjReq)
        (reqCorner_subset_req hkReq)
      subst j
      rcases hjKind with hInS | hPrev
      · exact hkS hInS
      · exact ih hPrev
    · have hkNotCut : k ∉ CutGate p root := fun hx =>
        altNeed_disjoint_cut hb hk hkN (ReachesCut.hit hx)
      have hkReq := other_req_of_cut_path h0 h1 hkN hkNotCut a
      have hjReq := dualChild_req_at (b := !b) (by cases b <;> assumption) hjGood
      rw [he] at hjReq
      have hEq := req_unique_parent hjNotR (reqCorner_subset_req hjReq)
        (reqCorner_subset_req hkReq)
      subst j
      have hkNeeded := goodDual_needed (b := b) hjGood
      exact hkN (by simpa only [← needCorner_eq_cornerValue hb hkNeeded] using hkNeeded)

/-- Multi-step clean `dualChild` chain inside `goodDual \ CutNode` ending at `z`. -/
private inductive DualSteps (p : Program signature n g) (root : Wire n g) :
    ℕ → Fin g → Wire n g → Prop where
  | zero {k : Fin g} {z : Wire n g} (hkG : k ∈ goodDual p root) (hkC : ¬ CutNode p root k)
      (hChild : dualChild p k = z) : DualSteps p root 0 k z
  | succ {d : ℕ} {k j : Fin g} {z : Wire n g}
      (hkG : k ∈ goodDual p root) (hkC : ¬ CutNode p root k)
      (hChild : dualChild p k = .gate j) (hNext : DualSteps p root d j z) :
      DualSteps p root (d + 1) k z
private theorem dualSteps_unique {p : Program signature n g} {root : Wire n g}
    (_h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) {z : Wire n g} :
    ∀ d {k1 k2 : Fin g}, DualSteps p root d k1 z → DualSteps p root d k2 z → k1 = k2 := by
  intro d
  induction d with
  | zero =>
    intro k1 k2 h1s h2s
    cases h1s with
    | zero hk1G hk1C hc1 =>
      cases h2s with
      | zero hk2G _ hc2 =>
        have hM1 : (z, true) ∈ req p root k1 :=
          Finset.mem_union_right _ (hc1 ▸ (dualChild_req_at h1 hk1G))
        have hM2 : (z, true) ∈ req p root k2 :=
          Finset.mem_union_right _ (hc2 ▸ (dualChild_req_at h1 hk2G))
        exact req_unique_parent (stopGate_not_hasRepeat (not_stopGate_of_not_cutNode hk1C)) hM1 hM2
  | succ d ih =>
    intro k1 k2 h1s h2s
    cases h1s with
    | @succ _ _ j1 _ hk1G hk1C hc1 hn1 =>
      cases h2s with
      | @succ _ _ j2 _ hk2G _ hc2 hn2 =>
        have hj : j1 = j2 := ih hn1 hn2
        subst hj
        have hM1 : ((.gate j1 : Wire n g), true) ∈ req p root k1 :=
          Finset.mem_union_right _ (hc1 ▸ (dualChild_req_at h1 hk1G))
        have hM2 : ((.gate j1 : Wire n g), true) ∈ req p root k2 :=
          Finset.mem_union_right _ (hc2 ▸ (dualChild_req_at h1 hk2G))
        exact req_unique_parent (stopGate_not_hasRepeat (not_stopGate_of_not_cutNode hk1C)) hM1 hM2
private theorem dualSteps_to_belowDualChain {p : Program signature n g} {root : Wire n g}
    {S : Finset (Fin g)} {d : ℕ} {k : Fin g} {z : Wire n g}
    (hkS : k ∈ S) (h : DualSteps p root d k z) : BelowDualChain p root S z := by
  induction d generalizing k with
  | zero =>
    cases h with
    | zero _ _ hc => rw [← hc]; exact BelowDualChain.direct hkS
  | succ d _ =>
    cases h with
    | @succ _ _ j _ _ _ hc hn =>
      have hMid : ∀ (d0 : ℕ) {a : Fin g} {z0 : Wire n g},
          DualSteps p root d0 a z0 → BelowDualChain p root S (.gate a) →
            BelowDualChain p root S z0 := by
        intro d0
        induction d0 with
        | zero =>
          intro a z0 ha hBa
          cases ha with
          | zero haG haC hca => rw [← hca]; exact BelowDualChain.step hBa haG haC
        | succ d0 ih0 =>
          intro a z0 ha hBa
          cases ha with
          | @succ _ _ b _ haG haC hcb hnb =>
            exact ih0 hnb (hcb ▸ BelowDualChain.step hBa haG haC)
      exact hMid d hn (hc ▸ BelowDualChain.direct hkS)
open scoped Classical in
private theorem exists_dualSteps_leaf {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    ∀ m : ℕ, ∀ k : Fin g, k.val ≤ m → k ∈ goodDual p root → ¬ CutNode p root k →
      ∃ d z, DualSteps p root d k z ∧
        ((∃ i, z = .input i) ∨ ∃ c, CutNode p root c ∧ z = .gate c) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k hk hkG hkC
    cases hChild : dualChild p k with
    | input i =>
      exact ⟨0, .input i, DualSteps.zero hkG hkC hChild, Or.inl ⟨i, rfl⟩⟩
    | gate j =>
      by_cases hjC : CutNode p root j
      · exact ⟨0, .gate j, DualSteps.zero hkG hkC hChild, Or.inr ⟨j, hjC, rfl⟩⟩
      · have hjG : j ∈ goodDual p root := by
          have hN0 := needCorner_child_of_reqCorner (dualChild_req_at h0 hkG)
          have hN1 := needCorner_child_of_reqCorner (dualChild_req_at h1 hkG)
          rw [hChild] at hN0 hN1
          have hjNotOB : j ∉ otherBad p root :=
            fun hOB => hkC (Or.inr ⟨hkG, j, hOB, hChild⟩)
          rcases not_otherBad_decomp h0 h1 hjNotOB with hGD | hPA | hPO
          · exact hGD.2
          · exact (hPA.2.1 hN0).elim
          · exact (hPO.2.2 hN1).elim
        have hjLt : j.val < k.val := by
          have hnb := (not_s0_s1_of_not_badFlip
            (not_badFlip_of_not_otherBad (goodDual_iff.mp hkG).2)).1
          have hPre := dualChild_precedes (p := p) (k := k) (not_bad_structure p root hnb).1
          rw [hChild] at hPre
          simpa only [Wire.toNat_gate, Nat.add_lt_add_iff_left] using hPre
        obtain ⟨d, z, hds, hz⟩ := ih j.val (by omega) j le_rfl hjG hjC
        exact ⟨d + 1, z, DualSteps.succ hkG hkC hChild hds, hz⟩
private theorem belowDualChain_mono {p : Program signature n g} {root : Wire n g}
    {S1 S2 : Finset (Fin g)} (hSub : S1 ⊆ S2) {w : Wire n g}
    (h : BelowDualChain p root S1 w) : BelowDualChain p root S2 w := by
  induction h with
  | direct ht => exact BelowDualChain.direct (hSub ht)
  | step _ hkG hkC ih => exact BelowDualChain.step ih hkG hkC
open scoped Classical in
private theorem dualSteps_below_of_lt {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {z : Wire n g} :
    ∀ dB dA (a b : Fin g), dA < dB → DualSteps p root dA a z → DualSteps p root dB b z →
      BelowDualChain p root {b} (.gate a) := by
  intro dB
  induction dB with
  | zero => intro _ _ _ hLt; omega
  | succ d' ih =>
    intro dA a b hLt hA hB
    cases hB with
    | @succ _ _ j _ hbG hbC hbc hnj =>
      have hjG : j ∈ goodDual p root := by cases hnj <;> assumption
      have hjC : ¬ CutNode p root j := by cases hnj <;> assumption
      have hLift : ∀ u, BelowDualChain p root {j} u → BelowDualChain p root {b} u := by
        intro u hu
        induction hu with
        | direct hjMem =>
          rw [Finset.mem_singleton] at hjMem
          subst hjMem
          exact BelowDualChain.step
            (hbc ▸ BelowDualChain.direct (Finset.mem_singleton_self b)) hjG hjC
        | step _ hmG hmC ihU => exact BelowDualChain.step ihU hmG hmC
      by_cases hEq : dA = d'
      · subst hEq
        have haEqJ : a = j := dualSteps_unique h0 h1 dA hA hnj
        subst haEqJ
        exact hbc ▸ BelowDualChain.direct (Finset.mem_singleton_self b)
      · exact hLift _ (ih dA a j (by omega) hA hnj)
open scoped Classical in
/-- An alternative corner certificate of a sparse function omits at most B inputs. -/
theorem card_altNeed_compl_le_of_sparse {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true)
    (S : Finset (Fin c.size)) (b : Bool)
    (hS : ∀ k ∈ S, k ∈ goodDual c.program (c.outputs 0) ∧
      (c.program.lines k).op = segmentOp b) :
    (Finset.univ \ altNeedInputs c.program (c.outputs 0) S b).card ≤ B := by
  let p := c.program
  let root := c.outputs 0
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  refine card_univ_sdiff_le_of_accepts_agreeing hSparse (fun _ => b)
    (altNeedInputs p root S b) (fun x hx => ?_)
  have hTrace := altNeed_sound p root h0 h1 S b hS x hx
  change c.eval interpretation x 0 = true at hTrace
  rwa [hc] at hTrace

private theorem dualSteps_endpoint_values {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {d : ℕ} {k : Fin g} {w : Wire n g} (h : DualSteps p root d k w) :
    cornerValue p false w = false ∧ cornerValue p true w = true := by
  induction h with
  | zero hk _ hw =>
    have hf := dualChild_req_at h0 hk
    have ht := dualChild_req_at h1 hk
    rw [hw] at hf ht
    exact ⟨(needCorner_eq_cornerValue h0 (needCorner_child_of_reqCorner hf)).symm,
      (needCorner_eq_cornerValue h1 (needCorner_child_of_reqCorner ht)).symm⟩
  | succ _ _ _ _ ih => exact ih

open scoped Classical in
/-- Visited segment tops charge at most B omitted inputs plus the dual cut gates. -/
theorem card_segment_hits {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) (b : Bool) :
    let p := c.program
    let root := c.outputs 0
    let S := bypassStarts p root b
    (S.filter fun t => AltNeed p root S b (.gate t)).card ≤ B + (dualCutNodes p root).card := by
  classical
  intro p root S
  have h0 : cornerValue p false root = true := (congrFun (hc (fun _ => false)) 0).trans hf0
  have h1 : cornerValue p true root = true := (congrFun (hc (fun _ => true)) 0).trans hf1
  let sHit := S.filter fun t => AltNeed p root S b (.gate t)
  have hEx : ∀ t ∈ sHit, ∃ d z, DualSteps p root d t z ∧
      ((∃ i, z = .input i) ∨ ∃ c0, CutNode p root c0 ∧ z = .gate c0) := by
    intro t ht
    have hTop := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1
    have hg := (mem_topsAt.mp hTop).1
    exact exists_dualSteps_leaf h0 h1 t.val t le_rfl hg (top_not_cut_needed hTop).1
  choose dOf zOf hDZ using fun t (ht : t ∈ sHit) => hEx t ht
  let cutSet := dualCutNodes p root
  let dropped := Finset.univ \ altNeedInputs p root S b
  let targ := dropped.image Wire.input ∪ cutSet.image Wire.gate
  have hMaps : ∀ t (ht : t ∈ sHit), zOf t ht ∈ targ := by
    intro t ht
    obtain ⟨hds, hLeaf⟩ := hDZ t ht
    have hBelow := dualSteps_to_belowDualChain (Finset.mem_filter.mp ht).1 hds
    have hNotAlt := fun hA => altNeed_avoids_chain h0 h1 hA hBelow
    rcases hLeaf with ⟨i, hi⟩ | ⟨c0, hc0, hEqc⟩
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨i, ?_, hi.symm⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiAlt =>
        hNotAlt (hi ▸ (Finset.mem_filter.mp hiAlt).2)⟩
    · apply Finset.mem_union_right
      obtain ⟨hf,ht⟩ := dualSteps_endpoint_values h0 h1 hds
      rw [hEqc] at hf ht
      exact Finset.mem_image.mpr ⟨c0, Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc0,hf⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc0,ht⟩⟩, hEqc.symm⟩
  have hCardLe : sHit.card ≤ targ.card := by
    refine Finset.card_le_card_of_injective
      (f := fun t => ⟨zOf t t.property, hMaps t t.property⟩) ?_
    intro ⟨t1, ht1⟩ ⟨t2, ht2⟩ hEq
    apply Subtype.ext
    have hEq' : zOf t1 ht1 = zOf t2 ht2 := congrArg Subtype.val hEq
    obtain ⟨hds1, _⟩ := hDZ t1 ht1
    obtain ⟨hds2, _⟩ := hDZ t2 ht2
    rw [← hEq'] at hds2
    rcases lt_trichotomy (dOf t1 ht1) (dOf t2 ht2) with hlt | heq | hgt
    · have hB := belowDualChain_mono (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp ht2).1)
        (dualSteps_below_of_lt h0 h1 _ _ t1 t2 hlt hds1 hds2)
      exact False.elim (altNeed_avoids_chain h0 h1 (Finset.mem_filter.mp ht1).2 hB)
    · exact dualSteps_unique h0 h1 (dOf t1 ht1) hds1 (heq ▸ hds2)
    · have hB := belowDualChain_mono (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp ht1).1)
        (dualSteps_below_of_lt h0 h1 _ _ t2 t1 hgt hds2 hds1)
      exact False.elim (altNeed_avoids_chain h0 h1 (Finset.mem_filter.mp ht2).2 hB)
  have hDropLe : dropped.card ≤ B :=
    card_altNeed_compl_le_of_sparse c hc hSparse hf0 hf1 S b (fun _ ht => by
      obtain ⟨hg, hop, _, _⟩ := mem_topsAt.mp (Finset.mem_sdiff.mp ht).1
      exact ⟨hg, hop⟩)
  change sHit.card ≤ B + cutSet.card
  finset_card [dropped.image Wire.input, cutSet.image Wire.gate]

end Cslib.MCSP.MonotoneForest
