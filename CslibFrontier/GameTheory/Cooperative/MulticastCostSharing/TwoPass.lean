/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Cooperative.MulticastCostSharing.Basic
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.Data.Finset.Update
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distributed `2`-Pass Tree Algorithm for the Marginal Cost (`MC`) Mechanism

Exact `2`-messages-per-link distributed tree algorithm computing `MC` receiver selection and VCG
payments ([FeigenbaumPapadimitriouShenker2001]; [FeigenbaumSchapiraShenker2007], Figures
14.1–14.2 and Exercise 14.3).

## Main definitions

* `Cslib.GameTheory.MulticastInstance.nodeWelfare`,
  `Cslib.GameTheory.MulticastInstance.subtreeSurplus`,
  `Cslib.GameTheory.MulticastInstance.upMsg`: bottom-up pass quantities and upward link message.
* `Cslib.GameTheory.MulticastInstance.topDownActive`,
  `Cslib.GameTheory.MulticastInstance.topDownThreshold`,
  `Cslib.GameTheory.MulticastInstance.twoPassReceivers`,
  `Cslib.GameTheory.MulticastInstance.twoPassPayment`: top-down pass messages, receiver set, and
  VCG payments.

## Main results

* `Cslib.GameTheory.MulticastInstance.nodeWelfare_root_eq_maxNetWelfare`: root bottom-up welfare
  equals `maxNetWelfare b`.
* `Cslib.GameTheory.MulticastInstance.twoPassReceivers_eq_mcReceivers`: `twoPassReceivers b` equals
  `mcReceivers b`.
* `Cslib.GameTheory.MulticastInstance.twoPassPayment_eq_mcMechanism_payment`: `twoPassPayment b`
  equals `mcMechanism.payment b`.

## References

* [J. Feigenbaum, C. H. Papadimitriou, S. Shenker, *Sharing the Cost of Multicast
  Transmissions*][FeigenbaumPapadimitriouShenker2001]
* [J. Feigenbaum, M. Schapira, S. Shenker, *Distributed Algorithmic Mechanism
  Design*][FeigenbaumSchapiraShenker2007]
-/

public section

namespace Cslib.GameTheory

open Finset
open scoped RootedTree

namespace MulticastInstance

section TwoPass

variable {V A : Type*} [Fintype V] [DecidableEq V] (M : MulticastInstance V A)

private theorem bottomUp_ind (P : V → Prop)
    (hstep : ∀ v, (∀ c ∈ M.tree.children v, P c) → P v) (u : V) : P u := by
  suffices h : ∀ rem v, M.tree.maxDepth + 1 - M.tree.depth v ≤ rem → P v from h _ u le_rfl
  intro rem
  induction rem with
  | zero =>
    intro v hrem
    grind
  | succ rem ih =>
    exact fun v hrem => hstep v fun c hc => ih c (by grind)

omit [Fintype V] [DecidableEq V] in
private theorem topDown_ind (P : V → Prop) (hroot : P M.tree.root)
    (hstep : ∀ v, v ≠ M.tree.root → P (M.tree.parent v) → P v) (u : V) : P u := by
  classical
  suffices h : ∀ d v, M.tree.depth v = d → P v from h _ u rfl
  intro d
  induction d with
  | zero => exact fun v hd => M.tree.depth_eq_zero_iff.mp hd ▸ hroot
  | succ d ih => exact fun v hd => hstep v (by grind) (ih (M.tree.parent v) (by grind))

private theorem isAncestor_of_mem_children {u c : V} (hc : c ∈ M.tree.children u) :
    M.tree.IsAncestor u c :=
  (M.tree.mem_children.mp hc).2 ▸ M.tree.isAncestor_parent_self c

/-- Per-node contribution `(∑ i ∈ R with loc i = v, b i) - edgeCost v` (when active) to net
welfare. Summing over `subtreeNodes u` gives the exact subtree net welfare. -/
private def nodeContrib (b : A → ℝ) (R : Finset A) (v : V) : ℝ :=
  (∑ i ∈ R with M.loc i = v, b i) -
    if ∃ i ∈ R, M.tree.IsAncestor v (M.loc i) then M.edgeCost v else 0

private def localNetWelfare (b : A → ℝ) (u : V) (R : Finset A) : ℝ :=
  ∑ v ∈ M.tree.subtreeNodes u, M.nodeContrib b R v

private theorem localNetWelfare_root (b : A → ℝ) (R : Finset A) :
    M.localNetWelfare b M.tree.root R = M.netWelfare b R := by
  rw [localNetWelfare, M.tree.subtreeNodes_root, M.netWelfare_apply,
    M.toCostSharingGame_cost_eq_sum]
  simp only [nodeContrib, Finset.sum_sub_distrib, Finset.sum_fiberwise]

private theorem localNetWelfare_eq_zero_of_empty {b : A → ℝ} {u : V} {R : Finset A}
    (h : (R.filter fun i => M.loc i ∈ M.tree.subtreeNodes u) = ∅) :
    M.localNetWelfare b u R = 0 :=
  Finset.sum_eq_zero fun v hv => by
    have huv := M.tree.mem_subtreeNodes.mp hv
    have hnone : ∀ i ∈ R, ¬ M.tree.IsAncestor v (M.loc i) := fun i hi hvi =>
      Finset.notMem_empty i (h ▸ Finset.mem_filter.mpr
        ⟨hi, M.tree.mem_subtreeNodes.mpr (huv.trans hvi)⟩)
    have hres : (R.filter fun i => M.loc i = v) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun i hi =>
        hnone i (Finset.mem_filter.mp hi).1 ((Finset.mem_filter.mp hi).2 ▸ M.tree.isAncestor_refl v)
    simp [nodeContrib, hres, show ¬ ∃ i ∈ R, M.tree.IsAncestor v (M.loc i) from
      fun ⟨i, hi, hvi⟩ => hnone i hi hvi]

private theorem localNetWelfare_decomp {b : A → ℝ} {u : V} {R : Finset A}
    (hne : (R.filter fun i => M.loc i ∈ M.tree.subtreeNodes u).Nonempty) :
    M.localNetWelfare b u R =
      (∑ i ∈ R with M.loc i = u, b i) +
        (∑ c ∈ M.tree.children u, M.localNetWelfare b c R) - M.edgeCost u := by
  have hu : ∃ i ∈ R, M.tree.IsAncestor u (M.loc i) :=
    let ⟨i, hi⟩ := hne
    ⟨i, (Finset.mem_filter.mp hi).1, M.tree.mem_subtreeNodes.mp (Finset.mem_filter.mp hi).2⟩
  rw [localNetWelfare, M.tree.subtreeNodes_eq_insert_biUnion u,
    Finset.sum_insert (M.tree.notMem_biUnion_children_subtreeNodes u),
    Finset.sum_biUnion (M.tree.pairwiseDisjoint_children_subtreeNodes u)]
  simp only [nodeContrib, hu, ↓reduceIte]
  change _ + ∑ c ∈ M.tree.children u, M.localNetWelfare b c R = _
  ring

section FintypeAgentsOnly

variable [Fintype A]

/-- **Pass 1 (bottom-up) node welfare** `nodeWelfare b u`: sum of nonnegative resident bids at `u`
plus incoming nonnegative child surplus messages `max 0 (nodeWelfare b c - edgeCost c)`
([FeigenbaumPapadimitriouShenker2001]; [FeigenbaumSchapiraShenker2007]). -/
noncomputable def nodeWelfare (b : A → ℝ) (u : V) : ℝ :=
  (∑ i : A with M.loc i = u, max (b i) 0) +
    ∑ c ∈ (M.tree.children u).attach, max 0 (nodeWelfare b c.val - M.edgeCost c.val)
termination_by M.tree.maxDepth + 1 - M.tree.depth u
decreasing_by
  have := c.property
  grind

/-- Net surplus `nodeWelfare b u - edgeCost u` of the subtree rooted at `u` (including link `u`). -/
noncomputable def subtreeSurplus (b : A → ℝ) (u : V) : ℝ :=
  M.nodeWelfare b u - M.edgeCost u

theorem subtreeSurplus_eq (b : A → ℝ) (u : V) :
    M.subtreeSurplus b u = M.nodeWelfare b u - M.edgeCost u := by
  rfl

/-- **Pass 1 upward message** `max 0 (subtreeSurplus b u)` sent along link `(parent u ← u)`. -/
noncomputable def upMsg (b : A → ℝ) (u : V) : ℝ :=
  max 0 (M.subtreeSurplus b u)

theorem upMsg_eq (b : A → ℝ) (u : V) : M.upMsg b u = max 0 (M.subtreeSurplus b u) := by
  rfl

theorem nodeWelfare_eq (b : A → ℝ) (u : V) :
    M.nodeWelfare b u =
      (∑ i : A with M.loc i = u, max (b i) 0) + ∑ c ∈ M.tree.children u, M.upMsg b c := by
  conv_lhs => unfold nodeWelfare
  rw [Finset.sum_attach _ (fun c => max 0 (M.nodeWelfare b c - M.edgeCost c))]
  rfl

theorem nodeWelfare_nonneg (b : A → ℝ) (u : V) : 0 ≤ M.nodeWelfare b u := by
  rw [M.nodeWelfare_eq]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _)
    (Finset.sum_nonneg fun _ _ => le_max_left _ _)

theorem subtreeSurplus_root (b : A → ℝ) :
    M.subtreeSurplus b M.tree.root = M.nodeWelfare b M.tree.root := by
  simp [subtreeSurplus, M.edgeCost_root]

theorem upMsg_root (b : A → ℝ) : M.upMsg b M.tree.root = M.nodeWelfare b M.tree.root := by
  rw [upMsg, M.subtreeSurplus_root, max_eq_right (M.nodeWelfare_nonneg b M.tree.root)]

private theorem localNetWelfare_le_subtreeSurplus_and_upMsg {b : A → ℝ} (hb : ∀ i, 0 ≤ b i)
    (u : V) (R : Finset A) :
    ((R.filter fun i => M.loc i ∈ M.tree.subtreeNodes u).Nonempty →
        M.localNetWelfare b u R ≤ M.subtreeSurplus b u) ∧
      M.localNetWelfare b u R ≤ M.upMsg b u := by
  refine M.bottomUp_ind
    (fun v => ((R.filter fun i => M.loc i ∈ M.tree.subtreeNodes v).Nonempty →
        M.localNetWelfare b v R ≤ M.subtreeSurplus b v) ∧ M.localNetWelfare b v R ≤ M.upMsg b v)
    (fun v ih => ?_) u
  have hne_case : (R.filter fun i => M.loc i ∈ M.tree.subtreeNodes v).Nonempty →
      M.localNetWelfare b v R ≤ M.subtreeSurplus b v := fun hne => by
    classical
    rw [M.localNetWelfare_decomp hne, subtreeSurplus, M.nodeWelfare_eq]
    have hres : (∑ i ∈ R with M.loc i = v, b i) ≤ ∑ i : A with M.loc i = v, max (b i) 0 :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.subset_univ _)) fun i _ _ => hb i).trans
        (Finset.sum_le_sum fun _ _ => le_max_left _ 0)
    linarith [Finset.sum_le_sum fun c hc => (ih c hc).2]
  exact ⟨hne_case, (R.filter fun i => M.loc i ∈ M.tree.subtreeNodes v).eq_empty_or_nonempty.elim
    (fun h => (M.localNetWelfare_eq_zero_of_empty h).trans_le (le_max_left 0 _))
    (fun h => (hne_case h).trans (le_max_right 0 _))⟩

/-- **Pass 2 (top-down) activation bit** `topDownActive b u`: `true` at `root`, and propagated from
`parent u` to `u` iff `0 ≤ subtreeSurplus b u`. -/
noncomputable def topDownActive (b : A → ℝ) (u : V) : Bool :=
  if _h : u = M.tree.root then true
  else topDownActive b (M.tree.parent u) && decide (0 ≤ M.subtreeSurplus b u)
termination_by M.tree.depth u
decreasing_by exact M.tree.depth_parent_lt _h

/-- **Pass 2 (top-down) bottleneck surplus** `topDownThreshold b u : Option ℝ`: `none` at `root`,
and `min` of `subtreeSurplus` over all non-root ancestors along `(root → u)`. -/
noncomputable def topDownThreshold (b : A → ℝ) (u : V) : Option ℝ :=
  if _h : u = M.tree.root then none
  else
    match topDownThreshold b (M.tree.parent u) with
    | none => some (M.subtreeSurplus b u)
    | some m => some (min m (M.subtreeSurplus b u))
termination_by M.tree.depth u
decreasing_by exact M.tree.depth_parent_lt _h

@[simp]
theorem topDownActive_root (b : A → ℝ) : M.topDownActive b M.tree.root = true := by
  unfold topDownActive
  simp

theorem topDownActive_of_ne_root (b : A → ℝ) {u : V} (hu : u ≠ M.tree.root) :
    M.topDownActive b u =
      (M.topDownActive b (M.tree.parent u) && decide (0 ≤ M.subtreeSurplus b u)) := by
  conv_lhs => unfold topDownActive
  simp only [hu, ↓reduceDIte]

@[simp]
theorem topDownThreshold_root (b : A → ℝ) : M.topDownThreshold b M.tree.root = none := by
  unfold topDownThreshold
  simp

theorem topDownThreshold_of_ne_root (b : A → ℝ) {u : V} (hu : u ≠ M.tree.root) :
    M.topDownThreshold b u =
      match M.topDownThreshold b (M.tree.parent u) with
      | none => some (M.subtreeSurplus b u)
      | some m => some (min m (M.subtreeSurplus b u)) := by
  conv_lhs => unfold topDownThreshold
  simp only [hu, ↓reduceDIte]
  rfl

theorem topDownActive_eq_true_iff (b : A → ℝ) (u : V) :
    M.topDownActive b u = true ↔
      ∀ w, M.tree.IsAncestor w u → w ≠ M.tree.root → 0 ≤ M.subtreeSurplus b w := by
  refine M.topDown_ind
    (fun v => M.topDownActive b v = true ↔
      ∀ w, M.tree.IsAncestor w v → w ≠ M.tree.root → 0 ≤ M.subtreeSurplus b w)
    ?_ (fun v hv ih => ?_) u
  · rw [M.topDownActive_root]
    exact ⟨fun _ w hw hne => absurd (hw.antisymm (M.tree.isAncestor_root w)) hne, fun _ => rfl⟩
  · rw [M.topDownActive_of_ne_root b hv, Bool.and_eq_true, decide_eq_true_eq, ih]
    exact ⟨fun ⟨hp, hs⟩ w hw hne => hw.eq_or_isAncestor_parent.elim (fun h => h ▸ hs)
        fun ⟨_, hwp⟩ => hp w hwp hne,
      fun hall => ⟨fun w hwp => hall w (hwp.trans (M.tree.isAncestor_parent_self v)),
        hall v (M.tree.isAncestor_refl v) hv⟩⟩

/-- Receiver set selected locally at each node by the `2`-pass algorithm. -/
noncomputable def twoPassReceivers (b : A → ℝ) : Finset A :=
  Finset.univ.filter fun i => M.topDownActive b (M.loc i) = true

@[simp]
theorem mem_twoPassReceivers {b : A → ℝ} {i : A} :
    i ∈ M.twoPassReceivers b ↔ M.topDownActive b (M.loc i) = true :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

/-- Payment computed locally at each node by the `2`-pass algorithm. -/
noncomputable def twoPassPayment (b : A → ℝ) (i : A) : ℝ :=
  if M.topDownActive b (M.loc i) = true then
    match M.topDownThreshold b (M.loc i) with
    | none => 0
    | some m => max 0 (b i - m)
  else 0

theorem twoPassPayment_eq (b : A → ℝ) (i : A) :
    M.twoPassPayment b i =
      if M.topDownActive b (M.loc i) = true then
        match M.topDownThreshold b (M.loc i) with
        | none => 0
        | some m => max 0 (b i - m)
      else 0 := by
  rfl

private theorem localNetWelfare_twoPassReceivers_eq_subtreeSurplus
    {b : A → ℝ} (hb : ∀ i, 0 ≤ b i) (u : V) :
    M.topDownActive b u = true →
      M.localNetWelfare b u (M.twoPassReceivers b) = M.subtreeSurplus b u := by
  set R₂ := M.twoPassReceivers b
  refine M.bottomUp_ind
    (fun v => M.topDownActive b v = true → M.localNetWelfare b v R₂ = M.subtreeSurplus b v)
    (fun v ih hact_v => ?_) u
  have hsurp_nn : 0 ≤ M.subtreeSurplus b v := (eq_or_ne v M.tree.root).elim
    (fun hv => hv ▸ (M.subtreeSurplus_root b).symm ▸ M.nodeWelfare_nonneg b _)
    (((M.topDownActive_eq_true_iff b v).mp hact_v) v (M.tree.isAncestor_refl v))
  have hch_eq : ∀ c ∈ M.tree.children v, M.localNetWelfare b c R₂ = M.upMsg b c := fun c hc => by
    obtain ⟨hc_ne, hpc⟩ := M.tree.mem_children.mp hc
    by_cases hsc : 0 ≤ M.subtreeSurplus b c
    · have hact_c : M.topDownActive b c = true := by
        rw [M.topDownActive_of_ne_root b hc_ne, hpc, hact_v]
        simpa using hsc
      rw [ih c hc hact_c, upMsg, max_eq_right hsc]
    · rw [M.localNetWelfare_eq_zero_of_empty (Finset.eq_empty_of_forall_notMem fun i hi =>
          let ⟨hiR, hmem⟩ := Finset.mem_filter.mp hi
          hsc (((M.topDownActive_eq_true_iff b _).mp (M.mem_twoPassReceivers.mp hiR)) c
            (M.tree.mem_subtreeNodes.mp hmem) hc_ne)),
        upMsg, max_eq_left (not_le.mp hsc).le]
  rcases (R₂.filter fun i => M.loc i ∈ M.tree.subtreeNodes v).eq_empty_or_nonempty with hemp | hne
  · have hno_res : (Finset.univ.filter fun i : A => M.loc i = v) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun i hi =>
        Finset.notMem_empty i (hemp ▸ Finset.mem_filter.mpr
          ⟨M.mem_twoPassReceivers.mpr ((Finset.mem_filter.mp hi).2.symm ▸ hact_v),
            M.tree.mem_subtreeNodes.mpr
              ((Finset.mem_filter.mp hi).2.symm ▸ M.tree.isAncestor_refl v)⟩)
    have hch_zero : ∀ c ∈ M.tree.children v, M.upMsg b c = 0 := fun c hc => by
      rw [← hch_eq c hc, M.localNetWelfare_eq_zero_of_empty (Finset.eq_empty_of_forall_notMem
        fun i hi => let ⟨hiR, hic⟩ := Finset.mem_filter.mp hi
          Finset.notMem_empty i (hemp ▸ Finset.mem_filter.mpr ⟨hiR, M.tree.mem_subtreeNodes.mpr
            ((M.isAncestor_of_mem_children hc).trans (M.tree.mem_subtreeNodes.mp hic))⟩))]
    have hnw0 : M.nodeWelfare b v = 0 := by
      rw [M.nodeWelfare_eq, hno_res, Finset.sum_empty, Finset.sum_eq_zero hch_zero, add_zero]
    rw [M.localNetWelfare_eq_zero_of_empty hemp]
    linarith [M.edgeCost_nonneg v, M.subtreeSurplus_eq b v]
  · have hflt_eq : (R₂.filter fun i => M.loc i = v) =
        Finset.univ.filter fun i : A => M.loc i = v := by
      ext i
      simp only [R₂, twoPassReceivers, Finset.mem_filter, Finset.mem_univ, true_and]
      grind
    rw [M.localNetWelfare_decomp hne, subtreeSurplus, M.nodeWelfare_eq, hflt_eq,
      Finset.sum_congr rfl fun i _ => (max_eq_left (hb i)).symm, Finset.sum_congr rfl hch_eq]

/-- **Pass 1 root correctness**: on nonnegative bid profiles, `nodeWelfare b tree.root` equals the
global maximum net social welfare `maxNetWelfare b`. -/
theorem nodeWelfare_root_eq_maxNetWelfare {b : A → ℝ} (hb : ∀ i, 0 ≤ b i) :
    M.nodeWelfare b M.tree.root = M.maxNetWelfare b := by
  classical
  refine le_antisymm ?_ ?_
  · rw [← M.subtreeSurplus_root, ← M.localNetWelfare_twoPassReceivers_eq_subtreeSurplus hb
      M.tree.root (M.topDownActive_root b), M.localNetWelfare_root]
    exact M.netWelfare_le_maxNetWelfare b _
  · rw [← M.netWelfare_mcReceivers b, ← M.localNetWelfare_root, ← M.upMsg_root]
    exact (M.localNetWelfare_le_subtreeSurplus_and_upMsg hb M.tree.root _).2

private noncomputable def pathDrop (b : A → ℝ) (i : A) (u : V) : ℕ → ℝ
  | 0 => b i
  | k + 1 => min (pathDrop b i u k) (M.subtreeSurplus b (M.tree.parent^[k] u))

private theorem pathDrop_parent_min (b : A → ℝ) (i : A) (m : ℕ) (u : V) :
    min (M.pathDrop b i (M.tree.parent u) m) (M.subtreeSurplus b u) =
      M.pathDrop b i u (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change min (min _ _) _ = min _ (M.subtreeSurplus b (M.tree.parent^[m + 1] u))
    rw [Function.iterate_succ_apply M.tree.parent m u, ← ih, min_assoc,
      min_comm (M.subtreeSurplus b _), ← min_assoc]

private theorem topDownThreshold_min_eq_pathDrop (b : A → ℝ) (i : A) (u : V) :
    (match M.topDownThreshold b u with | none => b i | some m => min (b i) m) =
      M.pathDrop b i u (M.tree.depth u) := by
  refine M.topDown_ind
    (fun v => (match M.topDownThreshold b v with | none => b i | some m => min (b i) m) =
      M.pathDrop b i v (M.tree.depth v))
    (by simp [pathDrop]) (fun v hv ih => ?_) u
  rw [M.topDownThreshold_of_ne_root b hv,
    show M.tree.depth v = M.tree.depth (M.tree.parent v) + 1 by grind,
    ← M.pathDrop_parent_min b i _ v, ← ih]
  cases M.topDownThreshold b (M.tree.parent v)
  · rfl
  · exact (min_assoc _ _ _).symm

end FintypeAgentsOnly

section FiniteAgents

variable [Fintype A] [DecidableEq A]

/-- **Pass 2 allocation correctness** ([FeigenbaumPapadimitriouShenker2001];
[FeigenbaumSchapiraShenker2007]): on nonnegative bid profiles, `twoPassReceivers b` equals the
unique largest welfare-maximizing receiver set `mcReceivers b`. -/
theorem twoPassReceivers_eq_mcReceivers {b : A → ℝ} (hb : ∀ i, 0 ≤ b i) :
    M.twoPassReceivers b = M.mcReceivers b := by
  have hmax_twoPass : M.IsWelfareMaximizingSet b (M.twoPassReceivers b) := by
    rw [M.isWelfareMaximizingSet_iff_eq_maxNetWelfare, ← M.nodeWelfare_root_eq_maxNetWelfare hb,
      ← M.localNetWelfare_root, ← M.subtreeSurplus_root]
    exact M.localNetWelfare_twoPassReceivers_eq_subtreeSurplus hb
      M.tree.root (M.topDownActive_root b)
  refine le_antisymm ((M.isGreatest_isWelfareMaximizingSet_mcReceivers b).2 hmax_twoPass)
    fun i hi => by_contra fun hnot => ?_
  obtain ⟨w, hwi, _, hsurp_neg⟩ : ∃ w, M.tree.IsAncestor w (M.loc i) ∧ w ≠ M.tree.root ∧
      M.subtreeSurplus b w < 0 := by
    simpa [twoPassReceivers, M.topDownActive_eq_true_iff] using hnot
  set R := M.mcReceivers b
  let R' := R.filter fun j => M.loc j ∉ M.tree.subtreeNodes w
  have hsplit : M.netWelfare b R - M.netWelfare b R' ≤ M.localNetWelfare b w R := by
    rw [← M.localNetWelfare_root b R, ← M.localNetWelfare_root b R', localNetWelfare,
      localNetWelfare, M.tree.subtreeNodes_root, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ M.tree.subtreeNodes w),
      Finset.filter_univ_mem]
    have hin : ∑ v ∈ M.tree.subtreeNodes w, M.nodeContrib b R' v = 0 :=
      M.localNetWelfare_eq_zero_of_empty (Finset.eq_empty_of_forall_notMem fun j hj =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2 (Finset.mem_filter.mp hj).2)
    have hout : ∑ v ∈ Finset.univ.filter (fun v => v ∉ M.tree.subtreeNodes w),
        (M.nodeContrib b R v - M.nodeContrib b R' v) ≤ 0 :=
      Finset.sum_nonpos fun v hv => by
        have hflt : (R'.filter fun j => M.loc j = v) = R.filter fun j => M.loc j = v := by
          ext j
          simp only [R', Finset.mem_filter]
          grind
        simp only [nodeContrib, hflt, sub_sub_sub_cancel_left]
        split_ifs with hR' hR <;> first
          | linarith [M.edgeCost_nonneg v]
          | exact False.elim (hR'.elim fun j ⟨hj, hvj⟩ => hR ⟨j, (Finset.mem_filter.mp hj).1, hvj⟩)
    rw [Finset.sum_sub_distrib, hin, sub_zero, localNetWelfare]
    linarith
  have hloc_le := (M.localNetWelfare_le_subtreeSurplus_and_upMsg hb w R).1
    ⟨i, Finset.mem_filter.mpr ⟨hi, M.tree.mem_subtreeNodes.mpr hwi⟩⟩
  linarith [(M.isGreatest_isWelfareMaximizingSet_mcReceivers b).1 R']

private theorem maxNetWelfareWithout_eq_update_zero (b : A → ℝ) (i : A) :
    M.maxNetWelfareWithout b i = M.maxNetWelfare (Function.update b i 0) := by
  let b' := Function.update b i 0
  have hnw_eq : ∀ R, i ∉ R → M.netWelfare b' R = M.netWelfare b R := fun R hiR => by
    simp only [M.netWelfare_apply, b', Finset.sum_update_of_notMem hiR]
  refine le_antisymm (Finset.sup'_le _ _ fun R hR =>
      (hnw_eq R (Finset.mem_filter.mp hR).2) ▸ M.netWelfare_le_maxNetWelfare b' R) ?_
  rw [← M.netWelfare_mcReceivers b']
  set R := M.mcReceivers b'
  by_cases hiR : i ∈ R
  · refine le_trans ?_ (M.netWelfare_le_maxNetWelfareWithout (Finset.notMem_erase i R))
    simp only [M.netWelfare_apply, b', Finset.sum_update_of_mem hiR, zero_add,
      Finset.sdiff_singleton_eq_erase]
    linarith [M.toCostSharingGame_mono (Finset.erase_subset i R)]
  · exact (hnw_eq R hiR) ▸ M.netWelfare_le_maxNetWelfareWithout hiR

private theorem upMsg_update_zero_of_not_isAncestor (b : A → ℝ) (i : A) (u : V) :
    ¬ M.tree.IsAncestor u (M.loc i) → M.upMsg (Function.update b i 0) u = M.upMsg b u := by
  let b' := Function.update b i 0
  refine M.bottomUp_ind
    (fun v => ¬ M.tree.IsAncestor v (M.loc i) → M.upMsg b' v = M.upMsg b v)
    (fun v ih hnot_anc => ?_) u
  have hch : ∑ c ∈ M.tree.children v, M.upMsg b' c = ∑ c ∈ M.tree.children v, M.upMsg b c :=
    Finset.sum_congr rfl fun c hc => ih c hc fun hci =>
      hnot_anc ((M.isAncestor_of_mem_children hc).trans hci)
  rw [upMsg, upMsg, subtreeSurplus, subtreeSurplus,
    M.nodeWelfare_eq b' v, M.nodeWelfare_eq b v, hch,
    Finset.sum_apply_update_of_notMem (s := Finset.univ.filter fun j : A => M.loc j = v)
      (fun h => hnot_anc ((Finset.mem_filter.mp h).2 ▸ M.tree.isAncestor_refl _))
      (fun _ x => max x 0) b 0]

private theorem max_zero_sub_eq (s δ : ℝ) : max 0 (s - δ) = s - min δ s := by
  rw [min_comm, ← max_sub_sub_left, sub_self]

private theorem nodeWelfare_update_zero_anc {b : A → ℝ} (hb : ∀ j, 0 ≤ b j) {i : A}
    (hact : M.topDownActive b (M.loc i) = true) (k : ℕ) (hk : k ≤ M.tree.depth (M.loc i)) :
    M.nodeWelfare (Function.update b i 0) (M.tree.parent^[k] (M.loc i)) =
      M.nodeWelfare b (M.tree.parent^[k] (M.loc i)) - M.pathDrop b i (M.loc i) k := by
  let b' := Function.update b i 0
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply, M.nodeWelfare_eq, pathDrop]
    have hch : ∑ c ∈ M.tree.children (M.loc i), M.upMsg b' c =
        ∑ c ∈ M.tree.children (M.loc i), M.upMsg b c :=
      Finset.sum_congr rfl fun c hc => M.upMsg_update_zero_of_not_isAncestor b i c (by grind)
    rw [hch, Finset.sum_apply_update_eq_add_sub_of_mem (by simp) (fun _ x => max x 0) b 0,
      max_self, zero_sub, ← sub_eq_add_neg, max_eq_left (hb i)]
    ring
  | succ k ih =>
    set w := M.tree.parent^[k] (M.loc i)
    have hdw : M.tree.depth w = M.tree.depth (M.loc i) - k := M.tree.depth_iterate_parent k _
    have hw_ne : w ≠ M.tree.root := by grind
    have hwi : M.tree.IsAncestor w (M.loc i) := ⟨k, rfl⟩
    have hsw_nn : 0 ≤ M.subtreeSurplus b w :=
      ((M.topDownActive_eq_true_iff b (M.loc i)).mp hact) w hwi hw_ne
    have hw_child : w ∈ M.tree.children (M.tree.parent w) := M.tree.mem_children.mpr ⟨hw_ne, rfl⟩
    have hup_w : M.upMsg b' w =
        M.upMsg b w - min (M.pathDrop b i (M.loc i) k) (M.subtreeSurplus b w) := by
      rw [upMsg, M.subtreeSurplus_eq, ih (by omega), sub_right_comm, ← M.subtreeSurplus_eq,
        max_zero_sub_eq, upMsg, max_eq_right hsw_nn]
    rw [Function.iterate_succ_apply', M.nodeWelfare_eq b' (M.tree.parent w),
      M.nodeWelfare_eq b (M.tree.parent w),
      Finset.sum_apply_update_of_notMem
        (s := Finset.univ.filter fun j : A => M.loc j = M.tree.parent w)
        (fun h => absurd (Finset.mem_filter.mp h).2 (by grind))
        (fun _ x => max x 0) b 0]
    have hch_other : ∑ c ∈ (M.tree.children (M.tree.parent w)).erase w, M.upMsg b' c =
        ∑ c ∈ (M.tree.children (M.tree.parent w)).erase w, M.upMsg b c :=
      Finset.sum_congr rfl fun c hc => M.upMsg_update_zero_of_not_isAncestor b i c fun hci =>
        Finset.disjoint_left.mp (M.tree.pairwiseDisjoint_children_subtreeNodes _
          (Finset.mem_erase.mp hc).2 hw_child (Finset.mem_erase.mp hc).1)
          (M.tree.mem_subtreeNodes.mpr hci) (M.tree.mem_subtreeNodes.mpr hwi)
    rw [← Finset.sum_erase_add _ (M.upMsg b') hw_child,
      ← Finset.sum_erase_add _ (M.upMsg b) hw_child, hch_other, hup_w]
    change _ = _ - min (M.pathDrop b i (M.loc i) k) (M.subtreeSurplus b w)
    ring

/-- **Pass 2 payment correctness** ([FeigenbaumPapadimitriouShenker2001];
[FeigenbaumSchapiraShenker2007]): on nonnegative bid profiles, `twoPassPayment b` equals
`mcMechanism.payment b`. -/
theorem twoPassPayment_eq_mcMechanism_payment {b : A → ℝ} (hb : ∀ j, 0 ≤ b j) (i : A) :
    M.twoPassPayment b i = M.mcMechanism.payment b i := by
  have hserv := M.twoPassReceivers_eq_mcReceivers hb
  by_cases hact : M.topDownActive b (M.loc i) = true
  · have hi_mc : i ∈ M.mcReceivers b := hserv ▸ M.mem_twoPassReceivers.mpr hact
    have hb' : ∀ j, 0 ≤ Function.update b i 0 j := fun j => by
      by_cases h : j = i <;> simp [h, hb j]
    have hroot_nw :=
      M.tree.parent_iter_depth (M.loc i) ▸ M.nodeWelfare_update_zero_anc hb hact _ le_rfl
    rw [M.mcMechanism_payment_of_mem hi_mc, M.maxNetWelfareWithout_eq_update_zero b i,
      ← M.nodeWelfare_root_eq_maxNetWelfare hb', M.netWelfare_mcReceivers,
      ← M.nodeWelfare_root_eq_maxNetWelfare hb, hroot_nw, ← M.topDownThreshold_min_eq_pathDrop]
    simp only [twoPassPayment, hact, ↓reduceIte]
    cases M.topDownThreshold b (M.loc i) with
    | none => ring
    | some m =>
      dsimp only
      rw [max_zero_sub_eq, min_comm]
      ring
  · have hi_not : i ∉ M.mcReceivers b := by simpa [← hserv] using hact
    simp [twoPassPayment, hact, M.mcMechanism_payment_of_notMem hi_not]

end FiniteAgents

end TwoPass

end MulticastInstance

end Cslib.GameTheory
