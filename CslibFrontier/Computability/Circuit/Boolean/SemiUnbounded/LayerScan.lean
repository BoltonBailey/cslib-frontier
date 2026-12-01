/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.LayerReplay
import Mathlib.Data.Finset.Card

/-!
# Running the proof-tree tally and isolation scans

Traverse a list of gates of one layer, carrying a count, total weight and optional weight of
a distinguished gate. Skip gates that have no supplied certificate. Reject if a supplied
certificate fails to replay. For a duplicate-free enumeration, the counters match the transcript
tally and the distinguished weight comes from its replay.

This is the executable tally loop in van Melkebeek and Prakriya [VanMelkebeekPrakriya2019],
preprint Appendix A, Algorithm 2, lines 1–12. The file also proves the OR-child streaming
minimum and tie check used in Algorithm 3, lines 10–20. The accumulator records whether
the least finite weight is repeated. The gate checker uses this result and the AND branch from
lines 3–8 to compute each contribution to the next layer's tally.
-/

public section

open Finset

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

variable {G : Type*} {C : LayeredSemiUnboundedCircuit G} {k : ℕ}

/-- The running tally and the distinguished gate's weight in the layer scan. -/
structure LayerScanTally where
  /-- Number of selected gates checked so far. -/
  count : ℕ
  /-- Total weight of the checked replay trees. -/
  total : ℕ
  /-- Weight found for the distinguished gate, if its certificate has been replayed. -/
  targetWeight : Option ℕ

/-- Accumulate query weights for a list of gates and optionally record the target's weight.
A failed query aborts the scan, and a successful query without a weight skips its gate. -/
@[expose] def scanWeights [DecidableEq G] (query : G → Option (Option ℕ))
    (target : Option G) : List G → LayerScanTally → Option LayerScanTally
  | [], tally => some tally
  | g :: gates, tally =>
    match query g with
    | none => none
    | some none => scanWeights query target gates tally
    | some (some weight) =>
      let targetWeight := if some g = target then some weight else tally.targetWeight
      scanWeights query target gates ⟨tally.count + 1, tally.total + weight, targetWeight⟩

/-- Check the selected replays, accumulating their tally and recording the target weight. -/
@[expose] def LayerChoices.scan [DecidableEq G] [DecidableRel C.orChild] (w : G → ℕ)
    (branch : LayerChoices C k) (target : {g // C.layer g = k})
    (gates : List {g // C.layer g = k}) (tally : LayerScanTally) : Option LayerScanTally :=
  scanWeights (fun g => match branch g with
    | none => some none
    | some choices => (replayAtLayerGate w g choices).map some) (some target) gates tally

open Classical in
private theorem scanWeights_eq_some_iff [DecidableEq G]
    (query : G → Option (Option ℕ)) (target : Option G)
    (gates : List G) (hn : gates.Nodup) (start finish : LayerScanTally) :
    let weight := fun g => (query g).getD none
    let selected := gates.toFinset.filter fun g => (weight g).isSome
    scanWeights query target gates start = some finish ↔
      (∀ g ∈ gates, (query g).isSome) ∧
        finish.count = start.count + selected.card ∧
        finish.total = start.total + ∑ g ∈ selected, (weight g).getD 0 ∧
        finish.targetWeight = (match target with
          | none => start.targetWeight
          | some g => if g ∈ selected then weight g else start.targetWeight) := by
  induction gates generalizing start with
  | nil =>
    cases start
    cases finish
    cases target <;>
      simp only [scanWeights, Option.some.injEq, List.toFinset_nil, Finset.filter_empty,
        List.not_mem_nil, Finset.notMem_empty, false_implies, implies_true, Finset.card_empty,
        Nat.add_zero, Finset.sum_empty, true_and, LayerScanTally.mk.injEq, ite_false] <;>
      exact and_congr eq_comm (and_congr eq_comm eq_comm)
  | cons g rest ih =>
    have hnrest := (List.nodup_cons.mp hn).2
    have hg : g ∉ rest.toFinset := by
      simpa only [List.mem_toFinset] using (List.nodup_cons.mp hn).1
    simp only [List.toFinset_cons]
    cases hq : query g with
    | none => simp [scanWeights, hq]
    | some value =>
      cases value with
      | none => simp [scanWeights, Finset.filter_insert, hq, ih hnrest]
      | some weight =>
        let selected := rest.toFinset.filter fun i => ((query i).getD none).isSome
        have hnot : g ∉ selected := fun h => hg (mem_filter.mp h).1
        have hfilter :
            (insert g rest.toFinset).filter (fun i => ((query i).getD none).isSome) =
              insert g selected := by simp [selected, Finset.filter_insert, hq]
        rw [hfilter]
        cases target with
        | none =>
          simp [scanWeights, hq, ih hnrest, selected, hnot, Nat.add_assoc, Nat.add_left_comm,
            Nat.add_comm]
        | some target =>
          by_cases htarget : g = target
          · subst target
            simp [scanWeights, hq, ih hnrest, selected, hnot, Nat.add_assoc, Nat.add_left_comm,
              Nat.add_comm]
          · simp [scanWeights, hq, ih hnrest, selected, hnot, htarget, Ne.symm htarget,
              Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- A complete scan checks the tally and returns the target's replayed weight when selected. -/
theorem LayerChoices.scan_eq_iff_passes [Fintype G] [DecidableEq G] [DecidableRel C.orChild]
    (w : G → ℕ) (branch : LayerChoices C k) (target : {g // C.layer g = k})
    (gates : List {g // C.layer g = k}) (hn : gates.Nodup) (hall : ∀ g, g ∈ gates)
    (expected : LayerScanTally) :
    branch.scan w target gates ⟨0, 0, none⟩ = some expected ↔
      branch.Passes w expected.count expected.total ∧
        expected.targetWeight = (branch target).bind (replayAtLayerGate w target) := by
  classical
  let query (g : {g // C.layer g = k}) : Option (Option ℕ) := match branch g with
    | none => some none
    | some choices => (replayAtLayerGate w g choices).map some
  let weight (g : {g // C.layer g = k}) := (branch g).bind (replayAtLayerGate w g)
  let selected := univ.filter fun g => (branch g).isSome
  have hfull : gates.toFinset = univ := eq_univ_of_forall fun g => List.mem_toFinset.mpr (hall g)
  have hw (g : {g // C.layer g = k}) : (query g).getD none = weight g := by
    cases hc : branch g with
    | none => simp [query, weight, hc]
    | some choices => cases hr : replayAtLayerGate w g choices <;> simp [query, weight, hc, hr]
  have hvalid : (∀ g, (query g).isSome) ↔ ∀ g ∈ selected, (weight g).isSome := by
    simp only [selected, mem_filter, mem_univ, true_and]
    apply forall_congr'
    intro g
    cases hc : branch g <;> simp [query, weight, hc]
  have hsel (h : ∀ g, (query g).isSome) :
      (univ.filter fun g => (weight g).isSome) = selected := by
    ext g
    cases hc : branch g with
    | none => simp [selected, weight, hc]
    | some choices =>
      have hv := h g
      simp only [query, hc, Option.isSome_map] at hv
      simp [selected, weight, hc, hv]
  have htarget : (if target ∈ selected then weight target else none) = weight target := by
    cases hc : branch target <;> simp [selected, weight, hc]
  change scanWeights query (some target) gates ⟨0, 0, none⟩ = some expected ↔ _
  have hs := scanWeights_eq_some_iff query (some target) gates hn ⟨0, 0, none⟩ expected
  dsimp only at hs
  rw [hs]
  simp only [hfull, hw, hall, true_implies, Nat.zero_add]
  constructor
  · rintro ⟨hv, hc, ht, hp⟩
    rw [hsel hv] at hc ht hp
    rw [htarget] at hp
    exact ⟨⟨hvalid.mp hv, hc.symm, ht.symm⟩, hp⟩
  · rintro ⟨⟨hv, hc, ht⟩, hp⟩
    have hv' := hvalid.mpr hv
    rw [hsel hv', htarget]
    exact ⟨hv', hc.symm, ht.symm, hp⟩

/-- In a min-isolated layer, the reference tally admits exactly one successful scan and the
scan returns the target's minimum weight whenever the target evaluates to true. -/
theorem existsUnique_layerScan_of_min_isolation [Fintype G] [DecidableEq G] [DecidableRel C.orChild]
    (w : G → ℕ) (target : {g // C.layer g = k}) (gates : List {g // C.layer g = k})
    (hn : gates.Nodup) (hall : ∀ g, g ∈ gates)
    (hisolated : ∀ g : {g // C.layer g = k}, C.Eval g.val →
      ∃! p : ProofTree C g.val, IsMinOn (ProofTree.weight w) Set.univ p) :
    let minimum := LayerTranscript.minimum C k w
    ∃! branch : LayerChoices C k,
      branch.scan w target gates ⟨0, 0, none⟩ =
        some ⟨minimum.selected.card, ∑ g ∈ minimum.selected, minimum.weightAt w g,
          (minimum target).map (ProofTree.weight w)⟩ := by
  let minimum := LayerTranscript.minimum C k w
  let expected : LayerScanTally :=
    ⟨minimum.selected.card, ∑ g ∈ minimum.selected, minimum.weightAt w g,
      (minimum target).map (ProofTree.weight w)⟩
  have hscan (branch : LayerChoices C k) :
      branch.scan w target gates ⟨0, 0, none⟩ = some expected ↔
        branch.Passes w expected.count expected.total := by
    rw [branch.scan_eq_iff_passes w target gates hn hall expected]
    exact ⟨And.left, fun h =>
      ⟨h, (branch.replayAt_eq_minimum_of_passes w target hisolated h).symm⟩⟩
  exact (existsUnique_congr hscan).mpr (existsUnique_layerChoices_of_min_isolation w hisolated)

/-- Given the minimum weight of each true child, add an AND gate's own weight and those
of its children. A false child makes the result absent. -/
@[expose] def andMinimumWeight (weight : ℕ) (query : G → Option ℕ) : AndInputs G → Option ℕ
  | .unary child => (query child).map (weight + ·)
  | .binary left right => do
    let lw ← query left
    let rw ← query right
    pure (weight + lw + rw)

/-- Exact minimum-weight queries from an isolated layer compute the minimum at an AND gate
in the next layer. Every true AND gate obtained this way is also min-isolated. -/
private theorem andMinimumWeight_spec (w : G → ℕ) {g : G} {inputs : AndInputs G}
    (hkind : C.kind g = .and inputs) (hlayer : C.layer g = k + 1)
    (query : G → Option ℕ)
    (hquery : ∀ c, C.layer c = k → ∀ n, query c = some n ↔
      ∃ p : ProofTree C c, IsMinOn (ProofTree.weight w) Set.univ p ∧ p.weight w = n)
    (hisolated : ∀ c, C.layer c = k → C.Eval c →
      ∃! p : ProofTree C c, IsMinOn (ProofTree.weight w) Set.univ p) :
    match andMinimumWeight (w g) query inputs with
    | none => ¬ C.Eval g
    | some n =>
      (∃ p : ProofTree C g, IsMinOn (ProofTree.weight w) Set.univ p ∧ p.weight w = n) ∧
      (∃! p : ProofTree C g, IsMinOn (ProofTree.weight w) Set.univ p) := by
  have none_of_false (c : G) (hc : C.layer c = k) (hf : ¬ C.Eval c) : query c = none := by
    cases h : query c with
    | none => rfl
    | some n =>
      obtain ⟨p, -, -⟩ := (hquery c hc n).mp h
      exact (hf ((C.eval_iff_nonempty_proofTree c).mpr ⟨p⟩)).elim
  cases inputs with
  | unary child =>
    have hc : C.layer child = k := Nat.succ.inj ((C.layer_andUnary hkind).trans hlayer)
    by_cases htrue : C.Eval child
    · have hi := hisolated child hc htrue
      have ⟨p, hp, _⟩ := hi
      have h := (hquery child hc _).mpr ⟨p, hp, rfl⟩
      simp only [andMinimumWeight, h, Option.map_some]
      exact ⟨⟨.andUnary hkind p, (isMinOn_andUnary_iff w hkind p).mpr hp, rfl⟩,
        existsUnique_isMinOn_andUnary w hkind hi⟩
    · simpa only [andMinimumWeight, none_of_false child hc htrue, Option.map_none,
        C.eval_andUnary hkind] using htrue
  | binary left right =>
    obtain ⟨hl, hr⟩ := C.layer_andBinary hkind
    have hleft : C.layer left = k := Nat.succ.inj (hl.trans hlayer)
    have hright : C.layer right = k := Nat.succ.inj (hr.trans hlayer)
    by_cases hL : C.Eval left
    · by_cases hR : C.Eval right
      · have hiL := hisolated left hleft hL
        have hiR := hisolated right hright hR
        have ⟨pl, hpl, _⟩ := hiL
        have ⟨pr, hpr, _⟩ := hiR
        have hqL := (hquery left hleft _).mpr ⟨pl, hpl, rfl⟩
        have hqR := (hquery right hright _).mpr ⟨pr, hpr, rfl⟩
        simp only [andMinimumWeight, hqL, hqR, Option.pure_def]
        exact ⟨⟨.andBinary hkind pl pr,
          (isMinOn_andBinary_iff w hkind pl pr).mpr ⟨hpl, hpr⟩, rfl⟩,
          existsUnique_isMinOn_andBinary w hkind hiL hiR⟩
      · have hqR := none_of_false right hright hR
        cases hqL : query left <;>
          simp [andMinimumWeight, hqL, hqR, C.eval_andBinary hkind, hR]
    · simp [andMinimumWeight, none_of_false left hleft hL, C.eval_andBinary hkind, hL]

/-- The least finite child weight seen so far and whether it occurs at least twice.
The enclosing option is absent until a true child is encountered. -/
structure OrMinimum where
  /-- Least finite weight among the children already visited. -/
  weight : ℕ
  /-- Whether two or more of the visited children attain this weight. -/
  tied : Bool

/-- Update the OR minimum with the result of one child replay. A skipped child leaves the
minimum unchanged, and a strictly smaller weight clears an earlier tie. -/
@[expose] def OrMinimum.step (minimum : Option OrMinimum) (child : Option ℕ) :
    Option OrMinimum :=
  match child, minimum with
  | none, _ => minimum
  | some weight, none => some ⟨weight, false⟩
  | some weight, some best =>
    if weight < best.weight then some ⟨weight, false⟩
    else if weight = best.weight then some ⟨weight, true⟩
    else minimum

private def OrMinimum.matches (minimum : Option OrMinimum) (weights : List ℕ) : Prop :=
  match minimum with
  | none => weights = []
  | some best => best.weight ∈ weights ∧ (∀ w ∈ weights, best.weight ≤ w) ∧
      (best.tied = true ↔ 1 < weights.count best.weight)

private theorem OrMinimum.matches_step (minimum : Option OrMinimum) (child : Option ℕ)
    (weights : List ℕ) (h : OrMinimum.matches minimum weights) :
    OrMinimum.matches (OrMinimum.step minimum child) (child.toList ++ weights) := by
  cases child with
  | none => simpa only [OrMinimum.step, Option.toList, List.nil_append] using h
  | some weight =>
    change OrMinimum.matches (OrMinimum.step minimum (some weight)) (weight :: weights)
    cases minimum with
    | none =>
      obtain rfl : weights = [] := h
      simp [OrMinimum.step, OrMinimum.matches]
    | some best =>
      obtain ⟨hmem, hle, htied⟩ :
          best.weight ∈ weights ∧ (∀ w ∈ weights, best.weight ≤ w) ∧
            (best.tied = true ↔ 1 < weights.count best.weight) := h
      by_cases hlt : weight < best.weight
      · have hnot : weight ∉ weights := fun hw => (Nat.not_lt_of_ge (hle weight hw)) hlt
        have hcount := List.count_eq_zero_of_not_mem hnot
        simp only [OrMinimum.step, ite_eq_left hlt, OrMinimum.matches, List.mem_cons, true_or,
          true_and, List.count_cons_self, hcount, Nat.zero_add]
        exact ⟨fun w hw => hw.elim (fun he => he ▸ Nat.le_refl _) (fun hw =>
          (Nat.le_of_lt hlt).trans (hle w hw)), by simp⟩
      · by_cases he : weight = best.weight
        · subst weight
          have hcount := List.count_pos_iff.mpr hmem
          simp only [OrMinimum.step, lt_self_iff_false, ite_false, ite_true, OrMinimum.matches,
            List.mem_cons, true_or, true_and, List.count_cons_self]
          exact ⟨fun w hw => hw.elim (fun he => he ▸ Nat.le_refl _) (fun hw => hle w hw),
            ⟨fun _ => by omega, fun _ => trivial⟩⟩
        · simp only [OrMinimum.step, ite_eq_right hlt, ite_eq_right he, OrMinimum.matches,
            List.count_cons_of_ne he]
          exact ⟨List.mem_cons_of_mem _ hmem, fun w hw =>
            (List.mem_cons.mp hw).elim (fun hw => hw.symm ▸ Nat.le_of_not_gt hlt) (hle w), htied⟩

private theorem OrMinimum.matches_foldl (minimum : Option OrMinimum)
    (children : List (Option ℕ)) (weights : List ℕ) (h : OrMinimum.matches minimum weights) :
    OrMinimum.matches (children.foldl OrMinimum.step minimum)
      (children.reverse.flatMap Option.toList ++ weights) := by
  induction children generalizing minimum weights with
  | nil => simpa only [List.foldl_nil, List.reverse_nil, List.flatMap_nil, List.nil_append] using h
  | cons child children ih =>
    simpa only [List.foldl_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc] using
      ih (OrMinimum.step minimum child) (child.toList ++ weights)
        (OrMinimum.matches_step minimum child weights h)

/-- Scanning the child weights of an OR gate returns no minimum when every child is false.
Otherwise the returned weight is minimum, and the tie flag detects repeated occurrences of it. -/
private theorem OrMinimum.foldl_spec (children : List (Option ℕ)) :
    let weights := children.filterMap id
    match children.foldl OrMinimum.step none with
    | none => weights = []
    | some best => best.weight ∈ weights ∧ (∀ w ∈ weights, best.weight ≤ w) ∧
        (best.tied = true ↔ 1 < weights.count best.weight) := by
  have h := OrMinimum.matches_foldl none children [] rfl
  have hreorder : (children.reverse.flatMap Option.toList).Perm (children.filterMap id) := by
    rw [← List.filterMap_eq_flatMap_toList]
    exact children.reverse_perm.filterMap id
  cases hm : children.foldl OrMinimum.step none with
  | none =>
    have hempty : children.reverse.flatMap Option.toList = [] := by
      simpa only [hm, List.append_nil, OrMinimum.matches] using h
    exact List.perm_nil.mp (hempty ▸ hreorder.symm)
  | some best =>
    simp only [hm, List.append_nil, OrMinimum.matches] at h
    exact ⟨hreorder.mem_iff.mp h.1, fun w hw => h.2.1 w (hreorder.mem_iff.mpr hw),
      (hreorder.count_eq best.weight) ▸ h.2.2⟩

/-- In a duplicate-free enumeration, a present minimum is tied exactly when two distinct
children have that weight. -/
private theorem OrMinimum.tied_iff {α : Type*} (children : List α) (hchildren : children.Nodup)
    (query : α → Option ℕ) {best : OrMinimum}
    (hbest : children.foldl (fun acc child => OrMinimum.step acc (query child)) none =
      some best) :
    best.tied = true ↔ ∃ u ∈ children, ∃ v ∈ children,
      u ≠ v ∧ query u = some best.weight ∧ query v = some best.weight := by
  have h := OrMinimum.foldl_spec (children.map query)
  simp only [List.foldl_map, hbest, List.filterMap_map, Function.id_comp] at h
  rw [h.2.2, List.count_filterMap, List.countP_eq_length_filter]
  let tiedChildren := children.filter fun u => query u == some best.weight
  change 1 < tiedChildren.length ↔ _
  have hnodup : tiedChildren.Nodup := hchildren.filter _
  have hmem (u : α) : u ∈ tiedChildren ↔ u ∈ children ∧ query u = some best.weight := by
    simp [tiedChildren]
  constructor
  · intro hlen
    cases hs : tiedChildren with
    | nil => simp [hs] at hlen
    | cons u rest =>
      cases hr : rest with
      | nil => simp [hs, hr] at hlen
      | cons v tail =>
        have hu : u ∈ tiedChildren := by simp [hs]
        have hv : v ∈ tiedChildren := by simp [hs, hr]
        have hpair : (u :: v :: tail).Nodup := by simpa only [hs, hr] using hnodup
        have huv : u ≠ v := fun h => (List.nodup_cons.mp hpair).1 (h ▸ List.mem_cons_self)
        exact ⟨u, (hmem u).mp hu |>.1, v, (hmem v).mp hv |>.1, huv,
          (hmem u).mp hu |>.2, (hmem v).mp hv |>.2⟩
  · rintro ⟨u, hu, v, hv, huv, hqu, hqv⟩
    have hum := (hmem u).mpr ⟨hu, hqu⟩
    have hvm := (hmem v).mpr ⟨hv, hqv⟩
    by_contra hlen
    have hpos := List.length_pos_of_mem hum
    have hone : tiedChildren.length = 1 := by omega
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hone
    simp only [hw, List.mem_singleton] at hum hvm
    exact huv (hum.trans hvm.symm)

/-- With exact minimum-weight queries and min-isolated children, the OR scan determines
whether the gate is false, or returns a minimum proof-tree weight and detects nonisolation. -/
private theorem OrMinimum.or_gate_spec (w : G → ℕ) {g : G} (hkind : C.kind g = .or)
    (children : List G) (hnodup : children.Nodup)
    (hchildren : ∀ c, c ∈ children ↔ C.orChild g c) (query : G → Option ℕ)
    (hquery : ∀ c ∈ children, ∀ n, query c = some n ↔
      ∃ p : ProofTree C c, IsMinOn (ProofTree.weight w) Set.univ p ∧ p.weight w = n)
    (hisolated : ∀ c ∈ children, C.Eval c →
      ∃! p : ProofTree C c, IsMinOn (ProofTree.weight w) Set.univ p) :
    match children.foldl (fun acc child => OrMinimum.step acc (query child)) none with
    | none => ¬ C.Eval g
    | some best =>
      (∃ p : ProofTree C g, IsMinOn (ProofTree.weight w) Set.univ p ∧
        p.weight w = w g + best.weight) ∧
      (best.tied = false ↔ ∃! p : ProofTree C g, IsMinOn (ProofTree.weight w) Set.univ p) := by
  have h := OrMinimum.foldl_spec (children.map query)
  simp only [List.foldl_map, List.filterMap_map, Function.id_comp] at h
  cases hbest : children.foldl (fun acc child => OrMinimum.step acc (query child)) none with
  | none =>
    rw [hbest] at h
    intro heval
    obtain ⟨c, hc, htrue⟩ := (C.eval_or hkind).mp heval
    have hmem := (hchildren c).mpr hc
    obtain ⟨p, hp, -⟩ := hisolated c hmem htrue
    have hw := List.mem_filterMap.mpr
      ⟨c, hmem, (hquery c hmem _).mpr ⟨p, hp, rfl⟩⟩
    rw [h] at hw
    exact List.not_mem_nil hw
  | some best =>
    rw [hbest] at h
    obtain ⟨hmem, hle, -⟩ := h
    obtain ⟨c, hc, hqc⟩ := List.mem_filterMap.mp hmem
    obtain ⟨p, _, hpw⟩ := (hquery c hc _).mp hqc
    have hchild := (hchildren c).mp hc
    have hleTree (u : G) (hu : C.orChild g u) (t : ProofTree C u) :
        p.weight w ≤ t.weight w := by
      have hmu := (hchildren u).mpr hu
      obtain ⟨q, hq, -⟩ := hisolated u hmu ((C.eval_iff_nonempty_proofTree u).mpr ⟨t⟩)
      have hwq := List.mem_filterMap.mpr
        ⟨u, hmu, (hquery u hmu _).mpr ⟨q, hq, rfl⟩⟩
      exact hpw ▸ (hle _ hwq).trans (isMinOn_univ_iff.mp hq t)
    have hmin := (isMinOn_orChoice_iff w hkind hchild p).mpr hleTree
    have huniq (q : ProofTree C c) (hq : IsMinOn (ProofTree.weight w) Set.univ q) : q = p := by
      obtain ⟨t, -, ht⟩ := hisolated c hc ((C.eval_iff_nonempty_proofTree c).mpr ⟨p⟩)
      exact (ht q hq).trans (ht p (isMinOn_orChoice_sub w hkind hchild hmin)).symm
    refine ⟨⟨.orChoice hkind hchild p, hmin, congrArg (w g + ·) hpw⟩, ?_⟩
    rw [existsUnique_isMinOn_orChoice_iff w hkind hchild p hleTree huniq]
    have htie := OrMinimum.tied_iff children hnodup query hbest
    constructor
    · intro hnot u hu hne q
      refine lt_of_le_of_ne (hleTree u hu q) fun he => ?_
      have hmu := (hchildren u).mpr hu
      have hq : IsMinOn (ProofTree.weight w) Set.univ q :=
        isMinOn_univ_iff.mpr fun t => he ▸ hleTree u hu t
      have hqu := (hquery u hmu _).mpr ⟨q, hq, he.symm.trans hpw⟩
      have ht := htie.mpr ⟨u, hmu, c, hc, hne, hqu, hqc⟩
      rw [hnot] at ht
      contradiction
    · intro hstrict
      cases hb : best.tied with
      | false => rfl
      | true =>
        obtain ⟨u, hu, v, hv, huv, hqu, hqv⟩ := htie.mp hb
        have hne (a : G) (ha : a ∈ children) (hqa : query a = some best.weight) : a = c := by
          by_contra hac
          obtain ⟨q, -, hqw⟩ := (hquery a ha _).mp hqa
          exact (Nat.not_lt_of_ge (hqw.trans hpw.symm).le)
            (hstrict a ((hchildren a).mp ha) hac q)
        exact (huv ((hne u hu hqu).trans (hne v hv hqv).symm)).elim

/-- Compute the next gate's contribution from the minimum weights of its children.
The outer option rejects a tied minimum, while the inner option is absent for a false gate.
For an OR gate, the enumeration is filtered to the gate's children. -/
@[expose] def gateTallyWeight (C : LayeredSemiUnboundedCircuit G) [DecidableRel C.orChild]
    (w : G → ℕ) (query : G → Option ℕ) (gates : List G) (g : G) : Option (Option ℕ) :=
  match C.kind g with
  | .leaf b => some (if b then some (w g) else none)
  | .and inputs => some (andMinimumWeight (w g) query inputs)
  | .or =>
    let children := gates.filter fun c => decide (C.orChild g c)
    match children.foldl (fun acc child => OrMinimum.step acc (query child)) none with
    | none => some none
    | some best => if best.tied then none else some (some (w g + best.weight))

/-- With the exact child weights and isolation on the previous layer, the next gate's
contribution is its reference transcript weight. The outer result is absent exactly when
the gate has more than one minimum tree. -/
theorem gateTallyWeight_spec [DecidableRel C.orChild] (w : G → ℕ)
    (g : {g // C.layer g = k + 1}) (gates : List G) (hnodup : gates.Nodup) (hall : ∀ c, c ∈ gates)
    (query : G → Option ℕ)
    (hquery : ∀ c, C.layer c = k → ∀ n, query c = some n ↔
      ∃ p : ProofTree C c, IsMinOn (ProofTree.weight w) Set.univ p ∧ p.weight w = n)
    (hisolated : ∀ c, C.layer c = k → C.Eval c →
      ∃! p : ProofTree C c, IsMinOn (ProofTree.weight w) Set.univ p) :
    let isolated := C.Eval g.val →
      ∃! p : ProofTree C g.val, IsMinOn (ProofTree.weight w) Set.univ p
    match C.gateTallyWeight w query gates g.val with
    | none => ¬ isolated
    | some weight => weight = ((LayerTranscript.minimum C (k + 1) w g).map
        (ProofTree.weight w)) ∧ isolated := by
  have success_of_false (hfalse : ¬ C.Eval g.val) :
      none = (LayerTranscript.minimum C (k + 1) w g).map (ProofTree.weight w) ∧
        (C.Eval g.val → ∃! p : ProofTree C g.val, IsMinOn (ProofTree.weight w) Set.univ p) :=
    ⟨((LayerTranscript.minimum_map_weight_eq_none_iff w g).mpr hfalse).symm,
      fun h => (hfalse h).elim⟩
  cases hkind : C.kind g.val with
  | leaf b =>
    cases b with
    | false =>
      have hfalse : ¬ C.Eval g.val := by simp [C.eval_leaf hkind]
      simpa only [gateTallyWeight, hkind, Bool.false_eq_true, ite_false] using
        success_of_false hfalse
    | true =>
      let tree : ProofTree C g.val := .leaf hkind
      let _ := ProofTree.subsingleton_of_leaf hkind
      have hmin : IsMinOn (ProofTree.weight w) Set.univ tree :=
        isMinOn_univ_iff.mpr fun p => (congrArg (ProofTree.weight w) (Subsingleton.elim tree p)).le
      simp only [gateTallyWeight, hkind, ite_true]
      exact ⟨((LayerTranscript.minimum_map_weight_eq_some_iff w g _).mpr
        ⟨tree, hmin, rfl⟩).symm, fun _ => ⟨tree, hmin, fun p _ => Subsingleton.elim p tree⟩⟩
  | and inputs =>
    have hspec := andMinimumWeight_spec w hkind g.property query hquery hisolated
    cases hweight : andMinimumWeight (w g.val) query inputs with
    | none =>
      rw [hweight] at hspec
      simpa only [gateTallyWeight, hkind, hweight] using success_of_false hspec
    | some weight =>
      rw [hweight] at hspec
      simp only [gateTallyWeight, hkind, hweight]
      exact ⟨((LayerTranscript.minimum_map_weight_eq_some_iff w g _).mpr hspec.1).symm,
        fun _ => hspec.2⟩
  | or =>
    let children := gates.filter fun c => decide (C.orChild g.val c)
    have hc (c : G) : c ∈ children ↔ C.orChild g.val c := by simp [children, hall]
    have hlevel (c : G) (h : c ∈ children) : C.layer c = k :=
      Nat.succ.inj ((C.layer_orChild hkind ((hc c).mp h)).trans g.property)
    have hspec := OrMinimum.or_gate_spec w hkind children (hnodup.filter _) hc query
      (fun c h => hquery c (hlevel c h)) (fun c h => hisolated c (hlevel c h))
    cases hmin : children.foldl (fun acc child => OrMinimum.step acc (query child)) none with
    | none =>
      rw [hmin] at hspec
      dsimp only [children] at hmin
      simpa only [gateTallyWeight, hkind, hmin] using success_of_false hspec
    | some best =>
      rw [hmin] at hspec
      dsimp only [children] at hmin
      simp only [gateTallyWeight, hkind, hmin]
      obtain ⟨hproof, htie⟩ := hspec
      cases h : best.tied with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact ⟨((LayerTranscript.minimum_map_weight_eq_some_iff w g _).mpr hproof).symm,
          fun _ => htie.mp h⟩
      | true =>
        simp only [ite_true]
        intro hiso
        obtain ⟨p, -, -⟩ := hproof
        have hfalse := htie.mpr (hiso ((C.eval_iff_nonempty_proofTree g.val).mpr ⟨p⟩))
        rw [h] at hfalse
        contradiction

/-- Scan the next layer using the previous layer's weight query. A tied OR minimum rejects
the scan. Successful queries supply the next count and total weight. -/
@[expose] def checkNextLayer (C : LayeredSemiUnboundedCircuit G)
    [DecidableEq G] [DecidableRel C.orChild] (w : G → ℕ) (query : G → Option ℕ)
    (gates : List G) (next : List {g // C.layer g = k + 1}) : Option LayerScanTally :=
  scanWeights (fun g => C.gateTallyWeight w query gates g.val) none next ⟨0, 0, none⟩

/-- The next-layer scan succeeds exactly when that layer is isolated, returning the count of
true gates and the sum of their minimum weights. The child query must give exact minimum
weights on the isolated preceding layer. -/
theorem checkNextLayer_eq_some_iff [Fintype G] [DecidableEq G] [DecidableRel C.orChild]
    (w : G → ℕ) (query : G → Option ℕ) (gates : List G) (hnodup : gates.Nodup)
    (hall : ∀ g, g ∈ gates) (next : List {g // C.layer g = k + 1}) (hnext : next.Nodup)
    (hcomplete : ∀ g, g ∈ next)
    (hquery : ∀ c, C.layer c = k → ∀ n, query c = some n ↔
      ∃ p : ProofTree C c, IsMinOn (ProofTree.weight w) Set.univ p ∧ p.weight w = n)
    (hisolated : ∀ c, C.layer c = k → C.Eval c →
      ∃! p : ProofTree C c, IsMinOn (ProofTree.weight w) Set.univ p)
    (tally : LayerScanTally) :
    let reference := LayerTranscript.minimum C (k + 1) w
    C.checkNextLayer w query gates next = some tally ↔
      (∀ g : {g // C.layer g = k + 1}, C.Eval g.val →
        ∃! p : ProofTree C g.val, IsMinOn (ProofTree.weight w) Set.univ p) ∧
      tally =
        ⟨reference.selected.card, ∑ g ∈ reference.selected, reference.weightAt w g, none⟩ := by
  classical
  let reference := LayerTranscript.minimum C (k + 1) w
  let gateQuery (g : {g // C.layer g = k + 1}) := C.gateTallyWeight w query gates g.val
  let isolated (g : {g // C.layer g = k + 1}) := C.Eval g.val →
    ∃! p : ProofTree C g.val, IsMinOn (ProofTree.weight w) Set.univ p
  have hfull : next.toFinset = univ :=
    eq_univ_of_forall fun g => List.mem_toFinset.mpr (hcomplete g)
  have hspec (g : {g // C.layer g = k + 1}) :
      match gateQuery g with
      | none => ¬ isolated g
      | some weight => weight = (reference g).map (ProofTree.weight w) ∧ isolated g :=
    gateTallyWeight_spec w g gates hnodup hall query hquery hisolated
  have hgate (g : {g // C.layer g = k + 1}) :
      (gateQuery g).isSome ↔ isolated g := by
    have hs := hspec g
    cases h : gateQuery g with
    | none => simpa only [h, Option.isSome_none, Bool.false_eq_true, false_iff] using hs
    | some weight =>
      rw [h] at hs
      simp [hs.2]
  have hw (g : {g // C.layer g = k + 1}) (hgood : isolated g) :
      (gateQuery g).getD none = (reference g).map (ProofTree.weight w) := by
    have hs := hspec g
    cases h : gateQuery g with
    | none =>
      rw [h] at hs
      exact (hs hgood).elim
    | some weight =>
      rw [h] at hs
      exact hs.1
  change scanWeights gateQuery none next ⟨0, 0, none⟩ = some tally ↔ _
  have hscan := scanWeights_eq_some_iff gateQuery none next hnext ⟨0, 0, none⟩ tally
  dsimp only at hscan
  rw [hscan]
  simp only [hcomplete, true_implies, hgate, Nat.zero_add, hfull]
  refine and_congr_right fun hgood => ?_
  have hsel : (univ.filter fun g => ((gateQuery g).getD none).isSome) = reference.selected := by
    ext g
    simp [LayerTranscript.selected, hw g (hgood g)]
  rw [hsel]
  have hsum (g : {g // C.layer g = k + 1}) :
      ((gateQuery g).getD none).getD 0 = reference.weightAt w g := by
    rw [hw g (hgood g), LayerTranscript.weightAt]
  cases tally
  simp only [hsum, reference, LayerScanTally.mk.injEq]

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
