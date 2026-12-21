/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.LayerReplay
public import Mathlib.Data.Fintype.Fin
import CslibFrontier.Foundations.Data.Fin.Fold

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
lines 3–8 to compute each contribution to the next layer's tally. The indexed fold
`checkNextLayerM` runs that next-layer scan with effectful queries over binary gate IDs.

`NextLayerPhase` and `NextLayerState` track a paused scan. `nextLayerAction` emits a
`NextLayerAction`, with a `NextLayerResume` continuation for an effectful query.
`nextLayerAction_decreases` bounds progress, and `nextLayerAction_respectsLayer` restricts
queries to the previous layer. `runNextLayerController_eq_checkNextLayerM` identifies the
resumable runner `runNextLayerController` with the indexed fold, while
`runNextLayerController_congr` lets callers change queries outside the previous layer.
-/

public section

open Finset
open Cslib.ForMathlib.Fin (foldlMFrom foldlMFrom_zero foldlMFrom_of_le foldlMFrom_step)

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

/-- Record one checked certificate, remembering its weight when it is for the target gate. -/
@[expose] def LayerScanTally.record (tally : LayerScanTally) (weight : ℕ)
    (isTarget : Bool) : LayerScanTally :=
  ⟨tally.count + 1, tally.total + weight, if isTarget then some weight else tally.targetWeight⟩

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
      scanWeights query target gates (tally.record weight (decide (some g = target)))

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
    cases target <;> (simp [scanWeights]; grind)
  | cons g rest ih =>
    obtain ⟨hg, hnrest⟩ := List.nodup_cons.mp hn
    have hnot : g ∉ rest.toFinset.filter fun i => ((query i).getD none).isSome := by simp [hg]
    rcases hq : query g with _ | (_ | weight)
    · simp [scanWeights, hq]
    · simp [scanWeights, Finset.filter_insert, hq, ih hnrest]
    · simp only [scanWeights, LayerScanTally.record, List.toFinset_cons, Finset.filter_insert,
        hq, ih hnrest, Option.getD_some, Option.isSome_some, ↓reduceIte,
        Finset.card_insert_of_notMem hnot, Finset.sum_insert hnot, List.mem_cons,
        forall_eq_or_imp, true_and, Finset.mem_insert]
      cases target with
      | none => grind
      | some _ => split_ifs <;> grind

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
  have hw (g) : (query g).getD none = (branch g).bind (replayAtLayerGate w g) := by
    cases hc : branch g with
    | none => simp [query, hc]
    | some choices => cases hr : replayAtLayerGate w g choices <;> simp [query, hc, hr]
  have hvalid : (∀ g, (query g).isSome) ↔
      ∀ g ∈ univ.filter fun g => (branch g).isSome,
        ((branch g).bind (replayAtLayerGate w g)).isSome := by
    simp only [mem_filter, mem_univ, true_and]
    exact forall_congr' fun g => by cases hc : branch g <;> simp [query, hc]
  have hs := scanWeights_eq_some_iff query (some target) gates hn ⟨0, 0, none⟩ expected
  dsimp only at hs
  rw [LayerChoices.scan, hs]
  simp only [LayerChoices.Passes, eq_univ_of_forall fun g => List.mem_toFinset.mpr (hall g),
    hw, hall, true_implies, Nat.zero_add, and_assoc, hvalid]
  refine and_congr_right fun hv => ?_
  have hsel : (univ.filter fun g => ((branch g).bind (replayAtLayerGate w g)).isSome) =
      univ.filter fun g => (branch g).isSome := by
    ext g
    have := hv g
    cases hc : branch g <;> simp_all
  rw [hsel]
  cases hc : branch target <;> (simp [hc]; grind)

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
          (minimum target).map (ProofTree.weight w)⟩ :=
  (existsUnique_congr fun branch => by
    rw [branch.scan_eq_iff_passes w target gates hn hall]
    exact ⟨And.left, fun h =>
      ⟨h, (branch.replayAt_eq_minimum_of_passes w target hisolated h).symm⟩⟩).mpr
    (existsUnique_layerChoices_of_min_isolation w hisolated)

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
  have none_of_false {c : G} (hc : C.layer c = k) (hf : ¬ C.Eval c) : query c = none :=
    Option.eq_none_iff_forall_ne_some.mpr fun n h =>
      hf ((C.eval_iff_nonempty_proofTree c).mpr ⟨((hquery c hc n).mp h).choose⟩)
  cases inputs with
  | unary child =>
    have hc : C.layer child = k := Nat.succ.inj ((C.layer_andUnary hkind).trans hlayer)
    by_cases htrue : C.Eval child
    · obtain ⟨p, hp, hu⟩ := hisolated child hc htrue
      simp only [andMinimumWeight, (hquery child hc _).mpr ⟨p, hp, rfl⟩, Option.map_some]
      exact ⟨⟨.andUnary hkind p, (isMinOn_andUnary_iff w hkind p).mpr hp, rfl⟩,
        existsUnique_isMinOn_andUnary w hkind ⟨p, hp, hu⟩⟩
    · simpa [andMinimumWeight, none_of_false hc htrue, C.eval_andUnary hkind] using htrue
  | binary left right =>
    obtain ⟨hl, hr⟩ := C.layer_andBinary hkind
    replace hl : C.layer left = k := Nat.succ.inj (hl.trans hlayer)
    replace hr : C.layer right = k := Nat.succ.inj (hr.trans hlayer)
    by_cases hL : C.Eval left
    · by_cases hR : C.Eval right
      · obtain ⟨pl, hpl, huL⟩ := hisolated left hl hL
        obtain ⟨pr, hpr, huR⟩ := hisolated right hr hR
        simp only [andMinimumWeight, (hquery left hl _).mpr ⟨pl, hpl, rfl⟩,
          (hquery right hr _).mpr ⟨pr, hpr, rfl⟩, Option.pure_def]
        exact ⟨⟨.andBinary hkind pl pr, (isMinOn_andBinary_iff w hkind pl pr).mpr ⟨hpl, hpr⟩, rfl⟩,
          existsUnique_isMinOn_andBinary w hkind ⟨pl, hpl, huL⟩ ⟨pr, hpr, huR⟩⟩
      · cases hqL : query left <;>
          simp [andMinimumWeight, hqL, none_of_false hr hR, C.eval_andBinary hkind, hR]
    · simp [andMinimumWeight, none_of_false hl hL, C.eval_andBinary hkind, hL]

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
  rcases child with _ | weight
  · simpa [OrMinimum.step] using h
  · rcases minimum with _ | best
    · obtain rfl : weights = [] := h
      simp [OrMinimum.step, OrMinimum.matches]
    · obtain ⟨hmem, hle, htied⟩ := h
      simp only [OrMinimum.step, Option.toList_some, List.singleton_append]
      split_ifs with hlt he
      · have hnot : weight ∉ weights := fun hw => Nat.not_lt_of_ge (hle weight hw) hlt
        simp only [OrMinimum.matches, List.mem_cons, true_or, true_and, List.count_cons_self,
          List.count_eq_zero_of_not_mem hnot]
        grind
      · subst he
        have := List.count_pos_iff.mpr hmem
        simp only [OrMinimum.matches, List.mem_cons, true_or, true_and, List.count_cons_self]
        grind
      · simp only [OrMinimum.matches, List.mem_cons, List.count_cons_of_ne he]
        grind

private theorem OrMinimum.matches_foldl (minimum : Option OrMinimum)
    (children : List (Option ℕ)) (weights : List ℕ) (h : OrMinimum.matches minimum weights) :
    OrMinimum.matches (children.foldl OrMinimum.step minimum)
      (children.reverse.flatMap Option.toList ++ weights) := by
  induction children generalizing minimum weights with
  | nil => simpa using h
  | cons child children ih =>
    simpa [List.flatMap_append, List.append_assoc] using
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
    simp only [hm, List.append_nil, OrMinimum.matches] at h
    exact List.perm_nil.mp (h ▸ hreorder.symm)
  | some best =>
    simp only [hm, List.append_nil, OrMinimum.matches] at h
    exact ⟨hreorder.mem_iff.mp h.1, fun w hw => h.2.1 w (hreorder.mem_iff.mpr hw),
      hreorder.count_eq best.weight ▸ h.2.2⟩

/-- In a duplicate-free enumeration, a present minimum is tied exactly when two distinct
children have that weight. -/
private theorem OrMinimum.tied_iff {α : Type*} (children : List α) (hchildren : children.Nodup)
    (query : α → Option ℕ) {best : OrMinimum}
    (hbest : children.foldl (fun acc child => OrMinimum.step acc (query child)) none =
      some best) :
    best.tied = true ↔ ∃ u ∈ children, ∃ v ∈ children,
      u ≠ v ∧ query u = some best.weight ∧ query v = some best.weight := by
  classical
  have h := OrMinimum.foldl_spec (children.map query)
  simp only [List.foldl_map, hbest, List.filterMap_map, Function.id_comp] at h
  rw [h.2.2, List.count_filterMap, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hchildren.filter _), Finset.one_lt_card]
  simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq]
  grind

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
  rcases hbest : children.foldl (fun acc child => OrMinimum.step acc (query child)) none with
      _ | best <;>
    rw [hbest] at h
  · intro heval
    obtain ⟨c, hc, htrue⟩ := (C.eval_or hkind).mp heval
    obtain ⟨p, hp, -⟩ := hisolated c ((hchildren c).mpr hc) htrue
    exact List.not_mem_nil (h ▸ List.mem_filterMap.mpr
      ⟨c, (hchildren c).mpr hc, (hquery c ((hchildren c).mpr hc) _).mpr ⟨p, hp, rfl⟩⟩)
  · obtain ⟨c, hc, hqc⟩ := List.mem_filterMap.mp h.1
    obtain ⟨p, _, hpw⟩ := (hquery c hc _).mp hqc
    have hleTree (u : G) (hu : C.orChild g u) (t : ProofTree C u) : p.weight w ≤ t.weight w := by
      have hmu := (hchildren u).mpr hu
      obtain ⟨q, hq, -⟩ := hisolated u hmu ((C.eval_iff_nonempty_proofTree u).mpr ⟨t⟩)
      exact hpw ▸ (h.2.1 _ (List.mem_filterMap.mpr
        ⟨u, hmu, (hquery u hmu _).mpr ⟨q, hq, rfl⟩⟩)).trans (isMinOn_univ_iff.mp hq t)
    have hmin := (isMinOn_orChoice_iff w hkind ((hchildren c).mp hc) p).mpr hleTree
    refine ⟨⟨.orChoice hkind ((hchildren c).mp hc) p, hmin, congrArg (w g + ·) hpw⟩, ?_⟩
    rw [existsUnique_isMinOn_orChoice_iff w hkind ((hchildren c).mp hc) p hleTree fun q hq => by
        obtain ⟨t, -, ht⟩ := hisolated c hc ((C.eval_iff_nonempty_proofTree c).mpr ⟨p⟩)
        exact (ht q hq).trans (ht p (isMinOn_orChoice_sub w hkind ((hchildren c).mp hc) hmin)).symm,
      ← Bool.not_eq_true, OrMinimum.tied_iff children hnodup query hbest]
    refine ⟨fun hnot u hu hne q => lt_of_le_of_ne (hleTree u hu q) fun he => hnot
        ⟨u, (hchildren u).mpr hu, c, hc, hne,
          (hquery u ((hchildren u).mpr hu) _).mpr
            ⟨q, isMinOn_univ_iff.mpr fun t => he ▸ hleTree u hu t, he.symm.trans hpw⟩, hqc⟩,
      fun hstrict ⟨u, hu, v, hv, huv, hqu, hqv⟩ => ?_⟩
    have heq (a) (ha : a ∈ children) (hqa : query a = some best.weight) : a = c := by
      by_contra hac
      obtain ⟨q, -, hqw⟩ := (hquery a ha _).mp hqa
      exact Nat.not_lt_of_ge (hqw.trans hpw.symm).le (hstrict a ((hchildren a).mp ha) hac q)
    exact huv ((heq u hu hqu).trans (heq v hv hqv).symm)

/-- A repeated finite minimum rejects the gate. With no finite child the gate is false;
otherwise add the gate's own weight. -/
@[expose] def OrMinimum.finish (weight : ℕ) : Option OrMinimum → Option (Option ℕ)
  | none => some none
  | some best => if best.tied then none else some (some (weight + best.weight))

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
    OrMinimum.finish (w g) (children.foldl (fun acc child => OrMinimum.step acc (query child)) none)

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
  have hsome {n} (h : ∃ p : ProofTree C g.val,
      IsMinOn (ProofTree.weight w) Set.univ p ∧ p.weight w = n) :
      some n = (LayerTranscript.minimum C (k + 1) w g).map (ProofTree.weight w) :=
    ((LayerTranscript.minimum_map_weight_eq_some_iff w g n).mpr h).symm
  rcases hkind : C.kind g.val with b | inputs | _
  · rcases b with _ | _
    · simpa [gateTallyWeight, hkind] using success_of_false (by simp [C.eval_leaf hkind])
    · let _ := ProofTree.subsingleton_of_leaf hkind
      have hmin : IsMinOn (ProofTree.weight w) Set.univ (.leaf hkind) :=
        isMinOn_univ_iff.mpr fun p => (congrArg (ProofTree.weight w) (Subsingleton.elim _ p)).le
      simp only [gateTallyWeight, hkind, ite_true]
      exact ⟨hsome ⟨.leaf hkind, hmin, rfl⟩,
        fun _ => ⟨.leaf hkind, hmin, fun _ _ => Subsingleton.elim _ _⟩⟩
  · have hspec := andMinimumWeight_spec w hkind g.property query hquery hisolated
    rcases hweight : andMinimumWeight (w g.val) query inputs with _ | _ <;>
      simp only [gateTallyWeight, hkind, hweight] at hspec ⊢
    · exact success_of_false hspec
    · exact ⟨hsome hspec.1, fun _ => hspec.2⟩
  · let children := gates.filter fun c => decide (C.orChild g.val c)
    have hc (c : G) : c ∈ children ↔ C.orChild g.val c := by simp [children, hall]
    have hlevel (c : G) (h : c ∈ children) : C.layer c = k :=
      Nat.succ.inj ((C.layer_orChild hkind ((hc c).mp h)).trans g.property)
    have hspec := OrMinimum.or_gate_spec w hkind children (hnodup.filter _) hc query
      (fun c h => hquery c (hlevel c h)) (fun c h => hisolated c (hlevel c h))
    rcases hmin : children.foldl (fun acc child => OrMinimum.step acc (query child)) none with
        _ | best <;>
      simp only [hmin] at hspec <;>
      simp only [gateTallyWeight, OrMinimum.finish, hkind,
        show (gates.filter fun c => decide (C.orChild g.val c)).foldl
          (fun acc child => OrMinimum.step acc (query child)) none = _ from hmin]
    · exact success_of_false hspec
    · cases h : best.tied <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · exact ⟨hsome hspec.1, fun _ => hspec.2.mp h⟩
      · exact fun hiso => by
          simpa [h] using hspec.2.mpr
            (hiso ((C.eval_iff_nonempty_proofTree g.val).mpr ⟨hspec.1.choose⟩))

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
  intro reference
  let gateQuery (g : {g // C.layer g = k + 1}) := C.gateTallyWeight w query gates g.val
  let isolated (g : {g // C.layer g = k + 1}) := C.Eval g.val →
    ∃! p : ProofTree C g.val, IsMinOn (ProofTree.weight w) Set.univ p
  have hspec (g) := gateTallyWeight_spec w g gates hnodup hall query hquery hisolated
  have hgate (g) : (gateQuery g).isSome ↔ isolated g := by
    have hs := hspec g
    cases h : C.gateTallyWeight w query gates g.val <;>
      rw [h] at hs <;> simp_all [gateQuery, isolated]
  have hw (g) (hgood : isolated g) :
      (gateQuery g).getD none = (reference g).map (ProofTree.weight w) := by
    have hs := hspec g
    cases h : C.gateTallyWeight w query gates g.val <;>
      rw [h] at hs <;> simp_all [gateQuery, reference, isolated]
  have hscan := scanWeights_eq_some_iff gateQuery none next hnext ⟨0, 0, none⟩ tally
  dsimp only at hscan
  rw [checkNextLayer, hscan]
  simp only [hcomplete, true_implies, hgate, Nat.zero_add,
    eq_univ_of_forall fun g => List.mem_toFinset.mpr (hcomplete g)]
  refine and_congr_right fun hgood => ?_
  have hsel : (univ.filter fun g => ((gateQuery g).getD none).isSome) = reference.selected := by
    ext g
    simp [LayerTranscript.selected, hw g (hgood g)]
  cases tally
  rw [hsel]
  simp [reference, LayerTranscript.weightAt, fun g => hw g (hgood g)]

section IndexedNextLayer

variable {N : ℕ} {D : LayeredSemiUnboundedCircuit (Fin N)} {level : ℕ}
variable {m : Type → Type} [Monad m]

/-- Query an AND gate's children in order, stopping after a false first child. -/
private def andMinimumWeightM (weight : ℕ) (query : Fin N → m (Option ℕ)) :
    AndInputs (Fin N) → m (Option ℕ)
  | .unary child => do
    return (← query child).map (weight + ·)
  | .binary left right => do
    match ← query left with
    | none => return none
    | some lw => return (← query right).map (weight + lw + ·)

private def orMinimumStep (D : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel D.orChild]
    (g : Fin N) (query : Fin N → m (Option ℕ)) (acc : Option OrMinimum) (c : Fin N) :
    m (Option OrMinimum) :=
  if D.orChild g c then do return OrMinimum.step acc (← query c)
  else pure acc

/-- The bounded scan queries only OR children and keeps one minimum and tie flag. -/
private def gateTallyWeightM (D : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel D.orChild] (w : Fin N → ℕ) (query : Fin N → m (Option ℕ))
    (g : Fin N) : m (Option (Option ℕ)) := do
  match D.kind g with
  | .leaf b => return some (if b then some (w g) else none)
  | .and inputs => return some (← andMinimumWeightM (w g) query inputs)
  | .or =>
    let best ← Fin.foldlM N (orMinimumStep D g query) none
    return OrMinimum.finish (w g) best

private theorem gateTallyWeightM_eq_pure [LawfulMonad m] [DecidableRel D.orChild]
    (w : Fin N → ℕ) (query : Fin N → Option ℕ) (call : Fin N → m (Option ℕ))
    (hcall : ∀ c, D.layer c = level → call c = pure (query c))
    (g : {g // D.layer g = level + 1}) :
    gateTallyWeightM D w call g.val = pure (D.gateTallyWeight w query (List.finRange N) g.val) := by
  rcases hk : D.kind g.val with b | (c | ⟨l, r⟩) | _
  · simp [gateTallyWeightM, gateTallyWeight, hk]
  · simp [gateTallyWeightM, gateTallyWeight, andMinimumWeightM, andMinimumWeight, hk,
      hcall c (Nat.succ.inj ((D.layer_andUnary hk).trans g.property))]
  · obtain ⟨hl, hr⟩ := D.layer_andBinary hk
    cases h : query l <;>
      simp [gateTallyWeightM, gateTallyWeight, andMinimumWeightM, andMinimumWeight, hk,
        hcall l (Nat.succ.inj (hl.trans g.property)),
        hcall r (Nat.succ.inj (hr.trans g.property)), h, Option.map_eq_bind]
  · have hw (acc : Option OrMinimum) (c : Fin N) :
        orMinimumStep D g.val call acc c =
          pure (if D.orChild g.val c then OrMinimum.step acc (query c) else acc) := by
      by_cases hc : D.orChild g.val c
      · simp [orMinimumStep, hc, hcall c (Nat.succ.inj ((D.layer_orChild hk hc).trans g.property))]
      · simp [orMinimumStep, hc]
    simp only [gateTallyWeightM, gateTallyWeight, hk, funext₂ hw, Fin.foldlM_eq_foldlM_finRange,
      List.foldlM_pure, pure_bind, List.foldl_ite_left]

private def onNextLayer (D : LayeredSemiUnboundedCircuit (Fin N)) (level : ℕ) (g : Fin N) :
    Option {g // D.layer g = level + 1} :=
  if h : D.layer g = level + 1 then some ⟨g, h⟩ else none

/-- Apply a gate contribution. The outer absence records a tied minimum. -/
@[expose] def LayerScanTally.extendNext (tally : Option LayerScanTally)
    (weight : Option (Option ℕ)) : Option LayerScanTally :=
  tally.bind fun acc => weight.map fun value => value.elim acc (fun n => acc.record n false)

private def nextTallyStepM (D : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel D.orChild] (w : Fin N → ℕ) (call : Fin N → m (Option ℕ))
    (tally : Option LayerScanTally) (g : Fin N) : m (Option LayerScanTally) := do
  match tally with
  | none => return none
  | some _ => return LayerScanTally.extendNext tally (← gateTallyWeightM D w call g)

private def nextLayerFoldStep (D : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel D.orChild] (level : ℕ) (w : Fin N → ℕ)
    (call : Fin N → m (Option ℕ)) (tally : Option LayerScanTally) (g : Fin N) :
    m (Option LayerScanTally) :=
  match onNextLayer D level g with
  | some gate => nextTallyStepM D w call tally gate.val
  | none => pure tally

/-- Scan the next layer by increasing gate ID, keeping only the current tally and, at an
OR gate, a child cursor and its running minimum. An absent callback weight denotes a false
child. An absent final tally denotes a tie, with callback failure left to the ambient monad. -/
def checkNextLayerM (D : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel D.orChild] (level : ℕ) (w : Fin N → ℕ)
    (call : Fin N → m (Option ℕ)) : m (Option LayerScanTally) :=
  Fin.foldlM N (nextLayerFoldStep D level w call) (some ⟨0, 0, none⟩)

private theorem foldl_extendNextTally {G : Type} [DecidableEq G]
    (weight : G → Option (Option ℕ)) (gates : List G) (tally : Option LayerScanTally) :
    gates.foldl (fun acc g => LayerScanTally.extendNext acc (weight g)) tally =
      tally.bind (scanWeights weight none gates) := by
  induction gates generalizing tally with
  | nil => cases tally <;> rfl
  | cons g rest ih =>
    rw [List.foldl_cons, ih]
    rcases tally with _ | acc
    · rfl
    · rcases hw : weight g with _ | (_ | _) <;> simp [LayerScanTally.extendNext, scanWeights, hw]

private theorem checkNextLayerM_eq_pure [LawfulMonad m] [DecidableRel D.orChild]
    (w : Fin N → ℕ) (query : Fin N → Option ℕ) (call : Fin N → m (Option ℕ))
    (hcall : ∀ c, D.layer c = level → call c = pure (query c)) :
    D.checkNextLayerM level w call =
      pure (D.checkNextLayer w query (List.finRange N)
        ((List.finRange N).filterMap (onNextLayer D level))) := by
  let f (acc : Option LayerScanTally) (g : {g // D.layer g = level + 1}) :=
    nextTallyStepM D w call acc g.val
  have he (acc : Option LayerScanTally) (g : {g // D.layer g = level + 1}) :
      f acc g = pure (LayerScanTally.extendNext acc
        (D.gateTallyWeight w query (List.finRange N) g.val)) := by
    cases acc with
    | none => rfl
    | some _ => simp [f, nextTallyStepM, gateTallyWeightM_eq_pure w query call hcall g]
  rw [checkNextLayerM, Fin.foldlM_eq_foldlM_finRange]
  have h1 : (List.finRange N).foldlM (nextLayerFoldStep D level w call) (some ⟨0, 0, none⟩) =
      ((List.finRange N).filterMap (onNextLayer D level)).foldlM f (some ⟨0, 0, none⟩) :=
    (congrArg (fun step => (List.finRange N).foldlM step _) (funext₂ fun _ g => by
      unfold nextLayerFoldStep
      cases onNextLayer D level g <;> rfl)).trans (List.foldlM_filterMap ..).symm
  rw [h1, funext₂ he, List.foldlM_pure, foldl_extendNextTally]
  rfl

/-- If each previous-layer query returns exactly its reference weight, the scan returns the
next layer's tally when that layer is isolated and reports a tie otherwise. The result is
pure in the callback monad, so in the list interpretation it has exactly one outcome. -/
theorem checkNextLayerM_correct [LawfulMonad m] [DecidableRel D.orChild]
    (w : Fin N → ℕ) (call : Fin N → m (Option ℕ))
    (hcall : ∀ g : {g // D.layer g = level},
      call g.val = pure (((LayerTranscript.minimum D level w) g).map (ProofTree.weight w)))
    (hisolated : ∀ g : {g // D.layer g = level}, D.Eval g.val →
      ∃! p : ProofTree D g.val, IsMinOn (ProofTree.weight w) Set.univ p) :
    let next := LayerTranscript.minimum D (level + 1) w
    let Isolated := ∀ g : {g // D.layer g = level + 1}, D.Eval g.val →
      ∃! p : ProofTree D g.val, IsMinOn (ProofTree.weight w) Set.univ p
    (Isolated → D.checkNextLayerM level w call =
      pure (some ⟨next.selected.card, ∑ g ∈ next.selected, next.weightAt w g, none⟩)) ∧
    (¬ Isolated → D.checkNextLayerM level w call = pure none) := by
  classical
  intro next isolated
  let query (c : Fin N) :=
    if h : D.layer c = level then ((LayerTranscript.minimum D level w) ⟨c, h⟩).map
      (ProofTree.weight w) else none
  rw [checkNextLayerM_eq_pure w query call fun c hc => by
    simpa only [query, dite_eq_left hc] using hcall ⟨c, hc⟩]
  have hnodup : ((List.finRange N).filterMap (onNextLayer D level)).Nodup :=
    (List.nodup_finRange N).filterMap fun a b g ha hb => by
      simp only [onNextLayer, Option.mem_def] at ha hb
      split_ifs at ha hb
      simp_all [Subtype.ext_iff]
  have hs (t : LayerScanTally) :
      D.checkNextLayer w query (List.finRange N)
        ((List.finRange N).filterMap (onNextLayer D level)) = some t ↔
      isolated ∧ t = ⟨next.selected.card, ∑ g ∈ next.selected, next.weightAt w g, none⟩ :=
    checkNextLayer_eq_some_iff w query (List.finRange N) (List.nodup_finRange N) List.mem_finRange
      _ hnodup (fun g =>
        List.mem_filterMap.mpr ⟨g.val, List.mem_finRange _, by simp [onNextLayer, g.property]⟩)
      (fun c hc n => by
        simpa only [query, dite_eq_left hc] using
          LayerTranscript.minimum_map_weight_eq_some_iff w ⟨c, hc⟩ n)
      (fun c hc => hisolated ⟨c, hc⟩) t
  refine ⟨fun hi => congrArg pure ((hs _).mpr ⟨hi, rfl⟩), fun hi => congrArg pure <|
    Option.eq_none_iff_forall_ne_some.mpr fun t ht => hi ((hs t).mp ht).1⟩

/-- The finite control either inspects the next parent or retains the work of one parent. -/
inductive NextLayerPhase (Index : Type) where
  | inspect
  | andRight (child : Index) (partialWeight : ℕ)
  | orChildren (cursor : ℕ) (ownWeight : ℕ) (best : Option OrMinimum)

/-- The outer cursor, the accumulated tally, and the current parent phase. -/
structure NextLayerState (Index : Type) where
  /-- Index of the parent gate being processed, or the gate count once the scan finishes. -/
  parent : ℕ
  /-- Running tally, with `none` recording a tied minimum. -/
  tally : Option LayerScanTally
  /-- Work still needed to determine the current parent's contribution. -/
  phase : NextLayerPhase Index

/-- The data needed to resume after the requested child returns. -/
inductive NextLayerResume (Index : Type) where
  | record (partialWeight : ℕ)
  | andFirst (right : Index) (ownWeight : ℕ)
  | orChild (cursor : ℕ) (ownWeight : ℕ) (best : Option OrMinimum)

/-- One controller step advances its state, requests a child, or returns its tally. -/
inductive NextLayerAction (Index : Type) where
  | advance (state : NextLayerState Index)
  | query (child : Index) (resume : NextLayerResume Index)
  | done (result : Option LayerScanTally)

/-- Record the completed gate and advance the parent cursor. -/
@[expose] def NextLayerState.finishGate {Index : Type} (state : NextLayerState Index)
    (contribution : Option (Option ℕ)) : NextLayerState Index :=
  ⟨state.parent + 1, LayerScanTally.extendNext state.tally contribution, .inspect⟩

/-- Resume with an admitted reply. An absent weight denotes a false child. -/
@[expose] def NextLayerState.continueQuery {Index : Type} (state : NextLayerState Index)
    (resume : NextLayerResume Index) (answer : Option ℕ) : NextLayerState Index :=
  match resume with
  | .record partialWeight => state.finishGate (some (answer.map (partialWeight + ·)))
  | .andFirst right ownWeight =>
    match answer with
    | none => state.finishGate (some none)
    | some weight => { state with phase := .andRight right (ownWeight + weight) }
  | .orChild cursor ownWeight best =>
    { state with phase := .orChildren (cursor + 1) ownWeight (OrMinimum.step best answer) }

/-- Transport child identifiers while keeping the counters and weights. -/
@[expose] def NextLayerState.mapIndex {I J : Type} (f : I → J)
    (state : NextLayerState I) : NextLayerState J :=
  ⟨state.parent, state.tally, match state.phase with
    | .inspect => .inspect
    | .andRight child weight => .andRight (f child) weight
    | .orChildren cursor weight best => .orChildren cursor weight best⟩

/-- Transport the child identifier retained by a continuation. -/
@[expose] def NextLayerResume.mapIndex {I J : Type} (f : I → J) :
    NextLayerResume I → NextLayerResume J
  | .record weight => .record weight
  | .andFirst right weight => .andFirst (f right) weight
  | .orChild cursor weight best => .orChild cursor weight best

/-- Erasing a bounded index to its binary number commutes with reply processing. -/
theorem NextLayerState.mapIndex_continueQuery {I J : Type} (f : I → J)
    (state : NextLayerState I) (resume : NextLayerResume I) (answer : Option ℕ) :
    (state.continueQuery resume answer).mapIndex f =
      (state.mapIndex f).continueQuery (resume.mapIndex f) answer := by
  cases resume <;> cases answer <;> rfl

/-- Choose the next action for an in-range parent with a live tally. Inspection supplies
the kind and weight of a parent on the target layer. The edge lookup is only needed at
the current OR cursor. -/
@[expose] def NextLayerState.selectActive {Index : Type} (state : NextLayerState Index)
    (count : ℕ) (kind : Option (GateKind Index)) (weight : ℕ)
    (edge : Fin count → Option Index) : NextLayerAction Index :=
  match state.phase with
  | .inspect =>
    match kind with
    | none => .advance (state.finishGate (some none))
    | some (.leaf b) =>
      .advance (state.finishGate (some (if b then some weight else none)))
    | some (.and (.unary child)) => .query child (.record weight)
    | some (.and (.binary left right)) => .query left (.andFirst right weight)
    | some .or => .advance { state with phase := .orChildren 0 weight none }
  | .andRight child partialWeight => .query child (.record partialWeight)
  | .orChildren cursor ownWeight best =>
    if hc : cursor < count then
      match edge ⟨cursor, hc⟩ with
      | some child => .query child (.orChild cursor ownWeight best)
      | none => .advance { state with phase := .orChildren (cursor + 1) ownWeight best }
    else .advance (state.finishGate (OrMinimum.finish ownWeight best))

/-- Select the next action, checking the parent bound and whether a tie has invalidated
the tally before inspecting gate metadata. -/
@[expose] def NextLayerState.selectAction {Index : Type} (state : NextLayerState Index)
    (count : ℕ) (layerKind : Fin count → Option (GateKind Index)) (weight : Fin count → ℕ)
    (edge : Fin count → Fin count → Option Index) : NextLayerAction Index :=
  if h : state.parent < count then
    match state.tally with
    | none => .advance (state.finishGate none)
    | some _ =>
      let parent : Fin count := ⟨state.parent, h⟩
      state.selectActive count (layerKind parent) (weight parent) (edge parent)
  else .done state.tally

/-- Transport child identifiers in an action, including any suspended continuation. -/
@[expose] def NextLayerAction.mapIndex {I J : Type} (f : I → J) :
    NextLayerAction I → NextLayerAction J
  | .advance next => .advance (next.mapIndex f)
  | .query child resume => .query (f child) (resume.mapIndex f)
  | .done tally => .done tally

/-- Gate metadata and retained identifiers can be transported before choosing the action. -/
theorem NextLayerState.mapIndex_selectAction {I J : Type} (f : I → J)
    (state : NextLayerState I) (count : ℕ)
    (layerKind : Fin count → Option (GateKind I)) (weight : Fin count → ℕ)
    (edge : Fin count → Fin count → Option I) :
    (state.selectAction count layerKind weight edge).mapIndex f =
      (state.mapIndex f).selectAction count (fun p => (layerKind p).map (GateKind.map f))
        weight (fun p c => (edge p c).map f) := by
  obtain ⟨parent, tally, phase⟩ := state
  by_cases hp : parent < count
  · rcases tally with _ | tally
    · simp [selectAction, hp, mapIndex, NextLayerAction.mapIndex, finishGate]
    · rcases phase with _ | ⟨_, _⟩ | ⟨cursor, _, _⟩
      · rcases hk : layerKind ⟨parent, hp⟩ with _ | (_ | (_ | _) | _) <;>
          simp [selectAction, selectActive, hp, hk, mapIndex, NextLayerAction.mapIndex,
            NextLayerResume.mapIndex, finishGate, GateKind.map, AndInputs.map]
      · simp [selectAction, selectActive, hp, mapIndex, NextLayerAction.mapIndex,
          NextLayerResume.mapIndex]
      · by_cases hc : cursor < count
        · cases he : edge ⟨parent, hp⟩ ⟨cursor, hc⟩ <;>
            simp [selectAction, selectActive, hp, hc, he, mapIndex, NextLayerAction.mapIndex,
              NextLayerResume.mapIndex]
        · simp [selectAction, selectActive, hp, hc, mapIndex, NextLayerAction.mapIndex, finishGate]
  · simp [selectAction, hp, mapIndex, NextLayerAction.mapIndex]

/-- Use the circuit's layer and edge queries to obtain the next controller action. -/
@[expose] def nextLayerAction (D : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel D.orChild]
    (level : ℕ) (w : Fin N → ℕ) (state : NextLayerState (Fin N)) : NextLayerAction (Fin N) :=
  state.selectAction N (fun p => if D.layer p = level + 1 then some (D.kind p) else none)
    w (fun p c => if D.orChild p c then some c else none)

private def nextLayerRemaining (D : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel D.orChild] (level : ℕ) (w : Fin N → ℕ)
    (call : Fin N → m (Option ℕ)) (state : NextLayerState (Fin N)) : m (Option LayerScanTally) :=
  let loop := foldlMFrom (nextLayerFoldStep D level w call)
  let finish (contribution : Option (Option ℕ)) :=
    let next := state.finishGate contribution
    loop next.tally next.parent
  match state.phase, state.tally with
  | .inspect, _ | _, none => loop state.tally state.parent
  | .andRight child partialWeight, some _ =>
    if state.parent < N then do
      let answer ← call child
      finish (some (answer.map (partialWeight + ·)))
    else pure state.tally
  | .orChildren cursor ownWeight best, some _ =>
    if h : state.parent < N then do
      let parent : Fin N := ⟨state.parent, h⟩
      let minimum ← foldlMFrom (orMinimumStep D parent call) best cursor
      finish (OrMinimum.finish ownWeight minimum)
    else pure state.tally

/-- Execute one scan action with a child query and a continuation for the remaining work. -/
@[expose] def runLayerAction (call : Fin N → m (Option ℕ))
    (run : NextLayerState (Fin N) → m (Option LayerScanTally)) (state : NextLayerState (Fin N)) :
    NextLayerAction (Fin N) → m (Option LayerScanTally)
  | .advance next => run next
  | .query child resume => do
    let answer ← call child
    run (state.continueQuery resume answer)
  | .done result => pure result

/-- The resumable action uses exactly the callbacks in the indexed fold, with no call on a skip. -/
private theorem nextLayerRemaining_step [LawfulMonad m] [DecidableRel D.orChild]
    (level : ℕ) (w : Fin N → ℕ) (call : Fin N → m (Option ℕ)) (state : NextLayerState (Fin N)) :
    nextLayerRemaining D level w call state =
      runLayerAction call (nextLayerRemaining D level w call) state
        (nextLayerAction D level w state) := by
  obtain ⟨parent, tally, phase⟩ := state
  by_cases hp : parent < N
  · simp only [nextLayerAction, NextLayerState.selectAction, NextLayerState.selectActive, hp,
      ↓reduceDIte]
    rcases tally with _ | _
    · have hstep : nextLayerFoldStep D level w call none ⟨parent, hp⟩ = pure none := by
        cases h : onNextLayer D level ⟨parent, hp⟩ <;> simp [nextLayerFoldStep, nextTallyStepM, h]
      cases phase <;> simp [nextLayerRemaining, runLayerAction, NextLayerState.finishGate,
        foldlMFrom_step _ _ hp, hstep, LayerScanTally.extendNext]
    · rcases phase with _ | ⟨_, _⟩ | ⟨cursor, _, _⟩
      · dsimp only [nextLayerRemaining]
        rw [foldlMFrom_step _ _ hp]
        by_cases hl : D.layer ⟨parent, hp⟩ = level + 1
        · simp only [nextLayerFoldStep, onNextLayer, nextTallyStepM, gateTallyWeightM,
            dite_eq_left hl, ite_eq_left hl]
          rcases D.kind ⟨parent, hp⟩ with _ | (_ | _) | _
          · simp [runLayerAction, NextLayerState.finishGate, nextLayerRemaining]
          · simp [andMinimumWeightM, runLayerAction, NextLayerState.continueQuery,
              NextLayerState.finishGate, nextLayerRemaining]
          · simp only [andMinimumWeightM, runLayerAction, bind_assoc]
            refine congrArg (call _ >>= ·) (funext fun ans => ?_)
            cases ans <;> simp [NextLayerState.continueQuery, NextLayerState.finishGate,
              nextLayerRemaining, hp]
          · simp [runLayerAction, NextLayerState.finishGate, nextLayerRemaining, hp]
        · simp [nextLayerFoldStep, onNextLayer, hl, runLayerAction, NextLayerState.finishGate,
            LayerScanTally.extendNext, nextLayerRemaining]
      · simp [nextLayerRemaining, hp, runLayerAction, NextLayerState.continueQuery,
          NextLayerState.finishGate]
      · by_cases hc : cursor < N
        · by_cases he : D.orChild ⟨parent, hp⟩ ⟨cursor, hc⟩ <;>
            simp [nextLayerRemaining, hp, hc, he, runLayerAction, NextLayerState.continueQuery,
              NextLayerState.finishGate, foldlMFrom_step _ _ hc, orMinimumStep, bind_assoc]
        · simp [nextLayerRemaining, hp, hc, runLayerAction,
            foldlMFrom_of_le _ _ (Nat.le_of_not_gt hc), NextLayerState.finishGate]
  · cases phase <;> cases tally <;>
      simp [nextLayerRemaining, nextLayerAction, NextLayerState.selectAction, hp,
        runLayerAction, foldlMFrom_of_le _ _ (Nat.le_of_not_gt hp)]


/-- Bound the remaining controller steps using the parent cursor and the scan phase. -/
@[expose] def NextLayerState.rank {Index : Type} (state : NextLayerState Index) (N : ℕ) : ℕ :=
  (N - state.parent) * (N + 3) + match state.phase with
  | .inspect => N + 2
  | .andRight .. => 1
  | .orChildren cursor _ _ => N - cursor + 1

theorem NextLayerState.rank_pos {Index : Type} (state : NextLayerState Index) (N : ℕ) :
    0 < state.rank N := by
  obtain ⟨_, _, phase⟩ := state
  cases phase <;> simp only [NextLayerState.rank] <;> omega

theorem NextLayerState.rank_le {Index : Type} (state : NextLayerState Index) (N : ℕ) :
    state.rank N ≤ N * (N + 3) + (N + 2) := by
  obtain ⟨parent, _, phase⟩ := state
  have h := Nat.mul_le_mul_right (N + 3) (Nat.sub_le N parent)
  cases phase <;> simp only [rank] <;> omega

@[simp] theorem NextLayerState.rank_mapIndex {I J : Type} (f : I → J)
    (state : NextLayerState I) (N : ℕ) : (state.mapIndex f).rank N = state.rank N := by
  obtain ⟨_, _, phase⟩ := state
  cases phase <;> rfl

private theorem NextLayerState.finishGate_rank_lt (state : NextLayerState (Fin N))
    (hp : state.parent < N) (contribution : Option (Option ℕ)) :
    (state.finishGate contribution).rank N < state.rank N := by
  have he : (N - state.parent) * (N + 3) = (N - (state.parent + 1)) * (N + 3) + (N + 3) := by
    rw [← Nat.add_one_mul, show N - (state.parent + 1) + 1 = N - state.parent by omega]
  simp only [rank, finishGate, he]
  omega

/-- A command either terminates or strictly decreases the controller rank under every reply. -/
@[expose] def NextLayerAction.Decreases (state : NextLayerState (Fin N)) :
    NextLayerAction (Fin N) → Prop
  | .advance next => next.rank N < state.rank N
  | .query _ resume => ∀ answer, (state.continueQuery resume answer).rank N < state.rank N
  | .done _ => True

/-- Every indexed controller action decreases its remaining-step rank or terminates. -/
theorem nextLayerAction_decreases [DecidableRel D.orChild]
    (level : ℕ) (w : Fin N → ℕ) (state : NextLayerState (Fin N)) :
    (nextLayerAction D level w state).Decreases state := by
  obtain ⟨parent, tally, phase⟩ := state
  by_cases hp : parent < N
  · have hfin (c) := NextLayerState.finishGate_rank_lt (N := N) ⟨parent, tally, phase⟩ hp c
    simp only [nextLayerAction, NextLayerState.selectAction, NextLayerState.selectActive, hp,
      ↓reduceDIte]
    rcases tally with _ | _
    · exact hfin none
    · rcases phase with _ | ⟨_, _⟩ | ⟨cursor, _, _⟩
      · by_cases hl : D.layer ⟨parent, hp⟩ = level + 1 <;> simp only [hl, ↓reduceIte]
        · rcases D.kind ⟨parent, hp⟩ with _ | (_ | _) | _
          · exact hfin _
          · exact fun _ => hfin _
          · rintro (_ | _)
            · exact hfin _
            · exact Nat.add_lt_add_left (by omega : 1 < N + 2) _
          · simp [NextLayerAction.Decreases, NextLayerState.rank]
        · exact hfin _
      · exact fun _ => hfin _
      · by_cases hc : cursor < N <;> simp only [hc, ↓reduceDIte]
        · by_cases he : D.orChild ⟨parent, hp⟩ ⟨cursor, hc⟩ <;> simp only [he, ↓reduceIte]
          · exact fun _ => Nat.add_lt_add_left (by omega : N - (cursor + 1) + 1 < N - cursor + 1) _
          · exact Nat.add_lt_add_left (by omega : N - (cursor + 1) + 1 < N - cursor + 1) _
        · exact hfin _
  · simp [nextLayerAction, NextLayerState.selectAction, hp, NextLayerAction.Decreases]

/-- Run the scan from a suspended state with a supplied bound on the remaining control steps. -/
@[expose] def runNextLayerFrom (D : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel D.orChild] (level : ℕ) (w : Fin N → ℕ) (call : Fin N → m (Option ℕ)) :
    ℕ → NextLayerState (Fin N) → m (Option LayerScanTally)
  | 0, _ => pure none
  | fuel + 1, state =>
    runLayerAction call (runNextLayerFrom D level w call fuel) state
      (nextLayerAction D level w state)

private theorem runNextLayerFrom_eq_remaining [LawfulMonad m] [DecidableRel D.orChild]
    (level : ℕ) (w : Fin N → ℕ) (call : Fin N → m (Option ℕ))
    (fuel : ℕ) (state : NextLayerState (Fin N)) (hFuel : state.rank N < fuel) :
    runNextLayerFrom D level w call fuel state = nextLayerRemaining D level w call state := by
  induction fuel generalizing state with
  | zero => exact (Nat.not_lt_zero _ hFuel).elim
  | succ fuel ih =>
    rw [runNextLayerFrom, nextLayerRemaining_step (D := D) level w call state]
    have h := nextLayerAction_decreases (D := D) level w state
    cases ha : nextLayerAction D level w state with
    | advance next => exact ih next ((ha ▸ h).trans_le (Nat.le_of_lt_succ hFuel))
    | query _ _ =>
      exact congrArg (call _ >>= ·)
        (funext fun ans => ih _ ((ha ▸ h) ans |>.trans_le (Nat.le_of_lt_succ hFuel)))
    | done _ => rfl

/-- Run the next-layer controller with a quadratic bound on its control steps. Child
weights arrive through the callback. A successful absent result is a tied minimum. -/
@[expose] def runNextLayerController (D : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel D.orChild] (level : ℕ) (w : Fin N → ℕ) (call : Fin N → m (Option ℕ)) :
    m (Option LayerScanTally) :=
  runNextLayerFrom D level w call (N * (N + 3) + (N + 2) + 1)
    ⟨0, some ⟨0, 0, none⟩, .inspect⟩

/-- Resuming from child replies has exactly the outcomes of the indexed next-layer scan.
In the list interpretation this also preserves the multiplicity of equal outcomes. -/
theorem runNextLayerController_eq_checkNextLayerM [LawfulMonad m] [DecidableRel D.orChild]
    (level : ℕ) (w : Fin N → ℕ) (call : Fin N → m (Option ℕ)) :
    D.runNextLayerController level w call = D.checkNextLayerM level w call := by
  unfold runNextLayerController
  rw [runNextLayerFrom_eq_remaining]
  · exact foldlMFrom_zero _ _
  · exact Nat.lt_succ_self _


/-- A suspended child or OR scan of an in-range parent belongs to the relevant layer. -/
@[expose] def NextLayerState.RespectsLayer (D : LayeredSemiUnboundedCircuit (Fin N))
    (level : ℕ) (state : NextLayerState (Fin N)) : Prop :=
  ∀ hp : state.parent < N,
    match state.phase with
    | .inspect => True
    | .andRight child _ => D.layer child = level
    | .orChildren .. =>
      D.layer ⟨state.parent, hp⟩ = level + 1 ∧ D.kind ⟨state.parent, hp⟩ = .or

/-- An action preserves the layer invariant and queries only the preceding layer. -/
@[expose] def NextLayerAction.RespectsLayer (D : LayeredSemiUnboundedCircuit (Fin N))
    (level : ℕ) (state : NextLayerState (Fin N)) : NextLayerAction (Fin N) → Prop
  | .advance next => next.RespectsLayer D level
  | .query child resume =>
    D.layer child = level ∧ ∀ answer, (state.continueQuery resume answer).RespectsLayer D level
  | .done _ => True

/-- Selecting an action preserves the layer invariant of the indexed controller. -/
theorem nextLayerAction_respectsLayer [DecidableRel D.orChild]
    (level : ℕ) (w : Fin N → ℕ) (state : NextLayerState (Fin N))
    (hs : state.RespectsLayer D level) :
    (nextLayerAction D level w state).RespectsLayer D level state := by
  obtain ⟨parent, tally, phase⟩ := state
  by_cases hp : parent < N
  · simp only [nextLayerAction, NextLayerState.selectAction, NextLayerState.selectActive, hp,
      ↓reduceDIte]
    rcases tally with _ | _
    · exact fun _ => trivial
    · rcases phase with _ | ⟨_, _⟩ | ⟨cursor, _, _⟩
      · by_cases hl : D.layer ⟨parent, hp⟩ = level + 1 <;> simp only [hl, ↓reduceIte]
        · rcases hk : D.kind ⟨parent, hp⟩ with _ | (c | ⟨l, r⟩) | _
          · exact fun _ => trivial
          · exact ⟨Nat.succ.inj ((D.layer_andUnary hk).trans hl), fun _ _ => trivial⟩
          · obtain ⟨hL, hR⟩ := D.layer_andBinary hk
            refine ⟨Nat.succ.inj (hL.trans hl), fun ans => ?_⟩
            cases ans <;> simp [NextLayerState.continueQuery, NextLayerState.finishGate,
              NextLayerState.RespectsLayer, Nat.succ.inj (hR.trans hl)]
          · exact fun _ => ⟨hl, hk⟩
        · exact fun _ => trivial
      · exact ⟨hs hp, fun _ _ => trivial⟩
      · obtain ⟨hl, hk⟩ := hs hp
        by_cases hc : cursor < N <;> simp only [hc, ↓reduceDIte]
        · by_cases he : D.orChild ⟨parent, hp⟩ ⟨cursor, hc⟩ <;> simp only [he, ↓reduceIte]
          · exact ⟨Nat.succ.inj ((D.layer_orChild hk he).trans hl), fun _ _ => ⟨hl, hk⟩⟩
          · exact fun _ => ⟨hl, hk⟩
        · exact fun _ => trivial
  · simp [nextLayerAction, NextLayerState.selectAction, hp, NextLayerAction.RespectsLayer]

private theorem runNextLayerFrom_congr [DecidableRel D.orChild]
    (level : ℕ) (w : Fin N → ℕ) (call other : Fin N → m (Option ℕ))
    (agree : ∀ child, D.layer child = level → call child = other child)
    (fuel : ℕ) (state : NextLayerState (Fin N)) (hs : state.RespectsLayer D level) :
    runNextLayerFrom D level w call fuel state = runNextLayerFrom D level w other fuel state := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
    have h := nextLayerAction_respectsLayer level w state hs
    simp only [runNextLayerFrom]
    cases ha : nextLayerAction D level w state with
    | advance next =>
      rw [ha] at h
      exact ih next h
    | query child resume =>
      rw [ha] at h
      obtain ⟨hc, hNext⟩ := h
      simp only [runLayerAction, agree child hc]
      exact congrArg (other child >>= ·) (funext fun reply => ih _ (hNext reply))
    | done _ => rfl

/-- Only replies from the preceding layer can affect this controller. The callback can
have arbitrary effects on other inputs, including failure. -/
theorem runNextLayerController_congr [DecidableRel D.orChild]
    (level : ℕ) (w : Fin N → ℕ) (call other : Fin N → m (Option ℕ))
    (agree : ∀ child, D.layer child = level → call child = other child) :
    D.runNextLayerController level w call = D.runNextLayerController level w other :=
  runNextLayerFrom_congr level w call other agree _ _ (fun _ => trivial)


end IndexedNextLayer

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
