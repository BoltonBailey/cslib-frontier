/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Trace replay and indexed branching with partial steps

For a labelled step function returning `Option`, folding the function over a trace succeeds
exactly when the corresponding labelled multistep relation holds. When outgoing partial steps
are presented as an ordered list `nexts : State → List (Option State)` together with a decidable
halting predicate `halted : State → Bool` (`Cslib.LTS.IndexedPartialStep`), the finite set of
first-halting traces within a clock bound `fuel` is computable and stabilizes once every branch
halts within `fuel` steps (`Cslib.LTS.IndexedPartialStep.HaltsWithin`).

## Main definitions

* `Cslib.LTS.IndexedPartialStep`: a transition system with a Boolean halting predicate and an
  ordered list of outgoing partial-step outcomes at each state.
* `Cslib.LTS.IndexedPartialStep.step?`, `Cslib.LTS.IndexedPartialStep.runBranch`: indexed partial
  step lookup and trace replay without post-halt padding.
* `Cslib.LTS.IndexedPartialStep.branches`: computable finite enumeration of first-halting traces
  within a fuel bound.
* `Cslib.LTS.IndexedPartialStep.HaltsWithin`: all-branches clock bound excluding stuck states and
  failed (`none`) outgoing occurrences.
* `Cslib.LTS.IndexedPartialStep.branchCount`: count of terminal branches whose final state
  satisfies a Boolean verdict.

## Main results

* `Cslib.LTS.foldlM_eq_some_iff_mTr`: successful replay is equivalent to a labelled
  multistep execution in the graph of the partial step function.
* `Cslib.LTS.foldlM_eq_if_nil_of_step_none`: replay from a state with no outgoing partial steps
  succeeds only on the empty trace.
* `Cslib.LTS.foldlM_map_of_step_map`: a state map commuting with partial steps commutes with
  replay.
* `Cslib.LTS.foldlM_unique_of_step_unique`: unique outgoing labels force terminal replays from the
  same state to coincide.
* `Cslib.LTS.MTr.eq_of_length_eq_of_unique_step`: a step relation that uniquely determines its label
  and target has unique equal-length executions.
* `Cslib.LTS.CanReach.trans`: reachability in an LTS is transitive.
* `Cslib.LTS.CanReach.stepL`, `Cslib.LTS.CanReach.stepR`: prepending or appending a single labelled
  transition preserves reachability.
* `Cslib.LTS.IndexedPartialStep.mem_branches_iff`: `branches` enumerates exactly the bounded
  first-halting replays.
* `Cslib.LTS.IndexedPartialStep.HaltsWithin.branches_eq`,
  `Cslib.LTS.IndexedPartialStep.HaltsWithin.branchCount_eq`: sufficient clocks are stable under
  fuel increase.
* `Cslib.LTS.IndexedPartialStep.HaltsWithin.branchCount_pos_iff`: positive branch count is
  equivalent to existence of a halted replay satisfying the verdict.
* `Cslib.LTS.IndexedPartialStep.haltsWithin_of_invariant`,
  `Cslib.LTS.IndexedPartialStep.HaltsWithin.map`: invariant-based certification and simulation
  transfer for `HaltsWithin`.
* `Cslib.LTS.IndexedPartialStep.branchCount_add_not`,
  `Cslib.LTS.IndexedPartialStep.branchCount_succ`: complementary-verdict partitioning and
  one-step summation for `branchCount`.
-/

namespace Cslib.LTS

/-- Folding a partial step function over a trace gives the multistep relation of its graph. -/
public theorem foldlM_eq_some_iff_mTr {State Label : Type*}
    (step : State → Label → Option State) (start finish : State) (labels : List Label) :
    labels.foldlM step start = some finish ↔
      (⟨fun s a t => step s a = some t⟩ : LTS State Label).MTr start labels finish := by
  induction labels generalizing start with
  | nil => simp [MTr.nil_iff]
  | cons label labels ih =>
    change (step start label).bind (labels.foldlM step) = some finish ↔ _
    simp only [Option.bind_eq_some_iff, MTr.cons_iff]
    exact exists_congr fun next => and_congr_right fun _ => ih next

/-- Folding a partial step function from a state with no outgoing steps succeeds only on the empty
trace. -/
public theorem foldlM_eq_if_nil_of_step_none {State Label : Type*}
    (step : State → Label → Option State) {start : State}
    (hnone : ∀ label, step start label = none) (labels : List Label) :
    labels.foldlM step start = if labels = [] then some start else none := by
  cases labels with
  | nil => rfl
  | cons label rest => simp [hnone label]

/-- If a state map commutes with every partial step, then it commutes with trace replay. -/
public theorem foldlM_map_of_step_map {State₁ State₂ Label : Type*}
    (step₁ : State₁ → Label → Option State₁) (step₂ : State₂ → Label → Option State₂)
    (f : State₁ → State₂)
    (hstep : ∀ s a, step₂ (f s) a = (step₁ s a).map f)
    (start : State₁) (labels : List Label) :
    labels.foldlM step₂ (f start) = (labels.foldlM step₁ start).map f := by
  induction labels generalizing start with
  | nil => rfl
  | cons label rest ih =>
    simp only [List.foldlM_cons, hstep]
    cases step₁ start label with
    | none => rfl
    | some next => exact ih next

/-- If each state admits at most one outgoing partial-step label, then any two replays from the
same state ending in states with no outgoing steps have the same trace. -/
public theorem foldlM_unique_of_step_unique {State Label : Type*}
    (step : State → Label → Option State)
    (huniq : ∀ s a b t u, step s a = some t → step s b = some u → a = b)
    {start x y : State} {first second : List Label}
    (hx : first.foldlM step start = some x) (hy : second.foldlM step start = some y)
    (hx_none : ∀ a, step x a = none) (hy_none : ∀ a, step y a = none) :
    first = second := by
  induction first generalizing start second with
  | nil =>
    cases Option.some.inj hx
    cases second with
    | nil => rfl
    | cons _ _ => simp [foldlM_eq_if_nil_of_step_none step hx_none] at hy
  | cons a rest ih =>
    obtain ⟨next, hstep, hrest⟩ := Option.bind_eq_some_iff.mp hx
    cases second with
    | nil => exact absurd (Option.some.inj hy ▸ hstep) (by simp [hy_none])
    | cons b tail =>
      obtain ⟨next', hstep', htail⟩ := Option.bind_eq_some_iff.mp hy
      obtain rfl := huniq start a b next next' hstep hstep'
      cases Option.some.inj (hstep.symm.trans hstep')
      exact congrArg (List.cons a) (ih hrest htail)

/-- If each state determines both the label and target of a step, equal-length executions
from that state have the same trace and final state. This is stronger than label-wise
`LTS.Deterministic`, which allows several different outgoing labels. -/
public theorem MTr.eq_of_length_eq_of_unique_step {State Label : Type*} {lts : LTS State Label}
    (functional : ∀ {s a b t u}, lts.Tr s a t → lts.Tr s b u → a = b ∧ t = u)
    {start firstFinish secondFinish : State} {firstTrace secondTrace : List Label}
    (first : lts.MTr start firstTrace firstFinish)
    (second : lts.MTr start secondTrace secondFinish)
    (length_eq : firstTrace.length = secondTrace.length) :
    firstTrace = secondTrace ∧ firstFinish = secondFinish := by
  induction first generalizing secondTrace secondFinish with
  | refl =>
    have empty : secondTrace = [] := List.length_eq_zero_iff.mp length_eq.symm
    subst secondTrace
    exact ⟨rfl, second.nil_eq lts⟩
  | @stepL start label next labels finish step tail ih =>
    cases second with
    | refl => simp at length_eq
    | @stepL _ otherLabel otherNext otherLabels otherFinish otherStep otherTail =>
      obtain ⟨rfl, rfl⟩ := functional step otherStep
      obtain ⟨rfl, rfl⟩ := ih otherTail (Nat.succ.inj length_eq)
      exact ⟨rfl, rfl⟩

/-- Reachability in an LTS is transitive. -/
public theorem CanReach.trans {State Label : Type*} {lts : LTS State Label}
    {s₁ s₂ s₃ : State} (h₁ : lts.CanReach s₁ s₂) (h₂ : lts.CanReach s₂ s₃) :
    lts.CanReach s₁ s₃ :=
  h₁.elim fun _ hm₁ => h₂.elim fun _ hm₂ => ⟨_, hm₁.comp _ hm₂⟩

/-- Prepending a single labelled transition preserves reachability. -/
public theorem CanReach.stepL {State Label : Type*} {lts : LTS State Label}
    {s₁ s₂ s₃ : State} {μ : Label} (htr : lts.Tr s₁ μ s₂) (hrest : lts.CanReach s₂ s₃) :
    lts.CanReach s₁ s₃ :=
  hrest.elim fun tr hm => ⟨μ :: tr, .stepL htr hm⟩

/-- Appending a single labelled transition preserves reachability. -/
public theorem CanReach.stepR {State Label : Type*} {lts : LTS State Label}
    {s₁ s₂ s₃ : State} {μ : Label} (hreach : lts.CanReach s₁ s₂) (htr : lts.Tr s₂ μ s₃) :
    lts.CanReach s₁ s₃ :=
  hreach.elim fun tr hm => ⟨tr ++ [μ], hm.stepR _ htr⟩

/-! ## Indexed partial-step branching and clock stability -/

@[expose] public section

/-- An indexed partial-step transition system: each state is either `halted` or offers an ordered
list `nexts` of outgoing partial-step outcomes (`none` denotes a failed occurrence). -/
structure IndexedPartialStep (State : Type*) where
  /-- Boolean predicate identifying halted (terminal) states. -/
  halted : State → Bool
  /-- Ordered list of outgoing partial-step outcomes from a state. -/
  nexts : State → List (Option State)
  /-- Halted states offer no outgoing transitions. -/
  nexts_of_halted : ∀ {s}, halted s = true → nexts s = []

namespace IndexedPartialStep

variable {State : Type*}

/-- Execute occurrence `index` at `s`. Returns `none` when halted, out of range, or failed. -/
def step? (S : IndexedPartialStep State) (s : State) (index : ℕ) : Option State :=
  ((S.nexts s)[index]?).join

/-- Replay a list of occurrence indices from `s`, with no padding after halting. -/
def runBranch (S : IndexedPartialStep State) (s : State) (choices : List ℕ) : Option State :=
  choices.foldlM S.step? s

/-- Replaying the empty trace leaves the state unchanged. -/
@[simp]
theorem runBranch_nil (S : IndexedPartialStep State) (s : State) :
    S.runBranch s [] = some s := rfl

/-- Replaying a nonempty trace executes the first occurrence and continues on its target. -/
theorem runBranch_cons (S : IndexedPartialStep State) (s : State) (index : ℕ) (rest : List ℕ) :
    S.runBranch s (index :: rest) = (S.step? s index).bind (fun next => S.runBranch next rest) :=
  rfl

/-- Halted states admit no outgoing occurrence steps. -/
theorem step?_of_halted (S : IndexedPartialStep State) {s : State} (h : S.halted s = true)
    (index : ℕ) : S.step? s index = none := by
  simp [step?, S.nexts_of_halted h]

/-- A labelled partial step succeeds iff `index` is in range and its entry is `some`. -/
theorem step?_eq_some_iff (S : IndexedPartialStep State) (s t : State) (index : ℕ) :
    S.step? s index = some t ↔ ∃ h : index < (S.nexts s).length, (S.nexts s)[index] = some t := by
  simp only [step?, Option.join, Option.bind_eq_some_iff, id_eq, exists_eq_right,
    List.getElem?_eq_some_iff]

/-- Enumerate all first-halting occurrence traces of length at most `fuel` starting from `s`.
Failed occurrences (`none` entries in `nexts`) contribute no branches. -/
def branches (S : IndexedPartialStep State) : ℕ → State → Finset (List ℕ)
  | fuel, s =>
    if S.halted s then {[]}
    else match fuel with
      | 0 => ∅
      | fuel + 1 =>
        Finset.univ.biUnion fun i : Fin (S.nexts s).length =>
          match (S.nexts s)[i.val] with
          | none => ∅
          | some next => (S.branches fuel next).image (List.cons i.val)

/-- A halted state has only the empty branch under any clock. -/
theorem branches_of_halted (S : IndexedPartialStep State) {s : State} (h : S.halted s = true)
    (fuel : ℕ) : S.branches fuel s = {[]} := by
  cases fuel <;> simp [branches, h]

/-- The empty trace belongs to `branches` iff the starting state is already halted. -/
@[simp]
theorem nil_mem_branches (S : IndexedPartialStep State) (s : State) (fuel : ℕ) :
    [] ∈ S.branches fuel s ↔ S.halted s = true := by
  cases hh : S.halted s with
  | true => simp [S.branches_of_halted hh]
  | false => cases fuel with
    | zero => simp [branches, hh]
    | succ _ =>
      simp only [branches, hh, Bool.false_eq_true, ↓reduceIte, Finset.mem_biUnion,
        Finset.mem_univ, true_and, iff_false, not_exists]
      exact fun i => by cases (S.nexts s)[i.val] <;> simp

/-- Membership of a nonempty trace in `branches (fuel + 1)` splits into a valid first step and a
tail branch within `fuel`. -/
theorem cons_mem_branches (S : IndexedPartialStep State) (s : State) (fuel index : ℕ)
    (rest : List ℕ) :
    index :: rest ∈ S.branches (fuel + 1) s ↔
      ∃ next, S.step? s index = some next ∧ rest ∈ S.branches fuel next := by
  cases hh : S.halted s with
  | true => simp [S.branches_of_halted hh, S.step?_of_halted hh]
  | false =>
    simp only [branches, hh, Bool.false_eq_true, ↓reduceIte, Finset.mem_biUnion, Finset.mem_univ,
      true_and, step?_eq_some_iff, Fin.exists_iff]
    refine ⟨fun ⟨i, hi, hmem⟩ => ?_, fun ⟨_, ⟨hidx, hact⟩, hrest⟩ =>
      ⟨index, hidx, by simpa [hact] using hrest⟩⟩
    cases hact : (S.nexts s)[i] <;>
      simp only [hact, Finset.notMem_empty, Finset.mem_image, List.cons.injEq] at hmem
    obtain ⟨_, hr, rfl, rfl⟩ := hmem
    exact ⟨_, ⟨hi, hact⟩, hr⟩

/-- `branches` enumerates precisely the first-halting occurrence traces within `fuel` steps. -/
theorem mem_branches_iff (S : IndexedPartialStep State) (s : State) (fuel : ℕ)
    (choices : List ℕ) :
    choices ∈ S.branches fuel s ↔
      choices.length ≤ fuel ∧
        ∃ final, S.runBranch s choices = some final ∧ S.halted final = true := by
  induction fuel generalizing s choices with
  | zero => cases choices with
    | nil => simp
    | cons _ _ => cases hh : S.halted s <;> simp [branches, hh]
  | succ fuel ih => cases choices with
    | nil => simp
    | cons _ _ =>
      simp only [cons_mem_branches, ih, List.length_cons, Nat.add_le_add_iff_right,
        runBranch_cons, Option.bind_eq_some_iff]
      aesop

/-- Every branch from `s` halts within `fuel` steps, with no stuck running states and no failed
(`none`) outgoing occurrences along any reachable prefix. -/
inductive HaltsWithin (S : IndexedPartialStep State) : ℕ → State → Prop
  | halt {fuel s} (halted : S.halted s = true) : HaltsWithin S fuel s
  | step {fuel s}
      (nonempty : S.nexts s ≠ [])
      (valid : ∀ i < (S.nexts s).length, (S.step? s i).isSome)
      (next : ∀ i t, S.step? s i = some t → HaltsWithin S fuel t) :
      HaltsWithin S (fuel + 1) s

/-- If an invariant ensures every reachable running state has a nonempty list of valid occurrences
and every sufficiently long replay halts, then `HaltsWithin` holds. -/
theorem haltsWithin_of_invariant (S : IndexedPartialStep State)
    (inv : State → Prop)
    (hnonempty : ∀ s, inv s → S.halted s = false → S.nexts s ≠ [])
    (hvalid : ∀ s, inv s → S.halted s = false → ∀ i < (S.nexts s).length, (S.step? s i).isSome)
    (hnext : ∀ s, inv s → S.halted s = false → ∀ i t, S.step? s i = some t → inv t)
    {fuel : ℕ} {s : State} (hinv : inv s)
    (hbound : ∀ choices t, S.runBranch s choices = some t →
      fuel ≤ choices.length → S.halted t = true) :
    S.HaltsWithin fuel s := by
  induction fuel generalizing s with
  | zero => exact .halt (hbound [] s rfl (Nat.zero_le _))
  | succ fuel ih => cases hh : S.halted s with
    | true => exact .halt hh
    | false =>
      exact .step (hnonempty s hinv hh) (hvalid s hinv hh) fun i t ht =>
        ih (hnext s hinv hh i t ht) fun choices u hrun hlen =>
          hbound (i :: choices) u (by simp [runBranch_cons, ht, hrun]) (Nat.succ_le_succ hlen)

/-- Tighten a `HaltsWithin` clock: if `s` already halts within `t₁` (ruling out stuck and failing
reachable occurrences) and every replay of length at least `t₂` halts, then `s` halts within
`t₂`. -/
theorem haltsWithin_of_haltsWithin (S : IndexedPartialStep State) {t₁ t₂ : ℕ} {s : State}
    (h₁ : S.HaltsWithin t₁ s)
    (h₂ : ∀ choices t, S.runBranch s choices = some t → t₂ ≤ choices.length → S.halted t = true) :
    S.HaltsWithin t₂ s :=
  S.haltsWithin_of_invariant (fun c => ∃ t, S.HaltsWithin t c)
    (fun _ ⟨_, ht⟩ hh => by cases ht with | halt h => simp [h] at hh | step hn _ _ => exact hn)
    (fun _ ⟨_, ht⟩ hh => by cases ht with | halt h => simp [h] at hh | step _ hv _ => exact hv)
    (fun _ ⟨_, ht⟩ hh i t h => by
      cases ht with | halt h' => simp [h'] at hh | step _ _ hn => exact ⟨_, hn i t h⟩)
    ⟨t₁, h₁⟩ h₂

/-- A successful halting replay in a system offering at most one occurrence per state certifies
`HaltsWithin` at the replay's length. -/
theorem haltsWithin_of_runBranch_of_length_le_one (S : IndexedPartialStep State)
    (hdet : ∀ s, (S.nexts s).length ≤ 1)
    {s final : State} {choices : List ℕ}
    (hrun : S.runBranch s choices = some final) (hhalt : S.halted final = true) :
    S.HaltsWithin choices.length s := by
  induction choices generalizing s with
  | nil => exact Option.some.inj hrun ▸ .halt hhalt
  | cons index rest ih =>
    obtain ⟨next, hstep, hrest⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨hindex, _⟩ := (S.step?_eq_some_iff _ _ _).mp hstep
    have hsingle (i : ℕ) (hi : i < (S.nexts s).length) : i = index := by
      have := hdet s
      omega
    exact .step (fun hnil => by simp [hnil] at hindex)
      (fun i hi => by simp [hsingle i hi, hstep]) fun i target htarget =>
        (Option.some.inj (by simpa [hsingle i ((S.step?_eq_some_iff _ _ _).mp htarget).1, hstep]
          using htarget)) ▸ ih hrest

/-- Enlarging a sufficient clock preserves `HaltsWithin`. -/
theorem HaltsWithin.mono {S : IndexedPartialStep State} {s : State} {fuel larger : ℕ}
    (h : S.HaltsWithin fuel s) (hle : fuel ≤ larger) : S.HaltsWithin larger s := by
  induction h generalizing larger with
  | halt hh => exact .halt hh
  | @step fuel s hne hval _ ih =>
    obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact Nat.add_right_comm fuel 1 rest ▸
      .step hne hval fun i t ht => ih i t ht (Nat.le_add_right fuel rest)

/-- Transfer `HaltsWithin` along a state map `embed` whose outgoing step list matches `source`
at every running state, adding a continuation clock `bound` at embedded halted states. -/
theorem HaltsWithin.map {State₁ State₂ : Type*}
    {source : IndexedPartialStep State₁} {target : IndexedPartialStep State₂}
    (embed : State₁ → State₂)
    (hnexts : ∀ s, source.halted s = false →
      target.nexts (embed s) = (source.nexts s).map (Option.map embed))
    {s : State₁} {fuel bound : ℕ}
    (h : source.HaltsWithin fuel s)
    (hcont : ∀ choices out, source.runBranch s choices = some out →
      source.halted out = true → target.HaltsWithin bound (embed out)) :
    target.HaltsWithin (fuel + bound) (embed s) := by
  induction h with
  | @halt fuel s hh => exact (hcont [] s rfl hh).mono (Nat.le_add_left _ _)
  | @step fuel s hne hval _ ih =>
    have ha := hnexts s (Bool.eq_false_iff.mpr fun hh => hne (source.nexts_of_halted hh))
    have hstep (i : ℕ) : target.step? (embed s) i = (source.step? s i).map embed := by
      simp only [step?, ha, List.getElem?_map]
      cases (source.nexts s)[i]? <;> rfl
    rw [Nat.succ_add]
    refine .step (by simpa [ha] using hne)
      (fun i hi => by simpa [hstep] using hval i (by simpa [ha] using hi)) fun i next hn => ?_
    obtain ⟨next', hn', rfl⟩ := Option.map_eq_some_iff.mp (hstep i ▸ hn)
    exact ih i next' hn' fun choices out hr hh =>
      hcont (i :: choices) out (by simp [runBranch_cons, hn', hr]) hh

/-- Any replay of length at least `fuel` from a state satisfying `HaltsWithin fuel` ends halted. -/
theorem HaltsWithin.halted_of_runBranch {S : IndexedPartialStep State} {fuel : ℕ}
    {s final : State} (h : S.HaltsWithin fuel s) {choices : List ℕ}
    (hrun : S.runBranch s choices = some final) (hlen : fuel ≤ choices.length) :
    S.halted final = true := by
  induction h generalizing choices with
  | halt hh => cases choices with
    | nil => exact Option.some.inj hrun ▸ hh
    | cons _ _ => simp [runBranch_cons, S.step?_of_halted hh] at hrun
  | step _ _ _ ih => cases choices with
    | nil => simp at hlen
    | cons i rest =>
      obtain ⟨next, hstep, hrest⟩ := Option.bind_eq_some_iff.mp hrun
      exact ih i next hstep hrest (Nat.le_of_succ_le_succ hlen)

/-- No valid replay can exceed an all-branches halting clock. -/
theorem HaltsWithin.length_le {S : IndexedPartialStep State} {s final : State} {fuel : ℕ}
    (h : S.HaltsWithin fuel s) {choices : List ℕ} (hrun : S.runBranch s choices = some final) :
    choices.length ≤ fuel := by
  by_contra hlt
  have hlt : fuel < choices.length := Nat.lt_of_not_ge hlt
  rw [← List.take_append_drop fuel choices, runBranch, List.foldlM_append] at hrun
  obtain ⟨mid, hpre, hsuf⟩ := Option.bind_eq_some_iff.mp hrun
  have hmid := h.halted_of_runBranch hpre (by simp [Nat.le_of_lt hlt])
  have hne : choices.drop fuel ≠ [] := by simp [List.drop_eq_nil_iff, Nat.not_le.mpr hlt]
  simp [foldlM_eq_if_nil_of_step_none S.step? (S.step?_of_halted hmid), hne] at hsuf

/-- Increasing a sufficient clock does not change the finite set of terminal branches. -/
theorem HaltsWithin.branches_eq {S : IndexedPartialStep State} {s : State} {fuel larger : ℕ}
    (h : S.HaltsWithin fuel s) (hle : fuel ≤ larger) :
    S.branches larger s = S.branches fuel s := by
  ext choices
  simp only [mem_branches_iff]
  exact ⟨fun ⟨_, f, hr, hh⟩ => ⟨h.length_le hr, f, hr, hh⟩,
    fun ⟨hlen, hrun⟩ => ⟨hlen.trans hle, hrun⟩⟩

/-- A `HaltsWithin` clock guarantees at least one terminal branch. -/
theorem HaltsWithin.branches_nonempty {S : IndexedPartialStep State} {s : State} {fuel : ℕ}
    (h : S.HaltsWithin fuel s) : (S.branches fuel s).Nonempty := by
  induction h with
  | halt hh => simp [S.branches_of_halted hh]
  | @step fuel s hne hval _ ih =>
    obtain ⟨next, hstep⟩ := Option.isSome_iff_exists.mp (hval 0 (List.length_pos_iff.mpr hne))
    obtain ⟨rest, hrest⟩ := ih 0 next hstep
    exact ⟨0 :: rest, (S.cons_mem_branches s fuel 0 rest).mpr ⟨next, hstep, hrest⟩⟩

/-- Count terminal branches whose final state satisfies `verdict`. Failed replays are never
counted. -/
def branchCount (S : IndexedPartialStep State) (verdict : State → Bool) (fuel : ℕ)
    (s : State) : ℕ :=
  ((S.branches fuel s).filter fun choices => (S.runBranch s choices).any verdict).card

/-- Increasing a sufficient clock preserves verdict branch counts. -/
theorem HaltsWithin.branchCount_eq {S : IndexedPartialStep State} {s : State} {fuel larger : ℕ}
    (h : S.HaltsWithin fuel s) (hle : fuel ≤ larger) (verdict : State → Bool) :
    S.branchCount verdict larger s = S.branchCount verdict fuel s := by
  simp only [branchCount, h.branches_eq hle]

/-- Under a sufficient clock, a positive verdict count is equivalent to existence of a halted
replay satisfying `verdict`. -/
theorem HaltsWithin.branchCount_pos_iff {S : IndexedPartialStep State} {fuel : ℕ} {s : State}
    (h : S.HaltsWithin fuel s) (verdict : State → Bool) :
    0 < S.branchCount verdict fuel s ↔
      ∃ choices final, S.runBranch s choices = some final ∧ S.halted final = true ∧
        verdict final = true := by
  refine ⟨fun hpos => ?_, fun ⟨choices, final, hrun, hh, hv⟩ => ?_⟩
  · obtain ⟨choices, hmem⟩ := Finset.card_pos.mp hpos
    obtain ⟨⟨_, final, hrun, hh⟩, hv⟩ :=
      (Finset.mem_filter.mp hmem).imp_left (S.mem_branches_iff s fuel choices).mp
    exact ⟨choices, final, hrun, hh, by simpa [hrun] using hv⟩
  · exact Finset.card_pos.mpr ⟨choices, Finset.mem_filter.mpr
      ⟨(S.mem_branches_iff s fuel choices).mpr ⟨h.length_le hrun, final, hrun, hh⟩,
        by simpa [hrun] using hv⟩⟩

/-- Complementary verdicts partition the terminal branches without counting failed replays. -/
theorem branchCount_add_not (S : IndexedPartialStep State) (verdict : State → Bool)
    (fuel : ℕ) (s : State) :
    S.branchCount verdict fuel s + S.branchCount (fun t => !verdict t) fuel s =
      (S.branches fuel s).card := by
  unfold branchCount
  refine (congrArg (Nat.add _ ∘ Finset.card) (Finset.filter_congr fun choices hchoices => ?_)).trans
    (Finset.card_filter_add_card_filter_not _)
  obtain ⟨_, _, hrun, _⟩ := (S.mem_branches_iff s fuel choices).mp hchoices
  simp [hrun]

/-- Branch counts at a running state sum over outgoing occurrence indices (skipping failed
occurrences). -/
theorem branchCount_succ (S : IndexedPartialStep State) (verdict : State → Bool)
    (s : State) (fuel : ℕ) (hrun : S.halted s = false) :
    S.branchCount verdict (fuel + 1) s =
      ∑ i : Fin (S.nexts s).length,
        match (S.nexts s)[i.val] with
        | none => 0
        | some next => S.branchCount verdict fuel next := by
  unfold branchCount
  simp only [branches, hrun, Bool.false_eq_true, ↓reduceIte, Finset.filter_biUnion]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    cases ht : (S.nexts s)[i.val] with
    | none => simp
    | some next =>
      have hstep := (S.step?_eq_some_iff s next i.val).mpr ⟨i.isLt, ht⟩
      rw [Finset.filter_image, Finset.card_image_of_injective _ List.cons_injective]
      exact congrArg Finset.card (Finset.filter_congr fun _ _ => by simp [runBranch_cons, hstep])
  · intro left _ right _ hne
    refine Finset.disjoint_left.mpr fun _ hleft hright => hne (Fin.ext ?_)
    cases h1 : (S.nexts s)[left.val] <;> cases h2 : (S.nexts s)[right.val] <;>
      simp only [h1, h2, Finset.filter_empty, Finset.notMem_empty, Finset.mem_filter,
        Finset.mem_image] at hleft hright
    obtain ⟨_, _, rfl⟩ := hleft.1
    obtain ⟨_, _, h⟩ := hright.1
    exact (List.cons.inj h).1.symm

end IndexedPartialStep

end

end Cslib.LTS
