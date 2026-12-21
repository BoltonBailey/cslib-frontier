/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.List.MinMax

/-!
# Viterbi decoding of a finite trellis

Work backwards from the permitted final states. Prepending a branch shares the suffix
of the path, so the result is already in time order. With linearly ordered costs and
left-monotone addition, each step stores one cheapest continuation per source state.
Equal costs favor the first viable minimum in the supplied branch order.

`viterbi_optimal` proves validity, the reported sum and global minimality. Its only order
assumption beyond a linear order is that adding a common branch cost on the left preserves
inequalities. Negative costs are allowed. `viterbi_eq_none_iff` characterizes failure
even for a preorder with decidable strict comparison.
This is a backwards variant of [Roth2006], §14.3.2, Figure 14.10, pp. 467–469.
Roth minimizes the cost of returning to the initial state. Here any predicate may
specify the allowed endpoints. Costs are supplied directly. The result makes no
likelihood or running time claim.

Each finite layer lists its branches in tie-breaking order. States need decidable
equality but need not form a finite type. `Valid` specifies paths independently of the
algorithm, including the case of an empty layer or an empty list of layers.
-/

@[expose] public section

namespace Cslib.Code.Trellis

/-- One transition of a trellis, including its local cost. -/
structure Branch (σ α C : Type*) where
  /-- State before the transition. -/
  src : σ
  /-- State after the transition. -/
  dst : σ
  /-- Data carried by this transition. -/
  label : α
  /-- Cost of taking this transition. -/
  cost : C
  deriving DecidableEq, Repr

/-- The available transitions at one time, in tie-breaking order. -/
abbrev Layer (σ α C : Type*) := List (Branch σ α C)

/-- A candidate path in time order with a cached cost. -/
structure Path (σ α C : Type*) where
  /-- Chosen transitions, from first to last. -/
  edges : List (Branch σ α C)
  /-- The decoder maintains the sum of the costs of the chosen transitions. -/
  cost : C
  deriving DecidableEq, Repr

variable {σ α C : Type*}

/-- Read the decoded labels in time order. -/
def Path.labels (p : Path σ α C) : List α := p.edges.map Branch.label

/-- Connected transitions through all layers from the given start to an allowed end. -/
inductive Valid (accept : σ → Bool) :
    σ → List (Layer σ α C) → List (Branch σ α C) → Prop where
  /-- At the end there are no more transitions to take. -/
  | nil {s} (h : accept s = true) : Valid accept s [] []
  /-- Take an available transition and continue from its destination. -/
  | cons {s layer rest e es} (he : e ∈ layer) (hs : e.src = s)
      (tail : Valid accept e.dst rest es) : Valid accept s (layer :: rest) (e :: es)

variable {accept : σ → Bool} {s : σ} {layers : List (Layer σ α C)}
  {es : List (Branch σ α C)}

/-- Every valid path contains exactly one branch per layer. -/
theorem Valid.length (h : Valid accept s layers es) : es.length = layers.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

/-- Total path cost, adding each branch to the cost of its suffix, starting at zero. -/
def pathCost [Zero C] [Add C] (edges : List (Branch σ α C)) : C :=
  (edges.map Branch.cost).sum

@[simp] theorem pathCost_cons [Zero C] [Add C] (e : Branch σ α C) (edges : List (Branch σ α C)) :
    pathCost (e :: edges) = e.cost + pathCost edges := rfl

/-- A valid path, an exact reported cost and a lower bound on every valid competitor. -/
def IsOptimal [Zero C] [Add C] [LE C] (accept : σ → Bool) (s : σ)
    (layers : List (Layer σ α C)) (p : Path σ α C) : Prop :=
  Valid accept s layers p.edges ∧ p.cost = pathCost p.edges ∧
    ∀ es, Valid accept s layers es → p.cost ≤ pathCost es

/-- A materialized table of selected continuations. At the terminal boundary a predicate
suffices, even when the state type has no finite enumeration. -/
inductive Table (σ α C : Type*) where
  /-- The boundary after the last layer. -/
  | final (accept : σ → Bool)
  /-- One entry per source in a layer, with `none` for an unreachable end. -/
  | rows (entries : List (σ × Option (Path σ α C)))

/-- Prepend one transition and update the cached cost. -/
def Path.prepend [Add C] (e : Branch σ α C) (p : Path σ α C) : Path σ α C :=
  ⟨e :: p.edges, e.cost + p.cost⟩

/-- The empty continuation is available exactly at permitted terminal states. -/
def terminal [Zero C] (accept : σ → Bool) : σ → Option (Path σ α C) :=
  fun s => if accept s then some ⟨[], 0⟩ else none

variable [DecidableEq σ]

/-- Extend every viable outgoing branch by its destination's chosen continuation. -/
def candidates [Add C] (layer : Layer σ α C) (next : σ → Option (Path σ α C)) (s : σ) :
    List (Path σ α C) :=
  layer.filterMap fun e =>
    if e.src = s then (next e.dst).map (Path.prepend e) else none

private theorem mem_candidates [Add C] {layer : Layer σ α C} {next : σ → Option (Path σ α C)}
    {s : σ} {p : Path σ α C} :
    p ∈ candidates layer next s ↔
      ∃ e ∈ layer, e.src = s ∧ ∃ q, next e.dst = some q ∧ Path.prepend e q = p := by
  simp only [candidates, List.mem_filterMap]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  by_cases h : e.src = s <;> simp [h]

/-- Look up a continuation from the specified state. -/
def Table.get [Zero C] : Table σ α C → σ → Option (Path σ α C)
  | .final accept, s => terminal accept s
  | .rows entries, s => (entries.lookup s).join

variable {p : Path σ α C} [Zero C] [Add C]

section Search

variable [Preorder C] [DecidableLT C]

/-- One backwards step. Materialize the row for each distinct source once so that earlier
layers can reuse it. An absent source has no outgoing branch. -/
def step (layer : Layer σ α C) (next : Table σ α C) : Table σ α C :=
  .rows <| (layer.map Branch.src).dedup.map fun s =>
    (s, (candidates layer next.get s).argmin Path.cost)

/-- Table lookup implements `List.argmin` over the viable outgoing branches. -/
theorem step_eq (layer : Layer σ α C) (next : Table σ α C) (s : σ) :
    (step layer next).get s = (candidates layer next.get s).argmin Path.cost := by
  simp only [step, Table.get]
  by_cases h : s ∈ (layer.map Branch.src).dedup
  · rw [List.lookup_graph _ h]
    rfl
  · have missing : ∀ e ∈ layer, e.src ≠ s := by simpa using h
    have empty : candidates layer next.get s = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro e he
      simp [missing e he]
    rw [empty, List.argmin_nil]
    apply Option.join_eq_none_iff.mpr
    left
    apply List.lookup_eq_none_iff.mpr
    intro row hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact bne_iff_ne.mpr (fun he => h (he.symm ▸ ht))

/-- Compute a table for all possible initial states in one backwards pass. -/
def survivors (accept : σ → Bool) (layers : List (Layer σ α C)) : Table σ α C :=
  layers.foldr step (.final accept)

/-- Decode from any specified initial state. Use `fun _ => true` for an unrestricted end
or `fun s => decide (s = t)` for termination at `t`. -/
def viterbi (accept : σ → Bool) (layers : List (Layer σ α C)) : σ → Option (Path σ α C) :=
  (survivors accept layers).get

@[simp] theorem viterbi_nil (accept : σ → Bool) :
    viterbi (α := α) (C := C) accept [] = terminal accept := by
  rfl

theorem viterbi_cons (accept : σ → Bool) (layer : Layer σ α C)
    (rest : List (Layer σ α C)) (s : σ) :
    viterbi accept (layer :: rest) s =
      (candidates layer (viterbi accept rest) s).argmin Path.cost :=
  step_eq layer (survivors accept rest) s

/-- Every returned path is valid and reports the cost computed from its branches. -/
theorem viterbi_valid (h : viterbi accept layers s = some p) :
    Valid accept s layers p.edges ∧ p.cost = pathCost p.edges := by
  induction layers generalizing s p with
  | nil =>
    simp only [viterbi_nil, terminal] at h
    split at h
    · cases h
      exact ⟨.nil ‹_›, rfl⟩
    · contradiction
  | cons layer rest ih =>
    rw [viterbi_cons] at h
    obtain ⟨e, he, hs, q, hq, rfl⟩ := mem_candidates.mp (List.argmin_mem h)
    obtain ⟨hv, hc⟩ := ih hq
    exact ⟨.cons he hs hv, by simp [Path.prepend, hc]⟩

/-- Decoded labels have the same length as the input trellis. -/
theorem length_labels (h : viterbi accept layers s = some p) :
    p.labels.length = layers.length := by
  simpa [Path.labels] using (viterbi_valid h).1.length

/-- Failure means exactly that no path reaches an allowed final state. -/
theorem viterbi_eq_none_iff :
    viterbi accept layers s = none ↔ ¬ ∃ es, Valid accept s layers es := by
  constructor
  · rintro h ⟨es, he⟩
    induction he with
    | nil ha => simp [terminal, ha] at h
    | @cons s layer rest e es he hs _ ih =>
      rw [viterbi_cons, List.argmin_eq_none] at h
      cases hq : viterbi accept rest e.dst with
      | none => exact ih hq
      | some q =>
        have hm : Path.prepend e q ∈ candidates layer (viterbi accept rest) s :=
          mem_candidates.mpr ⟨e, he, hs, q, hq, rfl⟩
        rw [h] at hm
        contradiction
  · intro h
    cases hv : viterbi accept layers s with
    | none => rfl
    | some p => exact (h ⟨p.edges, (viterbi_valid hv).1⟩).elim

end Search

variable [LinearOrder C] [AddLeftMono C]

/-- Each valid competitor witnesses the existence of a result at least as good. -/
theorem Valid.exists_viterbi_le (h : Valid accept s layers es) :
    ∃ p, viterbi accept layers s = some p ∧ p.cost ≤ pathCost es := by
  induction h with
  | nil ha => exact ⟨⟨[], 0⟩, by simp [terminal, ha], le_rfl⟩
  | @cons s layer rest e es he hs _ ih =>
    obtain ⟨q, hq, hle⟩ := ih
    have hm : Path.prepend e q ∈ candidates layer (viterbi accept rest) s :=
      mem_candidates.mpr ⟨e, he, hs, q, hq, rfl⟩
    rw [viterbi_cons, pathCost_cons]
    cases hbest : (candidates layer (viterbi accept rest) s).argmin Path.cost with
    | none =>
      rw [List.argmin_eq_none.mp hbest] at hm
      contradiction
    | some best =>
      exact ⟨best, rfl, (List.le_of_mem_argmin hm hbest).trans (add_le_add_right hle e.cost)⟩

/-- A tied path cannot start with a viable branch whose best continuation occurs
earlier in the candidate list. This applies also to parallel branches. -/
theorem viterbi_first_min [DecidableEq α] {layer : Layer σ α C} {e : Branch σ α C}
    (h : viterbi accept (layer :: layers) s = some p) (he : e ∈ layer) (hs : e.src = s)
    (hv : Valid accept e.dst layers es) (hc : pathCost (e :: es) = p.cost) :
    ∃ q, viterbi accept layers e.dst = some q ∧
      let ps := candidates layer (viterbi accept layers) s
      Path.prepend e q ∈ ps ∧ ps.idxOf p ≤ ps.idxOf (Path.prepend e q) := by
  obtain ⟨q, hq, hcost⟩ := hv.exists_viterbi_le
  refine ⟨q, hq, mem_candidates.mpr ⟨e, he, hs, q, hq, rfl⟩, ?_⟩
  rw [viterbi_cons] at h
  apply List.index_of_argmin h
  change e.cost + q.cost ≤ p.cost
  rw [← hc, pathCost_cons]
  exact add_le_add_right hcost e.cost

/-- Viterbi returns a globally minimum-cost valid path whenever it succeeds. -/
theorem viterbi_optimal (h : viterbi accept layers s = some p) :
    IsOptimal accept s layers p := by
  obtain ⟨hv, hc⟩ := viterbi_valid h
  refine ⟨hv, hc, fun es he => ?_⟩
  obtain ⟨q, hq, hle⟩ := he.exists_viterbi_le
  cases Option.some.inj (h.symm.trans hq)
  exact hle

/-- A strict cost advantage over every other valid path guarantees exact recovery. -/
theorem Valid.viterbi_eq_of_unique_min (h : Valid accept s layers es)
    (gap : ∀ xs, Valid accept s layers xs → xs ≠ es → pathCost es < pathCost xs) :
    viterbi accept layers s = some ⟨es, pathCost es⟩ := by
  obtain ⟨⟨xs, c⟩, hp, hle⟩ := h.exists_viterbi_le
  obtain ⟨hv, hc⟩ := viterbi_valid hp
  change c = pathCost xs at hc
  change c ≤ pathCost es at hle
  have he : xs = es := by
    by_contra hn
    exact (not_lt_of_ge (hc ▸ hle : pathCost xs ≤ pathCost es)) (gap xs hv hn)
  subst xs c
  exact hp

end Cslib.Code.Trellis
