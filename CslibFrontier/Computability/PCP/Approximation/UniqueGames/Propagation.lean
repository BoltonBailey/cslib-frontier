/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.UniqueGames.Propagation.Defs
public import CslibFrontier.Computability.PCP.Approximation.UniqueGames.Propagation.Scan
import CslibFrontier.Computability.PCP.Approximation.UniqueGames.Propagation.Visit
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD

/-!
# Satisfiable unique games are easy: label propagation

A unique game with value `1` has a satisfying labelling that can be found in polynomial time, by
guessing the label of one vertex of each connected component and propagating it along the
bijections on the edges [Khot, Section 2.4][Khot2010]. This is why the Unique Games Conjecture
(`Cslib.Complexity.UniqueGamesConjecture`) asks for completeness `1 - ε` rather than `1`.

The algorithm `Cslib.Complexity.UniqueGames.Propagation.solve` runs on the executable instances
`Cslib.PCP.Encoded.Graph (α → α)` of `Cslib.Complexity.GapUniqueGames`, given a list `labels` of
the labels. It explores the components one at a time and carries all guesses for a component's
seed in lockstep. Every vertex reached from the seed `s` stores a table `α → α`, sending each
guess for the label of `s` to the label it forces at that vertex, and a candidate table records
the guesses not yet refuted. An edge with one stored endpoint stores a table at the other
endpoint: the edge's bijection composed with the stored table, or its inverse composed with it
when the edge points towards the stored endpoint. An edge with both endpoints stored removes
the guesses that violate it. When the component is exhausted, any surviving guess fixes a label
at each of its vertices. A final check of every edge makes the answer sound unconditionally.

The search is written here rather than reusing `Cslib.Algorithms.Lean.DFS` or the breadth-first
reachability modules: those track only a set of visited vertices, while propagation stores a
table at each vertex, prunes the candidates on closing edges and settles each component when it
is exhausted.

The executable definitions and unconditional soundness live in `Propagation.Defs`, operational
scan/settle/step lemmas live in `Propagation.Scan`, and internal edge-visit invariants live
privately in `Propagation.Visit`; this module re-exports `Defs` and `Scan` and proves completeness
and the `GapUniqueGames` decision theorem.

## Main definitions

* `Cslib.Complexity.UniqueGames.Propagation.solve`: the propagation algorithm, returning a
  satisfying labelling or `none` (re-exported from `Propagation.Defs`).
* `Cslib.Complexity.UniqueGames.Propagation.labelling`: the labelling it extracts (re-exported from
  `Propagation.Defs`).

## Main results

* `Cslib.Complexity.UniqueGames.Propagation.solve_sound`: an answer of `solve` satisfies every
  edge, for any instance (re-exported from `Propagation.Defs`).
* `Cslib.Complexity.UniqueGames.Propagation.solve_eq_some_labelling`: if `labels` contains every
  label, every edge carries an injective table and the instance is satisfiable, then `solve`
  returns the extracted labelling.
* `Cslib.Complexity.UniqueGames.Propagation.solve_isSome_iff`,
  `Cslib.Complexity.UniqueGames.Propagation.solve_isSome_iff_unsatVal_eq_zero`: on unique games,
  `solve` succeeds exactly on the satisfiable instances, those of value `1`.
* `Cslib.Complexity.mem_yes_gapUniqueGames_one_iff`: the yes-instances of
  `GapUniqueGames α 1 s` are the satisfiable unique games.
* `Cslib.Complexity.solvedBy_gapUniqueGames_one`: `solve` decides `GapUniqueGames α 1 s`, for
  every soundness `s`.

Completeness needs injective tables: a constant table loses the information that propagation
relies on, and `solve` may then miss a satisfying labelling (a counterexample is in the tests).
The cost of the algorithm is analysed in
`CslibFrontier.Computability.PCP.Approximation.UniqueGames.PropagationTime`, and `PromiseP`
membership under the encoding of `Cslib.Complexity.UniqueGamesConjecture` is proved in
`CslibFrontier.Computability.PCP.Approximation.UniqueGames.Complexity`.

## References

* [S. Khot, *On the Unique Games Conjecture*, Section 2.4][Khot2010]
* [S. Khot, *On the power of unique 2-prover 1-round games*][Khot2002]
-/

open Cslib.ForMathlib.List (getD_set_self getD_set_ne)

public section

namespace Cslib.Complexity.UniqueGames.Propagation

open Cslib.PCP Cslib.PCP.Encoded

/-! ## Component search invariant -/

section ComponentInvariant

variable {α : Type} [DecidableEq α]

/-- The invariant of one component's search from the seed `s`, started on the state `S0`. -/
private structure Inv (g : Graph (α → α)) (τ : ℕ → α) (s : ℕ) (S0 S : State α) : Prop where
  length : S.table.length = slots g
  old : ∀ v f, S0.get v = some f → S.get v = some f
  sem : SemInv τ s S
  stack : ∀ v ∈ S.stack, (S.get v).isSome
  fresh : ∀ v, (S.get v).isSome → (S0.get v).isNone → v ∈ S.stack ∨ v ∈ S.comp
  settled : ∀ e ∈ g.edges, S.Done e.src ∨ S.Done e.dst → S.Settled e

private theorem inv_scan {labels : List α} (hlabels : ∀ a, a ∈ labels) {g : Graph (α → α)}
    (hinj : ∀ e ∈ g.edges, Function.Injective e.constraint) {τ : ℕ → α}
    (hτ : ∀ e ∈ g.edges, e.constraint (τ e.src) = τ e.dst) {s : ℕ}
    {S0 S : State α} (h : Inv g τ s S0 S) :
    Inv g τ s S0 (scan labels g S) := by
  cases hst : S.stack with
  | nil => rw [scan_nil labels g hst]; exact h
  | cons u rest =>
    rw [scan_cons labels g hst]
    set S1 : State α := { S with stack := rest, comp := u :: S.comp } with hS1
    have hb : ∀ e ∈ adj g u, e.src < S1.table.length ∧ e.dst < S1.table.length :=
      adj_bounds h.length.ge u
    have hstep := foldl_visit_step labels (adj g u) hb
    have hu : (S1.get u).isSome := h.stack u (by simp [hst])
    have hsem : SemInv τ s S1 := ⟨h.sem.val, h.sem.cand⟩
    refine ⟨hstep.length.trans h.length, fun v f hv => hstep.get v f (h.old _ _ hv), ?_, ?_, ?_, ?_⟩
    · exact foldl_visit_sem hlabels _
        (fun e he => ⟨hinj e (mem_adj.1 he).1, hτ e (mem_adj.1 he).1⟩) hsem
    · intro v hv
      rcases hstep.stack v hv with hv | ⟨_, hT⟩
      · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (h.stack v (hst ▸ List.mem_cons_of_mem _ hv))
        rw [hstep.get v f hf]; rfl
      · exact hT
    · intro v hv h0
      cases hS : S.get v with
      | none =>
        -- newly visited during this scan: it is on the stack
        exact Or.inl (by_contra fun hns =>
          Option.not_isSome_iff_eq_none.2 hS ((hstep.done v).1 ⟨hv, hns⟩).1)
      | some f =>
        rcases h.fresh v (by simp [hS]) h0 with hv' | hv'
        · rw [hst] at hv'
          rcases List.mem_cons.1 hv' with rfl | hv'
          · right; rw [hstep.comp]; simp [S1]
          · -- still on the stack: a done slot stays done
            exact Or.inl (by_contra fun hnin =>
              ((hstep.done v).1 ⟨by rw [hstep.get v f hS]; rfl, hnin⟩).2 hv')
        · right; rw [hstep.comp]; simp [S1, hv']
    · have hdone : ∀ w, (adj g u |>.foldl (visit labels) S1).Done w → w = u ∨ S.Done w :=
        fun w hw => or_iff_not_imp_left.2 fun hwu =>
          ⟨((hstep.done w).1 hw).1, by simp [S1, hst, hwu, ((hstep.done w).1 hw).2]⟩
      have hsettled_adj := foldl_visit_settled labels (adj g u) hb
        (fun e he => (mem_adj.1 he).2) hu
      intro e he hd
      by_cases hinc : e.src = u ∨ e.dst = u
      · exact hsettled_adj e (mem_adj.2 ⟨he, hinc⟩)
      · exact State.Settled.mono (S := S1) (h.settled e he (by grind)) hstep

private theorem inv_iterate_scan {labels : List α} (hlabels : ∀ a, a ∈ labels)
    {g : Graph (α → α)} (hinj : ∀ e ∈ g.edges, Function.Injective e.constraint) {τ : ℕ → α}
    (hτ : ∀ e ∈ g.edges, e.constraint (τ e.src) = τ e.dst) {s : ℕ}
    {S0 S : State α} (h : Inv g τ s S0 S) (k : ℕ) :
    Inv g τ s S0 ((scan labels g)^[k] S) := by
  induction k with
  | zero => exact h
  | succ k ih => exact Function.iterate_succ_apply' _ k S ▸ inv_scan hlabels hinj hτ ih

end ComponentInvariant

/-! ## Components and the outer loop -/

section Outer

variable {α : Type} [DecidableEq α]

/-- Between components: stored tables are constants given by a satisfying labelling, and the
visited slots are closed under edges. -/
private structure Good (g : Graph (α → α)) (τ : ℕ → α) (S : State α) : Prop where
  length : S.table.length = slots g
  const : ∀ v f, S.get v = some f → ∀ a, f a = τ v
  closed : ∀ e ∈ g.edges, (S.get e.src).isSome = (S.get e.dst).isSome
  sat : ∀ e ∈ g.edges, e.constraint (τ e.src) = τ e.dst

omit [DecidableEq α] in
private theorem inv_start {g : Graph (α → α)} {τ : ℕ → α} {S : State α} (h : Good g τ S)
    {s : ℕ} (hs : s < S.table.length) (hnone : S.get s = none) :
    Inv g τ s S (start S s) := by
  have hself : (start S s).get s = some id := getD_set_self hs
  have hne : ∀ v, v ≠ s → (start S s).get v = S.get v := fun v hv =>
    getD_set_ne (Ne.symm hv)
  refine ⟨List.length_set.trans h.length, fun v f hv => ?_, ⟨fun v f hv => ?_, rfl⟩, ?_, ?_, ?_⟩
  · exact (hne v (ne_of_apply_ne S.get (by simp [hv, hnone]))).trans hv
  · by_cases hvs : v = s
    · subst hvs; rw [hself] at hv; cases hv; rfl
    · rw [hne v hvs] at hv; exact h.const v f hv _
  · intro v hv
    rw [List.mem_singleton.1 hv, hself]; rfl
  · intro v hv h0
    rcases eq_or_ne v s with rfl | hvs
    · exact Or.inl (List.mem_singleton_self _)
    · exact absurd (hne v hvs ▸ hv) (by simpa using h0)
  · intro e he hd
    have hc := h.closed e he
    have hsrc : (S.get e.src).isSome := by
      rcases hd with ⟨hd, hns⟩ | ⟨hd, hns⟩
      · rwa [hne _ (by rintro rfl; simp [start] at hns)] at hd
      · rwa [hc, ← hne _ (by rintro rfl; simp [start] at hns)]
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hsrc
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hc ▸ hsrc)
    have hsrc' : e.src ≠ s := by rintro rfl; simp [hnone] at hf
    have hdst : e.dst ≠ s := by rintro rfl; simp [hnone] at hk
    refine ⟨f, k, by rw [hne _ hsrc', hf], by rw [hne _ hdst, hk], fun a _ => ?_⟩
    rw [h.const _ _ hf, h.const _ _ hk]
    exact h.sat e he

omit [DecidableEq α] in
/-- Settling a finished component preserves `Good`, against an updated labelling. -/
private theorem good_settle [Inhabited α] {labels : List α} (hlabels : ∀ a, a ∈ labels)
    {g : Graph (α → α)} {τ : ℕ → α} {s : ℕ} {S0 S : State α} (h0 : Good g τ S0)
    (h : Inv g τ s S0 S) (hstack : S.stack = []) :
    Good g (fun v => ((settle labels S).get v).elim (τ v) fun f => f default)
      (settle labels S) := by
  set c := (labels.find? S.cand).getD default with hc
  have hcand : S.cand c = true := by
    cases hf : labels.find? S.cand with
    | none => exact absurd h.sem.cand (by simpa using List.find?_eq_none.1 hf _ (hlabels _))
    | some b => simpa [hc, hf] using List.find?_some hf
  -- every stored table outside the component is an old constant
  have hold : ∀ v f, S.get v = some f → v ∉ S.comp → ∀ a, f a = f c := by
    intro v f hv hvc a
    cases h0v : S0.get v with
    | none =>
      exact absurd ((h.fresh v (by simp [hv]) (by simp [h0v])).resolve_left (by simp [hstack])) hvc
    | some f0 =>
      obtain rfl : f0 = f := Option.some.inj ((h.old v f0 h0v).symm.trans hv)
      rw [h0.const v f0 h0v a, h0.const v f0 h0v c]
  have hval : ∀ v f, S.get v = some f → (settle labels S).get v = some (fun _ => f c) := by
    intro v f hv
    rw [settle_get, hv]
    split_ifs with hvc
    · rfl
    · exact congrArg some (funext (hold v f hv hvc))
  have hτ' : ∀ v f, S.get v = some f →
      ((settle labels S).get v).elim (τ v) (fun f => f default) = f c := by
    intro v f hv; rw [hval v f hv]; rfl
  have hclosed : ∀ e ∈ g.edges, (S.get e.src).isSome ∨ (S.get e.dst).isSome → S.Settled e :=
    fun e he hor => h.settled e he (hor.imp (⟨·, by simp [hstack]⟩) (⟨·, by simp [hstack]⟩))
  refine ⟨(settle_length labels S).trans h.length, ?_, ?_, ?_⟩
  · intro v f hv a
    cases hS : S.get v with
    | none => simp [settle_get_none labels hS] at hv
    | some f' =>
      obtain ⟨rfl⟩ := (hval v f' hS).symm.trans hv
      exact (hτ' v f' hS).symm
  · intro e he
    rw [settle_isSome, settle_isSome]
    by_cases hor : (S.get e.src).isSome ∨ (S.get e.dst).isSome
    · obtain ⟨f, k, hf, hk, -⟩ := hclosed e he hor
      rw [hf, hk]; rfl
    · simp only [not_or, Bool.not_eq_true] at hor
      rw [hor.1, hor.2]
  · intro e he
    by_cases hor : (S.get e.src).isSome ∨ (S.get e.dst).isSome
    · obtain ⟨f, k, hf, hk, hfk⟩ := hclosed e he hor
      rw [hτ' _ _ hf, hτ' _ _ hk]
      exact hfk c hcand
    · simp only [not_or, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
        at hor
      rw [settle_get_none labels hor.1, settle_get_none labels hor.2]
      exact h0.sat e he

private theorem step_good [Inhabited α] {labels : List α} (hlabels : ∀ a, a ∈ labels)
    {g : Graph (α → α)} (hinj : ∀ e ∈ g.edges, Function.Injective e.constraint) {τ : ℕ → α}
    {S : State α} (h : Good g τ S) {e : Edge (α → α)} (he : e ∈ g.edges) :
    ∃ τ', Good g τ' (step labels g S e) := by
  unfold step
  cases hs : S.get e.src with
  | some _ => exact ⟨τ, h⟩
  | none =>
    have hlt : e.src < S.table.length := h.length ▸ src_lt_slots he
    have hinv := inv_iterate_scan hlabels hinj h.sat (inv_start h hlt hs) (slots g)
    have hnil := iterate_scan_eq_nil labels g (S := start S e.src)
      (by simp [start, h.length]) (h.length ▸ potential_start hlt)
    exact ⟨_, good_settle hlabels h hinv hnil⟩

private theorem foldl_step_good [Inhabited α] {labels : List α} (hlabels : ∀ a, a ∈ labels)
    {g : Graph (α → α)} (hinj : ∀ e ∈ g.edges, Function.Injective e.constraint)
    (l : List (Edge (α → α))) (hl : ∀ e ∈ l, e ∈ g.edges) {τ : ℕ → α} {S : State α}
    (h : Good g τ S) :
    ∃ τ', Good g τ' (l.foldl (step labels g) S) ∧
      ∀ e ∈ l, ((l.foldl (step labels g) S).get e.src).isSome := by
  induction l generalizing τ S with
  | nil => exact ⟨τ, h, by simp⟩
  | cons e l ih =>
    obtain ⟨τ1, h1⟩ := step_good hlabels hinj h (hl e (by simp))
    obtain ⟨τ2, h2, hsrc⟩ := ih (fun d hd => hl d (List.mem_cons_of_mem _ hd)) h1
    exact ⟨τ2, h2, List.forall_mem_cons.2
      ⟨foldl_step_isSome labels g l (step_src labels g (h.length ▸ src_lt_slots (hl e (by simp)))),
        hsrc⟩⟩

omit [DecidableEq α] in
private theorem good_init {g : Graph (α → α)} {τ : ℕ → α}
    (hτ : ∀ e ∈ g.edges, e.constraint (τ e.src) = τ e.dst) : Good g τ (init g) where
  length := List.length_replicate
  const v f hv := by simp [init, State.get] at hv
  closed e _ := by simp [init, State.get]
  sat := hτ

end Outer

/-! ## Completeness -/

section Completeness

variable {α : Type} [DecidableEq α]

/-- **Completeness of the extracted labelling**: if `labels` contains every label, every edge
carries an injective table and the instance is satisfiable, the extracted labelling satisfies
every edge. -/
theorem check_labelling [Inhabited α] {labels : List α} (hlabels : ∀ a, a ∈ labels)
    {g : Graph (α → α)} (hinj : ∀ e ∈ g.edges, Function.Injective e.constraint)
    (hsat : (g.toGraph permutationEval).Satisfiable) :
    check g (labelling labels g) = true := by
  obtain ⟨σ, hσ⟩ := hsat
  have hσ' : ∀ e ∈ g.edges, e.constraint (σ e.src) = σ e.dst := by
    simpa [check] using (check_eq_true_iff g σ).2 hσ
  obtain ⟨τ, hτ, hsrc⟩ := foldl_step_good (labels := labels) hlabels hinj g.edges
    (fun _ h => h) (good_init hσ')
  rw [check, List.all_eq_true]
  intro e he
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (hsrc e he)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ((hτ.closed e he) ▸ hsrc e he)
  simp only [labelling, run, hf, hk, Option.elim_some, decide_eq_true_eq,
    hτ.const _ _ hf, hτ.const _ _ hk, hτ.sat e he]

/-- **Completeness**: if `labels` contains every label, every edge carries an injective table and
the instance is satisfiable, `solve` returns the extracted labelling. -/
theorem solve_eq_some_labelling [Inhabited α] {labels : List α} (hlabels : ∀ a, a ∈ labels)
    {g : Graph (α → α)} (hinj : ∀ e ∈ g.edges, Function.Injective e.constraint)
    (hsat : (g.toGraph permutationEval).Satisfiable) :
    solve labels g = some (labelling labels g) := by
  simp only [solve, check_labelling hlabels hinj hsat, ite_true]

/-- On unique games, `solve` succeeds exactly on the satisfiable instances. -/
theorem solve_isSome_iff [Inhabited α] {labels : List α} (hlabels : ∀ a, a ∈ labels)
    {g : Graph (α → α)} (hg : IsUniqueGame g) :
    (solve labels g).isSome ↔ (g.toGraph permutationEval).Satisfiable := by
  refine ⟨fun h => (Option.isSome_iff_exists.1 h).imp fun _ => solve_sound, fun h => ?_⟩
  rw [solve_eq_some_labelling hlabels (fun e he => (hg e he).1) h]; rfl

/-- On unique games, `solve` succeeds exactly on the instances of value `1`, those with no
unsatisfied proportion. -/
theorem solve_isSome_iff_unsatVal_eq_zero [Inhabited α] {labels : List α}
    (hlabels : ∀ a, a ∈ labels) {g : Graph (α → α)} (hg : IsUniqueGame g) :
    (solve labels g).isSome ↔ (g.toGraph permutationEval).unsatVal = 0 := by
  rw [solve_isSome_iff hlabels hg, (g.toGraph permutationEval).unsatVal_eq_zero_iff]

end Completeness

end Cslib.Complexity.UniqueGames.Propagation

namespace Cslib.Complexity

open Cslib.PCP Cslib.PCP.Encoded UniqueGames.Propagation

variable {α : Type}

/-- The yes-instances of `GapUniqueGames α 1 s` are the satisfiable unique games. -/
theorem mem_yes_gapUniqueGames_one_iff [DecidableEq α] {s : ℝ}
    {g : Graph (α → α)} :
    g ∈ (GapUniqueGames α 1 s).yes ↔
      IsUniqueGame g ∧ (g.toGraph permutationEval).Satisfiable := by
  simp only [GapUniqueGames, PromiseProblem.yes_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_yes_gapMax, Set.mem_ofPred_eq]
  rw [← (g.toGraph permutationEval).unsatVal_eq_zero_iff]
  have := (g.toGraph permutationEval).unsatVal_nonneg
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, h1⟩⟩

/-- **Satisfiable unique games are easy** [Khot, Section 2.4][Khot2010]: label propagation
decides `GapUniqueGames α 1 s` for every soundness `s`, given a list of all labels. This is the
decision problem only; its step count in an explicit cost model is in
`CslibFrontier.Computability.PCP.Approximation.UniqueGames.PropagationTime`. -/
theorem solvedBy_gapUniqueGames_one [DecidableEq α] [Inhabited α] {labels : List α}
    (hlabels : ∀ a, a ∈ labels) (s : ℝ) :
    (GapUniqueGames α 1 s).SolvedBy fun g => (solve labels g).isSome := by
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · obtain ⟨hu, hsat⟩ := mem_yes_gapUniqueGames_one_iff.1 hg
    exact (solve_isSome_iff hlabels hu).2 hsat
  · obtain ⟨⟨h1, h2⟩, hu⟩ := hg
    refine Bool.eq_false_iff.2 fun h => ?_
    have h0 := (solve_isSome_iff_unsatVal_eq_zero hlabels hu).1 h
    dsimp only at h1 h2; linarith

end Cslib.Complexity
