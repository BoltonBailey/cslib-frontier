/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.Regular.DAG
import Mathlib.Data.Fin.Basic

/-!
# Regular Resolution DAG builder state

Internal topologically-ordered Resolution DAG prefix builder used by
`CslibFrontier.Logics.Propositional.Resolution.TseitinAutomatability.RegularUB` to construct
bounded-width regular Resolution refutations via bottom-up dynamic programming over a nice tree
decomposition.

Provides `RegDAGState` (incrementally grown regular DAG prefixes), `StatePath` (pivot paths to
axiom leaves), `RegDAGState.RegularIn` / `RegDAGState.WidthLe` invariants, `RegDAGState.Extends`
prefix extensions, `exists_add_axioms`, and `exists_elim_list` (binary resolution tree variable
elimination).
-/

public section

namespace Cslib.Logic.PL.Tseitin

open Finset

section RegularDAGBuilder

variable {E : Type*} [DecidableEq E]

/-- Growing topologically-ordered Resolution DAG prefix (without a fixed root yet). -/
structure RegDAGState (φ : CNF E) where
  /-- Number of derived nodes in the DAG prefix. -/
  size : ℕ
  /-- Derivation step at each node index. -/
  step : (i : Fin size) → DAGStep E i.val
  /-- Every step is valid with respect to `φ` and earlier nodes. -/
  valid : ∀ i : Fin size, DAGStepValid φ step i

/-- Paths of resolved pivot variables down from node `i` to an axiom leaf in a `RegDAGState`. -/
inductive StatePath {φ : CNF E} (S : RegDAGState φ) : Fin S.size → List E → Prop
  | mem {i : Fin S.size} {c : Clause E} : S.step i = .mem c → StatePath S i []
  | resolve_left {i : Fin S.size} {v : E} {l r : Fin i.val} {vs : List E} :
      S.step i = .resolve v l r →
      StatePath S ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ vs →
      StatePath S i (v :: vs)
  | resolve_right {i : Fin S.size} {v : E} {l r : Fin i.val} {vs : List E} :
      S.step i = .resolve v l r →
      StatePath S ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ vs →
      StatePath S i (v :: vs)

/-- Every root-to-axiom path in `S` is duplicate-free and resolves only variables in `allowed`. -/
@[expose] def RegDAGState.RegularIn {φ : CNF E} (S : RegDAGState φ) (allowed : Finset E) : Prop :=
  ∀ (i : Fin S.size) (vs : List E), StatePath S i vs → vs.Nodup ∧ ∀ e ∈ vs, e ∈ allowed

/-- Monotonicity of `RegDAGState.RegularIn` under enlargement of the allowed pivot set. -/
theorem RegDAGState.RegularIn.mono {φ : CNF E} {S : RegDAGState φ}
    {A B : Finset E} (h : S.RegularIn A) (hAB : A ⊆ B) : S.RegularIn B :=
  fun i vs hp => ⟨(h i vs hp).1, fun e he => hAB ((h i vs hp).2 e he)⟩

/-- Every derived clause in `S` has width at most `w`. -/
@[expose] def RegDAGState.WidthLe {φ : CNF E} (S : RegDAGState φ) (w : ℕ) : Prop :=
  ∀ i : Fin S.size, (dagClause S.step i).width ≤ w

/-- Empty `RegDAGState` with zero nodes. -/
@[expose] def RegDAGState.empty (φ : CNF E) : RegDAGState φ where
  size := 0
  step i := Fin.elim0 i
  valid i := Fin.elim0 i

/-- The empty `RegDAGState` is regular in any allowed variable set `A`. -/
theorem RegDAGState.empty_regularIn (φ : CNF E) (A : Finset E) :
    (RegDAGState.empty φ).RegularIn A :=
  fun i => Fin.elim0 i

/-- The empty `RegDAGState` satisfies any width bound `w`. -/
theorem RegDAGState.empty_widthLe (φ : CNF E) (w : ℕ) :
    (RegDAGState.empty φ).WidthLe w :=
  fun i => Fin.elim0 i

/-- Append an axiom leaf `c ∈ φ` to `S`. -/
private def RegDAGState.snocMem {φ : CNF E} (S : RegDAGState φ) (c : Clause E) (hc : c ∈ φ) :
    RegDAGState φ where
  size := S.size + 1
  step := snocDAGStep S.step (.mem c)
  valid i := by
    by_cases hi : i.val < S.size
    · exact dagStepValid_snocDAGStep_lt S.step S.valid (.mem c) i hi
    · simpa [DAGStepValid, snocDAGStep, hi] using hc

private theorem statePath_of_step_eq_lt {φ : CNF E} {S S' : RegDAGState φ}
    (hstep : ∀ (i : Fin S'.size) (hi : i.val < S.size), S'.step i = S.step ⟨i.val, hi⟩) :
    ∀ {i : Fin S'.size} {vs : List E}, StatePath S' i vs →
      ∀ hi : i.val < S.size, StatePath S ⟨i.val, hi⟩ vs
  | _, _, .mem hm, hj => .mem ((hstep _ hj).symm.trans hm)
  | _, _, .resolve_left (l := l) hm hs, hj =>
    .resolve_left ((hstep _ hj).symm.trans hm)
      (statePath_of_step_eq_lt hstep hs (Nat.lt_trans l.isLt hj))
  | _, _, .resolve_right (r := r) hm hs, hj =>
    .resolve_right ((hstep _ hj).symm.trans hm)
      (statePath_of_step_eq_lt hstep hs (Nat.lt_trans r.isLt hj))

private theorem statePath_eq_nil_of_mem {φ : CNF E} {S : RegDAGState φ} {i : Fin S.size}
    {c : Clause E} (hs : S.step i = .mem c) {vs : List E} : StatePath S i vs → vs = []
  | .mem _ => rfl
  | .resolve_left hm _ | .resolve_right hm _ => nomatch hs.symm.trans hm

private theorem statePath_of_resolve {φ : CNF E} {S : RegDAGState φ} {i : Fin S.size}
    {v : E} {l r : Fin i.val} (hs : S.step i = .resolve v l r) {vs : List E} :
    StatePath S i vs →
    ∃ vs', vs = v :: vs' ∧
      (StatePath S ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ vs' ∨
       StatePath S ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ vs')
  | .mem hm => nomatch hs.symm.trans hm
  | .resolve_left hm hsub =>
    match DAGStep.resolve.inj (hs.symm.trans hm) with | ⟨rfl, rfl, _⟩ => ⟨_, rfl, Or.inl hsub⟩
  | .resolve_right hm hsub =>
    match DAGStep.resolve.inj (hs.symm.trans hm) with | ⟨rfl, _, rfl⟩ => ⟨_, rfl, Or.inr hsub⟩

private theorem RegDAGState.snocMem_regularIn {φ : CNF E} {S : RegDAGState φ} {c : Clause E}
    (hc : c ∈ φ) {A : Finset E} (hreg : S.RegularIn A) :
    (S.snocMem c hc).RegularIn A := fun i vs hp =>
  if hi : i.val < S.size then
    hreg ⟨i.val, hi⟩ vs (statePath_of_step_eq_lt (fun _ hj => dite_eq_left hj) hp hi)
  else
    statePath_eq_nil_of_mem (c := c) (by simp [RegDAGState.snocMem, snocDAGStep, hi]) hp ▸
      ⟨List.nodup_nil, fun _ h => nomatch h⟩

private theorem RegDAGState.snocMem_widthLe {φ : CNF E} {S : RegDAGState φ} {c : Clause E}
    (hc : c ∈ φ) {w : ℕ} (hw : S.WidthLe w) (hcw : c.width ≤ w) :
    (S.snocMem c hc).WidthLe w := fun i =>
  if hi : i.val < S.size then dagClause_snocDAGStep_lt S.step (.mem c) i hi ▸ hw ⟨i.val, hi⟩
  else by
    rw [dagClause_mem _ (show (S.snocMem c hc).step i = .mem c by
      simp [RegDAGState.snocMem, snocDAGStep, hi])]
    exact hcw

/-- Append a valid resolution step `.resolve e l r` to `S`. -/
private def RegDAGState.snocResolve {φ : CNF E} (S : RegDAGState φ) (e : E)
    (l r : Fin S.size) (hl : (e, true) ∈ dagClause S.step l)
    (hr : (e, false) ∈ dagClause S.step r) : RegDAGState φ where
  size := S.size + 1
  step := snocDAGStep S.step (.resolve e l r)
  valid i := by
    by_cases hi : i.val < S.size
    · exact dagStepValid_snocDAGStep_lt S.step S.valid (.resolve e l r) i hi
    · simp only [DAGStepValid, snocDAGStep, hi, ↓reduceDIte]
      rw [dagClause_snocDAGStep_lt S.step _ _ l.isLt, dagClause_snocDAGStep_lt S.step _ _ r.isLt]
      exact ⟨hl, hr⟩

private theorem statePath_snocResolve_last {φ : CNF E} {S : RegDAGState φ} {e : E}
    {l r : Fin S.size} (hl : (e, true) ∈ dagClause S.step l)
    (hr : (e, false) ∈ dagClause S.step r) {i : Fin (S.snocResolve e l r hl hr).size}
    (hi : ¬ i.val < S.size) {vs : List E} (hp : StatePath (S.snocResolve e l r hl hr) i vs) :
    ∃ vs', vs = e :: vs' ∧ (StatePath S l vs' ∨ StatePath S r vs') := by
  obtain ⟨vs', rfl, hsub⟩ := statePath_of_resolve
    (show (S.snocResolve e l r hl hr).step i = .resolve e ⟨l.val, by omega⟩ ⟨r.val, by omega⟩ by
      simp [RegDAGState.snocResolve, snocDAGStep, hi]) hp
  have hst {j} (h : StatePath (S.snocResolve e l r hl hr) j vs') (hj : j.val < S.size) :=
    statePath_of_step_eq_lt (fun _ h => dite_eq_left h) h hj
  exact ⟨vs', rfl, hsub.imp (hst · l.isLt) (hst · r.isLt)⟩

private theorem dagClause_snocResolve_last {φ : CNF E} {S : RegDAGState φ} {e : E}
    {l r : Fin S.size} (hl : (e, true) ∈ dagClause S.step l)
    (hr : (e, false) ∈ dagClause S.step r) :
    dagClause (S.snocResolve e l r hl hr).step ⟨S.size, Nat.lt_succ_self _⟩ =
      (dagClause S.step l).resolvent (dagClause S.step r) e := by
  rw [dagClause_resolve _ (show (S.snocResolve e l r hl hr).step ⟨S.size, Nat.lt_succ_self _⟩ =
    .resolve e l r by simp [RegDAGState.snocResolve, snocDAGStep])]
  exact congrArg₂ (fun x y => x.resolvent y e)
    (dagClause_snocDAGStep_lt S.step (.resolve e l r) ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩ l.isLt)
    (dagClause_snocDAGStep_lt S.step (.resolve e l r) ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ r.isLt)

private theorem RegDAGState.snocResolve_regularIn {φ : CNF E} {S : RegDAGState φ} {e : E}
    {l r : Fin S.size} (hl : (e, true) ∈ dagClause S.step l)
    (hr : (e, false) ∈ dagClause S.step r) {A : Finset E}
    (hreg : S.RegularIn A) (he : e ∈ A)
    (hlnot : ∀ vs, StatePath S l vs → e ∉ vs)
    (hrnot : ∀ vs, StatePath S r vs → e ∉ vs) :
    (S.snocResolve e l r hl hr).RegularIn A := fun i vs hp => by
  by_cases hi : i.val < S.size
  · exact hreg ⟨i.val, hi⟩ vs (statePath_of_step_eq_lt (fun _ hj => dite_eq_left hj) hp hi)
  · obtain ⟨vs', rfl, hch⟩ := statePath_snocResolve_last hl hr hi hp
    rcases hch with h | h <;>
      exact ⟨List.nodup_cons.2 ⟨by first | exact hlnot _ h | exact hrnot _ h, (hreg _ vs' h).1⟩,
        fun x hx => (List.mem_cons.1 hx).elim (· ▸ he) ((hreg _ vs' h).2 x)⟩

private theorem RegDAGState.snocResolve_widthLe {φ : CNF E} {S : RegDAGState φ} {e : E}
    {l r : Fin S.size} (hl : (e, true) ∈ dagClause S.step l)
    (hr : (e, false) ∈ dagClause S.step r) {w : ℕ} (hw : S.WidthLe w)
    (hresw : ((dagClause S.step l).resolvent (dagClause S.step r) e).width ≤ w) :
    (S.snocResolve e l r hl hr).WidthLe w := fun i =>
  if hi : i.val < S.size then dagClause_snocDAGStep_lt S.step (.resolve e l r) i hi ▸ hw ⟨i.val, hi⟩
  else (Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.1 i.isLt) (Nat.not_lt.1 hi)) :
    i = ⟨S.size, Nat.lt_succ_self _⟩) ▸ dagClause_snocResolve_last hl hr ▸ hresw

/-- Disjoint concatenation of two `RegDAGState` step arrays (shifting indices of `s₂` by `m₁`). -/
def appendStep {m₁ m₂ : ℕ} (s₁ : (i : Fin m₁) → DAGStep E i.val)
    (s₂ : (j : Fin m₂) → DAGStep E j.val) :
    (i : Fin (m₁ + m₂)) → DAGStep E i.val := fun i =>
  if hi : i.val < m₁ then
    s₁ ⟨i.val, hi⟩
  else
    let j : Fin m₂ := ⟨i.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.not_lt.1 hi) i.isLt⟩
    match s₂ j with
    | .mem c => .mem c
    | .resolve v l r => .resolve v
        ⟨m₁ + l.val, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left l.isLt m₁)
          (Nat.add_sub_of_le (Nat.not_lt.1 hi))⟩
        ⟨m₁ + r.val, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left r.isLt m₁)
          (Nat.add_sub_of_le (Nat.not_lt.1 hi))⟩

/-- Derived clause at a left-prefix index `i < m₁` in `appendStep s₁ s₂` matches `dagClause s₁`. -/
theorem dagClause_appendStep_left {m₁ m₂ : ℕ} (s₁ : (i : Fin m₁) → DAGStep E i.val)
    (s₂ : (j : Fin m₂) → DAGStep E j.val) (i : Fin (m₁ + m₂)) (hi : i.val < m₁) :
    dagClause (appendStep s₁ s₂) i = dagClause s₁ ⟨i.val, hi⟩ :=
  dagClause_eq_of_step_eq_lt (Nat.le_add_right m₁ m₂) le_rfl (fun _ hk => dite_eq_left hk) i.val hi

omit [DecidableEq E] in
private theorem appendStep_right_mem {m₁ m₂ : ℕ} (s₁ : (i : Fin m₁) → DAGStep E i.val)
    (s₂ : (j : Fin m₂) → DAGStep E j.val) {i : Fin (m₁ + m₂)} (hi : ¬ (i.val < m₁))
    {c : Clause E}
    (h0 : s₂ ⟨i.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.not_lt.1 hi) i.isLt⟩ = .mem c) :
    appendStep s₁ s₂ i = .mem c := by
  simp only [appendStep, hi, ↓reduceDIte, h0]

omit [DecidableEq E] in
private theorem appendStep_right_resolve {m₁ m₂ : ℕ} (s₁ : (i : Fin m₁) → DAGStep E i.val)
    (s₂ : (j : Fin m₂) → DAGStep E j.val) {i : Fin (m₁ + m₂)} (hi : ¬ (i.val < m₁))
    {v : E} {l r : Fin (i.val - m₁)}
    (h0 : s₂ ⟨i.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.not_lt.1 hi) i.isLt⟩ = .resolve v l r) :
    appendStep s₁ s₂ i =
      .resolve v
        ⟨m₁ + l.val, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left l.isLt m₁)
          (Nat.add_sub_of_le (Nat.not_lt.1 hi))⟩
        ⟨m₁ + r.val, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left r.isLt m₁)
          (Nat.add_sub_of_le (Nat.not_lt.1 hi))⟩ := by
  simp only [appendStep, hi, ↓reduceDIte, h0]

private theorem dagClause_appendStep_right {m₁ m₂ : ℕ} (s₁ : (i : Fin m₁) → DAGStep E i.val)
    (s₂ : (j : Fin m₂) → DAGStep E j.val) (i : Fin (m₁ + m₂)) :
    ∀ hi : ¬ (i.val < m₁),
      dagClause (appendStep s₁ s₂) i =
        dagClause s₂ ⟨i.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.not_lt.1 hi) i.isLt⟩ := by
  induction i using Fin.strong_induction_on with
  | _ i ih =>
    intro hi
    cases h0 : s₂ ⟨i.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.not_lt.1 hi) i.isLt⟩ with
    | mem c => rw [dagClause_mem _ (appendStep_right_mem s₁ s₂ hi h0), dagClause_mem s₂ h0]
    | resolve v l r =>
      have hrec (c : Fin (i.val - m₁)) :
          dagClause (appendStep s₁ s₂) ⟨m₁ + c.val, by omega⟩ = dagClause s₂ ⟨c.val, by omega⟩ :=
        (ih _ (show m₁ + c.val < i.val by omega) (Nat.not_lt.2 (Nat.le_add_right m₁ c.val))).trans
          (congrArg (dagClause s₂) (Fin.ext (Nat.add_sub_cancel_left m₁ c.val)))
      rw [dagClause_resolve _ (appendStep_right_resolve s₁ s₂ hi h0), dagClause_resolve s₂ h0,
        hrec l, hrec r]

/-- Derived clause at shifted right index `m₁ + j` in `appendStep s₁ s₂`
matches `dagClause s₂ j`. -/
theorem dagClause_appendStep_right_add {m₁ m₂ : ℕ} (s₁ : (i : Fin m₁) → DAGStep E i.val)
    (s₂ : (j : Fin m₂) → DAGStep E j.val) (j : Fin m₂) :
    dagClause (appendStep s₁ s₂) ⟨m₁ + j.val, Nat.add_lt_add_left j.isLt m₁⟩ =
      dagClause s₂ j :=
  (dagClause_appendStep_right s₁ s₂ _ (Nat.not_lt.2 (Nat.le_add_right m₁ j.val))).trans
    (congrArg (dagClause s₂) (Fin.ext (Nat.add_sub_cancel_left m₁ j.val)))

/-- Disjoint concatenation of two `RegDAGState`s (shifting indices of `S₂` by `S₁.size`). -/
@[expose] def RegDAGState.append {φ : CNF E} (S₁ S₂ : RegDAGState φ) : RegDAGState φ where
  size := S₁.size + S₂.size
  step := appendStep S₁.step S₂.step
  valid i := by
    by_cases hi : i.val < S₁.size
    · exact dagStepValid_of_step_eq_lt le_rfl (Nat.le_add_right S₁.size S₂.size)
        (fun _ hk => by simp only [appendStep, hk, ↓reduceDIte]) hi (S₁.valid ⟨i.val, hi⟩)
    · let j : Fin S₂.size := ⟨i.val - S₁.size, Nat.sub_lt_left_of_lt_add (Nat.not_lt.1 hi) i.isLt⟩
      have hv := S₂.valid j
      cases h0 : S₂.step j with
      | mem c => simpa only [DAGStepValid, appendStep_right_mem S₁.step S₂.step hi h0, h0] using hv
      | resolve v l r =>
        simpa only [DAGStepValid, appendStep_right_resolve S₁.step S₂.step hi h0, h0,
          dagClause_appendStep_right_add S₁.step S₂.step ⟨l.val, Nat.lt_trans l.isLt j.isLt⟩,
          dagClause_appendStep_right_add S₁.step S₂.step ⟨r.val, Nat.lt_trans r.isLt j.isLt⟩]
          using hv

private theorem statePath_append_right {φ : CNF E} {S₁ S₂ : RegDAGState φ}
    (i : Fin (S₁.append S₂).size) :
    ∀ {vs : List E}, StatePath (S₁.append S₂) i vs →
      ∀ hi : ¬ (i.val < S₁.size),
        StatePath S₂ ⟨i.val - S₁.size, Nat.sub_lt_left_of_lt_add (Nat.not_lt.1 hi) i.isLt⟩ vs := by
  induction i using Fin.strong_induction_on with
  | _ i ih =>
    intro vs hp hi
    cases h0 : S₂.step ⟨i.val - S₁.size, Nat.sub_lt_left_of_lt_add (Nat.not_lt.1 hi) i.isLt⟩ with
    | mem c =>
      exact statePath_eq_nil_of_mem (appendStep_right_mem S₁.step S₂.step hi h0) hp ▸ .mem h0
    | resolve v l r =>
      obtain ⟨vs', rfl, hsub⟩ :=
        statePath_of_resolve (appendStep_right_resolve S₁.step S₂.step hi h0) hp
      have hi_lt : i.val < S₁.size + S₂.size := i.isLt
      have hrec (c : Fin (i.val - S₁.size))
          (h : StatePath (S₁.append S₂) ⟨S₁.size + c.val, by omega⟩ vs') :
          StatePath S₂ ⟨c.val, by omega⟩ vs' :=
        (Fin.ext (Nat.add_sub_cancel_left S₁.size c.val) :
          (⟨S₁.size + c.val - S₁.size, _⟩ : Fin S₂.size) = ⟨c.val, by omega⟩) ▸
          ih _ (show S₁.size + c.val < i.val by omega) h
            (Nat.not_lt.2 (Nat.le_add_right S₁.size c.val))
      exact hsub.elim (fun h => .resolve_left h0 (hrec l h)) (fun h => .resolve_right h0 (hrec r h))

/-- Concatenation `S₁.append S₂` is regular in `A₁ ∪ A₂` whenever `S₁`, `S₂` are regular
in `A₁`, `A₂`. -/
theorem RegDAGState.append_regularIn {φ : CNF E} {S₁ S₂ : RegDAGState φ}
    {A₁ A₂ : Finset E} (h₁ : S₁.RegularIn A₁) (h₂ : S₂.RegularIn A₂) :
    (S₁.append S₂).RegularIn (A₁ ∪ A₂) := fun i vs hp =>
  if hi : i.val < S₁.size then
    h₁.mono subset_union_left ⟨i.val, hi⟩ vs
      (statePath_of_step_eq_lt (fun _ hj => dite_eq_left hj) hp hi)
  else h₂.mono subset_union_right _ vs (statePath_append_right i hp hi)

/-- Concatenation `S₁.append S₂` preserves clause width bound `w`. -/
theorem RegDAGState.append_widthLe {φ : CNF E} {S₁ S₂ : RegDAGState φ}
    {w : ℕ} (h₁ : S₁.WidthLe w) (h₂ : S₂.WidthLe w) : (S₁.append S₂).WidthLe w := fun i =>
  if hi : i.val < S₁.size then dagClause_appendStep_left S₁.step S₂.step i hi ▸ h₁ ⟨i.val, hi⟩
  else dagClause_appendStep_right S₁.step S₂.step i hi ▸ h₂ _

/-- Extension relation between two `RegDAGState`s: `S₂` extends `S₁` on all existing nodes
`< S₁.size`, preserving their clauses and resolution paths. -/
structure RegDAGState.Extends {φ : CNF E} (S₁ S₂ : RegDAGState φ) : Prop where
  /-- Node count of `S₁` is at most that of `S₂`. -/
  size_le : S₁.size ≤ S₂.size
  /-- Existing nodes in `S₁` derive the same clauses in `S₂`. -/
  clause_eq : ∀ i : Fin S₁.size, dagClause S₂.step ⟨i.val, Nat.lt_of_lt_of_le i.isLt size_le⟩ =
    dagClause S₁.step i
  /-- Every path from an existing node in `S₂` is already a path in `S₁`. -/
  path_eq : ∀ (i : Fin S₁.size) (vs : List E),
    StatePath S₂ ⟨i.val, Nat.lt_of_lt_of_le i.isLt size_le⟩ vs → StatePath S₁ i vs

/-- Reflexivity of `RegDAGState.Extends`. -/
theorem RegDAGState.Extends.refl {φ : CNF E} (S : RegDAGState φ) : S.Extends S where
  size_le := le_rfl
  clause_eq _ := rfl
  path_eq _ _ h := h

/-- Transitivity of `RegDAGState.Extends`. -/
theorem RegDAGState.Extends.trans {φ : CNF E} {S₁ S₂ S₃ : RegDAGState φ}
    (h₁₂ : S₁.Extends S₂) (h₂₃ : S₂.Extends S₃) : S₁.Extends S₃ where
  size_le := h₁₂.size_le.trans h₂₃.size_le
  clause_eq i := (h₂₃.clause_eq ⟨i.val,
      Nat.lt_of_lt_of_le i.isLt h₁₂.size_le⟩).trans (h₁₂.clause_eq i)
  path_eq i vs hp := h₁₂.path_eq i vs (h₂₃.path_eq ⟨i.val,
      Nat.lt_of_lt_of_le i.isLt h₁₂.size_le⟩ vs hp)

private theorem RegDAGState.extends_snocMem {φ : CNF E} (S : RegDAGState φ) (c : Clause E)
    (hc : c ∈ φ) : S.Extends (S.snocMem c hc) where
  size_le := Nat.le_succ _
  clause_eq i := dagClause_snocDAGStep_lt S.step (.mem c) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ i.isLt
  path_eq i _ hp := statePath_of_step_eq_lt (fun _ hj => dite_eq_left hj) hp i.isLt

private theorem RegDAGState.extends_snocResolve {φ : CNF E} (S : RegDAGState φ) (e : E)
    (l r : Fin S.size) (hl : (e, true) ∈ dagClause S.step l)
    (hr : (e, false) ∈ dagClause S.step r) : S.Extends (S.snocResolve e l r hl hr) where
  size_le := Nat.le_succ _
  clause_eq i := dagClause_snocDAGStep_lt S.step (.resolve e l r) ⟨i.val,
      Nat.lt_succ_of_lt i.isLt⟩ i.isLt
  path_eq i _ hp := statePath_of_step_eq_lt (fun _ hj => dite_eq_left hj) hp i.isLt

private theorem elim_branch_leaf {φ : CNF E} {avoid : Finset E} {e : E} {rest : List E}
    (he_rest : e ∉ rest) {base : Finset (Literal E)} {S S₁ : RegDAGState φ}
    (hex : S.Extends S₁) {α : E → Bool}
    (hleaf : ∀ β : E → Bool, (∀ x ∉ e :: rest, β x = α x) →
      ∃ i : Fin S.size,
        (∀ l ∈ dagClause S.step i, l ∈ base ∨ ∃ x ∈ e :: rest, l = (x, !β x)) ∧
        (∀ vs, StatePath S i vs → ∀ x ∈ avoid, x ∉ vs))
    (b : Bool) (β : E → Bool) (hβ : ∀ x ∉ rest, β x = Function.update α e b x) :
    ∃ i : Fin S₁.size,
      (∀ l ∈ dagClause S₁.step i,
        l ∈ insert (e, !b) base ∨ ∃ x ∈ rest, l = (x, !β x)) ∧
      (∀ vs, StatePath S₁ i vs → ∀ x ∈ avoid, x ∉ vs) := by
  obtain ⟨j, hjc, hjp⟩ := hleaf β fun x hx => by
    rw [hβ x (hx ∘ .tail e), Function.update_of_ne fun (h : x = e) => hx (h ▸ List.mem_cons_self)]
  exact ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hex.size_le⟩, fun l hl =>
    (hjc l (hex.clause_eq j ▸ hl)).elim (Or.inl ∘ mem_insert_of_mem) fun ⟨x, hx, hxl⟩ =>
      (List.mem_cons.1 hx).elim
        (fun hxe => Or.inl (by simp [hxl, hxe, hβ e he_rest]))
        (fun hxr => Or.inr ⟨x, hxr, hxl⟩),
    fun vs hp => hjp vs (hex.path_eq j vs hp)⟩

/-- Binary resolution tree eliminating a `Nodup` list `ls` of variables (in `avoid ∩ glob`)
from clauses supported in `base ∪ ls`, adding at most `2 ^ ls.length - 1` resolution steps while
preserving `RegularIn glob` and `WidthLe w`. -/
theorem exists_elim_list {φ : CNF E} (glob avoid : Finset E) (w : ℕ) :
    ∀ (ls : List E) (base : Finset (Literal E)),
      ls.Nodup →
      (∀ e ∈ ls, e ∈ glob) →
      (∀ e ∈ ls, e ∈ avoid) →
      base.card + ls.length ≤ w →
      ∀ (S : RegDAGState φ) (α : E → Bool),
        S.RegularIn glob →
        S.WidthLe w →
        (∀ β : E → Bool, (∀ e ∉ ls, β e = α e) →
          ∃ i : Fin S.size,
            (∀ l ∈ dagClause S.step i, l ∈ base ∨ ∃ e ∈ ls, l = (e, !β e)) ∧
            (∀ vs, StatePath S i vs → ∀ x ∈ avoid, x ∉ vs)) →
        ∃ (S' : RegDAGState φ) (i : Fin S'.size),
          S.Extends S' ∧
          S'.size + 1 ≤ S.size + 2 ^ ls.length ∧
          S'.RegularIn glob ∧
          S'.WidthLe w ∧
          (∀ l ∈ dagClause S'.step i, l ∈ base) ∧
          (∀ vs, StatePath S' i vs → ∀ x ∈ avoid, x ∈ vs → x ∈ ls) := fun ls => by
  induction ls with
  | nil =>
    exact fun base _ _ _ _ S α hreg hw hleaf =>
      let ⟨i, hcl, hp⟩ := hleaf α fun _ _ => rfl
      ⟨S, i, RegDAGState.Extends.refl S, by simp, hreg, hw,
        (fun l hl => (hcl l hl).elim id fun ⟨_, h, _⟩ => nomatch h),
        fun vs hpath x hx hxv => absurd hxv (hp vs hpath x hx)⟩
  | cons e rest ih =>
    intro base hnd hglob havoid hb S α hreg hw hleaf
    rw [List.nodup_cons] at hnd
    have hwb_ins (b : Bool) : (insert (e, !b) base).card + rest.length ≤ w :=
      (Nat.add_le_add_right (card_insert_le _ _) _).trans
        (by simp only [List.length_cons] at hb; omega)
    obtain ⟨S₁, i₀, hex1, hsz1, hreg1, hw1, hcl0, hpath0⟩ :=
      ih (insert (e, true) base) hnd.2 (fun x hx => hglob x (.tail e hx))
        (fun x hx => havoid x (.tail e hx)) (hwb_ins false) S (Function.update α e false)
        hreg hw (elim_branch_leaf hnd.1 (RegDAGState.Extends.refl S) hleaf false)
    obtain ⟨S₂, i₁, hex2, hsz2, hreg2, hw2, hcl1, hpath1⟩ :=
      ih (insert (e, false) base) hnd.2 (fun x hx => hglob x (.tail e hx))
        (fun x hx => havoid x (.tail e hx)) (hwb_ins true) S₁ (Function.update α e true)
        hreg1 hw1 (elim_branch_leaf hnd.1 hex1 hleaf true)
    let i₀' : Fin S₂.size := ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt hex2.size_le⟩
    have hcl0' l (hl : l ∈ dagClause S₂.step i₀') := hcl0 l (hex2.clause_eq i₀ ▸ hl)
    have hpath0' vs (hp : StatePath S₂ i₀' vs) := hpath0 vs (hex2.path_eq i₀ vs hp)
    have hpow : 2 ^ (e :: rest).length = 2 * 2 ^ rest.length := by simp [Nat.pow_succ, Nat.mul_comm]
    have hkeep {b : Bool} {j : Fin S₂.size} (hnb : (e, b) ∉ dagClause S₂.step j)
        (hcl : ∀ l ∈ dagClause S₂.step j, l ∈ insert (e, b) base) :
        ∀ l ∈ dagClause S₂.step j, l ∈ base :=
      fun l hl => (mem_insert.1 (hcl l hl)).resolve_left fun h => hnb (h ▸ hl)
    if he0 : (e, true) ∉ dagClause S₂.step i₀' then
      exact ⟨S₂, i₀', hex1.trans hex2, by omega, hreg2, hw2, hkeep he0 hcl0',
        fun vs h x hx hxv => .tail e (hpath0' vs h x hx hxv)⟩
    else if he1 : (e, false) ∉ dagClause S₂.step i₁ then
      exact ⟨S₂, i₁, hex1.trans hex2, by omega, hreg2, hw2, hkeep he1 hcl1,
        fun vs h x hx hxv => .tail e (hpath1 vs h x hx hxv)⟩
    else
      let he0' := not_not.1 he0
      let he1' := not_not.1 he1
      let S₃ := S₂.snocResolve e i₀' i₁ he0' he1'
      have hcl₃ := dagClause_snocResolve_last he0' he1'
      have hcl₃_sub : ∀ l ∈ dagClause S₃.step ⟨S₂.size, Nat.lt_succ_self _⟩, l ∈ base := fun l hl =>
        (Clause.mem_resolvent.1 (hcl₃ ▸ hl)).elim
          (fun ⟨h, hne⟩ => (mem_insert.1 (hcl0' l h)).resolve_left hne)
          (fun ⟨h, hne⟩ => (mem_insert.1 (hcl1 l h)).resolve_left hne)
      exact ⟨S₃, ⟨S₂.size, Nat.lt_succ_self _⟩,
        (hex1.trans hex2).trans (S₂.extends_snocResolve e i₀' i₁ he0' he1'),
        show S₂.size + 1 + 1 ≤ S.size + 2 ^ (e :: rest).length from by omega,
        S₂.snocResolve_regularIn he0' he1' hreg2 (hglob e List.mem_cons_self)
          (fun vs hp hev => hnd.1 (hpath0' vs hp e (havoid e List.mem_cons_self) hev))
          (fun vs hp hev => hnd.1 (hpath1 vs hp e (havoid e List.mem_cons_self) hev)),
        S₂.snocResolve_widthLe he0' he1' hw2 (hcl₃ ▸
          (card_le_card fun l hl => hcl₃_sub l (List.mem_toFinset.1 hl)).trans (by omega)),
        hcl₃_sub, fun vs hp x hx hxv =>
          let ⟨vs', hvs, hch⟩ := statePath_snocResolve_last he0' he1' (Nat.lt_irrefl _) hp
          (List.mem_cons.1 (show x ∈ e :: vs' from hvs ▸ hxv)).elim (· ▸ .head _) fun hxv' =>
            .tail e (hch.elim (fun h => hpath0' vs' h x hx hxv') (fun h => hpath1 vs' h x hx hxv'))⟩

/-- Append a list of axiom clauses from `φ` to `S`. -/
theorem exists_add_axioms {φ : CNF E} (glob : Finset E) (w : ℕ) (S : RegDAGState φ)
    (hreg : S.RegularIn glob) (hw : S.WidthLe w) :
    ∀ (cs : List (Clause E)), (∀ c ∈ cs, c ∈ φ) → (∀ c ∈ cs, c.width ≤ w) →
      ∃ S' : RegDAGState φ, S.Extends S' ∧ S'.size = S.size + cs.length ∧
        S'.RegularIn glob ∧ S'.WidthLe w ∧
        ∀ c ∈ cs, ∃ i : Fin S'.size, dagClause S'.step i = c ∧
          ∀ vs, StatePath S' i vs → vs = [] := fun cs => by
  induction cs with
  | nil => exact fun _ _ => ⟨S, RegDAGState.Extends.refl S, by simp, hreg, hw, fun _ h => nomatch h⟩
  | cons c rest ih =>
    intro hmem hcw
    obtain ⟨S₁, hex1, hsz1, hreg1, hw1, hrest⟩ :=
      ih (fun d hd => hmem d (.tail c hd)) (fun d hd => hcw d (.tail c hd))
    have hc : c ∈ φ := hmem c List.mem_cons_self
    have hs : (S₁.snocMem c hc).step ⟨S₁.size, Nat.lt_succ_self _⟩ = .mem c := by
      simp [RegDAGState.snocMem, snocDAGStep]
    exact ⟨S₁.snocMem c hc, hex1.trans (S₁.extends_snocMem c hc),
      by simp only [RegDAGState.snocMem, List.length_cons]; omega,
      S₁.snocMem_regularIn hc hreg1, S₁.snocMem_widthLe hc hw1 (hcw c List.mem_cons_self),
      fun d hd => (List.mem_cons.1 hd).elim
        (fun h => ⟨⟨S₁.size, Nat.lt_succ_self _⟩, (dagClause_mem _ hs).trans h.symm,
          fun _ => statePath_eq_nil_of_mem hs⟩)
        fun hd' => let ⟨i, hci, hpi⟩ := hrest d hd'
          ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, (S₁.extends_snocMem c hc).clause_eq i |>.trans hci,
            fun vs hp => hpi vs ((S₁.extends_snocMem c hc).path_eq i vs hp)⟩⟩

end RegularDAGBuilder

end Cslib.Logic.PL.Tseitin
