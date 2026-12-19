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
    · have hs : snocDAGStep S.step (.mem c) i = .mem c := by simp [snocDAGStep, hi]
      simpa [DAGStepValid, hs] using hc

private theorem statePath_of_step_eq_lt {φ : CNF E} {S S' : RegDAGState φ}
    (hstep : ∀ (i : Fin S'.size) (hi : i.val < S.size), S'.step i = S.step ⟨i.val, hi⟩) :
    ∀ (i : Fin S'.size) (vs : List E), StatePath S' i vs →
      ∀ hi : i.val < S.size, StatePath S ⟨i.val, hi⟩ vs := by
  intro i vs hp
  induction hp with
  | @mem j c hm =>
    intro hj
    exact .mem ((hstep j hj).symm.trans hm)
  | @resolve_left j v l r vs hm _ ih =>
    intro hj
    exact .resolve_left ((hstep j hj).symm.trans hm) (ih (Nat.lt_trans l.isLt hj))
  | @resolve_right j v l r vs hm _ ih =>
    intro hj
    exact .resolve_right ((hstep j hj).symm.trans hm) (ih (Nat.lt_trans r.isLt hj))

private theorem RegDAGState.snocMem_regularIn {φ : CNF E} {S : RegDAGState φ} {c : Clause E}
    (hc : c ∈ φ) {A : Finset E} (hreg : S.RegularIn A) :
    (S.snocMem c hc).RegularIn A := by
  intro i vs hp
  by_cases hi : i.val < S.size
  · exact hreg ⟨i.val, hi⟩ vs (statePath_of_step_eq_lt (fun _ hj => dite_eq_left hj) i vs hp hi)
  · have hs : (S.snocMem c hc).step i = .mem c := by simp [RegDAGState.snocMem, snocDAGStep, hi]
    cases hp with
    | mem _ => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
    | resolve_left hm _ => exact nomatch hs.symm.trans hm
    | resolve_right hm _ => exact nomatch hs.symm.trans hm

private theorem RegDAGState.snocMem_widthLe {φ : CNF E} {S : RegDAGState φ} {c : Clause E}
    (hc : c ∈ φ) {w : ℕ} (hw : S.WidthLe w) (hcw : c.width ≤ w) :
    (S.snocMem c hc).WidthLe w := by
  intro i
  by_cases hi : i.val < S.size
  · dsimp only [RegDAGState.snocMem]
    rw [dagClause_snocDAGStep_lt _ _ i hi]
    exact hw ⟨i.val, hi⟩
  · have hs : (S.snocMem c hc).step i = .mem c := by simp [RegDAGState.snocMem, snocDAGStep, hi]
    rw [dagClause_mem _ hs]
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
    · have hs : snocDAGStep S.step (.resolve e l r) i =
          .resolve e ⟨l.val, by omega⟩ ⟨r.val, by omega⟩ := by simp [snocDAGStep, hi]
      simp only [DAGStepValid, hs]
      rw [dagClause_snocDAGStep_lt S.step _ _ l.isLt, dagClause_snocDAGStep_lt S.step _ _ r.isLt]
      exact ⟨hl, hr⟩

private theorem statePath_snocResolve_last {φ : CNF E} {S : RegDAGState φ} {e : E}
    {l r : Fin S.size} (hl : (e, true) ∈ dagClause S.step l)
    (hr : (e, false) ∈ dagClause S.step r) {i : Fin (S.snocResolve e l r hl hr).size}
    (hi : ¬ i.val < S.size) {vs : List E} (hp : StatePath (S.snocResolve e l r hl hr) i vs) :
    ∃ vs', vs = e :: vs' ∧ (StatePath S l vs' ∨ StatePath S r vs') := by
  have hs : (S.snocResolve e l r hl hr).step i =
      .resolve e ⟨l.val, by omega⟩ ⟨r.val, by omega⟩ := by
    simp [RegDAGState.snocResolve, snocDAGStep, hi]
  have hlift : ∀ {k : Fin i.val} {t : Fin S.size} {vs' : List E},
      k.val = t.val →
      StatePath (S.snocResolve e l r hl hr) ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩ vs' →
      StatePath S t vs' := by
    intro k t vs' hkt hp'
    have htmp := statePath_of_step_eq_lt (S := S) (S' := S.snocResolve e l r hl hr)
      (fun _ hj => dite_eq_left hj) _ vs' hp' (hkt ▸ t.isLt)
    have hfin : (⟨k.val, hkt ▸ t.isLt⟩ : Fin S.size) = t := Fin.ext hkt
    exact hfin ▸ htmp
  cases hp with
  | mem hm => exact nomatch hs.symm.trans hm
  | @resolve_left _ v l' r' vs' hm hp' =>
    rw [hs] at hm
    injection hm with hveq hleq _
    subst hveq
    exact ⟨vs', rfl, Or.inl (hlift (congrArg Fin.val hleq).symm hp')⟩
  | @resolve_right _ v l' r' vs' hm hp' =>
    rw [hs] at hm
    injection hm with hveq _ hreq
    subst hveq
    exact ⟨vs', rfl, Or.inr (hlift (congrArg Fin.val hreq).symm hp')⟩

private theorem dagClause_snocResolve_last {φ : CNF E} {S : RegDAGState φ} {e : E}
    {l r : Fin S.size} (hl : (e, true) ∈ dagClause S.step l)
    (hr : (e, false) ∈ dagClause S.step r) :
    dagClause (S.snocResolve e l r hl hr).step ⟨S.size, Nat.lt_succ_self _⟩ =
      (dagClause S.step l).resolvent (dagClause S.step r) e := by
  have hs : (S.snocResolve e l r hl hr).step ⟨S.size, Nat.lt_succ_self _⟩ =
      .resolve e ⟨l.val, l.isLt⟩ ⟨r.val, r.isLt⟩ := by
    simp [RegDAGState.snocResolve, snocDAGStep]
  rw [dagClause_resolve _ hs]
  dsimp only [RegDAGState.snocResolve]
  rw [dagClause_snocDAGStep_lt S.step _ _ l.isLt, dagClause_snocDAGStep_lt S.step _ _ r.isLt]

private theorem RegDAGState.snocResolve_regularIn {φ : CNF E} {S : RegDAGState φ} {e : E}
    {l r : Fin S.size} (hl : (e, true) ∈ dagClause S.step l)
    (hr : (e, false) ∈ dagClause S.step r) {A : Finset E}
    (hreg : S.RegularIn A) (he : e ∈ A)
    (hlnot : ∀ vs, StatePath S l vs → e ∉ vs)
    (hrnot : ∀ vs, StatePath S r vs → e ∉ vs) :
    (S.snocResolve e l r hl hr).RegularIn A := by
  intro i vs hp
  by_cases hi : i.val < S.size
  · exact hreg ⟨i.val, hi⟩ vs (statePath_of_step_eq_lt (fun _ hj => dite_eq_left hj) i vs hp hi)
  · obtain ⟨vs', rfl, hch⟩ := statePath_snocResolve_last hl hr hi hp
    have hfinish : ∀ {t : Fin S.size} (hpath : StatePath S t vs'),
        e ∉ vs' → (e :: vs').Nodup ∧ ∀ x ∈ e :: vs', x ∈ A := by
      intro t hpath henot
      obtain ⟨hnd, hsub⟩ := hreg t vs' hpath
      refine ⟨List.nodup_cons.2 ⟨henot, hnd⟩, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact he
      · exact hsub x hx'
    rcases hch with hpath | hpath
    · exact hfinish hpath (hlnot vs' hpath)
    · exact hfinish hpath (hrnot vs' hpath)

private theorem RegDAGState.snocResolve_widthLe {φ : CNF E} {S : RegDAGState φ} {e : E}
    {l r : Fin S.size} (hl : (e, true) ∈ dagClause S.step l)
    (hr : (e, false) ∈ dagClause S.step r) {w : ℕ} (hw : S.WidthLe w)
    (hresw : ((dagClause S.step l).resolvent (dagClause S.step r) e).width ≤ w) :
    (S.snocResolve e l r hl hr).WidthLe w := by
  intro i
  by_cases hi : i.val < S.size
  · dsimp only [RegDAGState.snocResolve]
    rw [dagClause_snocDAGStep_lt _ _ i hi]
    exact hw ⟨i.val, hi⟩
  · have hs : (S.snocResolve e l r hl hr).step i =
        .resolve e ⟨l.val, by omega⟩ ⟨r.val, by omega⟩ := by
      simp [RegDAGState.snocResolve, snocDAGStep, hi]
    rw [dagClause_resolve _ hs]
    dsimp only [RegDAGState.snocResolve]
    rw [dagClause_snocDAGStep_lt S.step _ _ l.isLt, dagClause_snocDAGStep_lt S.step _ _ r.isLt]
    exact hresw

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
  dsimp only [appendStep]
  rw [dite_eq_right hi, h0]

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
  dsimp only [appendStep]
  rw [dite_eq_right hi, h0]

private theorem dagClause_appendStep_right {m₁ m₂ : ℕ} (s₁ : (i : Fin m₁) → DAGStep E i.val)
    (s₂ : (j : Fin m₂) → DAGStep E j.val) (i : Fin (m₁ + m₂)) :
    ∀ hi : ¬ (i.val < m₁),
      dagClause (appendStep s₁ s₂) i =
        dagClause s₂ ⟨i.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.not_lt.1 hi) i.isLt⟩ := by
  induction i using Fin.strong_induction_on with
  | _ i ih =>
    intro hi
    cases h0 : s₂ ⟨i.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.not_lt.1 hi) i.isLt⟩ with
    | mem c =>
      have hs := appendStep_right_mem s₁ s₂ hi h0
      rw [dagClause_mem _ hs, dagClause_mem s₂ h0]
    | resolve v l r =>
      have hs := appendStep_right_resolve s₁ s₂ hi h0
      rw [dagClause_resolve _ hs, dagClause_resolve s₂ h0]
      have hl_lt : m₁ + l.val < i.val :=
        Nat.lt_of_lt_of_eq (Nat.add_lt_add_left l.isLt m₁) (Nat.add_sub_of_le (Nat.not_lt.1 hi))
      have hr_lt : m₁ + r.val < i.val :=
        Nat.lt_of_lt_of_eq (Nat.add_lt_add_left r.isLt m₁) (Nat.add_sub_of_le (Nat.not_lt.1 hi))
      have ihl := ih ⟨m₁ + l.val, Nat.lt_trans hl_lt i.isLt⟩ hl_lt
        (Nat.not_lt.2 (Nat.le_add_right m₁ l.val))
      have ihr := ih ⟨m₁ + r.val, Nat.lt_trans hr_lt i.isLt⟩ hr_lt
        (Nat.not_lt.2 (Nat.le_add_right m₁ r.val))
      have hfl : (⟨m₁ + l.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_add_right m₁ l.val)
          (Nat.lt_trans hl_lt i.isLt)⟩ : Fin m₂) =
          ⟨l.val, Nat.lt_trans l.isLt (Nat.sub_lt_left_of_lt_add (Nat.not_lt.1 hi) i.isLt)⟩ :=
        Fin.ext (Nat.add_sub_cancel_left m₁ l.val)
      have hfr : (⟨m₁ + r.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_add_right m₁ r.val)
          (Nat.lt_trans hr_lt i.isLt)⟩ : Fin m₂) =
          ⟨r.val, Nat.lt_trans r.isLt (Nat.sub_lt_left_of_lt_add (Nat.not_lt.1 hi) i.isLt)⟩ :=
        Fin.ext (Nat.add_sub_cancel_left m₁ r.val)
      rw [hfl] at ihl
      rw [hfr] at ihr
      exact congrArg₂ (fun x y => x.resolvent y v) ihl ihr

/-- Derived clause at shifted right index `m₁ + j` in `appendStep s₁ s₂`
matches `dagClause s₂ j`. -/
theorem dagClause_appendStep_right_add {m₁ m₂ : ℕ} (s₁ : (i : Fin m₁) → DAGStep E i.val)
    (s₂ : (j : Fin m₂) → DAGStep E j.val) (j : Fin m₂) :
    dagClause (appendStep s₁ s₂) ⟨m₁ + j.val, Nat.add_lt_add_left j.isLt m₁⟩ =
      dagClause s₂ j := by
  rw [dagClause_appendStep_right s₁ s₂ ⟨m₁ + j.val, Nat.add_lt_add_left j.isLt m₁⟩
    (Nat.not_lt.2 (Nat.le_add_right m₁ j.val))]
  congr 1
  exact Fin.ext (Nat.add_sub_cancel_left m₁ j.val)

/-- Disjoint concatenation of two `RegDAGState`s (shifting indices of `S₂` by `S₁.size`). -/
@[expose] def RegDAGState.append {φ : CNF E} (S₁ S₂ : RegDAGState φ) : RegDAGState φ where
  size := S₁.size + S₂.size
  step := appendStep S₁.step S₂.step
  valid i := by
    by_cases hi : i.val < S₁.size
    · refine dagStepValid_of_step_eq_lt le_rfl (Nat.le_add_right S₁.size S₂.size)
        (fun _ hk => ?_) hi (S₁.valid ⟨i.val, hi⟩)
      dsimp only [appendStep]
      rw [dite_eq_left hk]
    · let j : Fin S₂.size := ⟨i.val - S₁.size, Nat.sub_lt_left_of_lt_add (Nat.not_lt.1 hi) i.isLt⟩
      have hv := S₂.valid j
      cases h0 : S₂.step j with
      | mem c =>
        have hs := appendStep_right_mem S₁.step S₂.step hi h0
        simpa [DAGStepValid, hs, h0] using hv
      | resolve v l r =>
        have hs := appendStep_right_resolve S₁.step S₂.step hi h0
        simp only [DAGStepValid, hs]
        simp only [DAGStepValid, h0] at hv
        rw [dagClause_appendStep_right_add S₁.step S₂.step ⟨l.val, Nat.lt_trans l.isLt j.isLt⟩,
          dagClause_appendStep_right_add S₁.step S₂.step ⟨r.val, Nat.lt_trans r.isLt j.isLt⟩]
        exact hv

private theorem statePath_append_right_spec {φ : CNF E} {S₁ S₂ : RegDAGState φ}
    {k : Fin (S₁.append S₂).size} (hk : ¬ (k.val < S₁.size)) :
    let hk2 : k.val - S₁.size < S₂.size :=
      Nat.sub_lt_left_of_lt_add (Nat.not_lt.1 hk) k.isLt
    (∃ c, (S₁.append S₂).step k = .mem c ∧ S₂.step ⟨k.val - S₁.size, hk2⟩ = .mem c) ∨
    (∃ (v : E) (l' r' : Fin (k.val - S₁.size)),
      (S₁.append S₂).step k = .resolve v
        ⟨S₁.size + l'.val, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left l'.isLt S₁.size)
          (Nat.add_sub_of_le (Nat.not_lt.1 hk))⟩
        ⟨S₁.size + r'.val, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left r'.isLt S₁.size)
          (Nat.add_sub_of_le (Nat.not_lt.1 hk))⟩ ∧
      S₂.step ⟨k.val - S₁.size, hk2⟩ = .resolve v l' r') := by
  intro hk2
  cases h0 : S₂.step ⟨k.val - S₁.size, hk2⟩ with
  | mem c => exact Or.inl ⟨c, appendStep_right_mem S₁.step S₂.step hk h0, rfl⟩
  | resolve v l' r' => exact Or.inr ⟨v, l', r', appendStep_right_resolve S₁.step S₂.step hk h0, rfl⟩

private theorem statePath_append_right {φ : CNF E} {S₁ S₂ : RegDAGState φ} :
    ∀ (i : Fin (S₁.append S₂).size) (vs : List E), StatePath (S₁.append S₂) i vs →
      ∀ hi : ¬ (i.val < S₁.size),
        StatePath S₂ ⟨i.val - S₁.size, Nat.sub_lt_left_of_lt_add (Nat.not_lt.1 hi) i.isLt⟩ vs := by
  have hcast : ∀ {k : Fin (S₁.append S₂).size} (hk : ¬ k.val < S₁.size)
      {c : Fin k.val} {c' : Fin (k.val - S₁.size)} {vs : List E},
      c.val = S₁.size + c'.val →
      (∀ h : ¬ c.val < S₁.size, StatePath S₂ ⟨c.val - S₁.size,
        Nat.sub_lt_left_of_lt_add (Nat.not_lt.1 h) (Nat.lt_trans c.isLt k.isLt)⟩ vs) →
      StatePath S₂ ⟨c'.val, Nat.lt_trans c'.isLt
        (Nat.sub_lt_left_of_lt_add (Nat.not_lt.1 hk) k.isLt)⟩ vs := by
    intro k hk c c' vs hcv ih
    convert ih (by omega) using 1
    exact Fin.ext (Nat.eq_sub_of_add_eq' hcv.symm)
  intro i vs hp
  induction hp with
  | @mem k c hm =>
    intro hk
    rcases statePath_append_right_spec hk with ⟨_, h1, h2⟩ | ⟨_, _, _, h1, _⟩
    · injection h1.symm.trans hm with hcd
      exact .mem (hcd ▸ h2)
    · exact nomatch h1.symm.trans hm
  | @resolve_left k v l r vs hm _ ih =>
    intro hk
    rcases statePath_append_right_spec hk with ⟨_, h1, _⟩ | ⟨w, l', r', h1, h2⟩
    · exact nomatch h1.symm.trans hm
    · injection h1.symm.trans hm with hvw hleq _
      subst hvw
      exact .resolve_left h2 (hcast hk (congrArg Fin.val hleq).symm ih)
  | @resolve_right k v l r vs hm _ ih =>
    intro hk
    rcases statePath_append_right_spec hk with ⟨_, h1, _⟩ | ⟨w, l', r', h1, h2⟩
    · exact nomatch h1.symm.trans hm
    · injection h1.symm.trans hm with hvw _ hreq
      subst hvw
      exact .resolve_right h2 (hcast hk (congrArg Fin.val hreq).symm ih)

/-- Concatenation `S₁.append S₂` is regular in `A₁ ∪ A₂` whenever `S₁`, `S₂` are regular
in `A₁`, `A₂`. -/
theorem RegDAGState.append_regularIn {φ : CNF E} {S₁ S₂ : RegDAGState φ}
    {A₁ A₂ : Finset E} (h₁ : S₁.RegularIn A₁) (h₂ : S₂.RegularIn A₂) :
    (S₁.append S₂).RegularIn (A₁ ∪ A₂) := by
  intro i vs hp
  by_cases hi : i.val < S₁.size
  · obtain ⟨hnd, hsub⟩ := h₁ ⟨i.val, hi⟩ vs
      (statePath_of_step_eq_lt (fun _ hj => dite_eq_left hj) i vs hp hi)
    exact ⟨hnd, fun e he => Finset.mem_union_left _ (hsub e he)⟩
  · have hi2 : i.val - S₁.size < S₂.size :=
      Nat.sub_lt_left_of_lt_add (Nat.not_lt.1 hi) i.isLt
    obtain ⟨hnd, hsub⟩ := h₂ ⟨i.val - S₁.size, hi2⟩ vs (statePath_append_right i vs hp hi)
    exact ⟨hnd, fun e he => Finset.mem_union_right _ (hsub e he)⟩

/-- Concatenation `S₁.append S₂` preserves clause width bound `w`. -/
theorem RegDAGState.append_widthLe {φ : CNF E} {S₁ S₂ : RegDAGState φ}
    {w : ℕ} (h₁ : S₁.WidthLe w) (h₂ : S₂.WidthLe w) : (S₁.append S₂).WidthLe w := by
  intro i
  by_cases hi : i.val < S₁.size
  · dsimp only [RegDAGState.append]
    rw [dagClause_appendStep_left S₁.step S₂.step i hi]
    exact h₁ ⟨i.val, hi⟩
  · dsimp only [RegDAGState.append]
    rw [dagClause_appendStep_right S₁.step S₂.step i hi]
    exact h₂ _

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
  path_eq i vs hp := statePath_of_step_eq_lt (fun _ hj => dite_eq_left hj) _ vs hp i.isLt

private theorem RegDAGState.extends_snocResolve {φ : CNF E} (S : RegDAGState φ) (e : E)
    (l r : Fin S.size) (hl : (e, true) ∈ dagClause S.step l)
    (hr : (e, false) ∈ dagClause S.step r) : S.Extends (S.snocResolve e l r hl hr) where
  size_le := Nat.le_succ _
  clause_eq i := dagClause_snocDAGStep_lt S.step (.resolve e l r) ⟨i.val,
      Nat.lt_succ_of_lt i.isLt⟩ i.isLt
  path_eq i vs hp := statePath_of_step_eq_lt (fun _ hj => dite_eq_left hj) _ vs hp i.isLt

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
    have hxe : x ≠ e := fun h => hx (h ▸ List.mem_cons_self)
    have hxr : x ∉ rest := fun h => hx (List.mem_cons_of_mem e h)
    rw [hβ x hxr, Function.update_of_ne hxe]
  let j' : Fin S₁.size := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hex.size_le⟩
  refine ⟨j', fun l hl => ?_, fun vs hp x hx => hjp vs (hex.path_eq j vs hp) x hx⟩
  rw [hex.clause_eq j] at hl
  rcases hjc l hl with hb | ⟨x, hx, rfl⟩
  · exact Or.inl (Finset.mem_insert_of_mem hb)
  · rcases List.mem_cons.1 hx with hxe | hxr
    · rw [hxe, hβ e he_rest, Function.update_self]
      exact Or.inl (Finset.mem_insert_self _ _)
    · exact Or.inr ⟨x, hxr, rfl⟩

private theorem resolvent_subset_of_mem_insert {c₀ c₁ : Clause E} {e : E}
    {base : Finset (Literal E)}
    (h₀ : ∀ l ∈ c₀, l ∈ insert (e, true) base)
    (h₁ : ∀ l ∈ c₁, l ∈ insert (e, false) base) :
    ∀ l ∈ c₀.resolvent c₁ e, l ∈ base := by
  intro l hl
  rcases Clause.mem_resolvent.1 hl with ⟨hl₀, hne⟩ | ⟨hl₁, hne⟩
  · exact (Finset.mem_insert.1 (h₀ l hl₀)).resolve_left hne
  · exact (Finset.mem_insert.1 (h₁ l hl₁)).resolve_left hne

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
          (∀ vs, StatePath S' i vs → ∀ x ∈ avoid, x ∈ vs → x ∈ ls) := by
  intro ls
  induction ls with
  | nil =>
    intro base _ _ _ _ S α hreg hw hleaf
    obtain ⟨i, hcl, hp⟩ := hleaf α fun _ _ => rfl
    exact ⟨S, i, RegDAGState.Extends.refl S, by simp, hreg, hw,
      fun l hl => (hcl l hl).elim id (fun ⟨_, h, _⟩ => nomatch h),
      fun vs hpath x hx hxv => absurd hxv (hp vs hpath x hx)⟩
  | cons e rest ih =>
    intro base hnd hglob havoid hwb S α hreg hw hleaf
    rw [List.nodup_cons] at hnd
    have he_avoid : e ∈ avoid := havoid e List.mem_cons_self
    have hglob_r : ∀ x ∈ rest, x ∈ glob := fun x hx => hglob x (List.mem_cons_of_mem e hx)
    have havoid_r : ∀ x ∈ rest, x ∈ avoid := fun x hx => havoid x (List.mem_cons_of_mem e hx)
    have hwb_ins : ∀ b : Bool, (insert (e, !b) base).card + rest.length ≤ w := fun b => by
      have := Finset.card_insert_le (e, !b) base
      simp only [List.length_cons] at hwb
      omega
    obtain ⟨S₁, i₀, hex1, hsz1, hreg1, hw1, hcl0, hpath0⟩ :=
      ih (insert (e, true) base) hnd.2 hglob_r havoid_r (hwb_ins false) S
        (Function.update α e false) hreg hw
        (elim_branch_leaf hnd.1 (RegDAGState.Extends.refl S) hleaf false)
    obtain ⟨S₂, i₁, hex2, hsz2, hreg2, hw2, hcl1, hpath1⟩ :=
      ih (insert (e, false) base) hnd.2 hglob_r havoid_r (hwb_ins true) S₁
        (Function.update α e true) hreg1 hw1 (elim_branch_leaf hnd.1 hex1 hleaf true)
    let i₀' : Fin S₂.size := ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt hex2.size_le⟩
    have hcl0' : ∀ l ∈ dagClause S₂.step i₀', l ∈ insert (e, true) base :=
      fun l hl => hcl0 l (hex2.clause_eq i₀ ▸ hl)
    have hpath0' : ∀ vs, StatePath S₂ i₀' vs → ∀ x ∈ avoid, x ∈ vs → x ∈ rest :=
      fun vs hp x hx hxv => hpath0 vs (hex2.path_eq i₀ vs hp) x hx hxv
    have h2pow : 2 ^ (e :: rest).length = 2 ^ rest.length + 2 ^ rest.length := by
      simp only [List.length_cons, Nat.pow_succ, Nat.mul_two]
    by_cases he0 : (e, true) ∈ dagClause S₂.step i₀'
    · by_cases he1 : (e, false) ∈ dagClause S₂.step i₁
      · let S₃ := S₂.snocResolve e i₀' i₁ he0 he1
        let i₃ : Fin S₃.size := ⟨S₂.size, Nat.lt_succ_self _⟩
        have hcl₃ := dagClause_snocResolve_last he0 he1
        have hcl₃_sub : ∀ l ∈ dagClause S₃.step i₃, l ∈ base :=
          fun l hl => resolvent_subset_of_mem_insert hcl0' hcl1 l (hcl₃ ▸ hl)
        have hwidth₃ : (dagClause S₃.step i₃).width ≤ w :=
          (Finset.card_le_card fun l hl => hcl₃_sub l (List.mem_toFinset.1 hl)).trans (by omega)
        have hreg₃ : S₃.RegularIn glob :=
          S₂.snocResolve_regularIn he0 he1 hreg2 (hglob e List.mem_cons_self)
            (fun vs hp hev => hnd.1 (hpath0' vs hp e he_avoid hev))
            (fun vs hp hev => hnd.1 (hpath1 vs hp e he_avoid hev))
        have hw₃ : S₃.WidthLe w := S₂.snocResolve_widthLe he0 he1 hw2 (hcl₃ ▸ hwidth₃)
        refine ⟨S₃, i₃, (hex1.trans hex2).trans (S₂.extends_snocResolve e i₀' i₁ he0 he1),
          show S₂.size + 1 + 1 ≤ S.size + 2 ^ (e :: rest).length from by omega, hreg₃, hw₃,
          hcl₃_sub, fun vs hp x hx hxv => ?_⟩
        obtain ⟨vs', rfl, hch⟩ := statePath_snocResolve_last he0 he1 (Nat.lt_irrefl _) hp
        rcases List.mem_cons.1 hxv with rfl | hxv'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem e (hch.elim (fun h => hpath0' vs' h x hx hxv')
            (fun h => hpath1 vs' h x hx hxv'))
      · refine ⟨S₂, i₁, hex1.trans hex2, by omega, hreg2, hw2, fun l hl => ?_,
          fun vs hp x hx hxv => List.mem_cons_of_mem e (hpath1 vs hp x hx hxv)⟩
        exact (Finset.mem_insert.1 (hcl1 l hl)).resolve_left fun h => he1 (h ▸ hl)
    · refine ⟨S₂, i₀', hex1.trans hex2, by omega, hreg2, hw2, fun l hl => ?_,
        fun vs hp x hx hxv => List.mem_cons_of_mem e (hpath0' vs hp x hx hxv)⟩
      exact (Finset.mem_insert.1 (hcl0' l hl)).resolve_left fun h => he0 (h ▸ hl)

/-- Append a list of axiom clauses from `φ` to `S`. -/
theorem exists_add_axioms {φ : CNF E} (glob : Finset E) (w : ℕ) (S : RegDAGState φ)
    (hreg : S.RegularIn glob) (hw : S.WidthLe w) :
    ∀ (cs : List (Clause E)), (∀ c ∈ cs, c ∈ φ) → (∀ c ∈ cs, c.width ≤ w) →
      ∃ S' : RegDAGState φ, S.Extends S' ∧ S'.size = S.size + cs.length ∧
        S'.RegularIn glob ∧ S'.WidthLe w ∧
        ∀ c ∈ cs, ∃ i : Fin S'.size, dagClause S'.step i = c ∧
          ∀ vs, StatePath S' i vs → vs = [] := by
  intro cs
  induction cs with
  | nil =>
    intro _ _
    exact ⟨S, RegDAGState.Extends.refl S, by simp, hreg, hw, fun _ h => by cases h⟩
  | cons c rest ih =>
    intro hmem hcw
    obtain ⟨S₁, hex1, hsz1, hreg1, hw1, hrest⟩ :=
      ih (fun d hd => hmem d (List.mem_cons_of_mem c hd))
        (fun d hd => hcw d (List.mem_cons_of_mem c hd))
    have hc : c ∈ φ := hmem c List.mem_cons_self
    let S₂ := S₁.snocMem c hc
    refine ⟨S₂, hex1.trans (S₁.extends_snocMem c hc), ?_,
      S₁.snocMem_regularIn hc hreg1, S₁.snocMem_widthLe hc hw1 (hcw c List.mem_cons_self),
      fun d hd => ?_⟩
    · simp only [S₂, RegDAGState.snocMem, List.length_cons]
      omega
    · rcases List.mem_cons.1 hd with rfl | hd'
      · refine ⟨⟨S₁.size, Nat.lt_succ_self _⟩, ?_, fun vs hp => ?_⟩
        · have hs : S₂.step ⟨S₁.size, Nat.lt_succ_self _⟩ = .mem d := by
            simp [S₂, RegDAGState.snocMem, snocDAGStep]
          exact dagClause_mem _ hs
        · have hs : S₂.step ⟨S₁.size, Nat.lt_succ_self _⟩ = .mem d := by
            simp [S₂, RegDAGState.snocMem, snocDAGStep]
          cases hp with
          | mem _ => rfl
          | resolve_left hm _ => exact nomatch hs.symm.trans hm
          | resolve_right hm _ => exact nomatch hs.symm.trans hm
      · obtain ⟨i, hci, hpi⟩ := hrest d hd'
        let i' : Fin S₂.size := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        exact ⟨i', (S₁.extends_snocMem c hc).clause_eq i |>.trans hci,
          fun vs hp => hpi vs ((S₁.extends_snocMem c hc).path_eq i vs hp)⟩

end RegularDAGBuilder

end Cslib.Logic.PL.Tseitin
