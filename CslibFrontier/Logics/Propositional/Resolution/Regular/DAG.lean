/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.Proof

/-!
# Regular resolution DAGs

A node is an axiom or resolves two strictly earlier nodes. Regularity forbids a repeated
pivot along a path from the root. Forgetting regularity recovers ordinary resolution
without changing the size bound. See `CNF.refutableInSize_iff_exists_resolutionDAG`.
-/

public section

namespace Cslib.Logic.PL

/-! ### 1. Regular Resolution DAGs -/

section RegularDAG

variable {V : Type*} [DecidableEq V]

/-- A single step in a DAG-structured Resolution proof: either an input axiom clause (`mem`) or a
resolution step over `v` referencing two strictly earlier nodes `left, right : Fin m`. -/
inductive DAGStep (V : Type*) (m : ℕ) : Type _
  | mem (c : Clause V) : DAGStep V m
  | resolve (v : V) (left right : Fin m) : DAGStep V m

/-- Clause derived at node `i` of a DAG-structured step array. -/
def dagClause {n : ℕ} (step : (i : Fin n) → DAGStep V i.val) (i : Fin n) : Clause V :=
  match step i with
  | .mem c => c
  | .resolve v l r =>
      (dagClause step ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩).resolvent
        (dagClause step ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩) v
termination_by i.val

@[simp] theorem dagClause_mem {n : ℕ} (step : (i : Fin n) → DAGStep V i.val) {i : Fin n}
    {c : Clause V} (h : step i = .mem c) : dagClause step i = c := by
  rw [dagClause, h]

theorem dagClause_resolve {n : ℕ} (step : (i : Fin n) → DAGStep V i.val) {i : Fin n}
    {v : V} {l r : Fin i.val} (h : step i = .resolve v l r) :
    dagClause step i =
      (dagClause step ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩).resolvent
        (dagClause step ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩) v := by
  rw [dagClause, h]

/-- Local validity predicate at node `i`: input axioms belong to `φ` and resolution steps have the
required positive/negative pivot literals `(v, true)` and `(v, false)`. -/
@[expose] def DAGStepValid (φ : CNF V) {n : ℕ} (step : (i : Fin n) → DAGStep V i.val)
    (i : Fin n) : Prop :=
  match step i with
  | .mem c => c ∈ φ
  | .resolve v l r =>
      (v, true) ∈ dagClause step ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ ∧
      (v, false) ∈ dagClause step ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩

/-- If two DAG step arrays agree on all indices `< m`, they derive the same clause at every index
`< m`. -/
theorem dagClause_eq_of_step_eq_lt {m n₁ n₂ : ℕ}
    {step₁ : (i : Fin n₁) → DAGStep V i.val} {step₂ : (i : Fin n₂) → DAGStep V i.val}
    (hm₁ : m ≤ n₁) (hm₂ : m ≤ n₂)
    (heq : ∀ (i : ℕ) (hi : i < m),
      step₁ ⟨i, Nat.lt_of_lt_of_le hi hm₁⟩ = step₂ ⟨i, Nat.lt_of_lt_of_le hi hm₂⟩)
    (i : ℕ) (hi : i < m) :
    dagClause step₁ ⟨i, Nat.lt_of_lt_of_le hi hm₁⟩ =
      dagClause step₂ ⟨i, Nat.lt_of_lt_of_le hi hm₂⟩ := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hsi := heq i hi
    cases h1 : step₁ ⟨i, Nat.lt_of_lt_of_le hi hm₁⟩ with
    | mem c =>
      rw [dagClause_mem step₁ h1, dagClause_mem step₂ (hsi.symm.trans h1)]
    | resolve v l r =>
      rw [dagClause_resolve step₁ h1, dagClause_resolve step₂ (hsi.symm.trans h1),
        ih l.val l.isLt (Nat.lt_trans l.isLt hi), ih r.val r.isLt (Nat.lt_trans r.isLt hi)]

/-- If two DAG step arrays agree on all indices `< m`, local step validity transfers across them on
all indices `< m`. -/
theorem dagStepValid_of_step_eq_lt {φ : CNF V} {m n₁ n₂ : ℕ}
    {step₁ : (i : Fin n₁) → DAGStep V i.val} {step₂ : (i : Fin n₂) → DAGStep V i.val}
    (hm₁ : m ≤ n₁) (hm₂ : m ≤ n₂)
    (heq : ∀ (i : ℕ) (hi : i < m),
      step₁ ⟨i, Nat.lt_of_lt_of_le hi hm₁⟩ = step₂ ⟨i, Nat.lt_of_lt_of_le hi hm₂⟩)
    {i : ℕ} (hi : i < m)
    (hval : DAGStepValid φ step₁ ⟨i, Nat.lt_of_lt_of_le hi hm₁⟩) :
    DAGStepValid φ step₂ ⟨i, Nat.lt_of_lt_of_le hi hm₂⟩ := by
  have hsi := heq i hi
  cases h1 : step₁ ⟨i, Nat.lt_of_lt_of_le hi hm₁⟩ with
  | mem c =>
    have h2 : step₂ ⟨i, Nat.lt_of_lt_of_le hi hm₂⟩ = .mem c := hsi.symm.trans h1
    simpa only [DAGStepValid, h1, h2] using hval
  | resolve v l r =>
    have h2 : step₂ ⟨i, Nat.lt_of_lt_of_le hi hm₂⟩ = .resolve v l r := hsi.symm.trans h1
    simp only [DAGStepValid, h2]
    simp only [DAGStepValid, h1] at hval
    rwa [← dagClause_eq_of_step_eq_lt hm₁ hm₂ heq l.val (Nat.lt_trans l.isLt hi),
      ← dagClause_eq_of_step_eq_lt hm₁ hm₂ heq r.val (Nat.lt_trans r.isLt hi)]

omit [DecidableEq V] in
/-- Append one step `last` to a topologically-ordered DAG step array `step₀`. -/
@[expose] def snocDAGStep {m : ℕ}
    (step₀ : (i : Fin m) → DAGStep V i.val) (last : DAGStep V m) :
    (i : Fin (m + 1)) → DAGStep V i.val := fun i =>
  if hi : i.val < m then step₀ ⟨i.val, hi⟩
  else
    match last with
    | .mem c => .mem c
    | .resolve v l r => .resolve v ⟨l.val, by omega⟩ ⟨r.val, by omega⟩

/-- Appending a step preserves the derived clause at every earlier index `< m`. -/
theorem dagClause_snocDAGStep_lt {m : ℕ}
    (step₀ : (i : Fin m) → DAGStep V i.val) (last : DAGStep V m)
    (j : Fin (m + 1)) (hj : j.val < m) :
    dagClause (snocDAGStep step₀ last) j = dagClause step₀ ⟨j.val, hj⟩ :=
  (dagClause_eq_of_step_eq_lt le_rfl (Nat.le_succ m)
    (fun k hk => by simp [snocDAGStep, hk]) j.val hj).symm

/-- Appending a step preserves local validity at every earlier index `< m`. -/
theorem dagStepValid_snocDAGStep_lt {φ : CNF V} {m : ℕ}
    (step₀ : (i : Fin m) → DAGStep V i.val) (hval₀ : ∀ i, DAGStepValid φ step₀ i)
    (last : DAGStep V m) (i : Fin (m + 1)) (hi : i.val < m) :
    DAGStepValid φ (snocDAGStep step₀ last) i :=
  dagStepValid_of_step_eq_lt le_rfl (Nat.le_succ m)
    (fun k hk => by simp [snocDAGStep, hk]) hi (hval₀ ⟨i.val, hi⟩)

namespace CNF

/-- An explicit DAG-structured Resolution refutation of `φ` of size `size`. Nodes are
topologically ordered (`0, ..., size - 1`) and `root` derives `[]`. -/
structure ResolutionDAG (φ : CNF V) where
  /-- Number of nodes (axiom leaves and resolution steps) in the DAG. -/
  size : ℕ
  /-- Instruction at each node `i < size`, referencing only nodes `< i`. -/
  step : (i : Fin size) → DAGStep V i.val
  /-- Every node is a valid axiom from `φ` or valid resolution step. -/
  valid : ∀ i : Fin size, DAGStepValid φ step i
  /-- Designated root node deriving the empty clause. -/
  root : Fin size
  /-- The root node derives `[]`. -/
  root_eq_nil : dagClause step root = []

namespace ResolutionDAG

variable {φ : CNF V}

/-- Clause derived at node `i` of `P`. -/
abbrev clause (P : ResolutionDAG φ) (i : Fin P.size) : Clause V :=
  dagClause P.step i

/-- Sequence of variables resolved along a root-to-axiom path starting from node `i`. -/
inductive DAGPath (P : ResolutionDAG φ) : Fin P.size → List V → Prop
  | mem {i : Fin P.size} {c : Clause V} : P.step i = .mem c → DAGPath P i []
  | resolve_left {i : Fin P.size} {v : V} {l r : Fin i.val} {vs : List V} :
      P.step i = .resolve v l r →
      DAGPath P ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ vs →
      DAGPath P i (v :: vs)
  | resolve_right {i : Fin P.size} {v : V} {l r : Fin i.val} {vs : List V} :
      P.step i = .resolve v l r →
      DAGPath P ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ vs →
      DAGPath P i (v :: vs)

/-- A Resolution DAG is **regular** if no path from `root` to an axiom resolves any variable
more than once. -/
@[expose] def IsRegular (P : ResolutionDAG φ) : Prop :=
  ∀ vs, DAGPath P P.root vs → vs.Nodup

/-- If there is a rank `ρ : V → ℕ` strictly decreasing along every resolution edge, then `P` is
regular. -/
theorem isRegular_of_decreasing (P : ResolutionDAG φ) (ρ : V → ℕ)
    (hdec : ∀ (i : Fin P.size) (v : V) (l r : Fin i.val), P.step i = .resolve v l r →
      (∀ w l' r', P.step ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ = .resolve w l' r' → ρ w < ρ v) ∧
      (∀ w l' r', P.step ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ = .resolve w l' r' → ρ w < ρ v)) :
    P.IsRegular := by
  have hchain : ∀ (i : Fin P.size) (vs : List V), DAGPath P i vs →
      (∀ w ∈ vs, ∃ v l r, P.step i = .resolve v l r ∧ ρ w ≤ ρ v) ∧ vs.Nodup := by
    intro i vs hpath
    induction hpath with
    | mem _ => exact ⟨fun _ hw => by simp at hw, List.nodup_nil⟩
    | @resolve_left i v l r vs hstep _ ih =>
      obtain ⟨hbound, hnd⟩ := ih
      have hhead : v ∉ vs := by
        intro hv
        obtain ⟨u, lu, ru, hstep', _⟩ := hbound v hv
        have hlt := (hdec i v l r hstep).1 u lu ru hstep'
        omega
      refine ⟨fun w hw => ⟨v, l, r, hstep, ?_⟩, List.nodup_cons.2 ⟨hhead, hnd⟩⟩
      rcases List.mem_cons.1 hw with rfl | hw'
      · exact le_rfl
      · obtain ⟨u, lu, ru, hstep', hle⟩ := hbound w hw'
        exact hle.trans (le_of_lt ((hdec i v l r hstep).1 u lu ru hstep'))
    | @resolve_right i v l r vs hstep _ ih =>
      obtain ⟨hbound, hnd⟩ := ih
      have hhead : v ∉ vs := by
        intro hv
        obtain ⟨u, lu, ru, hstep', _⟩ := hbound v hv
        have hlt := (hdec i v l r hstep).2 u lu ru hstep'
        omega
      refine ⟨fun w hw => ⟨v, l, r, hstep, ?_⟩, List.nodup_cons.2 ⟨hhead, hnd⟩⟩
      rcases List.mem_cons.1 hw with rfl | hw'
      · exact le_rfl
      · obtain ⟨u, lu, ru, hstep', hle⟩ := hbound w hw'
        exact hle.trans (le_of_lt ((hdec i v l r hstep).2 u lu ru hstep'))
  intro vs hpath
  exact (hchain P.root vs hpath).2

end ResolutionDAG

/-- `φ` has a **regular Resolution refutation** with at most `s` DAG nodes (`P.size ≤ s`). -/
@[expose] def RegularRefutableInSize (φ : CNF V) (s : ℕ) : Prop :=
  ∃ P : ResolutionDAG φ, P.IsRegular ∧ P.size ≤ s

theorem RegularRefutableInSize.mono {φ : CNF V} {s₁ s₂ : ℕ}
    (h : φ.RegularRefutableInSize s₁) (hle : s₁ ≤ s₂) :
    φ.RegularRefutableInSize s₂ :=
  let ⟨P, hreg, hsize⟩ := h
  ⟨P, hreg, hsize.trans hle⟩

end CNF

end RegularDAG

/-! ### 2. Equivalence of `ResolutionDAG` with `CNF.RefutableInSize` (`Regular ⊆ General`) -/

section GeneralEquivalence

variable {V : Type*} [DecidableEq V]

namespace CNF

namespace ResolutionDAG

variable {φ : CNF V}

private def prefixProof (P : ResolutionDAG φ) : (k : ℕ) → k ≤ P.size → List (Clause V)
  | 0, _ => []
  | k + 1, hk => P.clause ⟨k, hk⟩ :: prefixProof P k (Nat.le_of_lt hk)

private theorem prefixProof_spec (P : ResolutionDAG φ) :
    ∀ (k : ℕ) (hk : k ≤ P.size),
      φ.IsProof (prefixProof P k hk) ∧
      (prefixProof P k hk).length = k ∧
      (∀ (j : Fin P.size), j.val < k → P.clause j ∈ prefixProof P k hk) ∧
      (∀ c ∈ prefixProof P k hk, ∃ j : Fin P.size, P.clause j = c)
  | 0, _ => ⟨.nil, rfl, fun _ hj => by omega, fun _ hc => by simp [prefixProof] at hc⟩
  | k + 1, hk => by
    obtain ⟨hproof, hlen, hmem, hsub⟩ := prefixProof_spec P k (Nat.le_of_lt hk)
    let ik : Fin P.size := ⟨k, hk⟩
    have hproof' : φ.IsProof (P.clause ik :: prefixProof P k (Nat.le_of_lt hk)) := by
      have hvalid := P.valid ik
      cases hstep : P.step ik with
      | mem c =>
        simp only [DAGStepValid, hstep] at hvalid
        rw [ResolutionDAG.clause, dagClause_mem P.step hstep]
        exact hproof.mem hvalid
      | resolve v l r =>
        simp only [DAGStepValid, hstep] at hvalid
        rw [ResolutionDAG.clause, dagClause_resolve P.step hstep]
        exact hproof.resolvent v (hmem ⟨l.val, Nat.lt_trans l.isLt hk⟩ l.isLt)
          (hmem ⟨r.val, Nat.lt_trans r.isLt hk⟩ r.isLt) hvalid.1 hvalid.2
    refine ⟨hproof', by simp [prefixProof, hlen], fun j hj => ?_, fun c hc => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjlt | hjeq
      · exact List.mem_cons_of_mem _ (hmem j hjlt)
      · have hij : j = ik := Fin.ext hjeq
        rw [hij]
        exact List.mem_cons_self
    · rcases List.mem_cons.1 hc with rfl | hc'
      · exact ⟨ik, rfl⟩
      · exact hsub c hc'

/-- Every Resolution DAG refutation of `φ` yields a general Resolution refutation (`IsProof`) of
size `P.size`. -/
theorem refutableInSize (P : ResolutionDAG φ) : φ.RefutableInSize P.size := by
  obtain ⟨hproof, hlen, hmem, -⟩ := prefixProof_spec P P.size le_rfl
  refine ⟨prefixProof P P.size le_rfl, hproof, ?_, le_of_eq hlen⟩
  rw [← P.root_eq_nil]
  exact hmem P.root P.root.isLt

/-- Every Resolution DAG refutation of `φ` whose derived clauses all have width at most `w` yields
a width-`w` general Resolution refutation (`RefutableInWidth`). -/
theorem refutableInWidth (P : ResolutionDAG φ) {w : ℕ}
    (hw : ∀ i : Fin P.size, (P.clause i).width ≤ w) : φ.RefutableInWidth w := by
  obtain ⟨hproof, -, hmem, hsub⟩ := prefixProof_spec P P.size le_rfl
  refine ⟨prefixProof P P.size le_rfl, hproof, P.root_eq_nil ▸ hmem P.root P.root.isLt,
    fun c hc => ?_⟩
  obtain ⟨j, rfl⟩ := hsub c hc
  exact hw j

end ResolutionDAG

/-- `Regular ⊆ General`: every regular Resolution refutation of size `s` gives a general
Resolution refutation of size `s`. -/
theorem RegularRefutableInSize.refutableInSize {φ : CNF V} {s : ℕ}
    (h : φ.RegularRefutableInSize s) : φ.RefutableInSize s :=
  let ⟨P, _, hsize⟩ := h
  P.refutableInSize.mono hsize

private theorem snocDAGStep_mem {ls : List (Clause V)}
    (step₀ : (i : Fin ls.length) → DAGStep V i.val)
    (hmem₀ : ∀ d ∈ ls, ∃ i : Fin ls.length, dagClause step₀ i = d)
    (last : DAGStep V ls.length) {c : Clause V}
    (hlast_clause : dagClause (snocDAGStep step₀ last) ⟨ls.length, Nat.lt_succ_self _⟩ = c) :
    ∀ d ∈ c :: ls, ∃ i : Fin (c :: ls).length, dagClause (snocDAGStep step₀ last) i = d := by
  intro d hd
  rcases List.mem_cons.1 hd with rfl | hd'
  · exact ⟨⟨ls.length, Nat.lt_succ_self _⟩, hlast_clause⟩
  · obtain ⟨j, hj⟩ := hmem₀ d hd'
    exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩,
      (dagClause_snocDAGStep_lt step₀ last ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ j.isLt).trans hj⟩

private theorem exists_resolutionDAG_of_isProof {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsProof ls) :
    ∃ (step : (i : Fin ls.length) → DAGStep V i.val),
      (∀ i, DAGStepValid φ step i) ∧
      ∀ c ∈ ls, ∃ i : Fin ls.length, dagClause step i = c := by
  induction h with
  | nil =>
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ hc => by cases hc⟩
  | @mem rest c hrest hc ih =>
    obtain ⟨step₀, hval₀, hmem₀⟩ := ih
    refine ⟨snocDAGStep step₀ (.mem c), fun i => ?_, snocDAGStep_mem step₀ hmem₀ (.mem c) ?_⟩
    · by_cases hi : i.val < rest.length
      · exact dagStepValid_snocDAGStep_lt step₀ hval₀ (.mem c) i hi
      · have hs : snocDAGStep step₀ (.mem c) i = .mem c := by simp [snocDAGStep, hi]
        simpa [DAGStepValid, hs] using hc
    · have hs : snocDAGStep step₀ (.mem c) ⟨rest.length, Nat.lt_succ_self _⟩ = .mem c := by
        simp [snocDAGStep]
      exact dagClause_mem _ hs
  | @resolvent rest c₁ c₂ v hrest hc₁ hc₂ hv₁ hv₂ ih =>
    obtain ⟨step₀, hval₀, hmem₀⟩ := ih
    obtain ⟨i₁, hi₁⟩ := hmem₀ c₁ hc₁
    obtain ⟨i₂, hi₂⟩ := hmem₀ c₂ hc₂
    let last : DAGStep V rest.length := .resolve v ⟨i₁.val, i₁.isLt⟩ ⟨i₂.val, i₂.isLt⟩
    have hlast : dagClause (snocDAGStep step₀ last) ⟨rest.length, Nat.lt_succ_self _⟩ =
        c₁.resolvent c₂ v := by
      have hs : snocDAGStep step₀ last ⟨rest.length, Nat.lt_succ_self _⟩ = last := by
        simp [snocDAGStep, last]
      rw [dagClause_resolve _ hs, dagClause_snocDAGStep_lt step₀ last _ i₁.isLt, hi₁,
        dagClause_snocDAGStep_lt step₀ last _ i₂.isLt, hi₂]
    refine ⟨snocDAGStep step₀ last, fun i => ?_, snocDAGStep_mem step₀ hmem₀ last hlast⟩
    by_cases hi : i.val < rest.length
    · exact dagStepValid_snocDAGStep_lt step₀ hval₀ last i hi
    · have hs : snocDAGStep step₀ last i =
          .resolve v ⟨i₁.val, by omega⟩ ⟨i₂.val, by omega⟩ := by
        simp [snocDAGStep, hi, last]
      simp only [DAGStepValid, hs]
      rw [dagClause_snocDAGStep_lt step₀ last _ i₁.isLt, hi₁,
        dagClause_snocDAGStep_lt step₀ last _ i₂.isLt, hi₂]
      exact ⟨hv₁, hv₂⟩

/-- **General Resolution equivalence**: `φ` is refutable in `CNF.RefutableInSize s` iff it has a
`ResolutionDAG` refutation of size at most `s`. -/
theorem refutableInSize_iff_exists_resolutionDAG (φ : CNF V) (s : ℕ) :
    φ.RefutableInSize s ↔ ∃ P : ResolutionDAG φ, P.size ≤ s := by
  constructor
  · rintro ⟨ls, hproof, hnil, hlen⟩
    obtain ⟨step, hvalid, hmem⟩ := exists_resolutionDAG_of_isProof hproof
    obtain ⟨root, hroot⟩ := hmem [] hnil
    exact ⟨⟨ls.length, step, hvalid, root, hroot⟩, hlen⟩
  · rintro ⟨P, hle⟩
    exact P.refutableInSize.mono hle

end CNF

end GeneralEquivalence

end Cslib.Logic.PL
