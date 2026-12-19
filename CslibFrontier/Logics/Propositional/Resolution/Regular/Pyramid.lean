/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Logics.Propositional.Resolution.PebblingSpace
public import CslibFrontier.Logics.Propositional.Resolution.Regular.DAG
public import CslibFrontier.Logics.Propositional.Resolution.TreeLike
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Logics.Propositional.Resolution.TreeLikeSpace
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Tree-like versus regular resolution on XOR-pebbling pyramids

Build the regular refutation in topological order, then compare its linear size with
the tree-like lower bound obtained from clause space in `treeLike_ssubset_regular`.
-/

public section

namespace Cslib.Logic.PL

/-! ### 4. `Tree-Like ⊊ Regular` via XOR-pebbling on pyramids -/

section TreeLikeVsRegular

open Cslib.Pebbling
open Cslib.Logic.PL.CNF.PebblingSpace

variable {V : Type*}

private inductive RawStep (V : Type*) : Type _
  | mem (c : Clause V) : RawStep V
  | resolve (v : V) (left right : ℕ) : RawStep V

private def rawClause [DecidableEq V] (st : List (RawStep V)) (i : ℕ) : Clause V :=
  match st[i]? with
  | some (.mem c) => c
  | some (.resolve v l r) =>
      if l < i ∧ r < i then (rawClause st l).resolvent (rawClause st r) v else []
  | none => []
termination_by i

private theorem rawClause_mem [DecidableEq V] {st : List (RawStep V)} {i : ℕ} {c : Clause V}
    (h : st[i]? = some (.mem c)) : rawClause st i = c := by
  rw [rawClause, h]

private theorem rawClause_resolve [DecidableEq V] {st : List (RawStep V)} {i : ℕ}
    {v : V} {l r : ℕ} (h : st[i]? = some (.resolve v l r)) (hl : l < i) (hr : r < i) :
    rawClause st i = (rawClause st l).resolvent (rawClause st r) v := by
  rw [rawClause, h]
  simp only [hl, hr, and_self, ↓reduceIte]

private def RawStepValid [DecidableEq V] (φ : CNF V) (st : List (RawStep V)) (i : ℕ) : Prop :=
  match st[i]? with
  | some (.mem c) => c ∈ φ
  | some (.resolve v l r) =>
      l < i ∧ r < i ∧ (v, true) ∈ rawClause st l ∧ (v, false) ∈ rawClause st r
  | none => True

private def RawValid [DecidableEq V] (φ : CNF V) (st : List (RawStep V)) : Prop :=
  ∀ i < st.length, RawStepValid φ st i

private inductive RawPath (st : List (RawStep V)) : ℕ → List V → Prop
  | mem {i : ℕ} {c : Clause V} : st[i]? = some (.mem c) → RawPath st i []
  | resolve_left {i : ℕ} {v : V} {l r : ℕ} {vs : List V} :
      st[i]? = some (.resolve v l r) → l < i → RawPath st l vs → RawPath st i (v :: vs)
  | resolve_right {i : ℕ} {v : V} {l r : ℕ} {vs : List V} :
      st[i]? = some (.resolve v l r) → r < i → RawPath st r vs → RawPath st i (v :: vs)

private def RawExtends (st st' : List (RawStep V)) : Prop :=
  ∃ post, st' = st ++ post

private theorem rawExtends_refl (st : List (RawStep V)) : RawExtends st st :=
  ⟨[], by simp⟩

private theorem rawExtends_trans {s₁ s₂ s₃ : List (RawStep V)}
    (h₁ : RawExtends s₁ s₂) (h₂ : RawExtends s₂ s₃) : RawExtends s₁ s₃ := by
  rcases h₁ with ⟨p₁, rfl⟩
  rcases h₂ with ⟨p₂, rfl⟩
  exact ⟨p₁ ++ p₂, by simp only [List.append_assoc]⟩

private theorem rawExtends_length {st st' : List (RawStep V)} (h : RawExtends st st') :
    st.length ≤ st'.length := by
  rcases h with ⟨post, rfl⟩
  simp only [List.length_append]
  omega

private theorem rawExtends_getElem? {st st' : List (RawStep V)} (h : RawExtends st st')
    {i : ℕ} (hi : i < st.length) : st'[i]? = st[i]? := by
  rcases h with ⟨post, rfl⟩
  exact List.getElem?_append_left hi

private theorem rawExtends_rawClause [DecidableEq V] {st st' : List (RawStep V)}
    (h : RawExtends st st') {i : ℕ} (hi : i < st.length) :
    rawClause st' i = rawClause st i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hg : st'[i]? = st[i]? := rawExtends_getElem? h hi
    cases hs : st[i]? with
    | none =>
      exfalso
      have := (List.getElem?_eq_none_iff.1 hs)
      omega
    | some step =>
      have hs' : st'[i]? = some step := hg.trans hs
      cases step with
      | mem c => rw [rawClause_mem hs', rawClause_mem hs]
      | resolve v l r =>
        by_cases hlt : l < i ∧ r < i
        · rw [rawClause_resolve hs' hlt.1 hlt.2, rawClause_resolve hs hlt.1 hlt.2]
          rw [ih l hlt.1 (lt_trans hlt.1 hi), ih r hlt.2 (lt_trans hlt.2 hi)]
        · rw [rawClause, hs', rawClause, hs]
          simp only [hlt, ↓reduceIte]

private theorem rawStepValid_of_rawExtends [DecidableEq V] {φ : CNF V}
    {st st' : List (RawStep V)} (hext : RawExtends st st') {i : ℕ} (hi : i < st.length)
    (hv : RawStepValid φ st i) : RawStepValid φ st' i := by
  have hg := rawExtends_getElem? hext hi
  cases hs : st[i]? with
  | none => simp only [RawStepValid, hg.trans hs]
  | some step =>
    have hs' := hg.trans hs
    cases step with
    | mem c => simpa only [RawStepValid, hs, hs'] using hv
    | resolve v l r =>
      simp only [RawStepValid, hs] at hv
      simp only [RawStepValid, hs']
      refine ⟨hv.1, hv.2.1, ?_, ?_⟩
      · rw [rawExtends_rawClause hext (lt_trans hv.1 hi)]; exact hv.2.2.1
      · rw [rawExtends_rawClause hext (lt_trans hv.2.1 hi)]; exact hv.2.2.2

private theorem rawExtends_rawPath_iff {st st' : List (RawStep V)} (hext : RawExtends st st') :
    ∀ {i : ℕ}, i < st.length → ∀ vs, RawPath st' i vs ↔ RawPath st i vs := by
  intro i hi vs
  constructor
  · intro hp
    induction hp with
    | @mem j c hj =>
      rw [rawExtends_getElem? hext hi] at hj
      exact .mem hj
    | @resolve_left j v l r vs' hj hl _ ih =>
      rw [rawExtends_getElem? hext hi] at hj
      exact .resolve_left hj hl (ih (lt_trans hl hi))
    | @resolve_right j v l r vs' hj hr _ ih =>
      rw [rawExtends_getElem? hext hi] at hj
      exact .resolve_right hj hr (ih (lt_trans hr hi))
  · intro hp
    induction hp with
    | @mem j c hj =>
      exact .mem ((rawExtends_getElem? hext hi).trans hj)
    | @resolve_left j v l r vs' hj hl _ ih =>
      exact .resolve_left ((rawExtends_getElem? hext hi).trans hj) hl (ih (lt_trans hl hi))
    | @resolve_right j v l r vs' hj hr _ ih =>
      exact .resolve_right ((rawExtends_getElem? hext hi).trans hj) hr (ih (lt_trans hr hi))

private theorem rawStep_append_at (st : List (RawStep V)) (x : RawStep V) :
    (st ++ [x])[st.length]? = some x := by
  rw [List.getElem?_append_right le_rfl]
  simp only [Nat.sub_self, List.getElem?_cons_zero]

private theorem rawExtends_append_single (st : List (RawStep V)) (x : RawStep V) :
    RawExtends st (st ++ [x]) :=
  ⟨[x], rfl⟩

private theorem rawValid_append_mem [DecidableEq V] {φ : CNF V} {st : List (RawStep V)}
    (hval : RawValid φ st) {c : Clause V} (hc : c ∈ φ) : RawValid φ (st ++ [.mem c]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hilt | rfl
  · exact rawStepValid_of_rawExtends (rawExtends_append_single st (.mem c)) hilt (hval i hilt)
  · simp only [RawStepValid, rawStep_append_at]
    exact hc

private theorem rawValid_append_resolve [DecidableEq V] {φ : CNF V} {st : List (RawStep V)}
    (hval : RawValid φ st) {v : V} {l r : ℕ}
    (hl : l < st.length) (hr : r < st.length)
    (hvl : (v, true) ∈ rawClause st l) (hvr : (v, false) ∈ rawClause st r) :
    RawValid φ (st ++ [.resolve v l r]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  have hext := rawExtends_append_single st (.resolve v l r)
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hilt | rfl
  · exact rawStepValid_of_rawExtends hext hilt (hval i hilt)
  · simp only [RawStepValid, rawStep_append_at]
    refine ⟨hl, hr, ?_, ?_⟩
    · rwa [rawExtends_rawClause hext hl]
    · rwa [rawExtends_rawClause hext hr]

private theorem rawPath_append_mem {st : List (RawStep V)} {c : Clause V} {vs : List V}
    (hp : RawPath (st ++ [.mem c]) st.length vs) : vs = [] := by
  cases hp with
  | mem _ => rfl
  | resolve_left h => rw [rawStep_append_at] at h; cases h
  | resolve_right h => rw [rawStep_append_at] at h; cases h

private theorem rawPath_append_resolve {st : List (RawStep V)} {v : V} {l r : ℕ}
    (hl : l < st.length) (hr : r < st.length) {vs : List V}
    (hp : RawPath (st ++ [.resolve v l r]) st.length vs) :
    ∃ vs', vs = v :: vs' ∧ (RawPath st l vs' ∨ RawPath st r vs') := by
  have hext := rawExtends_append_single st (.resolve v l r)
  cases hp with
  | mem h => rw [rawStep_append_at] at h; cases h
  | resolve_left h _ hsub =>
    rw [rawStep_append_at] at h
    injection h with h1
    injection h1 with hveq hleq _
    subst hveq hleq
    exact ⟨_, rfl, Or.inl ((rawExtends_rawPath_iff hext hl _).1 hsub)⟩
  | resolve_right h _ hsub =>
    rw [rawStep_append_at] at h
    injection h with h1
    injection h1 with hveq _ hreq
    subst hveq hreq
    exact ⟨_, rfl, Or.inr ((rawExtends_rawPath_iff hext hr _).1 hsub)⟩

private def rawToDAGStep {V : Type*} (st : List (RawStep V)) (i : Fin st.length) :
    DAGStep V i.val :=
  match st[i.val]? with
  | some (.mem c) => .mem c
  | some (.resolve v l r) =>
      if hl : l < i.val ∧ r < i.val then .resolve v ⟨l, hl.1⟩ ⟨r, hl.2⟩ else .mem []
  | none => .mem []

private theorem rawToDAGStep_eq_resolve [DecidableEq V] {φ : CNF V} {st : List (RawStep V)}
    (hval : RawValid φ st) {j : Fin st.length} {v : V} {l r : Fin j.val}
    (h : rawToDAGStep st j = .resolve v l r) :
    st[j.val]? = some (.resolve v l.val r.val) := by
  have hvi := hval j.val j.isLt
  cases hs : st[j.val]? with
  | none =>
    have := List.getElem?_eq_none_iff.1 hs
    omega
  | some rs =>
    cases rs with
    | mem c =>
      simp only [rawToDAGStep, hs] at h
      cases h
    | resolve w l' r' =>
      simp only [RawStepValid, hs] at hvi
      simp only [rawToDAGStep, hs, hvi.1, hvi.2.1, and_self, ↓reduceDIte,
        DAGStep.resolve.injEq] at h
      obtain ⟨rfl, hleq, hreq⟩ := h
      rw [← congrArg Fin.val hleq, ← congrArg Fin.val hreq]

private theorem rawToDAGStep_spec [DecidableEq V] {φ : CNF V} {st : List (RawStep V)}
    (hval : RawValid φ st) (i : Fin st.length) :
    (∃ c, st[i.val]? = some (.mem c) ∧ c ∈ φ ∧ rawToDAGStep st i = .mem c) ∨
    (∃ (v : V) (l r : ℕ) (hl : l < i.val) (hr : r < i.val),
      st[i.val]? = some (.resolve v l r) ∧
      (v, true) ∈ rawClause st l ∧ (v, false) ∈ rawClause st r ∧
      rawToDAGStep st i = .resolve v ⟨l, hl⟩ ⟨r, hr⟩) := by
  have hvi := hval i.val i.isLt
  cases hs : st[i.val]? with
  | none =>
    have := List.getElem?_eq_none_iff.1 hs
    omega
  | some rs =>
    cases rs with
    | mem c =>
      exact Or.inl ⟨c, rfl, by simpa only [RawStepValid, hs] using hvi,
        by simp only [rawToDAGStep, hs]⟩
    | resolve v l r =>
      simp only [RawStepValid, hs] at hvi
      exact Or.inr ⟨v, l, r, hvi.1, hvi.2.1, rfl, hvi.2.2.1, hvi.2.2.2,
        by simp only [rawToDAGStep, hs, hvi.1, hvi.2.1, and_self, ↓reduceDIte]⟩

private theorem dagClause_rawToDAGStep [DecidableEq V] {φ : CNF V} {st : List (RawStep V)}
    (hval : RawValid φ st) (i : Fin st.length) :
    dagClause (rawToDAGStep st) i = rawClause st i.val := by
  induction i using Fin.strong_induction_on with
  | _ i ih =>
    rcases rawToDAGStep_spec hval i with ⟨c, hs, _, hst⟩ | ⟨v, l, r, hl, hr, hs, _, _, hst⟩
    · rw [dagClause_mem _ hst, rawClause_mem hs]
    · rw [dagClause_resolve _ hst, rawClause_resolve hs hl hr,
        ih ⟨l, lt_trans hl i.isLt⟩ hl, ih ⟨r, lt_trans hr i.isLt⟩ hr]

private theorem toResolutionDAG_of_raw [DecidableEq V] {φ : CNF V}
    {st : List (RawStep V)} (hval : RawValid φ st) {root : ℕ} (hroot_lt : root < st.length)
    (hroot_nil : rawClause st root = []) (hreg : ∀ vs, RawPath st root vs → vs.Nodup) :
    φ.RegularRefutableInSize st.length := by
  have hvalid : ∀ i : Fin st.length, DAGStepValid φ (rawToDAGStep st) i := by
    intro i
    rcases rawToDAGStep_spec hval i with ⟨c, _, hc, hst⟩ | ⟨v, l, r, hl, hr, _, h1, h2, hst⟩
    · simpa only [DAGStepValid, hst] using hc
    · simp only [DAGStepValid, hst, dagClause_rawToDAGStep hval]
      exact ⟨h1, h2⟩
  let P : CNF.ResolutionDAG φ :=
    { size := st.length
      step := rawToDAGStep st
      valid := hvalid
      root := ⟨root, hroot_lt⟩
      root_eq_nil := by rw [dagClause_rawToDAGStep hval, hroot_nil] }
  have hpath : ∀ (i : Fin P.size) (vs : List V), P.DAGPath i vs → RawPath st i.val vs := by
    intro i vs hp
    induction hp with
    | @mem j c hm =>
      have hj : j.val < st.length := j.isLt
      have hvi := hval j.val hj
      cases hs : st[j.val]? with
      | none =>
        have := List.getElem?_eq_none_iff.1 hs
        omega
      | some rs =>
        cases rs with
        | mem d =>
          have hdc : d = c := by
            have he : rawToDAGStep st j = .mem d := by simp only [rawToDAGStep, hs]
            exact DAGStep.mem.inj (he.symm.trans hm)
          exact .mem (hdc ▸ hs)
        | resolve v l r =>
          simp only [RawStepValid, hs] at hvi
          have he : rawToDAGStep st j = .resolve v ⟨l, hvi.1⟩ ⟨r, hvi.2.1⟩ := by
            simp only [rawToDAGStep, hs, hvi.1, hvi.2.1, and_self, ↓reduceDIte]
          change rawToDAGStep st j = .mem c at hm
          rw [he] at hm
          cases hm
    | @resolve_left j v l r vs' hm _ ih =>
      exact .resolve_left (rawToDAGStep_eq_resolve hval hm) l.isLt ih
    | @resolve_right j v l r vs' hm _ ih =>
      exact .resolve_right (rawToDAGStep_eq_resolve hval hm) r.isLt ih
  exact ⟨P, fun vs hp => hreg vs (hpath P.root vs hp), le_rfl⟩

private def RawNodePred {V : Type*} (st : List (RawStep (V × Bool))) (i : ℕ)
    (P : V → Prop) : Prop :=
  ∀ vs, RawPath st i vs → vs.Nodup ∧ ∀ l ∈ vs, P l.1

private theorem rawNodePred_of_rawExtends {V : Type*} {st st' : List (RawStep (V × Bool))}
    (hext : RawExtends st st') {i : ℕ} (hi : i < st.length) {P : V → Prop}
    (hp : RawNodePred st i P) : RawNodePred st' i P := fun vs h =>
  hp vs ((rawExtends_rawPath_iff hext hi vs).1 h)

private theorem rawNodePred_mono {V : Type*} {st : List (RawStep (V × Bool))} {i : ℕ}
    {P Q : V → Prop} (hp : RawNodePred st i P) (hm : ∀ w, P w → Q w) : RawNodePred st i Q :=
  fun vs h =>
  let ⟨hnd, hall⟩ := hp vs h
  ⟨hnd, fun l hl => hm l.1 (hall l hl)⟩

private theorem rawPath_append_resolve_pred {V : Type*} {st : List (RawStep V)}
    {v : V} {l r : ℕ} (hl : l < st.length) (hr : r < st.length)
    {Pl Pr : V → Prop}
    (hpl : ∀ vs, RawPath st l vs → vs.Nodup ∧ ∀ x ∈ vs, Pl x)
    (hpr : ∀ vs, RawPath st r vs → vs.Nodup ∧ ∀ x ∈ vs, Pr x)
    (hnl : ¬ Pl v) (hnr : ¬ Pr v) :
    ∀ vs, RawPath (st ++ [.resolve v l r]) st.length vs →
      vs.Nodup ∧ ∀ x ∈ vs, x = v ∨ Pl x ∨ Pr x := by
  intro vs hp
  obtain ⟨vs', rfl, hsub⟩ := rawPath_append_resolve hl hr hp
  rcases hsub with h1 | h2
  · obtain ⟨hnd, hall⟩ := hpl vs' h1
    refine ⟨List.nodup_cons.2 ⟨fun h => hnl (hall _ h), hnd⟩, fun x hx => ?_⟩
    exact (List.mem_cons.1 hx).elim Or.inl fun hx' => Or.inr (Or.inl (hall x hx'))
  · obtain ⟨hnd, hall⟩ := hpr vs' h2
    refine ⟨List.nodup_cons.2 ⟨fun h => hnr (hall _ h), hnd⟩, fun x hx => ?_⟩
    exact (List.mem_cons.1 hx).elim Or.inl fun hx' => Or.inr (Or.inr (hall x hx'))

private theorem resolve_xor_half_cl {V : Type*} [DecidableEq V] {st : List (RawStep (V × Bool))}
    {u : V} {tail : Clause (V × Bool)} (hu : ∀ l ∈ tail, l.1.1 ≠ u) (b : Bool)
    {l r : ℕ} (hl : l < st.length) (hr : r < st.length)
    (hcl : ∀ lit, lit ∈ rawClause st l ↔
      if b then lit ∈ xorFalseClause u false else lit ∈ xorTrueClause u false ++ tail)
    (hcr : ∀ lit, lit ∈ rawClause st r ↔
      if b then lit ∈ xorTrueClause u true ++ tail else lit ∈ xorFalseClause u true)
    (lit : Literal (V × Bool)) :
    lit ∈ rawClause (st ++ [.resolve (u, false) l r]) st.length ↔
      lit = ((u, true), b) ∨ lit ∈ tail := by
  have hext := rawExtends_append_single st (.resolve (u, false) l r)
  rw [rawClause_resolve (rawStep_append_at st _) hl hr, rawExtends_rawClause hext hl,
    rawExtends_rawClause hext hr, Clause.mem_resolvent]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, hcl, hcr, xorTrueClause, xorFalseClause,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨fun h => ?_, fun h => Or.inl (h.elim (fun heq => ⟨by simp [heq], by simp [heq]⟩)
      fun htl => ⟨by simp [htl], fun heq => hu lit htl (by rw [heq])⟩)⟩
    rcases h with ⟨(rfl | rfl) | htl, hne⟩ | ⟨rfl | rfl, hne⟩ <;>
      first | exact absurd rfl hne | exact Or.inl rfl | exact Or.inr htl
  · simp only [↓reduceIte, hcl, hcr, xorFalseClause, xorTrueClause,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨fun h => ?_, fun h => Or.inr (h.elim (fun heq => ⟨by simp [heq], by simp [heq]⟩)
      fun htl => ⟨by simp [htl], fun heq => hu lit htl (by rw [heq])⟩)⟩
    rcases h with ⟨rfl | rfl, hne⟩ | ⟨(rfl | rfl) | htl, hne⟩ <;>
      first | exact absurd rfl hne | exact Or.inl rfl | exact Or.inr htl

private theorem resolve_xor_pair_raw {V : Type*} [DecidableEq V] {φ : CNF (V × Bool)}
    {st : List (RawStep (V × Bool))} (hval : RawValid φ st) {u : V}
    {tail : Clause (V × Bool)} (hu : ∀ l ∈ tail, l.1.1 ≠ u)
    {i_f i_t i₀ i₁ : ℕ}
    (hif : i_f < st.length) (hit : i_t < st.length) (hi₀ : i₀ < st.length) (hi₁ : i₁ < st.length)
    (hcf : ∀ l, l ∈ rawClause st i_f ↔ l ∈ xorTrueClause u false ++ tail)
    (hct : ∀ l, l ∈ rawClause st i_t ↔ l ∈ xorTrueClause u true ++ tail)
    (hc₀ : ∀ l, l ∈ rawClause st i₀ ↔ l ∈ xorFalseClause u false)
    (hc₁ : ∀ l, l ∈ rawClause st i₁ ↔ l ∈ xorFalseClause u true)
    {Qf Qt Q₀ Q₁ : V → Prop}
    (hqf : RawNodePred st i_f Qf) (hqt : RawNodePred st i_t Qt)
    (hq₀ : RawNodePred st i₀ Q₀) (hq₁ : RawNodePred st i₁ Q₁)
    (hnf : ¬ Qf u) (hnt : ¬ Qt u) (hn₀ : ¬ Q₀ u) (hn₁ : ¬ Q₁ u) :
    ∃ st' i₃,
      RawExtends st st' ∧
      st'.length = st.length + 3 ∧
      i₃ < st'.length ∧
      RawValid φ st' ∧
      (∀ l, l ∈ rawClause st' i₃ ↔ l ∈ tail) ∧
      RawNodePred st' i₃ (fun w => w = u ∨ Qf w ∨ Qt w ∨ Q₀ w ∨ Q₁ w) := by
  have h1a : ((u, false), true) ∈ rawClause st i_f :=
    (hcf _).2 (by
      simp only [xorTrueClause, Bool.not_false, List.mem_append, List.mem_cons, true_or])
  have h1b : ((u, false), false) ∈ rawClause st i₁ :=
    (hc₁ _).2 (by simp only [xorFalseClause, Bool.not_true, List.mem_cons, true_or])
  have h2a : ((u, false), true) ∈ rawClause st i₀ :=
    (hc₀ _).2 (by simp only [xorFalseClause, Bool.not_false, List.mem_cons, true_or])
  have h2b : ((u, false), false) ∈ rawClause st i_t :=
    (hct _).2 (by simp only [xorTrueClause, Bool.not_true, List.mem_append, List.mem_cons, true_or])
  let st₁ := st ++ [.resolve (u, false) i_f i₁]
  have hext₁ : RawExtends st st₁ := rawExtends_append_single st _
  have hval₁ : RawValid φ st₁ := rawValid_append_resolve hval hif hi₁ h1a h1b
  have hr₁_lt : st.length < st₁.length := by simp [st₁]
  have hr₁_cl : ∀ l, l ∈ rawClause st₁ st.length ↔ l = ((u, true), false) ∨ l ∈ tail :=
    resolve_xor_half_cl hu false hif hi₁ hcf hc₁
  have hr₁_path := rawPath_append_resolve_pred (v := (u, false)) (Pl := fun p => Qf p.1)
    (Pr := fun p => Q₁ p.1) hif hi₁ hqf hq₁ hnf hn₁
  let st₂ := st₁ ++ [.resolve (u, false) i₀ i_t]
  have hext₁₂ : RawExtends st₁ st₂ := rawExtends_append_single st₁ _
  have hext₀₂ : RawExtends st st₂ := rawExtends_trans hext₁ hext₁₂
  have hi₀₁ : i₀ < st₁.length := lt_trans hi₀ hr₁_lt
  have hit₁ : i_t < st₁.length := lt_trans hit hr₁_lt
  have hval₂ : RawValid φ st₂ := rawValid_append_resolve hval₁ hi₀₁ hit₁
    (by rwa [rawExtends_rawClause hext₁ hi₀]) (by rwa [rawExtends_rawClause hext₁ hit])
  have hr₂_lt : st₁.length < st₂.length := by simp [st₂]
  have hr₂_cl : ∀ l, l ∈ rawClause st₂ st₁.length ↔ l = ((u, true), true) ∨ l ∈ tail :=
    resolve_xor_half_cl hu true hi₀₁ hit₁
      (fun l => by rw [rawExtends_rawClause hext₁ hi₀]; exact hc₀ l)
      (fun l => by rw [rawExtends_rawClause hext₁ hit]; exact hct l)
  have hr₂_path := rawPath_append_resolve_pred (v := (u, false)) (Pl := fun p => Q₀ p.1)
    (Pr := fun p => Qt p.1) hi₀₁ hit₁ (rawNodePred_of_rawExtends hext₁ hi₀ hq₀)
    (rawNodePred_of_rawExtends hext₁ hit hqt) hn₀ hnt
  let st₃ := st₂ ++ [.resolve (u, true) st₁.length st.length]
  have hext₂₃ : RawExtends st₂ st₃ := rawExtends_append_single st₂ _
  have hr₁₂ : st.length < st₂.length := lt_trans hr₁_lt hr₂_lt
  have hval₃ : RawValid φ st₃ := rawValid_append_resolve hval₂ hr₂_lt hr₁₂
    ((hr₂_cl _).2 (Or.inl rfl))
    (by rw [rawExtends_rawClause hext₁₂ hr₁_lt]; exact (hr₁_cl _).2 (Or.inl rfl))
  have hr₁_path₂ : ∀ vs, RawPath st₂ st.length vs →
      vs.Nodup ∧ ∀ l ∈ vs, l = (u, false) ∨ Qf l.1 ∨ Q₁ l.1 :=
    fun vs hp => hr₁_path vs ((rawExtends_rawPath_iff hext₁₂ hr₁_lt vs).1 hp)
  have hr₃_path := rawPath_append_resolve_pred (v := (u, true)) hr₂_lt hr₁₂ hr₂_path hr₁_path₂
    (fun h => by
      rcases h with h | h | h
      · cases h
      · exact hn₀ h
      · exact hnt h)
    (fun h => by
      rcases h with h | h | h
      · cases h
      · exact hnf h
      · exact hn₁ h)
  refine ⟨st₃, st₂.length, rawExtends_trans hext₀₂ hext₂₃,
    by simp only [st₃, st₂, st₁, List.length_append, List.length_singleton],
    by simp only [st₃, List.length_append, List.length_singleton]; omega, hval₃, ?_, ?_⟩
  · intro l
    rw [rawClause_resolve (rawStep_append_at st₂ _) hr₂_lt hr₁₂,
      rawExtends_rawClause hext₂₃ hr₂_lt,
      rawExtends_rawClause (rawExtends_trans hext₁₂ hext₂₃) hr₁_lt, Clause.mem_resolvent]
    simp only [hr₂_cl, hr₁_cl]
    constructor
    · rintro (⟨rfl | hl, hne⟩ | ⟨rfl | hl, hne⟩) <;>
        first | exact absurd rfl hne | exact hl
    · intro hl
      exact Or.inl ⟨Or.inr hl, fun h => hu l hl (by rw [h])⟩
  · intro vs hp
    obtain ⟨hnd, hall⟩ := hr₃_path vs hp
    refine ⟨hnd, fun l hl => ?_⟩
    rcases hall l hl with rfl | (rfl | h0 | ht) | (rfl | hf | h1)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
    · exact Or.inr (Or.inr (Or.inl ht))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hf)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))

private def HasXorFalsePair {h : ℕ}
    (st : List (RawStep (PyramidVertex h × Bool))) (v : PyramidVertex h) : Prop :=
  ∃ i₀ i₁, i₀ < st.length ∧ i₁ < st.length ∧
    (∀ l, l ∈ rawClause st i₀ ↔ l ∈ xorFalseClause v false) ∧
    (∀ l, l ∈ rawClause st i₁ ↔ l ∈ xorFalseClause v true) ∧
    RawNodePred st i₀ (fun w => w.level < v.level) ∧
    RawNodePred st i₁ (fun w => w.level < v.level)

private theorem HasXorFalsePair.of_rawExtends {h : ℕ}
    {st st' : List (RawStep (PyramidVertex h × Bool))} {v : PyramidVertex h}
    (hext : RawExtends st st') (hp : HasXorFalsePair st v) : HasXorFalsePair st' v := by
  obtain ⟨i₀, i₁, hi₀, hi₁, hc₀, hc₁, hp₀, hp₁⟩ := hp
  refine ⟨i₀, i₁, lt_of_lt_of_le hi₀ (rawExtends_length hext),
    lt_of_lt_of_le hi₁ (rawExtends_length hext), ?_, ?_,
    rawNodePred_of_rawExtends hext hi₀ hp₀, rawNodePred_of_rawExtends hext hi₁ hp₁⟩
  · intro l
    rw [rawExtends_rawClause hext hi₀]
    exact hc₀ l
  · intro l
    rw [rawExtends_rawClause hext hi₁]
    exact hc₁ l

private theorem peel_xorFan_raw {h : ℕ} (v : PyramidVertex h)
    (us : List (PyramidVertex h)) (tail : Clause (PyramidVertex h × Bool))
    {st : List (RawStep (PyramidVertex h × Bool))}
    (hval : RawValid (xorPebbling (pyramid h) (PyramidVertex.top h)) st)
    (hus_nd : us.Nodup) (hus_adj : ∀ u ∈ us, (pyramid h).Adj u v)
    (htail : ∀ u ∈ us, ∀ l ∈ tail, l.1.1 ≠ u)
    (hfan : ∀ c ∈ xorFan us tail, c ∈ xorPebbling (pyramid h) (PyramidVertex.top h))
    (hdone : ∀ u ∈ us, HasXorFalsePair st u) :
    ∃ st' i_out,
      RawExtends st st' ∧
      st'.length ≤ st.length + (4 * 2 ^ us.length - 3) ∧
      i_out < st'.length ∧
      RawValid (xorPebbling (pyramid h) (PyramidVertex.top h)) st' ∧
      (∀ l, l ∈ rawClause st' i_out ↔ l ∈ tail) ∧
      RawNodePred st' i_out (fun w => w ∈ us ∨ w.level < v.level - 1) := by
  induction us generalizing tail st with
  | nil =>
    let st' := st ++ [.mem tail]
    have hmem : tail ∈ xorPebbling (pyramid h) (PyramidVertex.top h) :=
      hfan tail (by change tail ∈ [tail]; exact List.mem_cons_self)
    refine ⟨st', st.length, rawExtends_append_single st (.mem tail), by simp [st'],
      by simp [st'], rawValid_append_mem hval hmem, ?_, ?_⟩
    · intro l
      rw [rawClause_mem (rawStep_append_at st (.mem tail))]
    · intro vs hp
      rw [rawPath_append_mem hp]
      exact ⟨List.nodup_nil, fun _ hl => by simp at hl⟩
  | cons u us ih =>
    have hnd_us : us.Nodup := (List.nodup_cons.1 hus_nd).2
    have hu_nmem : u ∉ us := (List.nodup_cons.1 hus_nd).1
    have huv_lvl : u.level + 1 = v.level := ((pyramid_adj).1 (hus_adj u List.mem_cons_self)).1.symm
    have htail_b : ∀ b w, w ∈ us → ∀ l ∈ xorTrueClause u b ++ tail, l.1.1 ≠ w := by
      intro b w hw l hl
      rcases List.mem_append.1 hl with hxb | htl
      · have hne : w ≠ u := fun heq => hu_nmem (heq ▸ hw)
        simp only [xorTrueClause, List.mem_cons, List.not_mem_nil, or_false] at hxb
        rcases hxb with rfl | rfl <;> exact hne.symm
      · exact htail w (List.mem_cons_of_mem u hw) l htl
    have hus_adj' : ∀ w ∈ us, (pyramid h).Adj w v := fun w hw =>
      hus_adj w (List.mem_cons_of_mem u hw)
    have hdone_us : ∀ w ∈ us, HasXorFalsePair st w := fun w hw =>
      hdone w (List.mem_cons_of_mem u hw)
    obtain ⟨st₁, i_f, hext₁, hlen₁, hif, hval₁, hcf, hpf⟩ :=
      ih (xorTrueClause u false ++ tail) hval hnd_us hus_adj' (htail_b false)
        (fun c hc => hfan c (List.mem_append_left _ hc)) hdone_us
    obtain ⟨st₂, i_t, hext₁₂, hlen₂, hit, hval₂, hct, hpt⟩ :=
      ih (xorTrueClause u true ++ tail) hval₁ hnd_us hus_adj' (htail_b true)
        (fun c hc => hfan c (List.mem_append_right _ hc))
        (fun w hw => (hdone_us w hw).of_rawExtends hext₁)
    have hext₀₂ : RawExtends st st₂ := rawExtends_trans hext₁ hext₁₂
    obtain ⟨i₀, i₁, hi₀₂, hi₁₂, hc₀₂, hc₁₂, hp₀₂, hp₁₂⟩ :=
      (hdone u List.mem_cons_self).of_rawExtends hext₀₂
    have hif₂ : i_f < st₂.length := lt_of_lt_of_le hif (rawExtends_length hext₁₂)
    have hcf₂ : ∀ l, l ∈ rawClause st₂ i_f ↔ l ∈ xorTrueClause u false ++ tail := fun l => by
      rw [rawExtends_rawClause hext₁₂ hif]
      exact hcf l
    have hu_nQ : ¬ (u ∈ us ∨ u.level < v.level - 1) := fun hmem =>
      hmem.elim hu_nmem fun hlt => by omega
    obtain ⟨st₃, i₃, hext₂₃, hlen₃, hi₃, hval₃, hcl₃, hp₃⟩ :=
      resolve_xor_pair_raw hval₂ (htail u List.mem_cons_self) hif₂ hit hi₀₂ hi₁₂
        hcf₂ hct hc₀₂ hc₁₂ (rawNodePred_of_rawExtends hext₁₂ hif hpf) hpt hp₀₂ hp₁₂
        hu_nQ hu_nQ (Nat.lt_irrefl _) (Nat.lt_irrefl _)
    have hpow : 1 ≤ 2 ^ us.length := Nat.one_le_two_pow
    have hlen_bound : st₃.length ≤ st.length + (4 * 2 ^ (u :: us).length - 3) := by
      simp only [List.length_cons, Nat.pow_succ]
      omega
    refine ⟨st₃, i₃, rawExtends_trans hext₀₂ hext₂₃, hlen_bound, hi₃, hval₃, hcl₃,
      rawNodePred_mono hp₃ fun w hw => ?_⟩
    rcases hw with rfl | (hin | hlt) | (hin | hlt) | hlt | hlt
    · exact Or.inl List.mem_cons_self
    · exact Or.inl (List.mem_cons_of_mem u hin)
    · exact Or.inr hlt
    · exact Or.inl (List.mem_cons_of_mem u hin)
    · exact Or.inr hlt
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)

private theorem build_level_raw {h : ℕ} (k : ℕ)
    {st₀ : List (RawStep (PyramidVertex h × Bool))}
    (hval₀ : RawValid (xorPebbling (pyramid h) (PyramidVertex.top h)) st₀)
    (hdone₀ : ∀ v : PyramidVertex h, v.level < k → HasXorFalsePair st₀ v)
    (xs : List (PyramidVertex h)) (hnd : xs.Nodup) (hlvl : ∀ v ∈ xs, v.level = k) :
    ∃ st : List (RawStep (PyramidVertex h × Bool)),
      RawExtends st₀ st ∧
      RawValid (xorPebbling (pyramid h) (PyramidVertex.top h)) st ∧
      st.length ≤ st₀.length + 26 * xs.length ∧
      (∀ v : PyramidVertex h, v.level < k ∨ v ∈ xs → HasXorFalsePair st v) := by
  induction xs with
  | nil =>
    refine ⟨st₀, rawExtends_refl st₀, hval₀, by simp, fun v hv => ?_⟩
    exact hv.elim (hdone₀ v) (fun hm => absurd hm List.not_mem_nil)
  | cons v xs ih =>
    obtain ⟨st₁, hext₁, hval₁, hlen₁, hdone₁⟩ :=
      ih (List.nodup_cons.1 hnd).2 fun w hw => hlvl w (List.mem_cons_of_mem v hw)
    have hv_lvl : v.level = k := hlvl v List.mem_cons_self
    let usFin : Finset (PyramidVertex h) := Finset.univ.filter fun u => (pyramid h).Adj u v
    let us : List (PyramidVertex h) := usFin.toList
    have hus_nd : us.Nodup := Finset.nodup_toList usFin
    have hus_adj : ∀ u ∈ us, (pyramid h).Adj u v := fun u hu =>
      (Finset.mem_filter.1 (Finset.mem_toList.1 hu)).2
    have hus_len : us.length ≤ 2 := by
      simpa [us, usFin, Finset.length_toList] using pyramid_inDeg_le_two h v
    have hdone_us : ∀ u ∈ us, HasXorFalsePair st₁ u := fun u hu => by
      have hul : u.level + 1 = v.level := ((pyramid_adj).1 (hus_adj u hu)).1.symm
      exact hdone₁ u (Or.inl (by omega))
    have hmem_xp : ∀ b, ∀ c ∈ xorFan us (xorFalseClause v b),
        c ∈ xorPebbling (pyramid h) (PyramidVertex.top h) := fun b _ hc =>
      mem_xorPebbling_of_mem_xorFan (pyramid h) (PyramidVertex.top h) v b hc
    have htail_u : ∀ b, ∀ u ∈ us, ∀ l ∈ xorFalseClause v b, l.1.1 ≠ u := by
      intro b u hu l hl
      have hul : u.level + 1 = v.level := ((pyramid_adj).1 (hus_adj u hu)).1.symm
      simp only [xorFalseClause, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact fun heq => by dsimp only at heq; subst heq; omega
    obtain ⟨st₂, i₀v, hext₁₂, hlen₂, hi₀v, hval₂, hc₀v, hp₀v⟩ :=
      peel_xorFan_raw v us (xorFalseClause v false) hval₁ hus_nd hus_adj (htail_u false)
        (hmem_xp false) hdone_us
    obtain ⟨st₃, i₁v, hext₂₃, hlen₃, hi₁v, hval₃, hc₁v, hp₁v⟩ :=
      peel_xorFan_raw v us (xorFalseClause v true) hval₂ hus_nd hus_adj (htail_u true)
        (hmem_xp true) fun u hu => (hdone_us u hu).of_rawExtends hext₁₂
    have hpow_le : 4 * 2 ^ us.length - 3 ≤ 13 := by
      have : 2 ^ us.length ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hus_len
      omega
    have hlen_st₃ : st₃.length ≤ st₀.length + 26 * (v :: xs).length := by
      simp only [List.length_cons]
      omega
    have hext₁₃ := rawExtends_trans hext₁₂ hext₂₃
    refine ⟨st₃, rawExtends_trans hext₁ hext₁₃, hval₃, hlen_st₃, fun w hw => ?_⟩
    rcases hw with hlt | hwxs
    · exact (hdone₁ w (Or.inl hlt)).of_rawExtends hext₁₃
    · rcases List.mem_cons.1 hwxs with rfl | hw'
      · have hlt_w : ∀ z, (z ∈ us ∨ z.level < w.level - 1) → z.level < w.level := fun z hz =>
          hz.elim (fun hzu => by have := ((pyramid_adj).1 (hus_adj z hzu)).1; omega)
            (fun _ => by omega)
        refine ⟨i₀v, i₁v, lt_of_lt_of_le hi₀v (rawExtends_length hext₂₃), hi₁v,
          fun l => by rw [rawExtends_rawClause hext₂₃ hi₀v]; exact hc₀v l, hc₁v,
          rawNodePred_mono (rawNodePred_of_rawExtends hext₂₃ hi₀v hp₀v) hlt_w,
          rawNodePred_mono hp₁v hlt_w⟩
      · exact (hdone₁ w (Or.inr hw')).of_rawExtends hext₁₃

private theorem build_vertices_raw {h : ℕ} (k : ℕ) :
    ∃ st : List (RawStep (PyramidVertex h × Bool)),
      RawValid (xorPebbling (pyramid h) (PyramidVertex.top h)) st ∧
      st.length ≤ 26 * (Finset.univ.filter fun v : PyramidVertex h => v.level < k).card ∧
      ∀ v : PyramidVertex h, v.level < k → HasXorFalsePair st v := by
  induction k with
  | zero =>
    exact ⟨[], fun _ hi => by simp only [List.length_nil] at hi; omega,
      by simp only [List.length_nil, Nat.zero_le], fun _ hv => by omega⟩
  | succ k ih =>
    obtain ⟨st₀, hval₀, hlen₀, hdone₀⟩ := ih
    let levelVerts : List (PyramidVertex h) :=
      (Finset.univ.filter fun v : PyramidVertex h => v.level = k).toList
    obtain ⟨st', _, hval', hlen', hdone'⟩ := build_level_raw k hval₀ hdone₀ levelVerts
      (Finset.nodup_toList _) fun v hv => (Finset.mem_filter.1 (Finset.mem_toList.1 hv)).2
    have hcard_eq : (Finset.univ.filter fun v : PyramidVertex h => v.level < k + 1).card =
        (Finset.univ.filter fun v : PyramidVertex h => v.level < k).card + levelVerts.length := by
      rw [Finset.length_toList]
      exact Finset.card_filter_eq_add _ (fun _ _ => by omega) (fun _ _ _ => by omega)
    refine ⟨st', hval', by omega, fun v hv => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hlt | heq
    · exact hdone' v (Or.inl hlt)
    · exact hdone' v (Or.inr (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ v, heq⟩)))

/-- **Regular Resolution upper bound on XOR-pebbling pyramids**: for every height `h`,
`xorPebbling (pyramid h) (.top h)` has a **Regular** Resolution refutation of linear size at most
`13 * (h + 1) * (h + 2) + 5` (`= 13 * N + 5`, matching `refutableInSize_xorPebbling_pyramid`). -/
theorem regularRefutableInSize_xorPebbling_pyramid (h : ℕ) :
    (xorPebbling (pyramid h) (PyramidVertex.top h)).RegularRefutableInSize
      (13 * (h + 1) * (h + 2) + 5) := by
  let t := PyramidVertex.top h
  obtain ⟨st₀, hval₀, hlen₀, hdone₀⟩ := build_vertices_raw (h := h) (h + 1)
  have ht_lvl : t.level < h + 1 := by simp [t, PyramidVertex.top]
  obtain ⟨i₀, i₁, hi₀, hi₁, hc₀, hc₁, hp₀, hp₁⟩ := hdone₀ t ht_lvl
  have hs0_mem : xorTrueClause t false ∈ xorPebbling (pyramid h) t :=
    xorTrueClause_mem_xorPebbling (pyramid h) t false
  have hs1_mem : xorTrueClause t true ∈ xorPebbling (pyramid h) t :=
    xorTrueClause_mem_xorPebbling (pyramid h) t true
  let st₁ := st₀ ++ [.mem (xorTrueClause t false)]
  let st₂ := st₁ ++ [.mem (xorTrueClause t true)]
  have hext₀₁ := rawExtends_append_single st₀ (.mem (xorTrueClause t false))
  have hext₁₂ := rawExtends_append_single st₁ (.mem (xorTrueClause t true))
  have hext₀₂ := rawExtends_trans hext₀₁ hext₁₂
  have hval₁ : RawValid (xorPebbling (pyramid h) t) st₁ := rawValid_append_mem hval₀ hs0_mem
  have hval₂ : RawValid (xorPebbling (pyramid h) t) st₂ := rawValid_append_mem hval₁ hs1_mem
  have hif : st₀.length < st₂.length := by simp [st₂, st₁]
  have hit : st₁.length < st₂.length := by simp [st₂]
  have hi₀₂ : i₀ < st₂.length := lt_of_lt_of_le hi₀ (rawExtends_length hext₀₂)
  have hi₁₂ : i₁ < st₂.length := lt_of_lt_of_le hi₁ (rawExtends_length hext₀₂)
  have hcf₂ : ∀ l, l ∈ rawClause st₂ st₀.length ↔ l ∈ xorTrueClause t false ++ [] := fun l => by
    rw [rawExtends_rawClause hext₁₂ (by simp [st₁]), rawClause_mem (rawStep_append_at st₀ _),
      List.append_nil]
  have hct₂ : ∀ l, l ∈ rawClause st₂ st₁.length ↔ l ∈ xorTrueClause t true ++ [] := fun l => by
    rw [rawClause_mem (rawStep_append_at st₁ _), List.append_nil]
  have hc₀₂ : ∀ l, l ∈ rawClause st₂ i₀ ↔ l ∈ xorFalseClause t false := fun l => by
    rw [rawExtends_rawClause hext₀₂ hi₀]; exact hc₀ l
  have hc₁₂ : ∀ l, l ∈ rawClause st₂ i₁ ↔ l ∈ xorFalseClause t true := fun l => by
    rw [rawExtends_rawClause hext₀₂ hi₁]; exact hc₁ l
  have hpf₂ : RawNodePred st₂ st₀.length (fun _ => False) := fun vs hp => by
    have hp' := (rawExtends_rawPath_iff hext₁₂ (by simp [st₁]) vs).1 hp
    rw [rawPath_append_mem hp']
    exact ⟨List.nodup_nil, fun _ hl => by simp at hl⟩
  have hpt₂ : RawNodePred st₂ st₁.length (fun _ => False) := fun vs hp => by
    rw [rawPath_append_mem hp]
    exact ⟨List.nodup_nil, fun _ hl => by simp at hl⟩
  obtain ⟨st₃, i₃, _, hlen₃, hi₃, hval₃, hcl₃, hp₃⟩ :=
    resolve_xor_pair_raw hval₂ (fun _ hl => by simp at hl) hif hit hi₀₂ hi₁₂
      hcf₂ hct₂ hc₀₂ hc₁₂ hpf₂ hpt₂
      (rawNodePred_of_rawExtends hext₀₂ hi₀ hp₀) (rawNodePred_of_rawExtends hext₀₂ hi₁ hp₁)
      not_false not_false (Nat.lt_irrefl _) (Nat.lt_irrefl _)
  have hnil : rawClause st₃ i₃ = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun l hl => by
      simpa only [List.not_mem_nil] using (hcl₃ l).1 hl
  have hdag := toResolutionDAG_of_raw hval₃ hi₃ hnil fun vs hp => (hp₃ vs hp).1
  have hcard : (Finset.univ.filter fun v : PyramidVertex h => v.level < h + 1).card ≤
      (h + 1) * (h + 2) / 2 := by
    have hle : (Finset.univ.filter fun v : PyramidVertex h => v.level < h + 1).card ≤
        Fintype.card (PyramidVertex h) := Finset.card_le_univ _
    simpa only [PyramidVertex.card] using hle
  have hdiv : 26 * ((h + 1) * (h + 2) / 2) ≤ 13 * (h + 1) * (h + 2) := by
    have : 26 * ((h + 1) * (h + 2) / 2) ≤ 13 * ((h + 1) * (h + 2)) := by omega
    rwa [← mul_assoc] at this
  have hst₃_le : st₃.length ≤ 13 * (h + 1) * (h + 2) + 5 := by
    simp only [st₂, st₁, List.length_append, List.length_singleton] at hlen₃
    omega
  exact hdag.mono hst₃_le

/-- **Exponential Tree-Like Resolution lower bound on XOR-pebbling pyramids**: every tree-like
Resolution refutation `d` of `xorPebbling (pyramid h) (.top h)` has size satisfying
`2 ^ ((h - 5) / 4) ≤ d.size + 1`. -/
theorem two_pow_le_size_add_one_xorPebbling_pyramid {h : ℕ}
    (d : (xorPebbling (pyramid h) (PyramidVertex.top h)).Derivation []) :
    2 ^ ((h - 5) / 4) ≤ d.size + 1 := by
  by_cases hh : h < 5
  · have hz : (h - 5) / 4 = 0 := by omega
    rw [hz, pow_zero]
    exact Nat.le_add_left 1 d.size
  · have hne : h ≠ 0 := by omega
    have hnot : ¬ (xorPebbling (pyramid h) (PyramidVertex.top h)).RefutableInSpace
        ((h - 5) / 4) := by
      intro hsp
      have hle := le_clauseSpace_xorPebbling_pyramid hne hsp
      omega
    exact CNF.Derivation.two_pow_le_size_add_one d hnot

/-- **`Tree-Like ⊊ Regular`** (originally [Urquhart1995]): established here via the XOR-pebbling
pyramid family (`xorPebbling (pyramid h) (.top h)`), combining the Ben-Sasson–Nordström / Klawe
linear Regular upper bound and pyramid clause-space lower bound ([Nordstrom2013];
[Nordstrom2015Survey]; [BussNordstrom2021]; [Klawe1985]; `PebblingSpace.lean`) with Esteban–Torán's
tree-size lower bound ([EstebanToran2001]; [Toran2004]; `TreeLikeSpace.lean`), so linear Regular
refutations contrast with superpolynomial (quantitatively `2 ^ ((h - 5) / 4)`) tree-like bounds. -/
theorem treeLike_ssubset_regular :
    (∀ h, (xorPebbling (pyramid h) (PyramidVertex.top h)).RegularRefutableInSize
        (13 * Fintype.card (PyramidVertex h × Bool) + 5)) ∧
    PolynomiallyBounded (fun n => 13 * n + 5) ∧
    ∀ {p : ℕ → ℕ}, PolynomiallyBounded p →
      ∀ᶠ h in Filter.atTop,
        ∀ d : (xorPebbling (pyramid h) (PyramidVertex.top h)).Derivation [],
          p (Fintype.card (PyramidVertex h × Bool)) < d.size := by
  have hcard : ∀ h, Fintype.card (PyramidVertex h × Bool) = (h + 1) * (h + 2) := by
    intro h
    rw [Fintype.card_prod, Fintype.card_bool, PyramidVertex.card]
    rcases Nat.even_or_odd h with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have : (m + m + 1) * (m + m + 2) = 2 * ((m + m + 1) * (m + 1)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by decide)]
      ring
    · have : (2 * m + 1 + 1) * (2 * m + 1 + 2) = 2 * ((m + 1) * (2 * m + 3)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by decide)]
      ring
  refine ⟨fun h => ?_, by fun_prop, ?_⟩
  · rw [hcard h, ← mul_assoc]
    exact regularRefutableInSize_xorPebbling_pyramid h
  · intro p hp
    obtain ⟨c, d, hpb⟩ := polynomiallyBounded_iff_le.1 hp
    have hdom : PolynomiallyBounded fun m => c * ((4 * m + 10) ^ 2 + 1) ^ d + 2 := by fun_prop
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hdom.eventually_lt_two_pow
    refine Filter.eventually_atTop.2 ⟨4 * M + 5, fun h hh tr => ?_⟩
    let m := (h - 5) / 4
    have hm_ge : M ≤ m := by simp only [m]; omega
    have hlt := hM m hm_ge
    have hle_var : (h + 1) * (h + 2) ≤ (4 * m + 10) ^ 2 := by
      have : h + 2 ≤ 4 * m + 10 := by simp only [m]; omega
      calc (h + 1) * (h + 2) ≤ (h + 2) * (h + 2) := Nat.mul_le_mul_right _ (by omega)
        _ = (h + 2) ^ 2 := (sq _).symm
        _ ≤ (4 * m + 10) ^ 2 := Nat.pow_le_pow_left this 2
    have hp_le : p (Fintype.card (PyramidVertex h × Bool)) + 2 ≤ 2 ^ m := by
      rw [hcard h]
      calc p ((h + 1) * (h + 2)) + 2
          ≤ c * ((h + 1) * (h + 2) + 1) ^ d + 2 := Nat.add_le_add_right (hpb _) 2
        _ ≤ c * ((4 * m + 10) ^ 2 + 1) ^ d + 2 := by
            have := Nat.pow_le_pow_left (Nat.add_le_add_right hle_var 1) d
            exact Nat.add_le_add_right (Nat.mul_le_mul_left c this) 2
        _ ≤ 2 ^ m := le_of_lt hlt
    have hlb : 2 ^ m ≤ tr.size + 1 := two_pow_le_size_add_one_xorPebbling_pyramid tr
    omega

end TreeLikeVsRegular

end Cslib.Logic.PL
