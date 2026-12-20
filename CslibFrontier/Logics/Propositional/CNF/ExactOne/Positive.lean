/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.ExactOne.Gadgets
public import CslibFrontier.Logics.Propositional.CNF.ExactOne.ModelCount
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.List.Sigma
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Parsimonious elimination of negative exact-one literals

Every negative literal occurrence receives its own positive proxy. A positive complement gadget
forces the proxy to be the opposite of the original variable, with a unique auxiliary extension.
Each original variable keeps exactly its original occurrence count. A clause of width at most
three yields at most thirteen clauses, and all newly added clauses are positive triples.

The construction is [Hunt, Marathe, Radhakrishnan and Stearns, Theorem 3.8, Figure 3.5]
[HuntMaratheRadhakrishnanStearns1998]. The occurrence indexing and quantitative accounting are
original.

## Main definitions

* `Variable`, `formula`: the occurrence-indexed positive compiler.
* `extend`: its canonical assignment extension.

## Main results

* `positive_formula`: every emitted literal is positive.
* `length_formula_le`: a constant-factor clause bound on bounded-width inputs.
* `oneModelCount_formula`, `assignments_agree_iff`: count preservation and unique extensions.
* `count_inl_formula`, `count_vars_formula_le`: inherited occurrences are preserved exactly,
  and the occurrence-three restriction is preserved globally.
* `nodup_formula`: distinct variables within clauses remain distinct.

## References

* [Hunt, Marathe, Radhakrishnan and Stearns][HuntMaratheRadhakrishnanStearns1998],
  Theorem 3.8, Figure 3.5 and Lemma 3.6.
-/

@[expose] public section

namespace Cslib.Logic.PL.CNF.PositiveExactOne

open ExactOneGadget

variable {V : Type*}

/-- Source variables and five private auxiliary slots for each negative occurrence. -/
abbrev Variable (V : Type*) := Sum V ((ℕ × ℕ) × ℕ)

/-- An auxiliary slot at one clause and literal position. Slot zero is the positive proxy. -/
def auxiliary (i j k : ℕ) : Variable V := .inr ((i, j), k)

/-- Replace a negative literal by its private positive proxy. -/
def positiveLiteral (i j : ℕ) (l : Literal V) : Literal (Variable V) :=
  (if l.2 then .inl l.1 else auxiliary i j 0, true)

/-- The positive complement constraints attached to one negative occurrence. -/
def complementBlock (i j : ℕ) (l : Literal V) : CNF (Variable V) :=
  if l.2 then [] else
    complementClauses (.inl l.1) (auxiliary i j 0) (auxiliary i j 1)
      (auxiliary i j 2) (auxiliary i j 3) (auxiliary i j 4)

/-- One source clause and the positive complement constraints for its negative occurrences. -/
def clauseClauses (i : ℕ) (c : Clause V) : CNF (Variable V) :=
  [c.zipIdx.map fun (l, j) => positiveLiteral i j l] ++
    c.zipIdx.flatMap fun (l, j) => complementBlock i j l

/-- Replace all negative literal occurrences by positive proxies and complement constraints. -/
def formula (φ : CNF V) : CNF (Variable V) :=
  φ.zipIdx.flatMap fun (c, i) => clauseClauses i c

/-- Extend a source assignment: proxies complement the source variable and the remaining
slots have the unique values of the false gadget. Unused slots are immaterial. -/
def extend (φ : CNF V) (σ : V → Bool) : Variable V → Bool
  | .inl v => σ v
  | .inr ((i, j), k) =>
    if k = 0 then
      (((φ[i]?).bind fun c => c[j]?).map fun l => !σ l.1).getD false
    else k == 3

/-- Canonical proxy values at an existing source occurrence. -/
theorem extend_auxiliary_zero (φ : CNF V) (σ : V → Bool) {i j : ℕ}
    {c : Clause V} {l : Literal V} (hc : φ[i]? = some c) (hl : c[j]? = some l) :
    extend φ σ (auxiliary i j 0) = !σ l.1 := by
  simp [extend, auxiliary, hc, hl]

/-- Canonical values of the constant gadget's four slots. -/
theorem extend_auxiliary_constants (φ : CNF V) (σ : V → Bool) (i j : ℕ) :
    extend φ σ (auxiliary i j 1) = false ∧
      extend φ σ (auxiliary i j 2) = false ∧
      extend φ σ (auxiliary i j 3) = true ∧
      extend φ σ (auxiliary i j 4) = false := by
  simp [extend, auxiliary]

/-- A negative occurrence's complement constraints hold under the canonical extension. -/
theorem evalOne_complementBlock_extend (φ : CNF V) (σ : V → Bool) {i j : ℕ}
    {c : Clause V} {l : Literal V} (hc : φ[i]? = some c) (hl : c[j]? = some l) :
    CNF.evalOne (extend φ σ) (complementBlock i j l) = true := by
  rcases l with ⟨v, false | true⟩ <;>
    simp [complementBlock, evalOne_complementClauses_iff, extend, auxiliary, hc, hl]

/-- If every complement block holds, the inherited positive clause has the original
exact-one value under the assignment read from source variables. -/
theorem evalOne_inheritedClause (τ : Variable V → Bool) (i : ℕ) (c : Clause V)
    (hcomp : ∀ a ∈ c.zipIdx, CNF.evalOne τ (complementBlock i a.2 a.1) = true) :
    Clause.evalOne τ (c.zipIdx.map fun (l, j) => positiveLiteral i j l) =
      Clause.evalOne (fun v => τ (.inl v)) c := by
  refine congrArg (· == 1) <| (List.countP_map ..).trans <|
    (List.countP_congr fun ⟨⟨v, b⟩, j⟩ ha => ?_).trans
      ((List.countP_map ..).symm.trans (congrArg _ (List.zipIdx_map_fst 0 c)))
  cases b
  · simpa [positiveLiteral, Literal.eval] using
      (congrArg Bool.not ((evalOne_complementClauses_iff ..).mp (hcomp _ ha)).1).symm
  · simp [positiveLiteral, Literal.eval]

/-- A compiled clause is exactly the source clause together with its complement constraints. -/
theorem evalOne_clauseClauses_iff (τ : Variable V → Bool) (i : ℕ) (c : Clause V) :
    CNF.evalOne τ (clauseClauses i c) = true ↔
      Clause.evalOne (fun v => τ (.inl v)) c = true ∧
        ∀ a ∈ c.zipIdx, CNF.evalOne τ (complementBlock i a.2 a.1) = true := by
  simp only [clauseClauses, CNF.evalOne_append, Bool.and_eq_true,
    CNF.evalOne_cons, CNF.evalOne_nil, Bool.and_true, CNF.evalOne_flatMap_eq_true_iff]
  exact and_congr_left fun hcomp => by rw [evalOne_inheritedClause τ i c hcomp]

/-- A satisfying positive output assignment restricts to a satisfying source assignment. -/
theorem evalOne_of_formula (φ : CNF V) (τ : Variable V → Bool)
    (hτ : CNF.evalOne τ (formula φ) = true) :
    CNF.evalOne (fun v => τ (.inl v)) φ = true :=
  (CNF.evalOne_eq_true_iff ..).mpr fun _ hc => (List.mem_iff_getElem.mp hc).elim fun i hi =>
    hi.2 ▸ ((evalOne_clauseClauses_iff ..).mp <| (CNF.evalOne_flatMap_eq_true_iff ..).mp hτ
      (φ[i]'hi.1, i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi.1))).1

/-- Canonical extension preserves the exact-one value of the whole source formula. -/
theorem evalOne_formula_extend (φ : CNF V) (σ : V → Bool) :
    CNF.evalOne (extend φ σ) (formula φ) = CNF.evalOne σ φ :=
  Bool.eq_iff_iff.mpr ⟨evalOne_of_formula φ _, fun hσ =>
    (CNF.evalOne_flatMap_eq_true_iff ..).mpr fun ⟨c, _⟩ ha => (evalOne_clauseClauses_iff ..).mpr
      ⟨(CNF.evalOne_eq_true_iff ..).mp hσ c (List.fst_mem_of_mem_zipIdx ha),
       fun ⟨_, _⟩ ha' => evalOne_complementBlock_extend φ σ
        (List.mem_zipIdx_iff_getElem?.mp ha) (List.mem_zipIdx_iff_getElem?.mp ha')⟩⟩

/-- The positive output is exact-one satisfiable exactly when the source is. -/
theorem oneSatisfiable_formula_iff (φ : CNF V) :
    (formula φ).OneSatisfiable ↔ φ.OneSatisfiable :=
  ⟨fun ⟨τ, hτ⟩ => ⟨fun v => τ (.inl v), evalOne_of_formula φ τ hτ⟩,
   fun ⟨σ, hσ⟩ => ⟨extend φ σ, (evalOne_formula_extend φ σ).trans hσ⟩⟩

/-- Every negative-occurrence complement block is satisfied by a satisfying output assignment. -/
theorem evalOne_complementBlock_of_formula (φ : CNF V) (τ : Variable V → Bool)
    (hτ : CNF.evalOne τ (formula φ) = true) {i j : ℕ} {c : Clause V} {l : Literal V}
    (hc : φ[i]? = some c) (hl : c[j]? = some l) :
    CNF.evalOne τ (complementBlock i j l) = true :=
  ((evalOne_clauseClauses_iff τ i c).mp ((CNF.evalOne_flatMap_eq_true_iff τ φ.zipIdx
    fun (c, i) => clauseClauses i c).mp hτ (c, i)
    (List.mem_zipIdx_iff_getElem?.mpr hc))).2 (l, j) (List.mem_zipIdx_iff_getElem?.mpr hl)

/-- Every source variable remains present, even when all its occurrences are negative. -/
theorem sourceVariable_mem_formula {φ : CNF V} {v : V} (hv : v ∈ φ.vars) :
    Sum.inl v ∈ (formula φ).vars := by
  obtain ⟨c, hc, b, hl⟩ := CNF.mem_vars.mp hv
  obtain ⟨⟨c, i⟩, hci, rfl⟩ := List.mem_map.mp ((List.zipIdx_map_fst 0 φ).symm ▸ hc)
  obtain ⟨⟨_, j⟩, hlj, rfl⟩ := List.mem_map.mp ((List.zipIdx_map_fst 0 c).symm ▸ hl)
  cases b
  · exact CNF.mem_vars.mpr ⟨_, List.mem_flatMap.mpr
      ⟨_, hci, .tail _ <| List.mem_flatMap.mpr ⟨_, hlj, .head _⟩⟩, true, .head _⟩
  · exact CNF.mem_vars.mpr ⟨_, List.mem_flatMap.mpr ⟨_, hci, .head _⟩, true,
      List.mem_map.mpr ⟨_, hlj, rfl⟩⟩

/-- Satisfying complement blocks with equal source values agree on all of their variables. -/
theorem complementBlock_assignments_agree (σ τ : Variable V → Bool) (i j : ℕ)
    (l : Literal V) (hσ : CNF.evalOne σ (complementBlock i j l) = true)
    (hτ : CNF.evalOne τ (complementBlock i j l) = true)
    (hsource : σ (.inl l.1) = τ (.inl l.1)) :
    ∀ v ∈ (complementBlock i j l).vars, σ v = τ v := by
  rcases l with ⟨a, false | true⟩
  · have hs := (evalOne_complementClauses_iff ..).mp hσ
    have ht := (evalOne_complementClauses_iff ..).mp hτ
    have hy := Bool.not_inj (hs.1.symm.trans (hsource.trans ht.1))
    simp [complementBlock, complementClauses, forceFalseClauses, CNF.vars,
      or_imp, forall_and, hsource, hy, hs.2, ht.2]
  · simp [complementBlock, CNF.vars]

/-- Satisfying output assignments agree exactly when their source restrictions agree. -/
theorem assignments_agree_iff {φ : CNF V} {σ τ : Variable V → Bool}
    (hσ : CNF.evalOne σ (formula φ) = true) (hτ : CNF.evalOne τ (formula φ) = true) :
    (∀ v ∈ (formula φ).vars, σ v = τ v) ↔
      ∀ v ∈ φ.vars, σ (.inl v) = τ (.inl v) := by
  refine ⟨fun h v hv => h (.inl v) (sourceVariable_mem_formula hv), fun h v hv => ?_⟩
  obtain ⟨c, hc, b, hl⟩ := CNF.mem_vars.mp hv
  obtain ⟨⟨a, i⟩, ha, hc⟩ := List.mem_flatMap.mp hc
  have hs {l j} (hlj : (l, j) ∈ a.zipIdx) : σ (.inl l.1) = τ (.inl l.1) :=
    h l.1 (CNF.mem_vars.mpr ⟨a, List.fst_mem_of_mem_zipIdx ha, l.2, List.fst_mem_of_mem_zipIdx hlj⟩)
  have hbl {ρ} (hρ : CNF.evalOne ρ (formula φ) = true) :=
    ((evalOne_clauseClauses_iff ..).mp <| (CNF.evalOne_flatMap_eq_true_iff ..).mp hρ _ ha).2
  rcases List.mem_cons.mp hc with rfl | hc
  · obtain ⟨⟨⟨w, false | true⟩, j⟩, hlj, ⟨rfl, -⟩⟩ := List.mem_map.mp hl
    · exact complementBlock_assignments_agree σ τ i j _ (hbl hσ _ hlj) (hbl hτ _ hlj) (hs hlj) _
        (by simp [complementBlock, complementClauses, forceFalseClauses, CNF.vars])
    · exact hs hlj
  · exact (List.mem_flatMap.mp hc).elim fun ⟨l, j⟩ h' =>
      complementBlock_assignments_agree σ τ i j l (hbl hσ _ h'.1) (hbl hτ _ h'.1) (hs h'.1) v
        (CNF.mem_vars.mpr ⟨c, h'.2, b, hl⟩)

/-- Polarity elimination preserves the number of satisfying assignments on occurring variables. -/
theorem oneModelCount_formula [DecidableEq V] (φ : CNF V) :
    (formula φ).oneModelCount = φ.oneModelCount := by
  classical
  let P (a : φ.vars.toFinset → Bool) : Prop :=
    ∃ σ : V → Bool, φ.evalOne σ = true ∧ (fun v : φ.vars.toFinset => σ v) = a
  exact (CNF.oneModelCount_eq_card_filter (φ := formula φ)
    (fun τ (v : φ.vars.toFinset) => τ (.inl v)) P
    (fun σ τ hσ hτ => by
      simp only [funext_iff, Subtype.forall, List.mem_toFinset, assignments_agree_iff hσ hτ])
    fun a => ⟨fun ⟨σ, hσ, ha⟩ => ⟨extend φ σ, (evalOne_formula_extend φ σ).trans hσ, ha⟩,
      fun ⟨τ, hτ, ha⟩ => ⟨fun v => τ (.inl v), evalOne_of_formula φ τ hτ, ha⟩⟩).trans
    (CNF.oneModelCount_eq_card_filter (φ := φ) (fun σ (v : φ.vars.toFinset) => σ v) P
      (fun _ _ _ _ => by simp [funext_iff, List.mem_toFinset]) fun _ => Iff.rfl).symm

/-- A positive literal introduces no complement clauses. -/
theorem complementBlock_positive (i j : ℕ) (v : V) :
    complementBlock i j (v, true) = [] := rfl

/-- A negative literal introduces four clauses. -/
theorem length_complementBlock_negative (i j : ℕ) (v : V) :
    (complementBlock i j (v, false)).length = 4 := rfl

/-- An individual complement block has at most four clauses. -/
theorem length_complementBlock_le (i j : ℕ) (l : Literal V) :
    (complementBlock i j l).length ≤ 4 := by
  cases hb : l.2 <;> simp [complementBlock, hb, complementClauses, forceFalseClauses]

/-- An individual source clause contributes at most four clauses per literal, plus itself. -/
theorem length_clauseClauses_le (i : ℕ) (c : Clause V) :
    (clauseClauses i c).length ≤ 1 + 4 * c.length := by
  rw [clauseClauses, List.length_append, List.length_singleton, List.length_flatMap]
  simpa [Nat.mul_comm] using
    List.sum_le_sum (l := c.zipIdx) fun a _ => length_complementBlock_le i a.2 a.1

/-- Width at most `k` gives a factor `1 + 4*k` bound on the number of clauses. -/
theorem length_formula_le {k : ℕ} {φ : CNF V} (hw : ∀ c ∈ φ, c.length ≤ k) :
    (formula φ).length ≤ (1 + 4 * k) * φ.length := by
  rw [formula, List.length_flatMap]
  simpa [Nat.mul_comm] using List.sum_le_sum fun a ha => (length_clauseClauses_le a.2 a.1).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hw _ (List.fst_mem_of_mem_zipIdx ha))) _)

/-- All literals in a complement block are positive. -/
theorem positive_complementBlock (i j : ℕ) (l : Literal V) :
    ∀ c ∈ complementBlock i j l, ∀ a ∈ c, a.2 = true := by
  cases hb : l.2 <;> simp [complementBlock, hb, complementClauses, forceFalseClauses]

private theorem mem_formula_cases {φ : CNF V} {c : Clause (Variable V)} (hc : c ∈ formula φ)
    {P : Clause (Variable V) → Prop}
    (h1 : ∀ a ∈ φ, ∀ i, P (a.zipIdx.map fun (l, j) => positiveLiteral i j l))
    (h2 : ∀ i j l, ∀ d ∈ complementBlock i j l, P d) : P c := by
  obtain ⟨⟨a, i⟩, ha, hc⟩ := List.mem_flatMap.mp hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact h1 a (List.fst_mem_of_mem_zipIdx ha) i
  · exact (List.mem_flatMap.mp hc).elim fun ⟨l, j⟩ h => h2 i j l c h.2

/-- Every literal emitted by the compiler is positive. -/
theorem positive_formula (φ : CNF V) :
    ∀ c ∈ formula φ, ∀ l ∈ c, l.2 = true :=
  fun _ hc => mem_formula_cases hc
    (fun _ _ _ _ hl => (List.mem_map.mp hl).elim fun _ h => h.2 ▸ rfl) positive_complementBlock

private theorem width_complementBlock (i j : ℕ) (l : Literal V) :
    ∀ c ∈ complementBlock i j l, c.length = 3 := by
  cases hb : l.2 <;> simp [complementBlock, hb, complementClauses, forceFalseClauses]

/-- The inherited clause retains its width and every complement clause has width three. -/
theorem width_clauseClauses {k : ℕ} (hk : 3 ≤ k) (i : ℕ) (c : Clause V)
    (hc : c.length ≤ k) : ∀ a ∈ clauseClauses i c, a.length ≤ k :=
  fun a ha => (List.mem_cons.mp ha).elim (fun h => h ▸ by simpa using hc) fun ha =>
    (List.mem_flatMap.mp ha).elim fun ⟨l, j⟩ h => (width_complementBlock i j l a h.2).le.trans hk

/-- Exact-three input clauses yield exact-three positive clauses. -/
theorem exactWidth_formula {φ : CNF V} (hw : ∀ c ∈ φ, c.length = 3) :
    ∀ c ∈ formula φ, c.length = 3 :=
  fun _ hc => mem_formula_cases hc (fun a ha _ => by simpa using hw a ha) width_complementBlock

/-- Variable occurrences contributed by one transformed source literal, including its private
complement gadget when needed. -/
def occurrenceVariables (i j : ℕ) (l : Literal V) : List (Variable V) :=
  [(positiveLiteral i j l).1] ++ (complementBlock i j l).vars

/-- Distinct source variables remain distinct in the inherited positive clause. -/
theorem nodup_inheritedClause (i : ℕ) (c : Clause V) (hc : (c.map Prod.fst).Nodup) :
    ((c.zipIdx.map fun (l, j) => positiveLiteral i j l).map Prod.fst).Nodup := by
  rw [← List.zipIdx_map_fst 0 c, List.map_map] at hc
  rw [List.Nodup, List.map_map, List.pairwise_map]
  refine ((List.pairwise_map.mp hc).and (List.pairwise_map.mp (List.nodup_zipIdx_map_snd c))).imp ?_
  rintro ⟨⟨_, _ | _⟩, _⟩ ⟨⟨_, _ | _⟩, _⟩ hab <;> simp_all [positiveLiteral, auxiliary]

/-- Every complement clause has three distinct variables, regardless of its source literal. -/
theorem nodup_complementBlock (i j : ℕ) (l : Literal V) :
    ∀ c ∈ complementBlock i j l, (c.map Prod.fst).Nodup := by
  cases hb : l.2 <;> simp [complementBlock, hb, complementClauses, forceFalseClauses, auxiliary]

/-- Distinct variables in every source clause give distinct variables in every output clause. -/
theorem nodup_formula {φ : CNF V} (hn : ∀ c ∈ φ, (c.map Prod.fst).Nodup) :
    ∀ c ∈ formula φ, (c.map Prod.fst).Nodup :=
  fun _ hc => mem_formula_cases hc (fun a ha i => nodup_inheritedClause i a (hn a ha))
    nodup_complementBlock

/-- Width at most three is preserved. -/
theorem width_formula {φ : CNF V} (hw : ∀ c ∈ φ, c.length ≤ 3) :
    ∀ c ∈ formula φ, c.length ≤ 3 :=
  fun _ hc => mem_formula_cases hc (fun a ha _ => by simpa using hw a ha)
    fun i j l d hd => (width_complementBlock i j l d hd).le

/-- Width-three inputs have at most thirty-nine output literal occurrences per source clause. -/
theorem length_vars_formula_le {φ : CNF V} (hw : ∀ c ∈ φ, c.length ≤ 3) :
    (formula φ).vars.length ≤ 39 * φ.length := by
  have h := CNF.length_vars_le_mul_length (width_formula hw)
  exact h.trans (by simpa [← Nat.mul_assoc] using Nat.mul_le_mul_left 3 (length_formula_le hw))

/-- Clause-block variable counts are the sum of the individual occurrence contributions. -/
theorem count_vars_clauseClauses [DecidableEq V] (i : ℕ) (c : Clause V)
    (v : Variable V) :
    (clauseClauses i c).vars.count v =
      (c.zipIdx.map fun a => (occurrenceVariables i a.2 a.1).count v).sum := by
  simp only [clauseClauses, CNF.vars, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.map_append, List.count_append, occurrenceVariables, List.sum_map_add]
  congr 1
  · rw [← List.flatMap_singleton' (List.map _ _), List.count_flatMap]
    simp [Function.comp_def]
  · simp [List.flatMap_def, List.map_flatten, List.flatten_flatten, List.count_flatten,
      Function.comp_def]

/-- An original variable contributes exactly one occurrence at its original literal position. -/
theorem count_inl_occurrenceVariables [DecidableEq V] (i j : ℕ) (l : Literal V)
    (v : V) : (occurrenceVariables i j l).count (Sum.inl v) = [l.1].count v := by
  cases hb : l.2 <;> simp [occurrenceVariables, positiveLiteral, complementBlock,
    complementClauses, forceFalseClauses, auxiliary, CNF.vars, List.count_cons, hb]

/-- A private occurrence contribution uses only its own clause and literal indices and has
degree at most three at each auxiliary. -/
theorem count_aux_occurrenceVariables [DecidableEq V] (i j a b k : ℕ) (l : Literal V) :
    (occurrenceVariables i j l).count (auxiliary a b k) ≤
      if a = i ∧ b = j then 3 else 0 := by
  rcases l with ⟨v, _ | _⟩
  · simp [occurrenceVariables, positiveLiteral, complementBlock, complementClauses,
      forceFalseClauses, auxiliary, CNF.vars, List.count_cons, beq_iff_eq]
    grind
  · simp [occurrenceVariables, positiveLiteral, complementBlock, auxiliary, CNF.vars]

/-- Original variable occurrence counts are unchanged in each compiled clause block. -/
theorem count_inl_clause [DecidableEq V] (i : ℕ) (c : Clause V) (v : V) :
    (clauseClauses i c).vars.count (Sum.inl v) = (CNF.vars [c]).count v := by
  rw [count_vars_clauseClauses]
  conv_rhs => rw [CNF.vars, List.flatten_singleton, ← List.zipIdx_map_fst 0 c, List.map_map,
    ← List.flatMap_singleton' (c.zipIdx.map (Prod.fst ∘ Prod.fst)), List.count_flatMap]
  simp [count_inl_occurrenceVariables, Function.comp_def]

private theorem sum_map_zipIdx_ite_le {α : Type*} (l : List α) (i k : ℕ) :
    (l.zipIdx.map fun x => if i = x.2 then k else 0).sum ≤ k := by
  rw [show (l.zipIdx.map fun x => if i = x.2 then k else 0) =
      (l.zipIdx.map Prod.snd).map fun b => if i = b then k else 0 by
      simp only [List.map_map, Function.comp_def],
    List.sum_map_eq_nsmul_single i _ fun _ h _ => by simp [Ne.symm h]]
  simpa using Nat.mul_le_mul_right k
    (List.nodup_iff_count_le_one.mp (List.nodup_zipIdx_map_snd l) i)

/-- An auxiliary contributes at most three occurrences in a clause block, and no occurrences
outside its own source clause index. -/
theorem count_aux_clause [DecidableEq V] (i a j k : ℕ) (c : Clause V) :
    (clauseClauses i c).vars.count (auxiliary a j k) ≤ if a = i then 3 else 0 := by
  rw [count_vars_clauseClauses]
  refine (List.sum_le_sum fun l _ => count_aux_occurrenceVariables i l.2 a j k l.1).trans ?_
  by_cases hi : a = i <;> simp [hi, sum_map_zipIdx_ite_le]

/-- Taking variable occurrences commutes with concatenating clause replacements. -/
theorem vars_formula (φ : CNF V) :
    (formula φ).vars = φ.zipIdx.flatMap fun c => (clauseClauses c.2 c.1).vars := by
  simp [formula, CNF.vars, List.flatMap_def, List.map_flatten, List.flatten_flatten,
    List.map_map, Function.comp_def]

/-- Every original variable keeps exactly its original number of literal occurrences. -/
theorem count_inl_formula [DecidableEq V] (φ : CNF V) (v : V) :
    (formula φ).vars.count (Sum.inl v) = φ.vars.count v := by
  rw [vars_formula, List.count_flatMap]
  simp only [Function.comp_def, count_inl_clause]
  conv_rhs => rw [CNF.vars, List.map_flatten, List.count_flatten, ← List.zipIdx_map_fst 0 φ,
    List.map_map, List.map_map]
  simp only [CNF.vars, List.flatten_singleton, Function.comp_def]

/-- Every private auxiliary has at most three occurrences in the whole output. -/
theorem count_aux_formula [DecidableEq V] (φ : CNF V) (i j k : ℕ) :
    (formula φ).vars.count (auxiliary i j k) ≤ 3 := by
  rw [vars_formula, List.count_flatMap]
  exact (List.sum_le_sum fun _ _ => count_aux_clause ..).trans (sum_map_zipIdx_ite_le φ i 3)

/-- The positive compiler preserves the three-occurrence restriction. -/
theorem count_vars_formula_le [DecidableEq V] (φ : CNF V)
    (ho : ∀ v, φ.vars.count v ≤ 3) (v : Variable V) :
    (formula φ).vars.count v ≤ 3 :=
  v.casesOn (fun v => (count_inl_formula φ v).trans_le (ho v)) fun v =>
    count_aux_formula φ v.1.1 v.1.2 v.2

end Cslib.Logic.PL.CNF.PositiveExactOne
