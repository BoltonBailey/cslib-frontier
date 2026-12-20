/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.ExactOne.Gadgets
public import CslibFrontier.Logics.Propositional.CNF.ExactOne.ModelCount
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.List.Sigma

/-!
# Parsimonious conversion of ordinary clauses to exact-one clauses

Each clause of width at most three is replaced by the four-clause disjunction gadget of
[Hunt, Marathe, Radhakrishnan and Stearns, Theorem 3.8, Figure 3.4]
[HuntMaratheRadhakrishnanStearns1998]. Missing literals are replaced by distinct, uniquely
forced false variables. Unlike repeating a source literal, this preserves the number of
occurrences of every source variable. Even an empty clause has an exact-three, unsatisfiable
output. Clauses longer than three are truncated; correctness therefore requires the width bound.

## Main definitions

* `FromSAT.clause`: the constant-size replacement of one clause.
* `FromSAT.formula`: replace every clause with separately indexed auxiliaries.
* `FromSAT.assignment`: the canonical extension of a source assignment.

## Main results

* `FromSAT.length_clause_le`, `FromSAT.length_formula_le`: constant-factor clause bounds.

## References

* [Hunt, Marathe, Radhakrishnan and Stearns][HuntMaratheRadhakrishnanStearns1998],
  Theorem 3.8 and Lemma 3.6.
-/

@[expose] public section

namespace Cslib.Logic.PL.CNF.FromSAT

open ExactOneGadget

variable {V : Type*}

/-- Source variables and clause-indexed auxiliary slots. -/
abbrev Variable (V : Type*) := Sum V (ℕ × ℕ)

/-- An auxiliary slot local to one source clause. -/
def aux (i k : ℕ) : Variable V := Sum.inr (i, k)

/-- Embed a signed source literal. -/
def lift (l : Literal V) : Literal (Variable V) := (Sum.inl l.1, l.2)

/-- A positive padding literal, used only when the corresponding source position is absent. -/
def padding (i k : ℕ) : Literal (Variable V) := (aux i k, true)

/-- The uniquely extensible disjunction gadget in local slots three through seven. -/
def core (i : ℕ) (p q r : Literal (Variable V)) : CNF (Variable V) :=
  disjunctionClauses p q r (aux i 3) (aux i 4) (aux i 5) (aux i 6) (aux i 7)

/-- Force padding slot `k` false, using its own three auxiliary slots. -/
def forcePadding (i k : ℕ) : CNF (Variable V) :=
  forceFalseClauses (aux i k) (aux i (8 + 3 * k))
    (aux i (9 + 3 * k)) (aux i (10 + 3 * k))

/-- Replace one clause by exact-three exact-one clauses, retaining each of its first three source
occurrences once. Literals after the third are dropped. -/
def clause (i : ℕ) : Clause V → CNF (Variable V)
  | [] => core i (padding i 0) (padding i 1) (padding i 2) ++
      forcePadding i 0 ++ forcePadding i 1 ++ forcePadding i 2
  | [p] => core i (lift p) (padding i 1) (padding i 2) ++
      forcePadding i 1 ++ forcePadding i 2
  | [p, q] => core i (lift p) (lift q) (padding i 2) ++ forcePadding i 2
  | p :: q :: r :: _ => core i (lift p) (lift q) (lift r)

/-- Replace the source clauses, distinguishing auxiliaries by clause position. -/
def formula (φ : CNF V) : CNF (Variable V) :=
  φ.zipIdx.flatMap fun c => clause c.2 c.1

/-- The source truth value at a clause position; absent positions are false. -/
def sourceValue (σ : V → Bool) (c : Clause V) (k : ℕ) : Bool :=
  (c[k]?).elim false (Literal.eval σ)

/-- Canonical auxiliary values, including all three possible false-padding blocks. -/
def auxiliaryValue (σ : V → Bool) (c : Clause V) (k : ℕ) : Bool :=
  let p := sourceValue σ c 0
  let q := sourceValue σ c 1
  let r := sourceValue σ c 2
  if k = 3 then firstAux p q
  else if k = 4 then secondAux p q
  else if k = 5 then thirdAux p q
  else if k = 6 then fourthAux p q
  else if k = 7 then fifthAux p q r
  else decide (k = 9 ∨ k = 12 ∨ k = 15)

/-- Extend an assignment by the uniquely determined values of all occurring auxiliaries. -/
def assignment (φ : CNF V) (σ : V → Bool) : Variable V → Bool
  | Sum.inl v => σ v
  | Sum.inr (i, k) => auxiliaryValue σ (φ[i]?.getD []) k

attribute [local simp] evalOne_disjunctionClauses_iff_canonical evalOne_forceFalseClauses_iff

/-- A clause contributes at most thirteen clauses. -/
theorem length_clause_le (i : ℕ) (c : Clause V) : (clause i c).length ≤ 13 := by
  rcases c with _ | ⟨p, _ | ⟨q, _ | ⟨r, rest⟩⟩⟩ <;>
    simp [clause, core, disjunctionClauses, forcePadding, forceFalseClauses]

/-- Every output clause has exactly three literal occurrences. -/
theorem width_clause (i : ℕ) (c : Clause V) :
    ∀ d ∈ clause i c, d.length = 3 := by
  rcases c with _ | ⟨p, _ | ⟨q, _ | ⟨r, rest⟩⟩⟩ <;>
    simp [clause, core, disjunctionClauses, forcePadding, forceFalseClauses]

/-- Clause replacement increases the number of clauses by at most a factor of thirteen. -/
theorem length_formula_le (φ : CNF V) : (formula φ).length ≤ 13 * φ.length := by
  rw [formula, List.length_flatMap]
  simpa [Nat.mul_comm] using List.sum_le_sum (l := φ.zipIdx) fun _ _ => length_clause_le _ _

/-- Every output clause is exact-three, including on malformed source inputs. -/
theorem width_formula (φ : CNF V) : ∀ c ∈ formula φ, c.length = 3 :=
  fun _ hc => (List.mem_flatMap.mp hc).elim fun d h => width_clause d.2 d.1 _ h.2

/-- Every satisfying replacement restricts to a satisfying source clause. -/
theorem clause_sound (i : ℕ) (c : Clause V) (hc : c.length ≤ 3)
    (τ : Variable V → Bool) (hτ : (clause i c).evalOne τ = true) :
    c.eval (fun v => τ (Sum.inl v)) = true := by
  rcases c with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | _⟩⟩⟩ <;>
    simp [clause, core, forcePadding, padding, lift, Literal.eval, Clause.eval, Bool.or_assoc]
      at hc hτ ⊢
  all_goals grind

/-- The canonical extension satisfies a local gadget exactly when its source clause holds. -/
theorem clause_complete (φ : CNF V) (σ : V → Bool) (i : ℕ) (c : Clause V)
    (hi : φ[i]? = some c) (hc : c.length ≤ 3) :
    (clause i c).evalOne (assignment φ σ) = c.eval σ := by
  rw [Bool.eq_iff_iff]
  rcases c with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | _⟩⟩⟩ <;>
    simp_all [clause, core, forcePadding, padding, lift, assignment,
      auxiliaryValue, sourceValue, aux, Literal.eval, Clause.eval, Bool.or_assoc]

/-- Restricting an exact-one output assignment recovers an ordinary satisfying assignment. -/
theorem formula_sound (φ : CNF V) (hw : ∀ c ∈ φ, c.length ≤ 3)
    (τ : Variable V → Bool) (hτ : (formula φ).evalOne τ = true) :
    φ.eval (fun v => τ (Sum.inl v)) = true := by
  refine (CNF.eval_eq_true_iff ..).mpr fun c hc => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  exact clause_sound i _ (hw _ hc) τ <| (CNF.evalOne_flatMap_eq_true_iff ..).mp hτ (φ[i], i)
    (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi))

/-- The canonical extension satisfies the output exactly when the source assignment does. -/
theorem evalOne_formula_assignment (φ : CNF V) (σ : V → Bool)
    (hw : ∀ c ∈ φ, c.length ≤ 3) :
    (formula φ).evalOne (assignment φ σ) = φ.eval σ := by
  refine Bool.eq_iff_iff.mpr ⟨formula_sound φ hw _, fun h =>
    (CNF.evalOne_flatMap_eq_true_iff ..).mpr fun ⟨c, i⟩ hi => ?_⟩
  have hc := List.fst_mem_of_mem_zipIdx hi
  exact (clause_complete φ σ i c (List.mem_zipIdx_iff_getElem?.mp hi) (hw c hc)).trans
    ((CNF.eval_eq_true_iff ..).mp h c hc)

/-- Width-three ordinary satisfiability is equivalent to exact-one output satisfiability. -/
theorem oneSatisfiable_formula (φ : CNF V) (hw : ∀ c ∈ φ, c.length ≤ 3) :
    (formula φ).OneSatisfiable ↔ φ.Satisfiable :=
  ⟨fun ⟨τ, hτ⟩ => ⟨_, formula_sound φ hw τ hτ⟩,
   fun ⟨σ, hσ⟩ => ⟨assignment φ σ, (evalOne_formula_assignment φ σ hw).trans hσ⟩⟩

/-- Three literal occurrences per output clause give a constant-factor literal bound. -/
theorem length_vars_formula_le (φ : CNF V) : (formula φ).vars.length ≤ 39 * φ.length := by
  have h := CNF.length_vars_le_mul_length (fun c hc => (width_formula φ c hc).le)
  simpa only [← Nat.mul_assoc] using h.trans (Nat.mul_le_mul_left 3 (length_formula_le φ))

/-- Every inherited variable occurs exactly as often in its clause replacement as in the
source clause. This includes repeated literals with either polarity. -/
theorem count_inl_clause [DecidableEq V] (i : ℕ) (c : Clause V) (hc : c.length ≤ 3) (v : V) :
    (clause i c).vars.count (Sum.inl v) = (CNF.vars [c]).count v := by
  rcases c with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | _⟩⟩⟩ <;>
    simp_all [clause, core, disjunctionClauses, forcePadding, forceFalseClauses, CNF.vars,
      padding, lift, aux, Std.Sat.Literal.negate, List.count_cons]

/-- The replacement uses auxiliaries only in its own clause index. -/
theorem auxiliary_index {i j k : ℕ} {c : Clause V}
    (h : Sum.inr (j, k) ∈ (clause i c).vars) : j = i := by
  rcases c with _ | ⟨p, _ | ⟨q, _ | ⟨r, rest⟩⟩⟩ <;>
    simp [clause, core, disjunctionClauses, forcePadding, forceFalseClauses,
      padding, lift, aux, CNF.vars, Std.Sat.Literal.negate] at h <;> tauto

/-- No local auxiliary exceeds three occurrences. -/
theorem count_aux_clause [DecidableEq V] (i j k : ℕ) (c : Clause V) :
    (clause i c).vars.count (Sum.inr (j, k)) ≤ 3 := by
  rcases eq_or_ne j i with rfl | hji
  · rcases c with _ | ⟨p, _ | ⟨q, _ | ⟨r, _⟩⟩⟩ <;>
      simp only [clause, core, disjunctionClauses, forcePadding, forceFalseClauses,
        padding, lift, aux, CNF.vars, Std.Sat.Literal.negate,
        List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.count_cons, List.count_nil,
        beq_iff_eq, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq, true_and, ↓reduceIte,
        Nat.zero_add, Nat.add_zero]
    all_goals
      rcases lt_or_ge k 17 with hk | hk
      · revert k hk
        decide
      · simp (disch := decide) only [show ∀ m < 17, (m = k) = False from
          fun m hm => eq_false (by omega), ↓reduceIte, Nat.add_zero, Nat.zero_le]
  · simp [List.count_eq_zero.mpr fun hm => hji (auxiliary_index hm)]

/-- Every replacement clause has three distinct variable names, even when source variables
are repeated. -/
theorem nodup_clause (i : ℕ) (c : Clause V) :
    ∀ d ∈ clause i c, (d.map Prod.fst).Nodup := by
  rcases c with _ | ⟨p, _ | ⟨q, _ | ⟨r, rest⟩⟩⟩ <;>
    simp [clause, core, disjunctionClauses, forcePadding, forceFalseClauses,
      padding, lift, aux, Std.Sat.Literal.negate]

/-- Taking variable occurrences commutes with concatenating clause replacements. -/
theorem vars_formula (φ : CNF V) :
    (formula φ).vars = φ.zipIdx.flatMap fun c => (clause c.2 c.1).vars := by
  simp [formula, CNF.vars, List.flatMap_def, List.map_flatten, List.flatten_flatten,
    List.map_map, Function.comp_def]

/-- Source occurrence counts are preserved exactly by the whole replacement. -/
theorem count_inl_formula [DecidableEq V] (φ : CNF V)
    (hw : ∀ c ∈ φ, c.length ≤ 3) (v : V) :
    (formula φ).vars.count (Sum.inl v) = φ.vars.count v := by
  rw [vars_formula, List.count_flatMap, CNF.vars, List.map_flatten, List.count_flatten]
  conv_rhs => rw [← List.zipIdx_map_fst 0 φ, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  simpa [CNF.vars] using count_inl_clause c.2 c.1 (hw _ (List.fst_mem_of_mem_zipIdx hc)) v

/-- Each auxiliary belongs to just one source clause, so the local degree bound is global. -/
theorem count_aux_formula [DecidableEq V] (φ : CNF V) (i k : ℕ) :
    (formula φ).vars.count (Sum.inr (i, k)) ≤ 3 := by
  rw [vars_formula, List.count_flatMap]
  refine (List.sum_le_sum (g := fun c => if c.2 = i then 3 else 0) fun c _ =>
    if hi : c.2 = i then by simpa [hi] using count_aux_clause c.2 i k c.1
    else by simp [hi, List.count_eq_zero.mpr fun hm => hi (auxiliary_index hm).symm]).trans ?_
  rw [show (φ.zipIdx.map fun c => if c.2 = i then 3 else 0) =
      (φ.zipIdx.map Prod.snd).map fun j => if j = i then 3 else 0 by
      simp only [List.map_map, Function.comp_def],
    List.sum_map_eq_nsmul_single i _ fun _ h _ => by simp [h]]
  simpa using Nat.mul_le_mul_right 3
    (List.nodup_iff_count_le_one.mp (List.nodup_zipIdx_map_snd φ) i)

/-- A three-occurrence source produces a three-occurrence exact-one formula. -/
theorem count_vars_formula_le [DecidableEq V] (φ : CNF V)
    (hw : ∀ c ∈ φ, c.length ≤ 3) (ho : ∀ v, φ.vars.count v ≤ 3)
    (v : Variable V) : (formula φ).vars.count v ≤ 3 :=
  v.casesOn (fun v => (count_inl_formula φ hw v).trans_le (ho v)) fun v =>
    count_aux_formula φ v.1 v.2

/-- Exactly the used source variables occur among the inherited output variables. -/
theorem inl_mem_vars_formula (φ : CNF V)
    (hw : ∀ c ∈ φ, c.length ≤ 3) (v : V) :
    Sum.inl v ∈ (formula φ).vars ↔ v ∈ φ.vars := by
  classical
  rw [← List.count_pos_iff, count_inl_formula φ hw, List.count_pos_iff]

/-- Two satisfying local assignments that agree on source variables agree everywhere used
by the replacement. This is the unique-extension property on the actual variable support. -/
theorem clause_agree (i : ℕ) (c : Clause V) (σ τ : Variable V → Bool)
    (hσ : (clause i c).evalOne σ = true) (hτ : (clause i c).evalOne τ = true)
    (hs : ∀ l ∈ c, σ (Sum.inl l.1) = τ (Sum.inl l.1)) :
    ∀ v ∈ (clause i c).vars, σ v = τ v := by
  rcases c with _ | ⟨p, _ | ⟨q, _ | ⟨r, _⟩⟩⟩ <;>
    simp only [clause, core, forcePadding, CNF.evalOne_append, Bool.and_eq_true,
      evalOne_disjunctionClauses_iff_canonical, evalOne_forceFalseClauses_iff,
      padding, lift, Literal.eval] at hσ hτ
  all_goals
    simp [clause, core, disjunctionClauses, forcePadding, forceFalseClauses, padding, lift,
      CNF.vars, Std.Sat.Literal.negate, or_imp, forall_and] at hs ⊢
    grind

/-- Satisfying output assignments are determined exactly by their source restrictions. -/
theorem assignments_agree_iff (φ : CNF V) (hw : ∀ c ∈ φ, c.length ≤ 3)
    (σ τ : Variable V → Bool) (hσ : (formula φ).evalOne σ = true)
    (hτ : (formula φ).evalOne τ = true) :
    (∀ v ∈ φ.vars, σ (Sum.inl v) = τ (Sum.inl v)) ↔
      ∀ v ∈ (formula φ).vars, σ v = τ v := by
  refine ⟨fun hs v hv => ?_, fun hs v hv => hs _ ((inl_mem_vars_formula φ hw v).mpr hv)⟩
  obtain ⟨⟨c, i⟩, hi, hv⟩ := List.mem_flatMap.mp (vars_formula φ ▸ hv)
  exact clause_agree i c σ τ
    ((CNF.evalOne_flatMap_eq_true_iff ..).mp hσ _ hi)
    ((CNF.evalOne_flatMap_eq_true_iff ..).mp hτ _ hi)
    (fun l hl => hs l.1 (CNF.mem_vars.mpr ⟨c, List.fst_mem_of_mem_zipIdx hi, l.2, hl⟩)) v hv

/-- The ordinary and exact-one counts coincide, on occurring variables on both sides. -/
theorem oneModelCount_formula [DecidableEq V] (φ : CNF V)
    (hw : ∀ c ∈ φ, c.length ≤ 3) : (formula φ).oneModelCount = φ.modelCount := by
  rw [CNF.modelCount]
  refine CNF.oneModelCount_eq_card_filter
    (fun (τ : Variable V → Bool) (v : φ.vars.toFinset) => τ (Sum.inl v))
    (fun τ => φ.eval (φ.extendAssignment τ) = true) (fun σ τ hσ hτ => ?_) fun τ => ?_
  · simp only [funext_iff, Subtype.forall, List.mem_toFinset,
      assignments_agree_iff φ hw σ τ hσ hτ]
  · refine ⟨fun hτ => ⟨assignment φ (φ.extendAssignment τ),
        (evalOne_formula_assignment φ _ hw).trans hτ,
        funext fun v => CNF.extendAssignment_of_mem τ (List.mem_toFinset.mp v.property)⟩, ?_⟩
    rintro ⟨σ, hσ, rfl⟩
    exact (CNF.eval_extendAssignment_restrict φ _).trans (formula_sound φ hw σ hσ)

end Cslib.Logic.PL.CNF.FromSAT
