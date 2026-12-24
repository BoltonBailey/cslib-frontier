/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
public import CslibFrontier.Logics.Propositional.Resolution.Restrict
import Mathlib.Data.Fintype.Sum

/-!
# General CNF variable restriction and branching model counts

This module develops the semantic, satisfiability, size, occurrence, and model-counting properties
of single-variable restriction (`Cslib.Logic.PL.CNF.restrict` from `Resolution.lean`),
list-ordered partial-assignment restriction (`Cslib.Logic.PL.CNF.restrictList`), and partial-map
restriction (`Cslib.Logic.PL.CNF.restrictBy`).

## Main definitions

* `Cslib.Logic.PL.CNF.restrictModelsEquiv`: explicit bijection between satisfying assignments of
  a restricted formula `φ.restrict v b` over `declared.erase v` and satisfying assignments of `φ`
  over `declared` fixing `v ↦ b`.
* `Cslib.Logic.PL.CNF.modelsSplitEquiv`: disjoint sum splitting declared models of `φ` across
  `φ.restrict v false` and `φ.restrict v true`.
* `Cslib.Logic.PL.CNF.restrictList`: iterated restriction along a list of literals.

## Main results

* `Cslib.Logic.PL.CNF.eval_restrict`: exact evaluation identity
  `(φ.restrict v b).eval σ = φ.eval (Function.update σ v b)`.
* `Cslib.Logic.PL.CNF.satisfiable_restrict_iff`, `Cslib.Logic.PL.CNF.satisfiable_iff_restrict`:
  satisfiability characterization and binary branching split.
* `Cslib.Logic.PL.CNF.modelCountOn_eq_add_restrict`,
  `Cslib.Logic.PL.CNF.modelCount_eq_add_restrict_of_mem_vars`: additive branching laws for both
  declared-universe and occurring-variable model counts.
* `Cslib.Logic.PL.CNF.length_restrict_le`, `Cslib.Logic.PL.CNF.numVars_restrict_lt`,
  `Cslib.Logic.PL.CNF.occurrences_restrict_self`, `Cslib.Logic.PL.CNF.occurrences_restrict_le`:
  formula length, variable count, and literal-occurrence bounds under restriction.
* `Cslib.Logic.PL.CNF.eval_restrictList`, `Cslib.Logic.PL.CNF.satisfiable_restrictBy_iff`,
  `Cslib.Logic.PL.CNF.restrictBy_append`, `Cslib.Logic.PL.CNF.restrictBy_relabel`:
  iterated and partial-map restriction properties.
* `Cslib.Logic.PL.CNF.restrictBy_eq_of_agree_on_boundary`: live partial assignments on the
  same domain agreeing on boundary variables produce identical residual CNFs.
-/

public section

namespace Cslib.Logic.PL

variable {V : Type*} [DecidableEq V]

/-! ### Single-variable clause and formula restriction -/

/-- Filtering `(v, !b)` out of a clause that does not contain `(v, b)` computes evaluation under
`Function.update σ v b`. -/
theorem Clause.eval_filter_ne_neg (σ : V → Bool) {c : Clause V} {v : V} {b : Bool}
    (hc : (v, b) ∉ c) :
    Clause.eval σ (c.filter (· ≠ (v, !b))) = c.eval (Function.update σ v b) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    rcases l with ⟨u, p⟩
    by_cases huv : u = v <;> cases p <;> cases b <;>
      simp_all [Clause.eval_cons, Literal.eval_mk]

namespace CNF

/-- Evaluating a single-variable restriction `φ.restrict v b` at `σ` equals evaluating `φ` at
`Function.update σ v b`. -/
@[simp] theorem eval_restrict (φ : CNF V) (v : V) (b : Bool) (σ : V → Bool) :
    (φ.restrict v b).eval σ = φ.eval (Function.update σ v b) := by
  rw [Bool.eq_iff_iff]
  refine ⟨CNF.eval_update_of_eval_restrict,
    fun h => (CNF.eval_eq_true_iff _ _).mpr fun c' hc' => ?_⟩
  obtain ⟨c, hc, hmem, rfl⟩ := CNF.mem_restrict.mp hc'
  exact (Clause.eval_filter_ne_neg σ hmem).trans ((CNF.eval_eq_true_iff _ _).mp h c hc)

/-- When `σ v = b`, evaluating `φ.restrict v b` at `σ` agrees with evaluating `φ` at `σ`. -/
theorem eval_restrict_of_eq {φ : CNF V} {v : V} {b : Bool} {σ : V → Bool} (hσ : σ v = b) :
    (φ.restrict v b).eval σ = φ.eval σ := by
  rw [eval_restrict, Function.update_eq_self_iff.mpr hσ.symm]

/-- Restricting on a variable that does not occur in `φ` leaves `φ` unchanged. -/
theorem restrict_eq_self_of_notMem_vars {φ : CNF V} {v : V} {b : Bool} (hv : v ∉ φ.vars) :
    φ.restrict v b = φ := by
  have h1 : ∀ c ∈ φ, ∀ p, (v, p) ∉ c := fun c hc p h => hv (mem_vars.mpr ⟨c, hc, p, h⟩)
  rw [CNF.restrict, List.filter_eq_self.mpr fun c hc => decide_eq_true (h1 c hc b)]
  simpa using List.map_congr_left (g := id) fun c hc =>
    List.filter_eq_self.mpr fun l hl =>
      decide_eq_true fun (h : l = (v, !b)) => h1 c hc (!b) (h ▸ hl)

/-- The restricted variable does not occur in `φ.restrict v b`. -/
theorem notMem_vars_restrict (φ : CNF V) (v : V) (b : Bool) :
    v ∉ (φ.restrict v b).vars :=
  fun hv => (mem_vars.mp hv).elim fun _ ⟨hc, _, hp⟩ => fst_ne_of_mem_restrict hc hp rfl

/-- Restricting a variable never increases the number of distinct occurring variables. -/
theorem numVars_restrict_le (φ : CNF V) (v : V) (b : Bool) :
    (φ.restrict v b).numVars ≤ φ.numVars :=
  Finset.card_le_card fun _ hu => Finset.mem_of_mem_erase (vars_restrict_subset hu)

/-- Restricting an occurring variable strictly reduces `CNF.numVars`. -/
theorem numVars_restrict_lt {φ : CNF V} {v : V} {b : Bool} (hv : v ∈ φ.vars) :
    (φ.restrict v b).numVars < φ.numVars :=
  (Finset.card_le_card vars_restrict_subset).trans_lt
    (Finset.card_erase_lt_of_mem (List.mem_toFinset.mpr hv))

/-- Every clause of `φ.restrict v b` is a sublist-literal subset of some clause of `φ` of at most
the same length. -/
theorem exists_clause_subset_of_mem_restrict {φ : CNF V} {v : V} {b : Bool} {c' : Clause V}
    (hc' : c' ∈ φ.restrict v b) :
    ∃ c ∈ φ, (∀ l ∈ c', l ∈ c) ∧ c'.toFinset ⊆ c.toFinset ∧ c'.length ≤ c.length := by
  obtain ⟨c, hc, -, rfl⟩ := mem_restrict.mp hc'
  exact ⟨c, hc, fun _ hl => (List.mem_filter.mp hl).1,
    fun _ hl => List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hl)).1,
    List.length_filter_le _ _⟩

/-- Restricting never increases the number of clauses. -/
theorem length_restrict_le (φ : CNF V) (v : V) (b : Bool) :
    (φ.restrict v b).length ≤ φ.length :=
  (List.length_map _).trans_le (List.length_filter_le _ _)

/-- If some clause of `φ` contains `(v, b)`, restricting `v` to `b` strictly decreases the number
of clauses. -/
theorem length_restrict_lt {φ : CNF V} {v : V} {b : Bool} {c : Clause V}
    (hc : c ∈ φ) (hl : (v, b) ∈ c) :
    (φ.restrict v b).length < φ.length :=
  (List.length_map _).trans_lt (List.length_filter_lt_length_iff_exists.mpr ⟨c, hc, by simp [hl]⟩)

private theorem occurrences_eq_zero_of_notMem_vars {φ : CNF V} {v : V} (hv : v ∉ φ.vars) :
    φ.occurrences v = 0 := by
  simp only [CNF.occurrences, List.countP_eq_zero, decide_eq_true_eq, not_exists, not_and]
  exact fun c hc l hl hlv => hv (hlv ▸ mem_vars.mpr ⟨c, hc, l.2, hl⟩)

/-- Restricting on `v` removes all occurrences of `v`. -/
@[simp] theorem occurrences_restrict_self (φ : CNF V) (v : V) (b : Bool) :
    (φ.restrict v b).occurrences v = 0 := by
  simpa only [] using occurrences_eq_zero_of_notMem_vars (notMem_vars_restrict φ v b)

/-- Restricting on `v` does not increase the number of clauses mentioning any variable `u`. -/
theorem occurrences_restrict_le (φ : CNF V) (v u : V) (b : Bool) :
    (φ.restrict v b).occurrences u ≤ φ.occurrences u := by
  unfold CNF.restrict CNF.occurrences
  rw [List.countP_map]
  refine (List.countP_mono_left fun c _ h => ?_).trans List.filter_sublist.countP_le
  obtain ⟨l, hl, rfl⟩ := by simpa only [Function.comp_def, decide_eq_true_eq] using h
  exact decide_eq_true ⟨l, (List.mem_filter.mp hl).1, rfl⟩

/-! ### Satisfiability and assignment bijections -/

/-- `φ.restrict v b` is satisfiable iff `φ` has a satisfying assignment mapping `v` to `b`. -/
theorem satisfiable_restrict_iff (φ : CNF V) (v : V) (b : Bool) :
    (φ.restrict v b).Satisfiable ↔ ∃ σ : V → Bool, σ v = b ∧ φ.eval σ = true :=
  ⟨fun ⟨σ, hσ⟩ => ⟨Function.update σ v b, Function.update_self v b σ, by simpa using hσ⟩,
   fun ⟨σ, hσv, hσ⟩ => ⟨σ, (eval_restrict_of_eq hσv).trans hσ⟩⟩

/-- Binary branching characterization of CNF satisfiability. -/
theorem satisfiable_iff_restrict (φ : CNF V) (v : V) :
    φ.Satisfiable ↔ (φ.restrict v false).Satisfiable ∨ (φ.restrict v true).Satisfiable := by
  rw [satisfiable_restrict_iff, satisfiable_restrict_iff]
  exact ⟨fun ⟨σ, hσ⟩ => (Bool.eq_false_or_eq_true (σ v)).symm.imp (⟨σ, ·, hσ⟩) (⟨σ, ·, hσ⟩),
    fun h => h.elim (fun ⟨σ, _, hσ⟩ => ⟨σ, hσ⟩) (fun ⟨σ, _, hσ⟩ => ⟨σ, hσ⟩)⟩

/-- Extend a restricted assignment on `declared.erase v` to `declared` by fixing `v ↦ b`. -/
private def extendAt (declared : Finset V) (v : V) (b : Bool)
    (σ : ↥(declared.erase v) → Bool) : ↥declared → Bool :=
  fun u => if h : u.val = v then b else σ ⟨u.val, Finset.mem_erase.mpr ⟨h, u.property⟩⟩

private theorem extendAt_self {declared : Finset V} (v : V) (hv : v ∈ declared) (b : Bool)
    (σ : ↥(declared.erase v) → Bool) : extendAt declared v b σ ⟨v, hv⟩ = b := by
  simp [extendAt]

private theorem eval_restrict_eq_eval_extendAt (φ : CNF V) (declared : Finset V) (v : V)
    (hv : v ∈ declared) (b : Bool) (σ : ↥(declared.erase v) → Bool) :
    (φ.restrict v b).eval (fun u => if h : u ∈ declared.erase v then σ ⟨u, h⟩ else false) =
      φ.eval (fun u => if h : u ∈ declared then extendAt declared v b σ ⟨u, h⟩ else false) :=
  (eval_restrict _ _ _ _).trans <| congrArg (φ.eval ·) <| funext fun u => by
    by_cases huv : u = v <;> by_cases hu : u ∈ declared <;>
      simp [Function.update, extendAt, huv, hv, hu]

/-- Explicit bijection between satisfying assignments of `φ.restrict v b` on `declared.erase v` and
satisfying assignments of `φ` on `declared` that map `v` to `b`. -/
def restrictModelsEquiv (φ : CNF V) (declared : Finset V) {v : V} (hv : v ∈ declared)
    (b : Bool) :
    {σ : ↥(declared.erase v) → Bool //
      (φ.restrict v b).eval (fun u => if h : u ∈ declared.erase v then σ ⟨u, h⟩ else false) =
        true} ≃
    {τ : ↥declared → Bool //
      φ.eval (fun u => if h : u ∈ declared then τ ⟨u, h⟩ else false) = true ∧
        τ ⟨v, hv⟩ = b} where
  toFun σ :=
    ⟨extendAt declared v b σ.val,
      ⟨by rw [← eval_restrict_eq_eval_extendAt φ declared v hv b σ.val]; exact σ.property,
       extendAt_self v hv b σ.val⟩⟩
  invFun τ :=
    ⟨fun u => τ.val ⟨u.val, Finset.mem_of_mem_erase u.property⟩, by
      have heval := eval_restrict_eq_eval_extendAt φ declared v hv b
        (fun u => τ.val ⟨u.val, Finset.mem_of_mem_erase u.property⟩)
      have hext :
          extendAt declared v b (fun u => τ.val ⟨u.val, Finset.mem_of_mem_erase u.property⟩) =
            τ.val := by
        funext u
        by_cases huv : u.val = v
        · have hu : u = ⟨v, hv⟩ := Subtype.ext huv
          subst hu
          simp [extendAt, τ.property.2]
        · simp [extendAt, huv]
      rw [hext] at heval
      rw [heval]
      exact τ.property.1⟩
  left_inv σ := by
    ext ⟨u, hu⟩
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    simp [extendAt, huv]
  right_inv τ := by
    ext ⟨u, hu⟩
    by_cases huv : u = v
    · have heq : (⟨u, hu⟩ : ↥declared) = ⟨v, hv⟩ := Subtype.ext huv
      rw [heq]
      simpa [extendAt] using τ.property.2.symm
    · simp [extendAt, huv]

private abbrev DeclaredModels (φ : CNF V) (declared : Finset V) :=
  {τ : ↥declared → Bool //
    φ.eval (fun u => if h : u ∈ declared then τ ⟨u, h⟩ else false) = true}

private abbrev modelsSplitToFun (φ : CNF V) (declared : Finset V) {v : V} (hv : v ∈ declared) :
    DeclaredModels (φ.restrict v false) (declared.erase v) ⊕
      DeclaredModels (φ.restrict v true) (declared.erase v) →
    DeclaredModels φ declared
  | Sum.inl σ =>
    match restrictModelsEquiv φ declared hv false σ with
    | ⟨val, hval, _⟩ => ⟨val, hval⟩
  | Sum.inr σ =>
    match restrictModelsEquiv φ declared hv true σ with
    | ⟨val, hval, _⟩ => ⟨val, hval⟩

private abbrev modelsSplitInvFun (φ : CNF V) (declared : Finset V) {v : V} (hv : v ∈ declared)
    (τ : DeclaredModels φ declared) :
    DeclaredModels (φ.restrict v false) (declared.erase v) ⊕
      DeclaredModels (φ.restrict v true) (declared.erase v) :=
  if h : τ.val ⟨v, hv⟩ = false then
    Sum.inl ((restrictModelsEquiv φ declared hv false).symm ⟨τ.val, τ.property, h⟩)
  else
    Sum.inr ((restrictModelsEquiv φ declared hv true).symm
      ⟨τ.val, τ.property, Bool.eq_true_of_not_eq_false h⟩)

/-- Explicit disjoint sum equivalence splitting declared models of `φ` into those extending
`φ.restrict v false` and those extending `φ.restrict v true`. -/
def modelsSplitEquiv (φ : CNF V) (declared : Finset V) {v : V} (hv : v ∈ declared) :
    {σ : ↥(declared.erase v) → Bool //
      (φ.restrict v false).eval
        (fun u => if h : u ∈ declared.erase v then σ ⟨u, h⟩ else false) = true} ⊕
    {σ : ↥(declared.erase v) → Bool //
      (φ.restrict v true).eval
        (fun u => if h : u ∈ declared.erase v then σ ⟨u, h⟩ else false) = true} ≃
    {τ : ↥declared → Bool //
      φ.eval (fun u => if h : u ∈ declared then τ ⟨u, h⟩ else false) = true} where
  toFun := modelsSplitToFun φ declared hv
  invFun := modelsSplitInvFun φ declared hv
  left_inv s := by
    rcases s with σ | σ <;>
      simp [modelsSplitInvFun, (restrictModelsEquiv φ declared hv _ σ).property.2]
  right_inv τ := by
    by_cases h : τ.val ⟨v, hv⟩ = false <;>
      simp [modelsSplitInvFun, modelsSplitToFun, h]

/-- Forward action of `restrictModelsEquiv` extends `σ` at `v` by `b`. -/
theorem restrictModelsEquiv_apply_val (φ : CNF V) (declared : Finset V) {v : V}
    (hv : v ∈ declared) (b : Bool)
    (σ : {σ : ↥(declared.erase v) → Bool //
      (φ.restrict v b).eval (fun u => if h : u ∈ declared.erase v then σ ⟨u, h⟩ else false) =
        true})
    (u : ↥declared) :
    (restrictModelsEquiv φ declared hv b σ).val u =
      if h : u.val = v then b else σ.val ⟨u.val, Finset.mem_erase.mpr ⟨h, u.property⟩⟩ := by
  rfl

/-- At the restricted variable `v`, `restrictModelsEquiv` yields `b`. -/
@[simp] theorem restrictModelsEquiv_apply_self (φ : CNF V) (declared : Finset V) {v : V}
    (hv : v ∈ declared) (b : Bool)
    (σ : {σ : ↥(declared.erase v) → Bool //
      (φ.restrict v b).eval (fun u => if h : u ∈ declared.erase v then σ ⟨u, h⟩ else false) =
        true}) :
    (restrictModelsEquiv φ declared hv b σ).val ⟨v, hv⟩ = b := by
  exact dite_eq_left rfl

/-- Off the restricted variable `v`, `restrictModelsEquiv` agrees with `σ`. -/
@[simp] theorem restrictModelsEquiv_apply_ne (φ : CNF V) (declared : Finset V) {v : V}
    (hv : v ∈ declared) (b : Bool)
    (σ : {σ : ↥(declared.erase v) → Bool //
      (φ.restrict v b).eval (fun u => if h : u ∈ declared.erase v then σ ⟨u, h⟩ else false) =
        true})
    {u : ↥declared} (hu : u.val ≠ v) :
    (restrictModelsEquiv φ declared hv b σ).val u =
      σ.val ⟨u.val, Finset.mem_erase.mpr ⟨hu, u.property⟩⟩ := by
  exact dite_eq_right hu

/-- Inverse of `restrictModelsEquiv` restricts `τ` to `declared.erase v`. -/
@[simp] theorem restrictModelsEquiv_symm_apply_val (φ : CNF V) (declared : Finset V) {v : V}
    (hv : v ∈ declared) (b : Bool)
    (τ : {τ : ↥declared → Bool //
      φ.eval (fun u => if h : u ∈ declared then τ ⟨u, h⟩ else false) = true ∧ τ ⟨v, hv⟩ = b})
    (u : ↥(declared.erase v)) :
    ((restrictModelsEquiv φ declared hv b).symm τ).val u =
      τ.val ⟨u.val, Finset.mem_of_mem_erase u.property⟩ := by
  rfl

/-- Left branch of `modelsSplitEquiv` agrees with `restrictModelsEquiv ... false`. -/
@[simp] theorem modelsSplitEquiv_inl_val (φ : CNF V) (declared : Finset V) {v : V}
    (hv : v ∈ declared)
    (σ : {σ : ↥(declared.erase v) → Bool //
      (φ.restrict v false).eval
        (fun u => if h : u ∈ declared.erase v then σ ⟨u, h⟩ else false) = true}) :
    (modelsSplitEquiv φ declared hv (Sum.inl σ)).val =
      (restrictModelsEquiv φ declared hv false σ).val := by
  rfl

/-- Right branch of `modelsSplitEquiv` agrees with `restrictModelsEquiv ... true`. -/
@[simp] theorem modelsSplitEquiv_inr_val (φ : CNF V) (declared : Finset V) {v : V}
    (hv : v ∈ declared)
    (σ : {σ : ↥(declared.erase v) → Bool //
      (φ.restrict v true).eval
        (fun u => if h : u ∈ declared.erase v then σ ⟨u, h⟩ else false) = true}) :
    (modelsSplitEquiv φ declared hv (Sum.inr σ)).val =
      (restrictModelsEquiv φ declared hv true σ).val := by
  rfl

/-- Inverse of `modelsSplitEquiv` on an assignment setting `v ↦ false`. -/
theorem modelsSplitEquiv_symm_of_eq_false (φ : CNF V) (declared : Finset V) {v : V}
    (hv : v ∈ declared)
    (τ : {τ : ↥declared → Bool //
      φ.eval (fun u => if h : u ∈ declared then τ ⟨u, h⟩ else false) = true})
    (h : τ.val ⟨v, hv⟩ = false) :
    (modelsSplitEquiv φ declared hv).symm τ =
      Sum.inl ((restrictModelsEquiv φ declared hv false).symm ⟨τ.val, τ.property, h⟩) := by
  exact dite_eq_left h

/-- Inverse of `modelsSplitEquiv` on an assignment setting `v ↦ true`. -/
theorem modelsSplitEquiv_symm_of_eq_true (φ : CNF V) (declared : Finset V) {v : V}
    (hv : v ∈ declared)
    (τ : {τ : ↥declared → Bool //
      φ.eval (fun u => if h : u ∈ declared then τ ⟨u, h⟩ else false) = true})
    (h : τ.val ⟨v, hv⟩ = true) :
    (modelsSplitEquiv φ declared hv).symm τ =
      Sum.inr ((restrictModelsEquiv φ declared hv true).symm ⟨τ.val, τ.property, h⟩) := by
  exact dite_eq_right (by simp [h])

/-! ### Branching additivity for model counts -/

/-- Branching additivity for declared-universe model counting: restricting `v ∈ declared` splits
`modelCountOn` into the sum of `false` and `true` branches over `declared.erase v`. -/
theorem modelCountOn_eq_add_restrict (φ : CNF V) (declared : Finset V) {v : V} (hv : v ∈ declared) :
    φ.modelCountOn declared =
      (φ.restrict v false).modelCountOn (declared.erase v) +
        (φ.restrict v true).modelCountOn (declared.erase v) := by
  simpa only [modelCountOn, Fintype.card_sum, Fintype.card_subtype] using
    (Fintype.card_congr (modelsSplitEquiv φ declared hv)).symm

/-- When every satisfying assignment of `φ` maps `v ∈ declared` to `b`, restricting `v ↦ b`
conserves `modelCountOn` onto `declared.erase v`. -/
theorem modelCountOn_eq_restrict_of_forall {φ : CNF V} {declared : Finset V} {v : V}
    (hv : v ∈ declared) {b : Bool} (hforce : ∀ σ : V → Bool, φ.eval σ = true → σ v = b) :
    φ.modelCountOn declared = (φ.restrict v b).modelCountOn (declared.erase v) := by
  have hzero : (φ.restrict v (!b)).modelCountOn (declared.erase v) = 0 :=
    Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun _ _ hσ =>
      Bool.not_ne_self b <| (hforce _ (eval_restrict φ v (!b) _ ▸ hσ)).symm.trans
        (Function.update_self _ _ _) |>.symm
  rw [modelCountOn_eq_add_restrict φ declared hv]
  cases b <;> simp_all

/-- When `v ∉ declared`, `modelCountOn` fixes `v ↦ false`, so restricting `v ↦ false` leaves
`modelCountOn` unchanged. -/
theorem modelCountOn_restrict_of_notMem (φ : CNF V) (declared : Finset V) {v : V}
    (hv : v ∉ declared) :
    (φ.restrict v false).modelCountOn declared = φ.modelCountOn declared := by
  simp only [modelCountOn, eval_restrict]
  congr 2 with σ
  rw [Function.update_eq_self_iff.mpr (by simp [hv])]

/-- Branching additivity for occurring-variable `CNF.modelCount` on an occurring variable `v`,
explicitly accounting for any other variables eliminated along each branch. -/
theorem modelCount_eq_add_restrict_of_mem_vars (φ : CNF V) {v : V} (hv : v ∈ φ.vars) :
    φ.modelCount =
      2 ^ ((φ.vars.toFinset.erase v).card - (φ.restrict v false).numVars) *
          (φ.restrict v false).modelCount +
        2 ^ ((φ.vars.toFinset.erase v).card - (φ.restrict v true).numVars) *
          (φ.restrict v true).modelCount := by
  rw [← modelCountOn_vars, modelCountOn_eq_add_restrict φ _ (List.mem_toFinset.mpr hv),
    modelCountOn_eq_mul_modelCount _ _ vars_restrict_subset,
    modelCountOn_eq_mul_modelCount _ _ vars_restrict_subset]

/-- Restricting a non-occurring variable leaves `CNF.modelCount` unchanged. -/
theorem modelCount_restrict_of_notMem_vars (φ : CNF V) {v : V} (hv : v ∉ φ.vars) (b : Bool) :
    (φ.restrict v b).modelCount = φ.modelCount := by
  rw [restrict_eq_self_of_notMem_vars hv]

/-! ### Iterated list restriction and partial-map restriction -/

/-- Restrict a formula sequentially along a list of literals `(v, b)`. -/
@[expose] def restrictList (φ : CNF V) (assign : List (Literal V)) : CNF V :=
  assign.foldl (fun ψ l => ψ.restrict l.1 l.2) φ

@[simp] theorem restrictList_nil (φ : CNF V) :
    φ.restrictList [] = φ := rfl

@[simp] theorem restrictList_cons (φ : CNF V) (l : Literal V) (ls : List (Literal V)) :
    φ.restrictList (l :: ls) = (φ.restrict l.1 l.2).restrictList ls := rfl

/-- Update an assignment by applying a list of literals in list order (earlier entries override
later ones, matching `CNF.restrictList`). -/
@[expose] def applyAssignList (assign : List (Literal V)) (σ : V → Bool) : V → Bool :=
  assign.foldr (fun l τ => Function.update τ l.1 l.2) σ

@[simp] theorem applyAssignList_nil (σ : V → Bool) :
    applyAssignList [] σ = σ := rfl

@[simp] theorem applyAssignList_cons (l : Literal V) (ls : List (Literal V)) (σ : V → Bool) :
    applyAssignList (l :: ls) σ = Function.update (applyAssignList ls σ) l.1 l.2 := rfl

/-- Evaluation of `φ.restrictList assign` at `σ` equals evaluation of `φ` at `applyAssignList
assign σ`. -/
theorem eval_restrictList (φ : CNF V) (assign : List (Literal V)) (σ : V → Bool) :
    (φ.restrictList assign).eval σ = φ.eval (applyAssignList assign σ) := by
  induction assign generalizing φ <;> simp [*]

/-- Variables remaining in `φ.restrictList assign` occur in `φ` and not in `assign`. -/
theorem vars_restrictList_subset (φ : CNF V) (assign : List (Literal V)) :
    (φ.restrictList assign).vars.toFinset ⊆
      φ.vars.toFinset \ (assign.map Prod.fst).toFinset := by
  induction assign generalizing φ with
  | nil => simp
  | cons l _ ih =>
    refine (ih _).trans
      ((Finset.sdiff_subset_sdiff vars_restrict_subset Finset.Subset.rfl).trans ?_)
    rw [← Finset.sdiff_singleton_eq_erase, sdiff_sdiff, List.map_cons, List.toFinset_cons,
      Finset.insert_eq]

/-- Iterated restriction does not increase the number of clauses. -/
theorem length_restrictList_le (φ : CNF V) (assign : List (Literal V)) :
    (φ.restrictList assign).length ≤ φ.length := by
  induction assign generalizing φ with
  | nil => exact le_rfl
  | cons l _ ih => exact (ih _).trans (length_restrict_le φ l.1 l.2)

/-- Iterated restriction does not increase occurrences of any variable. -/
theorem occurrences_restrictList_le (φ : CNF V) (assign : List (Literal V)) (u : V) :
    (φ.restrictList assign).occurrences u ≤ φ.occurrences u := by
  induction assign generalizing φ with
  | nil => exact le_rfl
  | cons l _ ih => exact (ih _).trans (occurrences_restrict_le φ l.1 u l.2)

/-- Any variable mentioned in `assign` has zero occurrences in `φ.restrictList assign`. -/
theorem occurrences_restrictList_eq_zero (φ : CNF V) (assign : List (Literal V)) {u : V}
    (hu : u ∈ assign.map Prod.fst) :
    (φ.restrictList assign).occurrences u = 0 :=
  occurrences_eq_zero_of_notMem_vars fun hmem =>
    (Finset.mem_sdiff.mp (vars_restrictList_subset φ assign (List.mem_toFinset.mpr hmem))).2
      (List.mem_toFinset.mpr hu)

/-- If every assigned literal holds in `assign` (no conflicting assignments to the same variable),
`applyAssignList` fixes each variable to its assigned Boolean value. -/
theorem applyAssignList_eq_of_nodup {assign : List (Literal V)}
    (hnd : (assign.map Prod.fst).Nodup) (σ : V → Bool) {l : Literal V} (hl : l ∈ assign) :
    applyAssignList assign σ l.1 = l.2 := by
  induction assign with
  | nil => nomatch hl
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, applyAssignList_cons] at hnd hl ⊢
    exact hl.elim (fun h => h ▸ Function.update_self _ _ _) fun hxs =>
      (Function.update_of_ne (fun (h : l.1 = x.1) => hnd.1 (h ▸ List.mem_map_of_mem hxs)) _ _).trans
        (ih hnd.2 hxs)

/-- Under a variable-disjoint literal list `assign`, satisfiability of `φ.restrictList assign` is
equivalent to satisfiability of `φ` extending `assign`. -/
theorem satisfiable_restrictList_iff (φ : CNF V) {assign : List (Literal V)}
    (hnd : (assign.map Prod.fst).Nodup) :
    (φ.restrictList assign).Satisfiable ↔
      ∃ σ : V → Bool, (∀ l ∈ assign, σ l.1 = l.2) ∧ φ.eval σ = true := by
  refine ⟨fun ⟨σ, hσ⟩ => ⟨applyAssignList assign σ,
      fun _ hl => applyAssignList_eq_of_nodup hnd σ hl, eval_restrictList φ assign σ ▸ hσ⟩,
    fun ⟨σ, hassign, hσ⟩ => ⟨σ, (eval_restrictList φ assign σ).trans ?_⟩⟩
  suffices ∀ ls : List (Literal V), (∀ l ∈ ls, σ l.1 = l.2) → applyAssignList ls σ = σ by
    rwa [this assign hassign]
  intro ls
  induction ls <;> simp_all [Function.update_eq_self_iff]

omit [DecidableEq V] in
/-- Variables remaining after `CNF.restrictBy ρ` belong to `φ` and are not fixed by `ρ`. -/
theorem vars_restrictBy_subset (φ : CNF V) (ρ : V → Option Bool) :
    ∀ v ∈ (φ.restrictBy ρ).vars, v ∈ φ.vars ∧ ρ v = none := fun _ hv => by
  obtain ⟨_, hc', b, hb⟩ := mem_vars.mp hv
  obtain ⟨c, hc, -, rfl⟩ := mem_restrictBy.mp hc'
  obtain ⟨hmem, hnone⟩ := List.mem_filter.mp hb
  exact ⟨mem_vars.mpr ⟨c, hc, b, hmem⟩, decide_eq_true_eq.mp hnone⟩

omit [DecidableEq V] in
/-- Partial-map restriction `CNF.restrictBy` does not increase clause count. -/
theorem length_restrictBy_le (φ : CNF V) (ρ : V → Option Bool) :
    (φ.restrictBy ρ).length ≤ φ.length :=
  (List.length_map _).trans_le (List.length_filter_le _ _)

/-- `CNF.restrictBy ρ` eliminates all occurrences of variables fixed by `ρ`. -/
theorem occurrences_restrictBy_eq_zero (φ : CNF V) (ρ : V → Option Bool) {v : V}
    (hv : ρ v ≠ none) :
    (φ.restrictBy ρ).occurrences v = 0 :=
  occurrences_eq_zero_of_notMem_vars fun h => hv (vars_restrictBy_subset φ ρ v h).2

omit [DecidableEq V] in
/-- `CNF.restrictBy ρ` is satisfiable iff `φ` has a satisfying assignment extending `ρ`. -/
theorem satisfiable_restrictBy_iff (φ : CNF V) (ρ : V → Option Bool) :
    (φ.restrictBy ρ).Satisfiable ↔
      ∃ σ : V → Bool, (∀ v b, ρ v = some b → σ v = b) ∧ φ.eval σ = true :=
  ⟨fun ⟨σ, hσ⟩ =>
    ⟨fun v => (ρ v).getD (σ v), fun _ _ hb => by simp [hb],
      (eval_restrictBy fun _ _ hb => by simp [hb]).symm.trans <|
        (eval_congr fun v hv => by simp [(vars_restrictBy_subset φ ρ v hv).2]).trans hσ⟩,
   fun ⟨σ, hσρ, hσ⟩ => ⟨σ, (eval_restrictBy hσρ).trans hσ⟩⟩

omit [DecidableEq V] in
/-- Two partial assignments on the same domain yield identical residual CNFs when each satisfies
every fully assigned clause and they agree on the assigned literals of every clause that also
contains an unassigned variable (the boundary). Clause and literal order and multiplicities are
preserved. Adapted from Ilakkuvaselvi Manoharan's
[boundary-agreement formalization](https://github.com/ilakkmanoharan/LemmaPilot-evidence/blob/a4b6be7d065ab797dac7c3460eab0f260081fbc7/research/pnp-resolution-replay/SatBoundary.lean#L48). -/
theorem restrictBy_eq_of_agree_on_boundary (φ : CNF V) (ρ τ : V → Option Bool)
    (hdom : ∀ v, ρ v = none ↔ τ v = none)
    (hρ : ∀ c ∈ φ, (∀ l ∈ c, ρ l.1 ≠ none) → ∃ l ∈ c, ρ l.1 = some l.2)
    (hτ : ∀ c ∈ φ, (∀ l ∈ c, τ l.1 ≠ none) → ∃ l ∈ c, τ l.1 = some l.2)
    (hagree : ∀ c ∈ φ, (∃ u ∈ c, ρ u.1 = none) →
      ∀ l ∈ c, ρ l.1 ≠ none → ρ l.1 = τ l.1) :
    φ.restrictBy ρ = φ.restrictBy τ := by
  have hkeep :
      φ.filter (fun c => decide (∀ l ∈ c, ρ l.1 ≠ some l.2)) =
        φ.filter (fun c => decide (∀ l ∈ c, τ l.1 ≠ some l.2)) := by
    apply List.filter_congr
    intro c hc
    apply decide_eq_decide.mpr
    by_cases hmix : ∃ u ∈ c, ρ u.1 = none
    · have hall (l : Literal V) (hl : l ∈ c) : ρ l.1 = τ l.1 := by
        by_cases hn : ρ l.1 = none
        · exact hn.trans ((hdom l.1).mp hn).symm
        · exact hagree c hc hmix l hl hn
      exact forall₂_congr fun l hl => by rw [hall l hl]
    · obtain ⟨l, hl, hval⟩ := hρ c hc (fun l hl hn => hmix ⟨l, hl, hn⟩)
      obtain ⟨m, hm, hval'⟩ := hτ c hc
        (fun l hl hn => hmix ⟨l, hl, (hdom l.1).mpr hn⟩)
      exact ⟨fun h => (h l hl hval).elim, fun h => (h m hm hval').elim⟩
  unfold CNF.restrictBy
  rw [hkeep]
  apply List.map_congr_left
  intro c _
  exact List.filter_congr fun l _ => decide_eq_decide.mpr (hdom l.1)

-- Variables 0 and 1 form a fully decided component; 2 shares a clause with unassigned 3.
private def boundaryExample : CNF (Fin 4) :=
  [[(0, false), (1, true)], [(0, true), (1, false)], [(2, true), (3, true)]]

private def boundaryExampleAssign (b : Bool) (v : Fin 4) : Option Bool :=
  if v = 3 then none else if v = 2 then some false else some b

private example :
    boundaryExample.restrictBy (boundaryExampleAssign false) =
      boundaryExample.restrictBy (boundaryExampleAssign true) :=
  restrictBy_eq_of_agree_on_boundary _ _ _ (by decide) (by decide) (by decide) (by decide)

private example :
    boundaryExample.restrictBy (boundaryExampleAssign false) = [[(3, true)]] := by decide

-- Keeping the same domain is insufficient when assignments disagree on a mixed clause.
private example :
    CNF.restrictBy (V := Bool) [[(false, false), (true, true)]]
        (fun v => if v then none else some false) ≠
      CNF.restrictBy (V := Bool) [[(false, false), (true, true)]]
        (fun v => if v then none else some true) := by decide

-- Without the satisfied-fully-assigned-clauses hypotheses, one restriction can retain an empty
-- clause while the other deletes it.
private example :
    CNF.restrictBy (V := Bool) [[(false, false)]] (fun _ => some false) ≠
      CNF.restrictBy (V := Bool) [[(false, false)]] (fun _ => some true) := by decide

omit [DecidableEq V] in
/-- Partial-map restriction distributes over formula concatenation. -/
theorem restrictBy_append (φ₁ φ₂ : CNF V) (ρ : V → Option Bool) :
    (φ₁ ++ φ₂).restrictBy ρ = φ₁.restrictBy ρ ++ φ₂.restrictBy ρ := by
  simp only [CNF.restrictBy, List.filter_append, List.map_append]

omit [DecidableEq V] in
/-- Restricting a relabelled CNF by `ρ` equals relabelling the CNF restricted by `ρ ∘ f`. -/
theorem restrictBy_relabel {W : Type*} (φ : CNF V) (f : V → W) (ρ : W → Option Bool) :
    (φ.relabel f).restrictBy ρ = (φ.restrictBy (ρ ∘ f)).relabel f := by
  simp only [CNF.relabel, CNF.restrictBy, List.filter_map, List.map_map, Function.comp_def,
    Clause.relabel, List.forall_mem_map, Prod.map_fst, Prod.map_snd, id_eq]

end CNF

end Cslib.Logic.PL
