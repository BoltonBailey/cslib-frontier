/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.DecisionTree.Restrict
public import CslibFrontier.Logics.Propositional.DNF
public import CslibFrontier.Logics.Propositional.Resolution.Restrict

/-!
# Boolean restrictions: composition, compatibility, and syntactic bridges

This module builds the Boolean-circuit restriction algebra directly on the canonical
`Cslib.BitString.PartialAssignment` representation (`ι → Option Bool`) without introducing
parallel restriction types [Jukna2012], [Hastad1986], [Hastad1998].

1. **Sequential composition (`PartialAssignment.comp`)**: `(ρ₁.comp ρ₂) i = (ρ₁ i).or (ρ₂ i)`
   applies `ρ₁` first and `ρ₂` on remaining free coordinates, forming an idempotent monoid with
   identity `PartialAssignment.empty` whose action on inputs satisfies
   `(ρ₁.comp ρ₂).fill x = ρ₁.fill (ρ₂.fill x)` (`PartialAssignment.fill_comp`),
   `(ρ₁.comp ρ₂).free = ρ₁.free ∩ ρ₂.free`, and `(ρ₁.comp ρ₂).support = ρ₁.support ∪ ρ₂.support`.
2. **Compatibility and join (`PartialAssignment.Compatible`)**: two partial assignments are
   compatible when they never assign opposite constants to the same coordinate. Compatibility is
   equivalent to commutativity of `comp` (`PartialAssignment.compatible_iff_comp_comm`), existence
   of a common extension (`PartialAssignment.compatible_iff_exists_extends`), and nonemptiness of
   the subcube intersection (`PartialAssignment.compatible_iff_exists_agrees`); on compatible
   arguments, `ρ₁.comp ρ₂` is their least upper bound in `PartialAssignment.Extends`
   (`PartialAssignment.extends_comp_iff_of_compatible`).
3. **Single-coordinate and path restrictions (`PartialAssignment.single`,
   `PartialAssignment.ofList`)**: single-variable restrictions and list-ordered branch accumulation
   (`ofList_append`, `ofList_eq_lookup`, `fill_ofList`).
4. **Function restriction and constant collapse (`Circuits.Boolean.restrictFn`,
   `Circuits.Boolean.IsConstAfter`)**: composition law
   `restrictFn (restrictFn f ρ₁) ρ₂ = restrictFn f (ρ₁.comp ρ₂)`, coordinate-dependence shrinkage
   (`dependsOn_restrictFn`), subcube agreement characterization of constant collapse
   (`isConstAfter_iff_forall_agrees`), and equivalence with zero decision-tree complexity
   (`isConstAfter_iff_decisionTree_complexity_eq_zero`).
5. **Syntactic restriction bridges**: monoid action laws for `DecisionTree.restrict`,
   `Formula.restrict`, and `CNF.restrictBy`, together with syntactic DNF restriction
   `DNF.restrictBy` linked to `CNF.restrictBy` by exact De Morgan duality
   (`DNF.negate_restrictBy`, `DNF.eval_restrictBy_fill`, `DNF.restrictBy_comp`).

## Main definitions

* `Cslib.BitString.PartialAssignment.comp`: sequential left-biased composition of partial
  assignments.
* `Cslib.BitString.PartialAssignment.Compatible`: consistency of two partial assignments on shared
  fixed coordinates.
* `Cslib.BitString.PartialAssignment.single`: partial assignment fixing a single coordinate.
* `Cslib.BitString.PartialAssignment.ofList`: partial assignment accumulated from a list of
  coordinate bindings.
* `Cslib.Circuits.Boolean.restrictFn`: restriction of a function on `ι → Bool` by a partial
  assignment.
* `Cslib.Circuits.Boolean.IsConstAfter`: predicate that a function becomes constant after applying
  a restriction.
* `Cslib.Logic.PL.DNF.restrictBy`: syntactic restriction of a DNF formula by a partial assignment.

## Main results

* `Cslib.BitString.PartialAssignment.fill_comp`, `comp_assoc`, `free_comp`, `support_comp`:
  monoid and semantic laws of sequential restriction composition.
* `Cslib.BitString.PartialAssignment.compatible_iff_comp_comm`,
  `extends_comp_iff_of_compatible`, `compatible_iff_exists_agrees`, `Compatible.agrees_comp_iff`:
  equivalence of compatibility with commutativity, common extensions, and subcube intersection.
* `Cslib.BitString.PartialAssignment.ofList_append`, `ofList_eq_lookup`, `fill_ofList`:
  compositional and lookup semantics for branch-accumulated restrictions.
* `Cslib.Circuits.Boolean.restrictFn_comp`, `dependsOn_restrictFn`,
  `isConstAfter_iff_forall_agrees`, `isConstAfter_iff_decisionTree_complexity_eq_zero`:
  function restriction algebra and constant-collapse characterizations.
* `Cslib.DecisionTree.restrict_comp`, `Cslib.Circuits.Formula.restrict_comp`,
  `Cslib.Logic.PL.CNF.restrictBy_comp`, `Cslib.Logic.PL.DNF.negate_restrictBy`,
  `Cslib.Logic.PL.DNF.eval_restrictBy_fill`, `Cslib.Logic.PL.DNF.restrictBy_comp`:
  syntactic composition laws across decision trees, De Morgan formulas, CNFs, and DNFs.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [J. Håstad, *The Shrinkage Exponent of de Morgan Formulas is 2*][Hastad1998]
-/

public section

namespace Cslib.BitString.PartialAssignment

open Function Finset

variable {ι : Type*} {ρ ρ₁ ρ₂ ρ₃ : PartialAssignment ι}

/-! ### Sequential composition -/

/-- Sequential composition `ρ₁.comp ρ₂` of partial assignments: apply `ρ₁` first, then `ρ₂` on
the coordinates left free by `ρ₁`. Equivalently, `(ρ₁.comp ρ₂) i = (ρ₁ i).or (ρ₂ i)`. -/
@[expose] def comp (ρ₁ ρ₂ : PartialAssignment ι) : PartialAssignment ι :=
  fun i => (ρ₁ i).or (ρ₂ i)

/-- Pointwise evaluation of sequential composition. -/
@[simp] theorem comp_apply (ρ₁ ρ₂ : PartialAssignment ι) (i : ι) :
    (ρ₁.comp ρ₂) i = (ρ₁ i).or (ρ₂ i) :=
  rfl

/-- `ρ₁.comp ρ₂` fixes `i` to `b` iff `ρ₁` fixes `i` to `b`, or `ρ₁` leaves `i` free and `ρ₂`
fixes `i` to `b`. -/
theorem comp_eq_some_iff {i : ι} {b : Bool} :
    (ρ₁.comp ρ₂) i = some b ↔ ρ₁ i = some b ∨ (ρ₁ i = none ∧ ρ₂ i = some b) := by
  cases h₁ : ρ₁ i <;> simp [comp, h₁]

/-- Composing on the left with the empty partial assignment is the identity. -/
@[simp] theorem empty_comp (ρ : PartialAssignment ι) : empty.comp ρ = ρ :=
  rfl

/-- Composing on the right with the empty partial assignment is the identity. -/
@[simp] theorem comp_empty (ρ : PartialAssignment ι) : ρ.comp empty = ρ :=
  funext fun i => by cases h : ρ i <;> simp [comp, h]

/-- Sequential composition of partial assignments is associative. -/
theorem comp_assoc (ρ₁ ρ₂ ρ₃ : PartialAssignment ι) :
    (ρ₁.comp ρ₂).comp ρ₃ = ρ₁.comp (ρ₂.comp ρ₃) :=
  funext fun i => by cases h₁ : ρ₁ i <;> simp [comp, h₁]

/-- Sequential composition is idempotent. -/
@[simp] theorem comp_self (ρ : PartialAssignment ι) : ρ.comp ρ = ρ :=
  funext fun i => by cases h : ρ i <;> simp [comp, h]

/-- **Semantic composition law**: filling with `ρ₁.comp ρ₂` first fills with `ρ₂` and then with
`ρ₁`. -/
@[simp] theorem fill_comp (ρ₁ ρ₂ : PartialAssignment ι) (x : ι → Bool) :
    (ρ₁.comp ρ₂).fill x = ρ₁.fill (ρ₂.fill x) :=
  funext fun i => by cases h₁ : ρ₁ i <;> simp [fill, comp, h₁]

/-- `ρ₁.comp ρ₂` always extends its left factor `ρ₁`. -/
theorem extends_comp_left (ρ₁ ρ₂ : PartialAssignment ι) : (ρ₁.comp ρ₂).Extends ρ₁ :=
  fun i b hi => by simp [comp, hi]

/-- If `ρ₁` extends `ρ₂`, composing `ρ₁` with `ρ₂` on the right changes nothing. -/
theorem comp_of_extends {ρ₁ ρ₂ : PartialAssignment ι} (h : ρ₁.Extends ρ₂) :
    ρ₁.comp ρ₂ = ρ₁ :=
  funext fun i => by cases h₂ : ρ₂ i <;> simp [comp, h₂, h i]

/-- Algebraic characterization of `Extends`: `ρ₁.comp ρ₂ = ρ₂` iff `ρ₂` extends `ρ₁`. -/
theorem comp_eq_right_iff_extends {ρ₁ ρ₂ : PartialAssignment ι} :
    ρ₁.comp ρ₂ = ρ₂ ↔ ρ₂.Extends ρ₁ :=
  ⟨fun heq i b hi => by simpa [comp, hi] using (congrFun heq i).symm,
    fun h => funext fun i => by cases h₁ : ρ₁ i <;> simp [comp, h₁, h i]⟩

/-- If `ρ₁` extends `ρ₂`, filling with `ρ₁` after `ρ₂` is the same as filling with `ρ₁`. -/
theorem fill_fill_of_extends_right {ρ₁ ρ₂ : PartialAssignment ι} (h : ρ₁.Extends ρ₂)
    (x : ι → Bool) : ρ₁.fill (ρ₂.fill x) = ρ₁.fill x := by
  rw [← fill_comp, comp_of_extends h]

section CompFinset

variable [DecidableEq ι]

/-- Assigning `S` to `a` on `ρ` equals composing `empty.assign S a` on the left of `ρ`. -/
theorem assign_eq_comp (ρ : PartialAssignment ι) (S : Finset ι) (a : ι → Bool) :
    ρ.assign S a = (empty.assign S a).comp ρ :=
  funext fun i => by by_cases hi : i ∈ S <;> simp [hi]

variable [Fintype ι]

/-- The free coordinates of `ρ₁.comp ρ₂` are those left free by both `ρ₁` and `ρ₂`. -/
@[simp] theorem free_comp (ρ₁ ρ₂ : PartialAssignment ι) :
    (ρ₁.comp ρ₂).free = ρ₁.free ∩ ρ₂.free :=
  Finset.ext fun i => by cases ρ₁ i <;> cases ρ₂ i <;> simp

/-- The support of `ρ₁.comp ρ₂` is the union of the supports of `ρ₁` and `ρ₂`. -/
@[simp] theorem support_comp (ρ₁ ρ₂ : PartialAssignment ι) :
    (ρ₁.comp ρ₂).support = ρ₁.support ∪ ρ₂.support :=
  Finset.ext fun i => by cases ρ₁ i <;> cases ρ₂ i <;> simp

/-- Assigning free coordinates `S ⊆ ρ.free` agrees with right composition
`ρ.comp (empty.assign S a)`. -/
theorem comp_assign_of_subset_free {S : Finset ι} (hS : S ⊆ ρ.free) (a : ι → Bool) :
    ρ.comp (empty.assign S a) = ρ.assign S a :=
  funext fun i => by
    by_cases hi : i ∈ S
    · simp [hi, mem_free.mp (hS hi)]
    · simp [hi]

/-- Fixing the coordinates of `S` adds `S` to the support. -/
@[simp] theorem support_assign (ρ : PartialAssignment ι) (S : Finset ι) (a : ι → Bool) :
    (ρ.assign S a).support = ρ.support ∪ S :=
  Finset.ext fun i => by by_cases hi : i ∈ S <;> simp [hi]

/-- The support of `outside Y z` is the complement of `Y`. -/
@[simp] theorem support_outside (Y : Finset ι) (z : ι → Bool) :
    (outside Y z).support = Yᶜ := by
  rw [← compl_free, free_outside]

end CompFinset

/-! ### Compatibility and join -/

/-- Two partial assignments are *compatible* if they never fix the same coordinate to opposite
Boolean values [Hastad1998, Section 3]. -/
@[expose] def Compatible (ρ₁ ρ₂ : PartialAssignment ι) : Prop :=
  ∀ i b₁ b₂, ρ₁ i = some b₁ → ρ₂ i = some b₂ → b₁ = b₂

/-- Compatibility of partial assignments over finitely many coordinates is decidable. -/
instance [Fintype ι] (ρ₁ ρ₂ : PartialAssignment ι) : Decidable (ρ₁.Compatible ρ₂) :=
  inferInstanceAs (Decidable (∀ i b₁ b₂, ρ₁ i = some b₁ → ρ₂ i = some b₂ → b₁ = b₂))

/-- Every partial assignment is compatible with itself. -/
@[refl] theorem Compatible.refl (ρ : PartialAssignment ι) : ρ.Compatible ρ :=
  fun _ _ _ h₁ h₂ => Option.some.inj (h₁.symm.trans h₂)

/-- Compatibility is symmetric. -/
theorem Compatible.symm (h : ρ₁.Compatible ρ₂) : ρ₂.Compatible ρ₁ :=
  fun i b₂ b₁ h₂ h₁ => (h i b₁ b₂ h₁ h₂).symm

/-- The empty partial assignment is compatible with every partial assignment on the left. -/
@[simp] theorem compatible_empty_left (ρ : PartialAssignment ι) : empty.Compatible ρ :=
  fun _ _ _ h => by simp at h

/-- The empty partial assignment is compatible with every partial assignment on the right. -/
@[simp] theorem compatible_empty_right (ρ : PartialAssignment ι) : ρ.Compatible empty :=
  fun _ _ _ _ h => by simp at h

/-- Partial assignments with disjoint supports are compatible. -/
theorem compatible_of_disjoint_support [Fintype ι] (h : Disjoint ρ₁.support ρ₂.support) :
    ρ₁.Compatible ρ₂ :=
  fun _ _ _ h₁ h₂ =>
    (Finset.disjoint_left.mp h (mem_support.mpr (h₁.symm ▸ Option.isSome_some))
      (mem_support.mpr (h₂.symm ▸ Option.isSome_some))).elim

/-- **Compatibility equals commutativity of composition**: two partial assignments are compatible
if and only if `ρ₁.comp ρ₂ = ρ₂.comp ρ₁`. -/
theorem compatible_iff_comp_comm : ρ₁.Compatible ρ₂ ↔ ρ₁.comp ρ₂ = ρ₂.comp ρ₁ :=
  ⟨fun h => funext fun i => by
      cases h₁ : ρ₁ i <;> cases h₂ : ρ₂ i <;>
        simp only [comp, h₁, h₂, Option.none_or, Option.or_none, Option.some_or, Option.some.injEq]
      exact h i _ _ h₁ h₂,
    fun hcomm i b₁ b₂ h₁ h₂ => by simpa [comp, h₁, h₂] using congrFun hcomm i⟩

/-- Compatible partial assignments commute under `comp`. -/
theorem Compatible.comp_comm (h : ρ₁.Compatible ρ₂) : ρ₁.comp ρ₂ = ρ₂.comp ρ₁ :=
  compatible_iff_comp_comm.mp h

/-- Partial assignments with disjoint supports commute under `comp`. -/
theorem comp_comm_of_disjoint_support [Fintype ι] (h : Disjoint ρ₁.support ρ₂.support) :
    ρ₁.comp ρ₂ = ρ₂.comp ρ₁ :=
  (compatible_of_disjoint_support h).comp_comm

/-- When `ρ₁` and `ρ₂` are compatible, `ρ₁.comp ρ₂` also extends `ρ₂`. -/
theorem Compatible.extends_comp_right (h : ρ₁.Compatible ρ₂) : (ρ₁.comp ρ₂).Extends ρ₂ :=
  h.comp_comm ▸ extends_comp_left ρ₂ ρ₁

/-- **Join characterization in the information order**: when `ρ₁` and `ρ₂` are compatible,
`ρ₁.comp ρ₂` is their least upper bound under `Extends`. -/
theorem extends_comp_iff_of_compatible {τ : PartialAssignment ι} (h : ρ₁.Compatible ρ₂) :
    τ.Extends (ρ₁.comp ρ₂) ↔ τ.Extends ρ₁ ∧ τ.Extends ρ₂ :=
  ⟨fun hτ => ⟨hτ.trans (extends_comp_left ρ₁ ρ₂), hτ.trans h.extends_comp_right⟩,
    fun ⟨h₁, h₂⟩ i b hi => (comp_eq_some_iff.mp hi).elim (h₁ i b) fun ⟨_, hρ₂⟩ => h₂ i b hρ₂⟩

/-- Two partial assignments are compatible iff they admit a common extension. -/
theorem compatible_iff_exists_extends :
    ρ₁.Compatible ρ₂ ↔ ∃ τ : PartialAssignment ι, τ.Extends ρ₁ ∧ τ.Extends ρ₂ :=
  ⟨fun h => ⟨ρ₁.comp ρ₂, extends_comp_left ρ₁ ρ₂, h.extends_comp_right⟩,
    fun ⟨_, h₁, h₂⟩ i b₁ b₂ hb₁ hb₂ => Option.some.inj ((h₁ i b₁ hb₁).symm.trans (h₂ i b₂ hb₂))⟩

/-- Two partial assignments are compatible iff some total input agrees with both. -/
theorem compatible_iff_exists_agrees :
    ρ₁.Compatible ρ₂ ↔ ∃ x : ι → Bool, ρ₁.Agrees x ∧ ρ₂.Agrees x :=
  ⟨fun h => ⟨(ρ₁.comp ρ₂).fill fun _ => false,
      (extends_comp_left ρ₁ ρ₂).agrees (agrees_fill _ _),
      h.extends_comp_right.agrees (agrees_fill _ _)⟩,
    fun ⟨_, h₁, h₂⟩ i b₁ b₂ hb₁ hb₂ => (h₁ i b₁ hb₁).symm.trans (h₂ i b₂ hb₂)⟩

/-- An input agrees with the join of two compatible partial assignments iff it agrees with both. -/
theorem Compatible.agrees_comp_iff (h : ρ₁.Compatible ρ₂) (x : ι → Bool) :
    (ρ₁.comp ρ₂).Agrees x ↔ ρ₁.Agrees x ∧ ρ₂.Agrees x :=
  ⟨fun h₁₂ => ⟨(extends_comp_left ρ₁ ρ₂).agrees h₁₂, h.extends_comp_right.agrees h₁₂⟩,
    fun ⟨h₁, h₂⟩ i b hi => (comp_eq_some_iff.mp hi).elim (h₁ i b) fun ⟨_, hρ₂⟩ => h₂ i b hρ₂⟩

/-- Compatibility with `σ` is preserved by composing two partial assignments compatible with `σ`. -/
theorem Compatible.comp_left {σ : PartialAssignment ι} (h₁ : ρ₁.Compatible σ)
    (h₂ : ρ₂.Compatible σ) : (ρ₁.comp ρ₂).Compatible σ :=
  fun i b₁ b₂ h₁₂ hσ =>
    (comp_eq_some_iff.mp h₁₂).elim (fun h => h₁ i b₁ b₂ h hσ) fun ⟨_, h⟩ => h₂ i b₁ b₂ h hσ

/-! ### Single-coordinate and branch-list restrictions -/

section DecidableEq

variable [DecidableEq ι]

/-- Partial assignment fixing a single coordinate `i` to `b` and leaving all others free. -/
@[expose] def single (i : ι) (b : Bool) : PartialAssignment ι :=
  update empty i (some b)

/-- `single i b` fixes coordinate `i` to `b`. -/
@[simp] theorem single_self (i : ι) (b : Bool) : single i b i = some b := by
  simp [single]

/-- `single i b` leaves every coordinate other than `i` free. -/
@[simp] theorem single_of_ne {i j : ι} (h : j ≠ i) (b : Bool) : single i b j = none := by
  simp [single, h]

/-- Filling with `single i b` updates coordinate `i` to `b`. -/
@[simp] theorem fill_single (i : ι) (b : Bool) (x : ι → Bool) :
    (single i b).fill x = update x i b :=
  fill_update_empty i b x

/-- The free coordinates of `single i b` are all coordinates except `i`. -/
@[simp] theorem free_single [Fintype ι] (i : ι) (b : Bool) :
    (single i b).free = univ.erase i := by
  simp [single]

/-- The support of `single i b` is the singleton `{i}`. -/
@[simp] theorem support_single [Fintype ι] (i : ι) (b : Bool) :
    (single i b).support = {i} :=
  Finset.ext fun j => by by_cases h : j = i <;> simp [h]

/-- An input agrees with `single i b` iff its `i`-th bit is `b`. -/
@[simp] theorem agrees_single_iff (i : ι) (b : Bool) (x : ι → Bool) :
    (single i b).Agrees x ↔ x i = b :=
  ⟨fun h => h i b (single_self i b), fun hx j c hj => by
    by_cases hji : j = i
    · subst hji
      have : b = c := by simpa using hj
      exact this ▸ hx
    · simp [hji] at hj⟩

/-- `ρ` extends `single i b` iff `ρ i = some b`. -/
@[simp] theorem extends_single_iff (ρ : PartialAssignment ι) (i : ι) (b : Bool) :
    ρ.Extends (single i b) ↔ ρ i = some b :=
  ⟨fun h => h i b (single_self i b), fun hρ j c hj => by
    by_cases hji : j = i
    · subst hji
      have : b = c := by simpa using hj
      exact this ▸ hρ
    · simp [hji] at hj⟩

/-- `single i b` is compatible with `ρ` iff `ρ` does not fix `i` to `!b`. -/
theorem compatible_single_iff (i : ι) (b : Bool) (ρ : PartialAssignment ι) :
    (single i b).Compatible ρ ↔ ρ i ≠ some (!b) :=
  ⟨fun h hρ => (by cases b <;> cases h i _ _ (single_self i _) hρ), fun hρ j b₁ b₂ hj₁ hj₂ => by
    by_cases hji : j = i
    · subst hji
      have : b = b₁ := by simpa using hj₁
      subst this
      cases b <;> cases b₂ <;> simp_all
    · simp [hji] at hj₁⟩

/-- `single i b` is compatible with any partial assignment leaving `i` free. -/
theorem compatible_single_of_eq_none {i : ι} {b : Bool} {ρ : PartialAssignment ι}
    (h : ρ i = none) : (single i b).Compatible ρ :=
  (compatible_single_iff i b ρ).mpr (by simp [h])

/-- Left-composing `single i b` updates coordinate `i` to `some b`. -/
theorem single_comp_eq_update (ρ : PartialAssignment ι) (i : ι) (b : Bool) :
    (single i b).comp ρ = update ρ i (some b) :=
  funext fun j => by by_cases hji : j = i <;> simp [hji]

/-- Right-composing `single i b` onto a restriction leaving `i` free updates `i` to `some b`. -/
theorem comp_single_of_eq_none {ρ : PartialAssignment ι} {i : ι} {b : Bool}
    (h : ρ i = none) : ρ.comp (single i b) = update ρ i (some b) := by
  rw [(compatible_single_of_eq_none h).symm.comp_comm, single_comp_eq_update]

/-- Left-composing `single i b` onto a restriction already fixing `i` to `b` changes nothing. -/
theorem single_comp_of_eq_some {ρ : PartialAssignment ι} {i : ι} {b : Bool}
    (h : ρ i = some b) : (single i b).comp ρ = ρ :=
  comp_eq_right_iff_extends.mpr ((extends_single_iff ρ i b).mpr h)

/-- Build a partial assignment from a list of `(coordinate, value)` bindings; earlier entries take
precedence on duplicate coordinates, matching `comp` (`ofList_append`) and decision-tree branch
accumulation. -/
@[expose] def ofList : List (ι × Bool) → PartialAssignment ι
  | [] => empty
  | (i, b) :: l => update (ofList l) i (some b)

/-- The empty list produces the empty partial assignment. -/
@[simp] theorem ofList_nil : ofList ([] : List (ι × Bool)) = empty :=
  rfl

/-- Consing `(i, b)` updates coordinate `i` to `some b`. -/
@[simp] theorem ofList_cons (i : ι) (b : Bool) (l : List (ι × Bool)) :
    ofList ((i, b) :: l) = update (ofList l) i (some b) :=
  rfl

/-- A singleton list yields `single`. -/
theorem ofList_singleton (i : ι) (b : Bool) : ofList [(i, b)] = single i b :=
  rfl

/-- Concatenating binding lists corresponds to sequential composition `comp`. -/
theorem ofList_append (l₁ l₂ : List (ι × Bool)) :
    ofList (l₁ ++ l₂) = (ofList l₁).comp (ofList l₂) :=
  match l₁ with
  | [] => rfl
  | (i, _) :: t => funext fun j => by by_cases hji : j = i <;> simp [ofList_append t l₂, hji]

/-- Pointwise evaluation of `ofList` is `List.lookup`. -/
theorem ofList_eq_lookup (l : List (ι × Bool)) (i : ι) : ofList l i = l.lookup i :=
  match l with
  | [] => rfl
  | (j, _) :: t => by
    by_cases hij : i = j
    · subst hij
      simp
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hij, hij, ofList_eq_lookup t]

/-- For a variable-nodup binding list, every member `(i, b) ∈ l` is fixed to `some b`. -/
theorem ofList_of_mem_of_nodup {l : List (ι × Bool)} (hnd : (l.map Prod.fst).Nodup)
    {i : ι} {b : Bool} (h : (i, b) ∈ l) : ofList l i = some b := by
  match l, hnd, h with
  | (j, c) :: t, hnd, h =>
    obtain ⟨hjt, ht⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp h with ⟨rfl, rfl⟩ | hmem
    · simp
    · have hij : i ≠ j := fun heq => hjt (heq ▸ List.mem_map.mpr ⟨(i, b), hmem, rfl⟩)
      simpa [hij] using ofList_of_mem_of_nodup ht hmem

/-- A coordinate is left free by `ofList l` iff it does not appear in `l`. -/
theorem ofList_eq_none_iff {l : List (ι × Bool)} {i : ι} :
    ofList l i = none ↔ i ∉ l.map Prod.fst := by
  rw [ofList_eq_lookup, List.lookup_eq_none_iff]
  simp only [bne_iff_ne, ne_eq, List.mem_map, not_exists, not_and]
  exact ⟨fun h p hp hpi => h p hp hpi.symm, fun h p hp hpi => h p hp hpi.symm⟩

/-- The support of `ofList l` is the set of coordinates appearing in `l`. -/
@[simp] theorem support_ofList [Fintype ι] (l : List (ι × Bool)) :
    (ofList l).support = (l.map Prod.fst).toFinset :=
  Finset.ext fun _ => by
    simp only [mem_support, Option.isSome_iff_ne_none, ne_eq, ofList_eq_none_iff, List.mem_toFinset,
      not_not]

/-- The free coordinates of `ofList l` are those not appearing in `l`. -/
@[simp] theorem free_ofList [Fintype ι] (l : List (ι × Bool)) :
    (ofList l).free = (l.map Prod.fst).toFinsetᶜ := by
  rw [← compl_support, support_ofList]

/-- For a variable-nodup binding list, agreement with `ofList l` is satisfaction of all bindings. -/
theorem agrees_ofList_of_nodup {l : List (ι × Bool)} (hnd : (l.map Prod.fst).Nodup) (x : ι → Bool) :
    (ofList l).Agrees x ↔ ∀ p ∈ l, x p.1 = p.2 :=
  ⟨fun h p hp => h p.1 p.2 (ofList_of_mem_of_nodup hnd hp),
    fun h i b hi => by
      obtain ⟨_, _, hl, -⟩ := List.lookup_eq_some_iff.mp (ofList_eq_lookup l i ▸ hi)
      exact h (i, b) (hl ▸ List.mem_append_right _ List.mem_cons_self)⟩

/-- Filling with `ofList l` folds single-coordinate updates right-to-left (earlier entries win). -/
theorem fill_ofList (l : List (ι × Bool)) (x : ι → Bool) :
    (ofList l).fill x = l.foldr (fun p y => update y p.1 p.2) x :=
  match l with
  | [] => rfl
  | (_, _) :: t => by simp [fill_ofList t]

end DecidableEq

end Cslib.BitString.PartialAssignment

/-! ### Function restriction and constant collapse -/

namespace Cslib.Circuits.Boolean

open Cslib.BitString

variable {ι β : Type*}

/-- Restrict a function `f` on `ι → Bool` by a partial assignment `ρ`: fix the coordinates in
`ρ.support` and read the remaining coordinates from `x`. -/
@[expose] def restrictFn (f : (ι → Bool) → β) (ρ : PartialAssignment ι) (x : ι → Bool) : β :=
  f (ρ.fill x)

/-- Pointwise evaluation of `restrictFn`. -/
@[simp] theorem restrictFn_apply (f : (ι → Bool) → β) (ρ : PartialAssignment ι) (x : ι → Bool) :
    restrictFn f ρ x = f (ρ.fill x) :=
  rfl

/-- Restricting by the empty partial assignment leaves `f` unchanged. -/
@[simp] theorem restrictFn_empty (f : (ι → Bool) → β) :
    restrictFn f PartialAssignment.empty = f :=
  rfl

/-- **Function restriction composition law**: restricting `f` by `ρ₁` and then by `ρ₂` equals
restricting `f` by `ρ₁.comp ρ₂`. -/
theorem restrictFn_comp (f : (ι → Bool) → β) (ρ₁ ρ₂ : PartialAssignment ι) :
    restrictFn (restrictFn f ρ₁) ρ₂ = restrictFn f (ρ₁.comp ρ₂) :=
  funext fun _ => by simp

/-- On inputs agreeing with `ρ`, `restrictFn f ρ` coincides with `f`. -/
theorem restrictFn_eq_of_agrees {f : (ι → Bool) → β} {ρ : PartialAssignment ι} {x : ι → Bool}
    (h : ρ.Agrees x) : restrictFn f ρ x = f x := by
  rw [restrictFn_apply, PartialAssignment.agrees_iff_fill_eq.mp h]

/-- Restricting only coordinates outside a dependence set `S` leaves `f` unchanged. -/
theorem restrictFn_eq_self_of_dependsOn {f : (ι → Bool) → β} {S : Set ι}
    (hf : DependsOn f S) {ρ : PartialAssignment ι} (hρ : ∀ i ∈ S, ρ i = none) :
    restrictFn f ρ = f :=
  funext fun x => hf fun i hi => PartialAssignment.fill_of_eq_none (hρ i hi) x

/-- **Support shrinkage under restriction**: if `f` depends only on `S`, then `restrictFn f ρ`
depends only on the coordinates of `S` left free by `ρ`. -/
theorem dependsOn_restrictFn {f : (ι → Bool) → β} {S : Set ι}
    (hf : DependsOn f S) (ρ : PartialAssignment ι) :
    DependsOn (restrictFn f ρ) (S ∩ {i | ρ i = none}) :=
  fun _ _ hxy => hf fun i hi => by
    cases hρ : ρ i with
    | none => simpa [hρ] using hxy i ⟨hi, hρ⟩
    | some _ => simp [hρ]

/-- Finite-domain specialization of `dependsOn_restrictFn` in terms of `ρ.free`. -/
theorem dependsOn_restrictFn_inter_free [Fintype ι] {f : (ι → Bool) → β} {S : Set ι}
    (hf : DependsOn f S) (ρ : PartialAssignment ι) :
    DependsOn (restrictFn f ρ) (S ∩ (ρ.free : Set ι)) := by
  simpa only [show S ∩ (ρ.free : Set ι) = S ∩ {i | ρ i = none} from Set.ext fun _ => by simp]
    using dependsOn_restrictFn hf ρ

/-- Predicate that `f` collapses to a constant function after applying restriction `ρ`. -/
@[expose] def IsConstAfter (f : (ι → Bool) → β) (ρ : PartialAssignment ι) : Prop :=
  ∃ c : β, ∀ x : ι → Bool, restrictFn f ρ x = c

/-- **Subcube characterization of constant collapse**: `f` becomes constant under `ρ` iff it takes
a single value on all inputs agreeing with `ρ`. -/
theorem isConstAfter_iff_forall_agrees {f : (ι → Bool) → β} {ρ : PartialAssignment ι} :
    IsConstAfter f ρ ↔ ∃ c : β, ∀ x : ι → Bool, ρ.Agrees x → f x = c :=
  ⟨fun ⟨c, hc⟩ => ⟨c, fun x hx => (restrictFn_eq_of_agrees hx).symm.trans (hc x)⟩,
    fun ⟨c, hc⟩ => ⟨c, fun x => hc (ρ.fill x) (ρ.agrees_fill x)⟩⟩

/-- `f` becomes constant under `ρ` iff any two inputs in the subcube of `ρ` give the same output. -/
theorem isConstAfter_iff_eq_of_agrees {f : (ι → Bool) → β} {ρ : PartialAssignment ι} :
    IsConstAfter f ρ ↔ ∀ x y : ι → Bool, ρ.Agrees x → ρ.Agrees y → f x = f y :=
  isConstAfter_iff_forall_agrees.trans
    ⟨fun ⟨_, hc⟩ x y hx hy => (hc x hx).trans (hc y hy).symm,
      fun h => ⟨f (ρ.fill fun _ => false), fun x hx => h x _ hx (ρ.agrees_fill _)⟩⟩

/-- Constant collapse is upward-closed under `PartialAssignment.Extends`. -/
theorem IsConstAfter.of_extends {f : (ι → Bool) → β} {ρ ρ' : PartialAssignment ι}
    (h : IsConstAfter f ρ) (hext : ρ'.Extends ρ) : IsConstAfter f ρ' :=
  let ⟨c, hc⟩ := isConstAfter_iff_forall_agrees.mp h
  isConstAfter_iff_forall_agrees.mpr ⟨c, fun x hx => hc x (hext.agrees hx)⟩

/-- Sequential composition law for constant collapse. -/
theorem isConstAfter_restrictFn_iff {f : (ι → Bool) → β} {ρ₁ ρ₂ : PartialAssignment ι} :
    IsConstAfter (restrictFn f ρ₁) ρ₂ ↔ IsConstAfter f (ρ₁.comp ρ₂) := by
  simp [IsConstAfter]

/-- Fixing every coordinate on which `f` depends forces `f` to a constant. -/
theorem isConstAfter_of_dependsOn_isSome {f : (ι → Bool) → β} {S : Set ι}
    (hf : DependsOn f S) {ρ : PartialAssignment ι} (hS : ∀ i ∈ S, (ρ i).isSome) :
    IsConstAfter f ρ :=
  ⟨f (ρ.fill fun _ => false), fun _ => dependsOn_restrictFn hf ρ fun i ⟨hi, (hnone : ρ i = none)⟩ =>
    absurd (hS i hi) (by simp [hnone])⟩

/-- Over finitely many coordinates, `f` collapses to a constant under `ρ` iff the restricted
function has decision-tree complexity `0`. -/
theorem isConstAfter_iff_decisionTree_complexity_eq_zero [Finite ι] {f : (ι → Bool) → β}
    {ρ : PartialAssignment ι} :
    IsConstAfter f ρ ↔ DecisionTree.complexity (restrictFn f ρ) = 0 :=
  ⟨fun ⟨c, hc⟩ => Nat.le_zero.mp
      (DecisionTree.complexity_le_depth (t := DecisionTree.leaf c) fun x => (hc x).symm),
    fun h0 =>
      match DecisionTree.exists_computes_depth_eq_complexity (restrictFn f ρ) with
      | ⟨.leaf c, ht, _⟩ => ⟨c, fun x => (ht x).symm⟩
      | ⟨.node _ _ _, _, hd⟩ => by simp [h0] at hd⟩

end Cslib.Circuits.Boolean

/-! ### Decision-tree restriction bridge -/

namespace Cslib.DecisionTree

open Cslib.BitString

variable {ι β : Type*}

/-- Restricting a decision tree by the empty partial assignment leaves it unchanged. -/
@[simp] theorem restrict_empty (t : DecisionTree ι β) :
    t.restrict PartialAssignment.empty = t :=
  match t with
  | .leaf _ => rfl
  | .node _ t₀ t₁ => by simp [restrict, restrict_empty t₀, restrict_empty t₁]

/-- **Decision-tree syntactic composition law**: restricting a decision tree sequentially by `ρ₁`
and `ρ₂` equals restricting it by `ρ₁.comp ρ₂`. -/
theorem restrict_comp (t : DecisionTree ι β) (ρ₁ ρ₂ : PartialAssignment ι) :
    (t.restrict ρ₁).restrict ρ₂ = t.restrict (ρ₁.comp ρ₂) :=
  match t with
  | .leaf _ => rfl
  | .node i t₀ t₁ => by
    rcases h₁ : ρ₁ i with _ | _ | _
    · rcases h₂ : ρ₂ i with _ | _ | _ <;>
        simp [restrict, h₁, h₂, restrict_comp t₀, restrict_comp t₁]
    · simp [restrict, h₁, restrict_comp t₀]
    · simp [restrict, h₁, restrict_comp t₁]

/-- A restricted decision tree only queries coordinates left free by `ρ`. -/
theorem eq_none_of_mem_queries_restrict [DecidableEq ι] {ρ : PartialAssignment ι}
    {t : DecisionTree ι β} {x : ι → Bool} {i : ι} (hi : i ∈ (t.restrict ρ).queries x) :
    ρ i = none :=
  match t, hi with
  | .leaf _, hi => by simp [restrict] at hi
  | .node j t₀ t₁, hi => by
    rcases hρ : ρ j with _ | _ | _
    · simp only [restrict, hρ, queries_node, Finset.mem_insert] at hi
      rcases hi with rfl | hsub
      · exact hρ
      · cases hx : x j <;> exact eq_none_of_mem_queries_restrict (by simpa [hx] using hsub)
    · exact eq_none_of_mem_queries_restrict (by simpa [restrict, hρ] using hi)
    · exact eq_none_of_mem_queries_restrict (by simpa [restrict, hρ] using hi)

/-- Finite-domain form of `eq_none_of_mem_queries_restrict`: queried variables lie in `ρ.free`. -/
theorem queries_restrict_subset_free [Fintype ι] [DecidableEq ι] (ρ : PartialAssignment ι)
    (t : DecisionTree ι β) (x : ι → Bool) : (t.restrict ρ).queries x ⊆ ρ.free :=
  fun _ hi => PartialAssignment.mem_free.mpr (eq_none_of_mem_queries_restrict hi)

end Cslib.DecisionTree

/-! ### De Morgan formula restriction composition bridge -/

namespace Cslib.Circuits.Formula

open Cslib.BitString

variable {n : ℕ}

/-- **De Morgan formula syntactic composition law**: restricting a formula sequentially by `ρ₁`
and `ρ₂` equals restricting it by `ρ₁.comp ρ₂`. -/
theorem restrict_comp (F : Formula Boolean.signature n)
    (ρ₁ ρ₂ : PartialAssignment (Fin n)) :
    (F.restrict ρ₁).restrict ρ₂ = F.restrict (ρ₁.comp ρ₂) := by
  induction F with
  | input i => cases h₁ : ρ₁ i <;> simp [h₁]
  | gate op args ih =>
    cases op with
    | const _ => rfl
    | not =>
      rw [gate_not_eq, restrict_not, restrict_not, ← ih 0]
      have h0 := restrict_eq_const_or_isSimplified ρ₁ (args 0)
      have hnn : ∀ {H : Formula Boolean.signature n},
          ((∃ b, H = const b) ∨ H.IsSimplified) → H.mkNot.mkNot = H
        | _, .inl ⟨_, rfl⟩ => by simp
        | _, .inr hS => by cases hS <;> rfl
      generalize (args 0).restrict ρ₁ = G at h0 ⊢
      rcases h0 with ⟨_, rfl⟩ | hS
      · rfl
      · cases hS with
        | input _ | and _ _ | or _ _ => rfl
        | not_input _ | not_and _ _ | not_or _ _ =>
          simp only [restrict_not]
          exact (hnn (restrict_eq_const_or_isSimplified ρ₂ _)).symm
    | and =>
      rw [gate_and_eq, restrict_and, restrict_and, ← ih 0, ← ih 1]
      generalize (args 0).restrict ρ₁ = F₀, (args 1).restrict ρ₁ = G₀
      rcases eq_const_or_constValue?_eq_none F₀ with ⟨_ | _, rfl⟩ | hF <;>
        rcases eq_const_or_constValue?_eq_none G₀ with ⟨_ | _, rfl⟩ | hG <;>
        solve | simp | simp [mkAnd, hF, hG]
    | or =>
      rw [gate_or_eq, restrict_or, restrict_or, ← ih 0, ← ih 1]
      generalize (args 0).restrict ρ₁ = F₀, (args 1).restrict ρ₁ = G₀
      rcases eq_const_or_constValue?_eq_none F₀ with ⟨_ | _, rfl⟩ | hF <;>
        rcases eq_const_or_constValue?_eq_none G₀ with ⟨_ | _, rfl⟩ | hG <;>
        solve | simp | simp [mkOr, hF, hG]

/-- Restricting a De Morgan formula by the empty partial assignment is idempotent. -/
theorem restrict_empty_idem (F : Formula Boolean.signature n) :
    (F.restrict PartialAssignment.empty).restrict PartialAssignment.empty =
      F.restrict PartialAssignment.empty := by
  rw [restrict_comp, PartialAssignment.comp_empty]

end Cslib.Circuits.Formula

/-! ### CNF and DNF restriction bridges -/

namespace Cslib.Logic.PL

open Cslib.BitString

variable {V : Type*}

/-- Restricting a CNF formula by the empty partial assignment leaves it unchanged. -/
@[simp] theorem CNF.restrictBy_empty (φ : CNF V) :
    φ.restrictBy PartialAssignment.empty = φ := by
  simp [CNF.restrictBy, show (List.filter fun _ : Literal V => true) = id from funext fun _ => by
    simp]

/-- **CNF syntactic composition law**: restricting a CNF formula sequentially by `ρ₁` and `ρ₂`
equals restricting it by `ρ₁.comp ρ₂`. -/
theorem CNF.restrictBy_comp (φ : CNF V) (ρ₁ ρ₂ : PartialAssignment V) :
    (φ.restrictBy ρ₁).restrictBy ρ₂ = φ.restrictBy (ρ₁.comp ρ₂) := by
  unfold CNF.restrictBy
  rw [List.filter_map, List.map_map, List.filter_filter]
  congr 1
  · funext c
    simp only [Function.comp_apply, List.filter_filter]
    exact List.filter_congr fun l _ => by cases h₁ : ρ₁ l.1 <;> cases h₂ : ρ₂ l.1 <;> simp [h₁, h₂]
  · refine List.filter_congr fun c _ => ?_
    rw [Bool.eq_iff_iff, Bool.and_eq_true]
    simp only [Function.comp_apply, decide_eq_true_eq, List.mem_filter, and_imp]
    simp only [PartialAssignment.comp_apply]
    exact ⟨fun ⟨h₂, h₁⟩ l hl => by
        cases hρ₁ : ρ₁ l.1 with
        | none => simpa [hρ₁] using h₂ l hl hρ₁
        | some _ => simpa [hρ₁] using h₁ l hl,
      fun h => ⟨fun l hl hnone => by simpa [hnone] using h l hl,
        fun l hl h' => h l hl (by simp [h'])⟩⟩

/-- Syntactic restriction of a DNF formula by a partial assignment `ρ`: terms falsified by `ρ`
(containing a literal `(v, b)` with `ρ v = some (!b)`) are dropped, and literals on variables
fixed by `ρ` are removed from the remaining terms. Dual to `CNF.restrictBy`
(`DNF.negate_restrictBy`). -/
@[expose] def DNF.restrictBy (φ : DNF V) (ρ : PartialAssignment V) : DNF V :=
  (φ.filter fun t => decide (∀ l ∈ t, ρ l.1 ≠ some (!l.2))).map
    (List.filter fun l => decide (ρ l.1 = none))

/-- Membership characterization of `DNF.restrictBy`. -/
@[simp] theorem DNF.mem_restrictBy {φ : DNF V} {ρ : PartialAssignment V} {t : Term V} :
    t ∈ φ.restrictBy ρ ↔
      ∃ u ∈ φ, (∀ l ∈ u, ρ l.1 ≠ some (!l.2)) ∧ u.filter (fun l => decide (ρ l.1 = none)) = t := by
  simp [DNF.restrictBy, and_assoc]

/-- **De Morgan duality for restriction (DNF to CNF)**: negating a restricted DNF equals
restricting its negated CNF. -/
theorem DNF.negate_restrictBy (φ : DNF V) (ρ : PartialAssignment V) :
    (φ.restrictBy ρ).negate = φ.negate.restrictBy ρ := by
  unfold DNF.restrictBy CNF.restrictBy DNF.negate Term.negate
  rw [List.filter_map, List.map_map, List.map_map]
  exact congrArg₂ List.map (funext fun _ => by simp [Function.comp_def, List.filter_map])
    (List.filter_congr fun _ _ => by simp [Function.comp_apply, and_comm])

/-- **De Morgan duality for restriction (CNF to DNF)**: negating a restricted CNF equals
restricting its negated DNF. -/
theorem CNF.negate_restrictBy (φ : CNF V) (ρ : PartialAssignment V) :
    (φ.restrictBy ρ).negate = φ.negate.restrictBy ρ := by
  simpa [CNF.negate_negate] using (congrArg CNF.negate (DNF.negate_restrictBy φ.negate ρ)).symm

/-- **Semantic evaluation of `DNF.restrictBy`**: evaluating `φ.restrictBy ρ` on `x` equals
evaluating `φ` on `ρ.fill x`. -/
@[simp] theorem DNF.eval_restrictBy_fill (φ : DNF V) (ρ : PartialAssignment V) (x : V → Bool) :
    (φ.restrictBy ρ).eval x = φ.eval (ρ.fill x) :=
  Bool.not_inj (by
    simpa [← DNF.negate_restrictBy] using CNF.eval_restrictBy_fill (φ := φ.negate) (ρ := ρ) x)

/-- Restricting a DNF formula by the empty partial assignment leaves it unchanged. -/
@[simp] theorem DNF.restrictBy_empty (φ : DNF V) :
    φ.restrictBy PartialAssignment.empty = φ := by
  simpa [CNF.restrictBy_empty] using
    congrArg CNF.negate (DNF.negate_restrictBy φ PartialAssignment.empty)

/-- **DNF syntactic composition law**: restricting a DNF sequentially by `ρ₁` and `ρ₂` equals
restricting it by `ρ₁.comp ρ₂`. -/
theorem DNF.restrictBy_comp (φ : DNF V) (ρ₁ ρ₂ : PartialAssignment V) :
    (φ.restrictBy ρ₁).restrictBy ρ₂ = φ.restrictBy (ρ₁.comp ρ₂) := by
  have h : ((φ.restrictBy ρ₁).restrictBy ρ₂).negate = (φ.restrictBy (ρ₁.comp ρ₂)).negate := by
    simp only [DNF.negate_restrictBy, CNF.restrictBy_comp]
  simpa only [DNF.negate_negate] using congrArg CNF.negate h

/-- Every literal remaining in `φ.restrictBy ρ` lies on a coordinate left free by `ρ`. -/
theorem DNF.eq_none_of_mem_restrictBy {φ : DNF V} {ρ : PartialAssignment V} {t : Term V}
    (ht : t ∈ φ.restrictBy ρ) {l : Literal V} (hl : l ∈ t) : ρ l.1 = none := by
  obtain ⟨u, -, -, rfl⟩ := DNF.mem_restrictBy.mp ht
  exact of_decide_eq_true (List.mem_filter.mp hl).2

/-- Restriction does not increase the number of terms in a DNF. -/
theorem DNF.length_restrictBy_le (φ : DNF V) (ρ : PartialAssignment V) :
    (φ.restrictBy ρ).length ≤ φ.length :=
  (List.length_map _).trans_le (List.length_filter_le _ _)

/-- Restriction does not increase term width in a DNF. -/
theorem DNF.length_le_of_mem_restrictBy {φ : DNF V} {ρ : PartialAssignment V} {k : ℕ}
    (hlen : ∀ t ∈ φ, t.length ≤ k) : ∀ t ∈ φ.restrictBy ρ, t.length ≤ k := fun _ ht => by
  obtain ⟨u, hu, -, rfl⟩ := DNF.mem_restrictBy.mp ht
  exact (List.length_filter_le _ _).trans (hlen u hu)

/-- Restriction preserves variable-nodup terms in a DNF. -/
theorem DNF.nodup_of_mem_restrictBy {φ : DNF V} {ρ : PartialAssignment V}
    (hnd : ∀ t ∈ φ, (t.map Prod.fst).Nodup) :
    ∀ t ∈ φ.restrictBy ρ, (t.map Prod.fst).Nodup := fun _ ht => by
  obtain ⟨u, hu, -, rfl⟩ := DNF.mem_restrictBy.mp ht
  exact ((List.filter_sublist (l := u)).map Prod.fst).nodup (hnd u hu)

/-- If restricting `φ` by `ρ` produces an empty surviving term, `φ` collapses to constant `true`. -/
theorem DNF.isConstAfter_of_nil_mem_restrictBy {φ : DNF V} {ρ : PartialAssignment V}
    (h : [] ∈ φ.restrictBy ρ) :
    Circuits.Boolean.IsConstAfter (fun x => φ.eval x) ρ :=
  ⟨true, fun x => by
    rw [Circuits.Boolean.restrictFn_apply, ← DNF.eval_restrictBy_fill]
    exact (DNF.eval_eq_true_iff x _).mpr ⟨[], h, rfl⟩⟩

end Cslib.Logic.PL
