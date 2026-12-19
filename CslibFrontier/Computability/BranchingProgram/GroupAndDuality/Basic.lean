/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import CslibFrontier.Computability.BranchingProgram.PolyLength
public import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Tactic.Group

/-!
# Core group branching-program predicates, normalization, and external restriction

Foundational definitions and Lemma 0 for general two-branch group branching programs over any
finite or infinite group `G`, reusing `Cslib.BranchingPrograms.MonoidProgram`:

* `readCount`, `sum_readCount_eq_length`: per-coordinate read counts and total length identity.
* `TwoBranchStep`, `ofTwoBranchList`: raw two-branch instructions and conversion to
  `MonoidProgram`.
* `andFn`, `norFn`, `orFn`, `SeparatesSubgroup`, `WeakDecides`: target Boolean functions,
  subgroup separation, weak decision, and the `comap (!·)` duality caveat
  (`weakDecides_comap_not_andFn_iff_norFn`).
* `IsNormalized`, `normalizeList`, `normalize`: Lemma 0 normalization pulling all false-branch
  factors to the right while preserving length and exact read counts.
* `extendTrue`, `restrictEmbed`: pinning external coordinates outside an injective
  `e : Fin k → Fin n` to `true`, normalizing, and dropping the resulting constant steps.

## Main definitions

* `Cslib.BranchingPrograms.GroupAndDuality.readCount`: exact read count of a coordinate.
* `Cslib.BranchingPrograms.GroupAndDuality.TwoBranchStep`: raw two-branch group instruction.
* `Cslib.BranchingPrograms.GroupAndDuality.ofTwoBranchList`: conversion to `MonoidProgram`.
* `Cslib.BranchingPrograms.GroupAndDuality.SeparatesSubgroup`: subgroup separation predicate.
* `Cslib.BranchingPrograms.GroupAndDuality.WeakDecides`: weak decision with reject element `1`.
* `Cslib.BranchingPrograms.GroupAndDuality.IsNormalized`: all false branches equal `1`.
* `Cslib.BranchingPrograms.GroupAndDuality.normalize`: Lemma 0 program normalization.
* `Cslib.BranchingPrograms.GroupAndDuality.extendTrue`: extension by pinning outside coordinates
  to `true`.
* `Cslib.BranchingPrograms.GroupAndDuality.restrictEmbed`: normalized coordinate restriction along
  an injection.

## Main results

* `Cslib.BranchingPrograms.GroupAndDuality.sum_readCount_eq_length`: sum of read counts equals
  program length.
* `Cslib.BranchingPrograms.GroupAndDuality.weakDecides_comap_not_andFn_iff_norFn`: branch-flipping
  converts `ANDₙ` weak decision to `NORₙ` (not `ORₙ`).
* `Cslib.BranchingPrograms.GroupAndDuality.eval_eq_eval_normalize_mul`: Lemma 0 evaluation
  factorization.
* `Cslib.BranchingPrograms.GroupAndDuality.eval_restrictEmbed`: restriction evaluation
  factorization.
* `Cslib.BranchingPrograms.GroupAndDuality.separatesSubgroup_restrictEmbed_andFn`: restriction
  preserves `AND` subgroup separation.
-/

@[expose] public section

namespace Cslib.BranchingPrograms.GroupAndDuality

open Cslib.BranchingPrograms

/-! ### Read counts and raw two-branch programs -/

/-- Exact read count of coordinate `i` in a `MonoidProgram`. -/
def readCount {ι α M : Type*} [DecidableEq ι] (P : MonoidProgram ι α M) (i : ι) : ℕ :=
  (P.toList.map Instruction.var).count i

@[simp] theorem readCount_one {ι α M : Type*} [DecidableEq ι] (i : ι) :
    readCount (1 : MonoidProgram ι α M) i = 0 := rfl

@[simp] theorem readCount_of {ι α M : Type*} [DecidableEq ι] (I : Instruction ι α M) (i : ι) :
    readCount (FreeMonoid.of I) i = if I.var = i then 1 else 0 := by
  simp only [readCount, FreeMonoid.toList_of, List.map_cons, List.map_nil, List.count_cons,
    List.count_nil, Nat.zero_add, beq_iff_eq]

@[simp] theorem readCount_mul {ι α M : Type*} [DecidableEq ι]
    (P Q : MonoidProgram ι α M) (i : ι) :
    readCount (P * Q) i = readCount P i + readCount Q i := by
  simp only [readCount, FreeMonoid.toList_mul, List.map_append, List.count_append]

@[simp] theorem readCount_inv {ι α G : Type*} [DecidableEq ι] [Group G]
    (P : MonoidProgram ι α G) (i : ι) :
    readCount P.inv i = readCount P i := by
  simp only [readCount, MonoidProgram.toList_inv, List.map_reverse, List.count_reverse,
    List.map_map]
  rfl

@[simp] theorem readCount_map {ι α M N : Type*} [DecidableEq ι] [Monoid M] [Monoid N]
    (φ : M →* N) (P : MonoidProgram ι α M) (i : ι) :
    readCount (P.map φ) i = readCount P i := by
  simp only [readCount, MonoidProgram.map, FreeMonoid.toList_map, List.map_map]
  rfl

@[simp] theorem readCount_comap {ι α β M : Type*} [DecidableEq ι]
    (g : β → α) (P : MonoidProgram ι α M) (i : ι) :
    readCount (P.comap g) i = readCount P i := by
  simp only [readCount, MonoidProgram.comap, FreeMonoid.toList_map, List.map_map]
  rfl

/-- Sum of variable read counts equals total program length. -/
theorem sum_readCount_eq_length {ι α M : Type*} [DecidableEq ι] [Fintype ι]
    (P : MonoidProgram ι α M) : ∑ i : ι, readCount P i = P.toList.length := by
  let l := P.toList.map Instruction.var
  have hsub : ∑ i : ι, l.count i = ∑ i ∈ l.toFinset, l.count i :=
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      List.count_eq_zero.mpr (by simpa [List.mem_toFinset] using hi)).symm
  simpa only [readCount, l, List.length_map] using hsub.trans (List.sum_toFinset_count_eq_length l)

/-- A raw two-branch group instruction `(var, onTrue, onFalse)`. -/
structure TwoBranchStep (ι G : Type*) where
  /-- Input coordinate read. -/
  var : ι
  /-- Group element chosen when `x var = true`. -/
  onTrue : G
  /-- Group element chosen when `x var = false`. -/
  onFalse : G

/-- Convert a list of raw two-branch instructions into a canonical `MonoidProgram` of identical
length and evaluation (converse to `Instruction.cond_var_select`). -/
def ofTwoBranchList {ι G : Type*} (steps : List (TwoBranchStep ι G)) : MonoidProgram ι Bool G :=
  FreeMonoid.ofList (steps.map fun s => Instruction.cond s.var s.onTrue s.onFalse)

@[simp] theorem length_ofTwoBranchList {ι G : Type*} (steps : List (TwoBranchStep ι G)) :
    (ofTwoBranchList steps).toList.length = steps.length := by
  simp [ofTwoBranchList]

theorem eval_ofTwoBranchList {ι G : Type*} [Monoid G] (steps : List (TwoBranchStep ι G))
    (x : ι → Bool) :
    (ofTwoBranchList steps).eval x =
      (steps.map fun s => if x s.var then s.onTrue else s.onFalse).prod := by
  simp only [ofTwoBranchList, MonoidProgram.eval_eq_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  dsimp only [Function.comp_apply, Instruction.eval_cond]
  cases x s.var <;> rfl

/-! ### Boolean target functions and decision predicates -/

/-- The `n`-ary Boolean conjunction `ANDₙ(x) = true ↔ ∀ i, x i = true`. -/
def andFn (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (∀ i : Fin n, x i = true)

/-- The `n`-ary Boolean NOR `NORₙ(x) = true ↔ ∀ i, x i = false`. -/
def norFn (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (∀ i : Fin n, x i = false)

/-- The `n`-ary Boolean OR `ORₙ(x) = true ↔ ∃ i, x i = true`. -/
def orFn (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (∃ i : Fin n, x i = true)

/-- A group program `P` *separates `f` via a subgroup `H ≤ G`* if `P.eval x ∈ H ↔ f x = false`. -/
def SeparatesSubgroup {ι α G : Type*} [Group G] (P : MonoidProgram ι α G) (H : Subgroup G)
    (f : (ι → α) → Bool) : Prop :=
  ∀ x, P.eval x ∈ H ↔ f x = false

/-- A group program `P` *weakly decides `f`* (reject element `1`) if
`P.eval x = 1 ↔ f x = false`. -/
def WeakDecides {ι α G : Type*} [Group G] (P : MonoidProgram ι α G)
    (f : (ι → α) → Bool) : Prop :=
  ∀ x, P.eval x = 1 ↔ f x = false

/-- `SeparatesSubgroup` is equivalent to canonical `MonoidProgram.Decides` with accepting set
`(H : Set G)ᶜ`. -/
theorem separatesSubgroup_iff_decides {ι α G : Type*} [Group G] (P : MonoidProgram ι α G)
    (H : Subgroup G) (f : (ι → α) → Bool) :
    SeparatesSubgroup P H f ↔ P.Decides (H : Set G)ᶜ f := by
  constructor <;> intro h x <;> have hx := h x <;> cases hf : f x <;> simp_all

/-- `WeakDecides` is the special case `H = ⊥` of `SeparatesSubgroup`. -/
theorem weakDecides_iff_separatesSubgroup_bot {ι α G : Type*} [Group G]
    (P : MonoidProgram ι α G) (f : (ι → α) → Bool) :
    WeakDecides P f ↔ SeparatesSubgroup P ⊥ f := by
  simp only [WeakDecides, SeparatesSubgroup, Subgroup.mem_bot]

/-- `WeakDecides` is equivalent to canonical `MonoidProgram.Decides` with accepting set `{1}ᶜ`. -/
theorem weakDecides_iff_decides {ι α G : Type*} [Group G] (P : MonoidProgram ι α G)
    (f : (ι → α) → Bool) :
    WeakDecides P f ↔ P.Decides ({1} : Set G)ᶜ f := by
  rw [weakDecides_iff_separatesSubgroup_bot, separatesSubgroup_iff_decides, Subgroup.coe_bot]

/-- Every `σ`-computing program (`σ ≠ 1`) weakly decides `f`. -/
theorem computes_imp_weakDecides {ι α G : Type*} [Group G] {P : MonoidProgram ι α G}
    {σ : G} {f : (ι → α) → Bool} (hP : P.Computes σ f) (hσ : σ ≠ 1) :
    WeakDecides P f := fun x => by
  rw [hP x]
  cases hf : f x <;> simp [hσ]

/-- **Weak-decision duality caveat:** flipping every instruction's branch (`comap (!·)`) converts
weak decision of `ANDₙ` to weak decision of `NORₙ` (not `ORₙ`). -/
theorem weakDecides_comap_not_andFn_iff_norFn {n : ℕ} {G : Type*} [Group G]
    (P : MonoidProgram (Fin n) Bool G) :
    WeakDecides (P.comap (!·)) (norFn n) ↔ WeakDecides P (andFn n) := by
  have heq : ∀ x : Fin n → Bool, norFn n x = andFn n (fun i => !x i) := fun x => by
    simp [norFn, andFn]
  constructor
  · intro h x
    simpa only [MonoidProgram.eval_comap, Function.comp_def, Bool.not_not, heq] using
      h (fun i => !x i)
  · intro h x
    rw [MonoidProgram.eval_comap, heq x]
    exact h (fun i => !x i)

/-! ### Lemma 0: Normalization -/

/-- A Boolean group program is *normalized* if every instruction selects `1` on `false`. -/
def IsNormalized {ι G : Type*} [Group G] (P : MonoidProgram ι Bool G) : Prop :=
  ∀ I ∈ P.toList, I.select false = 1

/-- Prefix-product helper for Lemma 0 normalization. -/
def normalizeList {ι G : Type*} [Group G] (pref : G) :
    List (Instruction ι Bool G) → List (Instruction ι Bool G)
  | [] => []
  | I :: rest =>
    let h := I.select false
    let k := pref * (I.select true * h⁻¹) * pref⁻¹
    Instruction.cond I.var k 1 :: normalizeList (pref * h) rest

private theorem map_var_normalizeList {ι G : Type*} [Group G] (pref : G)
    (l : List (Instruction ι Bool G)) :
    (normalizeList pref l).map Instruction.var = l.map Instruction.var := by
  induction l generalizing pref with
  | nil => rfl
  | cons I rest ih => simp only [normalizeList, List.map_cons, Instruction.cond_var, ih]

private theorem isNormalized_normalizeList {ι G : Type*} [Group G] (pref : G)
    (l : List (Instruction ι Bool G)) :
    ∀ I ∈ normalizeList pref l, I.select false = 1 := by
  induction l generalizing pref with
  | nil =>
    intro _ h
    cases h
  | cons I rest ih =>
    intro J hJ
    rcases List.mem_cons.mp hJ with rfl | hrest
    · rfl
    · exact ih (pref * I.select false) J hrest

private theorem eval_normalizeList {ι G : Type*} [Group G] (pref : G)
    (l : List (Instruction ι Bool G)) (x : ι → Bool) :
    pref * (l.map (·.eval x)).prod =
      ((normalizeList pref l).map (·.eval x)).prod *
        (pref * (l.map (·.eval (fun _ => false))).prod) := by
  induction l generalizing pref with
  | nil => simp [normalizeList]
  | cons I rest ih =>
    simp only [normalizeList, List.map_cons, List.prod_cons, Instruction.eval_cond]
    have hstep := ih (pref * I.select false)
    have hI0 : I.eval (fun _ => false) = I.select false := rfl
    cases hx : x I.var
    · have hI : I.eval x = I.select false := by simp [Instruction.eval, hx]
      simp only [Bool.cond_false, one_mul, hI, hI0]
      rw [← mul_assoc pref (I.select false), hstep, mul_assoc pref (I.select false)]
    · have hI : I.eval x = I.select true := by simp [Instruction.eval, hx]
      simp only [Bool.cond_true, hI, hI0]
      calc pref * (I.select true * (rest.map (·.eval x)).prod)
          = (pref * (I.select true * (I.select false)⁻¹) * pref⁻¹) *
              (pref * I.select false * (rest.map (·.eval x)).prod) := by group
        _ = (pref * (I.select true * (I.select false)⁻¹) * pref⁻¹) *
              (((normalizeList (pref * I.select false) rest).map (·.eval x)).prod *
                (pref * I.select false * (rest.map (·.eval (fun _ => false))).prod)) := by
            rw [hstep]
        _ = _ := by group

/-- **Lemma 0 (Normalization):** pull all false-branch factors to the right, producing a
normalized program with identical length and exact variable read counts. -/
def normalize {ι G : Type*} [Group G] (P : MonoidProgram ι Bool G) : MonoidProgram ι Bool G :=
  FreeMonoid.ofList (normalizeList 1 P.toList)

theorem isNormalized_normalize {ι G : Type*} [Group G] (P : MonoidProgram ι Bool G) :
    IsNormalized (normalize P) :=
  isNormalized_normalizeList 1 P.toList

theorem readCount_normalize {ι G : Type*} [DecidableEq ι] [Group G]
    (P : MonoidProgram ι Bool G) (i : ι) :
    readCount (normalize P) i = readCount P i := by
  simp only [readCount, normalize, FreeMonoid.toList_ofList, map_var_normalizeList]

theorem length_normalize {ι G : Type*} [Group G] (P : MonoidProgram ι Bool G) :
    (normalize P).toList.length = P.toList.length := by
  have := congrArg List.length (map_var_normalizeList 1 P.toList)
  simpa only [normalize, FreeMonoid.toList_ofList, List.length_map] using this

theorem eval_eq_eval_normalize_mul {ι G : Type*} [Group G] (P : MonoidProgram ι Bool G)
    (x : ι → Bool) :
    P.eval x = (normalize P).eval x * P.eval (fun _ => false) := by
  simpa only [MonoidProgram.eval_eq_prod, normalize, FreeMonoid.toList_ofList, one_mul] using
    eval_normalizeList 1 P.toList x

theorem eval_allFalse_of_isNormalized {ι G : Type*} [Group G] {P : MonoidProgram ι Bool G}
    (hN : IsNormalized P) : P.eval (fun _ => false) = 1 := by
  rw [MonoidProgram.eval_eq_prod]
  refine List.prod_eq_one fun g hg => ?_
  obtain ⟨I, hI, rfl⟩ := List.mem_map.mp hg
  exact hN I hI

theorem eval_congr_of_readCount_zero {ι α M : Type*} [DecidableEq ι] [Monoid M]
    {P : MonoidProgram ι α M} {x y : ι → α}
    (h : ∀ i, readCount P i ≠ 0 → x i = y i) : P.eval x = P.eval y :=
  MonoidProgram.eval_congr fun I hI => h I.var <| by
    rw [readCount, ne_eq, List.count_eq_zero]
    exact fun hnot => hnot (List.mem_map_of_mem hI)

/-! ### External coordinate restriction along an injection -/

/-- Extend an assignment `y : Fin k → Bool` along an injective map `e : Fin k → Fin n` by pinning
every coordinate outside `Set.range e` to `true`. -/
def extendTrue {k n : ℕ} (e : Fin k → Fin n) (y : Fin k → Bool) (i : Fin n) : Bool :=
  match (List.finRange k).find? (fun j => decide (e j = i)) with
  | some j => y j
  | none => true

private theorem find?_finRange_eq_some {k n : ℕ} {e : Fin k → Fin n} (he : Function.Injective e)
    {i : Fin n} {j : Fin k} :
    (List.finRange k).find? (fun j' => decide (e j' = i)) = some j ↔ e j = i := by
  constructor
  · intro hf
    simpa only [decide_eq_true_eq] using List.find?_some hf
  · rintro rfl
    cases hf : (List.finRange k).find? (fun j' => decide (e j' = e j)) with
    | none =>
      have hnone := List.find?_eq_none.mp hf j (List.mem_finRange j)
      simp at hnone
    | some j' =>
      have hsome : e j' = e j := by simpa only [decide_eq_true_eq] using List.find?_some hf
      rw [he hsome]

private theorem find?_finRange_eq_none {k n : ℕ} {e : Fin k → Fin n} {i : Fin n} :
    (List.finRange k).find? (fun j => decide (e j = i)) = none ↔ ∀ j, e j ≠ i := by
  simp only [List.find?_eq_none, List.mem_finRange, true_implies, decide_eq_true_eq]

/-- Evaluating `extendTrue e y` at an image coordinate `e j` recovers `y j`. -/
theorem extendTrue_apply {k n : ℕ} {e : Fin k → Fin n} (he : Function.Injective e)
    (y : Fin k → Bool) (j : Fin k) : extendTrue e y (e j) = y j := by
  simp only [extendTrue, (find?_finRange_eq_some he).mpr rfl]

private theorem extendTrue_eq_true_of_not_mem {k n : ℕ} {e : Fin k → Fin n}
    (y : Fin k → Bool) {i : Fin n} (hi : ∀ j, e j ≠ i) : extendTrue e y i = true := by
  simp only [extendTrue, find?_finRange_eq_none.mpr hi]

/-- Restrict a group program along an injective coordinate map `e : Fin k → Fin n` by fixing
all external coordinates (`∉ range e`) to `true`, normalizing, and dropping the resulting
identity-factor constant instructions (exact read counts on `e` are preserved!). -/
def restrictEmbed {k n : ℕ} {G : Type*} [Group G] (e : Fin k → Fin n)
    (P : MonoidProgram (Fin n) Bool G) : MonoidProgram (Fin k) Bool G :=
  let pinStep (I : Instruction (Fin n) Bool G) : Instruction (Fin n) Bool G :=
    match (List.finRange k).find? (fun j => decide (e j = I.var)) with
    | some _ => I
    | none => Instruction.const I.var (I.select true)
  let pinned : List (Instruction (Fin n) Bool G) := P.toList.map pinStep
  let normed : List (Instruction (Fin n) Bool G) := normalizeList 1 pinned
  let kept : List (Instruction (Fin k) Bool G) :=
    normed.filterMap fun I =>
      ((List.finRange k).find? (fun j => decide (e j = I.var))).map fun j =>
        ⟨j, I.select⟩
  FreeMonoid.ofList kept

theorem isNormalized_restrictEmbed {k n : ℕ} {G : Type*} [Group G] (e : Fin k → Fin n)
    (P : MonoidProgram (Fin n) Bool G) : IsNormalized (restrictEmbed e P) := by
  intro J hJ
  simp only [restrictEmbed, FreeMonoid.toList_ofList, List.mem_filterMap] at hJ
  obtain ⟨I, hI, hmap⟩ := hJ
  obtain ⟨j, _, rfl⟩ := Option.map_eq_some_iff.mp hmap
  exact isNormalized_normalizeList 1 _ I hI

private theorem count_filterMap_embed {k n : ℕ} {G : Type*} {e : Fin k → Fin n}
    (he : Function.Injective e) (l : List (Instruction (Fin n) Bool G)) (j : Fin k) :
    ((l.filterMap fun I =>
      ((List.finRange k).find? (fun j' => decide (e j' = I.var))).map fun j' =>
        (⟨j', I.select⟩ : Instruction (Fin k) Bool G)).map Instruction.var).count j =
      (l.map Instruction.var).count (e j) := by
  induction l with
  | nil => rfl
  | cons I rest ih =>
    simp only [List.filterMap_cons, List.map_cons, List.count_cons, beq_iff_eq]
    cases hf : (List.finRange k).find? (fun j' => decide (e j' = I.var)) with
    | none =>
      have hne : I.var ≠ e j := (find?_finRange_eq_none.mp hf j).symm
      simp only [Option.map_none, ite_eq_right hne, Nat.add_zero, ih]
    | some j' =>
      have hsome : e j' = I.var := (find?_finRange_eq_some he).mp hf
      have hiff : I.var = e j ↔ j' = j := by rw [← hsome, he.eq_iff]
      simp only [Option.map_some, List.map_cons, List.count_cons, beq_iff_eq, hiff, ih]

theorem readCount_restrictEmbed {k n : ℕ} {G : Type*} [Group G] {e : Fin k → Fin n}
    (he : Function.Injective e) (P : MonoidProgram (Fin n) Bool G) (j : Fin k) :
    readCount (restrictEmbed e P) j = readCount P (e j) := by
  have hpin_var : (P.toList.map (fun I =>
      match (List.finRange k).find? (fun j' => decide (e j' = I.var)) with
      | some _ => I
      | none => Instruction.const I.var (I.select true))).map Instruction.var =
      P.toList.map Instruction.var := by
    rw [List.map_map]
    refine List.map_congr_left fun I _ => ?_
    dsimp only [Function.comp_apply]
    cases (List.finRange k).find? (fun j' => decide (e j' = I.var)) <;> rfl
  simp only [readCount, restrictEmbed, FreeMonoid.toList_ofList]
  rw [count_filterMap_embed he, map_var_normalizeList, hpin_var]

private theorem eval_filterMap_normalizeList {k n : ℕ} {G : Type*} [Group G] {e : Fin k → Fin n}
    (he : Function.Injective e) (y : Fin k → Bool) (pref : G)
    (l : List (Instruction (Fin n) Bool G))
    (hconst : ∀ I ∈ l, (List.finRange k).find? (fun j => decide (e j = I.var)) = none →
      I.select true = I.select false) :
    ((normalizeList pref l).map (·.eval (extendTrue e y))).prod =
      (((normalizeList pref l).filterMap fun I =>
        ((List.finRange k).find? (fun j => decide (e j = I.var))).map fun j =>
          (⟨j, I.select⟩ : Instruction (Fin k) Bool G)).map (·.eval y)).prod := by
  induction l generalizing pref with
  | nil => rfl
  | cons I rest ih =>
    have ih' := ih (pref * I.select false) fun J hJ => hconst J (List.mem_cons_of_mem I hJ)
    simp only [normalizeList, List.map_cons, List.prod_cons, List.filterMap_cons,
      Instruction.cond_var]
    cases hf : (List.finRange k).find? (fun j => decide (e j = I.var)) with
    | none =>
      have heq := hconst I List.mem_cons_self hf
      simp only [Option.map_none, Instruction.eval_cond, heq, mul_inv_cancel, mul_one,
        Bool.cond_self, one_mul, ih']
    | some j =>
      have hsome : e j = I.var := (find?_finRange_eq_some he).mp hf
      simp only [Option.map_some, List.map_cons, List.prod_cons, Instruction.eval_mk,
        Instruction.eval_cond, Instruction.cond_select, ← hsome, extendTrue_apply he, ih']

theorem eval_restrictEmbed {k n : ℕ} {G : Type*} [Group G] {e : Fin k → Fin n}
    (he : Function.Injective e) (P : MonoidProgram (Fin n) Bool G) (y : Fin k → Bool) :
    P.eval (extendTrue e y) =
      (restrictEmbed e P).eval y * P.eval (extendTrue e (fun _ => false)) := by
  let pinStep (I : Instruction (Fin n) Bool G) : Instruction (Fin n) Bool G :=
    match (List.finRange k).find? (fun j => decide (e j = I.var)) with
    | some _ => I
    | none => Instruction.const I.var (I.select true)
  have hpin_eval (z : Fin k → Bool) :
      P.eval (extendTrue e z) =
        ((P.toList.map pinStep).map (·.eval (extendTrue e z))).prod := by
    rw [MonoidProgram.eval_eq_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun I _ => ?_
    dsimp only [Function.comp_apply, pinStep]
    cases hf : (List.finRange k).find? (fun j => decide (e j = I.var)) with
    | some _ => rfl
    | none =>
      simp only [Instruction.eval, Instruction.const_select,
        extendTrue_eq_true_of_not_mem z (find?_finRange_eq_none.mp hf)]
  have hzero_eq : ((P.toList.map pinStep).map (·.eval (fun _ => false))).prod =
      ((P.toList.map pinStep).map (·.eval (extendTrue e (fun _ => false)))).prod := by
    congr 1
    refine List.map_congr_left fun I hI => ?_
    obtain ⟨J, _, rfl⟩ := List.mem_map.mp hI
    dsimp only [pinStep]
    cases hf : (List.finRange k).find? (fun j => decide (e j = J.var)) with
    | none => rfl
    | some j =>
      simp only [Instruction.eval, ← (find?_finRange_eq_some he).mp hf, extendTrue_apply he]
  rw [hpin_eval y, hpin_eval (fun _ => false)]
  have hnorm := eval_normalizeList 1 (P.toList.map pinStep) (extendTrue e y)
  simp only [one_mul] at hnorm
  rw [hnorm, hzero_eq]
  congr 1
  simp only [restrictEmbed, MonoidProgram.eval_eq_prod]
  refine eval_filterMap_normalizeList he y 1 (P.toList.map pinStep) fun I hI hnone => ?_
  obtain ⟨J, _, rfl⟩ := List.mem_map.mp hI
  dsimp only [pinStep] at hnone ⊢
  cases hf : (List.finRange k).find? (fun j => decide (e j = J.var)) with
  | none => rfl
  | some j => simp [hf] at hnone

theorem separatesSubgroup_restrictEmbed_andFn {k n : ℕ} {G : Type*} [Group G]
    (hk : 1 ≤ k) {e : Fin k → Fin n} (he : Function.Injective e)
    {P : MonoidProgram (Fin n) Bool G} {H : Subgroup G}
    (hP : SeparatesSubgroup P H (andFn n)) :
    SeparatesSubgroup (restrictEmbed e P) H (andFn k) := by
  have hpi : P.eval (extendTrue e (fun _ => false)) ∈ H := by
    rw [hP]
    simp only [andFn, decide_eq_false_iff_not, not_forall]
    refine ⟨e ⟨0, hk⟩, ?_⟩
    rw [extendTrue_apply he]
    decide
  intro y
  have hy := hP (extendTrue e y)
  rw [eval_restrictEmbed he P y, H.mul_mem_cancel_right hpi] at hy
  rw [hy]
  have hand : andFn n (extendTrue e y) = andFn k y := by
    simp only [andFn, decide_eq_decide]
    refine ⟨fun hall j => by simpa only [extendTrue_apply he] using hall (e j), fun hall i => ?_⟩
    by_cases hmem : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hmem
      rw [extendTrue_apply he]
      exact hall j
    · push Not at hmem
      exact extendTrue_eq_true_of_not_mem y hmem
  rw [hand]

end Cslib.BranchingPrograms.GroupAndDuality
