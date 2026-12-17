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
public import CslibFrontier.Computability.Circuit.Boolean.BarringtonA6D8
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Subgroup.Centralizer
import CslibFrontier.Foundations.GroupTheory.Perm.FiveCycle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Count
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic.Group

/-!
# Universal interior-exterior duality and TI-centralizer lower bounds for group `ANDₙ`

This module studies general two-branch group branching programs over **any finite or infinite
group `G`**, reusing the canonical `Cslib.BranchingPrograms.MonoidProgram (Fin n) Bool G`
(by `Instruction.cond_var_select`, every Boolean instruction is `Instruction.cond i g h`).

A program `P` **weakly decides** `f : (Fin n → Bool) → Bool` (with reject element `1`) when
`P.eval x = 1 ↔ f x = false` (`WeakDecides`), equivalently `P.Decides {1}ᶜ f`. More generally,
`P` **separates `f` via a subgroup `H ≤ G`** when `P.eval x ∈ H ↔ f x = false`
(`SeparatesSubgroup`), equivalently `P.Decides (H : Set G)ᶜ f`. Every `σ`-computing program
(`σ ≠ 1`) weakly decides `f`. Note the weak-decision duality caveat: flipping branches (`!·`)
maps `ANDₙ` to `NORₙ` (accepting only `0ⁿ`), **not** to `ORₙ`
(`weakDecides_comap_not_andFn_iff_norFn`).

## Main results

1. **Normalization and external restriction (`normalize`, `restrictEmbed`):**
   Every general two-branch program `P` writes `P.eval x = P.normalize.eval x * P.eval 0ⁿ`
   preserving length and every variable's read count, with all false branches equal to `1`.
   Pinning external coordinates outside an injective `e : Fin k → Fin n` to `true` turns their
   steps into constant instructions whose normalized factor is `1`, so dropping those external
   constant steps preserves evaluation and the exact read counts on `e`.
2. **Lemma 1 (`subgroup_readOne_unique`):** if `u` separates ANDₘ via H ≤ G, then
   every variable is read at least once and at most one variable is read exactly once.
3. **Lemma 2 (`interior_exterior_duality`, Universal Interior-Exterior Duality):**
   if P weakly decides AND_{m+1} (m ≥ 1) over any (finite or infinite) group G and
   `readCount P i₀ = 2` (with arbitrary distinct raw branch elements g₁, g₂ and arbitrary hₜ),
   splitting normalized P at i₀ gives u₁, a, u₂, a⁻¹, u₃ with a ≠ 1,
   u₂(y) = u₁(y)⁻¹ * u₃(y)⁻¹ identically, and **both** u₂ and u_out := u₁.inv * u₃.inv
   separating ANDₘ via `Subgroup.centralizer {a}`, with read counts summing to `readCount P`.
4. **Theorem W4a (attributed to [CookMertz2022], primary PDF pending):**
   for any group G (finite or infinite) and any P weakly deciding ANDₙ:
   * `two_le_readCount_of_weakDecides_andFn`: for n ≥ 2, every variable has read count at least 2.
   * `four_mul_sub_four_le_length_of_readCount_eq_two`, `card_readCount_eq_two_le_two`: for n ≥ 2,
     if some variable has read count 2 then |P| ≥ 4n - 4, and at most 2 variables have read
     count 2.
   * `three_mul_le_length_of_weakDecides_andFn`: for n ≥ 4, |P| ≥ 3n.
   * `eight_le_length_of_weakDecides_and3`, `twelve_le_length_of_weakDecides_and4`,
     `exact_min_length_and4_s5`, `exact_min_length_and4_a6`: L_G^{weak}(AND₃) ≥ 8 and
     L_G^{weak}(AND₄) ≥ 12 for every group G, with exact
     L_{S₅}^{weak}(AND₄) = L_{A₆}^{weak}(AND₄) = 12 (so min_G L_G^{weak}(AND₄) = 12),
     witnessed in S₅ by `s5And4Witness` (output 3-cycle (0 4 2)) and in A₆ by
     `a6And4UnitProg` (every non-identity letter in C_{2,2}).
   *Attribution gate:* secondary summaries of J. Cook and I. Mertz, *Trading Time and Space in
   Catalytic Branching Programs*, CCC 2022, LIPIcs 234:8:1-8:21, DOI 10.4230/LIPIcs.CCC.2022.8
   (ECCC TR22-026) [CookMertz2022], report [3n, 4n - 4] permutation-BP length bounds and a
   read-< 3 4n - 4 bound for ANDₙ (by Cayley's theorem every finite group embeds in S_{|G|}).
   No priority is claimed for W4a's numeric bounds pending direct primary-PDF inspection of
   [CookMertz2022].
5. **Lemma W4-TI & Theorem W4b (TI-centralizer upgrade):**
   * `IsCAGroup.isTICentralizerGroup`: every CA-group (finite or infinite) is a TI-centralizer
     group.
   * `IsTISubgroup.mem_normalizer_of_conj`: bidirectional g and g⁻¹ TI normalizer step valid over
     infinite groups with no finiteness assumption, aligned with Mathlib's `Subgroup.normalizer`.
   * `not_separatesSubgroup_and3_of_ti_profile_122`,
     `not_eq_branches_of_separatesSubgroup_and3_profile_122`: no program with read counts
     (1, 2, 2) separates AND₃ via a TI subgroup H ≤ G. Constant-step precision note:
     dropping constant steps produced by restricting *external* variables preserves (1, 2, 2);
     if one of y₁, y₂, y₃'s *own* steps satisfies gₜ = hₜ (kₜ = 1), dropping it strictly lowers
     that variable's read count (0 for y₁ or ≤ 1 for y₂, y₃), contradicting Lemma 1.
   * `six_mul_sub_ten_le_length_of_ti_q_eq_two`, `four_mul_sub_two_le_length_of_ti_q_eq_one`,
     `four_mul_sub_two_le_length_of_ti_readCount_eq_two`,
     `fourteen_le_length_of_ti_and4_readCount_eq_two`, `exact_min_length_and4_read2_a5`: in any
     TI-centralizer group G (n ≥ 4), setting q = |{i | readCount P i = 2}|, q = 2 implies
     |P| ≥ 6n - 10, q = 1 implies |P| ≥ 4n - 2, and at n = 4, min_i r_i = 2 implies |P| ≥ 14,
     matched tightly by the concrete length-14 A₅ witness `a5And4Witness` (readCount 2 = 2).
   * `isCAGroup_perm3`, `isCAGroup_alternating4`, `isCAGroup_alternating5`,
     `isTICentralizerGroup_perm3`, `isTICentralizerGroup_alternating4`,
     `isTICentralizerGroup_alternating5`: S₃, A₄, and A₅ are CA-groups and TI-centralizer groups.
6. **Proposition W4c (N2b[Pub]):**
   * `commFiber_eq_leftCoset`, `commFiber_mul_disjoint`, `not_singleOutput_len6_and_or2`: for any
     a, v with v ≠ 1, S₁ = {g | [a, g] = v} satisfies S₁ * S₁ ∩ S₁ = ∅, blocking any single-output
     (v-computing) length-6 (2, 2, 2) commutator template [a^{x₀}, b₁^{y₁} b₂^{y₂}] for
     x₀ && (y₁ || y₂).
   * `a5WeakAndOr2Len6`, `a5WeakAndOr2Len6_spec`: weak-decision positive control in A₅ of length 6
     and counts (2, 2, 2), taking distinct non-identity values on (1, 1, 0) and (1, 1, 1).
   * `s3And3Witness233`, `s3And3Witness233_spec`, `a5And3Witness233`, `a5And3Witness233_spec`:
     explicit non-commutator (2, 3, 3) length-8 AND₃ witnesses in S₃ and A₅ with non-identity
     outputs.
   * `not_computes_andFn_of_sign_neg_one`: odd-output impossibility for ANDₙ (n ≥ 2) in S_w.

## References

* [D. A. Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*][Barrington1989]
* [J. Cook and I. Mertz, *Trading Time and Space in Catalytic Branching Programs*][CookMertz2022]
-/

@[expose] public section

namespace Cslib.BranchingPrograms.GroupAndDuality

open Equiv Equiv.Perm Finset Cslib.BranchingPrograms
open scoped commutatorElement

/-! ### Section 1: Core model predicates, read counts, and normalization -/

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
  have hlist : ∀ l : List ι, ∑ i : ι, l.count i = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.count_cons, Finset.sum_add_distrib, ih, List.length_cons, beq_iff_eq]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ a)]
  simpa only [readCount, List.length_map] using hlist (P.toList.map Instruction.var)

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
  constructor <;> intro h x
  · have hx := h x
    cases hf : f x <;> simp_all
  · have hx := h x
    cases hf : f x <;> simp_all

/-- `WeakDecides` is the special case `H = ⊥` of `SeparatesSubgroup`. -/
theorem weakDecides_iff_separatesSubgroup_bot {ι α G : Type*} [Group G]
    (P : MonoidProgram ι α G) (f : (ι → α) → Bool) :
    WeakDecides P f ↔ SeparatesSubgroup P ⊥ f := by
  simp only [WeakDecides, SeparatesSubgroup, Subgroup.mem_bot]

/-- `WeakDecides` is equivalent to canonical `MonoidProgram.Decides` with accepting set `{1}ᶜ`. -/
theorem weakDecides_iff_decides {ι α G : Type*} [Group G] (P : MonoidProgram ι α G)
    (f : (ι → α) → Bool) :
    WeakDecides P f ↔ P.Decides ({1} : Set G)ᶜ f := by
  constructor <;> intro h x
  · have hx := h x
    cases hf : f x <;> simp_all
  · have hx := h x
    cases hf : f x <;> simp_all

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
    have hx := h (fun i => !x i)
    simp only [MonoidProgram.eval_comap, Function.comp_def, Bool.not_not, heq] at hx
    exact hx
  · intro h x
    rw [MonoidProgram.eval_comap, heq x]
    exact h (fun i => !x i)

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
  | cons I rest ih =>
    simp only [normalizeList, List.map_cons, Instruction.cond_var, ih]

private theorem isNormalized_normalizeList {ι G : Type*} [Group G] (pref : G)
    (l : List (Instruction ι Bool G)) :
    ∀ I ∈ normalizeList pref l, I.select false = 1 := by
  induction l generalizing pref with
  | nil =>
    intro _ h
    cases h
  | cons I rest ih =>
    intro J hJ
    simp only [normalizeList, List.mem_cons] at hJ
    rcases hJ with rfl | hrest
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
    cases hx : x I.var
    · simp only [Bool.cond_false, one_mul]
      have hI : I.eval x = I.select false := by simp [Instruction.eval, hx]
      have hI0 : I.eval (fun _ => false) = I.select false := rfl
      rw [hI, hI0, ← mul_assoc pref (I.select false), hstep, mul_assoc pref (I.select false)]
    · simp only [Bool.cond_true]
      have hI : I.eval x = I.select true := by simp [Instruction.eval, hx]
      have hI0 : I.eval (fun _ => false) = I.select false := rfl
      rw [hI, hI0]
      calc pref * (I.select true * (rest.map (·.eval x)).prod)
          = (pref * (I.select true * (I.select false)⁻¹) * pref⁻¹) *
              (pref * I.select false * (rest.map (·.eval x)).prod) := by group
        _ = (pref * (I.select true * (I.select false)⁻¹) * pref⁻¹) *
              (((normalizeList (pref * I.select false) rest).map (·.eval x)).prod *
                (pref * I.select false * (rest.map (·.eval (fun _ => false))).prod)) := by
            rw [hstep]
        _ = (pref * (I.select true * (I.select false)⁻¹) * pref⁻¹) *
              ((normalizeList (pref * I.select false) rest).map (·.eval x)).prod *
              (pref * (I.select false * (rest.map (·.eval (fun _ => false))).prod)) := by group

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
  have h := eval_normalizeList 1 P.toList x
  simpa only [MonoidProgram.eval_eq_prod, normalize, FreeMonoid.toList_ofList, one_mul] using h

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

/-- Extend an assignment `y : Fin k → Bool` along an injective map `e : Fin k → Fin n` by pinning
every coordinate outside `Set.range e` to `true`. -/
def extendTrue {k n : ℕ} (e : Fin k → Fin n) (y : Fin k → Bool) (i : Fin n) : Bool :=
  match (List.finRange k).find? (fun j => decide (e j = i)) with
  | some j => y j
  | none => true

private theorem extendTrue_apply {k n : ℕ} {e : Fin k → Fin n} (he : Function.Injective e)
    (y : Fin k → Bool) (j : Fin k) : extendTrue e y (e j) = y j := by
  unfold extendTrue
  cases hf : (List.finRange k).find? (fun j' => decide (e j' = e j)) with
  | none =>
    have hnone := List.find?_eq_none.mp hf j (List.mem_finRange j)
    simp at hnone
  | some j' =>
    have hsome := List.find?_some hf
    simp only [decide_eq_true_eq] at hsome
    rw [he hsome]

private theorem extendTrue_eq_true_of_not_mem {k n : ℕ} {e : Fin k → Fin n}
    (y : Fin k → Bool) {i : Fin n} (hi : ∀ j, e j ≠ i) : extendTrue e y i = true := by
  unfold extendTrue
  cases hf : (List.finRange k).find? (fun j => decide (e j = i)) with
  | none => rfl
  | some j =>
    have hsome := List.find?_some hf
    simp only [decide_eq_true_eq] at hsome
    exact absurd hsome (hi j)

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
  cases hf : (List.finRange k).find? (fun j => decide (e j = I.var)) with
  | none => simp [hf] at hmap
  | some j =>
    simp only [hf, Option.map_some, Option.some.injEq] at hmap
    subst hmap
    exact isNormalized_normalizeList 1 _ I hI

theorem readCount_restrictEmbed {k n : ℕ} {G : Type*} [Group G] {e : Fin k → Fin n}
    (he : Function.Injective e) (P : MonoidProgram (Fin n) Bool G) (j : Fin k) :
    readCount (restrictEmbed e P) j = readCount P (e j) := by
  have hvar : ∀ (l : List (Instruction (Fin n) Bool G)),
      ((l.filterMap fun I =>
        ((List.finRange k).find? (fun j' => decide (e j' = I.var))).map fun j' =>
          (⟨j', I.select⟩ : Instruction (Fin k) Bool G)).map Instruction.var).count j =
        (l.map Instruction.var).count (e j) := by
    intro l
    induction l with
    | nil => rfl
    | cons I rest ih =>
      simp only [List.filterMap_cons, List.map_cons, List.count_cons, beq_iff_eq]
      cases hf : (List.finRange k).find? (fun j' => decide (e j' = I.var)) with
      | none =>
        have hne : I.var ≠ e j := by
          intro h
          have := List.find?_eq_none.mp hf j (List.mem_finRange j)
          exact absurd h.symm (by simpa using this)
        simp only [Option.map_none, ite_eq_right hne, Nat.add_zero]
        exact ih
      | some j' =>
        have hsome : e j' = I.var := by simpa using List.find?_some hf
        simp only [Option.map_some, List.map_cons, List.count_cons, beq_iff_eq, ih]
        by_cases hj : j' = j
        · subst hj
          simp [hsome]
        · have hne : I.var ≠ e j := fun h => hj (he (hsome.trans h))
          simp [hj, hne]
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
  rw [hvar, map_var_normalizeList, hpin_var]

theorem eval_restrictEmbed {k n : ℕ} {G : Type*} [Group G] {e : Fin k → Fin n}
    (he : Function.Injective e) (P : MonoidProgram (Fin n) Bool G) (y : Fin k → Bool) :
    P.eval (extendTrue e y) =
      (restrictEmbed e P).eval y * P.eval (extendTrue e (fun _ => false)) := by
  let pinStep (I : Instruction (Fin n) Bool G) : Instruction (Fin n) Bool G :=
    match (List.finRange k).find? (fun j => decide (e j = I.var)) with
    | some _ => I
    | none => Instruction.const I.var (I.select true)
  have hpin_eval : ∀ (z : Fin k → Bool),
      P.eval (extendTrue e z) =
        ((P.toList.map pinStep).map (·.eval (extendTrue e z))).prod := by
    intro z
    rw [MonoidProgram.eval_eq_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun I _ => ?_
    dsimp only [Function.comp_apply, pinStep]
    cases hf : (List.finRange k).find? (fun j => decide (e j = I.var)) with
    | some j => rfl
    | none =>
      have hne : ∀ j, e j ≠ I.var := fun j h => by
        have := List.find?_eq_none.mp hf j (List.mem_finRange j)
        exact absurd h (by simpa using this)
      simp only [Instruction.eval, Instruction.const_select,
        extendTrue_eq_true_of_not_mem z hne]
  have hpin_zero : ∀ I ∈ P.toList.map pinStep,
      I.eval (extendTrue e (fun _ => false)) = I.eval (fun _ => false) := by
    intro I hI
    obtain ⟨J, _, rfl⟩ := List.mem_map.mp hI
    dsimp only [pinStep]
    cases hf : (List.finRange k).find? (fun j => decide (e j = J.var)) with
    | none => rfl
    | some j =>
      have hsome : e j = J.var := by simpa using List.find?_some hf
      simp only [Instruction.eval, ← hsome, extendTrue_apply he]
  have hdrop : ∀ (pref : G) (l : List (Instruction (Fin n) Bool G)),
      (∀ I ∈ l, (List.finRange k).find? (fun j => decide (e j = I.var)) = none →
        I.select true = I.select false) →
      ((normalizeList pref l).map (·.eval (extendTrue e y))).prod =
        (((normalizeList pref l).filterMap fun I =>
          ((List.finRange k).find? (fun j => decide (e j = I.var))).map fun j =>
            (⟨j, I.select⟩ : Instruction (Fin k) Bool G)).map (·.eval y)).prod := by
    intro pref l hconst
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
        have hsome : e j = I.var := by simpa using List.find?_some hf
        simp only [Option.map_some, List.map_cons, List.prod_cons, Instruction.eval_mk,
          Instruction.eval_cond, Instruction.cond_select, ← hsome, extendTrue_apply he, ih']
  rw [hpin_eval y, hpin_eval (fun _ => false)]
  have hnorm := eval_normalizeList 1 (P.toList.map pinStep) (extendTrue e y)
  simp only [one_mul] at hnorm
  rw [hnorm]
  have hzero_eq : ((P.toList.map pinStep).map (·.eval (fun _ => false))).prod =
      ((P.toList.map pinStep).map (·.eval (extendTrue e (fun _ => false)))).prod := by
    congr 1
    exact List.map_congr_left fun I hI => (hpin_zero I hI).symm
  rw [hzero_eq]
  congr 1
  simp only [restrictEmbed, MonoidProgram.eval_eq_prod]
  refine hdrop 1 (P.toList.map pinStep) ?_
  intro I hI hnone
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
    constructor
    · intro hall j
      have := hall (e j)
      rwa [extendTrue_apply he] at this
    · intro hall i
      by_cases hmem : ∃ j, e j = i
      · obtain ⟨j, rfl⟩ := hmem
        rw [extendTrue_apply he]
        exact hall j
      · push Not at hmem
        exact extendTrue_eq_true_of_not_mem y hmem
  rw [hand]

/-! ### Section 2: Lemma 1 (Subgroup read-1 uniqueness) & Lemma 2 (Interior-Exterior Duality) -/

/-- Split a list at the unique occurrence of a coordinate `i` when its count is `1`. -/
private theorem split_list_count_one {ι α M : Type*} [DecidableEq ι]
    (l : List (Instruction ι α M)) (i : ι) (hc : (l.map Instruction.var).count i = 1) :
    ∃ l1 I l2, l = l1 ++ I :: l2 ∧ I.var = i ∧
      (l1.map Instruction.var).count i = 0 ∧ (l2.map Instruction.var).count i = 0 := by
  induction l with
  | nil => simp at hc
  | cons a rest ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq] at hc
    by_cases ha : a.var = i
    · simp only [ha, ↓reduceIte] at hc
      exact ⟨[], a, rest, rfl, ha, rfl, by omega⟩
    · simp only [ha, ↓reduceIte, Nat.add_zero] at hc
      obtain ⟨l1, I, l2, rfl, hI, h1, h2⟩ := ih hc
      exact ⟨a :: l1, I, l2, rfl, hI, by simp [ha, h1], h2⟩

/-- Split a list at the two occurrences of a coordinate `i` when its count is `2`. -/
private theorem split_list_count_two {ι α M : Type*} [DecidableEq ι]
    (l : List (Instruction ι α M)) (i : ι) (hc : (l.map Instruction.var).count i = 2) :
    ∃ l1 I1 l2 I2 l3, l = l1 ++ I1 :: (l2 ++ I2 :: l3) ∧
      I1.var = i ∧ I2.var = i ∧
      (l1.map Instruction.var).count i = 0 ∧
      (l2.map Instruction.var).count i = 0 ∧
      (l3.map Instruction.var).count i = 0 := by
  induction l with
  | nil => simp at hc
  | cons a rest ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq] at hc
    by_cases ha : a.var = i
    · simp only [ha, ↓reduceIte] at hc
      obtain ⟨l2, I2, l3, rfl, hI2, h2, h3⟩ := split_list_count_one rest i (by omega)
      exact ⟨[], a, l2, I2, l3, rfl, ha, hI2, rfl, h2, h3⟩
    · simp only [ha, ↓reduceIte, Nat.add_zero] at hc
      obtain ⟨l1, I1, l2, I2, l3, rfl, hI1, hI2, h1, h2, h3⟩ := ih hc
      exact ⟨a :: l1, I1, l2, I2, l3, rfl, hI1, hI2, by simp [ha, h1], h2, h3⟩

/-- **Lemma 1(i):** if `u` separates `ANDₘ` via a subgroup `H ≤ G`, every coordinate has
`readCount u j ≥ 1`. -/
theorem one_le_readCount_of_separatesSubgroup_andFn {m : ℕ} {G : Type*} [Group G]
    {u : MonoidProgram (Fin m) Bool G} {H : Subgroup G}
    (hu : SeparatesSubgroup u H (andFn m)) (j : Fin m) : 1 ≤ readCount u j := by
  by_contra hlt
  have h0 : readCount u j = 0 := by omega
  let x1 : Fin m → Bool := fun _ => true
  let x0 : Fin m → Bool := Function.update x1 j false
  have heq : u.eval x1 = u.eval x0 := eval_congr_of_readCount_zero fun i hi => by
    have hij : i ≠ j := fun h => hi (h ▸ h0)
    simp [x0, hij]
  have hmem : u.eval x0 ∈ H := by
    rw [hu]
    simp only [andFn, decide_eq_false_iff_not, not_forall]
    exact ⟨j, by simp [x0]⟩
  rw [← heq, hu] at hmem
  simp [andFn, x1] at hmem

/-- Helper: in a normalized program on `Fin 2` with read counts `(1, 1)`, `p(1, 1)` equals
either `p(1, 0) * p(0, 1)` or `p(0, 1) * p(1, 0)`. -/
private theorem eval_11_of_isNormalized_count_one_one {G : Type*} [Group G]
    {p : MonoidProgram (Fin 2) Bool G} (hpN : IsNormalized p)
    (hc0 : readCount p 0 = 1) (hc1 : readCount p 1 = 1) :
    p.eval ![true, true] = p.eval ![true, false] * p.eval ![false, true] ∨
    p.eval ![true, true] = p.eval ![false, true] * p.eval ![true, false] := by
  have hlen : p.toList.length = 2 := by
    rw [← sum_readCount_eq_length, Fin.sum_univ_two, hc0, hc1]
  match hpl : p.toList with
  | [I0, I1] =>
    have hf0 : I0.select false = 1 := hpN I0 (hpl.symm ▸ List.mem_cons_self)
    have hf1 : I1.select false = 1 := hpN I1 (hpl.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hne : I0.var ≠ I1.var := by
      intro h
      simp only [readCount, hpl, List.map_cons, List.map_nil, h, List.count_cons, List.count_nil,
        beq_iff_eq] at hc0
      split_ifs at hc0
      omega
    simp only [MonoidProgram.eval_eq_prod, hpl, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Instruction.eval]
    match h0 : I0.var, h1 : I1.var with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (h0.trans h1.symm) hne
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd (h0.trans h1.symm) hne
    | ⟨0, _⟩, ⟨1, _⟩ =>
      left
      simp [hf0, hf1]
    | ⟨1, _⟩, ⟨0, _⟩ =>
      right
      simp [hf0, hf1]
  | [] | [_] | _ :: _ :: _ :: _ => simp [hpl] at hlen

/-- **Lemma 1(ii) (Subgroup Read-1 Uniqueness):** if `u` separates `ANDₘ` (`m ≥ 2`) via a subgroup
`H ≤ G`, then at most one variable has `readCount u j = 1`. -/
theorem subgroup_readOne_unique {m : ℕ} {G : Type*} [Group G]
    {u : MonoidProgram (Fin m) Bool G} {H : Subgroup G}
    (hu : SeparatesSubgroup u H (andFn m)) {i j : Fin m}
    (hi : readCount u i = 1) (hj : readCount u j = 1) : i = j := by
  by_contra hij
  let e : Fin 2 → Fin m := ![i, j]
  have he : Function.Injective e := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hij | exact absurd hab.symm hij
  let Q := restrictEmbed e u
  have hQsep : SeparatesSubgroup Q H (andFn 2) :=
    separatesSubgroup_restrictEmbed_andFn (by decide) he hu
  have hQN : IsNormalized Q := isNormalized_restrictEmbed e u
  have hc0 : readCount Q 0 = 1 := by
    simpa [Q, e] using (readCount_restrictEmbed he u 0).trans hi
  have hc1 : readCount Q 1 = 1 := by
    simpa [Q, e] using (readCount_restrictEmbed he u 1).trans hj
  have h10 : Q.eval ![true, false] ∈ H := (hQsep _).mpr (by decide)
  have h01 : Q.eval ![false, true] ∈ H := (hQsep _).mpr (by decide)
  have h11 : Q.eval ![true, true] ∉ H := fun h => by
    have hfalse := (hQsep _).mp h
    simp [andFn] at hfalse
  rcases eval_11_of_isNormalized_count_one_one hQN hc0 hc1 with heq | heq
  · exact h11 (heq ▸ H.mul_mem h10 h01)
  · exact h11 (heq ▸ H.mul_mem h01 h10)

/-- Cardinality form of Lemma 1: at most one variable has read count `1`. -/
theorem card_readCount_eq_one_le_one {m : ℕ} {G : Type*} [Group G]
    {u : MonoidProgram (Fin m) Bool G} {H : Subgroup G}
    (hu : SeparatesSubgroup u H (andFn m)) :
    (Finset.univ.filter fun j : Fin m => readCount u j = 1).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun i hi j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact subgroup_readOne_unique hu hi hj

/-- Output record of Lemma 2 (Universal Interior-Exterior Duality). -/
structure DualityDecomposition {m : ℕ} {G : Type*} [Group G]
    (P : MonoidProgram (Fin (m + 1)) Bool G) (i0 : Fin (m + 1)) where
  /-- Non-identity normalized element read at the first occurrence of `i0` (second is `a⁻¹`). -/
  a : G
  /-- Interior subprogram strictly between the two reads of `i0`. -/
  interior : MonoidProgram (Fin m) Bool G
  /-- Exterior subprogram `u₁⁻¹ * u₃⁻¹`. -/
  exterior : MonoidProgram (Fin m) Bool G
  /-- `a ≠ 1`. -/
  a_ne_one : a ≠ 1
  /-- Pointwise duality identity `u₂(y) = u_out(y)`. -/
  eval_eq : ∀ y, interior.eval y = exterior.eval y
  /-- Interior separates `ANDₘ` via `C_G(a)`. -/
  interior_sep : SeparatesSubgroup interior (Subgroup.centralizer {a}) (andFn m)
  /-- Exterior separates `ANDₘ` via `C_G(a)`. -/
  exterior_sep : SeparatesSubgroup exterior (Subgroup.centralizer {a}) (andFn m)
  /-- Read-count conservation on every remaining variable `i0.succAbove j`. -/
  readCount_add : ∀ j : Fin m,
    readCount interior j + readCount exterior j = readCount P (i0.succAbove j)

/-- Helper: drop an absent coordinate `i0 : Fin (m + 1)` from a list of instructions. -/
private def dropCoordList {m : ℕ} {G : Type*} (i0 : Fin (m + 1))
    (l : List (Instruction (Fin (m + 1)) Bool G)) : List (Instruction (Fin m) Bool G) :=
  l.filterMap fun I =>
    ((List.finRange m).find? (fun j => decide (i0.succAbove j = I.var))).map fun j =>
      ⟨j, I.select⟩

private theorem eval_dropCoordList {m : ℕ} {G : Type*} [Group G] (i0 : Fin (m + 1))
    (l : List (Instruction (Fin (m + 1)) Bool G)) (hc : (l.map Instruction.var).count i0 = 0)
    (b : Bool) (y : Fin m → Bool) :
    (l.map (·.eval (i0.insertNth b y))).prod =
      ((dropCoordList i0 l).map (·.eval y)).prod := by
  induction l with
  | nil => rfl
  | cons I rest ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq] at hc
    have hne : I.var ≠ i0 := by
      intro h
      rw [h, ite_eq_left rfl] at hc
      omega
    simp only [hne, ↓reduceIte, Nat.add_zero] at hc
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
    simp only [dropCoordList, List.filterMap_cons, List.map_cons, List.prod_cons]
    cases hf : (List.finRange m).find? (fun j' => decide (i0.succAbove j' = I.var)) with
    | none =>
      have := List.find?_eq_none.mp hf j (List.mem_finRange j)
      exact absurd hj (by simpa using this)
    | some j' =>
      have hj' : i0.succAbove j' = I.var := by simpa using List.find?_some hf
      simp only [Option.map_some, List.map_cons, List.prod_cons, Instruction.eval, ← hj',
        Fin.insertNth_apply_succAbove]
      exact congrArg (I.select (y j') * ·) (ih hc)

private theorem count_dropCoordList {m : ℕ} {G : Type*} (i0 : Fin (m + 1))
    (l : List (Instruction (Fin (m + 1)) Bool G)) (j : Fin m) :
    ((dropCoordList i0 l).map Instruction.var).count j =
      (l.map Instruction.var).count (i0.succAbove j) := by
  induction l with
  | nil => rfl
  | cons I rest ih =>
    simp only [dropCoordList, List.filterMap_cons, List.map_cons, List.count_cons, beq_iff_eq]
    cases hf : (List.finRange m).find? (fun j' => decide (i0.succAbove j' = I.var)) with
    | none =>
      have hne : I.var ≠ i0.succAbove j := by
        intro h
        have := List.find?_eq_none.mp hf j (List.mem_finRange j)
        exact absurd h.symm (by simpa using this)
      simp only [Option.map_none, ite_eq_right hne, Nat.add_zero]
      exact ih
    | some j' =>
      have hj' : i0.succAbove j' = I.var := by simpa using List.find?_some hf
      simp only [Option.map_some, List.map_cons, List.count_cons, beq_iff_eq]
      change ((dropCoordList i0 rest).map Instruction.var).count j + (if j' = j then 1 else 0) = _
      rw [ih]
      by_cases h : j' = j
      · subst h
        rw [ite_eq_left rfl, ite_eq_left hj'.symm]
      · have hne : I.var ≠ i0.succAbove j := fun heq =>
          h (i0.succAbove_right_injective (hj'.trans heq))
        rw [ite_eq_right h, ite_eq_right hne]

private theorem eval_dropCoordList_false {m : ℕ} {G : Type*} [Monoid G] (i0 : Fin (m + 1))
    (l : List (Instruction (Fin (m + 1)) Bool G)) (hl : ∀ I ∈ l, I.select false = 1) :
    MonoidProgram.eval (FreeMonoid.ofList (dropCoordList i0 l)) (fun _ => false) = 1 := by
  rw [MonoidProgram.eval_eq_prod, FreeMonoid.toList_ofList]
  refine List.prod_eq_one fun g hg => ?_
  obtain ⟨J, hJ, rfl⟩ := List.mem_map.mp hg
  simp only [dropCoordList, List.mem_filterMap] at hJ
  obtain ⟨I, hI, hmap⟩ := hJ
  cases hf : (List.finRange m).find? (fun j => decide (i0.succAbove j = I.var)) with
  | none => simp [hf] at hmap
  | some j =>
    simp only [hf, Option.map_some, Option.some.injEq] at hmap
    subst hmap
    exact hl I hI

private theorem eval_instruction_insertNth {m : ℕ} {G : Type*} [Monoid G]
    {i0 : Fin (m + 1)} {I : Instruction (Fin (m + 1)) Bool G}
    (hI : I.var = i0) (hIf : I.select false = 1) (bit : Bool) (y : Fin m → Bool) :
    I.eval (i0.insertNth bit y) = if bit then I.select true else 1 := by
  simp only [Instruction.eval, hI, Fin.insertNth_apply_same]
  cases bit <;> simp [hIf]

private theorem andFn_insertNth_true {m : ℕ} (i0 : Fin (m + 1)) (y : Fin m → Bool) :
    andFn (m + 1) (i0.insertNth true y) = andFn m y := by
  simp only [andFn, decide_eq_decide]
  constructor
  · intro h j
    simpa using h (i0.succAbove j)
  · intro h i
    by_cases hi : i = i0
    · subst hi
      simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      simpa using h j

/-- **Lemma 2 (Universal Interior-Exterior Duality):** valid for weak decision over every finite
or infinite group `G` and arbitrary distinct two-branch instructions `(i, gₜ, hₜ)`. If `P` weakly
decides `AND_{m+1}` (`m ≥ 1`) and `readCount P i0 = 2`, then both the interior `u₂` and exterior
`u_out = u₁⁻¹ * u₃⁻¹` separate `ANDₘ` via `C_G(a)` for a non-identity `a ∈ G`. -/
theorem interior_exterior_duality {m : ℕ} (hm : 1 ≤ m) {G : Type*} [Group G]
    {P : MonoidProgram (Fin (m + 1)) Bool G} (hP : WeakDecides P (andFn (m + 1)))
    {i0 : Fin (m + 1)} (hr0 : readCount P i0 = 2) :
    Nonempty (DualityDecomposition P i0) := by
  have hpi : P.eval (fun _ => false) = 1 := by
    rw [hP]
    simp only [andFn, decide_eq_false_iff_not, not_forall]
    exact ⟨i0, by decide⟩
  let N := normalize P
  have hNeval : ∀ x, P.eval x = N.eval x := fun x => by
    rw [eval_eq_eval_normalize_mul P x, hpi, mul_one]
  have hNN : IsNormalized N := isNormalized_normalize P
  have hNc : (N.toList.map Instruction.var).count i0 = 2 := by
    simpa only [readCount, N] using (readCount_normalize P i0).trans hr0
  obtain ⟨l1, I1, l2, I2, l3, hsplit, hI1, hI2, hc1, hc2, hc3⟩ :=
    split_list_count_two N.toList i0 hNc
  let a : G := I1.select true
  let b : G := I2.select true
  have hI1f : I1.select false = 1 := hNN I1 (by simp [hsplit])
  have hI2f : I2.select false = 1 := hNN I2 (by simp [hsplit])
  let u1 : MonoidProgram (Fin m) Bool G := FreeMonoid.ofList (dropCoordList i0 l1)
  let u2 : MonoidProgram (Fin m) Bool G := FreeMonoid.ofList (dropCoordList i0 l2)
  let u3 : MonoidProgram (Fin m) Bool G := FreeMonoid.ofList (dropCoordList i0 l3)
  have heval_ins : ∀ (bit : Bool) (y : Fin m → Bool),
      P.eval (i0.insertNth bit y) =
        u1.eval y * (if bit then a else 1) * u2.eval y * (if bit then b else 1) * u3.eval y := by
    intro bit y
    rw [hNeval, MonoidProgram.eval_eq_prod, hsplit]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      eval_dropCoordList i0 l1 hc1 bit y, eval_dropCoordList i0 l2 hc2 bit y,
      eval_dropCoordList i0 l3 hc3 bit y, eval_instruction_insertNth hI1 hI1f bit y,
      eval_instruction_insertNth hI2 hI2f bit y]
    simp only [a, b, u1, u2, u3, MonoidProgram.eval_eq_prod]
    group
  have hu10 : u1.eval (fun _ => false) = 1 :=
    eval_dropCoordList_false i0 l1 fun I hI => hNN I (by simp [hsplit, hI])
  have hu20 : u2.eval (fun _ => false) = 1 :=
    eval_dropCoordList_false i0 l2 fun I hI => hNN I (by simp [hsplit, hI])
  have hu30 : u3.eval (fun _ => false) = 1 :=
    eval_dropCoordList_false i0 l3 fun I hI => hNN I (by simp [hsplit, hI])
  -- Setting `(x_0, y) = (1, 0^m)` gives `a * b = 1`, hence `b = a⁻¹`.
  have hab : a * b = 1 := by
    have h10 : P.eval (i0.insertNth true (fun _ => false)) = 1 := by
      rw [hP]
      simp only [andFn, decide_eq_false_iff_not, not_forall]
      refine ⟨i0.succAbove ⟨0, hm⟩, ?_⟩
      simp
    rw [heval_ins true (fun _ => false), hu10, hu20, hu30] at h10
    simpa only [↓reduceIte, one_mul, mul_one] using h10
  have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
  -- Setting `x_0 = 0` gives `u1(y) * u2(y) * u3(y) = 1`, hence `u2(y) = u1(y)⁻¹ * u3(y)⁻¹`.
  have hprod0 : ∀ y, u1.eval y * u2.eval y * u3.eval y = 1 := by
    intro y
    have h0y : P.eval (i0.insertNth false y) = 1 := by
      rw [hP]
      simp only [andFn, decide_eq_false_iff_not, not_forall]
      exact ⟨i0, by simp⟩
    rw [heval_ins false y] at h0y
    simpa only [Bool.false_eq_true, ↓reduceIte, mul_one] using h0y
  let uOut : MonoidProgram (Fin m) Bool G := u1.inv * u3.inv
  have heval_eq : ∀ y, u2.eval y = uOut.eval y := by
    intro y
    simp only [uOut, MonoidProgram.eval_mul, MonoidProgram.eval_inv]
    have h0 := hprod0 y
    calc u2.eval y
        = (u1.eval y)⁻¹ * (u1.eval y * u2.eval y * u3.eval y) * (u3.eval y)⁻¹ := by group
      _ = (u1.eval y)⁻¹ * (u3.eval y)⁻¹ := by rw [h0, mul_one]
  -- Commutator identity: `P(1, y) = u1(y) * ⁅a, u2(y)⁆ * u1(y)⁻¹`.
  have hconj : ∀ y, P.eval (i0.insertNth true y) =
      u1.eval y * ⁅a, u2.eval y⁆ * (u1.eval y)⁻¹ := by
    intro y
    rw [heval_ins true y, hb, commutatorElement_def]
    simp only [↓reduceIte]
    have h0 := hprod0 y
    calc u1.eval y * a * u2.eval y * a⁻¹ * u3.eval y
        = u1.eval y * (a * u2.eval y * a⁻¹ * (u2.eval y)⁻¹) * (u1.eval y)⁻¹ *
            (u1.eval y * u2.eval y * u3.eval y) := by group
      _ = u1.eval y * (a * u2.eval y * a⁻¹ * (u2.eval y)⁻¹) * (u1.eval y)⁻¹ := by
          rw [h0, mul_one]
  have hsep2 : SeparatesSubgroup u2 (Subgroup.centralizer {a}) (andFn m) := by
    intro y
    rw [Subgroup.mem_centralizer_iff]
    have h1y := hP (i0.insertNth true y)
    rw [hconj y, andFn_insertNth_true i0 y] at h1y
    have hiff : (u1.eval y * ⁅a, u2.eval y⁆ * (u1.eval y)⁻¹ = 1) ↔
        ∀ z ∈ ({a} : Set G), z * u2.eval y = u2.eval y * z := by
      simp only [Set.mem_singleton_iff, forall_eq, commutatorElement_def]
      constructor
      · intro h
        have hc : a * u2.eval y * a⁻¹ * (u2.eval y)⁻¹ = 1 := by
          calc a * u2.eval y * a⁻¹ * (u2.eval y)⁻¹
              = (u1.eval y)⁻¹ * (u1.eval y * (a * u2.eval y * a⁻¹ * (u2.eval y)⁻¹) *
                  (u1.eval y)⁻¹) * u1.eval y := by group
            _ = 1 := by rw [h, mul_one, inv_mul_cancel]
        calc a * u2.eval y
            = (a * u2.eval y * a⁻¹ * (u2.eval y)⁻¹) * (u2.eval y * a) := by group
          _ = u2.eval y * a := by rw [hc, one_mul]
      · intro h
        rw [h]
        group
    exact hiff.symm.trans h1y
  have hsepOut : SeparatesSubgroup uOut (Subgroup.centralizer {a}) (andFn m) := fun y =>
    heval_eq y ▸ hsep2 y
  have ha_ne : a ≠ 1 := by
    intro ha
    have h11 := hsep2 (fun _ => true)
    have hmem : u2.eval (fun _ => true) ∈ Subgroup.centralizer ({a} : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz, ha, one_mul, mul_one]
    have := h11.mp hmem
    simp [andFn] at this
  have hrc : ∀ j : Fin m, readCount u2 j + readCount uOut j = readCount P (i0.succAbove j) := by
    intro j
    rw [← readCount_normalize P (i0.succAbove j)]
    have h1 : readCount u1 j = (l1.map Instruction.var).count (i0.succAbove j) :=
      count_dropCoordList i0 l1 j
    have h2 : readCount u2 j = (l2.map Instruction.var).count (i0.succAbove j) :=
      count_dropCoordList i0 l2 j
    have h3 : readCount u3 j = (l3.map Instruction.var).count (i0.succAbove j) :=
      count_dropCoordList i0 l3 j
    have hne : i0.succAbove j ≠ i0 := Fin.succAbove_ne i0 j
    have hNcnt : readCount N (i0.succAbove j) =
        (l1.map Instruction.var).count (i0.succAbove j) +
        (l2.map Instruction.var).count (i0.succAbove j) +
        (l3.map Instruction.var).count (i0.succAbove j) := by
      simp only [readCount, hsplit, List.map_append, List.map_cons, List.count_append,
        List.count_cons, beq_iff_eq, hI1, hI2, ite_eq_right hne.symm]
      omega
    simp only [uOut, readCount_mul, readCount_inv, h1, h2, h3]
    change _ = readCount N (i0.succAbove j)
    omega
  exact ⟨⟨a, u2, uOut, ha_ne, heval_eq, hsep2, hsepOut, hrc⟩⟩

/-! ### Section 3: Theorem W4a (gated on Cook & Mertz CCC 2022) -/

/-- **Theorem W4a(1) (gated on [CookMertz2022]):** if `P` weakly decides `ANDₙ` (`n ≥ 2`) over
any (finite or infinite) group `G`, every variable is read at least twice. -/
theorem two_le_readCount_of_weakDecides_andFn {n : ℕ} (hn : 2 ≤ n) {G : Type*} [Group G]
    {P : MonoidProgram (Fin n) Bool G} (hP : WeakDecides P (andFn n)) (i0 : Fin n) :
    2 ≤ readCount P i0 := by
  have h1 : 1 ≤ readCount P i0 :=
    one_le_readCount_of_separatesSubgroup_andFn
      ((weakDecides_iff_separatesSubgroup_bot P (andFn n)).mp hP) i0
  by_contra hlt
  have hr1 : readCount P i0 = 1 := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hpi : P.eval (fun _ => false) = 1 := by
    rw [hP]
    simp only [andFn, decide_eq_false_iff_not, not_forall]
    exact ⟨i0, by decide⟩
  let N := normalize P
  have hNeval : ∀ x, P.eval x = N.eval x := fun x => by
    rw [eval_eq_eval_normalize_mul P x, hpi, mul_one]
  have hNN : IsNormalized N := isNormalized_normalize P
  have hNc : (N.toList.map Instruction.var).count i0 = 1 := by
    simpa only [readCount, N] using (readCount_normalize P i0).trans hr1
  obtain ⟨l1, I1, l2, hsplit, hI1, hc1, hc2⟩ := split_list_count_one N.toList i0 hNc
  have hI1f : I1.select false = 1 := hNN I1 (by simp [hsplit])
  have ha1 : I1.select true = 1 := by
    have h10 : P.eval (i0.insertNth true (fun _ => false)) = 1 := by
      rw [hP]
      simp only [andFn, decide_eq_false_iff_not, not_forall]
      exact ⟨i0.succAbove ⟨0, hm⟩, by simp⟩
    have hflat (l : List (Instruction (Fin (m + 1)) Bool G))
        (hc : (l.map Instruction.var).count i0 = 0) (hl : ∀ I ∈ l, I.select false = 1) :
        (l.map (·.eval (i0.insertNth true (fun _ => false)))).prod = 1 := by
      rw [eval_dropCoordList i0 l hc true (fun _ => false)]
      simpa only [MonoidProgram.eval_eq_prod, FreeMonoid.toList_ofList] using
        eval_dropCoordList_false i0 l hl
    rw [hNeval, MonoidProgram.eval_eq_prod, hsplit] at h10
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      eval_instruction_insertNth hI1 hI1f true (fun _ => false), ↓reduceIte,
      hflat l1 hc1 fun I hI => hNN I (by simp [hsplit, hI]),
      hflat l2 hc2 fun I hI => hNN I (by simp [hsplit, hI]), one_mul, mul_one] at h10
    exact h10
  have h01 : P.eval (i0.insertNth false (fun _ => true)) = 1 := by
    rw [hP]
    simp only [andFn, decide_eq_false_iff_not, not_forall]
    exact ⟨i0, by simp⟩
  have h11 : P.eval (i0.insertNth true (fun _ => true)) = 1 := by
    rw [hNeval, MonoidProgram.eval_eq_prod, hsplit] at h01 ⊢
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      eval_dropCoordList i0 l1 hc1 _ (fun _ => true),
      eval_dropCoordList i0 l2 hc2 _ (fun _ => true),
      eval_instruction_insertNth hI1 hI1f _ (fun _ => true),
      ha1, ↓reduceIte, Bool.false_eq_true] at h01 ⊢
    exact h01
  rw [hP, andFn_insertNth_true] at h11
  simp [andFn] at h11

private theorem DualityDecomposition.length_eq {m : ℕ} {G : Type*} [Group G]
    {P : MonoidProgram (Fin (m + 1)) Bool G} {i0 : Fin (m + 1)}
    (D : DualityDecomposition P i0) (hr0 : readCount P i0 = 2) :
    P.toList.length =
      2 + (∑ j : Fin m, readCount D.interior j) + (∑ j : Fin m, readCount D.exterior j) := by
  rw [← sum_readCount_eq_length, Fin.sum_univ_succAbove _ i0, hr0]
  have hadd : ∀ j : Fin m, readCount P (i0.succAbove j) =
      readCount D.interior j + readCount D.exterior j := fun j => (D.readCount_add j).symm
  simp_rw [hadd]
  rw [Finset.sum_add_distrib]
  omega

/-- Helper: sum lower bound `2 * m - 1 ≤ ∑ j : Fin m, readCount u j` from Lemma 1. -/
private theorem two_mul_sub_one_le_sum_readCount {m : ℕ} {G : Type*} [Group G]
    {u : MonoidProgram (Fin m) Bool G} {H : Subgroup G}
    (hu : SeparatesSubgroup u H (andFn m)) :
    2 * m ≤ (∑ j : Fin m, readCount u j) + 1 := by
  have hcard : (Finset.univ.filter fun j : Fin m => readCount u j = 1).card ≤ 1 :=
    card_readCount_eq_one_le_one hu
  have hpt : ∀ j : Fin m, 2 ≤ readCount u j + if readCount u j = 1 then 1 else 0 := by
    intro j
    have hge := one_le_readCount_of_separatesSubgroup_andFn hu j
    split_ifs <;> omega
  have hsum : ∑ _ : Fin m, 2 ≤
      ∑ j : Fin m, (readCount u j + if readCount u j = 1 then 1 else 0) :=
    Finset.sum_le_sum fun j _ => hpt j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
    Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
    add_zero, smul_eq_mul, mul_one] at hsum
  omega

/-- At most `2` variables have read count `2` in any weak-decision program for `ANDₙ` (`n ≥ 2`). -/
theorem card_readCount_eq_two_le_two {n : ℕ} (hn : 2 ≤ n) {G : Type*} [Group G]
    {P : MonoidProgram (Fin n) Bool G} (hP : WeakDecides P (andFn n)) :
    (Finset.univ.filter fun i : Fin n => readCount P i = 2).card ≤ 2 := by
  by_cases h2 : n = 2
  · subst h2
    exact (Finset.card_filter_le _ _).trans (by simp)
  · by_cases hex : ∃ i0 : Fin n, readCount P i0 = 2
    · obtain ⟨i0, hr0⟩ := hex
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨D⟩ := interior_exterior_duality (by omega) hP hr0
      have hsub : (Finset.univ.filter fun i : Fin (m + 1) => readCount P i = 2) ⊆
          insert i0 ((Finset.univ.filter fun j : Fin m => readCount D.interior j = 1).image
            i0.succAbove) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_cases hii : i = i0
        · exact Finset.mem_insert.mpr (Or.inl hii)
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hii
          refine Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j, ?_, rfl⟩))
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hadd := D.readCount_add j
          have hc := one_le_readCount_of_separatesSubgroup_andFn D.interior_sep j
          have ho := one_le_readCount_of_separatesSubgroup_andFn D.exterior_sep j
          omega
      calc (Finset.univ.filter fun i : Fin (m + 1) => readCount P i = 2).card
          ≤ (insert i0 ((Finset.univ.filter fun j : Fin m =>
              readCount D.interior j = 1).image i0.succAbove)).card := Finset.card_le_card hsub
        _ ≤ 1 + ((Finset.univ.filter fun j : Fin m =>
              readCount D.interior j = 1).image i0.succAbove).card := by
            have := Finset.card_insert_le i0
              ((Finset.univ.filter fun j : Fin m => readCount D.interior j = 1).image i0.succAbove)
            omega
        _ ≤ 1 + (Finset.univ.filter fun j : Fin m => readCount D.interior j = 1).card :=
            Nat.add_le_add_left Finset.card_image_le 1
        _ ≤ 2 := by
            have := card_readCount_eq_one_le_one D.interior_sep
            omega
    · have hempty : (Finset.univ.filter fun i : Fin n => readCount P i = 2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hi
        exact hex ⟨i, hi⟩
      rw [hempty, Finset.card_empty]
      omega

/-- **Theorem W4a(2) (Dichotomy, gated on [CookMertz2022]):** for all `n ≥ 2` and any finite or
infinite group `G`, if `P` weakly decides `ANDₙ` and reads some variable twice, then
`4 * n - 4 ≤ P.toList.length`. -/
theorem four_mul_sub_four_le_length_of_readCount_eq_two {n : ℕ} (hn : 2 ≤ n)
    {G : Type*} [Group G] {P : MonoidProgram (Fin n) Bool G}
    (hP : WeakDecides P (andFn n)) (h2 : ∃ i : Fin n, readCount P i = 2) :
    4 * n - 4 ≤ P.toList.length := by
  by_cases hn2 : n = 2
  · subst hn2
    rw [← sum_readCount_eq_length, Fin.sum_univ_two]
    have h0 := two_le_readCount_of_weakDecides_andFn (by decide) hP 0
    have h1 := two_le_readCount_of_weakDecides_andFn (by decide) hP 1
    omega
  · obtain ⟨i0, hr0⟩ := h2
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨D⟩ := interior_exterior_duality (by omega) hP hr0
    have hc := two_mul_sub_one_le_sum_readCount D.interior_sep
    have ho := two_mul_sub_one_le_sum_readCount D.exterior_sep
    have hsum := D.length_eq hr0
    omega

/-- **Theorem W4a(3a) (gated on [CookMertz2022]):** every group program weakly deciding `AND₃`
has length at least `8`. -/
theorem eight_le_length_of_weakDecides_and3 {G : Type*} [Group G]
    {P : MonoidProgram (Fin 3) Bool G} (hP : WeakDecides P (andFn 3)) :
    8 ≤ P.toList.length := by
  by_cases h2 : ∃ i : Fin 3, readCount P i = 2
  · exact four_mul_sub_four_le_length_of_readCount_eq_two (by decide) hP h2
  · push Not at h2
    rw [← sum_readCount_eq_length]
    have hge : ∀ i : Fin 3, 3 ≤ readCount P i := fun i => by
      have := two_le_readCount_of_weakDecides_andFn (by decide) hP i
      have := h2 i
      omega
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun i _ => hge i
    simp at this
    omega

/-- **Theorem W4a(4) (Universal linear bound, gated on [CookMertz2022]):** for all `n ≥ 4` and any
finite or infinite group `G`, every program weakly deciding `ANDₙ` has length at least `3 * n`. -/
theorem three_mul_le_length_of_weakDecides_andFn {n : ℕ} (hn : 4 ≤ n)
    {G : Type*} [Group G] {P : MonoidProgram (Fin n) Bool G}
    (hP : WeakDecides P (andFn n)) :
    3 * n ≤ P.toList.length := by
  by_cases h2 : ∃ i : Fin n, readCount P i = 2
  · have := four_mul_sub_four_le_length_of_readCount_eq_two (by omega) hP h2
    omega
  · push Not at h2
    rw [← sum_readCount_eq_length]
    have hge : ∀ i : Fin n, 3 ≤ readCount P i := fun i => by
      have := two_le_readCount_of_weakDecides_andFn (by omega) hP i
      have := h2 i
      omega
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ => hge i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hsum
    exact hsum

/-- **Theorem W4a(3b) (gated on [CookMertz2022]):** `L_G^{weak}(AND₄) ≥ 12` over every finite or
infinite group `G` (ruling out length `11` universally). -/
theorem twelve_le_length_of_weakDecides_and4 {G : Type*} [Group G]
    {P : MonoidProgram (Fin 4) Bool G} (hP : WeakDecides P (andFn 4)) :
    12 ≤ P.toList.length :=
  three_mul_le_length_of_weakDecides_andFn (by decide) hP

/-! #### Concrete length-12 witnesses for `AND₄` in `S₅` and `A₆` -/

/-- Exact 3-cycle output `(0 4 2) = ![4, 1, 0, 3, 2]` of the length-12 `S₅` witness under
`(p * q) i = p (q i)`. -/
def s5And4Output : Perm (Fin 5) :=
  ⟨![4, 1, 0, 3, 2], ![2, 1, 4, 3, 0], by decide, by decide⟩

theorem s5And4Output_eq_cycle : s5And4Output = ([0, 4, 2] : List (Fin 5)).formPerm := by decide

theorem s5And4Output_ne_one : s5And4Output ≠ 1 := by decide

/-- Concrete length-12 `AND₄` permutation branching program in `S₅` via transpositions:
`u_L = (1 2)^{x₁} (0 1)^{x₀} (1 2)^{x₁}`, `u_R = (2 3)^{x₃} (3 4)^{x₂} (2 3)^{x₃}`,
`P = [u_L, u_R]`. -/
def s5And4Witness : MonoidProgram (Fin 4) Bool (Perm (Fin 5)) :=
  let t01 : Perm (Fin 5) := Equiv.swap 0 1
  let t12 : Perm (Fin 5) := Equiv.swap 1 2
  let t23 : Perm (Fin 5) := Equiv.swap 2 3
  let t34 : Perm (Fin 5) := Equiv.swap 3 4
  let uL : MonoidProgram (Fin 4) Bool (Perm (Fin 5)) :=
    FreeMonoid.ofList [Instruction.cond 1 t12 1, Instruction.cond 0 t01 1, Instruction.cond 1 t12 1]
  let uR : MonoidProgram (Fin 4) Bool (Perm (Fin 5)) :=
    FreeMonoid.ofList [Instruction.cond 3 t23 1, Instruction.cond 2 t34 1, Instruction.cond 3 t23 1]
  uL * uR * uL.inv * uR.inv

theorem length_s5And4Witness : s5And4Witness.toList.length = 12 := by
  simp [s5And4Witness]

theorem computes_s5And4Witness : s5And4Witness.Computes s5And4Output (andFn 4) := by
  intro x
  have hval : x = ![x 0, x 1, x 2, x 3] := by
    funext i
    fin_cases i <;> rfl
  rw [hval]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> decide

theorem weakDecides_s5And4Witness : WeakDecides s5And4Witness (andFn 4) :=
  computes_imp_weakDecides computes_s5And4Witness s5And4Output_ne_one

/-- Exact length `L_{S₅}^{weak}(AND₄) = 12` (lower bound + matched concrete witness). -/
theorem exact_min_length_and4_s5 :
    (∀ P : MonoidProgram (Fin 4) Bool (Perm (Fin 5)),
      WeakDecides P (andFn 4) → 12 ≤ P.toList.length) ∧
    (s5And4Witness.toList.length = 12 ∧
      s5And4Witness.Computes s5And4Output (andFn 4) ∧
      WeakDecides s5And4Witness (andFn 4)) :=
  ⟨fun _ h => twelve_le_length_of_weakDecides_and4 h,
    length_s5And4Witness, computes_s5And4Witness, weakDecides_s5And4Witness⟩

/-- Exact length `L_{A₆}^{weak}(AND₄) = 12`, reusing `BarringtonA6D8.a6And4UnitProg` whose every
non-identity branch letter lies in the single involution class `C_{2,2}`. -/
theorem exact_min_length_and4_a6 :
    (∀ P : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 6)),
      WeakDecides P (andFn 4) → 12 ≤ P.toList.length) ∧
    (Cslib.Circuits.Boolean.BarringtonA6D8.a6And4UnitProg.toList.length = 12 ∧
      Cslib.Circuits.Boolean.BarringtonA6D8.a6And4UnitProg.Computes
        Cslib.Circuits.Boolean.BarringtonA6D8.a6 (andFn 4) ∧
      WeakDecides Cslib.Circuits.Boolean.BarringtonA6D8.a6And4UnitProg (andFn 4)) := by
  have hcomp := Cslib.Circuits.Boolean.BarringtonA6D8.computes_a6And4UnitProg
  have hne : Cslib.Circuits.Boolean.BarringtonA6D8.a6 ≠ 1 := by decide
  exact ⟨fun _ h => twelve_le_length_of_weakDecides_and4 h,
    Cslib.Circuits.Boolean.BarringtonA6D8.length_a6And4UnitProg,
    hcomp, computes_imp_weakDecides hcomp hne⟩

/-! ### Section 4: Lemma W4-TI & Theorem W4b (TI-centralizer upgrade, finite or infinite `G`) -/

/-- A subgroup `H ≤ G` is *trivial-intersection (TI)* if `g H g⁻¹ ∩ H ∈ {⊥, H}` for every
`g ∈ G`. -/
def IsTISubgroup {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ g : G,
    Subgroup.map (MulAut.conj g).toMonoidHom H ⊓ H = ⊥ ∨
    Subgroup.map (MulAut.conj g).toMonoidHom H ⊓ H = H

/-- A group `G` is a *TI-centralizer group* if `C_G(a)` is TI for every `a ≠ 1`. -/
def IsTICentralizerGroup (G : Type*) [Group G] : Prop :=
  ∀ a : G, a ≠ 1 → IsTISubgroup (Subgroup.centralizer {a})

/-- A group `G` is a *CA-group* (centralizer-abelian) if `C_G(a)` is abelian for every `a ≠ 1`. -/
def IsCAGroup (G : Type*) [Group G] : Prop :=
  ∀ a : G, a ≠ 1 →
    ∀ x ∈ Subgroup.centralizer ({a} : Set G), ∀ y ∈ Subgroup.centralizer ({a} : Set G),
      x * y = y * x

/-- **CA-group implies TI-centralizer (valid for all finite and infinite groups):**
if `1 ≠ x ∈ g C_G(a) g⁻¹ ∩ C_G(a) = C_G(g a g⁻¹) ∩ C_G(a)`, then
`C_G(a) = C_G(x) = C_G(g a g⁻¹)`. -/
theorem IsCAGroup.isTICentralizerGroup {G : Type*} [Group G] (hCA : IsCAGroup G) :
    IsTICentralizerGroup G := by
  intro a ha g
  let H := Subgroup.centralizer ({a} : Set G)
  by_cases hbot : Subgroup.map (MulAut.conj g).toMonoidHom H ⊓ H = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ x ∈ Subgroup.map (MulAut.conj g).toMonoidHom H ⊓ H, x ≠ 1 := by
      by_contra h
      push Not at h
      apply hbot
      ext x
      simp only [Subgroup.mem_bot]
      exact ⟨fun hx => h x hx, fun hx => hx ▸ one_mem _⟩
    obtain ⟨x, ⟨hxConj, hxH⟩, hxne⟩ := hex
    obtain ⟨y, hyH, hgy⟩ := Subgroup.mem_map.mp hxConj
    have hconj_eq : g * y * g⁻¹ = x := by
      simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using hgy
    let b := g * a * g⁻¹
    have hbne : b ≠ 1 := by
      intro hb
      apply ha
      calc a = g⁻¹ * (g * a * g⁻¹) * g := by group
        _ = 1 := by rw [show g * a * g⁻¹ = 1 from hb, mul_one, inv_mul_cancel]
    have hya : a * y = y * a := (Subgroup.mem_centralizer_iff.mp hyH) a rfl
    have hxb : x ∈ Subgroup.centralizer ({b} : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz, ← hconj_eq]
      calc (g * a * g⁻¹) * (g * y * g⁻¹) = g * (a * y) * g⁻¹ := by group
        _ = g * (y * a) * g⁻¹ := by rw [hya]
        _ = (g * y * g⁻¹) * (g * a * g⁻¹) := by group
    have h_le : H ≤ Subgroup.map (MulAut.conj g).toMonoidHom H := by
      intro z hzH
      have hzx : z ∈ Subgroup.centralizer ({x} : Set G) := by
        rw [Subgroup.mem_centralizer_iff]
        intro w hw
        rw [Set.mem_singleton_iff.mp hw]
        exact hCA a ha x hxH z hzH
      have hbx : b ∈ Subgroup.centralizer ({x} : Set G) := by
        rw [Subgroup.mem_centralizer_iff]
        intro w hw
        rw [Set.mem_singleton_iff.mp hw]
        exact ((Subgroup.mem_centralizer_iff.mp hxb) b rfl).symm
      have hzb : z * b = b * z := hCA x hxne z hzx b hbx
      refine Subgroup.mem_map.mpr ⟨g⁻¹ * z * g, ?_, ?_⟩
      · rw [Subgroup.mem_centralizer_iff]
        intro w hw
        rw [Set.mem_singleton_iff.mp hw]
        calc a * (g⁻¹ * z * g) = g⁻¹ * (g * a * g⁻¹ * z) * g := by group
          _ = g⁻¹ * (z * (g * a * g⁻¹)) * g := by rw [show g * a * g⁻¹ = b from rfl, hzb]
          _ = (g⁻¹ * z * g) * a := by group
      · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        group
    exact inf_eq_right.mpr h_le

/-- **Bidirectional infinite-group TI normalizer step:** applying `IsTISubgroup H` at **both**
`g` and `g⁻¹` proves `g ∈ Subgroup.normalizer (H : Set G)` (aligned directly with Mathlib's
`Subgroup.normalizer`) without any finiteness assumption on `G` or `H`. -/
theorem IsTISubgroup.mem_normalizer_of_conj {G : Type*} [Group G] {H : Subgroup G}
    (hTI : IsTISubgroup H) {b g : G} (hb : b ∈ H) (hbne : b ≠ 1) (hgb : g * b * g⁻¹ ∈ H) :
    g ∈ Subgroup.normalizer (H : Set G) := by
  let x := g * b * g⁻¹
  have hxne : x ≠ 1 := by
    intro hx
    apply hbne
    calc b = g⁻¹ * (g * b * g⁻¹) * g := by group
      _ = g⁻¹ * x * g := rfl
      _ = 1 := by rw [hx, mul_one, inv_mul_cancel]
  have hx_in_g : x ∈ Subgroup.map (MulAut.conj g).toMonoidHom H ⊓ H :=
    ⟨Subgroup.mem_map.mpr ⟨b, hb, rfl⟩, hgb⟩
  have hle_g : H ≤ Subgroup.map (MulAut.conj g).toMonoidHom H := by
    rcases hTI g with hbot | heq
    · rw [hbot, Subgroup.mem_bot] at hx_in_g
      exact absurd hx_in_g hxne
    · exact inf_eq_right.mp heq
  have hb_in_ginv : b ∈ Subgroup.map (MulAut.conj g⁻¹).toMonoidHom H ⊓ H := by
    refine ⟨Subgroup.mem_map.mpr ⟨x, hgb, ?_⟩, hb⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, x]
    group
  have hle_ginv : H ≤ Subgroup.map (MulAut.conj g⁻¹).toMonoidHom H := by
    rcases hTI g⁻¹ with hbot | heq
    · rw [hbot, Subgroup.mem_bot] at hb_in_ginv
      exact absurd hb_in_ginv hbne
    · exact inf_eq_right.mp heq
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    obtain ⟨y, hyH, hgy⟩ := Subgroup.mem_map.mp (hle_ginv hh)
    have : g⁻¹ * y * g = h := by
      simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using hgy
    have heq : g * h * g⁻¹ = y := by
      rw [← this]
      group
    simpa only [SetLike.mem_coe, heq] using hyH
  · intro hgh
    obtain ⟨y, hyH, hgy⟩ := Subgroup.mem_map.mp (hle_g hgh)
    have : g * y * g⁻¹ = g * h * g⁻¹ := by
      simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using hgy
    have heq : h = y := by
      calc h = g⁻¹ * (g * h * g⁻¹) * g := by group
        _ = g⁻¹ * (g * y * g⁻¹) * g := by rw [this]
        _ = y := by group
    simpa only [SetLike.mem_coe, heq] using hyH

/-- **Lemma W4-TI (`m2-rd2` precision note):** in a `(1, 2, 2)` program separating `AND₃` via a
subgroup `H ≤ G`, no instruction of `y₁, y₂, y₃` itself can be constant (`gₜ = hₜ`), because
dropping such an own-variable step strictly lowers its read count (`0` for `y₁` or `≤ 1` for
`y₂, y₃`), immediately contradicting Lemma 1. (By contrast, dropping constant instructions coming
from *restricted external* variables preserves `(1, 2, 2)`.) -/
theorem not_eq_branches_of_separatesSubgroup_and3_profile_122 {G : Type*} [Group G]
    {w : MonoidProgram (Fin 3) Bool G} {H : Subgroup G}
    (hw : SeparatesSubgroup w H (andFn 3))
    (hc0 : readCount w 0 = 1) (hc1 : readCount w 1 = 2) (hc2 : readCount w 2 = 2) :
    ∀ I ∈ w.toList, I.select true ≠ I.select false := by
  intro I hI hconst
  have hpi : w.eval (fun _ => false) ∈ H := (hw _).mpr (by decide)
  obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hI
  have hnorm_append : ∀ (pref : G) (a b : List (Instruction (Fin 3) Bool G)),
      normalizeList pref (a ++ b) =
        normalizeList pref a ++
          normalizeList (pref * (a.map (·.select false)).prod) b := by
    intro pref a b
    induction a generalizing pref with
    | nil => simp [normalizeList]
    | cons J rest ih =>
      simp only [List.cons_append, normalizeList, List.map_cons, List.prod_cons, ih, mul_assoc]
  let pref1 : G := (l1.map (·.select false)).prod
  let w0list : List (Instruction (Fin 3) Bool G) :=
    normalizeList 1 l1 ++ normalizeList (pref1 * I.select false) l2
  let w' : MonoidProgram (Fin 3) Bool G := FreeMonoid.ofList w0list
  have heval_eq : ∀ x : Fin 3 → Bool, (normalize w).eval x = w'.eval x := by
    intro x
    simp only [normalize, MonoidProgram.eval_eq_prod, hsplit,
      hnorm_append, one_mul, normalizeList, List.map_append, List.map_cons, List.prod_append,
      List.prod_cons, w', w0list, pref1, Instruction.eval_cond, hconst, mul_inv_cancel, mul_one,
      Bool.cond_self]
  have hw'_sep : SeparatesSubgroup w' H (andFn 3) := fun x => by
    have hx := hw x
    rw [eval_eq_eval_normalize_mul w x, heval_eq x, H.mul_mem_cancel_right hpi] at hx
    exact hx
  have hrc : ∀ j : Fin 3, readCount w' j + (if I.var = j then 1 else 0) = readCount w j := by
    intro j
    simp only [readCount, w', w0list, List.map_append,
      map_var_normalizeList, List.count_append, hsplit, List.map_cons, List.count_cons,
      beq_iff_eq]
    omega
  by_cases hv0 : I.var = 0
  · have h0 := one_le_readCount_of_separatesSubgroup_andFn hw'_sep 0
    have hr0 := hrc 0
    rw [hv0, ite_eq_left rfl, hc0] at hr0
    omega
  · have h0 : readCount w' 0 = 1 := by
      have hr0 := hrc 0
      rw [ite_eq_right hv0, hc0] at hr0
      omega
    have hvi : readCount w' I.var = 1 := by
      have hri := hrc I.var
      have hci : readCount w I.var = 2 := by
        match h : I.var with
        | ⟨0, _⟩ => exact absurd h hv0
        | ⟨1, _⟩ => exact hc1
        | ⟨2, _⟩ => exact hc2
      rw [ite_eq_left rfl, hci] at hri
      omega
    exact hv0 (subgroup_readOne_unique hw'_sep h0 hvi).symm

/-- **Lemma W4-TI (General `(1, 2, 2)` obstruction, finite or infinite `G`):** no `G`-program
with read-count profile `(1, 2, 2)` separates `AND₃` via a trivial-intersection subgroup `H ≤ G`
(any variable interleaving, any two-branch instructions, no finiteness assumption). -/
theorem not_separatesSubgroup_and3_of_ti_profile_122 {G : Type*} [Group G]
    {H : Subgroup G} (hTI : IsTISubgroup H)
    {w : MonoidProgram (Fin 3) Bool G} (hw : SeparatesSubgroup w H (andFn 3))
    (hc0 : readCount w 0 = 1) (hc1 : readCount w 1 = 2) (hc2 : readCount w 2 = 2) : False := by
  have hpi : w.eval (fun _ => false) ∈ H := (hw _).mpr (by decide)
  let w0 := normalize w
  have hw0_sep : SeparatesSubgroup w0 H (andFn 3) := fun x => by
    have hx := hw x
    rw [eval_eq_eval_normalize_mul w x, H.mul_mem_cancel_right hpi] at hx
    exact hx
  have hw0N : IsNormalized w0 := isNormalized_normalize w
  have hNc0 : (w0.toList.map Instruction.var).count 0 = 1 := by
    simpa only [readCount, w0] using (readCount_normalize w 0).trans hc0
  obtain ⟨lp, Ib, lq, hsplit, hIb, hcp, hcq⟩ := split_list_count_one w0.toList 0 hNc0
  let b : G := Ib.select true
  have hIbf : Ib.select false = 1 := hw0N Ib (by simp [hsplit])
  let p : MonoidProgram (Fin 2) Bool G := FreeMonoid.ofList (dropCoordList 0 lp)
  let q : MonoidProgram (Fin 2) Bool G := FreeMonoid.ofList (dropCoordList 0 lq)
  have hpN : IsNormalized p := by
    intro J hJ
    simp only [p, dropCoordList, List.mem_filterMap] at hJ
    obtain ⟨I, hI, hmap⟩ := hJ
    obtain ⟨j, _, rfl⟩ := Option.map_eq_some_iff.mp hmap
    exact hw0N I (hsplit.symm ▸ List.mem_append_left _ hI)
  have heval_ins : ∀ (y1 : Bool) (y : Fin 2 → Bool),
      w0.eval ((0 : Fin 3).insertNth y1 y) =
        p.eval y * (if y1 then b else 1) * q.eval y := by
    intro y1 y
    rw [MonoidProgram.eval_eq_prod, hsplit]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      eval_dropCoordList 0 lp hcp y1 y, eval_dropCoordList 0 lq hcq y1 y,
      eval_instruction_insertNth hIb hIbf y1 y]
    simp only [b, p, q, MonoidProgram.eval_eq_prod]
    group
  have hpq_mem : ∀ y : Fin 2 → Bool, p.eval y * q.eval y ∈ H := by
    intro y
    have h0 := (hw0_sep ((0 : Fin 3).insertNth false y)).mpr (by
      simp only [andFn, decide_eq_false_iff_not, not_forall]
      exact ⟨0, by simp⟩)
    rw [heval_ins false y] at h0
    simpa only [Bool.false_eq_true, ↓reduceIte, mul_one] using h0
  have hconj_iff : ∀ y : Fin 2 → Bool,
      p.eval y * b * (p.eval y)⁻¹ ∈ H ↔ andFn 2 y = false := by
    intro y
    have h1 := hw0_sep ((0 : Fin 3).insertNth true y)
    have hrew : w0.eval ((0 : Fin 3).insertNth true y) =
        (p.eval y * b * (p.eval y)⁻¹) * (p.eval y * q.eval y) := by
      rw [heval_ins true y]
      simp only [↓reduceIte]
      group
    rw [hrew, H.mul_mem_cancel_right (hpq_mem y)] at h1
    rw [h1, andFn_insertNth_true 0 y]
  have hp00 : p.eval ![false, false] = 1 := by
    have heq : (![false, false] : Fin 2 → Bool) = fun _ => false := by
      funext i
      fin_cases i <;> rfl
    rw [heq]
    exact eval_allFalse_of_isNormalized hpN
  have hbH : b ∈ H := by
    have := (hconj_iff ![false, false]).mpr (by decide)
    simpa only [hp00, one_mul, inv_one, mul_one] using this
  have h11_not : p.eval ![true, true] * b * (p.eval ![true, true])⁻¹ ∉ H := fun h => by
    have hfalse := (hconj_iff ![true, true]).mp h
    simp [andFn] at hfalse
  have hbne : b ≠ 1 := by
    intro hb1
    apply h11_not
    rw [hb1, mul_one, mul_inv_cancel]
    exact H.one_mem
  let NH := Subgroup.normalizer (H : Set G)
  have hnorm10 : p.eval ![true, false] ∈ NH :=
    hTI.mem_normalizer_of_conj hbH hbne ((hconj_iff ![true, false]).mpr (by decide))
  have hnorm01 : p.eval ![false, true] ∈ NH :=
    hTI.mem_normalizer_of_conj hbH hbne ((hconj_iff ![false, true]).mpr (by decide))
  have hsum_rc : ∀ j : Fin 2,
      readCount p j + readCount q j = readCount w ((0 : Fin 3).succAbove j) := by
    intro j
    rw [← readCount_normalize w ((0 : Fin 3).succAbove j)]
    have hp_c : readCount p j = (lp.map Instruction.var).count ((0 : Fin 3).succAbove j) :=
      count_dropCoordList 0 lp j
    have hq_c : readCount q j = (lq.map Instruction.var).count ((0 : Fin 3).succAbove j) :=
      count_dropCoordList 0 lq j
    have hne : (0 : Fin 3).succAbove j ≠ 0 := Fin.succAbove_ne 0 j
    rw [hp_c, hq_c]
    change _ = (w0.toList.map Instruction.var).count ((0 : Fin 3).succAbove j)
    rw [hsplit]
    simp only [List.map_append, List.map_cons, List.count_append, List.count_cons, beq_iff_eq,
      hIb, ite_eq_right hne.symm]
    omega
  have ha_sum : readCount p 0 + readCount q 0 = 2 := by
    simpa using (hsum_rc 0).trans hc1
  have hb_sum : readCount p 1 + readCount q 1 = 2 := by
    simpa using (hsum_rc 1).trans hc2
  have hp11_norm : p.eval ![true, true] ∈ NH := by
    have hH_le : ∀ h ∈ H, h ∈ NH := fun h hh => Subgroup.le_normalizer hh
    have hfrom_q (y : Fin 2 → Bool) (hyN : p.eval y ∈ NH)
        (hqeq : q.eval ![true, true] = q.eval y) : p.eval ![true, true] ∈ NH := by
      have hqnorm : q.eval y ∈ NH := by
        rw [show q.eval y = (p.eval y)⁻¹ * (p.eval y * q.eval y) by group]
        exact mul_mem (inv_mem hyN) (hH_le _ (hpq_mem y))
      rw [show p.eval ![true, true] =
          (p.eval ![true, true] * q.eval ![true, true]) * (q.eval ![true, true])⁻¹ by group]
      exact mul_mem (hH_le _ (hpq_mem ![true, true])) (inv_mem (hqeq ▸ hqnorm))
    by_cases ha0 : readCount p 0 = 0
    · have heq : p.eval ![true, true] = p.eval ![false, true] :=
        eval_congr_of_readCount_zero fun i hi => by
          match i with
          | ⟨0, _⟩ => exact absurd ha0 hi
          | ⟨1, _⟩ => rfl
      exact heq ▸ hnorm01
    · by_cases hb0 : readCount p 1 = 0
      · have heq : p.eval ![true, true] = p.eval ![true, false] :=
          eval_congr_of_readCount_zero fun i hi => by
            match i with
            | ⟨0, _⟩ => rfl
            | ⟨1, _⟩ => exact absurd hb0 hi
        exact heq ▸ hnorm10
      · by_cases ha1 : readCount p 0 = 1
        · by_cases hb1 : readCount p 1 = 1
          · rcases eval_11_of_isNormalized_count_one_one hpN ha1 hb1 with heq | heq
            · exact heq ▸ mul_mem hnorm10 hnorm01
            · exact heq ▸ mul_mem hnorm01 hnorm10
          · -- `(alpha, beta) = (1, 2)`: `q` contains no `y_3` (`readCount q 1 = 0`).
            have hq1 : readCount q 1 = 0 := by omega
            refine hfrom_q ![true, false] hnorm10 (eval_congr_of_readCount_zero fun i hi => ?_)
            match i with
            | ⟨0, _⟩ => rfl
            | ⟨1, _⟩ => exact absurd hq1 hi
        · by_cases hb1 : readCount p 1 = 1
          · -- `(alpha, beta) = (2, 1)`: `q` contains no `y_2` (`readCount q 0 = 0`).
            have hq0 : readCount q 0 = 0 := by omega
            refine hfrom_q ![false, true] hnorm01 (eval_congr_of_readCount_zero fun i hi => ?_)
            match i with
            | ⟨0, _⟩ => exact absurd hq0 hi
            | ⟨1, _⟩ => rfl
          · -- `(alpha, beta) = (2, 2)`: `q` is empty (`q.eval = 1`).
            have hqlen : q.toList.length = 0 := by
              rw [← sum_readCount_eq_length, Fin.sum_univ_two]
              omega
            have hq1 : q.eval ![true, true] = 1 := by
              rw [MonoidProgram.eval_eq_prod, List.eq_nil_of_length_eq_zero hqlen]
              rfl
            have hpH : p.eval ![true, true] ∈ H := by
              simpa only [hq1, mul_one] using hpq_mem ![true, true]
            exact hH_le _ hpH
  exact h11_not ((Subgroup.mem_normalizer_iff.mp hp11_norm b).mp hbH)

/-- Consequence of Lemma W4-TI: if `u` separates `ANDₘ` via a TI subgroup `H ≤ G` and has some
variable of read count `1`, then at most one variable has read count `2`. -/
theorem ti_readTwo_unique_of_readOne {m : ℕ} {G : Type*} [Group G]
    {u : MonoidProgram (Fin m) Bool G} {H : Subgroup G}
    (hTI : IsTISubgroup H) (hu : SeparatesSubgroup u H (andFn m))
    {i1 i2 i3 : Fin m} (h1 : readCount u i1 = 1) (h2 : readCount u i2 = 2)
    (h3 : readCount u i3 = 2) : i2 = i3 := by
  by_contra h23
  have h12 : i1 ≠ i2 := fun h => by
    rw [h] at h1
    omega
  have h13 : i1 ≠ i3 := fun h => by
    rw [h] at h1
    omega
  let e : Fin 3 → Fin m := ![i1, i2, i3]
  have he : Function.Injective e := by
    intro a b hab
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact absurd hab h12
    | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hab.symm h12
    | ⟨0, _⟩, ⟨2, _⟩ => exact absurd hab h13
    | ⟨2, _⟩, ⟨0, _⟩ => exact absurd hab.symm h13
    | ⟨1, _⟩, ⟨2, _⟩ => exact absurd hab h23
    | ⟨2, _⟩, ⟨1, _⟩ => exact absurd hab.symm h23
  let Q := restrictEmbed e u
  have hQsep := separatesSubgroup_restrictEmbed_andFn (by decide) he hu
  have hc0 : readCount Q 0 = 1 := by simpa [Q, e] using (readCount_restrictEmbed he u 0).trans h1
  have hc1 : readCount Q 1 = 2 := by simpa [Q, e] using (readCount_restrictEmbed he u 1).trans h2
  have hc2 : readCount Q 2 = 2 := by simpa [Q, e] using (readCount_restrictEmbed he u 2).trans h3
  exact not_separatesSubgroup_and3_of_ti_profile_122 hTI hQsep hc0 hc1 hc2

/-- Sum bound when a TI-separating program has a read-1 variable: `3 * m ≤ ∑ readCount + 3`. -/
private theorem ti_sum_readCount_of_exists_one {m : ℕ} {G : Type*} [Group G]
    {u : MonoidProgram (Fin m) Bool G} {H : Subgroup G}
    (hTI : IsTISubgroup H) (hu : SeparatesSubgroup u H (andFn m))
    (hex : ∃ j : Fin m, readCount u j = 1) :
    3 * m ≤ (∑ j : Fin m, readCount u j) + 3 := by
  obtain ⟨j1, hj1⟩ := hex
  have hcard1 : (Finset.univ.filter fun j : Fin m => readCount u j = 1).card ≤ 1 :=
    card_readCount_eq_one_le_one hu
  have hcard2 : (Finset.univ.filter fun j : Fin m => readCount u j = 2).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact ti_readTwo_unique_of_readOne hTI hu hj1 ha hb
  have hpt : ∀ j : Fin m,
      3 ≤ readCount u j +
        (if readCount u j = 1 then 2 else 0) +
        (if readCount u j = 2 then 1 else 0) := by
    intro j
    have hge := one_le_readCount_of_separatesSubgroup_andFn hu j
    split_ifs <;> omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun j _ => hpt j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
    Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
    at hsum
  omega

/-- Sum bound when a separating program has no read-1 variable: `2 * m ≤ ∑ readCount`. -/
private theorem sum_readCount_of_no_one {m : ℕ} {G : Type*} [Group G]
    {u : MonoidProgram (Fin m) Bool G} {H : Subgroup G}
    (hu : SeparatesSubgroup u H (andFn m))
    (hno : ∀ j : Fin m, readCount u j ≠ 1) :
    2 * m ≤ ∑ j : Fin m, readCount u j := by
  have hpt : ∀ j : Fin m, 2 ≤ readCount u j := fun j => by
    have := one_le_readCount_of_separatesSubgroup_andFn hu j
    have := hno j
    omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun j _ => hpt j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hsum
  exact hsum

/-- **Theorem W4b(1) (`q = 2 ⇒ |P| ≥ 6n - 10`):** in any (finite or infinite) TI-centralizer
group `G`, if `P` weakly decides `ANDₙ` (`n ≥ 4`) and has `2` variables of read count `2`, then
`6 * n - 10 ≤ P.toList.length`. -/
theorem six_mul_sub_ten_le_length_of_ti_q_eq_two {n : ℕ} (hn : 4 ≤ n)
    {G : Type*} [Group G] (hTI : IsTICentralizerGroup G)
    {P : MonoidProgram (Fin n) Bool G} (hP : WeakDecides P (andFn n))
    (hq : (Finset.univ.filter fun i : Fin n => readCount P i = 2).card = 2) :
    6 * n - 10 ≤ P.toList.length := by
  have hlt : 1 < (Finset.univ.filter fun i : Fin n => readCount P i = 2).card := by omega
  obtain ⟨i0, hi0, i1, hi1, hne⟩ := Finset.one_lt_card.mp hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0 hi1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨D⟩ := interior_exterior_duality (by omega) hP hi0
  obtain ⟨j1, hj1⟩ := Fin.exists_succAbove_eq hne.symm
  have hadd1 := D.readCount_add j1
  rw [hj1, hi1] at hadd1
  have hc1 : readCount D.interior j1 = 1 := by
    have := one_le_readCount_of_separatesSubgroup_andFn D.interior_sep j1
    have := one_le_readCount_of_separatesSubgroup_andFn D.exterior_sep j1
    omega
  have ho1 : readCount D.exterior j1 = 1 := by omega
  have hTIa := hTI D.a D.a_ne_one
  have hsc := ti_sum_readCount_of_exists_one hTIa D.interior_sep ⟨j1, hc1⟩
  have hso := ti_sum_readCount_of_exists_one hTIa D.exterior_sep ⟨j1, ho1⟩
  have hlen := D.length_eq hi0
  omega

/-- **Theorem W4b(2) (`q = 1 ⇒ |P| ≥ 4n - 2`):** in any (finite or infinite) TI-centralizer
group `G`, if `P` weakly decides `ANDₙ` (`n ≥ 4`) and reads some variable twice, then
`4 * n - 2 ≤ P.toList.length` (the `q = 1` lower bound from this case split, proved tight at
`n = 4` in `exact_min_length_and4_read2_a5`; note `4n - 2 ≤ 5n - 6 ≤ 6n - 10` for all `n ≥ 4`). -/
theorem four_mul_sub_two_le_length_of_ti_readCount_eq_two {n : ℕ} (hn : 4 ≤ n)
    {G : Type*} [Group G] (hTI : IsTICentralizerGroup G)
    {P : MonoidProgram (Fin n) Bool G} (hP : WeakDecides P (andFn n))
    (h2 : ∃ i : Fin n, readCount P i = 2) :
    4 * n - 2 ≤ P.toList.length := by
  obtain ⟨i0, hr0⟩ := h2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨D⟩ := interior_exterior_duality (by omega) hP hr0
  have hTIa := hTI D.a D.a_ne_one
  have hlen := D.length_eq hr0
  have htwo (u : MonoidProgram (Fin m) Bool G)
      (hu : SeparatesSubgroup u (Subgroup.centralizer {D.a}) (andFn m)) :
      2 * m ≤ ∑ j : Fin m, readCount u j := by
    by_cases hex : ∃ j : Fin m, readCount u j = 1
    · have := ti_sum_readCount_of_exists_one hTIa hu hex
      omega
    · push Not at hex
      exact sum_readCount_of_no_one hu hex
  have hsc := htwo D.interior D.interior_sep
  have hso := htwo D.exterior D.exterior_sep
  omega

/-- Explicit `q = 1` corollary phrasing of Theorem W4b(2). -/
theorem four_mul_sub_two_le_length_of_ti_q_eq_one {n : ℕ} (hn : 4 ≤ n)
    {G : Type*} [Group G] (hTI : IsTICentralizerGroup G)
    {P : MonoidProgram (Fin n) Bool G} (hP : WeakDecides P (andFn n))
    (hq : (Finset.univ.filter fun i : Fin n => readCount P i = 2).card = 1) :
    4 * n - 2 ≤ P.toList.length := by
  have hpos : 0 < (Finset.univ.filter fun i : Fin n => readCount P i = 2).card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact four_mul_sub_two_le_length_of_ti_readCount_eq_two hn hTI hP ⟨i, hi⟩

/-- **Theorem W4b(3) (`n = 4`, `min_i r_i = 2 ⇒ |P| ≥ 14`):** in every TI-centralizer group `G`,
no weak-decision `AND₄` program reading some variable twice has length below `14`. -/
theorem fourteen_le_length_of_ti_and4_readCount_eq_two {G : Type*} [Group G]
    (hTI : IsTICentralizerGroup G) {P : MonoidProgram (Fin 4) Bool G}
    (hP : WeakDecides P (andFn 4)) (h2 : ∃ i : Fin 4, readCount P i = 2) :
    14 ≤ P.toList.length :=
  four_mul_sub_two_le_length_of_ti_readCount_eq_two (by decide) hTI hP h2

/-! #### Concrete CA-group and TI-centralizer proofs for `S₃`, `A₄`, and `A₅` -/

/-- Helper: concrete `cycleType` for a single cycle written as `l.formPerm`. -/
private theorem cycleType_of_formPerm {w : ℕ} {σ : Perm (Fin w)} (l : List (Fin w)) {k : ℕ}
    (heq : σ = l.formPerm) (hl : l.Nodup) (hn : 2 ≤ l.length) (hcard : σ.supportFinset.card = k) :
    σ.cycleType = {k} := by
  rw [Equiv.Perm.cycleType_eq [σ] (by simp)
    (by
      simp only [List.mem_singleton, forall_eq, heq]
      exact List.isCycle_formPerm hl hn)
    (by simp)]
  simp [hcard]

/-- `S₃ = Perm (Fin 3)` is a CA-group (hence a TI-centralizer group). -/
theorem isCAGroup_perm3 : IsCAGroup (Perm (Fin 3)) := by
  let t : Fin 6 → Perm (Fin 3) := ![
    1,
    Equiv.swap 0 1,
    Equiv.swap 0 2,
    Equiv.swap 1 2,
    ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩,
    ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
  ]
  have hsurj : ∀ p : Perm (Fin 3), ∃ k : Fin 6, p = t k := by
    have htbl : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
        ∃ k : Fin 6, t k 0 = a ∧ t k 1 = b ∧ t k 2 = c := by decide
    intro p
    obtain ⟨k, h0, h1, h2⟩ := htbl (p 0) (p 1) (p 2)
      (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    refine ⟨k, Perm.ext fun i => ?_⟩
    match i with
    | ⟨0, _⟩ => exact h0.symm
    | ⟨1, _⟩ => exact h1.symm
    | ⟨2, _⟩ => exact h2.symm
  have hcomm : ∀ ka kx : Fin 6,
      t ka ≠ 1 → t ka * t kx = t kx * t ka →
        ∃ n : Fin 3, t kx = t ka ^ n.val := by decide
  intro a ha x hx y hy
  obtain ⟨ka, rfl⟩ := hsurj a
  obtain ⟨kx, rfl⟩ := hsurj x
  obtain ⟨ky, rfl⟩ := hsurj y
  obtain ⟨nx, hnx⟩ := hcomm ka kx ha ((Subgroup.mem_centralizer_iff.mp hx) _ rfl)
  obtain ⟨ny, hny⟩ := hcomm ka ky ha ((Subgroup.mem_centralizer_iff.mp hy) _ rfl)
  rw [hnx, hny, ← pow_add, ← pow_add, add_comm]

theorem isTICentralizerGroup_perm3 : IsTICentralizerGroup (Perm (Fin 3)) :=
  isCAGroup_perm3.isTICentralizerGroup

/-- A permutation commuting with `p` matches `p ^ k` on the entire `p`-orbit of `x0`
once it matches `p ^ k` at `x0`. -/
private theorem perm_comm_apply_eq_pow {α : Type*} {p z : Perm α}
    (h : p * z = z * p) {x0 : α} {k m : ℕ} (hx : z x0 = (p ^ k) x0) :
    z ((p ^ m) x0) = (p ^ k) ((p ^ m) x0) := by
  have hm : (p ^ m) * z = z * (p ^ m) := Commute.pow_left h m
  have h1 : (p ^ m) (z x0) = z ((p ^ m) x0) := congrArg (fun q : Perm α => q x0) hm
  rw [← h1, hx, ← Perm.mul_apply, ← Perm.mul_apply, ← pow_add, ← pow_add, add_comm]

/-- Helper: conjugating inside `S_w` suffices to prove centralizer abelianness inside `A_w`. -/
private theorem centralizer_abelian_alternating_of_perm_conj {w : ℕ}
    {a r : alternatingGroup (Fin w)}
    (hct : r.val.cycleType = a.val.cycleType)
    (hr : ∀ x y : alternatingGroup (Fin w),
      (r : Perm (Fin w)) * x.val = x.val * r.val →
      (r : Perm (Fin w)) * y.val = y.val * r.val →
      x.val * y.val = y.val * x.val) :
    ∀ x ∈ Subgroup.centralizer ({a} : Set (alternatingGroup (Fin w))),
      ∀ y ∈ Subgroup.centralizer ({a} : Set (alternatingGroup (Fin w))), x * y = y * x := by
  obtain ⟨u, hc⟩ := Equiv.Perm.isConj_iff_cycleType_eq.mpr hct
  rw [SemiconjBy] at hc
  let c : Perm (Fin w) := (u : Perm (Fin w))
  have hca : c * r.val * c⁻¹ = a.val := by
    rw [show c * r.val = a.val * c from hc, mul_inv_cancel_right]
  let conjA (z : alternatingGroup (Fin w)) : alternatingGroup (Fin w) :=
    ⟨c⁻¹ * z.val * c, by
      rw [mem_alternatingGroup, map_mul, map_mul, map_inv, z.property]
      group⟩
  have hcomm (z : alternatingGroup (Fin w))
      (hz : z ∈ Subgroup.centralizer ({a} : Set (alternatingGroup (Fin w)))) :
      r.val * (conjA z).val = (conjA z).val * r.val := by
    have haz : a.val * z.val = z.val * a.val :=
      congrArg Subtype.val ((Subgroup.mem_centralizer_iff.mp hz) a rfl)
    calc r.val * (c⁻¹ * z.val * c) = c⁻¹ * ((c * r.val * c⁻¹) * z.val) * c := by group
      _ = c⁻¹ * (a.val * z.val) * c := by rw [hca]
      _ = c⁻¹ * (z.val * a.val) * c := by rw [haz]
      _ = c⁻¹ * (z.val * (c * r.val * c⁻¹)) * c := by rw [← hca]
      _ = (c⁻¹ * z.val * c) * r.val := by group
  intro x hx y hy
  have hxy := hr (conjA x) (conjA y) (hcomm x hx) (hcomm y hy)
  apply Subtype.ext
  change x.val * y.val = y.val * x.val
  calc x.val * y.val = c * ((c⁻¹ * x.val * c) * (c⁻¹ * y.val * c)) * c⁻¹ := by group
    _ = c * ((c⁻¹ * y.val * c) * (c⁻¹ * x.val * c)) * c⁻¹ := by rw [hxy]
    _ = y.val * x.val := by group

/-- Helper: products of 2 swaps lie in `alternatingGroup (Fin w)`. -/
private theorem mem_alt_two {w : ℕ} {i j k l : Fin w} (h1 : i ≠ j) (h2 : k ≠ l) :
    Equiv.swap i j * Equiv.swap k l ∈ alternatingGroup (Fin w) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap h1, Equiv.Perm.sign_swap h2]
  rfl

/-- Helper: products of 4 swaps lie in `alternatingGroup (Fin w)`. -/
private theorem mem_alt_four {w : ℕ} {a b c d e f g h : Fin w}
    (h1 : a ≠ b) (h2 : c ≠ d) (h3 : e ≠ f) (h4 : g ≠ h) :
    Equiv.swap a b * Equiv.swap c d * Equiv.swap e f * Equiv.swap g h ∈
      alternatingGroup (Fin w) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_mul,
    Equiv.Perm.sign_swap h1, Equiv.Perm.sign_swap h2,
    Equiv.Perm.sign_swap h3, Equiv.Perm.sign_swap h4]
  rfl

private theorem a4_r22_comm_mem
    (z : alternatingGroup (Fin 4))
    (hrz : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) * z.val =
      z.val * (Equiv.swap 0 1 * Equiv.swap 2 3)) :
    z.val = 1 ∨
      z.val = ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩ ∨
      z.val = ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩ ∨
      z.val = ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩ := by
  let r : Perm (Fin 4) := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
  rw [show (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) = r by decide] at hrz
  let s : Fin 8 → Perm (Fin 4) := ![
    1, r,
    ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩,
    ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩,
    Equiv.swap 2 3, Equiv.swap 0 1,
    Equiv.swap 0 3 * Equiv.swap 0 1 * Equiv.swap 0 2,
    Equiv.swap 0 2 * Equiv.swap 0 1 * Equiv.swap 0 3
  ]
  have happ (i : Fin 4) : r (z.val i) = z.val (r i) :=
    congrArg (fun q : Perm (Fin 4) => q i) hrz
  have hz1 : z.val 1 = r (z.val 0) := (happ 0).symm
  have hz3 : z.val 3 = r (z.val 2) := (happ 2).symm
  have htbl : ∀ a c : Fin 4, a ≠ c → r a ≠ c →
      ∃ k : Fin 8, s k 0 = a ∧ s k 1 = r a ∧ s k 2 = c ∧ s k 3 = r c := by decide
  obtain ⟨k, h0, h1, h2, h3⟩ := htbl (z.val 0) (z.val 2)
    (z.val.injective.ne (by decide)) (hz1 ▸ z.val.injective.ne (by decide))
  have hzk : z.val = s k := Perm.ext fun i => by
    match i with
    | ⟨0, _⟩ => exact h0.symm
    | ⟨1, _⟩ => exact hz1.trans h1.symm
    | ⟨2, _⟩ => exact h2.symm
    | ⟨3, _⟩ => exact hz3.trans h3.symm
  have hodd (p : Perm (Fin 4)) (hp : Perm.sign p = -1) (hzp : z.val = p) : False := by
    have hsign : Perm.sign z.val = 1 := z.property
    rw [hzp, hp] at hsign
    exact absurd hsign (by decide)
  have hsign3 {p q u v : Fin 4} (h1 : p ≠ v) (h2 : p ≠ u) (h3 : p ≠ q) :
      Perm.sign (Equiv.swap p v * Equiv.swap p u * Equiv.swap p q) = -1 := by
    rw [map_mul, map_mul, Perm.sign_swap h1, Perm.sign_swap h2, Perm.sign_swap h3]
    rfl
  fin_cases k
  · exact Or.inl hzk
  · exact Or.inr (Or.inl hzk)
  · exact Or.inr (Or.inr (Or.inl hzk))
  · exact Or.inr (Or.inr (Or.inr hzk))
  · exact (hodd _ (Perm.sign_swap (by decide)) hzk).elim
  · exact (hodd _ (Perm.sign_swap (by decide)) hzk).elim
  · exact (hodd _ (hsign3 (by decide) (by decide) (by decide)) hzk).elim
  · exact (hodd _ (hsign3 (by decide) (by decide) (by decide)) hzk).elim

private theorem cycleType_alternating_le_five {w : ℕ} (hw : w ≤ 5) {a : alternatingGroup (Fin w)}
    (ha : a ≠ 1) :
    a.val.cycleType = {5} ∨ a.val.cycleType = {3} ∨ a.val.cycleType = {2, 2} := by
  have hsum : a.val.cycleType.sum ≤ 5 := by
    rw [Equiv.Perm.sum_cycleType]
    exact (Finset.card_le_univ _).trans (by
      simp only [Fintype.card_fin]
      exact hw)
  have hge2 : ∀ k ∈ a.val.cycleType, 2 ≤ k := fun _ hk => Equiv.Perm.two_le_of_mem_cycleType hk
  have hne0 : a.val.cycleType ≠ 0 := fun h => ha (Subtype.ext (Equiv.Perm.cycleType_eq_zero.mp h))
  have hsign : Perm.sign a.val = 1 := a.property
  rw [Equiv.Perm.sign_of_cycleType] at hsign
  generalize hs : a.val.cycleType = s at hsum hge2 hne0 hsign
  induction s using Multiset.induction with
  | empty => exact absurd rfl hne0
  | cons k t _ =>
    have hk := hge2 k (Multiset.mem_cons_self k t)
    simp only [Multiset.sum_cons] at hsum
    induction t using Multiset.induction with
    | empty =>
      have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · simp only [Multiset.sum_cons, Multiset.sum_zero, Multiset.card_cons,
          Multiset.card_zero] at hsign
        exact absurd hsign (by decide)
      · exact Or.inr (Or.inl rfl)
      · simp only [Multiset.sum_cons, Multiset.sum_zero, Multiset.card_cons,
          Multiset.card_zero] at hsign
        exact absurd hsign (by decide)
      · exact Or.inl rfl
    | cons k2 t2 _ =>
      have hk2 := hge2 k2 (Multiset.mem_cons_of_mem (Multiset.mem_cons_self k2 t2))
      simp only [Multiset.sum_cons] at hsum
      have ht2 : t2 = 0 := by
        cases t2 using Multiset.induction with
        | empty => rfl
        | cons k3 t3 _ =>
          have hk3 := hge2 k3 (Multiset.mem_cons_of_mem
            (Multiset.mem_cons_of_mem (Multiset.mem_cons_self k3 t3)))
          simp only [Multiset.sum_cons] at hsum
          omega
      subst ht2
      simp only [Multiset.sum_zero, add_zero] at hsum
      have : (k = 2 ∧ k2 = 2) ∨ (k = 2 ∧ k2 = 3) ∨ (k = 3 ∧ k2 = 2) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr rfl)
      · simp only [Multiset.sum_cons, Multiset.sum_zero, Multiset.card_cons,
          Multiset.card_zero] at hsign
        exact absurd hsign (by decide)
      · simp only [Multiset.sum_cons, Multiset.sum_zero, Multiset.card_cons,
          Multiset.card_zero] at hsign
        exact absurd hsign (by decide)

/-- `A₄ = alternatingGroup (Fin 4)` is a CA-group (hence a TI-centralizer group). -/
theorem isCAGroup_alternating4 : IsCAGroup (alternatingGroup (Fin 4)) := by
  intro a ha
  rcases cycleType_alternating_le_five (by omega) ha with h5 | h3 | h22
  · exfalso
    have hsum : a.val.cycleType.sum ≤ 4 := by
      rw [Equiv.Perm.sum_cycleType]
      exact (Finset.card_le_univ _).trans (by simp)
    rw [h5] at hsum
    norm_num at hsum
  · let p3 : Perm (Fin 4) := ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩
    let r3 : alternatingGroup (Fin 4) := ⟨p3, by
      rw [show p3 = Equiv.swap 0 2 * Equiv.swap 0 1 by decide]
      exact mem_alt_two (by decide) (by decide)⟩
    have hr3_ct : r3.val.cycleType = {3} :=
      cycleType_of_formPerm [0, 1, 2] (by decide) (by decide) (by decide) (by decide)
    refine centralizer_abelian_alternating_of_perm_conj (r := r3) (hr3_ct.trans h3.symm)
      fun x y hx hy => ?_
    have hcls (z : alternatingGroup (Fin 4)) (hrz : p3 * z.val = z.val * p3) :
        z.val = p3 ^ (z.val 0).val := by
      have hz3 : z.val 3 = 3 := (by decide : ∀ i : Fin 4, p3 i = i → i = 3) _
        (congrArg (fun q : Perm (Fin 4) => q 3) hrz)
      have h0 : ∀ a : Fin 4, a ≠ 3 → (p3 ^ a.val) 0 = a := by decide
      have hfix3 : ∀ k : Fin 4, (p3 ^ k.val) 3 = 3 := by decide
      refine Perm.ext fun i => ?_
      by_cases hi : i = 3
      · rw [hi, hz3, hfix3]
      · simpa only [h0 i hi] using
          perm_comm_apply_eq_pow hrz (h0 (z.val 0) (hz3 ▸ z.val.injective.ne (by decide))).symm
            (m := i.val)
    rw [hcls x hx, hcls y hy, ← pow_add, ← pow_add, add_comm]
  · refine centralizer_abelian_alternating_of_perm_conj
      (r := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, mem_alt_two (by decide) (by decide)⟩)
      ((Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)).trans h22.symm)
      fun x y hx hy => ?_
    rcases a4_r22_comm_mem x hx with h1 | h1 | h1 | h1 <;>
      rcases a4_r22_comm_mem y hy with h2 | h2 | h2 | h2 <;>
      rw [h1, h2] <;> decide

theorem isTICentralizerGroup_alternating4 : IsTICentralizerGroup (alternatingGroup (Fin 4)) :=
  isCAGroup_alternating4.isTICentralizerGroup

private theorem a5_r22_comm_mem
    (z : alternatingGroup (Fin 5))
    (hrz : (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3) * z.val =
      z.val * (Equiv.swap 0 1 * Equiv.swap 2 3)) :
    z.val = 1 ∨
      z.val = ⟨![1, 0, 3, 2, 4], ![1, 0, 3, 2, 4], by decide, by decide⟩ ∨
      z.val = ⟨![2, 3, 0, 1, 4], ![2, 3, 0, 1, 4], by decide, by decide⟩ ∨
      z.val = ⟨![3, 2, 1, 0, 4], ![3, 2, 1, 0, 4], by decide, by decide⟩ := by
  let r5p : Perm (Fin 5) := ⟨![1, 0, 3, 2, 4], ![1, 0, 3, 2, 4], by decide, by decide⟩
  rw [show (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3) = r5p by decide] at hrz
  have happ (i : Fin 5) : r5p (z.val i) = z.val (r5p i) :=
    congrArg (fun q : Perm (Fin 5) => q i) hrz
  have hfix4 : ∀ i : Fin 5, r5p i = i → i = 4 := by decide
  have hz4 : z.val 4 = 4 := hfix4 _ (happ 4)
  have hzi4 : z.val.symm 4 = 4 := by
    simpa only [Equiv.symm_apply_apply] using (congrArg z.val.symm hz4).symm
  have hlt (p : Perm (Fin 5)) (hp : p 4 = 4) (i : Fin 4) : (p i.castSucc).val < 4 := by
    have hne : p i.castSucc ≠ 4 := fun h =>
      absurd (p.injective (h.trans hp.symm)) (Fin.castSucc_ne_last i)
    omega
  let z4 : Perm (Fin 4) :=
    { toFun := fun i => ⟨(z.val i.castSucc).val, hlt z.val hz4 i⟩
      invFun := fun i => ⟨(z.val.symm i.castSucc).val, hlt z.val.symm hzi4 i⟩
      left_inv := fun i => Fin.ext (by
        have h : (⟨(z.val i.castSucc).val, hlt z.val hz4 i⟩ : Fin 4).castSucc = z.val i.castSucc :=
          Fin.ext rfl
        simp only [h, Equiv.symm_apply_apply, Fin.val_castSucc])
      right_inv := fun i => Fin.ext (by
        have h : (⟨(z.val.symm i.castSucc).val, hlt z.val.symm hzi4 i⟩ : Fin 4).castSucc =
            z.val.symm i.castSucc := Fin.ext rfl
        simp only [h, Equiv.apply_symm_apply, Fin.val_castSucc]) }
  have hemb (p : Perm (Fin 4)) (q : Perm (Fin 5))
      (hq : ∀ i : Fin 4, (p i).castSucc = q i.castSucc) (hq4 : q 4 = 4) :
      p.viaFintypeEmbedding Fin.castSuccEmb = q := by
    refine Perm.ext fun j => Fin.lastCases ?_ (fun i => ?_) j
    · change p.viaFintypeEmbedding Fin.castSuccEmb (Fin.last 4) = q (Fin.last 4)
      rw [show Fin.last 4 = (4 : Fin 5) from rfl, hq4]
      exact Perm.viaFintypeEmbedding_apply_notMem_range _ _ fun ⟨i, hi⟩ =>
        Fin.castSucc_ne_last i hi
    · exact (Perm.viaFintypeEmbedding_apply_image p Fin.castSuccEmb i).trans (hq i)
  have hz_emb : z4.viaFintypeEmbedding Fin.castSuccEmb = z.val :=
    hemb z4 z.val (fun _ => Fin.ext rfl) hz4
  have hz4_alt : z4 ∈ alternatingGroup (Fin 4) := by
    rw [Perm.mem_alternatingGroup, ← Perm.viaFintypeEmbedding_sign z4 Fin.castSuccEmb, hz_emb]
    exact z.property
  let r4 : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hr4_comm : r4 * z4 = z4 * r4 := Perm.ext fun i => by
    have hr_emb : ∀ a : Fin 4, (r4 a).castSucc = r5p a.castSucc := by decide
    have h1 : (r4 (z4 i)).castSucc = r5p (z.val i.castSucc) :=
      (hr_emb (z4 i)).trans (congrArg r5p (Fin.ext rfl))
    have h2 : (z4 (r4 i)).castSucc = z.val (r5p i.castSucc) :=
      Fin.ext (congrArg (fun a => (z.val a).val) (hr_emb i))
    exact Fin.castSucc_injective 4 (h1.trans ((happ i.castSucc).trans h2.symm))
  have hlift {p : Perm (Fin 4)} {q : Perm (Fin 5)}
      (h : z4 = p) (hpq : ∀ i : Fin 4, (p i).castSucc = q i.castSucc) (hq4 : q 4 = 4) :
      z.val = q :=
    hz_emb.symm.trans (h ▸ hemb p q hpq hq4)
  rcases a4_r22_comm_mem ⟨z4, hz4_alt⟩ hr4_comm with h | h | h | h
  · exact Or.inl (hlift h (fun _ => rfl) rfl)
  · exact Or.inr (Or.inl (hlift h (by decide) rfl))
  · exact Or.inr (Or.inr (Or.inl (hlift h (by decide) rfl)))
  · exact Or.inr (Or.inr (Or.inr (hlift h (by decide) rfl)))

private theorem a5_r3_comm_mem
    (z : alternatingGroup (Fin 5))
    (hrz : (Equiv.swap (0 : Fin 5) 2 * Equiv.swap 0 1) * z.val =
      z.val * (Equiv.swap 0 2 * Equiv.swap 0 1)) :
    let p3 : Perm (Fin 5) := ⟨![1, 2, 0, 3, 4], ![2, 0, 1, 3, 4], by decide, by decide⟩
    z.val = 1 ∨ z.val = p3 ∨ z.val = p3 * p3 := by
  let p3 : Perm (Fin 5) := ⟨![1, 2, 0, 3, 4], ![2, 0, 1, 3, 4], by decide, by decide⟩
  rw [show (Equiv.swap (0 : Fin 5) 2 * Equiv.swap 0 1) = p3 by decide] at hrz
  have hp3_sign : Perm.sign p3 = 1 := by
    rw [show p3 = Equiv.swap 0 2 * Equiv.swap 0 1 by decide, map_mul,
      Perm.sign_swap (by decide), Perm.sign_swap (by decide)]
    rfl
  have happ (i : Fin 5) : p3 (z.val i) = z.val (p3 i) :=
    congrArg (fun q : Perm (Fin 5) => q i) hrz
  have hfix : ∀ i : Fin 5, p3 i = i → i = 3 ∨ i = 4 := by decide
  have h34 : (z.val 3 = 3 ∧ z.val 4 = 4) ∨ (z.val 3 = 4 ∧ z.val 4 = 3) := by
    have hne : z.val 3 ≠ z.val 4 := z.val.injective.ne (by decide)
    rcases hfix _ (happ 3) with h3 | h3 <;> rcases hfix _ (happ 4) with h4 | h4
    · exact absurd (h3.trans h4.symm) hne
    · exact Or.inl ⟨h3, h4⟩
    · exact Or.inr ⟨h3, h4⟩
    · exact absurd (h3.trans h4.symm) hne
  have h0ne {c : Fin 5} (hc : p3 c = c) : z.val 0 ≠ c := fun h =>
    (by decide : (1 : Fin 5) ≠ 0) (z.val.injective ((happ 0).symm.trans (h ▸ hc) |>.trans h.symm))
  have h0ne3 : z.val 0 ≠ 3 := h0ne (by decide)
  have h0ne4 : z.val 0 ≠ 4 := h0ne (by decide)
  have hpow : ∀ (a : Fin 5) (b : Bool), a ≠ 3 → a ≠ 4 → ∀ i : Fin 5,
      (match i with
      | ⟨0, _⟩ => a
      | ⟨1, _⟩ => p3 a
      | ⟨2, _⟩ => p3 (p3 a)
      | ⟨3, _⟩ => if b then 3 else 4
      | ⟨4, _⟩ => if b then 4 else 3) =
        (p3 ^ a.val * if b then 1 else Equiv.swap (3 : Fin 5) 4) i := by decide
  have hform (b : Bool) (h3 : z.val 3 = if b then 3 else 4) (h4 : z.val 4 = if b then 4 else 3) :
      z.val = p3 ^ (z.val 0).val * if b then 1 else Equiv.swap (3 : Fin 5) 4 := by
    refine Perm.ext fun i => ?_
    rw [← hpow (z.val 0) b h0ne3 h0ne4 i]
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact (happ 0).symm
    | ⟨2, _⟩ => exact (happ 1).symm.trans (congrArg p3 (happ 0).symm)
    | ⟨3, _⟩ => exact h3
    | ⟨4, _⟩ => exact h4
  rcases h34 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have hzeq : z.val = p3 ^ (z.val 0).val := by
      simpa only [↓reduceIte, mul_one] using hform true h3 h4
    match hw : z.val 0 with
    | ⟨0, _⟩ => exact Or.inl (by simpa only [hw, pow_zero] using hzeq)
    | ⟨1, _⟩ => exact Or.inr (Or.inl (by simpa only [hw, pow_one] using hzeq))
    | ⟨2, _⟩ => exact Or.inr (Or.inr (by simpa only [hw, pow_two] using hzeq))
    | ⟨3, _⟩ => exact absurd hw h0ne3
    | ⟨4, _⟩ => exact absurd hw h0ne4
  · exfalso
    have hzeq : z.val = p3 ^ (z.val 0).val * Equiv.swap (3 : Fin 5) 4 := by
      simpa only [Bool.false_eq_true, ↓reduceIte] using hform false h3 h4
    have hsign : Perm.sign z.val = 1 := z.property
    rw [hzeq, map_mul, map_pow, hp3_sign, one_pow, one_mul, Perm.sign_swap (by decide)] at hsign
    exact absurd hsign (by decide)

/-- `A₅ = alternatingGroup (Fin 5)` is a CA-group (hence a TI-centralizer group). -/
theorem isCAGroup_alternating5 : IsCAGroup (alternatingGroup (Fin 5)) := by
  intro a ha
  rcases cycleType_alternating_le_five le_rfl ha with h5 | h3 | h22
  · let p5 : Perm (Fin 5) := ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩
    have hr5_fc : Equiv.Perm.IsFiveCycle p5 := by
      rw [show p5 = ([0, 1, 2, 3, 4] : List (Fin 5)).formPerm by decide]
      exact Equiv.Perm.isFiveCycle_formPerm (by decide) rfl
    let r5 : alternatingGroup (Fin 5) := ⟨p5, hr5_fc.mem_alternatingGroup⟩
    refine centralizer_abelian_alternating_of_perm_conj (r := r5)
      (hr5_fc.cycleType.trans h5.symm) fun x y hx hy => ?_
    have hcls (z : alternatingGroup (Fin 5)) (hrz : p5 * z.val = z.val * p5) :
        z.val = p5 ^ (z.val 0).val := Perm.ext fun i => by
      have h0 : ∀ a : Fin 5, (p5 ^ a.val) 0 = a := by decide
      simpa only [h0] using perm_comm_apply_eq_pow hrz (h0 (z.val 0)).symm (m := i.val)
    rw [hcls x hx, hcls y hy, ← pow_add, ← pow_add, add_comm]
  · refine centralizer_abelian_alternating_of_perm_conj
      (r := ⟨Equiv.swap 0 2 * Equiv.swap 0 1, mem_alt_two (by decide) (by decide)⟩)
      ((cycleType_of_formPerm [0, 1, 2] (by decide) (by decide) (by decide) (by decide)).trans
        h3.symm) fun x y hx hy => ?_
    rcases a5_r3_comm_mem x hx with h1 | h1 | h1 <;>
      rcases a5_r3_comm_mem y hy with h2 | h2 | h2 <;>
      rw [h1, h2] <;> group
  · refine centralizer_abelian_alternating_of_perm_conj
      (r := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, mem_alt_two (by decide) (by decide)⟩)
      ((Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)).trans h22.symm)
      fun x y hx hy => ?_
    rcases a5_r22_comm_mem x hx with h1 | h1 | h1 | h1 <;>
      rcases a5_r22_comm_mem y hy with h2 | h2 | h2 | h2 <;>
      rw [h1, h2] <;> decide

theorem isTICentralizerGroup_alternating5 : IsTICentralizerGroup (alternatingGroup (Fin 5)) :=
  isCAGroup_alternating5.isTICentralizerGroup

/-! #### Concrete length-14 `A₅` witness for `AND₄` matching Theorem W4b(3) -/

/-- Reference 5-cycle `a₅ = (0 1 2 3 4) = ![1, 2, 3, 4, 0]` in `A₅`. -/
def a5 : alternatingGroup (Fin 5) :=
  ⟨⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩, by
    rw [show (⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩ : Perm (Fin 5)) =
      Equiv.swap 0 4 * Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1 by decide]
    exact mem_alt_four (by decide) (by decide) (by decide) (by decide)⟩

/-- Companion 5-cycle `c₅ = ![2, 0, 4, 1, 3]` in `A₅`. -/
def c5 : alternatingGroup (Fin 5) :=
  ⟨⟨![2, 0, 4, 1, 3], ![1, 3, 0, 4, 2], by decide, by decide⟩, by
    rw [show (⟨![2, 0, 4, 1, 3], ![1, 3, 0, 4, 2], by decide, by decide⟩ : Perm (Fin 5)) =
      Equiv.swap 0 1 * Equiv.swap 0 3 * Equiv.swap 0 4 * Equiv.swap 0 2 by decide]
    exact mem_alt_four (by decide) (by decide) (by decide) (by decide)⟩

/-- Concrete length-14 `AND₄` witness in `A₅` (`G_and3(G_and2(x₀, x₁), x₂, x₃)`), with read counts
`(4, 4, 2, 4)` (`min_i r_i = 2`), matching Theorem W4b(3) tightly. -/
def a5And4Witness : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 5)) :=
  let g0 : alternatingGroup (Fin 5) := c5 * a5 * c5⁻¹
  let qRetarg : alternatingGroup (Fin 5) :=
    ⟨⟨![0, 3, 2, 4, 1], ![0, 4, 2, 1, 3], by decide, by decide⟩, by
      rw [show (⟨![0, 3, 2, 4, 1], ![0, 4, 2, 1, 3], by decide, by decide⟩ : Perm (Fin 5)) =
        Equiv.swap 1 4 * Equiv.swap 1 3 by decide]
      exact mem_alt_two (by decide) (by decide)⟩
  let u0 : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 5)) :=
    FreeMonoid.of (Instruction.cond 0 a5 1)
  let u1 : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 5)) :=
    FreeMonoid.of (Instruction.cond 1 g0 1)
  let p0 : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 5)) :=
    (u0 * u1 * u0.inv * u1.inv).map (MulAut.conj qRetarg).toMonoidHom
  let q : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 5)) :=
    FreeMonoid.ofList [Instruction.cond 3 c5 1, Instruction.cond 2 a5 1, Instruction.cond 3 c5⁻¹ 1]
  (p0 * q * p0.inv * q.inv).map (MulAut.conj qRetarg).toMonoidHom

theorem length_a5And4Witness : a5And4Witness.toList.length = 14 := by
  simp [a5And4Witness]

theorem readCount_a5And4Witness_two : readCount a5And4Witness 2 = 2 := by
  simp [a5And4Witness]

theorem computes_a5And4Witness : a5And4Witness.Computes a5 (andFn 4) := by
  intro x
  unfold a5And4Witness
  set g0 : alternatingGroup (Fin 5) := c5 * a5 * c5⁻¹
  set qRetarg : alternatingGroup (Fin 5) :=
    ⟨⟨![0, 3, 2, 4, 1], ![0, 4, 2, 1, 3], by decide, by decide⟩, by
      rw [show (⟨![0, 3, 2, 4, 1], ![0, 4, 2, 1, 3], by decide, by decide⟩ : Perm (Fin 5)) =
        Equiv.swap 1 4 * Equiv.swap 1 3 by decide]
      exact mem_alt_two (by decide) (by decide)⟩
  have hcomm : qRetarg * (a5 * g0 * a5⁻¹ * g0⁻¹) * qRetarg⁻¹ = a5 := by
    apply Subtype.ext
    decide
  have hand : andFn 4 x = (x 0 && x 1 && x 2 && x 3) := by
    rw [Bool.eq_iff_iff]
    simp only [andFn, decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · exact fun h => ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i
      match i with
      | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2 | ⟨3, _⟩ => exact h3
  set u0 : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 5)) :=
    FreeMonoid.of (Instruction.cond 0 a5 1)
  set u1 : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 5)) :=
    FreeMonoid.of (Instruction.cond 1 g0 1)
  set p0 : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 5)) :=
    (u0 * u1 * u0.inv * u1.inv).map (MulAut.conj qRetarg).toMonoidHom
  set q : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 5)) :=
    FreeMonoid.ofList [Instruction.cond 3 c5 1, Instruction.cond 2 a5 1, Instruction.cond 3 c5⁻¹ 1]
  have hp0 : p0.eval x = if (x 0 && x 1) then a5 else 1 := by
    simp only [p0, u0, u1, MonoidProgram.eval_map, MonoidProgram.eval_mul, MonoidProgram.eval_inv,
      MonoidProgram.eval_of, Instruction.eval_cond, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    cases x 0 <;> cases x 1 <;>
      simp only [Bool.cond_true, Bool.cond_false, Bool.and_true, Bool.and_false,
        ↓reduceIte, Bool.false_eq_true, one_mul, mul_one, inv_one, mul_inv_cancel, hcomm]
  have hq : q.eval x = if x 2 then (if x 3 then g0 else a5) else 1 := by
    simp only [q, MonoidProgram.eval_eq_prod, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Instruction.eval_cond]
    cases x 2 <;> cases x 3 <;>
      simp only [Bool.cond_true, Bool.cond_false, ↓reduceIte, Bool.false_eq_true, one_mul, mul_one,
        mul_inv_cancel, g0, mul_assoc]
  rw [hand]
  change ((p0 * q * p0.inv * q.inv).map (MulAut.conj qRetarg).toMonoidHom).eval x = _
  rw [MonoidProgram.eval_map, MonoidProgram.eval_mul, MonoidProgram.eval_mul,
    MonoidProgram.eval_mul, MonoidProgram.eval_inv, MonoidProgram.eval_inv,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hp0, hq]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
    simp only [Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true,
      one_mul, mul_one, inv_one, mul_inv_cancel, hcomm, mul_inv_cancel_right]

theorem weakDecides_a5And4Witness : WeakDecides a5And4Witness (andFn 4) :=
  computes_imp_weakDecides computes_a5And4Witness (by decide)

/-- Exact tightness in `A₅`: among weak-decision `AND₄` programs reading some variable twice,
the minimum length is exactly `14`. -/
theorem exact_min_length_and4_read2_a5 :
    (∀ P : MonoidProgram (Fin 4) Bool (alternatingGroup (Fin 5)),
      WeakDecides P (andFn 4) → (∃ i : Fin 4, readCount P i = 2) → 14 ≤ P.toList.length) ∧
    (a5And4Witness.toList.length = 14 ∧
      readCount a5And4Witness 2 = 2 ∧
      a5And4Witness.Computes a5 (andFn 4) ∧
      WeakDecides a5And4Witness (andFn 4)) :=
  ⟨fun _ h h2 => fourteen_le_length_of_ti_and4_readCount_eq_two
      isTICentralizerGroup_alternating5 h h2,
    length_a5And4Witness, readCount_a5And4Witness_two,
    computes_a5And4Witness, weakDecides_a5And4Witness⟩

/-! ### Section 5: Proposition W4c (Coset impossibility, weak control, `(2, 3, 3)` witnesses) -/

/-- Commutator fiber `S₁(a, v) = {g ∈ G | ⁅a, g⁆ = v}`. -/
def commFiber {G : Type*} [Group G] (a v : G) : Set G :=
  {g | ⁅a, g⁆ = v}

/-- Every non-empty commutator fiber `S₁(a, v)` (`v ≠ 1`) is a single non-identity left coset of
`C_G(a)`. -/
theorem commFiber_eq_leftCoset {G : Type*} [Group G] {a v g0 : G} (hv : v ≠ 1)
    (hg0 : g0 ∈ commFiber a v) :
    g0 ∉ Subgroup.centralizer ({a} : Set G) ∧
    ∀ g : G, g ∈ commFiber a v ↔ ∃ h ∈ Subgroup.centralizer ({a} : Set G), g = g0 * h := by
  have hg0' : a * g0 * a⁻¹ * g0⁻¹ = v := hg0
  constructor
  · intro hmem
    have hc : a * g0 = g0 * a := (Subgroup.mem_centralizer_iff.mp hmem) a rfl
    apply hv
    rw [← hg0', hc]
    group
  · intro g
    constructor
    · intro hg
      have hg' : a * g * a⁻¹ * g⁻¹ = v := hg
      refine ⟨g0⁻¹ * g, ?_, by group⟩
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      have hconj : g * a⁻¹ * g⁻¹ = g0 * a⁻¹ * g0⁻¹ := by
        calc g * a⁻¹ * g⁻¹ = a⁻¹ * (a * g * a⁻¹ * g⁻¹) := by group
          _ = a⁻¹ * (a * g0 * a⁻¹ * g0⁻¹) := by rw [hg', hg0']
          _ = g0 * a⁻¹ * g0⁻¹ := by group
      have hinv : a⁻¹ * (g0⁻¹ * g) = (g0⁻¹ * g) * a⁻¹ := by
        calc a⁻¹ * (g0⁻¹ * g) = g0⁻¹ * (g0 * a⁻¹ * g0⁻¹) * g := by group
          _ = g0⁻¹ * (g * a⁻¹ * g⁻¹) * g := by rw [← hconj]
          _ = (g0⁻¹ * g) * a⁻¹ := by group
      calc a * (g0⁻¹ * g) = a * (g0⁻¹ * g) * (a⁻¹ * a) := by group
        _ = a * ((g0⁻¹ * g) * a⁻¹) * a := by group
        _ = a * (a⁻¹ * (g0⁻¹ * g)) * a := by rw [← hinv]
        _ = (g0⁻¹ * g) * a := by group
    · rintro ⟨h, hh, rfl⟩
      have hc : a * h = h * a := (Subgroup.mem_centralizer_iff.mp hh) a rfl
      have hc' : h * a⁻¹ = a⁻¹ * h := by
        calc h * a⁻¹ = a⁻¹ * (a * h) * a⁻¹ := by group
          _ = a⁻¹ * (h * a) * a⁻¹ := by rw [hc]
          _ = a⁻¹ * h := by group
      change a * (g0 * h) * a⁻¹ * (g0 * h)⁻¹ = v
      calc a * (g0 * h) * a⁻¹ * (g0 * h)⁻¹
          = a * g0 * (h * a⁻¹) * h⁻¹ * g0⁻¹ := by
              rw [mul_inv_rev]
              group
        _ = a * g0 * (a⁻¹ * h) * h⁻¹ * g0⁻¹ := by rw [hc']
        _ = a * g0 * a⁻¹ * g0⁻¹ := by group
        _ = v := hg0'

/-- **Proposition W4c(1) (Universal left-coset product obstruction `S₁ * S₁ ∩ S₁ = ∅`):**
for any group `G`, any `a ∈ G`, and any `v ≠ 1`, `commFiber a v` is sum-free under group
multiplication. -/
theorem commFiber_mul_disjoint {G : Type*} [Group G] {a v x y : G} (hv : v ≠ 1)
    (hx : x ∈ commFiber a v) (hy : y ∈ commFiber a v) : x * y ∉ commFiber a v := by
  intro hxy
  obtain ⟨hxnot, hcos⟩ := commFiber_eq_leftCoset hv hx
  obtain ⟨h2, hh2, rfl⟩ := (hcos y).mp hy
  obtain ⟨h3, hh3, heq⟩ := (hcos (x * (x * h2))).mp hxy
  have hx_eq : x = h3 * h2⁻¹ := by
    have hcancel : x * h2 = h3 := mul_left_cancel heq
    calc x = (x * h2) * h2⁻¹ := by group
      _ = h3 * h2⁻¹ := by rw [hcancel]
  exact hxnot (hx_eq ▸ mul_mem hh3 (inv_mem hh2))

/-- Length-6 `(2, 2, 2)` commutator template `[a^{x₀}, b₁^{y₁} b₂^{y₂}]`. -/
def len6CommTemplate {G : Type*} [Group G] (a b1 b2 : G) : MonoidProgram (Fin 3) Bool G :=
  let uL : MonoidProgram (Fin 3) Bool G := FreeMonoid.of (Instruction.cond 0 a 1)
  let uR : MonoidProgram (Fin 3) Bool G :=
    FreeMonoid.ofList [Instruction.cond 1 b1 1, Instruction.cond 2 b2 1]
  uL * uR * uL.inv * uR.inv

theorem length_len6CommTemplate {G : Type*} [Group G] (a b1 b2 : G) :
    (len6CommTemplate a b1 b2).toList.length = 6 := by
  simp [len6CommTemplate]

/-- **Proposition W4c(1) corollary:** no finite or infinite group supports a **single-output
(`v`-computing, `v ≠ 1`)** length-6 `(2, 2, 2)` commutator gadget `[a^{x₀}, b₁^{y₁} b₂^{y₂}]` for
`x₀ && (y₁ || y₂)`. -/
theorem not_singleOutput_len6_and_or2 {G : Type*} [Group G] {a b1 b2 v : G} (hv : v ≠ 1) :
    ¬(len6CommTemplate a b1 b2).Computes v (fun x => x 0 && (x 1 || x 2)) := by
  intro h
  have h110 : b1 ∈ commFiber a v := by
    have := h ![true, true, false]
    simpa [len6CommTemplate, commFiber, commutatorElement_def] using this
  have h101 : b2 ∈ commFiber a v := by
    have := h ![true, false, true]
    simpa [len6CommTemplate, commFiber, commutatorElement_def] using this
  have h111 : b1 * b2 ∈ commFiber a v := by
    have := h ![true, true, true]
    simpa [len6CommTemplate, commFiber, commutatorElement_def, mul_inv_rev, mul_assoc] using this
  exact commFiber_mul_disjoint hv h110 h101 h111

/-- **Weak-decision positive control for Prop W4c(1):** in `A₅`, `[a₅^{x₀}, c₅^{y₁} c₅^{y₂}]` has
length `6`, read counts `(2, 2, 2)`, **weakly decides** `x₀ && (y₁ || y₂)`, and outputs distinct
non-identity elements on `![true, true, false]` and `![true, true, true]`. -/
def a5WeakAndOr2Len6 : MonoidProgram (Fin 3) Bool (alternatingGroup (Fin 5)) :=
  len6CommTemplate a5 c5 c5

theorem a5WeakAndOr2Len6_spec :
    a5WeakAndOr2Len6.toList.length = 6 ∧
    readCount a5WeakAndOr2Len6 0 = 2 ∧
    readCount a5WeakAndOr2Len6 1 = 2 ∧
    readCount a5WeakAndOr2Len6 2 = 2 ∧
    WeakDecides a5WeakAndOr2Len6 (fun x => x 0 && (x 1 || x 2)) ∧
    a5WeakAndOr2Len6.eval ![true, true, false] ≠ a5WeakAndOr2Len6.eval ![true, true, true] := by
  refine ⟨length_len6CommTemplate a5 c5 c5,
    by simp [a5WeakAndOr2Len6, len6CommTemplate],
    by simp [a5WeakAndOr2Len6, len6CommTemplate],
    by simp [a5WeakAndOr2Len6, len6CommTemplate], ?_, by decide⟩
  intro x
  have hval : x = ![x 0, x 1, x 2] := funext fun i => by fin_cases i <;> rfl
  rw [hval]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-- Output 3-cycle `![2, 0, 1]` of the `S₃` length-8 `AND₃` witness `s3And3Witness233`. -/
def s3And3Output233 : Perm (Fin 3) :=
  ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

/-- **Proposition W4c(2a):** explicit non-commutator `(2, 3, 3)` length-8 `AND₃` witness in `S₃`
under schedule `(0, 2, 1, 2, 0, 1, 2, 1)`, outputting `s3And3Output233 = ![2, 0, 1]`. -/
def s3And3Witness233 : MonoidProgram (Fin 3) Bool (Perm (Fin 3)) :=
  let a : Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩
  let c1 : Perm (Fin 3) := ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩
  let c2 : Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
  let d1 : Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
  FreeMonoid.ofList [
    Instruction.cond 0 a 1,
    Instruction.cond 2 c1 1,
    Instruction.cond 1 a 1,
    Instruction.cond 2 c2 1,
    Instruction.cond 0 a⁻¹ 1,
    Instruction.cond 1 d1 1,
    Instruction.cond 2 a 1,
    Instruction.cond 1 c1 1
  ]

theorem s3And3Witness233_spec :
    s3And3Witness233.toList.length = 8 ∧
    readCount s3And3Witness233 0 = 2 ∧
    readCount s3And3Witness233 1 = 3 ∧
    readCount s3And3Witness233 2 = 3 ∧
    s3And3Output233 ≠ 1 ∧
    s3And3Witness233.Computes s3And3Output233 (andFn 3) := by
  refine ⟨by simp [s3And3Witness233],
    by simp [s3And3Witness233], by simp [s3And3Witness233], by simp [s3And3Witness233],
    by decide, ?_⟩
  intro x
  have hval : x = ![x 0, x 1, x 2] := funext fun i => by fin_cases i <;> rfl
  rw [hval]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-- **Proposition W4c(2b):** output permutation `![4, 3, 1, 0, 2]` in `A₅` for the explicit
non-commutator `(2, 3, 3)` length-8 `AND₃` witness `a5And3Witness233`. -/
def a5And3Output233 : alternatingGroup (Fin 5) :=
  ⟨⟨![4, 3, 1, 0, 2], ![3, 2, 4, 1, 0], by decide, by decide⟩, by
    rw [show (⟨![4, 3, 1, 0, 2], ![3, 2, 4, 1, 0], by decide, by decide⟩ : Perm (Fin 5)) =
      Equiv.swap 0 3 * Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 4 by decide]
    exact mem_alt_four (by decide) (by decide) (by decide) (by decide)⟩

/-- Explicit non-commutator `(2, 3, 3)` length-8 `AND₃` witness in `A₅`. -/
def a5And3Witness233 : MonoidProgram (Fin 3) Bool (alternatingGroup (Fin 5)) :=
  let c1 : alternatingGroup (Fin 5) := c5
  let c2 : alternatingGroup (Fin 5) :=
    ⟨⟨![3, 0, 4, 2, 1], ![1, 4, 3, 0, 2], by decide, by decide⟩, by
      rw [show (⟨![3, 0, 4, 2, 1], ![1, 4, 3, 0, 2], by decide, by decide⟩ : Perm (Fin 5)) =
        Equiv.swap 0 1 * Equiv.swap 0 4 * Equiv.swap 0 2 * Equiv.swap 0 3 by decide]
      exact mem_alt_four (by decide) (by decide) (by decide) (by decide)⟩
  let d1 : alternatingGroup (Fin 5) :=
    ⟨⟨![1, 4, 3, 0, 2], ![3, 0, 4, 2, 1], by decide, by decide⟩, by
      rw [show (⟨![1, 4, 3, 0, 2], ![3, 0, 4, 2, 1], by decide, by decide⟩ : Perm (Fin 5)) =
        Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 4 * Equiv.swap 0 1 by decide]
      exact mem_alt_four (by decide) (by decide) (by decide) (by decide)⟩
  let e2 : alternatingGroup (Fin 5) := a5⁻¹
  let d2 : alternatingGroup (Fin 5) := c5⁻¹
  FreeMonoid.ofList [
    Instruction.cond 0 a5 1,
    Instruction.cond 2 c1 1,
    Instruction.cond 1 a5 1,
    Instruction.cond 2 c2 1,
    Instruction.cond 0 a5⁻¹ 1,
    Instruction.cond 1 d1 1,
    Instruction.cond 2 e2 1,
    Instruction.cond 1 d2 1
  ]

theorem a5And3Witness233_spec :
    a5And3Witness233.toList.length = 8 ∧
    readCount a5And3Witness233 0 = 2 ∧
    readCount a5And3Witness233 1 = 3 ∧
    readCount a5And3Witness233 2 = 3 ∧
    a5And3Output233 ≠ 1 ∧
    a5And3Witness233.Computes a5And3Output233 (andFn 3) := by
  refine ⟨by simp [a5And3Witness233],
    by simp [a5And3Witness233], by simp [a5And3Witness233], by simp [a5And3Witness233],
    by decide, ?_⟩
  intro x
  have hval : x = ![x 0, x 1, x 2] := funext fun i => by fin_cases i <;> rfl
  rw [hval]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-- **Proposition W4c(4) (Odd-output impossibility in `S_w`):** for `n ≥ 2`, no permutation
branching program over `Perm (Fin w)` can `σ`-compute `ANDₙ` for an odd permutation `σ`
(`Perm.sign σ = -1`), because pushing along `Perm.sign` yields an abelian-group program whose
output is affine over `ℤˣ`. -/
theorem not_computes_andFn_of_sign_neg_one {w n : ℕ} (hn : 2 ≤ n)
    {σ : Perm (Fin w)} (hodd : Perm.sign σ = -1)
    {P : MonoidProgram (Fin n) Bool (Perm (Fin w))} :
    ¬P.Computes σ (andFn n) := by
  intro hP
  let Q : MonoidProgram (Fin n) Bool ℤˣ := P.map Perm.sign
  have hQ : Q.Computes (-1 : ℤˣ) (andFn n) := hodd ▸ hP.map Perm.sign
  let x11 : Fin n → Bool := fun _ => true
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01ne : i0 ≠ i1 := fun h => by
    simpa [i0, i1] using congrArg Fin.val h
  let x01 : Fin n → Bool := Function.update x11 i0 false
  let x10 : Fin n → Bool := Function.update x11 i1 false
  let x00 : Fin n → Bool := Function.update x01 i1 false
  have hstep : ∀ I : Instruction (Fin n) Bool ℤˣ,
      I.eval x11 * I.eval x00 = I.eval x01 * I.eval x10 := by
    intro I
    unfold Instruction.eval
    by_cases h0 : I.var = i0
    · simp only [h0, x11, x01, x10, x00, Function.update_of_ne h01ne, Function.update_self]
      exact mul_comm _ _
    · by_cases h1 : I.var = i1
      · simp only [h1, x11, x01, x10, x00, Function.update_of_ne h01ne.symm, Function.update_self]
      · simp only [x11, x01, x10, x00, Function.update_of_ne h0, Function.update_of_ne h1]
  have hprod : ∀ l : List (Instruction (Fin n) Bool ℤˣ),
      (l.map (·.eval x11)).prod * (l.map (·.eval x00)).prod =
        (l.map (·.eval x01)).prod * (l.map (·.eval x10)).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons I rest ih =>
      simp only [List.map_cons, List.prod_cons]
      calc (I.eval x11 * (rest.map (·.eval x11)).prod) *
              (I.eval x00 * (rest.map (·.eval x00)).prod)
          = (I.eval x11 * I.eval x00) *
              ((rest.map (·.eval x11)).prod * (rest.map (·.eval x00)).prod) := by
              rw [mul_mul_mul_comm]
        _ = (I.eval x01 * I.eval x10) *
              ((rest.map (·.eval x01)).prod * (rest.map (·.eval x10)).prod) := by
              rw [hstep I, ih]
        _ = _ := by rw [mul_mul_mul_comm]
  have hrel : Q.eval x11 * Q.eval x00 = Q.eval x01 * Q.eval x10 := by
    simpa only [MonoidProgram.eval_eq_prod] using hprod Q.toList
  have e11 : Q.eval x11 = -1 := by
    rw [hQ]
    simp [andFn, x11]
  have hfalse (y : Fin n → Bool) (i : Fin n) (hi : y i = false) : Q.eval y = 1 := by
    have hy : andFn n y = false := by
      simp only [andFn, decide_eq_false_iff_not, not_forall]
      exact ⟨i, by simp [hi]⟩
    rw [hQ, hy]
    rfl
  have e01 : Q.eval x01 = 1 := hfalse x01 i0 (by simp [x01])
  have e10 : Q.eval x10 = 1 := hfalse x10 i1 (by simp [x10])
  have e00 : Q.eval x00 = 1 := hfalse x00 i1 (by simp [x00])
  rw [e11, e00, e01, e10] at hrel
  exact absurd hrel (by decide)

end Cslib.BranchingPrograms.GroupAndDuality
