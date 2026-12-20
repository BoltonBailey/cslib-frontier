/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The random process AssignSL

Hertli's analysis of PPSZ on general satisfiable formulas weights the satisfying assignments of a
formula by the output distribution of a random process, AssignSL
[Hertli, Definition 12 (p. 6)][Hertli2011]: starting from a partial assignment `τ`, repeatedly
pick a uniformly random *satisfying literal* `x = b`, one whose addition still leaves a
satisfying extension, and add it, until every variable is assigned. This file defines the satisfying
literals and the output distribution, and proves the properties used by the cost-function
induction of [Hertli, §3][Hertli2011]. Nothing here depends on PPSZ itself.

The process starts from the partial assignment `τ`. Its output probability `assignProb φ τ α` of
a total assignment `α` is defined by recursion on the number of unassigned variables
(`assignProb_of_free_eq_empty`, `assignProb_eq_sum`). It is a probability distribution on
the satisfying extensions of `τ` (`assignProb_nonneg`, `sum_assignProb`, `assignProb_pos_iff`).
The recursion can be rewritten as a sum over the unassigned variables
[Hertli, Observation 13 (p. 7)][Hertli2011] (`card_satLits_mul_assignProb`), and adding a literal
of `α` never lowers the probability of `α`, the first statement of
[Hertli, Lemma 16 (p. 7)][Hertli2011] (`assignProb_le_assignProb_update`).

The unassigned variables of `τ` are its free coordinates `Cslib.BitString.PartialAssignment.free`,
and the extension condition is `Cslib.BitString.PartialAssignment.Agrees`.

## Main definitions

* `Cslib.Complexity.PPSZ.IsSatExtension`: a total assignment extends a partial one and satisfies
  the formula.
* `Cslib.Complexity.PPSZ.SatLit`, `Cslib.Complexity.PPSZ.satLits`: the satisfying literals.
* `Cslib.Complexity.PPSZ.assignProb`: the output distribution of AssignSL.

## Main results

* `Cslib.Complexity.PPSZ.card_free_le_card_satLits`: with a satisfying extension, there are
  at least as many satisfying literals as unassigned variables (and at most twice as many,
  `card_satLits_le`).
* `Cslib.Complexity.PPSZ.sum_assignProb`: AssignSL is a probability distribution.
* `Cslib.Complexity.PPSZ.assignProb_pos_iff`: its support is the set of satisfying extensions.
* `Cslib.Complexity.PPSZ.card_satLits_mul_assignProb`: Observation 13 of Hertli.
* `Cslib.Complexity.PPSZ.assignProb_le_assignProb_update`: the first statement of Lemma 16 of
  Hertli.

## Implementation notes

[Hertli][Hertli2011] restricts the formula by each chosen literal, so that the process runs on a
shrinking set of variables, and lets `p(F, α)` ignore the values of `α` outside the variables of
`F`. Here the formula stays fixed and the process extends a partial assignment
`τ : Fin n → Option Bool`, as PPSZ does (`Cslib.Complexity.PPZ.runWith`). Accordingly
`assignProb φ τ α` is the probability that the process outputs exactly the total assignment `α`,
which is `0` unless `α` extends `τ`; the literals of `α` in [Hertli][Hertli2011] are the updates
of `τ` by `α` on its unassigned variables.

## References

* [T. Hertli, *3-SAT faster and simpler*][Hertli2011]
-/

@[expose] public section

namespace Cslib.Complexity.PPSZ

open Cslib.Logic.PL Finset Function
open Cslib.BitString.PartialAssignment (Agrees free mem_free free_update)

variable {n : ℕ}

/-! ### Satisfying extensions and satisfying literals -/

/-- `σ` is a **satisfying extension** of the partial assignment `τ`: it agrees with `τ` wherever
`τ` is defined (`Cslib.BitString.PartialAssignment.Agrees`) and satisfies `φ`. -/
def IsSatExtension (φ : CNF (Fin n)) (τ : Fin n → Option Bool) (σ : Fin n → Bool) : Prop :=
  Agrees τ σ ∧ φ.eval σ = true

instance (φ : CNF (Fin n)) (τ : Fin n → Option Bool) : DecidablePred (IsSatExtension φ τ) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The literal `y = b` is a **satisfying literal** under `τ`
[Hertli, Definition 8 (p. 5)][Hertli2011]: `y` is unassigned and some satisfying extension of `τ`
sets `y` to `b`. Equivalently, `τ` updated by `y = b` has a satisfying extension
(`satLit_iff_update`). -/
def SatLit (φ : CNF (Fin n)) (τ : Fin n → Option Bool) (y : Fin n) (b : Bool) : Prop :=
  τ y = none ∧ ∃ σ, IsSatExtension φ τ σ ∧ σ y = b

instance (φ : CNF (Fin n)) (τ : Fin n → Option Bool) (y : Fin n) (b : Bool) :
    Decidable (SatLit φ τ y b) :=
  inferInstanceAs (Decidable (_ ∧ ∃ _ : Fin n → Bool, _ ∧ _))

/-- The **satisfying literals** under `τ` [Hertli, Definition 8 (p. 5)][Hertli2011], as pairs of a
variable and a value. -/
def satLits (φ : CNF (Fin n)) (τ : Fin n → Option Bool) : Finset (Fin n × Bool) :=
  univ.filter fun l => SatLit φ τ l.1 l.2

@[simp]
theorem mem_satLits {φ : CNF (Fin n)} {τ : Fin n → Option Bool} {l : Fin n × Bool} :
    l ∈ satLits φ τ ↔ SatLit φ τ l.1 l.2 := by
  simp [satLits]

/-- Assigning an unassigned variable lowers the number of unassigned variables by one. -/
theorem card_free_update {τ : Fin n → Option Bool} {y : Fin n} (hy : τ y = none) (b : Bool) :
    (free (update τ y (some b))).card + 1 = (free τ).card := by
  rw [free_update, card_erase_add_one (mem_free.mpr hy)]

/-- Satisfying extensions of `τ` updated by an unassigned `y = b` are the satisfying extensions of
`τ` that set `y` to `b`. -/
theorem isSatExtension_update_iff {φ : CNF (Fin n)} {τ : Fin n → Option Bool} {y : Fin n}
    (hy : τ y = none) {b : Bool} {σ : Fin n → Bool} :
    IsSatExtension φ (update τ y (some b)) σ ↔ IsSatExtension φ τ σ ∧ σ y = b := by
  simp only [IsSatExtension, Agrees]
  grind

/-- `y = b` is a satisfying literal exactly when `y` is unassigned and `τ` updated by `y = b` has
a satisfying extension, the form of [Hertli, Definition 8 (p. 5)][Hertli2011]. -/
theorem satLit_iff_update {φ : CNF (Fin n)} {τ : Fin n → Option Bool} {y : Fin n} {b : Bool} :
    SatLit φ τ y b ↔ τ y = none ∧ ∃ σ, IsSatExtension φ (update τ y (some b)) σ :=
  ⟨fun ⟨hy, σ, hσ, hσy⟩ => ⟨hy, σ, (isSatExtension_update_iff hy).mpr ⟨hσ, hσy⟩⟩,
    fun ⟨hy, σ, hσ⟩ => ⟨hy, σ, (isSatExtension_update_iff hy).mp hσ⟩⟩

/-- After setting a satisfying literal, a satisfying extension remains. -/
theorem SatLit.update_isSatExtension {φ : CNF (Fin n)} {τ : Fin n → Option Bool} {y : Fin n}
    {b : Bool} (h : SatLit φ τ y b) : ∃ σ, IsSatExtension φ (update τ y (some b)) σ :=
  (satLit_iff_update.mp h).2

/-- There are at most two satisfying literals per unassigned variable. -/
theorem card_satLits_le (φ : CNF (Fin n)) (τ : Fin n → Option Bool) :
    (satLits φ τ).card ≤ 2 * (free τ).card := by
  refine (card_le_card (t := free τ ×ˢ univ) fun l hl => ?_).trans_eq (by simp [mul_comm])
  simpa using (mem_satLits.mp hl).1

/-- **At least one satisfying literal per unassigned variable**, after
[Hertli, p. 5][Hertli2011]: if `τ` has a satisfying extension `σ`, every unassigned `y = σ y` is
a satisfying literal. -/
theorem card_free_le_card_satLits {φ : CNF (Fin n)} {τ : Fin n → Option Bool}
    (h : ∃ σ, IsSatExtension φ τ σ) : (free τ).card ≤ (satLits φ τ).card :=
  let ⟨σ, hσ⟩ := h
  card_le_card_of_injOn (fun y => (y, σ y))
    (fun _ hy => mem_satLits.mpr ⟨mem_free.mp hy, σ, hσ, rfl⟩) fun _ _ _ _ h => congrArg Prod.fst h

/-- With a satisfying extension and an unassigned variable, there is a satisfying literal. -/
theorem card_satLits_pos {φ : CNF (Fin n)} {τ : Fin n → Option Bool}
    (h : ∃ σ, IsSatExtension φ τ σ) (hne : (free τ).Nonempty) :
    0 < (satLits φ τ).card :=
  (card_pos.mpr hne).trans_le (card_free_le_card_satLits h)

/-- Assigning an unassigned variable only removes satisfying literals, among them the literals on
that variable. -/
theorem satLits_update_subset {φ : CNF (Fin n)} {τ : Fin n → Option Bool} {y : Fin n}
    (hy : τ y = none) (b : Bool) :
    satLits φ (update τ y (some b)) ⊆ (satLits φ τ).erase (y, b) := by
  intro ⟨z, c⟩ hl
  obtain ⟨hl1, σ, hσ, hσl⟩ := mem_satLits.mp hl
  exact mem_erase.mpr ⟨by grind,
    mem_satLits.mpr ⟨by grind, σ, ((isSatExtension_update_iff hy).mp hσ).1, hσl⟩⟩

/-- Setting a satisfying literal removes at least that literal from the satisfying literals. -/
theorem card_satLits_update_lt {φ : CNF (Fin n)} {τ : Fin n → Option Bool} {y : Fin n} {b : Bool}
    (h : SatLit φ τ y b) : (satLits φ (update τ y (some b))).card < (satLits φ τ).card :=
  (card_le_card (satLits_update_subset h.1 b)).trans_lt
    (card_erase_lt_of_mem (mem_satLits.mpr h))

/-- **Induction on the unassigned variables**: a property holds for every partial assignment if it
holds when no variable is unassigned, and holds for `τ` whenever it holds for every update of `τ`
on an unassigned variable. -/
theorem free_induction {P : (Fin n → Option Bool) → Prop}
    (base : ∀ τ, free τ = ∅ → P τ)
    (step : ∀ τ, (free τ).Nonempty → (∀ y b, τ y = none → P (update τ y (some b))) → P τ)
    (τ : Fin n → Option Bool) : P τ := by
  induction hk : (free τ).card generalizing τ with
  | zero => exact base τ (card_eq_zero.mp hk)
  | succ k ih =>
    exact step τ (card_pos.mp (by omega)) fun y b hy =>
      ih _ (by have := card_free_update hy b; omega)

/-! ### The output distribution of AssignSL -/

/-- `assignProb` with an explicit bound `k` on the recursion depth; `assignProb` takes `k` to be
the number of unassigned variables. -/
noncomputable def assignProbAux (φ : CNF (Fin n)) :
    ℕ → (Fin n → Option Bool) → (Fin n → Bool) → ℝ
  | 0, τ, α => if IsSatExtension φ τ α then 1 else 0
  | k + 1, τ, α => ((satLits φ τ).card : ℝ)⁻¹ *
      ∑ l ∈ satLits φ τ, assignProbAux φ k (update τ l.1 (some l.2)) α

/-- **The output distribution of AssignSL** [Hertli, Definition 12 (p. 6)][Hertli2011]: the
probability that the process started at `τ`, which repeatedly sets a uniformly random satisfying
literal until no variable is unassigned, outputs the total assignment `α`. When no variable is
unassigned, it is `1` if `α` is a satisfying extension of `τ` and `0` otherwise; when some
variable is unassigned and `τ` has no satisfying extension, there are no satisfying literals and
it is `0`. -/
noncomputable def assignProb (φ : CNF (Fin n)) (τ : Fin n → Option Bool) (α : Fin n → Bool) : ℝ :=
  assignProbAux φ (free τ).card τ α

/-- When no variable is unassigned, AssignSL outputs `α` exactly when `α` is a satisfying
extension. -/
theorem assignProb_of_free_eq_empty {φ : CNF (Fin n)} {τ : Fin n → Option Bool}
    (h : free τ = ∅) (α : Fin n → Bool) :
    assignProb φ τ α = if IsSatExtension φ τ α then 1 else 0 := by
  rw [assignProb, h, card_empty, assignProbAux]

/-- **One step of AssignSL** [Hertli, Definition 12 (p. 6)][Hertli2011]: while some variable is
unassigned, the process sets a uniformly random satisfying literal. -/
theorem assignProb_eq_sum {φ : CNF (Fin n)} {τ : Fin n → Option Bool}
    (h : (free τ).Nonempty) (α : Fin n → Bool) :
    assignProb φ τ α = ((satLits φ τ).card : ℝ)⁻¹ *
      ∑ l ∈ satLits φ τ, assignProb φ (update τ l.1 (some l.2)) α := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr h)
  rw [assignProb, hk, assignProbAux]
  exact congrArg _ (sum_congr rfl fun l hl => by
    rw [assignProb, Nat.succ.inj ((card_free_update (mem_satLits.mp hl).1 l.2).trans hk)])

/-- Output probabilities are nonnegative. -/
theorem assignProb_nonneg (φ : CNF (Fin n)) (τ : Fin n → Option Bool) (α : Fin n → Bool) :
    0 ≤ assignProb φ τ α := by
  induction τ using free_induction with
  | base τ hτ => by_cases h : IsSatExtension φ τ α <;> simp [assignProb_of_free_eq_empty hτ, h]
  | step τ hne ih =>
    exact assignProb_eq_sum hne α ▸ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (sum_nonneg fun _ hl => ih _ _ (mem_satLits.mp hl).1)

/-- **AssignSL outputs satisfying extensions** [Hertli, Observation 13 (p. 7)][Hertli2011]. -/
theorem isSatExtension_of_assignProb_ne_zero {φ : CNF (Fin n)} {τ : Fin n → Option Bool}
    {α : Fin n → Bool} (h : assignProb φ τ α ≠ 0) : IsSatExtension φ τ α := by
  induction τ using free_induction with
  | base τ hτ => exact of_not_not fun hc => h (by simp [assignProb_of_free_eq_empty hτ, hc])
  | step τ hne ih =>
    obtain ⟨l, hl, hl0⟩ := exists_ne_zero_of_sum_ne_zero
      (right_ne_zero_of_mul (assignProb_eq_sum hne α ▸ h))
    exact ((isSatExtension_update_iff (mem_satLits.mp hl).1).mp
      (ih _ _ (mem_satLits.mp hl).1 hl0)).1

/-- AssignSL never outputs an assignment that is not a satisfying extension. -/
theorem assignProb_eq_zero {φ : CNF (Fin n)} {τ : Fin n → Option Bool} {α : Fin n → Bool}
    (h : ¬ IsSatExtension φ τ α) : assignProb φ τ α = 0 :=
  not_not.mp fun h' => h (isSatExtension_of_assignProb_ne_zero h')

/-- **The support of AssignSL** [Hertli, Observation 13 (p. 7)][Hertli2011]: the process started
at `τ` outputs `α` with positive probability exactly when `α` is a satisfying extension of `τ`. -/
theorem assignProb_pos_iff {φ : CNF (Fin n)} {τ : Fin n → Option Bool} {α : Fin n → Bool} :
    0 < assignProb φ τ α ↔ IsSatExtension φ τ α := by
  refine ⟨fun h => isSatExtension_of_assignProb_ne_zero h.ne', fun h => ?_⟩
  induction τ using free_induction with
  | base τ hτ => simp [assignProb_of_free_eq_empty hτ, h]
  | step τ hne ih =>
    exact assignProb_eq_sum hne α ▸
      mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (card_satLits_pos ⟨α, h⟩ hne)))
        (let ⟨y, hy⟩ := hne
        sum_pos' (fun _ _ => assignProb_nonneg _ _ _) ⟨(y, α y),
          mem_satLits.mpr ⟨mem_free.mp hy, α, h, rfl⟩,
          ih y (α y) (mem_free.mp hy) ((isSatExtension_update_iff (mem_free.mp hy)).mpr ⟨h, rfl⟩)⟩)

/-- **AssignSL is a probability distribution** [Hertli, Observation 13 (p. 7)][Hertli2011]: if
`τ` has a satisfying extension, the output probabilities sum to `1`. -/
theorem sum_assignProb {φ : CNF (Fin n)} {τ : Fin n → Option Bool}
    (h : ∃ σ, IsSatExtension φ τ σ) : ∑ α, assignProb φ τ α = 1 := by
  induction τ using free_induction with
  | base τ hτ =>
    obtain ⟨σ, hσ⟩ := h
    have key (α) : IsSatExtension φ τ α ↔ α = σ := ⟨fun hα => funext fun x => by
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp fun hx =>
        notMem_empty x (hτ ▸ mem_free.mpr hx)
      rw [hα.1 x c hc, hσ.1 x c hc], (· ▸ hσ)⟩
    simp [assignProb_of_free_eq_empty hτ, key]
  | step τ hne ih =>
    simp_rw [assignProb_eq_sum hne, ← mul_sum]
    rw [sum_comm, sum_congr rfl fun l hl =>
      ih _ _ (mem_satLits.mp hl).1 (mem_satLits.mp hl).update_isSatExtension]
    simp [(card_satLits_pos h hne).ne']

/-- **Observation 13 of [Hertli, p. 7][Hertli2011]**, multiplied out: `s · R(τ)(α)` is the sum of
`R(τ[y ↦ α y])(α)` over the unassigned variables `y`, where `R` is the output distribution of
AssignSL and `s` the number of satisfying literals. -/
theorem card_satLits_mul_assignProb (φ : CNF (Fin n)) (τ : Fin n → Option Bool)
    (α : Fin n → Bool) :
    ((satLits φ τ).card : ℝ) * assignProb φ τ α =
      ∑ y ∈ free τ, assignProb φ (update τ y (some (α y))) α := by
  rcases (satLits φ τ).eq_empty_or_nonempty with hs | ⟨l, hl⟩
  · rw [hs, card_empty, Nat.cast_zero, zero_mul]
    exact (sum_eq_zero fun y hy => assignProb_eq_zero fun h =>
      notMem_empty (y, α y)
        (hs ▸ mem_satLits.mpr (satLit_iff_update.mpr ⟨mem_free.mp hy, α, h⟩))).symm
  have hne : (free τ).Nonempty := ⟨l.1, mem_free.mpr (mem_satLits.mp hl).1⟩
  rw [assignProb_eq_sum hne, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨l, hl⟩).ne')]
  have heq {l} (hl : l ∈ satLits φ τ) (h0 : assignProb φ (update τ l.1 (some l.2)) α ≠ 0) :
      l.2 = α l.1 :=
    ((isSatExtension_update_iff (mem_satLits.mp hl).1).mp
      (isSatExtension_of_assignProb_ne_zero h0)).2.symm
  exact sum_bij_ne_zero (fun l _ _ => l.1) (fun _ hl _ => mem_free.mpr (mem_satLits.mp hl).1)
    (fun _ hl₁ h₁ _ hl₂ h₂ h => Prod.ext h (by rw [heq hl₁ h₁, h, heq hl₂ h₂]))
    (fun y hy h0 => ⟨(y, α y), mem_satLits.mpr (satLit_iff_update.mpr
      ⟨mem_free.mp hy, α, isSatExtension_of_assignProb_ne_zero h0⟩), h0, rfl⟩)
    fun _ hl h0 => by rw [heq hl h0]

/-- **Observation 13 of [Hertli, p. 7][Hertli2011]**: while some variable is unassigned,
`R(τ)(α) = (1/s) ∑_y R(τ[y ↦ α y])(α)` over the unassigned variables `y`, where `R` is the output
distribution of AssignSL and `s` the number of satisfying literals. -/
theorem assignProb_eq_inv_mul_sum {φ : CNF (Fin n)} {τ : Fin n → Option Bool}
    (h : (free τ).Nonempty) (α : Fin n → Bool) :
    assignProb φ τ α = ((satLits φ τ).card : ℝ)⁻¹ *
      ∑ y ∈ free τ, assignProb φ (update τ y (some (α y))) α := by
  rw [← card_satLits_mul_assignProb]
  rcases eq_or_ne ((satLits φ τ).card : ℝ) 0 with hs | hs
  · rw [assignProb_eq_sum h, hs, inv_zero, zero_mul, zero_mul]
  · rw [inv_mul_cancel_left₀ hs]

/-- **Lemma 16 of [Hertli, p. 7][Hertli2011]**, its first statement: setting a variable to its
value in `α` does not lower the probability that AssignSL outputs `α`. Its second statement, the
equality of the probabilities and the cost inequality for a literal on a frozen variable, is not
formalized; the cost-function induction (`Cslib.Complexity.PPSZ.factorial_mul_le_succSum`) uses
only the first.

The proof is an induction on the number of unassigned variables (original). By Observation 13
(`card_satLits_mul_assignProb`), `s · R(τ)(α)` is `R(τ[y ↦ α y])(α)` plus the sum of
`R(τ[z ↦ α z])(α)` over the other unassigned `z`; by induction each of these is at most
`R(τ[y ↦ α y][z ↦ α z])(α)`, and these sum to `s' · R(τ[y ↦ α y])(α)` by Observation 13 again,
where `s' < s` (`card_satLits_update_lt`). [Hertli][Hertli2011] argues instead through the
sampling process. -/
theorem assignProb_le_assignProb_update (φ : CNF (Fin n)) (τ : Fin n → Option Bool)
    (α : Fin n → Bool) (y : Fin n) :
    assignProb φ τ α ≤ assignProb φ (update τ y (some (α y))) α := by
  by_cases hα : IsSatExtension φ τ α
  · rcases hy : τ y with _ | c
    · revert y hα
      induction τ using free_induction with
      | base τ hτ => exact fun y _ hy => absurd (hτ ▸ mem_free.mpr hy) (notMem_empty y)
      | step τ hne ih =>
        intro y hα hy
        refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr (card_satLits_pos ⟨α, hα⟩ hne))
        refine le_trans ?_ (mul_le_mul_of_nonneg_right
          ((Nat.cast_le (α := ℝ)).2 (card_satLits_update_lt (b := α y) ⟨hy, α, hα, rfl⟩))
          (assignProb_nonneg φ (update τ y (some (α y))) α))
        rw [card_satLits_mul_assignProb, ← add_sum_erase _ _ (mem_free.mpr hy), Nat.cast_succ,
          add_mul, one_mul, add_comm (assignProb φ _ α), card_satLits_mul_assignProb, free_update]
        gcongr with z hz
        rw [update_comm (ne_of_mem_erase hz).symm]
        exact ih z (α z) (mem_free.mp (mem_of_mem_erase hz)) y
          ((isSatExtension_update_iff (mem_free.mp (mem_of_mem_erase hz))).mpr ⟨hα, rfl⟩)
          (by rwa [update_of_ne (ne_of_mem_erase hz).symm])
    · rw [hα.1 y c hy, ← hy, update_eq_self]
  · simp [assignProb_eq_zero hα, assignProb_nonneg]

end Cslib.Complexity.PPSZ
