/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.LogUp
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.EventCalculus

/-!
# Multi-Column Batched LogUp, Subtable-Decomposed LogUp Lookups, and Multiplicity-Forgery Witnesses

This module extends the single-column LogUp core of `CslibFrontier.Crypto.Protocols.LogUp` in two
directions and establishes checked forged-multiplicity soundness-failure witnesses:

1. **Multi-column Batched LogUp** (motivated by [Habock2022]):
   for `M` witness columns `f : Fin M → List (ZMod q)` against a single duplicate-free table
   `t : List (ZMod q)` and combined multiplicities `m : Fin t.length → ℕ`, batches all `M`
   logarithmic-derivative sums into `batchLogUpWitnessRat f = ∑ i, logUpWitnessRat (f i)` and
   reduces completeness, characteristic-guarded `RatFunc` soundness (`(∑ i, (f i).length) < q`,
   `∀ j, m j < q`), and `Game.advantage` (`ℝ≥0`) challenge soundness directly to
   `Cslib.Crypto.Protocols.LogUp` via column flattening `batchLogUpFlat`:
   * `batchLogUp_complete_ratFunc`, `batchLogUp_complete_eval`,
     `batchLogUpGame_complete_advantage_le`, `batchLogUpEvalGame_complete_advantage_eq_zero`.
   * `batchLogUp_sound_zmod`, `batchLogUpGame_sound_advantage_le` (pole-avoiding bound
     `(|⋃ f_i ∪ t| - 1) / q`), and `batchLogUpEvalGame_sound_advantage_le` (direct evaluation
     bound `(2 * |⋃ f_i ∪ t| - 1) / q`).
2. **Original LogUp-Instantiated Subtable-Decomposed Lookup Model** (inspired by
   [SettyThalerWahby2023]):
   for a structured virtual table `virtualTable : Fin N → ZMod q` decomposed via a combining map
   `combine : (Fin c → ZMod q) → ZMod q` into `c` duplicate-free small subtables
   `subtables : Fin c → List (ZMod q)` (`SubtableDecompSpec`), proves that checking `c` subtable
   LogUp identities alongside the combining relation `∀ r, w r = combine (fun k => subCols k r)`
   in the clear implies every witness entry `w r` lies in `Set.range virtualTable`, both in
   `RatFunc (ZMod q)` (`subtableLogUp_sound_ratFunc_zmod`) and in the single-challenge `Game`
   `subtableLogUpGame` with concrete `Game.advantage` bound
   `(sup_k |subCols_k ∪ subtables_k| - 1) / q` (`subtableLogUpGame_sound_advantage_le`, without a
   multiplicative factor of `c`).
3. **Checked forged-multiplicity soundness-failure witnesses** (in `batchLogUpEvalGame`, which omits
   pole checks and relies on Lean's `0⁻¹ = 0` totalization at poles `β = -x`):
   * **Characteristic wraparound on multiplicities**
     (`batchLogUp_forgedMult_wraparound_advantage_eq_one`): adding `q` to any table entry's
     multiplicity yields exact `RatFunc` equality and `Game.advantage = 1` in `batchLogUpEvalGame`.
   * **Characteristic wraparound via `q` out-of-table copies**
     (`batchLogUp_forgedOutOfTable_wraparound_advantage_eq_one`): placing `q` copies of an
     out-of-table element against the empty table yields exact `RatFunc` equality and
     `Game.advantage = 1`.
   * **Non-`Nodup` table shifted multiplicity (`batchLogUp_forgedMult_dupTable_advantage_eq_one`,
     `batchLogUp_dupTable_forgedMult_guardSafe_advantage_eq_one`)**:
     whenever `t[j₁] = t[j₂]` for `j₁ ≠ j₂`, shifting multiplicity from `j₁` to `j₂` preserves
     `RatFunc` and pointwise evaluations for all `β`, yielding `Game.advantage = 1` even when all
     characteristic guards `< q` hold.

## Scope

* All results build directly on `CslibFrontier.Crypto.Protocols.LogUp` without duplicating
  denominator-clearing proofs.
* Part 2 (`SubtableDecompSpec`, `subtableLogUp_*`, `subtableLogUpGame*`) is an **original
  LogUp-instantiated algebraic subtable-decomposition model inspired by [SettyThalerWahby2023]**,
  not a formalization of the Lasso protocol itself: [SettyThalerWahby2023] uses offline memory
  checking (grand-product Spice) together with Spark/Surge sparse polynomial commitments and
  sumcheck rather than LogUp, and checks virtual table indices rather than verifying
  `w r = combine (fun k => subCols k r)` in the clear.
* Following `CslibFrontier.Crypto.Protocols.LogUp`, `batchLogUpEvalGame` omits explicit pole checks
  and relies on Lean's `0⁻¹ = 0` totalization at `β = -x`; `batchLogUpGame` and `subtableLogUpGame`
  enforce explicit pole avoidance `β + x ≠ 0`.
* Polynomial commitments, multivariate sumcheck over the boolean hypercube, and zero-knowledge
  blinding are outside the scope of this algebraic / information-theoretic lookup layer.

## Main definitions

* `Cslib.Crypto.Protocols.LogUp.batchLogUpWitnessRat`,
  `Cslib.Crypto.Protocols.LogUp.batchLogUpWitnessEval`,
  `Cslib.Crypto.Protocols.LogUp.batchLogUpFlat`,
  `Cslib.Crypto.Protocols.LogUp.batchLogUpGame`,
  `Cslib.Crypto.Protocols.LogUp.batchLogUpEvalGame`: multi-column batched LogUp sums, flattening
  map, and pole-avoiding / direct evaluation games.
* `Cslib.Crypto.Protocols.LogUp.SubtableDecompSpec`,
  `Cslib.Crypto.Protocols.LogUp.subtableLogUpGame`: subtable decomposition specification and
  single-challenge LogUp subtable verification game.

## Main results

* `Cslib.Crypto.Protocols.LogUp.batchLogUp_complete_ratFunc`,
  `Cslib.Crypto.Protocols.LogUp.batchLogUp_sound_zmod`,
  `Cslib.Crypto.Protocols.LogUp.batchLogUpGame_sound_advantage_le`,
  `Cslib.Crypto.Protocols.LogUp.batchLogUpEvalGame_sound_advantage_le`: multi-column batched
  LogUp completeness and soundness.
* `Cslib.Crypto.Protocols.LogUp.subtableLogUp_complete_ratFunc`,
  `Cslib.Crypto.Protocols.LogUp.subtableLogUp_sound_ratFunc_zmod`,
  `Cslib.Crypto.Protocols.LogUp.subtableLogUpGame_complete_advantage_le`,
  `Cslib.Crypto.Protocols.LogUp.subtableLogUpGame_sound_advantage_le`: original LogUp-instantiated
  subtable-decomposed lookup completeness and soundness.
* `Cslib.Crypto.Protocols.LogUp.batchLogUp_forgedMult_wraparound_advantage_eq_one`,
  `Cslib.Crypto.Protocols.LogUp.batchLogUp_forgedOutOfTable_wraparound_advantage_eq_one`,
  `Cslib.Crypto.Protocols.LogUp.batchLogUp_forgedMult_dupTable_advantage_eq_one`,
  `Cslib.Crypto.Protocols.LogUp.batchLogUp_dupTable_forgedMult_guardSafe_advantage_eq_one`:
  exact `Game.advantage = 1` forged-multiplicity soundness-failure witnesses.

## References

Background references motivating multi-column batched LogUp and subtable-decomposed lookups
(primary-source PDFs were not inspected locally for section, theorem, or page locators):

* [U. Haböck, *Multivariate lookups based on logarithmic derivatives*][Habock2022], IACR Cryptology
  ePrint Archive, Paper 2022/1530.
* [S. Setty, J. Thaler, R. Wahby, *Unlocking the lookup singularity with
  Lasso*][SettyThalerWahby2023], IACR Cryptology ePrint Archive, Paper 2023/1216.
-/

public section

namespace Cslib.Crypto.Protocols.LogUp

open Finset Cslib.Crypto Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Part 1: Multi-Column Batched LogUp -/

section BatchedLogUp

/-- Flattened witness list combining `M` witness columns `f : Fin M → List α`. -/
@[expose] def batchLogUpFlat {α : Type*} {M : ℕ} (f : Fin M → List α) : List α :=
  (List.finRange M).flatMap f

/-- Multi-column batched witness logarithmic-derivative sum `∑ i : Fin M, logUpWitnessRat (f i)`
in `RatFunc F`. -/
@[expose] noncomputable def batchLogUpWitnessRat {F : Type*} [Field F] {M : ℕ}
    (f : Fin M → List F) : RatFunc F :=
  ∑ i : Fin M, logUpWitnessRat (f i)

/-- Multi-column batched witness logarithmic-derivative evaluation
`∑ i : Fin M, logUpWitnessEval (f i) β` at challenge `β : F`. -/
@[expose] def batchLogUpWitnessEval {F : Type*} [Field F] {M : ℕ}
    (f : Fin M → List F) (β : F) : F :=
  ∑ i : Fin M, logUpWitnessEval (f i) β

/-- Membership in `batchLogUpFlat f` characterizes membership in some column `f i`. -/
@[simp, scoped grind =]
theorem mem_batchLogUpFlat {α : Type*} {M : ℕ} (f : Fin M → List α) (x : α) :
    x ∈ batchLogUpFlat f ↔ ∃ i : Fin M, x ∈ f i := by
  simp [batchLogUpFlat]

/-- Length of `batchLogUpFlat f` equals the sum of column lengths `∑ i, (f i).length`. -/
@[simp, scoped grind =]
theorem length_batchLogUpFlat {α : Type*} {M : ℕ} (f : Fin M → List α) :
    (batchLogUpFlat f).length = ∑ i : Fin M, (f i).length := by
  rw [batchLogUpFlat, List.length_flatMap, Fin.sum_univ_def]

/-- Entry multiplicity in `batchLogUpFlat f` equals the sum of column counts `∑ i, (f i).count a`.
-/
@[simp, scoped grind =]
theorem count_batchLogUpFlat {α : Type*} [DecidableEq α] {M : ℕ} (f : Fin M → List α) (a : α) :
    (batchLogUpFlat f).count a = ∑ i : Fin M, (f i).count a := by
  rw [batchLogUpFlat, List.count_flatMap, Fin.sum_univ_def]
  rfl

/-- Support `toFinset` of `batchLogUpFlat f` equals the indexed union of column supports. -/
@[simp, scoped grind =]
theorem toFinset_batchLogUpFlat {α : Type*} [DecidableEq α] {M : ℕ} (f : Fin M → List α) :
    (batchLogUpFlat f).toFinset = Finset.univ.biUnion fun i : Fin M => (f i).toFinset := by
  ext x
  simp [mem_batchLogUpFlat]

private theorem list_sum_map_flatMap {α β R : Type*} [AddCommMonoid R] (l : List α)
    (f : α → List β) (φ : β → R) :
    ((l.flatMap f).map φ).sum = (l.map fun i => ((f i).map φ).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

/-- `logUpWitnessRat` of the flattened list coincides with `batchLogUpWitnessRat`. -/
@[simp, scoped grind =]
theorem logUpWitnessRat_batchLogUpFlat {F : Type*} [Field F] {M : ℕ} (f : Fin M → List F) :
    logUpWitnessRat (batchLogUpFlat f) = batchLogUpWitnessRat f := by
  unfold logUpWitnessRat batchLogUpWitnessRat batchLogUpFlat
  rw [list_sum_map_flatMap, Fin.sum_univ_def]
  rfl

/-- `logUpWitnessEval` of the flattened list coincides with `batchLogUpWitnessEval`. -/
@[simp, scoped grind =]
theorem logUpWitnessEval_batchLogUpFlat {F : Type*} [Field F] {M : ℕ} (f : Fin M → List F)
    (β : F) :
    logUpWitnessEval (batchLogUpFlat f) β = batchLogUpWitnessEval f β := by
  unfold logUpWitnessEval batchLogUpWitnessEval batchLogUpFlat
  rw [list_sum_map_flatMap, Fin.sum_univ_def]
  rfl

/-- **Multi-column Batched LogUp completeness (`RatFunc`)**: if `t` is duplicate-free, every column
entry lies in `t`, and `m j = ∑ i, (f i).count t[j]`, then
`batchLogUpWitnessRat f = logUpTableRat t m`. -/
theorem batchLogUp_complete_ratFunc {F : Type*} [Field F] [DecidableEq F] {M : ℕ}
    {f : Fin M → List F} {t : List F} {m : Fin t.length → ℕ}
    (ht : t.Nodup) (hmem : ∀ i : Fin M, ∀ x ∈ f i, x ∈ t)
    (hm : ∀ j : Fin t.length, m j = ∑ i : Fin M, (f i).count t[j]) :
    batchLogUpWitnessRat f = logUpTableRat t m := by
  rw [← logUpWitnessRat_batchLogUpFlat]
  refine logUp_complete_ratFunc ht ?_ ?_
  · intro x hx
    obtain ⟨i, hi⟩ := (mem_batchLogUpFlat f x).mp hx
    exact hmem i x hi
  · intro j
    rw [count_batchLogUpFlat]
    exact hm j

/-- **Multi-column Batched LogUp completeness (field evaluation)**: under the same hypotheses,
`batchLogUpWitnessEval f β = logUpTableEval t m β` for every challenge `β : F`. -/
theorem batchLogUp_complete_eval {F : Type*} [Field F] [DecidableEq F] {M : ℕ}
    {f : Fin M → List F} {t : List F} {m : Fin t.length → ℕ}
    (ht : t.Nodup) (hmem : ∀ i : Fin M, ∀ x ∈ f i, x ∈ t)
    (hm : ∀ j : Fin t.length, m j = ∑ i : Fin M, (f i).count t[j]) (β : F) :
    batchLogUpWitnessEval f β = logUpTableEval t m β := by
  rw [← logUpWitnessEval_batchLogUpFlat]
  refine logUp_complete_eval ht ?_ ?_ β
  · intro x hx
    obtain ⟨i, hi⟩ := (mem_batchLogUpFlat f x).mp hx
    exact hmem i x hi
  · intro j
    rw [count_batchLogUpFlat]
    exact hm j

/-- **Multi-column Batched LogUp characteristic-guarded soundness (`ZMod q`)** (motivated by
[Habock2022]): over a prime field `ZMod q`, if `t.Nodup`, `(∑ i, (f i).length) < q`,
`∀ j, m j < q`, and `batchLogUpWitnessRat f = logUpTableRat t m`, then every entry of every witness
column lies in `t` and `m j = ∑ i, (f i).count t[j]` for every `j`. -/
theorem batchLogUp_sound_zmod {q M : ℕ} [Fact (Nat.Prime q)] {f : Fin M → List (ZMod q)}
    {t : List (ZMod q)} {m : Fin t.length → ℕ} (ht : t.Nodup)
    (hf : (∑ i : Fin M, (f i).length) < q) (hm : ∀ j : Fin t.length, m j < q)
    (heq : batchLogUpWitnessRat f = logUpTableRat t m) :
    (∀ i : Fin M, ∀ x ∈ f i, x ∈ t) ∧
      (∀ j : Fin t.length, m j = ∑ i : Fin M, (f i).count t[j]) := by
  rw [← logUpWitnessRat_batchLogUpFlat] at heq
  obtain ⟨hmem, hmult⟩ := logUp_sound_zmod ht (by simpa [length_batchLogUpFlat] using hf) hm heq
  refine ⟨fun i x hx => hmem x ((mem_batchLogUpFlat f x).mpr ⟨i, hx⟩), fun j => ?_⟩
  simpa [count_batchLogUpFlat] using hmult j

/-- Pole-avoiding single-challenge `Game` for multi-column batched LogUp over `ZMod q`: samples
uniform `β : ZMod q` and accepts iff `β` avoids all witness and table poles and equates
`batchLogUpWitnessEval f β` with `logUpTableEval t m β`. -/
noncomputable def batchLogUpGame (q : ℕ) [Fact (Nat.Prime q)] {M : ℕ}
    (f : Fin M → List (ZMod q)) (t : List (ZMod q)) (m : Fin t.length → ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod q)).map fun β =>
    decide ((∀ i : Fin M, ∀ x ∈ f i, β + x ≠ 0) ∧ (∀ y ∈ t, β + y ≠ 0) ∧
      batchLogUpWitnessEval f β = logUpTableEval t m β)

/-- Direct evaluation-equality single-challenge `Game` for multi-column batched LogUp over `ZMod q`:
samples uniform `β : ZMod q` and checks `batchLogUpWitnessEval f β = logUpTableEval t m β` without
pole checks (relying on Lean's `0⁻¹ = 0` totalization at poles `β = -x`). -/
noncomputable def batchLogUpEvalGame (q : ℕ) [Fact (Nat.Prime q)] {M : ℕ}
    (f : Fin M → List (ZMod q)) (t : List (ZMod q)) (m : Fin t.length → ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod q)).map fun β =>
    decide (batchLogUpWitnessEval f β = logUpTableEval t m β)

private theorem pole_set_measure_le {q : ℕ} [Fact (Nat.Prime q)] (S : Finset (ZMod q)) :
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {β : ZMod q | ∃ a ∈ S, β + a = 0} ≤
      (S.card : ℝ≥0∞) / q := by
  have hsub : {β : ZMod q | ∃ a ∈ S, β + a = 0} ⊆
      ((S.image (-·) : Finset (ZMod q)) : Set (ZMod q)) := by
    rintro β ⟨a, ha, h0⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, ha, (eq_neg_of_add_eq_zero_left h0).symm⟩)
  refine (MeasureTheory.measure_mono hsub).trans ?_
  rw [PMF.toOuterMeasure_uniformOfFintype, ZMod.card, div_eq_mul_inv]
  simp only [Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) zero_le

private theorem uniform_decide_pole_fail_advantage_le {q : ℕ} [Fact (Nat.Prime q)]
    (P : ZMod q → Prop) [DecidablePred P] (S : Finset (ZMod q))
    (hP : ∀ β : ZMod q, (∀ a ∈ S, β + a ≠ 0) → P β) :
    Game.advantage ((PMF.uniformOfFintype (ZMod q)).map fun β => decide (P β)) (PMF.pure true) ≤
      (S.card : ℝ≥0) / (q : ℝ≥0) := by
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero
  rw [Game.advantage_pure_true, Game.failProbability_le_iff_apply_false_le,
    PMF.map_decide_apply_false, ENNReal.coe_div hq0, ENNReal.coe_natCast, ENNReal.coe_natCast]
  refine (MeasureTheory.measure_mono (t := {β : ZMod q | ∃ a ∈ S, β + a = 0})
    fun β hbad => ?_).trans (pole_set_measure_le S)
  by_contra hno
  simp only [Set.mem_ofPred_eq, not_exists, not_and] at hno
  exact hbad (hP β hno)

/-- **Pole-avoiding completeness of `batchLogUpGame`** in canonical `Game.advantage`: a valid
multi-column lookup fails only when uniform `β` hits `-y` for some `y ∈ t`, with advantage at most
`t.toFinset.card / q` against `PMF.pure true`. -/
theorem batchLogUpGame_complete_advantage_le {q M : ℕ} [Fact (Nat.Prime q)]
    {f : Fin M → List (ZMod q)} {t : List (ZMod q)} {m : Fin t.length → ℕ}
    (ht : t.Nodup) (hmem : ∀ i : Fin M, ∀ x ∈ f i, x ∈ t)
    (hm : ∀ j : Fin t.length, m j = ∑ i : Fin M, (f i).count t[j]) :
    Game.advantage (batchLogUpGame q f t m) (PMF.pure true) ≤
      (t.toFinset.card : ℝ≥0) / (q : ℝ≥0) := by
  refine uniform_decide_pole_fail_advantage_le _ t.toFinset fun β hno => ?_
  have hy : ∀ y ∈ t, β + y ≠ 0 := fun y hy => hno y (List.mem_toFinset.mpr hy)
  exact ⟨fun i x hx => hy x (hmem i x hx), hy, batchLogUp_complete_eval ht hmem hm β⟩

/-- **Zero-error completeness of `batchLogUpEvalGame`** in canonical `Game.advantage` (relying on
Lean's `0⁻¹ = 0` totalization at poles `β = -x`; see `batchLogUpGame_complete_advantage_le` for the
pole-avoiding completeness bound). -/
theorem batchLogUpEvalGame_complete_advantage_eq_zero {q M : ℕ} [Fact (Nat.Prime q)]
    {f : Fin M → List (ZMod q)} {t : List (ZMod q)} {m : Fin t.length → ℕ}
    (ht : t.Nodup) (hmem : ∀ i : Fin M, ∀ x ∈ f i, x ∈ t)
    (hm : ∀ j : Fin t.length, m j = ∑ i : Fin M, (f i).count t[j]) :
    Game.advantage (batchLogUpEvalGame q f t m) (PMF.pure true) = 0 := by
  have hpred : (fun β : ZMod q => decide (batchLogUpWitnessEval f β = logUpTableEval t m β)) =
      Function.const (ZMod q) true := by
    funext β
    exact decide_eq_true (batchLogUp_complete_eval ht hmem hm β)
  rw [batchLogUpEvalGame, hpred, PMF.map_const, Game.advantage_self]

private theorem batchLogUp_flat_sound_measure_le {q M : ℕ} [Fact (Nat.Prime q)]
    {f : Fin M → List (ZMod q)} {t : List (ZMod q)} {m : Fin t.length → ℕ}
    (ht : t.Nodup) (hf : (∑ i : Fin M, (f i).length) < q) (hm : ∀ j : Fin t.length, m j < q)
    (hinvalid : (∃ i : Fin M, ∃ x ∈ f i, x ∉ t) ∨
      (∃ j : Fin t.length, m j ≠ ∑ i : Fin M, (f i).count t[j])) :
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
        {β : ZMod q | (∀ x ∈ batchLogUpFlat f, β + x ≠ 0) ∧ (∀ y ∈ t, β + y ≠ 0) ∧
          logUpWitnessEval (batchLogUpFlat f) β = logUpTableEval t m β} ≤
      (((Finset.univ.biUnion (fun i : Fin M => (f i).toFinset) ∪ t.toFinset).card - 1 : ℕ) :
          ℝ≥0∞) / q := by
  have hinv_flat : (∃ x ∈ batchLogUpFlat f, x ∉ t) ∨
      (∃ j : Fin t.length, m j ≠ (batchLogUpFlat f).count t[j]) := by
    rcases hinvalid with ⟨i, x, hxf, hxt⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨x, (mem_batchLogUpFlat f x).mpr ⟨i, hxf⟩, hxt⟩
    · exact Or.inr ⟨j, by simpa [count_batchLogUpFlat] using hj⟩
  simpa only [toFinset_batchLogUpFlat] using
    toOuterMeasure_logUp_eval_eq_le ht (by simpa [length_batchLogUpFlat] using hf) hm hinv_flat

/-- **Multi-column Batched LogUp soundness (`batchLogUpGame`)** in canonical `Game.advantage`
(`ℝ≥0`, motivated by [Habock2022]): under `t.Nodup`, `(∑ i, (f i).length) < q`, and
`∀ j, m j < q`, any invalid multi-column witness or multiplicity vector passes `batchLogUpGame` with
advantage at most `(|(⋃ i, f i) ∪ t| - 1) / q`. -/
theorem batchLogUpGame_sound_advantage_le {q M : ℕ} [Fact (Nat.Prime q)]
    {f : Fin M → List (ZMod q)} {t : List (ZMod q)} {m : Fin t.length → ℕ}
    (ht : t.Nodup) (hf : (∑ i : Fin M, (f i).length) < q) (hm : ∀ j : Fin t.length, m j < q)
    (hinvalid : (∃ i : Fin M, ∃ x ∈ f i, x ∉ t) ∨
      (∃ j : Fin t.length, m j ≠ ∑ i : Fin M, (f i).count t[j])) :
    Game.advantage (batchLogUpGame q f t m) (PMF.pure false) ≤
      (((Finset.univ.biUnion (fun i : Fin M => (f i).toFinset) ∪ t.toFinset).card - 1 : ℕ) : ℝ≥0) /
        (q : ℝ≥0) := by
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero
  rw [Game.advantage_pure_false, batchLogUpGame, Game.succProbability_map_le_iff_toOuterMeasure_le,
    ENNReal.coe_div hq0, ENNReal.coe_natCast, ENNReal.coe_natCast]
  refine (MeasureTheory.measure_mono fun β hβ => ?_).trans
    (batchLogUp_flat_sound_measure_le ht hf hm hinvalid)
  simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hβ ⊢
  refine ⟨fun x hx => ?_, hβ.2.1, ?_⟩
  · obtain ⟨i, hi⟩ := (mem_batchLogUpFlat f x).mp hx
    exact hβ.1 i x hi
  · rw [logUpWitnessEval_batchLogUpFlat]
    exact hβ.2.2

/-- **Multi-column Batched LogUp soundness (`batchLogUpEvalGame`, without pole checks)** in
canonical `Game.advantage`: even when the verifier omits explicit pole checks (where Lean's
`0⁻¹ = 0` convention could let poles spuriously match), an invalid multi-column lookup passes with
advantage at most `(2 * |(⋃ i, f i) ∪ t| - 1) / q`. -/
theorem batchLogUpEvalGame_sound_advantage_le {q M : ℕ} [Fact (Nat.Prime q)]
    {f : Fin M → List (ZMod q)} {t : List (ZMod q)} {m : Fin t.length → ℕ}
    (ht : t.Nodup) (hf : (∑ i : Fin M, (f i).length) < q) (hm : ∀ j : Fin t.length, m j < q)
    (hinvalid : (∃ i : Fin M, ∃ x ∈ f i, x ∉ t) ∨
      (∃ j : Fin t.length, m j ≠ ∑ i : Fin M, (f i).count t[j])) :
    Game.advantage (batchLogUpEvalGame q f t m) (PMF.pure false) ≤
      (((2 * (Finset.univ.biUnion (fun i : Fin M => (f i).toFinset) ∪ t.toFinset).card - 1 : ℕ) :
          ℝ≥0)) / (q : ℝ≥0) := by
  let S : Finset (ZMod q) := Finset.univ.biUnion (fun i : Fin M => (f i).toFinset) ∪ t.toFinset
  have hS_pos : 1 ≤ S.card := by
    rcases hinvalid with ⟨i, x, hx, _⟩ | ⟨j, _⟩
    · exact Finset.card_pos.mpr ⟨x, Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr hx⟩)⟩
    · exact Finset.card_pos.mpr ⟨t[j], Finset.mem_union_right _
        (List.mem_toFinset.mpr (List.getElem_mem _))⟩
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero
  rw [Game.advantage_pure_false, batchLogUpEvalGame,
    Game.succProbability_map_le_iff_toOuterMeasure_le, ENNReal.coe_div hq0, ENNReal.coe_natCast,
    ENNReal.coe_natCast]
  have hsub : {β : ZMod q | decide (batchLogUpWitnessEval f β = logUpTableEval t m β) = true} ⊆
      {β : ZMod q | ∃ a ∈ S, β + a = 0} ∪
      {β : ZMod q | (∀ x ∈ batchLogUpFlat f, β + x ≠ 0) ∧ (∀ y ∈ t, β + y ≠ 0) ∧
        logUpWitnessEval (batchLogUpFlat f) β = logUpTableEval t m β} := by
    intro β hβ
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hβ
    by_cases hpole : ∃ a ∈ S, β + a = 0
    · exact Or.inl hpole
    · push Not at hpole
      refine Or.inr ⟨fun x hx => hpole x ?_, fun y hy => hpole y ?_, ?_⟩
      · exact Finset.mem_union_left _ ((toFinset_batchLogUpFlat f) ▸ List.mem_toFinset.mpr hx)
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hy)
      · simpa [logUpWitnessEval_batchLogUpFlat] using hβ
  calc _ ≤ (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {β : ZMod q | ∃ a ∈ S, β + a = 0} +
        (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
          {β : ZMod q | (∀ x ∈ batchLogUpFlat f, β + x ≠ 0) ∧ (∀ y ∈ t, β + y ≠ 0) ∧
            logUpWitnessEval (batchLogUpFlat f) β = logUpTableEval t m β} :=
      (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
    _ ≤ (S.card : ℝ≥0∞) / q + ((S.card - 1 : ℕ) : ℝ≥0∞) / q :=
      add_le_add (pole_set_measure_le S) (batchLogUp_flat_sound_measure_le ht hf hm hinvalid)
    _ = ((2 * S.card - 1 : ℕ) : ℝ≥0∞) / q := by
      rw [← ENNReal.add_div, ← Nat.cast_add]
      congr 2
      omega

end BatchedLogUp

/-! ### Part 2: Original LogUp-Instantiated Subtable-Decomposed Lookup Model -/

section SubtableDecomp

/-- Specification of a subtable-decomposed structured lookup table (an original LogUp-instantiated
algebraic model inspired by [SettyThalerWahby2023]): a large virtual table
`virtualTable : Fin N → ZMod q` decomposed into `c` duplicate-free small subtables
`subtables : Fin c → List (ZMod q)` via a combining function
`combine : (Fin c → ZMod q) → ZMod q` such that every tuple of valid subtable entries combines into
`Set.range virtualTable`. Unlike [SettyThalerWahby2023], which uses offline memory checking
(grand-product Spice) with Spark/Surge sparse polynomial commitments and sumcheck, this model
instantiates subtable membership via LogUp and checks `w r = combine (fun k => subCols k r)` in the
clear. -/
structure SubtableDecompSpec (q c N : ℕ) where
  /-- Virtual large lookup table `T : Fin N → ZMod q`. -/
  virtualTable : Fin N → ZMod q
  /-- The `c` duplicate-free small subtables `T_0, …, T_{c-1}`. -/
  subtables : Fin c → List (ZMod q)
  /-- Combining function `g : (Fin c → ZMod q) → ZMod q` reconstructing virtual entries. -/
  combine : (Fin c → ZMod q) → ZMod q
  /-- Every subtable is duplicate-free. -/
  subtables_nodup : ∀ k : Fin c, (subtables k).Nodup
  /-- Soundness of subtable decomposition: combining valid subtable entries always lands in
  `Set.range virtualTable`. -/
  soundDecomp : ∀ u : Fin c → ZMod q, (∀ k : Fin c, u k ∈ subtables k) →
    combine u ∈ Set.range virtualTable

/-- **LogUp subtable-decomposed completeness (`RatFunc`)**: given subtable columns `subCols` whose
entries lie in `spec.subtables`, the honest per-subtable multiplicity counts satisfy all `c` LogUp
`RatFunc` subtable identities. -/
theorem subtableLogUp_complete_ratFunc {q c N L : ℕ} [Fact (Nat.Prime q)]
    (spec : SubtableDecompSpec q c N) (subCols : Fin c → Fin L → ZMod q)
    (hmem : ∀ k : Fin c, ∀ r : Fin L, subCols k r ∈ spec.subtables k) :
    ∀ k : Fin c,
      logUpWitnessRat (List.ofFn (subCols k)) =
        logUpTableRat (spec.subtables k)
          (fun j => (List.ofFn (subCols k)).count (spec.subtables k)[j]) := by
  intro k
  refine logUp_complete_ratFunc (spec.subtables_nodup k) ?_ (fun _ => rfl)
  intro x hx
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx
  exact hmem k r

/-- **LogUp subtable-decomposed algebraic soundness (`RatFunc (ZMod q)`)** (original
LogUp-instantiated subtable-decomposition model inspired by [SettyThalerWahby2023]): if `L < q`,
`∀ k j, mults k j < q`, every witness element satisfies `w r = spec.combine (fun k => subCols k r)`
in the clear, and all `c` subtable LogUp `RatFunc` identities hold, then every witness entry `w r`
lies in the virtual table `Set.range spec.virtualTable` and all subtable multiplicities match exact
counts. -/
theorem subtableLogUp_sound_ratFunc_zmod {q c N L : ℕ} [Fact (Nat.Prime q)]
    (spec : SubtableDecompSpec q c N) (w : Fin L → ZMod q) (subCols : Fin c → Fin L → ZMod q)
    (mults : ∀ k : Fin c, Fin (spec.subtables k).length → ℕ)
    (hL : L < q) (hm : ∀ k : Fin c, ∀ j : Fin (spec.subtables k).length, mults k j < q)
    (hcomb : ∀ r : Fin L, w r = spec.combine (fun k => subCols k r))
    (hsub : ∀ k : Fin c,
      logUpWitnessRat (List.ofFn (subCols k)) = logUpTableRat (spec.subtables k) (mults k)) :
    (∀ r : Fin L, w r ∈ Set.range spec.virtualTable) ∧
      (∀ k : Fin c, ∀ j : Fin (spec.subtables k).length,
        mults k j = (List.ofFn (subCols k)).count (spec.subtables k)[j]) := by
  have hsound : ∀ k : Fin c,
      (∀ x ∈ List.ofFn (subCols k), x ∈ spec.subtables k) ∧
      (∀ j : Fin (spec.subtables k).length,
        mults k j = (List.ofFn (subCols k)).count (spec.subtables k)[j]) := fun k =>
    logUp_sound_zmod (spec.subtables_nodup k) (by simpa using hL) (hm k) (hsub k)
  refine ⟨fun r => ?_, fun k => (hsound k).2⟩
  rw [hcomb r]
  exact spec.soundDecomp (fun k => subCols k r) fun k =>
    (hsound k).1 (subCols k r) (List.mem_ofFn.mpr ⟨r, rfl⟩)

/-- Single-challenge LogUp subtable-decomposed lookup `Game` over `ZMod q` (original model inspired
by [SettyThalerWahby2023]): samples a single uniform challenge `β : ZMod q` shared across all `c`
subtables and checks the combining relation in the clear together with pole avoidance and all `c`
subtable LogUp evaluations. -/
noncomputable def subtableLogUpGame {q c N L : ℕ} [Fact (Nat.Prime q)]
    (spec : SubtableDecompSpec q c N) (w : Fin L → ZMod q) (subCols : Fin c → Fin L → ZMod q)
    (mults : ∀ k : Fin c, Fin (spec.subtables k).length → ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod q)).map fun β =>
    decide ((∀ r : Fin L, w r = spec.combine (fun k => subCols k r)) ∧
      ∀ k : Fin c,
        (∀ r : Fin L, β + subCols k r ≠ 0) ∧
        (∀ y ∈ spec.subtables k, β + y ≠ 0) ∧
        logUpWitnessEval (List.ofFn (subCols k)) β =
          logUpTableEval (spec.subtables k) (mults k) β)

/-- **Completeness of `subtableLogUpGame`** in canonical `Game.advantage`: honest subtable
decompositions and multiplicity counts fail only when uniform `β` hits `-y` for some entry `y` in
the union of all `c` subtables, with advantage at most `|(⋃ k, subtables k)| / q` against
`PMF.pure true`. -/
theorem subtableLogUpGame_complete_advantage_le {q c N L : ℕ} [Fact (Nat.Prime q)]
    (spec : SubtableDecompSpec q c N) (w : Fin L → ZMod q) (subCols : Fin c → Fin L → ZMod q)
    (hcomb : ∀ r : Fin L, w r = spec.combine (fun k => subCols k r))
    (hmem : ∀ k : Fin c, ∀ r : Fin L, subCols k r ∈ spec.subtables k) :
    Game.advantage
        (subtableLogUpGame spec w subCols
          (fun k j => (List.ofFn (subCols k)).count (spec.subtables k)[j]))
        (PMF.pure true) ≤
      ((Finset.univ.biUnion fun k : Fin c => (spec.subtables k).toFinset).card : ℝ≥0) /
        (q : ℝ≥0) := by
  refine uniform_decide_pole_fail_advantage_le _
    (Finset.univ.biUnion fun k : Fin c => (spec.subtables k).toFinset) fun β hno => ?_
  have hy : ∀ k : Fin c, ∀ y ∈ spec.subtables k, β + y ≠ 0 := fun k y hy =>
    hno y (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, List.mem_toFinset.mpr hy⟩)
  refine ⟨hcomb, fun k => ⟨fun r => hy k _ (hmem k r), hy k, ?_⟩⟩
  refine logUp_complete_eval (spec.subtables_nodup k) (fun x hx => ?_) (fun _ => rfl) β
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx
  exact hmem k r

/-- **Soundness of `subtableLogUpGame`** in canonical `Game.advantage` (`ℝ≥0`, original
LogUp-instantiated subtable-decomposition model inspired by [SettyThalerWahby2023]): if `L < q`,
`∀ k j, mults k j < q`, and some witness element `w r₀` lies outside the virtual table
`Set.range spec.virtualTable`, then `subtableLogUpGame` accepts with advantage at most
`(sup_k |(ofFn (subCols k)) ∪ subtables k| - 1) / q` (incurring no multiplicative factor in `c`).
-/
theorem subtableLogUpGame_sound_advantage_le {q c N L : ℕ} [Fact (Nat.Prime q)]
    (spec : SubtableDecompSpec q c N) (w : Fin L → ZMod q) (subCols : Fin c → Fin L → ZMod q)
    (mults : ∀ k : Fin c, Fin (spec.subtables k).length → ℕ)
    (hL : L < q) (hm : ∀ k : Fin c, ∀ j : Fin (spec.subtables k).length, mults k j < q)
    (hinvalid : ∃ r : Fin L, w r ∉ Set.range spec.virtualTable) :
    Game.advantage (subtableLogUpGame spec w subCols mults) (PMF.pure false) ≤
      (((Finset.univ.sup fun k : Fin c =>
          ((List.ofFn (subCols k)).toFinset ∪ (spec.subtables k).toFinset).card) - 1 : ℕ) : ℝ≥0) /
        (q : ℝ≥0) := by
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero
  rw [Game.advantage_pure_false, subtableLogUpGame,
    Game.succProbability_map_le_iff_toOuterMeasure_le, ENNReal.coe_div hq0, ENNReal.coe_natCast,
    ENNReal.coe_natCast]
  by_cases hcomb : ∀ r : Fin L, w r = spec.combine (fun k => subCols k r)
  · obtain ⟨r₀, hr₀⟩ := hinvalid
    have hbad_sub : ∃ k₀ : Fin c, subCols k₀ r₀ ∉ spec.subtables k₀ := by
      by_contra hall
      push Not at hall
      exact hr₀ (hcomb r₀ ▸ spec.soundDecomp (fun k => subCols k r₀) hall)
    obtain ⟨k₀, hk₀⟩ := hbad_sub
    have hinv_k₀ : (∃ x ∈ List.ofFn (subCols k₀), x ∉ spec.subtables k₀) ∨
        (∃ j : Fin (spec.subtables k₀).length,
          mults k₀ j ≠ (List.ofFn (subCols k₀)).count (spec.subtables k₀)[j]) :=
      Or.inl ⟨subCols k₀ r₀, List.mem_ofFn.mpr ⟨r₀, rfl⟩, hk₀⟩
    have hbound := toOuterMeasure_logUp_eval_eq_le (spec.subtables_nodup k₀)
      (by simpa using hL) (hm k₀) hinv_k₀
    have hsub : {β : ZMod q | decide ((∀ r : Fin L, w r = spec.combine (fun k => subCols k r)) ∧
          ∀ k : Fin c, (∀ r : Fin L, β + subCols k r ≠ 0) ∧ (∀ y ∈ spec.subtables k, β + y ≠ 0) ∧
            logUpWitnessEval (List.ofFn (subCols k)) β =
              logUpTableEval (spec.subtables k) (mults k) β) = true} ⊆
        {β : ZMod q | (∀ x ∈ List.ofFn (subCols k₀), β + x ≠ 0) ∧
          (∀ y ∈ spec.subtables k₀, β + y ≠ 0) ∧
          logUpWitnessEval (List.ofFn (subCols k₀)) β =
            logUpTableEval (spec.subtables k₀) (mults k₀) β} := by
      intro β hβ
      simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hβ ⊢
      have hk := hβ.2 k₀
      refine ⟨fun x hx => ?_, hk.2.1, hk.2.2⟩
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx
      exact hk.1 r
    have hsup_le : ((List.ofFn (subCols k₀)).toFinset ∪ (spec.subtables k₀).toFinset).card - 1 ≤
        (Finset.univ.sup fun k : Fin c =>
          ((List.ofFn (subCols k)).toFinset ∪ (spec.subtables k).toFinset).card) - 1 :=
      Nat.sub_le_sub_right
        (Finset.le_sup (f := fun k : Fin c =>
          ((List.ofFn (subCols k)).toFinset ∪ (spec.subtables k).toFinset).card)
          (Finset.mem_univ k₀)) 1
    exact ((MeasureTheory.measure_mono hsub).trans hbound).trans
      (ENNReal.div_le_div_right (Nat.cast_le.mpr hsup_le) _)
  · have hemp : {β : ZMod q | decide ((∀ r : Fin L, w r = spec.combine (fun k => subCols k r)) ∧
          ∀ k : Fin c, (∀ r : Fin L, β + subCols k r ≠ 0) ∧ (∀ y ∈ spec.subtables k, β + y ≠ 0) ∧
            logUpWitnessEval (List.ofFn (subCols k)) β =
              logUpTableEval (spec.subtables k) (mults k) β) = true} = ∅ := by
      ext β
      simp [hcomb]
    rw [hemp]
    simp

end SubtableDecomp

/-! ### Part 3: Checked Forged-Multiplicity Soundness-Failure Witnesses -/

section ForgedMultiplicityWitnesses

/-- **Forged-multiplicity witness 1a (characteristic wraparound `+ q` on table multiplicities)**:
adding `q` to any entry `j₀` of a valid multiplicity vector `m` produces a forged vector `m'` that
disagrees with the true column counts yet yields exact equality in `RatFunc (ZMod q)` and exact
`Game.advantage = 1` in `batchLogUpEvalGame` (which omits pole checks via Lean's `0⁻¹ = 0`
totalization at `β = -x`). -/
theorem batchLogUp_forgedMult_wraparound_advantage_eq_one {q M : ℕ} [Fact (Nat.Prime q)]
    {f : Fin M → List (ZMod q)} {t : List (ZMod q)} {m : Fin t.length → ℕ}
    (ht : t.Nodup) (hmem : ∀ i : Fin M, ∀ x ∈ f i, x ∈ t)
    (hm : ∀ j : Fin t.length, m j = ∑ i : Fin M, (f i).count t[j])
    (j₀ : Fin t.length) :
    let m' : Fin t.length → ℕ := fun j => if j = j₀ then m j + q else m j
    m' j₀ ≠ ∑ i : Fin M, (f i).count t[j₀] ∧
      batchLogUpWitnessRat f = logUpTableRat t m' ∧
      Game.advantage (batchLogUpEvalGame q f t m') (PMF.pure false) = 1 := by
  intro m'
  have hq_pos : 0 < q := (Fact.out : Nat.Prime q).pos
  have hneq : m' j₀ ≠ ∑ i : Fin M, (f i).count t[j₀] := by
    simp only [m', ↓reduceIte, ← hm j₀]
    omega
  have hcast : ∀ j : Fin t.length, (m' j : ZMod q) = (m j : ZMod q) := fun j => by
    dsimp only [m']
    split_ifs <;> simp
  have hcast_rat : ∀ j : Fin t.length,
      ((m' j : ℕ) : RatFunc (ZMod q)) = ((m j : ℕ) : RatFunc (ZMod q)) :=
    fun j => by
      have h1 : ((m' j : ℕ) : RatFunc (ZMod q)) = RatFunc.C (m' j : ZMod q) := by simp
      have h2 : ((m j : ℕ) : RatFunc (ZMod q)) = RatFunc.C (m j : ZMod q) := by simp
      rw [h1, h2, hcast j]
  have hrat : batchLogUpWitnessRat f = logUpTableRat t m' := by
    rw [batchLogUp_complete_ratFunc ht hmem hm]
    unfold logUpTableRat
    exact Finset.sum_congr rfl fun j _ => by rw [hcast_rat j]
  have heval : ∀ β : ZMod q, batchLogUpWitnessEval f β = logUpTableEval t m' β := fun β => by
    rw [batchLogUp_complete_eval ht hmem hm β]
    unfold logUpTableEval
    exact Finset.sum_congr rfl fun j _ => by rw [hcast j]
  refine ⟨hneq, hrat, ?_⟩
  rw [Game.advantage_pure_false, Game.succProbability_eq_one_iff, batchLogUpEvalGame]
  have hpred : (fun β : ZMod q => decide (batchLogUpWitnessEval f β = logUpTableEval t m' β)) =
      Function.const (ZMod q) true := by
    funext β
    exact decide_eq_true (heval β)
  rw [hpred, PMF.map_const]

/-- **Forged-multiplicity witness 1b (characteristic wraparound via `q` out-of-table copies)**:
placing `q` copies of any element `x : ZMod q` in column `0` against the empty table `t = []`
violates lookup membership (`∃ i y, y ∈ f i ∧ y ∉ []`), yet yields exact `RatFunc` equality
(`0 = 0`) and exact `Game.advantage = 1` in `batchLogUpEvalGame` (which omits pole checks via
Lean's `0⁻¹ = 0` totalization at `β = -x`). -/
theorem batchLogUp_forgedOutOfTable_wraparound_advantage_eq_one {q M : ℕ} [Fact (Nat.Prime q)]
    [NeZero M] (x : ZMod q) :
    let f : Fin M → List (ZMod q) := fun i => if i = 0 then List.replicate q x else []
    (∃ i : Fin M, ∃ y ∈ f i, y ∉ ([] : List (ZMod q))) ∧
      batchLogUpWitnessRat f = logUpTableRat ([] : List (ZMod q)) Fin.elim0 ∧
      Game.advantage (batchLogUpEvalGame q f [] Fin.elim0) (PMF.pure false) = 1 := by
  intro f
  have hq_ne : q ≠ 0 := (Fact.out : Nat.Prime q).ne_zero
  have hmem : ∃ i : Fin M, ∃ y ∈ f i, y ∉ ([] : List (ZMod q)) :=
    ⟨0, x, by simp [f, hq_ne], by simp⟩
  have hrat : batchLogUpWitnessRat f = logUpTableRat ([] : List (ZMod q)) Fin.elim0 := by
    unfold batchLogUpWitnessRat logUpTableRat
    rw [Finset.sum_eq_single (0 : Fin M)]
    · simp only [f, ↓reduceIte, logUpWitnessRat, List.map_replicate, List.sum_replicate,
        nsmul_eq_mul, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
      have hq0 : ((q : ℕ) : RatFunc (ZMod q)) = 0 := by
        have h : ((q : ℕ) : RatFunc (ZMod q)) = RatFunc.C (q : ZMod q) := by simp
        rw [h, CharP.cast_eq_zero, map_zero]
      rw [hq0, zero_mul]
    · intro i _ hi
      simp [f, hi, logUpWitnessRat]
    · intro h0
      exact False.elim (h0 (Finset.mem_univ _))
  have heval : ∀ β : ZMod q,
      batchLogUpWitnessEval f β = logUpTableEval ([] : List (ZMod q)) Fin.elim0 β := fun β => by
    unfold batchLogUpWitnessEval logUpTableEval
    rw [Finset.sum_eq_single (0 : Fin M)]
    · simp [f, logUpWitnessEval]
    · intro i _ hi
      simp [f, hi, logUpWitnessEval]
    · intro h0
      exact False.elim (h0 (Finset.mem_univ _))
  refine ⟨hmem, hrat, ?_⟩
  rw [Game.advantage_pure_false, Game.succProbability_eq_one_iff, batchLogUpEvalGame]
  have hpred : (fun β : ZMod q =>
      decide (batchLogUpWitnessEval f β = logUpTableEval ([] : List (ZMod q)) Fin.elim0 β)) =
      Function.const (ZMod q) true := by
    funext β
    exact decide_eq_true (heval β)
  rw [hpred, PMF.map_const]

private theorem sum_shift_dup_eq {F R : Type*} [CommRing R] {t : List F}
    {m : Fin t.length → ℕ} {j₁ j₂ : Fin t.length} (hne : j₁ ≠ j₂) (hdup : t[j₁] = t[j₂])
    (hpos : 0 < m j₁) (φ : F → R) :
    let m' : Fin t.length → ℕ :=
      fun j => if j = j₁ then m j₁ - 1 else if j = j₂ then m j₂ + 1 else m j
    (∑ j : Fin t.length, (m' j : R) * φ t[j]) = ∑ j : Fin t.length, (m j : R) * φ t[j] := by
  intro m'
  let g₁ : Fin t.length → R := fun j => (m' j : R) * φ t[j]
  let g₂ : Fin t.length → R := fun j => (m j : R) * φ t[j]
  have hrest : ∀ j ∈ (Finset.univ.erase j₁).erase j₂, g₁ j = g₂ j := fun j hj => by
    have hj2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
    have hj1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp [g₁, g₂, m', hj1, hj2]
  have hj2_mem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  change ∑ j : Fin t.length, g₁ j = ∑ j : Fin t.length, g₂ j
  rw [← Finset.add_sum_erase _ g₁ (Finset.mem_univ j₁),
    ← Finset.add_sum_erase _ g₁ hj2_mem,
    ← Finset.add_sum_erase _ g₂ (Finset.mem_univ j₁),
    ← Finset.add_sum_erase _ g₂ hj2_mem,
    Finset.sum_congr rfl hrest]
  simp only [g₁, g₂, m', ↓reduceIte, hne.symm, Nat.cast_sub hpos, Nat.cast_add, Nat.cast_one,
    hdup]
  ring

/-- Shifting `1` unit of multiplicity between duplicate indices `j₁ ≠ j₂` (`t[j₁] = t[j₂]`)
preserves `logUpTableRat` and `logUpTableEval` identically. -/
private theorem logUpTable_shift_dup_eq {F : Type*} [Field F] {t : List F}
    {m : Fin t.length → ℕ} {j₁ j₂ : Fin t.length} (hne : j₁ ≠ j₂) (hdup : t[j₁] = t[j₂])
    (hpos : 0 < m j₁) :
    let m' : Fin t.length → ℕ :=
      fun j => if j = j₁ then m j₁ - 1 else if j = j₂ then m j₂ + 1 else m j
    logUpTableRat t m' = logUpTableRat t m ∧
      ∀ β : F, logUpTableEval t m' β = logUpTableEval t m β :=
  ⟨sum_shift_dup_eq hne hdup hpos (fun x => (RatFunc.X + RatFunc.C x)⁻¹),
    fun β => sum_shift_dup_eq hne hdup hpos (fun x => (β + x)⁻¹)⟩

/-- **Forged-multiplicity witness 2a (general non-`Nodup` table shift)**: whenever `t` contains a
duplicate entry `t[j₁] = t[j₂]` (`j₁ ≠ j₂`) and `(f, t, m)` agrees in `RatFunc` with `0 < m j₁`,
shifting `1` unit from `j₁` to `j₂` yields a distinct multiplicity vector `m' ≠ m` that still
satisfies exact `RatFunc` equality and achieves exact `Game.advantage = 1` in `batchLogUpEvalGame`
(which omits pole checks via Lean's `0⁻¹ = 0` totalization at `β = -x`). -/
theorem batchLogUp_forgedMult_dupTable_advantage_eq_one {q M : ℕ} [Fact (Nat.Prime q)]
    {f : Fin M → List (ZMod q)} {t : List (ZMod q)} {m : Fin t.length → ℕ}
    {j₁ j₂ : Fin t.length} (hne : j₁ ≠ j₂) (hdup : t[j₁] = t[j₂]) (hpos : 0 < m j₁)
    (hrat : batchLogUpWitnessRat f = logUpTableRat t m) :
    let m' : Fin t.length → ℕ :=
      fun j => if j = j₁ then m j₁ - 1 else if j = j₂ then m j₂ + 1 else m j
    m' ≠ m ∧ batchLogUpWitnessRat f = logUpTableRat t m' ∧
      Game.advantage (batchLogUpEvalGame q f t m') (PMF.pure false) = 1 := by
  intro m'
  have heval : ∀ β : ZMod q, batchLogUpWitnessEval f β = logUpTableEval t m β := fun β => by
    rw [← logUpWitnessEval_batchLogUpFlat]
    exact logUp_eval_eq_of_ratFunc_eq (by rwa [logUpWitnessRat_batchLogUpFlat]) β
  obtain ⟨hshift_rat, hshift_eval⟩ := logUpTable_shift_dup_eq hne hdup hpos
  have hm_ne : m' ≠ m := fun h => by
    have h1 := congrFun h j₁
    simp only [m', ↓reduceIte] at h1
    omega
  refine ⟨hm_ne, hrat.trans hshift_rat.symm, ?_⟩
  rw [Game.advantage_pure_false, Game.succProbability_eq_one_iff, batchLogUpEvalGame]
  have hpred : (fun β : ZMod q => decide (batchLogUpWitnessEval f β = logUpTableEval t m' β)) =
      Function.const (ZMod q) true := by
    funext β
    exact decide_eq_true ((heval β).trans (hshift_eval β).symm)
  rw [hpred, PMF.map_const]

/-- **Forged-multiplicity witness 2b (guard-safe duplicate-table forgery)**: even when ALL
characteristic guards hold (`(∑ i, (f i).length) = 1 < q` and `∀ j, m' j < q`), on the duplicate
table `t = [a, a]` with `f = ![ [a] ]`, the shifted multiplicity vector `m' = ![0, 1]` disagrees
with the true witness count `1` at `j = 0`, yet passes `batchLogUpEvalGame` with exact
`Game.advantage = 1` (proving `t.Nodup` is essential; `batchLogUpEvalGame` omits pole checks via
Lean's `0⁻¹ = 0` totalization at `β = -a`). -/
theorem batchLogUp_dupTable_forgedMult_guardSafe_advantage_eq_one {q : ℕ} [Fact (Nat.Prime q)]
    (a : ZMod q) :
    let f : Fin 1 → List (ZMod q) := fun _ => [a]
    let t : List (ZMod q) := [a, a]
    let m' : Fin t.length → ℕ := fun j => if j.val = 0 then 0 else 1
    (∑ i : Fin 1, (f i).length) < q ∧
      (∀ j : Fin t.length, m' j < q) ∧
      m' ⟨0, by simp [t]⟩ ≠ ∑ i : Fin 1, (f i).count (t[0]'(by simp [t])) ∧
      batchLogUpWitnessRat f = logUpTableRat t m' ∧
      Game.advantage (batchLogUpEvalGame q f t m') (PMF.pure false) = 1 := by
  intro f t m'
  have hq : 1 < q := (Fact.out : Nat.Prime q).one_lt
  let m0 : Fin t.length → ℕ := fun j => if j.val = 0 then 1 else 0
  have hrat0 : batchLogUpWitnessRat f = logUpTableRat t m0 := by
    simp [batchLogUpWitnessRat, logUpWitnessRat, logUpTableRat, f, t, m0]
  let j₁ : Fin t.length := ⟨0, by simp [t]⟩
  let j₂ : Fin t.length := ⟨1, by simp [t]⟩
  have hm'_eq : m' = fun j =>
      if j = j₁ then m0 j₁ - 1 else if j = j₂ then m0 j₂ + 1 else m0 j := by
    funext j
    fin_cases j <;> rfl
  obtain ⟨_, hrat', hadv'⟩ := batchLogUp_forgedMult_dupTable_advantage_eq_one
    (j₁ := j₁) (j₂ := j₂) (by simp [j₁, j₂]) rfl (by simp [m0, j₁]) hrat0
  rw [← hm'_eq] at hrat' hadv'
  refine ⟨by simpa [f] using hq, fun j => by fin_cases j <;> simp [m'] <;> omega, ?_, hrat', hadv'⟩
  simp [f, t, m']

end ForgedMultiplicityWitnesses

end Cslib.Crypto.Protocols.LogUp
