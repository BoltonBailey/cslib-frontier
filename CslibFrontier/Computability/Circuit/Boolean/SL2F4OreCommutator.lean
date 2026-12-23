/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Foundations.GroupTheory.SL2F4
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.Finset.Insert
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Computability.Circuit.Boolean.Barrington
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Ore's theorem, self-conjugate commutator dichotomy, and length-`4^d` compilation on `SL₂(𝔽₄)`

This module establishes the exact commutator structure of `SL₂(𝔽₄) ≅ A₅` and its consequences for
Barrington-style monoid programs (`MonoidProgram`):

1. **Element orders and Ore's theorem (`commutatorWidth = 1`):** Every element of `SL₂(𝔽₄)` is
   conjugate in `SL₂(𝔽₄)` to one of the five class representatives `1` (order `1`),
   `involutionT0 = !![1, 1; 0, 1]` (order `2`, trace `0`), `!![0, 1; 1, 1]` (order `3`, trace `1`),
   `sigmaSL2 = !![0, 1; 1, ω]` (order `5`, trace `ω`, class `5A`), or `!![0, 1; 1, ω²]` (order `5`,
   trace `ω²`, class `5B`). Consequently every element has order in `{1, 2, 3, 5}`
   (`orderOf_mem_sl2GF4`) and is a single commutator `a * b * a⁻¹ * b⁻¹`
   (`exists_commutator_eq_sl2GF4`, the `SL₂(𝔽₄) ≅ A₅` case of Ore's theorem [Ore1951],
   strengthening perfectness `⁅⊤, ⊤⁆ = ⊤`). Hence every target
   `g : GF4.SL2`—including all `59` non-identity targets (which genuinely decide `AND₂` via
   `MonoidProgram.Computes.decides`), and in particular all `15` involutions—admits a length-`4`
   positive-literal (`I.select false = 1`) program `g`-computing `fun x => x 0 && x 1`
   (`exists_sl2GF4_computes_and2_length_four`).
2. **Exact self-conjugate commutator dichotomy (`g ∈ [cl(g), cl(g)] ↔ orderOf g ≠ 2`):**
   * In any group `G`, two elements with `a ^ 2 = 1` and `b ^ 2 = 1` satisfy
     `a * b * a⁻¹ * b⁻¹ = (a * b) ^ 2`, so if their commutator has order `2` then `a * b` has
     order `4`.
   * Because `SL₂(𝔽₄)` has no element of order `4`, no commutator of two elements squaring to `1`
     has order `2` (`orderOf_commutator_ne_two_of_involution_sl2GF4`).
   * Conversely, every element of order `3` and every element of order `5` across both `5A` and `5B`
     is a commutator of two of its own `SL₂(𝔽₄)`-conjugates, yielding the exact characterization
     `(∃ a b, IsConj a g ∧ IsConj b g ∧ a * b * a⁻¹ * b⁻¹ = g) ↔ orderOf g ≠ 2`
     (`exists_isConj_commutator_iff_sl2GF4`): all `45` elements of orders `1, 3, 5` succeed and all
     `15` involutions of order `2` fail.
3. **Consequences for Barrington length-`4^d` compilation and involution `AND₂` gadget length:**
   * Combining self-conjugate commutators with
     `Formula.exists_monoidProgram_computes_of_forall_commutator` extends length-`≤ 4 ^ d`
     Barrington compilation (where `formulaDepth f` is De Morgan formula depth with negations and
     constants free, `binaryCost`) from `sigmaSL2` to all `44` elements of order `3` or `5`
     (`exists_sl2GF4_program_of_formulaDepth_of_orderOf_three_or_five`).
   * For any involution `g : GF4.SL2` (`orderOf g = 2`), **no** `MonoidProgram (Fin 2) Bool GF4.SL2`
     of length `≤ 5` with positive-literal involution instructions
     (`I.select false = 1 ∧ (I.select true) ^ 2 = 1`) can `g`-compute `fun x => x 0 && x 1`
     (`not_exists_positive_involution_and2_length_le_five`). Together with the length-`6` `V₄`–`V₄`
     gadget `GF4.exists_involutionT0_and_gadget`, this pins down `6` as the exact minimum length for
     single-element `g`-computing positive-literal involution `AND₂` programs over `SL₂(𝔽₄)`. All
     three hypotheses are load-bearing: dropping `(I.select true) ^ 2 = 1` recovers length `4` even
     for `involutionT0` (`exists_sl2GF4_computes_and2_length_four`), dropping `I.select false = 1`
     already achieves length `4` even with strict order-`2` involutions on both branches, and
     relaxing `Computes g` to singleton `Decides {g}` achieves read-once length `2` in Sylow-2 `V₄`.

## Main results

* `Cslib.Circuits.Boolean.SL2F4.orderOf_mem_sl2GF4`: every element of `SL₂(𝔽₄)` has order in
  `{1, 2, 3, 5}`.
* `Cslib.Circuits.Boolean.SL2F4.exists_commutator_eq_sl2GF4`: Ore's theorem (`commutatorWidth = 1`)
  for `SL₂(𝔽₄)` [Ore1951].
* `Cslib.Circuits.Boolean.SL2F4.exists_sl2GF4_computes_and2_length_four`: every `g : GF4.SL2`
  admits a length-`4` positive-literal program `g`-computing `AND₂`.
* `Cslib.Circuits.Boolean.SL2F4.orderOf_commutator_ne_two_of_involution_sl2GF4`: no commutator of
  elements squaring to `1` in `SL₂(𝔽₄)` has order `2`.
* `Cslib.Circuits.Boolean.SL2F4.exists_isConj_commutator_iff_sl2GF4`: exact self-conjugate
  commutator dichotomy on `SL₂(𝔽₄)`.
* `Cslib.Circuits.Boolean.SL2F4.exists_sl2GF4_program_of_formulaDepth_of_orderOf_three_or_five`:
  length-`≤ 4 ^ formulaDepth f` Barrington compilation for every target of order `3` or `5`.
* `Cslib.Circuits.Boolean.SL2F4.not_exists_positive_involution_and2_length_le_five`: no
  positive-literal involution program of length `≤ 5` over `SL₂(𝔽₄)` `g`-computes `AND₂` for any
  involution `g`.

## References

* [D. A. Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*][Barrington1989]
* [Ø. Ore, *Some remarks on commutators*][Ore1951]
-/

public section

namespace Cslib.Circuits.Boolean.SL2F4

open Cslib.GF4 Cslib.BranchingPrograms Cslib.Circuits.Boolean

/-! ### Private conjugacy-class classification of `SL₂(𝔽₄)` -/

private def rep3 : GF4.SL2 := ⟨!![0, 1; 1, 1], by decide⟩

private def rep5B : GF4.SL2 := ⟨!![0, 1; 1, omegaSq], by decide⟩

private theorem orderOf_involutionT0 : orderOf involutionT0 = 2 :=
  orderOf_eq_prime (by simpa only [sq] using involutionT0_mul_self) involutionT0_ne_one

private theorem orderOf_rep3 : orderOf rep3 = 3 :=
  orderOf_eq_prime (by decide) (by decide)

private theorem orderOf_sigmaSL2 : orderOf sigmaSL2 = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

private theorem orderOf_rep5B : orderOf rep5B = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

private theorem orderOf_eq_of_isConj {G : Type*} [Group G] {a b : G} (h : IsConj a b) :
    orderOf a = orderOf b := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp h
  exact ((MulAut.conj u).orderOf_eq a).symm

/-- Explicit `SL₂(𝔽₄)` conjugator sending `classRepMat a b c d` to `!![a, b; c, d]`. -/
private def conjMat (a b c d : GF4) : Matrix (Fin 2) (Fin 2) GF4 :=
  let t := a + d
  if t ≠ 0 then
    if c ≠ 0 then !![c, c * a; 0, c * c]
    else if b ≠ 0 then !![0, b * b; b, b * d]
    else !![t, t * a; t, t * d]
  else if !![a, b; c, d] ≠ 1 then
    if c ≠ 0 then !![c * (a + 1), c; c * c, 0]
    else !![b * b, 0; 0, b]
  else 1

/-- Canonical class-representative matrix for `!![a, b; c, d] ∈ SL₂(𝔽₄)`. -/
private def classRepMat (a b c d : GF4) : Matrix (Fin 2) (Fin 2) GF4 :=
  let t := a + d
  if t ≠ 0 then !![0, 1; 1, t]
  else if !![a, b; c, d] ≠ 1 then !![1, 1; 0, 1]
  else 1

private theorem conjMat_props :
    ∀ a b c d : GF4, a * d - b * c = 1 →
      (conjMat a b c d).det = 1 ∧
      conjMat a b c d * classRepMat a b c d = !![a, b; c, d] * conjMat a b c d := by
  decide

private theorem isConj_classRep_sl2GF4 (g : GF4.SL2) :
    g = 1 ∨ IsConj involutionT0 g ∨ IsConj rep3 g ∨ IsConj sigmaSL2 g ∨ IsConj rep5B g := by
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  have hgMat : !![g.val 0 0, g.val 0 1; g.val 1 0, g.val 1 1] = g.val := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨hHdet, hHconj⟩ := conjMat_props (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1) hdet
  let H : GF4.SL2 := ⟨conjMat (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1), hHdet⟩
  have mkConj (r : GF4.SL2) (hr : classRepMat (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1) =
      r.val) :
      IsConj r g := by
    refine isConj_iff.mpr ⟨H, mul_inv_eq_iff_eq_mul.mpr (Subtype.ext ?_)⟩
    change conjMat (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1) * r.val =
      g.val * conjMat (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1)
    rw [← hr, hHconj, hgMat]
  cases ht : g.val 0 0 + g.val 1 1
  · by_cases h1 : g = 1
    · exact Or.inl h1
    · refine Or.inr <| Or.inl <| mkConj involutionT0 ?_
      have hne : !![g.val 0 0, g.val 0 1; g.val 1 0, g.val 1 1] ≠ 1 := by
        rw [hgMat]
        exact fun h => h1 (Subtype.ext h)
      have hz : GF4.zero = 0 := rfl
      simp only [classRepMat, ht, hz, ne_eq, not_true_eq_false, ↓reduceIte, hne,
        not_false_eq_true]
      rfl
  · refine Or.inr <| Or.inr <| Or.inl <| mkConj rep3 ?_
    have ho : GF4.one = 1 := rfl
    have hne : (1 : GF4) ≠ 0 := by decide
    simp only [classRepMat, ht, ho, ne_eq, hne, not_false_eq_true, ↓reduceIte, rep3]
  · refine Or.inr <| Or.inr <| Or.inr <| Or.inl <| mkConj sigmaSL2 ?_
    have hne : GF4.omega ≠ 0 := by decide
    simp only [classRepMat, ht, ne_eq, hne, not_false_eq_true, ↓reduceIte]
    rfl
  · refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| mkConj rep5B ?_
    have hne : GF4.omegaSq ≠ 0 := by decide
    simp only [classRepMat, ht, ne_eq, hne, not_false_eq_true, ↓reduceIte, rep5B]

private theorem exists_commutator_of_isConj {G : Type*} [Group G] {r g a b : G}
    (hconj : IsConj r g) (hcomm : a * b * a⁻¹ * b⁻¹ = r) :
    ∃ a' b' : G, a' * b' * a'⁻¹ * b'⁻¹ = g := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp hconj
  exact ⟨u * a * u⁻¹, u * b * u⁻¹, by rw [← hcomm]; group⟩

private theorem exists_isConj_commutator_of_isConj {G : Type*} [Group G] {r g u v : G}
    (hconj : IsConj r g)
    (hcomm : (u * r * u⁻¹) * (v * r * v⁻¹) * (u * r * u⁻¹)⁻¹ * (v * r * v⁻¹)⁻¹ = r) :
    ∃ a b : G, IsConj a g ∧ IsConj b g ∧ a * b * a⁻¹ * b⁻¹ = g := by
  obtain ⟨w, rfl⟩ := isConj_iff.mp hconj
  refine ⟨w * (u * r * u⁻¹) * w⁻¹, w * (v * r * v⁻¹) * w⁻¹,
    isConj_iff.mpr ⟨w * u⁻¹ * w⁻¹, by group⟩,
    isConj_iff.mpr ⟨w * v⁻¹ * w⁻¹, by group⟩, ?_⟩
  calc (w * (u * r * u⁻¹) * w⁻¹) * (w * (v * r * v⁻¹) * w⁻¹) *
        (w * (u * r * u⁻¹) * w⁻¹)⁻¹ * (w * (v * r * v⁻¹) * w⁻¹)⁻¹
      = w * ((u * r * u⁻¹) * (v * r * v⁻¹) * (u * r * u⁻¹)⁻¹ * (v * r * v⁻¹)⁻¹) * w⁻¹ := by group
    _ = w * r * w⁻¹ := by rw [hcomm]

private theorem rep3_self_conj_commutator :
    let u : GF4.SL2 := ⟨!![0, omega; omegaSq, omega], by decide⟩
    let v : GF4.SL2 := ⟨!![0, omega; omegaSq, 0], by decide⟩
    (u * rep3 * u⁻¹) * (v * rep3 * v⁻¹) * (u * rep3 * u⁻¹)⁻¹ * (v * rep3 * v⁻¹)⁻¹ = rep3 := by
  decide

private theorem sigmaSL2_self_conj_commutator :
    let u : GF4.SL2 := ⟨!![0, 1; 1, 1], by decide⟩
    let v : GF4.SL2 := ⟨!![0, omega; omegaSq, 1], by decide⟩
    (u * sigmaSL2 * u⁻¹) * (v * sigmaSL2 * v⁻¹) *
      (u * sigmaSL2 * u⁻¹)⁻¹ * (v * sigmaSL2 * v⁻¹)⁻¹ = sigmaSL2 := by
  decide

private theorem rep5B_self_conj_commutator :
    let u : GF4.SL2 := ⟨!![0, 1; 1, 1], by decide⟩
    let v : GF4.SL2 := ⟨!![0, omega; omegaSq, 1], by decide⟩
    (u * rep5B * u⁻¹) * (v * rep5B * v⁻¹) *
      (u * rep5B * u⁻¹)⁻¹ * (v * rep5B * v⁻¹)⁻¹ = rep5B := by
  decide

/-! ### Part 1: Element orders and Ore's theorem (`commutatorWidth = 1`) on `SL₂(𝔽₄)` -/

/-- Every element of `SL₂(𝔽₄)` has order in `{1, 2, 3, 5}` (so in particular `SL₂(𝔽₄)` has no
element of order `4`). -/
theorem orderOf_mem_sl2GF4 (g : GF4.SL2) : orderOf g ∈ ({1, 2, 3, 5} : Finset ℕ) := by
  rcases isConj_classRep_sl2GF4 g with rfl | h | h | h | h
  · simp [orderOf_one]
  · simp [← orderOf_eq_of_isConj h, orderOf_involutionT0]
  · simp [← orderOf_eq_of_isConj h, orderOf_rep3]
  · simp [← orderOf_eq_of_isConj h, orderOf_sigmaSL2]
  · simp [← orderOf_eq_of_isConj h, orderOf_rep5B]

/-- **Ore's theorem (`commutatorWidth = 1`) on `SL₂(𝔽₄) ≅ A₅`:** every element of `SL₂(𝔽₄)` is a
single commutator `a * b * a⁻¹ * b⁻¹` (via the five conjugacy classes of `SL₂(𝔽₄)`, establishing
the `A₅` case of Ore's theorem, *Proc. Amer. Math. Soc.* 2 (1951), 307–314). -/
theorem exists_commutator_eq_sl2GF4 (g : GF4.SL2) :
    ∃ a b : GF4.SL2, a * b * a⁻¹ * b⁻¹ = g := by
  rcases isConj_classRep_sl2GF4 g with rfl | h | h | h | h
  · exact ⟨1, 1, by group⟩
  · exact exists_commutator_of_isConj h
      (a := ⟨!![1, omega; 0, 1], by decide⟩) (b := ⟨!![omegaSq, 0; 0, omega], by decide⟩)
      (by decide)
  · exact exists_commutator_of_isConj h rep3_self_conj_commutator
  · exact exists_commutator_of_isConj h sigmaSL2_self_conj_commutator
  · exact exists_commutator_of_isConj h rep5B_self_conj_commutator

/-- Every target `g : GF4.SL2` admits a length-`4` positive-literal (`I.select false = 1`) program
`g`-computing `fun x => x 0 && x 1`. For every non-identity `g ≠ 1` (all `59` nontrivial targets,
including all `15` involutions), `MonoidProgram.Computes.decides` yields a length-`4` program
deciding `AND₂` with accepting set `{g}`; for `g = 1` the statement holds with identity
instructions. Contrast with `not_exists_positive_involution_and2_length_le_five`. -/
theorem exists_sl2GF4_computes_and2_length_four (g : GF4.SL2) :
    ∃ P : MonoidProgram (Fin 2) Bool GF4.SL2,
      P.toList.length = 4 ∧
      (∀ I ∈ P.toList, I.select false = 1) ∧
      P.Computes g (fun x => x 0 && x 1) := by
  obtain ⟨a, b, rfl⟩ := exists_commutator_eq_sl2GF4 g
  let P0 : MonoidProgram (Fin 2) Bool GF4.SL2 := FreeMonoid.of (.cond 0 a 1)
  let P1 : MonoidProgram (Fin 2) Bool GF4.SL2 := FreeMonoid.of (.cond 1 b 1)
  have hP0 : P0.Computes a (fun x => x 0) := fun x => by cases hx : x 0 <;> simp [P0, hx]
  have hP1 : P1.Computes b (fun x => x 1) := fun x => by cases hx : x 1 <;> simp [P1, hx]
  refine ⟨P0 * P1 * P0.inv * P1.inv, ?_, ?_, hP0.and hP1⟩
  · simp [P0, P1]
  · intro I hI
    simp only [P0, P1, FreeMonoid.toList_mul, MonoidProgram.toList_inv, FreeMonoid.toList_of,
      List.map_cons, List.map_nil, List.reverse_singleton, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl | rfl | rfl <;> simp

/-! ### Part 2: Exact self-conjugate commutator dichotomy on `SL₂(𝔽₄)` -/

private theorem commutator_eq_mul_sq_of_sq_eq_one {G : Type*} [Group G] {a b : G}
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    a * b * a⁻¹ * b⁻¹ = (a * b) ^ 2 := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa only [sq] using ha)
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by simpa only [sq] using hb)
  rw [ha', hb', sq, mul_assoc]

/-- In any group, if `a ^ 2 = 1`, `b ^ 2 = 1`, and `orderOf (a * b * a⁻¹ * b⁻¹) = 2`, then
`orderOf (a * b) = 4`. -/
private theorem orderOf_mul_eq_four_of_commutator_orderOf_two {G : Type*} [Group G] {a b : G}
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hcomm : orderOf (a * b * a⁻¹ * b⁻¹) = 2) :
    orderOf (a * b) = 4 := by
  rw [commutator_eq_mul_sq_of_sq_eq_one ha hb] at hcomm
  have hpow4 : (a * b) ^ 4 = 1 := by
    have hsq : ((a * b) ^ 2) ^ 2 = 1 := by
      have h := pow_orderOf_eq_one ((a * b) ^ 2)
      rwa [hcomm] at h
    simpa only [← pow_mul] using hsq
  have hdvd : orderOf (a * b) ∣ 4 := orderOf_dvd_of_pow_eq_one hpow4
  have hpos : 0 < orderOf (a * b) := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle : orderOf (a * b) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hne1 : orderOf (a * b) ≠ 1 := fun h => by
    have h1 : a * b = 1 := orderOf_eq_one_iff.mp h
    rw [h1, one_pow, orderOf_one] at hcomm
    omega
  have hne2 : orderOf (a * b) ≠ 2 := fun h => by
    have h2 : (a * b) ^ 2 = 1 := by rw [← h, pow_orderOf_eq_one]
    rw [h2, orderOf_one] at hcomm
    omega
  have hne3 : orderOf (a * b) ≠ 3 := fun h => by rw [h] at hdvd; omega
  omega

/-- No commutator of two elements squaring to `1` in `SL₂(𝔽₄)` has order `2`, because `SL₂(𝔽₄)`
contains no element of order `4`. -/
theorem orderOf_commutator_ne_two_of_involution_sl2GF4 {a b : GF4.SL2}
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    orderOf (a * b * a⁻¹ * b⁻¹) ≠ 2 := by
  intro hcomm
  have h4 := orderOf_mul_eq_four_of_commutator_orderOf_two ha hb hcomm
  have hmem := orderOf_mem_sl2GF4 (a * b)
  rw [h4] at hmem
  simp at hmem

private theorem exists_isConj_commutator_of_orderOf_eq_three {g : GF4.SL2} (hg : orderOf g = 3) :
    ∃ a b : GF4.SL2, IsConj a g ∧ IsConj b g ∧ a * b * a⁻¹ * b⁻¹ = g := by
  rcases isConj_classRep_sl2GF4 g with rfl | h | h | h | h
  · rw [orderOf_one] at hg; omega
  · rw [← orderOf_eq_of_isConj h, orderOf_involutionT0] at hg; omega
  · exact exists_isConj_commutator_of_isConj h rep3_self_conj_commutator
  · rw [← orderOf_eq_of_isConj h, orderOf_sigmaSL2] at hg; omega
  · rw [← orderOf_eq_of_isConj h, orderOf_rep5B] at hg; omega

private theorem exists_isConj_commutator_of_orderOf_eq_five {g : GF4.SL2} (hg : orderOf g = 5) :
    ∃ a b : GF4.SL2, IsConj a g ∧ IsConj b g ∧ a * b * a⁻¹ * b⁻¹ = g := by
  rcases isConj_classRep_sl2GF4 g with rfl | h | h | h | h
  · rw [orderOf_one] at hg; omega
  · rw [← orderOf_eq_of_isConj h, orderOf_involutionT0] at hg; omega
  · rw [← orderOf_eq_of_isConj h, orderOf_rep3] at hg; omega
  · exact exists_isConj_commutator_of_isConj h sigmaSL2_self_conj_commutator
  · exact exists_isConj_commutator_of_isConj h rep5B_self_conj_commutator

/-- **Self-conjugate commutator dichotomy on `SL₂(𝔽₄)`:** an element `g : GF4.SL2` is a commutator
of two of its own `SL₂(𝔽₄)`-conjugates if and only if `orderOf g ≠ 2` (all `45` elements of orders
`1, 3, 5` succeed; all `15` involutions of order `2` fail). -/
theorem exists_isConj_commutator_iff_sl2GF4 (g : GF4.SL2) :
    (∃ a b : GF4.SL2, IsConj a g ∧ IsConj b g ∧ a * b * a⁻¹ * b⁻¹ = g) ↔ orderOf g ≠ 2 := by
  constructor
  · rintro ⟨a, b, ha, hb, hcomm⟩ hg
    have ha2 : a ^ 2 = 1 := by
      have h := pow_orderOf_eq_one a
      rwa [(orderOf_eq_of_isConj ha).trans hg] at h
    have hb2 : b ^ 2 = 1 := by
      have h := pow_orderOf_eq_one b
      rwa [(orderOf_eq_of_isConj hb).trans hg] at h
    exact orderOf_commutator_ne_two_of_involution_sl2GF4 ha2 hb2 (by rwa [hcomm])
  · intro hg
    have hmem := orderOf_mem_sl2GF4 g
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2 | h3 | h5
    · rw [orderOf_eq_one_iff.mp h1]
      exact ⟨1, 1, IsConj.refl 1, IsConj.refl 1, by group⟩
    · exact absurd h2 hg
    · exact exists_isConj_commutator_of_orderOf_eq_three h3
    · exact exists_isConj_commutator_of_orderOf_eq_five h5

/-! ### Part 3: Length-`4^d` Barrington compilation and involution `AND₂` gadget obstruction -/

/-- **Barrington length-`4 ^ d` compilation for all order-`3` and order-`5` targets in `SL₂(𝔽₄)`:**
for every `n ≠ 0`, every Boolean function `f : BooleanFunction n`, and every `g : GF4.SL2` with
`orderOf g = 3 ∨ orderOf g = 5` (all `44` elements of `3A ∪ 5A ∪ 5B`), there exists a program
`P : MonoidProgram (Fin n) Bool GF4.SL2` of length at most `4 ^ formulaDepth f` (where
`formulaDepth f` is De Morgan formula depth with negations and constants free, `binaryCost`) that
`g`-computes `f` (after [Barrington1989]). -/
theorem exists_sl2GF4_program_of_formulaDepth_of_orderOf_three_or_five {n : ℕ} [NeZero n]
    (f : BooleanFunction n) {g : GF4.SL2} (hg : orderOf g = 3 ∨ orderOf g = 5) :
    ∃ P : MonoidProgram (Fin n) Bool GF4.SL2,
      P.toList.length ≤ 4 ^ formulaDepth f ∧ P.Computes g f := by
  obtain ⟨F, hF, hd⟩ := exists_computes_depthWith_eq_formulaDepth f
  obtain ⟨P, hlen, hP⟩ := F.exists_monoidProgram_computes_of_forall_commutator
    (C := {x : GF4.SL2 | orderOf x = 3 ∨ orderOf x = 5})
    (fun x hx => by simpa only [Set.mem_ofPred_eq, orderOf_inv] using hx)
    (fun x hx => by
      rcases hx with h3 | h5
      · obtain ⟨a, b, ha, hb, hcomm⟩ := exists_isConj_commutator_of_orderOf_eq_three h3
        exact ⟨a, Or.inl ((orderOf_eq_of_isConj ha).trans h3),
          b, Or.inl ((orderOf_eq_of_isConj hb).trans h3),
          by simpa only [commutatorElement_def] using hcomm⟩
      · obtain ⟨a, b, ha, hb, hcomm⟩ := exists_isConj_commutator_of_orderOf_eq_five h5
        exact ⟨a, Or.inr ((orderOf_eq_of_isConj ha).trans h5),
          b, Or.inr ((orderOf_eq_of_isConj hb).trans h5),
          by simpa only [commutatorElement_def] using hcomm⟩)
    hg
  exact ⟨P, hd ▸ hlen, fun x => (hP x).trans (by rw [hF x])⟩

private theorem split_first_filter {α : Type*} (p : α → Bool) :
    ∀ l : List α, 0 < (l.filter p).length →
      ∃ l₁ a l₂, l = l₁ ++ a :: l₂ ∧ p a = true ∧ (∀ x ∈ l₁, p x = false) ∧
        (l₂.filter p).length + 1 = (l.filter p).length
  | [], h => by simp at h
  | x :: xs, h => by
    cases hx : p x
    · simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨l₁, a, l₂, rfl, ha, hl₁, hlen⟩ := split_first_filter p xs h
      exact ⟨x :: l₁, a, l₂, rfl, ha,
        fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ hx) (hl₁ y), hlen⟩
    · simp only [List.filter_cons, hx, ↓reduceIte, List.length_cons] at h ⊢
      exact ⟨[], x, xs, rfl, hx, by simp, rfl⟩

private theorem prod_select_true_sq_eq_one_of_length_le_one :
    ∀ l : List (Instruction (Fin 2) Bool GF4.SL2), l.length ≤ 1 →
      (∀ I ∈ l, (I.select true) ^ 2 = 1) → (l.map (·.select true)).prod ^ 2 = 1
  | [], _, _ => by simp
  | [I], _, hI => by simpa using hI I List.mem_cons_self
  | _ :: _ :: _, hlen, _ => by simp at hlen

private theorem prod_eval_eq_one_of_var_eq_zero {l : List (Instruction (Fin 2) Bool GF4.SL2)}
    (hvar : ∀ I ∈ l, I.var = 0) (hfalse : ∀ I ∈ l, I.select false = 1)
    {x : Fin 2 → Bool} (hx0 : x 0 = false) :
    (l.map (·.eval x)).prod = 1 :=
  List.prod_eq_one fun m hm => by
    obtain ⟨I, hI, rfl⟩ := List.mem_map.mp hm
    simp only [Instruction.eval, hvar I hI, hx0, hfalse I hI]

private theorem prod_eval_eq_select_true_of_var_eq_zero
    {l : List (Instruction (Fin 2) Bool GF4.SL2)}
    (hvar : ∀ I ∈ l, I.var = 0) {x : Fin 2 → Bool} (hx0 : x 0 = true) :
    (l.map (·.eval x)).prod = (l.map (·.select true)).prod := by
  congr 1
  refine List.map_congr_left fun I hI => ?_
  simp only [Instruction.eval, hvar I hI, hx0]

private theorem orderOf_ne_two_of_two_v_split {g A B C v₁ v₂ : GF4.SL2}
    (hv1 : v₁ ^ 2 = 1) (hv12 : v₁ * v₂ = 1) (hABC : A * B * C = 1)
    (hB_or_CA : B ^ 2 = 1 ∨ (C * A) ^ 2 = 1) (hg : A * v₁ * B * v₂ * C = g) :
    orderOf g ≠ 2 := by
  have hB : B ^ 2 = 1 := hB_or_CA.elim id fun hCA => by
    have hinv : B = (C * A)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      calc (C * A) * B = C * (A * B) := mul_assoc _ _ _
        _ = C * C⁻¹ := by rw [eq_inv_of_mul_eq_one_left hABC]
        _ = 1 := mul_inv_cancel C
    rw [hinv, inv_pow, hCA, inv_one]
  have hv2 : v₂ = v₁⁻¹ := eq_inv_of_mul_eq_one_right hv12
  have hC : C = B⁻¹ * A⁻¹ := by
    have := eq_inv_of_mul_eq_one_right hABC
    rwa [mul_inv_rev] at this
  have hconj : IsConj (v₁ * B * v₁⁻¹ * B⁻¹) g := by
    refine isConj_iff.mpr ⟨A, ?_⟩
    rw [← hg, hv2, hC]
    group
  intro hord
  exact orderOf_commutator_ne_two_of_involution_sl2GF4 hv1 hB
    ((orderOf_eq_of_isConj hconj).trans hord)

private theorem var_eq_zero_of_not_one {s : List (Instruction (Fin 2) Bool GF4.SL2)}
    (hs : ∀ I ∈ s, decide (I.var = 1) = false) : ∀ I ∈ s, I.var = 0 := fun I hI => by
  have hne : I.var ≠ 1 := by simpa using hs I hI
  generalize I.var = v at hne ⊢
  fin_cases v
  · rfl
  · exact absurd rfl hne

private theorem var_eq_zero_of_filter_empty {s : List (Instruction (Fin 2) Bool GF4.SL2)}
    (hs : (s.filter fun I => decide (I.var = 1)).length = 0) : ∀ I ∈ s, I.var = 0 :=
  var_eq_zero_of_not_one fun I hI => by
    by_contra h
    have hpos := List.length_pos_of_mem
      ((List.mem_filter (p := fun I : Instruction (Fin 2) Bool GF4.SL2 =>
        decide (I.var = 1))).mpr ⟨hI, Bool.eq_true_of_not_eq_false h⟩)
    omega

private theorem not_exists_positive_involution_and2_of_count_one_le_two {g : GF4.SL2}
    (hg : orderOf g = 2) (l : List (Instruction (Fin 2) Bool GF4.SL2))
    (hlen : l.length ≤ 5) (hc1 : (l.filter fun I => decide (I.var = 1)).length ≤ 2)
    (hpos : ∀ I ∈ l, I.select false = 1 ∧ (I.select true) ^ 2 = 1)
    (heval : ∀ x : Fin 2 → Bool, (l.map (·.eval x)).prod = if x 0 && x 1 then g else 1) :
    False := by
  have hg_ne : g ≠ 1 := fun h => by rw [h, orderOf_one] at hg; omega
  let p : Instruction (Fin 2) Bool GF4.SL2 → Bool := fun I => decide (I.var = 1)
  change (l.filter p).length ≤ 2 at hc1
  let x10 : Fin 2 → Bool := fun i => decide (i = 0)
  let x01 : Fin 2 → Bool := fun i => decide (i = 1)
  let x11 : Fin 2 → Bool := fun _ => true
  have hx10_1 : x10 1 = false := rfl
  have hx01_1 : x01 1 = true := rfl
  have h10 : (l.map (·.eval x10)).prod = 1 := by simpa [x10] using heval x10
  have h01 : (l.map (·.eval x01)).prod = 1 := by simpa [x01] using heval x01
  have h11 : (l.map (·.eval x11)).prod = g := by simpa [x11] using heval x11
  by_cases h0 : (l.filter p).length = 0
  · rw [prod_eval_eq_select_true_of_var_eq_zero (var_eq_zero_of_filter_empty h0) rfl] at h10 h11
    exact hg_ne (h11.symm.trans h10)
  · obtain ⟨l₁, J₁, rest, rfl, hJ₁, hl₁, hrest_cnt⟩ :=
      split_first_filter p l (Nat.pos_of_ne_zero h0)
    have hJ₁v : J₁.var = 1 := by simpa [p] using hJ₁
    have hl₁0 := var_eq_zero_of_not_one hl₁
    have hpos_of {I} (hI : I ∈ l₁ ++ J₁ :: rest) := hpos I hI
    have hJ₁f : J₁.select false = 1 := (hpos_of (by simp)).1
    have hl₁f : ∀ I ∈ l₁, I.select false = 1 := fun I hI => (hpos_of (by simp [hI])).1
    by_cases hr0 : (rest.filter p).length = 0
    · have hrest0 := var_eq_zero_of_filter_empty hr0
      have hrestf : ∀ I ∈ rest, I.select false = 1 := fun I hI => (hpos_of (by simp [hI])).1
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons] at h01 h10 h11
      rw [prod_eval_eq_one_of_var_eq_zero hl₁0 hl₁f rfl,
        prod_eval_eq_one_of_var_eq_zero hrest0 hrestf rfl] at h01
      have hv1 : J₁.select true = 1 := by
        simpa only [Instruction.eval, hJ₁v, hx01_1, one_mul, mul_one] using h01
      rw [prod_eval_eq_select_true_of_var_eq_zero hl₁0 rfl,
        prod_eval_eq_select_true_of_var_eq_zero hrest0 rfl] at h10 h11
      simp only [Instruction.eval, hJ₁v, hx10_1, x11, hJ₁f, hv1, one_mul] at h10 h11
      exact hg_ne (h11.symm.trans h10)
    · obtain ⟨l₂, J₂, l₃, rfl, hJ₂, hl₂, hl₃_cnt⟩ :=
        split_first_filter p rest (Nat.pos_of_ne_zero hr0)
      have hJ₂v : J₂.var = 1 := by simpa [p] using hJ₂
      have hl₂0 := var_eq_zero_of_not_one hl₂
      have hl₃0 := var_eq_zero_of_filter_empty (s := l₃) (by change (l₃.filter p).length = 0; omega)
      have hJ₂f : J₂.select false = 1 := (hpos_of (by simp)).1
      have hl₂f : ∀ I ∈ l₂, I.select false = 1 := fun I hI => (hpos_of (by simp [hI])).1
      have hl₃f : ∀ I ∈ l₃, I.select false = 1 := fun I hI => (hpos_of (by simp [hI])).1
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons] at h01 h10 h11
      rw [prod_eval_eq_one_of_var_eq_zero hl₁0 hl₁f rfl,
        prod_eval_eq_one_of_var_eq_zero hl₂0 hl₂f rfl,
        prod_eval_eq_one_of_var_eq_zero hl₃0 hl₃f rfl] at h01
      rw [prod_eval_eq_select_true_of_var_eq_zero hl₁0 rfl,
        prod_eval_eq_select_true_of_var_eq_zero hl₂0 rfl,
        prod_eval_eq_select_true_of_var_eq_zero hl₃0 rfl] at h10 h11
      have hv12 : J₁.select true * J₂.select true = 1 := by
        simpa only [Instruction.eval, hJ₁v, hJ₂v, hx01_1, one_mul, mul_one] using h01
      have hABC : (l₁.map (·.select true)).prod * (l₂.map (·.select true)).prod *
          (l₃.map (·.select true)).prod = 1 := by
        simpa only [Instruction.eval, hJ₁v, hJ₂v, hx10_1, hJ₁f, hJ₂f, one_mul, mul_assoc] using h10
      have hg_eq : (l₁.map (·.select true)).prod * J₁.select true *
          (l₂.map (·.select true)).prod * J₂.select true * (l₃.map (·.select true)).prod = g := by
        simpa only [Instruction.eval, x11, mul_assoc] using h11
      have hlen_sum : l₁.length + l₂.length + l₃.length ≤ 3 := by
        simp only [List.length_append, List.length_cons] at hlen
        omega
      have hB_or_CA : ((l₂.map (·.select true)).prod) ^ 2 = 1 ∨
          ((l₃.map (·.select true)).prod * (l₁.map (·.select true)).prod) ^ 2 = 1 := by
        by_cases hl2_le : l₂.length ≤ 1
        · exact Or.inl <| prod_select_true_sq_eq_one_of_length_le_one l₂ hl2_le
            fun I hI => (hpos_of (by simp [hI])).2
        · rw [← List.prod_append, ← List.map_append]
          refine Or.inr <| prod_select_true_sq_eq_one_of_length_le_one (l₃ ++ l₁)
            (by rw [List.length_append]; omega) fun I hI => ?_
          rcases List.mem_append.mp hI with h3 | h1
          · exact (hpos_of (by simp [h3])).2
          · exact (hpos_of (by simp [h1])).2
      exact orderOf_ne_two_of_two_v_split (hpos_of (by simp)).2 hv12 hABC hB_or_CA hg_eq hg

/-- **Exact length-`6` sharpness for positive-literal involution `AND₂` gadgets over `SL₂(𝔽₄)`:**
for any involution `g : GF4.SL2` (`orderOf g = 2`), no `MonoidProgram (Fin 2) Bool GF4.SL2` of
length `≤ 5` whose instructions satisfy `I.select false = 1 ∧ (I.select true) ^ 2 = 1` can
`g`-compute `fun x => x 0 && x 1`. Together with `GF4.exists_involutionT0_and_gadget`, this shows
that length `6` is the exact minimum for single-element `g`-computing positive-literal involution
`AND₂` programs over `SL₂(𝔽₄)` (dropping `(I.select true) ^ 2 = 1` gives length `4` via
`exists_sl2GF4_computes_and2_length_four`, dropping `I.select false = 1` achieves length `4` even
with strict involutions on both branches, and relaxing `Computes g` to singleton `Decides {g}`
achieves read-once length `2` in Sylow-2 `V₄`). -/
theorem not_exists_positive_involution_and2_length_le_five {g : GF4.SL2} (hg : orderOf g = 2) :
    ¬ ∃ P : MonoidProgram (Fin 2) Bool GF4.SL2,
      P.toList.length ≤ 5 ∧
      (∀ I ∈ P.toList, I.select false = 1 ∧ (I.select true) ^ 2 = 1) ∧
      P.Computes g (fun x => x 0 && x 1) := by
  rintro ⟨P, hlen, hpos, hP⟩
  have hsum : ∀ s : List (Instruction (Fin 2) Bool GF4.SL2),
      (s.filter fun I => decide (I.var = 0)).length +
        (s.filter fun I => decide (I.var = 1)).length = s.length := by
    intro s
    induction s with
    | nil => rfl
    | cons I rest ih =>
      simp only [List.filter_cons, List.length_cons]
      generalize I.var = v
      fin_cases v <;> simp <;> omega
  have hPsum := hsum P.toList
  by_cases hc1 : (P.toList.filter fun I => decide (I.var = 1)).length ≤ 2
  · exact not_exists_positive_involution_and2_of_count_one_le_two hg P.toList hlen hc1 hpos
      fun x => by rw [← MonoidProgram.eval_eq_prod]; exact hP x
  · let sw : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0
    let Q := P.rename sw
    have hQlen : Q.toList.length ≤ 5 := by simpa [Q] using hlen
    have hQc1 : (Q.toList.filter fun I => decide (I.var = 1)).length ≤ 2 := by
      have hfilt : (Q.toList.filter fun I => decide (I.var = 1)).length =
          (P.toList.filter fun I => decide (I.var = 0)).length := by
        simp only [Q, MonoidProgram.rename, FreeMonoid.toList_map, List.filter_map, List.length_map]
        congr 1
        refine List.filter_congr fun I _ => ?_
        simp only [Function.comp_apply, Instruction.rename_var, sw]
        generalize I.var = v
        fin_cases v <;> decide
      omega
    have hQpos : ∀ I ∈ Q.toList, I.select false = 1 ∧ (I.select true) ^ 2 = 1 := by
      intro I hI
      simp only [Q, MonoidProgram.rename, FreeMonoid.toList_map, List.mem_map] at hI
      obtain ⟨J, hJ, rfl⟩ := hI
      exact hpos J hJ
    have hQeval : ∀ x : Fin 2 → Bool,
        (Q.toList.map (·.eval x)).prod = if x 0 && x 1 then g else 1 := fun x => by
      rw [← MonoidProgram.eval_eq_prod, MonoidProgram.eval_rename, hP (x ∘ sw)]
      simp [sw, Bool.and_comm]
    exact not_exists_positive_involution_and2_of_count_one_le_two hg Q.toList hQlen hQc1 hQpos
      hQeval

end Cslib.Circuits.Boolean.SL2F4
