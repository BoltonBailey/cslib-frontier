/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.SL2F4Gowers
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diaconis–Shahshahani Random-Walk Mixing and Product-Set Expansion on `SL₂(𝔽₄)`

This module builds on `CslibFrontier.Foundations.GroupTheory.SL2F4Gowers` (which re-exports
`Cslib.convPow` and its basic properties from
`CslibFrontier.Foundations.RepresentationTheory.GroupL2Convolution`) to establish:

1. **Generic `L¹`/`L²` distance bound and the Diaconis–Shahshahani `L²` identity:**
   * `Cslib.l1_sub_uniform_sq_le`: generic Cauchy–Schwarz bound relating `L¹` (equal to twice total
     variation when `p` is a probability distribution on a nonempty finite type) and `L²` distances
     to the uniform distribution,
   * `Cslib.GF4.diaconisShahshahani_sl2GF4`: exact non-Abelian Plancherel `L²` equality specialized
     to the four nontrivial orthogonal real irreducible representations `{ρ₃, ρ₃', ρ₄, ρ₅}` of
     `SL₂(𝔽₄)` (assuming only `∑ x, μ x = 1`, without requiring `0 ≤ μ`), paired with
     `Cslib.l1_sub_uniform_sq_le` to recover the upper-bound lemma of P. Diaconis and
     M. Shahshahani, *Generating a random permutation with random transpositions*, *Z. Wahrsch.
     Verw. Gebiete* **57** (1981), 159–179, Lemma 1
     (`4 ‖Q^{*k} - U‖_TV² ≤ ∑_{ρ ≠ 1} d_ρ Tr(Q̂(ρ)^k (Q̂(ρ)^k)*)`).
2. **Exact diagonalization and rapid mixing of order-class Cayley walks on `SL₂(𝔽₄)`:**
   * `Cslib.GF4.class2A` (`# = 15`, involutions), `Cslib.GF4.class3A` (`# = 20`, 3-cycles), and
     `Cslib.GF4.class5` (`# = 24`, union `5A ∪ 5B` of all order-5 elements).
   * Using the exact diagonal trace-projection defect
     `d * ‖M‖_F² = (tr M)² + d * ‖M - (tr M / d) • 1‖_F²` inside `parseval_sl2GF4`, all four
     matrix Fourier coefficients of `uniformFinsetDist C` are proved scalar simultaneously with
     purely rational eigenvalues:
     - `class2A`: `(-1/3, -1/3, 0, 1/5)`,
     - `class3A`: `(0, 0, 1/4, -1/5)`,
     - `class5`: `(1/6, 1/6, -1/4, 0)` (since `χ₃(5A) + χ₃(5B) = 1`).
   * Exact closed-form `L²` mixing formulas for all `1 ≤ t` (`l2DistSq_convPow_class2A`,
     `l2DistSq_convPow_class3A`, `l2DistSq_convPow_class5`) and rapid-mixing `L¹ < 1/2`
     (total variation `< 1/4`) bounds at `t = 2` for `class3A` and `class5`, and at `t = 3` for
     `class2A`. For `class2A`, `t = 3` is tight only for the `L²` Cauchy–Schwarz threshold
     `60 * L² < 1/4` (at `t = 2`, `60 * L² = 59/225 > 1/4`), not for the true `L¹ < 1/2` /
     `TV < 1/4` mixing time (which is already achieved at `t = 2`, with `L¹ = 11/30 < 1/2` and
     `TV = 11/60 < 1/4`, not proved here).
3. **Quantitative product-set expansion from centered Gowers mixing:**
   * `Cslib.GF4.mul_card_expansion_sl2GF4`: applying `card_mul_le_of_disjoint_mul_sl2GF4` to
     `C = (A * B)ᶜ` gives `180 * #A * #B ≤ #(A * B) * (3 * #A * #B + (60 - #A) * (60 - #B))`,
   * Tight integer consequences of `mul_card_expansion_sl2GF4` (not the exact minimum product-set
     cardinalities over subsets of `SL₂(𝔽₄) ≅ A₅`):
     `Cslib.GF4.twentySix_le_card_mul_of_twenty_le_sl2GF4` (`#A, #B ≥ 20 ⇒ #(A * B) ≥ 26`,
     `⌈72000 / 2800⌉ = ⌈180 / 7⌉ = 26`) and `Cslib.GF4.fortyFive_le_card_mul_of_thirty_le_sl2GF4`
     (`#A, #B ≥ 30 ⇒ #(A * B) ≥ 45`, `162000 / 3600 = 45`; the true minimum for `#A, #B ≥ 30` in
     `A₅` is strictly larger, `50`, not proved here).

## Main definitions

* `Cslib.uniformFinsetDist`: uniform weight `1 / #C` on a finite set `C`, zero outside (with
  `uniformFinsetDist ∅ = 0` and interface lemmas `Cslib.sum_uniformFinsetDist` and
  `Cslib.uniformFinsetDist_nonneg`).
* `Cslib.GF4.class2A`, `Cslib.GF4.class3A`, `Cslib.GF4.class5`: the order-`2` (`15`), order-`3`
  (`20`), and order-`5` (`24`) subsets of `SL₂(𝔽₄)`.
  (`Cslib.convPow` and its interface lemmas are defined in
  `CslibFrontier.Foundations.RepresentationTheory.GroupL2Convolution` and re-exported here.)

## Main results

* `Cslib.l1_sub_uniform_sq_le`: generic `L¹`/`L²` Cauchy–Schwarz mixing inequality.
* `Cslib.GF4.diaconisShahshahani_sl2GF4`: exact Diaconis–Shahshahani Plancherel `L²` mixing
  identity on `SL₂(𝔽₄)`.
* `Cslib.GF4.card_class2A`, `Cslib.GF4.card_class3A`, `Cslib.GF4.card_class5`: exact order-class
  cardinalities `15`, `20`, and `24` (`1 + 15 + 20 + 24 = 60`).
* `Cslib.GF4.fourierMat_uniformFinsetDist_class2A`,
  `Cslib.GF4.fourierMat_uniformFinsetDist_class3A`,
  `Cslib.GF4.fourierMat_uniformFinsetDist_class5`: exact rational scalar Fourier diagonalization of
  the three order-class Cayley walks.
* `Cslib.GF4.l2DistSq_convPow_class2A`, `Cslib.GF4.l2DistSq_convPow_class3A`,
  `Cslib.GF4.l2DistSq_convPow_class5`: exact exponential `L²` mixing formulas for `1 ≤ t`.
* `Cslib.GF4.l1Dist_convPow_class2A_three_lt_half`,
  `Cslib.GF4.l1Dist_convPow_class3A_two_lt_half`,
  `Cslib.GF4.l1Dist_convPow_class5_two_lt_half`: rapid-mixing `L¹ < 1/2` (total variation `< 1/4`)
  bounds in `3`, `2`, and `2` steps respectively.
* `Cslib.GF4.mul_card_expansion_sl2GF4`,
  `Cslib.GF4.twentySix_le_card_mul_of_twenty_le_sl2GF4`,
  `Cslib.GF4.fortyFive_le_card_mul_of_thirty_le_sl2GF4`: quantitative product-set expansion on
  `SL₂(𝔽₄)`.
-/

public section

namespace Cslib

open Matrix Finset
open scoped Pointwise

/-! ### Section 1: Generic `L¹`/`L²` distance bound and uniform distributions -/

/-- Cauchy–Schwarz bound relating `L¹` and `L²` distances to the uniform weight `1 / |G|` on any
finite type `G` (including empty `G`, where both sides are `0`). When `G` is nonempty and `p` is a
probability distribution (`0 ≤ p`, `∑ x, p x = 1`), the left-hand sum equals twice the total
variation distance `2 * ‖p - U‖_TV`. -/
theorem l1_sub_uniform_sq_le {G : Type*} [Fintype G] (p : G → ℝ) :
    (∑ x : G, |p x - (1 : ℝ) / Fintype.card G|) ^ 2 ≤
      (Fintype.card G : ℝ) * ∑ x : G, (p x - (1 : ℝ) / Fintype.card G) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G)
    (fun _ => (1 : ℝ)) (fun x => |p x - (1 : ℝ) / Fintype.card G|)
  simpa only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] using h

/-- Uniform real weight `1 / C.card` supported on a finite set `C`, and `0` outside `C`
(in particular, `uniformFinsetDist ∅ = 0`). -/
@[expose] noncomputable def uniformFinsetDist {α : Type*} [DecidableEq α]
    (C : Finset α) (x : α) : ℝ :=
  if x ∈ C then (1 : ℝ) / C.card else 0

/-- Every nonempty finite set's uniform distribution sums to `1`. -/
theorem sum_uniformFinsetDist {α : Type*} [Fintype α] [DecidableEq α]
    {C : Finset α} (hC : C.Nonempty) :
    ∑ x : α, uniformFinsetDist C x = 1 := by
  have hne : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  simp only [uniformFinsetDist, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]
  field_simp

/-- `uniformFinsetDist C` is pointwise nonnegative. -/
theorem uniformFinsetDist_nonneg {α : Type*} [DecidableEq α] (C : Finset α) (x : α) :
    0 ≤ uniformFinsetDist C x := by
  dsimp only [uniformFinsetDist]
  split_ifs <;> positivity

namespace GF4

/-- **Diaconis–Shahshahani Plancherel `L²` mixing identity on `SL₂(𝔽₄)`:** for any real function
`μ : GF4.SL2 → ℝ` with total mass `∑ x, μ x = 1` (without requiring `0 ≤ μ`) and any step count
`t : ℕ`, the normalized `L²` distance of `convPow μ t` to the uniform distribution decomposes over
the four nontrivial orthogonal real irreducible representations `{ρ₃, ρ₃', ρ₄, ρ₅}`. Combined with
`Cslib.l1_sub_uniform_sq_le`, this specializes the upper-bound lemma of P. Diaconis and
M. Shahshahani, *Generating a random permutation with random transpositions*, *Z. Wahrsch. Verw.
Gebiete* **57** (1981), 159–179, Lemma 1
(`4 ‖Q^{*k} - U‖_TV² ≤ ∑_{ρ ≠ 1} d_ρ Tr(Q̂(ρ)^k (Q̂(ρ)^k)*)`) to `SL₂(𝔽₄)` as an exact `L²`
equality. -/
theorem diaconisShahshahani_sl2GF4 {μ : GF4.SL2 → ℝ} (hμ : ∑ x : GF4.SL2, μ x = 1) (t : ℕ) :
    60 * ∑ x : GF4.SL2, (convPow μ t x - 1 / 60) ^ 2 =
      3 * frobNormSq
        (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) μ ^ t) +
      3 * frobNormSq
        (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) μ ^ t) +
      4 * frobNormSq (fourierMat stdPermRep4OrthSL2 μ ^ t) +
      5 * frobNormSq (fourierMat symTracelessRep5OrthSL2 μ ^ t) := by
  have hp_sum : ∑ x : GF4.SL2, convPow μ t x = 1 := by
    rw [sum_convPow, hμ, one_pow]
  have hexp :
      60 * ∑ x : GF4.SL2, (convPow μ t x - 1 / 60) ^ 2 =
        60 * (∑ x : GF4.SL2, convPow μ t x ^ 2) - 1 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, card_SL2, hp_sum, nsmul_eq_mul]
    norm_num
    ring
  have hpar := parseval_sl2GF4 (convPow μ t)
  rw [hp_sum, fourierMat_convPow, fourierMat_convPow, fourierMat_convPow, fourierMat_convPow]
    at hpar
  linarith

/-! ### Section 2: Order classes of `SL₂(𝔽₄)` and exact scalar Fourier diagonalization -/

open Classical in
/-- The set of all order-`2` elements (involutions) of `SL₂(𝔽₄)` (forming conjugacy class `2A`;
conjugacy transitivity is not proved here). -/
@[expose] noncomputable def class2A : Finset GF4.SL2 :=
  Finset.univ.filter fun g : GF4.SL2 => orderOf g = 2

open Classical in
/-- The set of all order-`3` elements of `SL₂(𝔽₄)` (forming conjugacy class `3A`; conjugacy
transitivity is not proved here). -/
@[expose] noncomputable def class3A : Finset GF4.SL2 :=
  Finset.univ.filter fun g : GF4.SL2 => orderOf g = 3

open Classical in
/-- The union `5A ∪ 5B` of all order-`5` elements of `SL₂(𝔽₄)`. -/
@[expose] noncomputable def class5 : Finset GF4.SL2 :=
  Finset.univ.filter fun g : GF4.SL2 => orderOf g = 5

/-- Equivalence between `SL₂(𝔽₄)` and determinant-1 quadruples over `GF4`. -/
private def sl2EquivQuad :
    GF4.SL2 ≃ { q : GF4 × GF4 × GF4 × GF4 //
      match q with | (a, b, c, d) => a * d - b * c = 1 } where
  toFun M := ⟨(M.val 0 0, M.val 0 1, M.val 1 0, M.val 1 1), by
    simpa only [Matrix.det_fin_two] using M.property⟩
  invFun := fun ⟨(a, b, c, d), h⟩ => ⟨!![a, b; c, d], by
    simpa only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] using h⟩
  left_inv M := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  right_inv := fun ⟨(_, _, _, _), _⟩ => Subtype.ext rfl

private theorem orderOf_sl2_by_trace (g : GF4.SL2) :
    (orderOf g = 2 ↔ g ≠ 1 ∧ g.val 0 0 + g.val 1 1 = 0) ∧
    (orderOf g = 3 ↔ g.val 0 0 + g.val 1 1 = 1) ∧
    (orderOf g = 5 ↔ g.val 0 0 + g.val 1 1 = omega ∨ g.val 0 0 + g.val 1 1 = omegaSq) := by
  have hpow_props : ∀ a b c d : GF4, a * d - b * c = 1 →
      let M : Matrix (Fin 2) (Fin 2) GF4 := !![a, b; c, d]
      (a + d = 0 → M ^ 2 = 1) ∧ (a + d = 1 → M ^ 3 = 1) ∧
      ((a + d = omega ∨ a + d = omegaSq) → M ^ 5 = 1) := by
    decide
  have hM : g.val = !![g.val 0 0, g.val 0 1; g.val 1 0, g.val 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨h0, h1, h5⟩ := hpow_props (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1)
    (by simpa only [Matrix.det_fin_two] using g.property)
  have hprime : ∀ {p : ℕ}, Nat.Prime p → g ≠ 1 →
      !![g.val 0 0, g.val 0 1; g.val 1 0, g.val 1 1] ^ p = 1 → orderOf g = p := by
    intro p hp hne hpow
    have : Fact p.Prime := ⟨hp⟩
    refine orderOf_eq_prime (Subtype.ext ?_) hne
    rwa [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one, hM]
  have hval : orderOf g = if g = 1 then 1 else match g.val 0 0 + g.val 1 1 with
      | zero => 2 | one => 3 | omega => 5 | omegaSq => 5 := by
    by_cases hg1 : g = 1
    · simp [hg1]
    · simp only [hg1, ↓reduceIte]
      cases ht : g.val 0 0 + g.val 1 1
      · exact hprime (by decide) hg1 (h0 ht)
      · exact hprime (by decide) hg1 (h1 ht)
      · exact hprime (by decide) hg1 (h5 (Or.inl ht))
      · exact hprime (by decide) hg1 (h5 (Or.inr ht))
  rw [hval]
  by_cases hg1 : g = 1
  · subst hg1
    have ht1 : (1 : GF4.SL2).val 0 0 + (1 : GF4.SL2).val 1 1 = 0 := rfl
    simp only [ht1, ↓reduceIte]
    decide
  · simp only [hg1, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    generalize g.val 0 0 + g.val 1 1 = t
    cases t <;> decide

private theorem card_filter_sl2_via_quad
    (P : GF4 → GF4 → GF4 → GF4 → Prop) [DecidablePred fun q : GF4 × GF4 × GF4 × GF4 =>
      match q with | (a, b, c, d) => P a b c d]
    (Q : GF4.SL2 → Prop) [DecidablePred Q]
    (hPQ : ∀ g : GF4.SL2, Q g ↔ P (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1)) :
    (Finset.univ.filter Q).card =
      (Finset.univ.filter fun q : { q : GF4 × GF4 × GF4 × GF4 //
        match q with | (a, b, c, d) => a * d - b * c = 1 } =>
        match q.val with | (a, b, c, d) => P a b c d).card :=
  Finset.card_bij (fun g _ => sl2EquivQuad g)
    (fun g hg => mem_filter.mpr ⟨mem_univ _, (hPQ g).mp (mem_filter.mp hg).2⟩)
    (fun _ _ _ _ h => sl2EquivQuad.injective h)
    (fun ⟨⟨a, b, c, d⟩, hd⟩ hq =>
      ⟨sl2EquivQuad.symm ⟨(a, b, c, d), hd⟩,
        mem_filter.mpr ⟨mem_univ _, (hPQ _).mpr (mem_filter.mp hq).2⟩, rfl⟩)

/-- `SL₂(𝔽₄)` has exactly `15` elements of order `2`. -/
theorem card_class2A : class2A.card = 15 := by
  classical
  rw [class2A, card_filter_sl2_via_quad
    (fun a b c d => ¬ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∧ a + d = 0)
    (fun g => orderOf g = 2)
    (fun g => by
      rw [(orderOf_sl2_by_trace g).1]
      have h1 : g = 1 ↔ g.val 0 0 = 1 ∧ g.val 0 1 = 0 ∧ g.val 1 0 = 0 ∧ g.val 1 1 = 1 := by
        rw [← sl2EquivQuad.injective.eq_iff, Subtype.ext_iff]
        change (g.val 0 0, g.val 0 1, g.val 1 0, g.val 1 1) = (1, 0, 0, 1) ↔ _
        simp only [Prod.mk.injEq]
      exact and_congr (not_congr h1) Iff.rfl)]
  decide

/-- `SL₂(𝔽₄)` has exactly `20` elements of order `3`. -/
theorem card_class3A : class3A.card = 20 := by
  classical
  rw [class3A, card_filter_sl2_via_quad
    (fun a _ _ d => a + d = 1)
    (fun g => orderOf g = 3)
    (fun g => (orderOf_sl2_by_trace g).2.1)]
  decide

/-- `SL₂(𝔽₄)` has exactly `24` elements of order `5` (across `5A ∪ 5B`). -/
theorem card_class5 : class5.card = 24 := by
  classical
  rw [class5, card_filter_sl2_via_quad
    (fun a _ _ d => a + d = omega ∨ a + d = omegaSq)
    (fun g => orderOf g = 5)
    (fun g => (orderOf_sl2_by_trace g).2.2)]
  decide

private theorem sum_sl2_eq_order_classes (f : GF4.SL2 → ℝ) :
    (∑ g : GF4.SL2, f g) =
      f 1 + (∑ g ∈ class2A, f g) + (∑ g ∈ class3A, f g) + ∑ g ∈ class5, f g := by
  have hmaps : ∀ g ∈ (Finset.univ : Finset GF4.SL2), orderOf g ∈ ({1, 2, 3, 5} : Finset ℕ) := by
    intro g _
    obtain ⟨h2, h3, h5⟩ := orderOf_sl2_by_trace g
    by_cases hg1 : g = 1
    · simp [hg1]
    · cases ht : g.val 0 0 + g.val 1 1
      · simp [h2.mpr ⟨hg1, ht⟩]
      · simp [h3.mpr ht]
      · simp [h5.mpr (Or.inl ht)]
      · simp [h5.mpr (Or.inr ht)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := orderOf) hmaps]
  have h1 : Finset.univ.filter (fun g : GF4.SL2 => orderOf g = 1) = {1} := by
    ext g
    simp [orderOf_eq_one_iff]
  simp only [Finset.sum_insert, Finset.sum_singleton, mem_insert, mem_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, h1, class2A, class3A, class5]
  ring

private theorem card_fixedPoints_of_prime_order {σ : Equiv.Perm (Fin 5)} {p : ℕ}
    (hp : p.Prime) (hord : orderOf σ = p) :
    ∃ n : ℕ, (Finset.univ.filter fun i : Fin 5 => σ i = i).card + (n + 1) * p = 5 ∧
      Equiv.Perm.sign σ = (-1 : ℤˣ) ^ ((n + 1) * p + (n + 1)) := by
  obtain ⟨n, hn⟩ := Equiv.Perm.cycleType_prime_order (hord.symm ▸ hp)
  have hcompl : (Finset.univ.filter fun i : Fin 5 => σ i = i) = σ.supportFinsetᶜ := by
    ext i
    simp [Equiv.Perm.mem_supportFinset_iff]
  have hcard : (Finset.univ.filter fun i : Fin 5 => σ i = i).card + σ.cycleType.sum = 5 := by
    rw [hcompl, Equiv.Perm.sum_cycleType, add_comm, Finset.card_add_card_compl, Fintype.card_fin]
  have hsign := Equiv.Perm.sign_of_cycleType σ
  rw [hn, Multiset.sum_replicate, smul_eq_mul, hord] at hcard hsign
  rw [Multiset.card_replicate] at hsign
  exact ⟨n, hcard, hsign⟩

private theorem eq_zero_of_weighted_frobNormSq {a b : ℝ}
    {M₃ M₃' : Matrix (Fin 3) (Fin 3) ℝ} {M₄ : Matrix (Fin 4) (Fin 4) ℝ}
    {M₅ : Matrix (Fin 5) (Fin 5) ℝ}
    (h : a = b + 3 * frobNormSq M₃ + 3 * frobNormSq M₃' + 4 * frobNormSq M₄ + 5 * frobNormSq M₅)
    (hab : a = b) :
    M₃ = 0 ∧ M₃' = 0 ∧ M₄ = 0 ∧ M₅ = 0 := by
  have hnn : ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ), 0 ≤ frobNormSq M := fun M =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hzero : ∀ {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}, frobNormSq M = 0 → M = 0 := fun hM =>
    Matrix.ext fun i j => by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => mul_self_nonneg _).mp hM i (mem_univ i)
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        mul_self_nonneg _).mp hi j (mem_univ j))
  exact ⟨hzero (by linarith [hnn M₃, hnn M₃', hnn M₄, hnn M₅]),
    hzero (by linarith [hnn M₃, hnn M₃', hnn M₄, hnn M₅]),
    hzero (by linarith [hnn M₃, hnn M₃', hnn M₄, hnn M₅]),
    hzero (by linarith [hnn M₃, hnn M₃', hnn M₄, hnn M₅])⟩

private theorem dim_mul_frobNormSq_eq {d : ℕ} (hd : d ≠ 0) (M : Matrix (Fin d) (Fin d) ℝ) :
    (d : ℝ) * frobNormSq M =
      M.trace ^ 2 + (d : ℝ) * frobNormSq (M - (M.trace / (d : ℝ)) • 1) := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hsub : ∀ c : ℝ,
      frobNormSq (M - c • 1) = frobNormSq M - 2 * c * M.trace + (d : ℝ) * c ^ 2 := by
    intro c
    have h1 : ∀ i j : Fin d,
        (M i j - c * (1 : Matrix (Fin d) (Fin d) ℝ) i j) *
          (M i j - c * (1 : Matrix (Fin d) (Fin d) ℝ) i j) =
        M i j * M i j - 2 * c * (if i = j then M i j else 0) +
          if i = j then c ^ 2 else 0 := fun i j => by
      by_cases hij : i = j <;> simp only [Matrix.one_apply, hij, ↓reduceIte] <;> ring
    simp only [frobNormSq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h1,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  rw [hsub]
  field_simp
  ring

private theorem sum_trace_eq_zero_sl2GF4 :
    (∑ g : GF4.SL2, (icosahedralRepSL2 g).val.trace) = 0 ∧
      (∑ g : GF4.SL2, (icosahedralConjRepSL2 g).val.trace) = 0 ∧
      (∑ g : GF4.SL2, (stdPermRep4OrthSL2 g).trace) = 0 ∧
      (∑ g : GF4.SL2, (symTracelessRep5OrthSL2 g).trace) = 0 := by
  have hpar := parseval_sl2GF4 (fun _ : GF4.SL2 => (1 : ℝ))
  simp only [one_pow, Finset.sum_const, Finset.card_univ, card_SL2, nsmul_eq_mul, mul_one,
    Nat.cast_ofNat] at hpar
  obtain ⟨h1, h2, h3, h4⟩ := eq_zero_of_weighted_frobNormSq hpar (by norm_num)
  have hz : ∀ {d : ℕ} {ρ : GF4.SL2 →* Matrix (Fin d) (Fin d) ℝ},
      fourierMat ρ (fun _ => 1) = 0 → (∑ g : GF4.SL2, (ρ g).trace) = 0 := fun hM => by
    simpa only [fourierMat, one_smul, Matrix.trace_sum, Matrix.trace_zero] using
      congrArg Matrix.trace hM
  exact ⟨hz h1, hz h2, hz h3, hz h4⟩

private theorem fourierMat_eq_scalar_of_trace_sq_sum {f : GF4.SL2 → ℝ} {t₃ t₃' t₄ t₅ : ℝ}
    (ht₃ :
      (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) f).trace = t₃)
    (ht₃' :
      (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) f).trace =
        t₃')
    (ht₄ : (fourierMat stdPermRep4OrthSL2 f).trace = t₄)
    (ht₅ : (fourierMat symTracelessRep5OrthSL2 f).trace = t₅)
    (hsq : t₃ ^ 2 + t₃' ^ 2 + t₄ ^ 2 + t₅ ^ 2 =
      60 * (∑ x : GF4.SL2, f x ^ 2) - (∑ x : GF4.SL2, f x) ^ 2) :
    fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) f = (t₃ / 3) • 1 ∧
      fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) f =
        (t₃' / 3) • 1 ∧
      fourierMat stdPermRep4OrthSL2 f = (t₄ / 4) • 1 ∧
      fourierMat symTracelessRep5OrthSL2 f = (t₅ / 5) • 1 := by
  have hpar := parseval_sl2GF4 f
  have hd3 := dim_mul_frobNormSq_eq (by decide : 3 ≠ 0)
    (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) f)
  have hd3' := dim_mul_frobNormSq_eq (by decide : 3 ≠ 0)
    (fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) f)
  have hd4 := dim_mul_frobNormSq_eq (by decide : 4 ≠ 0) (fourierMat stdPermRep4OrthSL2 f)
  have hd5 := dim_mul_frobNormSq_eq (by decide : 5 ≠ 0) (fourierMat symTracelessRep5OrthSL2 f)
  rw [ht₃] at hd3
  rw [ht₃'] at hd3'
  rw [ht₄] at hd4
  rw [ht₅] at hd5
  norm_num at hd3 hd3' hd4 hd5
  have ⟨h1, h2, h3, h4⟩ :
      fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) f -
        (t₃ / 3) • 1 = 0 ∧
      fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) f -
        (t₃' / 3) • 1 = 0 ∧
      fourierMat stdPermRep4OrthSL2 f - (t₄ / 4) • 1 = 0 ∧
      fourierMat symTracelessRep5OrthSL2 f - (t₅ / 5) • 1 = 0 :=
    eq_zero_of_weighted_frobNormSq (a := 0) (b := 0) (by linarith) rfl
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3, sub_eq_zero.mp h4⟩

private theorem trace_icosahedralConjRepSL2_of_ne_one {g : GF4.SL2} (hg : g ≠ 1) :
    3 * (icosahedralConjRepSL2 g).val.trace =
      -(1 + 3 * (icosahedralRepSL2 g).val.trace + 4 * (stdPermRep4OrthSL2 g).trace +
        5 * (symTracelessRep5OrthSL2 g).trace) := by
  have hne : sl2GF4EquivAlternatingGroup g ≠ 1 :=
    (map_ne_one_iff _ sl2GF4EquivAlternatingGroup.injective).mpr hg
  have hreg := regularChar_a5 (sl2GF4EquivAlternatingGroup g)
  rw [ite_eq_right hne] at hreg
  change 1 + 3 * (icosahedralRepSL2 g).val.trace + 3 * (icosahedralConjRepSL2 g).val.trace +
      4 * (stdPermRep4SL2 g).val.trace + 5 * (symTracelessRep5SL2 g).val.trace = 0 at hreg
  rw [← trace_stdPermRep4OrthSL2, ← trace_symTracelessRep5OrthSL2] at hreg
  linarith

private theorem traces_of_orderOf_eq_two {g : GF4.SL2} (hg : orderOf g = 2) :
    (icosahedralRepSL2 g).val.trace = -1 ∧
      (icosahedralConjRepSL2 g).val.trace = -1 ∧
      (stdPermRep4OrthSL2 g).trace = 0 ∧
      (symTracelessRep5OrthSL2 g).trace = 1 := by
  set a := sl2GF4EquivAlternatingGroup g
  have ha_ord : orderOf a = 2 := by simpa only [a, MulEquiv.orderOf_eq] using hg
  have hne : g ≠ 1 := fun h => by
    rw [h, orderOf_one] at hg
    omega
  have h3 := trace_icosahedralRepSL2_of_orderOf_eq_two hg
  have h4 : (stdPermRep4OrthSL2 g).trace = 0 := by
    obtain ⟨n, hcard, hsign⟩ :=
      card_fixedPoints_of_prime_order (p := 2) (by decide) (by rwa [Subgroup.orderOf_coe])
    rw [Equiv.Perm.mem_alternatingGroup.mp a.property] at hsign
    have hn : n = 1 := by
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · exact absurd hsign (by decide)
      · rfl
    rw [trace_stdPermRep4OrthSL2]
    change (stdPermRep4 a).val.trace = 0
    rw [trace_stdPermRep4, show (Finset.univ.filter fun i : Fin 5 => a.val i = i).card = 1 by omega]
    norm_num
  have h5 : (symTracelessRep5OrthSL2 g).trace = 1 := by
    rw [trace_symTracelessRep5OrthSL2]
    change (symTracelessRep5 a).val.trace = 1
    rw [trace_symTracelessRep5, show a ^ 2 = 1 by simpa only [ha_ord] using pow_orderOf_eq_one a,
      map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin]
    change ((icosahedralRepSL2 g).val.trace ^ 2 + (3 : ℕ)) / 2 - 1 = 1
    rw [h3]
    norm_num
  exact ⟨h3, by linarith [trace_icosahedralConjRepSL2_of_ne_one hne], h4, h5⟩

private theorem traces_of_orderOf_eq_three {g : GF4.SL2} (hg : orderOf g = 3) :
    (icosahedralRepSL2 g).val.trace = 0 ∧
      (icosahedralConjRepSL2 g).val.trace = 0 ∧
      (stdPermRep4OrthSL2 g).trace = 1 ∧
      (symTracelessRep5OrthSL2 g).trace = -1 := by
  set a := sl2GF4EquivAlternatingGroup g
  have ha_ord : orderOf a = 3 := by simpa only [a, MulEquiv.orderOf_eq] using hg
  have hne : g ≠ 1 := fun h => by
    rw [h, orderOf_one] at hg
    omega
  have h3 := trace_icosahedralRepSL2_of_orderOf_eq_three hg
  have h4 : (stdPermRep4OrthSL2 g).trace = 1 := by
    obtain ⟨n, hcard, -⟩ :=
      card_fixedPoints_of_prime_order (p := 3) (by decide) (by rwa [Subgroup.orderOf_coe])
    rw [trace_stdPermRep4OrthSL2]
    change (stdPermRep4 a).val.trace = 1
    rw [trace_stdPermRep4, show (Finset.univ.filter fun i : Fin 5 => a.val i = i).card = 2 by omega]
    norm_num
  have h5 : (symTracelessRep5OrthSL2 g).trace = -1 := by
    have hord2 : orderOf (g ^ 2) = 3 := by
      rw [orderOf_pow, hg]
      decide
    rw [trace_symTracelessRep5OrthSL2]
    change (symTracelessRep5 a).val.trace = -1
    rw [trace_symTracelessRep5, ← map_pow]
    change ((icosahedralRepSL2 g).val.trace ^ 2 + (icosahedralRepSL2 (g ^ 2)).val.trace) / 2 - 1 =
      -1
    rw [h3, trace_icosahedralRepSL2_of_orderOf_eq_three hord2]
    norm_num
  exact ⟨h3, by linarith [trace_icosahedralConjRepSL2_of_ne_one hne], h4, h5⟩

private theorem trace_fourierMat_uniformFinsetDist {d : ℕ}
    (ρ : GF4.SL2 →* Matrix (Fin d) (Fin d) ℝ) (C : Finset GF4.SL2) :
    (fourierMat ρ (uniformFinsetDist C)).trace =
      ((1 : ℝ) / C.card) * ∑ g ∈ C, (ρ g).trace := by
  simp only [fourierMat, uniformFinsetDist, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

private theorem sum_sq_uniformFinsetDist {C : Finset GF4.SL2} (hC : C.Nonempty) :
    (∑ x : GF4.SL2, uniformFinsetDist C x ^ 2) = 1 / (C.card : ℝ) := by
  have hne : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  simp only [uniformFinsetDist, apply_ite (· ^ 2), zero_pow (by decide : 2 ≠ 0),
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp

private theorem fourierMat_uniformFinsetDist_of_const_traces {C : Finset GF4.SL2}
    (hC : C.Nonempty) {t₃ t₃' t₄ t₅ : ℝ}
    (ht : ∀ g ∈ C,
      (icosahedralRepSL2 g).val.trace = t₃ ∧
        (icosahedralConjRepSL2 g).val.trace = t₃' ∧
        (stdPermRep4OrthSL2 g).trace = t₄ ∧
        (symTracelessRep5OrthSL2 g).trace = t₅)
    (hsq : t₃ ^ 2 + t₃' ^ 2 + t₄ ^ 2 + t₅ ^ 2 = 60 * (1 / (C.card : ℝ)) - 1 ^ 2) :
    fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2)
        (uniformFinsetDist C) = (t₃ / 3) • 1 ∧
      fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2)
        (uniformFinsetDist C) = (t₃' / 3) • 1 ∧
      fourierMat stdPermRep4OrthSL2 (uniformFinsetDist C) = (t₄ / 4) • 1 ∧
      fourierMat symTracelessRep5OrthSL2 (uniformFinsetDist C) = (t₅ / 5) • 1 := by
  have havg : ∀ {d : ℕ} (ρ : GF4.SL2 →* Matrix (Fin d) (Fin d) ℝ) {c : ℝ},
      (∀ g ∈ C, (ρ g).trace = c) → (fourierMat ρ (uniformFinsetDist C)).trace = c := by
    intro d ρ c hρ
    have hne : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
    rw [trace_fourierMat_uniformFinsetDist, Finset.sum_congr rfl hρ, Finset.sum_const, nsmul_eq_mul]
    field_simp
  exact fourierMat_eq_scalar_of_trace_sq_sum
    (havg _ fun g hg => (ht g hg).1)
    (havg _ fun g hg => (ht g hg).2.1)
    (havg _ fun g hg => (ht g hg).2.2.1)
    (havg _ fun g hg => (ht g hg).2.2.2)
    (by
      rw [sum_sq_uniformFinsetDist hC, sum_uniformFinsetDist hC]
      exact hsq)

/-- **Exact scalar Fourier diagonalization of the `class2A` (involution) Cayley walk:**
eigenvalues `(-1/3, -1/3, 0, 1/5)` on `{ρ₃, ρ₃', ρ₄, ρ₅}`. -/
theorem fourierMat_uniformFinsetDist_class2A :
    fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2)
        (uniformFinsetDist class2A) = (-1 / 3 : ℝ) • 1 ∧
      fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2)
        (uniformFinsetDist class2A) = (-1 / 3 : ℝ) • 1 ∧
      fourierMat stdPermRep4OrthSL2 (uniformFinsetDist class2A) = 0 ∧
      fourierMat symTracelessRep5OrthSL2 (uniformFinsetDist class2A) = (1 / 5 : ℝ) • 1 := by
  have hne : class2A.Nonempty := Finset.card_pos.mp (card_class2A ▸ by decide)
  have h := fourierMat_uniformFinsetDist_of_const_traces hne
    (fun g hg => traces_of_orderOf_eq_two (Finset.mem_filter.mp hg).2)
    (by
      rw [card_class2A]
      norm_num)
  simpa only [zero_div, zero_smul] using h

/-- **Exact scalar Fourier diagonalization of the `class3A` (3-cycle) Cayley walk:**
eigenvalues `(0, 0, 1/4, -1/5)` on `{ρ₃, ρ₃', ρ₄, ρ₅}`. -/
theorem fourierMat_uniformFinsetDist_class3A :
    fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2)
        (uniformFinsetDist class3A) = 0 ∧
      fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2)
        (uniformFinsetDist class3A) = 0 ∧
      fourierMat stdPermRep4OrthSL2 (uniformFinsetDist class3A) = (1 / 4 : ℝ) • 1 ∧
      fourierMat symTracelessRep5OrthSL2 (uniformFinsetDist class3A) = (-1 / 5 : ℝ) • 1 := by
  have hne : class3A.Nonempty := Finset.card_pos.mp (card_class3A ▸ by decide)
  have h := fourierMat_uniformFinsetDist_of_const_traces hne
    (fun g hg => traces_of_orderOf_eq_three (Finset.mem_filter.mp hg).2)
    (by
      rw [card_class3A]
      norm_num)
  simpa only [zero_div, zero_smul] using h

/-- **Exact scalar Fourier diagonalization of the `class5` (`5A ∪ 5B`) Cayley walk:**
purely rational eigenvalues `(1/6, 1/6, -1/4, 0)` on `{ρ₃, ρ₃', ρ₄, ρ₅}` (since
`χ₃(5A) + χ₃(5B) = 1`). -/
theorem fourierMat_uniformFinsetDist_class5 :
    fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2)
        (uniformFinsetDist class5) = (1 / 6 : ℝ) • 1 ∧
      fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2)
        (uniformFinsetDist class5) = (1 / 6 : ℝ) • 1 ∧
      fourierMat stdPermRep4OrthSL2 (uniformFinsetDist class5) = (-1 / 4 : ℝ) • 1 ∧
      fourierMat symTracelessRep5OrthSL2 (uniformFinsetDist class5) = 0 := by
  have hne : class5.Nonempty := Finset.card_pos.mp (card_class5 ▸ by decide)
  obtain ⟨hs3, hs3', hs4, hs5⟩ := sum_trace_eq_zero_sl2GF4
  have havg : ∀ {d : ℕ} (ρ : GF4.SL2 →* Matrix (Fin d) (Fin d) ℝ) (c₂ c₃ t : ℝ),
      (∑ g : GF4.SL2, (ρ g).trace) = 0 →
      (∀ g ∈ class2A, (ρ g).trace = c₂) → (∀ g ∈ class3A, (ρ g).trace = c₃) →
      -((d : ℝ) + 15 * c₂ + 20 * c₃) / 24 = t →
      (fourierMat ρ (uniformFinsetDist class5)).trace = t := by
    intro d ρ c₂ c₃ t hall h2 h3 ht
    rw [sum_sl2_eq_order_classes (fun g => (ρ g).trace), map_one, Matrix.trace_one,
      Fintype.card_fin, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      card_class2A, card_class3A] at hall
    rw [trace_fourierMat_uniformFinsetDist, card_class5]
    push_cast at hall ⊢
    linarith
  have h := fourierMat_eq_scalar_of_trace_sq_sum (f := uniformFinsetDist class5)
    (havg _ (-1) 0 (1 / 2) hs3
      (fun _ hg => (traces_of_orderOf_eq_two (mem_filter.mp hg).2).1)
      (fun _ hg => (traces_of_orderOf_eq_three (mem_filter.mp hg).2).1) (by norm_num))
    (havg _ (-1) 0 (1 / 2) hs3'
      (fun _ hg => (traces_of_orderOf_eq_two (mem_filter.mp hg).2).2.1)
      (fun _ hg => (traces_of_orderOf_eq_three (mem_filter.mp hg).2).2.1) (by norm_num))
    (havg _ 0 1 (-1) hs4
      (fun _ hg => (traces_of_orderOf_eq_two (mem_filter.mp hg).2).2.2.1)
      (fun _ hg => (traces_of_orderOf_eq_three (mem_filter.mp hg).2).2.2.1) (by norm_num))
    (havg _ 1 (-1) 0 hs5
      (fun _ hg => (traces_of_orderOf_eq_two (mem_filter.mp hg).2).2.2.2)
      (fun _ hg => (traces_of_orderOf_eq_three (mem_filter.mp hg).2).2.2.2) (by norm_num))
    (by
      rw [sum_sq_uniformFinsetDist hne, sum_uniformFinsetDist hne, card_class5]
      norm_num)
  have h16 : ((1 / 2 : ℝ) / 3) = (1 / 6 : ℝ) := by norm_num
  simpa only [h16, zero_div, zero_smul] using h

private theorem l2DistSq_convPow_of_scalar_fourier {μ : GF4.SL2 → ℝ}
    (hμ : ∑ x : GF4.SL2, μ x = 1) {c₃ c₃' c₄ c₅ : ℝ}
    (h3 : fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralRepSL2) μ =
      c₃ • 1)
    (h3' : fourierMat (Matrix.SpecialLinearGroup.coeMonoidHom.comp icosahedralConjRepSL2) μ =
      c₃' • 1)
    (h4 : fourierMat stdPermRep4OrthSL2 μ = c₄ • 1)
    (h5 : fourierMat symTracelessRep5OrthSL2 μ = c₅ • 1) (t : ℕ) :
    60 * ∑ x : GF4.SL2, (convPow μ t x - 1 / 60) ^ 2 =
      9 * (c₃ ^ 2) ^ t + 9 * (c₃' ^ 2) ^ t + 16 * (c₄ ^ 2) ^ t + 25 * (c₅ ^ 2) ^ t := by
  have hpow : ∀ {d : ℕ} (c : ℝ),
      frobNormSq ((c • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ t) = (d : ℝ) * (c ^ 2) ^ t := fun c => by
    rw [smul_pow, one_pow]
    simp only [frobNormSq, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq, ← mul_pow]
  rw [diaconisShahshahani_sl2GF4 hμ t, h3, h3', h4, h5, hpow, hpow, hpow, hpow]
  norm_num
  ring

/-- **Exact `L²` mixing formula for the `class2A` (involution) random walk on `SL₂(𝔽₄)`:**
for every `1 ≤ t`, `60 * ∑ x, (μ^{*t}(x) - 1/60)² = 18 * (1/9)^t + 25 * (1/25)^t`. -/
theorem l2DistSq_convPow_class2A {t : ℕ} (ht : 1 ≤ t) :
    60 * ∑ x : GF4.SL2, (convPow (uniformFinsetDist class2A) t x - 1 / 60) ^ 2 =
      18 * (1 / 9 : ℝ) ^ t + 25 * (1 / 25 : ℝ) ^ t := by
  obtain ⟨h3, h3', h4, h5⟩ := fourierMat_uniformFinsetDist_class2A
  have hne : class2A.Nonempty := Finset.card_pos.mp (card_class2A ▸ by decide)
  rw [l2DistSq_convPow_of_scalar_fourier (sum_uniformFinsetDist hne)
    h3 h3' (h4.trans (zero_smul ℝ 1).symm) h5 t]
  have ht0 : t ≠ 0 := by omega
  norm_num [zero_pow ht0]
  ring

/-- **Exact `L²` mixing formula for the `class3A` (3-cycle) random walk on `SL₂(𝔽₄)`:**
for every `1 ≤ t`, `60 * ∑ x, (μ^{*t}(x) - 1/60)² = 16 * (1/16)^t + 25 * (1/25)^t`. -/
theorem l2DistSq_convPow_class3A {t : ℕ} (ht : 1 ≤ t) :
    60 * ∑ x : GF4.SL2, (convPow (uniformFinsetDist class3A) t x - 1 / 60) ^ 2 =
      16 * (1 / 16 : ℝ) ^ t + 25 * (1 / 25 : ℝ) ^ t := by
  obtain ⟨h3, h3', h4, h5⟩ := fourierMat_uniformFinsetDist_class3A
  have hne : class3A.Nonempty := Finset.card_pos.mp (card_class3A ▸ by decide)
  rw [l2DistSq_convPow_of_scalar_fourier (sum_uniformFinsetDist hne)
    (h3.trans (zero_smul ℝ 1).symm) (h3'.trans (zero_smul ℝ 1).symm) h4 h5 t]
  have ht0 : t ≠ 0 := by omega
  norm_num [zero_pow ht0]

/-- **Exact `L²` mixing formula for the `class5` (`5A ∪ 5B`) random walk on `SL₂(𝔽₄)`:**
for every `1 ≤ t`, `60 * ∑ x, (μ^{*t}(x) - 1/60)² = 18 * (1/36)^t + 16 * (1/16)^t`. -/
theorem l2DistSq_convPow_class5 {t : ℕ} (ht : 1 ≤ t) :
    60 * ∑ x : GF4.SL2, (convPow (uniformFinsetDist class5) t x - 1 / 60) ^ 2 =
      18 * (1 / 36 : ℝ) ^ t + 16 * (1 / 16 : ℝ) ^ t := by
  obtain ⟨h3, h3', h4, h5⟩ := fourierMat_uniformFinsetDist_class5
  have hne : class5.Nonempty := Finset.card_pos.mp (card_class5 ▸ by decide)
  rw [l2DistSq_convPow_of_scalar_fourier (sum_uniformFinsetDist hne)
    h3 h3' h4 (h5.trans (zero_smul ℝ 1).symm) t]
  have ht0 : t ≠ 0 := by omega
  norm_num [zero_pow ht0]
  ring

private theorem l1_sub_uniform_lt_half_of_l2_lt_quarter {p : GF4.SL2 → ℝ}
    (hl2 : 60 * ∑ x : GF4.SL2, (p x - 1 / 60) ^ 2 < 1 / 4) :
    ∑ x : GF4.SL2, |p x - 1 / 60| < 1 / 2 := by
  have hcs : (∑ x : GF4.SL2, |p x - 1 / 60|) ^ 2 ≤
      60 * ∑ x : GF4.SL2, (p x - 1 / 60) ^ 2 := by
    simpa only [card_SL2, Nat.cast_ofNat] using l1_sub_uniform_sq_le p
  nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset GF4.SL2))
    fun x _ => abs_nonneg (p x - 1 / 60)]

/-- **Rapid `L¹` mixing of the `class2A` walk at `t = 3` via the `L²` Cauchy–Schwarz bound:**
`‖μ^{*3} - U‖₁ < 1/2` (total variation distance `< 1/4`, since
`18/729 + 25/15625 = 1331/50625 < 1/4`). The step count `t = 3` is tight for the `L²`
Cauchy–Schwarz threshold `60 * L² < 1/4` (at `t = 2`, `60 * L² = 59/225 > 1/4`), not for the true
`L¹ < 1/2` / `TV < 1/4` mixing time (already `L¹ = 11/30 < 1/2`, `TV = 11/60 < 1/4` at `t = 2`,
not proved here). -/
theorem l1Dist_convPow_class2A_three_lt_half :
    ∑ x : GF4.SL2, |convPow (uniformFinsetDist class2A) 3 x - 1 / 60| < 1 / 2 := by
  refine l1_sub_uniform_lt_half_of_l2_lt_quarter ?_
  rw [l2DistSq_convPow_class2A (by omega : 1 ≤ 3)]
  norm_num

/-- **Rapid `L¹` mixing of the `class3A` walk at `t = 2`:** `‖μ^{*2} - U‖₁ < 1/2`
(total variation distance `< 1/4`, since `16/256 + 25/625 = 41/400 < 1/4`). -/
theorem l1Dist_convPow_class3A_two_lt_half :
    ∑ x : GF4.SL2, |convPow (uniformFinsetDist class3A) 2 x - 1 / 60| < 1 / 2 := by
  refine l1_sub_uniform_lt_half_of_l2_lt_quarter ?_
  rw [l2DistSq_convPow_class3A (by omega : 1 ≤ 2)]
  norm_num

/-- **Rapid `L¹` mixing of the `class5` (`5A ∪ 5B`) walk at `t = 2`:** `‖μ^{*2} - U‖₁ < 1/2`
(total variation distance `< 1/4`, since `18/1296 + 16/256 = 11/144 < 1/4`). -/
theorem l1Dist_convPow_class5_two_lt_half :
    ∑ x : GF4.SL2, |convPow (uniformFinsetDist class5) 2 x - 1 / 60| < 1 / 2 := by
  refine l1_sub_uniform_lt_half_of_l2_lt_quarter ?_
  rw [l2DistSq_convPow_class5 (by omega : 1 ≤ 2)]
  norm_num

/-! ### Section 3: Quantitative product-set expansion from centered Gowers mixing -/

private theorem mul_card_expansion_of_le {A B : Finset GF4.SL2} {a b : ℕ}
    (ha : a ≤ A.card) (hb : b ≤ B.card) :
    180 * a * b ≤ (A * B).card * (3 * a * b + (60 - a) * (60 - b)) := by
  have hgow := card_mul_le_of_disjoint_mul_sl2GF4 A B (A * B)ᶜ fun x hx y hy h =>
    (Finset.mem_compl.mp h) (Finset.mul_mem_mul hx hy)
  have hABle : (A * B).card ≤ 60 := (Finset.card_le_univ _).trans_eq card_SL2
  rw [Finset.card_compl, card_SL2, Nat.sub_sub_self hABle] at hgow
  have hmid : 3 * a * b * (60 - (A * B).card) ≤ (60 - a) * (60 - b) * (A * B).card :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 3 ha) hb)).trans
      (hgow.trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.sub_le_sub_left ha 60) (Nat.sub_le_sub_left hb 60))))
  have hadd := Nat.add_le_add_right hmid (3 * a * b * (A * B).card)
  rw [← Nat.mul_add, Nat.sub_add_cancel hABle] at hadd
  convert hadd using 1 <;> ring

/-- **Quantitative product-set expansion on `SL₂(𝔽₄)`:** for all `A, B : Finset GF4.SL2`,
`180 * #A * #B ≤ #(A * B) * (3 * #A * #B + (60 - #A) * (60 - #B))`. -/
theorem mul_card_expansion_sl2GF4 (A B : Finset GF4.SL2) :
    180 * A.card * B.card ≤
      (A * B).card * (3 * A.card * B.card + (60 - A.card) * (60 - B.card)) :=
  mul_card_expansion_of_le le_rfl le_rfl

/-- Every pair of subsets of `SL₂(𝔽₄)` of cardinality at least `20` expands to a product set of
cardinality at least `26`. This is the tight integer consequence of the centered-Gowers inequality
`mul_card_expansion_sl2GF4` (`72000 / 2800 = 180 / 7`, `25 * 2800 < 72000 ≤ 26 * 2800`), not the
exact minimum product-set size in `SL₂(𝔽₄) ≅ A₅`. -/
theorem twentySix_le_card_mul_of_twenty_le_sl2GF4 {A B : Finset GF4.SL2}
    (hA : 20 ≤ A.card) (hB : 20 ≤ B.card) :
    26 ≤ (A * B).card := by
  have h := mul_card_expansion_of_le hA hB
  omega

/-- Every pair of half-sized subsets of `SL₂(𝔽₄)` (`#A, #B ≥ 30`) expands to cover at least `45`
elements (`75%` of the group). This is the tight integer consequence of the centered-Gowers
inequality `mul_card_expansion_sl2GF4` (`162000 = 45 * 3600`), not the exact minimum product-set
size in `SL₂(𝔽₄) ≅ A₅` (which is `50`, not proved here). -/
theorem fortyFive_le_card_mul_of_thirty_le_sl2GF4 {A B : Finset GF4.SL2}
    (hA : 30 ≤ A.card) (hB : 30 ≤ B.card) :
    45 ≤ (A * B).card := by
  have h := mul_card_expansion_of_le hA hB
  omega

end GF4

end Cslib
