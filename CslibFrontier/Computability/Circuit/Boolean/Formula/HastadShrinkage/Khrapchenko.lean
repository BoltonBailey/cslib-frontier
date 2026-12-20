/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Simplification
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.RandomRestriction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds

/-!
# Extended Khrapchenko / Karchmer–Wigderson Bound for Random Restrictions

This file formalizes random-restriction weights `R_p`, conditional probabilities, expectations,
filters, the coordinate-lifting trick for conditioning on `φ|_ρ = x_i^{d}`, and Håstad's
extended Karchmer–Wigderson rectangle bound [Hastad1998, Lemma 4.1].

## Main definitions

- `Cslib.Circuits.Formula.Hastad.rpCondProb`, `Cslib.Circuits.Formula.Hastad.rpExpect`:
  conditional probability and expectation under `R_p` (built on `Cslib.BitString.rpWeight` and
  `Cslib.BitString.rpProb`).
- `Cslib.Circuits.Formula.Hastad.IsFilter`, `Cslib.Circuits.Formula.Hastad.liftFilter`:
  extension-closed restriction sets and single-coordinate lifting [Hastad1998, Definition 2.1].
- `Cslib.Circuits.Formula.Hastad.Aset`, `Cslib.Circuits.Formula.Hastad.Bset`,
  `Cslib.Circuits.Formula.Hastad.Cset`: events where `φ|_ρ` collapses to `false`, `true`, or
  a single leaf.

## Main results

- `Cslib.Circuits.Formula.Hastad.rpCondProb_eq_liftFilter`: invariance of conditional probability
  when unrestricting a forced free variable `i`.
- `Cslib.Circuits.Formula.Hastad.rpCondProb_leafSize_eq_one_le`: Håstad's extended KW bound
  `Pr[L(φ|_ρ) = 1 | Δ] ≤ q √(L(φ) Pr[A | Δ] Pr[B | Δ])` [Hastad1998, Lemma 4.1].

## Implementation notes

- Conditional probability `rpCondProb p E Δ` is totalized to `0` when `rpProb p Δ = 0`.
- Shared random-restriction helpers (`rpProb_biUnion_le`, `rpCondProb_univ`, `rpCondProb_empty`,
  `rpProb_block_empty_eq`, `rpProb_exists_block_empty_le`, `rpProb_exists_block_empty_le_of_log`,
  and `rpExpect`) live here so downstream shrinkage and Andreev modules reuse them without
  duplication.

## References

- [Hastad1998] Johan Håstad, *The shrinkage exponent of De Morgan formulas is 2*,
  SIAM J. Comput. 27(1):48–64, 1998.
-/

public section

namespace Cslib.Circuits.Formula.Hastad

open Cslib.BitString Finset Function

section RandomRestrictionWeights

theorem rpProb_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (PartialAssignment (Fin n))) : rpProb p S ≤ 1 :=
  (rpProb_mono hp0 hp1 (subset_univ S)).trans_eq (sum_rpWeight p)

theorem rpProb_union_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S T : Finset (PartialAssignment (Fin n))) :
    rpProb p (S ∪ T) ≤ rpProb p S + rpProb p T :=
  le_of_add_le_of_nonneg_left (sum_union_inter (s₁ := S) (s₂ := T) (f := rpWeight p)).le
    (rpProb_nonneg hp0 hp1 (S ∩ T))

theorem rpProb_biUnion_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ι : Type*} (s : Finset ι) (f : ι → Finset (PartialAssignment (Fin n))) :
    rpProb p (s.biUnion f) ≤ ∑ x ∈ s, rpProb p (f x) := by
  rw [← sup_eq_biUnion]
  exact s.apply_sup_le_sum (f := rpProb p) (by rw [rpProb]; exact sum_empty)
    (fun {_ _} => rpProb_union_le hp0 hp1 _ _)

/-- Under `R_p`, the probability that every variable in `S` is fixed equals `(1 - p) ^ S.card`. -/
theorem rpProb_block_empty_eq {n : ℕ} (p : ℝ) (S : Finset (Fin n)) :
    rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin n) => ∀ i ∈ S, ρ i ≠ none) =
      (1 - p) ^ S.card := by
  let g : Fin n → Option Bool → ℝ := fun i o =>
    if i ∈ S ∧ o = none then 0 else rpCoordWeight p o
  have hprod (ρ : PartialAssignment (Fin n)) :
      (if ∀ i ∈ S, ρ i ≠ none then rpWeight p ρ else 0) = ∏ i : Fin n, g i (ρ i) := by
    split_ifs with h
    · exact prod_congr rfl fun i _ =>
        (ite_eq_right_iff.mpr fun (h1 : i ∈ S ∧ ρ i = none) => absurd h1.2 (h i h1.1)).symm
    · push Not at h
      obtain ⟨i, hi, h0⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp only [g, hi, h0, and_self, ↓reduceIte])).symm
  have hfac (i : Fin n) : ∑ o : Option Bool, g i o = if i ∈ S then 1 - p else 1 := by
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, Fintype.sum_option, Fintype.sum_bool, g, true_and, reduceCtorEq,
        rpCoordWeight, zero_add, add_halves]
    · simp only [hi, ↓reduceIte, g, false_and, sum_rpCoordWeight]
  rw [rpProb, sum_filter, sum_congr rfl fun ρ _ => hprod ρ, ← Fintype.prod_sum g]
  simp only [hfac, prod_ite, prod_const, one_pow, mul_one, filter_mem_eq_inter, univ_inter]

/-- Union bound under `R_p`: if every block `block j` has at least `k` coordinates, the
probability that some block loses all its free variables is at most
`(Fintype.card ι : ℝ) * (1 - p) ^ k`. -/
theorem rpProb_exists_block_empty_le {n k : ℕ} {ι : Type*} [Fintype ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (block : ι → Finset (Fin n))
    [DecidablePred fun ρ : PartialAssignment (Fin n) => ∃ j : ι, ρ.free ∩ block j = ∅]
    (hcard : ∀ j, k ≤ (block j).card) :
    rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin n) =>
        ∃ j : ι, ρ.free ∩ block j = ∅) ≤
      (Fintype.card ι : ℝ) * (1 - p) ^ k := by
  let blockEv : ι → Finset (PartialAssignment (Fin n)) := fun j =>
    univ.filter fun ρ => ∀ i ∈ block j, ρ i ≠ none
  have hsub : (univ.filter fun ρ : PartialAssignment (Fin n) => ∃ j : ι, ρ.free ∩ block j = ∅) ⊆
      univ.biUnion blockEv := fun ρ hρ => by
    simp only [blockEv, mem_biUnion, mem_filter, mem_univ, true_and, eq_empty_iff_forall_notMem,
      mem_inter, PartialAssignment.mem_free, not_and] at hρ ⊢
    exact hρ.imp fun j hj i hi h0 => hj i h0 hi
  refine (rpProb_mono hp0 hp1 hsub).trans <| (rpProb_biUnion_le hp0 hp1 univ blockEv).trans <|
    (sum_le_sum fun j _ => (rpProb_block_empty_eq p (block j)).trans_le <|
      pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (sub_le_self 1 hp0) (hcard j)).trans_eq <| by
    simp only [sum_const, card_univ, nsmul_eq_mul]

/-- Logarithmic threshold form of `rpProb_exists_block_empty_le`: for `0 < δ`, once
`Real.log (Fintype.card ι / δ) ≤ k * p`, the `R_p`-probability that some block of size at least
`k` loses all its free variables is at most `δ`. -/
theorem rpProb_exists_block_empty_le_of_log {n k : ℕ} {ι : Type*} [Fintype ι] {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (block : ι → Finset (Fin n))
    [DecidablePred fun ρ : PartialAssignment (Fin n) => ∃ j : ι, ρ.free ∩ block j = ∅]
    (hcard : ∀ j, k ≤ (block j).card)
    (hkp : Real.log ((Fintype.card ι : ℝ) / δ) ≤ (k : ℝ) * p) :
    rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin n) =>
        ∃ j : ι, ρ.free ∩ block j = ∅) ≤ δ := by
  rcases eq_or_ne (Fintype.card ι) 0 with h0 | hne
  · exact (rpProb_exists_block_empty_le hp0 hp1 block hcard).trans (by simp [h0, hδ.le])
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  refine (rpProb_exists_block_empty_le hp0 hp1 block hcard).trans
    ((mul_le_mul_of_nonneg_left (Real.one_sub_pow_le_exp hp1 hkp) hcard_pos.le).trans_eq ?_)
  rw [Real.exp_neg, Real.exp_log (div_pos hcard_pos hδ), inv_div, mul_div_cancel₀ δ hcard_pos.ne']

/-- Conditional probability `Pr[E | Δ]` under `R_p`, defined as `0` when `Pr[Δ] = 0`. -/
@[expose] noncomputable def rpCondProb {n : ℕ} (p : ℝ)
    (E Δ : Finset (PartialAssignment (Fin n))) : ℝ :=
  if rpProb p Δ = 0 then 0 else rpProb p (E ∩ Δ) / rpProb p Δ

private theorem rpCondProb_eq_div {n : ℕ} (p : ℝ)
    (E Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p E Δ = rpProb p (E ∩ Δ) / rpProb p Δ :=
  ite_eq_right_iff.mpr fun h => by rw [h, div_zero]

theorem rpCondProb_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E Δ : Finset (PartialAssignment (Fin n))) : 0 ≤ rpCondProb p E Δ := by
  rw [rpCondProb_eq_div]
  exact div_nonneg (rpProb_nonneg hp0 hp1 _) (rpProb_nonneg hp0 hp1 _)

theorem rpCondProb_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E Δ : Finset (PartialAssignment (Fin n))) : rpCondProb p E Δ ≤ 1 := by
  rw [rpCondProb_eq_div]
  exact div_le_one_of_le₀ (rpProb_mono hp0 hp1 inter_subset_right) (rpProb_nonneg hp0 hp1 _)

theorem rpCondProb_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E₁ E₂ : Finset (PartialAssignment (Fin n))} (h : E₁ ⊆ E₂)
    (Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p E₁ Δ ≤ rpCondProb p E₂ Δ := by
  rw [rpCondProb_eq_div, rpCondProb_eq_div]
  exact div_le_div_of_nonneg_right
    (rpProb_mono hp0 hp1 (inter_subset_inter h Subset.rfl)) (rpProb_nonneg hp0 hp1 Δ)

theorem rpCondProb_union_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E₁ E₂ Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p (E₁ ∪ E₂) Δ ≤ rpCondProb p E₁ Δ + rpCondProb p E₂ Δ := by
  simp only [rpCondProb_eq_div, union_inter_distrib_right, ← add_div]
  exact div_le_div_of_nonneg_right (rpProb_union_le hp0 hp1 _ _) (rpProb_nonneg hp0 hp1 Δ)

theorem rpCondProb_disjoint_add_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S T : Finset (PartialAssignment (Fin n))} (hdisj : Disjoint S T)
    (Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p S Δ + rpCondProb p T Δ ≤ 1 := by
  rw [rpCondProb_eq_div, rpCondProb_eq_div, ← add_div]
  refine div_le_one_of_le₀ ?_ (rpProb_nonneg hp0 hp1 Δ)
  rw [rpProb, rpProb, ← sum_union (hdisj.mono inter_subset_left inter_subset_left)]
  exact rpProb_mono hp0 hp1 (union_subset inter_subset_right inter_subset_right)

theorem rpCondProb_mul_rpProb {n : ℕ} (p : ℝ)
    (E Δ : Finset (PartialAssignment (Fin n)))
    (h0 : rpProb p Δ = 0 → rpProb p (E ∩ Δ) = 0) :
    rpCondProb p E Δ * rpProb p Δ = rpProb p (E ∩ Δ) := by
  rw [rpCondProb_eq_div]
  by_cases h : rpProb p Δ = 0
  · rw [h, h0 h, zero_div, zero_mul]
  · exact div_mul_cancel₀ _ h

theorem rpProb_inter_eq_zero_of_rpProb_eq_zero {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E Δ : Finset (PartialAssignment (Fin n))) (h0 : rpProb p Δ = 0) :
    rpProb p (E ∩ Δ) = 0 :=
  le_antisymm (h0 ▸ rpProb_mono hp0 hp1 inter_subset_right) (rpProb_nonneg hp0 hp1 _)

/-- Conditioning chain rule: `Pr[E ∩ F | Δ] = Pr[F | Δ] * Pr[E | F ∩ Δ]`. -/
theorem rpCondProb_inter_eq_mul {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E F Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p (E ∩ F) Δ = rpCondProb p F Δ * rpCondProb p E (F ∩ Δ) := by
  simp only [rpCondProb_eq_div, inter_assoc]
  by_cases hF : rpProb p (F ∩ Δ) = 0
  · rw [rpProb_inter_eq_zero_of_rpProb_eq_zero hp0 hp1 E (F ∩ Δ) hF, hF, zero_div, zero_mul]
  · rw [mul_comm, div_mul_div_cancel₀ hF]

theorem rpCondProb_univ {n : ℕ} (p : ℝ) (E : Finset (PartialAssignment (Fin n))) :
    rpCondProb p E Finset.univ = rpProb p E := by
  rw [rpCondProb_eq_div, inter_univ, show rpProb (n := n) p univ = 1 from sum_rpWeight p, div_one]

theorem rpCondProb_empty {n : ℕ} (p : ℝ) (Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p ∅ Δ = 0 := by
  rw [rpCondProb_eq_div, empty_inter, rpProb, sum_empty, zero_div]

/-- Expectation of a real-valued function on restrictions under `R_p`. -/
@[expose] noncomputable def rpExpect {n : ℕ} (p : ℝ)
    (f : PartialAssignment (Fin n) → ℝ) : ℝ :=
  ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * f ρ

theorem rpExpect_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : PartialAssignment (Fin n) → ℝ} (h : ∀ ρ, f ρ ≤ g ρ) :
    rpExpect p f ≤ rpExpect p g :=
  sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (h ρ) (rpWeight_nonneg hp0 hp1 ρ)

theorem rpExpect_add {n : ℕ} (p : ℝ) (f g : PartialAssignment (Fin n) → ℝ) :
    rpExpect p (fun ρ => f ρ + g ρ) = rpExpect p f + rpExpect p g := by
  simp only [rpExpect, mul_add, sum_add_distrib]

theorem rpExpect_sub {n : ℕ} (p : ℝ) (f g : PartialAssignment (Fin n) → ℝ) :
    rpExpect p (fun ρ => f ρ - g ρ) = rpExpect p f - rpExpect p g := by
  simp only [rpExpect, mul_sub, sum_sub_distrib]

theorem rpExpect_const_mul {n : ℕ} (p c : ℝ) (f : PartialAssignment (Fin n) → ℝ) :
    rpExpect p (fun ρ => c * f ρ) = c * rpExpect p f := by
  simp only [rpExpect, mul_sum, mul_left_comm]

theorem rpExpect_const {n : ℕ} (p c : ℝ) : rpExpect (n := n) p (fun _ => c) = c := by
  rw [rpExpect, ← sum_mul, sum_rpWeight, one_mul]

theorem rpExpect_indicator {n : ℕ} (p : ℝ) (S : Finset (PartialAssignment (Fin n))) :
    rpExpect p (fun ρ => if ρ ∈ S then (1 : ℝ) else 0) = rpProb p S := by
  simp only [rpExpect, rpProb, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]

/-- Håstad's shrinkage parameter `q(p) = 2p / (1 - p)`. -/
@[expose] noncomputable def qParam (p : ℝ) : ℝ :=
  2 * p / (1 - p)

theorem qParam_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) : 0 ≤ qParam p :=
  div_nonneg (mul_nonneg zero_le_two hp0) (sub_nonneg.mpr hp1.le)

end RandomRestrictionWeights

section FiltersAndLifting

variable {n : ℕ}

/-- A set of partial assignments is a *filter* [Hastad1998, Definition 2.1] if whenever `ρ ∈ Δ` and
`σ` fixes every coordinate fixed by `ρ` (`σ.Extends ρ`), then `σ ∈ Δ`. -/
@[expose] def IsFilter (Δ : Finset (PartialAssignment (Fin n))) : Prop :=
  ∀ ⦃ρ σ : PartialAssignment (Fin n)⦄, ρ ∈ Δ → σ.Extends ρ → σ ∈ Δ

theorem isFilter_univ : IsFilter (Finset.univ : Finset (PartialAssignment (Fin n))) :=
  fun _ _ _ _ => mem_univ _

theorem isFilter_inter {Δ₁ Δ₂ : Finset (PartialAssignment (Fin n))}
    (h₁ : IsFilter Δ₁) (h₂ : IsFilter Δ₂) : IsFilter (Δ₁ ∩ Δ₂) := fun _ _ hρ hext =>
  mem_inter.mpr ⟨h₁ (mem_inter.mp hρ).1 hext, h₂ (mem_inter.mp hρ).2 hext⟩

private theorem union_of_extends {ρ σ : PartialAssignment (Fin n)} (h : σ.Extends ρ) :
    union ρ σ = σ :=
  funext fun i => by cases hρ : ρ i <;> simp [union, hρ, h i]

private theorem update_none_extends {ρ σ : PartialAssignment (Fin n)} (h : σ.Extends ρ)
    (i : Fin n) :
    PartialAssignment.Extends (update σ i none) (update ρ i none) := fun k b hk =>
  have hki : k ≠ i := fun h' => Option.some_ne_none b ((h' ▸ hk).symm.trans (update_self i none ρ))
  (update_of_ne hki none σ).trans (h k b ((update_of_ne hki none ρ).symm.trans hk))

theorem simplifyRestrict_of_extends {ρ σ : PartialAssignment (Fin n)}
    (h : σ.Extends ρ) (φ : DMFormula n) :
    simplifyRestrict σ φ = simplifyRestrict σ (simplifyRestrict ρ φ) := by
  rw [simplifyRestrict_simplifyRestrict φ, union_of_extends h]

theorem isFilter_filter_simplifyRestrict_eq_const (φ : DMFormula n) (b : Bool) :
    IsFilter (Finset.univ.filter fun ρ => simplifyRestrict ρ φ = .const b) := fun _ _ hρ hext => by
  simp only [mem_filter, mem_univ, true_and] at hρ ⊢
  rw [simplifyRestrict_of_extends hext φ, hρ, simplifyRestrict_const]

/-- Lifting a set of restrictions (fixing `i` to `none`) back to a filter over all restrictions by
unrestricting coordinate `i`. -/
@[expose] def liftFilter (S : Finset (PartialAssignment (Fin n))) (i : Fin n) :
    Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun σ => update σ i none ∈ S

private theorem mem_liftFilter {S : Finset (PartialAssignment (Fin n))} {i : Fin n}
    {σ : PartialAssignment (Fin n)} :
    σ ∈ liftFilter S i ↔ update σ i none ∈ S := by
  simp only [liftFilter, mem_filter, mem_univ, true_and]

theorem isFilter_liftFilter_eq_lit {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ)
    (φ : DMFormula n) (i : Fin n) (neg : Bool) :
    IsFilter (liftFilter (Δ.filter fun ρ => simplifyRestrict ρ φ = .lit i neg) i) := by
  intro σ τ hσ hext
  simp only [mem_liftFilter, mem_filter] at hσ ⊢
  have hext' := update_none_extends hext i
  exact ⟨hΔ hσ.1 hext', by simp [simplifyRestrict_of_extends hext' φ, hσ.2]⟩

theorem eq_none_of_simplifyRestrict_eq_lit {ρ : PartialAssignment (Fin n)} {φ : DMFormula n}
    {i : Fin n} {neg : Bool} (h : simplifyRestrict ρ φ = .lit i neg) : ρ i = none :=
  PartialAssignment.mem_free.mp
    (mem_inter.mp (vars_simplifyRestrict_subset_free ρ φ (h ▸ mem_singleton_self i))).2

private theorem rpProb_eq_mul_liftFilter (p : ℝ) {i : Fin n}
    (T : Finset (PartialAssignment (Fin n))) (hT : ∀ ρ ∈ T, ρ i = none) :
    rpProb p T = p * rpProb p (liftFilter T i) := by
  have hupd (ρ : PartialAssignment (Fin n)) (x : Option Bool) :
      rpWeight p (update ρ i x) =
        rpCoordWeight p x * ∏ k ∈ univ.erase i, rpCoordWeight p (ρ k) := by
    rw [rpWeight, ← mul_prod_erase univ _ (mem_univ i), update_self]
    exact congrArg _ (prod_congr rfl fun k hk => congrArg _ (update_of_ne (ne_of_mem_erase hk) _ _))
  have hself {ρ : PartialAssignment (Fin n)} (hρ : ρ ∈ T) : update ρ i none = ρ :=
    hT ρ hρ ▸ update_eq_self i ρ
  have hbij : ∑ ρ ∈ T, ∑ x : Option Bool, rpWeight p (update ρ i x) =
      rpProb p (liftFilter T i) := by
    rw [rpProb, ← sum_product']
    refine sum_nbij' (fun px => update px.1 i px.2) (fun σ => (update σ i none, σ i))
      (fun px hpx => mem_liftFilter.mpr <|
        ((update_idem ..).trans (hself (mem_product.mp hpx).1)).symm ▸ (mem_product.mp hpx).1)
      (fun σ hσ => mem_product.mpr ⟨mem_liftFilter.mp hσ, mem_univ _⟩)
      (fun px hpx => Prod.ext ((update_idem ..).trans (hself (mem_product.mp hpx).1))
        (update_self ..))
      (fun _ _ => (update_idem ..).trans (update_eq_self ..)) (fun _ _ => rfl)
  rw [← hbij, mul_sum]
  refine sum_congr rfl fun ρ hρ => ?_
  simp_rw [hupd, ← sum_mul, sum_rpCoordWeight, one_mul]
  simpa only [hself hρ, rpCoordWeight] using hupd ρ none

/-- Conditioning on `S` (all having `ρ i = none`) gives the exact same conditional probability for a
coordinate-`i`-independent event `E` as conditioning on `liftFilter S i` whenever `0 < p`. -/
theorem rpCondProb_eq_liftFilter {p : ℝ} (hp0 : 0 < p)
    {E S : Finset (PartialAssignment (Fin n))} {i : Fin n}
    (hS : ∀ ρ ∈ S, ρ i = none)
    (hE : ∀ ρ x, update ρ i x ∈ E ↔ ρ ∈ E) :
    rpCondProb p E S = rpCondProb p E (liftFilter S i) := by
  have hlift : liftFilter (E ∩ S) i = E ∩ liftFilter S i :=
    ext fun σ => by simp only [mem_liftFilter, mem_inter, hE σ none]
  rw [rpCondProb_eq_div, rpCondProb_eq_div, rpProb_eq_mul_liftFilter p S hS,
    rpProb_eq_mul_liftFilter p (E ∩ S) fun ρ hρ => hS ρ (mem_inter.mp hρ).2,
    hlift, mul_div_mul_left _ _ hp0.ne']

end FiltersAndLifting

section ExtendedKW

variable {n : ℕ}

/-- Indexing type of leaves of a De Morgan formula `φ`. -/
@[expose, simp] def DMFormula.Leaf : DMFormula n → Type
  | .const _ => Empty
  | .lit _ _ => Unit
  | .and φ₁ φ₂ => φ₁.Leaf ⊕ φ₂.Leaf
  | .or φ₁ φ₂ => φ₁.Leaf ⊕ φ₂.Leaf

instance DMFormula.instFintypeLeaf : (φ : DMFormula n) → Fintype φ.Leaf
  | .const _ => inferInstanceAs (Fintype Empty)
  | .lit _ _ => inferInstanceAs (Fintype Unit)
  | .and φ₁ φ₂ => @instFintypeSum _ _ (instFintypeLeaf φ₁) (instFintypeLeaf φ₂)
  | .or φ₁ φ₂ => @instFintypeSum _ _ (instFintypeLeaf φ₁) (instFintypeLeaf φ₂)

instance DMFormula.instDecidableEqLeaf : (φ : DMFormula n) → DecidableEq φ.Leaf
  | .const _ => inferInstanceAs (DecidableEq Empty)
  | .lit _ _ => inferInstanceAs (DecidableEq Unit)
  | .and φ₁ φ₂ => @instDecidableEqSum _ _ (instDecidableEqLeaf φ₁) (instDecidableEqLeaf φ₂)
  | .or φ₁ φ₂ => @instDecidableEqSum _ _ (instDecidableEqLeaf φ₁) (instDecidableEqLeaf φ₂)

@[simp] theorem DMFormula.card_leaf (φ : DMFormula n) :
    Fintype.card φ.Leaf = φ.leafSize := by
  induction φ with
  | const _ | lit _ _ => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    exact Fintype.card_sum.trans (congrArg₂ (· + ·) ih₁ ih₂)

/-- Variable index at leaf `j`. -/
@[expose] def DMFormula.Leaf.var : {φ : DMFormula n} → φ.Leaf → Fin n
  | .const _, j => Empty.elim j
  | .lit i _, _ => i
  | .and _ _, .inl j₁ => j₁.var
  | .and _ _, .inr j₂ => j₂.var
  | .or _ _, .inl j₁ => j₁.var
  | .or _ _, .inr j₂ => j₂.var

/-- Negation bit at leaf `j` (`false` means `x_i`, `true` means `¬ x_i`). -/
@[expose] def DMFormula.Leaf.neg : {φ : DMFormula n} → φ.Leaf → Bool
  | .const _, j => Empty.elim j
  | .lit _ neg, _ => neg
  | .and _ _, .inl j₁ => j₁.neg
  | .and _ _, .inr j₂ => j₂.neg
  | .or _ _, .inl j₁ => j₁.neg
  | .or _ _, .inr j₂ => j₂.neg

/-- Left-hand Karchmer–Wigderson rectangle predicate for a 0-input `x` reaching leaf `j`. -/
@[expose] def inLeft : (φ : DMFormula n) → φ.Leaf → BitString n → Prop
  | .const _, j, _ => Empty.elim j
  | .lit i neg, _, x => (x i != neg) = false
  | .and φ₁ _, .inl j₁, x => inLeft φ₁ j₁ x
  | .and φ₁ φ₂, .inr j₂, x => φ₁.eval x = true ∧ inLeft φ₂ j₂ x
  | .or φ₁ φ₂, .inl j₁, x => inLeft φ₁ j₁ x ∧ φ₂.eval x = false
  | .or φ₁ φ₂, .inr j₂, x => φ₁.eval x = false ∧ inLeft φ₂ j₂ x

/-- Right-hand Karchmer–Wigderson rectangle predicate for a 1-input `y` reaching leaf `j`. -/
@[expose] def inRight : (φ : DMFormula n) → φ.Leaf → BitString n → Prop
  | .const _, j, _ => Empty.elim j
  | .lit i neg, _, y => (y i != neg) = true
  | .and φ₁ φ₂, .inl j₁, y => inRight φ₁ j₁ y ∧ φ₂.eval y = true
  | .and φ₁ φ₂, .inr j₂, y => φ₁.eval y = true ∧ inRight φ₂ j₂ y
  | .or φ₁ _, .inl j₁, y => inRight φ₁ j₁ y
  | .or φ₁ φ₂, .inr j₂, y => φ₁.eval y = false ∧ inRight φ₂ j₂ y

instance instDecidableInLeft :
    (φ : DMFormula n) → (j : φ.Leaf) → (x : BitString n) → Decidable (inLeft φ j x)
  | .const _, j, _ => Empty.elim j
  | .lit i neg, _, x => inferInstanceAs (Decidable ((x i != neg) = false))
  | .and φ₁ _, .inl j₁, x => instDecidableInLeft φ₁ j₁ x
  | .and _ φ₂, .inr j₂, x =>
    @instDecidableAnd _ _ inferInstance (instDecidableInLeft φ₂ j₂ x)
  | .or φ₁ _, .inl j₁, x =>
    @instDecidableAnd _ _ (instDecidableInLeft φ₁ j₁ x) inferInstance
  | .or _ φ₂, .inr j₂, x =>
    @instDecidableAnd _ _ inferInstance (instDecidableInLeft φ₂ j₂ x)

instance instDecidableInRight :
    (φ : DMFormula n) → (j : φ.Leaf) → (y : BitString n) → Decidable (inRight φ j y)
  | .const _, j, _ => Empty.elim j
  | .lit i neg, _, y => inferInstanceAs (Decidable ((y i != neg) = true))
  | .and φ₁ _, .inl j₁, y =>
    @instDecidableAnd _ _ (instDecidableInRight φ₁ j₁ y) inferInstance
  | .and _ φ₂, .inr j₂, y =>
    @instDecidableAnd _ _ inferInstance (instDecidableInRight φ₂ j₂ y)
  | .or φ₁ _, .inl j₁, y => instDecidableInRight φ₁ j₁ y
  | .or _ φ₂, .inr j₂, y =>
    @instDecidableAnd _ _ inferInstance (instDecidableInRight φ₂ j₂ y)

private theorem inSide_sound (side : Bool) {φ : DMFormula n} :
    ∀ {j : φ.Leaf} {x : BitString n},
      (if side then inRight φ j x else inLeft φ j x) →
        φ.eval x = side ∧ (x j.var != j.neg) = side := by
  induction φ with
  | const _ => exact fun {j} => j.elim
  | lit _ _ => cases side <;> exact fun h => ⟨h, h⟩
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    rintro (j₁ | j₂) x h <;> cases side
    all_goals first
      | exact (ih₁ h).imp_left fun h1 => by simp [h1]
      | exact (ih₁ h.1).imp_left fun h1 => by simp [h1, h.2]
      | exact (ih₂ h.2).imp_left fun h1 => by simp [h.1, h1]

private theorem kw_covering : ∀ {φ : DMFormula n} {x y : BitString n},
    φ.eval x = false → φ.eval y = true → ∃ j : φ.Leaf, inLeft φ j x ∧ inRight φ j y
  | .const _, _, _, hx, hy => by cases hx.symm.trans hy
  | .lit _ _, _, _, hx, hy => ⟨(), hx, hy⟩
  | .and φ₁ _, x, y, hx, hy => by
    simp only [DMFormula.eval_and, Bool.and_eq_true] at hx hy
    cases hx₁ : φ₁.eval x with
    | false => exact (kw_covering hx₁ hy.1).elim fun j₁ h => ⟨.inl j₁, h.1, h.2, hy.2⟩
    | true =>
      exact (kw_covering ((Bool.true_and _).symm.trans (hx₁ ▸ hx)) hy.2).elim fun j₂ h =>
        ⟨.inr j₂, ⟨hx₁, h.1⟩, hy.1, h.2⟩
  | .or φ₁ _, x, y, hx, hy => by
    simp only [DMFormula.eval_or, Bool.or_eq_false_iff] at hx hy
    cases hy₁ : φ₁.eval y with
    | true => exact (kw_covering hx.1 hy₁).elim fun j₁ h => ⟨.inl j₁, ⟨h.1, hx.2⟩, h.2⟩
    | false =>
      exact (kw_covering hx.2 ((Bool.false_or _).symm.trans (hy₁ ▸ hy))).elim fun j₂ h =>
        ⟨.inr j₂, ⟨hx.1, h.1⟩, hy₁, h.2⟩

private theorem kw_disjoint {φ : DMFormula n} :
    ∀ {j₁ j₂ : φ.Leaf} {x y : BitString n},
      inLeft φ j₁ x → inRight φ j₁ y → inLeft φ j₂ x → inRight φ j₂ y → j₁ = j₂ := by
  induction φ with
  | const _ => exact fun {j₁} => j₁.elim
  | lit _ _ => exact fun _ _ _ _ => rfl
  | and φ₁ _ ih₁ ih₂ | or φ₁ _ ih₁ ih₂ =>
    rintro (j₁ | j₁) (j₂ | j₂) _ _ hl1 hr1 hl2 hr2
    · first | exact congrArg Sum.inl (ih₁ hl1 hr1.1 hl2 hr2.1)
            | exact congrArg Sum.inl (ih₁ hl1.1 hr1 hl2.1 hr2)
    · first | cases (inSide_sound false (φ := φ₁) hl1).1.symm.trans hl2.1
            | cases (inSide_sound true (φ := φ₁) hr1).1.symm.trans hr2.1
    · first | cases (inSide_sound false (φ := φ₁) hl2).1.symm.trans hl1.1
            | cases (inSide_sound true (φ := φ₁) hr2).1.symm.trans hr1.1
    · exact congrArg Sum.inr (ih₂ hl1.2 hr1.2 hl2.2 hr2.2)

/-- Restrictions in `Δ` simplifying `φ` to `false`. -/
@[expose] def Aset (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    Finset (PartialAssignment (Fin n)) :=
  Δ.filter fun σ => simplifyRestrict σ φ = .const false

/-- Restrictions in `Δ` simplifying `φ` to `true`. -/
@[expose] def Bset (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    Finset (PartialAssignment (Fin n)) :=
  Δ.filter fun τ => simplifyRestrict τ φ = .const true

/-- Restrictions in `Δ` simplifying `φ` to leaf size `1`. -/
@[expose] def Cset (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    Finset (PartialAssignment (Fin n)) :=
  Δ.filter fun ρ => (simplifyRestrict ρ φ).leafSize = 1

/-- Sub-rectangle of `Aset φ Δ` routed to leaf `j`. -/
@[expose] def Aj (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) (j : φ.Leaf) :
    Finset (PartialAssignment (Fin n)) :=
  (Aset φ Δ).filter fun σ => inLeft φ j (σ.fill (fun _ => true))

/-- Sub-rectangle of `Bset φ Δ` routed to leaf `j`. -/
@[expose] def Bj (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) (j : φ.Leaf) :
    Finset (PartialAssignment (Fin n)) :=
  (Bset φ Δ).filter fun τ => inRight φ j (τ.fill (fun _ => true))

/-- Restrictions in `Cset φ Δ` whose KW witness pair `(ρ|_{x_j=neg}, ρ|_{x_j=!neg})` reaches
leaf `j`. -/
@[expose] def Cj (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) (j : φ.Leaf) :
    Finset (PartialAssignment (Fin n)) :=
  (Cset φ Δ).filter fun ρ =>
    simplifyRestrict ρ φ = .lit j.var j.neg ∧
    inLeft φ j (PartialAssignment.fill (update ρ j.var (some j.neg)) (fun _ => true)) ∧
    inRight φ j (PartialAssignment.fill (update ρ j.var (some (!j.neg))) (fun _ => true))

private theorem rpCondProb_filter_univ (p : ℝ) (P : PartialAssignment (Fin n) → Prop)
    [DecidablePred P] (Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p (univ.filter P) Δ = rpCondProb p (Δ.filter P) Δ := by
  rw [rpCondProb_eq_div, rpCondProb_eq_div, filter_inter, univ_inter,
    inter_eq_left.mpr (filter_subset _ _)]

theorem rpCondProb_Aset_univ (p : ℝ) (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p (Aset φ Finset.univ) Δ = rpCondProb p (Aset φ Δ) Δ :=
  rpCondProb_filter_univ p _ Δ

theorem rpCondProb_Bset_univ (p : ℝ) (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p (Bset φ Finset.univ) Δ = rpCondProb p (Bset φ Δ) Δ :=
  rpCondProb_filter_univ p _ Δ

theorem rpCondProb_Cset_univ (p : ℝ) (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    rpCondProb p (Cset φ Finset.univ) Δ = rpCondProb p (Cset φ Δ) Δ :=
  rpCondProb_filter_univ p _ Δ

theorem Aset_disjoint_Bset (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n))) :
    Disjoint (Aset φ Δ) (Bset φ Δ) :=
  disjoint_left.mpr fun _ hA hB => by
    simp only [Aset, Bset, mem_filter] at hA hB
    cases hA.2.symm.trans hB.2

/-- Sum of `rpProb p (Bj φ Δ j)` over all leaves `j` reaching `σ ∈ Aset` is at most
`rpProb p (Bset φ Δ) ≤ 1`. -/
theorem sum_rpProb_Bj_le_Bset_of_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ : DMFormula n) (Δ : Finset (PartialAssignment (Fin n)))
    (σ : PartialAssignment (Fin n)) :
    ∑ j ∈ (Finset.univ : Finset φ.Leaf).filter (fun j => σ ∈ Aj φ Δ j), rpProb p (Bj φ Δ j) ≤
      rpProb p (Bset φ Δ) := by
  have hdisj :
      ((univ : Finset φ.Leaf).filter (fun j => σ ∈ Aj φ Δ j) : Set φ.Leaf).PairwiseDisjoint
        (Bj φ Δ) := fun j₁ hj₁ j₂ hj₂ hne => disjoint_left.mpr fun τ hτ₁ hτ₂ => by
    simp only [mem_coe, mem_filter, mem_univ, true_and, Aj, Bj] at hj₁ hj₂ hτ₁ hτ₂
    exact hne (kw_disjoint hj₁.2 hτ₁.2 hj₂.2 hτ₂.2)
  simp_rw [rpProb]
  rw [← sum_biUnion hdisj]
  exact rpProb_mono hp0 hp1 (biUnion_subset.mpr fun _ _ => filter_subset _ _)

theorem sum_rpProb_filter_Aj_mul_Bj_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ : DMFormula n) (Δ T : Finset (PartialAssignment (Fin n)))
    (α : PartialAssignment (Fin n) → PartialAssignment (Fin n)) :
    ∑ j : φ.Leaf, rpProb p (T.filter (fun σ => α σ ∈ Aj φ Δ j)) * rpProb p (Bj φ Δ j) ≤
      rpProb p T * rpProb p (Bset φ Δ) := by
  have hswap :
      ∑ j : φ.Leaf, rpProb p (T.filter (fun σ => α σ ∈ Aj φ Δ j)) * rpProb p (Bj φ Δ j) =
        ∑ σ ∈ T, rpWeight p σ *
          ∑ j ∈ univ.filter (fun j : φ.Leaf => α σ ∈ Aj φ Δ j), rpProb p (Bj φ Δ j) := by
    trans ∑ j : φ.Leaf, ∑ σ ∈ T, if α σ ∈ Aj φ Δ j then rpWeight p σ * rpProb p (Bj φ Δ j) else 0
    · exact sum_congr rfl fun _ _ => by simp only [rpProb, sum_filter, sum_mul, ite_mul, zero_mul]
    · rw [sum_comm]
      exact sum_congr rfl fun _ _ => by simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [hswap, rpProb, sum_mul]
  exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
    (sum_rpProb_Bj_le_Bset_of_mem hp0 hp1 φ Δ (α σ)) (rpWeight_nonneg hp0 hp1 σ)

theorem sum_rpProb_Aj_inter_mul_Bj_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ : DMFormula n) (Δ T : Finset (PartialAssignment (Fin n))) :
    ∑ j : φ.Leaf, rpProb p (Aj φ Δ j ∩ T) * rpProb p (Bj φ Δ j) ≤
      rpProb p T * rpProb p (Bset φ Δ) := by
  simpa only [id_eq, filter_mem_eq_inter, inter_comm] using
    sum_rpProb_filter_Aj_mul_Bj_le hp0 hp1 φ Δ T id

private theorem simplifyRestrict_update_some_of_eq_lit {ρ : PartialAssignment (Fin n)}
    {φ : DMFormula n} {i : Fin n} {neg : Bool} (hlit : simplifyRestrict ρ φ = .lit i neg)
    (c : Bool) :
    simplifyRestrict (update ρ i (some c)) φ = .const (c != neg) := by
  have hext := (PartialAssignment.Extends.refl _).update_some
    (PartialAssignment.mem_free.mpr (eq_none_of_simplifyRestrict_eq_lit hlit)) c
  rw [simplifyRestrict_of_extends hext φ, hlit, simplifyRestrict_lit, update_self]

theorem mem_Cset_exists_leaf {φ : DMFormula n}
    {Δ : Finset (PartialAssignment (Fin n))} {ρ : PartialAssignment (Fin n)}
    (hρ : ρ ∈ Cset φ Δ) :
    ∃ j : φ.Leaf, ρ ∈ Cj φ Δ j := by
  obtain ⟨i, neg, hlit⟩ := (isConstOrNoConst_simplifyRestrict ρ φ).eq_lit_of_leafSize_eq_one
    (mem_filter.mp hρ).2
  have heval (c : Bool) :
      φ.eval (PartialAssignment.fill (update ρ i (some c)) (fun _ => true)) = (c != neg) :=
    (eval_simplifyRestrict ..).symm.trans
      (congrArg (fun ψ => ψ.eval fun _ => true) (simplifyRestrict_update_some_of_eq_lit hlit c))
  obtain ⟨j, hL, hR⟩ := kw_covering
    ((heval neg).trans (bne_self_eq_false neg)) ((heval (!neg)).trans (Bool.not_bne_self neg))
  have hjL := (inSide_sound false hL).2
  have hjR := (inSide_sound true hR).2
  simp only [PartialAssignment.fill_update] at hjL hjR
  have hji : j.var = i := by
    by_contra hne
    simp only [update_of_ne hne] at hjL hjR
    cases hjL.symm.trans hjR
  have hjneg : j.neg = neg :=
    (bne_eq_false_iff_eq.mp (by simpa only [hji, update_self] using hjL)).symm
  rw [← hji, ← hjneg] at hlit hL hR
  exact ⟨j, mem_filter.mpr ⟨hρ, hlit, hL, hR⟩⟩

theorem rpProb_le_qParam_mul_of_update {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (i : Fin n) {S T : Finset (PartialAssignment (Fin n))} (val : Bool)
    (hfree : ∀ ρ ∈ S, ρ i = none)
    (hsub : ∀ ρ ∈ S, update ρ i (some val) ∈ T) :
    rpProb p S ≤ qParam p * rpProb p T := by
  let f : PartialAssignment (Fin n) → PartialAssignment (Fin n) := fun ρ => update ρ i (some val)
  have hinj : Set.InjOn f ↑S := fun ρ₁ hρ₁ ρ₂ hρ₂ heq => by
    have h := congrArg (fun σ => update σ i none) heq
    rwa [update_idem, update_idem, update_eq_self_iff.mpr (hfree ρ₁ hρ₁).symm,
      update_eq_self_iff.mpr (hfree ρ₂ hρ₂).symm] at h
  have hsum : rpProb p S = qParam p * rpProb p (S.image f) := by
    rw [rpProb, rpProb, sum_image hinj, mul_sum]
    exact sum_congr rfl fun ρ hρ => rpWeight_eq_mul_update_some hp1.ne (hfree ρ hρ) val
  rw [hsum]
  exact mul_le_mul_of_nonneg_left (rpProb_mono hp0 hp1.le (image_subset_iff.mpr hsub))
    (qParam_nonneg hp0 hp1)

private theorem rpProb_Cj_le_qParam_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ) (j : φ.Leaf)
    (isRight : Bool) :
    rpProb p (Cj φ Δ j) ≤
      qParam p * rpProb p (if isRight then Bj φ Δ j else Aj φ Δ j) := by
  let c := if isRight then !j.neg else j.neg
  refine rpProb_le_qParam_mul_of_update hp0 hp1 j.var c
    (fun ρ hρ => eq_none_of_simplifyRestrict_eq_lit (mem_filter.mp hρ).2.1) fun ρ hρ => ?_
  rcases mem_filter.mp hρ with ⟨hC, hlit, hL, hR⟩
  have hext := (PartialAssignment.Extends.refl _).update_some
    (PartialAssignment.mem_free.mpr (eq_none_of_simplifyRestrict_eq_lit hlit)) c
  have hsr : simplifyRestrict (update ρ j.var (some c)) φ = .const isRight :=
    (simplifyRestrict_update_some_of_eq_lit hlit c).trans
      (by cases isRight <;> cases h : j.neg <;> simp [c, h])
  cases isRight <;> exact mem_filter.mpr ⟨mem_filter.mpr ⟨hΔ (mem_filter.mp hC).1 hext, hsr⟩, ‹_›⟩

theorem rpProb_Cj_le_qParam_mul_Bj {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ : DMFormula n} {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ) (j : φ.Leaf) :
    rpProb p (Cj φ Δ j) ≤ qParam p * rpProb p (Bj φ Δ j) :=
  rpProb_Cj_le_qParam_mul hp0 hp1 hΔ j true

private theorem rpProb_Cset_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ : DMFormula n}
    {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ) :
    rpProb p (Cset φ Δ) ≤
      qParam p * Real.sqrt ((φ.leafSize : ℝ) * rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) := by
  have hq := qParam_nonneg hp0 hp1
  have hC_sum : rpProb p (Cset φ Δ) ≤ ∑ j : φ.Leaf, rpProb p (Cj φ Δ j) :=
    (rpProb_mono hp0 hp1.le fun ρ hρ =>
      (mem_Cset_exists_leaf hρ).elim fun j hj => mem_biUnion.mpr ⟨j, mem_univ j, hj⟩).trans
      (rpProb_biUnion_le hp0 hp1.le univ _)
  have hcs : (∑ j : φ.Leaf, rpProb p (Cj φ Δ j)) ^ 2 ≤
      (φ.leafSize : ℝ) * ∑ j : φ.Leaf, (rpProb p (Cj φ Δ j)) ^ 2 := by
    simpa only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
      DMFormula.card_leaf] using
      sum_mul_sq_le_sq_mul_sq (univ : Finset φ.Leaf) (fun _ => (1 : ℝ)) (rpProb p <| Cj φ Δ ·)
  have hAj (j : φ.Leaf) : Aj φ Δ j ∩ Aset φ Δ = Aj φ Δ j := inter_eq_left.mpr (filter_subset _ _)
  have hsq : ∑ j : φ.Leaf, (rpProb p (Cj φ Δ j)) ^ 2 ≤
      (qParam p) ^ 2 * (rpProb p (Aset φ Δ) * rpProb p (Bset φ Δ)) :=
    (sum_le_sum fun j _ => by
      simpa only [sq, mul_mul_mul_comm, Bool.false_eq_true, ↓reduceIte] using mul_le_mul
        (rpProb_Cj_le_qParam_mul hp0 hp1 hΔ j false) (rpProb_Cj_le_qParam_mul_Bj hp0 hp1 hΔ j)
        (rpProb_nonneg hp0 hp1.le _) (mul_nonneg hq (rpProb_nonneg hp0 hp1.le _))).trans <|
      (mul_sum univ (fun j => rpProb p (Aj φ Δ j) * rpProb p (Bj φ Δ j))
        ((qParam p) ^ 2)).symm.trans_le <| mul_le_mul_of_nonneg_left
        (by simpa only [hAj] using sum_rpProb_Aj_inter_mul_Bj_le hp0 hp1.le φ Δ (Aset φ Δ))
        (sq_nonneg _)
  rw [← Real.sqrt_sq hq, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le <|
    ((pow_le_pow_left₀ (rpProb_nonneg hp0 hp1.le _) hC_sum 2).trans <|
      hcs.trans <| mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)).trans_eq ?_
  rw [mul_left_comm, mul_assoc]

/-- **Håstad (1998) Lemma 4.1:** Extended Khrapchenko / Karchmer–Wigderson bound for `Pr[L(φ|_ρ) =
1 | Δ]`. -/
theorem rpCondProb_leafSize_eq_one_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ : DMFormula n}
    {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ) :
    rpCondProb p (Cset φ Δ) Δ ≤
      qParam p * Real.sqrt ((φ.leafSize : ℝ) * rpCondProb p (Aset φ Δ) Δ *
        rpCondProb p (Bset φ Δ) Δ) := by
  have hD := rpProb_nonneg hp0 hp1.le Δ
  rw [rpCondProb_eq_div, rpCondProb_eq_div, rpCondProb_eq_div,
    inter_eq_left.mpr (show Cset φ Δ ⊆ Δ from filter_subset _ _),
    inter_eq_left.mpr (show Aset φ Δ ⊆ Δ from filter_subset _ _),
    inter_eq_left.mpr (show Bset φ Δ ⊆ Δ from filter_subset _ _),
    ← mul_div_assoc (φ.leafSize : ℝ), div_mul_div_comm, ← sq,
    Real.sqrt_div (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (rpProb_nonneg hp0 hp1.le _))
      (rpProb_nonneg hp0 hp1.le _)),
    Real.sqrt_sq hD, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (rpProb_Cset_le hp0 hp1 hΔ) hD

theorem rpCondProb_leafSize_eq_one_le_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {φ : DMFormula n}
    {Δ : Finset (PartialAssignment (Fin n))} (hΔ : IsFilter Δ) :
    rpCondProb p (Cset φ Δ) Δ ≤ qParam p * Real.sqrt (φ.leafSize : ℝ) / 2 := by
  set a := rpCondProb p (Aset φ Δ) Δ
  have hab : a * rpCondProb p (Bset φ Δ) Δ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr
      (rpCondProb_disjoint_add_le_one hp0 hp1.le (Aset_disjoint_Bset φ Δ) Δ))
      (rpCondProb_nonneg hp0 hp1.le _ _)).trans <|
      sub_nonneg.mp <| (show (1 : ℝ) / 4 - a * (1 - a) = (a - 1 / 2) ^ 2 by ring) ▸ sq_nonneg _
  have hsq : (φ.leafSize : ℝ) * a * rpCondProb p (Bset φ Δ) Δ ≤ (φ.leafSize : ℝ) / 4 := by
    rw [mul_assoc, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _)
  refine (rpCondProb_leafSize_eq_one_le hp0 hp1 hΔ).trans <|
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (qParam_nonneg hp0 hp1)).trans_eq ?_
  rw [Real.sqrt_div (Nat.cast_nonneg _), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq zero_le_two, mul_div_assoc]

end ExtendedKW

end Cslib.Circuits.Formula.Hastad
