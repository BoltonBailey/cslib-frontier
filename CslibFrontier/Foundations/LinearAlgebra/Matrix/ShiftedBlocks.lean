/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CutRank
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cut rank of shifted copies of one quadratic form

A permutation for each row determines the column in which each bit participates.
All columns may use the same matrix. Restricting a cut to each column gives a
lower bound on polar rank by summing the polar ranks of the individual copies.

For each column the rows of a fixed cut are sampled independently, with possibly
different inclusion probabilities. Their expected number is the size of the cut
divided by the column count. Hoeffding bounds the additive imbalance, and a
multiplicative Chernoff lower tail sharpens the row-shift loss for sparse cuts.
A union bound allows arbitrary dependence between different columns.

## Main definitions

* `Cslib.ForMathlib.Matrix.shiftedBlocks` copies a matrix across columns with per-row column
  permutations.

## Main results

* `Cslib.ForMathlib.Matrix.sum_cutRank_le_shiftedBlocks` sums the polar ranks of the copies.
* `Cslib.ForMathlib.Matrix.ncard_bad_shiftedBlocks_le` amplifies a rank estimate on small cuts.
* `Cslib.ForMathlib.Matrix.ncard_bad_shiftedBlocks_mul_le` gives a multiplicative sparse-cut
  variant.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Set

/-- Row classes supported on disjoint column classes contribute additively to rank. -/
private theorem sum_blockRank_le_of_labels {ι κ α K : Type*} [Field K] [Finite κ]
    (M : Matrix ι κ K) (X : Set ι) (Y : Set κ) (f : ι → α) (g : κ → α)
    (h : ∀ i ∈ X, ∀ j ∈ Y, f i ≠ g j → M i j = 0) (s : Finset α) :
    ∑ a ∈ s, M.blockRank {i | i ∈ X ∧ f i = a} Y ≤ M.blockRank X Y := by
  classical
  refine (Finset.induction_on (motive := fun t =>
      ∑ a ∈ t, M.blockRank {i | i ∈ X ∧ f i = a} Y ≤ M.blockRank {i | i ∈ X ∧ f i ∈ t} Y)
    s (by simp) fun a t ha ih => ?_).trans (M.blockRank_mono_left Y fun _ hi => hi.1)
  rw [Finset.sum_insert ha]
  exact (Nat.add_le_add_left ih _).trans (M.add_blockRank_le_of_disjoint
    (T₁ := {j | g j = a}) (T₂ := {j | g j ∈ t})
    (fun _ hi => ⟨hi.1, Finset.mem_insert.mpr (.inl hi.2)⟩)
    (fun _ hi => ⟨hi.1, Finset.mem_insert_of_mem hi.2⟩)
    (disjoint_left.mpr fun _ h1 h2 => ha (h1 ▸ h2))
    (fun i hi j hj hn => h i hi.1 j hj fun e => hn (e.symm.trans hi.2))
    (fun i hi j hj hn =>
      h i hi.1 j hj fun e => hn (show g j ∈ t from e ▸ (show f i ∈ t from hi.2))))

/-- Copy a matrix across columns, after permuting column labels separately for each row. -/
@[expose] def shiftedBlocks {ι α K : Type*} [Zero K] [DecidableEq α]
    (M : Matrix ι ι K) (p : ι → Equiv.Perm α) :
    Matrix (ι × α) (ι × α) K :=
  Matrix.of fun i j => if p i.1 i.2 = p j.1 j.2 then M i.1 j.1 else 0

section Rank

variable {ι α K : Type*} [Field K] [Fintype α] [Finite ι] [DecidableEq α]

/-- Every column contributes its entire polar cut rank, even if the same matrix
is reused in all columns. -/
theorem sum_cutRank_le_shiftedBlocks (M : Matrix ι ι K) (p : ι → Equiv.Perm α)
    (X : Set (ι × α)) :
    ∑ a, (M + Mᵀ).cutRank {i | (i, (p i).symm a) ∈ X} ≤
      (shiftedBlocks M p + (shiftedBlocks M p)ᵀ).cutRank X := by
  let A := shiftedBlocks M p + (shiftedBlocks M p)ᵀ
  refine (Finset.sum_le_sum fun a _ => ?_).trans
    (sum_blockRank_le_of_labels A X Xᶜ (fun i => p i.1 i.2) (fun i => p i.1 i.2)
      (fun _ _ _ _ hne => by simp [A, shiftedBlocks, hne, Ne.symm hne]) Finset.univ)
  let e (i : ι) := (i, (p i).symm a)
  have he : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  have hm : A.submatrix e e = M + Mᵀ := Matrix.ext fun i j => by simp [A, shiftedBlocks, e]
  rw [cutRank, ← hm, blockRank_submatrix A he he]
  exact A.blockRank_mono (fun _ ⟨i, hi, h⟩ => h ▸ ⟨hi, (p i).apply_symm_apply a⟩)
    (fun _ ⟨_, hi, h⟩ => h ▸ hi)

end Rank

/-! ## Rank loss for a random shift in each row -/

variable {α β K : Type*} [Fintype α] [Fintype β] [Field K] {m : ℕ}

private theorem indicator_sum_eq_ncard {ι : Type*} [Fintype ι] (P : ι → Prop)
    [DecidablePred P] :
    (∑ i, if P i then (1 : ℝ) else 0) = {i | P i}.ncard := by
  rw [Finset.sum_boole, ← Set.toFinset_ofPred, Set.toFinset_card, Set.fintypeCard_eq_ncard]

private theorem ncard_bad_product {ι : Type*} [Fintype ι] (A : Set ι)
    (P : ι → β → Prop) {p q : ℝ} (hq : 0 ≤ q)
    (hA : (A.ncard : ℝ) ≤ Fintype.card ι * p)
    (hP : ∀ i ∉ A, ({b | P i b}.ncard : ℝ) ≤ Fintype.card β * q) :
    ({x : ι × β | P x.1 x.2}.ncard : ℝ) ≤ Fintype.card (ι × β) * (p + q) := by
  classical
  rw [← indicator_sum_eq_ncard, Fintype.sum_prod_type]
  simp_rw [indicator_sum_eq_ncard]
  refine (Finset.sum_le_sum (g := fun i => (if i ∈ A then (1 : ℝ) else 0) * Fintype.card β +
      Fintype.card β * q) fun i _ => ?_).trans ?_
  · split_ifs with hi
    · exact (Nat.cast_le.mpr ((Set.ncard_le_card _).trans_eq Nat.card_eq_fintype_card)).trans
        (by simpa only [one_mul] using le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hq))
    · simpa only [zero_mul, zero_add] using hP i hi
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, indicator_sum_eq_ncard, Set.ofPred_mem_eq,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
    exact (add_le_add_left (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)) _).trans_eq (by ring)

private theorem good_fiber_size (X : Set (Fin m × α)) [Nonempty α] {γ : ℝ} {u : ℕ}
    (hX : (u + m * γ) * Fintype.card α ≤ X.ncard)
    (hY : (u + m * γ) * Fintype.card α ≤ Xᶜ.ncard) (Y : Set (Fin m))
    (h : ¬(m : ℝ) * γ ≤ |(Y.ncard : ℝ) - X.ncard / (Fintype.card α : ℝ)|) :
    u ≤ Y.ncard ∧ u ≤ Yᶜ.ncard := by
  have hc : (0 : ℝ) < Fintype.card α := by positivity
  have hm : (Y.ncard : ℝ) + Yᶜ.ncard = m := by
    exact_mod_cast (ncard_add_ncard_compl Y).trans (Nat.card_fin m)
  have hs : (X.ncard : ℝ) / Fintype.card α + Xᶜ.ncard / Fintype.card α = m := by
    rw [← add_div, show (X.ncard : ℝ) + Xᶜ.ncard = m * Fintype.card α by
      exact_mod_cast (ncard_add_ncard_compl X).trans (by simp), mul_div_cancel_right₀ _ hc.ne']
  obtain ⟨hl, hr⟩ := abs_lt.mp (lt_of_not_ge h)
  exact ⟨by exact_mod_cast (by linarith [(le_div_iff₀ hc).mpr hX] : (u : ℝ) ≤ Y.ncard),
    by exact_mod_cast (by linarith [(le_div_iff₀ hc).mpr hY] : (u : ℝ) ≤ Yᶜ.ncard)⟩

private theorem ncard_small_side (M : β → Matrix (Fin m) (Fin m) K) (r u : ℕ) (δ : ℝ)
    (h : ∀ Y : Set (Fin m), u ≤ Y.ncard → Y.ncard ≤ m / 2 →
      ({z | (M z + (M z)ᵀ).cutRank Y < r}.ncard : ℝ) ≤ Fintype.card β * δ)
    (Y : Set (Fin m)) (hl : u ≤ Y.ncard) (hr : u ≤ Yᶜ.ncard) :
    ({z | (M z + (M z)ᵀ).cutRank Y < r}.ncard : ℝ) ≤ Fintype.card β * δ := by
  by_cases hu : Y.ncard ≤ m / 2
  · exact h Y hl hu
  have hc : Y.ncard + Yᶜ.ncard = m := (ncard_add_ncard_compl Y).trans (Nat.card_fin m)
  simpa only [(Matrix.isSymm_add_transpose_self _).cutRank_compl Y] using h Yᶜ hr (by omega)

section NonemptyShift

variable [Nonempty α]

open Cslib.Probability.PMF in
private theorem mean_hit_count (X : Set (Fin m × α)) [DecidablePred (· ∈ X)] (e : α ≃ α) :
    (∑ i, ∑ a, ((uniformOfFintype α) a).toReal * (if (i, e a) ∈ X then (1 : ℝ) else 0)) =
      (X.ncard : ℝ) / Fintype.card α := by
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum]
  simp_rw [show ∀ i : Fin m, (∑ a, if (i, e a) ∈ X then (1 : ℝ) else 0) =
    ∑ a, if (i, a) ∈ X then (1 : ℝ) else 0 from
      fun i => e.sum_comp fun a => if (i, a) ∈ X then 1 else 0]
  rw [← Fintype.sum_prod_type (fun u => if u ∈ X then (1 : ℝ) else 0),
    indicator_sum_eq_ncard, Set.ofPred_mem_eq, div_eq_inv_mul]

open Cslib.Probability.PMF in
private theorem ncard_shift_deviation (X : Set (Fin m × α)) (e : α ≃ α)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ({s : Fin m → α | (m : ℝ) * γ ≤
      |({i | (i, e (s i)) ∈ X}.ncard : ℝ) - X.ncard / (Fintype.card α : ℝ)|}.ncard : ℝ) ≤
      Fintype.card (Fin m → α) * (2 * Real.exp (-2 * m * γ ^ 2)) := by
  classical
  have h := pi_sum_abs_sub_mean_ge_card_mul (fun _ : Fin m => uniformOfFintype α)
    (fun (i : Fin m) a => if (i, e a) ∈ X then (1 : ℝ) else 0)
    (fun _ _ _ => by split_ifs <;> simp) hγ
  simp only [Fintype.card_fin, indicator_sum_eq_ncard, mean_hit_count X e, pi_uniformOfFintype] at h
  rw [← Set.fintypeCard_eq_ncard, ← Set.toFinset_card, Set.toFinset_ofPred]
  exact card_filter_univ_le_of_toOuterMeasure_uniformOfFintype_le _ h

open Cslib.Probability.PMF in
/-- Multiplicative lower tail for independently shifted rows. If a uniformly
shifted column is expected to meet `X` at least `2 * v` times, fewer than `v`
hits occur for at most an `exp (-v / 4)` fraction of all row shifts. Unlike the
additive deviation bound, the exponent is linear in the sparse mean. -/
private theorem ncard_shift_low_le (X : Set (Fin m × α)) (e : α ≃ α) (v : ℕ)
    (hX : 2 * v * Fintype.card α ≤ X.ncard) :
    ({s : Fin m → α | {i | (i, e (s i)) ∈ X}.ncard < v}.ncard : ℝ) ≤
      Fintype.card (Fin m → α) * Real.exp (-(v : ℝ) / 4) := by
  classical
  have hmean : (2 * v : ℝ) ≤
      ∑ i, ∑ a, ((uniformOfFintype α) a).toReal * (if (i, e a) ∈ X then (1 : ℝ) else 0) := by
    rw [mean_hit_count X e, le_div_iff₀ (by positivity)]
    exact_mod_cast hX
  have htail := pi_sum_le_one_sub_mul (fun _ : Fin m => uniformOfFintype α)
    (fun (i : Fin m) a => if (i, e a) ∈ X then (1 : ℝ) else 0)
    (fun _ _ _ => by split_ifs <;> simp) hmean (δ := (2 : ℝ)⁻¹) (by positivity)
  have hsub : {s : Fin m → α | {i | (i, e (s i)) ∈ X}.ncard < v} ⊆
      {s | (∑ i, if (i, e (s i)) ∈ X then (1 : ℝ) else 0) ≤ (1 - (2 : ℝ)⁻¹) * (2 * v : ℝ)} :=
    fun s hs => show (∑ i, if (i, e (s i)) ∈ X then (1 : ℝ) else 0) ≤ _ from
      (indicator_sum_eq_ncard fun i => (i, e (s i)) ∈ X).symm ▸
        (Nat.cast_le.mpr hs.le).trans_eq (by ring)
  rw [← Set.fintypeCard_eq_ncard]
  simpa [Fintype.card_fun] using card_filter_pi_le_of_toOuterMeasure_le
    (fun s : Fin m → α => {i | (i, e (s i)) ∈ X}.ncard < v)
    ((toOuterMeasure_toReal_mono _ hsub).trans (htail.trans_eq (congrArg Real.exp (by ring))))

end NonemptyShift

private theorem ncard_bad_shiftedBlocks_of_bad_shifts [DecidableEq α]
    (M : β → Matrix (Fin m) (Fin m) K) (p : α → Equiv.Perm α)
    (hp : ∀ a, Function.Bijective fun b => (p b).symm a)
    (X : Set (Fin m × α)) {δ ε : ℝ} (r u : ℕ)
    (hX : (u : ℝ) * Fintype.card α ≤ X.ncard)
    (hY : (u : ℝ) * Fintype.card α ≤ Xᶜ.ncard)
    (h : ∀ Y : Set (Fin m), u ≤ Y.ncard → Y.ncard ≤ m / 2 →
      ({z | (M z + (M z)ᵀ).cutRank Y < r}.ncard : ℝ) ≤ Fintype.card β * δ)
    (hbad : ∀ [Nonempty α] (e : α ≃ α), ∃ A : Set (Fin m → α),
      (A.ncard : ℝ) ≤ Fintype.card (Fin m → α) * ε ∧
      ∀ s ∉ A, u ≤ {i | (i, e (s i)) ∈ X}.ncard ∧ u ≤ {i | (i, e (s i)) ∈ X}ᶜ.ncard) :
    ({w : (Fin m → α) × β |
      let A := shiftedBlocks (M w.2) (p ∘ w.1)
      (A + Aᵀ).cutRank X < Fintype.card α * r}.ncard : ℝ) ≤
        Fintype.card ((Fin m → α) × β) * (Fintype.card α * (ε + δ)) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp [Fintype.card_eq_zero]
  rcases isEmpty_or_nonempty β with hβ | hβ
  · simp [Set.eq_empty_of_isEmpty, Fintype.card_eq_zero]
  have h2u : 2 * u ≤ m := by
    have hXtot : (X.ncard : ℝ) + Xᶜ.ncard = m * Fintype.card α := by
      exact_mod_cast (ncard_add_ncard_compl X).trans (by simp)
    exact_mod_cast le_of_mul_le_mul_right
      (by linarith : (2 : ℝ) * u * Fintype.card α ≤ m * Fintype.card α) (by positivity)
  have hYcard : (Set.range (Fin.castLE (by omega : u ≤ m))).ncard = u := by
    rw [Set.ncard_range_of_injective (Fin.castLE_injective _), Nat.card_fin]
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_right
    ((Nat.cast_nonneg _).trans (h _ hYcard.ge (by omega))) (by positivity)
  let B (a : α) := {w : (Fin m → α) × β |
    (M w.2 + (M w.2)ᵀ).cutRank {i | (i, (p (w.1 i)).symm a) ∈ X} < r}
  have hu : {w : (Fin m → α) × β | let A := shiftedBlocks (M w.2) (p ∘ w.1)
      (A + Aᵀ).cutRank X < Fintype.card α * r} ⊆ ⋃ a, B a := fun w hw => by
    by_contra hn
    refine not_le_of_gt hw (((Finset.sum_le_sum fun a _ =>
      le_of_not_gt fun ha => hn (mem_iUnion.mpr ⟨a, ha⟩)).trans' (by simp)).trans
        (sum_cutRank_le_shiftedBlocks (M w.2) (p ∘ w.1) X))
  refine (Nat.cast_le.mpr ((ncard_le_ncard hu).trans (ncard_iUnion_le_of_fintype B))).trans ?_
  rw [Nat.cast_sum]
  refine (Finset.sum_le_sum fun a _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm])
  obtain ⟨A, hA, hgood⟩ := hbad (Equiv.ofBijective _ (hp a))
  exact ncard_bad_product (ι := Fin m → α) (β := β) A
    (fun s z => (M z + (M z)ᵀ).cutRank {i | (i, (p (s i)).symm a) ∈ X} < r) hδ hA
    fun s hs => (hgood s hs).elim (ncard_small_side M r u δ h _)

/-- Reuse one seed across randomly permuted columns. Each column label must have a
uniform preimage when the permutation parameter is uniform. If every cut with
smaller side at least `u` has rank at least `r` except with probability `δ`, rank
scales by the number of columns. The additional error comes from row sampling. -/
theorem ncard_bad_shiftedBlocks_le [DecidableEq α]
    (M : β → Matrix (Fin m) (Fin m) K)
    (p : α → Equiv.Perm α) (hp : ∀ a, Function.Bijective fun b => (p b).symm a)
    (X : Set (Fin m × α)) {γ δ : ℝ} (hγ : 0 ≤ γ) (r u : ℕ)
    (hX : (u + m * γ) * Fintype.card α ≤ X.ncard)
    (hY : (u + m * γ) * Fintype.card α ≤ Xᶜ.ncard)
    (h : ∀ Y : Set (Fin m), u ≤ Y.ncard → Y.ncard ≤ m / 2 →
      ({z | (M z + (M z)ᵀ).cutRank Y < r}.ncard : ℝ) ≤ Fintype.card β * δ) :
    ({w : (Fin m → α) × β |
      let A := shiftedBlocks (M w.2) (p ∘ w.1)
      (A + Aᵀ).cutRank X < Fintype.card α * r}.ncard : ℝ) ≤
        Fintype.card ((Fin m → α) × β) *
          (Fintype.card α * (2 * Real.exp (-2 * m * γ ^ 2) + δ)) :=
  ncard_bad_shiftedBlocks_of_bad_shifts M p hp X r u
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Nat.cast_nonneg _)).trans hX)
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Nat.cast_nonneg _)).trans hY)
    h fun e => ⟨_, ncard_shift_deviation X e hγ, fun _ => good_fiber_size X hX hY _⟩

/-- Multiplicative variant of `ncard_bad_shiftedBlocks_le`. Requiring expected
intersection at least `2 * u` on each side gives error `2 * exp (-u / 4)`,
which is sharper than additive Hoeffding for sparse cuts. -/
theorem ncard_bad_shiftedBlocks_mul_le [DecidableEq α]
    (M : β → Matrix (Fin m) (Fin m) K)
    (p : α → Equiv.Perm α) (hp : ∀ a, Function.Bijective fun b => (p b).symm a)
    (X : Set (Fin m × α)) {δ : ℝ} (r u : ℕ)
    (hX : 2 * u * Fintype.card α ≤ X.ncard)
    (hY : 2 * u * Fintype.card α ≤ Xᶜ.ncard)
    (h : ∀ Y : Set (Fin m), u ≤ Y.ncard → Y.ncard ≤ m / 2 →
      ({z | (M z + (M z)ᵀ).cutRank Y < r}.ncard : ℝ) ≤ Fintype.card β * δ) :
    ({w : (Fin m → α) × β |
      let A := shiftedBlocks (M w.2) (p ∘ w.1)
      (A + Aᵀ).cutRank X < Fintype.card α * r}.ncard : ℝ) ≤
        Fintype.card ((Fin m → α) × β) *
          (Fintype.card α * (2 * Real.exp (-(u : ℝ) / 4) + δ)) :=
  ncard_bad_shiftedBlocks_of_bad_shifts M p hp X r u
    (by exact_mod_cast (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left u two_pos)).trans hX)
    (by exact_mod_cast (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left u two_pos)).trans hY)
    h fun e => ⟨{s | {i | (i, e (s i)) ∈ X}.ncard < u} ∪ {s | {i | (i, e (s i)) ∈ Xᶜ}.ncard < u},
      ((Nat.cast_le.mpr (ncard_union_le _ _)).trans_eq (Nat.cast_add _ _)).trans
        (by linarith [ncard_shift_low_le X e u hX, ncard_shift_low_le Xᶜ e u hY]),
      fun _ hs => ⟨Nat.le_of_not_gt (hs ∘ .inl), Nat.le_of_not_gt (hs ∘ .inr)⟩⟩

end Cslib.ForMathlib.Matrix
