/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SetFamily.LYM
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Foundations.Data.Fintype.AgreeOn
import CslibFrontier.Tactic.LinarithCast

/-!
# Erdős–Littlewood–Offord anti-concentration inequality

This module formalizes Erdős's Sperner-antichain proof of the Littlewood–Offord anti-concentration
inequality for Boolean linear forms `∑ i : ι, a i * (w i).toNat`, together with the real central
binomial upper bound `(m.choose (m / 2) : ℝ) ≤ 2 ^ m / √(m + 1)` and the reciprocal
square-root rank sum bound `∑ i ∈ S, 1 / √(#{j ∈ S | |a i| ≤ |a j|}) ≤ 2 * √(#S)` used in the
Kane–Williams random restriction lemmas for linear threshold functions (Milestone 3 of
[#2347](https://github.com/cslib-community/cslib-frontier/issues/2347)).

The primary source is [Erdos1945], Theorem 1, printed p. 898: for `n` real coefficients of
absolute value at least one, at most `n.choose (n / 2)` sign sums lie in an open interval of
length two. For `δ > 0`, put `ε i = 2 * (w i).toNat - 1` and `x i = a i / δ`; then
`∑ i, ε i * x i = (2 * ∑ i, a i * (w i).toNat - ∑ i, a i) / δ`.
Thus an open interval of width `δ` for Boolean sums corresponds to an open interval of length
two for sign sums. The Lean statement uses the more general condition that every pair of
accepted sums differs by less than `δ`, proved by the same Sperner argument. This includes
half-open intervals `[t, t + δ)`: each pair has distance less than `δ`, although their diameter
is `δ`. Subset versions fix the complementary coordinates and count the resulting fibers.

## References

* [P. Erdős, *On a lemma of Littlewood and Offord*][Erdos1945], Theorem 1, p. 898.
-/

@[expose] public section

namespace Cslib.Combinatorics.LittlewoodOfford

open Finset Real

/-! ### Central binomial upper bound over `ℝ` -/

/-- Over `ℝ`, `(m.choose (m / 2) : ℝ) ≤ (2 : ℝ) ^ m / Real.sqrt (m + 1)` for all `m : ℕ`. -/
theorem choose_half_le_two_pow_div_sqrt (m : ℕ) :
    (m.choose (m / 2) : ℝ) ≤ (2 : ℝ) ^ m / Real.sqrt (m + 1) := by
  rw [le_div_iff₀ (by positivity), ← sq_le_sq₀ (by positivity) (by positivity),
    mul_pow, Real.sq_sqrt (by positivity), pow_right_comm, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact_mod_cast Cslib.choose_half_sq_mul_le m

/-! ### Erdős–Littlewood–Offord anti-concentration via Sperner's theorem -/

/-- Sign-normalized subset equivalence `(ι → Bool) ≃ Finset ι` sending `w` to the set of
coordinates `i` where `w i` aligns with the sign of `a i` (`w i = decide (0 ≤ a i)`). -/
noncomputable def signNormalizedSetEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    (ι → Bool) ≃ Finset ι where
  toFun w := univ.filter fun i => w i == decide (0 ≤ a i)
  invFun T i := if i ∈ T then decide (0 ≤ a i) else !decide (0 ≤ a i)
  left_inv w := by
    funext i; simp only [mem_filter, mem_univ, true_and]
    cases w i <;> cases decide (0 ≤ a i) <;> rfl
  right_inv T := by
    ext i; simp only [mem_filter, mem_univ, true_and]
    by_cases hi : i ∈ T <;> simp [hi]

/-- Under `signNormalizedSetEquiv a`, the Boolean linear form `∑ i, a i * (w i).toNat` decomposes
into `(∑ i with a i < 0, a i) + ∑ i ∈ signNormalizedSetEquiv a w, |a i|`. -/
theorem sum_bool_eq_neg_sum_add_sum_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (w : ι → Bool) :
    (∑ i : ι, a i * (w i).toNat) =
      (∑ i : ι, if a i < 0 then a i else 0) +
        ∑ i ∈ signNormalizedSetEquiv a w, |a i| := by
  rw [signNormalizedSetEquiv, Equiv.coe_fn_mk, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_or_gt 0 (a i) with ha | ha
  · cases w i <;> simp [ha, not_lt.mpr ha, abs_of_nonneg ha]
  · cases w i <;> simp [not_le.mpr ha, ha, abs_of_neg ha]

/-- **Full-support Erdős–Littlewood–Offord inequality**: if `|a i| ≥ δ` for all `i : ι` and `P` has
the property that every pair of its points differs by less than `δ`
(`∀ x y, P x → P y → |x - y| < δ`), then at most
`(Fintype.card ι).choose (Fintype.card ι / 2)` Boolean vectors `w : ι → Bool` satisfy
`P (∑ i, a i * (w i).toNat)`. -/
theorem card_filter_sum_bool_le_choose_of_forall_le_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {δ : ℝ} (P : ℝ → Prop) [DecidablePred P]
    (hδ : ∀ i : ι, δ ≤ |a i|) (hP : ∀ x y, P x → P y → |x - y| < δ) :
    #{w : ι → Bool | P (∑ i : ι, a i * (w i).toNat)} ≤
      (Fintype.card ι).choose (Fintype.card ι / 2) := by
  rw [← card_map (signNormalizedSetEquiv a).toEmbedding]
  refine IsAntichain.sperner fun T₁ hT₁ T₂ hT₂ hne hsub => ?_
  simp only [mem_coe, mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply] at hT₁ hT₂
  obtain ⟨w₁, hw₁, rfl⟩ := hT₁
  obtain ⟨w₂, hw₂, rfl⟩ := hT₂
  obtain ⟨i₀, hi₀₂, hi₀₁⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hsub hne)
  rw [sum_bool_eq_neg_sum_add_sum_abs] at hw₁ hw₂
  have hsplit := sum_sdiff hsub (f := fun i => |a i|)
  linarith [hδ i₀, single_le_sum (fun i _ => abs_nonneg (a i)) (mem_sdiff.mpr ⟨hi₀₂, hi₀₁⟩),
    (le_abs_self _).trans_lt (hP _ _ hw₂ hw₁)]

/-- **Erdős–Littlewood–Offord inequality on a subset `S : Finset ι`**: if `|a i| ≥ δ` for all
`i ∈ S` and every pair of points satisfying `P` differs by less than `δ`, then at most
`2 ^ (Fintype.card ι - #S) * (#S).choose (#S / 2)` Boolean vectors `w : ι → Bool` satisfy
`P (∑ i, a i * (w i).toNat)`. -/
theorem card_filter_sum_bool_le_of_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (S : Finset ι) {δ : ℝ} (P : ℝ → Prop) [DecidablePred P]
    (hδ : ∀ i ∈ S, δ ≤ |a i|) (hP : ∀ x y, P x → P y → |x - y| < δ) :
    #{w : ι → Bool | P (∑ i : ι, a i * (w i).toNat)} ≤
      2 ^ (Fintype.card ι - #S) * (#S).choose (#S / 2) := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Bool)
  rw [card_filter, ← e.symm.sum_comp, Fintype.sum_prod_type_right]
  refine (sum_le_sum (g := fun _ => (#S).choose (#S / 2)) fun v _ => ?_).trans_eq
    (by simp [Fintype.card_subtype_compl])
  have hsum (u : S → Bool) : (∑ i : ι, a i * (e.symm (u, v) i).toNat) =
      (∑ i : S, a i.val * (u i).toNat) + ∑ i : {i // i ∉ S}, a i.val * (v i).toNat := by
    rw [← sum_add_sum_compl S, sum_subtype S (fun _ => Iff.rfl),
      sum_subtype Sᶜ (fun _ => mem_compl)]
    congr 1 <;> refine sum_congr rfl fun i _ => ?_ <;> simp [e, i.property]
  simp_rw [hsum, ← card_filter]
  simpa [Fintype.card_coe] using card_filter_sum_bool_le_choose_of_forall_le_abs
    (fun i : S => a i.val) (fun x => P (x + ∑ i : {i // i ∉ S}, a i.val * (v i).toNat))
    (fun i => hδ i.val i.property) fun x y hx hy => by
      simpa [add_sub_add_right_eq_sub] using hP _ _ hx hy

/-- **Quantitative Erdős–Littlewood–Offord bound over `ℝ`**: if `|a i| ≥ δ` for all `i ∈ S` and
every pair of points satisfying `P` differs by less than `δ`, then
`(#{w : ι → Bool | P (∑ i, a i * (w i).toNat)} : ℝ) ≤
  (2 : ℝ) ^ Fintype.card ι / Real.sqrt (#S + 1)`. -/
theorem card_filter_sum_bool_le_two_pow_div_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (S : Finset ι) {δ : ℝ} (P : ℝ → Prop) [DecidablePred P]
    (hδ : ∀ i ∈ S, δ ≤ |a i|) (hP : ∀ x y, P x → P y → |x - y| < δ) :
    (#{w : ι → Bool | P (∑ i : ι, a i * (w i).toNat)} : ℝ) ≤
      (2 : ℝ) ^ Fintype.card ι / Real.sqrt (#S + 1) := by
  refine (Nat.cast_le.mpr (card_filter_sum_bool_le_of_subset a S P hδ hP)).trans ?_
  push_cast
  refine (mul_le_mul_of_nonneg_left (choose_half_le_two_pow_div_sqrt #S)
    (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, ← pow_add, Nat.sub_add_cancel (card_le_univ S)]

/-- **Half-open interval Littlewood–Offord bound**: for any half-open interval `[c, c + δ)` with
`|a i| ≥ δ` for all `i ∈ S`,
`(#{w : ι → Bool | c ≤ ∑ i, a i * (w i).toNat ∧ ∑ i, a i * (w i).toNat < c + δ} : ℝ) ≤
  (2 : ℝ) ^ Fintype.card ι / Real.sqrt (#S + 1)`. -/
theorem card_filter_sum_bool_Ico_le_two_pow_div_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (S : Finset ι) (c : ℝ) {δ : ℝ}
    (hδ : ∀ i ∈ S, δ ≤ |a i|) :
    (#{w : ι → Bool | c ≤ ∑ i : ι, a i * (w i).toNat ∧ ∑ i : ι, a i * (w i).toNat < c + δ} : ℝ) ≤
      (2 : ℝ) ^ Fintype.card ι / Real.sqrt (#S + 1) :=
  card_filter_sum_bool_le_two_pow_div_sqrt a S (fun x => c ≤ x ∧ x < c + δ) hδ
    fun _ _ _ _ => abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Covering a half-open interval `[c₀ - ∑ i ∈ T, δ i, c₀)` by `#T` half-open subintervals of
lengths `δ i`: if every half-open interval `[c, c + δ i)` for `i ∈ T` contains at most `M i`
elements of `univ : Finset α`, then `[c₀ - ∑ i ∈ T, δ i, c₀)` contains at most `∑ i ∈ T, M i`
elements. -/
theorem card_filter_Ico_sum_le {α ι : Type*} [Fintype α]
    (g : α → ℝ) (T : Finset ι) (δ M : ι → ℝ)
    (hM : ∀ i ∈ T, ∀ c : ℝ, (#{x : α | c ≤ g x ∧ g x < c + δ i} : ℝ) ≤ M i) (c₀ : ℝ) :
    (#{x : α | c₀ - (∑ i ∈ T, δ i) ≤ g x ∧ g x < c₀} : ℝ) ≤ ∑ i ∈ T, M i := by
  classical
  induction T using Finset.induction_on generalizing c₀ with
  | empty =>
    rw [sum_empty, sum_empty, filter_false_of_mem fun _ _ h => not_lt.mpr (sub_zero c₀ ▸ h.1) h.2]
    simp
  | @insert i₀ s hi₀ ih =>
    rw [sum_insert hi₀, sum_insert hi₀]
    have hsub : univ.filter (fun x : α => c₀ - (δ i₀ + ∑ i ∈ s, δ i) ≤ g x ∧ g x < c₀) ⊆
        univ.filter (fun x : α => c₀ - δ i₀ ≤ g x ∧ g x < c₀) ∪
          univ.filter (fun x : α => (c₀ - δ i₀) - (∑ i ∈ s, δ i) ≤ g x ∧ g x < c₀ - δ i₀) :=
      fun x hx => by
        simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
        grind
    cast_linarith [(card_le_card hsub).trans (card_union_le _ _),
      show (#{x : α | c₀ - δ i₀ ≤ g x ∧ g x < c₀} : ℝ) ≤ M i₀ by
        simpa [sub_add_cancel] using hM i₀ (mem_insert_self i₀ s) (c₀ - δ i₀),
      ih (fun i hi => hM i (mem_insert_of_mem hi)) (c₀ - δ i₀)]

/-! ### Reciprocal square-root rank sum bound -/

/-- For every `n ≥ 1`, `1 / Real.sqrt n + 2 * Real.sqrt (n - 1 : ℕ) ≤ 2 * Real.sqrt n`. -/
theorem one_div_sqrt_add_two_mul_sqrt_sub_one_le {n : ℕ} (hn : 1 ≤ n) :
    1 / Real.sqrt n + 2 * Real.sqrt (n - 1 : ℕ) ≤ 2 * Real.sqrt n := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  rw [Nat.cast_sub hn, Nat.cast_one, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt n - Real.sqrt (n - 1)),
    Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity), Real.sq_sqrt (show (0 : ℝ) ≤ n - 1 by linarith)]

/-- **Reciprocal square-root rank sum bound**: for any finite set `S : Finset ι` and weights
`a : ι → ℝ`, summing `1 / √(#{j ∈ S | |a i| ≤ |a j|})` over `i ∈ S` is at most `2 * √(#S)`. -/
theorem sum_one_div_sqrt_card_ge_le {ι : Type*} (S : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ S, (1 : ℝ) / Real.sqrt (#{j ∈ S | |a i| ≤ |a j|})) ≤ 2 * Real.sqrt #S := by
  classical
  induction hn : #S generalizing S with
  | zero => simp [card_eq_zero.mp hn]
  | succ m ih =>
    obtain ⟨i₀, hi₀S, hmin⟩ := S.exists_min_image (|a ·|) (card_pos.mp (by omega))
    rw [← add_sum_erase _ _ hi₀S, filter_true_of_mem hmin, hn]
    have hstep : 1 / Real.sqrt (m + 1 : ℕ) + 2 * Real.sqrt (m : ℕ) ≤ 2 * Real.sqrt (m + 1 : ℕ) := by
      simpa using one_div_sqrt_add_two_mul_sqrt_sub_one_le (Nat.succ_pos m)
    refine le_trans (add_le_add le_rfl ((sum_le_sum fun i hi => ?_).trans
      (ih (S.erase i₀) (by simp [card_erase_of_mem hi₀S, hn])))) hstep
    have : 0 < #{j ∈ S.erase i₀ | |a i| ≤ |a j|} := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, le_rfl⟩⟩
    gcongr
    exact erase_subset i₀ S

/-! ### Block-partition live sets and marginal frequencies -/

/-- For any coordinate `j₀ : κ` and target value `t₀ : τ`, the number of functions `σ : κ → τ`
with `σ j₀ = t₀` times `Fintype.card τ` equals `Fintype.card (κ → τ)`. -/
theorem card_filter_eval_eq {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (j₀ : κ) (t₀ : τ) :
    #{σ : κ → τ | σ j₀ = t₀} * Fintype.card τ = Fintype.card (κ → τ) := by
  have h := Cslib.ForMathlib.Fintype.card_filter_forall_mem_eq ({j₀} : Finset κ) (fun _ => t₀)
  simp only [mem_singleton, forall_eq, card_compl, card_singleton] at h
  rw [h, Fintype.card_fun, ← pow_succ,
    Nat.sub_add_cancel (by simpa only [card_singleton] using card_le_univ ({j₀} : Finset κ))]

/-- For any distinct coordinates `j₁ ≠ j₂` in `κ` and target values `t₁, t₂ : τ`, the number of
functions `σ : κ → τ` with `σ j₁ = t₁ ∧ σ j₂ = t₂` times `(Fintype.card τ) ^ 2` equals
`Fintype.card (κ → τ)`. -/
theorem card_filter_eval_eq_and_eval_eq {κ τ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ] {j₁ j₂ : κ} (hne : j₁ ≠ j₂) (t₁ t₂ : τ) :
    #{σ : κ → τ | σ j₁ = t₁ ∧ σ j₂ = t₂} * (Fintype.card τ) ^ 2 = Fintype.card (κ → τ) := by
  have h := Cslib.ForMathlib.Fintype.card_filter_forall_mem_eq ({j₁, j₂} : Finset κ)
    (fun j => if j = j₁ then t₁ else t₂)
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, card_compl, card_pair hne,
    hne.symm, ↓reduceIte] at h
  rw [h, Fintype.card_fun, ← pow_add,
    Nat.sub_add_cancel (by simpa only [card_pair hne] using card_le_univ ({j₁, j₂} : Finset κ))]

/-- The live coordinate set `{blockVar j (σ j) | j : κ}` obtained by selecting one element
`σ j : τ` from each block `j : κ`. -/
def blockLiveSet {κ τ ι : Type*} [Fintype κ] [DecidableEq ι] (blockVar : κ → τ → ι)
    (σ : κ → τ) : Finset ι :=
  univ.image fun j : κ => blockVar j (σ j)

@[simp]
theorem mem_blockLiveSet {κ τ ι : Type*} [Fintype κ] [DecidableEq ι] (blockVar : κ → τ → ι)
    (σ : κ → τ) (i : ι) :
    i ∈ blockLiveSet blockVar σ ↔ ∃ j : κ, blockVar j (σ j) = i := by
  simp [blockLiveSet]

private lemma mem_blockLiveSet_of_inj {κ τ ι : Type*} [Fintype κ] [DecidableEq ι]
    {blockVar : κ → τ → ι}
    (hinj : ∀ j₁ t₁ j₂ t₂, blockVar j₁ t₁ = blockVar j₂ t₂ → j₁ = j₂ ∧ t₁ = t₂)
    {σ : κ → τ} {j₀ : κ} {t₀ : τ} (h : blockVar j₀ t₀ ∈ blockLiveSet blockVar σ) :
    σ j₀ = t₀ := by
  obtain ⟨j, hj⟩ := (mem_blockLiveSet ..).mp h
  rcases hinj j (σ j) j₀ t₀ hj with ⟨rfl, h'⟩
  exact h'

/-- When `blockVar : κ → τ → ι` is injective across blocks and slots, each coordinate `i : ι`
belongs to `blockLiveSet blockVar σ` for at most `(1 / |τ|) * |κ → τ|` choices of `σ : κ → τ`. -/
theorem card_mem_blockLiveSet_le {κ τ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype τ] [Nonempty τ] [DecidableEq ι] (blockVar : κ → τ → ι)
    (hinj : ∀ j₁ t₁ j₂ t₂, blockVar j₁ t₁ = blockVar j₂ t₂ → j₁ = j₂ ∧ t₁ = t₂) (i : ι) :
    (#{σ : κ → τ | i ∈ blockLiveSet blockVar σ} : ℝ) ≤
      (1 / (Fintype.card τ : ℝ)) * (Fintype.card (κ → τ) : ℝ) := by
  classical
  rcases eq_empty_or_nonempty (univ.filter fun σ : κ → τ => i ∈ blockLiveSet blockVar σ)
    with h | ⟨σ₀, hσ₀⟩
  · rw [h, card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨j₀, rfl⟩ := (mem_blockLiveSet ..).mp (mem_filter.mp hσ₀).2
    rw [one_div_mul_eq_div, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    exact_mod_cast (Nat.mul_le_mul_right _ (card_le_card fun σ hσ =>
      mem_filter.mpr ⟨mem_univ _, mem_blockLiveSet_of_inj hinj (mem_filter.mp hσ).2⟩)).trans_eq
      (card_filter_eval_eq j₀ (σ₀ j₀))

/-- When `blockVar : κ → τ → ι` is injective across blocks and slots, any two distinct coordinates
`i₁ ≠ i₂` jointly belong to `blockLiveSet blockVar σ` for at most `(1 / |τ|) ^ 2 * |κ → τ|`
choices of `σ : κ → τ`. -/
theorem card_mem_and_mem_blockLiveSet_le {κ τ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype τ] [Nonempty τ] [DecidableEq ι] (blockVar : κ → τ → ι)
    (hinj : ∀ j₁ t₁ j₂ t₂, blockVar j₁ t₁ = blockVar j₂ t₂ → j₁ = j₂ ∧ t₁ = t₂)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) :
    (#{σ : κ → τ | i₁ ∈ blockLiveSet blockVar σ ∧ i₂ ∈ blockLiveSet blockVar σ} : ℝ) ≤
      (1 / (Fintype.card τ : ℝ)) ^ 2 * (Fintype.card (κ → τ) : ℝ) := by
  classical
  rcases eq_empty_or_nonempty
      (univ.filter fun σ : κ → τ => i₁ ∈ blockLiveSet blockVar σ ∧ i₂ ∈ blockLiveSet blockVar σ)
    with h | ⟨σ₀, hσ₀⟩
  · rw [h, card_empty, Nat.cast_zero]
    positivity
  · simp only [mem_filter, mem_univ, true_and, mem_blockLiveSet] at hσ₀
    obtain ⟨⟨j₁, rfl⟩, ⟨j₂, rfl⟩⟩ := hσ₀
    rw [one_div_pow, one_div_mul_eq_div,
      le_div_iff₀ (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2)]
    norm_cast
    refine (Nat.mul_le_mul_right _ (card_le_card fun σ hσ => ?_)).trans_eq
      (card_filter_eval_eq_and_eval_eq (fun (h : j₁ = j₂) => hne (h ▸ rfl)) (σ₀ j₁) (σ₀ j₂))
    exact mem_filter.mpr ⟨mem_univ _, mem_blockLiveSet_of_inj hinj (mem_filter.mp hσ).2.1,
      mem_blockLiveSet_of_inj hinj (mem_filter.mp hσ).2.2⟩

end Cslib.Combinatorics.LittlewoodOfford
