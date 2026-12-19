/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Fin

/-!
# Coordinate Norms, Sparsity, Best `s`-Term Error, and Shell Inequalities

Strictly zero-`Complex` (`assert_not_exists Complex`) coordinate norms (`l1Norm`, `l2NormSq`,
`l2Norm`), support restriction (`restrictSupport`), sparsity (`IsSparse`), best `s`-term `ℓ₁`
error (`bestSparseErrL1`), dominant top-`s` support (`topSupport`), Stechkin's sharp `1 / (2 √s)`
tail bound (`l2Norm_compl_topSupport_le`), and shell-partitioning `ℓ₂`-to-`ℓ₁` inequalities
(`exists_shell_partition_l2_sum_le`) on `Fin N → ℝ` ([FoucartRauhut2013]).

## References

* [FoucartRauhut2013]
-/

assert_not_exists Complex

public section

namespace Cslib.CompressedSensing

open Finset
open scoped BigOperators

open scoped Classical in
/-- Support `{j : Fin N | x j ≠ 0}` of a real vector `x : Fin N → ℝ`. -/
@[expose] noncomputable def supportSet {N : ℕ} (x : Fin N → ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun j => x j ≠ 0

/-- A vector `x : Fin N → ℝ` is `s`-sparse if it vanishes outside a set of size at most `s`. -/
@[expose] def IsSparse {N : ℕ} (s : ℕ) (x : Fin N → ℝ) : Prop :=
  ∃ S : Finset (Fin N), S.card ≤ s ∧ ∀ j : Fin N, j ∉ S → x j = 0

/-- The zero vector is `s`-sparse for every sparsity level `s`. -/
theorem isSparse_zero {N s : ℕ} : IsSparse s (0 : Fin N → ℝ) :=
  ⟨∅, Nat.zero_le s, fun _ _ => rfl⟩

/-- Coordinate restriction of `x : Fin N → ℝ` to a subset `S : Finset (Fin N)`. -/
@[expose] noncomputable def restrictSupport {N : ℕ} (S : Finset (Fin N))
    (x : Fin N → ℝ) : Fin N → ℝ :=
  fun j => if j ∈ S then x j else 0

/-- The unnormalized coordinate `ℓ₁` norm `∑ j, |x j|` on `Fin N → ℝ`. -/
@[expose] noncomputable def l1Norm {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, |x j|

/-- The squared coordinate `ℓ₂` norm `∑ j, x j ^ 2` on `Fin N → ℝ`. -/
@[expose] noncomputable def l2NormSq {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, x j ^ 2

/-- The Euclidean `ℓ₂` norm `√(∑ j, x j ^ 2)` on `Fin N → ℝ`. -/
@[expose] noncomputable def l2Norm {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  Real.sqrt (l2NormSq x)

/-- Best `s`-sparse `ℓ₁` approximation error `σ_s(x)₁ = min_{|S| ≤ s} ∑_{j ∉ S} |x j|`. -/
@[expose] noncomputable def bestSparseErrL1 {N : ℕ} (s : ℕ) (x : Fin N → ℝ) : ℝ :=
  ((Finset.univ : Finset (Finset (Fin N))).filter fun S => S.card ≤ s).inf'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, Nat.zero_le s⟩⟩
    fun S => ∑ j ∈ Sᶜ, |x j|

/-- The coordinate `ℓ₁` norm is nonnegative. -/
theorem l1Norm_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The coordinate `ℓ₁` norm vanishes if and only if the vector is zero. -/
theorem l1Norm_eq_zero_iff {N : ℕ} (x : Fin N → ℝ) : l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _]
  simp only [Finset.mem_univ, abs_eq_zero, true_implies, funext_iff, Pi.zero_apply]

/-- Negation preserves the coordinate `ℓ₁` norm. -/
theorem l1Norm_neg {N : ℕ} (x : Fin N → ℝ) : l1Norm (-x) = l1Norm x := by
  simp only [l1Norm, Pi.neg_apply, abs_neg]

/-- The `ℓ₁` norm of `restrictSupport S x` is the sum of `|x j|` over `S`. -/
theorem l1Norm_restrictSupport_eq {N : ℕ} (S : Finset (Fin N)) (x : Fin N → ℝ) :
    l1Norm (restrictSupport S x) = ∑ j ∈ S, |x j| := by
  simp only [l1Norm, restrictSupport, apply_ite abs, abs_zero, Finset.sum_ite_mem,
    Finset.univ_inter]

/-- Splitting the coordinate `ℓ₁` norm across a support `S` and its complement `Sᶜ`. -/
theorem l1Norm_split {N : ℕ} (S : Finset (Fin N)) (x : Fin N → ℝ) :
    l1Norm (restrictSupport S x) + l1Norm (restrictSupport Sᶜ x) = l1Norm x := by
  rw [l1Norm_restrictSupport_eq, l1Norm_restrictSupport_eq, l1Norm, Finset.sum_add_sum_compl]

/-- Restricting a vector to a subset `S` does not increase its coordinate `ℓ₁` norm. -/
theorem l1Norm_restrictSupport_le {N : ℕ} (S : Finset (Fin N)) (x : Fin N → ℝ) :
    l1Norm (restrictSupport S x) ≤ l1Norm x := by
  linarith [l1Norm_split S x, l1Norm_nonneg (restrictSupport Sᶜ x)]

/-- The squared coordinate `ℓ₂` norm is nonnegative. -/
theorem l2NormSq_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ l2NormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The coordinate `ℓ₂` norm is nonnegative. -/
theorem l2Norm_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ l2Norm x :=
  Real.sqrt_nonneg _

/-- Squaring `l2Norm x` recovers `l2NormSq x`. -/
theorem l2Norm_sq {N : ℕ} (x : Fin N → ℝ) : l2Norm x ^ 2 = l2NormSq x :=
  Real.sq_sqrt (l2NormSq_nonneg x)

/-- The squared `ℓ₂` norm of `restrictSupport S x` is the sum of `x j ^ 2` over `S`. -/
theorem l2NormSq_restrictSupport_eq {N : ℕ} (S : Finset (Fin N)) (x : Fin N → ℝ) :
    l2NormSq (restrictSupport S x) = ∑ j ∈ S, x j ^ 2 := by
  simp only [l2NormSq, restrictSupport, ite_pow, zero_pow two_ne_zero, Finset.sum_ite_mem,
    Finset.univ_inter]

/-- The squared coordinate `ℓ₂` norm vanishes if and only if the vector is zero. -/
theorem l2NormSq_eq_zero_iff {N : ℕ} (x : Fin N → ℝ) : l2NormSq x = 0 ↔ x = 0 := by
  rw [l2NormSq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp only [Finset.mem_univ, sq_eq_zero_iff, true_implies, funext_iff, Pi.zero_apply]

/-- The coordinate `ℓ₂` norm vanishes if and only if the vector is zero. -/
theorem l2Norm_eq_zero_iff {N : ℕ} (x : Fin N → ℝ) : l2Norm x = 0 ↔ x = 0 := by
  rw [l2Norm, Real.sqrt_eq_zero (l2NormSq_nonneg x), l2NormSq_eq_zero_iff]

/-- Finite-sum Cauchy–Schwarz inequality in square-root form. -/
theorem abs_sum_mul_le_sqrt {α : Type*} (S : Finset α) (a b : α → ℝ) :
    |∑ i ∈ S, a i * b i| ≤ Real.sqrt (∑ i ∈ S, a i ^ 2) * Real.sqrt (∑ i ∈ S, b i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq S a b

/-- Triangle inequality for the coordinate `ℓ₂` norm. -/
theorem l2Norm_add_le {N : ℕ} (x y : Fin N → ℝ) :
    l2Norm (x + y) ≤ l2Norm x + l2Norm y := by
  have hinner : ∑ i : Fin N, x i * y i ≤ l2Norm x * l2Norm y :=
    (le_abs_self _).trans (abs_sum_mul_le_sqrt Finset.univ x y)
  have hexp : l2NormSq (x + y) = l2NormSq x + l2NormSq y + 2 * ∑ i : Fin N, x i * y i := by
    sum_ring [l2NormSq, Pi.add_apply]
  exact Real.sqrt_le_iff.mpr
    ⟨add_nonneg (l2Norm_nonneg x) (l2Norm_nonneg y), by nlinarith [l2Norm_sq x, l2Norm_sq y]⟩

/-- Negation preserves the coordinate `ℓ₂` norm. -/
theorem l2Norm_neg {N : ℕ} (x : Fin N → ℝ) : l2Norm (-x) = l2Norm x := by
  simp only [l2Norm, l2NormSq, Pi.neg_apply, neg_sq]

/-- Subadditivity of the coordinate `ℓ₂` norm under subtraction. -/
theorem l2Norm_sub_le_add {N : ℕ} (x y : Fin N → ℝ) :
    l2Norm (x - y) ≤ l2Norm x + l2Norm y := by
  rw [sub_eq_add_neg, ← l2Norm_neg y]
  exact l2Norm_add_le x (-y)

/-- A vector `x` is `s`-sparse if and only if its support has cardinality at most `s`. -/
theorem isSparse_iff_card_supportSet_le {N s : ℕ} (x : Fin N → ℝ) :
    IsSparse s x ↔ (supportSet x).card ≤ s := by
  classical
  refine ⟨fun ⟨S, hS, h0⟩ => (Finset.card_le_card fun j hj => ?_).trans hS,
    fun h => ⟨supportSet x, h, fun j hj => by simpa only [supportSet, Finset.mem_filter,
      Finset.mem_univ, true_and, not_not] using hj⟩⟩
  exact by_contra fun hnot => (Finset.mem_filter.mp hj).2 (h0 j hnot)

/-- The best `s`-sparse `ℓ₁` approximation error is bounded by `‖x - z‖₁` for every `s`-sparse
`z`. -/
theorem bestSparseErrL1_le_l1Norm_sub {N s : ℕ} (x z : Fin N → ℝ) (hz : IsSparse s z) :
    bestSparseErrL1 s x ≤ l1Norm (x - z) := by
  obtain ⟨S, hS, h0⟩ := hz
  refine (Finset.inf'_le (fun T => ∑ j ∈ Tᶜ, |x j|)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)).trans ?_
  have heq : ∑ j ∈ Sᶜ, |x j| = l1Norm (restrictSupport Sᶜ (x - z)) := by
    rw [l1Norm_restrictSupport_eq]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Pi.sub_apply, h0 j (Finset.mem_compl.mp hj), sub_zero]
  exact heq.le.trans (l1Norm_restrictSupport_le Sᶜ (x - z))

/-- The best `s`-sparse `ℓ₁` error vanishes if and only if `x` is `s`-sparse. -/
theorem bestSparseErrL1_eq_zero_iff {N s : ℕ} (x : Fin N → ℝ) :
    bestSparseErrL1 s x = 0 ↔ IsSparse s x := by
  constructor
  · intro h0
    let F : Finset (Finset (Fin N)) :=
      (Finset.univ : Finset (Finset (Fin N))).filter fun T => T.card ≤ s
    obtain ⟨S, hSmem, hSeq⟩ := Finset.exists_mem_eq_inf'
      (s := F) ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, Nat.zero_le s⟩⟩
      (fun T => ∑ j ∈ Tᶜ, |x j|)
    refine ⟨S, (Finset.mem_filter.mp hSmem).2, fun j hj => abs_eq_zero.mp ?_⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp (hSeq.symm.trans h0) j
      (Finset.mem_compl.mpr hj)
  · intro hx
    have hle := bestSparseErrL1_le_l1Norm_sub x x hx
    rw [sub_self, (l1Norm_eq_zero_iff 0).mpr rfl] at hle
    exact le_antisymm hle
      (Finset.le_inf' _ _ fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

private lemma sum_le_of_dominant {α : Type*} [DecidableEq α] {R T S : Finset α}
    (hSR : S ⊆ R) (hcard : S.card ≤ T.card)
    {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) (hdom : ∀ i ∈ T, ∀ j ∈ R \ T, g j ≤ g i) :
    ∑ j ∈ S, g j ≤ ∑ i ∈ T, g i := by
  have hS : ∑ j ∈ S, g j = ∑ j ∈ S \ T, g j + ∑ j ∈ S ∩ T, g j := by
    rw [← Finset.sum_union (disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have hT : ∑ i ∈ T, g i = ∑ i ∈ T \ S, g i + ∑ i ∈ S ∩ T, g i := by
    rw [Finset.inter_comm S T, ← Finset.sum_union (disjoint_sdiff_inter T S),
      Finset.sdiff_union_inter]
  rw [hS, hT]
  refine add_le_add ?_ le_rfl
  rcases (S \ T).eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.sum_empty]
    exact Finset.sum_nonneg fun _ _ => hg _
  · obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (S \ T) g hne
    have hcard_diff : (S \ T).card ≤ (T \ S).card := by finset_card
    have hj₀RT : j₀ ∈ R \ T := Finset.mem_sdiff.mpr
      ⟨hSR (Finset.mem_sdiff.mp hj₀).1, (Finset.mem_sdiff.mp hj₀).2⟩
    calc ∑ j ∈ S \ T, g j
        ≤ (S \ T).card • g j₀ := Finset.sum_le_card_nsmul _ _ _ hmax
      _ ≤ (T \ S).card • g j₀ := by
          simp only [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_diff) (hg j₀)
      _ ≤ ∑ i ∈ T \ S, g i :=
          Finset.card_nsmul_le_sum _ _ _ fun i hi => hdom i (Finset.mem_sdiff.mp hi).1 j₀ hj₀RT

private lemma exists_dominant_subset {α : Type*} [DecidableEq α] (s : ℕ) (R : Finset α)
    (g : α → ℝ) :
    ∃ A : Finset α, A ⊆ R ∧ A.card = min s R.card ∧
      ∀ i ∈ A, ∀ j ∈ R \ A, g j ≤ g i := by
  obtain ⟨A₀, hA₀sub, hA₀card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right s R.card)
  obtain ⟨A, hAmem, hAmax⟩ := Finset.exists_max_image (R.powersetCard (min s R.card))
    (fun B => ∑ k ∈ B, g k) ⟨A₀, Finset.mem_powersetCard.mpr ⟨hA₀sub, hA₀card⟩⟩
  obtain ⟨hAR, hAcard⟩ := Finset.mem_powersetCard.mp hAmem
  refine ⟨A, hAR, hAcard, fun i hi j hj => ?_⟩
  obtain ⟨hjR, hjnotA⟩ := Finset.mem_sdiff.mp hj
  let A' : Finset α := insert j (A.erase i)
  have hjnotE : j ∉ A.erase i := fun h => hjnotA (Finset.mem_of_mem_erase h)
  have hA'card : A'.card = min s R.card := by
    dsimp only [A']
    finset_card
  have hle := hAmax A' (Finset.mem_powersetCard.mpr
    ⟨Finset.insert_subset hjR ((Finset.erase_subset i A).trans hAR), hA'card⟩)
  rw [Finset.sum_insert hjnotE, ← Finset.add_sum_erase A g hi] at hle
  linarith

private lemma exists_topSupport {N : ℕ} (s : ℕ) (x : Fin N → ℝ) :
    ∃ T : Finset (Fin N), T.card = min s N ∧
      (∀ i ∈ T, ∀ j ∈ Tᶜ, |x j| ≤ |x i|) ∧
      bestSparseErrL1 s x = l1Norm (restrictSupport Tᶜ x) ∧
      ∀ S : Finset (Fin N), S.card ≤ s →
        l2Norm (restrictSupport S x) ≤ l2Norm (restrictSupport T x) := by
  obtain ⟨T, _, hTcard0, hdom0⟩ := exists_dominant_subset s (Finset.univ : Finset (Fin N))
    (fun j => |x j|)
  have hTcard : T.card = min s N := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hTcard0
  have hScard_le : ∀ S : Finset (Fin N), S.card ≤ s → S.card ≤ T.card := fun S hS =>
    hTcard.symm ▸ le_min hS (by simpa only [Fintype.card_fin] using Finset.card_le_univ S)
  refine ⟨T, hTcard, fun i hi j hj =>
    hdom0 i hi j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.mem_compl.mp hj⟩), ?_, ?_⟩
  · rw [l1Norm_restrictSupport_eq]
    refine le_antisymm
      (Finset.inf'_le (fun S => ∑ j ∈ Sᶜ, |x j|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ T, by omega⟩))
      (Finset.le_inf' _ _ fun S hSmem => ?_)
    have hsumS := sum_le_of_dominant (Finset.subset_univ S)
      (hScard_le S (Finset.mem_filter.mp hSmem).2) (fun _ => abs_nonneg _) hdom0
    linarith [Finset.sum_add_sum_compl S (fun j => |x j|),
      Finset.sum_add_sum_compl T (fun j => |x j|)]
  · intro S hS
    refine Real.sqrt_le_sqrt ?_
    rw [l2NormSq_restrictSupport_eq, l2NormSq_restrictSupport_eq]
    refine sum_le_of_dominant (Finset.subset_univ S) (hScard_le S hS)
      (fun _ => sq_nonneg _) fun i hi j hj => ?_
    have hji := hdom0 i hi j hj
    nlinarith [sq_abs (x j), sq_abs (x i), abs_nonneg (x j), abs_nonneg (x i)]

/-- Canonical top-`s` dominant support of `x : Fin N → ℝ`. -/
noncomputable def topSupport {N : ℕ} (s : ℕ) (x : Fin N → ℝ) : Finset (Fin N) :=
  (exists_topSupport s x).choose

/-- Defining properties of `topSupport s x`: cardinality `min s N`, coordinatewise dominance over
its complement, realization of `bestSparseErrL1 s x`, and `ℓ₂`-maximality among sets of size at
most `s`. -/
theorem topSupport_spec {N : ℕ} (s : ℕ) (x : Fin N → ℝ) :
    (topSupport s x).card = min s N ∧
      (∀ i ∈ topSupport s x, ∀ j ∈ (topSupport s x)ᶜ, |x j| ≤ |x i|) ∧
      bestSparseErrL1 s x = l1Norm (restrictSupport (topSupport s x)ᶜ x) ∧
      ∀ S : Finset (Fin N), S.card ≤ s →
        l2Norm (restrictSupport S x) ≤ l2Norm (restrictSupport (topSupport s x) x) :=
  (exists_topSupport s x).choose_spec

private lemma le_l1Norm_div_of_dom {N s : ℕ} (hs : 1 ≤ s) (v : Fin N → ℝ)
    {A : Finset (Fin N)} (hA : A.card = s) {r : ℝ} (hdom : ∀ i ∈ A, r ≤ |v i|) :
    r ≤ l1Norm (restrictSupport A v) / s := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hs), l1Norm_restrictSupport_eq, mul_comm, ← hA, ← nsmul_eq_mul]
  exact Finset.card_nsmul_le_sum A _ r hdom

/-- **Stechkin sharp `1 / (2 √s)` tail bound** outside `topSupport s v`, for `s ≥ 1`
([FoucartRauhut2013]). -/
theorem l2Norm_compl_topSupport_le {N s : ℕ} (hs : 1 ≤ s) (v : Fin N → ℝ) :
    l2Norm (restrictSupport (topSupport s v)ᶜ v) ≤ l1Norm v / (2 * Real.sqrt s) := by
  obtain ⟨hTcard, hdom, _, _⟩ := topSupport_spec s v
  set T := topSupport s v
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  by_cases hTc : Tᶜ = ∅
  · rw [hTc, l2Norm, l2NormSq_restrictSupport_eq, Finset.sum_empty, Real.sqrt_zero]
    exact div_nonneg (l1Norm_nonneg v) (by positivity)
  · have hTs : T.card = s := by
      have hpos : 0 < Tᶜ.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hTc)
      have hcard := Finset.card_add_card_compl T
      rw [Fintype.card_fin] at hcard
      omega
    set a := l1Norm (restrictSupport T v)
    set b := l1Norm (restrictSupport Tᶜ v)
    have h1 : l2NormSq (restrictSupport Tᶜ v) ≤ (a / s) * b := by
      rw [l2NormSq_restrictSupport_eq, show b = ∑ j ∈ Tᶜ, |v j| from l1Norm_restrictSupport_eq Tᶜ v,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right
        (le_l1Norm_div_of_dom hs v hTs fun i hi => hdom i hi j hj) (abs_nonneg _)
    have h2 : (a / s) * b ≤ (l1Norm v / (2 * Real.sqrt s)) ^ 2 := by
      have hamgm : 4 * (a * b) ≤ (l1Norm v) ^ 2 := by
        rw [← l1Norm_split T v]
        nlinarith [sq_nonneg (a - b)]
      rw [div_pow, mul_pow, Real.sq_sqrt hs_pos.le, div_mul_eq_mul_div,
        div_le_div_iff₀ hs_pos (by positivity)]
      nlinarith
    exact Real.sqrt_le_iff.mpr ⟨div_nonneg (l1Norm_nonneg v) (by positivity), h1.trans h2⟩

private lemma l2Norm_shell_le_l1Norm_div_sqrt {N s : ℕ} (hs : 1 ≤ s) (v : Fin N → ℝ)
    {A B : Finset (Fin N)} (hA : A.card = s) (hB : B.card ≤ s)
    (hdom : ∀ i ∈ A, ∀ j ∈ B, |v j| ≤ |v i|) :
    l2Norm (restrictSupport B v) ≤ l1Norm (restrictSupport A v) / Real.sqrt s := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsq : l2NormSq (restrictSupport B v) ≤ (l1Norm (restrictSupport A v) / Real.sqrt s) ^ 2 := by
    rw [l2NormSq_restrictSupport_eq]
    have h1 : ∑ j ∈ B, v j ^ 2 ≤ B.card • (l1Norm (restrictSupport A v) / s) ^ 2 :=
      Finset.sum_le_card_nsmul _ _ _ fun j hj => by
        have hp := le_l1Norm_div_of_dom hs v hA fun i hi => hdom i hi j hj
        nlinarith [sq_abs (v j), abs_nonneg (v j)]
    rw [nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hB : (B.card : ℝ) ≤ s)
      (sq_nonneg (l1Norm (restrictSupport A v) / s))
    have h3 : (s : ℝ) * (l1Norm (restrictSupport A v) / s) ^ 2 =
        (l1Norm (restrictSupport A v) / Real.sqrt s) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt hs_pos.le]
      field_simp [hs_pos.ne']
    linarith
  exact Real.sqrt_le_iff.mpr ⟨div_nonneg (l1Norm_nonneg _) (Real.sqrt_nonneg _), hsq⟩

section ShellPartition

variable {N s : ℕ} {v : Fin N → ℝ} {R : Finset (Fin N)}

private structure IsOrderedShellPartition (s : ℕ) (v : Fin N → ℝ)
    (R : Finset (Fin N)) (L : List (Finset (Fin N))) : Prop where
  card_le : ∀ B ∈ L, B.card ≤ s
  card_full : ∀ (i : ℕ) (hi : i + 1 < L.length), L[i].card = s
  pairwise_disjoint : L.Pairwise Disjoint
  mem_iff : ∀ x, x ∈ R ↔ ∃ B ∈ L, x ∈ B
  pairwise_dom : L.Pairwise fun A B => ∀ i ∈ A, ∀ j ∈ B, |v j| ≤ |v i|

private lemma IsOrderedShellPartition.cons {A : Finset (Fin N)} {L : List (Finset (Fin N))}
    (hAR : A ⊆ R) (hAcard : A.card ≤ s) (hAfull : L ≠ [] → A.card = s)
    (hAdom : ∀ i ∈ A, ∀ j ∈ R \ A, |v j| ≤ |v i|)
    (hL : IsOrderedShellPartition s v (R \ A) L) :
    IsOrderedShellPartition s v R (A :: L) where
  card_le := List.forall_mem_cons.mpr ⟨hAcard, hL.card_le⟩
  card_full i hi := by
    cases i with
    | zero => exact hAfull (List.ne_nil_of_length_pos (by simp_all))
    | succ i' => exact hL.card_full i' (by simpa only [List.length_cons,
        Nat.add_lt_add_iff_right] using hi)
  pairwise_disjoint := List.pairwise_cons.mpr
    ⟨fun B hB => Finset.disjoint_sdiff.mono_right fun x hx => (hL.mem_iff x).mpr ⟨B, hB, hx⟩,
      hL.pairwise_disjoint⟩
  mem_iff x := by
    by_cases hxA : x ∈ A
    · exact ⟨fun _ => ⟨A, List.mem_cons_self, hxA⟩, fun _ => hAR hxA⟩
    · simp only [List.mem_cons, exists_eq_or_imp, hxA, false_or, ← hL.mem_iff, Finset.mem_sdiff,
        not_false_eq_true, and_true]
  pairwise_dom := List.pairwise_cons.mpr
    ⟨fun B hB i hi j hj => hAdom i hi j ((hL.mem_iff j).mpr ⟨B, hB, hj⟩), hL.pairwise_dom⟩

private lemma IsOrderedShellPartition.disjoint_getElem {L : List (Finset (Fin N))}
    (hL : IsOrderedShellPartition s v R L) (k₁ k₂ : Fin L.length) (hne : k₁ ≠ k₂) :
    Disjoint L[k₁] L[k₂] := by
  have hpw := List.pairwise_iff_getElem.mp hL.pairwise_disjoint
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hpw k₁.val k₂.val k₁.isLt k₂.isLt hlt
  · exact (hpw k₂.val k₁.val k₂.isLt k₁.isLt hgt).symm

private lemma IsOrderedShellPartition.biUnion_eq {L : List (Finset (Fin N))}
    (hL : IsOrderedShellPartition s v R L) :
    Finset.univ.biUnion (fun k : Fin L.length => L[k]) = R := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hL.mem_iff, List.mem_iff_getElem]
  exact ⟨fun ⟨k, hx⟩ => ⟨L[k], ⟨k.val, k.isLt, rfl⟩, hx⟩,
    fun ⟨_, ⟨i, hi, rfl⟩, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩

private lemma IsOrderedShellPartition.sum_l2Norm_tail_le (hs : 1 ≤ s) :
    ∀ {L : List (Finset (Fin N))}, IsOrderedShellPartition s v R L →
    (∑ k : Fin L.length, if k.val = 0 then (0 : ℝ) else l2Norm (restrictSupport L[k] v)) ≤
      l1Norm (restrictSupport R v) / Real.sqrt s
  | [], _ => by
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
    exact div_nonneg (l1Norm_nonneg _) (Real.sqrt_nonneg _)
  | A :: L', hL => by
    have hdom := List.pairwise_iff_getElem.mp hL.pairwise_dom
    let Q : Fin (L'.length + 1) → Finset (Fin N) := fun k => (A :: L')[k]
    change (∑ k : Fin (L'.length + 1),
        if k.val = 0 then (0 : ℝ) else l2Norm (restrictSupport (Q k) v)) ≤ _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_ne_zero]
    have hpart : ∑ k : Fin (L'.length + 1), l1Norm (restrictSupport (Q k) v) =
        l1Norm (restrictSupport R v) := by
      simp_rw [l1Norm_restrictSupport_eq]
      rw [← Finset.sum_biUnion (t := Q) fun k₁ _ k₂ _ hne => hL.disjoint_getElem k₁ k₂ hne]
      exact congrArg (fun S => ∑ j ∈ S, |v j|) hL.biUnion_eq
    calc ∑ k : Fin L'.length, l2Norm (restrictSupport (Q k.succ) v)
        ≤ (∑ k : Fin L'.length, l1Norm (restrictSupport (Q k.castSucc) v)) / Real.sqrt s := by
          rw [Finset.sum_div]
          exact Finset.sum_le_sum fun k _ => l2Norm_shell_le_l1Norm_div_sqrt hs v
            (hL.card_full k.val (Nat.succ_lt_succ k.isLt)) (hL.card_le _ (List.getElem_mem _))
            (hdom k.val (k.val + 1) (Nat.lt_succ_of_lt k.isLt) (Nat.succ_lt_succ k.isLt)
              (Nat.lt_succ_self _))
      _ ≤ l1Norm (restrictSupport R v) / Real.sqrt s := by
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          rw [← hpart, Fin.sum_univ_castSucc]
          linarith [l1Norm_nonneg (restrictSupport (Q (Fin.last L'.length)) v)]

private lemma exists_ordered_shells (hs : 1 ≤ s) (v : Fin N → ℝ) (R : Finset (Fin N)) :
    ∃ L : List (Finset (Fin N)), IsOrderedShellPartition s v R L ∧ (L ≠ [] → R.Nonempty) := by
  induction hn : R.card using Nat.strong_induction_on generalizing R with
  | _ n ih =>
    rcases R.eq_empty_or_nonempty with rfl | hRne
    · exact ⟨[], ⟨by simp, by simp, .nil, by simp, .nil⟩, fun h => absurd rfl h⟩
    · obtain ⟨A, hAR, hAcard, hAdom⟩ := exists_dominant_subset s R (fun j => |v j|)
      have hsum := Finset.card_sdiff_add_card_eq_card hAR
      have hRpos : 0 < R.card := Finset.card_pos.mpr hRne
      obtain ⟨L', hL', hL'ne⟩ := ih (R \ A).card (by omega) (R \ A) rfl
      refine ⟨A :: L', hL'.cons hAR (by omega) (fun hne => ?_) hAdom, fun _ => hRne⟩
      have hpos : 0 < (R \ A).card := Finset.card_pos.mpr (hL'ne hne)
      omega

end ShellPartition

/-- **Shell-partitioning inequality** ([FoucartRauhut2013]): for any `s ≥ 1` and `v : Fin N → ℝ`,
`Fin N` partitions into pairwise disjoint shells `S : Fin K → Finset (Fin N)` of card `≤ s` with
`S ⟨0, hK⟩ = topSupport s v`, satisfying `∑_{k ≥ 1} ‖v_{S_k}‖₂ ≤ l1Norm v / √s` and
`∑_{k ≥ 2} ‖v_{S_k}‖₂ ≤ l1Norm (restrictSupport (topSupport s v)ᶜ v) / √s`. -/
theorem exists_shell_partition_l2_sum_le {N s : ℕ} (hs : 1 ≤ s) (v : Fin N → ℝ) :
    ∃ (K : ℕ) (hK : 1 ≤ K) (S : Fin K → Finset (Fin N)),
      (∀ k, (S k).card ≤ s) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (S k₁) (S k₂)) ∧
      Finset.univ.biUnion S = Finset.univ ∧
      S ⟨0, hK⟩ = topSupport s v ∧
      (∑ k : Fin K, if k.val = 0 then (0 : ℝ) else l2Norm (restrictSupport (S k) v)) ≤
        l1Norm v / Real.sqrt s ∧
      (∑ k : Fin K, if k.val ≤ 1 then (0 : ℝ) else l2Norm (restrictSupport (S k) v)) ≤
        l1Norm (restrictSupport (topSupport s v)ᶜ v) / Real.sqrt s := by
  obtain ⟨hTcard, hTdom, _, _⟩ := topSupport_spec s v
  set T := topSupport s v
  obtain ⟨P, hP, hPne⟩ := exists_ordered_shells hs v Tᶜ
  have hTP : IsOrderedShellPartition s v Finset.univ (T :: P) := by
    refine (Finset.compl_eq_univ_sdiff T ▸ hP).cons (Finset.subset_univ T) (by omega)
      (fun hne => ?_) (fun i hi j hj => hTdom i hi j (Finset.compl_eq_univ_sdiff T ▸ hj))
    have hTc_pos : 0 < Tᶜ.card := Finset.card_pos.mpr (hPne hne)
    have hcard := Finset.card_add_card_compl T
    rw [Fintype.card_fin] at hcard
    omega
  refine ⟨P.length + 1, Nat.succ_pos _, fun k => (T :: P)[k],
    fun k => hTP.card_le _ (List.getElem_mem _),
    hTP.disjoint_getElem, hTP.biUnion_eq, rfl, ?_, ?_⟩
  · have h := hTP.sum_l2Norm_tail_le hs
    rwa [l1Norm_restrictSupport_eq] at h
  · rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, zero_add, Fin.val_succ]
    have hrew : (∑ k : Fin P.length,
          if k.val + 1 ≤ 1 then (0 : ℝ) else l2Norm (restrictSupport (T :: P)[k.succ] v)) =
        ∑ k : Fin P.length, if k.val = 0 then (0 : ℝ) else l2Norm (restrictSupport P[k] v) :=
      Finset.sum_congr rfl fun k _ => by
        simp only [show (k.val + 1 ≤ 1) ↔ k.val = 0 by omega]
        rfl
    rw [hrew]
    exact hP.sum_l2Norm_tail_le hs

end Cslib.CompressedSensing
