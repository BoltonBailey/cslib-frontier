/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.FredmanSort
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Tactic.NatLog
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zaslavsky Ternary Hyperplane-Arrangement Bound

This module proves Zaslavsky's deletion–contraction upper bound on realized ternary sign patterns
of `m` homogeneous linear forms in `d` variables over any ordered field `K`, without any
general-position hypothesis, and derives the Fredman–Zaslavsky query bound for sorting linear forms
supported on a coordinate set `S`.

## Main definitions

* `Cslib.Query.ThreeSum.signPattern`: ternary sign vector of `m` homogeneous linear forms at `x`.
* `Cslib.Query.ThreeSum.ternarySignPatterns`: finite set of realized ternary sign patterns.
* `Cslib.Query.ThreeSum.zaslavskyCount`: the recurrence `T(m + 1, d + 1) = T(m, d + 1) + 2 T(m, d)`.
* `Cslib.Query.ThreeSum.realizableLexPerms`: finite set of rank permutations realized over `K`.

## Main results

* `Cslib.Query.ThreeSum.zaslavskyCount_eq_sum`: closed form `∑ j ≤ d, 2 ^ j * m.choose j`.
* `Cslib.Query.ThreeSum.zaslavskyCount_le_pow`: polynomial upper bound `(2 * m + 1) ^ d`.
* `Cslib.Query.ThreeSum.card_ternarySignPatterns_le`: Zaslavsky's ternary hyperplane-arrangement
  bound `(ternarySignPatterns v).card ≤ zaslavskyCount m d` ([Zaslavsky1975], [Buck1943]).
* `Cslib.Query.ThreeSum.card_realizableLexPerms_le`: upper bound on realized rank permutations of
  `m` linear forms supported on `S`.
* `Cslib.Query.ThreeSum.countQueries_fredmanSort_realizable_le`: combined Fredman + Zaslavsky
  sorting bound `2 * S.card * Nat.clog 2 (m + 1) + 2 * (m - 1)`.

## Implementation notes

Deletion–contraction works uniformly over any linearly ordered field `[Field K] [LinearOrder K]
[IsStrictOrderedRing K]` by taking a positive linear combination of two witnesses with distinct last
signs to land on the hyperplane `w · y = 0` (`signPattern_zero_section`), then eliminating a
nonzero coordinate `k` via `contractForms`.

## References

* [Thomas Zaslavsky, *Facing up to arrangements: face-count formulas for partitions of space by
  hyperplanes*][Zaslavsky1975] (cf. [R. C. Buck, *Partition of space*][Buck1943]).
-/

public section

namespace Cslib.Query.ThreeSum

section SignPatterns

variable {K : Type*} [CommRing K] [LinearOrder K] {m d : ℕ}

/-- The ternary sign pattern of `x : Fin d → K` with respect to `m` homogeneous linear forms. -/
@[expose] def signPattern (v : Fin m → Fin d → K) (x : Fin d → K) : Fin m → Ordering :=
  fun i => compare (∑ j : Fin d, v i j * x j) 0

/-- The finite set of all ternary sign patterns realized by `x : Fin d → K`. -/
noncomputable def ternarySignPatterns (v : Fin m → Fin d → K) : Finset (Fin m → Ordering) :=
  open Classical in
  Finset.univ.filter fun σ => ∃ x : Fin d → K, signPattern v x = σ

/-- Membership characterization for `ternarySignPatterns`. -/
theorem mem_ternarySignPatterns {v : Fin m → Fin d → K} {σ : Fin m → Ordering} :
    σ ∈ ternarySignPatterns v ↔ ∃ x : Fin d → K, signPattern v x = σ := by
  simp [ternarySignPatterns]

end SignPatterns

section ZaslavskyCount

/-- Zaslavsky's ternary hyperplane-arrangement recurrence:
`T(m, 0) = 1`, `T(0, d) = 1`, `T(m + 1, d + 1) = T(m, d + 1) + 2 * T(m, d)`. -/
@[expose] def zaslavskyCount : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 1
  | m + 1, d + 1 => zaslavskyCount m (d + 1) + 2 * zaslavskyCount m d

/-- Exact closed form: `zaslavskyCount m d = ∑ j ∈ Finset.range (d + 1), 2 ^ j * m.choose j`. -/
theorem zaslavskyCount_eq_sum (m d : ℕ) :
    zaslavskyCount m d = ∑ j ∈ Finset.range (d + 1), 2 ^ j * Nat.choose m j := by
  induction m generalizing d with
  | zero => cases d <;> simp [zaslavskyCount, Finset.sum_range_succ']
  | succ m ihm =>
    cases d with
    | zero => simp [zaslavskyCount]
    | succ d =>
      rw [zaslavskyCount, ihm (d + 1), ihm d, Finset.sum_range_succ' _ (d + 1),
        Finset.sum_range_succ' _ (d + 1), Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
      simp only [Nat.choose_zero_right]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, pow_succ']
      ring

/-- Polynomial bound: `zaslavskyCount m d ≤ (2 * m + 1) ^ d`. -/
theorem zaslavskyCount_le_pow (m d : ℕ) :
    zaslavskyCount m d ≤ (2 * m + 1) ^ d := by
  rw [zaslavskyCount_eq_sum, add_pow]
  refine Finset.sum_le_sum fun j hj => ?_
  have hch : Nat.choose m j ≤ m ^ j :=
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)).trans
      (Nat.descFactorial_eq_factorial_mul_choose m j ▸ Nat.descFactorial_le_pow m j)
  have hpos : 1 ≤ Nat.choose d j := Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  simpa only [mul_pow, one_pow, mul_one, Nat.cast_id] using
    Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ j) hch) hpos

end ZaslavskyCount

section DeletionContraction

/-- Restrict a family of `m + 1` linear forms to its first `m` forms. -/
private def initForms {K : Type*} {m d : ℕ} (v : Fin (m + 1) → Fin d → K) : Fin m → Fin d → K :=
  fun i => v i.castSucc

/-- Restrict a ternary sign pattern on `Fin (m + 1)` to its first `m` entries. -/
private def initPattern {m : ℕ} (σ : Fin (m + 1) → Ordering) : Fin m → Ordering :=
  fun i => σ i.castSucc

/-- Patterns in `ternarySignPatterns (initForms v)` whose fiber in `ternarySignPatterns v` has
cardinality at least `2` (i.e., cells split by the last hyperplane). -/
private noncomputable def splitSignPatterns {K : Type*} [CommRing K] [LinearOrder K] {m d : ℕ}
    (v : Fin (m + 1) → Fin d → K) : Finset (Fin m → Ordering) :=
  open Classical in
  (ternarySignPatterns (initForms v)).filter fun τ =>
    2 ≤ ((ternarySignPatterns v).filter fun σ => initPattern σ = τ).card

/-- Linear forms obtained by eliminating coordinate `k` using `w · y = 0` (`w k ≠ 0`). -/
private def contractForms {K : Type*} [Field K] {m d : ℕ} (v' : Fin m → Fin (d + 1) → K)
    (w : Fin (d + 1) → K) (k : Fin (d + 1)) : Fin m → Fin d → K :=
  fun i j => v' i (k.succAbove j) - v' i k * (w k)⁻¹ * w (k.succAbove j)

private lemma pos_comb_compare {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b c d : K} (hc : 0 < c) (hd : 0 < d)
    (heq : compare a 0 = compare b 0) :
    compare (c * a + d * b) 0 = compare a 0 := by
  rw [eq_comm] at heq
  cases h : compare a 0 <;> rw [h] at heq
  · rw [compare_lt_iff_lt] at h heq ⊢
    nlinarith
  · rw [compare_eq_iff_eq] at h heq ⊢
    simp [h, heq]
  · rw [compare_gt_iff_gt] at h heq ⊢
    nlinarith

private lemma signPattern_fiber_card_le {K : Type*} [CommRing K] [LinearOrder K] {m d : ℕ}
    (v : Fin (m + 1) → Fin d → K) :
    (ternarySignPatterns v).card ≤
      (ternarySignPatterns (initForms v)).card + 2 * (splitSignPatterns v).card := by
  classical
  set S := ternarySignPatterns v
  set S' := ternarySignPatterns (initForms v)
  set B := splitSignPatterns v
  have hfib_le3 (τ : Fin m → Ordering) : (S.filter fun σ => initPattern σ = τ).card ≤ 3 :=
    (Finset.card_le_card_of_injOn (fun σ => σ (Fin.last m)) (fun _ _ => Finset.mem_univ _)
      fun _ h₁ _ h₂ hlast => funext <| Fin.lastCases hlast fun j =>
        congrFun ((Finset.mem_filter.mp h₁).2.trans
          (Finset.mem_filter.mp h₂).2.symm) j).trans_eq rfl
  calc S.card
      = ∑ τ ∈ S', (S.filter fun σ => initPattern σ = τ).card :=
        Finset.card_eq_sum_card_fiberwise fun σ hσ => by
          obtain ⟨x, rfl⟩ := mem_ternarySignPatterns.mp hσ
          exact mem_ternarySignPatterns.mpr ⟨x, rfl⟩
    _ ≤ ∑ τ ∈ S', (1 + if τ ∈ B then 2 else 0) := Finset.sum_le_sum fun τ hτ => by
        have := hfib_le3 τ
        simp only [B, S, S', splitSignPatterns, Finset.mem_filter, hτ, true_and] at this ⊢
        split_ifs <;> omega
    _ = S'.card + 2 * B.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.sum_ite_mem, Finset.inter_eq_right.mpr (show B ⊆ S' from Finset.filter_subset _ _),
          Finset.sum_const, smul_eq_mul, mul_comm]

section OrderedFieldContraction

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma signPattern_zero_section {m d : ℕ} (v' : Fin m → Fin d → K) (w : Fin d → K)
    {τ : Fin m → Ordering} {x₁ x₂ : Fin d → K}
    (hr₁ : signPattern v' x₁ = τ) (hr₂ : signPattern v' x₂ = τ)
    (hlast_ne : compare (∑ j, w j * x₁ j) 0 ≠ compare (∑ j, w j * x₂ j) 0) :
    ∃ y : Fin d → K, (∑ j, w j * y j) = 0 ∧ signPattern v' y = τ := by
  set a₁ := ∑ j, w j * x₁ j
  set a₂ := ∑ j, w j * x₂ j
  have hcomb (c₁ c₂ : K) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hzero : c₁ * a₁ + c₂ * a₂ = 0) :
      ∃ y : Fin d → K, (∑ j, w j * y j) = 0 ∧ signPattern v' y = τ := by
    have hlin (u : Fin d → K) : ∑ j, u j * (c₁ * x₁ j + c₂ * x₂ j) =
        c₁ * (∑ j, u j * x₁ j) + c₂ * (∑ j, u j * x₂ j) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    refine ⟨fun j => c₁ * x₁ j + c₂ * x₂ j, (hlin w).trans hzero, funext fun i => ?_⟩
    simpa only [signPattern, hlin,
      pos_comb_compare hc₁ hc₂ ((congrFun hr₁ i).trans (congrFun hr₂ i).symm)] using congrFun hr₁ i
  rcases lt_trichotomy a₁ 0 with h1 | h1 | h1
  · rcases lt_trichotomy a₂ 0 with h2 | h2 | h2
    · exact absurd ((compare_lt_iff_lt.mpr h1).trans (compare_lt_iff_lt.mpr h2).symm) hlast_ne
    · exact ⟨x₂, h2, hr₂⟩
    · exact hcomb a₂ (-a₁) h2 (neg_pos.mpr h1) (by ring)
  · exact ⟨x₁, h1, hr₁⟩
  · rcases lt_trichotomy a₂ 0 with h2 | h2 | h2
    · exact hcomb (-a₂) a₁ (neg_pos.mpr h2) h1 (by ring)
    · exact ⟨x₂, h2, hr₂⟩
    · exact absurd ((compare_gt_iff_gt.mpr h1).trans (compare_gt_iff_gt.mpr h2).symm) hlast_ne

private lemma signPattern_contract_subset {m d : ℕ} (v' : Fin m → Fin (d + 1) → K)
    (w : Fin (d + 1) → K) {k : Fin (d + 1)} (hwk : w k ≠ 0) {y : Fin (d + 1) → K}
    (hy0 : (∑ j, w j * y j) = 0) :
    signPattern (contractForms v' w k) (fun j => y (k.succAbove j)) = signPattern v' y := by
  rw [Fin.sum_univ_succAbove _ k] at hy0
  have hyk : y k = -(w k)⁻¹ * ∑ j : Fin d, w (k.succAbove j) * y (k.succAbove j) := by
    rw [← inv_mul_cancel_left₀ hwk (y k), eq_neg_of_add_eq_zero_left hy0]
    ring
  funext i
  refine congrArg (compare · 0) ?_
  rw [Fin.sum_univ_succAbove (fun j => v' i j * y j) k, hyk]
  simp only [contractForms, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]
  ring

/-- Zaslavsky's ternary hyperplane-arrangement theorem (Zaslavsky, 1975): over any ordered field
`K`, `m` homogeneous linear forms in `d` variables realize at most `zaslavskyCount m d` ternary
sign patterns (with zero general-position hypothesis). -/
theorem card_ternarySignPatterns_le {m d : ℕ} (v : Fin m → Fin d → K) :
    (ternarySignPatterns v).card ≤ zaslavskyCount m d := by
  classical
  induction m generalizing d with
  | zero => cases d <;> exact (Finset.card_le_univ _).trans_eq (by simp [zaslavskyCount])
  | succ m ihm =>
    cases d with
    | zero =>
      exact Finset.card_le_one.mpr fun _ h₁ _ h₂ => by
        obtain ⟨x₁, rfl⟩ := mem_ternarySignPatterns.mp h₁
        obtain ⟨x₂, rfl⟩ := mem_ternarySignPatterns.mp h₂
        rw [Subsingleton.elim x₁ x₂]
    | succ d =>
      rw [zaslavskyCount]
      set w : Fin (d + 1) → K := v (Fin.last m)
      have hB_pair {τ} (hτ : τ ∈ splitSignPatterns v) : ∃ x₁ x₂ : Fin (d + 1) → K,
          signPattern (initForms v) x₁ = τ ∧ signPattern (initForms v) x₂ = τ ∧
          compare (∑ j, w j * x₁ j) 0 ≠ compare (∑ j, w j * x₂ j) 0 := by
        obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hne⟩ := Finset.one_lt_card.mp (Finset.mem_filter.mp hτ).2
        simp only [Finset.mem_filter, mem_ternarySignPatterns] at hσ₁ hσ₂
        obtain ⟨⟨x₁, rfl⟩, h₁⟩ := hσ₁
        obtain ⟨⟨x₂, rfl⟩, h₂⟩ := hσ₂
        exact ⟨x₁, x₂, h₁, h₂, fun heq => hne (funext <| Fin.lastCases heq fun j =>
          congrFun (h₁.trans h₂.symm) j)⟩
      have hB_le : (splitSignPatterns v).card ≤ zaslavskyCount m d := by
        by_cases hw : ∀ k, w k = 0
        · suffices splitSignPatterns v = ∅ by simp [this]
          exact Finset.eq_empty_iff_forall_notMem.mpr fun τ hτ => by
            obtain ⟨_, _, _, _, hne⟩ := hB_pair hτ
            simp [hw] at hne
        · obtain ⟨k, hwk⟩ := not_forall.mp hw
          refine (Finset.card_le_card fun τ hτ => ?_).trans (ihm (contractForms (initForms v) w k))
          obtain ⟨_, _, hr₁, hr₂, hne⟩ := hB_pair hτ
          obtain ⟨y, hy0, hyτ⟩ := signPattern_zero_section (initForms v) w hr₁ hr₂ hne
          exact mem_ternarySignPatterns.mpr ⟨fun j => y (k.succAbove j),
            (signPattern_contract_subset (initForms v) w hwk hy0).trans hyτ⟩
      exact (signPattern_fiber_card_le v).trans
        (Nat.add_le_add (ihm (initForms v)) (Nat.mul_le_mul_left 2 hB_le))

end OrderedFieldContraction

end DeletionContraction

section RealizablePerms

/-- The finite set of all lexicographic rank permutations of `f : Fin m → LinearQuery n r`
realized over an ordered abelian group `K`. -/
noncomputable def realizableLexPerms (K : Type*) [AddCommGroup K] [LinearOrder K]
    {n r m : ℕ} (f : Fin m → LinearQuery n r) : Finset (Equiv.Perm (Fin m)) :=
  open Classical in
  Finset.univ.filter fun π => ∃ x : Fin n → K, lexRankPerm f x = π

/-- Membership characterization for `realizableLexPerms`. -/
theorem mem_realizableLexPerms {K : Type*} [AddCommGroup K] [LinearOrder K]
    {n r m : ℕ} {f : Fin m → LinearQuery n r} {π : Equiv.Perm (Fin m)} :
    π ∈ realizableLexPerms K f ↔ ∃ x : Fin n → K, lexRankPerm f x = π := by
  simp [realizableLexPerms]

/-- Every input `x : Fin n → K` realizes a permutation in `realizableLexPerms K f`. -/
theorem lexRankPerm_mem_realizableLexPerms (K : Type*) [AddCommGroup K] [LinearOrder K]
    {n r m : ℕ} (f : Fin m → LinearQuery n r) (x : Fin n → K) :
    lexRankPerm f x ∈ realizableLexPerms K f :=
  mem_realizableLexPerms.mpr ⟨x, rfl⟩

private lemma eval_eq_sum_on_support {K : Type*} [CommRing K] {n r : ℕ} (q : LinearQuery n r)
    (S : Finset (Fin n)) (hsupp : ∀ j : Fin n, j ∉ S → q.weights j = 0)
    (eS : Fin S.card ≃ S) (x : Fin n → K) :
    q.eval x = ∑ t : Fin S.card, (q.weights (eS t).val : K) * x (eS t).val := by
  rw [LinearQuery.eval, ← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
    simp [hsupp j hj], ← Finset.sum_coe_sort S, ← Equiv.sum_comp eS]
  simp only [zsmul_eq_mul]

private lemma lexLt_of_compare_sub_eq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n r m : ℕ} (f : Fin m → LinearQuery n r) {x₁ x₂ : Fin n → K}
    (hcmp : ∀ u v : Fin m, u < v →
      compare ((f u).eval x₁ - (f v).eval x₁) 0 = compare ((f u).eval x₂ - (f v).eval x₂) 0)
    {a b : Fin m} (hlt : lexLt f x₁ a b) : lexLt f x₂ a b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rcases hlt with h | ⟨heq, _⟩
    · exact Or.inl <| sub_lt_zero.mp <| compare_lt_iff_lt.mp <|
        (hcmp a b hab).symm.trans (compare_lt_iff_lt.mpr (sub_lt_zero.mpr h))
    · exact Or.inr ⟨sub_eq_zero.mp <| compare_eq_iff_eq.mp <|
        (hcmp a b hab).symm.trans (compare_eq_iff_eq.mpr (sub_eq_zero.mpr heq)), hab⟩
  · exact absurd hlt (lexLt_irrefl f _ a)
  · rcases hlt with h | ⟨_, h⟩
    · exact Or.inl <| sub_pos.mp <| compare_gt_iff_gt.mp <|
        (hcmp b a hba).symm.trans (compare_gt_iff_gt.mpr (sub_pos.mpr h))
    · exact absurd h (not_lt.mpr hba.le)

/-- If every form `f i` is supported inside `S : Finset (Fin n)`, then the number of realized
rank permutations is bounded by `zaslavskyCount (m.choose 2) S.card`. -/
theorem card_realizableLexPerms_le (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n r m : ℕ} (f : Fin m → LinearQuery n r) (S : Finset (Fin n))
    (hsupp : ∀ (i : Fin m) (j : Fin n), j ∉ S → (f i).weights j = 0) :
    (realizableLexPerms K f).card ≤ zaslavskyCount (Nat.choose m 2) S.card := by
  classical
  set pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 < p.2
  set ePairs : Fin (Nat.choose m 2) ≃ pairs :=
    (pairs.equivFin.trans (finCongr (Fin.card_lt_pairs_eq_choose_two m))).symm
  set eS : Fin S.card ≃ S := S.equivFin.symm
  set v : Fin (Nat.choose m 2) → Fin S.card → K := fun idx t =>
    (((f (ePairs idx).val.1).weights (eS t).val -
      (f (ePairs idx).val.2).weights (eS t).val : ℤ) : K)
  have heval_eq (x : Fin n → K) (idx : Fin (Nat.choose m 2)) :
      (∑ t : Fin S.card, v idx t * x (eS t).val) =
        (f (ePairs idx).val.1).eval x - (f (ePairs idx).val.2).eval x := by
    simp only [eval_eq_sum_on_support _ S (hsupp _) eS x, ← Finset.sum_sub_distrib, v, Int.cast_sub,
      sub_mul]
  choose wit hwit using fun π : realizableLexPerms K f => mem_realizableLexPerms.mp π.property
  have hinj : Function.Injective (fun π : realizableLexPerms K f =>
      (⟨signPattern v (fun t => wit π (eS t).val),
        mem_ternarySignPatterns.mpr ⟨_, rfl⟩⟩ : ternarySignPatterns v)) := by
    intro π₁ π₂ hφ
    have hcmp (a b : Fin m) (hab : a < b) :
        compare ((f a).eval (wit π₁) - (f b).eval (wit π₁)) 0 =
        compare ((f a).eval (wit π₂) - (f b).eval (wit π₂)) 0 := by
      let p : pairs := ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
      simpa only [signPattern, heval_eq, ePairs.apply_symm_apply p] using
        congrFun (congrArg Subtype.val hφ) (ePairs.symm p)
    exact Subtype.ext <| hwit π₁ ▸ hwit π₂ ▸ lexRankPerm_eq_of_lexLt_iff f fun _ _ =>
      ⟨lexLt_of_compare_sub_eq f hcmp, lexLt_of_compare_sub_eq f fun u v h => (hcmp u v h).symm⟩
  exact (show (realizableLexPerms K f).card ≤ (ternarySignPatterns v).card by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj).trans
    (card_ternarySignPatterns_le v)

/-- Combined Fredman + Zaslavsky query bound: sorting `m` linear forms supported on `S` over an
ordered field `K` uses at most `2 * S.card * Nat.clog 2 (m + 1) + 2 * (m - 1)` queries. -/
theorem countQueries_fredmanSort_realizable_le (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n r m : ℕ} (f : Fin m → LinearQuery n r) (S : Finset (Fin n))
    (hsupp : ∀ (i : Fin m) (j : Fin n), j ∉ S → (f i).weights j = 0) (x : Fin n → K) :
    (fredmanSort f (realizableLexPerms K f)).countQueries (honestLinearOracle x) ≤
      2 * S.card * Nat.clog 2 (m + 1) + 2 * (m - 1) := by
  have hfred := countQueries_fredmanSort_le f (realizableLexPerms K f) x
    (lexRankPerm_mem_realizableLexPerms K f x)
  have hcard := (card_realizableLexPerms_le K f S hsupp).trans
    (zaslavskyCount_le_pow (Nat.choose m 2) S.card)
  have h2m : 2 * Nat.choose m 2 + 1 ≤ (m + 1) ^ 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
    have := Nat.mul_le_mul_left m (Nat.sub_le m 1)
    nlinarith
  have hlog : Nat.log 2 (realizableLexPerms K f).card ≤ 2 * S.card * Nat.clog 2 (m + 1) := by
    have : Nat.clog 2 (m + 1) * 2 * S.card = 2 * S.card * Nat.clog 2 (m + 1) := by ring
    have : (realizableLexPerms K f).card ≤ 2 ^ (2 * S.card * Nat.clog 2 (m + 1)) := by nat_log
    nat_log
  omega

end RealizablePerms

end Cslib.Query.ThreeSum
