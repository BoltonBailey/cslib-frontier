/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.LacunaryLittlewoodOfford
import CslibFrontier.Foundations.Data.Finset.CardFilter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic-Bounded and `q`-Lacunary Exponential Littlewood–Offord Anti-Concentration

Generalizes `LacunaryLittlewoodOfford` from `2`-lacunary (`r = 1`) weights to `r`-dyadic-bounded
weights (`IsDyadicBoundedOn r S a`, at most `r` weights in every half-open dyadic shell
`[x, 2 * x)`) and arbitrary `q`-lacunary weights (`q > 1`):
- `isDyadicBoundedOn_one_iff_twoLacunary`: exact equivalence `IsDyadicBoundedOn 1 ↔ 2-lacunary`.
- `exists_twoLacunary_subset_of_isDyadicBoundedOn`: greedy extraction of a `2`-lacunary subset
  `U ⊆ S` with `#S ≤ r * #U`.
- `sum_abs_le_two_mul_of_isDyadicBoundedOn`: dyadic tail-sum bound `∑ i ∈ S, |a i| ≤ 2 * r * M`.
- `card_filter_sum_bool_le_of_isDyadicBoundedOn` and
  `card_filter_sum_bool_Ico_mul_le_of_isDyadicBoundedOn`: exponential Littlewood–Offord bounds
  `≤ k * 2 ^ |ι| / 2 ^ ((#S + r - 1) / r)`.
- `sum_inv_two_pow_rank_div_le`: universal geometric rank-sum bound
  `∑ i ∈ S, 1 / 2 ^ ((rank(i) - 1) / r) ≤ 2 * r` (recovering constant `2` at `r = 1`).
- `isDyadicBoundedOn_of_qLacunary`: any `q`-lacunary set (`q > 1`, `2 ≤ q ^ r`) is
  `r`-dyadic-bounded.

## References

* P. Erdős, *On a lemma of Littlewood and Offord* [Erdos1945].
-/

public section
namespace Cslib.Combinatorics.LittlewoodOfford
open Finset

/-- A weight vector `a` is `r`-dyadic-bounded on `S` if every half-open dyadic shell `[x, 2 * x)`
(`x > 0`) contains at most `r` coordinates of `S`. -/
@[expose] def IsDyadicBoundedOn {ι : Type*} (r : ℕ) (S : Finset ι) (a : ι → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → #{i ∈ S | x ≤ |a i| ∧ |a i| < 2 * x} ≤ r

/-- `IsDyadicBoundedOn` is antitone in `S` and monotone in `r`. -/
theorem IsDyadicBoundedOn.mono {ι : Type*} {r₁ r₂ : ℕ} {S₁ S₂ : Finset ι} {a : ι → ℝ}
    (hr : r₁ ≤ r₂) (hS : S₁ ⊆ S₂) (h : IsDyadicBoundedOn r₁ S₂ a) :
    IsDyadicBoundedOn r₂ S₁ a := fun x hx =>
  (card_le_card (filter_subset_filter _ hS)).trans ((h x hx).trans hr)

/-- `1`-dyadic-boundedness is equivalent to `2`-lacunarity. -/
theorem isDyadicBoundedOn_one_iff_twoLacunary {ι : Type*} {S : Finset ι} {a : ι → ℝ} :
    IsDyadicBoundedOn 1 S a ↔
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * |a i| ≤ |a j| ∨ 2 * |a j| ≤ |a i| := by
  classical
  constructor
  · intro h i hi j hj hne
    wlog hle : |a i| ≤ |a j| generalizing i j
    · exact (this j hj i hi hne.symm (le_of_not_ge hle)).symm
    left
    rcases eq_or_lt_of_le (abs_nonneg (a i)) with h0 | hpos
    · linarith [abs_nonneg (a j)]
    · by_contra hlt
      exact hne (card_le_one.mp (h |a i| hpos) i
        (mem_filter.mpr ⟨hi, le_rfl, by linarith⟩) j (mem_filter.mpr ⟨hj, hle, by linarith⟩))
  · intro hl x hx
    refine card_le_one.mpr fun i hi j hj => by_contra fun hne => ?_
    simp only [mem_filter] at hi hj
    rcases hl i hi.1 j hj.1 hne with h | h <;> linarith

/-- Under `IsDyadicBoundedOn r S a`, any upper dyadic shell `(M / 2, M]` (`M > 0`) contains at
most `r` elements of `S`. -/
theorem card_filter_half_lt_le_of_isDyadicBoundedOn {ι : Type*} {r : ℕ} {S : Finset ι}
    {a : ι → ℝ} (hd : IsDyadicBoundedOn r S a) {M : ℝ} (hM : 0 < M) :
    #{j ∈ S | M / 2 < |a j| ∧ |a j| ≤ M} ≤ r := by
  classical
  rcases (S.filter fun j => M / 2 < |a j| ∧ |a j| ≤ M).eq_empty_or_nonempty with h | hne
  · simp [h]
  · obtain ⟨j₁, hj₁, hmin⟩ := exists_min_image _ (|a ·|) hne
    refine (card_le_card (t := S.filter fun j => |a j₁| ≤ |a j| ∧ |a j| < 2 * |a j₁|)
      fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1, hmin j hj,
        by linarith [(mem_filter.mp hj).2.2, (mem_filter.mp hj₁).2.1]⟩).trans
      (hd |a j₁| (by linarith [(mem_filter.mp hj₁).2.1]))

/-- Under `IsDyadicBoundedOn r S a`, at most `r` weights in `S` have magnitude in
`[|a i|, 2 * |a i|)`, so `#{j ∈ S | |a i| ≤ |a j|} ≤ r + #{j ∈ S | 2 * |a i| ≤ |a j|}`. -/
theorem rank_le_add_card_two_mul_le_of_isDyadicBoundedOn {ι : Type*} {r : ℕ} {S : Finset ι}
    {a : ι → ℝ} (hd : IsDyadicBoundedOn r S a) {i : ι} (hp : 0 < |a i|) :
    #{j ∈ S | |a i| ≤ |a j|} ≤ r + #{j ∈ S | 2 * |a i| ≤ |a j|} := by
  classical
  exact (card_filter_le_add S (p := fun j => |a i| ≤ |a j| ∧ |a j| < 2 * |a i|)
    (q := (2 * |a i| ≤ |a ·|)) fun j _ hle => (lt_or_ge |a j| (2 * |a i|)).imp (⟨hle, ·⟩) id).trans
    (Nat.add_le_add_right (hd |a i| hp) _)

/-- Greedy `2`-lacunary subset extraction: any `r`-dyadic-bounded positive-magnitude set `S`
contains a `2`-lacunary subset `U ⊆ S` with `#S ≤ r * #U`. -/
theorem exists_twoLacunary_subset_of_isDyadicBoundedOn {ι : Type*} {r : ℕ} (S : Finset ι)
    (a : ι → ℝ) (hp : ∀ i ∈ S, 0 < |a i|) (hd : IsDyadicBoundedOn r S a) :
    ∃ U ⊆ S, #S ≤ r * #U ∧
      ∀ i ∈ U, ∀ j ∈ U, i ≠ j → 2 * |a i| ≤ |a j| ∨ 2 * |a j| ≤ |a i| := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, subset_rfl, by simp, by simp⟩
    · obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image (|a ·|) hne
      set S' := S.filter (2 * |a i₀| ≤ |a ·|)
      have hi₀not : i₀ ∉ S' := by simp [S', hp i₀ hi₀]
      have hss : S' ⊂ S := (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨i₀, hi₀, hi₀not⟩
      obtain ⟨U', hU'S', hU'card, hU'lac⟩ := ih S' hss
        (fun i hi => hp i (hss.subset hi)) (hd.mono le_rfl hss.subset)
      have hsh : #S ≤ r + #S' := by
        simpa [S', filter_true_of_mem hmin] using
          rank_le_add_card_two_mul_le_of_isDyadicBoundedOn hd (hp i₀ hi₀)
      refine ⟨insert i₀ U', insert_subset hi₀ (hU'S'.trans hss.subset), ?_, ?_⟩
      · rw [card_insert_of_notMem fun h => hi₀not (hU'S' h), mul_add, mul_one]
        omega
      · intro i hi j hj hne'
        rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
        · exact absurd rfl hne'
        · exact Or.inl (mem_filter.mp (hU'S' hj')).2
        · exact Or.inr (mem_filter.mp (hU'S' hi')).2
        · exact hU'lac i hi' j hj' hne'

/-- Dyadic geometric tail-sum bound: if `a` is `r`-dyadic-bounded on `S` with magnitudes bounded
above by `M` (`0 ≤ M`), then `∑ i ∈ S, |a i| ≤ 2 * r * M`. -/
theorem sum_abs_le_two_mul_of_isDyadicBoundedOn {ι : Type*} {r : ℕ} (S : Finset ι) (a : ι → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hmax : ∀ i ∈ S, |a i| ≤ M)
    (hd : IsDyadicBoundedOn r S a) :
    ∑ i ∈ S, |a i| ≤ 2 * (r : ℝ) * M := by
  classical
  induction S using Finset.strongInduction generalizing M with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [sum_empty]
      positivity
    · obtain ⟨i₀, hi₀, hi₀max⟩ := S.exists_max_image (|a ·|) hne
      rcases eq_or_lt_of_le (abs_nonneg (a i₀)) with hi₀zero | hi₀pos
      · rw [sum_eq_zero fun j hj =>
          le_antisymm ((hi₀max j hj).trans hi₀zero.symm.le) (abs_nonneg _)]
        positivity
      · set S' := S.filter (|a ·| ≤ |a i₀| / 2)
        have hss : S' ⊂ S := (ssubset_iff_of_subset (filter_subset _ _)).mpr
          ⟨i₀, hi₀, by simp [not_le.mpr (show |a i₀| / 2 < |a i₀| by linarith)]⟩
        have hS'sum := ih S' hss (M := |a i₀| / 2) (by positivity)
          (fun j hj => (mem_filter.mp hj).2) (hd.mono le_rfl hss.subset)
        have hShsum : ∑ j ∈ S.filter (¬|a ·| ≤ |a i₀| / 2), |a j| ≤ (r : ℝ) * |a i₀| := by
          refine (sum_le_card_nsmul _ _ |a i₀| fun j hj => hi₀max j (mem_filter.mp hj).1).trans ?_
          rw [nsmul_eq_mul]
          gcongr
          exact (card_le_card fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,
            not_le.mp (mem_filter.mp hj).2, hi₀max j (mem_filter.mp hj).1⟩).trans
            (card_filter_half_lt_le_of_isDyadicBoundedOn hd hi₀pos)
        rw [← sum_filter_add_sum_filter_not S (|a ·| ≤ |a i₀| / 2)]
        nlinarith [hmax i₀ hi₀]

/-- **Exponential `r`-dyadic-bounded Littlewood–Offord bound**: on an `r`-dyadic-bounded set `S`
(`1 ≤ r`) with `∀ i ∈ S, δ ≤ |a i|`, any diameter-`< δ` predicate holds for at most
`2 ^ |ι| / 2 ^ ((#S + r - 1) / r)` Boolean vectors. -/
theorem card_filter_sum_bool_le_of_isDyadicBoundedOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (hr : 1 ≤ r) (a : ι → ℝ) (S : Finset ι) {δ : ℝ}
    (P : ℝ → Prop) [DecidablePred P]
    (hδ : ∀ i ∈ S, δ ≤ |a i|) (hd : IsDyadicBoundedOn r S a)
    (hP : ∀ x y, P x → P y → |x - y| < δ) :
    (#{w : ι → Bool | P (∑ i : ι, a i * (w i).toNat)} : ℝ) ≤
      (2 : ℝ) ^ Fintype.card ι / (2 : ℝ) ^ ((#S + r - 1) / r) := by
  rcases le_or_gt δ 0 with hδ0 | hδ0
  · rw [filter_false_of_mem fun _ _ hw => not_lt.mpr hδ0 (by simpa using hP _ _ hw hw),
      card_empty, Nat.cast_zero]
    positivity
  obtain ⟨U, hUS, hcard, hUlac⟩ := exists_twoLacunary_subset_of_isDyadicBoundedOn S a
    (fun i hi => hδ0.trans_le (hδ i hi)) hd
  have hdiv : (#S + r - 1) / r ≤ #U := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul, Nat.mul_comm]
    omega
  refine (card_filter_sum_bool_le_of_twoLacunary a U P (fun i hi => hδ i (hUS hi)) hUlac hP).trans
    ?_
  gcongr
  norm_num

/-- Half-open interval `k`-width corollary of `card_filter_sum_bool_le_of_isDyadicBoundedOn`:
for `[c, c + k * δ)`, at most `k * 2 ^ |ι| / 2 ^ ((#S + r - 1) / r)` vectors qualify. -/
theorem card_filter_sum_bool_Ico_mul_le_of_isDyadicBoundedOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (hr : 1 ≤ r) (a : ι → ℝ) (S : Finset ι) (c : ℝ) {δ : ℝ}
    (k : ℕ) (hδ : ∀ i ∈ S, δ ≤ |a i|) (hd : IsDyadicBoundedOn r S a) :
    (#{w : ι → Bool | c ≤ ∑ i : ι, a i * (w i).toNat ∧
        (∑ i : ι, a i * (w i).toNat) < c + (k : ℝ) * δ} : ℝ) ≤
      (k : ℝ) * ((2 : ℝ) ^ Fintype.card ι / (2 : ℝ) ^ ((#S + r - 1) / r)) := by
  simpa [add_sub_cancel_right] using
    card_filter_Ico_sum_le (fun w : ι → Bool => ∑ i : ι, a i * (w i).toNat)
      (range k) (fun _ => δ) (fun _ => (2 : ℝ) ^ Fintype.card ι / (2 : ℝ) ^ ((#S + r - 1) / r))
      (fun _ _ c' => card_filter_sum_bool_le_of_isDyadicBoundedOn hr a S
        (fun x => c' ≤ x ∧ x < c' + δ) hδ hd fun _ _ _ _ => abs_lt.mpr ⟨by linarith, by linarith⟩)
      (c + (k : ℝ) * δ)

/-- Geometric step-sum bound on `range N`: `∑ k ∈ range N, 1 / 2 ^ (k / r) ≤ 2 * r`. -/
theorem sum_inv_two_pow_div_range_le {r : ℕ} (hr : 1 ≤ r) (N : ℕ) :
    (∑ k ∈ range N, (1 : ℝ) / (2 : ℝ) ^ (k / r)) ≤ 2 * (r : ℝ) := by
  have hle (m : ℕ) : ∑ k ∈ range m, (1 : ℝ) / (2 : ℝ) ^ (k / r) ≤ m := by
    simpa using sum_le_card_nsmul (range m) (fun k => (1 : ℝ) / (2 : ℝ) ^ (k / r)) 1
      fun k _ => div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases lt_or_ge N r with hlt | hge
    · exact (hle N).trans (by exact_mod_cast (by omega : N ≤ 2 * r))
    · rw [← Nat.add_sub_of_le hge, sum_range_add]
      have h2 : ∑ j ∈ range (N - r), (1 : ℝ) / (2 : ℝ) ^ ((r + j) / r) =
          (1 / 2 : ℝ) * ∑ j ∈ range (N - r), (1 : ℝ) / (2 : ℝ) ^ (j / r) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by
          rw [Nat.add_div_left j (by omega : 0 < r), pow_succ]
          ring
      linarith [hle r, ih (N - r) (by omega)]

/-- Universal rank-grouped geometric sum bound: for ANY weight vector `a` on `S` and `1 ≤ r`,
`∑ i ∈ S, 1 / 2 ^ ((#{j ∈ S | |a i| ≤ |a j|} - 1) / r) ≤ 2 * r`. -/
theorem sum_inv_two_pow_rank_div_le {ι : Type*} {r : ℕ} (hr : 1 ≤ r) (S : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ S, (1 : ℝ) / (2 : ℝ) ^ ((#{j ∈ S | |a i| ≤ |a j|} - 1) / r)) ≤ 2 * (r : ℝ) := by
  classical
  refine le_trans ?_ (sum_inv_two_pow_div_range_le hr #S)
  induction hn : #S generalizing S with
  | zero => simp [card_eq_zero.mp hn]
  | succ m ih =>
    obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image (|a ·|) (card_pos.mp (by omega))
    rw [← add_sum_erase _ _ hi₀, filter_true_of_mem hmin, hn, Nat.add_sub_cancel,
      sum_range_succ, add_comm]
    gcongr
    refine (sum_le_sum fun i _ => ?_).trans
      (ih (S.erase i₀) (by simp [card_erase_of_mem hi₀, hn]))
    gcongr
    · norm_num
    · exact erase_subset i₀ S

/-- Every `q`-lacunary set (`q > 1`, `2 ≤ q ^ r`) is `r`-dyadic-bounded. -/
theorem isDyadicBoundedOn_of_qLacunary {ι : Type*} {q : ℝ} (hq : 1 < q) {r : ℕ}
    (hqr : 2 ≤ q ^ r) {S : Finset ι} {a : ι → ℝ}
    (hl : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → q * |a i| ≤ |a j| ∨ q * |a j| ≤ |a i|) :
    IsDyadicBoundedOn r S a := by
  classical
  have hbound : ∀ (k : ℕ) (T : Finset ι) (y : ℝ), 0 < y → T ⊆ S →
      (∀ j ∈ T, y ≤ |a j| ∧ |a j| < q ^ k * y) → #T ≤ k := by
    intro k
    induction k with
    | zero =>
      intro T y _ _ hT
      simp only [pow_zero, one_mul] at hT
      exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j hj => by
        linarith [hT j hj]))
    | succ k ih =>
      intro T y hy hTS hT
      rcases T.eq_empty_or_nonempty with rfl | hne
      · simp
      · obtain ⟨i₀, hi₀, hmin⟩ := T.exists_min_image (|a ·|) hne
        rw [← card_erase_add_one hi₀]
        refine Nat.succ_le_succ (ih (T.erase i₀) (q * y) (by positivity)
          ((erase_subset _ _).trans hTS) fun j hj => ?_)
        obtain ⟨hne', hjT⟩ := mem_erase.mp hj
        have hstep := (hl i₀ (hTS hi₀) j (hTS hjT) hne'.symm).resolve_right
          (by nlinarith [hmin j hjT, (hT j hjT).1])
        exact ⟨by nlinarith [(hT i₀ hi₀).1],
          by linarith [(hT j hjT).2, show q ^ (k + 1) * y = q ^ k * (q * y) by ring]⟩
  intro x hx
  exact hbound r _ x hx (filter_subset _ _) fun j hj =>
    ⟨(mem_filter.mp hj).2.1, lt_of_lt_of_le (mem_filter.mp hj).2.2 (by nlinarith)⟩

end Cslib.Combinatorics.LittlewoodOfford
