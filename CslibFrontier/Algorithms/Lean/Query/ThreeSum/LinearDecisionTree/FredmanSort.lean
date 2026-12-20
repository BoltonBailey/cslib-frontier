/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Model
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Log
import CslibFrontier.Tactic.NatLog
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Pure-`ℕ` Dyadic-Midpoint Fredman Sorting

This module formalizes Fredman's information-theoretic sorting algorithm (`fredmanSort`) in
`FreeM (LinearSignQuery n (r + r))` over arbitrary ordered abelian groups.

## Main definitions

* `Cslib.Query.ThreeSum.lexLt`: strict lexicographic order on `Fin m` induced by linear forms
  `f : Fin m → LinearQuery n r` on input `x`, breaking value ties by index order `i < j`.
* `Cslib.Query.ThreeSum.lexRankPerm`: the unique rank permutation `Equiv.Perm (Fin m)` matching
  `lexLt f x`.
* `Cslib.Query.ThreeSum.fredmanSort`: pure-`ℕ` dyadic-midpoint Fredman sorting program in `FreeM`.

## Main results

* `Cslib.Query.ThreeSum.lexRankPerm_lt_iff`: `lexRankPerm f x` strictly reflects and preserves
  `lexLt f x`.
* `Cslib.Query.ThreeSum.eval_fredmanSort`: correctness of `fredmanSort` whenever
  `lexRankPerm f x ∈ Γ`.
* `Cslib.Query.ThreeSum.countQueries_fredmanSort_le`: Fredman's sorting bound
  `countQueries ≤ Nat.log 2 Γ.card + 2 * (m - 1)` ([Fredman1976Sort]).

## Implementation notes

Value ties among `(f i).eval x` are broken deterministically by `decide (i < j)` inside a single
ternary query (`compareLexQ`), so arbitrary inputs induce a strict total order `lexLt f x` and a
unique rank permutation `lexRankPerm f x` at zero extra query cost. Each insertion bisects the
integer midpoint interval `[0, 2 * Γ.card]` using only `ℕ` arithmetic, avoiding rational weights.

## References

* [Michael L. Fredman, *How good is the information theory bound in sorting?*][Fredman1976Sort]
  (distinct from `[Fredman1976]` on all-pairs shortest paths).
-/

public section

namespace Cslib.Query.ThreeSum

section LexOrder

variable {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]

/-- Strict lexicographic order on `Fin m` induced by linear forms `f` on input `x`,
breaking value ties by index order `i < j`. -/
@[expose] def lexLt (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) : Prop :=
  (f i).eval x < (f j).eval x ∨ ((f i).eval x = (f j).eval x ∧ i < j)

/-- `lexLt f x` is irreflexive. -/
theorem lexLt_irrefl (f : Fin m → LinearQuery n r) (x : Fin n → G) (i : Fin m) :
    ¬ lexLt f x i i := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private lemma lexLt_trichotomous (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) :
    lexLt f x i j ∨ i = j ∨ lexLt f x j i := by
  rcases lt_trichotomy ((f i).eval x) ((f j).eval x) with h | h | h
  · exact Or.inl (Or.inl h)
  · exact (lt_trichotomy i j).imp (fun hij => Or.inr ⟨h, hij⟩)
      (fun h' => h'.imp id fun hji => Or.inr ⟨h.symm, hji⟩)
  · exact Or.inr (Or.inr (Or.inl h))

private lemma card_filter_lexLt_lt (f : Fin m → LinearQuery n r) (x : Fin n → G)
    [DecidableRel (lexLt f x)] (i : Fin m) :
    (Finset.univ.filter fun j : Fin m => lexLt f x j i).card < m := by
  simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
      ⟨i, Finset.mem_univ _, by simp [lexLt_irrefl]⟩)

/-- The rank of `i : Fin m` under `lexLt f x`: the number of items strictly preceding `i`. -/
private noncomputable def lexRank (f : Fin m → LinearQuery n r) (x : Fin n → G) (i : Fin m) :
    Fin m :=
  open Classical in
  ⟨(Finset.univ.filter fun j : Fin m => lexLt f x j i).card, card_filter_lexLt_lt f x i⟩

private lemma lexRank_lt_of_lexLt (f : Fin m → LinearQuery n r) (x : Fin n → G) {i j : Fin m}
    (h : lexLt f x i j) : lexRank f x i < lexRank f x j := by
  classical
  change (Finset.univ.filter fun k => lexLt f x k i).card <
    (Finset.univ.filter fun k => lexLt f x k j).card
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k hk => ?_).mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by simp [lexLt_irrefl]⟩)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases (Finset.mem_filter.mp hk).2 with h1 | ⟨e1, h1⟩ <;> rcases h with h2 | ⟨e2, h2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩

private theorem lexRank_injective (f : Fin m → LinearQuery n r) (x : Fin n → G) :
    Function.Injective (lexRank f x) := fun i j hij =>
  (lexLt_trichotomous f x i j).elim (fun h => absurd hij (ne_of_lt (lexRank_lt_of_lexLt f x h)))
    fun h => h.elim id fun h => absurd hij.symm (ne_of_lt (lexRank_lt_of_lexLt f x h))

/-- The unique rank permutation `Equiv.Perm (Fin m)` matching `lexLt f x`. -/
noncomputable def lexRankPerm (f : Fin m → LinearQuery n r) (x : Fin n → G) :
    Equiv.Perm (Fin m) :=
  Equiv.ofBijective (lexRank f x) ((Finite.injective_iff_bijective).mp (lexRank_injective f x))

/-- `lexRankPerm f x` strictly reflects and preserves `lexLt f x`. -/
theorem lexRankPerm_lt_iff (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) :
    lexRankPerm f x i < lexRankPerm f x j ↔ lexLt f x i j :=
  ⟨fun hlt => (lexLt_trichotomous f x i j).elim id fun h =>
    h.elim (fun heq => absurd (heq ▸ hlt) (lt_irrefl _))
      fun h => absurd (lexRank_lt_of_lexLt f x h) (not_lt.mpr hlt.le),
    lexRank_lt_of_lexLt f x⟩

/-- Two inputs inducing the same strict lexicographic order `lexLt f` yield the same rank
permutation `lexRankPerm f`. -/
theorem lexRankPerm_eq_of_lexLt_iff (f : Fin m → LinearQuery n r) {x₁ x₂ : Fin n → G}
    (hiff : ∀ a b : Fin m, lexLt f x₁ a b ↔ lexLt f x₂ a b) :
    lexRankPerm f x₁ = lexRankPerm f x₂ := by
  classical
  ext i
  exact congrArg Finset.card (Finset.filter_congr (s := Finset.univ) fun j _ => hiff j i)

end LexOrder

section CompareAndSlots

variable {n r m : ℕ}

/-- One-query ternary comparison for `lexLt`: compares `(f i).eval x - (f j).eval x` against `0`
and breaks `.eq` ties by `decide (i < j)` with zero extra queries. -/
private def compareLexQ (f : Fin m → LinearQuery n r) (i j : Fin m) :
    FreeM (LinearSignQuery n (r + r)) Bool := do
  let ord ← LinearSignQuery.askM ((f i).sub (f j))
  match ord with
  | .lt => return true
  | .gt => return false
  | .eq => return decide (i < j)

private theorem eval_compareLexQ {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) :
    (compareLexQ f i j).eval (honestLinearOracle x) = true ↔ lexLt f x i j := by
  unfold compareLexQ lexLt
  simp only [FreeM.eval_bind, eval_askM, LinearQuery.eval_sub]
  cases h : compare ((f i).eval x - (f j).eval x) 0
  · simp [sub_lt_zero.mp (compare_lt_iff_lt.mp h)]
  · simp [sub_eq_zero.mp (compare_eq_iff_eq.mp h)]
  · have hgt := sub_pos.mp (compare_gt_iff_gt.mp h)
    simp [not_lt.mpr hgt.le, ne_of_gt hgt]

private theorem countQueries_compareLexQ {G : Type*} [AddCommGroup G] [LinearOrder G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) :
    (compareLexQ f i j).countQueries (honestLinearOracle x) = 1 := by
  unfold compareLexQ
  rw [FreeM.countQueries_bind, countQueries_askM, eval_askM]
  cases compare (((f i).sub (f j)).eval x) 0 <;> rfl

/-- The insertion slot of `u` into a list `sorted` according to permutation `π`:
the number of elements `a ∈ sorted` with `π a < π u`. -/
private def slot (π : Equiv.Perm (Fin m)) (sorted : List (Fin m)) (u : Fin m) : ℕ :=
  (sorted.filter fun a => decide (π a < π u)).length

private lemma slot_eq_index_of_pairwise (π : Equiv.Perm (Fin m)) (sorted : List (Fin m))
    (hsorted : sorted.Pairwise fun a b => π a < π b) (u : Fin m) (hu : u ∉ sorted) :
    (∀ (j : ℕ) (hj : j < sorted.length), j < slot π sorted u → π sorted[j] < π u) ∧
    (∀ (j : ℕ) (hj : j < sorted.length), slot π sorted u ≤ j → π u < π sorted[j]) := by
  induction sorted with
  | nil => exact ⟨by simp, by simp⟩
  | cons a rest ih =>
    rw [List.pairwise_cons] at hsorted
    simp only [List.mem_cons, not_or] at hu
    obtain ⟨ih1, ih2⟩ := ih hsorted.2 hu.2
    unfold slot at ih1 ih2 ⊢
    by_cases hlt : π a < π u
    · simp only [List.filter_cons, hlt, decide_true, ↓reduceIte, List.length_cons]
      refine ⟨fun j hj hjs => ?_, fun j hj hjs => ?_⟩
      · cases j with | zero => exact hlt | succ j => exact ih1 j (by omega) (by omega)
      · cases j with | zero => omega | succ j => exact ih2 j (by omega) (by omega)
    · have hgt : π u < π a :=
        lt_of_le_of_ne (not_lt.mp hlt) fun h => hu.1 (π.injective h)
      have hfilt : (rest.filter fun b => decide (π b < π u)) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb => by
          simpa using not_lt.mpr (hgt.trans (hsorted.1 b hb)).le
      simp only [List.filter_cons, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
        hfilt, List.length_nil]
      refine ⟨fun _ _ h => by omega, fun j hj _ => ?_⟩
      cases j with
      | zero => exact hgt
      | succ j => exact hgt.trans (hsorted.1 _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hj)))

/-- Count of surviving permutations in `Γ` placing `u` at insertion slot `t`. -/
private def slotCount (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m)) (u : Fin m)
    (t : ℕ) : ℕ :=
  (Γ.filter fun π => slot π sorted u = t).card

/-- Prefix sum `∑ j < t, slotCount Γ sorted u j`. -/
private def slotPrefix (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m)) (u : Fin m)
    (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range t, slotCount Γ sorted u j

/-- Integer midpoint `2 * P(t) + c(t)` of slot `t` in `[0, 2 * Γ.card]`. -/
private def slotMid (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m)) (u : Fin m)
    (t : ℕ) : ℕ :=
  2 * slotPrefix Γ sorted u t + slotCount Γ sorted u t

private lemma slotMid_dist (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m))
    (u : Fin m) {a b : ℕ} (hab : a < b) :
    slotMid Γ sorted u a + slotCount Γ sorted u a + slotCount Γ sorted u b ≤
      slotMid Γ sorted u b := by
  have := Finset.sum_le_sum_of_subset (f := slotCount Γ sorted u) (Finset.range_mono hab)
  rw [Finset.sum_range_succ] at this
  unfold slotMid slotPrefix
  omega

private lemma slotMid_le_two_mul_card (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m))
    (u : Fin m) {t : ℕ} (ht : t ≤ sorted.length) :
    slotMid Γ sorted u t ≤ 2 * Γ.card := by
  have h1 : ∑ j ∈ Finset.range (t + 1), slotCount Γ sorted u j ≤
      ∑ j ∈ Finset.range (sorted.length + 1), slotCount Γ sorted u j :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ ht))
  have htot : ∑ j ∈ Finset.range (sorted.length + 1), slotCount Γ sorted u j = Γ.card :=
    (Finset.card_eq_sum_card_fiberwise fun _ _ =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (List.length_filter_le _ _))).symm
  rw [Finset.sum_range_succ, htot] at h1
  unfold slotMid slotPrefix
  omega

/-- Active slots in `[0, sorted.length]` whose midpoint lies in `[L, R]`. -/
private def activeSlotsIn (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m)) (u : Fin m)
    (L R : ℕ) : List ℕ :=
  (List.range (sorted.length + 1)).filter fun t =>
    decide (0 < slotCount Γ sorted u t ∧ L ≤ slotMid Γ sorted u t ∧ slotMid Γ sorted u t ≤ R)

/-- Pure-`ℕ` dyadic-midpoint bisection isolating the insertion slot of `u` into `sorted`. -/
private def dyadicFind (f : Fin m → LinearQuery n r) (Γ : Finset (Equiv.Perm (Fin m)))
    (sorted : List (Fin m)) (u : Fin m) (L R : ℕ) : FreeM (LinearSignQuery n (r + r)) ℕ :=
  match activeSlotsIn Γ sorted u L R with
  | [] => pure 0
  | [t] => pure t
  | t₁ :: t₂ :: rest =>
    if hLR : L < R then
      match (t₁ :: t₂ :: rest).filter fun t => decide (slotMid Γ sorted u t ≤ (L + R) / 2) with
      | [] => dyadicFind f Γ sorted u ((L + R) / 2 + 1) R
      | _ :: _ =>
        match (t₁ :: t₂ :: rest).filter fun t => decide ((L + R) / 2 < slotMid Γ sorted u t) with
        | [] => dyadicFind f Γ sorted u L ((L + R) / 2)
        | j :: _ =>
          if hj : 0 < j ∧ j - 1 < sorted.length then do
            let isLt ← compareLexQ f u sorted[j - 1]
            if isLt then
              dyadicFind f Γ sorted u L ((L + R) / 2)
            else
              dyadicFind f Γ sorted u ((L + R) / 2 + 1) R
          else
            pure t₁
    else
      pure t₁
termination_by R - L
decreasing_by all_goals omega

private lemma mem_activeSlotsIn {Γ : Finset (Equiv.Perm (Fin m))} {sorted : List (Fin m)}
    {u : Fin m} {L R t : ℕ} :
    t ∈ activeSlotsIn Γ sorted u L R ↔
      t ≤ sorted.length ∧ 0 < slotCount Γ sorted u t ∧
      L ≤ slotMid Γ sorted u t ∧ slotMid Γ sorted u t ≤ R := by
  simp only [activeSlotsIn, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.lt_succ_iff]

private lemma dyadicFind_pow_step {q cnt sub d : ℕ} (hdist : cnt < d) (hsub : 2 * sub ≤ d)
    (hcnt : q = 0 ∨ 2 ^ q * cnt ≤ 2 * sub) : 2 ^ (1 + q) * cnt ≤ 2 * d := by
  rcases hcnt with rfl | hpow
  · simp only [add_zero, pow_one]
    omega
  · rw [pow_add, pow_one, mul_assoc]
    omega

private lemma dyadicFind_cmp_iff {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : Fin m → LinearQuery n r) (sorted : List (Fin m)) (u : Fin m)
    (x : Fin n → G) (hsorted : sorted.Pairwise fun a b => lexLt f x a b) (hu : u ∉ sorted)
    {j : ℕ} (hj_pos : 0 < j) (hj_lt : j - 1 < sorted.length) :
    (compareLexQ f u sorted[j - 1]).eval (honestLinearOracle x) = true ↔
      slot (lexRankPerm f x) sorted u < j := by
  have hslot := slot_eq_index_of_pairwise (lexRankPerm f x) sorted
    (hsorted.imp fun h => (lexRankPerm_lt_iff f x _ _).mpr h) u hu
  rw [eval_compareLexQ, ← lexRankPerm_lt_iff]
  exact ⟨fun hlt => not_le.mp fun hge => lt_asymm hlt (hslot.1 (j - 1) hj_lt (by omega)),
    fun hlt => hslot.2 (j - 1) hj_lt (by omega)⟩

private lemma dyadicFind_active_bounds {Γ : Finset (Equiv.Perm (Fin m))} {sorted : List (Fin m)}
    {u : Fin m} {L R pos t₁ t₂ : ℕ} {rest : List ℕ}
    (hact : activeSlotsIn Γ sorted u L R = t₁ :: t₂ :: rest)
    (hpos : pos ∈ activeSlotsIn Γ sorted u L R) :
    L < R ∧ slotCount Γ sorted u pos < R - L := by
  have hpw := List.pairwise_cons.mp
    (hact ▸ List.Pairwise.filter _ List.pairwise_lt_range : (t₁ :: t₂ :: rest).Pairwise (· < ·))
  have hpos_i := mem_activeSlotsIn.mp hpos
  have ht₁ := mem_activeSlotsIn.mp (hact.symm ▸ List.mem_cons_self)
  have ht₂ := mem_activeSlotsIn.mp (hact.symm ▸ List.mem_cons_of_mem t₁ List.mem_cons_self)
  have h12 := slotMid_dist Γ sorted u (hpw.1 t₂ List.mem_cons_self)
  rcases List.mem_cons.mp (hact ▸ hpos) with rfl | hmem'
  · omega
  · have := slotMid_dist Γ sorted u (hpw.1 pos hmem')
    omega

private lemma dyadicFind_split_bounds {Γ : Finset (Equiv.Perm (Fin m))} {sorted : List (Fin m)}
    {u : Fin m} {L R mid l₀ j : ℕ} {xs lrest rrest : List ℕ}
    (hact : activeSlotsIn Γ sorted u L R = xs)
    (hleft : xs.filter (fun t => decide (slotMid Γ sorted u t ≤ mid)) = l₀ :: lrest)
    (hright : xs.filter (fun t => decide (mid < slotMid Γ sorted u t)) = j :: rrest) :
    (0 < j ∧ j - 1 < sorted.length) ∧ mid < slotMid Γ sorted u j := by
  have hl₀ := List.mem_filter.mp (hleft.symm ▸ List.mem_cons_self)
  have hj := List.mem_filter.mp (hright.symm ▸ List.mem_cons_self)
  have hj_i := mem_activeSlotsIn.mp (hact.symm ▸ hj.1)
  simp only [decide_eq_true_eq] at hl₀ hj
  have hl₀_lt_j : l₀ < j := not_le.mp fun hge => by
    rcases hge.eq_or_lt with rfl | hlt
    · omega
    · have := slotMid_dist Γ sorted u hlt
      omega
  exact ⟨by omega, hj.2⟩

private lemma dyadicFind_spec {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (f : Fin m → LinearQuery n r) (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m))
    (u : Fin m) (x : Fin n → G) (hsorted : sorted.Pairwise fun a b => lexLt f x a b)
    (hu : u ∉ sorted) (hmem : lexRankPerm f x ∈ Γ) (L R : ℕ)
    (hL : L ≤ slotMid Γ sorted u (slot (lexRankPerm f x) sorted u))
    (hR : slotMid Γ sorted u (slot (lexRankPerm f x) sorted u) ≤ R) :
    (dyadicFind f Γ sorted u L R).eval (honestLinearOracle x) = slot (lexRankPerm f x) sorted u ∧
    ((dyadicFind f Γ sorted u L R).countQueries (honestLinearOracle x) = 0 ∨
      2 ^ (dyadicFind f Γ sorted u L R).countQueries (honestLinearOracle x) *
        slotCount Γ sorted u (slot (lexRankPerm f x) sorted u) ≤ 2 * (R - L)) := by
  set pos := slot (lexRankPerm f x) sorted u
  have hpos_active : pos ∈ activeSlotsIn Γ sorted u L R := mem_activeSlotsIn.mpr
    ⟨List.length_filter_le _ _, Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩, hL, hR⟩
  have hact_pw : (activeSlotsIn Γ sorted u L R).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  unfold dyadicFind
  cases hact : activeSlotsIn Γ sorted u L R with
  | nil => exact absurd (hact ▸ hpos_active) List.not_mem_nil
  | cons t₁ tail =>
    cases tail with
    | nil => exact ⟨by simp [List.mem_singleton.mp (hact ▸ hpos_active)], Or.inl rfl⟩
    | cons t₂ rest =>
      obtain ⟨hLR, hpos_dist⟩ := dyadicFind_active_bounds hact hpos_active
      rw [hact] at hpos_active hact_pw
      simp only [hLR, ↓reduceDIte]
      set mid := (L + R) / 2
      cases hleft : (t₁ :: t₂ :: rest).filter (fun t => decide (slotMid Γ sorted u t ≤ mid)) with
      | nil =>
        exact (dyadicFind_spec f Γ sorted u x hsorted hu hmem (mid + 1) R
          (Nat.succ_le_of_lt (by simpa using List.filter_eq_nil_iff.mp hleft pos hpos_active))
          hR).imp_right fun h => h.imp_right fun h => h.trans (Nat.mul_le_mul_left 2 (by omega))
      | cons l₀ lrest =>
        cases hright :
            (t₁ :: t₂ :: rest).filter (fun t => decide (mid < slotMid Γ sorted u t)) with
        | nil =>
          exact (dyadicFind_spec f Γ sorted u x hsorted hu hmem L mid hL
            (by simpa using List.filter_eq_nil_iff.mp hright pos hpos_active)).imp_right fun h =>
              h.imp_right fun h => h.trans (Nat.mul_le_mul_left 2 (by omega))
        | cons j rrest =>
          obtain ⟨hj_bounds, hj_gt⟩ := dyadicFind_split_bounds hact hleft hright
          dsimp only
          rw [dite_eq_left hj_bounds]
          simp only [FreeM.eval_bind, FreeM.countQueries_bind, countQueries_compareLexQ]
          have hcmp := dyadicFind_cmp_iff f sorted u x hsorted hu hj_bounds.1 hj_bounds.2
          by_cases hpos_lt_j : pos < j
          · simp only [hcmp.mpr hpos_lt_j, ↓reduceIte]
            have hle : slotMid Γ sorted u pos ≤ mid := not_lt.mp fun hgt =>
              (List.mem_cons.mp (hright ▸ List.mem_filter.mpr
                ⟨hpos_active, decide_eq_true hgt⟩)).elim
                (fun h => lt_irrefl _ (h ▸ hpos_lt_j)) fun h => lt_asymm hpos_lt_j
                  ((List.pairwise_cons.mp (hright ▸ List.Pairwise.filter _ hact_pw)).1 pos h)
            exact (dyadicFind_spec f Γ sorted u x hsorted hu hmem L mid hL hle).imp_right
              (Or.inr <| dyadicFind_pow_step hpos_dist (by omega) ·)
          · simp only [Bool.eq_false_iff.mpr (mt hcmp.mp hpos_lt_j), Bool.false_eq_true, ↓reduceIte]
            have hgt : mid < slotMid Γ sorted u pos :=
              (not_lt.mp hpos_lt_j).eq_or_lt.elim (· ▸ hj_gt) fun hlt => by
                have := slotMid_dist Γ sorted u hlt
                omega
            exact (dyadicFind_spec f Γ sorted u x hsorted hu hmem (mid + 1) R hgt hR).imp_right
              (Or.inr <| dyadicFind_pow_step hpos_dist (by omega) ·)
termination_by R - L

end CompareAndSlots

section FredmanSort

variable {n r m : ℕ}

/-- Insert `u` at position `pos` in a list `xs`. -/
private def insertAt {α : Type*} : List α → ℕ → α → List α
  | xs, 0, u => u :: xs
  | [], _ + 1, u => [u]
  | x :: xs, pos + 1, u => x :: insertAt xs pos u

private lemma insertAt_perm {α : Type*} (xs : List α) (pos : ℕ) (u : α) :
    (insertAt xs pos u).Perm (u :: xs) := by
  fun_induction insertAt xs pos u with
  | case1 | case2 => exact .refl _
  | case3 x xs pos u ih => exact (ih.cons x).trans (.swap u x xs)

private lemma insertAt_pairwise {α : Type*} {R : α → α → Prop} (xs : List α) (hxs : xs.Pairwise R)
    (pos : ℕ) (u : α)
    (hbefore : ∀ (j : ℕ) (hj : j < xs.length), j < pos → R xs[j] u)
    (hafter : ∀ (j : ℕ) (hj : j < xs.length), pos ≤ j → R u xs[j]) :
    (insertAt xs pos u).Pairwise R := by
  fun_induction insertAt xs pos u with
  | case1 xs =>
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hxs⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    exact hafter j hj (Nat.zero_le _)
  | case2 => exact List.pairwise_singleton R _
  | case3 x xs pos u ih =>
    rw [List.pairwise_cons] at hxs ⊢
    refine ⟨fun y hy => (List.mem_cons.mp ((insertAt_perm xs pos u).subset hy)).elim
      (· ▸ hbefore 0 (by simp) (Nat.zero_lt_succ _)) (hxs.1 y),
      ih hxs.2 (fun j hj hjp => hbefore (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hjp))
        (fun j hj hjp => hafter (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_le_succ hjp))⟩

/-- Recursive insertion loop of Fredman sorting, inserting items `k, k + 1, ..., m - 1`
into `sorted` while shrinking the consistent permutation family `Γ`. -/
private def fredmanInsertLoop (f : Fin m → LinearQuery n r) (k : ℕ) (sorted : List (Fin m))
    (Γ : Finset (Equiv.Perm (Fin m))) : FreeM (LinearSignQuery n (r + r)) (List (Fin m)) :=
  if hk : k < m then do
    let u : Fin m := ⟨k, hk⟩
    let pos ← dyadicFind f Γ sorted u 0 (2 * Γ.card)
    let sorted' := insertAt sorted pos u
    let Γ' := Γ.filter fun π => slot π sorted u = pos
    fredmanInsertLoop f (k + 1) sorted' Γ'
  else
    pure sorted
termination_by m - k
decreasing_by omega

/-- Pure-`ℕ` dyadic-midpoint Fredman sorting program in `FreeM (LinearSignQuery n (r + r))`. -/
def fredmanSort (f : Fin m → LinearQuery n r) (Γ : Finset (Equiv.Perm (Fin m))) :
    FreeM (LinearSignQuery n (r + r)) (List (Fin m)) :=
  if hm : 0 < m then
    fredmanInsertLoop f 1 [⟨0, hm⟩] Γ
  else
    pure []

private lemma fredmanInsertLoop_spec {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : Fin m → LinearQuery n r) (x : Fin n → G)
    (k : ℕ) (hk : k ≤ m) (sorted : List (Fin m)) (Γ : Finset (Equiv.Perm (Fin m)))
    (hpw : sorted.Pairwise (lexLt f x)) (hperm : sorted.Perm ((List.finRange m).take k))
    (hmem : lexRankPerm f x ∈ Γ) :
    ((fredmanInsertLoop f k sorted Γ).eval (honestLinearOracle x)).Pairwise (lexLt f x) ∧
    ((fredmanInsertLoop f k sorted Γ).eval (honestLinearOracle x)).Perm (List.finRange m) ∧
    2 ^ (fredmanInsertLoop f k sorted Γ).countQueries (honestLinearOracle x) ≤
      4 ^ (m - k) * Γ.card := by
  unfold fredmanInsertLoop
  by_cases hlt : k < m
  · set u : Fin m := ⟨k, hlt⟩
    have hu_not_mem : u ∉ sorted := fun h => by
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp (hperm.subset h)
      simp only [List.length_take, List.length_finRange, lt_min_iff, List.getElem_take,
        List.getElem_finRange] at hj hjeq
      have : j = k := congrArg Fin.val hjeq
      omega
    obtain ⟨hfind_ev, hfind_q⟩ := dyadicFind_spec f Γ sorted u x hpw hu_not_mem hmem 0
      (2 * Γ.card) (Nat.zero_le _) (slotMid_le_two_mul_card Γ sorted u (List.length_filter_le _ _))
    set pos := slot (lexRankPerm f x) sorted u
    set sorted' := insertAt sorted pos u
    set Γ' := Γ.filter fun π => slot π sorted u = pos
    have hslot := slot_eq_index_of_pairwise (lexRankPerm f x) sorted
      (hpw.imp fun h => (lexRankPerm_lt_iff f x _ _).mpr h) u hu_not_mem
    have hpw' : sorted'.Pairwise (lexLt f x) := insertAt_pairwise sorted hpw pos u
      (fun j hj hjp => (lexRankPerm_lt_iff f x _ _).mp (hslot.1 j hj hjp))
      (fun j hj hjp => (lexRankPerm_lt_iff f x _ _).mp (hslot.2 j hj hjp))
    have hperm' : sorted'.Perm ((List.finRange m).take (k + 1)) := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hlt)]
      simp only [Option.toList_some, List.getElem_finRange]
      exact (insertAt_perm sorted pos u).trans
        ((hperm.cons u).trans (List.perm_append_singleton u _).symm)
    obtain ⟨ih_pw, ih_perm, ih_q⟩ := fredmanInsertLoop_spec f x (k + 1) hlt sorted' Γ' hpw' hperm'
      (Finset.mem_filter.mpr ⟨hmem, rfl⟩)
    simp only [hlt, ↓reduceDIte, FreeM.eval_bind, FreeM.countQueries_bind]
    rw [show (⟨k, hlt⟩ : Fin m) = u from rfl, hfind_ev]
    refine ⟨ih_pw, ih_perm, ?_⟩
    set q₁ := (dyadicFind f Γ sorted u 0 (2 * Γ.card)).countQueries (honestLinearOracle x)
    set q₂ := (fredmanInsertLoop f (k + 1) sorted' Γ').countQueries (honestLinearOracle x)
    have hstep : 2 ^ q₁ * Γ'.card ≤ 4 * Γ.card := hfind_q.elim
      (fun h0 => by
        rw [h0, pow_zero, one_mul]
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega))
      fun hpow => by
        change 2 ^ q₁ * slotCount Γ sorted u pos ≤ 4 * Γ.card
        omega
    calc 2 ^ (q₁ + q₂) = 2 ^ q₁ * 2 ^ q₂ := pow_add 2 q₁ q₂
      _ ≤ 2 ^ q₁ * (4 ^ (m - (k + 1)) * Γ'.card) := Nat.mul_le_mul_left _ ih_q
      _ = 4 ^ (m - (k + 1)) * (2 ^ q₁ * Γ'.card) := by ring
      _ ≤ 4 ^ (m - (k + 1)) * (4 * Γ.card) := Nat.mul_le_mul_left _ hstep
      _ = 4 ^ (m - k) * Γ.card := by
        rw [show m - k = m - (k + 1) + 1 by omega, pow_succ]
        ring
  · have hkm : k = m := by omega
    subst hkm
    simp only [lt_irrefl, ↓reduceDIte, FreeM.eval_pure, FreeM.countQueries_pure,
      Nat.sub_self, pow_zero, one_mul]
    rw [List.take_of_length_le (by simp)] at hperm
    exact ⟨hpw, hperm, Finset.card_pos.mpr ⟨lexRankPerm f x, hmem⟩⟩
termination_by m - k

private lemma fredmanSort_pos_spec {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : Fin m → LinearQuery n r) (Γ : Finset (Equiv.Perm (Fin m)))
    (x : Fin n → G) (hm : 0 < m) (hmem : lexRankPerm f x ∈ Γ) :
    ((fredmanSort f Γ).eval (honestLinearOracle x)).Pairwise (lexLt f x) ∧
    ((fredmanSort f Γ).eval (honestLinearOracle x)).Perm (List.finRange m) ∧
    2 ^ (fredmanSort f Γ).countQueries (honestLinearOracle x) ≤ 4 ^ (m - 1) * Γ.card := by
  unfold fredmanSort
  simp only [hm, ↓reduceDIte]
  cases m with
  | zero => omega
  | succ m' =>
    exact fredmanInsertLoop_spec f x 1 hm [⟨0, hm⟩] Γ (List.pairwise_singleton _ _)
      (by simp [List.finRange_succ]) hmem

/-- Correctness of `fredmanSort`: returns a permutation of `List.finRange m` sorted strictly
by `lexLt f x` (and hence non-decreasingly by `(f ·).eval x`). -/
theorem eval_fredmanSort {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (f : Fin m → LinearQuery n r) (Γ : Finset (Equiv.Perm (Fin m))) (x : Fin n → G)
    (hmem : lexRankPerm f x ∈ Γ) :
    ((fredmanSort f Γ).eval (honestLinearOracle x)).Pairwise (lexLt f x) ∧
    ((fredmanSort f Γ).eval (honestLinearOracle x)).Perm (List.finRange m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [fredmanSort]
  · exact ⟨(fredmanSort_pos_spec f Γ x hm hmem).1, (fredmanSort_pos_spec f Γ x hm hmem).2.1⟩

/-- Fredman's sorting theorem (Fredman, 1976): sorting `m` linear forms whose realized rank
permutation lies in `Γ` takes at most `Nat.log 2 Γ.card + 2 * (m - 1)` ternary linear queries. -/
theorem countQueries_fredmanSort_le {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : Fin m → LinearQuery n r) (Γ : Finset (Equiv.Perm (Fin m)))
    (x : Fin n → G) (hmem : lexRankPerm f x ∈ Γ) :
    (fredmanSort f Γ).countQueries (honestLinearOracle x) ≤
      Nat.log 2 Γ.card + 2 * (m - 1) := by
  by_cases hm : 0 < m
  · have hpow := (fredmanSort_pos_spec f Γ x hm hmem).2.2
    rw [show (4 : ℕ) ^ (m - 1) = 2 ^ (2 * (m - 1)) from (pow_mul 2 2 (m - 1)).symm] at hpow
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (hpow.trans_lt (by nat_log : 2 ^ (2 * (m - 1)) * Γ.card <
        2 ^ (Nat.log 2 Γ.card + 2 * (m - 1) + 1)))
    omega
  · simp [fredmanSort, hm]

end FredmanSort

end Cslib.Query.ThreeSum
