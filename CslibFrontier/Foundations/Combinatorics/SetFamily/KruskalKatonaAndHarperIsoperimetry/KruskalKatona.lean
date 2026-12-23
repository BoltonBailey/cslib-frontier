/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Colex
public import Mathlib.Combinatorics.SetFamily.Shadow
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.UpperLower.Basic

import CslibFrontier.Foundations.Combinatorics.SetFamily.KruskalKatonaAndHarperIsoperimetry.Internal
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card

/-!
# Kruskal–Katona Theorem, Binomial Cascades, Lovász Bound, and `f`-Vectors

Strictly zero-`Real`, zero-`Complex`, zero-`ℚ`, and completely computable development of
Kruskal (1963) – Katona (1968) shadow bounds, binomial cascade representations, Lovász's (1979)
unrestricted integer-binomial shadow bound, and the Kruskal–Katona–Schützenberger `f`-vector
characterizations on finite abstract simplicial complexes.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.KruskalKatonaAndHarper

open scoped BigOperators FinsetFamily symmDiff

/-- Initial segment of the first `m` subsets in `Finset.univ.powersetCard k` under Mathlib's
colexicographic order `toColex`. -/
@[expose] def colexInitSeg (n k m : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A =>
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter
      fun B => toColex B < toColex A).card < m

/-- Predicate asserting that `as = [a_k, …, a_t]` (`t ≥ 1`) is a valid strictly decreasing
`k`-binomial cascade representation `m = ∑ C(a_r, r)` with `a_r ≥ r`. -/
@[expose] def IsBinomCascade (k m : ℕ) (as : List ℕ) : Prop :=
  as.length ≤ k ∧
    (∀ i j : Fin as.length, i < j → as[j.val] < as[i.val]) ∧
    (∀ i : Fin as.length, k - i.val ≤ as[i.val]) ∧
    (∑ i : Fin as.length, (as[i.val]).choose (k - i.val)) = m

/-- Computable canonical `k`-binomial cascade of `m` (`[]` when `k = 0` or `m = 0`). -/
@[expose] def binomCascade : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _, 0 => []
  | k + 1, m + 1 =>
    let a := ((Finset.range (m + k + 2)).filter fun x => x.choose (k + 1) ≤ m + 1).sup id
    a :: binomCascade k (m + 1 - a.choose (k + 1))

/-- Kruskal–Katona `1`-step cascade shadow operator `∂_k(m) = ∑ C(a_r, r - 1)`. -/
@[expose] def cascadeShadow (k m : ℕ) : ℕ :=
  let as := binomCascade k m
  ∑ i : Fin as.length, (as[i.val]).choose (k - 1 - i.val)

/-- Kruskal–Katona `s`-step iterated cascade shadow operator `∂_k^{(s)}(m)`. -/
@[expose] def cascadeIterShadow (k s m : ℕ) : ℕ :=
  let as := binomCascade k m
  ∑ i : Fin as.length, if s + i.val ≤ k then (as[i.val]).choose (k - i.val - s) else 0

private theorem card_powersetCard_univ (n k : ℕ) :
    ((Finset.univ : Finset (Fin n)).powersetCard k).card = n.choose k := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Strict colexicographic order on `Finset (Fin n)` agrees with strict inequality of binary codes
`∑ i ∈ A, 2 ^ i.val`, and `colexInitSeg n k m` has exact cardinality `min m (n.choose k)`. -/
theorem toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg (n k m : ℕ) :
    (∀ A B : Finset (Fin n),
      toColex A < toColex B ↔ (∑ i ∈ A, 2 ^ i.val) < ∑ i ∈ B, 2 ^ i.val) ∧
      (colexInitSeg n k m).card = min m (n.choose k) := by
  constructor
  · intro A B
    rw [← Finset.Colex.toColex_image_lt_toColex_image Fin.val_strictMono,
      ← Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex (n := 2) le_rfl,
      Finset.sum_image (fun _ _ _ _ h => Fin.ext h),
      Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
  · simpa only [colexInitSeg, card_powersetCard_univ] using
      Internal.card_filter_rank_lt ((Finset.univ : Finset (Fin n)).powersetCard k)
        (fun A B => toColex A < toColex B) (fun _ => lt_irrefl _) (fun _ _ _ => lt_trans)
        (fun _ _ hne => lt_or_gt_of_ne (fun h => hne (toColex_inj.mp h))) m

private theorem card_colexInitSeg (n k m : ℕ) : (colexInitSeg n k m).card = min m (n.choose k) :=
  (toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg n k m).right

private theorem isInitSeg_colexInitSeg (n k m : ℕ) :
    Finset.Colex.IsInitSeg (colexInitSeg n k m) k :=
  ⟨fun _ hA => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).left).right,
    fun _ B hA ⟨hBA, hBk⟩ => Internal.filter_rank_lt_downward
      ((Finset.univ : Finset (Fin n)).powersetCard k) (fun A B => toColex A < toColex B)
      (fun _ _ _ => lt_trans) hA (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hBk⟩) hBA⟩

private theorem colexInitSeg_mono {n k m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    colexInitSeg n k m₁ ⊆ colexInitSeg n k m₂ :=
  Internal.filter_rank_lt_mono
    ((Finset.univ : Finset (Fin n)).powersetCard k) (fun A B => toColex A < toColex B) h

private theorem colexInitSeg_eq_powersetCard {n k m : ℕ} (hm : n.choose k ≤ m) :
    colexInitSeg n k m = (Finset.univ : Finset (Fin n)).powersetCard k :=
  Internal.filter_rank_lt_eq_self ((Finset.univ : Finset (Fin n)).powersetCard k)
    (fun A B => toColex A < toColex B) (fun _ => lt_irrefl _) (by simpa using hm)

private theorem eq_colexInitSeg_of_isInitSeg_card {n k m : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hinit : Finset.Colex.IsInitSeg ℱ k) (hcard : ℱ.card = m) :
    colexInitSeg n k m = ℱ :=
  hcard ▸ (Internal.eq_filter_rank_lt_of_downward ((Finset.univ : Finset (Fin n)).powersetCard k)
    (fun A B => toColex A < toColex B) (fun _ => lt_irrefl _) (fun _ _ _ => lt_trans)
    (fun _ _ hne => lt_or_gt_of_ne (fun h => hne (toColex_inj.mp h)))
    (fun _ hA => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hinit.left hA⟩)
    fun _ hA _ hB hBA => hinit.right hA ⟨hBA, (Finset.mem_powersetCard.mp hB).right⟩).symm

private theorem isBinomCascade_cons_iff {k m a : ℕ} {bs : List ℕ} :
    IsBinomCascade (k + 1) m (a :: bs) ↔
      k + 1 ≤ a ∧ (∀ j : Fin bs.length, bs[j.val] < a) ∧
        a.choose (k + 1) ≤ m ∧ IsBinomCascade k (m - a.choose (k + 1)) bs := by
  constructor
  · rintro ⟨hlen, hdec, hge, hsum⟩
    have hsum_split :
        a.choose (k + 1) + ∑ j : Fin bs.length, (bs[j.val]).choose (k - j.val) = m := by
      have h1 := Fin.sum_univ_succ (f := fun i : Fin (a :: bs).length =>
        ((a :: bs)[i.val]).choose (k + 1 - i.val))
      simpa [Nat.succ_sub_succ] using h1.symm.trans hsum
    refine ⟨by simpa using hge ⟨0, by simp⟩, fun j => by
        simpa using hdec ⟨0, by simp⟩ ⟨j.val + 1, by simp [j.isLt]⟩
          (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _)),
      by omega, by simp at hlen; omega, fun i j hij => by
        simpa using hdec ⟨i.val + 1, by simp [i.isLt]⟩ ⟨j.val + 1, by simp [j.isLt]⟩
          (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hij 1)),
      fun i => by simpa [Nat.succ_sub_succ] using hge ⟨i.val + 1, by simp [i.isLt]⟩, by omega⟩
  · rintro ⟨ha_ge, hlt_a, hale, hlen, hdec, hge, hsum⟩
    refine ⟨by simp; omega, fun i j hij => ?_, fun i => ?_, ?_⟩
    · rcases i with ⟨_ | i', hi⟩ <;> rcases j with ⟨_ | j', hj⟩
      · exact absurd hij (lt_irrefl _)
      · simpa using hlt_a ⟨j', by simp at hj; omega⟩
      · exact absurd hij (Nat.not_lt_zero _)
      · simpa using hdec ⟨i', by simp at hi; omega⟩ ⟨j', by simp at hj; omega⟩
          (Fin.mk_lt_mk.mpr (by simpa using hij))
    · rcases i with ⟨_ | i', hi⟩
      · simpa using ha_ge
      · simpa [Nat.succ_sub_succ] using hge ⟨i', by simp at hi; omega⟩
    · change (∑ i : Fin (bs.length + 1),
        ((a :: bs)[i.val]'(by simp [i.isLt])).choose (k + 1 - i.val)) = m
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Nat.sub_zero, Fin.val_succ,
        List.getElem_cons_succ, Nat.succ_sub_succ]
      change a.choose (k + 1) + ∑ j : Fin bs.length, (bs[j.val]).choose (k - j.val) = m
      omega

private theorem isBinomCascade_lt_choose {r m a : ℕ} {bs : List ℕ}
    (h : IsBinomCascade r m bs) (hlt : ∀ j : Fin bs.length, bs[j.val] < a) (hra : r ≤ a) :
    m < a.choose r := by
  induction bs generalizing r m a with
  | nil =>
    have hm0 : m = 0 := by simpa using h.right.right.right.symm
    exact hm0 ▸ Nat.choose_pos hra
  | cons b cs ih =>
    rcases r with _ | r'
    · have hlen := h.left
      simp at hlen
    · obtain ⟨hb_ge, hcs_lt, hble, hcs⟩ := isBinomCascade_cons_iff.mp h
      have hba : b < a := hlt ⟨0, by simp⟩
      have hsub_lt : m - b.choose (r' + 1) < b.choose r' := ih hcs hcs_lt (by omega)
      calc m = b.choose (r' + 1) + (m - b.choose (r' + 1)) := (Nat.add_sub_of_le hble).symm
        _ < b.choose (r' + 1) + b.choose r' := Nat.add_lt_add_left hsub_lt _
        _ = (b + 1).choose (r' + 1) := by rw [Nat.choose_succ_succ, add_comm]
        _ ≤ a.choose (r' + 1) := Nat.choose_le_choose _ hba

private theorem isBinomCascade_elems_lt_of_lt_choose {k m a : ℕ} {bs : List ℕ}
    (hbs : IsBinomCascade k m bs) (hm : m < a.choose k) :
    ∀ j : Fin bs.length, bs[j.val] < a := by
  intro j
  have hlen_pos : 0 < bs.length := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  by_contra hnot
  have hj0 : a ≤ bs[0]'hlen_pos := by
    rcases Nat.eq_zero_or_pos j.val with hjz | hjpos
    · simpa [hjz] using (by omega : a ≤ bs[j.val])
    · exact le_trans (by omega) (hbs.right.left ⟨0, hlen_pos⟩ j (Fin.mk_lt_mk.mpr hjpos)).le
  have hch : a.choose k ≤ m := calc
    a.choose k ≤ (bs[0]'hlen_pos).choose k := Nat.choose_le_choose k hj0
    _ ≤ ∑ i : Fin bs.length, (bs[i.val]).choose (k - i.val) := by
        simpa using Finset.single_le_sum (f := fun i : Fin bs.length =>
          (bs[i.val]).choose (k - i.val)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (⟨0, hlen_pos⟩ : Fin bs.length))
    _ = m := hbs.right.right.right
  omega

private theorem le_add_choose (a b : ℕ) : a ≤ (a + b).choose (b + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hstep : (a + (b + 1)).choose (b + 1 + 1) =
        (a + b).choose (b + 1) + (a + b).choose (b + 1 + 1) := by
      rw [show a + (b + 1) = (a + b) + 1 by omega]
      exact Nat.choose_succ_succ (a + b) (b + 1)
    omega

private theorem greedy_binom_spec (k m : ℕ) :
    let a := ((Finset.range (m + k + 2)).filter fun x => x.choose (k + 1) ≤ m + 1).sup id
    k + 1 ≤ a ∧ a.choose (k + 1) ≤ m + 1 ∧ m + 1 < (a + 1).choose (k + 1) := by
  let S := (Finset.range (m + k + 2)).filter fun x => x.choose (k + 1) ≤ m + 1
  let a := S.sup id
  have hk_mem : k + 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by rw [Nat.choose_self]; omega⟩
  have hne : S.Nonempty := ⟨k + 1, hk_mem⟩
  have hmax : S.max' hne = a := le_antisymm (Finset.le_sup (f := id) (Finset.max'_mem S hne))
    (Finset.sup_le fun x hx => Finset.le_max' S x hx)
  obtain ⟨ha_lt_range, ha_le⟩ := Finset.mem_filter.mp (hmax ▸ Finset.max'_mem S hne)
  have ha_lt : a < m + k + 2 := Finset.mem_range.mp ha_lt_range
  refine ⟨Finset.le_sup (f := id) hk_mem, ha_le, ?_⟩
  rcases (Nat.succ_le_of_lt ha_lt).eq_or_lt with heq | hlt
  · have hbig := le_add_choose (m + 2) k
    rw [show a + 1 = m + 2 + k by omega]
    omega
  · by_contra hnot
    have hle1 : a + 1 ≤ a := Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by dsimp only [a, S] at hnot ⊢; omega⟩)
    omega

private theorem isBinomCascade_binomCascade (k m : ℕ) (hk : 1 ≤ k ∨ m = 0) :
    IsBinomCascade k m (binomCascade k m) := by
  induction k generalizing m with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact ⟨by simp [binomCascade], fun i => Fin.elim0 i, fun i => Fin.elim0 i, Finset.sum_empty⟩
  | succ k ih =>
    cases m with
    | zero =>
      exact ⟨by simp [binomCascade], fun i => Fin.elim0 i, fun i => Fin.elim0 i, Finset.sum_empty⟩
    | succ m' =>
      rw [binomCascade, isBinomCascade_cons_iff]
      set a := ((Finset.range (m' + k + 2)).filter fun x => x.choose (k + 1) ≤ m' + 1).sup id
      obtain ⟨ha_ge, ha_le, ha1_gt⟩ := greedy_binom_spec k m'
      have hrem_lt : m' + 1 - a.choose (k + 1) < a.choose k := by
        have hstep : (a + 1).choose (k + 1) = a.choose k + a.choose (k + 1) :=
          Nat.choose_succ_succ a k
        dsimp only [a] at hstep ⊢
        omega
      have hsub_ok : 1 ≤ k ∨ m' + 1 - a.choose (k + 1) = 0 := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact Or.inr (by rw [Nat.choose_zero_right] at hrem_lt; omega)
        · exact Or.inl hkpos
      have hrec := ih (m' + 1 - a.choose (k + 1)) hsub_ok
      exact ⟨ha_ge, isBinomCascade_elems_lt_of_lt_choose hrec hrem_lt, ha_le, hrec⟩

/-- **Existence and uniqueness of `k`-binomial cascade representations.** -/
theorem existsUnique_isBinomCascade {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    IsBinomCascade k m (binomCascade k m) ∧
      ((binomCascade k m ≠ []) ↔ 1 ≤ m) ∧
      ∀ as : List ℕ, IsBinomCascade k m as → as = binomCascade k m := by
  have hne : (binomCascade k m ≠ []) ↔ 1 ≤ m := by
    cases k with
    | zero => omega
    | succ _ => cases m <;> simp [binomCascade]
  have huniq : ∀ k m (as : List ℕ), IsBinomCascade k m as → as = binomCascade k m := by
    intro k
    induction k with
    | zero =>
      intro m as has
      simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero has.left), binomCascade]
    | succ k' ih =>
      intro m as has
      cases m with
      | zero =>
        cases as with
        | nil => simp [binomCascade]
        | cons a bs =>
          obtain ⟨ha_ge, _, hale, _⟩ := isBinomCascade_cons_iff.mp has
          have hpos := Nat.choose_pos ha_ge
          omega
      | succ m' =>
        cases as with
        | nil =>
          have hsum := has.right.right.right
          simp at hsum
        | cons a bs =>
          obtain ⟨ha_ge, hlt_a, hale, hbs⟩ := isBinomCascade_cons_iff.mp has
          set g := ((Finset.range (m' + k' + 2)).filter fun x => x.choose (k' + 1) ≤ m' + 1).sup id
          obtain ⟨_, hg_le, hg1_gt⟩ := greedy_binom_spec k' m'
          have ha1_gt : m' + 1 < (a + 1).choose (k' + 1) := by
            have hrem := isBinomCascade_lt_choose hbs hlt_a (by omega)
            have hstep : (a + 1).choose (k' + 1) = a.choose k' + a.choose (k' + 1) :=
              Nat.choose_succ_succ a k'
            omega
          have hag : a = g := by_contra fun hne_ag => by
            rcases lt_or_gt_of_ne hne_ag with hlt | hgt
            · have : (a + 1).choose (k' + 1) ≤ g.choose (k' + 1) := Nat.choose_le_choose _ hlt
              dsimp only [g] at this
              omega
            · have : (g + 1).choose (k' + 1) ≤ a.choose (k' + 1) := Nat.choose_le_choose _ hgt
              dsimp only [g] at this
              omega
          have hbs' : IsBinomCascade k' (m' + 1 - g.choose (k' + 1)) bs := by rwa [hag] at hbs
          rw [hag, binomCascade]
          exact congrArg (List.cons g) (ih _ _ hbs')
  exact ⟨isBinomCascade_binomCascade k m (Or.inl hk), hne, huniq k m⟩

private theorem binomCascade_choose {k a : ℕ} (hk : 1 ≤ k) (hka : k ≤ a) :
    binomCascade k (a.choose k) = [a] :=
  ((existsUnique_isBinomCascade hk (a.choose k)).right.right [a]
    ⟨by simp [hk], fun i j hij => absurd (Fin.eq_zero i ▸ Fin.eq_zero j ▸ hij) (lt_irrefl _),
      fun i => by simpa [Fin.eq_zero i] using hka, by simp⟩).symm

private theorem cascadeShadow_of_eq {k m : ℕ} {as : List ℕ} (h : binomCascade k m = as) :
    cascadeShadow k m = ∑ i : Fin as.length, (as[i.val]).choose (k - 1 - i.val) := by
  cases h
  rfl

private theorem cascadeIterShadow_of_eq {k s m : ℕ} {as : List ℕ} (h : binomCascade k m = as) :
    cascadeIterShadow k s m =
      ∑ i : Fin as.length, if s + i.val ≤ k then (as[i.val]).choose (k - i.val - s) else 0 := by
  cases h
  rfl

private theorem cascadeShadow_zero (k : ℕ) : cascadeShadow k 0 = 0 := by
  cases k <;> rw [cascadeShadow_of_eq (as := []) (by simp [binomCascade])] <;> simp

private theorem cascadeIterShadow_zero (k s : ℕ) : cascadeIterShadow k s 0 = 0 := by
  cases k <;> rw [cascadeIterShadow_of_eq (as := []) (by simp [binomCascade])] <;> simp

private theorem cascadeIterShadow_choose {k s a : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (hka : k ≤ a) :
    cascadeIterShadow k s (a.choose k) = a.choose (k - s) := by
  rw [cascadeIterShadow_of_eq (binomCascade_choose (by omega) hka)]
  simp [hsk]

private theorem cascadeIterShadow_one_eq_cascadeShadow {k m : ℕ} (hk : 1 ≤ k) :
    cascadeIterShadow k 1 m = cascadeShadow k m := by
  simp only [cascadeIterShadow, cascadeShadow]
  have hlen := (existsUnique_isBinomCascade hk m).left.left
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ite_eq_left (by omega : 1 + i.val ≤ k)]
  congr 1
  omega

private theorem cascadeIterShadow_self_of_pos {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    cascadeIterShadow k k m = 1 := by
  have hlen_pos : 0 < (binomCascade k m).length :=
    List.length_pos_of_ne_nil (((existsUnique_isBinomCascade hk m).right.left).mpr hm)
  simp only [cascadeIterShadow]
  rw [Finset.sum_eq_single (⟨0, hlen_pos⟩ : Fin (binomCascade k m).length)]
  · simp
  · intro i _ hne0
    have : i.val ≠ 0 := fun h => hne0 (Fin.ext h)
    rw [ite_eq_right (by omega : ¬ (k + i.val ≤ k))]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private theorem cascadeIterShadow_cons {k s m a : ℕ} {bs : List ℕ}
    (hs : s ≤ k) (h : binomCascade (k + 1) m = a :: bs) :
    cascadeIterShadow (k + 1) s m = a.choose (k + 1 - s) +
      ∑ j : Fin bs.length, if s + j.val ≤ k then (bs[j.val]).choose (k - j.val - s) else 0 := by
  rw [cascadeIterShadow_of_eq h]
  change (∑ i : Fin (bs.length + 1),
    if s + i.val ≤ k + 1 then ((a :: bs)[i.val]'(by simp [i.isLt])).choose (k + 1 - i.val - s)
    else 0) = _
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, add_zero, show s ≤ k + 1 by omega, ↓reduceIte,
    List.getElem_cons_zero, Nat.sub_zero, Fin.val_succ, List.getElem_cons_succ, Nat.succ_sub_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [show s + (j.val + 1) ≤ k + 1 ↔ s + j.val ≤ k by omega]

@[local simp]
private theorem castSucc_mem_image_castSucc {n : ℕ} {B : Finset (Fin n)} {i : Fin n} :
    i.castSucc ∈ B.image Fin.castSucc ↔ i ∈ B :=
  ⟨fun h => by
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
    exact Fin.castSucc_injective n hji ▸ hj,
   Finset.mem_image_of_mem _⟩

@[local simp]
private theorem notMem_image_castSucc_last {n : ℕ} (B : Finset (Fin n)) :
    Fin.last n ∉ B.image Fin.castSucc := fun hm => by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
  exact (Fin.castSucc_lt_last i).ne hi

private theorem card_insert_last_castSucc {n : ℕ} (B : Finset (Fin n)) :
    (insert (Fin.last n) (B.image Fin.castSucc)).card = B.card + 1 := by
  rw [Finset.card_insert_of_notMem (notMem_image_castSucc_last B),
    Finset.card_image_of_injective _ (Fin.castSucc_injective n)]

private theorem eq_insert_last_of_mem_last {n : ℕ} {C : Finset (Fin (n + 1))}
    (hClast : Fin.last n ∈ C) :
    let BC : Finset (Fin n) := Finset.univ.filter fun i => i.castSucc ∈ C
    C = insert (Fin.last n) (BC.image Fin.castSucc) ∧ C.card = BC.card + 1 := by
  let BC : Finset (Fin n) := Finset.univ.filter fun i => i.castSucc ∈ C
  have hC_eq : C = insert (Fin.last n) (BC.image Fin.castSucc) := by
    ext j
    refine Fin.lastCases (by simp [hClast]) (fun i => ?_) j
    simp [BC, (Fin.castSucc_lt_last i).ne]
  exact ⟨hC_eq, by conv_lhs => rw [hC_eq, card_insert_last_castSucc]⟩

private theorem eq_image_castSucc_of_notMem_last {n : ℕ} {C : Finset (Fin (n + 1))}
    (hClast : Fin.last n ∉ C) :
    let BC : Finset (Fin n) := Finset.univ.filter fun i => i.castSucc ∈ C
    C = BC.image Fin.castSucc ∧ BC.card = C.card := by
  let BC : Finset (Fin n) := Finset.univ.filter fun i => i.castSucc ∈ C
  have hC_eq : C = BC.image Fin.castSucc := by
    ext j
    refine Fin.lastCases (by simp [hClast]) (fun i => by simp [BC]) j
  exact ⟨hC_eq, by rw [← Finset.card_image_of_injective BC (Fin.castSucc_injective n), ← hC_eq]⟩

private theorem toColex_lt_of_notMem_last_of_mem_last {n : ℕ} {A C : Finset (Fin (n + 1))}
    (hA : Fin.last n ∉ A) (hC : Fin.last n ∈ C) : toColex A < toColex C := by
  rw [Finset.Colex.toColex_lt_toColex_iff_max'_mem]
  have hne : A ≠ C := fun h => hA (h ▸ hC)
  refine ⟨hne, ?_⟩
  have hmax : (A ∆ C).max' (Finset.symmDiff_nonempty.mpr hne) = Fin.last n :=
    le_antisymm (Fin.le_last _) (Finset.le_max' _ _ (Finset.mem_symmDiff.mpr (Or.inr ⟨hC, hA⟩)))
  exact hmax ▸ hC

private theorem colexInitSeg_succ_split {n k m : ℕ} (hk : 1 ≤ k) (hlo : n.choose k ≤ m)
    (hhi : m ≤ (n + 1).choose k) :
    colexInitSeg (n + 1) k m =
      ((Finset.univ : Finset (Fin n)).powersetCard k).image (Finset.image Fin.castSucc) ∪
      (colexInitSeg n (k - 1) (m - n.choose k)).image
        (fun B => insert (Fin.last n) (B.image Fin.castSucc)) := by
  set L := ((Finset.univ : Finset (Fin n)).powersetCard k).image (Finset.image Fin.castSucc)
  set R := (colexInitSeg n (k - 1) (m - n.choose k)).image
    (fun B => insert (Fin.last n) (B.image Fin.castSucc))
  have hinj_cast : Function.Injective (Finset.image (Fin.castSucc : Fin n → Fin (n + 1))) :=
    Finset.image_injective (Fin.castSucc_injective n)
  have hinj_ins : Function.Injective
      (fun B : Finset (Fin n) => insert (Fin.last n) (B.image Fin.castSucc)) := fun _ _ h =>
    hinj_cast (by simpa using congrArg (·.erase (Fin.last n)) h)
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun _ hAL hAR => by
    obtain ⟨B₁, _, rfl⟩ := Finset.mem_image.mp hAL
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hAR
    exact notMem_image_castSucc_last B₁ (hEq ▸ Finset.mem_insert_self (Fin.last n) _)
  have hcard_union : (L ∪ R).card = m := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj_cast,
      Finset.card_image_of_injective _ hinj_ins, card_powersetCard_univ, card_colexInitSeg]
    have hrem : m - n.choose k ≤ n.choose (k - 1) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hch : (n + 1).choose (k' + 1) = n.choose k' + n.choose (k' + 1) :=
        Nat.choose_succ_succ n k'
      rw [Nat.add_sub_cancel]
      omega
    rw [min_eq_left hrem]
    omega
  refine eq_colexInitSeg_of_isInitSeg_card ⟨fun A hA => ?_, fun A C hA ⟨hCA, hCk⟩ => ?_⟩ hcard_union
  · rcases Finset.mem_union.mp hA with hAL | hAR
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hAL
      rw [Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
      exact (Finset.mem_powersetCard.mp hB).right
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hAR
      have := (isInitSeg_colexInitSeg n (k - 1) (m - n.choose k)).left hB
      simp only [card_insert_last_castSucc]
      omega
  · by_cases hClast : Fin.last n ∈ C
    · have hAlast : Fin.last n ∈ A :=
        by_contra fun hnot => lt_asymm hCA (toColex_lt_of_notMem_last_of_mem_last hnot hClast)
      have hAR : A ∈ R := (Finset.mem_union.mp hA).resolve_left fun hAL => by
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hAL
        exact notMem_image_castSucc_last B hAlast
      obtain ⟨BA, hBA, rfl⟩ := Finset.mem_image.mp hAR
      obtain ⟨hC_eq, hC_card⟩ := eq_insert_last_of_mem_last hClast
      set BC : Finset (Fin n) := Finset.univ.filter fun i => i.castSucc ∈ C
      have hBC_lt : toColex BC < toColex BA := by
        rw [← Finset.Colex.toColex_image_lt_toColex_image
            (fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr h)]
        have hsum := ((toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg (n + 1) k m).left
          _ _).mp (hC_eq ▸ hCA)
        rw [Finset.sum_insert (notMem_image_castSucc_last BC),
          Finset.sum_insert (notMem_image_castSucc_last BA)] at hsum
        exact ((toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg (n + 1) k m).left _ _).mpr
          (Nat.lt_of_add_lt_add_left hsum)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨BC, (isInitSeg_colexInitSeg n (k - 1) (m - n.choose k)).right hBA ⟨hBC_lt, by omega⟩,
          hC_eq.symm⟩)
    · obtain ⟨hC_eq, hBC_card⟩ := eq_image_castSucc_of_notMem_last hClast
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨_, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBC_card.trans hCk⟩, hC_eq.symm⟩)

private theorem colexInitSeg_succ_of_le {n k m : ℕ} (hm : m ≤ n.choose k) :
    colexInitSeg (n + 1) k m = (colexInitSeg n k m).image (Finset.image Fin.castSucc) := by
  refine eq_colexInitSeg_of_isInitSeg_card ⟨fun A hA => ?_, fun A C hA ⟨hCA, hCk⟩ => ?_⟩ (by
    rw [Finset.card_image_of_injective _ (Finset.image_injective (Fin.castSucc_injective n)),
      card_colexInitSeg, min_eq_left hm])
  · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    rw [Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
    exact (isInitSeg_colexInitSeg n k m).left hB
  · obtain ⟨BA, hBA, rfl⟩ := Finset.mem_image.mp hA
    have hClast : Fin.last n ∉ C := fun hmem =>
      lt_asymm hCA (toColex_lt_of_notMem_last_of_mem_last (notMem_image_castSucc_last BA) hmem)
    obtain ⟨hC_eq, hBC_card⟩ := eq_image_castSucc_of_notMem_last hClast
    have hBC_lt : toColex (Finset.univ.filter fun i : Fin n => i.castSucc ∈ C) < toColex BA := by
      rw [← Finset.Colex.toColex_image_lt_toColex_image
          (fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr h), ← hC_eq]
      exact hCA
    exact Finset.mem_image.mpr
      ⟨_, (isInitSeg_colexInitSeg n k m).right hBA ⟨hBC_lt, hBC_card.trans hCk⟩, hC_eq.symm⟩

private theorem shadow_iterate_image_castSucc {n : ℕ} (s : ℕ) (𝒜 : Finset (Finset (Fin n))) :
    ∂^[s] (𝒜.image (Finset.image (Fin.castSucc : Fin n → Fin (n + 1)))) =
      (∂^[s] 𝒜).image (Finset.image Fin.castSucc) := by
  have h1 : ∀ ℬ : Finset (Finset (Fin n)),
      ∂ (ℬ.image (Finset.image (Fin.castSucc : Fin n → Fin (n + 1)))) =
        (∂ ℬ).image (Finset.image Fin.castSucc) := fun ℬ => by
    ext C
    simp only [Finset.mem_shadow_iff, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨A, hA, rfl⟩, y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨A.erase x, ⟨A, hA, x, hx, rfl⟩, by rw [Finset.image_erase (Fin.castSucc_injective n)]⟩
    · rintro ⟨_, ⟨A, hA, x, hx, rfl⟩, rfl⟩
      exact ⟨A.image Fin.castSucc, ⟨A, hA, rfl⟩, x.castSucc, Finset.mem_image_of_mem _ hx,
        by rw [Finset.image_erase (Fin.castSucc_injective n)]⟩
  induction s generalizing 𝒜 with
  | zero => simp
  | succ s ih => simp only [Function.iterate_succ_apply, h1, ih]

private theorem shadow_iterate_powersetCard {n k s : ℕ} (hsk : s ≤ k) (hkn : k ≤ n) :
    ∂^[s] ((Finset.univ : Finset (Fin n)).powersetCard k) =
      (Finset.univ : Finset (Fin n)).powersetCard (k - s) := by
  ext B
  rw [Finset.mem_shadow_iterate_iff_exists_sdiff, Finset.mem_powersetCard]
  refine ⟨fun ⟨A, hA, hBA, hsd⟩ => ?_, fun ⟨_, hBc⟩ => ?_⟩
  · have := (Finset.mem_powersetCard.mp hA).right
    exact ⟨Finset.subset_univ _, by finset_card⟩
  · obtain ⟨A, hBA, _, hAc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ B)
      (by omega : B.card ≤ k) (by simpa only [Finset.card_univ, Fintype.card_fin] using hkn)
    exact ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩, hBA, by finset_card⟩

private theorem card_shadow_iterate_colexInitSeg_le (n k s m : ℕ) :
    (∂^[s] (colexInitSeg n k m)).card ≤ n.choose (k - s) := by
  rw [← card_powersetCard_univ n (k - s)]
  refine Finset.card_le_card fun B hB => ?_
  obtain ⟨A, hA, hBA, hsd⟩ := Finset.mem_shadow_iterate_iff_exists_sdiff.mp hB
  have := (isInitSeg_colexInitSeg n k m).left hA
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by finset_card⟩

private theorem shadow_iterate_union {α : Type*} [DecidableEq α] (s : ℕ)
    (𝒜 ℬ : Finset (Finset α)) :
    ∂^[s] (𝒜 ∪ ℬ) = ∂^[s] 𝒜 ∪ ∂^[s] ℬ := by
  ext C
  simp only [Finset.mem_union, Finset.mem_shadow_iterate_iff_exists_sdiff]
  grind

private theorem shadow_iterate_colexInitSeg_zero (n k s : ℕ) :
    ∂^[s] (colexInitSeg n k 0) = colexInitSeg n (k - s) (cascadeIterShadow k s 0) ∧
      (∂^[s] (colexInitSeg n k 0)).card = cascadeIterShadow k s 0 := by
  have he : ∀ r, colexInitSeg n r 0 = ∅ := fun r => by simp [colexInitSeg]
  simp [cascadeIterShadow_zero, he, Finset.shadow_iterate_empty]

private theorem shadow_iterate_colexInitSeg_aux (n : ℕ) :
    ∀ k s m : ℕ, 1 ≤ s → s ≤ k → m ≤ n.choose k →
      ∂^[s] (colexInitSeg n k m) = colexInitSeg n (k - s) (cascadeIterShadow k s m) ∧
        (∂^[s] (colexInitSeg n k m)).card = cascadeIterShadow k s m := by
  induction n with
  | zero =>
    intro k s m hs hsk hm
    rw [Nat.choose_eq_zero_of_lt (by omega)] at hm
    exact (Nat.eq_zero_of_le_zero hm) ▸ shadow_iterate_colexInitSeg_zero 0 k s
  | succ n ih =>
    intro k s m hs hsk hm
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · exact shadow_iterate_colexInitSeg_zero (n + 1) k s
    · rcases le_or_gt m (n.choose k) with hle | hgt
      · obtain ⟨hsh, hcard⟩ := ih k s m hs hsk hle
        have hcs_le := hcard ▸ card_shadow_iterate_colexInitSeg_le n k s m
        rw [colexInitSeg_succ_of_le hle, shadow_iterate_image_castSucc, hsh,
          ← colexInitSeg_succ_of_le hcs_le]
        exact ⟨rfl, by rw [card_colexInitSeg,
          min_eq_left (hcs_le.trans (Nat.choose_le_choose _ (Nat.le_succ n)))]⟩
      · rcases hsk.eq_or_lt with rfl | hsk_lt
        · obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp (by
            rw [card_colexInitSeg, min_eq_left hm]
            omega)
          have hsh_eq : ∂^[s] (colexInitSeg (n + 1) s m) = {∅} := by
            ext B
            rw [Finset.mem_shadow_iterate_iff_exists_sdiff, Finset.mem_singleton]
            refine ⟨fun ⟨A, hA, hBA, hsd⟩ => ?_, fun hB => hB ▸ ⟨A₀, hA₀, Finset.empty_subset A₀,
              by simp [(isInitSeg_colexInitSeg (n + 1) s m).left hA₀]⟩⟩
            have := (isInitSeg_colexInitSeg (n + 1) s m).left hA
            finset_card
          simp [cascadeIterShadow_self_of_pos hs hmpos, hsh_eq,
            colexInitSeg_eq_powersetCard (by simp : (n + 1).choose 0 ≤ 1)]
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have hkn1 : k' + 1 ≤ n + 1 := by_contra fun hlt => by
            rw [Nat.choose_eq_zero_of_lt (by omega)] at hm
            omega
          rcases hm.eq_or_lt with rfl | hmlt
          · rw [colexInitSeg_eq_powersetCard le_rfl, shadow_iterate_powersetCard (by omega) hkn1,
              cascadeIterShadow_choose hs hsk hkn1, colexInitSeg_eq_powersetCard le_rfl]
            exact ⟨rfl, card_powersetCard_univ _ _⟩
          · set m' := m - n.choose (k' + 1)
            have hm'_lt : m' < n.choose k' := by
              have hch : (n + 1).choose (k' + 1) = n.choose k' + n.choose (k' + 1) :=
                Nat.choose_succ_succ n k'
              omega
            have hkn : k' + 1 ≤ n := by_contra fun hlt => by
              rw [show n + 1 = k' + 1 by omega, Nat.choose_self] at hmlt
              rw [Nat.choose_eq_zero_of_lt (by omega)] at hgt
              omega
            have hrec := (existsUnique_isBinomCascade (k := k') (by omega) m').left
            have hcas_eq : binomCascade (k' + 1) m = n :: binomCascade k' m' :=
              ((existsUnique_isBinomCascade (k := k' + 1) (by omega) m).right.right _ <|
                isBinomCascade_cons_iff.mpr
                  ⟨hkn, isBinomCascade_elems_lt_of_lt_choose hrec hm'_lt, hgt.le, hrec⟩).symm
            have hcs_split : cascadeIterShadow (k' + 1) s m =
                n.choose (k' + 1 - s) + cascadeIterShadow k' s m' :=
              cascadeIterShadow_cons (by omega) hcas_eq
            obtain ⟨hsh_rec, hcard_rec⟩ := ih k' s m' hs (by omega) hm'_lt.le
            have hcs_rec_le := hcard_rec ▸ card_shadow_iterate_colexInitSeg_le n k' s m'
            have hsh_union : ∂^[s] (colexInitSeg (n + 1) (k' + 1) m) =
                ((Finset.univ : Finset (Fin n)).powersetCard (k' + 1 - s)).image
                  (Finset.image Fin.castSucc) ∪
                (∂^[s] (colexInitSeg n k' m')).image
                  (fun C => insert (Fin.last n) (C.image Fin.castSucc)) := by
              rw [colexInitSeg_succ_split (by omega) hgt.le hmlt.le, shadow_iterate_union,
                shadow_iterate_image_castSucc, shadow_iterate_powersetCard (by omega) hkn]
              ext D
              simp only [Finset.mem_union, Finset.mem_image,
                Finset.mem_shadow_iterate_iff_exists_sdiff]
              refine ⟨?_, ?_⟩
              · rintro (hL | ⟨_, ⟨B, hB, rfl⟩, hDA, hsd⟩)
                · exact Or.inl hL
                · have hBc := (isInitSeg_colexInitSeg n k' m').left hB
                  have hci := card_insert_last_castSucc B
                  by_cases hDlast : Fin.last n ∈ D
                  · obtain ⟨hD_eq, hcardD⟩ := eq_insert_last_of_mem_last hDlast
                    have hDC_sub : (Finset.univ.filter fun i : Fin n => i.castSucc ∈ D) ⊆ B :=
                      fun i hi => by
                        simpa [(Fin.castSucc_lt_last i).ne] using
                          hDA (Finset.mem_filter.mp hi).right
                    exact Or.inr ⟨_, ⟨B, hB, hDC_sub, by finset_card⟩, hD_eq.symm⟩
                  · obtain ⟨hD_eq, hDC_card⟩ := eq_image_castSucc_of_notMem_last hDlast
                    exact Or.inl ⟨_, Finset.mem_powersetCard.mpr
                      ⟨Finset.subset_univ _, by finset_card⟩, hD_eq.symm⟩
              · rintro (hL | ⟨C, ⟨B, hB, hCB, hsd⟩, rfl⟩)
                · exact Or.inl hL
                · have hsub := Finset.insert_subset_insert (Fin.last n)
                    (Finset.image_subset_image (f := Fin.castSucc) hCB)
                  exact Or.inr ⟨_, ⟨B, hB, rfl⟩, hsub, by
                    rw [Finset.card_sdiff_of_subset hsub, card_insert_last_castSucc,
                      card_insert_last_castSucc, Nat.add_sub_add_right,
                      ← Finset.card_sdiff_of_subset hCB, hsd]⟩
            have hcs_le_succ : cascadeIterShadow (k' + 1) s m ≤ (n + 1).choose (k' + 1 - s) := by
              rw [hcs_split, show k' + 1 - s = (k' - s) + 1 by omega,
                Nat.choose_succ_succ n (k' - s), add_comm]
              exact Nat.add_le_add_right hcs_rec_le _
            have hrhs := colexInitSeg_succ_split (n := n) (k := k' + 1 - s)
              (m := cascadeIterShadow (k' + 1) s m) (by omega) (by omega) hcs_le_succ
            rw [show cascadeIterShadow (k' + 1) s m - n.choose (k' + 1 - s) =
                cascadeIterShadow k' s m' by omega, show k' + 1 - s - 1 = k' - s by omega] at hrhs
            rw [hsh_union, hsh_rec, ← hrhs]
            exact ⟨rfl, by rw [card_colexInitSeg, min_eq_left hcs_le_succ]⟩

/-- **Exact shadow of colex initial segments:** `∂ (colexInitSeg n k m)` and iterated shadows
`∂^[s] (colexInitSeg n k m)` are themselves colex initial segments with exact cascade cardinalities.
-/
theorem shadow_colexInitSeg_eq {n k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ n.choose k) :
    ∂ (colexInitSeg n k m) = colexInitSeg n (k - 1) (cascadeShadow k m) ∧
      (∂ (colexInitSeg n k m)).card = cascadeShadow k m ∧
      ∀ s : ℕ, 1 ≤ s → s ≤ k →
        ∂^[s] (colexInitSeg n k m) = colexInitSeg n (k - s) (cascadeIterShadow k s m) ∧
          (∂^[s] (colexInitSeg n k m)).card = cascadeIterShadow k s m := by
  have h1 := shadow_iterate_colexInitSeg_aux n k 1 m le_rfl hk hm
  rw [Function.iterate_one, cascadeIterShadow_one_eq_cascadeShadow hk] at h1
  exact ⟨h1.left, h1.right, fun s hs hsk => shadow_iterate_colexInitSeg_aux n k s m hs hsk hm⟩

private theorem kruskal_katona_prep {n k : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ (Finset.univ : Finset (Fin n)).powersetCard k) :
    𝒜.card ≤ n.choose k ∧ (𝒜 : Set (Finset (Fin n))).Sized k ∧
      (colexInitSeg n k 𝒜.card).card ≤ 𝒜.card := by
  have hcard_le : 𝒜.card ≤ n.choose k :=
    card_powersetCard_univ n k ▸ Finset.card_le_card h𝒜
  exact ⟨hcard_le, fun _ hA => (Finset.mem_powersetCard.mp (h𝒜 hA)).right, by
    rw [card_colexInitSeg, min_eq_left hcard_le]⟩

/-- **Kruskal–Katona theorem (numerical cascade form):** `colexInitSeg n k 𝒜.card` minimizes shadow
cardinality, attaining exact lower bound `cascadeShadow k 𝒜.card`. -/
theorem kruskal_katona_shadow {n k : ℕ} (hk : 1 ≤ k) {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ (Finset.univ : Finset (Fin n)).powersetCard k) :
    (∂ (colexInitSeg n k 𝒜.card)).card ≤ (∂ 𝒜).card ∧
      cascadeShadow k 𝒜.card ≤ (∂ 𝒜).card := by
  obtain ⟨hcard_le, hsized, hCcard⟩ := kruskal_katona_prep h𝒜
  have hkk := Finset.kruskal_katona hsized hCcard (isInitSeg_colexInitSeg n k 𝒜.card)
  exact ⟨hkk, (shadow_colexInitSeg_eq hk hcard_le).right.left ▸ hkk⟩

/-- **Iterated `s`-step Kruskal–Katona theorem (numerical cascade form).** -/
theorem kruskal_katona_shadow_iterate {n k s : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k)
    {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ (Finset.univ : Finset (Fin n)).powersetCard k) :
    (∂^[s] (colexInitSeg n k 𝒜.card)).card ≤ (∂^[s] 𝒜).card ∧
      cascadeIterShadow k s 𝒜.card ≤ (∂^[s] 𝒜).card := by
  obtain ⟨hcard_le, hsized, hCcard⟩ := kruskal_katona_prep h𝒜
  have hkk : (∂^[s] (colexInitSeg n k 𝒜.card)).card ≤ (∂^[s] 𝒜).card :=
    Finset.iterated_kk hsized hCcard (isInitSeg_colexInitSeg n k 𝒜.card)
  exact ⟨hkk, ((shadow_colexInitSeg_eq (by omega) hcard_le).right.right s hs hsk).right ▸ hkk⟩

private theorem cascadeIterShadow_mono {k s u v : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (huv : u ≤ v) :
    cascadeIterShadow k s u ≤ cascadeIterShadow k s v := by
  let N := v + k
  have hv_le : v ≤ N.choose k := by
    have h1 := le_add_choose v (k - 1)
    rw [show k - 1 + 1 = k by omega] at h1
    exact h1.trans (Nat.choose_le_choose k (by omega))
  rw [← ((shadow_colexInitSeg_eq (n := N) (by omega) (huv.trans hv_le)).right.right s hs hsk).right,
    ← ((shadow_colexInitSeg_eq (n := N) (by omega) hv_le).right.right s hs hsk).right]
  refine Finset.card_le_card ?_
  have hmono : ∀ t : ℕ, ∀ 𝒜 ℬ : Finset (Finset (Fin N)), 𝒜 ⊆ ℬ → ∂^[t] 𝒜 ⊆ ∂^[t] ℬ := fun t => by
    induction t with
    | zero => exact fun _ _ h => h
    | succ t ih =>
      intro _ _ h
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ih _ _ (Finset.shadow_mono h)
  exact hmono s _ _ (colexInitSeg_mono huv)

/-- **Lovász's integer-binomial shadow theorem** without upper ground-set cap `x ≤ n` and including
nonempty families with `x < k`. -/
theorem lovasz_choose_le_shadow_iterate {n k s x : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k)
    {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ (Finset.univ : Finset (Fin n)).powersetCard k)
    (hcard : x.choose k ≤ 𝒜.card) (hx : k ≤ x ∨ 1 ≤ 𝒜.card) :
    x.choose (k - s) ≤ (∂^[s] 𝒜).card := by
  rcases le_or_gt k x with hkx | hxk
  · calc x.choose (k - s)
        = cascadeIterShadow k s (x.choose k) := (cascadeIterShadow_choose hs hsk hkx).symm
      _ ≤ cascadeIterShadow k s 𝒜.card := cascadeIterShadow_mono hs hsk hcard
      _ ≤ (∂^[s] 𝒜).card := (kruskal_katona_shadow_iterate hs hsk h𝒜).right
  · have hpos : 1 ≤ 𝒜.card := hx.resolve_left (by omega)
    obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < 𝒜.card)
    have hAc : A.card = k := (Finset.mem_powersetCard.mp (h𝒜 hA)).right
    have hsub : A.powersetCard (k - s) ⊆ ∂^[s] 𝒜 := fun B hB => by
      obtain ⟨hBA, hBc⟩ := Finset.mem_powersetCard.mp hB
      exact Finset.mem_shadow_iterate_iff_exists_sdiff.mpr ⟨A, hA, hBA, by finset_card⟩
    calc x.choose (k - s)
        ≤ k.choose (k - s) := Nat.choose_le_choose _ (by omega)
      _ = (A.powersetCard (k - s)).card := by rw [Finset.card_powersetCard, hAc]
      _ ≤ (∂^[s] 𝒜).card := Finset.card_le_card hsub

private theorem cascadeShadow_le_layer_prev {n k : ℕ} {Δ : Finset (Finset (Fin n))}
    (hΔ : IsLowerSet (Δ : Set (Finset (Fin n)))) :
    cascadeShadow (k + 1) (Δ.filter fun A => A.card = k + 1).card ≤
      (Δ.filter fun A => A.card = k).card := by
  let L := Δ.filter fun A => A.card = k + 1
  have hLsub : L ⊆ (Finset.univ : Finset (Fin n)).powersetCard (k + 1) := fun _ hA =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hA).right⟩
  have hsh_sub : ∂ L ⊆ Δ.filter fun A => A.card = k := fun B hB => by
    obtain ⟨A, hAL, x, hx, rfl⟩ := Finset.mem_shadow_iff.mp hB
    obtain ⟨hAΔ, hAc⟩ := Finset.mem_filter.mp hAL
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_coe.mp (hΔ (Finset.erase_subset x A) (Finset.mem_coe.mpr hAΔ)), by finset_card⟩
  exact (kruskal_katona_shadow (by omega) hLsub).right.trans (Finset.card_le_card hsh_sub)

/-- **Kruskal–Katona `f`-vector theorem on `Fin n`** for finite abstract simplicial complexes
(`IsLowerSet (Δ : Set (Finset (Fin n)))`). -/
theorem kruskal_katona_fVector_fin_iff (n : ℕ) (f : Fin (n + 1) → ℕ) :
    (∃ Δ : Finset (Finset (Fin n)),
      IsLowerSet (Δ : Set (Finset (Fin n))) ∧
        ∀ k : Fin (n + 1), (Δ.filter fun A => A.card = k.val).card = f k) ↔
      (∀ k : Fin (n + 1), f k ≤ n.choose k.val) ∧
        ∀ k : Fin n, cascadeShadow (k.val + 1) (f k.succ) ≤ f k.castSucc := by
  constructor
  · rintro ⟨Δ, hΔ, hf⟩
    refine ⟨fun k => ?_, fun k => hf k.succ ▸ hf k.castSucc ▸ cascadeShadow_le_layer_prev hΔ⟩
    rw [← hf k, ← card_powersetCard_univ n k.val]
    exact Finset.card_le_card fun _ hA =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hA).right⟩
  · rintro ⟨hle, hcas⟩
    let Δ : Finset (Finset (Fin n)) :=
      Finset.univ.biUnion fun k : Fin (n + 1) => colexInitSeg n k.val (f k)
    have hlayer : ∀ k : Fin (n + 1), Δ.filter (fun A => A.card = k.val) =
        colexInitSeg n k.val (f k) := fun k => by
      ext A
      simp only [Δ, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨j, hAj⟩, hAc⟩ => ?_, fun hAk =>
        ⟨⟨k, hAk⟩, (isInitSeg_colexInitSeg n k.val (f k)).left hAk⟩⟩
      have := (isInitSeg_colexInitSeg n j.val (f j)).left hAj
      exact (Fin.ext (by omega) : j = k) ▸ hAj
    refine ⟨Δ, ?_, fun k => by rw [hlayer k, card_colexInitSeg, min_eq_left (hle k)]⟩
    have herase : ∀ A ∈ Δ, ∀ x ∈ A, A.erase x ∈ Δ := fun A hA x hx => by
      obtain ⟨k, _, hAk⟩ := Finset.mem_biUnion.mp hA
      have hAc := (isInitSeg_colexInitSeg n k.val (f k)).left hAk
      have hkpos : 1 ≤ k.val := hAc ▸ Finset.card_pos.mpr ⟨x, hx⟩
      let k' : Fin n := ⟨k.val - 1, by have := k.isLt; omega⟩
      have hks : k'.succ = k := Fin.ext (by simp only [Fin.val_succ, k']; omega)
      have hmem_sh : A.erase x ∈ ∂ (colexInitSeg n (k'.val + 1) (f k'.succ)) :=
        Finset.mem_shadow_iff.mpr ⟨A, by rw [← Fin.val_succ, hks]; exact hAk, x, hx, rfl⟩
      have hsh_eq := (shadow_colexInitSeg_eq (n := n) (k := k'.val + 1) (m := f k'.succ)
        (by omega) (by simpa only [Fin.val_succ] using hle k'.succ)).left
      rw [hsh_eq, Nat.add_sub_cancel] at hmem_sh
      exact Finset.mem_biUnion.mpr ⟨k'.castSucc, Finset.mem_univ _,
        colexInitSeg_mono (hcas k') hmem_sh⟩
    intro A B hBA hA
    have hmem : ∀ S : Finset (Fin n), S ⊆ A → A \ S ∈ Δ := fun S => by
      induction S using Finset.induction with
      | empty => intro _; simpa using Finset.mem_coe.mp hA
      | insert x S hx ih =>
        intro hsub
        rw [Finset.sdiff_insert]
        exact herase _ (ih ((Finset.subset_insert x S).trans hsub)) x
          (Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_insert_self x S), hx⟩)
    exact Finset.mem_coe.mpr (Finset.sdiff_sdiff_eq_self hBA ▸ hmem (A \ B) Finset.sdiff_subset)

private theorem cascadeShadow_gt_choose_of_gt {r n m : ℕ} (hr : 2 ≤ r) (hm : n.choose r < m) :
    n.choose (r - 1) < cascadeShadow r m := by
  have hmono : cascadeShadow r (n.choose r + 1) ≤ cascadeShadow r m := by
    rw [← cascadeIterShadow_one_eq_cascadeShadow (by omega),
      ← cascadeIterShadow_one_eq_cascadeShadow (by omega)]
    exact cascadeIterShadow_mono le_rfl (by omega) (by omega)
  refine lt_of_lt_of_le ?_ hmono
  rcases le_or_gt r n with hrn | hnr
  · have hcas : binomCascade r (n.choose r + 1) = [n, r - 1] := by
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      symm
      refine (existsUnique_isBinomCascade (by omega) _).right.right [n, r'] ?_
      rw [isBinomCascade_cons_iff, Nat.add_sub_cancel_left]
      have hbase := binomCascade_choose (k := r') (a := r') (by omega) le_rfl
      rw [Nat.choose_self] at hbase
      refine ⟨hrn, fun j => by simpa [Fin.eq_zero j] using (by omega : r' < n), by omega,
        by simpa [hbase] using (existsUnique_isBinomCascade (k := r') (by omega) 1).left⟩
    rw [cascadeShadow_of_eq hcas]
    have hpos : 0 < (r - 1).choose (r - 1 - 1) := Nat.choose_pos (by omega)
    simpa [Fin.sum_univ_two] using Nat.lt_add_of_pos_right (n := n.choose (r - 1)) hpos
  · rw [Nat.choose_eq_zero_of_lt hnr, zero_add, ← cascadeIterShadow_one_eq_cascadeShadow (by omega)]
    have h1 := cascadeIterShadow_choose (k := r) (s := 1) (a := r) le_rfl (by omega) le_rfl
    rw [Nat.choose_self, ← Nat.choose_symm (by omega : r - 1 ≤ r),
      show r - (r - 1) = 1 by omega, Nat.choose_one_right] at h1
    rw [h1]
    rcases (Nat.succ_le_of_lt hnr).eq_or_lt with hEq | hlt
    · rw [show r - 1 = n by omega, Nat.choose_self]
      omega
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      omega

/-- **Kruskal–Katona–Schützenberger unbounded-ground-set `f`-vector theorem** for finite abstract
simplicial complexes (`IsLowerSet (Δ : Set (Finset (Fin n)))`). -/
theorem kruskal_katona_fVector_exists_iff (d : ℕ) (f : Fin (d + 1) → ℕ) :
    (∃ (n : ℕ) (Δ : Finset (Finset (Fin n))),
      IsLowerSet (Δ : Set (Finset (Fin n))) ∧
        ∀ k : Fin (d + 1), (Δ.filter fun A => A.card = k.val).card = f k) ↔
      f ⟨0, Nat.zero_lt_succ d⟩ ≤ 1 ∧
        ∀ k : Fin d, cascadeShadow (k.val + 1) (f k.succ) ≤ f k.castSucc := by
  constructor
  · rintro ⟨n, Δ, hΔ, hf⟩
    refine ⟨?_, fun k => hf k.succ ▸ hf k.castSucc ▸ cascadeShadow_le_layer_prev hΔ⟩
    have h0 : (Δ.filter fun A => A.card = 0).card ≤ 1 :=
      (Finset.card_le_card fun _ hA => Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hA).right⟩).trans_eq (by simp)
    exact (hf ⟨0, Nat.zero_lt_succ d⟩).symm ▸ h0
  · rintro ⟨hf0, hcas⟩
    cases d with
    | zero =>
      exact ⟨0, (kruskal_katona_fVector_fin_iff 0 f).mpr
        ⟨fun k => by simpa [Fin.eq_zero k] using hf0, fun k => Fin.elim0 k⟩⟩
    | succ d' =>
      let n := f ⟨1, by omega⟩
      have hle_choose : ∀ r : ℕ, (hr : r < d' + 2) → f ⟨r, hr⟩ ≤ n.choose r := by
        intro r
        induction r with
        | zero => intro _; simpa using hf0
        | succ r' ih =>
          intro hr
          cases r' with
          | zero => simp [n]
          | succ r'' =>
            have hprev := ih (by omega)
            by_contra hgt
            have hgt_sh := cascadeShadow_gt_choose_of_gt (by omega : 2 ≤ r'' + 1 + 1)
              (show n.choose (r'' + 1 + 1) < f ⟨r'' + 1 + 1, hr⟩ by omega)
            rw [Nat.add_sub_cancel] at hgt_sh
            have h1 : cascadeShadow (r'' + 1 + 1) (f ⟨r'' + 1 + 1, hr⟩) ≤
                f ⟨r'' + 1, by omega⟩ := hcas ⟨r'' + 1, by omega⟩
            omega
      let g : Fin (n + 1) → ℕ := fun k => if hk : k.val < d' + 2 then f ⟨k.val, hk⟩ else 0
      obtain ⟨Δ, hΔ, hΔf⟩ := (kruskal_katona_fVector_fin_iff n g).mpr ⟨fun k => by
        dsimp only [g]
        split_ifs with hk
        · exact hle_choose k.val hk
        · exact Nat.zero_le _, fun k => by
        dsimp only [g]
        by_cases hk1 : k.val + 1 < d' + 2
        · simp only [Fin.val_succ, hk1, ↓reduceDIte, Fin.val_castSucc, show k.val < d' + 2 by omega]
          exact hcas ⟨k.val, by omega⟩
        · simp [hk1, cascadeShadow_zero]⟩
      refine ⟨n, Δ, hΔ, fun k => ?_⟩
      by_cases hkn : k.val ≤ n
      · simpa only [g, k.isLt, ↓reduceDIte, Fin.eta] using hΔf ⟨k.val, by omega⟩
      · have hle : f k ≤ n.choose k.val := hle_choose k.val k.isLt
        rw [Nat.choose_eq_zero_of_lt (by omega)] at hle
        rw [Nat.eq_zero_of_le_zero hle, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro A _ hAc
        finset_card

end Cslib.Combinatorics.KruskalKatonaAndHarper
