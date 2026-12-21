/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Lattice.Nat
import CslibFrontier.Foundations.Data.Nat.DigitSum
import Mathlib.Data.Nat.Choose.Factorization

/-!
# The number of points in a subcube partition

Partitioning an alphabet cube into points and larger cells gives a sum of powers for the
remaining volume. Its digit sum bounds the number of larger cells from below. Conversely,
one can add a coordinate and split a prescribed number of the old points into points on
the new cube. This gives all admissible counts by induction.

## Main results

* `Cslib.BitString.SubcubePartition.exists_pointCount_iff` gives all positive point counts
  at fixed Boolean dimension and partition size.
* `Cslib.BitString.SubcubePartition.isGreatest_pointCount` maximizes this count at fixed
  deficiency across all dimensions.
* `Cslib.BitString.SubcubePartition.isGreatest_pointCount_of_prime` treats a prime alphabet
  with the corresponding normalized deficiency.
* `Cslib.BitString.SubcubePartition.le_sInf_pow_dvd_factorial` gives a linear lower bound.
* `Cslib.BitString.SubcubePartition.isGreatest_pointCount_pow_sub_pow` evaluates this maximum
  along a family of Boolean deficiencies.
-/

namespace Cslib.BitString.SubcubePartition

open Finset

variable {p n k : ℕ}

/-- The digits of two complementary words add to the largest digit in every position. -/
private theorem sum_digits_complement (hp : 1 < p) {x y : ℕ} (h : x + y + 1 = p ^ n) :
    (p.digits x).sum + (p.digits y).sum = (p - 1) * n := by
  induction n generalizing x y with
  | zero => simp_all
  | succ n ih =>
    rw [pow_succ'] at h
    have hmod : x % p + y % p + 1 = p := Nat.eq_of_dvd_of_lt_two_mul (by omega)
      (Nat.dvd_of_mod_eq_zero (by
        rw [Nat.add_mod, ← Nat.add_mod x y p, ← Nat.add_mod, h, Nat.mul_mod_right]))
      (by linarith [Nat.mod_lt x (by omega : 0 < p), Nat.mod_lt y (by omega : 0 < p)])
    have := ih (x := x / p) (y := y / p) (Nat.eq_of_mul_eq_mul_left (show 0 < p by omega)
      (by linarith only [h, hmod, Nat.mod_add_div x p, Nat.mod_add_div y p]))
    rw [Nat.sum_digits_eq_mod_add_div p x, Nat.sum_digits_eq_mod_add_div p y, Nat.mul_succ]
    omega

variable {α : Type*}

/-- Exact coverage, allowing the alphabet to vary in the construction. -/
private def Covers (P : Finset (Fin n → Option α)) : Prop :=
  ∀ x : Fin n → α, ∃! ρ, ρ ∈ P ∧ ∀ i b, ρ i = some b → x i = b

private def points (P : Finset (Fin n → Option α)) :=
  P.filter fun ρ => ∀ i, ρ i ≠ none

variable [Fintype α] {P : Finset (Fin n → Option α)}

/-- Choose a set of old points. Split just these cylinders in the new coordinate,
so each selected point gives one point per letter and all other cells become nonpoints. -/
private theorem extend_points (h : Covers P) {s : ℕ} (hs : s ≤ (points P).card) :
    ∃ Q : Finset (Fin (n + 1) → Option α), Covers Q ∧
      (points Q).card = Fintype.card α * s ∧ Q.card + s = P.card + Fintype.card α * s := by
  classical
  obtain ⟨S, hS, hc⟩ := exists_subset_card_eq hs
  have hsub : S ⊆ P := hS.trans (filter_subset _ _)
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Option α)
  let R := (univ.erase (none : Option α)) ×ˢ S
  let T := ({none} : Finset (Option α)) ×ˢ (P \ S)
  let Q := (R ∪ T).map e.toEmbedding
  have hm (ρ) : ρ ∈ Q ↔ (ρ 0 ≠ none ∧ Fin.tail ρ ∈ S) ∨ (ρ 0 = none ∧ Fin.tail ρ ∈ P \ S) := by
    simp [Q, R, T, mem_map_equiv, e, and_comm, eq_comm]
  refine ⟨Q, fun x => ?_, ?_, ?_⟩
  · obtain ⟨ρ, ⟨hρ, ha⟩, hu⟩ := h (Fin.tail x)
    refine ⟨Fin.cons (if ρ ∈ S then some (x 0) else none) ρ,
      ⟨by by_cases hmem : ρ ∈ S <;> simp [hm, hmem, hρ],
        Fin.forall_fin_succ.mpr ⟨by split_ifs <;> simp, ha⟩⟩, fun σ ⟨hσ, hx⟩ => ?_⟩
    have ht : Fin.tail σ = ρ :=
      hu _ ⟨((hm σ).mp hσ).elim (fun h => hsub h.2) fun h => (mem_sdiff.mp h.2).1, (hx ·.succ)⟩
    rw [← (by cases h0 : σ 0 <;> grind [hx 0] : σ 0 = if ρ ∈ S then some (x 0) else none),
      ← ht, Fin.cons_self_tail]
  · rw [show points Q = R.map e.toEmbedding from Finset.ext fun ρ => by
      simp only [points, mem_filter, hm, mem_map_equiv, e, Fin.consEquiv_symm_apply,
        R, mem_product, mem_erase, mem_univ, and_true, Fin.forall_fin_succ]
      exact ⟨fun ⟨h', hn, _⟩ => h'.resolve_right fun h'' => hn h''.1,
        fun h' => ⟨Or.inl h', h'.1, (mem_filter.mp (hS h'.2)).2⟩⟩]
    simp [R, hc, card_erase_of_mem (mem_univ _)]
  · rw [show Q.card = R.card + T.card from
      (card_map ..).trans (card_union_of_disjoint (by simp [R, T, disjoint_left]))]
    simp [R, T, ← hc, card_erase_of_mem (mem_univ _)]
    linarith [card_sdiff_add_card_eq_card hsub]

/-- In dimension `n+1`, reserve `s` of the `p^n` lines for points. Combining `p` of the
remaining `j` lines at a time reduces the count by `p-1` per combination. On passing to
dimension `n`, use as many groups of `p` as possible, up to the desired `d` combinations. -/
private theorem exists_cover (α : Type*) [Fintype α] (hp : 1 < p) (hα : Fintype.card α = p)
    {s j d : ℕ} (hs : s + j = p ^ n) (hd : (p.digits j).sum + (p - 1) * d ≤ j) :
    ∃ P : Finset (Fin (n + 1) → Option α), Covers P ∧ (points P).card = p * s ∧
      P.card + (p - 1) * d = p * s + j := by
  induction n generalizing s j d with
  | zero =>
    have hs : s + j = 1 := by simpa using hs
    have hj : (p.digits j).sum = j := by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [Nat.digits_of_lt, hp]
    obtain ⟨Q, hQ, he, hc⟩ := extend_points (P := ({fun _ => none} : Finset (Fin 0 → Option α)))
      (fun _ => ⟨_, ⟨mem_singleton_self _, fun i => i.elim0⟩, fun _ hu => mem_singleton.mp hu.1⟩)
      (s := s) (by simpa [points] using (by omega : s ≤ 1))
    simp only [hα, card_singleton] at he hc
    exact ⟨Q, hQ, he, by omega⟩
  | succ n ih =>
    rw [pow_succ'] at hs
    let a := min d (j / p)
    have haj : p * a ≤ j := (Nat.mul_le_mul_left p (min_le_right _ _)).trans (Nat.mul_div_le j p)
    have ha : a ≤ p ^ n := by nlinarith only [hs, haj, hp]
    have hb : (p.digits a).sum + (p - 1) * (d - a) ≤ a := (le_total d (j / p)).elim
      (fun h => by simpa [a, min_eq_left h] using Nat.digit_sum_le p d) fun h => by
        rw [show a = j / p from min_eq_right h]
        rw [Nat.sum_digits_eq_mod_add_div p j] at hd
        zify [h, hp.le] at hd ⊢
        linarith only [hd, show (j % p : ℤ) + p * (j / p) = j by exact_mod_cast Nat.mod_add_div j p]
    obtain ⟨P, hP, he, hc⟩ := ih (Nat.sub_add_cancel ha) hb
    obtain ⟨Q, hQ, he', hc'⟩ := extend_points hP (s := s)
      (by nlinarith only [he, hs, haj, Nat.sub_add_cancel ha])
    refine ⟨Q, hQ, hα ▸ he', ?_⟩
    zify [show a ≤ d from min_le_left _ _, ha, hp.le, hα] at hs hc hc' ⊢
    linarith only [hs, hc, hc']

private def dimension (ρ : Fin n → Option α) : ℕ :=
  (univ.filter fun i => ρ i = none).card

/-- Compute volumes over an arbitrary finite alphabet using the Cartesian product
of the allowed letters. -/
private theorem volume_eq (h : Covers P) (hα : Fintype.card α = p) :
    ∑ ρ ∈ P, p ^ dimension ρ = p ^ n := by
  classical
  let cell (ρ : Fin n → Option α) := Fintype.piFinset fun i => (ρ i).elim univ singleton
  have hm (ρ) (x : Fin n → α) : x ∈ cell ρ ↔ ∀ i b, ρ i = some b → x i = b :=
    Fintype.mem_piFinset.trans <| forall_congr' fun i => by cases ρ i <;> simp
  rw [sum_congr rfl fun ρ _ => (show p ^ dimension ρ = (cell ρ).card by
      rw [Fintype.card_piFinset, dimension, ← prod_const, prod_filter]
      exact prod_congr rfl fun i _ => by cases ρ i <;> simp [hα]),
    ← card_biUnion fun ρ hρ σ hσ hne => disjoint_left.mpr fun x hx hy =>
      hne <| (h x).unique ⟨hρ, (hm _ _).mp hx⟩ ⟨hσ, (hm _ _).mp hy⟩,
    eq_univ_of_forall fun x =>
      match h x with | ⟨ρ, ⟨hρ, ha⟩, _⟩ => mem_biUnion.mpr ⟨ρ, hρ, (hm _ _).mpr ha⟩,
    card_univ, Fintype.card_fun, Fintype.card_fin, hα]

/-- After deleting the points, each remaining volume is a positive power of `p`. -/
private theorem point_bounds (hp : p.Prime) (hα : Fintype.card α = p) (h : Covers P) :
    (points P).card ≤ p ^ n ∧ p ∣ (p ^ n - (points P).card) ∧
      (p.digits (p ^ n - (points P).card)).sum ≤ P.card - (points P).card ∧
      p * (P.card - (points P).card) ≤ p ^ n - (points P).card := by
  let T := P.filter fun ρ => ¬ ∀ i, ρ i ≠ none
  have hne (ρ) (hρ : ρ ∈ T) : dimension ρ ≠ 0 := by
    simpa [T, dimension, filter_eq_empty_iff] using (mem_filter.mp hρ).2
  have hcard : (points P).card + T.card = P.card := card_filter_add_card_filter_not (s := P) _
  have hv : (points P).card + ∑ ρ ∈ T, p ^ dimension ρ = p ^ n := by
    rw [← volume_eq h hα, ← sum_filter_add_sum_filter_not P (fun ρ => ∀ i, ρ i ≠ none),
      sum_eq_card_nsmul (s := P.filter fun ρ => ∀ i, ρ i ≠ none) (b := 1) fun ρ hρ => by
        simp [dimension, (mem_filter.mp hρ).2]]
    simp [points, T]
  rw [show p ^ n - (points P).card = ∑ ρ ∈ T, p ^ dimension ρ by omega,
    show P.card - (points P).card = T.card by omega]
  exact ⟨by omega, dvd_sum fun ρ hρ => dvd_pow_self p (hne ρ hρ),
    (Nat.sum_digits_sum_le p T _).trans (by simp [Nat.sum_digits_pow hp.pos]),
    by simpa [mul_comm] using sum_le_sum fun ρ hρ => Nat.le_self_pow (hne ρ hρ) p⟩

/-- Complementation and Legendre's formula remove the dependence on the dimension
from the least possible excess of the cell count over the trivial lower bound. -/
private theorem count_eq (hp : p.Prime) {u r : ℕ} (h : u + r + 1 = p ^ n) :
    u + 1 + (p.digits r).sum = 1 + (p - 1) * (n + u.factorial.factorization p) := by
  rw [Nat.mul_add, Nat.sub_one_mul_factorization_factorial hp]
  grind [sum_digits_complement hp.one_lt h, Nat.digit_sum_le p u]

/-- In dimension `k + 2` there are already enough lines for the construction. -/
private theorem line_count (hp : 1 < p) : ∀ k : ℕ,
    ∃ b : ℕ, 2 * k + 1 ≤ b ∧ p ^ (k + 1) = 1 + (p - 1) * b
  | 0 => ⟨1, by omega, by simp [Nat.add_sub_cancel' (by omega : 1 ≤ p)]⟩
  | k + 1 =>
    let ⟨b, hb, he⟩ := line_count hp k
    ⟨b + p ^ (k + 1), by linarith [Nat.le_self_pow (by omega : k + 1 ≠ 0) p], by
      zify [hp.le] at he ⊢
      linarith only [he, pow_succ' (p : ℤ) (k + 1)]⟩

/-- Construct the prescribed number of points at normalized deficiency `k`, using
`k + 2` coordinates. -/
private theorem attain (α : Type*) [Fintype α] (hp : p.Prime) (hα : Fintype.card α = p)
    {u s : ℕ} (hu : u + 1 = p * s) (hs : s ≤ k) (hk : u.factorial.factorization p < k) :
    ∃ P : Finset (Fin (k + 2) → Option α), Covers P ∧ (points P).card = u + 1 ∧
      P.card = 1 + (p - 1) * (k + 1 + k) := by
  obtain ⟨b, hb, hpow⟩ := line_count hp.one_lt k
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le
    (show s ≤ p ^ (k + 1) by nlinarith only [hb, hpow, hs, Nat.sub_pos_of_lt hp.one_lt])
  let d := b + s - (k + 1 + k)
  have hsize : p * s + j = 1 + (p - 1) * (k + 1 + k) + (p - 1) * d := by
    zify [d, hp.one_lt.le, show k + 1 + k ≤ b + s by omega] at hpow hj ⊢
    linarith only [hpow, hj]
  have hl := Nat.sum_digits_mul_pow hp.pos j 1 ▸ count_eq hp (u := u) (n := k + 2) (by
    nlinarith only [hu, hj, pow_succ' p (k + 1), pow_one p])
  obtain ⟨P, hP, hf, hc⟩ := exists_cover α hp.one_lt hα (d := d) hj.symm
    (by nlinarith only [hl, hsize, hu, hk, Nat.sub_pos_of_lt hp.one_lt])
  exact ⟨P, hP, hf.trans hu.symm, by omega⟩

private theorem pow_dvd_factorial_iff (hp : p.Prime) {m : ℕ} :
    p ^ k ∣ m.factorial ↔ k ≤ m.factorial.factorization p :=
  hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero m)

private theorem factorial_threshold (hp : p.Prime) (hk : 0 < k) :
    let A := {s : ℕ | p ^ k ∣ s.factorial}
    0 < sInf A ∧ sInf A ≤ p * k ∧ p ^ k ∣ (sInf A).factorial := by
  have hpk : p ^ k ∣ (p * k).factorial :=
    (pow_dvd_factorial_iff hp).2 (Nat.factorization_factorial_mul hp ▸ Nat.le_add_left _ _)
  have hm : p ^ k ∣ (sInf {s : ℕ | p ^ k ∣ s.factorial}).factorial :=
    Nat.sInf_mem (s := {s : ℕ | p ^ k ∣ s.factorial}) ⟨_, hpk⟩
  exact ⟨Nat.pos_of_ne_zero fun hz => (one_lt_pow₀ hp.one_lt hk.ne').ne' (by simpa [hz] using hm),
    Nat.sInf_le hpk, hm⟩

private theorem fac_succ_of_not_dvd {m : ℕ} (h : ¬ p ∣ m + 1) :
    (m + 1).factorial.factorization p = m.factorial.factorization p := by
  simp [Nat.factorial_succ, Nat.factorization_mul, Nat.factorial_ne_zero,
    Nat.factorization_eq_zero_of_not_dvd h]

/-- The maximum number of points is at least one plus the deficiency multiplied by
one less than the alphabet size. -/
public theorem le_sInf_pow_dvd_factorial (hp : p.Prime) (hk : 0 < k) :
    1 + (p - 1) * k ≤ sInf {s : ℕ | p ^ k ∣ s.factorial} := by
  obtain ⟨hpos, _, hd⟩ := factorial_threshold hp hk
  have hle := Nat.sub_one_mul_factorization_factorial hp ▸
    Nat.mul_le_mul_left (p - 1) ((pow_dvd_factorial_iff hp).1 hd)
  have := (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero p hpos.ne')).trans_le
    (List.le_sum_of_mem (List.getLast_mem _))
  omega

/-- Over a prime alphabet the normalized deficiency is `k` when there are
`1 + (p - 1) * (n + k - 1)` cells. The greatest possible number of singleton cells
is the least `s` with `p^k ∣ s!`. A cell is a word over the alphabet with optional
letters, and every input agrees with exactly one cell. -/
public theorem isGreatest_pointCount_of_prime (α : Type*) [Fintype α]
    (hp : p.Prime) (hα : Fintype.card α = p) (hk : 0 < k) :
    IsGreatest {f | ∃ (n : ℕ) (P : Finset (Fin n → Option α)),
        (∀ x : Fin n → α, ∃! ρ, ρ ∈ P ∧ ∀ i b, ρ i = some b → x i = b) ∧
        P.card = 1 + (p - 1) * (n + k - 1) ∧ (P.filter fun ρ => ∀ i, ρ i ≠ none).card = f}
      (sInf {s : ℕ | p ^ k ∣ s.factorial}) := by
  obtain ⟨hpos, hle, hm⟩ := factorial_threshold hp hk
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  refine ⟨?_, (fun
    | 0, _ => Nat.zero_le _
    | v + 1, ⟨n, P, hP, hc, (hf : (points P).card = _)⟩ => by
      obtain ⟨hv, _, hl, _⟩ := point_bounds hp hα (P := P) hP
      have hf' : v + 1 ≤ P.card := hf ▸ card_le_card (filter_subset _ _)
      have he := count_eq hp (u := v) (r := p ^ n - (v + 1)) (n := n) (by omega)
      rw [hf] at hl
      have := Nat.le_of_mul_le_mul_left (show (p - 1) * (n + v.factorial.factorization p) ≤
        (p - 1) * (n + k - 1) by omega) (Nat.sub_pos_of_lt hp.one_lt)
      exact le_of_not_gt fun hlt => (by omega : ¬ k ≤ v.factorial.factorization p) <|
        (pow_dvd_factorial_iff hp).1 (hm.trans (Nat.factorial_dvd_factorial (by omega))))⟩
  have hmin : u.factorial.factorization p < k := by
    simpa [pow_dvd_factorial_iff hp] using
      Nat.notMem_of_lt_sInf (s := {s : ℕ | p ^ k ∣ s.factorial}) (by omega : u < _)
  have ⟨s, hs⟩ : p ∣ u + 1 := by_contra fun hne => (by omega : ¬ k ≤ u.factorial.factorization p)
    (fac_succ_of_not_dvd hne ▸ (pow_dvd_factorial_iff hp).1 (by simpa [hu] using hm))
  obtain ⟨P, hP, hf, hc⟩ := attain α hp hα hs (Nat.le_of_mul_le_mul_left (by omega) hp.pos) hmin
  exact ⟨k + 2, P, hP, (show k + 2 + k - 1 = k + 1 + k by omega) ▸ hc, hf.trans hu.symm⟩

private theorem pointCount_eq (P : Finset (PartialAssignment (Fin n))) :
    pointCount P = (points P).card := by
  simp [pointCount, PartialAssignment.free, points, filter_eq_empty_iff]

/-- Fix a positive dimension and a positive number `f` of singleton cells. The possible
numbers `t` of other cells range from the binary digit sum of the remaining volume
to half of that volume, provided `f` is even and fits in the cube. -/
public theorem exists_pointCount_iff {f t : ℕ} (hn : 0 < n) (hf : 0 < f) :
    (∃ P : Finset (PartialAssignment (Fin n)), IsPartition P ∧ Tight P ∧
      P.card = f + t ∧ pointCount P = f) ↔
      Even f ∧ f ≤ 2 ^ n ∧ (Nat.digits 2 (2 ^ n - f)).sum ≤ t ∧
      t ≤ (2 ^ n - f) / 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ']
  refine ⟨fun ⟨P, hP, _, hc, hpt⟩ => ?_, fun ⟨⟨s, hs⟩, hvol, hl, hu⟩ => ?_⟩
  · have hb := point_bounds Nat.prime_two Fintype.card_bool (P := P) hP
    rw [← pointCount_eq, hc, hpt, pow_succ'] at hb
    exact ⟨even_iff_two_dvd.mpr (by omega), by omega, by omega, by omega⟩
  · rw [show 2 * 2 ^ n - f = (2 ^ n - s) * 2 ^ 1 by omega, Nat.sum_digits_mul_pow (by decide)] at hl
    obtain ⟨P, hP, hpt, hc⟩ := exists_cover Bool (by decide) Fintype.card_bool (n := n)
      (s := s) (j := 2 ^ n - s) (d := 2 ^ n - s - t) (by omega) (by omega)
    exact ⟨P, hP, tight_of_pointCount_pos (pointCount_eq P ▸ by omega),
      by omega, (pointCount_eq P).trans (by omega)⟩

-- The six-dimensional case has exactly four to twenty-three other cells.
private example (t : ℕ) :
    (∃ P : Finset (PartialAssignment (Fin 6)), IsPartition P ∧ Tight P ∧
      P.card = 18 + t ∧ pointCount P = 18) ↔ 4 ≤ t ∧ t ≤ 23 := by
  have hd : (Nat.digits 2 (2 ^ 6 - 18)).sum = 4 := by
    iterate 6 rw [Nat.sum_digits_eq_mod_add_div 2]
    simp
  rw [exists_pointCount_iff (by decide) (by decide), even_iff_two_dvd, hd]
  omega

/-- At positive deficiency `k`, the largest number of points in a tight Boolean
subcube partition is the least `s` such that `2^k` divides `s!`. -/
public theorem isGreatest_pointCount (hk : 0 < k) :
    IsGreatest {f | ∃ (n : ℕ) (P : Finset (PartialAssignment (Fin n))), IsPartition P ∧
      Tight P ∧ P.card = n + k ∧ pointCount P = f}
      (sInf {s : ℕ | 2 ^ k ∣ s.factorial}) := by
  obtain ⟨⟨n, P, hP, hc, hf⟩, hmax⟩ :=
    isGreatest_pointCount_of_prime Bool Nat.prime_two Fintype.card_bool hk
  exact ⟨⟨n, P, hP, tight_of_pointCount_pos ((pointCount_eq P).trans hf ▸
      (factorial_threshold Nat.prime_two hk).1), by omega, (pointCount_eq P).trans hf⟩,
    fun f ⟨m, Q, hQ, _, hcard, hpt⟩ => hmax ⟨m, Q, hQ, by omega, (pointCount_eq Q).symm.trans hpt⟩⟩

/-- When the binary expansion of `B` consists of `e` ones followed by at least one
zero, the maximum number of points at deficiency `B - e + 1` is `B + 2`. -/
public theorem isGreatest_pointCount_pow_sub_pow {h : ℕ} (hh : 0 < h) (e : ℕ) :
    let B := 2 ^ (h + e) - 2 ^ h
    e ≤ B ∧ IsGreatest {f | ∃ (n : ℕ) (P : Finset (PartialAssignment (Fin n))),
      IsPartition P ∧ Tight P ∧ P.card = n + (B - e + 1) ∧ pointCount P = f} (B + 2) := by
  let B := 2 ^ (h + e) - 2 ^ h
  have hsum : (Nat.digits 2 B).sum = e := by
    rw [show B = (2 ^ e - 1) * 2 ^ h by simp [B, Nat.mul_sub, pow_add, mul_comm],
      Nat.sum_digits_mul_pow (by decide)]
    simpa using sum_digits_complement (by decide : 1 < 2) (x := 0) (y := 2 ^ e - 1) (n := e)
      (by simpa using Nat.sub_add_cancel (Nat.one_le_two_pow : 1 ≤ 2 ^ e))
  have hB : 2 ∣ B := Nat.dvd_sub (dvd_pow_self _ (by omega)) (dvd_pow_self _ hh.ne')
  have hv : (B + 1).factorial.factorization 2 = B - e := by
    simpa [fac_succ_of_not_dvd (p := 2) (m := B) (by omega), hsum] using
      Nat.sub_one_mul_factorization_factorial (n := B) Nat.prime_two
  refine ⟨le_of_eq_of_le hsum.symm (Nat.digit_sum_le 2 B),
    (show sInf {s : ℕ | 2 ^ (B - e + 1) ∣ s.factorial} = B + 2 from
      (Nat.sInf_upward_closed_eq_succ_iff
        (fun _ _ hab ha => dvd_trans ha (Nat.factorial_dvd_factorial hab)) (B + 1)).mpr
        ⟨show 2 ^ (B - e + 1) ∣ (B + 2).factorial from pow_succ' 2 _ ▸ Nat.factorial_succ _ ▸
            Nat.mul_dvd_mul (by omega) ((pow_dvd_factorial_iff Nat.prime_two).2 hv.ge),
         mt (pow_dvd_factorial_iff Nat.prime_two).1 (by omega)⟩) ▸
      isGreatest_pointCount (Nat.succ_pos (B - e))⟩

end Cslib.BitString.SubcubePartition
