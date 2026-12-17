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
  | zero =>
    rw [pow_zero] at h
    simp [show x = 0 by omega, show y = 0 by omega]
  | succ n ih =>
    rw [pow_succ'] at h
    have hmod : x % p + y % p + 1 = p := by
      refine Nat.eq_of_dvd_of_lt_two_mul (by omega) ?_ ?_
      · apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, ← Nat.add_mod x y p, ← Nat.add_mod, h, Nat.mul_mod_right]
      · have := Nat.mod_lt x (by omega : 0 < p)
        have := Nat.mod_lt y (by omega : 0 < p)
        omega
    have hdiv : x / p + y / p + 1 = p ^ n := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < p by omega)
      linarith only [h, hmod, Nat.mod_add_div x p, Nat.mod_add_div y p]
    rw [Nat.sum_digits_eq_mod_add_div p x, Nat.sum_digits_eq_mod_add_div p y, Nat.mul_succ]
    have := ih hdiv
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
  let R := ((univ : Finset (Option α)).erase none) ×ˢ S
  let T := ({none} : Finset (Option α)) ×ˢ (P \ S)
  let Q := (R ∪ T).map e.toEmbedding
  have hm (ρ : Fin (n + 1) → Option α) :
      ρ ∈ Q ↔ (ρ 0 ≠ none ∧ Fin.tail ρ ∈ S) ∨
        (ρ 0 = none ∧ Fin.tail ρ ∈ P ∧ Fin.tail ρ ∉ S) := by
    simp [Q, R, T, mem_map_equiv, e, and_comm, eq_comm]
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨ρ, ⟨hρ, ha⟩, hu⟩ := h (Fin.tail x)
    let b := if ρ ∈ S then some (x 0) else none
    refine ⟨Fin.cons b ρ, ⟨?_, ?_⟩, ?_⟩
    · by_cases hmem : ρ ∈ S <;> simp [hm, b, hmem, hρ]
    · intro i
      cases i using Fin.cases with
      | zero =>
        by_cases hmem : ρ ∈ S <;> simp [b, hmem]
      | succ i => simpa [Fin.tail] using ha i
    · rintro σ ⟨hσ, hx⟩
      have hσ' := (hm σ).mp hσ
      have ht : Fin.tail σ = ρ := by
        apply hu
        exact ⟨hσ'.elim (fun h' => hsub h'.2) (fun h' => h'.2.1), fun i => hx i.succ⟩
      rw [ht] at hσ'
      have hb : σ 0 = b := by
        rcases hσ' with ⟨hn, hs⟩ | ⟨hn, _, hs⟩
        · obtain ⟨c, hc'⟩ := Option.ne_none_iff_exists'.mp hn
          simp [b, hs, hc', hx 0 c hc']
        · simp [b, hs, hn]
      rw [← hb, ← ht, Fin.cons_self_tail]
  · have hp : points Q = R.map e.toEmbedding := by
      ext ρ
      simp only [points, mem_filter, hm, mem_map_equiv, e, Fin.consEquiv_symm_apply,
        R, mem_product, mem_erase, mem_univ, and_true, Fin.forall_fin_succ]
      exact ⟨fun ⟨h', hn, _⟩ => h'.resolve_right fun h'' => hn h''.1, fun h' =>
        ⟨Or.inl h', h'.1, (mem_filter.mp (hS h'.2)).2⟩⟩
    simp [hp, R, hc, card_erase_of_mem (mem_univ _)]
  · have hd : Disjoint R T := by
      rw [disjoint_left]
      intro z hz hz'
      exact (mem_erase.mp (mem_product.mp hz).1).1 (mem_singleton.mp (mem_product.mp hz').1)
    dsimp only [Q]
    rw [card_map, card_union_of_disjoint hd]
    simp only [R, T, card_product, card_singleton, one_mul, card_sdiff_of_subset hsub, hc,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_option, Nat.add_sub_cancel]
    have := card_le_card hsub
    omega

/-- In dimension `n+1`, reserve `s` of the `p^n` lines for points. Combining `p` of the
remaining `j` lines at a time reduces the count by `p-1` per combination. On passing to
dimension `n`, use as many groups of `p` as possible, up to the desired `d` combinations. -/
private theorem exists_cover (α : Type*) [Fintype α] (hp : 1 < p) (hα : Fintype.card α = p)
    {s j d : ℕ} (hs : s + j = p ^ n) (hd : (p.digits j).sum + (p - 1) * d ≤ j) :
    ∃ P : Finset (Fin (n + 1) → Option α), Covers P ∧ (points P).card = p * s ∧
      P.card + (p - 1) * d = p * s + j := by
  induction n generalizing s j d with
  | zero =>
    rw [pow_zero] at hs
    have hj : (p.digits j).sum = j := by
      by_cases hz : j = 0
      · simp [hz]
      simp [Nat.digits_of_lt p j hz (by omega)]
    let P : Finset (Fin 0 → Option α) := {fun _ => none}
    have h : Covers P := fun _ =>
      ⟨_, ⟨mem_singleton_self _, fun i => Fin.elim0 i⟩, fun _ hu => mem_singleton.mp hu.1⟩
    have hP : (points P).card = 1 := by simp [P, points]
    obtain ⟨Q, hQ, he, hc⟩ := extend_points h (s := s) (by omega)
    rw [hα] at he hc
    have h1 : P.card = 1 := card_singleton _
    exact ⟨Q, hQ, he, by omega⟩
  | succ n ih =>
    rw [pow_succ'] at hs
    let a := min d (j / p)
    have had : a ≤ d := min_le_left _ _
    have haj : p * a ≤ j :=
      (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _)
    have ha : a ≤ p ^ n := Nat.le_of_mul_le_mul_left (by omega : p * a ≤ p * p ^ n)
      (by omega)
    have hsum : (p - 1) * (d - a) + (p - 1) * a = (p - 1) * d := by
      rw [← Nat.mul_add, Nat.sub_add_cancel had]
    have hmul : (p - 1) * a + a = p * a := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have hb : (p.digits a).sum + (p - 1) * (d - a) ≤ a := by
      rcases le_total d (j / p) with h | h
      · simpa [a, min_eq_left h] using Nat.digit_sum_le p d
      · rw [Nat.sum_digits_eq_mod_add_div p j] at hd
        have hj : j % p + p * a = j := by
          rw [show a = j / p from min_eq_right h, Nat.mod_add_div]
        rw [show a = j / p from min_eq_right h] at hsum hmul hj ⊢
        omega
    obtain ⟨P, hP, he, hc⟩ := ih (Nat.sub_add_cancel ha) hb
    rw [Nat.mul_sub p (p ^ n) a] at he hc
    obtain ⟨Q, hQ, he', hc'⟩ := extend_points hP (s := s) (by omega)
    rw [hα] at he' hc'
    refine ⟨Q, hQ, he', ?_⟩
    omega

private def dimension (ρ : Fin n → Option α) : ℕ :=
  (univ.filter fun i => ρ i = none).card

/-- Compute volumes over an arbitrary finite alphabet using the Cartesian product
of the allowed letters. -/
private theorem volume_eq (h : Covers P) (hα : Fintype.card α = p) :
    ∑ ρ ∈ P, p ^ dimension ρ = p ^ n := by
  classical
  let cell (ρ : Fin n → Option α) : Finset (Fin n → α) := Fintype.piFinset fun i =>
    match ρ i with
    | none => univ
    | some b => {b}
  have hm (ρ : Fin n → Option α) (x : Fin n → α) :
      x ∈ cell ρ ↔ ∀ i b, ρ i = some b → x i = b := by
    dsimp only [cell]
    rw [Fintype.mem_piFinset]
    exact forall_congr' fun i => by cases ρ i <;> simp
  have hc (ρ : Fin n → Option α) : p ^ dimension ρ = (cell ρ).card := by
    dsimp only [cell, dimension]
    rw [Fintype.card_piFinset, ← prod_const, prod_filter]
    exact prod_congr rfl fun i _ => by cases ρ i <;> simp [hα]
  have hall : P.biUnion cell = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨ρ, ⟨hρ, ha⟩, _⟩ := h x
    exact mem_biUnion.mpr ⟨ρ, hρ, (hm _ _).mpr ha⟩
  have hd : (P : Set _).PairwiseDisjoint cell := by
    intro ρ hρ σ hσ hne
    refine disjoint_left.mpr fun x hx hy => hne ?_
    exact (h x).unique ⟨hρ, (hm _ _).mp hx⟩ ⟨hσ, (hm _ _).mp hy⟩
  rw [sum_congr rfl fun ρ _ => hc ρ, ← card_biUnion hd, hall, card_univ, Fintype.card_fun,
    Fintype.card_fin, hα]

/-- After deleting the points, each remaining volume is a positive power of `p`. -/
private theorem point_bounds (hp : p.Prime) (hα : Fintype.card α = p) (h : Covers P) :
    (points P).card ≤ p ^ n ∧ p ∣ (p ^ n - (points P).card) ∧
      (p.digits (p ^ n - (points P).card)).sum ≤ P.card - (points P).card ∧
      p * (P.card - (points P).card) ≤ p ^ n - (points P).card := by
  let F (ρ : Fin n → Option α) := ∀ i, ρ i ≠ none
  let T := P.filter fun ρ => ¬ F ρ
  have hzero (ρ : Fin n → Option α) : dimension ρ = 0 ↔ F ρ := by
    simp [F, dimension, filter_eq_empty_iff]
  have hpos (ρ) (hρ : ρ ∈ T) : 0 < dimension ρ :=
    Nat.pos_of_ne_zero (mt (hzero ρ).mp (mem_filter.mp hρ).2)
  have hcard : (points P).card + T.card = P.card := card_filter_add_card_filter_not (s := P) F
  have hv : (points P).card + ∑ ρ ∈ T, p ^ dimension ρ = p ^ n := by
    have hone (ρ) (hρ : ρ ∈ points P) : p ^ dimension ρ = 1 := by
      rw [(hzero ρ).mpr (mem_filter.mp hρ).2, pow_zero]
    have heq : (∑ ρ ∈ points P, p ^ dimension ρ) = (points P).card := by
      rw [sum_congr rfl hone, sum_const, smul_eq_mul, mul_one]
    rw [← heq]
    exact (sum_filter_add_sum_filter_not P F _).trans (volume_eq h hα)
  refine ⟨by omega, ?_⟩
  rw [show p ^ n - (points P).card = ∑ ρ ∈ T, p ^ dimension ρ by omega,
    show P.card - (points P).card = T.card by omega]
  refine ⟨dvd_sum fun ρ hρ => dvd_pow_self p (hpos ρ hρ).ne', ?_, ?_⟩
  · refine (Nat.sum_digits_sum_le p T fun ρ => p ^ dimension ρ).trans ?_
    simp [Nat.sum_digits_pow hp.pos]
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun ρ hρ => Nat.le_self_pow (hpos ρ hρ).ne' p

/-- Complementation and Legendre's formula remove the dependence on the dimension
from the least possible excess of the cell count over the trivial lower bound. -/
private theorem count_eq (hp : p.Prime) {u r : ℕ} (h : u + r + 1 = p ^ n) :
    u + 1 + (p.digits r).sum = 1 + (p - 1) * (n + u.factorial.factorization p) := by
  rw [Nat.mul_add, Nat.sub_one_mul_factorization_factorial hp]
  have := sum_digits_complement hp.one_lt h
  have := Nat.digit_sum_le p u
  omega

/-- In dimension `k + 2` there are already enough lines for the construction. -/
private theorem line_count (hp : 1 < p) (k : ℕ) :
    ∃ b : ℕ, 2 * k + 1 ≤ b ∧ p ^ (k + 1) = 1 + (p - 1) * b := by
  induction k with
  | zero =>
    refine ⟨1, by decide, ?_⟩
    rw [pow_one, mul_one]
    omega
  | succ k ih =>
    obtain ⟨b, hb, he⟩ := ih
    have hpow : p ≤ p ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) p
    refine ⟨b + p ^ (k + 1), by omega, ?_⟩
    rw [Nat.mul_add, ← add_assoc, ← he, pow_succ' p (k + 1), add_comm (p ^ (k + 1)),
      ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]

/-- Construct the prescribed number of points at normalized deficiency `k`, using
`k + 2` coordinates. -/
private theorem attain (α : Type*) [Fintype α] (hp : p.Prime) (hα : Fintype.card α = p)
    {u s : ℕ} (hu : u + 1 = p * s) (hs : s ≤ k) (hk : u.factorial.factorization p < k) :
    ∃ P : Finset (Fin (k + 2) → Option α), Covers P ∧ (points P).card = u + 1 ∧
      P.card = 1 + (p - 1) * (k + 1 + k) := by
  obtain ⟨b, hb, hpow⟩ := line_count hp.one_lt k
  have hp' := hp.one_lt
  have hk' : s ≤ p ^ (k + 1) := by
    have := Nat.le_mul_of_pos_left b (Nat.sub_pos_of_lt hp')
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk'
  let d := b + s - (k + 1 + k)
  have hsize : p * s + j = 1 + (p - 1) * (k + 1 + k) + (p - 1) * d := by
    have he : (p - 1) * (k + 1 + k) + (p - 1) * d = (p - 1) * b + (p - 1) * s := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      exact congrArg ((p - 1) * ·) (by omega)
    have : (p - 1) * s + s = p * s := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hcom : u + p * j + 1 = p ^ (k + 2) := by
    rw [pow_succ' p (k + 1), hj, Nat.mul_add]
    omega
  have hl := count_eq hp hcom
  rw [show p * j = j * p ^ 1 by rw [pow_one, mul_comm], Nat.sum_digits_mul_pow hp.pos] at hl
  have hle := Nat.mul_le_mul_left (p - 1)
    (show k + 2 + u.factorial.factorization p ≤ k + 1 + k by omega)
  have hd : (p.digits j).sum + (p - 1) * d ≤ j := by omega
  obtain ⟨P, hP, hf, hc⟩ := exists_cover α hp.one_lt hα hj.symm hd
  exact ⟨P, hP, hf.trans hu.symm, by omega⟩

private theorem factorial_threshold (hp : p.Prime) (hk : 0 < k) :
    let A := {s : ℕ | p ^ k ∣ s.factorial}
    0 < sInf A ∧ sInf A ≤ p * k ∧ p ^ k ∣ (sInf A).factorial := by
  let A := {s : ℕ | p ^ k ∣ s.factorial}
  have hpk : p * k ∈ A := by
    change p ^ k ∣ (p * k).factorial
    rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
      Nat.factorization_factorial_mul hp]
    exact Nat.le_add_left _ _
  have hm : p ^ k ∣ (sInf A).factorial := Nat.sInf_mem (s := A) ⟨_, hpk⟩
  have hpos : 0 < sInf A := by
    rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)] at hm
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at hm
    exact hk.not_ge (by simpa using hm)
  exact ⟨hpos, Nat.sInf_le hpk, hm⟩

/-- The maximum number of points is at least one plus the deficiency multiplied by
one less than the alphabet size. -/
public theorem le_sInf_pow_dvd_factorial (hp : p.Prime) (hk : 0 < k) :
    1 + (p - 1) * k ≤ sInf {s : ℕ | p ^ k ∣ s.factorial} := by
  obtain ⟨hpos, _, hd⟩ := factorial_threshold hp hk
  rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)] at hd
  have hle := Nat.mul_le_mul_left (p - 1) hd
  rw [Nat.sub_one_mul_factorization_factorial hp] at hle
  have hsum := (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero p hpos.ne')).trans_le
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
  let A := {s : ℕ | p ^ k ∣ s.factorial}
  obtain ⟨hpos, hle, hm⟩ := factorial_threshold hp hk
  change 0 < sInf A at hpos
  change sInf A ≤ p * k at hle
  change p ^ k ∣ (sInf A).factorial at hm
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  constructor
  · have hmin : ¬ p ^ k ∣ u.factorial := Nat.notMem_of_lt_sInf (s := A) (by omega)
    rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _), not_le] at hmin
    have hd : p ∣ u + 1 := by
      by_contra hne
      rw [hu, hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _), Nat.factorial_succ,
        Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
        add_apply, Nat.factorization_eq_zero_of_not_dvd hne, zero_add] at hm
      omega
    obtain ⟨s, hs⟩ := hd
    rw [hu, Nat.succ_eq_add_one, hs] at hle
    have hsk : s ≤ k := Nat.le_of_mul_le_mul_left hle hp.pos
    obtain ⟨P, hP, hf, hc⟩ := attain α hp hα hs hsk hmin
    refine ⟨k + 2, P, hP, ?_, hf.trans hu.symm⟩
    rw [hc, show k + 2 + k - 1 = k + 1 + k by omega]
  · rintro f ⟨n, P, hP, hc, hf⟩
    change (points P).card = f at hf
    obtain ⟨hv, _, hl, _⟩ := point_bounds hp hα (P := P) hP
    have hf' : f ≤ P.card := by
      rw [← hf]
      exact card_le_card (filter_subset _ _)
    by_cases hzero : f = 0
    · exact le_of_eq_of_le hzero (Nat.zero_le _)
    obtain ⟨v, hv'⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    have he := count_eq hp (u := v) (r := p ^ n - f) (n := n) (by omega)
    rw [hf] at hl
    have hle : n + v.factorial.factorization p ≤ n + k - 1 :=
      Nat.le_of_mul_le_mul_left (by omega) (Nat.sub_pos_of_lt hp.one_lt)
    change f ≤ sInf A
    by_contra! hlt
    have hd := dvd_trans hm (Nat.factorial_dvd_factorial (show sInf A ≤ v by omega))
    rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)] at hd
    omega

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
  constructor
  · rintro ⟨P, hP, _, hc, hpt⟩
    rw [pointCount_eq] at hpt
    have hb := point_bounds Nat.prime_two Fintype.card_bool (P := P) hP
    rw [hc, hpt] at hb
    obtain ⟨hvol, hd, hl, hu⟩ := hb
    refine ⟨?_, hvol, by omega, by omega⟩
    rw [even_iff_two_dvd]
    rw [pow_succ'] at hd hvol
    omega
  · rintro ⟨⟨s, hs⟩, hvol, hl, hu⟩
    rw [pow_succ'] at hvol hl hu
    let j := 2 ^ n - s
    rw [show 2 * 2 ^ n - f = j * 2 ^ 1 by omega, Nat.sum_digits_mul_pow (by decide : 0 < 2)]
      at hl
    have hd : (Nat.digits 2 j).sum + (2 - 1) * (j - t) ≤ j := by omega
    obtain ⟨P, hP, hpt, hc⟩ := exists_cover Bool (by decide : 1 < 2) Fintype.card_bool
      (n := n) (s := s) (by omega) hd
    exact ⟨P, hP, tight_of_pointCount_pos (by rw [pointCount_eq]; omega),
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
  constructor
  · change (points P).card = _ at hf
    have hpos : 0 < pointCount P := by
      rw [pointCount_eq, hf]
      exact (factorial_threshold Nat.prime_two hk).1
    exact ⟨n, P, hP, tight_of_pointCount_pos hpos, by omega, (pointCount_eq P).trans hf⟩
  · rintro f ⟨m, Q, hQ, _, hcard, hpt⟩
    rw [pointCount_eq] at hpt
    exact hmax ⟨m, Q, hQ, by omega, hpt⟩

/-- When the binary expansion of `B` consists of `e` ones followed by at least one
zero, the maximum number of points at deficiency `B - e + 1` is `B + 2`. -/
public theorem isGreatest_pointCount_pow_sub_pow {h : ℕ} (hh : 0 < h) (e : ℕ) :
    let B := 2 ^ (h + e) - 2 ^ h
    e ≤ B ∧ IsGreatest {f | ∃ (n : ℕ) (P : Finset (PartialAssignment (Fin n))),
      IsPartition P ∧ Tight P ∧ P.card = n + (B - e + 1) ∧ pointCount P = f} (B + 2) := by
  let B := 2 ^ (h + e) - 2 ^ h
  have hpow : 2 ^ h ≤ (2 : ℕ) ^ (h + e) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hpos : 0 < (2 : ℕ) ^ h := pow_pos (by decide) _
  have hsum : (Nat.digits 2 B).sum = e := by
    have h₁ := sum_digits_complement (by decide : 1 < 2) (x := 0) (y := 2 ^ h - 1)
      (n := h) (by omega)
    have h₂ := sum_digits_complement (by decide : 1 < 2) (x := B) (y := 2 ^ h - 1)
      (n := h + e) (by omega)
    simp only [Nat.digits_zero, List.sum_nil] at h₁
    omega
  have he : e ≤ B := hsum ▸ Nat.digit_sum_le 2 B
  have hB : 2 ∣ B :=
    Nat.dvd_sub (dvd_pow_self _ (by omega : h + e ≠ 0)) (dvd_pow_self _ hh.ne')
  have hv : (B + 1).factorial.factorization 2 = B - e := by
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
      add_apply, Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ B + 1), zero_add]
    simpa [hsum] using Nat.sub_one_mul_factorization_factorial (n := B) Nat.prime_two
  have hmin : sInf {s : ℕ | 2 ^ (B - e + 1) ∣ s.factorial} = B + 2 := by
    refine (Nat.sInf_upward_closed_eq_succ_iff
      (fun _ _ hab ha => dvd_trans ha (Nat.factorial_dvd_factorial hab)) (B + 1)).mpr ?_
    change 2 ^ (B - e + 1) ∣ (B + 2).factorial ∧ ¬ 2 ^ (B - e + 1) ∣ (B + 1).factorial
    rw [pow_succ', Nat.factorial_succ]
    constructor
    · exact Nat.mul_dvd_mul (by omega : 2 ∣ B + 2)
        ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mpr hv.ge)
    · rw [← pow_succ', Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _), hv]
      omega
  exact ⟨he, hmin ▸ isGreatest_pointCount (Nat.succ_pos (B - e))⟩

end Cslib.BitString.SubcubePartition
