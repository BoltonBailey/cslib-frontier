/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Foundations.Algebra.AperiodicMonoid
import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Computability.Circuit.Boolean.BarringtonAperiodic.Green
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Tactic.CircuitBound
import Mathlib.Tactic.Ring

/-!
# Forward Barrington–Thérien simulation (`PolyLength Bool M ⊆ AC⁰`)

Ideal-stratified prefix contraction compiling any length-`L` monoid program over a finite
aperiodic monoid `M` into a constant-depth, polynomial-size unbounded fan-in Boolean circuit
computing the one-hot indicator vector of `P.eval x ∈ M`
(`exists_oneHot_circuit_of_aperiodic_monoidProgram`), without Krohn–Rhodes decomposition
[BarringtonTherien1988]. Interval products `segProd a i j` are stratified by two-sided ideal rank
`idealRank x = #(twoSidedIdeal x)` descending from `|M|` down to `1`, using Green's `L`/`R`/`H`
lemmas from `BarringtonAperiodic.Green` at each rank step.

## Main results

* `Cslib.Circuits.Boolean.exists_oneHot_circuit_of_aperiodic_monoidProgram`: compiles any program
  `P` over a finite aperiodic monoid `M` into an unbounded fan-in circuit computing the one-hot
  indicator `fun m => decide (P.eval x = m)` of depth at most `2 + 6 * (Fintype.card M - 1)` and
  size satisfying `C.size + 1 ≤ 5 * (Fintype.card M + 1) ^ 3 * (P.toList.length + 1) ^ 3`.

## References

* [D. A. Mix Barrington, D. Thérien, *Finite monoids and the fine structure of NC¹*,
  JACM 35(4):941–952, 1988][BarringtonTherien1988]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.BranchingPrograms Finset Function

/-! ### 1. Principal ideal finsets, interval products, and stratum characterization -/

variable {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]

private def leftIdeal (x : M) : Finset M := Finset.univ.image (· * x)
private def rightIdeal (x : M) : Finset M := Finset.univ.image (x * ·)
private def twoSidedIdeal (x : M) : Finset M :=
  (Finset.univ ×ˢ Finset.univ).image fun p : M × M => p.1 * x * p.2
private def idealRank (x : M) : ℕ := (twoSidedIdeal x).card

private theorem mem_leftIdeal_iff {m x : M} :
    m ∈ leftIdeal x ↔ ∃ u : M, m = u * x := by
  simp only [leftIdeal, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

private theorem mem_rightIdeal_iff {m x : M} :
    m ∈ rightIdeal x ↔ ∃ v : M, m = x * v := by
  simp only [rightIdeal, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

private theorem mem_twoSidedIdeal_iff {m x : M} :
    m ∈ twoSidedIdeal x ↔ ∃ a b : M, m = a * x * b := by
  simp only [twoSidedIdeal, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    Prod.exists, eq_comm]

private theorem one_le_idealRank (x : M) : 1 ≤ idealRank x :=
  Finset.card_pos.2 ⟨x, mem_twoSidedIdeal_iff.2 ⟨1, 1, by simp⟩⟩

private theorem idealRank_le_card (x : M) : idealRank x ≤ Fintype.card M :=
  Finset.card_le_univ _

private theorem idealRank_one : idealRank (1 : M) = Fintype.card M := by
  simpa [idealRank] using congrArg Finset.card
    (Finset.eq_univ_of_forall fun m => mem_twoSidedIdeal_iff.2 ⟨m, 1, by simp⟩)

private theorem twoSidedIdeal_mul_subset_left (a b : M) :
    twoSidedIdeal (a * b) ⊆ twoSidedIdeal a := fun _ hm => by
  obtain ⟨u, v, rfl⟩ := mem_twoSidedIdeal_iff.1 hm
  exact mem_twoSidedIdeal_iff.2 ⟨u, b * v, by simp only [mul_assoc]⟩

private theorem twoSidedIdeal_mul_subset_right (a b : M) :
    twoSidedIdeal (a * b) ⊆ twoSidedIdeal b := fun _ hm => by
  obtain ⟨u, v, rfl⟩ := mem_twoSidedIdeal_iff.1 hm
  exact mem_twoSidedIdeal_iff.2 ⟨u * a, v, by simp only [mul_assoc]⟩

private theorem mem_twoSidedIdeal_iff_of_subset_rank_eq {x y : M}
    (hsub : twoSidedIdeal x ⊆ twoSidedIdeal y) (hr : idealRank x = idealRank y) (z : M) :
    (∃ u v : M, z = u * x * v) ↔ (∃ u v : M, z = u * y * v) := by
  rw [← mem_twoSidedIdeal_iff, ← mem_twoSidedIdeal_iff, Finset.eq_of_subset_of_card_le hsub hr.ge]

private theorem leftIdeal_eq_of_mul_rank_eq {a b : M} (h : idealRank (a * b) = idealRank b) :
    leftIdeal (a * b) = leftIdeal b :=
  Finset.ext fun m => by
    simp only [mem_leftIdeal_iff]
    exact green_left_eq_of_ideal_eq_and_dvd ⟨a, rfl⟩
      (mem_twoSidedIdeal_iff_of_subset_rank_eq (twoSidedIdeal_mul_subset_right a b) h) m

private theorem rightIdeal_eq_of_mul_rank_eq {a b : M} (h : idealRank (a * b) = idealRank a) :
    rightIdeal (a * b) = rightIdeal a :=
  Finset.ext fun m => by
    simp only [mem_rightIdeal_iff]
    exact green_right_eq_of_ideal_eq_and_dvd ⟨b, rfl⟩
      (mem_twoSidedIdeal_iff_of_subset_rank_eq (twoSidedIdeal_mul_subset_left a b) h) m

private theorem idealRank_mul_eq_of_leftIdeal_eq {x y : M} (h : leftIdeal x = leftIdeal y)
    (a : M) : idealRank (x * a) = idealRank (y * a) := by
  obtain ⟨u, hux⟩ := mem_leftIdeal_iff.1 (h ▸ mem_leftIdeal_iff.2 ⟨1, (one_mul x).symm⟩)
  obtain ⟨w, hwy⟩ := mem_leftIdeal_iff.1 (h.symm ▸ mem_leftIdeal_iff.2 ⟨1, (one_mul y).symm⟩)
  refine le_antisymm ?_ ?_
  · rw [hux, mul_assoc]
    exact Finset.card_le_card (twoSidedIdeal_mul_subset_right u (y * a))
  · rw [hwy, mul_assoc]
    exact Finset.card_le_card (twoSidedIdeal_mul_subset_right w (x * a))

private theorem eq_of_leftIdeal_eq_rightIdeal_eq (hM : IsAperiodicMonoid M) {x y : M}
    (hL : leftIdeal x = leftIdeal y) (hR : rightIdeal x = rightIdeal y) : x = y :=
  hClass_subsingleton_of_isAperiodic hM
    (fun m => by rw [← mem_leftIdeal_iff, ← mem_leftIdeal_iff, hL])
    (fun m => by rw [← mem_rightIdeal_iff, ← mem_rightIdeal_iff, hR])

private theorem idealRank_eq_card_iff_eq_one (hM : IsAperiodicMonoid M) (x : M) :
    idealRank x = Fintype.card M ↔ x = 1 := by
  refine ⟨fun hrk => eq_of_leftIdeal_eq_rightIdeal_eq hM ?_ ?_, fun h => h ▸ idealRank_one⟩
  · simpa only [mul_one] using
      leftIdeal_eq_of_mul_rank_eq (a := x) (b := 1) (by rw [mul_one, hrk, idealRank_one])
  · simpa only [one_mul] using
      rightIdeal_eq_of_mul_rank_eq (a := 1) (b := x) (by rw [one_mul, hrk, idealRank_one])

private def segProd {L : ℕ} (a : Fin L → M) (i j : ℕ) : M :=
  (((List.ofFn a).take j).drop i).prod

omit [Fintype M] [DecidableEq M] in
private theorem segProd_self {L : ℕ} (a : Fin L → M) (i : ℕ) :
    segProd a i i = 1 := by
  simp only [segProd, List.drop_eq_nil_iff.2 (List.length_take_le i (List.ofFn a)), List.prod_nil]

omit [Fintype M] [DecidableEq M] in
private theorem segProd_full {L : ℕ} (a : Fin L → M) : segProd a 0 L = (List.ofFn a).prod := by
  dsimp only [segProd]
  rw [List.drop_zero, List.take_of_length_le (by rw [List.length_ofFn])]

omit [Fintype M] [DecidableEq M] in
private theorem segProd_mul_segProd {L : ℕ} (a : Fin L → M) {i k j : ℕ}
    (hik : i ≤ k) (hkj : k ≤ j) : segProd a i k * segProd a k j = segProd a i j := by
  dsimp only [segProd]
  rw [← List.prod_append]
  congr 1
  have h1 : ((List.ofFn a).take j).take k = (List.ofFn a).take k := by
    rw [List.take_take, Nat.min_eq_left hkj]
  rw [← show (((List.ofFn a).take j).drop i).take (k - i) = ((List.ofFn a).take k).drop i by
      rw [List.take_drop, Nat.add_sub_of_le hik, h1],
    ← show (((List.ofFn a).take j).drop i).drop (k - i) = ((List.ofFn a).take j).drop k by
      rw [List.drop_drop, Nat.add_sub_of_le hik],
    List.take_append_drop]

omit [Fintype M] [DecidableEq M] in
private theorem segProd_succ_right {L : ℕ} (a : Fin L → M) {i r : ℕ} (hir : i ≤ r) (hr : r < L) :
    segProd a i (r + 1) = segProd a i r * a ⟨r, hr⟩ := by
  rw [← segProd_mul_segProd a hir (Nat.le_succ r)]
  congr 1
  have hlen : ((List.ofFn a).take r).length = r := by
    simp only [List.length_take, List.length_ofFn]
    omega
  simp only [segProd, List.take_succ_eq_append_getElem (by simpa : r < (List.ofFn a).length),
    List.getElem_ofFn, List.drop_append_of_le_length hlen.ge, List.drop_eq_nil_iff.2 hlen.le,
    List.nil_append, List.prod_singleton]

omit [Fintype M] [DecidableEq M] in
private theorem segProd_succ_left {L : ℕ} (a : Fin L → M) {u j : ℕ} (huj : u < j) (hj : j ≤ L) :
    segProd a u j = a ⟨u, lt_of_lt_of_le huj hj⟩ * segProd a (u + 1) j := by
  rw [← segProd_mul_segProd a (Nat.le_succ u) huj,
    segProd_succ_right a le_rfl (lt_of_lt_of_le huj hj), segProd_self, one_mul]

private theorem idealRank_segProd_mono_sub {L : ℕ} (a : Fin L → M) {i i' j' j : ℕ}
    (h1 : i ≤ i') (h2 : i' ≤ j') (h3 : j' ≤ j) :
    idealRank (segProd a i j) ≤ idealRank (segProd a i' j') := by
  rw [← segProd_mul_segProd a h1 (h2.trans h3), ← segProd_mul_segProd a h2 h3]
  exact (Finset.card_le_card (twoSidedIdeal_mul_subset_right _ _)).trans
    (Finset.card_le_card (twoSidedIdeal_mul_subset_left _ _))

private theorem idealRank_segProd_eq_of_sub {L : ℕ} (a : Fin L → M) {i i' j' j s : ℕ}
    (h1 : i ≤ i') (h2 : i' ≤ j') (h3 : j' ≤ j)
    (hlo : idealRank (segProd a i j) = s) (hhi : idealRank (segProd a i' j') ≤ s) :
    idealRank (segProd a i' j') = s :=
  le_antisymm hhi (hlo ▸ idealRank_segProd_mono_sub a h1 h2 h3)

private theorem le_of_rank_lt_segProd {L : ℕ} (a : Fin L → M) {i u j s : ℕ}
    (hij : i ≤ j) (hlo : idealRank (segProd a i j) = s)
    (hgt : s < idealRank (segProd a (u + 1) j)) : i ≤ u := by
  by_contra hlt
  have := idealRank_segProd_mono_sub a (by omega : u + 1 ≤ i) hij le_rfl
  omega

private theorem leftIdeal_segProd_eq_of_rank_eq {L : ℕ} (a : Fin L → M) {i u j : ℕ}
    (hiu : i ≤ u) (huj : u ≤ j) (hrk : idealRank (segProd a i j) = idealRank (segProd a u j)) :
    leftIdeal (segProd a i j) = leftIdeal (segProd a u j) := by
  rw [← segProd_mul_segProd a hiu huj]
  exact leftIdeal_eq_of_mul_rank_eq (by rw [segProd_mul_segProd a hiu huj, hrk])

private theorem rightIdeal_segProd_eq_of_rank_eq {L : ℕ} (a : Fin L → M) {i r j : ℕ}
    (hir : i ≤ r) (hrj : r ≤ j) (hrk : idealRank (segProd a i j) = idealRank (segProd a i r)) :
    rightIdeal (segProd a i j) = rightIdeal (segProd a i r) := by
  rw [← segProd_mul_segProd a hir hrj]
  exact rightIdeal_eq_of_mul_rank_eq (by rw [segProd_mul_segProd a hir hrj, hrk])

omit [Fintype M] [DecidableEq M] in
private theorem segProd_eq_one_iff [Finite M] (hM : IsAperiodicMonoid M) {L : ℕ} (a : Fin L → M)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L) :
    segProd a i j = 1 ↔ ∀ t : Fin L, i ≤ t.val → t.val < j → a t = 1 := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  refine ⟨fun h1 t hit htj => (idealRank_eq_card_iff_eq_one hM _).1
    (le_antisymm (idealRank_le_card _) ?_), fun hall => ?_⟩
  · have hsub := idealRank_segProd_mono_sub a hit (Nat.le_succ t.val) htj
    rwa [h1, idealRank_one, segProd_succ_right a le_rfl t.isLt, segProd_self, one_mul] at hsub
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    clear hij
    induction d with
    | zero => simp [segProd_self]
    | succ d ih =>
      rw [← add_assoc, segProd_succ_right a (Nat.le_add_right i d) (by omega),
        ih (by omega) (fun t h1 h2 => hall t h1 (by omega)),
        hall ⟨i + d, by omega⟩ (Nat.le_add_right i d) (Nat.lt_succ_self (i + d)), one_mul]

private theorem exists_first_drop {L : ℕ} (a : Fin L → M) {s i j : ℕ}
    (hs : s < Fintype.card M) (hij : i ≤ j) (hle : idealRank (segProd a i j) ≤ s) :
    ∃ r : ℕ, i ≤ r ∧ r < j ∧ s < idealRank (segProd a i r) ∧
      idealRank (segProd a i (r + 1)) ≤ s := by
  induction j with
  | zero =>
    rw [Nat.le_zero.1 hij, segProd_self, idealRank_one] at hle
    omega
  | succ j ih =>
    have hij' : i ≤ j := by
      rcases hij.eq_or_lt with rfl | hlt
      · rw [segProd_self, idealRank_one] at hle
        omega
      · exact Nat.le_of_lt_succ hlt
    by_cases hprev : idealRank (segProd a i j) ≤ s
    · obtain ⟨r, h1, h2, h3, h4⟩ := ih hij' hprev
      exact ⟨r, h1, Nat.lt_succ_of_lt h2, h3, h4⟩
    · exact ⟨j, hij', Nat.lt_succ_self j, Nat.lt_of_not_le hprev, hle⟩

private theorem exists_last_drop {L : ℕ} (a : Fin L → M) {s i j : ℕ}
    (hs : s < Fintype.card M) (hij : i ≤ j) (hle : idealRank (segProd a i j) ≤ s) :
    ∃ u : ℕ, i ≤ u ∧ u < j ∧ s < idealRank (segProd a (u + 1) j) ∧
      idealRank (segProd a u j) ≤ s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d generalizing i with
  | zero =>
    rw [add_zero, segProd_self, idealRank_one] at hle
    omega
  | succ d ih =>
    by_cases hnext : idealRank (segProd a (i + 1) (i + (d + 1))) ≤ s
    · obtain ⟨u, h1, h2, h3, h4⟩ :=
        ih (i := i + 1) (by rwa [show (i + 1) + d = i + (d + 1) by omega])
      have hidx : (i + 1) + d = i + (d + 1) := by omega
      rw [hidx] at h2 h3 h4
      exact ⟨u, by omega, h2, h3, h4⟩
    · exact ⟨i, le_rfl, by omega, Nat.lt_of_not_le hnext, hle⟩

private abbrev QIs {L : ℕ} (a : Fin L → M) (s t : ℕ) (y : M) : Prop :=
  ∃ u : Fin L, u.val < t ∧ s < idealRank (segProd a (u.val + 1) t) ∧
    a u * segProd a (u.val + 1) t = y

private abbrev PLAt {L : ℕ} (a : Fin L → M) (s i : ℕ) (r : Fin L) (y : M) : Prop :=
  s < idealRank (segProd a i r.val) ∧ segProd a i r.val * a r = y

private abbrev StepOk {L : ℕ} (a : Fin L → M) (s : ℕ) (t : Fin L) : Prop :=
  ∃ y : M, idealRank y ≤ s ∧ idealRank (y * a t) = s ∧ QIs a s t.val y

private abbrev LeftHit {L : ℕ} (a : Fin L → M) (s i : ℕ) (r : Fin L) (m : M) : Prop :=
  ∃ y : M, idealRank y = s ∧ rightIdeal y = rightIdeal m ∧ PLAt a s i r y

private abbrev RightHit {L : ℕ} (a : Fin L → M) (s j : ℕ) (m : M) : Prop :=
  ∃ z : M, idealRank z = s ∧ leftIdeal z = leftIdeal m ∧ QIs a s j z

private theorem segProd_eq_iff_stratum_mp {L : ℕ} (a : Fin L → M)
    {s : ℕ} (hs : s < Fintype.card M) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L)
    {m : M} (hm : idealRank m = s) (heq : segProd a i j = m) :
    ∃ r : Fin L, i ≤ r.val ∧ r.val < j ∧ LeftHit a s i r m ∧ RightHit a s j m ∧
      ∀ t : Fin L, r.val < t.val → t.val < j → StepOk a s t := by
  have hrk_ij : idealRank (segProd a i j) = s := heq ▸ hm
  obtain ⟨r, hir, hrj, hr_gt, hr_le⟩ := exists_first_drop a hs hij hrk_ij.le
  let rFin : Fin L := ⟨r, lt_of_lt_of_le hrj hj⟩
  have hy_rk := idealRank_segProd_eq_of_sub a le_rfl (hir.trans (Nat.le_succ r)) hrj hrk_ij hr_le
  have hy_R : rightIdeal (segProd a i (r + 1)) = rightIdeal m :=
    (heq ▸ rightIdeal_segProd_eq_of_rank_eq a (hir.trans (Nat.le_succ r)) hrj
      (hrk_ij.trans hy_rk.symm)).symm
  obtain ⟨l, hil, hlj, hl_gt, hl_le⟩ := exists_last_drop a hs hij hrk_ij.le
  have hz_rk := idealRank_segProd_eq_of_sub a hil (Nat.le_of_lt hlj) le_rfl hrk_ij hl_le
  have hz_L : leftIdeal (segProd a l j) = leftIdeal m :=
    (heq ▸ leftIdeal_segProd_eq_of_rank_eq a hil (Nat.le_of_lt hlj)
      (hrk_ij.trans hz_rk.symm)).symm
  refine ⟨rFin, hir, hrj,
    ⟨segProd a i (r + 1), hy_rk, hy_R, hr_gt, (segProd_succ_right a hir rFin.isLt).symm⟩,
    ⟨segProd a l j, hz_rk, hz_L, ⟨l, lt_of_lt_of_le hlj hj⟩, hlj, hl_gt,
      (segProd_succ_left a hlj hj).symm⟩,
    fun t hrt htj => ?_⟩
  have hrt' : r < t.val := hrt
  have ht_rk := idealRank_segProd_eq_of_sub a le_rfl (by omega) (Nat.le_of_lt htj) hrk_ij
    (hy_rk ▸ idealRank_segProd_mono_sub a le_rfl (hir.trans (Nat.le_succ r)) hrt')
  have ht1_rk := idealRank_segProd_eq_of_sub a le_rfl (by omega) htj hrk_ij
    (ht_rk ▸ idealRank_segProd_mono_sub a le_rfl (by omega) (Nat.le_succ _))
  obtain ⟨u, hiu, hut, hu_gt, hu_le⟩ := exists_last_drop a hs (by omega) ht_rk.le
  have hqt_rk := idealRank_segProd_eq_of_sub a hiu (Nat.le_of_lt hut) le_rfl ht_rk hu_le
  have hqt_L := leftIdeal_segProd_eq_of_rank_eq a hiu (Nat.le_of_lt hut) (ht_rk.trans hqt_rk.symm)
  refine ⟨segProd a u t.val, hu_le, ?_, ⟨u, lt_of_lt_of_le hut (Nat.le_of_lt t.isLt)⟩, hut, hu_gt,
    (segProd_succ_left a hut (Nat.le_of_lt t.isLt)).symm⟩
  rw [← idealRank_mul_eq_of_leftIdeal_eq hqt_L (a t),
    ← segProd_succ_right a (by omega) t.isLt, ht1_rk]

private theorem segProd_eq_iff_stratum_mpr (hM : IsAperiodicMonoid M) {L : ℕ} (a : Fin L → M)
    {s : ℕ} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L) {m : M}
    (h : ∃ r : Fin L, i ≤ r.val ∧ r.val < j ∧ LeftHit a s i r m ∧ RightHit a s j m ∧
      ∀ t : Fin L, r.val < t.val → t.val < j → StepOk a s t) :
    segProd a i j = m := by
  rcases h with ⟨r, hir, hrj, ⟨y, hy_rk, hy_R, -, hy_eq⟩,
    ⟨z, hz_rk, hz_L, l, hlj, hl_gt, hz_eq⟩, hsteps⟩
  have hprod_r1 : segProd a i (r.val + 1) = y := by rw [segProd_succ_right a hir r.isLt, hy_eq]
  have hrk_all (k : ℕ) (hk : r.val + 1 + k ≤ j) : idealRank (segProd a i (r.val + 1 + k)) = s := by
    induction k with
    | zero => rw [add_zero, hprod_r1, hy_rk]
    | succ k ih =>
      let tVal := r.val + 1 + k
      have hrt : r.val < tVal := by omega
      have htj : tVal < j := by omega
      let tFin : Fin L := ⟨tVal, lt_of_lt_of_le htj hj⟩
      have ht_rk : idealRank (segProd a i tVal) = s := ih (by omega)
      obtain ⟨q, hq_le, hqa_rk, u, hut, hu_gt, hq_eq⟩ := hsteps tFin hrt htj
      have hq_prod : segProd a u.val tVal = q := by
        rw [segProd_succ_left a hut (Nat.le_of_lt tFin.isLt), hq_eq]
      have hiu := le_of_rank_lt_segProd a (hir.trans (Nat.le_of_lt hrt)) ht_rk hu_gt
      have hq_rk :=
        idealRank_segProd_eq_of_sub a hiu (Nat.le_of_lt hut) le_rfl ht_rk (hq_prod ▸ hq_le)
      have hL_eq :=
        leftIdeal_segProd_eq_of_rank_eq a hiu (Nat.le_of_lt hut) (ht_rk.trans hq_rk.symm)
      rw [show r.val + 1 + (k + 1) = tVal + 1 by omega,
        segProd_succ_right a (by omega) tFin.isLt,
        idealRank_mul_eq_of_leftIdeal_eq hL_eq (a tFin), hq_prod, hqa_rk]
  have hrk_ij : idealRank (segProd a i j) = s := by
    simpa only [Nat.add_sub_of_le hrj] using hrk_all (j - (r.val + 1)) (by omega)
  have hR_ij : rightIdeal (segProd a i j) = rightIdeal m :=
    (rightIdeal_segProd_eq_of_rank_eq a (hir.trans (Nat.le_succ r.val)) hrj
      (by rw [hrk_ij, hprod_r1, hy_rk])).trans (hprod_r1.symm ▸ hy_R)
  have hil := le_of_rank_lt_segProd a hij hrk_ij hl_gt
  have hprod_lj : segProd a l.val j = z := by rw [segProd_succ_left a hlj hj, hz_eq]
  have hL_ij : leftIdeal (segProd a i j) = leftIdeal m :=
    (leftIdeal_segProd_eq_of_rank_eq a hil (Nat.le_of_lt hlj)
      (by rw [hrk_ij, hprod_lj, hz_rk])).trans (hprod_lj.symm ▸ hz_L)
  exact eq_of_leftIdeal_eq_rightIdeal_eq hM hL_ij hR_ij

private theorem segProd_eq_iff_stratum (hM : IsAperiodicMonoid M) {L : ℕ} (a : Fin L → M)
    {s : ℕ} (hs : s < Fintype.card M) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L)
    {m : M} (hm : idealRank m = s) :
    segProd a i j = m ↔
      ∃ r : Fin L, i ≤ r.val ∧ r.val < j ∧ LeftHit a s i r m ∧ RightHit a s j m ∧
        ∀ t : Fin L, r.val < t.val → t.val < j → StepOk a s t :=
  ⟨segProd_eq_iff_stratum_mp a hs hij hj hm, segProd_eq_iff_stratum_mpr hM a hij hj⟩

/-! ### 2. Unbounded fan-in `AC⁰` circuit combinators -/

private noncomputable def unbOrSet {B : ℕ} {α : Type*} (S : Finset α) (wire : α → Fin B) :
    Circuit Unbounded.signature B 1 :=
  Circuit.oneGate (σ := Unbounded.signature) (.or #S) fun k => wire (S.equivFin.symm k).val

@[local simp] private theorem eval_unbOrSet {B : ℕ} {α : Type*} (S : Finset α) (wire : α → Fin B)
    (x : BitString B) (o : Fin 1) :
    (unbOrSet S wire).eval Unbounded.interpretation x o =
      decide (∃ a ∈ S, x (wire a) = true) := by
  rw [unbOrSet, Circuit.eval_oneGate, Unbounded.interpretation_or, Bool.eq_iff_iff,
    decide_eq_true_iff, decide_eq_true_iff]
  exact ⟨fun ⟨k, hk⟩ => ⟨(S.equivFin.symm k).val, (S.equivFin.symm k).property, hk⟩,
    fun ⟨a, ha, hxa⟩ => ⟨S.equivFin ⟨a, ha⟩, by simpa only [Equiv.symm_apply_apply] using hxa⟩⟩

@[local simp] private theorem size_unbOrSet {B : ℕ} {α : Type*} (S : Finset α) (wire : α → Fin B) :
    (unbOrSet S wire).size = 1 := rfl

@[local simp] private theorem depth_unbOrSet {B : ℕ} {α : Type*} (S : Finset α) (wire : α → Fin B) :
    (unbOrSet S wire).depth = 1 := Circuit.depth_oneGate _ _

private def unbAndList {B : ℕ} (ws : List (Fin B)) : Circuit Unbounded.signature B 1 :=
  Circuit.oneGate (σ := Unbounded.signature) (.and ws.length) fun k => ws[k.val]

private theorem eval_unbAndList {B : ℕ} (ws : List (Fin B)) (x : BitString B)
    (o : Fin 1) :
    (unbAndList ws).eval Unbounded.interpretation x o = decide (∀ w ∈ ws, x w = true) := by
  rw [unbAndList, Circuit.eval_oneGate, Unbounded.interpretation_and, Bool.eq_iff_iff,
    decide_eq_true_iff, decide_eq_true_iff]
  exact ⟨fun h w hw => let ⟨k, hk, hkw⟩ := List.getElem_of_mem hw; hkw ▸ h ⟨k, hk⟩,
    fun h k => h ws[k.val] (List.getElem_mem k.isLt)⟩

@[local simp] private theorem size_unbAndList {B : ℕ} (ws : List (Fin B)) :
    (unbAndList ws).size = 1 := rfl

@[local simp] private theorem depth_unbAndList {B : ℕ} (ws : List (Fin B)) :
    (unbAndList ws).depth = 1 := Circuit.depth_oneGate _ _

private noncomputable def unbOrOfAnds {B : ℕ} {α : Type*} (S : Finset α)
    (clause : α → List (Fin B)) : Circuit Unbounded.signature B 1 :=
  (Circuit.oneGate (σ := Unbounded.signature) (.or #S) id).comp
    (Circuit.pi fun k : Fin #S => unbAndList (clause (S.equivFin.symm k).val))

private theorem eval_unbOrOfAnds {B : ℕ} {α : Type*} (S : Finset α)
    (clause : α → List (Fin B)) (x : BitString B) (o : Fin 1) :
    (unbOrOfAnds S clause).eval Unbounded.interpretation x o =
      decide (∃ a ∈ S, ∀ w ∈ clause a, x w = true) := by
  rw [unbOrOfAnds, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
    Unbounded.interpretation_or, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  refine ⟨fun ⟨k, hk⟩ => ⟨(S.equivFin.symm k).val, (S.equivFin.symm k).property, ?_⟩,
    fun ⟨a, ha, hall⟩ => ⟨S.equivFin ⟨a, ha⟩, ?_⟩⟩
  · simpa only [id_eq, eval_unbAndList, decide_eq_true_iff] using hk
  · simpa only [id_eq, eval_unbAndList, decide_eq_true_iff, Equiv.symm_apply_apply] using hall

private theorem size_unbOrOfAnds {B : ℕ} {α : Type*} (S : Finset α)
    (clause : α → List (Fin B)) : (unbOrOfAnds S clause).size = #S + 1 := by
  simp [unbOrOfAnds, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi]

private theorem depth_unbOrOfAnds_le {B : ℕ} {α : Type*} (S : Finset α)
    (clause : α → List (Fin B)) : (unbOrOfAnds S clause).depth ≤ 2 := by
  circuit_bound [unbOrOfAnds, unbAndList]

private def instrEqCirc {M : Type*} [DecidableEq M] {n : ℕ} (I : Instruction (Fin n) Bool M)
    (m : M) : Circuit Unbounded.signature n 1 :=
  if I.select true = m then
    if I.select false = m then Unbounded.constCircuit (Signature.Hom.id _) true
    else Circuit.wiring Unbounded.signature fun _ => I.var
  else
    if I.select false = m then
      Unbounded.notCircuit (Signature.Hom.id _) (Circuit.wiring Unbounded.signature fun _ => I.var)
    else Unbounded.constCircuit (Signature.Hom.id _) false

private theorem eval_instrEqCirc {M : Type*} [DecidableEq M] {n : ℕ}
    (I : Instruction (Fin n) Bool M) (m : M) (x : BitString n) (o : Fin 1) :
    (instrEqCirc I m).eval Unbounded.interpretation x o = decide (I.eval x = m) := by
  unfold instrEqCirc
  split_ifs with ht hf hf <;> cases hx : x I.var <;>
    simp [Unbounded.eval_constCircuit, Unbounded.eval_notCircuit, Instruction.eval, hx, ht, hf]

private theorem size_instrEqCirc_le {M : Type*} [DecidableEq M] {n : ℕ}
    (I : Instruction (Fin n) Bool M) (m : M) : (instrEqCirc I m).size ≤ 1 := by
  unfold instrEqCirc
  split_ifs <;> simp

private theorem depth_instrEqCirc_le {M : Type*} [DecidableEq M] {n : ℕ}
    (I : Instruction (Fin n) Bool M) (m : M) : (instrEqCirc I m).depth ≤ 1 := by
  circuit_bound [instrEqCirc]

/-- Parallel layer over `α ⊕ β` that forwards `Sum.inl` along `wIn` with zero gates/depth and
computes `f b` on each `Sum.inr b`. -/
private def piSumWire {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
    (e : (α ⊕ β) ≃ Fin (Fintype.card (α ⊕ β)))
    (wIn : α → Fin n) (f : β → Circuit Unbounded.signature n 1) :
    Circuit Unbounded.signature n (Fintype.card (α ⊕ β)) :=
  Circuit.pi fun idx => match e.symm idx with
    | Sum.inl a => Circuit.wiring Unbounded.signature fun _ => wIn a
    | Sum.inr b => f b

@[local simp] private theorem eval_piSumWire_inl {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
    (e : (α ⊕ β) ≃ Fin (Fintype.card (α ⊕ β))) (wIn : α → Fin n)
    (f : β → Circuit Unbounded.signature n 1) (v : BitString n) (a : α) :
    (piSumWire e wIn f).eval Unbounded.interpretation v (e (Sum.inl a)) = v (wIn a) := by
  simp [piSumWire, Circuit.eval_pi]

private theorem eval_piSumWire_inr {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
    (e : (α ⊕ β) ≃ Fin (Fintype.card (α ⊕ β))) (wIn : α → Fin n)
    (f : β → Circuit Unbounded.signature n 1) (v : BitString n) (b : β) :
    (piSumWire e wIn f).eval Unbounded.interpretation v (e (Sum.inr b)) =
      (f b).eval Unbounded.interpretation v 0 := by
  simp [piSumWire, Circuit.eval_pi]

private theorem size_piSumWire {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
    (e : (α ⊕ β) ≃ Fin (Fintype.card (α ⊕ β))) (wIn : α → Fin n)
    (f : β → Circuit Unbounded.signature n 1) :
    (piSumWire e wIn f).size = ∑ b : β, (f b).size := by
  have h := Equiv.sum_comp e.symm fun x : α ⊕ β =>
    (match x with
    | Sum.inl a => Circuit.wiring Unbounded.signature fun _ => wIn a
    | Sum.inr b => f b).size
  rw [Fintype.sum_sum_type] at h
  rw [piSumWire, Circuit.size_pi]
  simpa using h

private theorem depth_piSumWire_le {α β : Type*} [Fintype α] [Fintype β] {n d : ℕ}
    (e : (α ⊕ β) ≃ Fin (Fintype.card (α ⊕ β))) (wIn : α → Fin n)
    (f : β → Circuit Unbounded.signature n 1) (h : ∀ b, (f b).depth ≤ d) :
    (piSumWire e wIn f).depth ≤ d :=
  Circuit.depth_pi_le _ fun idx => by
    rcases e.symm idx with a | b
    · simp
    · exact h b

private theorem sum_size_unbOrOfAnds_fiber_le {γ α β : Type*} [Fintype γ] [Fintype α] [Fintype β]
    [DecidableEq β] {B : ℕ} (f : γ → α → β) (P : γ → α → Prop) [∀ c, DecidablePred (P c)]
    (clause : γ → β → α → List (Fin B)) :
    (∑ p : γ × β, (unbOrOfAnds (Finset.univ.filter fun a : α => P p.1 a ∧ f p.1 a = p.2)
      (clause p.1 p.2)).size) ≤ Fintype.card γ * (Fintype.card α + Fintype.card β) := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum (g := fun _ => Fintype.card α + Fintype.card β) fun c _ => ?_).trans_eq
    (by simp)
  simp only [size_unbOrOfAnds, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one]
  refine Nat.add_le_add_right ((Finset.sum_le_sum fun y _ => Finset.card_le_card fun a ha =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ha).2.2⟩).trans ?_) _
  rw [← Finset.card_eq_sum_card_fiberwise (f := f c) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _), Finset.card_univ]

private theorem eval_unbOrOfAnds_two_filter {α : Type*} [Fintype α] {B : ℕ}
    {P Q₁ Q₂ : α → Prop} [DecidablePred P] [DecidablePred Q₁] [DecidablePred Q₂]
    {R : Prop} [Decidable R] {w₁ w₂ : α → Fin B} {v : BitString B}
    (h1 : ∀ a, P a → v (w₁ a) = decide (Q₁ a)) (h2 : ∀ a, P a → v (w₂ a) = decide (Q₂ a))
    (hiff : (∃ a : α, P a ∧ Q₁ a ∧ Q₂ a) ↔ R) :
    (unbOrOfAnds (Finset.univ.filter P) fun p => [w₁ p, w₂ p]).eval
        Unbounded.interpretation v 0 = decide R := by
  rw [eval_unbOrOfAnds, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← hiff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  exact exists_congr fun a => and_congr_right fun hP => by simp [h1 a hP, h2 a hP]

/-! ### 3. Ideal-stratified bus compiler -/

private abbrev AperiodicBus (M : Type*) (L : ℕ) : Type _ :=
  (Fin L × M) ⊕ (Fin (L + 1) × Fin (L + 1) × M)

private abbrev AperiodicBus1 (M : Type*) (L : ℕ) : Type _ :=
  AperiodicBus M L ⊕ (Fin (L + 1) × M) ⊕ ((Fin (L + 1) × Fin L) × M)

private abbrev AperiodicBus2 (M : Type*) (L : ℕ) : Type _ :=
  AperiodicBus M L ⊕ Fin L ⊕ (Fin (L + 1) × Fin L × M) ⊕ (Fin (L + 1) × M)

private def GoodBus0 {L B : ℕ} (w0 : AperiodicBus M L → Fin B)
    (a : Fin L → M) (thresh : ℕ) (v : BitString B) : Prop :=
  (∀ (t : Fin L) (m : M), v (w0 (Sum.inl (t, m))) = decide (a t = m)) ∧
  (∀ (i j : Fin (L + 1)) (m : M), v (w0 (Sum.inr (i, j, m))) =
    decide (i.val ≤ j.val ∧ thresh ≤ idealRank m ∧ segProd a i.val j.val = m))

private def GoodBus1 {L : ℕ} (e1 : AperiodicBus1 M L ≃ Fin (Fintype.card (AperiodicBus1 M L)))
    (a : Fin L → M) (s : ℕ) (v1 : BitString (Fintype.card (AperiodicBus1 M L))) : Prop :=
  GoodBus0 (fun b => e1 (Sum.inl b)) a (s + 1) v1 ∧
  (∀ (t : Fin (L + 1)) (y : M), v1 (e1 (Sum.inr (Sum.inl (t, y)))) = decide (QIs a s t.val y)) ∧
  (∀ (i : Fin (L + 1)) (r : Fin L) (y : M), i.val ≤ r.val →
    v1 (e1 (Sum.inr (Sum.inr ((i, r), y)))) = decide (PLAt a s i.val r y))

private def GoodBus2 {L : ℕ} (e2 : AperiodicBus2 M L ≃ Fin (Fintype.card (AperiodicBus2 M L)))
    (a : Fin L → M) (s : ℕ) (v2 : BitString (Fintype.card (AperiodicBus2 M L))) : Prop :=
  GoodBus0 (fun b => e2 (Sum.inl b)) a (s + 1) v2 ∧
  (∀ t : Fin L, v2 (e2 (Sum.inr (Sum.inl t))) = decide (StepOk a s t)) ∧
  (∀ (i : Fin (L + 1)) (r : Fin L) (m : M), i.val ≤ r.val →
    v2 (e2 (Sum.inr (Sum.inr (Sum.inl (i, r, m))))) = decide (LeftHit a s i.val r m)) ∧
  (∀ (j : Fin (L + 1)) (m : M),
    v2 (e2 (Sum.inr (Sum.inr (Sum.inr (j, m))))) = decide (RightHit a s j.val m))

private theorem goodBus0_piSumWire {β : Type*} [Fintype β] {L B : ℕ}
    (e : AperiodicBus M L ⊕ β ≃ Fin (Fintype.card (AperiodicBus M L ⊕ β)))
    (w0 : AperiodicBus M L → Fin B) (f : β → Circuit Unbounded.signature B 1)
    {a : Fin L → M} {thresh : ℕ} {v : BitString B} (hv : GoodBus0 w0 a thresh v) :
    GoodBus0 (fun b => e (Sum.inl b)) a thresh
      ((piSumWire e w0 f).eval Unbounded.interpretation v) :=
  ⟨fun t m => by simp [hv.1], fun i j m => by simp [hv.2]⟩

private theorem aperiodic_base_layer (hM : IsAperiodicMonoid M) {n : ℕ}
    (P : MonoidProgram (Fin n) Bool M)
    (e0 : AperiodicBus M P.toList.length ≃
      Fin (Fintype.card (AperiodicBus M P.toList.length))) :
    ∃ baseCirc : Circuit Unbounded.signature n (Fintype.card (AperiodicBus M P.toList.length)),
      (∀ x, GoodBus0 e0 (fun t => (P.toList[t.val]).eval x) (Fintype.card M)
        (baseCirc.eval Unbounded.interpretation x)) ∧
      baseCirc.depth ≤ 2 ∧
      baseCirc.size ≤ P.toList.length * Fintype.card M +
        (P.toList.length + 1) * (P.toList.length + 1) * Fintype.card M := by
  classical
  let L : ℕ := P.toList.length
  let eEq : (Fin L × M) ≃ Fin (Fintype.card (Fin L × M)) := Fintype.equivFin (Fin L × M)
  let eqLayer : Circuit Unbounded.signature n (Fintype.card (Fin L × M)) :=
    Circuit.pi fun idx => instrEqCirc (P.toList[(eEq.symm idx).1.val]) (eEq.symm idx).2
  have heq_eval (x : BitString n) (t : Fin L) (m : M) :
      eqLayer.eval Unbounded.interpretation x (eEq (t, m)) =
        decide ((P.toList[t.val]).eval x = m) := by
    simp only [eqLayer, Circuit.eval_pi, Equiv.symm_apply_apply]
    exact eval_instrEqCirc (P.toList[t.val]) m x 0
  have heq_size : eqLayer.size ≤ L * Fintype.card M := by
    rw [Circuit.size_pi,
      Equiv.sum_comp eEq.symm (fun p => (instrEqCirc (P.toList[p.1.val]) p.2).size)]
    exact (Finset.sum_le_sum fun _ _ => size_instrEqCirc_le _ _).trans_eq (by simp)
  let baseRight : Fin (L + 1) × Fin (L + 1) × M →
      Circuit Unbounded.signature (Fintype.card (Fin L × M)) 1
    | (i, j, m) =>
      if i.val ≤ j.val ∧ m = 1 then
        unbAndList (((List.finRange L).filter fun t => i.val ≤ t.val ∧ t.val < j.val).map
          fun t => eEq (t, 1))
      else Unbounded.constCircuit (Signature.Hom.id _) false
  let baseTop := piSumWire e0 eEq baseRight
  refine ⟨baseTop.comp eqLayer, fun x => ⟨fun t m => by
      rw [Circuit.eval_comp, eval_piSumWire_inl]
      exact heq_eval x t m,
    fun i j m => ?_⟩, ?_, ?_⟩
  · rw [Circuit.eval_comp, eval_piSumWire_inr]
    dsimp only [baseRight]
    split_ifs with hijm
    · obtain ⟨hij, rfl⟩ := hijm
      rw [eval_unbAndList, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
        segProd_eq_one_iff hM _ hij (Nat.le_of_lt_succ j.isLt)]
      simp [heq_eval, hij, L, idealRank_one]
    · rw [Unbounded.eval_constCircuit, eq_comm, decide_eq_false_iff_not]
      exact fun ⟨hij, hrk, _⟩ => hijm
        ⟨hij, (idealRank_eq_card_iff_eq_one hM m).1 (le_antisymm (idealRank_le_card m) hrk)⟩
  · have h1 : eqLayer.depth ≤ 1 := Circuit.depth_pi_le _ fun _ => depth_instrEqCirc_le _ _
    have h2 : baseTop.depth ≤ 1 := depth_piSumWire_le e0 eEq baseRight fun ⟨i, j, m⟩ => by
      dsimp only [baseRight]
      split_ifs
      · simp
      · exact Unbounded.depth_constCircuit_le false
    circuit_bound
  · rw [Circuit.size_comp, size_piSumWire]
    exact Nat.add_le_add heq_size ((Finset.sum_le_sum (g := fun _ => 1) fun ⟨i, j, m⟩ _ => by
      dsimp only [baseRight]
      split_ifs <;> simp).trans_eq (by simp [mul_assoc]))

private theorem aperiodic_step_sub1 {L : ℕ}
    (e0 : AperiodicBus M L ≃ Fin (Fintype.card (AperiodicBus M L)))
    (e1 : AperiodicBus1 M L ≃ Fin (Fintype.card (AperiodicBus1 M L))) (s : ℕ) :
    let cM := Fintype.card M
    ∃ sub1 : Circuit Unbounded.signature
        (Fintype.card (AperiodicBus M L)) (Fintype.card (AperiodicBus1 M L)),
      sub1.depth ≤ 2 ∧
      sub1.size ≤ (L + 1) * (L * cM ^ 2 + cM) + (L + 1) * L * (cM ^ 2 + cM) ∧
      ∀ (a : Fin L → M) v0, GoodBus0 e0 a (s + 1) v0 →
        GoodBus1 e1 a s (sub1.eval Unbounded.interpretation v0) := by
  classical
  let sub1Right : (Fin (L + 1) × M) ⊕ ((Fin (L + 1) × Fin L) × M) →
      Circuit Unbounded.signature (Fintype.card (AperiodicBus M L)) 1
    | Sum.inl (t, y) =>
      unbOrOfAnds
        (Finset.univ.filter fun p : Fin L × M × M =>
          (p.1.val < t.val ∧ s < idealRank p.2.1) ∧ p.2.2 * p.2.1 = y)
        fun p => [e0 (Sum.inr (⟨p.1.val + 1, by omega⟩, t, p.2.1)), e0 (Sum.inl (p.1, p.2.2))]
    | Sum.inr ((i, r), y) =>
      unbOrOfAnds
        (Finset.univ.filter fun p : M × M => s < idealRank p.1 ∧ p.1 * p.2 = y)
        fun p => [e0 (Sum.inr (i, ⟨r.val, by omega⟩, p.1)), e0 (Sum.inl (r, p.2))]
  refine ⟨piSumWire e1 e0 sub1Right, depth_piSumWire_le e1 e0 sub1Right fun
      | Sum.inl _ => depth_unbOrOfAnds_le _ _
      | Sum.inr _ => depth_unbOrOfAnds_le _ _,
    ?_, fun a v0 hv0 => ⟨goodBus0_piSumWire e1 e0 sub1Right hv0, fun t y => ?_,
      fun i r y hir => ?_⟩⟩
  · rw [size_piSumWire, Fintype.sum_sum_type]
    have hq := sum_size_unbOrOfAnds_fiber_le
      (f := fun (_ : Fin (L + 1)) (p : Fin L × M × M) => p.2.2 * p.2.1)
      (P := fun t p => p.1.val < t.val ∧ s < idealRank p.2.1)
      (fun t _ p => [e0 (Sum.inr (⟨p.1.val + 1, by omega⟩, t, p.2.1)), e0 (Sum.inl (p.1, p.2.2))])
    have hpL := sum_size_unbOrOfAnds_fiber_le
      (f := fun (_ : Fin (L + 1) × Fin L) (p : M × M) => p.1 * p.2)
      (P := fun _ p => s < idealRank p.1)
      (fun ir _ p => [e0 (Sum.inr (ir.1, ⟨ir.2.val, by omega⟩, p.1)), e0 (Sum.inl (ir.2, p.2))])
    simp only [Fintype.card_prod, Fintype.card_fin, ← sq] at hq hpL
    exact Nat.add_le_add hq hpL
  · rw [eval_piSumWire_inr]
    exact eval_unbOrOfAnds_two_filter (fun p _ => hv0.2 _ _ _) (fun p _ => hv0.1 _ _)
      ⟨fun ⟨⟨u, m₁, m₂⟩, ⟨⟨hut, hgt⟩, hmul⟩, ⟨_, _, hseg⟩, ha⟩ =>
          ⟨u, hut, hseg ▸ hgt, by rw [ha, hseg, hmul]⟩,
        fun ⟨u, hut, hgt, heq⟩ =>
          ⟨(u, segProd a (u.val + 1) t.val, a u), ⟨⟨hut, hgt⟩, heq⟩, ⟨hut, hgt, rfl⟩, rfl⟩⟩
  · rw [eval_piSumWire_inr]
    exact eval_unbOrOfAnds_two_filter (fun p _ => hv0.2 _ _ _) (fun p _ => hv0.1 _ _)
      ⟨fun ⟨⟨m₁, m₂⟩, ⟨hgt, hmul⟩, ⟨_, _, hseg⟩, ha⟩ => ⟨hseg ▸ hgt, by rw [hseg, ha, hmul]⟩,
        fun ⟨hgt, heq⟩ => ⟨(segProd a i.val r.val, a r), ⟨hgt, heq⟩, ⟨hir, hgt, rfl⟩, rfl⟩⟩

private theorem aperiodic_step_sub2 {L : ℕ}
    (e1 : AperiodicBus1 M L ≃ Fin (Fintype.card (AperiodicBus1 M L)))
    (e2 : AperiodicBus2 M L ≃ Fin (Fintype.card (AperiodicBus2 M L))) (s : ℕ) :
    let cM := Fintype.card M
    ∃ sub2 : Circuit Unbounded.signature
        (Fintype.card (AperiodicBus1 M L)) (Fintype.card (AperiodicBus2 M L)),
      sub2.depth ≤ 2 ∧
      sub2.size ≤ L * (cM ^ 2 + 1) + (L + 1) * L * cM + (L + 1) * cM ∧
      ∀ (a : Fin L → M) v1, GoodBus1 e1 a s v1 →
        GoodBus2 e2 a s (sub2.eval Unbounded.interpretation v1) := by
  classical
  set cM := Fintype.card M
  let okFilt : Finset (M × M) :=
    Finset.univ.filter fun p => idealRank p.1 ≤ s ∧ idealRank (p.1 * p.2) = s
  let sub2Right : Fin L ⊕ (Fin (L + 1) × Fin L × M) ⊕ (Fin (L + 1) × M) →
      Circuit Unbounded.signature (Fintype.card (AperiodicBus1 M L)) 1
    | Sum.inl t =>
      unbOrOfAnds okFilt fun p =>
        [e1 (Sum.inr (Sum.inl (⟨t.val, by omega⟩, p.1))), e1 (Sum.inl (Sum.inl (t, p.2)))]
    | Sum.inr (Sum.inl (i, r, m)) =>
      unbOrSet (Finset.univ.filter fun y => idealRank y = s ∧ rightIdeal y = rightIdeal m)
        fun y => e1 (Sum.inr (Sum.inr ((i, r), y)))
    | Sum.inr (Sum.inr (j, m)) =>
      unbOrSet (Finset.univ.filter fun z => idealRank z = s ∧ leftIdeal z = leftIdeal m)
        fun z => e1 (Sum.inr (Sum.inl (j, z)))
  refine ⟨piSumWire e2 (fun b0 => e1 (Sum.inl b0)) sub2Right,
    depth_piSumWire_le e2 _ sub2Right fun
      | Sum.inl _ => depth_unbOrOfAnds_le _ _
      | Sum.inr (Sum.inl _) => by simp [sub2Right]
      | Sum.inr (Sum.inr _) => by simp [sub2Right],
    ?_, fun a v1 ⟨hv1_0, hv1_qIs, hv1_pLAt⟩ =>
      ⟨goodBus0_piSumWire e2 (fun b0 => e1 (Sum.inl b0)) sub2Right hv1_0, fun t => ?_,
        fun i r m hir => by
          rw [eval_piSumWire_inr, Bool.eq_iff_iff]
          simp [sub2Right, hv1_pLAt i r _ hir, LeftHit, PLAt, and_assoc],
        fun j m => by
          rw [eval_piSumWire_inr, Bool.eq_iff_iff]
          simp [sub2Right, hv1_qIs j, RightHit, and_assoc]⟩⟩
  · rw [size_piSumWire, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hok : (∑ t : Fin L, (sub2Right (Sum.inl t)).size) ≤ L * (cM ^ 2 + 1) := by
      have hcard : #okFilt ≤ cM ^ 2 := by simpa [sq, cM] using Finset.card_le_univ okFilt
      simpa [sub2Right, size_unbOrOfAnds] using Nat.mul_le_mul_left L (Nat.add_le_add_right hcard 1)
    have h1 : (∑ p : Fin (L + 1) × Fin L × M, (sub2Right (Sum.inr (Sum.inl p))).size) =
        (L + 1) * L * cM := by simp [sub2Right, cM, mul_assoc]
    have h2 : (∑ p : Fin (L + 1) × M, (sub2Right (Sum.inr (Sum.inr p))).size) =
        (L + 1) * cM := by simp [sub2Right, cM]
    omega
  · rw [eval_piSumWire_inr]
    exact eval_unbOrOfAnds_two_filter (fun p _ => hv1_qIs _ p.1) (fun p _ => hv1_0.1 t p.2)
      ⟨fun ⟨⟨y, m₃⟩, ⟨hy_le, hya_rk⟩, hq, ha⟩ => ⟨y, hy_le, ha ▸ hya_rk, hq⟩,
        fun ⟨y, hy_le, hya_rk, hq⟩ => ⟨(y, a t), ⟨hy_le, hya_rk⟩, hq, rfl⟩⟩

private theorem aperiodic_step_sub3 (hM : IsAperiodicMonoid M) {L : ℕ}
    (e0 : AperiodicBus M L ≃ Fin (Fintype.card (AperiodicBus M L)))
    (e2 : AperiodicBus2 M L ≃ Fin (Fintype.card (AperiodicBus2 M L)))
    {s : ℕ} (hs_lt : s < Fintype.card M) :
    ∃ sub3 : Circuit Unbounded.signature
        (Fintype.card (AperiodicBus2 M L)) (Fintype.card (AperiodicBus M L)),
      sub3.depth ≤ 2 ∧
      sub3.size ≤ (L + 1) * (L + 1) * Fintype.card M * (L + 1) ∧
      ∀ (a : Fin L → M) v2, GoodBus2 e2 a s v2 →
        GoodBus0 e0 a s (sub3.eval Unbounded.interpretation v2) := by
  classical
  let rFilt (i j : Fin (L + 1)) : Finset (Fin L) :=
    Finset.univ.filter fun r => i.val ≤ r.val ∧ r.val < j.val
  let sub3Right : Fin (L + 1) × Fin (L + 1) × M →
      Circuit Unbounded.signature (Fintype.card (AperiodicBus2 M L)) 1
    | (i, j, m) =>
      if s < idealRank m then
        Circuit.wiring Unbounded.signature fun _ => e2 (Sum.inl (Sum.inr (i, j, m)))
      else if idealRank m = s then
        unbOrOfAnds (rFilt i j) fun r =>
          e2 (Sum.inr (Sum.inr (Sum.inl (i, r, m)))) ::
          e2 (Sum.inr (Sum.inr (Sum.inr (j, m)))) ::
          (((List.finRange L).filter fun t => r.val < t.val ∧ t.val < j.val).map
            fun t => e2 (Sum.inr (Sum.inl t)))
      else Unbounded.constCircuit (Signature.Hom.id _) false
  refine ⟨piSumWire e0 (fun p => e2 (Sum.inl (Sum.inl p))) sub3Right,
    depth_piSumWire_le e0 _ sub3Right fun ⟨i, j, m⟩ => by
      dsimp only [sub3Right]
      split_ifs
      · simp
      · exact depth_unbOrOfAnds_le _ _
      · exact (Unbounded.depth_constCircuit_le false).trans (by omega),
    ?_, fun a v2 ⟨hv2_0, hv2_ok, hv2_pLR, hv2_qL⟩ =>
      ⟨fun t m => by simp [hv2_0.1], fun i j m => ?_⟩⟩
  · rw [size_piSumWire]
    exact (Finset.sum_le_sum (g := fun _ => L + 1) fun ⟨i, j, m⟩ _ => by
      dsimp only [sub3Right]
      split_ifs
      · simp
      · rw [size_unbOrOfAnds]
        have hcard : #(rFilt i j) ≤ L := by simpa using Finset.card_le_univ (rFilt i j)
        omega
      · simp).trans_eq (by simp [mul_assoc])
  · rw [eval_piSumWire_inr]
    dsimp only [sub3Right]
    split_ifs with hgt heq_s
    · change v2 (e2 (Sum.inl (Sum.inr (i, j, m)))) = _
      simp [hv2_0.2, hgt, Nat.le_of_lt hgt]
    · rw [eval_unbOrOfAnds, Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, rFilt, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_cons, List.mem_map, List.mem_filter, List.mem_finRange, forall_eq_or_imp,
        forall_exists_index, and_imp]
      by_cases hij : i.val ≤ j.val
      · rw [segProd_eq_iff_stratum hM a hs_lt hij (Nat.le_of_lt_succ j.isLt) heq_s]
        simp only [hij, heq_s, le_rfl, true_and, and_assoc]
        exact exists_congr fun r => and_congr_right fun hir => and_congr_right fun _ => by
          simp [hv2_pLR i r m hir, hv2_qL, hv2_ok]
      · exact ⟨fun ⟨r, ⟨hir, hrj⟩, _⟩ => by omega, fun ⟨h1, _, _⟩ => absurd h1 hij⟩
    · simp [Unbounded.eval_constCircuit, show ¬ s ≤ idealRank m by omega]

private theorem aperiodic_step_layer (hM : IsAperiodicMonoid M) {L : ℕ}
    (e0 : AperiodicBus M L ≃ Fin (Fintype.card (AperiodicBus M L)))
    {s : ℕ} (hs_lt : s < Fintype.card M) :
    let B0 := Fintype.card (AperiodicBus M L)
    let cM := Fintype.card M
    ∃ stepCirc : Circuit Unbounded.signature B0 B0,
      stepCirc.depth ≤ 6 ∧
      stepCirc.size ≤ 5 * (cM + 1) ^ 2 * (L + 1) ^ 3 ∧
      ∀ (a : Fin L → M) v0, GoodBus0 e0 a (s + 1) v0 →
        GoodBus0 e0 a s (stepCirc.eval Unbounded.interpretation v0) := by
  classical
  let e1 : AperiodicBus1 M L ≃ Fin (Fintype.card (AperiodicBus1 M L)) := Fintype.equivFin _
  let e2 : AperiodicBus2 M L ≃ Fin (Fintype.card (AperiodicBus2 M L)) := Fintype.equivFin _
  obtain ⟨sub1, hd1, hs1, he1⟩ := aperiodic_step_sub1 e0 e1 s
  obtain ⟨sub2, hd2, hs2, he2⟩ := aperiodic_step_sub2 e1 e2 s
  obtain ⟨sub3, hd3, hs3, he3⟩ := aperiodic_step_sub3 hM e0 e2 hs_lt
  refine ⟨sub3.comp (sub2.comp sub1), by circuit_bound, ?_, fun a v0 hv0 => ?_⟩
  · set cM := Fintype.card M
    have hpoly : ((L + 1) * (L * cM ^ 2 + cM) + (L + 1) * L * (cM ^ 2 + cM)) +
        (L * (cM ^ 2 + 1) + (L + 1) * L * cM + (L + 1) * cM) +
        (L + 1) * (L + 1) * cM * (L + 1) +
        (5 + 14 * L + 15 * L ^ 2 + 5 * L ^ 3 + cM * (7 + 23 * L + 25 * L ^ 2 + 9 * L ^ 3) +
          cM ^ 2 * (5 + 12 * L + 13 * L ^ 2 + 5 * L ^ 3)) = 5 * (cM + 1) ^ 2 * (L + 1) ^ 3 := by
      ring
    rw [Circuit.size_comp, Circuit.size_comp]
    omega
  · simp only [Circuit.eval_comp]
    exact he3 a _ (he2 a _ (he1 a v0 hv0))

/-- **One-hot `AC⁰` compilation of aperiodic monoid programs** [BarringtonTherien1988]:
every length-`L` program `P` over a finite aperiodic monoid `M` admits an unbounded fan-in Boolean
circuit computing the one-hot indicator vector `fun m => decide (P.eval x = m)` (indexed by
`e : M ≃ Fin (Fintype.card M)`), of depth at most `2 + 6 * (Fintype.card M - 1)` and size
satisfying `C.size + 1 ≤ 5 * (Fintype.card M + 1) ^ 3 * (P.toList.length + 1) ^ 3`. -/
theorem exists_oneHot_circuit_of_aperiodic_monoidProgram
    (hM : IsAperiodicMonoid M) {n : ℕ} (P : MonoidProgram (Fin n) Bool M)
    (e : M ≃ Fin (Fintype.card M)) :
    ∃ C : Circuit Unbounded.signature n (Fintype.card M),
      (∀ x m, C.eval Unbounded.interpretation x (e m) = decide (P.eval x = m)) ∧
      C.depth ≤ 2 + 6 * (Fintype.card M - 1) ∧
      C.size + 1 ≤ 5 * (Fintype.card M + 1) ^ 3 * (P.toList.length + 1) ^ 3 := by
  classical
  let cM : ℕ := Fintype.card M
  have hcM_pos : 1 ≤ cM := Fintype.card_pos
  let L : ℕ := P.toList.length
  let aFn (x : BitString n) (t : Fin L) : M := (P.toList[t.val]).eval x
  have hP_eval (x : BitString n) : segProd (aFn x) 0 L = P.eval x := by
    rw [segProd_full, MonoidProgram.eval_eq_prod]
    congr 1
    exact List.ext_getElem (by simp [L]) fun k hk _ => by simp [aFn]
  let e0 : AperiodicBus M L ≃ Fin (Fintype.card (AperiodicBus M L)) := Fintype.equivFin _
  let B0 : ℕ := Fintype.card (AperiodicBus M L)
  obtain ⟨baseCirc, hbase_good, hbase_depth, hbase_size⟩ := aperiodic_base_layer hM P e0
  set stepBound : ℕ := 5 * (cM + 1) ^ 2 * (L + 1) ^ 3
  have hbase_step : baseCirc.size + 1 ≤ stepBound := by
    change baseCirc.size ≤ L * cM + (L + 1) * (L + 1) * cM at hbase_size
    have hpoly : L * cM + (L + 1) * (L + 1) * cM + 1 +
        (4 + 15 * L + 15 * L ^ 2 + 5 * L ^ 3 + cM * (9 + 27 * L + 29 * L ^ 2 + 10 * L ^ 3) +
          cM ^ 2 * (5 + 15 * L + 15 * L ^ 2 + 5 * L ^ 3)) = stepBound := by
      dsimp only [stepBound]
      ring
    omega
  have hiter (k : ℕ) (hk : k < cM) :
      ∃ C : Circuit Unbounded.signature n B0,
        (∀ x, GoodBus0 e0 (aFn x) (cM - k) (C.eval Unbounded.interpretation x)) ∧
        C.depth ≤ 2 + 6 * k ∧ C.size + 1 ≤ (k + 1) * stepBound := by
    induction k with
    | zero => exact ⟨baseCirc, by simpa only [Nat.sub_zero] using hbase_good, by omega, by simpa⟩
    | succ k ih =>
      obtain ⟨prev, hprev_good, hprev_d, hprev_s⟩ := ih (by omega)
      have hs_succ : cM - (k + 1) + 1 = cM - k := by omega
      obtain ⟨sc, hsc_d, hsc_s, hsc_good⟩ :=
        aperiodic_step_layer hM e0 (s := cM - (k + 1)) (by omega)
      refine ⟨sc.comp prev, fun x => by
          rw [Circuit.eval_comp]
          exact hsc_good (aFn x) _ (hs_succ ▸ hprev_good x),
        by circuit_bound, ?_⟩
      rw [Circuit.size_comp, Nat.succ_mul (k + 1) stepBound]
      change sc.size ≤ stepBound at hsc_s
      omega
  obtain ⟨allCirc, hall_good, hall_d, hall_s⟩ := hiter (cM - 1) (by omega)
  let proj : Circuit Unbounded.signature B0 cM :=
    Circuit.wiring Unbounded.signature fun k =>
      e0 (Sum.inr (⟨0, Nat.zero_lt_succ L⟩, ⟨L, Nat.lt_succ_self L⟩, e.symm k))
  refine ⟨proj.comp allCirc, fun x m => ?_, by circuit_bound [proj], ?_⟩
  · rw [Circuit.eval_comp]
    have h1 : GoodBus0 e0 (aFn x) 1 (allCirc.eval Unbounded.interpretation x) := by
      simpa only [show cM - (cM - 1) = 1 by omega] using hall_good x
    change allCirc.eval Unbounded.interpretation x
      (e0 (Sum.inr (⟨0, Nat.zero_lt_succ L⟩, ⟨L, Nat.lt_succ_self L⟩, e.symm (e m)))) = _
    rw [Equiv.symm_apply_apply, h1.2, hP_eval x]
    simp [one_le_idealRank m]
  · rw [Circuit.size_comp, Circuit.size_wiring, add_zero]
    exact hall_s.trans ((Nat.mul_le_mul_right stepBound (by omega : cM - 1 + 1 ≤ cM + 1)).trans_eq
      (by
        dsimp only [stepBound, cM, L]
        ring))

end Cslib.Circuits.Boolean
