/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lambek–Moser Complementary Sequences, Beatty–Rayleigh Partitions, and Wythoff's Golden Pair

Strictly computable (`0 noncomputable`), zero-`Real`, and zero-`Complex` formalization of J. Lambek
and L. Moser's (1954) Galois-duality, involution, counting, and complementary-partition theorems
(`lambekDual`, `lambekUnboundedDual`), Lord Rayleigh's (1894) and S. Beatty's (1926) quadratic
partitions for every non-square `D ≥ 2` (with explicit `(√2, 2 + √2)` and `(√3, (3 + √3) / 2)`
corollaries), and W. A. Wythoff's (1907) golden pair `wythoffGoldA` / `wythoffGoldB` with exact
floor certificate, self-duality, partition, and minimum-excluded (`mex`) characterization.

## Main definitions

* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.IsComplementaryPosNatPartition`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.lambekDual`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.lambekUnboundedDual`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.beattySqrtA`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.beattySqrtB`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.wythoffGoldA`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.wythoffGoldB`

## Main results

* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.lambek_moser_unbounded_involution_and_partition`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.lambek_moser_partition`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.beatty_rayleigh_nonsquare_partition`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.beatty_rayleigh_sqrt2_and_sqrt3`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.wythoff_golden_pair_partition_and_mex`
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.FareySternBrocotAndCalkinWilf

/-! ### 3. Lambek–Moser (1954) & zero-`Real` Beatty–Rayleigh (1894/1926) / Wythoff (1907) -/

/-- Exact disjoint-partition predicate on `ℕ_{≥ 1}` for two `1`-indexed sequences `A, B : ℕ → ℕ`:
both take values in `ℕ_{≥ 1}`, are strictly increasing on `n ≥ 1`, have disjoint images, and cover
every `N ≥ 1` (hence at a unique index of a unique sequence). -/
@[expose] def IsComplementaryPosNatPartition (A B : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → 1 ≤ A n) ∧
    (∀ m : ℕ, 1 ≤ m → 1 ≤ B m) ∧
    (∀ n₁ n₂ : ℕ, 1 ≤ n₁ → n₁ < n₂ → A n₁ < A n₂) ∧
    (∀ m₁ m₂ : ℕ, 1 ≤ m₁ → m₁ < m₂ → B m₁ < B m₂) ∧
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → A n ≠ B m) ∧
    ∀ N : ℕ, 1 ≤ N → (∃! n : ℕ, 1 ≤ n ∧ A n = N) ∨ (∃! m : ℕ, 1 ≤ m ∧ B m = N)

/-- Computable range-`m` J. Lambek–L. Moser (1954) Galois adjoint `#{k < m | f (k + 1) < m}`
(exact whenever `∀ k, k ≤ f (k + 1)`). -/
@[expose] def lambekDual (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun k => f (k + 1) < m).card

/-- Fully general computable J. Lambek–L. Moser (1954) Galois adjoint `#{n ≥ 1 | f n < m}` for ANY
monotone unbounded sequence `f : ℕ → ℕ` (including sublinear sequences with `f n < n - 1`). -/
def lambekUnboundedDual (f : ℕ → ℕ) (hunb : ∀ m : ℕ, ∃ B : ℕ, m ≤ f (B + 1)) (m : ℕ) : ℕ :=
  ((Finset.range (Nat.find (hunb m))).filter fun k => f (k + 1) < m).card

private lemma finset_eq_range_card_of_downward {S : Finset ℕ}
    (hdown : ∀ a b : ℕ, a < b → b ∈ S → a ∈ S) :
    S = Finset.range S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Finset.range_zero]
  · set m := S.max' hne
    have hEq : S = Finset.range (m + 1) := by
      ext x
      simp only [Finset.mem_range]
      refine ⟨fun hx => Nat.lt_succ_of_le (Finset.le_max' S x hx), fun hx => ?_⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hx) with rfl | hlt
      · exact Finset.max'_mem S hne
      · exact hdown x m hlt (Finset.max'_mem S hne)
    rw [hEq, Finset.card_range]

private lemma finset_eq_Icc_one_card_of_downward {S : Finset ℕ} {N : ℕ}
    (hsub : S ⊆ Finset.Icc 1 N) (hdown : ∀ a b : ℕ, 1 ≤ a → a < b → b ∈ S → a ∈ S) :
    S = Finset.Icc 1 S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1)]
  · set m := S.max' hne
    have hEq : S = Finset.Icc 1 m := by
      ext x
      simp only [Finset.mem_Icc]
      refine ⟨fun hx => ⟨(Finset.mem_Icc.mp (hsub hx)).1, Finset.le_max' S x hx⟩,
        fun ⟨hx1, hxm⟩ => ?_⟩
      rcases eq_or_lt_of_le hxm with rfl | hlt
      · exact Finset.max'_mem S hne
      · exact hdown x m hx1 hlt (Finset.max'_mem S hne)
    have hcard : S.card = m := by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (hsub (Finset.max'_mem S hne))).1
      rw [hEq, Nat.card_Icc]
      omega
    rw [hcard]
    exact hEq

private lemma filter_add_self_eq_Icc {g : ℕ → ℕ} (hg : Monotone g) (N : ℕ) :
    ((Finset.Icc 1 N).filter fun x => g x + x ≤ N) =
      Finset.Icc 1 ((Finset.Icc 1 N).filter fun x => g x + x ≤ N).card := by
  refine finset_eq_Icc_one_card_of_downward (Finset.filter_subset _ _) fun x y hx1 hxy hy => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hy ⊢
  have hgx : g x ≤ g y := hg (le_of_lt hxy)
  exact ⟨⟨hx1, by omega⟩, by omega⟩

private lemma existsUnique_of_count_lt {g : ℕ → ℕ} (hg : Monotone g) {N : ℕ}
    (hlt : ((Finset.Icc 1 (N - 1)).filter fun x => g x + x ≤ N - 1).card <
      ((Finset.Icc 1 N).filter fun x => g x + x ≤ N).card) :
    ∃! x : ℕ, 1 ≤ x ∧ g x + x = N := by
  set S := (Finset.Icc 1 N).filter fun x => g x + x ≤ N
  set S' := (Finset.Icc 1 (N - 1)).filter fun x => g x + x ≤ N - 1
  have hS_eq : S = Finset.Icc 1 S.card := filter_add_self_eq_Icc hg N
  have hS'_eq : S' = Finset.Icc 1 S'.card := filter_add_self_eq_Icc hg (N - 1)
  set x := S.card
  have hx1 : 1 ≤ x := by omega
  have hx_mem : x ∈ S := by
    rw [hS_eq, Finset.mem_Icc]
    exact ⟨hx1, le_rfl⟩
  have hx_not : x ∉ S' := by
    rw [hS'_eq, Finset.mem_Icc]
    omega
  have hx_le : g x + x ≤ N := (Finset.mem_filter.mp hx_mem).2
  have hx_eq : g x + x = N := by
    by_contra hne
    exact hx_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, by omega⟩, by omega⟩)
  refine ⟨x, ⟨hx1, hx_eq⟩, fun k ⟨_, hk_eq⟩ => ?_⟩
  rcases lt_trichotomy k x with hlt' | heq | hgt'
  · have := hg (le_of_lt hlt')
    omega
  · exact heq
  · have := hg (le_of_lt hgt')
    omega

private lemma isComplementaryPosNatPartition_symm {A B : ℕ → ℕ}
    (h : IsComplementaryPosNatPartition A B) :
    IsComplementaryPosNatPartition B A := by
  rcases h with ⟨hA1, hB1, hA, hB, hdisj, hcov⟩
  exact ⟨hB1, hA1, hB, hA, fun n m hn hm heq => hdisj m n hm hn heq.symm,
    fun N hN => (hcov N hN).symm⟩

private lemma isComplementaryPosNatPartition_congr {A₁ A₂ B₁ B₂ : ℕ → ℕ}
    (hA : ∀ n, 1 ≤ n → A₁ n = A₂ n) (hB : ∀ m, 1 ≤ m → B₁ m = B₂ m)
    (h : IsComplementaryPosNatPartition A₁ B₁) :
    IsComplementaryPosNatPartition A₂ B₂ := by
  rcases h with ⟨hA1, hB1, hAinc, hBinc, hdisj, hcov⟩
  refine ⟨fun n hn => hA n hn ▸ hA1 n hn, fun m hm => hB m hm ▸ hB1 m hm,
    fun n₁ n₂ hn₁ hlt => by rw [← hA n₁ hn₁, ← hA n₂ (by omega)]; exact hAinc n₁ n₂ hn₁ hlt,
    fun m₁ m₂ hm₁ hlt => by rw [← hB m₁ hm₁, ← hB m₂ (by omega)]; exact hBinc m₁ m₂ hm₁ hlt,
    fun n m hn hm => by rw [← hA n hn, ← hB m hm]; exact hdisj n m hn hm,
    fun N hN => ?_⟩
  rcases hcov N hN with ⟨n, ⟨hn, hAn⟩, huniq⟩ | ⟨m, ⟨hm, hBm⟩, huniq⟩
  · exact Or.inl ⟨n, ⟨hn, hA n hn ▸ hAn⟩, fun k ⟨hk, hAk⟩ => huniq k ⟨hk, (hA k hk).trans hAk⟩⟩
  · exact Or.inr ⟨m, ⟨hm, hB m hm ▸ hBm⟩, fun k ⟨hk, hBk⟩ => huniq k ⟨hk, (hB k hk).trans hBk⟩⟩

private lemma lambekUnboundedDual_lt_iff {f : ℕ → ℕ} (hmono : Monotone f)
    (hunb : ∀ m : ℕ, ∃ B : ℕ, m ≤ f (B + 1)) (k m : ℕ) :
    f (k + 1) < m ↔ k < lambekUnboundedDual f hunb m := by
  set B := Nat.find (hunb m)
  have hB : m ≤ f (B + 1) := Nat.find_spec (hunb m)
  set S := (Finset.range B).filter fun j => f (j + 1) < m
  have hS_eq : S = Finset.range (lambekUnboundedDual f hunb m) := by
    refine finset_eq_range_card_of_downward fun a b hab hb => ?_
    simp only [S, Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨lt_trans hab hb.1, lt_of_le_of_lt (hmono (Nat.succ_le_succ (le_of_lt hab))) hb.2⟩
  constructor
  · intro hlt
    have hkB : k < B := by
      by_contra hge
      have := hmono (show B + 1 ≤ k + 1 by omega)
      omega
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkB, hlt⟩
    rwa [hS_eq, Finset.mem_range] at hkS
  · intro hlt
    have hkS : k ∈ S := by
      rw [hS_eq, Finset.mem_range]
      exact hlt
    exact (Finset.mem_filter.mp hkS).2

private lemma lambekCount_add_eq {f g : ℕ → ℕ} (hf : Monotone f) (hg : Monotone g)
    (hgal : ∀ n m : ℕ, 1 ≤ n → (f n < m ↔ n ≤ g m)) (N : ℕ) :
    ((Finset.Icc 1 N).filter fun n => f n + n ≤ N).card +
      ((Finset.Icc 1 N).filter fun m => g m + m ≤ N).card = N := by
  set AN := (Finset.Icc 1 N).filter fun n => f n + n ≤ N
  set BN := (Finset.Icc 1 N).filter fun m => g m + m ≤ N
  have hAN_eq : AN = Finset.Icc 1 AN.card := filter_add_self_eq_Icc hf N
  have hBN_eq : BN = Finset.Icc 1 BN.card := filter_add_self_eq_Icc hg N
  have hleN : ∀ h : ℕ → ℕ, ((Finset.Icc 1 N).filter fun x => h x + x ≤ N).card ≤ N := fun h => by
    have := Finset.card_le_card (Finset.filter_subset (fun x => h x + x ≤ N) (Finset.Icc 1 N))
    rw [Nat.card_Icc] at this
    omega
  have haN : AN.card ≤ N := hleN f
  have hbN : BN.card ≤ N := hleN g
  have hle : AN.card + BN.card ≤ N := by
    by_contra hgt
    have hfa := (Finset.mem_filter.mp (hAN_eq ▸ Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).2
    have hfb := (Finset.mem_filter.mp (hBN_eq ▸ Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).2
    have := (hgal AN.card BN.card (by omega)).mp (by omega)
    omega
  have hge : N ≤ AN.card + BN.card := by
    by_contra hlt
    have hfa : ¬ (f (AN.card + 1) + (AN.card + 1) ≤ N) := fun h => by
      have hm : AN.card + 1 ∈ Finset.Icc 1 AN.card :=
        hAN_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h⟩
      simp only [Finset.mem_Icc] at hm
      omega
    have hfb : ¬ (g (BN.card + 1) + (BN.card + 1) ≤ N) := fun h => by
      have hm : BN.card + 1 ∈ Finset.Icc 1 BN.card :=
        hBN_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h⟩
      simp only [Finset.mem_Icc] at hm
      omega
    have := (hgal (AN.card + 1) (BN.card + 1) (by omega)).mpr (by omega)
    omega
  omega

/-- **J. Lambek & L. Moser's Full Galois-Duality, Involution, & Partition Theorem (1954, All
Monotone Unbounded Sequences):** for EVERY monotone unbounded `f : ℕ → ℕ`, setting
`f* := lambekUnboundedDual f hunb`, `f*` is monotone and unbounded, obeys `f n < m ↔ n ≤ f* m`,
is an exact involution `(f*)* n = f n` for `n ≥ 1`, reduces to `lambekDual f m` whenever
`∀ k, k ≤ f (k + 1)`, satisfies the exact counting law `#{n ≤ N | f n + n ≤ N} +
#{m ≤ N | f* m + m ≤ N} = N`, and partitions `ℕ_{≥ 1}` disjointly into `{f n + n}` and
`{f* m + m}`. -/
theorem lambek_moser_unbounded_involution_and_partition {f : ℕ → ℕ} (hmono : Monotone f)
    (hunb : ∀ m : ℕ, ∃ B : ℕ, m ≤ f (B + 1)) :
    let fStar := lambekUnboundedDual f hunb
    Monotone fStar ∧
      (∀ n : ℕ, ∃ B : ℕ, n ≤ fStar (B + 1)) ∧
      (∀ n m : ℕ, 1 ≤ n → (f n < m ↔ n ≤ fStar m)) ∧
      (∀ (hunb' : ∀ n : ℕ, ∃ B : ℕ, n ≤ fStar (B + 1)) (n : ℕ),
        1 ≤ n → lambekUnboundedDual fStar hunb' n = f n) ∧
      ((∀ k : ℕ, k ≤ f (k + 1)) → ∀ m : ℕ, fStar m = lambekDual f m) ∧
      (∀ N : ℕ,
        ((Finset.Icc 1 N).filter fun n => f n + n ≤ N).card +
          ((Finset.Icc 1 N).filter fun m => fStar m + m ≤ N).card = N) ∧
      IsComplementaryPosNatPartition (fun n => f n + n) (fun m => fStar m + m) := by
  dsimp only
  set fStar := lambekUnboundedDual f hunb
  have hlt_iff : ∀ k m : ℕ, f (k + 1) < m ↔ k < fStar m := lambekUnboundedDual_lt_iff hmono hunb
  have hgal : ∀ n m : ℕ, 1 ≤ n → (f n < m ↔ n ≤ fStar m) := fun n m hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hlt_iff k m]
    omega
  have hfStar_mono : Monotone fStar := fun m₁ m₂ hm => by
    by_contra hlt
    exact lt_irrefl (fStar m₂)
      ((hlt_iff (fStar m₂) m₂).mp (lt_of_lt_of_le ((hlt_iff (fStar m₂) m₁).mpr (by omega)) hm))
  have hfStar_unb : ∀ n : ℕ, ∃ B : ℕ, n ≤ fStar (B + 1) := fun n => by
    cases n with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k => exact ⟨f (k + 1), (hgal (k + 1) (f (k + 1) + 1) (by omega)).mp (Nat.lt_succ_self _)⟩
  have hinv : ∀ (hunb' : ∀ n : ℕ, ∃ B : ℕ, n ≤ fStar (B + 1)) (n : ℕ),
      1 ≤ n → lambekUnboundedDual fStar hunb' n = f n := fun hunb' n hn =>
    eq_of_forall_lt_iff fun k => by
      rw [← lambekUnboundedDual_lt_iff hfStar_mono hunb' k n]
      have := hgal n (k + 1) hn
      omega
  have hdual_eq : (∀ k : ℕ, k ≤ f (k + 1)) → ∀ m : ℕ, fStar m = lambekDual f m := fun hgrow m => by
    have hS : (Finset.range m).filter (fun k => f (k + 1) < m) = Finset.range (fStar m) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, ← hlt_iff]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_le_of_lt (hgrow k) h, h⟩⟩
    rw [lambekDual, hS, Finset.card_range]
  have hcount := lambekCount_add_eq hmono hfStar_mono hgal
  refine ⟨hfStar_mono, hfStar_unb, hgal, hinv, hdual_eq, hcount,
    fun _ hn => by dsimp only; omega, fun _ hm => by dsimp only; omega,
    fun _ _ _ hlt => by dsimp only; have := hmono (le_of_lt hlt); omega,
    fun _ _ _ hlt => by dsimp only; have := hfStar_mono (le_of_lt hlt); omega,
    fun n m hn _ heq => by
      dsimp only at heq
      have := hgal n m hn
      omega,
    fun N hN => ?_⟩
  let cnt (g : ℕ → ℕ) (k : ℕ) := ((Finset.Icc 1 k).filter fun x => g x + x ≤ k).card
  have hsub : ∀ g : ℕ → ℕ, cnt g (N - 1) ≤ cnt g N := fun g =>
    Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨⟨hx.1.1, by omega⟩, by omega⟩
  have hA := hsub f
  have hB := hsub fStar
  have hcN : cnt f N + cnt fStar N = N := hcount N
  have hcN' : cnt f (N - 1) + cnt fStar (N - 1) = N - 1 := hcount (N - 1)
  rcases (by omega : cnt f (N - 1) < cnt f N ∨ cnt fStar (N - 1) < cnt fStar N) with hAj | hBj
  · exact Or.inl (existsUnique_of_count_lt hmono hAj)
  · exact Or.inr (existsUnique_of_count_lt hfStar_mono hBj)

/-- **J. Lambek & L. Moser's Complementary Sequence Theorem (1954, Range-`m` Form):** for every
monotone `f : ℕ → ℕ` satisfying `∀ k, k ≤ f (k + 1)`, the sequences `n ↦ f n + n` and
`m ↦ lambekDual f m + m` form an exact strictly increasing disjoint partition of `ℕ_{≥ 1}`. -/
theorem lambek_moser_partition {f : ℕ → ℕ} (hmono : Monotone f)
    (hgrow : ∀ k : ℕ, k ≤ f (k + 1)) :
    (∀ n m : ℕ, 1 ≤ n → (f n < m ↔ n ≤ lambekDual f m)) ∧
      IsComplementaryPosNatPartition (fun n => f n + n) (fun m => lambekDual f m + m) := by
  have hunb : ∀ m : ℕ, ∃ B : ℕ, m ≤ f (B + 1) := fun m => ⟨m, hgrow m⟩
  rcases lambek_moser_unbounded_involution_and_partition hmono hunb with
    ⟨_, _, hgal, _, hdual, _, hpart⟩
  have heq : ∀ m : ℕ, lambekUnboundedDual f hunb m = lambekDual f m := hdual hgrow
  exact ⟨fun n m hn => by rw [← heq m]; exact hgal n m hn,
    isComplementaryPosNatPartition_congr (fun _ _ => rfl) (fun m _ => by rw [heq m]) hpart⟩

/-- Computable lower quadratic Beatty–Rayleigh sequence `⌊n √D⌋ := Nat.sqrt (D * n ^ 2)`. -/
@[expose] def beattySqrtA (D n : ℕ) : ℕ :=
  Nat.sqrt (D * n ^ 2)

/-- Computable conjugate quadratic Beatty–Rayleigh sequence
`⌊m (D + √D) / (D - 1)⌋ := (D * m + Nat.sqrt (D * m ^ 2)) / (D - 1)` (corresponding to
`1 / √D + (D - 1) / (D + √D) = 1`, zero `Real`!). -/
@[expose] def beattySqrtB (D m : ℕ) : ℕ :=
  (D * m + Nat.sqrt (D * m ^ 2)) / (D - 1)

private lemma not_isSquare_mul_sq {D n : ℕ} (hnsq : ¬ IsSquare D) (hn : 1 ≤ n) :
    ¬ IsSquare (D * n ^ 2) := by
  rintro ⟨s, hs⟩
  have hsq : D * n ^ 2 = s ^ 2 := by rw [hs, sq]
  have hdvd : n ∣ s := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨D, by rw [← hsq, mul_comm]⟩
  rcases hdvd with ⟨k, rfl⟩
  have h1 : D * n ^ 2 = k * k * n ^ 2 := by
    rw [hsq]
    ring
  exact hnsq ⟨k, Nat.eq_of_mul_eq_mul_right (by positivity : 0 < n ^ 2) h1⟩

private lemma sqrt_mul_sq_bounds {D n : ℕ} (hnsq : ¬ IsSquare D) (hn : 1 ≤ n) :
    (Nat.sqrt (D * n ^ 2)) ^ 2 < D * n ^ 2 ∧ D * n ^ 2 < (Nat.sqrt (D * n ^ 2) + 1) ^ 2 := by
  have hle : (Nat.sqrt (D * n ^ 2)) ^ 2 ≤ D * n ^ 2 :=
    (sq (Nat.sqrt (D * n ^ 2))).symm ▸ Nat.sqrt_le (D * n ^ 2)
  have hne : (Nat.sqrt (D * n ^ 2)) ^ 2 ≠ D * n ^ 2 := fun heq =>
    not_isSquare_mul_sq hnsq hn ⟨Nat.sqrt (D * n ^ 2), by rw [← sq, heq]⟩
  exact ⟨lt_of_le_of_ne hle hne,
    (sq (Nat.sqrt (D * n ^ 2) + 1)).symm ▸ Nat.lt_succ_sqrt (D * n ^ 2)⟩

private lemma le_sqrt_mul_sq_int_iff {D n t : ℕ} (hnsq : ¬ IsSquare D) (hn : 1 ≤ n) :
    t ≤ Nat.sqrt (D * n ^ 2) ↔ (t : ℤ) ^ 2 < (D : ℤ) * (n : ℤ) ^ 2 := by
  rw [Nat.le_sqrt']
  have hne : t ^ 2 ≠ D * n ^ 2 := fun h => not_isSquare_mul_sq hnsq hn ⟨t, by rw [← sq, h]⟩
  have hnat : t ^ 2 ≤ D * n ^ 2 ↔ t ^ 2 < D * n ^ 2 := ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩
  rw [hnat]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

/-- Unified integer-quadratic characterization of `(a * k + ⌊k √D⌋) / b < n`. -/
private lemma div_add_sqrt_lt_iff {D a b k n : ℕ} (hb : 0 < b) :
    (a * k + Nat.sqrt (D * k ^ 2)) / b < n ↔
      (a : ℤ) * (k : ℤ) < (b : ℤ) * (n : ℤ) ∧
        (D : ℤ) * (k : ℤ) ^ 2 < ((b : ℤ) * (n : ℤ) - (a : ℤ) * (k : ℤ)) ^ 2 := by
  rw [Nat.div_lt_iff_lt_mul hb]
  have hsub : ∀ hak : a * k < n * b,
      ((n * b - a * k : ℕ) : ℤ) = (b : ℤ) * (n : ℤ) - (a : ℤ) * (k : ℤ) := fun hak => by
    rw [Nat.cast_sub (le_of_lt hak)]
    push_cast
    ring
  constructor
  · intro hlt
    have hak : a * k < n * b := by omega
    have hsq : ((D * k ^ 2 : ℕ) : ℤ) < (((n * b - a * k) ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast Nat.sqrt_lt'.mp (by omega : Nat.sqrt (D * k ^ 2) < n * b - a * k)
    rw [Nat.cast_pow, hsub hak] at hsq
    exact ⟨by exact_mod_cast (by linarith : a * k < b * n),
      by simpa only [Nat.cast_mul, Nat.cast_pow] using hsq⟩
  · rintro ⟨hak_z, hsq_z⟩
    have hak : a * k < n * b := by
      exact_mod_cast (by linarith : (a : ℤ) * (k : ℤ) < (n : ℤ) * (b : ℤ))
    have hsq : D * k ^ 2 < (n * b - a * k) ^ 2 := by
      have hz : ((D * k ^ 2 : ℕ) : ℤ) < (((n * b - a * k) ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_pow, hsub hak]
        simpa only [Nat.cast_mul, Nat.cast_pow] using hsq_z
      exact_mod_cast hz
    have := Nat.sqrt_lt'.mpr hsq
    omega

private lemma monotone_div_add_sqrt (D b : ℕ) :
    Monotone (fun m => (m + Nat.sqrt (D * m ^ 2)) / b) := fun _ _ hac =>
  Nat.div_le_div_right <| add_le_add hac <|
    Nat.sqrt_le_sqrt (Nat.mul_le_mul_left D (Nat.pow_le_pow_left hac 2))

private lemma beatty_dual_formula {D : ℕ} (hD : 2 ≤ D) (hnsq : ¬ IsSquare D) :
    let g : ℕ → ℕ := fun m => (m + Nat.sqrt (D * m ^ 2)) / (D - 1)
    Monotone g ∧
      (∃ hunb : ∀ m : ℕ, ∃ B : ℕ, m ≤ g (B + 1),
        ∀ n : ℕ, 1 ≤ n → lambekUnboundedDual g hunb n + n = beattySqrtA D n) ∧
      ∀ m : ℕ, g m + m = beattySqrtB D m := by
  dsimp only
  set g : ℕ → ℕ := fun m => (m + Nat.sqrt (D * m ^ 2)) / (D - 1)
  have hmono : Monotone g := monotone_div_add_sqrt D (D - 1)
  have hunb : ∀ m : ℕ, ∃ B : ℕ, m ≤ g (B + 1) := fun m => by
    refine ⟨(D - 1) * m, ?_⟩
    dsimp only [g]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < D - 1)]
    have := mul_comm m (D - 1)
    omega
  have hB_eq : ∀ m : ℕ, g m + m = beattySqrtB D m := fun m => by
    dsimp only [g, beattySqrtB]
    rw [← Nat.add_mul_div_right _ _ (by omega : 0 < D - 1)]
    congr 1
    have hmul : m + m * (D - 1) = D * m := by
      have : (D - 1) + 1 = D := by omega
      calc m + m * (D - 1) = m * ((D - 1) + 1) := by ring
        _ = m * D := by rw [this]
        _ = D * m := mul_comm m D
    omega
  have hgal_char : ∀ k n : ℕ, 1 ≤ n → (g k < n ↔ k + n ≤ Nat.sqrt (D * n ^ 2)) := by
    intro k n hn
    have hdiv := div_add_sqrt_lt_iff (D := D) (a := 1) (b := D - 1) (k := k) (n := n) (by omega)
    simp only [one_mul, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ D)] at hdiv
    rw [show g k = (k + Nat.sqrt (D * k ^ 2)) / (D - 1) from rfl, hdiv,
      le_sqrt_mul_sq_int_iff hnsq hn]
    have hid : (((D : ℤ) - 1) * (n : ℤ) - (k : ℤ)) ^ 2 - (D : ℤ) * (k : ℤ) ^ 2 =
        ((D : ℤ) - 1) * ((D : ℤ) * (n : ℤ) ^ 2 - ((k : ℤ) + (n : ℤ)) ^ 2) := by ring
    have hD1 : (0 : ℤ) < (D : ℤ) - 1 := by omega
    have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    push_cast
    refine ⟨fun ⟨_, hsq⟩ => by nlinarith, fun hkn => ⟨?_, by nlinarith⟩⟩
    by_contra hge
    have : (D : ℤ) * (n : ℤ) ≤ (k : ℤ) + (n : ℤ) := by linarith
    have : ((D : ℤ) * (n : ℤ)) ^ 2 ≤ ((k : ℤ) + (n : ℤ)) ^ 2 := by nlinarith
    nlinarith
  refine ⟨hmono, ⟨hunb, fun n hn => ?_⟩, hB_eq⟩
  have hn_le_rt : n ≤ Nat.sqrt (D * n ^ 2) := Nat.le_sqrt.mpr (by nlinarith)
  have hstar_eq : lambekUnboundedDual g hunb n = Nat.sqrt (D * n ^ 2) - n :=
    eq_of_forall_lt_iff fun k => by
      rw [← lambekUnboundedDual_lt_iff hmono hunb k n, hgal_char (k + 1) n hn]
      omega
  rw [hstar_eq, beattySqrtA]
  omega

/-- **Zero-`Real` Quadratic Beatty–Rayleigh Theorem (Lord Rayleigh 1894 / S. Beatty 1926, All
Non-Square `D ≥ 2`):** for EVERY integer `D ≥ 2` that is not a perfect square, `beattySqrtA D`
and `beattySqrtB D` form an exact strictly increasing disjoint partition of `ℕ_{≥ 1}`. -/
theorem beatty_rayleigh_nonsquare_partition {D : ℕ} (hD : 2 ≤ D) (hnsq : ¬ IsSquare D) :
    IsComplementaryPosNatPartition (beattySqrtA D) (beattySqrtB D) := by
  rcases beatty_dual_formula hD hnsq with ⟨hmono, ⟨hunb, hA⟩, hB⟩
  rcases lambek_moser_unbounded_involution_and_partition hmono hunb with
    ⟨_, _, _, _, _, _, hpart⟩
  exact isComplementaryPosNatPartition_symm
    (isComplementaryPosNatPartition_congr (fun m _ => hB m) hA hpart)

private lemma not_isSquare_of_between {D k : ℕ} (h1 : k ^ 2 < D) (h2 : D < (k + 1) ^ 2) :
    ¬ IsSquare D := by
  rintro ⟨m, rfl⟩
  have : m ≤ k ∨ k + 1 ≤ m := by omega
  rcases this with h | h <;> nlinarith

/-- **Classical `(√2, 2 + √2)` and `(√3, (3 + √3) / 2)` Beatty–Rayleigh Partitions (Zero-`Real`):**
both `(n ↦ Nat.sqrt (2 * n ^ 2), m ↦ 2 * m + Nat.sqrt (2 * m ^ 2))` and
`(n ↦ Nat.sqrt (3 * n ^ 2), m ↦ (3 * m + Nat.sqrt (3 * m ^ 2)) / 2)` partition `ℕ_{≥ 1}`
disjointly and satisfy exact range-`n` Lambek–Moser duality. -/
theorem beatty_rayleigh_sqrt2_and_sqrt3 (n : ℕ) (hn : 1 ≤ n) :
    lambekDual (fun m => m + Nat.sqrt (2 * m ^ 2)) n + n = Nat.sqrt (2 * n ^ 2) ∧
      lambekDual (fun m => (m + Nat.sqrt (3 * m ^ 2)) / 2) n + n = Nat.sqrt (3 * n ^ 2) ∧
      IsComplementaryPosNatPartition
        (fun k => Nat.sqrt (2 * k ^ 2)) (fun m => 2 * m + Nat.sqrt (2 * m ^ 2)) ∧
      IsComplementaryPosNatPartition
        (fun k => Nat.sqrt (3 * k ^ 2)) (fun m => (3 * m + Nat.sqrt (3 * m ^ 2)) / 2) := by
  have hnsq2 : ¬ IsSquare (2 : ℕ) := not_isSquare_of_between (k := 1) (by decide) (by decide)
  have hnsq3 : ¬ IsSquare (3 : ℕ) := not_isSquare_of_between (k := 1) (by decide) (by decide)
  rcases beatty_dual_formula (by decide : 2 ≤ 2) hnsq2 with ⟨hmono2, ⟨hunb2, hA2⟩, _⟩
  rcases beatty_dual_formula (by decide : 2 ≤ 3) hnsq3 with ⟨hmono3, ⟨hunb3, hA3⟩, _⟩
  have hg2_eq : (fun m => (m + Nat.sqrt (2 * m ^ 2)) / (2 - 1)) =
      (fun m => m + Nat.sqrt (2 * m ^ 2)) :=
    funext fun m => by simp only [Nat.reduceSub, Nat.div_one]
  have hgrow2 : ∀ k : ℕ, k ≤ ((k + 1) + Nat.sqrt (2 * (k + 1) ^ 2)) / (2 - 1) := fun k => by
    simp only [Nat.reduceSub, Nat.div_one]
    omega
  have hgrow3 : ∀ k : ℕ, k ≤ ((k + 1) + Nat.sqrt (3 * (k + 1) ^ 2)) / (3 - 1) := fun k => by
    have hrt : k + 1 ≤ Nat.sqrt (3 * (k + 1) ^ 2) := Nat.le_sqrt.mpr (by nlinarith)
    simp only [Nat.reduceSub]
    omega
  have hd2 := (lambek_moser_unbounded_involution_and_partition hmono2 hunb2).2.2.2.2.1 hgrow2 n
  have hd3 := (lambek_moser_unbounded_involution_and_partition hmono3 hunb3).2.2.2.2.1 hgrow3 n
  refine ⟨?_, ?_,
    isComplementaryPosNatPartition_congr (fun _ _ => rfl)
      (fun m _ => by simp only [beattySqrtB, Nat.reduceSub, Nat.div_one])
      (beatty_rayleigh_nonsquare_partition (by decide : 2 ≤ 2) hnsq2),
    isComplementaryPosNatPartition_congr (fun _ _ => rfl)
      (fun m _ => by simp only [beattySqrtB, Nat.reduceSub])
      (beatty_rayleigh_nonsquare_partition (by decide : 2 ≤ 3) hnsq3)⟩
  · have h1 := hA2 n hn
    rwa [hd2, hg2_eq] at h1
  · have h1 := hA3 n hn
    rwa [hd3] at h1

/-- W. A. Wythoff's (1907) lower golden sequence `a_n = ⌊n φ⌋ := (n + Nat.sqrt (5 * n ^ 2)) / 2`. -/
@[expose] def wythoffGoldA (n : ℕ) : ℕ :=
  (n + Nat.sqrt (5 * n ^ 2)) / 2

/-- W. A. Wythoff's (1907) upper golden sequence `b_n = ⌊n φ²⌋ := wythoffGoldA n + n`. -/
@[expose] def wythoffGoldB (n : ℕ) : ℕ :=
  wythoffGoldA n + n

private lemma wythoff_self_dual_and_partition :
    (∀ m : ℕ, 1 ≤ m → lambekDual wythoffGoldA m + m = wythoffGoldA m) ∧
      IsComplementaryPosNatPartition wythoffGoldA wythoffGoldB := by
  have hnsq5 : ¬ IsSquare (5 : ℕ) := not_isSquare_of_between (k := 2) (by decide) (by decide)
  have hrt_ge : ∀ m : ℕ, 2 * m ≤ Nat.sqrt (5 * m ^ 2) := fun m => Nat.le_sqrt.mpr (by nlinarith)
  have hlm := lambek_moser_partition (f := wythoffGoldA) (monotone_div_add_sqrt 5 2) fun k => by
    have := hrt_ge (k + 1)
    dsimp only [wythoffGoldA]
    omega
  have hdual_all : ∀ m : ℕ, 1 ≤ m → lambekDual wythoffGoldA m + m = wythoffGoldA m := by
    intro m hm
    have hle_m : m ≤ wythoffGoldA m := by
      have := hrt_ge m
      dsimp only [wythoffGoldA]
      omega
    have hdual_eq : lambekDual wythoffGoldA m = wythoffGoldA m - m :=
      eq_of_forall_lt_iff fun k => by
      have h1 := hlm.1 (k + 1) m (by omega)
      have hdiv := div_add_sqrt_lt_iff (D := 5) (a := 1) (b := 2) (k := k + 1) (n := m) (by decide)
      simp only [one_mul, Nat.cast_one] at hdiv
      have h2km : k + 1 ≤ wythoffGoldA m - m ↔ 2 * (k + 1) + m ≤ Nat.sqrt (5 * m ^ 2) := by
        dsimp only [wythoffGoldA]
        omega
      have hchar : wythoffGoldA (k + 1) < m ↔ k + 1 ≤ wythoffGoldA m - m := by
        rw [show wythoffGoldA (k + 1) = (k + 1 + Nat.sqrt (5 * (k + 1) ^ 2)) / 2 from rfl,
          hdiv, h2km, le_sqrt_mul_sq_int_iff hnsq5 hm]
        have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
        push_cast
        refine ⟨fun ⟨_, hsq⟩ => by nlinarith, fun hsq => ⟨?_, by nlinarith⟩⟩
        by_contra hge
        have : 5 * (m : ℤ) ≤ 2 * ((k : ℤ) + 1) + (m : ℤ) := by linarith
        nlinarith
      omega
    omega
  exact ⟨hdual_all, isComplementaryPosNatPartition_symm
    (isComplementaryPosNatPartition_congr (fun _ _ => rfl) hdual_all hlm.2)⟩

/-- **W. A. Wythoff's Golden-Ratio Partition, Exact `⌊n φ⌋` Certificate, Self-Duality, & `mex`
Theorem (1907, Zero-`Real`):** `wythoffGoldA` and `wythoffGoldB` obey the exact algebraic floor
inequalities `(2 a_n - n)^2 < 5 n^2 < (2 a_n + 2 - n)^2`, `b_n = (3 n + Nat.sqrt (5 n^2)) / 2`,
and self-dual identity `lambekDual wythoffGoldA n + n = wythoffGoldA n`, partition `ℕ_{≥ 1}`
disjointly, and satisfy Wythoff's recursive rule that `a_n` is the minimum positive integer
excluded from `{a_i, b_i | 1 ≤ i < n}`. -/
theorem wythoff_golden_pair_partition_and_mex {n : ℕ} (hn : 1 ≤ n) :
    n ≤ 2 * wythoffGoldA n ∧
      (2 * wythoffGoldA n - n) ^ 2 < 5 * n ^ 2 ∧
      5 * n ^ 2 < (2 * wythoffGoldA n + 2 - n) ^ 2 ∧
      wythoffGoldB n = (3 * n + Nat.sqrt (5 * n ^ 2)) / 2 ∧
      lambekDual wythoffGoldA n + n = wythoffGoldA n ∧
      IsComplementaryPosNatPartition wythoffGoldA wythoffGoldB ∧
      (∀ i : ℕ, 1 ≤ i → i < n →
        wythoffGoldA i ≠ wythoffGoldA n ∧ wythoffGoldB i ≠ wythoffGoldA n) ∧
      ∀ k : ℕ, 1 ≤ k → k < wythoffGoldA n →
        ∃ i : ℕ, 1 ≤ i ∧ i < n ∧ (wythoffGoldA i = k ∨ wythoffGoldB i = k) := by
  have hnsq5 : ¬ IsSquare (5 : ℕ) := not_isSquare_of_between (k := 2) (by decide) (by decide)
  rcases wythoff_self_dual_and_partition with ⟨hdual_all, ⟨hA1, hB1, hA_inc, hB_inc, hdisj, hcov⟩⟩
  rcases sqrt_mul_sq_bounds hnsq5 hn with ⟨hlo, hhi⟩
  have hrt_n : 2 * n ≤ Nat.sqrt (5 * n ^ 2) := Nat.le_sqrt.mpr (by nlinarith)
  have h2a : 2 * wythoffGoldA n ≤ n + Nat.sqrt (5 * n ^ 2) ∧
      n + Nat.sqrt (5 * n ^ 2) ≤ 2 * wythoffGoldA n + 1 := by
    dsimp only [wythoffGoldA]
    omega
  have hB_eq : wythoffGoldB n = (3 * n + Nat.sqrt (5 * n ^ 2)) / 2 := by
    dsimp only [wythoffGoldB, wythoffGoldA]
    rw [← Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
    congr 1
    omega
  refine ⟨by omega,
    lt_of_le_of_lt
      (Nat.pow_le_pow_left (by omega : 2 * wythoffGoldA n - n ≤ Nat.sqrt (5 * n ^ 2)) 2) hlo,
    lt_of_lt_of_le hhi
      (Nat.pow_le_pow_left (by omega : Nat.sqrt (5 * n ^ 2) + 1 ≤ 2 * wythoffGoldA n + 2 - n) 2),
    hB_eq, hdual_all n hn, ⟨hA1, hB1, hA_inc, hB_inc, hdisj, hcov⟩,
    fun i hi hin => ⟨ne_of_lt (hA_inc i n hi hin), fun heq => hdisj n i hn hi heq.symm⟩,
    fun k hk hlt => ?_⟩
  have hlt_n : ∀ i : ℕ, wythoffGoldA i < wythoffGoldA n → i < n := fun i hAi => by
    by_contra hge
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hni
    · omega
    · have := hA_inc n i hn hni
      omega
  rcases hcov k hk with ⟨i, ⟨hi, hAi⟩, _⟩ | ⟨i, ⟨hi, hBi⟩, _⟩
  · exact ⟨i, hi, hlt_n i (by omega), Or.inl hAi⟩
  · exact ⟨i, hi, hlt_n i (by dsimp only [wythoffGoldB] at hBi; omega), Or.inr hBi⟩

end Cslib.NumberTheory.FareySternBrocotAndCalkinWilf
