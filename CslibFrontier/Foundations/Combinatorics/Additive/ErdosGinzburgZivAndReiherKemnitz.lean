/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Data.Fin.CardFilter
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.ZMod.Units

/-!
# Erdős–Ginzburg–Ziv, Inverse EGZ / Davenport, Reiher–Kemnitz, and Olson's Theorems

Self-contained, strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) formalization of classical exact zero-sum theorems in finite abelian
groups:

1. **Erdős–Ginzburg–Ziv and Complete Inverse EGZ / Cyclic Davenport Theorems:**
   - `erdos_ginzburg_ziv` and `exists_no_card_zero_sum_zmod`: exact `2 * n - 1` vs `2 * n - 2`
     threshold for length-`n` zero-sums in `ZMod n` (P. Erdős, A. Ginzburg, and A. Ziv, 1961),
     reusing `Mathlib/Combinatorics/Additive/ErdosGinzburgZiv.lean` directly.
   - `erdos_ginzburg_ziv_inverse_iff`: complete characterization for all `n ≥ 2` (both prime and
     composite) of length-`(2 * n - 2)` sequences avoiding length-`n` zero-sums as `n - 1` copies
     of `a` and `n - 1` copies of `b` with `IsUnit (b - a)` (after B. Peterson and T. Yuster,
     1984; A. Bialostocki and P. Dierker, 1992), proved via `ZMod.cauchy_davenport` from
     `Mathlib/Combinatorics/Additive/CauchyDavenport.lean` and multiplicative swap rigidity.
   - `inverse_davenport_zmod_iff`: complete characterization for all `n ≥ 2` of zero-sum-free
     length-`(n - 1)` sequences in `ZMod n` as constant unit sequences.
2. **Reiher's Resolution of Kemnitz's Conjecture, Asymmetric Rank-2 EGZ, and Short Zero-Sums:**
   - `reiher_chevalley_congruence_zero` and `reiher_chevalley_congruence_pred`: C. Reiher's
     (*The Ramanujan Journal*, 2007) Chevalley–Warning congruences modulo odd primes `p`.
   - `reiher_kemnitz` and `exists_no_kemnitz_zero_sum`: exact resolution `s(ZMod n × ZMod n) =
     4 * n - 3` (unit-sharp vs `4 * n - 4`) of A. Kemnitz's (1983) conjecture for all `n ≥ 1`.
   - `reiher_kemnitz_asymmetric` and `exists_no_asymmetric_kemnitz_zero_sum`: exact asymmetric
     rank-2 EGZ constant `2 * m + 2 * n - 3` whenever `1 ≤ m, 1 ≤ n` and `m ∣ n`, paired with the
     `2 * m + 2 * n - 4` lower bound for all `1 ≤ m` and `2 ≤ n`.
   - `short_zero_sum_zmod_prod` and `exists_no_short_zero_sum_zmod_prod`: exact short zero-sum
     constant `η(ZMod n × ZMod n) = 3 * n - 2` (unit-sharp vs `3 * n - 3`, cf. W. D. Gao, 1996).
3. **Olson's Exact `p`-Group and Rank-2 Davenport Constants:**
   - `olson_pGroup_zero_sum_alt_congruence`, `olson_pGroup_davenport_exists`,
     `olson_pGroup_davenport_sharp`, and `isExactDavenportConst_pGroup`: J. E. Olson's (1969)
     alternating congruence and exact Davenport constant `1 + ∑ i, (p ^ e i - 1)` for every finite
     abelian `p`-group `∀ i : Fin r, ZMod (p ^ e i)`.
   - `olson_rankTwo_davenport_exists`, `olson_rankTwo_davenport_sharp`, and
     `isExactDavenportConst_zmod_prod`: J. E. Olson's (1969; independently D. Kruyswijk and
     P. van Emde Boas, 1969) exact Davenport constant `m + n - 1` for `ZMod m × ZMod n` whenever
     `1 ≤ m, 1 ≤ n` and `m ∣ n`.

## Cross-references and scope

This module complements cyclic Davenport bounds (`D(ZMod m) = m`), Meshulam's
character-theoretic `Real.log` bound, and quadratic dual / Witt results for `ZMod 3 × ZMod 3`,
(`D_T(𝔽₃²) ≤ 3 * T + 2` for `ZMod 3 × ZMod 3` only), with zero overlapping declarations and zero
real or complex analysis dependencies. Primary-source journal locators for classical citations
were not verified online.

**REFEREE WATCH:** This module is an AI-agent assisted formalization (not human peer review);
independent human mathematician referee review is required before any external citation.

## Main definitions

* `Cslib.Combinatorics.Additive.zeroSumSubsetsOfCard`: `Finset` of `k`-element zero-sum index
  subsets of a finite sequence.
* `Cslib.Combinatorics.Additive.IsExactDavenportConst`: exact Davenport constant specification
  `D(G) = D`.

## Main results

* `Cslib.Combinatorics.Additive.erdos_ginzburg_ziv`,
  `Cslib.Combinatorics.Additive.erdos_ginzburg_ziv_inverse_iff`,
  `Cslib.Combinatorics.Additive.inverse_davenport_zmod_iff`: EGZ and complete inverse EGZ / cyclic
  Davenport classifications.
* `Cslib.Combinatorics.Additive.reiher_chevalley_congruence_zero`,
  `Cslib.Combinatorics.Additive.reiher_chevalley_congruence_pred`,
  `Cslib.Combinatorics.Additive.reiher_kemnitz`,
  `Cslib.Combinatorics.Additive.reiher_kemnitz_asymmetric`,
  `Cslib.Combinatorics.Additive.short_zero_sum_zmod_prod`: Reiher's resolution of Kemnitz's
  conjecture (`4 * n - 3`), asymmetric rank-2 EGZ (`2 * m + 2 * n - 3`), and short zero-sum
  (`3 * n - 2`) theorems with unit-exact lower bounds.
* `Cslib.Combinatorics.Additive.olson_pGroup_zero_sum_alt_congruence`,
  `Cslib.Combinatorics.Additive.isExactDavenportConst_pGroup`,
  `Cslib.Combinatorics.Additive.isExactDavenportConst_zmod_prod`: Olson's exact `p`-group and
  all-rank-2 Davenport constants.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.Additive

open Finset
open scoped BigOperators Pointwise

universe u

/-! ### Shared private combinatorics and modular-arithmetic helpers -/

private theorem notMem_of_disjoint_nonempty {α : Type*} {I₀ : Finset α}
    {𝒜 : Finset (Finset α)} (hne : I₀.Nonempty) (hdisj : ∀ I ∈ 𝒜, _root_.Disjoint I₀ I) :
    I₀ ∉ 𝒜 := fun hmem => by
  obtain ⟨x, hx⟩ := hne
  exact Finset.disjoint_left.mp (hdisj I₀ hmem) hx hx

private theorem pairwise_disjoint_insert {α : Type*} [DecidableEq α] {I₀ : Finset α}
    {𝒜 : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Pairwise _root_.Disjoint)
    (hdisj : ∀ I ∈ 𝒜, _root_.Disjoint I₀ I) :
    ((insert I₀ 𝒜 : Finset (Finset α)) : Set (Finset α)).Pairwise _root_.Disjoint := by
  rw [coe_insert, Set.pairwise_insert_of_symm]
  exact ⟨h𝒜, fun I hI _ => hdisj I hI⟩

/-- Generic greedy extraction of `k` pairwise disjoint nonempty blocks from `S`. -/
private theorem extract_disjoint_blocks {α : Type*}
    (P : Finset α → Prop) (stepSize : ℕ)
    (hnonempty : ∀ I, P I → I.Nonempty)
    (hcard_le : ∀ I, P I → #I ≤ stepSize)
    (S : Finset α) (k : ℕ) (thresh : ℕ)
    (hstep : ∀ R ⊆ S, thresh ≤ #R → ∃ I ⊆ R, P I)
    (hS : ∀ j < k, thresh + j * stepSize ≤ #S) :
    ∃ 𝒜 : Finset (Finset α), #𝒜 = k ∧
      (𝒜 : Set (Finset α)).Pairwise _root_.Disjoint ∧
      ∀ I ∈ 𝒜, I ⊆ S ∧ P I := by
  classical
  induction k with
  | zero => exact ⟨∅, card_empty, by simp only [coe_empty, Set.pairwise_empty], by
      intro I hI; exact absurd hI (notMem_empty I)⟩
  | succ k ih =>
    obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ := ih (fun j hj => hS j (Nat.lt_succ_of_lt hj))
    have hbi_le : #(𝒜.biUnion id) ≤ k * stepSize := by
      calc
        #(𝒜.biUnion id) ≤ ∑ I ∈ 𝒜, #I := card_biUnion_le
        _ ≤ ∑ _I ∈ 𝒜, stepSize := sum_le_sum fun I hI => hcard_le I (h𝒜 I hI).right
        _ = #𝒜 * stepSize := by rw [sum_const, smul_eq_mul]
        _ = k * stepSize := by rw [h𝒜card]
    have hrem : thresh ≤ #(S \ 𝒜.biUnion id) := by
      have hSk := hS k (Nat.lt_succ_self k)
      have hsdiff := le_card_sdiff (𝒜.biUnion id) S
      omega
    obtain ⟨I₀, hI₀sub, hI₀P⟩ := hstep (S \ 𝒜.biUnion id) sdiff_subset hrem
    have hI₀disj : ∀ I ∈ 𝒜, _root_.Disjoint I₀ I := fun I hI =>
      sdiff_disjoint.mono hI₀sub (subset_biUnion_of_mem id hI)
    have hI₀notmem : I₀ ∉ 𝒜 := notMem_of_disjoint_nonempty (hnonempty I₀ hI₀P) hI₀disj
    refine ⟨insert I₀ 𝒜, by rw [card_insert_of_notMem hI₀notmem, h𝒜card],
      pairwise_disjoint_insert h𝒜disj hI₀disj, ?_⟩
    intro I hI
    rw [mem_insert] at hI
    rcases hI with rfl | hI
    · exact ⟨hI₀sub.trans sdiff_subset, hI₀P⟩
    · exact h𝒜 I hI

private theorem zmod_sum_eq_cast_sum_val {n : ℕ} [NeZero n] {ι : Type*} (I : Finset ι)
    (f : ι → ZMod n) :
    ∑ i ∈ I, f i = ((∑ i ∈ I, (f i).val : ℕ) : ZMod n) := by
  rw [Nat.cast_sum]
  exact sum_congr rfl fun i _ => (ZMod.natCast_zmod_val (f i)).symm

private theorem disjoint_filter_eq {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β)
    {a b : β} (hab : a ≠ b) :
    _root_.Disjoint (S.filter fun i => f i = a) (S.filter fun i => f i = b) :=
  disjoint_filter.mpr fun _ _ ha hb => hab (ha.symm.trans hb)

private theorem sum_const_zmod_eq_zero {α : Type*} {n : ℕ} {I : Finset α} {f : α → ZMod n}
    {v : ZMod n} (hcard : #I = n) (hconst : ∀ i ∈ I, f i = v) :
    ∑ i ∈ I, f i = 0 := by
  rw [sum_congr rfl hconst, sum_const, hcard, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

/-- Every `x : ZMod (a * b)` with `a ∣ x.val` lifts cleanly: a sum of `ZMod (a * b)` elements is
zero iff its `a`-projection vanishes and its `a`-quotient sum vanishes in `ZMod b`. -/
private theorem zmod_sum_eq_zero_of_dvd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {ι : Type*} (I : Finset ι) (f : ι → ZMod (a * b))
    (hsum : a * b ∣ ∑ i ∈ I, (f i).val) :
    ∑ i ∈ I, f i = 0 := by
  have : NeZero (a * b) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  rw [zmod_sum_eq_cast_sum_val, ZMod.natCast_eq_zero_iff]
  exact hsum

/-- Exact divisibility of the natural-value sum by `a` from vanishing of `ZMod.castHom`. -/
private theorem dvd_sum_val_of_castHom_eq_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {ι : Type*} (I : Finset ι) (f : ι → ZMod (a * b))
    (h0 : ∑ i ∈ I, ZMod.castHom (dvd_mul_right a b) (ZMod a) (f i) = 0) :
    a ∣ ∑ i ∈ I, (f i).val := by
  have : NeZero (a * b) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  rw [← h0]
  refine sum_congr rfl fun i _ => ?_
  have hval : ((f i).val : ZMod (a * b)) = f i := ZMod.natCast_zmod_val (f i)
  conv_rhs => rw [← hval]
  rw [map_natCast]

/-- Divisibility of a disjoint block union sum by `a * b` from block-level `a`-divisibility and
quotient-level `ZMod b` vanishing. -/
private theorem mul_dvd_sum_biUnion_of_quot_zero {a b : ℕ}
    {α : Type*} [DecidableEq α] (ℬ : Finset (Finset α))
    (hdisj : (ℬ : Set (Finset α)).Pairwise _root_.Disjoint)
    (v : α → ℕ) (hdvd : ∀ I ∈ ℬ, a ∣ ∑ i ∈ I, v i)
    (hquot : ∑ I ∈ ℬ, (((∑ i ∈ I, v i) / a : ℕ) : ZMod b) = 0) :
    a * b ∣ ∑ i ∈ ℬ.biUnion id, v i := by
  rw [sum_biUnion (t := id) hdisj]
  simp only [id_eq]
  rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff] at hquot
  obtain ⟨q, hq⟩ := hquot
  refine ⟨q, ?_⟩
  have hmul : ∑ I ∈ ℬ, ∑ i ∈ I, v i = a * ∑ I ∈ ℬ, (∑ i ∈ I, v i) / a := by
    rw [mul_sum]
    refine sum_congr rfl fun I hI => ?_
    exact (Nat.mul_div_cancel' (hdvd I hI)).symm
  rw [hmul, hq, mul_assoc]

/-- Cardinality of a pairwise disjoint union of constant-size finsets. -/
private theorem card_biUnion_const {α : Type*} [DecidableEq α] {𝒜 : Finset (Finset α)} {k : ℕ}
    (hdisj : (𝒜 : Set (Finset α)).Pairwise _root_.Disjoint)
    (hcard : ∀ I ∈ 𝒜, #I = k) :
    #(𝒜.biUnion id) = #𝒜 * k := by
  rw [card_biUnion (t := id) hdisj]
  simp only [id_eq]
  exact sum_const_nat hcard

/-- Cardinality of the prefix `{i : Fin m | i.val < k}` whenever `k ≤ m`. -/
private theorem card_fin_filter_lt {m k : ℕ} (h : k ≤ m) :
    #(univ.filter fun i : Fin m => i.val < k) = k := by
  have hbij : #(univ.filter fun i : Fin m => i.val < k) = Fintype.card (Fin k) :=
    card_bij (fun i hi => (⟨i.val, (mem_filter.mp hi).right⟩ : Fin k))
      (fun _ _ => mem_univ _)
      (fun _ _ _ _ heq => Fin.ext (congrArg (Fin.val (n := k)) heq))
      (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt h⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, rfl⟩)
  rw [hbij, Fintype.card_fin]

/-- Cardinality of the suffix `{i : Fin m | ¬ i.val < k}` whenever `k ≤ m`. -/
private theorem card_fin_filter_ge {m k : ℕ} (h : k ≤ m) :
    #(univ.filter fun i : Fin m => ¬ i.val < k) = m - k := by
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
    (fun i : Fin m => i.val < k)
  rw [card_univ, Fintype.card_fin, card_fin_filter_lt h] at htot
  omega

/-- Lift block-level mod-`p` zero sums and quotient-level zero sum to
`ZMod (p * m') × ZMod (p * n')`. -/
private theorem zmod_prod_sum_biUnion_eq_zero {p m' n' : ℕ} (hp1 : 1 ≤ p) (hm'1 : 1 ≤ m')
    (hn'1 : 1 ≤ n') {α : Type*} [DecidableEq α] (ℬ : Finset (Finset α))
    (hdisj : (ℬ : Set (Finset α)).Pairwise _root_.Disjoint)
    (s : α → ZMod (p * m') × ZMod (p * n'))
    (hblocks : ∀ I ∈ ℬ,
      ∑ i ∈ I, (ZMod.castHom (dvd_mul_right p m') (ZMod p) (s i).fst,
        ZMod.castHom (dvd_mul_right p n') (ZMod p) (s i).snd) = 0)
    (hquot : ∑ I ∈ ℬ,
      ((((∑ i ∈ I, (s i).fst.val) / p : ℕ) : ZMod m'),
       (((∑ i ∈ I, (s i).snd.val) / p : ℕ) : ZMod n')) = 0) :
    ∑ i ∈ ℬ.biUnion id, s i = 0 := by
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero] at hquot ⊢
  refine ⟨zmod_sum_eq_zero_of_dvd hp1 hm'1 _ (fun i => (s i).fst) ?_,
    zmod_sum_eq_zero_of_dvd hp1 hn'1 _ (fun i => (s i).snd) ?_⟩
  · refine mul_dvd_sum_biUnion_of_quot_zero ℬ hdisj (fun i => (s i).fst.val)
      (fun I hI => ?_) hquot.left
    have h0 := congrArg Prod.fst (hblocks I hI)
    rw [Prod.fst_sum, Prod.fst_zero] at h0
    exact dvd_sum_val_of_castHom_eq_zero hp1 hm'1 I (fun i => (s i).fst) h0
  · refine mul_dvd_sum_biUnion_of_quot_zero ℬ hdisj (fun i => (s i).snd.val)
      (fun I hI => ?_) hquot.right
    have h0 := congrArg Prod.snd (hblocks I hI)
    rw [Prod.snd_sum, Prod.snd_zero] at h0
    exact dvd_sum_val_of_castHom_eq_zero hp1 hn'1 I (fun i => (s i).snd) h0

/-- Two fibers of size `n - 1` with unit difference in a set of size `2 * n - 2` cover it. -/
private theorem cover_of_two_fibers {n : ℕ} (hn : 2 ≤ n) {α : Type*}
    {S : Finset α} (hS : #S = 2 * n - 2) {f : α → ZMod n} {a b : ZMod n}
    (hu : IsUnit (b - a))
    (ha : #(S.filter fun i => f i = a) = n - 1)
    (hb : #(S.filter fun i => f i = b) = n - 1) :
    ∀ x ∈ S, f x = a ∨ f x = b := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have hab : a ≠ b := fun h => by rw [h, sub_self] at hu; exact not_isUnit_zero hu
  have hd : _root_.Disjoint (S.filter fun i => f i = a) (S.filter fun i => f i = b) :=
    disjoint_filter_eq S f hab
  have hu_eq : (S.filter fun i => f i = a) ∪ (S.filter fun i => f i = b) = S :=
    eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
      (by rw [card_union_of_disjoint hd, ha, hb, hS]; omega)
  intro x hx
  rw [← hu_eq, mem_union, mem_filter, mem_filter] at hx
  exact hx.imp And.right And.right

/-- A multiple of `m` strictly below `2 * m` is either `0` or `m`. -/
private theorem eq_zero_or_eq_of_dvd_of_lt {m x : ℕ} (hdvd : m ∣ x) (hlt : x < 2 * m) :
    x = 0 ∨ x = m := by
  obtain ⟨q, rfl⟩ := hdvd
  rcases q with _ | _ | q
  · exact Or.inl (mul_zero m)
  · exact Or.inr (mul_one m)
  · exfalso
    have : 2 * m ≤ m * (q + 1 + 1) := by
      rw [mul_comm 2 m]
      exact Nat.mul_le_mul_left m (by omega)
    omega

/-- Three-way interval partition `{f i < a} ⊔ {a ≤ f i < b} ⊔ {b ≤ f i}` on a `Finset`. -/
private theorem card_filter_lt_add_Ico_add_ge {α : Type*} (I : Finset α) (f : α → ℕ)
    (a b : ℕ) (hab : a ≤ b) :
    #(I.filter fun i => f i < a) + #(I.filter fun i => a ≤ f i ∧ f i < b) +
      #(I.filter fun i => b ≤ f i) = #I := by
  have h1 := card_filter_add_card_filter_not (s := I) (fun i => f i < b)
  have h2 := card_filter_add_card_filter_not (s := I.filter fun i => f i < b)
    (fun i => f i < a)
  have e1 : (I.filter fun i => f i < b).filter (fun i => f i < a) =
      I.filter fun i => f i < a := by
    ext i; simp only [mem_filter, and_assoc]; exact and_congr_right fun _ => by omega
  have e2 : (I.filter fun i => f i < b).filter (fun i => ¬ f i < a) =
      I.filter fun i => a ≤ f i ∧ f i < b := by
    ext i; simp only [mem_filter, and_assoc]; exact and_congr_right fun _ => by omega
  have e3 : I.filter (fun i => ¬ f i < b) = I.filter fun i => b ≤ f i := by
    ext i; simp only [mem_filter]; exact and_congr_right fun _ => by omega
  rw [e1, e2] at h2
  rw [e3] at h1
  omega

/-- Sum of a `{0, 1}`-valued indicator over `I` equals `#(I.filter P)` cast into `R`. -/
private theorem sum_eq_card_filter_of_ite {α R : Type*} [Semiring R]
    (I : Finset α) (g : α → R) (P : α → Prop) [DecidablePred P]
    (hg : ∀ i ∈ I, g i = if P i then 1 else 0) :
    ∑ i ∈ I, g i = (#(I.filter P) : R) := by
  rw [sum_congr rfl hg, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]

private theorem card_filter_or_of_disjoint {α : Type*} (I : Finset α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (hd : ∀ i ∈ I, P i → Q i → False) :
    #(I.filter fun i => P i ∨ Q i) = #(I.filter P) + #(I.filter Q) := by
  classical
  have hu : (I.filter fun i => P i ∨ Q i) = I.filter P ∪ I.filter Q := by
    ext i; simp only [mem_filter, mem_union]; tauto
  rw [hu, card_union_of_disjoint (disjoint_filter.mpr hd)]

private theorem card_filter_val_lt_le {N k : ℕ} (hk : k ≤ N) (I : Finset (Fin N)) :
    #(I.filter fun i => i.val < k) ≤ k :=
  (card_le_card (filter_subset_filter _ (subset_univ I))).trans_eq (card_fin_filter_lt hk)

private theorem card_filter_val_Ico_le {N lo hi : ℕ} (hhi : hi ≤ N) (I : Finset (Fin N)) :
    #(I.filter fun i => lo ≤ i.val ∧ i.val < hi) ≤ hi - lo :=
  (card_le_card (filter_subset_filter _ (subset_univ I))).trans_eq (Fin.card_filter_val_Ico hhi)

private theorem card_filter_val_ge_le {N k : ℕ} (hk : k ≤ N) (I : Finset (Fin N)) :
    #(I.filter fun i => k ≤ i.val) ≤ N - k := by
  have hsub : I.filter (fun i => k ≤ i.val) ⊆ univ.filter fun i : Fin N => ¬ i.val < k :=
    fun i hi => mem_filter.mpr ⟨mem_univ i, not_lt.mpr (mem_filter.mp hi).right⟩
  exact (card_le_card hsub).trans_eq (card_fin_filter_ge hk)

private theorem prod_sum_ne_zero_of_dvd_bounds {α : Type*} {m n : ℕ}
    (I : Finset α) (s : α → ZMod m × ZMod n) {a b c : ℕ}
    (hac : a + c < 2 * m) (hbc : b + c < 2 * n)
    (hfst : ∑ i ∈ I, (s i).fst = ((a + c : ℕ) : ZMod m))
    (hsnd : ∑ i ∈ I, (s i).snd = ((b + c : ℕ) : ZMod n))
    (hcontra : (a + c = 0 ∨ a + c = m) → (b + c = 0 ∨ b + c = n) → False) :
    ∑ i ∈ I, s i ≠ 0 := by
  intro hsum
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero,
    hfst, hsnd, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff] at hsum
  exact hcontra (eq_zero_or_eq_of_dvd_of_lt hsum.left hac)
    (eq_zero_or_eq_of_dvd_of_lt hsum.right hbc)

/-- Zero-padded extension of `s : Fin m → G` to `Fin N`. -/
private def zeroPad {G : Type*} [Zero G] (m N : ℕ) (s : Fin m → G) : Fin N → G :=
  fun i => if h : i.val < m then s ⟨i.val, h⟩ else 0

/-- Restricting any `J ⊆ Fin N` of size `> N - m` to `{i < m}` gives a nonempty subset of `Fin m`
with the same sequence sum under `zeroPad`. -/
private theorem exists_subset_of_zeroPad {G : Type*} [AddCommMonoid G] {m N : ℕ} (hmN : m ≤ N)
    (s : Fin m → G) (J : Finset (Fin N)) (hJ : N - m < #J) :
    ∃ I : Finset (Fin m), I.Nonempty ∧ #I ≤ #J ∧ ∑ i ∈ I, s i = ∑ j ∈ J, zeroPad m N s j := by
  let J₁ := J.filter fun j => j.val < m
  let J₂ := J.filter fun j => ¬ j.val < m
  have hJ₂_le : #J₂ ≤ N - m :=
    (card_le_card (filter_subset_filter _ (subset_univ J))).trans_eq (card_fin_filter_ge hmN)
  have hJ₁_ne : J₁.Nonempty := by
    have hsplit := card_filter_add_card_filter_not (s := J) (fun j => j.val < m)
    change #J₁ + #J₂ = #J at hsplit
    exact card_pos.mp (by omega)
  let I : Finset (Fin m) := J₁.attach.image fun j =>
    ⟨j.val.val, (mem_filter.mp (show j.val ∈ J.filter _ from j.property)).right⟩
  refine ⟨I, hJ₁_ne.attach.image _, ?_, ?_⟩
  · calc
      #I ≤ #J₁.attach := card_image_le
      _ = #J₁ := card_attach
      _ ≤ #J := card_le_card (filter_subset _ _)
  · have hsum_I : ∑ i ∈ I, s i = ∑ j ∈ J₁, zeroPad m N s j := by
      refine sum_bij (fun i _ => (⟨i.val, lt_of_lt_of_le i.isLt hmN⟩ : Fin N)) ?_ ?_ ?_ ?_
      · intro i hi; rw [mem_image] at hi; obtain ⟨⟨j, hj⟩, -, rfl⟩ := hi; exact hj
      · intro _ _ _ _ h; exact Fin.ext (congrArg (Fin.val (n := N)) h)
      · intro j hj
        exact ⟨⟨j.val, (mem_filter.mp hj).right⟩,
          mem_image.mpr ⟨⟨j, hj⟩, mem_attach _ _, rfl⟩, rfl⟩
      · intro i hi
        rw [mem_image] at hi
        obtain ⟨⟨j, hj⟩, -, rfl⟩ := hi
        have hlt := (mem_filter.mp hj).right
        simp only [zeroPad, hlt, ↓reduceDIte]
    have hsum_J : ∑ j ∈ J, zeroPad m N s j = ∑ j ∈ J₁, zeroPad m N s j := by
      rw [← sum_filter_add_sum_filter_not J (fun j => j.val < m)]
      have hzero : ∑ j ∈ J₂, zeroPad m N s j = 0 :=
        sum_eq_zero fun j hj => by
          have hnot := (mem_filter.mp hj).right
          simp only [zeroPad, hnot, ↓reduceDIte]
      rw [hzero, add_zero]
    rw [hsum_I, hsum_J]

/-- Choosing one representative in `S` for each value in `V ⊆ S.image s`. -/
private theorem exists_section_of_subset_image {α β : Type*} [DecidableEq β]
    {S : Finset α} {s : α → β} {V : Finset β} (hV : V ⊆ S.image s) :
    ∃ T₀ : Finset α, T₀ ⊆ S ∧ T₀.image s = V ∧ #T₀ = #V ∧
      ∀ v ∈ V, ∃ x ∈ T₀, s x = v := by
  classical
  have hpick : ∀ v ∈ V, ∃ x ∈ S, s x = v := fun v hv => mem_image.mp (hV hv)
  let T₀ : Finset α := V.attach.image fun v => Classical.choose (hpick v.val v.property)
  have hT₀sub : T₀ ⊆ S := by
    intro x hx
    rw [mem_image] at hx
    obtain ⟨v, -, rfl⟩ := hx
    exact (Classical.choose_spec (hpick v.val v.property)).left
  have hT₀img : T₀.image s = V := by
    ext w
    simp only [T₀, image_image, mem_image, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨v, hv, rfl⟩
      change s (Classical.choose (hpick v hv)) ∈ V
      rwa [(Classical.choose_spec (hpick v hv)).right]
    · intro hw
      exact ⟨w, hw, (Classical.choose_spec (hpick w hw)).right⟩
  have hT₀card : #T₀ = #V :=
    le_antisymm (card_image_le.trans_eq card_attach) (by rw [← hT₀img]; exact card_image_le)
  refine ⟨T₀, hT₀sub, hT₀img, hT₀card, fun v hv => ?_⟩
  exact ⟨Classical.choose (hpick v hv), mem_image.mpr ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩,
    (Classical.choose_spec (hpick v hv)).right⟩

/-- Every finite set of size `2 * k` with every fiber of size `≤ k` partitions into `k` pairwise
disjoint 2-element sets with distinct values. -/
private theorem exists_disjoint_pairs_of_max_mult_le {α β : Type*} [DecidableEq β]
    (s : α → β) :
    ∀ (k : ℕ) (S : Finset α), #S = 2 * k →
      (∀ v : β, #(S.filter fun i => s i = v) ≤ k) →
      ∃ L : List (Finset α), L.length = k ∧ L.Pairwise _root_.Disjoint ∧
        ∀ T ∈ L, T ⊆ S ∧ #(T.image s) = 2 := by
  classical
  intro k
  induction k with
  | zero =>
    intro S _ _
    exact ⟨[], rfl, List.Pairwise.nil, by intro T hT; cases hT⟩
  | succ k ih =>
    intro S hS hmult
    have hSne : S.Nonempty := card_pos.mp (by omega)
    let f : α → ℕ := fun i => #(S.filter fun j => s j = s i)
    obtain ⟨a, haS, hamax⟩ := S.exists_max_image f hSne
    let Sother := S.filter fun i => s i ≠ s a
    have hSother_ne : Sother.Nonempty := by
      have hcard_eq : #(S.filter fun i => s i = s a) ≤ k + 1 := hmult (s a)
      have hsum : #(S.filter fun i => s i = s a) + #Sother = #S :=
        card_filter_add_card_filter_not fun i => s i = s a
      exact card_pos.mp (by omega)
    obtain ⟨b, hbother, hbmax⟩ := Sother.exists_max_image f hSother_ne
    have hbS : b ∈ S := (mem_filter.mp hbother).left
    have hsba : s b ≠ s a := (mem_filter.mp hbother).right
    have hba : b ≠ a := fun h => hsba (congrArg s h)
    let S' := (S.erase a).erase b
    have hS'card : #S' = 2 * k := by
      have hb_in : b ∈ S.erase a := mem_erase.mpr ⟨hba, hbS⟩
      rw [card_erase_of_mem hb_in, card_erase_of_mem haS, hS]
      omega
    have hS'mult : ∀ v : β, #(S'.filter fun i => s i = v) ≤ k := by
      have hdrop : ∀ x ∈ S, x ∉ S' → #(S'.filter fun i => s i = s x) ≤ k := by
        intro x hxS hxNot
        have hsub : S'.filter (fun i => s i = s x) ⊆ (S.filter fun i => s i = s x).erase x := by
          intro y hy
          rw [mem_filter] at hy
          rw [mem_erase, mem_filter]
          have hyS : y ∈ S := ((erase_subset b _).trans (erase_subset a S)) hy.left
          exact ⟨fun heq => hxNot (heq ▸ hy.left), hyS, hy.right⟩
        have hx_in : x ∈ S.filter fun i => s i = s x := mem_filter.mpr ⟨hxS, rfl⟩
        have hle := card_le_card hsub
        rw [card_erase_of_mem hx_in] at hle
        have := hmult (s x)
        omega
      intro v
      by_cases hva : v = s a
      · subst hva
        exact hdrop a haS fun hm => (mem_erase.mp (mem_erase.mp hm).right).left rfl
      · by_cases hvb : v = s b
        · subst hvb
          exact hdrop b hbS fun hm => (mem_erase.mp hm).left rfl
        · by_contra hgt
          have hvge : k + 1 ≤ #(S'.filter fun i => s i = v) := by omega
          have hS'sub : S' ⊆ S := (erase_subset b _).trans (erase_subset a S)
          have hvle : #(S'.filter fun i => s i = v) ≤ #(S.filter fun i => s i = v) :=
            card_le_card (filter_subset_filter _ hS'sub)
          have hvne : (S.filter fun i => s i = v).Nonempty := card_pos.mp (by omega)
          obtain ⟨c, hc⟩ := hvne
          have hcS : c ∈ S := (mem_filter.mp hc).left
          have hsc : s c = v := (mem_filter.mp hc).right
          have hfa : f c ≤ f a := hamax c hcS
          have hfb : f c ≤ f b := hbmax c (mem_filter.mpr ⟨hcS, by rw [hsc]; exact hva⟩)
          have hdisj1 : _root_.Disjoint (S.filter fun i => s i = s a)
              (S.filter fun i => s i = s b) := disjoint_filter_eq S s hsba.symm
          have hdisj2 : _root_.Disjoint
              ((S.filter fun i => s i = s a) ∪ (S.filter fun i => s i = s b))
              (S.filter fun i => s i = v) :=
            disjoint_union_left.mpr ⟨disjoint_filter_eq S s (Ne.symm hva),
              disjoint_filter_eq S s (Ne.symm hvb)⟩
          have hunion_sub :
              ((S.filter fun i => s i = s a) ∪ (S.filter fun i => s i = s b)) ∪
                (S.filter fun i => s i = v) ⊆ S :=
            union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
          have hcard3 := card_le_card hunion_sub
          rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1] at hcard3
          change #(S.filter fun j => s j = s c) ≤ #(S.filter fun j => s j = s a) at hfa
          change #(S.filter fun j => s j = s c) ≤ #(S.filter fun j => s j = s b) at hfb
          rw [hsc] at hfa hfb
          omega
    obtain ⟨L, hLlen, hLdisj, hL⟩ := ih S' hS'card hS'mult
    refine ⟨{a, b} :: L, by rw [List.length_cons, hLlen], ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun T hT => ?_, hLdisj⟩
      rw [disjoint_left]
      intro x hxab hxT
      have hxS' : x ∈ S' := (hL T hT).left hxT
      rw [mem_insert, mem_singleton] at hxab
      rcases hxab with rfl | rfl
      · exact (mem_erase.mp (mem_erase.mp hxS').right).left rfl
      · exact (mem_erase.mp hxS').left rfl
    · intro T hT
      rw [List.mem_cons] at hT
      rcases hT with rfl | hT
      · refine ⟨?_, ?_⟩
        · intro x hx
          rw [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [image_insert, image_singleton, card_insert_of_notMem, card_singleton]
          rw [mem_singleton]
          exact hsba.symm
      · have hS'sub : S' ⊆ S := (erase_subset b _).trans (erase_subset a S)
        exact ⟨(hL T hT).left.trans hS'sub, (hL T hT).right⟩

/-- Pointwise sumset of the image sets along a list of index subsets. -/
private def choiceSums {α : Type*} [DecidableEq α] {p : ℕ}
    (s : α → ZMod p) : List (Finset α) → Finset (ZMod p)
  | [] => {0}
  | T :: L => T.image s + choiceSums s L

private theorem choiceSums_nonempty {α : Type*} [DecidableEq α] {p : ℕ}
    (s : α → ZMod p) :
    ∀ L : List (Finset α), (∀ T ∈ L, T.Nonempty) → (choiceSums s L).Nonempty
  | [], _ => singleton_nonempty 0
  | T :: L, hne =>
    ((hne T (List.mem_cons_self ..)).image s).add
      (choiceSums_nonempty s L fun T' hT' => hne T' (List.mem_cons_of_mem _ hT'))

private theorem card_choiceSums_ge {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (s : α → ZMod p) :
    ∀ L : List (Finset α), (∀ T ∈ L, T.Nonempty) →
      min p (1 + (L.map fun T => #(T.image s) - 1).sum) ≤ #(choiceSums s L)
  | [], _ => by
    have hp2 : 2 ≤ p := hp.two_le
    simp only [choiceSums, List.map_nil, List.sum_nil, add_zero, card_singleton]
    omega
  | T :: L, hne => by
    have hTne : (T.image s).Nonempty := (hne T (List.mem_cons_self ..)).image s
    have hLne : (choiceSums s L).Nonempty :=
      choiceSums_nonempty s L fun T' hT' => hne T' (List.mem_cons_of_mem _ hT')
    have hcd := ZMod.cauchy_davenport hp hTne hLne
    have hih := card_choiceSums_ge hp s L fun T' hT' => hne T' (List.mem_cons_of_mem _ hT')
    have hTpos : 1 ≤ #(T.image s) := card_pos.mpr hTne
    simp only [choiceSums, List.map_cons, List.sum_cons]
    omega

private theorem exists_subset_of_mem_choiceSums {α : Type*} [DecidableEq α] {p : ℕ}
    (s : α → ZMod p) :
    ∀ (L : List (Finset α)), L.Pairwise _root_.Disjoint →
      ∀ x ∈ choiceSums s L,
        ∃ I : Finset α, #I = L.length ∧ (∀ i ∈ I, ∃ T ∈ L, i ∈ T) ∧ ∑ i ∈ I, s i = x
  | [], _, x, hx => by
    rw [choiceSums, mem_singleton] at hx
    exact ⟨∅, rfl, by intro i hi; exact absurd hi (notMem_empty i), by rw [sum_empty, hx]⟩
  | T :: L, hdisj, x, hx => by
    rw [List.pairwise_cons] at hdisj
    rw [choiceSums, mem_add] at hx
    obtain ⟨v, hv, y, hy, hvy⟩ := hx
    rw [mem_image] at hv
    obtain ⟨a, haT, rfl⟩ := hv
    obtain ⟨I, hIcard, hImem, hIsum⟩ := exists_subset_of_mem_choiceSums s L hdisj.right y hy
    have haNotI : a ∉ I := by
      intro haI
      obtain ⟨T', hT'L, haT'⟩ := hImem a haI
      exact Finset.disjoint_left.mp (hdisj.left T' hT'L) haT haT'
    refine ⟨insert a I, by rw [card_insert_of_notMem haNotI, hIcard, List.length_cons], ?_, ?_⟩
    · intro i hi
      rw [mem_insert] at hi
      rcases hi with rfl | hi
      · exact ⟨T, List.mem_cons_self .., haT⟩
      · obtain ⟨T', hT'L, hiT'⟩ := hImem i hi
        exact ⟨T', List.mem_cons_of_mem _ hT'L, hiT'⟩
    · rw [sum_insert haNotI, hIsum, hvy]

/-! ### Part 1. Erdős–Ginzburg–Ziv (1961) & Complete Inverse EGZ / Davenport Classifications -/

/-- The `Finset` of `k`-element index subsets `I ⊆ Fin m` whose sequence sum vanishes. -/
@[expose] def zeroSumSubsetsOfCard {G : Type u} [AddCommMonoid G] [DecidableEq G] {m : ℕ}
    (k : ℕ) (s : Fin m → G) : Finset (Finset (Fin m)) :=
  (univ.powersetCard k).filter fun I => ∑ i ∈ I, s i = 0

/-- **Erdős–Ginzburg–Ziv Theorem (1961):** for every `n ≥ 1`, every sequence of `2 * n - 1`
elements in `ZMod n` contains a length-`n` zero-sum subsequence. -/
theorem erdos_ginzburg_ziv {n : ℕ} (hn : 1 ≤ n) (s : Fin (2 * n - 1) → ZMod n) :
    ∃ I : Finset (Fin (2 * n - 1)), #I = n ∧ ∑ i ∈ I, s i = 0 := by
  rcases n with _ | m
  · omega
  · obtain ⟨I, -, hI⟩ := ZMod.erdos_ginzburg_ziv (s := (univ : Finset (Fin (2 * (m + 1) - 1)))) s
      (by simp only [card_univ, Fintype.card_fin, le_refl])
    exact ⟨I, hI⟩

/-- Prime case of the forward direction of the Inverse Erdős–Ginzburg–Ziv Theorem on an arbitrary
`Finset`. -/
private theorem inverse_egz_finset_prime {p : ℕ} (hp : p.Prime) {α : Type*}
    (S : Finset α) (hS : #S = 2 * p - 2) (s : α → ZMod p)
    (hno : ∀ I ⊆ S, #I = p → ∑ i ∈ I, s i ≠ 0) :
    ∃ a b : ZMod p, IsUnit (b - a) ∧
      #(S.filter fun i => s i = a) = p - 1 ∧
      #(S.filter fun i => s i = b) = p - 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hmult_le : ∀ v : ZMod p, #(S.filter fun i => s i = v) ≤ p - 1 := by
    intro v
    by_contra hgt
    obtain ⟨I, hIsub, hIcard⟩ := exists_subset_card_eq (by omega : p ≤ #(S.filter fun i => s i = v))
    exact hno I (hIsub.trans (filter_subset _ _)) hIcard
      (sum_const_zmod_eq_zero hIcard fun i hi => (mem_filter.mp (hIsub hi)).right)
  by_cases himg : #(S.image s) ≤ 2
  · have hsum_fibers : ∑ v ∈ S.image s, #(S.filter fun i => s i = v) = #S := by
      rw [← card_biUnion fun _ _ _ _ hne => disjoint_filter_eq S s hne]
      congr 1
      ext i
      simp only [mem_biUnion, mem_image, mem_filter]
      exact ⟨fun ⟨_, _, hiS, _⟩ => hiS, fun hiS => ⟨s i, ⟨i, hiS, rfl⟩, hiS, rfl⟩⟩
    have himg2 : #(S.image s) = 2 := by
      have hle : #S ≤ #(S.image s) * (p - 1) := by
        rw [← hsum_fibers, ← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun v _ => hmult_le v
      by_contra hne2
      have := Nat.mul_le_mul_right (p - 1) (by omega : #(S.image s) ≤ 1)
      omega
    obtain ⟨a, b, hab, hpair⟩ := card_eq_two.mp himg2
    have hsum2 : #(S.filter fun i => s i = a) + #(S.filter fun i => s i = b) = 2 * p - 2 := by
      rw [← hS, ← hsum_fibers, hpair, sum_pair hab]
    have ha_le := hmult_le a
    have hb_le := hmult_le b
    exact ⟨a, b, Ne.isUnit (sub_ne_zero.mpr hab.symm), by omega, by omega⟩
  · exfalso
    have himg3 : 3 ≤ #(S.image s) := by omega
    have hp3 : 3 ≤ p := by
      have hcard_le : #(S.image s) ≤ Fintype.card (ZMod p) := card_le_univ _
      rw [ZMod.card p] at hcard_le
      omega
    have hpair_list :
        ∃ L : List (Finset α), L.length = p - 2 ∧ L.Pairwise _root_.Disjoint ∧
          (∀ T ∈ L, T ⊆ S ∧ T.Nonempty) ∧
          p ≤ 1 + (L.map fun T => #(T.image s) - 1).sum := by
      by_cases hp3_eq : p = 3
      · subst hp3_eq
        obtain ⟨V, hVsub, hVcard⟩ := exists_subset_card_eq himg3
        obtain ⟨T₀, hT₀sub, hT₀img, hT₀card, -⟩ := exists_section_of_subset_image hVsub
        refine ⟨[T₀], rfl, List.pairwise_singleton _ _, fun T hT => ?_, by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hT₀img,
            hVcard]
          omega⟩
        rw [List.mem_singleton] at hT
        subst hT
        exact ⟨hT₀sub, card_pos.mp (by omega)⟩
      · have hp5 : 5 ≤ p := by
          have hne4 : p ≠ 4 := fun h => absurd (h ▸ hp) (by decide)
          omega
        let Big := (S.image s).filter fun v => p - 2 ≤ #(S.filter fun i => s i = v)
        have hBig_le : #Big ≤ 2 := by
          by_contra hgt
          have hsum_big : ∑ v ∈ Big, #(S.filter fun i => s i = v) ≤ #S := by
            rw [← card_biUnion fun _ _ _ _ hne => disjoint_filter_eq S s hne]
            exact card_le_card (biUnion_subset.mpr fun v _ => filter_subset _ _)
          have hge_sum : #Big * (p - 2) ≤ ∑ v ∈ Big, #(S.filter fun i => s i = v) := by
            rw [← smul_eq_mul, ← sum_const]
            exact sum_le_sum fun v hv => (mem_filter.mp hv).right
          have := Nat.mul_le_mul_right (p - 2) (by omega : 3 ≤ #Big)
          omega
        obtain ⟨W, hWsub, hWcard⟩ := exists_subset_card_eq (s := (S.image s) \ Big) (n := 3 - #Big)
          (by
            have hBig_sub : Big ⊆ S.image s := filter_subset _ _
            rw [card_sdiff_of_subset hBig_sub]
            omega)
        let V := Big ∪ W
        have hVsub : V ⊆ S.image s := union_subset (filter_subset _ _) (hWsub.trans sdiff_subset)
        have hVcard : #V = 3 := by
          rw [card_union_of_disjoint (disjoint_sdiff.mono_right hWsub), hWcard]
          omega
        obtain ⟨T₀, hT₀sub, hT₀img, hT₀card, hT₀mem⟩ := exists_section_of_subset_image hVsub
        rw [hVcard] at hT₀card
        have hT₀ne : T₀.Nonempty := card_pos.mp (by omega)
        let S₁ := S \ T₀
        have hS₁card : #S₁ = 2 * p - 5 := by
          rw [card_sdiff_of_subset hT₀sub, hS, hT₀card]
          omega
        have hBig_drop : ∀ v ∈ Big,
            #(S₁.filter fun i => s i = v) + 1 ≤ #(S.filter fun i => s i = v) := by
          intro v hvBig
          obtain ⟨x₀, hx₀T₀, hsx₀⟩ := hT₀mem v (mem_union_left W hvBig)
          have hx₀_filt : x₀ ∈ S.filter fun i => s i = v := mem_filter.mpr ⟨hT₀sub hx₀T₀, hsx₀⟩
          have hle : #(S₁.filter fun i => s i = v) ≤ #((S.filter fun i => s i = v).erase x₀) :=
            card_le_card fun i hi => by
              rw [mem_filter, mem_sdiff] at hi
              exact mem_erase.mpr ⟨fun heq => hi.left.right (heq ▸ hx₀T₀),
                mem_filter.mpr ⟨hi.left.left, hi.right⟩⟩
          rw [card_erase_of_mem hx₀_filt] at hle
          have := card_pos.mpr ⟨x₀, hx₀_filt⟩
          omega
        have hS₁mult_le : ∀ v : ZMod p, #(S₁.filter fun i => s i = v) ≤ p - 2 := fun v => by
          by_cases hvBig : v ∈ Big
          · have := hBig_drop v hvBig
            have := hmult_le v
            omega
          · have hvlt : #(S.filter fun i => s i = v) ≤ p - 3 := by
              by_cases hvimg : v ∈ S.image s
              · have hnot : ¬ (p - 2 ≤ #(S.filter fun i => s i = v)) :=
                  fun h => hvBig (mem_filter.mpr ⟨hvimg, h⟩)
                omega
              · rw [filter_eq_empty_iff.mpr fun i hiS hsi => hvimg (mem_image.mpr ⟨i, hiS, hsi⟩),
                  card_empty]
                omega
            exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (by omega)
        have hS₁unique_max : ∀ v₁ v₂ : ZMod p,
            #(S₁.filter fun i => s i = v₁) = p - 2 →
            #(S₁.filter fun i => s i = v₂) = p - 2 → v₁ = v₂ := by
          have hge_of_eq : ∀ v : ZMod p,
              #(S₁.filter fun i => s i = v) = p - 2 → p - 1 ≤ #(S.filter fun i => s i = v) := by
            intro v hv_eq
            have hle_v : #(S₁.filter fun i => s i = v) ≤ #(S.filter fun i => s i = v) :=
              card_le_card (filter_subset_filter _ sdiff_subset)
            obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #(S.filter fun i => s i = v))
            have hvBig : v ∈ Big := mem_filter.mpr
              ⟨mem_image.mpr ⟨x, (mem_filter.mp hx).left, (mem_filter.mp hx).right⟩, by omega⟩
            have := hBig_drop v hvBig
            omega
          intro v₁ v₂ h1 h2
          by_contra hne
          have hge1 := hge_of_eq v₁ h1
          have hge2 := hge_of_eq v₂ h2
          have hdisj := disjoint_filter_eq S s hne
          have hsub_tot : (S.filter fun i => s i = v₁) ∪ (S.filter fun i => s i = v₂) ⊆ S :=
            union_subset (filter_subset _ _) (filter_subset _ _)
          have hcard_u : #((S.filter fun i => s i = v₁) ∪ (S.filter fun i => s i = v₂)) = #S := by
            have hle := card_le_card hsub_tot
            rw [card_union_of_disjoint hdisj] at hle ⊢
            omega
          have heq_tot := eq_of_subset_of_card_le hsub_tot hcard_u.ge
          have himg_sub : S.image s ⊆ {v₁, v₂} := fun v hv => by
            obtain ⟨x, hxS, rfl⟩ := mem_image.mp hv
            rw [← heq_tot, mem_union, mem_filter, mem_filter] at hxS
            rw [mem_insert, mem_singleton]
            exact hxS.imp And.right And.right
          have hle2 := (card_le_card himg_sub).trans card_le_two
          omega
        obtain ⟨w, hwS₁, hwmax⟩ :=
          S₁.exists_max_image (fun i => #(S₁.filter fun j => s j = s i)) (card_pos.mp (by omega))
        let S₂ := S₁.erase w
        have hS₂card : #S₂ = 2 * (p - 3) := by
          rw [card_erase_of_mem hwS₁, hS₁card]
          omega
        have hS₂mult : ∀ v : ZMod p, #(S₂.filter fun i => s i = v) ≤ p - 3 := fun v => by
          by_cases hvw : v = s w
          · subst hvw
            have hle : #(S₂.filter fun i => s i = s w) ≤
                #((S₁.filter fun i => s i = s w).erase w) := card_le_card fun i hi => by
              rw [mem_filter] at hi
              exact mem_erase.mpr
                ⟨(mem_erase.mp hi.left).left,
                  mem_filter.mpr ⟨(mem_erase.mp hi.left).right, hi.right⟩⟩
            have hw_filt : w ∈ S₁.filter fun i => s i = s w := mem_filter.mpr ⟨hwS₁, rfl⟩
            rw [card_erase_of_mem hw_filt] at hle
            have := hS₁mult_le (s w)
            omega
          · have hle_S₁ := hS₁mult_le v
            have hne_max : #(S₁.filter fun i => s i = v) ≠ p - 2 := fun hEq => by
              obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #(S₁.filter fun i => s i = v))
              have hwx := hwmax x (mem_filter.mp hx).left
              rw [(mem_filter.mp hx).right, hEq] at hwx
              exact hvw (hS₁unique_max v (s w) hEq (le_antisymm (hS₁mult_le (s w)) hwx))
            exact (card_le_card (filter_subset_filter _ (erase_subset w S₁))).trans (by omega)
        obtain ⟨L', hL'len, hL'disj, hL'⟩ :=
          exists_disjoint_pairs_of_max_mult_le s (p - 3) S₂ hS₂card hS₂mult
        have hS₂sub_S₁ : S₂ ⊆ S₁ := erase_subset w S₁
        refine ⟨T₀ :: L', by rw [List.length_cons, hL'len]; omega,
          List.pairwise_cons.mpr
            ⟨fun T hT => disjoint_sdiff.mono_right ((hL' T hT).left.trans hS₂sub_S₁), hL'disj⟩,
          fun T hT => ?_, ?_⟩
        · rw [List.mem_cons] at hT
          rcases hT with rfl | hT
          · exact ⟨hT₀sub, hT₀ne⟩
          · exact ⟨((hL' T hT).left.trans hS₂sub_S₁).trans sdiff_subset,
              (card_pos.mp (by rw [(hL' T hT).right]; omega : 0 < #(T.image s))).of_image⟩
        · rw [List.map_cons, List.sum_cons, hT₀img, hVcard]
          have hL'sum : (L'.map fun T => #(T.image s) - 1).sum = p - 3 := by
            have hconst : L'.map (fun T => #(T.image s) - 1) = List.replicate L'.length 1 :=
              List.ext_getElem (by rw [List.length_map, List.length_replicate]) fun i h1 h2 => by
                rw [List.getElem_map, List.getElem_replicate,
                  (hL' _ (List.getElem_mem (by rwa [List.length_map] at h1))).right]
            rw [hconst, List.sum_replicate, smul_eq_mul, mul_one, hL'len]
          rw [hL'sum]
          omega
    obtain ⟨L, hLlen, hLdisj, hLsub, hLsum⟩ := hpair_list
    have hcard_ge := card_choiceSums_ge hp s L fun T hT => (hLsub T hT).right
    have hcard_eq : #(choiceSums s L) = Fintype.card (ZMod p) := by
      have hle : #(choiceSums s L) ≤ Fintype.card (ZMod p) := card_le_univ _
      rw [ZMod.card p] at hle ⊢
      omega
    have hmem : (∑ i ∈ S, s i) ∈ choiceSums s L := by
      rw [eq_univ_of_card _ hcard_eq]
      exact mem_univ _
    obtain ⟨J, hJcard, hJmem, hJsum⟩ := exists_subset_of_mem_choiceSums s L hLdisj _ hmem
    have hJsub : J ⊆ S := fun i hi => by
      obtain ⟨T, hTL, hiT⟩ := hJmem i hi
      exact (hLsub T hTL).left hiT
    apply hno (S \ J) sdiff_subset (by rw [card_sdiff_of_subset hJsub, hS, hJcard, hLlen]; omega)
    rw [sum_sdiff_eq_sub hJsub, hJsum, sub_self]

/-- Helper for composite swap rigidity: changing one element in a `(b - 1, b - 1)` multiset over
`ZMod b` (`b ≥ 2`) preserves the `(b - 1, b - 1)` property only if the new value equals the old. -/
private theorem swap_rigidity_zmod {b : ℕ} (hb : 2 ≤ b) {ι : Type*}
    (𝒜 : Finset ι) (h𝒜card : #𝒜 = 2 * b - 2) (I₀ : ι) (hI₀ : I₀ ∈ 𝒜) (q₁ q₂ : ι → ZMod b)
    (hagree : ∀ I ∈ 𝒜, I ≠ I₀ → q₂ I = q₁ I)
    (h1 : ∃ α β : ZMod b, IsUnit (β - α) ∧
      #(𝒜.filter fun I => q₁ I = α) = b - 1 ∧
      #(𝒜.filter fun I => q₁ I = β) = b - 1)
    (h2 : ∃ α' β' : ZMod b, IsUnit (β' - α') ∧
      #(𝒜.filter fun I => q₂ I = α') = b - 1 ∧
      #(𝒜.filter fun I => q₂ I = β') = b - 1) :
    q₂ I₀ = q₁ I₀ := by
  classical
  have : NeZero b := ⟨by omega⟩
  have : Nontrivial (ZMod b) := ZMod.nontrivial_iff.mpr (by omega)
  obtain ⟨α, β, hu1, hα1, hβ1⟩ := h1
  obtain ⟨α', β', hu2, hα2, hβ2⟩ := h2
  have hcover1 : ∀ I ∈ 𝒜, q₁ I = α ∨ q₁ I = β :=
    cover_of_two_fibers hb h𝒜card hu1 hα1 hβ1
  have hcover2 : ∀ I ∈ 𝒜, q₂ I = α' ∨ q₂ I = β' :=
    cover_of_two_fibers hb h𝒜card hu2 hα2 hβ2
  have hmult2 : ∀ v : ZMod b, #(𝒜.filter fun I => q₂ I = v) = 0 ∨
      #(𝒜.filter fun I => q₂ I = v) = b - 1 := by
    intro v
    by_cases hv1 : v = α'
    · subst hv1; exact Or.inr hα2
    · by_cases hv2 : v = β'
      · subst hv2; exact Or.inr hβ2
      · left
        rw [card_eq_zero, filter_eq_empty_iff]
        intro I hI hv
        rcases hcover2 I hI with h | h
        · exact hv1 (hv.symm.trans h)
        · exact hv2 (hv.symm.trans h)
  by_cases hb2 : b = 2
  · subst hb2
    have hcard2 : #𝒜 = 2 := by omega
    obtain ⟨I₁, hI₁mem⟩ : ∃ I₁ ∈ 𝒜, I₁ ≠ I₀ := by
      have : (𝒜.erase I₀).Nonempty := card_pos.mp (by rw [card_erase_of_mem hI₀]; omega)
      obtain ⟨I₁, hI₁⟩ := this
      exact ⟨I₁, (mem_erase.mp hI₁).right, (mem_erase.mp hI₁).left⟩
    have hne_of_le1 : ∀ q : ι → ZMod 2,
        #(𝒜.filter fun I => q I = q I₀) ≤ 1 → q I₀ ≠ q I₁ := by
      intro q hle1 heq
      have hpair_sub : {I₀, I₁} ⊆ 𝒜.filter fun I => q I = q I₀ := by
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_filter.mpr ⟨hI₀, rfl⟩
        · exact mem_filter.mpr ⟨hI₁mem.left, heq.symm⟩
      have h2le : 2 ≤ #(𝒜.filter fun I => q I = q I₀) := by
        calc
          2 = #({I₀, I₁} : Finset ι) := (card_pair hI₁mem.right.symm).symm
          _ ≤ #(𝒜.filter fun I => q I = q I₀) := card_le_card hpair_sub
      omega
    have hq1_ne : q₁ I₀ ≠ q₁ I₁ := hne_of_le1 q₁ (by
      rcases hcover1 I₀ hI₀ with h | h <;> rw [h] <;> omega)
    have hq2_ne : q₂ I₀ ≠ q₂ I₁ := hne_of_le1 q₂ (by
      rcases hmult2 (q₂ I₀) with h | h <;> omega)
    rw [hagree I₁ hI₁mem.left hI₁mem.right] at hq2_ne
    have hfin2 : ∀ x y z : ZMod 2, x ≠ z → y ≠ z → x = y := by decide
    exact hfin2 (q₂ I₀) (q₁ I₀) (q₁ I₁) hq2_ne hq1_ne
  · have hb3 : 3 ≤ b := by omega
    have hq1_val : #(𝒜.filter fun I => q₁ I = q₁ I₀) = b - 1 := by
      rcases hcover1 I₀ hI₀ with h | h <;> rw [h] <;> assumption
    have hsub : (𝒜.erase I₀).filter (fun I => q₁ I = q₁ I₀) ⊆
        𝒜.filter (fun I => q₂ I = q₁ I₀) := by
      intro I hI
      rw [mem_filter, mem_erase] at hI
      exact mem_filter.mpr ⟨hI.left.right, (hagree I hI.left.right hI.left.left).trans hI.right⟩
    have herase_card : #((𝒜.erase I₀).filter fun I => q₁ I = q₁ I₀) = b - 2 := by
      have heq : (𝒜.erase I₀).filter (fun I => q₁ I = q₁ I₀) =
          (𝒜.filter fun I => q₁ I = q₁ I₀).erase I₀ := by
        ext I; simp only [mem_filter, mem_erase]; tauto
      have hmem_I₀ : I₀ ∈ 𝒜.filter (fun I => q₁ I = q₁ I₀) := mem_filter.mpr ⟨hI₀, rfl⟩
      rw [heq, card_erase_of_mem hmem_I₀, hq1_val]
      omega
    have hge : b - 2 ≤ #(𝒜.filter fun I => q₂ I = q₁ I₀) := by
      rw [← herase_card]; exact card_le_card hsub
    have hEq_b1 : #(𝒜.filter fun I => q₂ I = q₁ I₀) = b - 1 := by
      rcases hmult2 (q₁ I₀) with h | h <;> omega
    by_contra hne
    have hsub2 : 𝒜.filter (fun I => q₂ I = q₁ I₀) ⊆
        (𝒜.erase I₀).filter (fun I => q₁ I = q₁ I₀) := by
      intro I hI
      rw [mem_filter] at hI
      have hIne : I ≠ I₀ := fun h => hne (h ▸ hI.right)
      rw [mem_filter, mem_erase]
      exact ⟨⟨hIne, hI.left⟩, (hagree I hI.left hIne).symm.trans hI.right⟩
    have hle := card_le_card hsub2
    omega

private theorem inverse_egz_block_mono {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b)
    {α : Type u} [DecidableEq α] (S : Finset α) (𝒜 : Finset (Finset α)) (f : α → ZMod p)
    (h𝒜card : #𝒜 = 2 * b - 2) (h𝒜disj : (𝒜 : Set (Finset α)).Pairwise _root_.Disjoint)
    (h𝒜 : ∀ I ∈ 𝒜, I ⊆ S ∧ #I = p ∧ ∑ i ∈ I, f i = 0)
    (hno_2b1 : ∀ (ℬ : Finset (Finset α)), #ℬ = 2 * b - 1 →
      (ℬ : Set (Finset α)).Pairwise _root_.Disjoint →
      (∀ I ∈ ℬ, I ⊆ S ∧ #I = p ∧ ∑ i ∈ I, f i = 0) → False)
    (hR_card : #(S \ 𝒜.biUnion id) = 2 * p - 2)
    (hR₀_card : #((S \ 𝒜.biUnion id).filter fun i => f i = 0) = p - 1)
    (hR₁_card : #((S \ 𝒜.biUnion id).filter fun i => f i = 1) = p - 1)
    {I : Finset α} (hI : I ∈ 𝒜) :
    (∀ i ∈ I, f i = 0) ∨ (∀ i ∈ I, f i = 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := hp.one_le
  have hp2 : 2 ≤ p := hp.two_le
  let R := S \ 𝒜.biUnion id
  let R₀ := R.filter fun i => f i = 0
  let R₁ := R.filter fun i => f i = 1
  have hR₀₁_disj : _root_.Disjoint R₀ R₁ := disjoint_filter_eq R f zero_ne_one
  have hR₀₁_union : R₀ ∪ R₁ = R :=
    eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
      (by rw [card_union_of_disjoint hR₀₁_disj, hR₀_card, hR₁_card, hR_card]; omega)
  have hIR_disj : _root_.Disjoint I R :=
    disjoint_sdiff.mono_left (subset_biUnion_of_mem id hI)
  have hsub_disj_𝒜 : ∀ {X : Finset α}, X ⊆ I ∪ R → ∀ I' ∈ 𝒜.erase I, _root_.Disjoint X I' :=
    fun hX I' hI' => (disjoint_union_left.mpr ⟨h𝒜disj hI (mem_erase.mp hI').2
      (mem_erase.mp hI').1.symm, disjoint_sdiff.symm.mono_right
      (subset_biUnion_of_mem id (mem_erase.mp hI').2)⟩).mono_left hX
  have hrem_igz : ∀ J ⊆ I ∪ R, #J = p → ∑ i ∈ J, f i = 0 →
      ∃ a₁ b₁ : ZMod p,
        #(((I ∪ R) \ J).filter fun i => f i = a₁) = p - 1 ∧
        #(((I ∪ R) \ J).filter fun i => f i = b₁) = p - 1 ∧
        ∀ x ∈ (I ∪ R) \ J, f x = a₁ ∨ f x = b₁ := by
    intro J hJsub hJcard hJsum
    have hrem_card : #((I ∪ R) \ J) = 2 * p - 2 := by
      rw [card_sdiff_of_subset hJsub, card_union_of_disjoint hIR_disj, (h𝒜 I hI).right.left,
        hR_card, hJcard]
      omega
    suffices hnoK : ∀ K ⊆ (I ∪ R) \ J, #K = p → ∑ i ∈ K, f i ≠ 0 by
      obtain ⟨a₁, b₁, hab₁, ha₁, hb₁⟩ := inverse_egz_finset_prime hp ((I ∪ R) \ J) hrem_card f hnoK
      exact ⟨a₁, b₁, ha₁, hb₁, cover_of_two_fibers hp2 hrem_card hab₁ ha₁ hb₁⟩
    intro K hKsub hKcard hKsum
    have hJK_disj : _root_.Disjoint J K := disjoint_sdiff.mono_right hKsub
    have hJ_disj_𝒜 := hsub_disj_𝒜 hJsub
    have hK_disj_𝒜 := hsub_disj_𝒜 (hKsub.trans sdiff_subset)
    have hJnot := notMem_of_disjoint_nonempty (card_pos.mp (by omega)) hJ_disj_𝒜
    have hK_disj_ins : ∀ X ∈ insert J (𝒜.erase I), _root_.Disjoint K X := fun X hX =>
      (mem_insert.mp hX).elim (fun h => h ▸ hJK_disj.symm) (hK_disj_𝒜 X)
    have hKnot := notMem_of_disjoint_nonempty (card_pos.mp (by omega)) hK_disj_ins
    refine hno_2b1 (insert K (insert J (𝒜.erase I)))
      (by rw [card_insert_of_notMem hKnot, card_insert_of_notMem hJnot, card_erase_of_mem hI,
        h𝒜card]; omega)
      (pairwise_disjoint_insert (pairwise_disjoint_insert (h𝒜disj.mono (erase_subset I 𝒜))
        hJ_disj_𝒜) hK_disj_ins)
      fun X hX => ?_
    rcases mem_insert.mp hX with rfl | hX
    · exact ⟨(hKsub.trans sdiff_subset).trans (union_subset (h𝒜 I hI).left sdiff_subset),
        hKcard, hKsum⟩
    · exact (mem_insert.mp hX).elim
        (fun h => h ▸ ⟨hJsub.trans (union_subset (h𝒜 I hI).left sdiff_subset), hJcard, hJsum⟩)
        fun h => h𝒜 X (mem_erase.mp h).right
  have hall01 : ∀ z ∈ I, f z = 0 ∨ f z = 1 := by
    intro z hz
    by_contra hnot
    push Not at hnot
    obtain ⟨hz0, hz1⟩ := hnot
    have hno_hit : ∀ (t other : ZMod p) (Rt Rother : Finset α),
        Rt ∪ Rother = R → _root_.Disjoint Rt Rother →
        #Rt = p - 1 → #Rother = p - 1 →
        (∀ x ∈ Rt, f x = t) → (∀ x ∈ Rother, f x = other) →
        f z ≠ t → f z ≠ other →
        ∀ x₀ ∈ I, f x₀ = t → False := by
      intro t other Rt Rother hU_R hdisj_R hRt_c hRoth_c hRt_v hRoth_v hzt hzo x₀ hx₀I hx₀
      have hRt_sub : Rt ⊆ R := hU_R ▸ subset_union_left
      have hRoth_sub : Rother ⊆ R := hU_R ▸ subset_union_right
      let J := insert x₀ Rt
      have hx₀Rt : x₀ ∉ Rt := fun hm => Finset.disjoint_left.mp hIR_disj hx₀I (hRt_sub hm)
      have hJsub : J ⊆ I ∪ R :=
        insert_subset (mem_union_left R hx₀I) (hRt_sub.trans subset_union_right)
      have hJcard : #J = p := (card_insert_of_notMem hx₀Rt).trans (hRt_c ▸ Nat.sub_add_cancel hp1)
      have hJsum : ∑ i ∈ J, f i = 0 := sum_const_zmod_eq_zero hJcard fun i hi =>
        (mem_insert.mp hi).elim (fun h => h ▸ hx₀) (hRt_v i)
      obtain ⟨a₁, b₁, ha₁, hb₁, hcover_rem⟩ := hrem_igz J hJsub hJcard hJsum
      have hrem_eq : (I ∪ R) \ J = I.erase x₀ ∪ Rother := by
        ext x
        simp only [J, ← hU_R, mem_sdiff, mem_union, mem_insert, mem_erase, not_or]
        have hIR := Finset.disjoint_left.mp hIR_disj
        exact ⟨fun ⟨hx, hne, hnt⟩ =>
            hx.elim (fun h => Or.inl ⟨hne, h⟩) fun h => Or.inr (h.resolve_left hnt),
          fun hx => hx.elim (fun ⟨hne, h⟩ => ⟨Or.inl h, hne, fun ht => hIR h (hRt_sub ht)⟩)
            fun h => ⟨Or.inr (Or.inr h), fun he => hIR (he ▸ hx₀I) (hRoth_sub h),
              fun ht => Finset.disjoint_left.mp hdisj_R ht h⟩⟩
      have ho_in : Rother ⊆ ((I ∪ R) \ J).filter fun i => f i = other := fun x hx =>
        mem_filter.mpr ⟨hrem_eq.symm ▸ mem_union_right _ hx, hRoth_v x hx⟩
      obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #Rother)
      have hoab : other = a₁ ∨ other = b₁ :=
        (mem_filter.mp (ho_in hy)).right ▸ hcover_rem y (mem_filter.mp (ho_in hy)).left
      have ho_exact : ((I ∪ R) \ J).filter (fun i => f i = other) = Rother :=
        (eq_of_subset_of_card_le ho_in (by
          rw [hRoth_c]
          exact (hoab.elim (fun h => h ▸ ha₁) (fun h => h ▸ hb₁)).le)).symm
      have hneo : ∀ x ∈ I.erase x₀, f x ≠ other := fun x hx ho =>
        Finset.disjoint_left.mp hIR_disj (erase_subset x₀ I hx)
          (hRoth_sub (ho_exact ▸ mem_filter.mpr ⟨hrem_eq.symm ▸ mem_union_left Rother hx, ho⟩))
      have hz_rem : z ∈ (I ∪ R) \ J :=
        hrem_eq.symm ▸ mem_union_left Rother (mem_erase.mpr ⟨fun h => hzt (h ▸ hx₀), hz⟩)
      have hI_const : ∀ x ∈ I.erase x₀, f x = f z := fun x hx => by
        have hx_rem : x ∈ (I ∪ R) \ J := hrem_eq.symm ▸ mem_union_left Rother hx
        rcases hoab with hoa | hob
        · rw [(hcover_rem x hx_rem).resolve_left (hoa ▸ hneo x hx),
            (hcover_rem z hz_rem).resolve_left (hoa ▸ hzo)]
        · rw [(hcover_rem x hx_rem).resolve_right (hob ▸ hneo x hx),
            (hcover_rem z hz_rem).resolve_right (hob ▸ hzo)]
      have hsumI := (h𝒜 I hI).right.right
      rw [← add_sum_erase I f hx₀I, hx₀, sum_congr rfl hI_const, sum_const,
        card_erase_of_mem hx₀I, (h𝒜 I hI).right.left, nsmul_eq_mul, Nat.cast_sub hp1,
        Nat.cast_one, CharP.cast_eq_zero, zero_sub, neg_one_mul] at hsumI
      exact hzt (by linear_combination -hsumI)
    by_cases hex0 : ∃ x₀ ∈ I, f x₀ = 0
    · exact hex0.elim fun x₀ ⟨hx₀I, hx₀⟩ =>
        hno_hit 0 1 R₀ R₁ hR₀₁_union hR₀₁_disj hR₀_card hR₁_card
          (fun _ hx => (mem_filter.mp hx).right) (fun _ hx => (mem_filter.mp hx).right)
          hz0 hz1 x₀ hx₀I hx₀
    · by_cases hex1 : ∃ x₁ ∈ I, f x₁ = 1
      · exact hex1.elim fun x₁ ⟨hx₁I, hx₁⟩ =>
          hno_hit 1 0 R₁ R₀ (union_comm R₀ R₁ ▸ hR₀₁_union) hR₀₁_disj.symm hR₁_card hR₀_card
            (fun _ hx => (mem_filter.mp hx).right) (fun _ hx => (mem_filter.mp hx).right)
            hz1 hz0 x₁ hx₁I hx₁
      · push Not at hex0 hex1
        let r := (f z).val
        have hr_lt : r < p := ZMod.val_lt _
        have hr2 : 2 ≤ r := by
          have h0 : r ≠ 0 := fun h => hz0 <| by
            rw [← ZMod.natCast_zmod_val (f z), show (f z).val = 0 from h, Nat.cast_zero]
          have h1 : r ≠ 1 := fun h => hz1 <| by
            rw [← ZMod.natCast_zmod_val (f z), show (f z).val = 1 from h, Nat.cast_one]
          omega
        obtain ⟨B₁, hB₁sub, hB₁card⟩ := exists_subset_card_eq (s := R₁) (n := p - r)
          (by rw [hR₁_card]; omega)
        obtain ⟨B₀, hB₀sub, hB₀card⟩ := exists_subset_card_eq (s := R₀) (n := r - 1)
          (by rw [hR₀_card]; omega)
        let J := insert z (B₁ ∪ B₀)
        have hB₁B₀ : _root_.Disjoint B₁ B₀ := hR₀₁_disj.symm.mono hB₁sub hB₀sub
        have hB_sub : B₁ ∪ B₀ ⊆ R :=
          union_subset (hB₁sub.trans (filter_subset _ _)) (hB₀sub.trans (filter_subset _ _))
        have hzNotB : z ∉ B₁ ∪ B₀ := fun hm => Finset.disjoint_left.mp hIR_disj hz (hB_sub hm)
        have hJsub : J ⊆ I ∪ R :=
          insert_subset (mem_union_left R hz) (hB_sub.trans subset_union_right)
        have hJcard : #J = p := by
          rw [card_insert_of_notMem hzNotB, card_union_of_disjoint hB₁B₀, hB₁card, hB₀card]
          omega
        have hJsum : ∑ i ∈ J, f i = 0 := by
          rw [sum_insert hzNotB, sum_union hB₁B₀,
            sum_congr rfl fun i hi => (mem_filter.mp (hB₁sub hi)).right, sum_const, hB₁card,
            nsmul_eq_mul, mul_one,
            sum_eq_zero fun i hi => (mem_filter.mp (hB₀sub hi)).right, add_zero,
            ← ZMod.natCast_zmod_val (f z), ← Nat.cast_add,
            show r + (p - r) = p by omega, CharP.cast_eq_zero]
        obtain ⟨a₁, b₁, _, _, hcover_rem⟩ := hrem_igz J hJsub hJcard hJsum
        obtain ⟨y₀, hy₀⟩ := card_pos.mp
          (by rw [card_sdiff_of_subset hB₀sub, hR₀_card, hB₀card]; omega : 0 < #(R₀ \ B₀))
        obtain ⟨y₁, hy₁⟩ := card_pos.mp
          (by rw [card_sdiff_of_subset hB₁sub, hR₁_card, hB₁card]; omega : 0 < #(R₁ \ B₁))
        obtain ⟨z', hz'⟩ := card_pos.mp
          (by rw [card_erase_of_mem hz, (h𝒜 I hI).right.left]; omega : 0 < #(I.erase z))
        have hR_rem : ∀ {x}, x ∈ R → x ∉ B₁ → x ∉ B₀ → x ∈ (I ∪ R) \ J := fun hxR hx1 hx0 =>
          mem_sdiff.mpr ⟨mem_union_right I hxR, by
            simp only [J, mem_insert, mem_union, not_or]
            exact ⟨fun h => Finset.disjoint_left.mp hIR_disj (h ▸ hz) hxR, hx1, hx0⟩⟩
        have hy₀_rem := hR_rem (filter_subset _ _ (mem_sdiff.mp hy₀).1)
          (fun h => Finset.disjoint_left.mp hR₀₁_disj (mem_sdiff.mp hy₀).1 (hB₁sub h))
          (mem_sdiff.mp hy₀).2
        have hy₁_rem := hR_rem (filter_subset _ _ (mem_sdiff.mp hy₁).1)
          (mem_sdiff.mp hy₁).2
          (fun h => Finset.disjoint_left.mp hR₀₁_disj (hB₀sub h) (mem_sdiff.mp hy₁).1)
        have hz'_rem : z' ∈ (I ∪ R) \ J :=
          mem_sdiff.mpr ⟨mem_union_left R (mem_erase.mp hz').2, by
            simp only [J, mem_insert, not_or]
            exact ⟨(mem_erase.mp hz').1,
              fun h => Finset.disjoint_left.mp hIR_disj (mem_erase.mp hz').2 (hB_sub h)⟩⟩
        have hz'I : z' ∈ I := (mem_erase.mp hz').right
        rcases (mem_filter.mp (mem_sdiff.mp hy₀).1).2 ▸ hcover_rem y₀ hy₀_rem with h0 | h0 <;>
          rcases (mem_filter.mp (mem_sdiff.mp hy₁).1).2 ▸ hcover_rem y₁ hy₁_rem with h1 | h1
        · exact zero_ne_one (h0.trans h1.symm)
        · exact (hcover_rem z' hz'_rem).elim (fun h => hex0 z' hz'I (h.trans h0.symm))
            (fun h => hex1 z' hz'I (h.trans h1.symm))
        · exact (hcover_rem z' hz'_rem).elim (fun h => hex1 z' hz'I (h.trans h1.symm))
            (fun h => hex0 z' hz'I (h.trans h0.symm))
        · exact zero_ne_one (h0.trans h1.symm)
  let I₁ := I.filter fun i => f i = 1
  have hsum1 : ∑ i ∈ I, f i = (#I₁ : ZMod p) :=
    sum_eq_card_filter_of_ite I f (fun i => f i = 1) fun i hi =>
      (hall01 i hi).elim (fun h0 => by simp only [h0, zero_ne_one, ↓reduceIte])
        (fun h1 => by simp only [h1, ↓reduceIte])
  have hI₁dvd : p ∣ #I₁ := by
    rw [← ZMod.natCast_eq_zero_iff, ← hsum1]
    exact (h𝒜 I hI).right.right
  have hI₁le : #I₁ ≤ p := (card_le_card (filter_subset _ _)).trans_eq (h𝒜 I hI).right.left
  rcases eq_zero_or_eq_of_dvd_of_lt hI₁dvd (by omega) with h0 | hp_eq
  · exact Or.inl fun i hi => (hall01 i hi).resolve_right fun hi1 =>
      (filter_eq_empty_iff.mp (card_eq_zero.mp h0)) hi hi1
  · have heq : I₁ = I := eq_of_subset_of_card_le (filter_subset _ _)
      (by rw [hp_eq, (h𝒜 I hI).right.left])
    exact Or.inr fun i hi => (mem_filter.mp (show i ∈ I₁ from heq.symm ▸ hi)).right

private theorem inverse_egz_block_swap {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b)
    (ih_b : ∀ {β : Type u} (T : Finset β), #T = 2 * b - 2 → ∀ t : β → ZMod b,
      (∀ J ⊆ T, #J = b → ∑ j ∈ J, t j ≠ 0) →
      ∃ α β₀ : ZMod b, IsUnit (β₀ - α) ∧
        #(T.filter fun j => t j = α) = b - 1 ∧
        #(T.filter fun j => t j = β₀) = b - 1)
    {α : Type u} [DecidableEq α] (S : Finset α) (𝒜 : Finset (Finset α))
    (s' : α → ZMod (p * b))
    (h𝒜card : #𝒜 = 2 * b - 2) (h𝒜disj : (𝒜 : Set (Finset α)).Pairwise _root_.Disjoint)
    (h𝒜 : ∀ I ∈ 𝒜, I ⊆ S ∧ #I = p ∧
      ∑ i ∈ I, ZMod.castHom (dvd_mul_right p b) (ZMod p) (s' i) = 0)
    (hcontra_b_blocks : ∀ (𝒞 : Finset (Finset α)), #𝒞 = b →
      (𝒞 : Set (Finset α)).Pairwise _root_.Disjoint →
      (∀ I ∈ 𝒞, I ⊆ S ∧ #I = p ∧
        ∑ i ∈ I, ZMod.castHom (dvd_mul_right p b) (ZMod p) (s' i) = 0) →
      ∑ I ∈ 𝒞, (((∑ i ∈ I, (s' i).val) / p : ℕ) : ZMod b) = 0 → False)
    {I : Finset α} (hI : I ∈ 𝒜) {x₁ : α} (hx₁ : x₁ ∈ I)
    {x₂ : α} (hx₂ : x₂ ∈ S \ 𝒜.biUnion id)
    (hπeq : ZMod.castHom (dvd_mul_right p b) (ZMod p) (s' x₁) =
      ZMod.castHom (dvd_mul_right p b) (ZMod p) (s' x₂)) :
    s' x₂ = s' x₁ := by
  have hp1 : 1 ≤ p := hp.one_le
  have hb1 : 1 ≤ b := by omega
  have : NeZero (p * b) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  let π : ZMod (p * b) →+* ZMod p := ZMod.castHom (dvd_mul_right p b) (ZMod p)
  let q : Finset α → ZMod b := fun J => (((∑ i ∈ J, (s' i).val) / p : ℕ) : ZMod b)
  have h𝒜_no_b : ∀ ℬ ⊆ 𝒜, #ℬ = b → ∑ J ∈ ℬ, q J ≠ 0 := fun ℬ hℬsub hℬcard hℬsum =>
    hcontra_b_blocks ℬ hℬcard (h𝒜disj.mono hℬsub) (fun J hJ => h𝒜 J (hℬsub hJ)) hℬsum
  have h𝒜_igz := ih_b 𝒜 h𝒜card q h𝒜_no_b
  let I' := insert x₂ (I.erase x₁)
  have hx₂I : x₂ ∉ I := fun hm =>
    Finset.disjoint_left.mp (disjoint_sdiff.mono_left (subset_biUnion_of_mem id hI)) hm hx₂
  have hI'card : #I' = p := by
    rw [card_insert_of_notMem (fun hm => hx₂I (erase_subset x₁ I hm)),
      card_erase_of_mem hx₁, (h𝒜 I hI).right.left]
    omega
  have hI'sum : ∑ i ∈ I', π (s' i) = 0 := by
    rw [sum_insert (fun hm => hx₂I (erase_subset x₁ I hm)), ← hπeq,
      add_sum_erase I (fun i => π (s' i)) hx₁]
    exact (h𝒜 I hI).right.right
  let q' : Finset α → ZMod b := fun J => if J = I then q I' else q J
  have h𝒜_no_b' : ∀ ℬ ⊆ 𝒜, #ℬ = b → ∑ J ∈ ℬ, q' J ≠ 0 := by
    intro ℬ hℬsub hℬcard hℬsum
    by_cases hIℬ : I ∈ ℬ
    · let ℬ' := insert I' (ℬ.erase I)
      have hI'disj : ∀ J ∈ ℬ.erase I, _root_.Disjoint I' J := fun J hJ => by
        rw [mem_erase] at hJ
        have hIJ := h𝒜disj hI (hℬsub hJ.right) hJ.left.symm
        have hx₂J : x₂ ∉ J := fun hm => Finset.disjoint_left.mp
          (disjoint_sdiff.mono_left (subset_biUnion_of_mem id (hℬsub hJ.right))) hm hx₂
        rw [disjoint_left]
        intro y hyI' hyJ
        rcases mem_insert.mp hyI' with rfl | hyI
        · exact hx₂J hyJ
        · exact Finset.disjoint_left.mp hIJ (erase_subset x₁ I hyI) hyJ
      have hI'not := notMem_of_disjoint_nonempty (card_pos.mp (by omega)) hI'disj
      refine hcontra_b_blocks ℬ'
        (by rw [card_insert_of_notMem hI'not, card_erase_of_mem hIℬ, hℬcard]; omega)
        (pairwise_disjoint_insert (h𝒜disj.mono ((erase_subset I ℬ).trans hℬsub)) hI'disj)
        (fun J hJ => ?_) ?_
      · rcases mem_insert.mp hJ with rfl | hJ
        · exact ⟨insert_subset (sdiff_subset hx₂) ((erase_subset x₁ I).trans (h𝒜 I hI).left),
            hI'card, hI'sum⟩
        · exact h𝒜 J (hℬsub (erase_subset I ℬ hJ))
      · rw [sum_insert hI'not]
        rw [← add_sum_erase ℬ q' hIℬ] at hℬsum
        have hq'I : q' I = q I' := by simp only [q', ↓reduceIte]
        have hq'_er : ∑ J ∈ ℬ.erase I, q' J = ∑ J ∈ ℬ.erase I, q J :=
          sum_congr rfl fun J hJ => by simp only [q', (mem_erase.mp hJ).left, ↓reduceIte]
        rwa [hq'I, hq'_er] at hℬsum
    · apply h𝒜_no_b ℬ hℬsub hℬcard
      rw [← hℬsum]
      exact sum_congr rfl fun J hJ => by
        have hne : J ≠ I := fun heq => hIℬ (heq ▸ hJ)
        simp only [q', hne, ↓reduceIte]
  have hq_eq : q' I = q I := swap_rigidity_zmod hb 𝒜 h𝒜card I hI q q'
    (fun J _ hne => by simp only [q', hne, ↓reduceIte]) h𝒜_igz (ih_b 𝒜 h𝒜card q' h𝒜_no_b')
  simp only [q', ↓reduceIte] at hq_eq
  have hdvd1 : p ∣ ∑ i ∈ I, (s' i).val :=
    dvd_sum_val_of_castHom_eq_zero hp1 hb1 I s' (h𝒜 I hI).right.right
  have hdvd2 : p ∣ ∑ i ∈ I', (s' i).val := dvd_sum_val_of_castHom_eq_zero hp1 hb1 I' s' hI'sum
  have hmul_modeq : ∑ i ∈ I', (s' i).val ≡ ∑ i ∈ I, (s' i).val [MOD p * b] := by
    change (∑ i ∈ I', (s' i).val) % (p * b) = (∑ i ∈ I, (s' i).val) % (p * b)
    rw [← Nat.mul_div_cancel' hdvd2, ← Nat.mul_div_cancel' hdvd1,
      Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
    exact congrArg (p * ·) ((ZMod.natCast_eq_natCast_iff _ _ b).mp hq_eq)
  have hsum_eq : ∑ i ∈ I', s' i = ∑ i ∈ I, s' i := by
    rw [zmod_sum_eq_cast_sum_val, zmod_sum_eq_cast_sum_val,
      (ZMod.natCast_eq_natCast_iff _ _ (p * b)).mpr hmul_modeq]
  rw [sum_insert (fun hm => hx₂I (erase_subset x₁ I hm)), ← add_sum_erase I s' hx₁] at hsum_eq
  exact add_right_cancel hsum_eq

private theorem inverse_egz_isUnit_sub_of_two_fibers {n : ℕ} (hn : 2 ≤ n)
    {α : Type u} {S U V : Finset α} {s' : α → ZMod n} {a' b' : ZMod n}
    (hU_sub : U ⊆ S) (hV_sub : V ⊆ S) (hU_card : #U = n - 1) (hV_card : #V = n - 1)
    (hUV_disj : _root_.Disjoint U V) (ha' : ∀ x ∈ U, s' x = a') (hb' : ∀ x ∈ V, s' x = b')
    (ha'b'_ne : a' ≠ b') (hs'_no : ∀ I ⊆ S, #I = n → ∑ i ∈ I, s' i ≠ 0) :
    IsUnit (b' - a') := by
  classical
  have : NeZero n := ⟨by omega⟩
  rw [← ZMod.natCast_zmod_val (b' - a'), ZMod.isUnit_iff_coprime, Nat.Coprime]
  by_contra hne1
  let d := (b' - a').val.gcd n
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right _ _
  have hd_dvd_v : d ∣ (b' - a').val := Nat.gcd_dvd_left _ _
  have hn_pos : 0 < n := by omega
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hn_pos
  have hd_lt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn_pos hd_dvd_n) fun hdeq => by
    have hzero : b' - a' = 0 := by
      rw [← ZMod.natCast_zmod_val (b' - a'), ZMod.natCast_eq_zero_iff]
      exact (dvd_of_eq hdeq.symm).trans hd_dvd_v
    exact ha'b'_ne (sub_eq_zero.mp hzero).symm
  let k := n / d
  have hk_pos : 1 ≤ k := Nat.div_pos hd_lt.le hd_pos
  have hk_lt : k < n := Nat.div_lt_self hn_pos (by omega)
  obtain ⟨J₁, hJ₁sub, hJ₁card⟩ := exists_subset_card_eq (s := V) (n := k) (by omega)
  obtain ⟨J₀, hJ₀sub, hJ₀card⟩ := exists_subset_card_eq (s := U) (n := n - k) (by omega)
  have hJdisj : _root_.Disjoint J₀ J₁ := hUV_disj.mono hJ₀sub hJ₁sub
  apply hs'_no (J₀ ∪ J₁) (union_subset (hJ₀sub.trans hU_sub) (hJ₁sub.trans hV_sub))
    (by rw [card_union_of_disjoint hJdisj, hJ₀card, hJ₁card]; omega)
  rw [sum_union hJdisj, sum_congr rfl fun i hi => ha' i (hJ₀sub hi), sum_const, hJ₀card,
    sum_congr rfl fun i hi => hb' i (hJ₁sub hi), sum_const, hJ₁card, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub hk_lt.le, CharP.cast_eq_zero, zero_sub,
    show -(k : ZMod n) * a' + (k : ZMod n) * b' = (k : ZMod n) * (b' - a') by ring,
    ← ZMod.natCast_zmod_val (b' - a'), ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  obtain ⟨q, hq⟩ := hd_dvd_v
  exact ⟨q, by rw [hq, ← mul_assoc, Nat.div_mul_cancel hd_dvd_n]⟩

/-- Composite step of the forward direction of Inverse EGZ: `IGZ p ∧ IGZ b → IGZ (p * b)`. -/
private theorem inverse_egz_finset_mul {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b)
    (ih_b : ∀ {β : Type u} (T : Finset β), #T = 2 * b - 2 → ∀ t : β → ZMod b,
      (∀ J ⊆ T, #J = b → ∑ j ∈ J, t j ≠ 0) →
      ∃ α β₀ : ZMod b, IsUnit (β₀ - α) ∧
        #(T.filter fun j => t j = α) = b - 1 ∧
        #(T.filter fun j => t j = β₀) = b - 1)
    {α : Type u} (S : Finset α) (hS : #S = 2 * (p * b) - 2) (s : α → ZMod (p * b))
    (hno : ∀ I ⊆ S, #I = p * b → ∑ i ∈ I, s i ≠ 0) :
    ∃ a b₀ : ZMod (p * b), IsUnit (b₀ - a) ∧
      #(S.filter fun i => s i = a) = p * b - 1 ∧
      #(S.filter fun i => s i = b₀) = p * b - 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := hp.one_le
  have hp2 : 2 ≤ p := hp.two_le
  have hb1 : 1 ≤ b := by omega
  have hpb_ge : 2 * p ≤ p * b := by rw [mul_comm p b]; exact Nat.mul_le_mul_right p hb
  have : NeZero (p * b) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  let π : ZMod (p * b) →+* ZMod p := ZMod.castHom (dvd_mul_right p b) (ZMod p)
  -- Step A: extract `2 * b - 2` pairwise disjoint `p`-blocks summing to `0` mod `p`.
  obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ := extract_disjoint_blocks
    (fun I => #I = p ∧ ∑ i ∈ I, π (s i) = 0) p
    (fun I hI => card_pos.mp (by omega))
    (fun I hI => le_of_eq hI.left)
    S (2 * b - 2) (2 * p - 1)
    (fun R _ hR => ZMod.erdos_ginzburg_ziv (π ∘ s) hR)
    (fun j hj => by
      have hjle : j + 1 ≤ 2 * b - 2 := hj
      have hmul : (j + 1) * p ≤ (2 * b - 2) * p := Nat.mul_le_mul_right p hjle
      have hjp : (j + 1) * p = j * p + p := Nat.succ_mul j p
      have hsub : (2 * b - 2) * p = 2 * (p * b) - 2 * p := by rw [Nat.sub_mul]; ring_nf
      omega)
  let U_bi := 𝒜.biUnion id
  have hU_sub : U_bi ⊆ S := biUnion_subset.mpr fun I hI => (h𝒜 I hI).left
  have hU_card : #U_bi = (2 * b - 2) * p := by
    rw [card_biUnion_const h𝒜disj (fun I hI => (h𝒜 I hI).right.left), h𝒜card]
  let R := S \ U_bi
  have hR_card : #R = 2 * p - 2 := by
    rw [card_sdiff_of_subset hU_sub, hS, hU_card]
    have hmul : (2 * b - 2) * p = 2 * (p * b) - 2 * p := by rw [Nat.sub_mul]; ring_nf
    omega
  -- Helper: `b` pairwise disjoint `p`-blocks with mod-`p` zero sums and zero quotient sum mod `b`
  -- combine to a `p * b`-element zero-sum block in `ZMod (p * b)`.
  have hcontra_b_blocks : ∀ (f : α → ZMod (p * b)),
      (∀ I ⊆ S, #I = p * b → ∑ i ∈ I, f i ≠ 0) →
      ∀ (𝒞 : Finset (Finset α)), #𝒞 = b →
        (𝒞 : Set (Finset α)).Pairwise _root_.Disjoint →
        (∀ I ∈ 𝒞, I ⊆ S ∧ #I = p ∧ ∑ i ∈ I, π (f i) = 0) →
        ∑ I ∈ 𝒞, (((∑ i ∈ I, (f i).val) / p : ℕ) : ZMod b) = 0 → False := by
    intro f hfno 𝒞 h𝒞card h𝒞disj h𝒞 h𝒞sum
    apply hfno (𝒞.biUnion id) (biUnion_subset.mpr fun I hI => (h𝒞 I hI).left)
      (by rw [card_biUnion_const h𝒞disj (fun I hI => (h𝒞 I hI).right.left), h𝒞card, mul_comm])
    refine zmod_sum_eq_zero_of_dvd hp1 hb1 (𝒞.biUnion id) f ?_
    exact mul_dvd_sum_biUnion_of_quot_zero 𝒞 h𝒞disj (fun i => (f i).val)
      (fun I hI => dvd_sum_val_of_castHom_eq_zero hp1 hb1 I f (h𝒞 I hI).right.right) h𝒞sum
  -- Helper: any `f` avoiding `p * b`-zero-sums has no `2 * b - 1` disjoint `p`-blocks mod `p`.
  have hno_2b1 : ∀ (f : α → ZMod (p * b)),
      (∀ I ⊆ S, #I = p * b → ∑ i ∈ I, f i ≠ 0) →
      ∀ (ℬ : Finset (Finset α)), #ℬ = 2 * b - 1 →
        (ℬ : Set (Finset α)).Pairwise _root_.Disjoint →
        (∀ I ∈ ℬ, I ⊆ S ∧ #I = p ∧ ∑ i ∈ I, π (f i) = 0) → False := by
    intro f hfno ℬ hℬcard hℬdisj hℬ
    obtain ⟨𝒞, h𝒞sub, h𝒞card, h𝒞sum⟩ := ZMod.erdos_ginzburg_ziv (s := ℬ)
      (fun I => (((∑ i ∈ I, (f i).val) / p : ℕ) : ZMod b)) (by rw [hℬcard])
    exact hcontra_b_blocks f hfno 𝒞 h𝒞card (hℬdisj.mono h𝒞sub) (fun I hI => hℬ I (h𝒞sub hI)) h𝒞sum
  -- Step B: `R` avoids `p`-zero-sums mod `p`, hence by `IGZ p` has `(p - 1, p - 1)` mod `p`.
  have hR_no : ∀ I ⊆ R, #I = p → ∑ i ∈ I, π (s i) ≠ 0 := by
    intro I₀ hI₀sub hI₀card hI₀sum
    have hI₀disj : ∀ I ∈ 𝒜, _root_.Disjoint I₀ I := fun I hI =>
      sdiff_disjoint.mono hI₀sub (subset_biUnion_of_mem id hI)
    have hI₀notmem := notMem_of_disjoint_nonempty (card_pos.mp (by omega)) hI₀disj
    refine hno_2b1 s hno (insert I₀ 𝒜) (by rw [card_insert_of_notMem hI₀notmem, h𝒜card]; omega)
      (pairwise_disjoint_insert h𝒜disj hI₀disj) fun I hI => ?_
    rcases mem_insert.mp hI with rfl | hI
    · exact ⟨hI₀sub.trans sdiff_subset, hI₀card, hI₀sum⟩
    · exact h𝒜 I hI
  obtain ⟨u, v, huv_unit, hRu, hRv⟩ := inverse_egz_finset_prime hp R hR_card (π ∘ s) hR_no
  have huv_ne : v - u ≠ 0 := huv_unit.ne_zero
  -- Step C: affine normalization `s' i = cu.val * (s i - u₀)` via `ZMod.unitsMap_surjective`.
  obtain ⟨cu, hcu⟩ := ZMod.unitsMap_surjective (dvd_mul_right p b) huv_unit.unit⁻¹
  have hc_cast : π cu.val = (v - u)⁻¹ := by
    simpa only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_inv_eq_inv_val,
      IsUnit.unit_spec] using congrArg Units.val hcu
  let u₀ : ZMod (p * b) := (u.val : ZMod (p * b))
  let s' : α → ZMod (p * b) := fun i => cu.val * (s i - u₀)
  have hπ_s' : ∀ i, π (s' i) = (v - u)⁻¹ * (π (s i) - u) := fun i => by
    change π (cu.val * (s i - u₀)) = _
    rw [map_mul, map_sub, hc_cast,
      show π u₀ = u by
        change ZMod.castHom (dvd_mul_right p b) (ZMod p) (u.val : ZMod (p * b)) = u
        rw [map_natCast, ZMod.natCast_zmod_val]]
  have hs'_no : ∀ I ⊆ S, #I = p * b → ∑ i ∈ I, s' i ≠ 0 := by
    intro I hIsub hIcard hsum
    apply hno I hIsub hIcard
    have hcalc : ∑ i ∈ I, s' i = cu.val * ∑ i ∈ I, s i := by
      rw [← mul_sum, sum_sub_distrib, sum_const, hIcard, nsmul_eq_mul, CharP.cast_eq_zero,
        zero_mul, sub_zero]
    rw [hcalc] at hsum
    have := congrArg (fun x => (cu⁻¹ : (ZMod (p * b))ˣ).val * x) hsum
    simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using this
  have h𝒜_s' : ∀ I ∈ 𝒜, ∑ i ∈ I, π (s' i) = 0 := fun I hI => by
    rw [sum_congr rfl fun i _ => hπ_s' i, ← mul_sum, sum_sub_distrib, sum_const,
      (h𝒜 I hI).right.right, (h𝒜 I hI).right.left, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
      sub_zero, mul_zero]
  let R₀ := R.filter fun i => π (s' i) = 0
  let R₁ := R.filter fun i => π (s' i) = 1
  have hR₀_eq : R₀ = R.filter fun i => π (s i) = u := by
    ext i
    simp only [R₀, mem_filter, hπ_s', mul_eq_zero, inv_eq_zero, huv_ne, false_or, sub_eq_zero]
  have hR₁_eq : R₁ = R.filter fun i => π (s i) = v := by
    ext i
    simp only [R₁, mem_filter, hπ_s']
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by rw [h, inv_mul_cancel₀ huv_ne]⟩
    have hmul := congrArg (fun x => (v - u) * x) h
    rw [← mul_assoc, mul_inv_cancel₀ huv_ne, one_mul, mul_one] at hmul
    simpa only [sub_add_cancel] using congrArg (· + u) hmul
  have hR₀_card : #R₀ = p - 1 := hR₀_eq ▸ hRu
  have hR₁_card : #R₁ = p - 1 := hR₁_eq ▸ hRv
  have hR₀₁_disj : _root_.Disjoint R₀ R₁ := disjoint_filter_eq R (π ∘ s') zero_ne_one
  have hR₀₁_union : R₀ ∪ R₁ = R :=
    eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
      (by rw [card_union_of_disjoint hR₀₁_disj, hR₀_card, hR₁_card, hR_card]; omega)
  -- Step D: every `I ∈ 𝒜` has all `π (s' i)` equal to `0` or all equal to `1`.
  have h𝒜_all : ∀ I ∈ 𝒜, I ⊆ S ∧ #I = p ∧ ∑ i ∈ I, π (s' i) = 0 :=
    fun I hI => ⟨(h𝒜 I hI).left, (h𝒜 I hI).right.left, h𝒜_s' I hI⟩
  have hI_mono : ∀ I ∈ 𝒜, (∀ i ∈ I, π (s' i) = 0) ∨ (∀ i ∈ I, π (s' i) = 1) :=
    fun I hI => inverse_egz_block_mono hp hb S 𝒜 (π ∘ s') h𝒜card h𝒜disj h𝒜_all
      (hno_2b1 s' hs'_no) hR_card hR₀_card hR₁_card hI
  -- Step E: swap rigidity via `IGZ b` on block quotients.
  have hswap : ∀ I ∈ 𝒜, ∀ x₁ ∈ I, ∀ x₂ ∈ R, π (s' x₁) = π (s' x₂) → s' x₂ = s' x₁ :=
    fun I hI x₁ hx₁ x₂ hx₂ hπeq =>
      inverse_egz_block_swap hp hb ih_b S 𝒜 s' h𝒜card h𝒜disj h𝒜_all
        (hcontra_b_blocks s' hs'_no) hI hx₁ hx₂ hπeq
  let 𝒜₀ := 𝒜.filter fun I => ∀ i ∈ I, π (s' i) = 0
  let 𝒜₁ := 𝒜.filter fun I => ∀ i ∈ I, π (s' i) = 1
  have h𝒜₀₁_disj : _root_.Disjoint 𝒜₀ 𝒜₁ := disjoint_filter.mpr fun I hI h0 h1 => by
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [(h𝒜 I hI).right.left]; omega : 0 < #I)
    exact zero_ne_one ((h0 x hx).symm.trans (h1 x hx))
  have h𝒜₀₁_union : 𝒜₀ ∪ 𝒜₁ = 𝒜 := by
    ext I
    simp only [𝒜₀, 𝒜₁, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hI =>
      (hI_mono I hI).imp (And.intro hI) (And.intro hI)⟩
  have h𝒜_cards : #𝒜₀ + #𝒜₁ = 2 * b - 2 := by
    rw [← card_union_of_disjoint h𝒜₀₁_disj, h𝒜₀₁_union, h𝒜card]
  let U := S.filter fun i => π (s' i) = 0
  let V := S.filter fun i => π (s' i) = 1
  have hpart_eq : ∀ (t : ZMod p), (∀ I ∈ 𝒜, ∀ x ∈ I, π (s' x) = t → ∀ y ∈ I, π (s' y) = t) →
      (S.filter fun i => π (s' i) = t) =
        (𝒜.filter fun I => ∀ i ∈ I, π (s' i) = t).biUnion id ∪
          (R.filter fun i => π (s' i) = t) := by
    intro t hmono
    ext x
    simp only [R, U_bi, mem_filter, mem_union, mem_biUnion, mem_sdiff, id_eq]
    constructor
    · rintro ⟨hxS, hxt⟩
      by_cases hxU : ∃ I ∈ 𝒜, x ∈ I
      · obtain ⟨I, hI, hxI⟩ := hxU
        exact Or.inl ⟨I, ⟨hI, hmono I hI x hxI hxt⟩, hxI⟩
      · exact Or.inr ⟨⟨hxS, hxU⟩, hxt⟩
    · rintro (⟨I, ⟨hI, hIt⟩, hxI⟩ | ⟨⟨hxS, _⟩, hxt⟩)
      · exact ⟨(h𝒜 I hI).left hxI, hIt x hxI⟩
      · exact ⟨hxS, hxt⟩
  have hU_eq : U = 𝒜₀.biUnion id ∪ R₀ := hpart_eq 0 fun I hI x hxI hx0 =>
    (hI_mono I hI).resolve_right fun h1 => zero_ne_one (hx0.symm.trans (h1 x hxI))
  have hV_eq : V = 𝒜₁.biUnion id ∪ R₁ := hpart_eq 1 fun I hI x hxI hx1 =>
    (hI_mono I hI).resolve_left fun h0 => zero_ne_one ((h0 x hxI).symm.trans hx1)
  have hpart_card : ∀ (t : ZMod p),
      #(R.filter fun i => π (s' i) = t) = p - 1 →
      (S.filter fun i => π (s' i) = t) =
        (𝒜.filter fun I => ∀ i ∈ I, π (s' i) = t).biUnion id ∪ (R.filter fun i => π (s' i) = t) →
      #(S.filter fun i => π (s' i) = t) =
        #(𝒜.filter fun I => ∀ i ∈ I, π (s' i) = t) * p + (p - 1) := by
    intro t hRtc hEq
    rw [hEq, card_union_of_disjoint,
      card_biUnion_const (h𝒜disj.mono (filter_subset _ _))
        (fun I hI => (h𝒜 I (mem_filter.mp hI).left).right.left),
      hRtc]
    exact disjoint_sdiff.mono (biUnion_subset_biUnion_of_subset_left id (filter_subset _ _))
      (filter_subset _ _)
  have hU_card' : #U = #𝒜₀ * p + (p - 1) := hpart_card 0 hR₀_card hU_eq
  have hV_card' : #V = #𝒜₁ * p + (p - 1) := hpart_card 1 hR₁_card hV_eq
  have hpart_const : ∀ (t : ZMod p) (𝒜t : Finset (Finset α)) (Rt St : Finset α),
      𝒜t = 𝒜.filter (fun I => ∀ i ∈ I, π (s' i) = t) →
      Rt = R.filter (fun i => π (s' i) = t) →
      #Rt = p - 1 → St = 𝒜t.biUnion id ∪ Rt →
      1 ≤ #𝒜t → ∃ v : ZMod (p * b), ∀ x ∈ St, s' x = v := by
    intro t 𝒜t Rt St h𝒜t hRt hRtc hSt hpos
    subst h𝒜t hRt hSt
    obtain ⟨I₀, hI₀⟩ := card_pos.mp
      (by omega : 0 < #(𝒜.filter fun I => ∀ i ∈ I, π (s' i) = t))
    obtain ⟨r₀, hr₀⟩ := card_pos.mp
      (by omega : 0 < #(R.filter fun i => π (s' i) = t))
    obtain ⟨x₀, hx₀⟩ := card_pos.mp
      (by rw [(h𝒜 I₀ (mem_filter.mp hI₀).left).right.left]; omega : 0 < #I₀)
    refine ⟨s' r₀, fun x hx => ?_⟩
    rw [mem_union, mem_biUnion] at hx
    rcases hx with ⟨I, hI, hxI⟩ | hxRt
    · exact (hswap I (mem_filter.mp hI).left x hxI r₀ (filter_subset _ _ hr₀)
        (((mem_filter.mp hI).right x hxI).trans (mem_filter.mp hr₀).right.symm)).symm
    · have h1 := hswap I₀ (mem_filter.mp hI₀).left x₀ hx₀ x (filter_subset _ _ hxRt)
        (((mem_filter.mp hI₀).right x₀ hx₀).trans (mem_filter.mp hxRt).right.symm)
      have h2 := hswap I₀ (mem_filter.mp hI₀).left x₀ hx₀ r₀ (filter_subset _ _ hr₀)
        (((mem_filter.mp hI₀).right x₀ hx₀).trans (mem_filter.mp hr₀).right.symm)
      exact h1.trans h2.symm
  have hpart_lt : ∀ (𝒜t : Finset (Finset α)) (St : Finset α),
      St ⊆ S → #St = #𝒜t * p + (p - 1) →
      (1 ≤ #𝒜t → ∃ v : ZMod (p * b), ∀ x ∈ St, s' x = v) → #𝒜t ≤ b - 1 := by
    intro 𝒜t St hSt_sub hSt_c hconst
    by_contra hgt
    obtain ⟨v, hv⟩ := hconst (by omega)
    have hpb_le : p * b ≤ #St := by
      have : b * p ≤ #𝒜t * p := Nat.mul_le_mul_right p (by omega)
      rw [hSt_c, mul_comm p b]
      omega
    obtain ⟨J, hJsub, hJcard⟩ := exists_subset_card_eq hpb_le
    exact hs'_no J (hJsub.trans hSt_sub) hJcard
      (sum_const_zmod_eq_zero hJcard fun i hi => hv i (hJsub hi))
  have hU_const := hpart_const 0 𝒜₀ R₀ U rfl rfl hR₀_card hU_eq
  have hV_const := hpart_const 1 𝒜₁ R₁ V rfl rfl hR₁_card hV_eq
  have h𝒜₀_lt : #𝒜₀ ≤ b - 1 := hpart_lt 𝒜₀ U (filter_subset _ _) hU_card' hU_const
  have h𝒜₁_lt : #𝒜₁ ≤ b - 1 := hpart_lt 𝒜₁ V (filter_subset _ _) hV_card' hV_const
  have h𝒜₀_eq : #𝒜₀ = b - 1 := by omega
  have h𝒜₁_eq : #𝒜₁ = b - 1 := by omega
  obtain ⟨a', ha'⟩ := hU_const (by omega)
  obtain ⟨b', hb'⟩ := hV_const (by omega)
  have hU_pb : #U = p * b - 1 := by
    rw [hU_card', h𝒜₀_eq, Nat.sub_mul, one_mul, mul_comm b p]
    omega
  have hV_pb : #V = p * b - 1 := by
    rw [hV_card', h𝒜₁_eq, Nat.sub_mul, one_mul, mul_comm b p]
    omega
  have hUV_disj : _root_.Disjoint U V := disjoint_filter_eq S (π ∘ s') zero_ne_one
  have hUV_union : U ∪ V = S :=
    eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
      (by rw [card_union_of_disjoint hUV_disj, hU_pb, hV_pb, hS]; omega)
  have ha'b'_ne : a' ≠ b' := fun heq => by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #U)
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #V)
    have h0 : π a' = 0 := ha' x hx ▸ (mem_filter.mp hx).right
    have h1 : π b' = 1 := hb' y hy ▸ (mem_filter.mp hy).right
    exact zero_ne_one (h0.symm.trans ((congrArg π heq).trans h1))
  have hunit' : IsUnit (b' - a') :=
    inverse_egz_isUnit_sub_of_two_fibers (by omega) (filter_subset _ _) (filter_subset _ _)
      hU_pb hV_pb hUV_disj ha' hb' ha'b'_ne hs'_no
  -- Undo affine transformation `s' i = cu.val * (s i - u₀)` back to `s`.
  let a := (cu⁻¹ : (ZMod (p * b))ˣ).val * a' + u₀
  let b₀ := (cu⁻¹ : (ZMod (p * b))ˣ).val * b' + u₀
  have hba_eq : b₀ - a = (cu⁻¹ : (ZMod (p * b))ˣ).val * (b' - a') := by
    simp only [a, b₀]
    ring
  have hfilt_inv : ∀ (W : Finset α) (w' : ZMod (p * b)),
      W ⊆ S → (∀ x ∈ W, s' x = w') → (∀ x ∈ S, x ∉ W → s' x ≠ w') →
      S.filter (fun i => s i = (cu⁻¹ : (ZMod (p * b))ˣ).val * w' + u₀) = W := by
    intro W w' hWsub hWval hWnot
    ext x
    constructor
    · intro hx
      rw [mem_filter] at hx
      by_contra hxNotW
      refine hWnot x hx.left hxNotW ?_
      change cu.val * (s x - u₀) = w'
      rw [hx.right]
      simp only [add_sub_cancel_right, ← mul_assoc, Units.mul_inv, one_mul]
    · intro hxW
      refine mem_filter.mpr ⟨hWsub hxW, ?_⟩
      have := congrArg (fun y => (cu⁻¹ : (ZMod (p * b))ˣ).val * y) (hWval x hxW)
      simp only [s', ← mul_assoc, Units.inv_mul, one_mul] at this
      exact eq_add_of_sub_eq this
  refine ⟨a, b₀, hba_eq ▸ (Units.isUnit cu⁻¹).mul hunit', ?_, ?_⟩
  · rw [hfilt_inv U a' (filter_subset _ _) ha' (fun x hxS hxU =>
      (mem_union.mp (hUV_union.symm ▸ hxS)).elim (absurd · hxU)
        (fun hxV => hb' x hxV ▸ ha'b'_ne.symm)), hU_pb]
  · rw [hfilt_inv V b' (filter_subset _ _) hb' (fun x hxS hxV =>
      (mem_union.mp (hUV_union.symm ▸ hxS)).elim (fun hxU => ha' x hxU ▸ ha'b'_ne)
        (absurd · hxV)), hV_pb]

/-- Forward direction of the Inverse Erdős–Ginzburg–Ziv Theorem on an arbitrary `Finset` for all
`n ≥ 2` (both prime and composite). -/
private theorem inverse_egz_finset {n : ℕ} (hn : 2 ≤ n) :
    ∀ {α : Type u} (S : Finset α), #S = 2 * n - 2 → ∀ s : α → ZMod n,
      (∀ I ⊆ S, #I = n → ∑ i ∈ I, s i ≠ 0) →
      ∃ a b : ZMod n, IsUnit (b - a) ∧
        #(S.filter fun i => s i = a) = n - 1 ∧
        #(S.filter fun i => s i = b) = n - 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hpr : n.Prime
    · intro S hS s hno
      exact inverse_egz_finset_prime hpr S hS s hno
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      obtain ⟨b, rfl⟩ := hpdvd
      have hb2 : 2 ≤ b := by
        rcases b with _ | _ | b
        · simp only [mul_zero] at hn; omega
        · rw [Nat.zero_add, mul_one] at hpr; exact absurd hp hpr
        · omega
      have hblt : b < p * b := lt_mul_of_one_lt_left (by omega) hp.one_lt
      intro S hS s hno
      exact inverse_egz_finset_mul hp hb2 (ih b hblt hb2) S hS s hno

/-- **Complete Inverse Erdős–Ginzburg–Ziv Theorem** (prime AND composite `n ≥ 2`): a sequence of
length `2 * n - 2` in `ZMod n` avoids length-`n` zero-sums if and only if it consists of `n - 1`
copies of `a` and `n - 1` copies of `b` with `IsUnit (b - a)`. -/
theorem erdos_ginzburg_ziv_inverse_iff {n : ℕ} (hn : 2 ≤ n) (s : Fin (2 * n - 2) → ZMod n) :
    (∀ I : Finset (Fin (2 * n - 2)), #I = n → ∑ i ∈ I, s i ≠ 0) ↔
      ∃ a b : ZMod n, IsUnit (b - a) ∧
        #{i : Fin (2 * n - 2) | s i = a} = n - 1 ∧
        #{i : Fin (2 * n - 2) | s i = b} = n - 1 := by
  constructor
  · intro hno
    exact inverse_egz_finset hn univ (by simp only [card_univ, Fintype.card_fin]) s
      (fun I _ hI => hno I hI)
  · rintro ⟨a, b, hu, ha, hb⟩ I hI hsum
    have : NeZero n := ⟨by omega⟩
    have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
    have hab : a ≠ b := fun h => by rw [h, sub_self] at hu; exact not_isUnit_zero hu
    let A := univ.filter fun i : Fin (2 * n - 2) => s i = a
    let B := univ.filter fun i : Fin (2 * n - 2) => s i = b
    have hAB_disj : _root_.Disjoint A B := disjoint_filter_eq univ s hab
    have hAB_univ : A ∪ B = univ := eq_univ_of_card _ (by
      rw [card_union_of_disjoint hAB_disj, ha, hb, Fintype.card_fin]; omega)
    have hI_split : I = (I ∩ A) ∪ (I ∩ B) := by
      rw [← inter_union_distrib_left, hAB_univ, inter_univ]
    have hIA_IB_disj : _root_.Disjoint (I ∩ A) (I ∩ B) :=
      hAB_disj.mono inter_subset_right inter_subset_right
    have hcard_sum : #(I ∩ A) + #(I ∩ B) = n := by
      rw [← card_union_of_disjoint hIA_IB_disj, ← hI_split, hI]
    have hIA_le : #(I ∩ A) ≤ n - 1 := (card_le_card inter_subset_right).trans_eq ha
    have hIB_le : #(I ∩ B) ≤ n - 1 := (card_le_card inter_subset_right).trans_eq hb
    have hIB_pos : 1 ≤ #(I ∩ B) := by omega
    have hsum_calc : ∑ i ∈ I, s i = (#(I ∩ B) : ZMod n) * (b - a) := by
      conv_lhs => rw [hI_split]
      rw [sum_union hIA_IB_disj]
      have hA_s : ∑ i ∈ I ∩ A, s i = (#(I ∩ A) : ZMod n) * a := by
        calc
          ∑ i ∈ I ∩ A, s i = ∑ _i ∈ I ∩ A, a :=
            sum_congr rfl fun i hi => (mem_filter.mp (mem_inter.mp hi).right).right
          _ = (#(I ∩ A) : ZMod n) * a := by rw [sum_const, nsmul_eq_mul]
      have hB_s : ∑ i ∈ I ∩ B, s i = (#(I ∩ B) : ZMod n) * b := by
        calc
          ∑ i ∈ I ∩ B, s i = ∑ _i ∈ I ∩ B, b :=
            sum_congr rfl fun i hi => (mem_filter.mp (mem_inter.mp hi).right).right
          _ = (#(I ∩ B) : ZMod n) * b := by rw [sum_const, nsmul_eq_mul]
      rw [hA_s, hB_s]
      have hn0 : (#(I ∩ A) : ZMod n) + (#(I ∩ B) : ZMod n) = 0 := by
        rw [← Nat.cast_add, hcard_sum, CharP.cast_eq_zero]
      have hsub : (#(I ∩ A) : ZMod n) = -(#(I ∩ B) : ZMod n) := eq_neg_of_add_eq_zero_left hn0
      rw [hsub]
      ring
    rw [hsum_calc] at hsum
    obtain ⟨u, hu_eq⟩ := hu
    rw [← hu_eq] at hsum
    have hIB0 : (#(I ∩ B) : ZMod n) = 0 := by
      have := congrArg (fun x => x * (u⁻¹ : (ZMod n)ˣ).val) hsum
      simp only [mul_assoc, Units.mul_inv, mul_one, zero_mul] at this
      exact this
    rw [ZMod.natCast_eq_zero_iff] at hIB0
    have := Nat.le_of_dvd (by omega) hIB0
    omega

/-- Unit-exact sharpness of `2 * n - 1`: for every `n ≥ 2`, there is a `(2 * n - 2)`-sequence in
`ZMod n` with no length-`n` zero-sum subsequence. -/
theorem exists_no_card_zero_sum_zmod {n : ℕ} (hn : 2 ≤ n) :
    ∃ s : Fin (2 * n - 2) → ZMod n,
      ∀ I : Finset (Fin (2 * n - 2)), #I = n → ∑ i ∈ I, s i ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  let s : Fin (2 * n - 2) → ZMod n := fun i => if i.val < n - 1 then 0 else 1
  have hlt : #(univ.filter fun i : Fin (2 * n - 2) => i.val < n - 1) = n - 1 :=
    card_fin_filter_lt (by omega)
  refine ⟨s, (erdos_ginzburg_ziv_inverse_iff hn s).mpr ⟨0, 1, ?_, ?_, ?_⟩⟩
  · rw [sub_zero]; exact isUnit_one
  · have hfilt : (univ.filter fun i : Fin (2 * n - 2) => s i = 0) =
        univ.filter fun i : Fin (2 * n - 2) => i.val < n - 1 := by
      ext i
      simp only [s, mem_filter, mem_univ, true_and]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => rfl⟩
      · exact ⟨fun h1 => absurd h1 one_ne_zero, fun hc => absurd hc h⟩
    rw [hfilt, hlt]
  · have hfilt : (univ.filter fun i : Fin (2 * n - 2) => s i = 1) =
        univ.filter fun i : Fin (2 * n - 2) => ¬ i.val < n - 1 := by
      ext i
      simp only [s, mem_filter, mem_univ, true_and]
      split_ifs with h
      · exact ⟨fun h0 => absurd h0 zero_ne_one, fun hc => absurd h hc⟩
      · exact ⟨fun _ => h, fun _ => rfl⟩
    rw [hfilt, card_fin_filter_ge (by omega)]
    omega

/-- **Complete Inverse Cyclic Davenport Theorem** (`∀ n ≥ 2`): a sequence of length `n - 1` in
`ZMod n` is zero-sum-free if and only if it is constant equal to a unit `u : ZMod n`. -/
theorem inverse_davenport_zmod_iff {n : ℕ} (hn : 2 ≤ n) (s : Fin (n - 1) → ZMod n) :
    (∀ I : Finset (Fin (n - 1)), I.Nonempty → ∑ i ∈ I, s i ≠ 0) ↔
      ∃ u : ZMod n, IsUnit u ∧ ∀ i : Fin (n - 1), s i = u := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  constructor
  · intro hno
    let t : Fin (2 * n - 2) → ZMod n := zeroPad (n - 1) (2 * n - 2) s
    have hpad_card : #(univ.filter fun i : Fin (2 * n - 2) => ¬ i.val < n - 1) = n - 1 := by
      rw [card_fin_filter_ge (by omega)]; omega
    have ht_no : ∀ I : Finset (Fin (2 * n - 2)), #I = n → ∑ i ∈ I, t i ≠ 0 := by
      intro I hI hsum
      obtain ⟨J, hJne, -, hJsum⟩ :=
        exists_subset_of_zeroPad (m := n - 1) (N := 2 * n - 2) (by omega) s I (by omega)
      exact hno J hJne (hJsum.trans hsum)
    obtain ⟨a, b, hu, ha, hb⟩ := (erdos_ginzburg_ziv_inverse_iff hn t).mp ht_no
    have hcover : ∀ i : Fin (2 * n - 2), t i = a ∨ t i = b :=
      fun i => cover_of_two_fibers hn (by simp only [card_univ, Fintype.card_fin]) hu ha hb i
        (mem_univ i)
    have hzero_pad : univ.filter (fun i : Fin (2 * n - 2) => ¬ i.val < n - 1) ⊆
        univ.filter (fun i : Fin (2 * n - 2) => t i = 0) := by
      intro i hi
      rw [mem_filter] at hi ⊢
      refine ⟨mem_univ _, ?_⟩
      simp only [t, zeroPad, hi.right, ↓reduceDIte]
    have hfinish : ∀ u : ZMod n, IsUnit u →
        #(univ.filter fun j : Fin (2 * n - 2) => t j = 0) = n - 1 →
        (∀ j : Fin (2 * n - 2), t j = 0 ∨ t j = u) →
        ∃ u' : ZMod n, IsUnit u' ∧ ∀ i : Fin (n - 1), s i = u' := by
      intro u hu_u h0card hcov
      refine ⟨u, hu_u, fun i => ?_⟩
      have h0eq : univ.filter (fun j : Fin (2 * n - 2) => t j = 0) =
          univ.filter (fun j : Fin (2 * n - 2) => ¬ j.val < n - 1) :=
        (eq_of_subset_of_card_le hzero_pad (by rw [h0card, hpad_card])).symm
      have hi_ne0 : t ⟨i.val, by omega⟩ ≠ 0 := by
        intro h0
        have hm : (⟨i.val, by omega⟩ : Fin (2 * n - 2)) ∈
            univ.filter (fun j : Fin (2 * n - 2) => t j = 0) := mem_filter.mpr ⟨mem_univ _, h0⟩
        rw [h0eq, mem_filter] at hm
        exact hm.right i.isLt
      have hti := (hcov ⟨i.val, by omega⟩).resolve_left hi_ne0
      have hti_eq : t ⟨i.val, by omega⟩ = s i := by
        simp only [t, zeroPad, i.isLt, ↓reduceDIte]
      exact hti_eq.symm.trans hti
    have h0ab : a = 0 ∨ b = 0 := by
      let idx0 : Fin (2 * n - 2) := ⟨n - 1, by omega⟩
      have hi0 : idx0 ∈ univ.filter (fun i : Fin (2 * n - 2) => ¬ i.val < n - 1) :=
        mem_filter.mpr ⟨mem_univ _, show ¬ (n - 1 < n - 1) by omega⟩
      have ht0 : t idx0 = 0 := (mem_filter.mp (hzero_pad hi0)).right
      rcases hcover idx0 with h | h
      · left; exact h.symm.trans ht0
      · right; exact h.symm.trans ht0
    rcases h0ab with rfl | rfl
    · exact hfinish b (by rwa [sub_zero] at hu) ha hcover
    · exact hfinish a (by rw [zero_sub] at hu; simpa only [neg_neg] using hu.neg) hb
        (fun j => (hcover j).symm)
  · rintro ⟨u, hu, hconst⟩ I hIne hsum
    have hcalc : ∑ i ∈ I, s i = (#I : ZMod n) * u := by
      calc
        ∑ i ∈ I, s i = ∑ _i ∈ I, u := sum_congr rfl fun i _ => hconst i
        _ = (#I : ZMod n) * u := by rw [sum_const, nsmul_eq_mul]
    rw [hcalc] at hsum
    obtain ⟨uu, rfl⟩ := hu
    have hI0 : (#I : ZMod n) = 0 := by
      have := congrArg (fun x => x * (uu⁻¹ : (ZMod n)ˣ).val) hsum
      simp only [mul_assoc, Units.mul_inv, mul_one, zero_mul] at this
      exact this
    rw [ZMod.natCast_eq_zero_iff] at hI0
    have hIpos : 0 < #I := card_pos.mpr hIne
    have hIle : #I ≤ n - 1 := by
      have := card_le_univ I
      rwa [Fintype.card_fin] at this
    have := Nat.le_of_dvd hIpos hI0
    omega

/-! ### Part 2. Reiher's (2007) Kemnitz Conjecture Theorem (`4n - 3`), Asymmetric, & Short Sums -/

/-- Zero-sum `k`-element subsets of a given ambient subset `W ⊆ Fin m`. -/
private def zeroSumIn {G : Type*} [AddCommMonoid G] [DecidableEq G] {m : ℕ}
    (W : Finset (Fin m)) (k : ℕ) (s : Fin m → G) : Finset (Finset (Fin m)) :=
  (W.powersetCard k).filter fun I => ∑ i ∈ I, s i = 0

/-- Three-polynomial Chevalley–Warning corollary over `ZMod p` avoiding `MvPolynomial` unfolding. -/
private theorem char_dvd_card_solutions_three {p m : ℕ} [Fact p.Prime]
    (f₀ f₁ f₂ : MvPolynomial (Fin m) (ZMod p))
    (hdeg : f₀.totalDegree + f₁.totalDegree + f₂.totalDegree < m) :
    p ∣ Fintype.card
      {x : Fin m → ZMod p // MvPolynomial.eval x f₀ = 0 ∧
        MvPolynomial.eval x f₁ = 0 ∧ MvPolynomial.eval x f₂ = 0} := by
  classical
  let fs : Fin 3 → MvPolynomial (Fin m) (ZMod p) :=
    fun j => if j = 0 then f₀ else if j = 1 then f₁ else f₂
  have hsum : ∑ j : Fin 3, (fs j).totalDegree < Fintype.card (Fin m) := by
    rw [Fin.sum_univ_three, Fintype.card_fin]
    simpa only [fs, ↓reduceIte, Fin.reduceEq] using hdeg
  have hdvd := char_dvd_card_solutions_of_fintype_sum_lt p hsum
  have hiff : ∀ x : Fin m → ZMod p,
      (∀ i : Fin 3, MvPolynomial.eval x (fs i) = 0) ↔
        (MvPolynomial.eval x f₀ = 0 ∧ MvPolynomial.eval x f₁ = 0 ∧
          MvPolynomial.eval x f₂ = 0) := by
    intro x
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa only [fs, ↓reduceIte] using h 0
      · simpa only [fs, Fin.reduceEq, ↓reduceIte] using h 1
      · simpa only [fs, Fin.reduceEq, ↓reduceIte] using h 2
    · rintro ⟨h0, h1, h2⟩ j
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by
        rcases j with ⟨_ | _ | _ | k, hk⟩
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · omega
      rcases hj with rfl | rfl | rfl
      · simpa only [fs, ↓reduceIte] using h0
      · simpa only [fs, Fin.reduceEq, ↓reduceIte] using h1
      · simpa only [fs, Fin.reduceEq, ↓reduceIte] using h2
  have heq := @Fintype.card_congr _ _
    (@Subtype.fintype _ _ (fun _ => Fintype.decidableForallFintype) _) _
    (Equiv.subtypeEquivRight hiff)
  exact heq ▸ hdvd

/-- Chevalley–Warning divisibility step: for `m ≥ 3 * p - 2`, `p` divides the number of tuples
`x : Fin m → ZMod p` whose support `supp x` has cardinality `≡ c` and zero sequence sum. -/
private theorem chevalley_dvd_card_prod_sol {p m : ℕ} [Fact p.Prime] (hm : 3 * p - 2 ≤ m)
    (c : ZMod p) (s : Fin m → ZMod p × ZMod p) :
    p ∣ #(univ.filter fun x : Fin m → ZMod p =>
      (#(univ.filter fun i => x i ≠ 0) : ZMod p) = c ∧
      ∑ i ∈ univ.filter fun i => x i ≠ 0, s i = 0) := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  let f₀ : MvPolynomial (Fin m) (ZMod p) :=
    (∑ i : Fin m, MvPolynomial.X i ^ (p - 1)) + MvPolynomial.C (-c)
  let f₁ : MvPolynomial (Fin m) (ZMod p) :=
    ∑ i : Fin m, (s i).fst • MvPolynomial.X i ^ (p - 1)
  let f₂ : MvPolynomial (Fin m) (ZMod p) :=
    ∑ i : Fin m, (s i).snd • MvPolynomial.X i ^ (p - 1)
  have hdeg_sum_X :
      (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) (ZMod p)) ^ (p - 1)).totalDegree ≤
        p - 1 :=
    MvPolynomial.totalDegree_finsetSum_le fun i _ => (MvPolynomial.totalDegree_X_pow i (p - 1)).le
  have hdeg0 : f₀.totalDegree ≤ p - 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le hdeg_sum_X ?_)
    rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
  have hdeg1 : f₁.totalDegree ≤ p - 1 :=
    MvPolynomial.totalDegree_finsetSum_le fun i _ =>
      (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X_pow i (p - 1)).le
  have hdeg2 : f₂.totalDegree ≤ p - 1 :=
    MvPolynomial.totalDegree_finsetSum_le fun i _ =>
      (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X_pow i (p - 1)).le
  have hdvd := char_dvd_card_solutions_three f₀ f₁ f₂ (by omega)
  let Sol : Finset (Fin m → ZMod p) :=
    univ.filter fun x =>
      (#(univ.filter fun i => x i ≠ 0) : ZMod p) = c ∧
      ∑ i ∈ univ.filter fun i => x i ≠ 0, s i = 0
  have hcard_eq : Fintype.card
      {x : Fin m → ZMod p // MvPolynomial.eval x f₀ = 0 ∧
        MvPolynomial.eval x f₁ = 0 ∧ MvPolynomial.eval x f₂ = 0} = #Sol := by
    have hiff : ∀ x : Fin m → ZMod p,
        (MvPolynomial.eval x f₀ = 0 ∧ MvPolynomial.eval x f₁ = 0 ∧
          MvPolynomial.eval x f₂ = 0) ↔ x ∈ Sol := by
      intro x
      have hev0 : MvPolynomial.eval x f₀ = (#(univ.filter fun i => x i ≠ 0) : ZMod p) - c := by
        rw [show f₀ = (∑ i : Fin m, MvPolynomial.X i ^ (p - 1)) + MvPolynomial.C (-c) from rfl,
          map_add, map_sum, MvPolynomial.eval_C]
        have hX : ∑ i : Fin m, MvPolynomial.eval x (MvPolynomial.X i ^ (p - 1)) =
            (#(univ.filter fun i => x i ≠ 0) : ZMod p) := by
          have h1 : ∀ i : Fin m, MvPolynomial.eval x (MvPolynomial.X i ^ (p - 1)) =
              if x i ≠ 0 then (1 : ZMod p) else 0 := fun i => by
            rw [map_pow, MvPolynomial.eval_X, ZMod.pow_card_sub_one]
          rw [sum_congr rfl (fun i _ => h1 i), sum_ite, sum_const_zero, add_zero, sum_const,
            nsmul_eq_mul, mul_one]
        rw [hX, sub_eq_add_neg]
      have heval_lin : ∀ w : Fin m → ZMod p,
          MvPolynomial.eval x (∑ i : Fin m, w i • MvPolynomial.X i ^ (p - 1)) =
            ∑ i ∈ univ.filter fun i => x i ≠ 0, w i := by
        intro w
        rw [map_sum]
        have h1 : ∀ i : Fin m, MvPolynomial.eval x (w i • MvPolynomial.X i ^ (p - 1)) =
            if x i ≠ 0 then w i else 0 := fun i => by
          rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_pow,
            MvPolynomial.eval_X, ZMod.pow_card_sub_one, mul_ite, mul_one, mul_zero]
        rw [sum_congr rfl (fun i _ => h1 i), sum_ite, sum_const_zero, add_zero]
      have hev1 : MvPolynomial.eval x f₁ = ∑ i ∈ univ.filter fun i => x i ≠ 0, (s i).fst :=
        heval_lin fun i => (s i).fst
      have hev2 : MvPolynomial.eval x f₂ = ∑ i ∈ univ.filter fun i => x i ≠ 0, (s i).snd :=
        heval_lin fun i => (s i).snd
      rw [hev0, hev1, hev2, sub_eq_zero]
      simp only [Sol, mem_filter, mem_univ, true_and, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum,
        Prod.fst_zero, Prod.snd_zero]
    rw [← Fintype.card_coe Sol]
    exact Fintype.card_congr (Equiv.subtypeEquivRight hiff)
  rwa [hcard_eq] at hdvd

/-- Master 3-equation Chevalley–Warning congruence over `ZMod p × ZMod p` for any `m ≥ 3 * p - 2`
and residue class `c : ZMod p`. -/
private theorem chevalley_congruence_prod {p m : ℕ} [Fact p.Prime] (hm : 3 * p - 2 ≤ m)
    (c : ZMod p) (s : Fin m → ZMod p × ZMod p) :
    ∑ k ∈ (range (m + 1)).filter (fun k : ℕ => (k : ZMod p) = c),
      (-1 : ZMod p) ^ k * (#(zeroSumSubsetsOfCard k s) : ZMod p) = 0 := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_le
  let supp : (Fin m → ZMod p) → Finset (Fin m) := fun x => univ.filter fun i => x i ≠ 0
  let Sol : Finset (Fin m → ZMod p) :=
    univ.filter fun x => (#(supp x) : ZMod p) = c ∧ ∑ i ∈ supp x, s i = 0
  have hcard0 : (#Sol : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff #Sol p).mpr (chevalley_dvd_card_prod_sol hm c s)
  let Good : Finset (Finset (Fin m)) :=
    univ.powerset.filter fun I => (#I : ZMod p) = c ∧ ∑ i ∈ I, s i = 0
  have hfiber_card : ∀ I : Finset (Fin m),
      #(univ.filter fun x : Fin m → ZMod p => supp x = I) = (p - 1) ^ #I := by
    intro I
    let T := {a : ZMod p // a ≠ 0}
    have hTcard : Fintype.card T = p - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card p]
    have hbij : #(univ.filter fun x : Fin m → ZMod p => supp x = I) = Fintype.card (I → T) := by
      refine card_bij
        (fun x hx => fun i : I => ⟨x i.val, by
          have hmem : i.val ∈ supp x := by rw [(mem_filter.mp hx).right]; exact i.property
          exact (mem_filter.mp hmem).right⟩)
        (fun _ _ => mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ heq => ?_)
        (fun g _ => ?_)
      · funext i
        by_cases hi : i ∈ I
        · have hfun := congrFun heq ⟨i, hi⟩
          exact congrArg Subtype.val hfun
        · have h1 : x₁ i = 0 := by
            by_contra hne
            have : i ∈ supp x₁ := mem_filter.mpr ⟨mem_univ i, hne⟩
            rw [(mem_filter.mp hx₁).right] at this
            exact hi this
          have h2 : x₂ i = 0 := by
            by_contra hne
            have : i ∈ supp x₂ := mem_filter.mpr ⟨mem_univ i, hne⟩
            rw [(mem_filter.mp hx₂).right] at this
            exact hi this
          rw [h1, h2]
      · refine ⟨fun i => if h : i ∈ I then (g ⟨i, h⟩).val else 0, ?_, ?_⟩
        · rw [mem_filter]
          refine ⟨mem_univ _, ?_⟩
          ext i
          simp only [supp, mem_filter, mem_univ, true_and]
          by_cases hi : i ∈ I
          · simp only [hi, ↓reduceDIte, ne_eq, (g ⟨i, hi⟩).property, not_false_eq_true]
          · simp only [hi, ↓reduceDIte, ne_eq, not_true_eq_false]
        · funext ⟨i, hi⟩
          exact Subtype.ext (by simp only [hi, ↓reduceDIte])
    rw [hbij, Fintype.card_fun, hTcard, Fintype.card_coe]
  have hSol_eq : #Sol = ∑ I ∈ Good, (p - 1) ^ #I := by
    rw [card_eq_sum_card_fiberwise (f := supp) (t := Good)
      (fun x hx => mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), (mem_filter.mp hx).right⟩)]
    refine sum_congr rfl fun I hI => ?_
    rw [← hfiber_card I]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact And.right
    · intro hsupp
      refine ⟨?_, hsupp⟩
      rw [hsupp]
      exact (mem_filter.mp hI).right
  have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp1, Nat.cast_one, CharP.cast_eq_zero, zero_sub]
  have hGood_sum : ∑ I ∈ Good, (-1 : ZMod p) ^ #I = 0 := by
    rw [hSol_eq, Nat.cast_sum] at hcard0
    rw [← hcard0]
    refine sum_congr rfl fun I _ => ?_
    rw [Nat.cast_pow, hpm1]
  rw [← hGood_sum]
  symm
  rw [← sum_fiberwise_of_maps_to (g := Finset.card)
    (t := (range (m + 1)).filter fun k : ℕ => (k : ZMod p) = c)
    (fun I hI => by
      rw [mem_filter, mem_range]
      refine ⟨?_, (mem_filter.mp hI).right.left⟩
      have hle : #I ≤ m := by have := card_le_univ I; rwa [Fintype.card_fin] at this
      omega)]
  refine sum_congr rfl fun k hk => ?_
  have hfilt : Good.filter (fun I => #I = k) = zeroSumSubsetsOfCard k s := by
    ext I
    simp only [Good, zeroSumSubsetsOfCard, mem_filter, mem_powerset, mem_powersetCard,
      subset_univ, true_and]
    constructor
    · rintro ⟨⟨_, hsum⟩, rfl⟩; exact ⟨rfl, hsum⟩
    · rintro ⟨rfl, hsum⟩; exact ⟨⟨(mem_filter.mp hk).right, hsum⟩, rfl⟩
  rw [hfilt]
  calc
    ∑ I ∈ zeroSumSubsetsOfCard k s, (-1 : ZMod p) ^ #I =
        ∑ _I ∈ zeroSumSubsetsOfCard k s, (-1 : ZMod p) ^ k :=
      sum_congr rfl fun I hI => by rw [(mem_powersetCard.mp (mem_filter.mp hI).left).right]
    _ = (#(zeroSumSubsetsOfCard k s) : ZMod p) * (-1 : ZMod p) ^ k := by
      rw [sum_const, nsmul_eq_mul]
    _ = (-1 : ZMod p) ^ k * (#(zeroSumSubsetsOfCard k s) : ZMod p) := mul_comm _ _

/-- Reindexing `zeroSumIn W k s` along `e : W ≃ Fin r` gives `zeroSumSubsetsOfCard k`. -/
private theorem card_zeroSumIn_eq {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {m r : ℕ} (s : Fin m → G) (W : Finset (Fin m)) (e : W ≃ Fin r) (k : ℕ) :
    #(zeroSumIn W k s) = #(zeroSumSubsetsOfCard k (fun j : Fin r => s (e.symm j).val)) := by
  let emb : Fin r ↪ Fin m :=
    ⟨fun j => (e.symm j).val, fun _ _ h => e.symm.injective (Subtype.ext h)⟩
  have hemb : ∀ j : Fin r, emb j = (e.symm j).val := fun _ => rfl
  symm
  refine card_bij (fun J _ => J.map emb) ?_ (fun _ _ _ _ => map_inj.mp) ?_
  · intro J hJ
    rw [zeroSumSubsetsOfCard, mem_filter, mem_powersetCard] at hJ
    rw [zeroSumIn, mem_filter, mem_powersetCard]
    refine ⟨⟨?_, by rw [card_map, hJ.left.right]⟩, ?_⟩
    · intro x hx
      rw [mem_map] at hx
      obtain ⟨j, -, rfl⟩ := hx
      exact (e.symm j).property
    · rw [sum_map]
      exact hJ.right
  · intro I hI
    rw [zeroSumIn, mem_filter, mem_powersetCard] at hI
    let toFin : {x : Fin m // x ∈ I} ↪ Fin r :=
      ⟨fun x => e ⟨x.val, hI.left.left x.property⟩,
        fun _ _ h => Subtype.ext (congrArg (Subtype.val (p := (· ∈ W))) (e.injective h))⟩
    have htoFin : ∀ x : {x : Fin m // x ∈ I}, emb (toFin x) = x.val := fun x => by
      change (e.symm (e ⟨x.val, hI.left.left x.property⟩)).val = x.val
      rw [Equiv.symm_apply_apply]
    let J : Finset (Fin r) := I.attach.map toFin
    have hmap : J.map emb = I := by
      ext x
      simp only [J, mem_map, mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨j, ⟨y, hyI, rfl⟩, rfl⟩
        rwa [htoFin ⟨y, hyI⟩]
      · intro hxI
        exact ⟨toFin ⟨x, hxI⟩, ⟨x, hxI, rfl⟩, htoFin ⟨x, hxI⟩⟩
    refine ⟨J, ?_, hmap⟩
    rw [zeroSumSubsetsOfCard, mem_filter, mem_powersetCard]
    refine ⟨⟨subset_univ _, by rw [← card_map emb, hmap, hI.left.right]⟩, ?_⟩
    have hsum : ∑ j ∈ J, s (emb j) = ∑ x ∈ J.map emb, s x := (sum_map J emb s).symm
    change ∑ j ∈ J, s (emb j) = 0
    rw [hsum, hmap, hI.right]

/-- Splitting `zeroSumSubsetsOfCard k` of a 1-element zero-padded sequence `zeroPad r (r + 1) s₀`
by whether the last index `⟨r, _⟩` is included. -/
private theorem card_zeroSumSubsetsOfCard_zeroPad_succ {G : Type*} [AddCommMonoid G]
    [DecidableEq G] {r k : ℕ} (hk : 1 ≤ k) (s₀ : Fin r → G) :
    #(zeroSumSubsetsOfCard k (zeroPad r (r + 1) s₀)) =
      #(zeroSumSubsetsOfCard k s₀) + #(zeroSumSubsetsOfCard (k - 1) s₀) := by
  let s' := zeroPad r (r + 1) s₀
  let lastIdx : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
  have hs'last : s' lastIdx = 0 :=
    show (if h : r < r then s₀ ⟨r, h⟩ else 0) = 0 by simp only [lt_self_iff_false, ↓reduceDIte]
  let emb : Fin r ↪ Fin (r + 1) :=
    ⟨fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have hs'emb : ∀ i : Fin r, s' (emb i) = s₀ i := fun i =>
    show (if h : i.val < r then s₀ ⟨i.val, h⟩ else 0) = s₀ i by simp only [i.isLt, ↓reduceDIte]
  have hlast_not_map : ∀ I : Finset (Fin r), lastIdx ∉ I.map emb := by
    intro I hm
    rw [mem_map] at hm
    obtain ⟨i, -, hi⟩ := hm
    exact Nat.ne_of_lt i.isLt (Fin.mk.inj hi)
  have hpull : ∀ T : Finset (Fin (r + 1)), lastIdx ∉ T → ∃ I : Finset (Fin r), I.map emb = T := by
    intro T hnot
    let toR : {j : Fin (r + 1) // j ∈ T} ↪ Fin r :=
      ⟨fun j => ⟨j.val.val, by
        have hne : j.val.val ≠ r :=
          fun hv => hnot ((Fin.ext hv : j.val = lastIdx) ▸ j.property)
        have := j.val.isLt; omega⟩,
        fun _ _ h => Subtype.ext (Fin.ext (Fin.mk.inj h))⟩
    have htoR : ∀ x : {j : Fin (r + 1) // j ∈ T}, emb (toR x) = x.val := fun _ => Fin.ext rfl
    refine ⟨T.attach.map toR, ?_⟩
    ext j
    simp only [mem_map, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, ⟨x, hx, rfl⟩, rfl⟩
      rwa [htoR ⟨x, hx⟩]
    · intro hj
      exact ⟨toR ⟨j, hj⟩, ⟨j, hj, rfl⟩, htoR ⟨j, hj⟩⟩
  let Z := zeroSumSubsetsOfCard k s'
  have hsplit := (card_filter_add_card_filter_not (s := Z) (fun J => lastIdx ∉ J)).symm
  have hB_eq : (Z.filter fun J => ¬ lastIdx ∉ J) = Z.filter fun J => lastIdx ∈ J := by
    ext J; simp only [mem_filter, not_not]
  rw [hB_eq] at hsplit
  have hA : #(Z.filter fun J => lastIdx ∉ J) = #(zeroSumSubsetsOfCard k s₀) := by
    symm
    refine card_bij (fun I _ => I.map emb) ?_ (fun _ _ _ _ => map_inj.mp) ?_
    · intro I hI
      rw [zeroSumSubsetsOfCard, mem_filter, mem_powersetCard] at hI
      refine mem_filter.mpr ⟨?_, hlast_not_map I⟩
      change I.map emb ∈ zeroSumSubsetsOfCard k s'
      rw [zeroSumSubsetsOfCard, mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, by rw [card_map, hI.left.right]⟩, ?_⟩
      rw [sum_map, sum_congr rfl fun i _ => hs'emb i, hI.right]
    · intro J hJ
      have hJ0 := mem_filter.mp (mem_filter.mp hJ).left
      obtain ⟨I, hmap⟩ := hpull J (mem_filter.mp hJ).right
      refine ⟨I, ?_, hmap⟩
      rw [zeroSumSubsetsOfCard, mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, by rw [← card_map emb, hmap, (mem_powersetCard.mp hJ0.left).right]⟩,
        ?_⟩
      rw [← sum_congr rfl fun i _ => hs'emb i, ← sum_map, hmap, hJ0.right]
  have hB : #(Z.filter fun J => lastIdx ∈ J) = #(zeroSumSubsetsOfCard (k - 1) s₀) := by
    symm
    refine card_bij (fun I _ => insert lastIdx (I.map emb)) ?_ ?_ ?_
    · intro I hI
      rw [zeroSumSubsetsOfCard, mem_filter, mem_powersetCard] at hI
      refine mem_filter.mpr ⟨?_, mem_insert_self _ _⟩
      change insert lastIdx (I.map emb) ∈ zeroSumSubsetsOfCard k s'
      rw [zeroSumSubsetsOfCard, mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, ?_⟩, ?_⟩
      · rw [card_insert_of_notMem (hlast_not_map I), card_map, hI.left.right]; omega
      · rw [sum_insert (hlast_not_map I), hs'last, zero_add, sum_map,
          sum_congr rfl fun i _ => hs'emb i, hI.right]
    · intro I₁ _ I₂ _ heq
      have her := congrArg (fun T => T.erase lastIdx) heq
      rw [erase_insert (hlast_not_map I₁), erase_insert (hlast_not_map I₂)] at her
      exact map_inj.mp her
    · intro J hJ
      have hJ0 := mem_filter.mp (mem_filter.mp hJ).left
      have hin := (mem_filter.mp hJ).right
      obtain ⟨I, hmap⟩ := hpull (J.erase lastIdx) (notMem_erase lastIdx J)
      refine ⟨I, ?_, by rw [hmap, insert_erase hin]⟩
      rw [zeroSumSubsetsOfCard, mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, ?_⟩, ?_⟩
      · rw [← card_map emb, hmap, card_erase_of_mem hin, (mem_powersetCard.mp hJ0.left).right]
      · have htot := hJ0.right
        rw [← add_sum_erase J s' hin, hs'last, zero_add] at htot
        rw [← sum_congr rfl fun i _ => hs'emb i, ← sum_map, hmap, htot]
  rw [hsplit, hA, hB]

/-- Transfer `chevalley_congruence_prod` to any subset `W ⊆ Fin m` of cardinality
`r ≥ 3 * p - 2`. -/
private theorem chevalley_congruence_subset {p m r : ℕ} [Fact p.Prime] (hr : 3 * p - 2 ≤ r)
    (c : ZMod p) (s : Fin m → ZMod p × ZMod p) (W : Finset (Fin m)) (hW : #W = r) :
    ∑ k ∈ (range (r + 1)).filter (fun k : ℕ => (k : ZMod p) = c),
      (-1 : ZMod p) ^ k * (#(zeroSumIn W k s) : ZMod p) = 0 := by
  let e : W ≃ Fin r := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW])
  have hcw := chevalley_congruence_prod hr c (fun j => s (e.symm j).val)
  rw [← hcw]
  refine sum_congr rfl fun k _ => by rw [card_zeroSumIn_eq s W e k]

/-- For every subset `W` of size `3 * p - 2` or `3 * p - 1` (odd prime `p`), `1 - N_p + N_{2p} = 0`
in `ZMod p`. -/
private theorem chevalley_congruence_3p_sub {p m r : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hr1 : 3 * p - 2 ≤ r) (hr2 : r < 3 * p)
    (s : Fin m → ZMod p × ZMod p) (W : Finset (Fin m)) (hW : #W = r) :
    (1 : ZMod p) - (#(zeroSumIn W p s) : ZMod p) + (#(zeroSumIn W (2 * p) s) : ZMod p) = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hodd : Odd p := hp_prime.odd_of_ne_two hp
  have hfilt : (range (r + 1)).filter (fun k : ℕ => (k : ZMod p) = 0) = {0, p, 2 * p} := by
    ext k
    simp only [mem_filter, mem_range, ZMod.natCast_eq_zero_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hk, ⟨q, rfl⟩⟩
      rcases q with _ | _ | _ | q
      · left; omega
      · right; left; omega
      · right; right; omega
      · exfalso
        have : 3 * p ≤ p * (q + 1 + 1 + 1) := by
          rw [mul_comm 3 p]; exact Nat.mul_le_mul_left p (by omega)
        omega
    · rintro (hk | hk | hk) <;> rw [hk]
      · exact ⟨by omega, dvd_zero p⟩
      · exact ⟨by omega, dvd_refl p⟩
      · exact ⟨by omega, dvd_mul_left p 2⟩
  have hcw := chevalley_congruence_subset hr1 0 s W hW
  rw [hfilt] at hcw
  have h0p : (0 : ℕ) ∉ ({p, 2 * p} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]; omega
  have hp2p : p ∉ ({2 * p} : Finset ℕ) := by simp only [mem_singleton]; omega
  rw [sum_insert h0p, sum_insert hp2p, sum_singleton] at hcw
  have h0card : #(zeroSumIn W 0 s) = 1 := by
    have heq : zeroSumIn W 0 s = {∅} := by
      ext I
      simp only [zeroSumIn, mem_filter, mem_powersetCard, card_eq_zero, mem_singleton]
      constructor
      · exact fun h => h.left.right
      · rintro rfl; exact ⟨⟨empty_subset W, rfl⟩, sum_empty⟩
    rw [heq, card_singleton]
  have hm1_p : (-1 : ZMod p) ^ p = -1 := hodd.neg_one_pow
  have hm1_2p : (-1 : ZMod p) ^ (2 * p) = 1 := (even_two_mul p).neg_one_pow
  rw [pow_zero, one_mul, h0card, Nat.cast_one, hm1_p, hm1_2p, neg_one_mul, one_mul] at hcw
  linear_combination hcw

/-- Appending `(0, 0)` to a `(3 * p - 3)`-element subset `W` gives the 5-term congruence
`1 - N_p(W) - N_{p-1}(W) + N_{2p}(W) + N_{2p-1}(W) = 0` in `ZMod p`. -/
private theorem chevalley_congruence_3p_sub_three {p m : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (s : Fin m → ZMod p × ZMod p) (W : Finset (Fin m)) (hW : #W = 3 * p - 3) :
    (1 : ZMod p) - (#(zeroSumIn W p s) : ZMod p) - (#(zeroSumIn W (p - 1) s) : ZMod p) +
      (#(zeroSumIn W (2 * p) s) : ZMod p) + (#(zeroSumIn W (2 * p - 1) s) : ZMod p) = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  let r := 3 * p - 3
  let e : W ≃ Fin r := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW])
  let s₀ : Fin r → ZMod p × ZMod p := fun j => s (e.symm j).val
  let s' : Fin (r + 1) → ZMod p × ZMod p := zeroPad r (r + 1) s₀
  have hcw := chevalley_congruence_3p_sub hp (r := r + 1) (by omega) (by omega) s' univ
    (by simp only [card_univ, Fintype.card_fin])
  have huniv_eq : ∀ k, #(zeroSumIn (univ : Finset (Fin (r + 1))) k s') =
      #(zeroSumSubsetsOfCard k s') := fun _ => rfl
  rw [huniv_eq p, huniv_eq (2 * p),
    card_zeroSumSubsetsOfCard_zeroPad_succ (by omega : 1 ≤ p) s₀,
    card_zeroSumSubsetsOfCard_zeroPad_succ (by omega : 1 ≤ 2 * p) s₀,
    ← card_zeroSumIn_eq s W e p,
    ← card_zeroSumIn_eq s W e (p - 1),
    ← card_zeroSumIn_eq s W e (2 * p),
    ← card_zeroSumIn_eq s W e (2 * p - 1),
    Nat.cast_add, Nat.cast_add] at hcw
  linear_combination hcw

/-- **Reiher's Chevalley–Warning `0 mod p` Congruence (2007):** for every odd prime `p` and every
sequence `s` of length `4 * p - 3` in `ZMod p × ZMod p`, `1 - N_p + N_{2p} - N_{3p} = 0` in
`ZMod p`. -/
theorem reiher_chevalley_congruence_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (s : Fin (4 * p - 3) → ZMod p × ZMod p) :
    (1 : ZMod p) - (#(zeroSumSubsetsOfCard p s) : ZMod p) +
      (#(zeroSumSubsetsOfCard (2 * p) s) : ZMod p) -
      (#(zeroSumSubsetsOfCard (3 * p) s) : ZMod p) = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hodd : Odd p := hp_prime.odd_of_ne_two hp
  have hfilt : (range (4 * p - 3 + 1)).filter (fun k : ℕ => (k : ZMod p) = 0) =
      {0, p, 2 * p, 3 * p} := by
    ext k
    simp only [mem_filter, mem_range, ZMod.natCast_eq_zero_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hk, ⟨q, rfl⟩⟩
      rcases q with _ | _ | _ | _ | q
      · left; omega
      · right; left; omega
      · right; right; left; omega
      · right; right; right; omega
      · exfalso
        have : 4 * p ≤ p * (q + 1 + 1 + 1 + 1) := by
          rw [mul_comm 4 p]; exact Nat.mul_le_mul_left p (by omega)
        omega
    · rintro (hk | hk | hk | hk) <;> rw [hk]
      · exact ⟨by omega, dvd_zero p⟩
      · exact ⟨by omega, dvd_refl p⟩
      · exact ⟨by omega, dvd_mul_left p 2⟩
      · exact ⟨by omega, dvd_mul_left p 3⟩
  have hcw := chevalley_congruence_prod (m := 4 * p - 3) (by omega) 0 s
  rw [hfilt] at hcw
  have h0m : (0 : ℕ) ∉ ({p, 2 * p, 3 * p} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]; omega
  have hpm : p ∉ ({2 * p, 3 * p} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega
  have h2pm : 2 * p ∉ ({3 * p} : Finset ℕ) := by simp only [mem_singleton]; omega
  rw [sum_insert h0m, sum_insert hpm, sum_insert h2pm, sum_singleton] at hcw
  have h0card : #(zeroSumSubsetsOfCard 0 s) = 1 := by
    have heq : zeroSumSubsetsOfCard 0 s = {∅} := by
      ext I
      simp only [zeroSumSubsetsOfCard, mem_filter, mem_powersetCard, subset_univ, true_and,
        card_eq_zero, mem_singleton]
      exact ⟨And.left, fun h => ⟨h, by rw [h, sum_empty]⟩⟩
    rw [heq, card_singleton]
  have hm1_p : (-1 : ZMod p) ^ p = -1 := hodd.neg_one_pow
  have hm1_2p : (-1 : ZMod p) ^ (2 * p) = 1 := (even_two_mul p).neg_one_pow
  have hm1_3p : (-1 : ZMod p) ^ (3 * p) = -1 := ((by decide : Odd 3).mul hodd).neg_one_pow
  rw [pow_zero, one_mul, h0card, Nat.cast_one, hm1_p, hm1_2p, hm1_3p, neg_one_mul, one_mul] at hcw
  linear_combination hcw

/-- **Reiher's Chevalley–Warning `(p - 1) mod p` Congruence (2007):** for every odd prime `p` and
every sequence `s` of length `4 * p - 3` in `ZMod p × ZMod p`,
`N_{p - 1} - N_{2p - 1} + N_{3p - 1} = 0` in `ZMod p`. -/
theorem reiher_chevalley_congruence_pred {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (s : Fin (4 * p - 3) → ZMod p × ZMod p) :
    (#(zeroSumSubsetsOfCard (p - 1) s) : ZMod p) -
      (#(zeroSumSubsetsOfCard (2 * p - 1) s) : ZMod p) +
      (#(zeroSumSubsetsOfCard (3 * p - 1) s) : ZMod p) = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hodd : Odd p := hp_prime.odd_of_ne_two hp
  have hfilt : (range (4 * p - 3 + 1)).filter (fun k : ℕ => (k : ZMod p) = -1) =
      {p - 1, 2 * p - 1, 3 * p - 1} := by
    ext k
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    have hmod_iff : (k : ZMod p) = -1 ↔ p ∣ k + 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, add_eq_zero_iff_eq_neg]
    rw [hmod_iff]
    constructor
    · rintro ⟨hk, ⟨q, hq⟩⟩
      rcases q with _ | _ | _ | _ | q
      · exfalso; omega
      · left; omega
      · right; left; omega
      · right; right; omega
      · exfalso
        have : 4 * p ≤ p * (q + 1 + 1 + 1 + 1) := by
          rw [mul_comm 4 p]; exact Nat.mul_le_mul_left p (by omega)
        omega
    · rintro (hk | hk | hk) <;> rw [hk]
      · exact ⟨by omega, ⟨1, by omega⟩⟩
      · exact ⟨by omega, ⟨2, by omega⟩⟩
      · exact ⟨by omega, ⟨3, by omega⟩⟩
  have hcw := chevalley_congruence_prod (m := 4 * p - 3) (by omega) (-1) s
  rw [hfilt] at hcw
  have h1m : p - 1 ∉ ({2 * p - 1, 3 * p - 1} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]; omega
  have h2m : 2 * p - 1 ∉ ({3 * p - 1} : Finset ℕ) := by simp only [mem_singleton]; omega
  rw [sum_insert h1m, sum_insert h2m, sum_singleton] at hcw
  obtain ⟨t, ht⟩ := hodd
  have hm1_1 : (-1 : ZMod p) ^ (p - 1) = 1 :=
    Even.neg_one_pow ⟨t, by omega⟩
  have hm1_2 : (-1 : ZMod p) ^ (2 * p - 1) = -1 :=
    Odd.neg_one_pow ⟨2 * t, by omega⟩
  have hm1_3 : (-1 : ZMod p) ^ (3 * p - 1) = 1 :=
    Even.neg_one_pow ⟨3 * t + 1, by omega⟩
  rw [hm1_1, hm1_2, hm1_3, one_mul, neg_one_mul] at hcw
  linear_combination hcw

/-- Lucas congruence `Nat.choose (q * p + rem) p ≡ q [MOD p]` for prime `p` and `rem < p`. -/
private theorem choose_mul_add_prime_cast {p q rem : ℕ} [Fact p.Prime] (hrem : rem < p) :
    (Nat.choose (q * p + rem) p : ZMod p) = (q : ZMod p) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := q * p + rem) (k := p) (p := p)
  have hn_mod : (q * p + rem) % p = rem := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem]
  have hn_div : (q * p + rem) / p = q := by
    rw [mul_comm q p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hrem, add_zero]
  rw [hn_mod, hn_div, Nat.mod_self, Nat.div_self hp_pos, Nat.choose_zero_right,
    Nat.choose_one_right, one_mul] at hmod
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod

/-- Double-counting zero-sum `k`-subsets contained in `r`-element subsets `W ⊆ Fin m`. -/
private theorem sum_card_zeroSumIn {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {m r k : ℕ} (hkr : k ≤ r) (s : Fin m → G) :
    ∑ W ∈ (univ : Finset (Fin m)).powersetCard r, #(zeroSumIn W k s) =
      Nat.choose (m - k) (r - k) * #(zeroSumSubsetsOfCard k s) := by
  have hstep :
      ∑ W ∈ (univ : Finset (Fin m)).powersetCard r, #(zeroSumIn W k s) =
        ∑ W ∈ (univ : Finset (Fin m)).powersetCard r,
          ∑ I ∈ zeroSumSubsetsOfCard k s, if I ⊆ W then 1 else 0 := by
    refine sum_congr rfl fun W _ => ?_
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext I
    simp only [zeroSumIn, zeroSumSubsetsOfCard, mem_filter, mem_powersetCard, subset_univ,
      true_and]
    tauto
  rw [hstep, sum_comm]
  have hinner : ∀ I ∈ zeroSumSubsetsOfCard k s,
      (∑ W ∈ (univ : Finset (Fin m)).powersetCard r, if I ⊆ W then 1 else 0) =
        Nat.choose (m - k) (r - k) := by
    intro I hI
    have hIcard : #I = k := (mem_powersetCard.mp (mem_filter.mp hI).left).right
    rw [sum_boole, Nat.cast_id]
    have hbij : #(((univ : Finset (Fin m)).powersetCard r).filter fun W => I ⊆ W) =
        #((univ \ I).powersetCard (r - k)) := by
      refine card_bij (fun W _ => W \ I) ?_ ?_ ?_
      · intro W hW
        rw [mem_filter, mem_powersetCard] at hW
        rw [mem_powersetCard]
        refine ⟨sdiff_subset_sdiff (subset_univ W) (subset_refl I), ?_⟩
        rw [card_sdiff_of_subset hW.right, hW.left.right, hIcard]
      · intro W₁ hW₁ W₂ hW₂ heq
        have h1 := (mem_filter.mp hW₁).right
        have h2 := (mem_filter.mp hW₂).right
        rw [← union_sdiff_of_subset h1, ← union_sdiff_of_subset h2, heq]
      · intro T hT
        rw [mem_powersetCard] at hT
        have hdisj : _root_.Disjoint T I := disjoint_sdiff.symm.mono_left hT.left
        refine ⟨T ∪ I, ?_, union_sdiff_cancel_right hdisj⟩
        rw [mem_filter, mem_powersetCard]
        refine ⟨⟨subset_univ _, ?_⟩, subset_union_right⟩
        rw [card_union_of_disjoint hdisj, hT.right, hIcard]
        omega
    rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin,
      hIcard]
  rw [sum_congr rfl hinner, sum_const, smul_eq_mul, mul_comm]

/-- Odd prime case of Reiher's (2007) 6-step resolution of Kemnitz's conjecture. -/
private theorem reiher_kemnitz_prime_odd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (s : Fin (4 * p - 3) → ZMod p × ZMod p) :
    ∃ I : Finset (Fin (4 * p - 3)), #I = p ∧ ∑ i ∈ I, s i = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  by_contra hno
  have hNp0 : zeroSumSubsetsOfCard p s = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro I hI
    rw [zeroSumSubsetsOfCard, mem_filter, mem_powersetCard] at hI
    exact hno ⟨I, hI.left.right, hI.right⟩
  have hNp_in : ∀ W : Finset (Fin (4 * p - 3)), zeroSumIn W p s = ∅ := by
    intro W
    rw [eq_empty_iff_forall_notMem]
    intro I hI
    rw [zeroSumIn, mem_filter, mem_powersetCard] at hI
    exact hno ⟨I, hI.left.right, hI.right⟩
  have hsub_neg1 : ∀ W : Finset (Fin (4 * p - 3)), 3 * p - 2 ≤ #W → #W < 3 * p →
      (#(zeroSumIn W (2 * p) s) : ZMod p) = -1 := by
    intro W hW1 hW2
    have hcw := chevalley_congruence_3p_sub hp hW1 hW2 s W rfl
    rw [hNp_in W, card_empty, Nat.cast_zero, sub_zero] at hcw
    linear_combination hcw
  -- Step 1: `N_{3p} = 0`.
  have hN3p0 : zeroSumSubsetsOfCard (3 * p) s = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro V hV
    rw [zeroSumSubsetsOfCard, mem_filter, mem_powersetCard] at hV
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [hV.left.right]; omega : 0 < #V)
    let W := V.erase v
    have hWcard : #W = 3 * p - 1 := by rw [card_erase_of_mem hv, hV.left.right]
    have hW2p : zeroSumIn W (2 * p) s = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro K hK
      rw [zeroSumIn, mem_filter, mem_powersetCard] at hK
      have hKV : K ⊆ V := hK.left.left.trans (erase_subset v V)
      apply hno ⟨V \ K, by rw [card_sdiff_of_subset hKV, hV.left.right, hK.left.right]; omega, ?_⟩
      rw [sum_sdiff_eq_sub hKV, hV.right, hK.right, sub_self]
    have hneg1 := hsub_neg1 W (by omega) (by omega)
    rw [hW2p, card_empty, Nat.cast_zero] at hneg1
    exact one_ne_zero (by linear_combination hneg1 : (1 : ZMod p) = 0)
  -- Step 2: `N_{2p} = -1` in `ZMod p`.
  have hN2p : (#(zeroSumSubsetsOfCard (2 * p) s) : ZMod p) = -1 := by
    have hcw := reiher_chevalley_congruence_zero hp s
    rw [hNp0, hN3p0, card_empty, Nat.cast_zero] at hcw
    linear_combination hcw
  -- Step 3: double-count disjoint `(J, K) ∈ Z_{p-1} × Z_{2p}` to get `N_{p-1} = N_{3p-1}`.
  let Za := zeroSumSubsetsOfCard (p - 1) s
  let Zb := zeroSumSubsetsOfCard (2 * p) s
  let Zc := zeroSumSubsetsOfCard (3 * p - 1) s
  let P := (Za ×ˢ Zb).filter fun pair => _root_.Disjoint pair.fst pair.snd
  have hP1 : #P = ∑ J ∈ Za, #(zeroSumIn (univ \ J) (2 * p) s) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := Za)
      (fun pair hp => (mem_product.mp (mem_filter.mp hp).left).left)]
    refine sum_congr rfl fun J hJ => ?_
    refine card_bij (fun pair _ => pair.snd) ?_ ?_ ?_
    · intro pair hpair
      rw [mem_filter, mem_filter, mem_product] at hpair
      rcases hpair with ⟨⟨⟨_, hK⟩, hdisj⟩, rfl⟩
      change pair.snd ∈ zeroSumSubsetsOfCard (2 * p) s at hK
      rw [zeroSumSubsetsOfCard, mem_filter, mem_powersetCard] at hK
      rw [zeroSumIn, mem_filter, mem_powersetCard]
      refine ⟨⟨subset_sdiff.mpr ⟨subset_univ _, hdisj.symm⟩, hK.left.right⟩, hK.right⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext ((mem_filter.mp hp₁).right.trans (mem_filter.mp hp₂).right.symm) heq
    · intro K hK
      rw [zeroSumIn, mem_filter, mem_powersetCard] at hK
      have hdisj : _root_.Disjoint J K := disjoint_sdiff.mono_right hK.left.left
      refine ⟨(J, K), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hJ,
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hK.left.right⟩, hK.right⟩⟩,
        hdisj⟩, rfl⟩, rfl⟩
  have hP2 : #P = ∑ U ∈ Zc, #(zeroSumIn U (2 * p) s) := by
    rw [card_eq_sum_card_fiberwise (f := fun pair => pair.fst ∪ pair.snd) (t := Zc)
      (fun pair hpair => by
        rw [mem_coe] at hpair ⊢
        rw [mem_filter, mem_product] at hpair
        have hJ := mem_filter.mp hpair.left.left
        have hK := mem_filter.mp hpair.left.right
        change pair.fst ∪ pair.snd ∈ zeroSumSubsetsOfCard (3 * p - 1) s
        rw [zeroSumSubsetsOfCard, mem_filter, mem_powersetCard]
        refine ⟨⟨subset_univ _, ?_⟩, ?_⟩
        · rw [card_union_of_disjoint hpair.right, (mem_powersetCard.mp hJ.left).right,
            (mem_powersetCard.mp hK.left).right]
          omega
        · rw [sum_union hpair.right, hJ.right, hK.right, add_zero])]
    refine sum_congr rfl fun U hU => ?_
    have hU0 := mem_filter.mp hU
    have hUcard : #U = 3 * p - 1 := (mem_powersetCard.mp hU0.left).right
    refine card_bij (fun pair _ => pair.snd) ?_ ?_ ?_
    · intro pair hpair
      rw [mem_filter, mem_filter, mem_product] at hpair
      have hK := mem_filter.mp hpair.left.left.right
      rw [zeroSumIn, mem_filter, mem_powersetCard]
      refine ⟨⟨hpair.right ▸ subset_union_right, (mem_powersetCard.mp hK.left).right⟩, hK.right⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := mem_filter.mp hp₁
      have h2 := mem_filter.mp hp₂
      have hd1 := (mem_filter.mp h1.left).right
      have hd2 := (mem_filter.mp h2.left).right
      have hfst : p₁.fst = p₂.fst := by
        calc
          p₁.fst = (p₁.fst ∪ p₁.snd) \ p₁.snd := (union_sdiff_cancel_right hd1).symm
          _ = U \ p₂.snd := by rw [h1.right, heq]
          _ = (p₂.fst ∪ p₂.snd) \ p₂.snd := by rw [h2.right]
          _ = p₂.fst := union_sdiff_cancel_right hd2
      exact Prod.ext hfst heq
    · intro K hK
      rw [zeroSumIn, mem_filter, mem_powersetCard] at hK
      let J := U \ K
      have hdisj : _root_.Disjoint J K := sdiff_disjoint
      have hJcard : #J = p - 1 := by
        rw [card_sdiff_of_subset hK.left.left, hUcard, hK.left.right]; omega
      have hJsum : ∑ i ∈ J, s i = 0 := by
        rw [sum_sdiff_eq_sub hK.left.left, hU0.right, hK.right, sub_self]
      refine ⟨(J, K), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hJcard⟩, hJsum⟩,
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hK.left.right⟩, hK.right⟩⟩,
        hdisj⟩, sdiff_union_of_subset hK.left.left⟩, rfl⟩
  have hP1_mod : (#P : ZMod p) = -(#Za : ZMod p) := by
    rw [hP1, Nat.cast_sum, sum_congr rfl fun J hJ => by
        have hJc := (mem_powersetCard.mp (mem_filter.mp hJ).left).right
        have hsc : #(univ \ J) = 3 * p - 2 := by
          rw [card_sdiff_of_subset (subset_univ J), card_univ, Fintype.card_fin, hJc]
          omega
        exact hsub_neg1 (univ \ J) (by omega) (by omega),
      sum_const, nsmul_eq_mul, mul_neg_one]
  have hP2_mod : (#P : ZMod p) = -(#Zc : ZMod p) := by
    rw [hP2, Nat.cast_sum, sum_congr rfl fun U hU => by
        have hUc := (mem_powersetCard.mp (mem_filter.mp hU).left).right
        exact hsub_neg1 U (by omega) (by omega),
      sum_const, nsmul_eq_mul, mul_neg_one]
  have hZaZc : (#Za : ZMod p) = (#Zc : ZMod p) := by
    linear_combination -(hP1_mod.symm.trans hP2_mod)
  -- Step 4: plug into `reiher_chevalley_congruence_pred` to get `N_{2p-1} = 2 * N_{p-1}`.
  have hN2pm1 : (#(zeroSumSubsetsOfCard (2 * p - 1) s) : ZMod p) = 2 * (#Za : ZMod p) := by
    have hpred := reiher_chevalley_congruence_pred hp s
    change (#Za : ZMod p) - (#(zeroSumSubsetsOfCard (2 * p - 1) s) : ZMod p) +
      (#Zc : ZMod p) = 0 at hpred
    linear_combination -hpred - hZaZc
  -- Step 5: sum the `(3 * p - 3)` congruence over all `W` of size `3 * p - 3` and apply Lucas.
  have hsum_W :
      ∑ W ∈ (univ : Finset (Fin (4 * p - 3))).powersetCard (3 * p - 3),
        ((1 : ZMod p) - (#(zeroSumIn W (p - 1) s) : ZMod p) +
          (#(zeroSumIn W (2 * p) s) : ZMod p) +
          (#(zeroSumIn W (2 * p - 1) s) : ZMod p)) = 0 := sum_eq_zero fun W hW => by
    have hcw := chevalley_congruence_3p_sub_three hp s W (mem_powersetCard.mp hW).right
    rwa [hNp_in W, card_empty, Nat.cast_zero, sub_zero] at hcw
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_const, card_powersetCard, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum,
    sum_card_zeroSumIn (by omega) s,
    sum_card_zeroSumIn (by omega) s,
    sum_card_zeroSumIn (by omega) s,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hsum_W
  have hch : ∀ (a k q rem : ℕ), k ≤ a → a - k = p → a = q * p + rem → rem < p →
      (Nat.choose a k : ZMod p) = (q : ZMod p) := fun a k q rem hle hsub heq hrem => by
    rw [← Nat.choose_symm hle, hsub, heq]
    exact choose_mul_add_prime_cast hrem
  rw [hch _ _ 3 (p - 3) (by omega) (by omega) (by omega) (by omega),
    hch _ _ 2 (p - 2) (by omega) (by omega) (by omega) (by omega),
    hch _ _ 1 (p - 3) (by omega) (by omega) (by omega) (by omega),
    hch _ _ 1 (p - 2) (by omega) (by omega) (by omega) (by omega),
    Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_one, hN2p, hN2pm1] at hsum_W
  have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_ofNat]
    linear_combination hsum_W
  rw [ZMod.natCast_eq_zero_iff] at h2zero
  have := Nat.le_of_dvd (by decide : 0 < 2) h2zero
  omega

/-- General `Finset`-indexed version of Reiher's theorem `s(ZMod n × ZMod n) = 4 * n - 3`. -/
private theorem reiher_kemnitz_finset {n : ℕ} (hn : 1 ≤ n) :
    ∀ (α : Type u) (S : Finset α), 4 * n - 3 ≤ #S → ∀ s : α → ZMod n × ZMod n,
      ∃ I ⊆ S, #I = n ∧ ∑ i ∈ I, s i = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α S hS s
    classical
    by_cases hn1 : n = 1
    · subst hn1
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #S)
      exact ⟨{x}, singleton_subset_iff.mpr hx, card_singleton x, Subsingleton.elim _ _⟩
    · by_cases hpr : n.Prime
      · by_cases hn2 : n = 2
        · subst hn2
          have hlt : Fintype.card (ZMod 2 × ZMod 2) < Fintype.card S := by
            rw [Fintype.card_prod, ZMod.card 2, Fintype.card_coe]; omega
          obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hne, hseq⟩ := Fintype.exists_ne_map_eq_of_card_lt
            (fun i : S => s i.val) hlt
          have hxy : x ≠ y := fun h => hne (Subtype.ext h)
          refine ⟨{x, y}, by
            intro z hz
            rw [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption,
            card_pair hxy, ?_⟩
          rw [sum_pair hxy, ← hseq]
          have hadd2 : ∀ v : ZMod 2 × ZMod 2, v + v = 0 := by decide
          exact hadd2 (s x)
        · have : Fact n.Prime := ⟨hpr⟩
          obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hS
          let e : T ≃ Fin (4 * n - 3) :=
            Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])
          obtain ⟨J, hJcard, hJsum⟩ := reiher_kemnitz_prime_odd hn2 (fun j => s (e.symm j).val)
          refine ⟨J.image fun j => (e.symm j).val, ?_, ?_, ?_⟩
          · intro x hx
            rw [mem_image] at hx; obtain ⟨j, -, rfl⟩ := hx; exact hTsub (e.symm j).property
          · rw [card_image_of_injective _
              (fun j₁ j₂ hj => e.symm.injective (Subtype.ext hj)), hJcard]
          · rw [sum_image (fun j₁ _ j₂ _ hj => e.symm.injective (Subtype.ext hj)), hJsum]
      · obtain ⟨a, ha_pr, hadvd⟩ := Nat.exists_prime_and_dvd hn1
        obtain ⟨b, rfl⟩ := hadvd
        have ha1 : 1 ≤ a := ha_pr.one_le
        have ha2 : 2 ≤ a := ha_pr.two_le
        have hb2 : 2 ≤ b := by
          rcases b with _ | _ | b
          · simp only [mul_zero] at hn; omega
          · rw [Nat.zero_add, mul_one] at hpr; exact absurd ha_pr hpr
          · omega
        have hb1 : 1 ≤ b := by omega
        have halt : a < a * b := lt_mul_of_one_lt_right (by omega) (by omega)
        have hblt : b < a * b := lt_mul_of_one_lt_left (by omega) ha_pr.one_lt
        let π : ZMod (a * b) →+* ZMod a := ZMod.castHom (dvd_mul_right a b) (ZMod a)
        let s_a : α → ZMod a × ZMod a := fun i => (π (s i).fst, π (s i).snd)
        obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ := extract_disjoint_blocks
          (fun I => #I = a ∧ ∑ i ∈ I, s_a i = 0) a
          (fun I hI => card_pos.mp (by omega))
          (fun I hI => le_of_eq hI.left)
          S (4 * b - 3) (4 * a - 3)
          (fun R _ hR => ih a halt ha1 α R hR s_a)
          (fun j hj => by
            have hjle : j + 1 ≤ 4 * b - 3 := hj
            have hmul : (j + 1) * a ≤ (4 * b - 3) * a := Nat.mul_le_mul_right a hjle
            have hja : (j + 1) * a = j * a + a := Nat.succ_mul j a
            have hsub : (4 * b - 3) * a = 4 * (a * b) - 3 * a := by rw [Nat.sub_mul]; ring_nf
            have hab_ge : 4 * a ≤ 4 * (a * b) :=
              Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right a hb1)
            omega)
        let q : Finset α → ZMod b × ZMod b := fun I =>
          ((((∑ i ∈ I, (s i).fst.val) / a : ℕ) : ZMod b),
           (((∑ i ∈ I, (s i).snd.val) / a : ℕ) : ZMod b))
        obtain ⟨ℬ, hℬsub, hℬcard, hℬsum⟩ := ih b hblt hb1 (Finset α) 𝒜 (by rw [h𝒜card]) q
        have hℬdisj : (ℬ : Set (Finset α)).Pairwise _root_.Disjoint := h𝒜disj.mono hℬsub
        refine ⟨ℬ.biUnion id, biUnion_subset.mpr fun I hI => (h𝒜 I (hℬsub hI)).left, ?_, ?_⟩
        · rw [card_biUnion_const hℬdisj (fun I hI => (h𝒜 I (hℬsub hI)).right.left), hℬcard,
            mul_comm]
        · exact zmod_prod_sum_biUnion_eq_zero ha1 hb1 hb1 ℬ hℬdisj s
            (fun I hI => (h𝒜 I (hℬsub hI)).right.right) hℬsum

/-- **Reiher's Theorem (2007) — Resolution of Kemnitz's Conjecture:** for every `n ≥ 1`, every
sequence of `4 * n - 3` elements in `ZMod n × ZMod n` contains a length-`n` zero-sum subsequence. -/
theorem reiher_kemnitz {n : ℕ} (hn : 1 ≤ n) (s : Fin (4 * n - 3) → ZMod n × ZMod n) :
    ∃ I : Finset (Fin (4 * n - 3)), #I = n ∧ ∑ i ∈ I, s i = 0 := by
  obtain ⟨I, -, hI⟩ := reiher_kemnitz_finset hn (Fin (4 * n - 3))
    (univ : Finset (Fin (4 * n - 3)))
    (by simp only [card_univ, Fintype.card_fin, le_refl]) s
  exact ⟨I, hI⟩

/-- **Asymmetric Rank-`2` Erdős–Ginzburg–Ziv Upper Bound (`2 * m + 2 * n - 3`):** whenever
`1 ≤ m`, `1 ≤ n`, and `m ∣ n`, every sequence of `2 * m + 2 * n - 3` elements in `ZMod m × ZMod n`
contains a length-`n` zero-sum subsequence (paired with `exists_no_asymmetric_kemnitz_zero_sum`). -/
theorem reiher_kemnitz_asymmetric {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hdvd : m ∣ n)
    (s : Fin (2 * m + 2 * n - 3) → ZMod m × ZMod n) :
    ∃ I : Finset (Fin (2 * m + 2 * n - 3)), #I = n ∧ ∑ i ∈ I, s i = 0 := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk1 : 1 ≤ k := by
    rcases k with _ | k
    · simp only [mul_zero] at hn; omega
    · omega
  let π : ZMod (m * k) →+* ZMod m := ZMod.castHom (dvd_mul_right m k) (ZMod m)
  let s_m : Fin (2 * m + 2 * (m * k) - 3) → ZMod m × ZMod m := fun i => ((s i).fst, π (s i).snd)
  obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ := extract_disjoint_blocks
    (fun I => #I = m ∧ ∑ i ∈ I, s_m i = 0) m
    (fun I hI => card_pos.mp (by omega))
    (fun I hI => le_of_eq hI.left)
    (univ : Finset (Fin (2 * m + 2 * (m * k) - 3))) (2 * k - 1) (4 * m - 3)
    (fun R _ hR => reiher_kemnitz_finset hm (Fin (2 * m + 2 * (m * k) - 3)) R hR s_m)
    (fun j hj => by
      rw [card_univ, Fintype.card_fin]
      have hjle : j + 1 ≤ 2 * k - 1 := hj
      have hmul : (j + 1) * m ≤ (2 * k - 1) * m := Nat.mul_le_mul_right m hjle
      have hjm : (j + 1) * m = j * m + m := Nat.succ_mul j m
      have hsub : (2 * k - 1) * m = 2 * (m * k) - m := by rw [Nat.sub_mul]; ring_nf
      have hmk : m ≤ m * k := Nat.le_mul_of_pos_right m hk1
      omega)
  let q : Finset (Fin (2 * m + 2 * (m * k) - 3)) → ZMod k :=
    fun I => (((∑ i ∈ I, (s i).snd.val) / m : ℕ) : ZMod k)
  obtain ⟨ℬ, hℬsub, hℬcard, hℬsum⟩ := ZMod.erdos_ginzburg_ziv (s := 𝒜) q (by rw [h𝒜card])
  have hℬdisj : (ℬ : Set _).Pairwise _root_.Disjoint := h𝒜disj.mono hℬsub
  refine ⟨ℬ.biUnion id, ?_, ?_⟩
  · rw [card_biUnion_const hℬdisj (fun I hI => (h𝒜 I (hℬsub hI)).right.left), hℬcard, mul_comm]
  · rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero]
    refine ⟨?_, zmod_sum_eq_zero_of_dvd hm hk1 _ (fun i => (s i).snd) ?_⟩
    · rw [sum_biUnion (t := id) hℬdisj]
      simp only [id_eq]
      refine sum_eq_zero fun I hI => ?_
      have h0 := congrArg Prod.fst (h𝒜 I (hℬsub hI)).right.right
      rwa [Prod.fst_sum, Prod.fst_zero] at h0
    · refine mul_dvd_sum_biUnion_of_quot_zero ℬ hℬdisj (fun i => (s i).snd.val) (fun I hI => ?_)
        hℬsum
      have h0 := congrArg Prod.snd (h𝒜 I (hℬsub hI)).right.right
      rw [Prod.snd_sum, Prod.snd_zero] at h0
      exact dvd_sum_val_of_castHom_eq_zero hm hk1 I (fun i => (s i).snd) h0

/-- Explicit 4-block witness `(0, 0)^{n-1} (0, 1)^{n-1} (1, 0)^{m-1} (1, 1)^{m-1}` in
`ZMod m × ZMod n`. -/
private def kemnitzWitness (m n : ℕ) : Fin (2 * m + 2 * n - 4) → ZMod m × ZMod n := fun i =>
  if i.val < n - 1 then (0, 0)
  else if i.val < 2 * n - 2 then (0, 1)
  else if i.val < 2 * n - 2 + (m - 1) then (1, 0)
  else (1, 1)

private theorem sum_kemnitzWitness_ne_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (I : Finset (Fin (2 * m + 2 * n - 4))) (hI : #I = n) :
    ∑ i ∈ I, kemnitzWitness m n i ≠ 0 := by
  let s := kemnitzWitness m n
  let I₀₀ := I.filter fun i => i.val < n - 1
  let I₀₁ := I.filter fun i => n - 1 ≤ i.val ∧ i.val < 2 * n - 2
  let I₁₀ := I.filter fun i => 2 * n - 2 ≤ i.val ∧ i.val < 2 * n - 2 + (m - 1)
  let I₁₁ := I.filter fun i => 2 * n - 2 + (m - 1) ≤ i.val
  let Ihi := I.filter fun i => 2 * n - 2 ≤ i.val
  have hc₀₀ : #I₀₀ ≤ n - 1 := card_filter_val_lt_le (by omega) I
  have hc₀₁ : #I₀₁ ≤ n - 1 := (card_filter_val_Ico_le (by omega) I).trans (by omega)
  have hc₁₀ : #I₁₀ ≤ m - 1 := (card_filter_val_Ico_le (by omega) I).trans (by omega)
  have hc₁₁ : #I₁₁ ≤ m - 1 := (card_filter_val_ge_le (by omega) I).trans (by omega)
  have h1011 : #Ihi = #I₁₀ + #I₁₁ := by
    have hhi : Ihi = I₁₀ ∪ I₁₁ := by
      ext i
      simp only [Ihi, I₁₀, I₁₁, mem_filter, mem_union]
      exact ⟨fun ⟨hi, hge⟩ => (lt_or_ge i.val (2 * n - 2 + (m - 1))).imp
        (fun hlt => ⟨hi, hge, hlt⟩) (fun hge' => ⟨hi, hge'⟩),
        fun h => h.elim (fun ⟨hi, hge, _⟩ => ⟨hi, hge⟩) (fun ⟨hi, hge'⟩ => ⟨hi, by omega⟩)⟩
    rw [hhi, card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
  have hpart : #I₀₀ + #I₀₁ + #I₁₀ + #I₁₁ = n := by
    have h0 := card_filter_lt_add_Ico_add_ge I Fin.val (n - 1) (2 * n - 2) (by omega)
    change #I₀₀ + #I₀₁ + #Ihi = #I at h0
    omega
  refine prod_sum_ne_zero_of_dvd_bounds I s (a := #I₁₀) (b := #I₀₁) (c := #I₁₁)
    (by omega) (by omega) ?_ ?_
    (fun hx hy => by rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega)
  · rw [sum_eq_card_filter_of_ite I (fun i => (s i).fst) (fun i => 2 * n - 2 ≤ i.val)
      (fun i _ => by simp only [s, kemnitzWitness]; split_ifs <;> first | rfl | omega)]
    exact congrArg Nat.cast h1011
  · rw [sum_eq_card_filter_of_ite I (fun i => (s i).snd)
      (fun i => (n - 1 ≤ i.val ∧ i.val < 2 * n - 2) ∨ 2 * n - 2 + (m - 1) ≤ i.val)
      (fun i _ => by simp only [s, kemnitzWitness]; split_ifs <;> first | rfl | omega),
      card_filter_or_of_disjoint I _ _ (fun _ _ h1 h2 => by omega)]

/-- Unit-exact `2 * m + 2 * n - 4` asymmetric rank-2 Kemnitz lower bound: for all `1 ≤ m` and
`2 ≤ n` (without needing `m ∣ n`), `(0, 0)^{n-1} (0, 1)^{n-1} (1, 0)^{m-1} (1, 1)^{m-1}` avoids
length-`n` zero-sum subsequences in `ZMod m × ZMod n`. -/
theorem exists_no_asymmetric_kemnitz_zero_sum {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    ∃ s : Fin (2 * m + 2 * n - 4) → ZMod m × ZMod n,
      ∀ I : Finset (Fin (2 * m + 2 * n - 4)), #I = n → ∑ i ∈ I, s i ≠ 0 :=
  ⟨kemnitzWitness m n, sum_kemnitzWitness_ne_zero hm hn⟩

/-- Unit-exact `4 * n - 4` Kemnitz lower bound: for every `n ≥ 2`, `n - 1` copies each of
`(0, 0), (1, 0), (0, 1), (1, 1)` contain no length-`n` zero-sum subsequence. -/
theorem exists_no_kemnitz_zero_sum {n : ℕ} (hn : 2 ≤ n) :
    ∃ s : Fin (4 * n - 4) → ZMod n × ZMod n,
      ∀ I : Finset (Fin (4 * n - 4)), #I = n → ∑ i ∈ I, s i ≠ 0 := by
  have heq : 2 * n + 2 * n - 4 = 4 * n - 4 := by omega
  rw [← heq]
  exact exists_no_asymmetric_kemnitz_zero_sum (by omega : 1 ≤ n) hn

/-- **Short Zero-Sum Upper Bound `η(ZMod n × ZMod n) ≤ 3 * n - 2`:** for every `n ≥ 1`, every
`(3 * n - 2)`-sequence in `ZMod n × ZMod n` contains a nonempty zero-sum subsequence of length at
most `n` (paired with the matching `3 * n - 3` lower bound `exists_no_short_zero_sum_zmod_prod`). -/
theorem short_zero_sum_zmod_prod {n : ℕ} (hn : 1 ≤ n) (s : Fin (3 * n - 2) → ZMod n × ZMod n) :
    ∃ I : Finset (Fin (3 * n - 2)), I.Nonempty ∧ #I ≤ n ∧ ∑ i ∈ I, s i = 0 := by
  obtain ⟨J, hJcard, hJsum⟩ := reiher_kemnitz hn (zeroPad (3 * n - 2) (4 * n - 3) s)
  obtain ⟨I, hIne, hIle, hIsum⟩ :=
    exists_subset_of_zeroPad (m := 3 * n - 2) (N := 4 * n - 3) (by omega) s J (by omega)
  exact ⟨I, hIne, hIle.trans_eq hJcard, hIsum.trans hJsum⟩

/-- Unit-exact `3 * n - 3` short zero-sum lower bound: `n - 1` copies each of
`(0, 1), (1, 0), (1, 1)` contain no nonempty zero-sum subsequence of length `≤ n`. -/
theorem exists_no_short_zero_sum_zmod_prod {n : ℕ} (hn : 2 ≤ n) :
    ∃ s : Fin (3 * n - 3) → ZMod n × ZMod n,
      ∀ I : Finset (Fin (3 * n - 3)), I.Nonempty → #I ≤ n → ∑ i ∈ I, s i ≠ 0 := by
  let shift : Fin (3 * n - 3) ↪ Fin (2 * n + 2 * n - 4) :=
    ⟨fun j => ⟨n - 1 + j.val, by omega⟩, fun j₁ j₂ h =>
      Fin.ext (by have hv : n - 1 + j₁.val = n - 1 + j₂.val := Fin.mk.inj h; omega)⟩
  refine ⟨fun j => kemnitzWitness n n (shift j), fun I hIne hIle hsum => ?_⟩
  have hIpos : 1 ≤ #I := card_pos.mpr hIne
  let Z₀ : Finset (Fin (2 * n + 2 * n - 4)) := univ.filter fun i => i.val < n - #I
  have hdisj : _root_.Disjoint Z₀ (I.map shift) := by
    rw [disjoint_left]
    intro i hiZ hiM
    rw [mem_map] at hiM
    obtain ⟨j, -, rfl⟩ := hiM
    have hlt : n - 1 + j.val < n - #I := (mem_filter.mp hiZ).right
    omega
  apply sum_kemnitzWitness_ne_zero (by omega : 1 ≤ n) hn (Z₀ ∪ I.map shift)
    (by rw [card_union_of_disjoint hdisj, card_fin_filter_lt (by omega), card_map]; omega)
  rw [sum_union hdisj, sum_map]
  have hZ0 : ∑ i ∈ Z₀, kemnitzWitness n n i = 0 :=
    sum_eq_zero fun i hi => by
      have hlt : i.val < n - 1 := by have := (mem_filter.mp hi).right; omega
      simp only [kemnitzWitness, hlt, ↓reduceIte]; rfl
  rw [hZ0, zero_add, hsum]

/-! ### Part 3. Olson's (1969) Exact `p`-Group & All-Rank-`2` Davenport Constants -/

/-- Exact (`sInf`-free) Davenport-constant specification `D(G) = D`: every length-`D` sequence has a
nonempty zero-sum subsequence, while some length-`(D - 1)` sequence is zero-sum-free. -/
@[expose] def IsExactDavenportConst (G : Type u) [AddCommMonoid G] (D : ℕ) : Prop :=
  1 ≤ D ∧ (∀ s : Fin D → G, ∃ I : Finset (Fin D), I.Nonempty ∧ ∑ i ∈ I, s i = 0) ∧
    ∃ s : Fin (D - 1) → G, ∀ I : Finset (Fin (D - 1)), I.Nonempty → ∑ i ∈ I, s i ≠ 0

private theorem fwdDiff_zero_fn {G : Type*} [AddCommGroup G] {p : ℕ} (g : G) :
    fwdDiff g (0 : G → ZMod p) = 0 :=
  fwdDiff_const g 0

private theorem fwdDiff_zero_step {G : Type*} [AddCommGroup G] {p : ℕ} (f : G → ZMod p) :
    fwdDiff (0 : G) f = 0 :=
  funext fun x => by simp only [fwdDiff, add_zero, sub_self, Pi.zero_apply]

private theorem fwdDiff_comm {G : Type*} [AddCommGroup G] {p : ℕ} (g h : G)
    (f : G → ZMod p) :
    fwdDiff g (fwdDiff h f) = fwdDiff h (fwdDiff g f) :=
  funext fun x => by simp only [fwdDiff, add_assoc, add_comm g h]; ring

private theorem fwdDiff_add_step {G : Type*} [AddCommGroup G] {p : ℕ} (g h : G)
    (f : G → ZMod p) :
    fwdDiff (g + h) f = fwdDiff g f + fwdDiff h f + fwdDiff g (fwdDiff h f) :=
  funext fun x => by simp only [fwdDiff, Pi.add_apply, add_assoc, add_comm g h]; ring

private theorem fwdDiff_iter_comm {G : Type*} [AddCommGroup G] {p : ℕ} (g h : G) (n : ℕ)
    (f : G → ZMod p) :
    (fwdDiff g)^[n] (fwdDiff h f) = fwdDiff h ((fwdDiff g)^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, fwdDiff_comm]

private theorem fwdDiff_iter_zero_fn {G : Type*} [AddCommGroup G] {p : ℕ} (g : G) (n : ℕ) :
    (fwdDiff g)^[n] (0 : G → ZMod p) = 0 :=
  funext fun x => by
    simp only [fwdDiff_iter_eq_sum_shift, Pi.zero_apply, smul_zero, sum_const_zero]

/-- Frobenius identity in `ZMod p`: `(fwdDiff g)^[p] = fwdDiff (p • g)` for every prime `p`,
proved directly from `Mathlib.Algebra.Group.ForwardDiff.fwdDiff_iter_eq_sum_shift`. -/
private theorem fwdDiff_iter_prime {G : Type*} [AddCommGroup G] {p : ℕ} [Fact p.Prime]
    (g : G) (f : G → ZMod p) :
    (fwdDiff g)^[p] f = fwdDiff (p • g) f := by
  have hp : p.Prime := Fact.out
  funext x
  rw [fwdDiff_iter_eq_sum_shift g f p x, sum_range_succ']
  have hrange_eq : p = (p - 1) + 1 := by have := hp.one_le; omega
  have hmid : ∑ k ∈ range (p - 1),
      ((-1 : ℤ) ^ (p - (k + 1)) * (p.choose (k + 1) : ℤ)) • f (x + (k + 1) • g) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [mem_range] at hk
    have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) (by omega)
    rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff _ p).mpr hdvd, mul_zero, zero_mul]
  have hm1_p : (-1 : ZMod p) ^ p = -1 := by
    by_cases hp2 : p = 2
    · subst hp2
      have h20 : ((2 : ℕ) : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
      rw [Nat.cast_ofNat] at h20
      linear_combination h20
    · exact (hp.odd_of_ne_two hp2).neg_one_pow
  have hmain :
      (∑ k ∈ range p,
        ((-1 : ℤ) ^ (p - (k + 1)) * (p.choose (k + 1) : ℤ)) • f (x + (k + 1) • g)) =
      f (x + p • g) := by
    conv_lhs => arg 1; rw [hrange_eq]
    rw [sum_range_succ, hmid, zero_add]
    have hsub : p - 1 + 1 = p := by have := hp.one_le; omega
    rw [hsub, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, one_smul]
  rw [hmain, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, hm1_p, zero_nsmul, add_zero, fwdDiff]
  ring

/-- Iterated Frobenius identity: `(fwdDiff g)^[p ^ d] = fwdDiff ((p ^ d) • g)` for prime `p`. -/
private theorem fwdDiff_iter_prime_pow {G : Type*} [AddCommGroup G] {p : ℕ} [Fact p.Prime]
    (d : ℕ) (g : G) (f : G → ZMod p) :
    (fwdDiff g)^[p ^ d] f = fwdDiff (p ^ d • g) f := by
  induction d generalizing f with
  | zero => rw [pow_zero, Function.iterate_one, one_nsmul]
  | succ d ih =>
    have hfun : (fwdDiff g)^[p ^ d] = fwdDiff (p ^ d • g) := funext fun h => ih h
    rw [pow_succ, Function.iterate_mul, hfun, fwdDiff_iter_prime, mul_nsmul]

/-- Apply `(fwdDiff (Pi.single i 1))^[a i]` over all coordinates `i` in a list of basis indices. -/
private def iterBasisList {p r : ℕ} (e : Fin r → ℕ) (a : Fin r → ℕ)
    (f : (∀ i : Fin r, ZMod (p ^ e i)) → ZMod p) :
    List (Fin r) → (∀ i : Fin r, ZMod (p ^ e i)) → ZMod p
  | [] => f
  | i :: L => (fwdDiff (Pi.single i (1 : ZMod (p ^ e i))))^[a i] (iterBasisList e a f L)

private theorem iterBasisList_zero_fn {p r : ℕ} (e : Fin r → ℕ) (a : Fin r → ℕ) :
    ∀ L : List (Fin r), iterBasisList e a (0 : (∀ i : Fin r, ZMod (p ^ e i)) → ZMod p) L = 0
  | [] => rfl
  | i :: L => by rw [iterBasisList, iterBasisList_zero_fn e a L, fwdDiff_iter_zero_fn]

private theorem iterBasisList_add_fn {p r : ℕ} (e : Fin r → ℕ) (a : Fin r → ℕ)
    (f₁ f₂ : (∀ i : Fin r, ZMod (p ^ e i)) → ZMod p) :
    ∀ L : List (Fin r),
      iterBasisList e a (f₁ + f₂) L = iterBasisList e a f₁ L + iterBasisList e a f₂ L
  | [] => rfl
  | i :: L => by
    rw [iterBasisList, iterBasisList, iterBasisList, iterBasisList_add_fn e a f₁ f₂ L,
      fwdDiff_iter_add]

private theorem iterBasisList_fwdDiff_comm {p r : ℕ} (e : Fin r → ℕ) (a : Fin r → ℕ)
    (g : ∀ i : Fin r, ZMod (p ^ e i)) (f : (∀ i : Fin r, ZMod (p ^ e i)) → ZMod p) :
    ∀ L : List (Fin r),
      iterBasisList e a (fwdDiff g f) L = fwdDiff g (iterBasisList e a f L)
  | [] => rfl
  | i :: L => by
    rw [iterBasisList, iterBasisList, iterBasisList_fwdDiff_comm e a g f L, fwdDiff_iter_comm]

private theorem iterBasisList_eq_zero_of_mem_ge {p r : ℕ} [Fact p.Prime] (e : Fin r → ℕ)
    (a : Fin r → ℕ) (f : (∀ i : Fin r, ZMod (p ^ e i)) → ZMod p) :
    ∀ L : List (Fin r), ∀ i ∈ L, p ^ e i ≤ a i → iterBasisList e a f L = 0
  | [], _, hi, _ => by cases hi
  | j :: L, i, hi, hle => by
    rw [List.mem_cons] at hi
    rcases hi with rfl | hiL
    · rw [iterBasisList]
      have hsplit : a i = (a i - p ^ e i) + p ^ e i := by omega
      rw [hsplit, Function.iterate_add_apply, fwdDiff_iter_prime_pow]
      have hord : p ^ e i • (Pi.single i (1 : ZMod (p ^ e i)) :
          ∀ j : Fin r, ZMod (p ^ e j)) = 0 := by
        funext j
        rw [Pi.smul_apply, Pi.zero_apply]
        by_cases hj : j = i
        · subst hj
          rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, CharP.cast_eq_zero]
        · rw [Pi.single_eq_of_ne hj, smul_zero]
      rw [hord, fwdDiff_zero_step, fwdDiff_iter_zero_fn]
    · rw [iterBasisList, iterBasisList_eq_zero_of_mem_ge e a f L i hiL hle, fwdDiff_iter_zero_fn]

private theorem iterBasisList_congr {p r : ℕ} (e : Fin r → ℕ) (a₁ a₂ : Fin r → ℕ)
    (f : (∀ j : Fin r, ZMod (p ^ e j)) → ZMod p) :
    ∀ L : List (Fin r), (∀ j ∈ L, a₁ j = a₂ j) →
      iterBasisList e a₁ f L = iterBasisList e a₂ f L
  | [], _ => rfl
  | j :: L, h => by
    rw [iterBasisList, iterBasisList, h j (List.mem_cons_self ..),
      iterBasisList_congr e a₁ a₂ f L fun k hk => h k (List.mem_cons_of_mem _ hk)]

private theorem iterBasisList_update_succ {p r : ℕ} (e : Fin r → ℕ) (a : Fin r → ℕ)
    (i : Fin r) (f : (∀ j : Fin r, ZMod (p ^ e j)) → ZMod p) :
    ∀ L : List (Fin r), L.Nodup → i ∈ L →
      iterBasisList e a (fwdDiff (Pi.single i (1 : ZMod (p ^ e i))) f) L =
        iterBasisList e (Function.update a i (a i + 1)) f L
  | [], _, hi => by cases hi
  | j :: L, hnd, hi => by
    rw [List.nodup_cons] at hnd
    rw [List.mem_cons] at hi
    rcases hi with rfl | hiL
    · rw [iterBasisList, iterBasisList, Function.update_self, Function.iterate_succ_apply',
        iterBasisList_fwdDiff_comm, fwdDiff_iter_comm]
      congr 2
      refine iterBasisList_congr e a (Function.update a i (a i + 1)) f L fun k hk => ?_
      have hki : k ≠ i := fun h => hnd.left (h ▸ hk)
      rw [Function.update_of_ne hki]
    · have hji : j ≠ i := fun h => hnd.left (h ▸ hiL)
      rw [iterBasisList, iterBasisList, Function.update_of_ne hji,
        iterBasisList_update_succ e a i f L hnd.right hiL]

private theorem iterBasisList_zero_exp {p r : ℕ} (e : Fin r → ℕ)
    (f : (∀ j : Fin r, ZMod (p ^ e j)) → ZMod p) :
    ∀ L : List (Fin r), iterBasisList e (fun _ => 0) f L = f
  | [] => rfl
  | _ :: L => by rw [iterBasisList, Function.iterate_zero, id_eq, iterBasisList_zero_exp e f L]

/-- Expansion of `L.foldr (fun j acc => fwdDiff (s j) acc) f x` as a signed powerset sum. -/
private theorem foldr_fwdDiff_apply {G : Type*} [AddCommGroup G] {p k : ℕ}
    (s : Fin k → G) (f : G → ZMod p) :
    ∀ (L : List (Fin k)), L.Nodup → ∀ x : G,
      L.foldr (fun j acc => fwdDiff (s j) acc) f x =
        ∑ I ∈ L.toFinset.powerset,
          (-1 : ZMod p) ^ (L.length - #I) * f (x + ∑ j ∈ I, s j)
  | [], _, x => by
    simp only [List.foldr_nil, List.toFinset_nil, powerset_empty, sum_singleton, List.length_nil,
      card_empty, Nat.sub_self, pow_zero, one_mul, sum_empty, add_zero]
  | a :: L, hnd, x => by
    rw [List.nodup_cons] at hnd
    rw [List.foldr_cons, fwdDiff, foldr_fwdDiff_apply s f L hnd.right (x + s a),
      foldr_fwdDiff_apply s f L hnd.right x, List.toFinset_cons, powerset_insert]
    have haNot : a ∉ L.toFinset := by rw [List.mem_toFinset]; exact hnd.left
    have hdisj : _root_.Disjoint L.toFinset.powerset (L.toFinset.powerset.image (insert a)) := by
      rw [disjoint_left]
      intro I hI hIimg
      rw [mem_powerset] at hI
      rw [mem_image] at hIimg
      obtain ⟨J, -, rfl⟩ := hIimg
      exact haNot (hI (mem_insert_self a J))
    rw [sum_union hdisj, sum_image]
    · have h1 :
          ∑ I ∈ L.toFinset.powerset,
            (-1 : ZMod p) ^ ((a :: L).length - #(insert a I)) *
              f (x + ∑ j ∈ insert a I, s j) =
          ∑ I ∈ L.toFinset.powerset,
            (-1 : ZMod p) ^ (L.length - #I) * f (x + s a + ∑ j ∈ I, s j) := by
        refine sum_congr rfl fun I hI => ?_
        have haI : a ∉ I := fun hm => haNot (mem_powerset.mp hI hm)
        rw [List.length_cons, card_insert_of_notMem haI, Nat.add_sub_add_right, sum_insert haI,
          add_assoc]
      have h2 :
          ∑ I ∈ L.toFinset.powerset,
            (-1 : ZMod p) ^ ((a :: L).length - #I) * f (x + ∑ j ∈ I, s j) =
          -(∑ I ∈ L.toFinset.powerset,
            (-1 : ZMod p) ^ (L.length - #I) * f (x + ∑ j ∈ I, s j)) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun I hI => ?_
        have hIle : #I ≤ L.length := by
          calc
            #I ≤ #L.toFinset := card_le_card (mem_powerset.mp hI)
            _ ≤ L.length := List.toFinset_card_le L
        have hsub : (a :: L).length - #I = (L.length - #I) + 1 := by
          rw [List.length_cons]; omega
        rw [hsub, pow_succ]
        ring
      rw [h1, h2]
      ring
    · intro I₁ hI₁ I₂ hI₂ heq
      have ha1 : a ∉ I₁ := fun hm => haNot (mem_powerset.mp hI₁ hm)
      have ha2 : a ∉ I₂ := fun hm => haNot (mem_powerset.mp hI₂ hm)
      have := congrArg (fun T => T.erase a) heq
      rwa [erase_insert ha1, erase_insert ha2] at this

/-- **Olson's Alternating Zero-Sum Congruence (1969):** in every finite abelian `p`-group
`∀ i : Fin r, ZMod (p ^ e i)`, whenever `k > ∑ i, (p ^ e i - 1)`, the alternating sum of `(-1)^#I`
over all zero-sum subsets `I ⊆ Fin k` vanishes in `ZMod p`. -/
theorem olson_pGroup_zero_sum_alt_congruence {p r k : ℕ} [Fact p.Prime] (e : Fin r → ℕ)
    (hk : ∑ i : Fin r, (p ^ e i - 1) < k) (s : Fin k → ∀ i : Fin r, ZMod (p ^ e i)) :
    (∑ I ∈ univ.powerset.filter (fun I : Finset (Fin k) => ∑ j ∈ I, s j = 0),
      (-1 : ZMod p) ^ #I) = 0 := by
  have hp : p.Prime := Fact.out
  let G := ∀ i : Fin r, ZMod (p ^ e i)
  let VanishesAbove : ℕ → (G → ZMod p) → Prop := fun d f =>
    ∀ a : Fin r → ℕ, d ≤ ∑ i : Fin r, a i → iterBasisList e a f (List.finRange r) = 0
  have hvan_add : ∀ d f₁ f₂, VanishesAbove d f₁ → VanishesAbove d f₂ →
      VanishesAbove d (f₁ + f₂) := by
    intro d f₁ f₂ h1 h2 a ha
    rw [iterBasisList_add_fn, h1 a ha, h2 a ha, add_zero]
  have hvan_diff_pres : ∀ d (g : G) f, VanishesAbove d f → VanishesAbove d (fwdDiff g f) := by
    intro d g f hf a ha
    rw [iterBasisList_fwdDiff_comm, hf a ha, fwdDiff_zero_fn]
  have hvan_basis : ∀ d (i : Fin r) f, VanishesAbove (d + 1) f →
      VanishesAbove d (fwdDiff (Pi.single i (1 : ZMod (p ^ e i))) f) := by
    intro d i f hf a ha
    rw [iterBasisList_update_succ e a i f (List.finRange r) (List.nodup_finRange r)
      (List.mem_finRange i)]
    refine hf (Function.update a i (a i + 1)) ?_
    have hsum_upd : ∑ j : Fin r, Function.update a i (a i + 1) j = (∑ j : Fin r, a j) + 1 := by
      rw [← add_sum_erase univ (Function.update a i (a i + 1)) (mem_univ i),
        ← add_sum_erase univ a (mem_univ i), Function.update_self]
      have her : ∑ j ∈ univ.erase i, Function.update a i (a i + 1) j =
          ∑ j ∈ univ.erase i, a j :=
        sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).left _ _
      rw [her]; omega
    omega
  have hvan_nsmul_basis : ∀ d (i : Fin r) (m : ℕ) f, VanishesAbove (d + 1) f →
      VanishesAbove d (fwdDiff (m • (Pi.single i (1 : ZMod (p ^ e i)) : G)) f) := by
    intro d i m f hf
    induction m with
    | zero =>
      intro a _
      rw [zero_nsmul, fwdDiff_zero_step, iterBasisList_zero_fn]
    | succ m ih =>
      rw [succ_nsmul, fwdDiff_add_step]
      exact hvan_add d _ _ (hvan_add d _ _ ih (hvan_basis d i f hf))
        (hvan_diff_pres d _ _ (hvan_basis d i f hf))
  have hvan_any : ∀ d (g : G) f, VanishesAbove (d + 1) f → VanishesAbove d (fwdDiff g f) := by
    intro d g f hf
    have hdecomp : g = ∑ i ∈ (univ : Finset (Fin r)),
        (g i).val • (Pi.single i (1 : ZMod (p ^ e i)) : G) := by
      funext j
      have : NeZero (p ^ e j) := ⟨pow_ne_zero (e j) hp.ne_zero⟩
      rw [Finset.sum_apply]
      have hsingle : ∀ i : Fin r,
          (((g i).val • (Pi.single i (1 : ZMod (p ^ e i)) : G)) j) =
            if i = j then g j else 0 := by
        intro i
        rw [Pi.smul_apply]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
        · have hji : j ≠ i := Ne.symm hij
          simp only [hij, ↓reduceIte, Pi.single_eq_of_ne hji, smul_zero]
      rw [sum_congr rfl (fun i _ => hsingle i)]
      simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    rw [hdecomp]
    have hsum_step : ∀ S : Finset (Fin r),
        VanishesAbove d
          (fwdDiff (∑ i ∈ S, (g i).val • (Pi.single i (1 : ZMod (p ^ e i)) : G)) f) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro a _
        rw [sum_empty, fwdDiff_zero_step, iterBasisList_zero_fn]
      | insert i S hiS ih =>
        rw [sum_insert hiS, fwdDiff_add_step]
        exact hvan_add d _ _
          (hvan_add d _ _ (hvan_nsmul_basis d i (g i).val f hf) ih)
          (hvan_diff_pres d _ _ ih)
    exact hsum_step univ
  have hvan_top : ∀ f : G → ZMod p, VanishesAbove k f := by
    intro f a ha
    have hlt : ∑ i : Fin r, (p ^ e i - 1) < ∑ i : Fin r, a i := lt_of_lt_of_le hk ha
    obtain ⟨i, -, hi_lt⟩ := exists_lt_of_sum_lt hlt
    have hge : p ^ e i ≤ a i := by
      have hpow_pos : 1 ≤ p ^ e i := Nat.one_le_pow (e i) p hp.pos
      omega
    exact iterBasisList_eq_zero_of_mem_ge e a f (List.finRange r) i (List.mem_finRange i) hge
  let δ₀ : G → ZMod p := fun x => if x = 0 then 1 else 0
  have hvan_fold : ∀ (L : List (Fin k)) (d : ℕ) (f : G → ZMod p),
      VanishesAbove (d + L.length) f →
      VanishesAbove d (L.foldr (fun j acc => fwdDiff (s j) acc) f) := by
    intro L
    induction L with
    | nil =>
      intro d f hf
      simpa only [List.length_nil, add_zero, List.foldr_nil] using hf
    | cons a L ih =>
      intro d f hf
      rw [List.foldr_cons]
      refine hvan_any d (s a) _ (ih (d + 1) f ?_)
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 L.length] using hf
  have hvan0 : VanishesAbove 0 ((List.finRange k).foldr (fun j acc => fwdDiff (s j) acc) δ₀) :=
    hvan_fold (List.finRange k) 0 δ₀ (by rw [zero_add, List.length_finRange]; exact hvan_top δ₀)
  have hfold_zero : (List.finRange k).foldr (fun j acc => fwdDiff (s j) acc) δ₀ = 0 := by
    have h := hvan0 (fun _ => 0) (by simp only [sum_const_zero, le_refl])
    rwa [iterBasisList_zero_exp] at h
  have heval0 : ((List.finRange k).foldr (fun j acc => fwdDiff (s j) acc) δ₀) 0 = 0 := by
    rw [hfold_zero, Pi.zero_apply]
  rw [foldr_fwdDiff_apply s δ₀ (List.finRange k) (List.nodup_finRange k) 0] at heval0
  have htoFinset : (List.finRange k).toFinset = univ := by
    ext j; simp only [List.mem_toFinset, List.mem_finRange, mem_univ]
  rw [htoFinset, List.length_finRange] at heval0
  have hpow_split : ∀ I : Finset (Fin k),
      (-1 : ZMod p) ^ (k - #I) = (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ #I := by
    intro I
    have hIle : #I ≤ k := by have := card_le_univ I; rwa [Fintype.card_fin] at this
    calc
      (-1 : ZMod p) ^ (k - #I) =
          (-1 : ZMod p) ^ (k - #I) * ((-1 : ZMod p) ^ #I * (-1 : ZMod p) ^ #I) := by
        rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul #I), mul_one]
      _ = ((-1 : ZMod p) ^ (k - #I) * (-1 : ZMod p) ^ #I) * (-1 : ZMod p) ^ #I := by ring
      _ = (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ #I := by rw [← pow_add, Nat.sub_add_cancel hIle]
  have hrew :
      (∑ I ∈ (univ : Finset (Fin k)).powerset,
        (-1 : ZMod p) ^ (k - #I) * δ₀ (0 + ∑ j ∈ I, s j)) =
      (-1 : ZMod p) ^ k *
        ∑ I ∈ (univ : Finset (Fin k)).powerset.filter (fun I : Finset (Fin k) => ∑ j ∈ I, s j = 0),
          (-1 : ZMod p) ^ #I := by
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun I _ => ?_
    rw [hpow_split I, zero_add]
    by_cases hsum : ∑ j ∈ I, s j = 0
    · simp only [δ₀, hsum, ↓reduceIte, mul_one]
    · simp only [δ₀, hsum, ↓reduceIte, mul_zero]
  rw [hrew] at heval0
  have hcancel := congrArg (fun x => (-1 : ZMod p) ^ k * x) heval0
  rw [← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul k), one_mul, mul_zero]
    at hcancel
  exact hcancel

/-- **Olson's `p`-Group Davenport Upper Bound (1969):** every sequence of length
`1 + ∑ i : Fin r, (p ^ e i - 1)` in `∀ i : Fin r, ZMod (p ^ e i)` contains a nonempty zero-sum
subsequence (paired with `olson_pGroup_davenport_sharp` in `isExactDavenportConst_pGroup`). -/
theorem olson_pGroup_davenport_exists {p r : ℕ} [Fact p.Prime] (e : Fin r → ℕ)
    (s : Fin (1 + ∑ i : Fin r, (p ^ e i - 1)) → ∀ i : Fin r, ZMod (p ^ e i)) :
    ∃ I : Finset (Fin (1 + ∑ i : Fin r, (p ^ e i - 1))), I.Nonempty ∧ ∑ j ∈ I, s j = 0 := by
  by_contra hno
  have hcong := olson_pGroup_zero_sum_alt_congruence e
    (Nat.lt_add_of_pos_left Nat.one_pos) s
  have hfilt : (univ : Finset (Fin (1 + ∑ i : Fin r, (p ^ e i - 1)))).powerset.filter
      (fun I => ∑ j ∈ I, s j = 0) = {∅} := by
    ext I
    simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_singleton]
    constructor
    · intro hsum
      by_contra hne
      exact hno ⟨I, Finset.ne_empty_iff_nonempty.mp hne, hsum⟩
    · rintro rfl; exact sum_empty
  rw [hfilt, sum_singleton, card_empty, pow_zero] at hcong
  exact one_ne_zero hcong

/-- Unit-exact lower bound for Olson's `p`-group Davenport constant: repeating each basis vector
`p ^ e i - 1` times yields a zero-sum-free sequence of length `∑ i, (p ^ e i - 1)`. -/
theorem olson_pGroup_davenport_sharp {p r : ℕ} [Fact p.Prime] (e : Fin r → ℕ) :
    ∃ s : Fin (∑ i : Fin r, (p ^ e i - 1)) → ∀ i : Fin r, ZMod (p ^ e i),
      ∀ I : Finset (Fin (∑ i : Fin r, (p ^ e i - 1))), I.Nonempty → ∑ j ∈ I, s j ≠ 0 := by
  have hp : p.Prime := Fact.out
  let Idx := Σ i : Fin r, Fin (p ^ e i - 1)
  have hcard : Fintype.card Idx = ∑ i : Fin r, (p ^ e i - 1) := by
    rw [Fintype.card_sigma]
    exact sum_congr rfl fun i _ => Fintype.card_fin _
  let eqv : Idx ≃ Fin (∑ i : Fin r, (p ^ e i - 1)) := Fintype.equivFinOfCardEq hcard
  let s : Fin (∑ i : Fin r, (p ^ e i - 1)) → ∀ i : Fin r, ZMod (p ^ e i) :=
    fun j => Pi.single (eqv.symm j).fst (1 : ZMod (p ^ e (eqv.symm j).fst))
  refine ⟨s, fun I hIne hsum => ?_⟩
  obtain ⟨j₀, hj₀⟩ := hIne
  let i₀ : Fin r := (eqv.symm j₀).fst
  let I₀ := I.filter fun j => (eqv.symm j).fst = i₀
  have hI₀_pos : 1 ≤ #I₀ := card_pos.mpr ⟨j₀, mem_filter.mpr ⟨hj₀, rfl⟩⟩
  have hI₀_le : #I₀ ≤ p ^ e i₀ - 1 := by
    have hcard_le : #I₀ ≤ Fintype.card (Fin (p ^ e i₀ - 1)) := by
      refine card_le_card_of_injOn
        (fun j => if h : (eqv.symm j).fst = i₀ then h ▸ (eqv.symm j).snd
          else (eqv.symm j₀).snd)
        (fun _ _ => mem_univ _) ?_
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : (eqv.symm j₁).fst = i₀ := (mem_filter.mp hj₁).right
      have h2 : (eqv.symm j₂).fst = i₀ := (mem_filter.mp hj₂).right
      simp only [h1, h2, ↓reduceDIte] at heq
      apply eqv.symm.injective
      generalize eqv.symm j₁ = x₁ at h1 heq
      generalize eqv.symm j₂ = x₂ at h2 heq
      cases x₁ with
      | mk a₁ b₁ =>
        cases x₂ with
        | mk a₂ b₂ =>
          dsimp only at h1 h2 heq
          subst h1; subst h2
          exact congrArg (Sigma.mk _) heq
    rwa [Fintype.card_fin] at hcard_le
  have hcoord : (∑ j ∈ I, s j) i₀ = (#I₀ : ZMod (p ^ e i₀)) := by
    rw [Finset.sum_apply]
    have hite : ∀ j ∈ I, s j i₀ = if (eqv.symm j).fst = i₀ then (1 : ZMod (p ^ e i₀)) else 0 := by
      intro j _
      by_cases hj : (eqv.symm j).fst = i₀
      · simp only [s, hj, ↓reduceIte]
        have h1 : ∀ x : Idx, x.fst = i₀ →
            (Pi.single x.fst (1 : ZMod (p ^ e x.fst)) : ∀ k : Fin r, ZMod (p ^ e k)) i₀ =
              (1 : ZMod (p ^ e i₀)) := by
          rintro ⟨a, b⟩ hab
          dsimp only at hab
          subst hab
          exact Pi.single_eq_same _ _
        exact h1 (eqv.symm j) hj
      · simp only [s, hj, ↓reduceIte]
        exact Pi.single_eq_of_ne (Ne.symm hj) _
    rw [sum_congr rfl hite, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  have hzero : (#I₀ : ZMod (p ^ e i₀)) = 0 := by
    rw [← hcoord, hsum, Pi.zero_apply]
  rw [ZMod.natCast_eq_zero_iff] at hzero
  have hle_dvd := Nat.le_of_dvd (by omega) hzero
  have hpow_pos : 1 ≤ p ^ e i₀ := Nat.one_le_pow (e i₀) p hp.pos
  omega

/-- Complete exact Davenport constant characterization for every finite abelian `p`-group. -/
theorem isExactDavenportConst_pGroup {p r : ℕ} [Fact p.Prime] (e : Fin r → ℕ) :
    IsExactDavenportConst (∀ i : Fin r, ZMod (p ^ e i)) (1 + ∑ i : Fin r, (p ^ e i - 1)) := by
  refine ⟨Nat.le_add_right 1 _, olson_pGroup_davenport_exists e, ?_⟩
  rw [Nat.add_sub_cancel_left]
  exact olson_pGroup_davenport_sharp e

/-- General `Finset`-indexed version of Olson's rank-2 Davenport theorem (`m ∣ n`). -/
private theorem olson_rankTwo_davenport_finset {m : ℕ} (hm : 1 ≤ m) :
    ∀ {n : ℕ}, 1 ≤ n → m ∣ n → ∀ (α : Type u) (S : Finset α),
      m + n - 1 ≤ #S → ∀ s : α → ZMod m × ZMod n,
        ∃ I ⊆ S, I.Nonempty ∧ ∑ i ∈ I, s i = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n hn hdvd α S hS s
    classical
    by_cases hm1 : m = 1
    · subst hm1
      have : NeZero n := ⟨by omega⟩
      obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (s := S) (n := n) (by omega)
      let e : T ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])
      let P : Fin (n + 1) → ZMod n := fun k =>
        ∑ j ∈ univ.filter (fun j : Fin n => j.val < k.val), (s (e.symm j).val).snd
      have hlt : Fintype.card (ZMod n) < Fintype.card (Fin (n + 1)) := by
        rw [ZMod.card n, Fintype.card_fin]; omega
      obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt P hlt
      have hlt_ord : a.val < b.val ∨ b.val < a.val := by
        have : a.val ≠ b.val := fun h => hab_ne (Fin.ext h)
        omega
      have hex_interval : ∀ u v : Fin (n + 1), u.val < v.val → P u = P v →
          ∃ I ⊆ S, I.Nonempty ∧ ∑ i ∈ I, s i = 0 := by
        intro u v huv hpuv
        let K : Finset (Fin n) := univ.filter fun j : Fin n => u.val ≤ j.val ∧ j.val < v.val
        have hKne : K.Nonempty := ⟨⟨u.val, by have := v.isLt; omega⟩,
          mem_filter.mpr ⟨mem_univ _, show u.val ≤ u.val ∧ u.val < v.val by omega⟩⟩
        have hKsum : ∑ j ∈ K, (s (e.symm j).val).snd = 0 := by
          have hsub : univ.filter (fun j : Fin n => j.val < u.val) ⊆
              univ.filter (fun j : Fin n => j.val < v.val) :=
            fun j hj => mem_filter.mpr ⟨mem_univ j, lt_trans (mem_filter.mp hj).right huv⟩
          have hsdiff : (univ.filter fun j : Fin n => j.val < v.val) \
              (univ.filter fun j : Fin n => j.val < u.val) = K := by
            ext j; simp only [K, mem_sdiff, mem_filter, mem_univ, true_and]; omega
          rw [← hsdiff, sum_sdiff_eq_sub hsub]
          exact sub_eq_zero.mpr hpuv.symm
        refine ⟨K.image fun j => (e.symm j).val, ?_, hKne.image _, ?_⟩
        · intro x hx
          rw [mem_image] at hx; obtain ⟨j, -, rfl⟩ := hx; exact hTsub (e.symm j).property
        · rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero]
          refine ⟨Subsingleton.elim _ _, ?_⟩
          rw [sum_image (fun j₁ _ j₂ _ hj => e.symm.injective (Subtype.ext hj)), hKsum]
      rcases hlt_ord with h | h
      · exact hex_interval a b h hab_eq
      · exact hex_interval b a h hab_eq.symm
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hm1
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨m', rfl⟩ := hpdvd
      obtain ⟨q, hq⟩ := hdvd
      have hm'1 : 1 ≤ m' := by
        rcases m' with _ | m'
        · simp only [mul_zero] at hm; omega
        · omega
      let n' := m' * q
      have hn_eq : n = p * n' := by rw [hq, mul_assoc]
      subst hn_eq
      have hn'1 : 1 ≤ n' := by
        rcases n' with _ | n'
        · simp only [mul_zero] at hn; omega
        · omega
      have hp1 : 1 ≤ p := hp.one_le
      have hp2 : 2 ≤ p := hp.two_le
      have hm'lt : m' < p * m' := lt_mul_of_one_lt_left (by omega) hp.one_lt
      have hdvd' : m' ∣ n' := dvd_mul_right m' q
      let π₁ : ZMod (p * m') →+* ZMod p := ZMod.castHom (dvd_mul_right p m') (ZMod p)
      let π₂ : ZMod (p * n') →+* ZMod p := ZMod.castHom (dvd_mul_right p n') (ZMod p)
      let s_p : α → ZMod p × ZMod p := fun i => (π₁ (s i).fst, π₂ (s i).snd)
      have hsub_pm : (m' + n' - 2) * p = p * m' + p * n' - 2 * p := by
        rw [Nat.sub_mul]
        ring_nf
      have hge2p : 2 * p ≤ p * m' + p * n' := by
        have := Nat.mul_le_mul_right p (by omega : 2 ≤ m' + n')
        linarith
      obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ := extract_disjoint_blocks
        (fun I => I.Nonempty ∧ #I ≤ p ∧ ∑ i ∈ I, s_p i = 0) p
        (fun _ hI => hI.left) (fun _ hI => hI.right.left)
        S (m' + n' - 2) (3 * p - 2)
        (fun R _ hR => by
          obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hR
          let e : T ≃ Fin (3 * p - 2) :=
            Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])
          obtain ⟨J, hJne, hJle, hJsum⟩ :=
            short_zero_sum_zmod_prod hp1 (fun j => s_p (e.symm j).val)
          have hinj : Function.Injective fun j : Fin (3 * p - 2) => (e.symm j).val :=
            fun _ _ hj => e.symm.injective (Subtype.ext hj)
          refine ⟨J.image fun j => (e.symm j).val,
            image_subset_iff.mpr fun j _ => hTsub (e.symm j).property, hJne.image _,
            by rw [card_image_of_injective _ hinj]; exact hJle,
            by rw [sum_image fun _ _ _ _ hj => hinj hj, hJsum]⟩)
        (fun j hj => by
          have := Nat.mul_le_mul_right p (hj : j + 1 ≤ m' + n' - 2)
          have := Nat.succ_mul j p
          omega)
      have hbi_le : #(𝒜.biUnion id) ≤ (m' + n' - 2) * p :=
        card_biUnion_le.trans ((sum_le_sum fun I hI => (h𝒜 I hI).right.right.left).trans_eq
          (by rw [sum_const, smul_eq_mul, h𝒜card]))
      have hrem_card : 2 * p - 1 ≤ #(S \ 𝒜.biUnion id) := by
        have := le_card_sdiff (𝒜.biUnion id) S
        omega
      obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hrem_card
      have hdim_eq : 1 + ∑ _i : Fin 2, (p ^ (1 : ℕ) - 1) = 2 * p - 1 := by
        rw [Fin.sum_univ_two, pow_one]
        omega
      let eT : T ≃ Fin (1 + ∑ _i : Fin 2, (p ^ (1 : ℕ) - 1)) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard, hdim_eq])
      let toP1 : ZMod p →+* ZMod (p ^ (1 : ℕ)) :=
        ZMod.castHom (by rw [pow_one]) (ZMod (p ^ (1 : ℕ)))
      let fromP1 : ZMod (p ^ (1 : ℕ)) →+* ZMod p :=
        ZMod.castHom (by rw [pow_one]) (ZMod p)
      let toVec : (ZMod p × ZMod p) →+ (∀ _i : Fin 2, ZMod (p ^ (1 : ℕ))) :=
        { toFun := fun v i => if i = 0 then toP1 v.fst else toP1 v.snd
          map_zero' := funext fun i => by simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero,
            map_zero, ite_self]
          map_add' := fun v w => funext fun i => by
            simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add]
            split_ifs <;> rfl }
      have hfrom_to : ∀ x : ZMod p, fromP1 (toP1 x) = x := fun x => by
        rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
      have htoVec_inj : ∀ v : ZMod p × ZMod p, toVec v = 0 → v = 0 := fun v hv => by
        have h0 : toP1 v.fst = 0 := by simpa [toVec] using congrFun hv 0
        have h1 : toP1 v.snd = 0 := by simpa [toVec] using congrFun hv 1
        exact Prod.ext (by rw [← hfrom_to v.fst, h0, map_zero, Prod.fst_zero])
          (by rw [← hfrom_to v.snd, h1, map_zero, Prod.snd_zero])
      obtain ⟨Jlast, hJlast_ne, hJlast_sum⟩ :=
        olson_pGroup_davenport_exists (p := p) (r := 2) (fun _ => 1)
          (fun j => toVec (s_p (eT.symm j).val))
      let Ilast : Finset α := Jlast.image fun j => (eT.symm j).val
      have hIlast_sub : Ilast ⊆ S \ 𝒜.biUnion id :=
        image_subset_iff.mpr fun j _ => hTsub (eT.symm j).property
      have hIlast_ne : Ilast.Nonempty := hJlast_ne.image _
      have hIlast_sum : ∑ i ∈ Ilast, s_p i = 0 := htoVec_inj _ (by
        rw [map_sum, sum_image (fun _ _ _ _ hj => eT.symm.injective (Subtype.ext hj)), hJlast_sum])
      have hIlast_disj : ∀ I ∈ 𝒜, _root_.Disjoint Ilast I := fun I hI =>
        sdiff_disjoint.mono hIlast_sub (subset_biUnion_of_mem id hI)
      have hIlast_notmem := notMem_of_disjoint_nonempty hIlast_ne hIlast_disj
      let 𝒜' := insert Ilast 𝒜
      have h𝒜'card : #𝒜' = m' + n' - 1 := by
        rw [card_insert_of_notMem hIlast_notmem, h𝒜card]
        omega
      have h𝒜'disj := pairwise_disjoint_insert h𝒜disj hIlast_disj
      have h𝒜'prop : ∀ I ∈ 𝒜', I ⊆ S ∧ I.Nonempty ∧ ∑ i ∈ I, s_p i = 0 := fun I hI => by
        rcases mem_insert.mp hI with rfl | hI
        · exact ⟨hIlast_sub.trans sdiff_subset, hIlast_ne, hIlast_sum⟩
        · exact ⟨(h𝒜 I hI).left, (h𝒜 I hI).right.left, (h𝒜 I hI).right.right.right⟩
      let q_map : Finset α → ZMod m' × ZMod n' := fun I =>
        ((((∑ i ∈ I, (s i).fst.val) / p : ℕ) : ZMod m'),
         (((∑ i ∈ I, (s i).snd.val) / p : ℕ) : ZMod n'))
      obtain ⟨ℬ, hℬsub, hℬne, hℬsum⟩ := ih m' hm'lt hm'1 hn'1 hdvd' (Finset α) 𝒜'
        (by rw [h𝒜'card]) q_map
      have hℬdisj : (ℬ : Set (Finset α)).Pairwise _root_.Disjoint := h𝒜'disj.mono hℬsub
      refine ⟨ℬ.biUnion id, biUnion_subset.mpr fun I hI => (h𝒜'prop I (hℬsub hI)).left, ?_, ?_⟩
      · obtain ⟨I₀, hI₀⟩ := hℬne
        obtain ⟨x₀, hx₀⟩ := (h𝒜'prop I₀ (hℬsub hI₀)).right.left
        exact ⟨x₀, mem_biUnion.mpr ⟨I₀, hI₀, hx₀⟩⟩
      · exact zmod_prod_sum_biUnion_eq_zero hp1 hm'1 hn'1 ℬ hℬdisj s
          (fun I hI => (h𝒜'prop I (hℬsub hI)).right.right) hℬsum

/-- **Olson's Rank-`2` Davenport Upper Bound (1969):** whenever `1 ≤ m`, `1 ≤ n`, and `m ∣ n`,
every sequence of length `m + n - 1` in `ZMod m × ZMod n` contains a nonempty zero-sum subsequence
(paired with `olson_rankTwo_davenport_sharp` in `isExactDavenportConst_zmod_prod`). -/
theorem olson_rankTwo_davenport_exists {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hdvd : m ∣ n)
    (s : Fin (m + n - 1) → ZMod m × ZMod n) :
    ∃ I : Finset (Fin (m + n - 1)), I.Nonempty ∧ ∑ i ∈ I, s i = 0 := by
  obtain ⟨I, -, hI⟩ := olson_rankTwo_davenport_finset hm hn hdvd (Fin (m + n - 1))
    (univ : Finset (Fin (m + n - 1))) (by simp only [card_univ, Fintype.card_fin, le_refl]) s
  exact ⟨I, hI⟩

/-- Unit-exact `(m + n - 2)` zero-sum-free witness in `ZMod m × ZMod n`: `(1, 0)^{m-1}` and
`(0, 1)^{n-1}`. -/
theorem olson_rankTwo_davenport_sharp {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ s : Fin (m + n - 2) → ZMod m × ZMod n,
      ∀ I : Finset (Fin (m + n - 2)), I.Nonempty → ∑ i ∈ I, s i ≠ 0 := by
  let s : Fin (m + n - 2) → ZMod m × ZMod n := fun i =>
    if i.val < m - 1 then (1, 0) else (0, 1)
  refine ⟨s, fun I hIne hsum => ?_⟩
  let I₁ := I.filter fun i => i.val < m - 1
  let I₂ := I.filter fun i => ¬ i.val < m - 1
  have hc₁ : #I₁ ≤ m - 1 :=
    (card_le_card (filter_subset_filter _ (subset_univ I))).trans_eq (card_fin_filter_lt (by omega))
  have hc₂ : #I₂ ≤ n - 1 := by
    have hsub : I₂ ⊆ univ.filter fun i : Fin (m + n - 2) => ¬ i.val < m - 1 :=
      filter_subset_filter _ (subset_univ I)
    exact (card_le_card hsub).trans (by rw [card_fin_filter_ge (by omega)]; omega)
  have hpart : #I₁ + #I₂ = #I :=
    card_filter_add_card_filter_not (s := I) (fun i => i.val < m - 1)
  have hIpos : 1 ≤ #I := card_pos.mpr hIne
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero] at hsum
  have hfst : ∑ i ∈ I, (s i).fst = (#I₁ : ZMod m) := by
    have hite : ∑ i ∈ I, (s i).fst =
        ∑ i ∈ I, if i.val < m - 1 then (1 : ZMod m) else 0 := by
      refine sum_congr rfl fun i _ => ?_; simp only [s]; split_ifs <;> rfl
    rw [hite, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  have hsnd : ∑ i ∈ I, (s i).snd = (#I₂ : ZMod n) := by
    have hite : ∑ i ∈ I, (s i).snd =
        ∑ i ∈ I, if ¬ i.val < m - 1 then (1 : ZMod n) else 0 := by
      refine sum_congr rfl fun i _ => ?_; simp only [s]; split_ifs <;> rfl
    rw [hite, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  rw [hfst, ZMod.natCast_eq_zero_iff] at hsum
  rw [hsnd, ZMod.natCast_eq_zero_iff] at hsum
  have h1zero : #I₁ = 0 := by
    by_contra hne
    have := Nat.le_of_dvd (by omega) hsum.left
    omega
  have h2zero : #I₂ = 0 := by
    by_contra hne
    have := Nat.le_of_dvd (by omega) hsum.right
    omega
  omega

/-- Complete exact Davenport constant characterization for every rank-`2` finite abelian group
`ZMod m × ZMod n` with `1 ≤ m`, `1 ≤ n`, and `m ∣ n`. -/
theorem isExactDavenportConst_zmod_prod {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hdvd : m ∣ n) :
    IsExactDavenportConst (ZMod m × ZMod n) (m + n - 1) := by
  refine ⟨by omega, olson_rankTwo_davenport_exists hm hn hdvd, ?_⟩
  have heq : m + n - 1 - 1 = m + n - 2 := by omega
  rw [heq]
  exact olson_rankTwo_davenport_sharp hm hn

end Cslib.Combinatorics.Additive
