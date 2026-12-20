/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.PerfectHashFamily.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Foundations.Analysis.SpecialFunctions.DescFactorialExp
import CslibFrontier.Foundations.Analysis.SpecialFunctions.StirlingUpper
import CslibFrontier.Foundations.Combinatorics.PerfectHashFamily.GraphCovering
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fredman–Komlós lower bounds for perfect hash families

This module proves the **Fredman–Komlós (1984)** unconditional lower bounds on the size and
description length of `(n, b, k)` perfect hash families (`Cslib.IsPerfectHashFamily`)
[FredmanKomlos1984] [Korner1986] [Radhakrishnan2003] [Jukna2011]:

1. **Volumetric lower bound (`volumetric_lower_bound_isPerfectHashFamily`,
   `descFactorial_div_pow_le_of_isPerfectHashFamily`):**
   Combining the union bound over `k`-subsets with `card_powersetCard_injOn_le_choose_mul_div_pow`
   gives `C(n, k) ≤ |P| · C(b, k) · (n / b) ^ k` (`b > 0`) and
   `(n)_k / n ^ k ≤ |P| · ((b)_k / b ^ k)` (`n > 0`, `b > 0`) for every `k`-perfect hash family
   `P` of maps `α → β` (`n = |α|`, `b = |β|`).
2. **Fredman–Komlós main theorem (`fredman_komlos_perfectHashFamily_lower_bound`,
   `fredman_komlos_descFactorial_lower_bound`):**
   For every `2 ≤ k ≤ b` and `k - 1 ≤ n`, fixing any `(k - 2)`-element subset `A ⊆ α` turns a
   `k`-perfect hash family `P` into a covering of the complete graph on `α \ A` by complete
   `(b - k + 2)`-partite graphs. Applying
   `card_mul_logb_card_le_sum_inter_mul_logb_of_card_image_le` for every `A`, averaging via
   `sum_powersetCard_extension_injOn` and `choose_pred_mul_sub_eq_mul_choose`, and bounding each
   family member by `card_powersetCard_injOn_le_choose_mul_div_pow` yields
   `C(n, k - 1) · log₂ (n - (k - 2)) ≤ |P| · C(b, k - 1) · (n / b) ^ (k - 1) · log₂ (b - (k - 2))`,
   equivalently
   `((n)_{k - 1} / n ^ (k - 1)) · (b ^ (k - 1) / (b)_{k - 1}) ·`
   `(log₂ (n - k + 2) / log₂ (b - k + 2)) ≤ |P|`.
3. **Sharp specializations and description-size lower bound:**
   * `fredman_komlos_separating_lower_bound`: for `k = 2` (separating systems),
     `log₂ n / log₂ b ≤ |P|`.
   * `fredman_komlos_triple_lower_bound`: for `k = 3` and `b = 3`,
     `(3 / 2) · ((n - 1) / n) · log₂ (n - 1) ≤ |P|`.
   * `fredman_komlos_minimal_perfectHashFamily`: for minimal perfect hashing (`b = k`),
     `((n)_{k - 1} / n ^ (k - 1)) · (k ^ (k - 1) / k!) · log₂ (n - k + 2) ≤ |P|`.
   * `fredman_komlos_minimal_exp_lower_bound`: for `2 ≤ k`, `2 k² ≤ n`, and `b = k`,
     `exp (k - 1) / (2 k²) · log₂ (n - k + 2) ≤ |P|`, giving the `Ω((e ^ k / k²) · log n)`
     exponential-in-`k` and logarithmic-in-`n` family-size lower bound.
   * `fredman_komlos_minimal_description_bits`: taking `log₂`, every minimal `k`-perfect hash
     family requires at least `(k - 1) · log₂ e - log₂ (2 k²) + log₂ log₂ (n - k + 2)` bits to
     specify a member (`Ω(k + log log n)` bits).
   * `fredman_komlos_perfectHashFamily_concrete`: direct instantiation on `Cslib.perfectHashFamily`.

## Main results

* `Cslib.volumetric_lower_bound_isPerfectHashFamily`,
  `Cslib.descFactorial_div_pow_le_of_isPerfectHashFamily`: volumetric lower bounds for all
  `k`-perfect hash families.
* `Cslib.fredman_komlos_perfectHashFamily_lower_bound`,
  `Cslib.fredman_komlos_descFactorial_lower_bound`: the Fredman–Komlós lower bound for all
  `2 ≤ k ≤ b`.
* `Cslib.fredman_komlos_separating_lower_bound`, `Cslib.fredman_komlos_triple_lower_bound`:
  `k = 2` and `k = 3` specializations.
* `Cslib.fredman_komlos_minimal_perfectHashFamily`,
  `Cslib.fredman_komlos_minimal_exp_lower_bound`,
  `Cslib.fredman_komlos_minimal_description_bits`: minimal perfect hashing (`b = k`) family-size
  and description-length lower bounds.
* `Cslib.fredman_komlos_perfectHashFamily_concrete`: instantiation on `Cslib.perfectHashFamily`.

## References

* [M. L. Fredman, J. Komlós, *On the Size of Separating Systems and Families of Perfect Hash
  Functions*][FredmanKomlos1984]
* [S. Jukna, *Extremal Combinatorics: With Applications in Computer Science*][Jukna2011]
* [J. Körner, *Fredman–Komlós Bounds and Information Theory*][Korner1986]
* [J. Radhakrishnan, *Entropy and Counting*][Radhakrishnan2003]
-/

public section

namespace Cslib

open scoped BigOperators

/-! ### Section 1: Elementary volumetric lower bound -/

section Volumetric

/-- **Volumetric lower bound for perfect hash families**: every `k`-perfect hash family `P` of maps
`α → β` (`0 < |β|`) satisfies `C(|α|, k) ≤ |P| · C(|β|, k) · (|α| / |β|) ^ k`. -/
theorem volumetric_lower_bound_isPerfectHashFamily
    {α β : Type*} [Fintype α] [Fintype β] (hβ : 0 < Fintype.card β)
    {P : Finset (α → β)} {k : ℕ} (hP : IsPerfectHashFamily P k) :
    ((Fintype.card α).choose k : ℝ) ≤
      (P.card : ℝ) *
        (((Fintype.card β).choose k : ℝ) *
          ((Fintype.card α : ℝ) / (Fintype.card β : ℝ)) ^ k) := by
  classical
  have hsub : Finset.univ.powersetCard k ⊆
      P.biUnion fun h =>
        (Finset.univ.powersetCard k).filter fun B : Finset α => Set.InjOn h (B : Set α) := by
    intro S hS
    have hcard : S.card = k := (Finset.mem_powersetCard.1 hS).2
    obtain ⟨h, hhP, hinj⟩ := hP S hcard
    exact Finset.mem_biUnion.2 ⟨h, hhP, Finset.mem_filter.2 ⟨hS, hinj⟩⟩
  have hcard_le : (Fintype.card α).choose k ≤
      ∑ h ∈ P,
        ((Finset.univ.powersetCard k).filter fun B : Finset α => Set.InjOn h (B : Set α)).card := by
    calc (Fintype.card α).choose k
        = (Finset.univ.powersetCard k : Finset (Finset α)).card := by
            rw [Finset.card_powersetCard, Finset.card_univ]
      _ ≤ (P.biUnion fun h =>
            (Finset.univ.powersetCard k).filter fun B : Finset α =>
              Set.InjOn h (B : Set α)).card := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_biUnion_le
  have hcardR : ((Fintype.card α).choose k : ℝ) ≤
      ∑ h ∈ P,
        (((Finset.univ.powersetCard k).filter
          fun B : Finset α => Set.InjOn h (B : Set α)).card : ℝ) := by
    exact_mod_cast hcard_le
  calc ((Fintype.card α).choose k : ℝ)
      ≤ ∑ h ∈ P, (((Finset.univ.powersetCard k).filter
          fun B : Finset α => Set.InjOn h (B : Set α)).card : ℝ) := hcardR
    _ ≤ ∑ _h ∈ P, (((Fintype.card β).choose k : ℝ) *
          ((Fintype.card α : ℝ) / (Fintype.card β : ℝ)) ^ k) :=
        Finset.sum_le_sum fun h _ => card_powersetCard_injOn_le_choose_mul_div_pow hβ h k
    _ = (P.card : ℝ) * (((Fintype.card β).choose k : ℝ) *
          ((Fintype.card α : ℝ) / (Fintype.card β : ℝ)) ^ k) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Falling-factorial ratio form of the volumetric lower bound:
`(|α|)_k / |α| ^ k ≤ |P| · ((|β|)_k / |β| ^ k)` for nonempty `α` and `0 < |β|`. -/
theorem descFactorial_div_pow_le_of_isPerfectHashFamily
    {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] (hβ : 0 < Fintype.card β)
    {P : Finset (α → β)} {k : ℕ} (hP : IsPerfectHashFamily P k) :
    ((Fintype.card α).descFactorial k : ℝ) / (Fintype.card α : ℝ) ^ k ≤
      (P.card : ℝ) *
        (((Fintype.card β).descFactorial k : ℝ) / (Fintype.card β : ℝ) ^ k) := by
  have hvol := volumetric_lower_bound_isPerfectHashFamily hβ hP
  have hα_pos : (0 : ℝ) < (Fintype.card α : ℝ) ^ k :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) k
  have hβ_pos : (0 : ℝ) < (Fintype.card β : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hβ) k
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul]
  rw [div_pow] at hvol
  have hmul := mul_le_mul_of_nonneg_left hvol hfac_pos.le
  have hdiv := div_le_div_of_nonneg_right hmul hα_pos.le
  refine hdiv.trans_eq ?_
  field_simp [hα_pos.ne', hβ_pos.ne']

end Volumetric

/-! ### Section 2: Fredman–Komlós main lower bound -/

section FredmanKomlos

/-- For a `(k - 2)`-subset `A ⊆ α`, the elements outside `A` that extend `A` injectively under `h`
avoid `h(A)`, so their image under `h` has cardinality at most `|β| - (k - 2)`. -/
private lemma card_image_extension_le
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {k : ℕ} (h : α → β) {A : Finset α} (hAcard : A.card = k - 2)
    [DecidablePred fun x : α => Set.InjOn h ((insert x A : Finset α) : Set α)] :
    (((Finset.univ \ A).filter
        fun x : α => Set.InjOn h ((insert x A : Finset α) : Set α)).image h).card ≤
      Fintype.card β - (k - 2) := by
  set S : Finset α :=
    (Finset.univ \ A).filter fun x : α => Set.InjOn h ((insert x A : Finset α) : Set α)
  rcases S.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · simp [hemp]
  have hx₀_inj : Set.InjOn h ((insert x₀ A : Finset α) : Set α) := (Finset.mem_filter.1 hx₀).2
  have hA_inj : Set.InjOn h (A : Set α) :=
    hx₀_inj.mono fun a ha => Finset.mem_coe.2 (Finset.mem_insert_of_mem ha)
  have hsub_compl : S.image h ⊆ Finset.univ \ A.image h := by
    intro y hy
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 hy
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hmem => ?_⟩
    obtain ⟨a, haA, hax⟩ := Finset.mem_image.1 hmem
    have hxnotA : x ∉ A := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hxS).1).2
    have hxinj : Set.InjOn h ((insert x A : Finset α) : Set α) := (Finset.mem_filter.1 hxS).2
    have hxa : a = x := hxinj (Finset.mem_coe.2 (Finset.mem_insert_of_mem haA))
      (Finset.mem_coe.2 (Finset.mem_insert_self x A)) hax
    exact hxnotA (hxa ▸ haA)
  calc (S.image h).card
      ≤ (Finset.univ \ A.image h).card := Finset.card_le_card hsub_compl
    _ = Fintype.card β - (A.image h).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    _ = Fintype.card β - (k - 2) := by
        rw [Finset.card_image_of_injOn hA_inj, hAcard]

/-- Given a `k`-perfect hash family `P` and a `(k - 2)`-subset `A ⊆ α`, every distinct pair
`u, v ∈ α \ A` is separated by some `h ∈ P` that extends `A` injectively by both `u` and `v`. -/
private lemma exists_separating_extension_of_isPerfectHashFamily
    {α β : Type*} [Fintype α] [DecidableEq α]
    {P : Finset (α → β)} {k : ℕ} (hk : 2 ≤ k) (hP : IsPerfectHashFamily P k)
    {A : Finset α} (hAcard : A.card = k - 2)
    {u v : α} (hu : u ∈ Finset.univ \ A) (hv : v ∈ Finset.univ \ A) (huv : u ≠ v) :
    ∃ h : ↥P,
      Set.InjOn h.val ((insert u A : Finset α) : Set α) ∧
      Set.InjOn h.val ((insert v A : Finset α) : Set α) ∧
      h.val u ≠ h.val v := by
  have hcard_uv : (insert u (insert v A)).card = k := by finset_card
  obtain ⟨h, hhP, hinj⟩ := hP (insert u (insert v A)) hcard_uv
  refine ⟨⟨h, hhP⟩, hinj.mono fun a ha => ?_, hinj.mono fun a ha => ?_,
    fun heq => huv (hinj (Finset.mem_coe.2 (Finset.mem_insert_self u _))
      (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))) heq)⟩
  · rcases Finset.mem_insert.1 (Finset.mem_coe.1 ha) with rfl | haA
    · exact Finset.mem_coe.2 (Finset.mem_insert_self _ _)
    · exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haA))
  · exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 ha))

/-- Per-prefix multipartite entropy bound for a fixed `(k - 2)`-subset `A ⊆ α`. -/
private lemma fredman_komlos_per_prefix
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {P : Finset (α → β)} {k : ℕ}
    (hk : 2 ≤ k) (hkb : k ≤ Fintype.card β) (hP : IsPerfectHashFamily P k)
    {A : Finset α} (hAcard : A.card = k - 2)
    [∀ h : α → β, DecidablePred fun x : α => Set.InjOn h ((insert x A : Finset α) : Set α)] :
    ((Fintype.card α - (k - 2) : ℕ) : ℝ) *
        Real.logb 2 ((Fintype.card α - (k - 2) : ℕ) : ℝ) ≤
      (∑ h ∈ P,
        (((Finset.univ \ A).filter
          fun x : α => Set.InjOn h ((insert x A : Finset α) : Set α)).card : ℝ)) *
        Real.logb 2 ((Fintype.card β - (k - 2) : ℕ) : ℝ) := by
  classical
  set r : ℕ := Fintype.card β - (k - 2)
  have hr1 : 1 ≤ r := by omega
  let W : Finset α := Finset.univ \ A
  have hWcard : W.card = Fintype.card α - (k - 2) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hAcard]
  let S : ↥P → Finset α := fun h =>
    W.filter fun x : α => Set.InjOn h.val ((insert x A : Finset α) : Set α)
  have hWS : ∀ h : ↥P, W ∩ S h = S h := fun h =>
    Finset.inter_eq_right.2 (Finset.filter_subset _ _)
  have hcard_img : ∀ h : ↥P, ((W ∩ S h).image h.val).card ≤ r := fun h => by
    rw [hWS h]
    exact card_image_extension_le h.val hAcard
  have hcov : ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
      ∃ h : ↥P, u ∈ S h ∧ v ∈ S h ∧ h.val u ≠ h.val v := fun u hu v hv huv => by
    obtain ⟨h, hu_inj, hv_inj, hne⟩ :=
      exists_separating_extension_of_isPerfectHashFamily hk hP hAcard hu hv huv
    exact ⟨h, Finset.mem_filter.2 ⟨hu, hu_inj⟩, Finset.mem_filter.2 ⟨hv, hv_inj⟩, hne⟩
  have hent := card_mul_logb_card_le_sum_inter_mul_logb_of_card_image_le
    W (fun _ : ↥P => r) (fun _ => hr1) S (fun h => h.val) hcard_img hcov
  rw [hWcard] at hent
  refine hent.trans_eq ?_
  simp_rw [hWS, ← Finset.sum_mul]
  congr 1
  exact Finset.sum_attach P fun h =>
    (((Finset.univ \ A).filter
      fun x : α => Set.InjOn h ((insert x A : Finset α) : Set α)).card : ℝ)

/-- **Fredman–Komlós lower bound for perfect hash families** [FredmanKomlos1984] [Korner1986]
[Radhakrishnan2003]: for any finite domain `α` of size `n ≥ k - 1`, finite codomain `β` of size
`b ≥ k`, and `2 ≤ k`, every `k`-perfect hash family `P : Finset (α → β)` satisfies
`C(n, k - 1) · log₂ (n - (k - 2)) ≤ |P| · C(b, k - 1) · (n / b) ^ (k - 1) · log₂ (b - (k - 2))`.
-/
theorem fredman_komlos_perfectHashFamily_lower_bound
    {α β : Type*} [Fintype α] [Fintype β]
    {P : Finset (α → β)} {k : ℕ}
    (hk : 2 ≤ k) (hα : k - 1 ≤ Fintype.card α) (hkb : k ≤ Fintype.card β)
    (hP : IsPerfectHashFamily P k) :
    ((Fintype.card α).choose (k - 1) : ℝ) *
        Real.logb 2 ((Fintype.card α : ℝ) - ((k - 2 : ℕ) : ℝ)) ≤
      (P.card : ℝ) *
        (((Fintype.card β).choose (k - 1) : ℝ) *
          ((Fintype.card α : ℝ) / (Fintype.card β : ℝ)) ^ (k - 1)) *
        Real.logb 2 ((Fintype.card β - (k - 2) : ℕ) : ℝ) := by
  classical
  set r : ℕ := Fintype.card β - (k - 2)
  have hr1 : 1 ≤ r := by omega
  have hβ_pos : 0 < Fintype.card β := by omega
  have hlogr_nn : 0 ≤ Real.logb 2 (r : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hr1)
  have hsum := Finset.sum_le_sum fun A (hA : A ∈ (Finset.univ : Finset α).powersetCard (k - 2)) =>
    fredman_komlos_per_prefix hk hkb hP (Finset.mem_powersetCard.1 hA).2
  have hLHS : ∑ _A ∈ (Finset.univ : Finset α).powersetCard (k - 2),
      ((Fintype.card α - (k - 2) : ℕ) : ℝ) *
        Real.logb 2 ((Fintype.card α - (k - 2) : ℕ) : ℝ) =
      ((k - 1 : ℕ) : ℝ) * ((Fintype.card α).choose (k - 1) : ℝ) *
        Real.logb 2 ((Fintype.card α : ℝ) - ((k - 2 : ℕ) : ℝ)) := by
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    have hbin := choose_pred_mul_sub_eq_mul_choose (Fintype.card α) (t := k - 1) (by omega)
    have hsub_eq : k - 1 - 1 = k - 2 := by omega
    rw [hsub_eq] at hbin
    have hbinR : ((Fintype.card α).choose (k - 2) : ℝ) * ((Fintype.card α - (k - 2) : ℕ) : ℝ) =
        ((k - 1 : ℕ) : ℝ) * ((Fintype.card α).choose (k - 1) : ℝ) := by exact_mod_cast hbin
    rw [hbinR, Nat.cast_sub (by omega : k - 2 ≤ Fintype.card α)]
  have hRHS_eq : ∑ A ∈ (Finset.univ : Finset α).powersetCard (k - 2),
      (∑ h ∈ P,
        (((Finset.univ \ A).filter
          fun x : α => Set.InjOn h ((insert x A : Finset α) : Set α)).card : ℝ)) *
        Real.logb 2 (r : ℝ) =
      ((k - 1 : ℕ) : ℝ) *
        (∑ h ∈ P,
          (((Finset.univ.powersetCard (k - 1)).filter
            fun B : Finset α => Set.InjOn h (B : Set α)).card : ℝ)) *
        Real.logb 2 (r : ℝ) := by
    rw [← Finset.sum_mul, Finset.sum_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hdc := sum_powersetCard_extension_injOn h (t := k - 1) (by omega)
    have hsub_eq : k - 1 - 1 = k - 2 := by omega
    rw [hsub_eq] at hdc
    exact_mod_cast hdc
  have hRHS_le : ∑ h ∈ P,
      (((Finset.univ.powersetCard (k - 1)).filter
        fun B : Finset α => Set.InjOn h (B : Set α)).card : ℝ) ≤
      (P.card : ℝ) *
        (((Fintype.card β).choose (k - 1) : ℝ) *
          ((Fintype.card α : ℝ) / (Fintype.card β : ℝ)) ^ (k - 1)) := by
    calc ∑ h ∈ P, (((Finset.univ.powersetCard (k - 1)).filter
            fun B : Finset α => Set.InjOn h (B : Set α)).card : ℝ)
        ≤ ∑ _h ∈ P, (((Fintype.card β).choose (k - 1) : ℝ) *
            ((Fintype.card α : ℝ) / (Fintype.card β : ℝ)) ^ (k - 1)) :=
          Finset.sum_le_sum fun h _ =>
            card_powersetCard_injOn_le_choose_mul_div_pow hβ_pos h (k - 1)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hLHS, hRHS_eq] at hsum
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hRHS_le hk1_pos.le) hlogr_nn
  exact le_of_mul_le_mul_left (by linarith : ((k - 1 : ℕ) : ℝ) * _ ≤ ((k - 1 : ℕ) : ℝ) * _) hk1_pos

/-- Falling-factorial ratio form of the Fredman–Komlós lower bound [FredmanKomlos1984] for
`2 ≤ k`, `k - 1 ≤ |α|`, and `k ≤ |β|`:
`((n)_{k - 1} / n ^ (k - 1)) · (b ^ (k - 1) / (b)_{k - 1}) ·`
`(log₂ (n - k + 2) / log₂ (b - k + 2)) ≤ |P|`. -/
theorem fredman_komlos_descFactorial_lower_bound
    {α β : Type*} [Fintype α] [Fintype β]
    {P : Finset (α → β)} {k : ℕ}
    (hk : 2 ≤ k) (hα : k - 1 ≤ Fintype.card α) (hkb : k ≤ Fintype.card β)
    (hP : IsPerfectHashFamily P k) :
    (((Fintype.card α).descFactorial (k - 1) : ℝ) / (Fintype.card α : ℝ) ^ (k - 1)) *
        ((Fintype.card β : ℝ) ^ (k - 1) / ((Fintype.card β).descFactorial (k - 1) : ℝ)) *
        (Real.logb 2 ((Fintype.card α - (k - 2) : ℕ) : ℝ) /
          Real.logb 2 ((Fintype.card β - (k - 2) : ℕ) : ℝ)) ≤
      (P.card : ℝ) := by
  have hmain := fredman_komlos_perfectHashFamily_lower_bound hk hα hkb hP
  rw [← Nat.cast_sub (by omega : k - 2 ≤ Fintype.card α)] at hmain
  have hα_pos : (0 : ℝ) < (Fintype.card α : ℝ) ^ (k - 1) :=
    pow_pos (Nat.cast_pos.mpr (by omega)) (k - 1)
  have hβ_pos : (0 : ℝ) < (Fintype.card β : ℝ) ^ (k - 1) :=
    pow_pos (Nat.cast_pos.mpr (by omega)) (k - 1)
  have hlogβ_pos : (0 : ℝ) < Real.logb 2 ((Fintype.card β - (k - 2) : ℕ) : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < Fintype.card β - (k - 2)))
  have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (k - 1))
  have hchooseβ_pos : (0 : ℝ) < ((Fintype.card β).choose (k - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul]
  rw [div_pow] at hmain
  have hden_pos : (0 : ℝ) < ((Fintype.card β).choose (k - 1) : ℝ) *
      ((Fintype.card α : ℝ) ^ (k - 1) / (Fintype.card β : ℝ) ^ (k - 1)) *
      Real.logb 2 ((Fintype.card β - (k - 2) : ℕ) : ℝ) := by
    positivity
  have hle : ((Fintype.card α).choose (k - 1) : ℝ) *
      Real.logb 2 ((Fintype.card α - (k - 2) : ℕ) : ℝ) /
      (((Fintype.card β).choose (k - 1) : ℝ) *
        ((Fintype.card α : ℝ) ^ (k - 1) / (Fintype.card β : ℝ) ^ (k - 1)) *
        Real.logb 2 ((Fintype.card β - (k - 2) : ℕ) : ℝ)) ≤ (P.card : ℝ) := by
    rw [div_le_iff₀ hden_pos]
    linarith
  refine le_trans (le_of_eq ?_) hle
  field_simp [hα_pos.ne', hβ_pos.ne', hlogβ_pos.ne', hfac_pos.ne', hchooseβ_pos.ne']

end FredmanKomlos

/-! ### Section 3: Specializations, minimal perfect hashing, and description-length lower bound -/

section Specializations

/-- **Separating-system (`k = 2`) specialization** [FredmanKomlos1984]: every `2`-perfect hash
family `P : Finset (α → β)` on a nonempty domain `α` with `2 ≤ |β|` satisfies
`log₂ |α| / log₂ |β| ≤ |P|`. -/
theorem fredman_komlos_separating_lower_bound
    {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    {P : Finset (α → β)}
    (hβ : 2 ≤ Fintype.card β)
    (hP : IsPerfectHashFamily P 2) :
    Real.logb 2 (Fintype.card α : ℝ) / Real.logb 2 (Fintype.card β : ℝ) ≤ (P.card : ℝ) := by
  have h := fredman_komlos_descFactorial_lower_bound (k := 2) (by decide)
    (Nat.succ_le_of_lt Fintype.card_pos) hβ hP
  have hα_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hβ_ne : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simpa only [Nat.reduceSub, Nat.sub_zero, Nat.descFactorial_one, pow_one,
    div_self hα_ne, div_self hβ_ne, one_mul] using h

/-- **Triple (`k = 3`, `b = 3`) specialization** [FredmanKomlos1984]: every minimal `3`-perfect
hash family `P : Finset (α → β)` on a domain of size `2 ≤ |α|` (`|β| = 3`) satisfies
`(3 / 2) · ((|α| - 1) / |α|) · log₂ (|α| - 1) ≤ |P|`. -/
theorem fredman_komlos_triple_lower_bound
    {α β : Type*} [Fintype α] [Fintype β]
    {P : Finset (α → β)}
    (hα : 2 ≤ Fintype.card α)
    (hβ : Fintype.card β = 3)
    (hP : IsPerfectHashFamily P 3) :
    (3 / 2 : ℝ) * (((Fintype.card α - 1 : ℕ) : ℝ) / (Fintype.card α : ℝ)) *
        Real.logb 2 ((Fintype.card α - 1 : ℕ) : ℝ) ≤
      (P.card : ℝ) := by
  have h := fredman_komlos_descFactorial_lower_bound (k := 3) (by decide) (by omega) (by omega) hP
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have hα_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hβ] at h
  norm_num [Nat.descFactorial_succ, Nat.descFactorial_one, hlog2] at h
  refine le_trans (le_of_eq ?_) h
  field_simp [hα_ne]

/-- **Minimal perfect hashing (`|β| = k`) exact Fredman–Komlós bound** [FredmanKomlos1984]:
for every `2 ≤ k`, `k - 1 ≤ |α|`, and `|β| = k`, every `k`-perfect hash family
`P : Finset (α → β)` satisfies
`((|α|)_{k - 1} / |α| ^ (k - 1)) · (k ^ (k - 1) / k!) · log₂ (|α| - (k - 2)) ≤ |P|`. -/
theorem fredman_komlos_minimal_perfectHashFamily
    {α β : Type*} [Fintype α] [Fintype β]
    {P : Finset (α → β)} {k : ℕ}
    (hk : 2 ≤ k) (hα : k - 1 ≤ Fintype.card α) (hβ : Fintype.card β = k)
    (hP : IsPerfectHashFamily P k) :
    (((Fintype.card α).descFactorial (k - 1) : ℝ) / (Fintype.card α : ℝ) ^ (k - 1)) *
        ((k : ℝ) ^ (k - 1) / (k.factorial : ℝ)) *
        Real.logb 2 ((Fintype.card α - (k - 2) : ℕ) : ℝ) ≤
      (P.card : ℝ) := by
  have h := fredman_komlos_descFactorial_lower_bound hk hα (by omega) hP
  have hsub2 : Fintype.card β - (k - 2) = 2 := by omega
  have hlog2 : Real.logb 2 ((Fintype.card β - (k - 2) : ℕ) : ℝ) = 1 := by
    rw [hsub2, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  have hdesc_k : (Fintype.card β).descFactorial (k - 1) = k.factorial := by
    rw [hβ, Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm (by omega : 1 ≤ k),
      Nat.choose_one_right, mul_comm, Nat.mul_factorial_pred (by omega)]
  rw [hlog2, div_one, hdesc_k, hβ] at h
  exact h

/-- Stirling upper bound `k! ≤ e · k · (k / e) ^ k` for all `1 ≤ k`, from
`Cslib.ForMathlib.Stirling.factorial_le_stirling`. -/
private theorem factorial_le_exp_mul_pow {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  have hsqrt_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg k)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    nlinarith
  exact (Cslib.ForMathlib.Stirling.factorial_le_stirling hk).trans (by gcongr)

/-- Consequent exponential lower bound `exp (k - 1) / k² ≤ k ^ (k - 1) / k!` for `1 ≤ k`. -/
private theorem exp_sub_one_div_sq_le_pow_div_factorial {k : ℕ} (hk : 1 ≤ k) :
    Real.exp ((k : ℝ) - 1) / (k : ℝ) ^ 2 ≤ (k : ℝ) ^ (k - 1) / (k.factorial : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  real_log [factorial_le_exp_mul_pow hk, hsub]

/-- When `2 * k ^ 2 ≤ n` and `2 ≤ k`, the falling-factorial ratio `(n)_{k - 1} / n ^ (k - 1)` is
at least `1 / 2`. -/
private theorem half_le_descFactorial_div_pow {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ^ 2 ≤ n) :
    (1 / 2 : ℝ) ≤ (n.descFactorial (k - 1) : ℝ) / (n : ℝ) ^ (k - 1) := by
  have hn_pos : 0 < n := by nlinarith
  have h2k : 2 * (k - 1) ≤ n + 2 := by
    have : 2 * k ≤ n := by nlinarith
    omega
  have hexp := Nat.exp_le_descFactorial_div_pow (n := n) (k := k - 1) hn_pos h2k
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hfrac : (((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) - 1)) / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn_pos) (by norm_num)]
    cast_nlinarith [Nat.sub_le k 1, hn]
  exact (hhalf.trans (Real.exp_le_exp.mpr (neg_le_neg hfrac))).trans hexp

/-- **Exponential-in-`k` and logarithmic-in-`n` minimal perfect hashing lower bound**
[FredmanKomlos1984]: when `2 ≤ k`, `2 k² ≤ |α|`, and `|β| = k`, every `k`-perfect hash family
`P : Finset (α → β)` satisfies
`exp (k - 1) / (2 k²) · log₂ (|α| - (k - 2)) ≤ |P|`. -/
theorem fredman_komlos_minimal_exp_lower_bound
    {α β : Type*} [Fintype α] [Fintype β]
    {P : Finset (α → β)} {k : ℕ}
    (hk : 2 ≤ k) (hβ : Fintype.card β = k) (hn : 2 * k ^ 2 ≤ Fintype.card α)
    (hP : IsPerfectHashFamily P k) :
    Real.exp ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) *
        Real.logb 2 ((Fintype.card α - (k - 2) : ℕ) : ℝ) ≤
      (P.card : ℝ) := by
  have h2k : 2 * k ≤ Fintype.card α := by nlinarith
  have hmin := fredman_komlos_minimal_perfectHashFamily hk (by omega) hβ hP
  have hhalf := half_le_descFactorial_div_pow hk hn
  have hexp := exp_sub_one_div_sq_le_pow_div_factorial (by omega : 1 ≤ k)
  have hlog_nn : 0 ≤ Real.logb 2 ((Fintype.card α - (k - 2) : ℕ) : ℝ) := by
    refine Real.logb_nonneg (by norm_num) ?_
    exact_mod_cast (by omega : 1 ≤ Fintype.card α - (k - 2))
  have hprod : Real.exp ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) ≤
      (((Fintype.card α).descFactorial (k - 1) : ℝ) / (Fintype.card α : ℝ) ^ (k - 1)) *
        ((k : ℝ) ^ (k - 1) / (k.factorial : ℝ)) := by
    have hmul := mul_le_mul hhalf hexp (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) hmul
    ring
  exact (mul_le_mul_of_nonneg_right hprod hlog_nn).trans hmin

/-- **Fredman–Komlós description-size lower bound** [FredmanKomlos1984]: specifying a member of
any minimal `k`-perfect hash family `P : Finset (α → β)` (`2 ≤ k`, `2 k² ≤ |α|`, `|β| = k`)
requires at least `(k - 1) · log₂ e - log₂ (2 k²) + log₂ log₂ (|α| - (k - 2))` bits
(`Ω(k + log log n)` bits). -/
theorem fredman_komlos_minimal_description_bits
    {α β : Type*} [Fintype α] [Fintype β]
    {P : Finset (α → β)} {k : ℕ}
    (hk : 2 ≤ k) (hβ : Fintype.card β = k) (hn : 2 * k ^ 2 ≤ Fintype.card α)
    (hP : IsPerfectHashFamily P k) :
    ((k : ℝ) - 1) * Real.logb 2 (Real.exp 1) - Real.logb 2 (2 * (k : ℝ) ^ 2) +
        Real.logb 2 (Real.logb 2 ((Fintype.card α - (k - 2) : ℕ) : ℝ)) ≤
      Real.logb 2 (P.card : ℝ) := by
  have h2k : 2 * k ≤ Fintype.card α := by nlinarith
  have hle := fredman_komlos_minimal_exp_lower_bound hk hβ hn hP
  set L : ℝ := Real.logb 2 ((Fintype.card α - (k - 2) : ℕ) : ℝ)
  have hL_pos : 0 < L :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < Fintype.card α - (k - 2)))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := lt_of_lt_of_le (by positivity) hle
  real_log [Real.logb, hle]

/-- Direct instantiation of the Fredman–Komlós lower bound on the constructive library family
`Cslib.perfectHashFamily n k`. -/
theorem fredman_komlos_perfectHashFamily_concrete {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ^ 2 ≤ n) :
    Real.exp ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) *
        Real.logb 2 ((n - (k - 2) : ℕ) : ℝ) ≤
      ((perfectHashFamily n k).card : ℝ) := by
  have h := fredman_komlos_minimal_exp_lower_bound (α := Fin n) (β := Fin k) hk
    (Fintype.card_fin k) (by simpa only [Fintype.card_fin] using hn)
    (isPerfectHashFamily_perfectHashFamily n k (by omega))
  simpa only [Fintype.card_fin] using h

end Specializations

end Cslib
