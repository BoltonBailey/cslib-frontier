/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Mechanism.Approximation.RelatedScheduling
public import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truthful Approximation Mechanisms for Scheduling on Related Machines

This module formalizes Section 12.2.1 and Exercise 12.3 of Ron Lavi,
*Computationally Efficient Approximation Mechanisms* ([Lavi2007], Chapter 12 of
[NisanRoughgardenTardosVazirani2007], pp. 305–310 and p. 328), building on the Archer–Tardos
characterization and related-machine model in
`CslibFrontier.GameTheory.Mechanism.Approximation.RelatedScheduling`.

Machines `i : M` have private positive unit costs `c i > 0` (speeds `s i = (c i)⁻¹ > 0`), and
public nonnegative job weights `w : J → ℝ` are assigned to machines to minimize the makespan
`relatedMakespan w c a = max_i c i * work w a i`.

1. **Makespan lower bound (`jobLB`, `makespanLB`, Lemma 12.3, p. 306):** After sorting jobs and
   machines in nonincreasing order `p₀ ≥ … ≥ p_{n-1}` and `s₀ ≥ … ≥ s_{m-1}`, the estimate
   `T_j = min_i max (p_j / s_i) ((∑_{k ≤ j} p_k) / (∑_{l ≤ i} s_l))` and `T_LB = max_j T_j`
   satisfy `T_LB ≤ optRelatedMakespan w c` (and in fact `T_LB ≤ T` for every feasible fractional
   schedule of makespan `T`).
2. **Fractional allocation (`fracJobWork`, `fracWork`, Definition 12.4, Lemmas 12.5–12.6,
   pp. 306–307):** Filling machine capacities `T_LB * s_i` sequentially in sorted order assigns all
   jobs (`∑_i fracJobWork = p_j`), guarantees `p_j / s_i ≤ T_LB` whenever job `j` receives positive
   work on machine `i`, splits each job across at most two consecutive machines, and has antitone
   load `IsAntitoneWork (fracWork w)` in unit costs `c` (equivalently, monotone nondecreasing in
   speeds `s`).
   *Note on printed source typo (Lemma 12.6, p. 307):* The printed proof writes "if `s_i` increases
   to `s'_i = α · s_i` (`α > 1`) then `l'_i ≤ l_i`" and "`T''_LB = α · T_LB`" for `s''_l = α · s_l`,
   which is backwards because speeds appear in the denominator of `T_j`. Scaling speeds *down* to
   `s'_i = s_i / α` (`α > 1`, increasing cost `c_i`) yields `T_LB ≤ T'_LB ≤ α · T_LB` and
   `l'_i ≤ l_i`.
3. **Coupled randomized rounding (`coupledRoundAlloc`, `coupledRoundMechanism`, Definition 12.7,
   Theorem 12.8, pp. 307–308):** Sampling a single threshold `α ∈ [0, 1]` uniformly at random and
   assigning each split job `(i, i + 1)` to `i` iff its fraction on `i` is at least `α` yields:
   - ex-post (for every `α ∈ [0, 1]`) makespan at most `2 * makespanLB ≤ 2 * optRelatedMakespan`
     (in particular, `optRelatedMakespan ≤ 2 * makespanLB`);
   - exact expected load `∫ α in Icc 0 1, work w (coupledRoundAlloc w c α) i = fracWork w c i`;
   - hence, paired with `archerTardosPayment`, a truthful-in-expectation and individually rational
     `2`-approximation mechanism (`coupledRoundMechanism_isDSIC`, `coupledRoundMechanism_isIR`).
   *Note on printed source typo (Theorem 12.8, p. 307):* The printed proof writes
   `max {p_j, p_k} ≤ T_LB` where `max {p_j / s_i, p_k / s_i} ≤ T_LB` (i.e.,
   `max {p_j, p_k} ≤ T_LB * s_i`) is intended.
4. **Natural deterministic greedy rounding (`greedyRoundAlloc`, Exercise 12.3, p. 328):** Placing
   every job on the first machine receiving a positive fraction (`coupledRoundAlloc w c 0`) gives a
   deterministic `2`-approximation (`relatedMakespan_greedyRoundAlloc_le`), yet violates
   monotonicity (`not_isAntitoneWork_greedyRoundWork`), witnessed on `3` machines and `4` jobs.
5. **Andelman–Azar–Sorani deterministic `5`-approximation (`aasAlloc`, `aasMechanism`,
   Definition 12.9, Lemma 12.10, Theorem 12.11, pp. 308–309):** Rounding speeds to virtual speeds
   `d_{i*} = (8/5) s_{i*}` and `d_i = s_{i*} / (5/2)^k ≤ s_i` (`k ≥ 1`, breaking ties among equal
   virtual speeds by fixed machine index) and greedily filling each machine to capacity
   `≥ T_LB(d) * d_i` is antitone in unit costs (`aasWork_isAntitoneWork`), has compactly supported
   integrable tails for `m ≥ 2` (`aasWork_hasIntegrableTail`), and paired with
   `archerTardosPayment` gives a deterministic DSIC, IR `5`-approximation mechanism
   (`aasMechanism_isDSIC`, `aasMechanism_isIR`, `relatedMakespan_aasAlloc_le`).

No machine-model running-time claim is made in this module (the polynomial-time clauses of Theorems
12.8 and 12.11 remain tracked under `#7789`).

## Main definitions

* `Cslib.GameTheory.Mechanism.RelatedScheduling.descOrderEquiv`: canonical descending-order
  equivalence `Fin (Fintype.card α) ≃ α` breaking ties by `LinearOrder α`.
* `Cslib.GameTheory.Mechanism.RelatedScheduling.jobLB`, `makespanLB`, `makespanLBOf`: sorted and
  unsorted lower-bound estimates `T_j` and `T_LB` ([Lavi2007], (12.2)–(12.3), p. 306).
* `Cslib.GameTheory.Mechanism.RelatedScheduling.fracJobWork`, `fracLoadSorted`, `fracWork`:
  fractional allocation and machine loads ([Lavi2007], Definition 12.4, p. 306).
* `Cslib.GameTheory.Mechanism.RelatedScheduling.coupledRoundAlloc`, `coupledRoundMechanism`:
  coupled uniform-threshold randomized rounding and its expected-load Archer–Tardos mechanism
  ([Lavi2007], Definition 12.7, p. 307).
* `Cslib.GameTheory.Mechanism.RelatedScheduling.greedyRoundAlloc`: deterministic natural rounding
  of the fractional schedule ([Lavi2007], Exercise 12.3, p. 328).
* `Cslib.GameTheory.Mechanism.RelatedScheduling.aasAlloc`, `aasWork`, `aasMechanism`:
  Andelman–Azar–Sorani virtual-speed greedy algorithm and mechanism ([Lavi2007], Definition 12.9,
  p. 308).

## Main results

* `makespanLB_le_of_fracFeasible`, `makespanLBOf_le_optRelatedMakespan`: **Lemma 12.3**
  ([Lavi2007], p. 306).
* `sum_fracJobWork_eq`, `job_div_speed_le_makespanLB_of_fracJobWork_pos`,
  `fracJobWork_support_adjacent`: **Lemma 12.5** ([Lavi2007], p. 307) and two-machine splitting.
* `fracWork_isAntitoneWork`, `fracWork_hasIntegrableTail`: **Lemma 12.6** ([Lavi2007], p. 307,
  with corrected speed direction) and tail integrability.
* `relatedMakespan_coupledRoundAlloc_le`, `integral_work_coupledRoundAlloc`,
  `coupledRoundMechanism_isDSIC`, `coupledRoundMechanism_isIR`,
  `optRelatedMakespan_le_two_mul_makespanLBOf`: **Theorem 12.8** ([Lavi2007], pp. 307–308;
  game-theoretic and ex-post `2`-approximation core).
* `relatedMakespan_greedyRoundAlloc_le`, `not_isAntitoneWork_greedyRoundWork`: **Exercise 12.3**
  ([Lavi2007], p. 328).
* `aasWork_isAntitoneWork`, `aasWork_hasIntegrableTail`, `relatedMakespan_aasAlloc_le`,
  `aasMechanism_isDSIC`, `aasMechanism_isIR`: **Lemma 12.10** and **Theorem 12.11** ([Lavi2007],
  pp. 308–309; deterministic DSIC, IR `5`-approximation core).

## References

* [R. Lavi, *Computationally Efficient Approximation Mechanisms*, Chapter 12, §12.2.1 and
  Exercise 12.3, pp. 305–310 and 328][Lavi2007]
* [A. Archer and É. Tardos, *Truthful Mechanisms for One-Parameter Agents*][ArcherTardos2001]
-/

open MeasureTheory Finset

public section

namespace Cslib.GameTheory.Mechanism.RelatedScheduling

/-! ### Canonical Descending Sort with Index Tie-Breaking -/

section DescSort

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- Descending comparison on `α` by real score `f`, breaking ties in favor of the smaller index
under `LinearOrder α`. -/
private def descRel (f : α → ℝ) (a b : α) : Prop :=
  f b < f a ∨ (f b = f a ∧ a ≤ b)

private instance (f : α → ℝ) : IsTrans α (descRel f) where
  trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h2.trans h1, h1'.trans h2'⟩

private instance (f : α → ℝ) : Std.Antisymm (descRel f) where
  antisymm a b hab hba := by
    rcases hab with h1 | ⟨_, h1'⟩
    · rcases hba with h2 | ⟨h2, _⟩
      · exact (lt_asymm h1 h2).elim
      · exact (h1.ne h2.symm).elim
    · rcases hba with h2 | ⟨_, h2'⟩
      · exact (h2.ne (by linarith)).elim
      · exact le_antisymm h1' h2'

private instance (f : α → ℝ) : Std.Total (descRel f) where
  total a b := by
    rcases lt_trichotomy (f b) (f a) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨h, hab⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
    · exact Or.inr (Or.inl h)

/-- Canonical list of all elements of `α` sorted in nonincreasing order of `f`, breaking ties by
increasing `LinearOrder α`. -/
private noncomputable def descList (f : α → ℝ) : List α := by
  classical exact (Finset.univ : Finset α).sort (descRel f)

private theorem length_descList (f : α → ℝ) : (descList f).length = Fintype.card α := by
  classical
  simpa only [descList, Finset.card_univ] using (Finset.univ : Finset α).length_sort (descRel f)

private theorem nodup_descList (f : α → ℝ) : (descList f).Nodup := by
  classical exact (Finset.univ : Finset α).sort_nodup (descRel f)

private theorem mem_descList (f : α → ℝ) (x : α) : x ∈ descList f := by
  classical
  simpa only [descList, Finset.mem_sort] using Finset.mem_univ x

private theorem pairwise_descList (f : α → ℝ) : (descList f).Pairwise (descRel f) := by
  classical exact (Finset.univ : Finset α).pairwise_sort (descRel f)

/-- Canonical descending-order equivalence `Fin (Fintype.card α) ≃ α` sorting `f` nonincreasingly
and breaking ties in favor of smaller elements of `α`. -/
noncomputable def descOrderEquiv (f : α → ℝ) : Fin (Fintype.card α) ≃ α :=
  Equiv.ofBijective
    (fun k => (descList f).get (k.cast (length_descList f).symm))
    ⟨fun i j hij => by
      have h := (List.nodup_iff_injective_get.mp (nodup_descList f)) hij
      exact Fin.ext (by simpa using congrArg Fin.val h),
     fun x => by
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp (mem_descList f x)
      exact ⟨k.cast (length_descList f), by simpa using hk⟩⟩

private theorem descRel_of_le (f : α → ℝ) {i j : Fin (Fintype.card α)} (hij : i ≤ j) :
    descRel f (descOrderEquiv f i) (descOrderEquiv f j) := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact Or.inr ⟨rfl, le_rfl⟩
  · exact List.pairwise_iff_get.mp (pairwise_descList f)
      (i.cast (length_descList f).symm) (j.cast (length_descList f).symm) hlt

private theorem le_iff_descRel (f : α → ℝ) (i j : Fin (Fintype.card α)) :
    i ≤ j ↔ descRel f (descOrderEquiv f i) (descOrderEquiv f j) := by
  refine ⟨descRel_of_le f, fun h => ?_⟩
  rcases le_total i j with hij | hji
  · exact hij
  · have h2 := descRel_of_le f hji
    have heq : descOrderEquiv f i = descOrderEquiv f j :=
      Std.Antisymm.antisymm _ _ h h2
    exact ((descOrderEquiv f).injective heq).le

theorem antitone_comp_descOrderEquiv (f : α → ℝ) : Antitone (f ∘ descOrderEquiv f) := by
  intro i j hij
  rcases descRel_of_le f hij with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- If `f : Fin k → ℝ` is already antitone, then `descOrderEquiv f` is the canonical identity
`finCongr (Fintype.card_fin k)` (breaking equal-value ties in increasing index order). -/
theorem descOrderEquiv_of_antitone {k : ℕ} {f : Fin k → ℝ} (hf : Antitone f) :
    descOrderEquiv f = finCongr (Fintype.card_fin k) := by
  ext i
  have hcount : ∀ r : Fin k, ((descOrderEquiv f).symm r).val = r.val := by
    intro r
    have hmono : ∀ a b : Fin k, a < b →
        (descOrderEquiv f).symm a < (descOrderEquiv f).symm b := by
      intro a b hab
      have hrel : descRel f a b := by
        rcases (hf hab.le).lt_or_eq with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, hab.le⟩
      have hle : (descOrderEquiv f).symm a ≤ (descOrderEquiv f).symm b := by
        rw [le_iff_descRel f]; simpa using hrel
      exact hle.lt_of_ne fun h => hab.ne ((descOrderEquiv f).symm.injective h)
    have himg : (Finset.Iio r).image (descOrderEquiv f).symm =
        Finset.Iio ((descOrderEquiv f).symm r) := by
      ext t
      simp only [Finset.mem_image, Finset.mem_Iio]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact hmono a r ha
      · intro ht
        refine ⟨descOrderEquiv f t, ?_, by simp⟩
        by_contra hge
        rcases (not_lt.mp hge).eq_or_lt with rfl | hlt
        · simp at ht
        · exact (lt_asymm ht (by simpa using hmono r (descOrderEquiv f t) hlt)).elim
    have hcard := congrArg Finset.card himg
    rw [Finset.card_image_of_injective _ (descOrderEquiv f).symm.injective,
      Fin.card_Iio, Fin.card_Iio] at hcard
    exact hcard.symm
  have h1 := hcount (descOrderEquiv f i)
  rw [Equiv.symm_apply_apply] at h1
  simpa [finCongr] using h1.symm

private theorem descOrderEquiv_zero_max [Nonempty α] (f : α → ℝ) (x : α) :
    f x ≤ f (descOrderEquiv f ⟨0, Fintype.card_pos⟩) := by
  have h0 : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card α)) ≤ (descOrderEquiv f).symm x :=
    Fin.zero_le _
  have := antitone_comp_descOrderEquiv f h0
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using this

private theorem descOrderEquiv_zero_tie [Nonempty α] (f : α → ℝ) {x : α}
    (hx : f x = f (descOrderEquiv f ⟨0, Fintype.card_pos⟩)) :
    descOrderEquiv f ⟨0, Fintype.card_pos⟩ ≤ x := by
  have hrel := descRel_of_le f
    (show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card α)) ≤ (descOrderEquiv f).symm x from
      Fin.zero_le _)
  rw [Equiv.apply_symm_apply] at hrel
  rcases hrel with hlt | ⟨_, hle⟩
  · linarith
  · exact hle

/-- Order-statistic monotonicity: if `f ≤ g` pointwise, then the sorted descending values satisfy
`f (descOrderEquiv f k) ≤ g (descOrderEquiv g k)` for every rank `k`. -/
theorem descOrderEquiv_mono_of_le {f g : α → ℝ} (hfg : ∀ x, f x ≤ g x)
    (k : Fin (Fintype.card α)) :
    f (descOrderEquiv f k) ≤ g (descOrderEquiv g k) := by
  by_contra hlt
  push Not at hlt
  let S : Finset α := Finset.univ.filter fun x => f (descOrderEquiv f k) ≤ f x
  have hS_ge : k.val + 1 ≤ S.card := by
    let T : Finset (Fin (Fintype.card α)) := Finset.univ.filter fun i => i ≤ k
    have hT_card : T.card = k.val + 1 := by
      have hT : T = Finset.Iic k := by ext i; simp [T]
      rw [hT, Fin.card_Iic]
    have hsub : T.image (descOrderEquiv f) ⊆ S := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hik : i ≤ k := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, antitone_comp_descOrderEquiv f hik⟩
    calc k.val + 1 = T.card := hT_card.symm
      _ = (T.image (descOrderEquiv f)).card :=
          (Finset.card_image_of_injective T (descOrderEquiv f).injective).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hS_le : S.card ≤ k.val := by
    let U : Finset (Fin (Fintype.card α)) := Finset.univ.filter fun i => i < k
    have hU_card : U.card = k.val := by
      have hU : U = Finset.Iio k := by ext i; simp [U]
      rw [hU, Fin.card_Iio]
    have hsub : S.image (descOrderEquiv g).symm ⊆ U := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      have hfx : f (descOrderEquiv f k) ≤ f x := (Finset.mem_filter.mp hx).2
      have hgx : g (descOrderEquiv g k) < g x := hlt.trans_le (hfx.trans (hfg x))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hki : k ≤ (descOrderEquiv g).symm x := not_lt.mp hge
      have := antitone_comp_descOrderEquiv g hki
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      linarith
    calc S.card = (S.image (descOrderEquiv g).symm).card :=
          (Finset.card_image_of_injective S (descOrderEquiv g).symm.injective).symm
      _ ≤ U.card := Finset.card_le_card hsub
      _ = k.val := hU_card
  omega

/-- Sorted descending scores are invariant under permuting the domain by any equivalence `σ`. -/
theorem descOrderEquiv_comp_equiv (f : α → ℝ) (σ : α ≃ α) (k : Fin (Fintype.card α)) :
    (f ∘ σ) (descOrderEquiv (f ∘ σ) k) = f (descOrderEquiv f k) := by
  have hle : ∀ (g h : α → ℝ) (τ : α ≃ α), (∀ x, g x = h (τ x)) →
      g (descOrderEquiv g k) ≤ h (descOrderEquiv h k) := by
    intro g h τ hgh
    by_contra hlt
    push Not at hlt
    let S : Finset α := Finset.univ.filter fun x => g (descOrderEquiv g k) ≤ g x
    have hS_ge : k.val + 1 ≤ S.card := by
      let T : Finset (Fin (Fintype.card α)) := Finset.Iic k
      have hsub : T.image (descOrderEquiv g) ⊆ S := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, antitone_comp_descOrderEquiv g (Finset.mem_Iic.mp hi)⟩
      calc k.val + 1 = T.card := (Fin.card_Iic k).symm
        _ = (T.image (descOrderEquiv g)).card :=
            (Finset.card_image_of_injective T (descOrderEquiv g).injective).symm
        _ ≤ S.card := Finset.card_le_card hsub
    have hS_le : S.card ≤ k.val := by
      let U : Finset (Fin (Fintype.card α)) := Finset.Iio k
      have hsub : (S.image τ).image (descOrderEquiv h).symm ⊆ U := by
        intro i hi
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have hgx : g (descOrderEquiv g k) ≤ g x := (Finset.mem_filter.mp hx).2
        have hhy : h (descOrderEquiv h k) < h (τ x) := hlt.trans_le (hgx.trans_eq (hgh x))
        refine Finset.mem_Iio.mpr ?_
        by_contra hge
        have := antitone_comp_descOrderEquiv h (not_lt.mp hge)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
        linarith
      calc S.card = (S.image τ).card := (Finset.card_image_of_injective S τ.injective).symm
        _ = ((S.image τ).image (descOrderEquiv h).symm).card :=
            (Finset.card_image_of_injective _ (descOrderEquiv h).symm.injective).symm
        _ ≤ U.card := Finset.card_le_card hsub
        _ = k.val := Fin.card_Iio k
    omega
  exact le_antisymm (hle (f ∘ σ) f σ fun _ => rfl)
    (hle f (f ∘ σ) σ.symm fun x => by simp)

/-- Scaling a score function by `α > 0` leaves the canonical descending order unchanged. -/
theorem descOrderEquiv_const_mul (f : α → ℝ) {c : ℝ} (hc : 0 < c) :
    descOrderEquiv (fun x => c * f x) = descOrderEquiv f := by
  have hrel : descRel (fun x => c * f x) = descRel f := by
    funext a b
    exact propext ⟨by
      rintro (hlt | ⟨heq, hle⟩)
      · exact Or.inl (lt_of_mul_lt_mul_left hlt hc.le)
      · exact Or.inr ⟨mul_left_cancel₀ hc.ne' heq, hle⟩, by
      rintro (hlt | ⟨heq, hle⟩)
      · exact Or.inl (mul_lt_mul_of_pos_left hlt hc)
      · exact Or.inr ⟨congrArg (c * ·) heq, hle⟩⟩
  have hlist : descList (fun x => c * f x) = descList f := by
    classical
    simp only [descList, hrel]
  ext k
  simp only [descOrderEquiv]
  exact List.get_of_eq hlist _

/-- Prefix stability under lowering one coordinate: if `f' = update f i x` with `x < f i`, then
every rank `k` strictly before `i`'s original rank holds the exact same element under `f'`, and
`i`'s new rank is at least its original rank. -/
theorem descOrderEquiv_update_prefix_eq {f : α → ℝ} {i : α} {x : ℝ} (hxi : x < f i) :
    let e := descOrderEquiv f
    let e' := descOrderEquiv (Function.update f i x)
    (∀ k : Fin (Fintype.card α), k < e.symm i → e' k = e k) ∧
      e.symm i ≤ e'.symm i := by
  intro e e'
  set f' := Function.update f i x
  -- Every element `a` strictly before `i` in `e` strictly precedes every element `b` at or after
  -- `i` in `e` under `descRel f'`, and agrees with `descRel f` among elements before `i`.
  have hlt_cross : ∀ {a b : α}, e.symm a < e.symm i → e.symm i ≤ e.symm b →
      descRel f' a b ∧ a ≠ b := by
    intro a b ha hb
    have hne_ai : a ≠ i := fun h => by subst h; exact lt_irrefl _ ha
    have hne_ab : a ≠ b := fun h => by subst h; exact (lt_of_lt_of_le ha hb).ne rfl
    refine ⟨?_, hne_ab⟩
    have hfa_ge : f i ≤ f a := by
      have := antitone_comp_descOrderEquiv f ha.le
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, e] using this
    by_cases hbi : b = i
    · subst hbi
      left
      simp only [f', Function.update_self, Function.update_of_ne hne_ai]
      exact hxi.trans_le hfa_ge
    · have hrel_ab : descRel f a b := (le_iff_descRel f (e.symm a) (e.symm b)).mp
        (lt_of_lt_of_le ha hb).le |> fun h => by simpa [e] using h
      simpa only [descRel, f', Function.update_of_ne hne_ai,
        Function.update_of_ne hbi] using hrel_ab
  -- First show `e'.symm a < e.symm i` for all `a` with `e.symm a < e.symm i`.
  have hmaps : ∀ a : α, e.symm a < e.symm i → e'.symm a < e.symm i := by
    intro a ha
    by_contra hge
    have hle : e.symm i ≤ e'.symm a := not_lt.mp hge
    -- Every `b` with `e'.symm b ≤ e'.symm a` would have to be in `S`? Wait: look at `b` with
    -- `e.symm b < e.symm i` vs `e'.symm b < e'.symm a`. Better: by pigeonhole, some `b` with
    -- `e.symm i ≤ e.symm b` must have `e'.symm b < e.symm i ≤ e'.symm a`!
    let S : Finset (Fin (Fintype.card α)) := Finset.Iio (e.symm i)
    have hnot_sub : ¬ S.image e' ⊆ S.image e := by
      intro hsub
      have hcard : (S.image e').card = (S.image e).card := by
        rw [Finset.card_image_of_injective _ e'.injective,
          Finset.card_image_of_injective _ e.injective]
      have heq_set : S.image e' = S.image e := Finset.eq_of_subset_of_card_le hsub hcard.ge
      have ha_mem : a ∈ S.image e :=
        Finset.mem_image.mpr ⟨e.symm a, Finset.mem_Iio.mpr ha, e.apply_symm_apply a⟩
      rw [← heq_set] at ha_mem
      obtain ⟨k, hk, hka⟩ := Finset.mem_image.mp ha_mem
      have hk_eq : k = e'.symm a := by rw [← hka, e'.symm_apply_apply]
      rw [hk_eq] at hk
      exact (lt_of_lt_of_le (Finset.mem_Iio.mp hk) hle).ne rfl
    obtain ⟨b, hb1, hb2⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb1
    have hbi : e.symm i ≤ e.symm (e' k) := by
      by_contra hlt
      exact hb2 (Finset.mem_image.mpr ⟨e.symm (e' k), Finset.mem_Iio.mpr (not_le.mp hlt),
        e.apply_symm_apply _⟩)
    have ⟨hrel_ab, _⟩ := hlt_cross ha hbi
    have hle_ak : e'.symm a ≤ k := by
      have hiff := (le_iff_descRel f' (e'.symm a) k).mpr
      change descRel f' (e' (e'.symm a)) (e' k) → _ at hiff
      rw [e'.apply_symm_apply] at hiff
      exact hiff hrel_ab
    exact (lt_of_le_of_lt (hle.trans hle_ak) (Finset.mem_Iio.mp hk)).ne rfl
  -- Now prove by strong induction on `k < e.symm i` that `e' k = e k`.
  have hprefix : ∀ k : Fin (Fintype.card α), k < e.symm i → e' k = e k := by
    intro k hk
    -- Both `e' k` and `e k` lie in `{a | e.symm a < e.symm i}`:
    have hset_eq : (Finset.Iio (e.symm i)).image e' = (Finset.Iio (e.symm i)).image e := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro a ha
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_image.mpr
          ⟨e'.symm (e r), Finset.mem_Iio.mpr (hmaps (e r) (by simpa using Finset.mem_Iio.mp hr)),
            e'.apply_symm_apply _⟩
      · rw [Finset.card_image_of_injective _ e.injective,
          Finset.card_image_of_injective _ e'.injective]
    -- Restricting both `e` and `e'` to `Iio (e.symm i)` gives two order-isomorphisms with the
    -- same finite image and the same linear order `descRel f` (since `i` is not in the image).
    have hmem_e' : ∀ r : Fin (Fintype.card α), r < e.symm i → e.symm (e' r) < e.symm i := by
      intro r hr
      have hmem : e' r ∈ (Finset.Iio (e.symm i)).image e :=
        hset_eq ▸ Finset.mem_image.mpr ⟨r, Finset.mem_Iio.mpr hr, rfl⟩
      obtain ⟨s, hs, hse⟩ := Finset.mem_image.mp hmem
      have : e.symm (e' r) = s := by rw [← hse, e.symm_apply_apply]
      rw [this]
      exact Finset.mem_Iio.mp hs
    have hmono_symm : ∀ r₁ r₂ : Fin (Fintype.card α),
        r₁ < e.symm i → r₂ < e.symm i → (r₁ ≤ r₂ ↔ e.symm (e' r₁) ≤ e.symm (e' r₂)) := by
      intro r₁ r₂ hr₁ hr₂
      have hne1 : e' r₁ ≠ i := fun h => (h ▸ hmem_e' r₁ hr₁).ne rfl
      have hne2 : e' r₂ ≠ i := fun h => (h ▸ hmem_e' r₂ hr₂).ne rfl
      rw [le_iff_descRel f' r₁ r₂, le_iff_descRel f (e.symm (e' r₁)) (e.symm (e' r₂))]
      change descRel f' (e' r₁) (e' r₂) ↔ descRel f (e (e.symm (e' r₁))) (e (e.symm (e' r₂)))
      rw [e.apply_symm_apply, e.apply_symm_apply]
      simp only [descRel, f', Function.update_of_ne hne1, Function.update_of_ne hne2]
    -- A strictly increasing map `Fin m → Fin m` is the identity!
    have hlt_imp : ∀ r₁ r₂ : Fin (Fintype.card α),
        r₁ < e.symm i → r₂ < e.symm i → (r₁ < r₂ ↔ e.symm (e' r₁) < e.symm (e' r₂)) := by
      intro r₁ r₂ hr₁ hr₂
      rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hmono_symm r₁ r₂ hr₁ hr₂, hmono_symm r₂ r₁ hr₂ hr₁]
    have hcount : ∀ r : Fin (Fintype.card α), r < e.symm i → e.symm (e' r) = r := by
      intro r hr
      have h1 : ((Finset.Iio r).image (fun s => e.symm (e' s))) = Finset.Iio (e.symm (e' r)) := by
        ext t
        simp only [Finset.mem_image, Finset.mem_Iio]
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact (hlt_imp s r (hs.trans hr) hr).mp hs
        · intro ht
          have ht_lt : t < e.symm i := ht.trans (hmem_e' r hr)
          refine ⟨e'.symm (e t), ?_, by simp⟩
          have hs_lt : e'.symm (e t) < e.symm i := hmaps (e t) (by simpa using ht_lt)
          exact (hlt_imp _ r hs_lt hr).mpr (by simpa using ht)
      have hcard := congrArg Finset.card h1
      have hinj : Function.Injective (fun s => e.symm (e' s)) :=
        e.symm.injective.comp e'.injective
      rw [Finset.card_image_of_injective _ hinj, Fin.card_Iio, Fin.card_Iio] at hcard
      exact Fin.ext hcard.symm
    have := hcount k hk
    simpa [e] using congrArg e this
  refine ⟨hprefix, ?_⟩
  by_contra hlt
  have hk := hprefix (e'.symm i) (not_le.mp hlt)
  rw [e'.apply_symm_apply] at hk
  have := congrArg e.symm hk
  rw [e.symm_apply_apply] at this
  exact (not_le.mp hlt).ne this.symm

end DescSort

/-! ### Makespan Lower Bound `T_j` and `T_LB` (Lemma 12.3, p. 306) -/

section LowerBound

variable {m n : ℕ}

/-- Prefix sum of sorted job weights `∑_{k ≤ j} p k`. -/
@[expose] def jobPrefix (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ k : Fin n with k ≤ j, p k

/-- Strict prefix sum of sorted job weights `∑_{k < j} p k`. -/
private def jobBefore (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ k : Fin n with k < j, p k

/-- Prefix sum of sorted machine speeds `∑_{l ≤ i} s l`. -/
@[expose] def speedPrefix (s : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ l : Fin m with l ≤ i, s l

/-- Strict prefix sum of sorted machine speeds `∑_{l < i} s l`. -/
@[expose] def speedBefore (s : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ l : Fin m with l < i, s l

private theorem jobPrefix_eq_jobBefore_add (p : Fin n → ℝ) (j : Fin n) :
    jobPrefix p j = jobBefore p j + p j := by
  have hsplit : (Finset.univ.filter fun k : Fin n => k ≤ j) =
      insert j (Finset.univ.filter fun k : Fin n => k < j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt]
  have hnot : j ∉ Finset.univ.filter fun k : Fin n => k < j := by simp
  rw [jobPrefix, jobBefore, hsplit, Finset.sum_insert hnot, add_comm]

private theorem speedPrefix_eq_speedBefore_add (s : Fin m → ℝ) (i : Fin m) :
    speedPrefix s i = speedBefore s i + s i := by
  have hsplit : (Finset.univ.filter fun l : Fin m => l ≤ i) =
      insert i (Finset.univ.filter fun l : Fin m => l < i) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt]
  have hnot : i ∉ Finset.univ.filter fun l : Fin m => l < i := by simp
  rw [speedPrefix, speedBefore, hsplit, Finset.sum_insert hnot, add_comm]

private theorem jobPrefix_nonneg {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) (j : Fin n) :
    0 ≤ jobPrefix p j :=
  Finset.sum_nonneg fun k _ => hp k

private theorem jobBefore_nonneg {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) (j : Fin n) :
    0 ≤ jobBefore p j :=
  Finset.sum_nonneg fun k _ => hp k

private theorem speedPrefix_pos {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (i : Fin m) :
    0 < speedPrefix s i :=
  Finset.sum_pos (fun l _ => hs l) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩

private theorem speedBefore_nonneg {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (i : Fin m) :
    0 ≤ speedBefore s i :=
  Finset.sum_nonneg fun l _ => (hs l).le

private theorem speedPrefix_mono {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) {i₁ i₂ : Fin m}
    (h : i₁ ≤ i₂) : speedPrefix s i₁ ≤ speedPrefix s i₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ l, (Finset.mem_filter.mp hl).2.trans h⟩)
    (fun l _ _ => (hs l).le)

private theorem speedBefore_le_speedPrefix_of_lt {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {i₁ i₂ : Fin m} (h : i₁ < i₂) : speedPrefix s i₁ ≤ speedBefore s i₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ l,
      lt_of_le_of_lt (Finset.mem_filter.mp hl).2 h⟩)
    (fun l _ _ => (hs l).le)

private theorem speedBefore_succ_eq {s : Fin m → ℝ} {i : ℕ} (hi : i + 1 < m) :
    speedBefore s ⟨i + 1, hi⟩ = speedPrefix s ⟨i, by omega⟩ := by
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
  omega

private theorem jobBefore_succ_eq {p : Fin n → ℝ} {j : ℕ} (hj : j + 1 < n) :
    jobBefore p ⟨j + 1, hj⟩ = jobPrefix p ⟨j, by omega⟩ := by
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
  omega

private theorem jobPrefix_last [NeZero n] (p : Fin n → ℝ) :
    jobPrefix p ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ = ∑ k : Fin n, p k := by
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
  have hk := k.isLt
  omega

private theorem speedPrefix_last [NeZero m] (s : Fin m → ℝ) :
    speedPrefix s ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ = ∑ l : Fin m, s l := by
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
  have hl := l.isLt
  omega

/-- Per-job lower bound estimate `T_j = min_i max (p j / s i) (jobPrefix p j / speedPrefix s i)`
([Lavi2007], §12.2.1, equation (12.2), p. 306). -/
@[expose] noncomputable def jobLB [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ) (j : Fin n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin m =>
    max (p j / s i) (jobPrefix p j / speedPrefix s i)

/-- Overall makespan lower bound estimate `T_LB = max_j T_j` (`0` when `n = 0`)
([Lavi2007], §12.2.1, equation (12.3), p. 306). -/
@[expose] noncomputable def makespanLB [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (jobLB p s)
  else 0

theorem jobLB_nonneg [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) {s : Fin m → ℝ}
    (hs : ∀ i, 0 < s i) (j : Fin n) : 0 ≤ jobLB p s j := by
  simp only [jobLB, Finset.le_inf'_iff, Finset.mem_univ, forall_const]
  intro i
  exact le_max_of_le_left (div_nonneg (hp j) (hs i).le)

theorem makespanLB_nonneg [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) {s : Fin m → ℝ}
    (hs : ∀ i, 0 < s i) : 0 ≤ makespanLB p s := by
  simp only [makespanLB]
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact (jobLB_nonneg hp hs j).trans (Finset.le_sup' (jobLB p s) hj)
  · exact le_rfl

theorem jobLB_le_makespanLB [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ) (j : Fin n) :
    jobLB p s j ≤ makespanLB p s := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j, Finset.mem_univ j⟩
  simp only [makespanLB, hne, ↓reduceDIte]
  exact Finset.le_sup' (jobLB p s) (Finset.mem_univ j)

/-- **Fractional Lemma 12.3** ([Lavi2007], §12.2.1, p. 306): for sorted nonnegative job weights
`p` and sorted positive speeds `s`, any feasible fractional schedule `x` with makespan at most `T`
and per-job ratio `p j / s i ≤ T` on its support satisfies `makespanLB p s ≤ T`. -/
theorem makespanLB_le_of_fracFeasible [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp_anti : Antitone p) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {T : ℝ} (hT0 : 0 ≤ T) (x : Fin n → Fin m → ℝ)
    (hx_nonneg : ∀ j i, 0 ≤ x j i) (hx_sum : ∀ j, ∑ i, x j i = 1)
    (hx_job : ∀ j i, 0 < x j i → p j / s i ≤ T)
    (hx_load : ∀ i, (∑ j, x j i * p j) / s i ≤ T) :
    makespanLB p s ≤ T := by
  simp only [makespanLB]
  split_ifs with hne
  · simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_const]
    intro j
    by_contra hlt
    push Not at hlt
    let S : Finset (Fin m) := Finset.univ.filter fun i => p j / s i ≤ T
    have hS_ne : S.Nonempty := by
      have hpos_ex : ∃ i : Fin m, 0 < x j i := by
        by_contra hall
        push Not at hall
        have hsum0 : ∑ i, x j i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
        linarith [hx_sum j]
      obtain ⟨i, hi⟩ := hpos_ex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx_job j i hi⟩⟩
    let i₀ : Fin m := S.max' hS_ne
    have hi₀_mem : i₀ ∈ S := S.max'_mem hS_ne
    have hp_le : p j / s i₀ ≤ T := (Finset.mem_filter.mp hi₀_mem).2
    have hjobLB_le : jobLB p s j ≤ max (p j / s i₀) (jobPrefix p j / speedPrefix s i₀) :=
      Finset.inf'_le _ (Finset.mem_univ i₀)
    have hpref_gt : T < jobPrefix p j / speedPrefix s i₀ := by
      have hmax_gt : T < max (p j / s i₀) (jobPrefix p j / speedPrefix s i₀) :=
        hlt.trans_le hjobLB_le
      rcases max_choice (p j / s i₀) (jobPrefix p j / speedPrefix s i₀) with h | h
      · rw [h] at hmax_gt; linarith
      · rw [h] at hmax_gt; exact hmax_gt
    -- Every job `k ≤ j` only has positive mass on machines `i ≤ i₀`.
    have hzero_gt : ∀ k : Fin n, k ≤ j → ∀ i : Fin m, i₀ < i → x k i = 0 := by
      intro k hkj i hi
      by_contra hne0
      have hpos : 0 < x k i := (hx_nonneg k i).lt_of_ne' hne0
      have hpk_le : p k / s i ≤ T := hx_job k i hpos
      have hpj_le : p j / s i ≤ T :=
        (div_le_div_of_nonneg_right (hp_anti hkj) (hs i).le).trans hpk_le
      have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpj_le⟩
      exact (lt_of_lt_of_le hi (S.le_max' i hi_mem)).ne rfl
    have hsum_pref : jobPrefix p j ≤ T * speedPrefix s i₀ := by
      calc jobPrefix p j
        _ = ∑ k : Fin n with k ≤ j, (∑ i : Fin m, x k i) * p k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hx_sum k, one_mul]
        _ = ∑ k : Fin n with k ≤ j, ∑ i : Fin m with i ≤ i₀, x k i * p k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.sum_mul]
            refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
            intro i _ hi
            have hgt : i₀ < i := not_le.mp fun hle =>
              hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
            rw [hzero_gt k (Finset.mem_filter.mp hk).2 i hgt, zero_mul]
        _ = ∑ i : Fin m with i ≤ i₀, ∑ k : Fin n with k ≤ j, x k i * p k := Finset.sum_comm
        _ ≤ ∑ i : Fin m with i ≤ i₀, ∑ k : Fin n, x k i * p k :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun k _ _ => mul_nonneg (hx_nonneg k i) (hp k)
        _ ≤ ∑ i : Fin m with i ≤ i₀, T * s i :=
            Finset.sum_le_sum fun i _ => (div_le_iff₀ (hs i)).mp (hx_load i)
        _ = T * speedPrefix s i₀ := by rw [speedPrefix, Finset.mul_sum]
    have hdiv_le : jobPrefix p j / speedPrefix s i₀ ≤ T :=
      (div_le_iff₀ (speedPrefix_pos hs i₀)).mpr hsum_pref
    linarith
  · exact hT0

/-- Homogeneity of `makespanLB`: scaling all speeds by `α > 0` divides `makespanLB` by `α`. -/
theorem makespanLB_const_mul [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ) {α : ℝ} (hα : 0 < α) :
    makespanLB p (fun i => α * s i) = makespanLB p s / α := by
  have hsp : ∀ i : Fin m, speedPrefix (fun l => α * s l) i = α * speedPrefix s i := fun i => by
    simp only [speedPrefix, ← Finset.mul_sum]
  have hmax_div : ∀ a b : ℝ, max (a / α) (b / α) = max a b / α := fun a b => by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, max_eq_right (div_le_div_of_nonneg_right hab hα.le)]
    · rw [max_eq_left hba, max_eq_left (div_le_div_of_nonneg_right hba hα.le)]
  have hjob : ∀ j : Fin n, jobLB p (fun i => α * s i) j = jobLB p s j / α := fun j => by
    have hterm : ∀ i : Fin m,
        max (p j / (α * s i)) (jobPrefix p j / speedPrefix (fun l => α * s l) i) =
          max (p j / s i) (jobPrefix p j / speedPrefix s i) / α := fun i => by
      rw [hsp i, div_mul_eq_div_div_swap, div_mul_eq_div_div_swap, hmax_div]
    simp only [jobLB, hterm]
    refine le_antisymm ?_ ?_
    · rw [le_div_iff₀ hα, Finset.le_inf'_iff]
      intro i _
      exact (le_div_iff₀ hα).mp (Finset.inf'_le
        (fun k : Fin m => max (p j / s k) (jobPrefix p j / speedPrefix s k) / α)
        (Finset.mem_univ i))
    · rw [Finset.le_inf'_iff]
      intro i _
      exact div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) hα.le
  simp only [makespanLB]
  split_ifs with hne
  · simp_rw [hjob]
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun j _ =>
        div_le_div_of_nonneg_right (Finset.le_sup' (jobLB p s) (Finset.mem_univ j)) hα.le
    · rw [div_le_iff₀ hα, Finset.sup'_le_iff]
      intro j _
      exact (div_le_iff₀ hα).mp
        (Finset.le_sup' (fun k => jobLB p s k / α) (Finset.mem_univ j))
  · simp

/-- Antitonicity of `makespanLB` in speeds: decreasing speeds pointwise cannot decrease
`makespanLB`. -/
theorem makespanLB_anti_of_le [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s₁ s₂ : Fin m → ℝ} (hs₁ : ∀ i, 0 < s₁ i) (hle : ∀ i, s₁ i ≤ s₂ i) :
    makespanLB p s₂ ≤ makespanLB p s₁ := by
  have hs₂ : ∀ i, 0 < s₂ i := fun i => (hs₁ i).trans_le (hle i)
  have hjob : ∀ j : Fin n, jobLB p s₂ j ≤ jobLB p s₁ j := fun j => by
    simp only [jobLB, Finset.le_inf'_iff, Finset.mem_univ, forall_const]
    intro i
    refine (Finset.inf'_le _ (Finset.mem_univ i)).trans (max_le_max ?_ ?_)
    · exact div_le_div_of_nonneg_left (hp j) (hs₁ i) (hle i)
    · exact div_le_div_of_nonneg_left (jobPrefix_nonneg hp j) (speedPrefix_pos hs₁ i)
        (Finset.sum_le_sum fun l _ => hle l)
  simp only [makespanLB]
  split_ifs with hne
  · exact Finset.sup'_le _ _ fun j _ => (hjob j).trans (Finset.le_sup' _ (Finset.mem_univ j))
  · exact le_rfl

/-- Unsorted makespan lower bound `T_LB(w, c)` for arbitrary finite linearly ordered machine and
job types, computed on the canonical descending orderings of `w` and `s i = (c i)⁻¹`. -/
@[expose] noncomputable def makespanLBOf {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] (w : J → ℝ) (c : M → ℝ) : ℝ :=
  haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  makespanLB (w ∘ descOrderEquiv w) (fun i => (c (descOrderEquiv (fun k => (c k)⁻¹) i))⁻¹)

/-- **Lemma 12.3** ([Lavi2007], §12.2.1, p. 306): for any nonnegative job weights `w` and positive
unit costs `c`, `makespanLBOf w c ≤ optRelatedMakespan w c`. -/
theorem makespanLBOf_le_optRelatedMakespan {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {c : M → ℝ} (hc : c ∈ posCosts) :
    makespanLBOf w c ≤ optRelatedMakespan w c := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty (α := J → M)) (fun a => relatedMakespan w c a)
  rw [optRelatedMakespan, ha]
  set s : M → ℝ := fun k => (c k)⁻¹
  set eM := descOrderEquiv s
  set eJ := descOrderEquiv w
  set p := w ∘ eJ
  set sSorted := s ∘ eM
  have hp : ∀ j, 0 ≤ p j := fun j => hw (eJ j)
  have hs : ∀ i, 0 < sSorted i := fun i => inv_pos.mpr (hc (eM i))
  have hT0 : 0 ≤ relatedMakespan w c a := by
    let i0 : M := Classical.arbitrary M
    exact (mul_nonneg (hc i0).le (work_nonneg hw a i0)).trans
      (cost_mul_work_le_relatedMakespan w c a i0)
  let x : Fin (Fintype.card J) → Fin (Fintype.card M) → ℝ :=
    fun j i => if a (eJ j) = eM i then 1 else 0
  refine makespanLB_le_of_fracFeasible hp (antitone_comp_descOrderEquiv w) hs hT0 x ?_ ?_ ?_ ?_
  · intro j i; dsimp only [x]; split_ifs <;> norm_num
  · intro j
    rw [Fintype.sum_eq_single (eM.symm (a (eJ j)))]
    · simp [x]
    · intro i hi
      have : a (eJ j) ≠ eM i := fun h =>
        hi ((eM.symm_apply_apply i).symm.trans (congrArg eM.symm h.symm))
      simp [x, this]
  · intro j i hpos
    have heq : a (eJ j) = eM i := by
      by_contra hne
      simp [x, hne] at hpos
    have hw_le : p j ≤ work w a (eM i) := by
      simpa only [p, Function.comp_apply, work] using
        Finset.single_le_sum (fun k _ => hw k)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (eJ j), heq⟩)
    calc p j / sSorted i
      _ = c (eM i) * p j := by simp only [sSorted, Function.comp_apply, s, div_inv_eq_mul, mul_comm]
      _ ≤ c (eM i) * work w a (eM i) := mul_le_mul_of_nonneg_left hw_le (hc (eM i)).le
      _ ≤ relatedMakespan w c a := cost_mul_work_le_relatedMakespan w c a (eM i)
  · intro i
    have hsum_eq : ∑ j : Fin (Fintype.card J), x j i * p j = work w a (eM i) := by
      simp only [x, p, Function.comp_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      refine Finset.sum_equiv eJ (fun j => by simp) (fun j _ => rfl)
    rw [hsum_eq]
    calc work w a (eM i) / sSorted i
      _ = c (eM i) * work w a (eM i) := by
          simp only [sSorted, Function.comp_apply, s, div_inv_eq_mul, mul_comm]
      _ ≤ relatedMakespan w c a := cost_mul_work_le_relatedMakespan w c a (eM i)

end LowerBound

/-! ### Interval-Overlap Telescoping Helper and Fractional Allocation (Def. 12.4, Lem. 12.5–12.6) -/

section FractionalAllocation

variable {m n : ℕ}

/-- Length of the intersection of `[a, b]` and `[c, d]`, i.e., `max 0 (min b d - max a c)`. -/
private def intervalOverlap (a b c d : ℝ) : ℝ :=
  max 0 (min b d - max a c)

private theorem intervalOverlap_nonneg (a b c d : ℝ) : 0 ≤ intervalOverlap a b c d :=
  le_max_left 0 _

private theorem intervalOverlap_le_left {a b c d : ℝ} (hab : a ≤ b) :
    intervalOverlap a b c d ≤ b - a := by
  unfold intervalOverlap
  exact max_le (sub_nonneg.mpr hab) (sub_le_sub (min_le_left b d) (le_max_left a c))

private theorem intervalOverlap_le_right {a b c d : ℝ} (hcd : c ≤ d) :
    intervalOverlap a b c d ≤ d - c := by
  unfold intervalOverlap
  exact max_le (sub_nonneg.mpr hcd) (sub_le_sub (min_le_right b d) (le_max_right a c))

private theorem intervalOverlap_add_adjacent {a b c d e : ℝ} (hcd : c ≤ d) (hde : d ≤ e) :
    intervalOverlap a b c d + intervalOverlap a b d e = intervalOverlap a b c e := by
  unfold intervalOverlap
  by_cases h1 : b ≤ c
  · have h2 : b ≤ d := h1.trans hcd
    have h3 : min b d ≤ max a c := (min_le_left b d).trans (h1.trans (le_max_right a c))
    have h4 : min b e ≤ max a d := (min_le_left b e).trans (h2.trans (le_max_right a d))
    have h5 : min b e ≤ max a c := (min_le_left b e).trans (h1.trans (le_max_right a c))
    rw [max_eq_left (sub_nonpos.mpr h3), max_eq_left (sub_nonpos.mpr h4),
      max_eq_left (sub_nonpos.mpr h5), add_zero]
  · push Not at h1
    by_cases h2 : e ≤ a
    · have h3 : d ≤ a := hde.trans h2
      have h4 : min b d ≤ max a c := (min_le_right b d).trans (h3.trans (le_max_left a c))
      have h5 : min b e ≤ max a d := (min_le_right b e).trans (h2.trans (le_max_left a d))
      have h6 : min b e ≤ max a c := (min_le_right b e).trans (h2.trans (le_max_left a c))
      rw [max_eq_left (sub_nonpos.mpr h4), max_eq_left (sub_nonpos.mpr h5),
        max_eq_left (sub_nonpos.mpr h6), add_zero]
    · push Not at h2
      by_cases hab : b ≤ a
      · have h3 : min b d ≤ max a c := (min_le_left b d).trans (hab.trans (le_max_left a c))
        have h4 : min b e ≤ max a d := (min_le_left b e).trans (hab.trans (le_max_left a d))
        have h5 : min b e ≤ max a c := (min_le_left b e).trans (hab.trans (le_max_left a c))
        rw [max_eq_left (sub_nonpos.mpr h3), max_eq_left (sub_nonpos.mpr h4),
          max_eq_left (sub_nonpos.mpr h5), add_zero]
      · push Not at hab
        rcases le_total d a with hda | had
        · have h1' : min b d ≤ max a c := (min_le_right b d).trans (hda.trans (le_max_left a c))
          rw [max_eq_left (sub_nonpos.mpr h1'), zero_add,
            max_eq_left hda, max_eq_left (hcd.trans hda)]
        · rcases le_total b d with hbd | hdb
          · have h2' : min b e ≤ max a d := (min_le_left b e).trans (hbd.trans (le_max_right a d))
            rw [max_eq_left (sub_nonpos.mpr h2'), add_zero,
              min_eq_left hbd, min_eq_left (hbd.trans hde)]
          · have h1_pos : 0 ≤ min b d - max a c := by
              rw [min_eq_right hdb]
              exact sub_nonneg.mpr (max_le had hcd)
            have h2_pos : 0 ≤ min b e - max a d := by
              rw [max_eq_right had]
              exact sub_nonneg.mpr (le_min hdb hde)
            have h3_pos : 0 ≤ min b e - max a c := by
              have : max a c ≤ d := max_le had hcd
              exact sub_nonneg.mpr (this.trans (le_min hdb hde))
            rw [max_eq_right h1_pos, max_eq_right h2_pos, max_eq_right h3_pos,
              min_eq_right hdb, max_eq_right had]
            ring

private theorem sum_intervalOverlap_fin {k : ℕ} (L R : ℝ) (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i : Fin k, intervalOverlap L R (∑ r : Fin k with r < i, f r)
        (∑ r : Fin k with r ≤ i, f r) =
      intervalOverlap L R 0 (∑ r : Fin k, f r) := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, intervalOverlap]
    by_cases hL : L ≤ 0
    · by_cases hR : R ≤ 0
      · rw [min_eq_left hR, max_eq_right hL, max_eq_left (sub_nonpos.mpr hR)]
      · rw [min_eq_right (le_of_not_ge hR), max_eq_right hL, sub_self, max_self]
    · rw [max_eq_left (le_of_not_ge hL)]
      have : min R 0 ≤ L := (min_le_right R 0).trans (le_of_not_ge hL)
      rw [max_eq_left (sub_nonpos.mpr this)]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev : ∀ i : Fin k,
        (∑ r : Fin (k + 1) with r < i.castSucc, f r) =
          ∑ r : Fin k with r < i, f r.castSucc := fun i => by
      refine Finset.sum_nbij' (fun r => if h : r.val < k then ⟨r.val, h⟩ else i)
        Fin.castSucc ?_ ?_ ?_ ?_ ?_
      · intro r hr
        have hlt : r.val < i.val := (Finset.mem_filter.mp hr).2
        have hk : r.val < k := hlt.trans i.isLt
        simp only [hk, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlt
      · intro r hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
      · intro r hr
        have hlt : r.val < i.val := (Finset.mem_filter.mp hr).2
        have hk : r.val < k := hlt.trans i.isLt
        simp [hk]
      · intro r _
        simp [r.isLt]
      · intro r hr
        have hlt : r.val < i.val := (Finset.mem_filter.mp hr).2
        have hk : r.val < k := hlt.trans i.isLt
        simp [hk]
    have hprev_le : ∀ i : Fin k,
        (∑ r : Fin (k + 1) with r ≤ i.castSucc, f r) =
          ∑ r : Fin k with r ≤ i, f r.castSucc := fun i => by
      refine Finset.sum_nbij' (fun r => if h : r.val < k then ⟨r.val, h⟩ else i)
        Fin.castSucc ?_ ?_ ?_ ?_ ?_
      · intro r hr
        have hle : r.val ≤ i.val := (Finset.mem_filter.mp hr).2
        have hk : r.val < k := lt_of_le_of_lt hle i.isLt
        simp only [hk, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hle
      · intro r hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
      · intro r hr
        have hle : r.val ≤ i.val := (Finset.mem_filter.mp hr).2
        have hk : r.val < k := lt_of_le_of_lt hle i.isLt
        simp [hk]
      · intro r _
        simp [r.isLt]
      · intro r hr
        have hle : r.val ≤ i.val := (Finset.mem_filter.mp hr).2
        have hk : r.val < k := lt_of_le_of_lt hle i.isLt
        simp [hk]
    simp_rw [hprev, hprev_le]
    rw [ih (fun r => f r.castSucc) (fun r => hf r.castSucc)]
    have hlast_lt : (∑ r : Fin (k + 1) with r < Fin.last k, f r) = ∑ r : Fin k, f r.castSucc := by
      have hflt : (Finset.univ.filter fun r : Fin (k + 1) => r < Fin.last k) =
          Finset.univ.image Fin.castSucc := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h; exact ⟨⟨r.val, h⟩, Fin.ext rfl⟩
        · rintro ⟨s, rfl⟩; exact s.isLt
      rw [hflt, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective k h)]
    have hlast_le : (∑ r : Fin (k + 1) with r ≤ Fin.last k, f r) = ∑ r : Fin (k + 1), f r := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r
      simp [Fin.le_last]
    rw [hlast_lt, hlast_le]
    have h0le : (0 : ℝ) ≤ ∑ r : Fin k, f r.castSucc :=
      Finset.sum_nonneg fun r _ => hf r.castSucc
    have hle_tot : ∑ r : Fin k, f r.castSucc ≤ ∑ r : Fin (k + 1), f r := by
      rw [Fin.sum_univ_castSucc]
      linarith [hf (Fin.last k)]
    exact intervalOverlap_add_adjacent h0le hle_tot

/-- Work of sorted job `j` fractionally assigned to sorted machine `i` ([Lavi2007], Definition
12.4, p. 306): the overlap length of job `j`'s interval `[jobBefore p j, jobPrefix p j]` with
machine `i`'s capacity interval `[T_LB * speedBefore s i, T_LB * speedPrefix s i]`. -/
noncomputable def fracJobWork [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ)
    (j : Fin n) (i : Fin m) : ℝ :=
  let T := makespanLB p s
  intervalOverlap (jobBefore p j) (jobPrefix p j) (T * speedBefore s i) (T * speedPrefix s i)

theorem fracJobWork_nonneg [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ) (j : Fin n) (i : Fin m) :
    0 ≤ fracJobWork p s j i :=
  intervalOverlap_nonneg _ _ _ _

/-- Closed-form total fractional load of sorted machine `i` ([Lavi2007], Definition 12.4, p. 306):
`min (T_LB * s i) (max 0 (P - T_LB * speedBefore s i))`. -/
@[expose] noncomputable def fracLoadSorted [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ)
    (i : Fin m) : ℝ :=
  let T := makespanLB p s
  let P := ∑ j : Fin n, p j
  min (T * s i) (max 0 (P - T * speedBefore s i))

/-- Sum of `fracJobWork` over all jobs equals the closed-form `fracLoadSorted`. -/
theorem sum_fracJobWork_jobs [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (i : Fin m) :
    ∑ j : Fin n, fracJobWork p s j i = fracLoadSorted p s i := by
  set T := makespanLB p s
  have hT : 0 ≤ T := makespanLB_nonneg hp hs
  have hsymm : ∀ a b c d : ℝ, intervalOverlap a b c d = intervalOverlap c d a b := fun a b c d => by
    simp only [intervalOverlap, min_comm, max_comm]
  have hrew : ∑ j : Fin n, fracJobWork p s j i =
      ∑ j : Fin n, intervalOverlap (T * speedBefore s i) (T * speedPrefix s i)
        (∑ k : Fin n with k < j, p k) (∑ k : Fin n with k ≤ j, p k) :=
    Finset.sum_congr rfl fun j _ => hsymm _ _ _ _
  rw [hrew, sum_intervalOverlap_fin _ _ p hp]
  simp only [intervalOverlap, fracLoadSorted, T]
  have hC : 0 ≤ T * speedBefore s i := mul_nonneg hT (speedBefore_nonneg hs i)
  have hCD : T * speedPrefix s i = T * speedBefore s i + T * s i := by
    rw [speedPrefix_eq_speedBefore_add, mul_add]
  rw [max_eq_left hC, hCD]
  set C := T * speedBefore s i
  set cap := T * s i
  set P := ∑ j : Fin n, p j
  have hcap : 0 ≤ cap := mul_nonneg hT (hs i).le
  rcases le_total P C with hPC | hCP
  · have h1 : min (C + cap) P = P := min_eq_right (hPC.trans (by linarith))
    rw [h1, max_eq_left (sub_nonpos.mpr hPC), min_eq_right hcap]
  · rw [max_eq_right (sub_nonneg.mpr hCP)]
    rcases le_total P (C + cap) with hle | hge
    · rw [min_eq_right hle, max_eq_right (sub_nonneg.mpr hCP), min_eq_right (by linarith)]
    · rw [min_eq_left hge, show C + cap - C = cap by ring, max_eq_right hcap,
        min_eq_left (by linarith)]

private theorem exists_jobLB_minimizer [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ) (j : Fin n) :
    ∃ i : Fin m, p j / s i ≤ makespanLB p s ∧ jobPrefix p j / speedPrefix s i ≤ makespanLB p s := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun k : Fin m => max (p j / s k) (jobPrefix p j / speedPrefix s k))
  have hle : max (p j / s i) (jobPrefix p j / speedPrefix s i) ≤ makespanLB p s :=
    hi.symm.trans_le (jobLB_le_makespanLB p s j)
  exact ⟨i, (le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

/-- **Lemma 12.5 (part 1: total capacity suffices)** ([Lavi2007], §12.2.1, p. 307):
there is enough space to fractionally assign all jobs: `∑ j, p j ≤ T_LB * ∑ i, s i`, and every
job `j` is completely assigned (`∑ i, fracJobWork p s j i = p j`). -/
theorem sum_jobs_le_makespanLB_mul_sum_speeds [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) :
    ∑ j : Fin n, p j ≤ makespanLB p s * ∑ i : Fin m, s i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact mul_nonneg (makespanLB_nonneg hp hs) (Finset.sum_nonneg fun i _ => (hs i).le)
  · have : NeZero n := ⟨hn.ne'⟩
    let jLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    obtain ⟨i, _, hi⟩ := exists_jobLB_minimizer p s jLast
    have hpref : jobPrefix p jLast ≤ makespanLB p s * speedPrefix s i :=
      (div_le_iff₀ (speedPrefix_pos hs i)).mp hi
    rw [jobPrefix_last] at hpref
    refine hpref.trans (mul_le_mul_of_nonneg_left ?_ (makespanLB_nonneg hp hs))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun l _ _ => (hs l).le

/-- **Lemma 12.5 (part 1, per-job completeness)** ([Lavi2007], §12.2.1, p. 307):
for every sorted job `j`, the fractional work assigned across machines sums to `p j`. -/
theorem sum_fracJobWork_eq [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (j : Fin n) :
    ∑ i : Fin m, fracJobWork p s j i = p j := by
  set T := makespanLB p s
  have hT : 0 ≤ T := makespanLB_nonneg hp hs
  have hrew : ∑ i : Fin m, fracJobWork p s j i =
      ∑ i : Fin m, intervalOverlap (jobBefore p j) (jobPrefix p j)
        (∑ l : Fin m with l < i, T * s l) (∑ l : Fin m with l ≤ i, T * s l) :=
    Finset.sum_congr rfl fun i _ => by
      simp only [fracJobWork, speedBefore, speedPrefix, Finset.mul_sum, T]
  rw [hrew, sum_intervalOverlap_fin _ _ (fun l => T * s l) (fun l => mul_nonneg hT (hs l).le)]
  simp only [intervalOverlap, ← Finset.mul_sum]
  have hA0 : 0 ≤ jobBefore p j := jobBefore_nonneg hp j
  have hB_le : jobPrefix p j ≤ T * ∑ l : Fin m, s l :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => hp k).trans
      (sum_jobs_le_makespanLB_mul_sum_speeds hp hs)
  rw [min_eq_left hB_le, max_eq_left hA0, jobPrefix_eq_jobBefore_add, add_sub_cancel_left,
    max_eq_right (hp j)]

/-- **Lemma 12.5 (part 2: per-job makespan feasibility)** ([Lavi2007], §12.2.1, p. 307):
if sorted job `j` receives positive fractional work on sorted machine `i`, then
`p j / s i ≤ makespanLB p s`. -/
theorem job_div_speed_le_makespanLB_of_fracJobWork_pos [NeZero m] {p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (hs_anti : Antitone s)
    {j : Fin n} {i : Fin m} (hpos : 0 < fracJobWork p s j i) :
    p j / s i ≤ makespanLB p s := by
  set T := makespanLB p s
  have hT : 0 ≤ T := makespanLB_nonneg hp hs
  obtain ⟨ij, hij_p, hij_pref⟩ := exists_jobLB_minimizer p s j
  have hC_lt_B : T * speedBefore s i < jobPrefix p j := by
    simp only [fracJobWork, intervalOverlap, lt_max_iff, lt_self_iff_false, false_or,
      sub_pos] at hpos
    exact (le_max_right _ _).trans_lt (hpos.trans_le (min_le_left _ _))
  have hB_le : jobPrefix p j ≤ T * speedPrefix s ij :=
    (div_le_iff₀ (speedPrefix_pos hs ij)).mp hij_pref
  have hi_le : i ≤ ij := by
    by_contra hgt
    have hlt : ij < i := not_le.mp hgt
    have h1 : T * speedPrefix s ij ≤ T * speedBefore s i :=
      mul_le_mul_of_nonneg_left (speedBefore_le_speedPrefix_of_lt hs hlt) hT
    linarith
  exact (div_le_div_of_nonneg_left (hp j) (hs ij) (hs_anti hi_le)).trans hij_p

/-- Each job receives positive fractional work on at most two consecutive sorted machines:
if `fracJobWork p s j i₁ > 0` and `fracJobWork p s j i₂ > 0`, then `i₂.val ≤ i₁.val + 1`. -/
theorem fracJobWork_support_adjacent [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (hs_anti : Antitone s)
    {j : Fin n} {i₁ i₂ : Fin m} (h₁ : 0 < fracJobWork p s j i₁)
    (h₂ : 0 < fracJobWork p s j i₂) :
    i₂.val ≤ i₁.val + 1 := by
  by_contra hgt
  push Not at hgt
  set T := makespanLB p s
  have hT : 0 ≤ T := makespanLB_nonneg hp hs
  have hA_lt_D1 : jobBefore p j < T * speedPrefix s i₁ := by
    simp only [fracJobWork, intervalOverlap, lt_max_iff, lt_self_iff_false, false_or,
      sub_pos] at h₁
    exact (le_max_left _ _).trans_lt (h₁.trans_le (min_le_right _ _))
  have hC2_lt_B : T * speedBefore s i₂ < jobPrefix p j := by
    simp only [fracJobWork, intervalOverlap, lt_max_iff, lt_self_iff_false, false_or,
      sub_pos] at h₂
    exact (le_max_right _ _).trans_lt (h₂.trans_le (min_le_left _ _))
  let iMid : Fin m := ⟨i₁.val + 1, by omega⟩
  have h1mid : i₁ < iMid := by simp [iMid, Fin.lt_def]
  have hmid2 : iMid < i₂ := by simp [iMid, Fin.lt_def]; omega
  have hD1_le_Cmid : speedPrefix s i₁ ≤ speedBefore s iMid :=
    speedBefore_le_speedPrefix_of_lt hs h1mid
  have hDmid_le_C2 : speedPrefix s iMid ≤ speedBefore s i₂ :=
    speedBefore_le_speedPrefix_of_lt hs hmid2
  have hp_le_mid : p j ≤ T * s iMid := by
    have hdiv2 : p j / s i₂ ≤ T := job_div_speed_le_makespanLB_of_fracJobWork_pos hp hs hs_anti h₂
    have hdivM : p j / s iMid ≤ T :=
      (div_le_div_of_nonneg_left (hp j) (hs i₂) (hs_anti hmid2.le)).trans hdiv2
    exact (div_le_iff₀ (hs iMid)).mp hdivM
  have hchain : T * speedPrefix s i₁ + T * s iMid ≤ T * speedBefore s i₂ := by
    calc T * speedPrefix s i₁ + T * s iMid
      _ ≤ T * speedBefore s iMid + T * s iMid :=
          add_le_add_left (mul_le_mul_of_nonneg_left hD1_le_Cmid hT) _
      _ = T * speedPrefix s iMid := by rw [speedPrefix_eq_speedBefore_add, mul_add]
      _ ≤ T * speedBefore s i₂ := mul_le_mul_of_nonneg_left hDmid_le_C2 hT
  rw [jobPrefix_eq_jobBefore_add] at hC2_lt_B
  linarith

/-- Fractional work assigned to unsorted machine `i : M` on unit-cost profile `c : M → ℝ`
([Lavi2007], Definition 12.4, p. 306). -/
@[expose] noncomputable def fracWork {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] (w : J → ℝ) (c : M → ℝ) (i : M) : ℝ :=
  haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  let s : M → ℝ := fun k => (c k)⁻¹
  let eM := descOrderEquiv s
  fracLoadSorted (w ∘ descOrderEquiv w) (s ∘ eM) (eM.symm i)

theorem fracWork_nonneg {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {c : M → ℝ}
    (hc : c ∈ posCosts) (i : M) : 0 ≤ fracWork w c i := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  simp only [fracWork, fracLoadSorted]
  have hs : ∀ k : Fin (Fintype.card M),
      0 < (c (descOrderEquiv (fun r => (c r)⁻¹) k))⁻¹ := fun k => inv_pos.mpr (hc _)
  exact le_min (mul_nonneg (makespanLB_nonneg (fun j => hw _) hs) (hs _).le) (le_max_left 0 _)

/-- **Lemma 12.6** ([Lavi2007], §12.2.1, p. 307, correcting the printed speed-direction typo):
the fractional load `fracWork w` is antitone in each machine's unit cost `c i` (equivalently,
monotone nondecreasing in its speed `s i = 1 / c i`). -/
theorem fracWork_isAntitoneWork {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    IsAntitoneWork (fracWork (M := M) (J := J) w) := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  intro c hc i a ha b hb hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  set ca := Function.update c i a
  set cb := Function.update c i b
  have hca : ca ∈ posCosts := update_mem_posCosts hc i ha
  have hcb : cb ∈ posCosts := update_mem_posCosts hc i hb
  set sa : M → ℝ := fun k => (ca k)⁻¹
  set sb : M → ℝ := fun k => (cb k)⁻¹
  have hsa : ∀ k, 0 < sa k := fun k => inv_pos.mpr (hca k)
  have hsb : ∀ k, 0 < sb k := fun k => inv_pos.mpr (hcb k)
  have hsb_eq : sb = Function.update sa i b⁻¹ := by
    funext k
    rcases eq_or_ne k i with rfl | hne
    · simp [sa, sb, cb]
    · simp [sa, sb, ca, cb, Function.update_of_ne hne]
  have hlt_s : b⁻¹ < sa i := by
    simpa only [sa, ca, Function.update_self] using inv_strictAnti₀ ha hlt
  have hsb_le_sa : ∀ k, sb k ≤ sa k := fun k => by
    rw [hsb_eq]
    rcases eq_or_ne k i with rfl | hne
    · simpa only [Function.update_self] using hlt_s.le
    · simp [Function.update_of_ne hne]
  set α : ℝ := a / b
  have hα_pos : 0 < α := div_pos ha hb
  have hα_lt_one : α < 1 := (div_lt_one hb).mpr hlt
  have hα_mul : ∀ k, α * sa k ≤ sb k := fun k => by
    rw [hsb_eq]
    rcases eq_or_ne k i with rfl | hne
    · simp only [Function.update_self, sa, ca, α]
      field_simp [ha.ne', hb.ne']
      exact le_rfl
    · simp only [Function.update_of_ne hne]
      exact mul_le_of_le_one_left (hsa k).le hα_lt_one.le
  set p := w ∘ descOrderEquiv w
  have hp : ∀ j, 0 ≤ p j := fun j => hw _
  set ea := descOrderEquiv sa
  set eb := descOrderEquiv sb
  set Ta := makespanLB p (sa ∘ ea)
  set Tb := makespanLB p (sb ∘ eb)
  -- Key two-sided bound on `Tb`: `Ta ≤ Tb ≤ Ta / α = (b / a) * Ta`.
  have hTa_le_Tb : Ta ≤ Tb := by
    refine makespanLB_anti_of_le hp (fun k => hsb (eb k)) ?_
    intro k
    exact descOrderEquiv_mono_of_le hsb_le_sa k
  have hTb_le : Tb ≤ Ta / α := by
    have hscaled : makespanLB p (fun k => α * sa (ea k)) = Ta / α :=
      makespanLB_const_mul p (sa ∘ ea) hα_pos
    rw [← hscaled]
    refine makespanLB_anti_of_le hp (fun k => mul_pos hα_pos (hsa (ea k))) ?_
    intro k
    have hmono := descOrderEquiv_mono_of_le hα_mul k
    rw [descOrderEquiv_const_mul sa hα_pos] at hmono
    exact hmono
  -- Prefix stability: `eb` matches `ea` on all ranks `< ea.symm i`, and `ea.symm i ≤ eb.symm i`.
  obtain ⟨hpref_eq, hrank_le⟩ := descOrderEquiv_update_prefix_eq hlt_s
  have hpref_eq' : ∀ k : Fin (Fintype.card M), k < ea.symm i → eb k = ea k := by
    simpa only [ea, eb, hsb_eq] using hpref_eq
  have hrank_le' : ea.symm i ≤ eb.symm i := by
    simpa only [ea, eb, hsb_eq] using hrank_le
  -- Bound `Tb * sb i ≤ Ta * sa i` and
  -- `Ta * speedBefore (sa ∘ ea) (ea.symm i) ≤ Tb * speedBefore (sb ∘ eb) (eb.symm i)`.
  have hcap_le : Tb * (sb ∘ eb) (eb.symm i) ≤ Ta * (sa ∘ ea) (ea.symm i) := by
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    have hsbi : sb i = α * sa i := by
      simp only [sa, sb, ca, cb, Function.update_self, α]
      field_simp [ha.ne', hb.ne']
    rw [hsbi]
    calc Tb * (α * sa i)
      _ ≤ (Ta / α) * (α * sa i) := mul_le_mul_of_nonneg_right hTb_le (mul_pos hα_pos (hsa i)).le
      _ = Ta * sa i := by field_simp [hα_pos.ne']
  have hbefore_le : Ta * speedBefore (sa ∘ ea) (ea.symm i) ≤
      Tb * speedBefore (sb ∘ eb) (eb.symm i) := by
    have hsum_le : speedBefore (sa ∘ ea) (ea.symm i) ≤ speedBefore (sb ∘ eb) (eb.symm i) := by
      simp only [speedBefore]
      calc ∑ l : Fin (Fintype.card M) with l < ea.symm i, (sa ∘ ea) l
        _ = ∑ l : Fin (Fintype.card M) with l < ea.symm i, (sb ∘ eb) l := by
            refine Finset.sum_congr rfl fun l hl => ?_
            have hlt_l : l < ea.symm i := (Finset.mem_filter.mp hl).2
            have hne_i : ea l ≠ i := fun h => by
              have : l = ea.symm i := by rw [← h, ea.symm_apply_apply]
              exact hlt_l.ne this
            simp only [Function.comp_apply, hpref_eq' l hlt_l, hsb_eq, Function.update_of_ne hne_i]
        _ ≤ ∑ l : Fin (Fintype.card M) with l < eb.symm i, (sb ∘ eb) l :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun l hl => Finset.mem_filter.mpr
                ⟨Finset.mem_univ l, lt_of_lt_of_le (Finset.mem_filter.mp hl).2 hrank_le'⟩)
              (fun l _ _ => (hsb (eb l)).le)
    calc Ta * speedBefore (sa ∘ ea) (ea.symm i)
      _ ≤ Tb * speedBefore (sa ∘ ea) (ea.symm i) :=
          mul_le_mul_of_nonneg_right hTa_le_Tb (speedBefore_nonneg (fun k => hsa (ea k)) _)
      _ ≤ Tb * speedBefore (sb ∘ eb) (eb.symm i) :=
          mul_le_mul_of_nonneg_left hsum_le (makespanLB_nonneg hp (fun k => hsb (eb k)))
  change fracLoadSorted p (sb ∘ eb) (eb.symm i) ≤ fracLoadSorted p (sa ∘ ea) (ea.symm i)
  simp only [fracLoadSorted]
  exact min_le_min hcap_le (max_le_max_left 0 (sub_le_sub_left hbefore_le _))

private theorem jobPrefix_max_pos_eq {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hne : (Finset.univ.filter fun j : Fin n => 0 < p j).Nonempty) :
    ∑ j : Fin n, p j = jobPrefix p ((Finset.univ.filter fun j : Fin n => 0 < p j).max' hne) := by
  set posJobs := Finset.univ.filter fun j : Fin n => 0 < p j
  set jStar := posJobs.max' hne
  rw [jobPrefix]
  refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro j _ hj
  have hgt : jStar < j := not_le.mp fun hle =>
    hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)
  by_contra hne0
  have hmem : j ∈ posJobs := Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hp j).lt_of_ne' hne0⟩
  exact (lt_of_lt_of_le hgt (posJobs.le_max' j hmem)).ne rfl

private theorem hasIntegrableTail_of_antitone_of_eventually_zero {M : Type*} [DecidableEq M]
    {q : (M → ℝ) → M → ℝ} (hanti : IsAntitoneWork q)
    (hzero : ∀ c ∈ posCosts, ∀ i : M, ∃ C : ℝ, ∀ x : ℝ, C < x → q (Function.update c i x) i = 0) :
    HasIntegrableTail q := by
  intro c hc i a ha
  obtain ⟨C, hC⟩ := hzero c hc i
  have haB : a ≤ max a C := le_max_left a C
  have hIoc : IntegrableOn (fun x => q (Function.update c i x) i)
      (Set.Ioc a (max a C)) volume :=
    ((hanti c hc i).mono fun _ ht =>
      ha.trans_le (Set.uIcc_of_le haB ▸ ht).1).intervalIntegrable.1
  exact Set.Ioc_union_Ioi_eq_Ioi haB ▸ hIoc.union
    ((integrableOn_zero (μ := volume) (s := Set.Ioi (max a C))).congr_fun
      (fun x hx => (hC x ((le_max_right a C).trans_lt hx)).symm) measurableSet_Ioi)

/-- With at least two machines (`[Nontrivial M]`), `fracWork w` assigns zero load to machine `i`
whenever `c i` is sufficiently large. -/
theorem fracWork_eq_zero_of_large_cost {M J : Type*} [Fintype M] [LinearOrder M] [Nontrivial M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {c : M → ℝ}
    (hc : c ∈ posCosts) (i : M) :
    ∃ C : ℝ, ∀ x : ℝ, C < x → fracWork w (Function.update c i x) i = 0 := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨k₀, hk₀⟩ := exists_ne i
  set p := w ∘ descOrderEquiv w
  have hp : ∀ j, 0 ≤ p j := fun j => hw _
  let posJobs : Finset (Fin (Fintype.card J)) := Finset.univ.filter fun j => 0 < p j
  by_cases hne : posJobs.Nonempty
  · let jStar : Fin (Fintype.card J) := posJobs.max' hne
    have hjStar_pos : 0 < p jStar := (Finset.mem_filter.mp (posJobs.max'_mem hne)).2
    have hP_eq : ∑ j : Fin (Fintype.card J), p j = jobPrefix p jStar := jobPrefix_max_pos_eq hp hne
    let cMax : ℝ := Finset.univ.sup' Finset.univ_nonempty c
    have hcMax_pos : 0 < cMax := (hc i).trans_le (Finset.le_sup' c (Finset.mem_univ i))
    let P : ℝ := ∑ j : Fin (Fintype.card J), p j
    let T0 : ℝ := max (p jStar * cMax) (P * c k₀)
    let C : ℝ := max cMax (T0 / p jStar)
    refine ⟨C, fun x hx => ?_⟩
    have hx_gt_cMax : cMax < x := (le_max_left _ _).trans_lt hx
    have hx_pos : 0 < x := hcMax_pos.trans hx_gt_cMax
    have hx_gt_T0 : T0 < p jStar * x := by
      have h := (div_lt_iff₀ hjStar_pos).mp ((le_max_right _ _).trans_lt hx)
      linarith
    set cx := Function.update c i x
    have hcx : cx ∈ posCosts := update_mem_posCosts hc i hx_pos
    set sx : M → ℝ := fun r => (cx r)⁻¹
    have hsx : ∀ r, 0 < sx r := fun r => inv_pos.mpr (hcx r)
    set eM := descOrderEquiv sx
    -- Machine `i` is strictly the slowest machine, so `eM.symm i = Fin.last _`.
    have hi_slow : ∀ r : M, r ≠ i → sx i < sx r := fun r hr => by
      simp only [sx, cx, Function.update_self, Function.update_of_ne hr]
      exact inv_strictAnti₀ (hc r) ((Finset.le_sup' c (Finset.mem_univ r)).trans_lt hx_gt_cMax)
    have hrank_last : ∀ r : Fin (Fintype.card M), r ≠ eM.symm i → r < eM.symm i := fun r hr => by
      have hne_i : eM r ≠ i := fun h => hr (by rw [← h, eM.symm_apply_apply])
      have hle : r ≤ eM.symm i := by
        rw [le_iff_descRel sx r (eM.symm i), Equiv.apply_symm_apply]
        exact Or.inl (hi_slow (eM r) hne_i)
      exact hle.lt_of_ne hr
    -- Since `p jStar / sx i = p jStar * x > T0 ≥ jobLB p (sx ∘ eM) jStar`, the minimizer `rMin`
    -- of `jobLB` at `jStar` cannot be `eM.symm i`, hence `rMin < eM.symm i`!
    have hjobLB_le_T0 : jobLB p (sx ∘ eM) jStar ≤ T0 := by
      let rk : Fin (Fintype.card M) := eM.symm k₀
      refine (Finset.inf'_le _ (Finset.mem_univ rk)).trans (max_le ?_ ?_)
      · simp only [Function.comp_apply, Equiv.apply_symm_apply, sx, cx,
          Function.update_of_ne hk₀, div_inv_eq_mul, rk]
        exact (mul_le_mul_of_nonneg_left (Finset.le_sup' c (Finset.mem_univ k₀))
          hjStar_pos.le).trans (le_max_left _ _)
      · have hsp_ge : (c k₀)⁻¹ ≤ speedPrefix (sx ∘ eM) rk := by
          rw [speedPrefix]
          have hmem : rk ∈ Finset.univ.filter fun l : Fin (Fintype.card M) => l ≤ rk :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ rk, le_rfl⟩
          have hle := Finset.single_le_sum (fun l _ => (hsx (eM l)).le) hmem
          simpa only [Function.comp_apply, Equiv.apply_symm_apply, sx, cx,
            Function.update_of_ne hk₀, rk] using hle
        have h1 : jobPrefix p jStar / speedPrefix (sx ∘ eM) rk ≤ P * c k₀ := by
          rw [← hP_eq]
          calc P / speedPrefix (sx ∘ eM) rk
            _ ≤ P / (c k₀)⁻¹ := div_le_div_of_nonneg_left (Finset.sum_nonneg fun j _ => hp j)
                (inv_pos.mpr (hc k₀)) hsp_ge
            _ = P * c k₀ := div_inv_eq_mul P (c k₀)
        exact h1.trans (le_max_right _ _)
    obtain ⟨rMin, -, hrMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun r : Fin (Fintype.card M) =>
        max (p jStar / (sx ∘ eM) r) (jobPrefix p jStar / speedPrefix (sx ∘ eM) r))
    have hrMin_le_T0 :
        max (p jStar / (sx ∘ eM) rMin) (jobPrefix p jStar / speedPrefix (sx ∘ eM) rMin) ≤ T0 :=
      hrMin.symm.trans_le hjobLB_le_T0
    have hrMin_ne : rMin ≠ eM.symm i := by
      intro heq
      have h1 : p jStar / (sx ∘ eM) rMin ≤ T0 := (le_max_left _ _).trans hrMin_le_T0
      rw [heq] at h1
      simp only [Function.comp_apply, Equiv.apply_symm_apply, sx, cx, Function.update_self,
        div_inv_eq_mul] at h1
      linarith
    have hrMin_lt : rMin < eM.symm i := hrank_last rMin hrMin_ne
    have hP_le_before : P ≤ makespanLB p (sx ∘ eM) * speedBefore (sx ∘ eM) (eM.symm i) := by
      have h1 : jobPrefix p jStar / speedPrefix (sx ∘ eM) rMin ≤ makespanLB p (sx ∘ eM) :=
        (le_max_right _ _).trans (hrMin.symm.trans_le (jobLB_le_makespanLB p (sx ∘ eM) jStar))
      have h2 : P ≤ makespanLB p (sx ∘ eM) * speedPrefix (sx ∘ eM) rMin := by
        dsimp only [P]
        rw [hP_eq]
        exact (div_le_iff₀ (speedPrefix_pos (fun r => hsx (eM r)) rMin)).mp h1
      exact h2.trans (mul_le_mul_of_nonneg_left
        (speedBefore_le_speedPrefix_of_lt (fun r => hsx (eM r)) hrMin_lt)
        (makespanLB_nonneg hp (fun r => hsx (eM r))))
    change fracLoadSorted p (sx ∘ eM) (eM.symm i) = 0
    simp only [fracLoadSorted]
    have hmax0 : max 0 (P - makespanLB p (sx ∘ eM) * speedBefore (sx ∘ eM) (eM.symm i)) = 0 :=
      max_eq_left (sub_nonpos.mpr hP_le_before)
    have hTsi : 0 ≤ makespanLB p (sx ∘ eM) * (sx ∘ eM) (eM.symm i) :=
      mul_nonneg (makespanLB_nonneg hp (fun r => hsx (eM r))) (hsx _).le
    rw [show (∑ j : Fin (Fintype.card J), p j) = P from rfl, hmax0, min_eq_right hTsi]
  · refine ⟨0, fun x hx => ?_⟩
    have hcx : Function.update c i x ∈ posCosts := update_mem_posCosts hc i hx
    set sx : M → ℝ := fun r => (Function.update c i x r)⁻¹
    have hsx : ∀ r, 0 < sx r := fun r => inv_pos.mpr (hcx r)
    set eM := descOrderEquiv sx
    have hp0 : ∀ j, p j = 0 := fun j => le_antisymm
      (not_lt.mp fun hpos => hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩⟩) (hp j)
    have hP0 : ∑ j : Fin (Fintype.card J), p j = 0 := Finset.sum_eq_zero fun j _ => hp0 j
    have hT0 : makespanLB p (sx ∘ eM) = 0 := by
      refine le_antisymm ?_ (makespanLB_nonneg hp fun r => hsx (eM r))
      simp only [makespanLB]
      split_ifs with hneJ
      · refine Finset.sup'_le _ _ fun j _ => ?_
        refine (Finset.inf'_le _ (Finset.mem_univ ⟨0, Fintype.card_pos⟩)).trans ?_
        simp [jobPrefix, hp0]
      · exact le_rfl
    change fracLoadSorted p (sx ∘ eM) (eM.symm i) = 0
    simp [fracLoadSorted, hP0, hT0]

/-- With at least two machines (`[Nontrivial M]`), `fracWork w` has an integrable tail on every
`(a, ∞)`. -/
theorem fracWork_hasIntegrableTail {M J : Type*} [Fintype M] [LinearOrder M] [Nontrivial M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    HasIntegrableTail (fracWork (M := M) (J := J) w) :=
  hasIntegrableTail_of_antitone_of_eventually_zero (fracWork_isAntitoneWork hw)
    fun _ hc i => fracWork_eq_zero_of_large_cost hw hc i

end FractionalAllocation

/-! ### Coupled Uniform-Threshold Randomized Rounding (Def. 12.7, Thm. 12.8) and Exercise 12.3 -/

section CoupledRounding

variable {m n : ℕ}

/-- The earliest sorted machine receiving positive fractional work from job `j` (or machine `0` if
`p j = 0` or no such machine exists). -/
private noncomputable def firstFracMachine [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ)
    (j : Fin n) : Fin m := by
  classical
  exact if h : (Finset.univ.filter fun i : Fin m => 0 < fracJobWork p s j i).Nonempty then
    (Finset.univ.filter fun i : Fin m => 0 < fracJobWork p s j i).min' h
  else ⟨0, NeZero.pos m⟩

private theorem firstFracMachine_spec [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) {j : Fin n} (hpj : 0 < p j) :
    0 < fracJobWork p s j (firstFracMachine p s j) ∧
      ∀ i : Fin m, 0 < fracJobWork p s j i → firstFracMachine p s j ≤ i := by
  classical
  have hne : (Finset.univ.filter fun i : Fin m => 0 < fracJobWork p s j i).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall0 : ∀ i : Fin m, fracJobWork p s j i = 0 := fun i => by
      have hnot : i ∉ Finset.univ.filter fun k : Fin m => 0 < fracJobWork p s j k := by
        rw [hempty]; exact Finset.notMem_empty i
      exact le_antisymm (not_lt.mp (by simpa using hnot)) (fracJobWork_nonneg p s j i)
    have hsum := sum_fracJobWork_eq hp hs j
    simp [hall0] at hsum
    linarith
  simp only [firstFracMachine, hne, ↓reduceDIte]
  exact ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hne)).2,
    fun i hi => Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩

/-- Fraction of job `j` placed on its first machine `firstFracMachine p s j` (`1` if `p j = 0`). -/
private noncomputable def firstFracRatio [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ)
    (j : Fin n) : ℝ :=
  if p j = 0 then 1 else fracJobWork p s j (firstFracMachine p s j) / p j

/-- Coupled threshold rounding on sorted jobs and machines ([Lavi2007], Definition 12.7, p. 307):
for threshold `α ∈ [0, 1]`, job `j` goes to `i₀ = firstFracMachine p s j` if `α ≤ firstFracRatio`,
and otherwise to `i₀ + 1` (which exists whenever `firstFracRatio < 1`). -/
noncomputable def coupledRoundSorted [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ)
    (α : ℝ) (j : Fin n) : Fin m :=
  let i₀ := firstFracMachine p s j
  if α ≤ firstFracRatio p s j then i₀
  else if h : i₀.val + 1 < m then ⟨i₀.val + 1, h⟩ else i₀

private theorem fracJobWork_eq_zero_of_ne_pair [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (hs_anti : Antitone s) {j : Fin n} (hpj : 0 < p j)
    {i : Fin m} (h1 : i ≠ firstFracMachine p s j)
    (h2 : i.val ≠ (firstFracMachine p s j).val + 1) :
    fracJobWork p s j i = 0 := by
  by_contra hne0
  have hpos : 0 < fracJobWork p s j i := (fracJobWork_nonneg p s j i).lt_of_ne' hne0
  obtain ⟨hfirst_pos, hfirst_min⟩ := firstFracMachine_spec hp hs hpj
  have hle := hfirst_min i hpos
  have hadj := fracJobWork_support_adjacent hp hs hs_anti hfirst_pos hpos
  have hval_ne : i.val ≠ (firstFracMachine p s j).val := fun hv => h1 (Fin.ext hv)
  have hle_val : (firstFracMachine p s j).val ≤ i.val := hle
  omega

private theorem firstFracRatio_mem_Ioc [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) {j : Fin n} (hpj : 0 < p j) :
    0 < firstFracRatio p s j ∧ firstFracRatio p s j ≤ 1 := by
  obtain ⟨hpos, _⟩ := firstFracMachine_spec hp hs hpj
  simp only [firstFracRatio, hpj.ne', ↓reduceIte]
  refine ⟨div_pos hpos hpj, (div_le_one hpj).mpr ?_⟩
  calc fracJobWork p s j (firstFracMachine p s j)
    _ ≤ ∑ i : Fin m, fracJobWork p s j i :=
        Finset.single_le_sum (fun i _ => fracJobWork_nonneg p s j i) (Finset.mem_univ _)
    _ = p j := sum_fracJobWork_eq hp hs j

private theorem firstFracMachine_succ_lt_of_ratio_lt_one [NeZero m] {p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (hs_anti : Antitone s)
    {j : Fin n} (hpj : 0 < p j) (hlt : firstFracRatio p s j < 1) :
    ∃ h : (firstFracMachine p s j).val + 1 < m,
      fracJobWork p s j ⟨(firstFracMachine p s j).val + 1, h⟩ =
        p j - fracJobWork p s j (firstFracMachine p s j) := by
  set i₀ := firstFracMachine p s j
  have hlt_work : fracJobWork p s j i₀ < p j := by
    simp only [firstFracRatio, hpj.ne', ↓reduceIte] at hlt
    exact (div_lt_one hpj).mp hlt
  have hex : ∃ i : Fin m, i ≠ i₀ ∧ 0 < fracJobWork p s j i := by
    by_contra hall
    push Not at hall
    have hsum : ∑ i : Fin m, fracJobWork p s j i = fracJobWork p s j i₀ :=
      Finset.sum_eq_single i₀
        (fun i _ hi => le_antisymm (hall i hi) (fracJobWork_nonneg p s j i))
        (fun h => (h (Finset.mem_univ i₀)).elim)
    rw [sum_fracJobWork_eq hp hs j] at hsum
    linarith
  obtain ⟨i₁, hi₁_ne, hi₁_pos⟩ := hex
  obtain ⟨hfirst_pos, hfirst_min⟩ := firstFracMachine_spec hp hs hpj
  have hle := hfirst_min i₁ hi₁_pos
  have hadj := fracJobWork_support_adjacent hp hs hs_anti hfirst_pos hi₁_pos
  have hi₁_val : i₁.val = i₀.val + 1 := by
    have hne : i₁.val ≠ i₀.val := fun hv => hi₁_ne (Fin.ext hv)
    have hle_val : i₀.val ≤ i₁.val := hle
    omega
  have hlt_m : i₀.val + 1 < m := hi₁_val ▸ i₁.isLt
  refine ⟨hlt_m, ?_⟩
  let iNext : Fin m := ⟨i₀.val + 1, hlt_m⟩
  have hne_pair : i₀ ≠ iNext := fun h => by
    have := congrArg Fin.val h; simp [iNext] at this
  have hsum := sum_fracJobWork_eq hp hs j
  have htwo : ∑ i : Fin m, fracJobWork p s j i =
      fracJobWork p s j i₀ + fracJobWork p s j iNext := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i₀, iNext} : Finset (Fin m))),
      Finset.sum_pair hne_pair]
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact fracJobWork_eq_zero_of_ne_pair hp hs hs_anti hpj hi.1
      (fun hv => hi.2 (Fin.ext hv))
  linarith

/-- Key ex-post bound of **Theorem 12.8** ([Lavi2007], pp. 307–308): for every threshold
`α ∈ [0, 1]` and every sorted machine `i`, the rounded work on `i` is at most
`2 * makespanLB p s * s i`. -/
theorem coupledRoundSorted_work_le [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (hs_anti : Antitone s)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (i : Fin m) :
    (∑ j : Fin n with coupledRoundSorted p s α j = i, p j) ≤ 2 * makespanLB p s * s i := by
  set T := makespanLB p s
  have hT : 0 ≤ T := makespanLB_nonneg hp hs
  -- Partition assigned jobs with `p j > 0` into:
  --  (1) internal jobs: `fracJobWork p s j i = p j` (zero rounding excess)
  --  (2) left-split jobs: `firstFracMachine p s j + 1 = i` (at most one, straddling `C i`)
  --  (3) right-split jobs: `firstFracMachine p s j = i` and `fracJobWork < p j` (at most one)
  let assigned : Finset (Fin n) :=
    Finset.univ.filter fun j => coupledRoundSorted p s α j = i ∧ 0 < p j
  let leftSplit : Finset (Fin n) :=
    assigned.filter fun j => (firstFracMachine p s j).val + 1 = i.val
  let rightSplit : Finset (Fin n) :=
    assigned.filter fun j => firstFracMachine p s j = i ∧ fracJobWork p s j i < p j
  have hsum_eq : (∑ j : Fin n with coupledRoundSorted p s α j = i, p j) =
      ∑ j ∈ assigned, p j := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
    · intro j hj1 hj2
      have hassign := (Finset.mem_filter.mp hj1).2
      have hnot : ¬ 0 < p j := fun hpos =>
        hj2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hassign, hpos⟩)
      exact le_antisymm (not_lt.mp hnot) (hp j)
  -- Every job `j ∈ assigned` has its rounding excess accounted for by `leftSplit` or `rightSplit`.
  have hpoint : ∀ j ∈ assigned,
      p j - fracJobWork p s j i ≤
        (if j ∈ leftSplit then α * (T * s i) else 0) +
        (if j ∈ rightSplit then (1 - α) * (T * s i) else 0) := by
    intro j hj
    obtain ⟨hassign, hpj⟩ := (Finset.mem_filter.mp hj).2
    have hsub : 0 ≤ p j - fracJobWork p s j i := by
      have := Finset.single_le_sum (fun k _ => fracJobWork_nonneg p s j k) (Finset.mem_univ i)
      rw [sum_fracJobWork_eq hp hs j] at this
      linarith
    set i₀ := firstFracMachine p s j
    by_cases hcond : α ≤ firstFracRatio p s j
    · -- Assigned to `i₀`, so `i₀ = i`.
      have hi₀_eq : i₀ = i := by
        simpa only [coupledRoundSorted, hcond, ↓reduceIte, i₀] using hassign
      by_cases hlt : fracJobWork p s j i < p j
      · have hjR : j ∈ rightSplit :=
          Finset.mem_filter.mpr ⟨hj, hi₀_eq, hlt⟩
        have hnotL : j ∉ leftSplit := by
          intro hL
          have hv := (Finset.mem_filter.mp hL).2
          have hi₀_val : (firstFracMachine p s j).val = i.val := congrArg Fin.val hi₀_eq
          omega
        simp only [hnotL, hjR, ↓reduceIte, zero_add]
        have hf_ge : α * p j ≤ fracJobWork p s j i := by
          simp only [firstFracRatio, hpj.ne', ↓reduceIte] at hcond
          rw [show firstFracMachine p s j = i from hi₀_eq] at hcond
          exact (le_div_iff₀ hpj).mp hcond
        have hp_le : p j ≤ T * s i := by
          have hpos : 0 < fracJobWork p s j i := hi₀_eq ▸ (firstFracMachine_spec hp hs hpj).1
          exact (div_le_iff₀ (hs i)).mp
            (job_div_speed_le_makespanLB_of_fracJobWork_pos hp hs hs_anti hpos)
        nlinarith
      · have heq : fracJobWork p s j i = p j := by
          have := Finset.single_le_sum (fun k _ => fracJobWork_nonneg p s j k) (Finset.mem_univ i)
          rw [sum_fracJobWork_eq hp hs j] at this
          linarith
        rw [heq, sub_self]
        have hTsi : 0 ≤ T * s i := mul_nonneg hT (hs i).le
        have h1 : 0 ≤ (if j ∈ leftSplit then α * (T * s i) else 0) := by
          split_ifs
          · exact mul_nonneg hα0 hTsi
          · exact le_rfl
        have h2 : 0 ≤ (if j ∈ rightSplit then (1 - α) * (T * s i) else 0) := by
          split_ifs
          · exact mul_nonneg (sub_nonneg.mpr hα1) hTsi
          · exact le_rfl
        linarith
    · -- Assigned to `i₀ + 1`, since `firstFracRatio p s j < α ≤ 1`.
      have hrat_lt : firstFracRatio p s j < 1 := lt_of_lt_of_le (not_le.mp hcond) hα1
      obtain ⟨hlt_m, hnext_work⟩ :=
        firstFracMachine_succ_lt_of_ratio_lt_one hp hs hs_anti hpj hrat_lt
      have hi_eq : (⟨i₀.val + 1, hlt_m⟩ : Fin m) = i := by
        simpa only [coupledRoundSorted, hcond, hlt_m, ↓reduceIte, ↓reduceDIte, i₀] using hassign
      have hi_val : i₀.val + 1 = i.val := congrArg Fin.val hi_eq
      have hjL : j ∈ leftSplit := Finset.mem_filter.mpr ⟨hj, hi_val⟩
      have hnotR : j ∉ rightSplit := by
        intro hR
        have := congrArg Fin.val (Finset.mem_filter.mp hR).2.1
        omega
      simp only [hjL, hnotR, ↓reduceIte, add_zero]
      have hwork_i : fracJobWork p s j i = p j - fracJobWork p s j i₀ := hi_eq ▸ hnext_work
      have hf_lt : fracJobWork p s j i₀ < α * p j := by
        have hlt_a := not_le.mp hcond
        simp only [firstFracRatio, hpj.ne', ↓reduceIte] at hlt_a
        exact (div_lt_iff₀ hpj).mp hlt_a
      have hwork_i_pos : 0 < fracJobWork p s j i := by
        rw [hwork_i]
        have := (div_lt_one hpj).mp
          (by simpa only [firstFracRatio, hpj.ne', ↓reduceIte] using hrat_lt)
        linarith
      have hp_le : p j ≤ T * s i :=
        (div_le_iff₀ (hs i)).mp
          (job_div_speed_le_makespanLB_of_fracJobWork_pos hp hs hs_anti hwork_i_pos)
      rw [hwork_i]
      nlinarith
  -- At most one job's open interval `(jobBefore p j, jobPrefix p j)` can contain a point `x`.
  have hcard_straddle : ∀ (S : Finset (Fin n)) (x : ℝ),
      (∀ j ∈ S, jobBefore p j < x ∧ x < jobPrefix p j) → S.card ≤ 1 := by
    intro S x hx
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
    obtain ⟨hA1, hB1⟩ := hx j₁ hj₁
    obtain ⟨hA2, hB2⟩ := hx j₂ hj₂
    by_contra hne
    have hstep : ∀ a b : Fin n, a < b → jobPrefix p a ≤ jobBefore p b := fun a b hab =>
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => Finset.mem_filter.mpr
          ⟨Finset.mem_univ k, lt_of_le_of_lt (Finset.mem_filter.mp hk).2 hab⟩)
        (fun k _ _ => hp k)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hstep j₁ j₂ hlt]
    · linarith [hstep j₂ j₁ hgt]
  -- At most one job lies in `leftSplit` (any such job strictly straddles `T * speedBefore s i`).
  have hcardL : leftSplit.card ≤ 1 := by
    refine hcard_straddle leftSplit (T * speedBefore s i) fun j hj => ?_
    have hjA := Finset.mem_filter.mp hj
    have hpj : 0 < p j := (Finset.mem_filter.mp hjA.1).2.2
    have hval : (firstFracMachine p s j).val + 1 = i.val := hjA.2
    have hfirst_pos := (firstFracMachine_spec hp hs hpj).1
    have hD0 : T * speedPrefix s (firstFracMachine p s j) = T * speedBefore s i := by
      congr 1
      have hlt : (firstFracMachine p s j).val + 1 < m := hval ▸ i.isLt
      have := speedBefore_succ_eq (s := s) hlt
      have hi_eq : (⟨(firstFracMachine p s j).val + 1, hlt⟩ : Fin m) = i := Fin.ext hval
      rw [hi_eq] at this
      exact this.symm
    have hA_lt : jobBefore p j < T * speedBefore s i := by
      rw [← hD0]
      simp only [fracJobWork, intervalOverlap, lt_max_iff, lt_self_iff_false, false_or,
        sub_pos] at hfirst_pos
      exact (le_max_left _ _).trans_lt (hfirst_pos.trans_le (min_le_right _ _))
    have hcond : ¬ α ≤ firstFracRatio p s j := by
      intro hc
      have hassign := (Finset.mem_filter.mp hjA.1).2.1
      simp only [coupledRoundSorted, hc, ↓reduceIte] at hassign
      have := congrArg Fin.val hassign; omega
    have hrat_lt : firstFracRatio p s j < 1 := lt_of_lt_of_le (not_le.mp hcond) hα1
    obtain ⟨hlt_m, hnext_work⟩ :=
      firstFracMachine_succ_lt_of_ratio_lt_one hp hs hs_anti hpj hrat_lt
    have hi_eq : (⟨(firstFracMachine p s j).val + 1, hlt_m⟩ : Fin m) = i := Fin.ext hval
    have hpos_i : 0 < fracJobWork p s j i := by
      rw [← hi_eq, hnext_work]
      have := (div_lt_one hpj).mp
        (by simpa only [firstFracRatio, hpj.ne', ↓reduceIte] using hrat_lt)
      linarith
    have hC_lt : T * speedBefore s i < jobPrefix p j := by
      simp only [fracJobWork, intervalOverlap, lt_max_iff, lt_self_iff_false, false_or,
        sub_pos] at hpos_i
      exact (le_max_right _ _).trans_lt (hpos_i.trans_le (min_le_left _ _))
    exact ⟨hA_lt, hC_lt⟩
  -- At most one job lies in `rightSplit` (any such job strictly straddles `T * speedPrefix s i`).
  have hcardR : rightSplit.card ≤ 1 := by
    refine hcard_straddle rightSplit (T * speedPrefix s i) fun j hj => ?_
    have hjA := Finset.mem_filter.mp hj
    have hpj : 0 < p j := (Finset.mem_filter.mp hjA.1).2.2
    have hi₀_eq : firstFracMachine p s j = i := hjA.2.1
    have hlt_work : fracJobWork p s j i < p j := hjA.2.2
    have hpos_i : 0 < fracJobWork p s j i := hi₀_eq ▸ (firstFracMachine_spec hp hs hpj).1
    have hA_lt : jobBefore p j < T * speedPrefix s i := by
      simp only [fracJobWork, intervalOverlap, lt_max_iff, lt_self_iff_false, false_or,
        sub_pos] at hpos_i
      exact (le_max_left _ _).trans_lt (hpos_i.trans_le (min_le_right _ _))
    have hrat_lt : firstFracRatio p s j < 1 := by
      simp only [firstFracRatio, hpj.ne', ↓reduceIte, hi₀_eq]
      exact (div_lt_one hpj).mpr hlt_work
    obtain ⟨hlt_m, hnext_work⟩ :=
      firstFracMachine_succ_lt_of_ratio_lt_one hp hs hs_anti hpj hrat_lt
    have hpos_next : 0 < fracJobWork p s j ⟨i.val + 1, hi₀_eq ▸ hlt_m⟩ := by
      have hEq : (⟨(firstFracMachine p s j).val + 1, hlt_m⟩ : Fin m) =
          ⟨i.val + 1, hi₀_eq ▸ hlt_m⟩ := Fin.ext (by simp [hi₀_eq])
      rw [← hEq, hnext_work, hi₀_eq]
      linarith
    have hD_lt : T * speedPrefix s i < jobPrefix p j := by
      have hsb : speedBefore s ⟨i.val + 1, hi₀_eq ▸ hlt_m⟩ = speedPrefix s i :=
        speedBefore_succ_eq (hi₀_eq ▸ hlt_m)
      simp only [fracJobWork, intervalOverlap, lt_max_iff, lt_self_iff_false, false_or,
        sub_pos, hsb] at hpos_next
      exact (le_max_right _ _).trans_lt (hpos_next.trans_le (min_le_left _ _))
    exact ⟨hA_lt, hD_lt⟩
  -- Sum the pointwise excess inequality over `assigned`.
  have hsum_excess :
      (∑ j ∈ assigned, p j) - (∑ j ∈ assigned, fracJobWork p s j i) ≤ T * s i := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ j ∈ assigned, (p j - fracJobWork p s j i)
      _ ≤ ∑ j ∈ assigned,
            ((if j ∈ leftSplit then α * (T * s i) else 0) +
             (if j ∈ rightSplit then (1 - α) * (T * s i) else 0)) :=
          Finset.sum_le_sum hpoint
      _ = (∑ j ∈ assigned, if j ∈ leftSplit then α * (T * s i) else 0) +
          (∑ j ∈ assigned, if j ∈ rightSplit then (1 - α) * (T * s i) else 0) :=
          Finset.sum_add_distrib
      _ = (leftSplit.card : ℝ) * (α * (T * s i)) +
          (rightSplit.card : ℝ) * ((1 - α) * (T * s i)) := by
          have hL : (∑ j ∈ assigned, if j ∈ leftSplit then α * (T * s i) else 0) =
              (leftSplit.card : ℝ) * (α * (T * s i)) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul]
          have hR : (∑ j ∈ assigned, if j ∈ rightSplit then (1 - α) * (T * s i) else 0) =
              (rightSplit.card : ℝ) * ((1 - α) * (T * s i)) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul]
          rw [hL, hR]
      _ ≤ 1 * (α * (T * s i)) + 1 * ((1 - α) * (T * s i)) := by
          have h1 : (leftSplit.card : ℝ) ≤ 1 := by exact_mod_cast hcardL
          have h2 : (rightSplit.card : ℝ) ≤ 1 := by exact_mod_cast hcardR
          have hTsi : 0 ≤ T * s i := mul_nonneg hT (hs i).le
          exact add_le_add
            (mul_le_mul_of_nonneg_right h1 (mul_nonneg hα0 hTsi))
            (mul_le_mul_of_nonneg_right h2 (mul_nonneg (sub_nonneg.mpr hα1) hTsi))
      _ = T * s i := by ring
  have hfrac_le : ∑ j ∈ assigned, fracJobWork p s j i ≤ T * s i := by
    calc ∑ j ∈ assigned, fracJobWork p s j i
      _ ≤ ∑ j : Fin n, fracJobWork p s j i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j _ _ => fracJobWork_nonneg p s j i
      _ = fracLoadSorted p s i := sum_fracJobWork_jobs hp hs i
      _ ≤ T * s i := min_le_left _ _
  rw [hsum_eq]
  linarith

/-- Coupled uniform-threshold randomized rounding allocation on arbitrary finite linearly ordered
machines `M` and jobs `J` ([Lavi2007], Definition 12.7, p. 307). -/
@[expose] noncomputable def coupledRoundAlloc {M J : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] [Fintype J] [LinearOrder J] (w : J → ℝ) (c : M → ℝ) (α : ℝ) (j : J) : M :=
  haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  let s : M → ℝ := fun k => (c k)⁻¹
  let eM := descOrderEquiv s
  let eJ := descOrderEquiv w
  eM (coupledRoundSorted (w ∘ eJ) (s ∘ eM) α (eJ.symm j))

/-- **Theorem 12.8 (ex-post `2`-approximation)** ([Lavi2007], §12.2.1, pp. 307–308): for every
threshold `α ∈ [0, 1]`, `coupledRoundAlloc w c α` achieves makespan at most
`2 * makespanLBOf w c ≤ 2 * optRelatedMakespan w c`. -/
theorem relatedMakespan_coupledRoundAlloc_le {M J : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    relatedMakespan w c (coupledRoundAlloc w c α) ≤ 2 * makespanLBOf w c := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  rw [relatedMakespan_le_iff]
  intro i
  set s : M → ℝ := fun k => (c k)⁻¹
  set eM := descOrderEquiv s
  set eJ := descOrderEquiv w
  set p := w ∘ eJ
  set sSorted := s ∘ eM
  have hwork_eq : work w (coupledRoundAlloc w c α) i =
      ∑ j : Fin (Fintype.card J) with coupledRoundSorted p sSorted α j = eM.symm i, p j := by
    rw [work]
    refine (Finset.sum_equiv eJ ?_ ?_).symm
    · intro j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change coupledRoundSorted p sSorted α j = eM.symm i ↔
        eM (coupledRoundSorted p sSorted α (eJ.symm (eJ j))) = i
      rw [eJ.symm_apply_apply]
      exact ⟨fun h => by rw [h, eM.apply_symm_apply], fun h => by rw [← h, eM.symm_apply_apply]⟩
    · intro j _; rfl
  rw [hwork_eq]
  have hle := coupledRoundSorted_work_le (fun j => hw (eJ j)) (fun k => inv_pos.mpr (hc (eM k)))
    (antitone_comp_descOrderEquiv s) hα0 hα1 (eM.symm i)
  have hci : c i * sSorted (eM.symm i) = 1 := by
    simp only [sSorted, Function.comp_apply, Equiv.apply_symm_apply, s]
    exact mul_inv_cancel₀ (hc i).ne'
  calc c i * ∑ j : Fin (Fintype.card J) with coupledRoundSorted p sSorted α j = eM.symm i, p j
    _ ≤ c i * (2 * makespanLB p sSorted * sSorted (eM.symm i)) :=
        mul_le_mul_of_nonneg_left hle (hc i).le
    _ = 2 * makespanLB p sSorted * (c i * sSorted (eM.symm i)) := by ring
    _ = 2 * makespanLBOf w c := by rw [hci, mul_one]; rfl

/-- The makespan lower bound `makespanLBOf w c` is within a factor of `2` of `optRelatedMakespan`:
`makespanLBOf w c ≤ optRelatedMakespan w c ≤ 2 * makespanLBOf w c`. -/
theorem optRelatedMakespan_le_two_mul_makespanLBOf {M J : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) :
    optRelatedMakespan w c ≤ 2 * makespanLBOf w c :=
  (optRelatedMakespan_le w c (coupledRoundAlloc w c 0)).trans
    (relatedMakespan_coupledRoundAlloc_le hw hc le_rfl zero_le_one)

private theorem setIntegral_Icc_ite_le {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (v : ℝ) :
    ∫ α in Set.Icc (0 : ℝ) 1, (if α ≤ f then v else 0) = f * v := by
  have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc 0 f ∪ Set.Ioc f 1 :=
    (Set.Icc_union_Ioc_eq_Icc hf0 hf1).symm
  have hdisj : Disjoint (Set.Icc (0 : ℝ) f) (Set.Ioc f 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2.1
  have hmeas1 : volume (Set.Icc (0 : ℝ) f) ≠ ⊤ := by simp [Real.volume_Icc]
  have hint1 : IntegrableOn (fun α : ℝ => if α ≤ f then v else 0) (Set.Icc 0 f) volume :=
    (integrableOn_const (C := v) (hs := hmeas1)).congr_fun
      (fun α hα => by simp [hα.2]) measurableSet_Icc
  have hint2 : IntegrableOn (fun α : ℝ => if α ≤ f then v else 0) (Set.Ioc f 1) volume :=
    (integrableOn_zero (μ := volume) (s := Set.Ioc f 1)).congr_fun
      (fun α hα => by simp [not_le.mpr hα.1]) measurableSet_Ioc
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
  have h1 : ∫ α in Set.Icc (0 : ℝ) f, (if α ≤ f then v else 0) = f * v := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => v) (fun α hα => by simp [hα.2]),
      setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hf0, smul_eq_mul]
  have h2 : ∫ α in Set.Ioc f 1, (if α ≤ f then v else 0) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ))
      (fun α hα => by simp [not_le.mpr hα.1]), integral_zero]
  rw [h1, h2, add_zero]

private theorem setIntegral_Icc_ite_lt {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (v : ℝ) :
    ∫ α in Set.Icc (0 : ℝ) 1, (if f < α then v else 0) = (1 - f) * v := by
  have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc 0 f ∪ Set.Ioc f 1 :=
    (Set.Icc_union_Ioc_eq_Icc hf0 hf1).symm
  have hdisj : Disjoint (Set.Icc (0 : ℝ) f) (Set.Ioc f 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2.1
  have hmeas2 : volume (Set.Ioc f 1) ≠ ⊤ := by simp [Real.volume_Ioc]
  have hint1 : IntegrableOn (fun α : ℝ => if f < α then v else 0) (Set.Icc 0 f) volume :=
    (integrableOn_zero (μ := volume) (s := Set.Icc 0 f)).congr_fun
      (fun α hα => by simp [not_lt.mpr hα.2]) measurableSet_Icc
  have hint2 : IntegrableOn (fun α : ℝ => if f < α then v else 0) (Set.Ioc f 1) volume :=
    (integrableOn_const (C := v) (hs := hmeas2)).congr_fun
      (fun α hα => by simp [hα.1]) measurableSet_Ioc
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
  have h1 : ∫ α in Set.Icc (0 : ℝ) f, (if f < α then v else 0) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0 : ℝ))
      (fun α hα => by simp [not_lt.mpr hα.2]), integral_zero]
  have h2 : ∫ α in Set.Ioc f 1, (if f < α then v else 0) = (1 - f) * v := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => v) (fun α hα => by simp [hα.1]),
      setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hf1), smul_eq_mul]
  rw [h1, h2, zero_add]

private theorem integrableOn_Icc_ite_le {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (v : ℝ) :
    IntegrableOn (fun α : ℝ => if α ≤ f then v else 0) (Set.Icc 0 1) volume := by
  rw [← Set.Icc_union_Ioc_eq_Icc hf0 hf1]
  have hmeas1 : volume (Set.Icc (0 : ℝ) f) ≠ ⊤ := by simp [Real.volume_Icc]
  exact ((integrableOn_const (C := v) (hs := hmeas1)).congr_fun
      (fun α hα => by simp [hα.2]) measurableSet_Icc).union
    ((integrableOn_zero (μ := volume) (s := Set.Ioc f 1)).congr_fun
      (fun α hα => by simp [not_le.mpr hα.1]) measurableSet_Ioc)

private theorem integrableOn_Icc_ite_lt {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (v : ℝ) :
    IntegrableOn (fun α : ℝ => if f < α then v else 0) (Set.Icc 0 1) volume := by
  rw [← Set.Icc_union_Ioc_eq_Icc hf0 hf1]
  have hmeas2 : volume (Set.Ioc f 1) ≠ ⊤ := by simp [Real.volume_Ioc]
  exact ((integrableOn_zero (μ := volume) (s := Set.Icc 0 f)).congr_fun
      (fun α hα => by simp [not_lt.mpr hα.2]) measurableSet_Icc).union
    ((integrableOn_const (C := v) (hs := hmeas2)).congr_fun
      (fun α hα => by simp [hα.1]) measurableSet_Ioc)

/-- **Theorem 12.8 (unbiased expected load)** ([Lavi2007], §12.2.1, pp. 307–308): under uniform
`α ∼ U[0, 1]`, the expected work assigned to every machine `i` by `coupledRoundAlloc` equals its
exact fractional load `fracWork w c i`. -/
theorem integral_work_coupledRoundAlloc {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) (i : M) :
    ∫ α in Set.Icc (0 : ℝ) 1, work w (coupledRoundAlloc w c α) i = fracWork w c i := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  set s : M → ℝ := fun k => (c k)⁻¹
  set eM := descOrderEquiv s
  set eJ := descOrderEquiv w
  set p := w ∘ eJ
  set sSorted := s ∘ eM
  have hp : ∀ j, 0 ≤ p j := fun j => hw (eJ j)
  have hs : ∀ k, 0 < sSorted k := fun k => inv_pos.mpr (hc (eM k))
  have hs_anti : Antitone sSorted := antitone_comp_descOrderEquiv s
  set r : Fin (Fintype.card M) := eM.symm i
  have hwork_fn : ∀ α : ℝ, work w (coupledRoundAlloc w c α) i =
      ∑ j : Fin (Fintype.card J), if coupledRoundSorted p sSorted α j = r then p j else 0 := by
    intro α
    rw [work, Finset.sum_filter]
    refine (Finset.sum_equiv eJ (fun _ => by simp) fun j _ => ?_).symm
    have hiff : coupledRoundSorted p sSorted α j = r ↔
        coupledRoundAlloc w c α (eJ j) = i := by
      change coupledRoundSorted p sSorted α j = eM.symm i ↔
        eM (coupledRoundSorted p sSorted α (eJ.symm (eJ j))) = i
      rw [eJ.symm_apply_apply]
      exact ⟨fun h => by rw [h, eM.apply_symm_apply], fun h => by rw [← h, eM.symm_apply_apply]⟩
    simp only [hiff, p, Function.comp_apply]
  simp_rw [hwork_fn]
  have hterm : ∀ j : Fin (Fintype.card J),
      IntegrableOn (fun α : ℝ => if coupledRoundSorted p sSorted α j = r then p j else 0)
        (Set.Icc 0 1) volume ∧
      (∫ α in Set.Icc (0 : ℝ) 1, if coupledRoundSorted p sSorted α j = r then p j else 0) =
        fracJobWork p sSorted j r := by
    intro j
    rcases (hp j).eq_or_lt with hp0 | hpj
    · have hf0 : fracJobWork p sSorted j r = 0 := by
        have hle := Finset.single_le_sum (fun k _ => fracJobWork_nonneg p sSorted j k)
          (Finset.mem_univ r)
        rw [sum_fracJobWork_eq hp hs j, ← hp0] at hle
        exact le_antisymm hle (fracJobWork_nonneg p sSorted j r)
      have hzero : (fun α : ℝ => if coupledRoundSorted p sSorted α j = r then p j else 0) =
          fun _ => 0 := funext fun _ => by simp [← hp0]
      rw [hzero, hf0]
      exact ⟨integrableOn_zero, integral_zero _ _⟩
    · set i₀ := firstFracMachine p sSorted j
      set f := firstFracRatio p sSorted j
      obtain ⟨hf0, hf1⟩ := firstFracRatio_mem_Ioc hp hs hpj
      rcases hf1.eq_or_lt with hf_eq1 | hf_lt1
      · have hwork_i0 : fracJobWork p sSorted j i₀ = p j := by
          simp only [firstFracRatio, hpj.ne', ↓reduceIte] at hf_eq1
          exact (div_eq_one_iff_eq hpj.ne').mp hf_eq1
        have hEqOn : Set.EqOn
            (fun α : ℝ => if coupledRoundSorted p sSorted α j = r then p j else 0)
            (fun _ => if i₀ = r then p j else 0) (Set.Icc 0 1) := fun α hα => by
          have hle : α ≤ firstFracRatio p sSorted j := hf_eq1.symm ▸ hα.2
          simp only [coupledRoundSorted, hle, ↓reduceIte, i₀]
        have hmeas : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
        refine ⟨(integrableOn_const (C := if i₀ = r then p j else 0) (hs := hmeas)).congr_fun
            hEqOn.symm measurableSet_Icc, ?_⟩
        rw [setIntegral_congr_fun measurableSet_Icc hEqOn, setIntegral_const, Measure.real,
          Real.volume_Icc]
        simp only [sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul]
        by_cases hir : i₀ = r
        · rw [← hir]
          simp only [↓reduceIte, hwork_i0]
        · simp only [hir, ↓reduceIte]
          have hsum := sum_fracJobWork_eq hp hs j
          have hrest : ∑ k ∈ Finset.univ.erase i₀, fracJobWork p sSorted j k = 0 := by
            have := Finset.add_sum_erase Finset.univ (fracJobWork p sSorted j) (Finset.mem_univ i₀)
            linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => fracJobWork_nonneg p sSorted j k)).mp
            hrest r (Finset.mem_erase.mpr ⟨Ne.symm hir, Finset.mem_univ r⟩) |>.symm
      · obtain ⟨hlt_m, hnext_work⟩ :=
          firstFracMachine_succ_lt_of_ratio_lt_one hp hs hs_anti hpj hf_lt1
        let iNext : Fin (Fintype.card M) := ⟨i₀.val + 1, hlt_m⟩
        have hne_pair : i₀ ≠ iNext := fun h => by
          have := congrArg Fin.val h; simp [iNext] at this
        have hcs : ∀ α : ℝ, coupledRoundSorted p sSorted α j = if α ≤ f then i₀ else iNext :=
          fun α => by simp only [coupledRoundSorted, hlt_m, ↓reduceDIte, i₀, f, iNext]
        by_cases h1 : r = i₀
        · rw [h1]
          have hfn : (fun α : ℝ => if coupledRoundSorted p sSorted α j = i₀ then p j else 0) =
              fun α : ℝ => if α ≤ f then p j else 0 := funext fun α => by
            rw [hcs α]
            by_cases hc : α ≤ f <;> simp [hc, hne_pair.symm]
          rw [hfn]
          refine ⟨integrableOn_Icc_ite_le hf0.le hf_lt1.le (p j), ?_⟩
          rw [setIntegral_Icc_ite_le hf0.le hf_lt1.le (p j)]
          simp only [firstFracRatio, hpj.ne', ↓reduceIte, i₀]
          exact div_mul_cancel₀ _ hpj.ne'
        · by_cases h2 : r = iNext
          · rw [h2]
            have hfn : (fun α : ℝ => if coupledRoundSorted p sSorted α j = iNext then p j else 0) =
                fun α : ℝ => if f < α then p j else 0 := funext fun α => by
              rw [hcs α]
              by_cases hc : α ≤ f
              · simp [hc, not_lt.mpr hc, hne_pair]
              · simp [hc, not_le.mp hc]
            rw [hfn]
            refine ⟨integrableOn_Icc_ite_lt hf0.le hf_lt1.le (p j), ?_⟩
            rw [setIntegral_Icc_ite_lt hf0.le hf_lt1.le (p j), hnext_work]
            simp only [firstFracRatio, hpj.ne', ↓reduceIte]
            field_simp [hpj.ne']
          · have hfn : (fun α : ℝ => if coupledRoundSorted p sSorted α j = r then p j else 0) =
                fun _ => 0 := funext fun α => by
              rw [hcs α]
              by_cases hc : α ≤ f <;> simp [hc, Ne.symm h1, Ne.symm h2]
            rw [hfn, fracJobWork_eq_zero_of_ne_pair hp hs hs_anti hpj h1
              (fun hv => h2 (Fin.ext hv))]
            exact ⟨integrableOn_zero, integral_zero _ _⟩
  rw [integral_finsetSum Finset.univ fun j _ => (hterm j).1]
  calc ∑ j : Fin (Fintype.card J),
        ∫ α in Set.Icc (0 : ℝ) 1, if coupledRoundSorted p sSorted α j = r then p j else 0
    _ = ∑ j : Fin (Fintype.card J), fracJobWork p sSorted j r :=
        Finset.sum_congr rfl fun j _ => (hterm j).2
    _ = fracLoadSorted p sSorted r := sum_fracJobWork_jobs hp hs r
    _ = fracWork w c i := rfl

/-- The **coupled randomized rounding mechanism** ([Lavi2007], Definition 12.7 & Theorem 12.8,
pp. 307–308): pairs expected load `fracWork w` (realized by `coupledRoundAlloc w c α` for
`α ∼ U[0, 1]`) with Archer–Tardos payments. -/
@[expose] noncomputable def coupledRoundMechanism {M J : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] [Fintype J] [LinearOrder J] (w : J → ℝ) : CostMechanism M :=
  archerTardosMechanism (fracWork w)

/-- **Theorem 12.8 (truthfulness in expectation)** ([Lavi2007], §12.2.1, pp. 307–308):
for `m ≥ 2` related machines and nonnegative job weights, `coupledRoundMechanism w` is DSIC (i.e.,
the randomized mechanism `coupledRoundAlloc` with Archer–Tardos payments is truthful in
expectation). -/
theorem coupledRoundMechanism_isDSIC {M J : Type*} [Fintype M] [LinearOrder M] [Nontrivial M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (coupledRoundMechanism (M := M) (J := J) w).IsDSIC :=
  archerTardosMechanism_isDSIC (fracWork_isAntitoneWork hw) (fracWork_hasIntegrableTail hw)

/-- **Theorem 12.8 (individual rationality)** ([Lavi2007], §12.2.1, pp. 307–308). -/
theorem coupledRoundMechanism_isIR {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (coupledRoundMechanism (M := M) (J := J) w).IsIR :=
  archerTardosMechanism_isIR fun _ hc i => fracWork_nonneg hw hc i

/-! ### Exercise 12.3: Natural Deterministic Greedy Rounding of Definition 12.4 -/

/-- Natural deterministic greedy rounding of the fractional schedule ([Lavi2007], Exercise 12.3,
p. 328): assigns each job in full to the first machine that receives a positive fraction of it
(equivalently `coupledRoundAlloc w c 0`). -/
@[expose] noncomputable def greedyRoundAlloc {M J : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] [Fintype J] [LinearOrder J] (w : J → ℝ) (c : M → ℝ) (j : J) : M :=
  coupledRoundAlloc w c 0 j

/-- **Exercise 12.3 (part 1: `2`-approximation)** ([Lavi2007], p. 328): natural deterministic
greedy rounding achieves makespan at most `2 * makespanLBOf w c ≤ 2 * optRelatedMakespan w c`. -/
theorem relatedMakespan_greedyRoundAlloc_le {M J : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) :
    relatedMakespan w c (greedyRoundAlloc w c) ≤ 2 * optRelatedMakespan w c :=
  (relatedMakespan_coupledRoundAlloc_le hw hc le_rfl zero_le_one).trans
    (mul_le_mul_of_nonneg_left (makespanLBOf_le_optRelatedMakespan hw hc) zero_le_two)

/-- **Exercise 12.3 (part 2: non-monotonicity)** ([Lavi2007], p. 328): on `3` machines and `4`
jobs of weights `![4, 3, 2, 1]`, increasing machine `1`'s unit cost from `1` to `10 / 9`
(slowing its speed from `1` to `9 / 10` while keeping speeds `2` and `1 / 2` fixed) strictly
increases machine `1`'s rounded load from `2` to `3`, violating `IsAntitoneWork`. -/
theorem not_isAntitoneWork_greedyRoundWork :
    ¬ IsAntitoneWork (fun c : Fin 3 → ℝ =>
        work (![4, 3, 2, 1] : Fin 4 → ℝ) (greedyRoundAlloc ![4, 3, 2, 1] c)) := by
  let w : Fin 4 → ℝ := ![4, 3, 2, 1]
  let c₁ : Fin 3 → ℝ := ![1 / 2, 1, 2]
  let c₂ : Fin 3 → ℝ := Function.update c₁ 1 (10 / 9)
  have hc₁ : c₁ ∈ posCosts := fun i => by fin_cases i <;> norm_num [c₁]
  have hw_anti : Antitone w := fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all [w] <;> norm_num
  have hs₁_anti : Antitone (fun i : Fin 3 => (c₁ i)⁻¹) := fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all [c₁] <;> norm_num
  have hs₂_anti : Antitone (fun i : Fin 3 => (c₂ i)⁻¹) := fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all [c₂, c₁] <;> norm_num
  have heJ : descOrderEquiv w = Equiv.refl (Fin 4) := by
    ext i
    exact congrArg Fin.val (congrArg (fun e => e i) (descOrderEquiv_of_antitone hw_anti))
  have heM₁ : descOrderEquiv (fun i : Fin 3 => (c₁ i)⁻¹) = Equiv.refl (Fin 3) := by
    ext i
    exact congrArg Fin.val (congrArg (fun e => e i) (descOrderEquiv_of_antitone hs₁_anti))
  have heM₂ : descOrderEquiv (fun i : Fin 3 => (c₂ i)⁻¹) = Equiv.refl (Fin 3) := by
    ext i
    exact congrArg Fin.val (congrArg (fun e => e i) (descOrderEquiv_of_antitone hs₂_anti))
  set s₁ : Fin 3 → ℝ := fun i => (c₁ i)⁻¹
  set s₂ : Fin 3 → ℝ := fun i => (c₂ i)⁻¹
  have hjp : ∀ j : Fin 4, jobPrefix w j = (![4, 7, 9, 10] : Fin 4 → ℝ) j := fun j => by
    fin_cases j <;> simp [jobPrefix, Finset.sum_filter, Fin.sum_univ_four, w] <;> norm_num
  have hjb : ∀ j : Fin 4, jobBefore w j = (![0, 4, 7, 9] : Fin 4 → ℝ) j := fun j => by
    fin_cases j <;> simp [jobBefore, Finset.sum_filter, Fin.sum_univ_four, w] <;> norm_num
  have hsp1 : ∀ i : Fin 3, speedPrefix s₁ i = (![2, 3, 7 / 2] : Fin 3 → ℝ) i := fun i => by
    fin_cases i <;> simp [speedPrefix, Finset.sum_filter, Fin.sum_univ_three, s₁, c₁] <;> norm_num
  have hsb1 : ∀ i : Fin 3, speedBefore s₁ i = (![0, 2, 3] : Fin 3 → ℝ) i := fun i => by
    (fin_cases i <;> simp [speedBefore, Finset.sum_filter, Fin.sum_univ_three, s₁, c₁]); norm_num
  have hsp2 : ∀ i : Fin 3, speedPrefix s₂ i = (![2, 29 / 10, 17 / 5] : Fin 3 → ℝ) i := fun i => by
    fin_cases i <;>
      simp [speedPrefix, Finset.sum_filter, Fin.sum_univ_three, s₂, c₂, c₁] <;> norm_num
  have hsb2 : ∀ i : Fin 3, speedBefore s₂ i = (![0, 2, 29 / 10] : Fin 3 → ℝ) i := fun i => by
    (fin_cases i <;> simp [speedBefore, Finset.sum_filter, Fin.sum_univ_three, s₂, c₂, c₁])
    norm_num
  have hT₁ : makespanLB w s₁ = 3 := by
    have hge : 3 ≤ makespanLB w s₁ := by
      refine le_trans ?_ (jobLB_le_makespanLB w s₁ 1)
      simp only [jobLB, Finset.le_inf'_iff, Finset.mem_univ, forall_const]
      intro i
      fin_cases i
      · refine le_max_of_le_right ?_; rw [hjp, hsp1]; norm_num
      · refine le_max_of_le_left ?_; norm_num [w, s₁, c₁]
      · refine le_max_of_le_left ?_; norm_num [w, s₁, c₁]
    have hle : makespanLB w s₁ ≤ 3 := by
      simp only [makespanLB, Finset.univ_nonempty, ↓reduceDIte, Finset.sup'_le_iff,
        Finset.mem_univ, forall_const]
      intro j
      fin_cases j
      · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 3))).trans (max_le ?_ ?_)
        · norm_num [w, s₁, c₁]
        · rw [hjp, hsp1]; norm_num
      · refine (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 3))).trans (max_le ?_ ?_)
        · norm_num [w, s₁, c₁]
        · rw [hjp, hsp1]; norm_num
      · refine (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 3))).trans (max_le ?_ ?_)
        · norm_num [w, s₁, c₁]
        · rw [hjp, hsp1]; norm_num
      · refine (Finset.inf'_le _ (Finset.mem_univ (2 : Fin 3))).trans (max_le ?_ ?_)
        · norm_num [w, s₁, c₁]
        · rw [hjp, hsp1]; norm_num
    exact le_antisymm hle hge
  have hT₂ : makespanLB w s₂ = 10 / 3 := by
    have hge : 10 / 3 ≤ makespanLB w s₂ := by
      refine le_trans ?_ (jobLB_le_makespanLB w s₂ 1)
      simp only [jobLB, Finset.le_inf'_iff, Finset.mem_univ, forall_const]
      intro i
      fin_cases i
      · refine le_max_of_le_right ?_; rw [hjp, hsp2]; norm_num
      · refine le_max_of_le_left ?_; norm_num [w, s₂, c₂, c₁]
      · refine le_max_of_le_left ?_; norm_num [w, s₂, c₂, c₁]
    have hle : makespanLB w s₂ ≤ 10 / 3 := by
      simp only [makespanLB, Finset.univ_nonempty, ↓reduceDIte, Finset.sup'_le_iff,
        Finset.mem_univ, forall_const]
      intro j
      fin_cases j
      · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 3))).trans (max_le ?_ ?_)
        · norm_num [w, s₂, c₂, c₁]
        · rw [hjp, hsp2]; norm_num
      · refine (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 3))).trans (max_le ?_ ?_)
        · norm_num [w, s₂, c₂, c₁]
        · rw [hjp, hsp2]; norm_num
      · refine (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 3))).trans (max_le ?_ ?_)
        · norm_num [w, s₂, c₂, c₁]
        · rw [hjp, hsp2]; norm_num
      · refine (Finset.inf'_le _ (Finset.mem_univ (2 : Fin 3))).trans (max_le ?_ ?_)
        · norm_num [w, s₂, c₂, c₁]
        · rw [hjp, hsp2]; norm_num
    exact le_antisymm hle hge
  have hcr0 : ∀ (s : Fin 3 → ℝ), (∀ i, 0 < s i) → ∀ j : Fin 4,
      coupledRoundSorted w s 0 j = firstFracMachine w s j := fun s hs j => by
    have hpj : 0 < w j := by fin_cases j <;> norm_num [w]
    have h0le : (0 : ℝ) ≤ firstFracRatio w s j :=
      (firstFracRatio_mem_Ioc (fun k => by fin_cases k <;> norm_num [w]) hs hpj).1.le
    simp only [coupledRoundSorted, h0le, ↓reduceIte]
  have hs₁_pos : ∀ i : Fin 3, 0 < s₁ i := fun i => by fin_cases i <;> norm_num [s₁, c₁]
  have hs₂_pos : ∀ i : Fin 3, 0 < s₂ i := fun i => by fin_cases i <;> norm_num [s₂, c₂, c₁]
  have hw_nonneg : ∀ j : Fin 4, 0 ≤ w j := fun j => by fin_cases j <;> norm_num [w]
  have hfirst_eq : ∀ (s : Fin 3 → ℝ) (hs : ∀ i, 0 < s i) (j : Fin 4) (i : Fin 3),
      0 < fracJobWork w s j i → (∀ k < i, fracJobWork w s j k = 0) →
      firstFracMachine w s j = i := fun s hs j i hpos hprev => by
    have hpj : 0 < w j := by fin_cases j <;> norm_num [w]
    obtain ⟨hf_pos, hf_min⟩ := firstFracMachine_spec hw_nonneg hs hpj
    refine le_antisymm (hf_min i hpos) ?_
    by_contra hlt
    exact hf_pos.ne' (hprev _ (not_le.mp hlt))
  have ha1 : greedyRoundAlloc w c₁ = ![0, 0, 1, 2] := by
    funext j
    have hrew : greedyRoundAlloc w c₁ j = firstFracMachine w s₁ j := by
      change (descOrderEquiv s₁)
        (coupledRoundSorted (w ∘ descOrderEquiv w) (s₁ ∘ descOrderEquiv s₁) 0
          ((descOrderEquiv w).symm j)) = firstFracMachine w s₁ j
      rw [heJ, heM₁]
      exact hcr0 s₁ hs₁_pos j
    rw [hrew]
    fin_cases j
    · refine hfirst_eq s₁ hs₁_pos 0 0 ?_
        (fun k hk => by fin_cases k <;> exact absurd hk (by decide))
      simp only [fracJobWork, hT₁, intervalOverlap, hjb, hjp, hsb1, hsp1]; norm_num
    · refine hfirst_eq s₁ hs₁_pos 1 0 ?_
        (fun k hk => by fin_cases k <;> exact absurd hk (by decide))
      simp only [fracJobWork, hT₁, intervalOverlap, hjb, hjp, hsb1, hsp1]; norm_num
    · refine hfirst_eq s₁ hs₁_pos 2 1 ?_ (fun k hk => by
        fin_cases k
        · simp only [fracJobWork, hT₁, intervalOverlap, hjb, hjp, hsb1, hsp1]; norm_num
        · exact absurd hk (by decide)
        · exact absurd hk (by decide))
      simp only [fracJobWork, hT₁, intervalOverlap, hjb, hjp, hsb1, hsp1]; norm_num
    · refine hfirst_eq s₁ hs₁_pos 3 2 ?_ (fun k hk => by
        fin_cases k
        · simp only [fracJobWork, hT₁, intervalOverlap, hjb, hjp, hsb1, hsp1]; norm_num
        · simp only [fracJobWork, hT₁, intervalOverlap, hjb, hjp, hsb1, hsp1]; norm_num
        · exact absurd hk (by decide))
      simp only [fracJobWork, hT₁, intervalOverlap, hjb, hjp, hsb1, hsp1]; norm_num
  have ha2 : greedyRoundAlloc w c₂ = ![0, 0, 1, 1] := by
    funext j
    have hrew : greedyRoundAlloc w c₂ j = firstFracMachine w s₂ j := by
      change (descOrderEquiv s₂)
        (coupledRoundSorted (w ∘ descOrderEquiv w) (s₂ ∘ descOrderEquiv s₂) 0
          ((descOrderEquiv w).symm j)) = firstFracMachine w s₂ j
      rw [heJ, heM₂]
      exact hcr0 s₂ hs₂_pos j
    rw [hrew]
    fin_cases j
    · refine hfirst_eq s₂ hs₂_pos 0 0 ?_
        (fun k hk => by fin_cases k <;> exact absurd hk (by decide))
      simp only [fracJobWork, hT₂, intervalOverlap, hjb, hjp, hsb2, hsp2]; norm_num
    · refine hfirst_eq s₂ hs₂_pos 1 0 ?_
        (fun k hk => by fin_cases k <;> exact absurd hk (by decide))
      simp only [fracJobWork, hT₂, intervalOverlap, hjb, hjp, hsb2, hsp2]; norm_num
    · refine hfirst_eq s₂ hs₂_pos 2 1 ?_ (fun k hk => by
        fin_cases k
        · simp only [fracJobWork, hT₂, intervalOverlap, hjb, hjp, hsb2, hsp2]; norm_num
        · exact absurd hk (by decide)
        · exact absurd hk (by decide))
      simp only [fracJobWork, hT₂, intervalOverlap, hjb, hjp, hsb2, hsp2]; norm_num
    · refine hfirst_eq s₂ hs₂_pos 3 1 ?_ (fun k hk => by
        fin_cases k
        · simp only [fracJobWork, hT₂, intervalOverlap, hjb, hjp, hsb2, hsp2]; norm_num
        · exact absurd hk (by decide)
        · exact absurd hk (by decide))
      simp only [fracJobWork, hT₂, intervalOverlap, hjb, hjp, hsb2, hsp2]; norm_num
  intro hanti
  have hle := hanti c₁ hc₁ 1 (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 10 / 9)
    (by norm_num : (1 : ℝ) ≤ 10 / 9)
  have hupd1 : Function.update c₁ 1 1 = c₁ := Function.update_eq_self 1 c₁
  change work w (greedyRoundAlloc w c₂) 1 ≤
    work w (greedyRoundAlloc w (Function.update c₁ 1 1)) 1 at hle
  rw [hupd1, ha1, ha2] at hle
  have hw1 : work w (![0, 0, 1, 2] : Fin 4 → Fin 3) 1 = 2 := by
    have hf : (Finset.univ.filter fun j : Fin 4 => (![0, 0, 1, 2] : Fin 4 → Fin 3) j = 1) = {2} :=
      by decide
    rw [work, hf, Finset.sum_singleton]; norm_num [w]
  have hw2 : work w (![0, 0, 1, 1] : Fin 4 → Fin 3) 1 = 3 := by
    have hf : (Finset.univ.filter fun j : Fin 4 => (![0, 0, 1, 1] : Fin 4 → Fin 3) j = 1) =
        {2, 3} := by decide
    rw [work, hf, Finset.sum_pair (by decide)]; norm_num [w]
  linarith

end CoupledRounding

/-! ### Andelman–Azar–Sorani Deterministic `5`-Approximation (Def. 12.9, Lem. 12.10, Thm. 12.11) -/

section AndelmanAzarSorani

/-! #### Virtual Speeds (`d₁ = (8/5) s₁`, `d_i = s₁ / (5/2)^k ≤ s_i`) -/

private theorem exists_aas_exp {sMax si : ℝ} (_hMax : 0 < sMax) (hsi : 0 < si) :
    ∃ k : ℕ, 1 ≤ k ∧ sMax / (5 / 2 : ℝ) ^ k ≤ si := by
  have hpow_ge_nat : ∀ k : ℕ, (k : ℝ) ≤ (5 / 2 : ℝ) ^ k := fun k => by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      have h1 : (1 : ℝ) ≤ (5 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
  obtain ⟨k', hk'⟩ := exists_nat_gt (sMax / si)
  refine ⟨max 1 k', le_max_left 1 k', ?_⟩
  have hpow_ge : (k' : ℝ) ≤ (5 / 2 : ℝ) ^ (max 1 k') :=
    (hpow_ge_nat k').trans (pow_le_pow_right₀ (by norm_num) (le_max_right 1 k'))
  have hpow_pos : (0 : ℝ) < (5 / 2 : ℝ) ^ (max 1 k') := by positivity
  rw [div_le_iff₀ hpow_pos]
  have h1 : sMax < si * (k' : ℝ) := by
    have := (div_lt_iff₀ hsi).mp hk'
    linarith
  have h2 : si * (k' : ℝ) ≤ si * (5 / 2 : ℝ) ^ (max 1 k') :=
    mul_le_mul_of_nonneg_left hpow_ge hsi.le
  linarith

private noncomputable def aasExponent (sMax si : ℝ) : ℕ := by
  classical
  exact if h : 0 < sMax ∧ 0 < si then Nat.find (exists_aas_exp h.1 h.2) else 1

private theorem aasExponent_spec {sMax si : ℝ} (hMax : 0 < sMax) (hsi : 0 < si) :
    1 ≤ aasExponent sMax si ∧ sMax / (5 / 2 : ℝ) ^ (aasExponent sMax si) ≤ si := by
  classical
  simp only [aasExponent, hMax, hsi, and_self, ↓reduceDIte]
  exact Nat.find_spec (exists_aas_exp hMax hsi)

private theorem aasExponent_min {sMax si : ℝ} (hMax : 0 < sMax) (hsi : 0 < si) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : sMax / (5 / 2 : ℝ) ^ k ≤ si) : aasExponent sMax si ≤ k := by
  classical
  simp only [aasExponent, hMax, hsi, and_self, ↓reduceDIte]
  exact Nat.find_min' (exists_aas_exp hMax hsi) ⟨hk1, hk⟩

private theorem aasExponent_eq_one_of_ge {sMax si : ℝ} (hMax : 0 < sMax) (hsi : 0 < si)
    (hge : (2 / 5 : ℝ) * sMax ≤ si) : aasExponent sMax si = 1 :=
  le_antisymm
    (aasExponent_min hMax hsi le_rfl (by rw [pow_one]; linarith))
    (aasExponent_spec hMax hsi).1

private theorem two_fifths_mul_le_virtual {sMax si : ℝ} (hMax : 0 < sMax) (hsi : 0 < si)
    (hle : si ≤ sMax) : (2 / 5 : ℝ) * si ≤ sMax / (5 / 2 : ℝ) ^ (aasExponent sMax si) := by
  set k := aasExponent sMax si
  have hk1 : 1 ≤ k := (aasExponent_spec hMax hsi).1
  rcases hk1.eq_or_lt with hk_eq1 | hk_gt1
  · rw [← hk_eq1, pow_one]; linarith
  · have hlt : k - 1 < k := by omega
    have hnot : ¬ (1 ≤ k - 1 ∧ sMax / (5 / 2 : ℝ) ^ (k - 1) ≤ si) := by
      classical
      have hspec := Nat.find_min (exists_aas_exp hMax hsi)
        (show k - 1 < Nat.find (exists_aas_exp hMax hsi) by
          simpa only [k, aasExponent, hMax, hsi, and_self, ↓reduceDIte] using hlt)
      exact hspec
    have hgt : si < sMax / (5 / 2 : ℝ) ^ (k - 1) := by
      by_contra hle'
      exact hnot ⟨by omega, not_lt.mp hle'⟩
    have hpow : (5 / 2 : ℝ) ^ k = (5 / 2 : ℝ) ^ (k - 1) * (5 / 2 : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    rw [hpow, div_mul_eq_div_div]
    linarith

/-- Virtual speed vector `d` of Definition 12.9 (p. 308) with designated fastest machine `i₀`:
`d i₀ = (8 / 5) * s i₀`, and for `i ≠ i₀`, `d i = s i₀ / (5 / 2)^k` where `k ≥ 1` is minimal with
`d i ≤ s i`. -/
private noncomputable def aasVirtualSpeedFrom {M : Type*} [DecidableEq M] (i₀ : M) (s : M → ℝ)
    (i : M) : ℝ :=
  if i = i₀ then (8 / 5 : ℝ) * s i₀ else s i₀ / (5 / 2 : ℝ) ^ (aasExponent (s i₀) (s i))

private theorem aasVirtualSpeedFrom_pos {M : Type*} [DecidableEq M] {i₀ : M} {s : M → ℝ}
    (hs : ∀ m, 0 < s m) (i : M) : 0 < aasVirtualSpeedFrom i₀ s i := by
  simp only [aasVirtualSpeedFrom]
  split_ifs
  · exact mul_pos (by norm_num) (hs i₀)
  · exact div_pos (hs i₀) (by positivity)

private theorem aasVirtualSpeedFrom_le_of_ne {M : Type*} [DecidableEq M] {i₀ : M} {s : M → ℝ}
    (hs : ∀ m, 0 < s m) {i : M} (hne : i ≠ i₀) : aasVirtualSpeedFrom i₀ s i ≤ s i := by
  simp only [aasVirtualSpeedFrom, hne, ↓reduceIte]
  exact (aasExponent_spec (hs i₀) (hs i)).2

private theorem two_fifths_mul_le_aasVirtualSpeedFrom {M : Type*} [DecidableEq M] {i₀ : M}
    {s : M → ℝ} (hs : ∀ m, 0 < s m) (hmax : ∀ m, s m ≤ s i₀) (i : M) :
    (2 / 5 : ℝ) * s i ≤ aasVirtualSpeedFrom i₀ s i := by
  simp only [aasVirtualSpeedFrom]
  split_ifs with h
  · subst h; linarith [hs i]
  · exact two_fifths_mul_le_virtual (hs i₀) (hs i) (hmax i)

private theorem aasVirtualSpeedFrom_le_quarter_self {M : Type*} [DecidableEq M] {i₀ : M}
    {s : M → ℝ} (hs : ∀ m, 0 < s m) {i : M} (hne : i ≠ i₀) :
    aasVirtualSpeedFrom i₀ s i ≤ (1 / 4 : ℝ) * aasVirtualSpeedFrom i₀ s i₀ := by
  simp only [aasVirtualSpeedFrom, hne, ↓reduceIte]
  have hk1 : 1 ≤ aasExponent (s i₀) (s i) := (aasExponent_spec (hs i₀) (hs i)).1
  have hpow : (5 / 2 : ℝ) ^ (1 : ℕ) ≤ (5 / 2 : ℝ) ^ (aasExponent (s i₀) (s i)) :=
    pow_le_pow_right₀ (by norm_num) hk1
  have h1 : s i₀ / (5 / 2 : ℝ) ^ (aasExponent (s i₀) (s i)) ≤ s i₀ / (5 / 2 : ℝ) := by
    simpa only [pow_one] using div_le_div_of_nonneg_left (hs i₀).le (by norm_num) hpow
  linarith

private theorem aasVirtualSpeedFrom_lt_self {M : Type*} [DecidableEq M] {i₀ : M} {s : M → ℝ}
    (hs : ∀ m, 0 < s m) {i : M} (hne : i ≠ i₀) :
    aasVirtualSpeedFrom i₀ s i < aasVirtualSpeedFrom i₀ s i₀ := by
  have hq := aasVirtualSpeedFrom_le_quarter_self hs hne
  have hpos : 0 < aasVirtualSpeedFrom i₀ s i₀ := aasVirtualSpeedFrom_pos hs i₀
  linarith

private theorem descOrderEquiv_aasVirtualSpeedFrom_zero {M : Type*} [Fintype M] [LinearOrder M]
    [Nonempty M] {i₀ : M} {s : M → ℝ} (hs : ∀ m, 0 < s m) :
    descOrderEquiv (aasVirtualSpeedFrom i₀ s) ⟨0, Fintype.card_pos⟩ = i₀ := by
  by_contra hne
  have hmax := descOrderEquiv_zero_max (aasVirtualSpeedFrom i₀ s) i₀
  have hlt := aasVirtualSpeedFrom_lt_self hs hne
  linarith

private theorem aasVirtualSpeedFrom_update_ne_cases {M : Type*} [DecidableEq M] {i₀ : M}
    {s : M → ℝ} (hs : ∀ m, 0 < s m) {i : M} (hne : i ≠ i₀) {x : ℝ} (hx : 0 < x)
    (hxle : x ≤ s i) :
    let d := aasVirtualSpeedFrom i₀ s
    let d' := aasVirtualSpeedFrom i₀ (Function.update s i x)
    (∀ m ≠ i, d' m = d m) ∧ (d' i = d i ∨ d' i ≤ (2 / 5 : ℝ) * d i) := by
  intro d d'
  have hs'0 : Function.update s i x i₀ = s i₀ := Function.update_of_ne hne.symm _ _
  refine ⟨fun m hm => ?_, ?_⟩
  · simp only [d', d, aasVirtualSpeedFrom, hs'0]
    split_ifs
    · rfl
    · rw [Function.update_of_ne hm]
  · simp only [d', d, aasVirtualSpeedFrom, hne, ↓reduceIte, hs'0, Function.update_self]
    set k := aasExponent (s i₀) (s i)
    set k' := aasExponent (s i₀) x
    have hk_le : k ≤ k' :=
      aasExponent_min (hs i₀) (hs i) (aasExponent_spec (hs i₀) hx).1
        ((aasExponent_spec (hs i₀) hx).2.trans hxle)
    rcases hk_le.eq_or_lt with hEq | hlt
    · left; rw [hEq]
    · right
      have hpow : (5 / 2 : ℝ) ^ (k + 1) ≤ (5 / 2 : ℝ) ^ k' :=
        pow_le_pow_right₀ (by norm_num) hlt
      have h1 : s i₀ / (5 / 2 : ℝ) ^ k' ≤ s i₀ / (5 / 2 : ℝ) ^ (k + 1) :=
        div_le_div_of_nonneg_left (hs i₀).le (by positivity) hpow
      rw [pow_succ, div_mul_eq_div_div] at h1
      linarith

private theorem aasVirtualSpeedFrom_update_fastest_ge {M : Type*} [DecidableEq M] {i₀ : M}
    {s : M → ℝ} (hs : ∀ m, 0 < s m) {x : ℝ} (hx : 0 < x) (hxle : x ≤ s i₀) :
    let γ := x / s i₀
    aasVirtualSpeedFrom i₀ (Function.update s i₀ x) i₀ = γ * aasVirtualSpeedFrom i₀ s i₀ ∧
      ∀ m, γ * aasVirtualSpeedFrom i₀ s m ≤ aasVirtualSpeedFrom i₀ (Function.update s i₀ x) m := by
  intro γ
  have hγ_pos : 0 < γ := div_pos hx (hs i₀)
  have hγ_le1 : γ ≤ 1 := (div_le_one (hs i₀)).mpr hxle
  have hself : aasVirtualSpeedFrom i₀ (Function.update s i₀ x) i₀ =
      γ * aasVirtualSpeedFrom i₀ s i₀ := by
    simp only [aasVirtualSpeedFrom, ↓reduceIte, Function.update_self, γ]
    field_simp [(hs i₀).ne']
  refine ⟨hself, fun m => ?_⟩
  rcases eq_or_ne m i₀ with rfl | hne
  · exact hself.ge
  · simp only [aasVirtualSpeedFrom, hne, ↓reduceIte, Function.update_self,
      Function.update_of_ne hne]
    set k := aasExponent (s i₀) (s m)
    have hk1 : 1 ≤ k := (aasExponent_spec (hs i₀) (hs m)).1
    have hkx : x / (5 / 2 : ℝ) ^ k ≤ s m := by
      have h1 : x / (5 / 2 : ℝ) ^ k = γ * (s i₀ / (5 / 2 : ℝ) ^ k) := by
        dsimp only [γ]; field_simp [(hs i₀).ne']
      rw [h1]
      exact (mul_le_of_le_one_left (div_nonneg (hs i₀).le (by positivity)) hγ_le1).trans
        (aasExponent_spec (hs i₀) (hs m)).2
    have hk'_le : aasExponent x (s m) ≤ k := aasExponent_min hx (hs m) hk1 hkx
    have hpow : (5 / 2 : ℝ) ^ (aasExponent x (s m)) ≤ (5 / 2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hk'_le
    have hdiv : x / (5 / 2 : ℝ) ^ k ≤ x / (5 / 2 : ℝ) ^ (aasExponent x (s m)) :=
      div_le_div_of_nonneg_left hx.le (by positivity) hpow
    have hEq : γ * (s i₀ / (5 / 2 : ℝ) ^ k) = x / (5 / 2 : ℝ) ^ k := by
      dsimp only [γ]; field_simp [(hs i₀).ne']
    linarith

private theorem aasVirtualSpeedFrom_swap {M : Type*} [DecidableEq M] {i₁ i₂ : M} {s : M → ℝ}
    (_hs : ∀ m, 0 < s m) (heq : s i₁ = s i₂) (m : M) :
    aasVirtualSpeedFrom i₂ s m = aasVirtualSpeedFrom i₁ s (Equiv.swap i₁ i₂ m) := by
  by_cases h1 : m = i₁
  · subst h1
    by_cases h12 : m = i₂
    · subst h12; simp
    · simp only [aasVirtualSpeedFrom, h12, ↓reduceIte, Equiv.swap_apply_left, Ne.symm h12]
      rw [heq]
  · by_cases h2 : m = i₂
    · subst h2
      simp only [aasVirtualSpeedFrom, ↓reduceIte, Equiv.swap_apply_right, heq]
    · simp only [aasVirtualSpeedFrom, h1, h2, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h1 h2, heq]

/-! #### Greedy Prefix Assignment (Definition 12.9 step (iii)) -/

section GreedyPrefix

variable {m n : ℕ}

private def prefixSumNat (p : Fin n → ℝ) (e : ℕ) : ℝ :=
  ∑ j : Fin n with j.val < e, p j

private theorem prefixSumNat_zero (p : Fin n → ℝ) : prefixSumNat p 0 = 0 := by
  simp [prefixSumNat]

private theorem prefixSumNat_ge_n (p : Fin n → ℝ) {e : ℕ} (he : n ≤ e) :
    prefixSumNat p e = ∑ j : Fin n, p j := by
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact j.isLt.trans_le he

private theorem prefixSumNat_mono {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) :
    prefixSumNat p e₁ ≤ prefixSumNat p e₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 h⟩)
    (fun j _ _ => hp j)

private theorem filter_fin_lt_succ_eq_insert {k e : ℕ} (he : e < k) :
    (Finset.univ.filter fun j : Fin k => j.val < e + 1) =
      insert ⟨e, he⟩ (Finset.univ.filter fun j : Fin k => j.val < e) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private theorem prefixSumNat_succ (p : Fin n → ℝ) {e : ℕ} (he : e < n) :
    prefixSumNat p (e + 1) = prefixSumNat p e + p ⟨e, he⟩ := by
  have hnot : (⟨e, he⟩ : Fin n) ∉ Finset.univ.filter fun j : Fin n => j.val < e := by simp
  rw [prefixSumNat, prefixSumNat, filter_fin_lt_succ_eq_insert he, Finset.sum_insert hnot, add_comm]

private theorem prefixSumNat_eq_jobPrefix (p : Fin n → ℝ) (j : Fin n) :
    prefixSumNat p (j.val + 1) = jobPrefix p j := by
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
  omega

private theorem prefixSumNat_sub_eq_filter (p : Fin n → ℝ) {a b : ℕ} (hab : a ≤ b) :
    prefixSumNat p b - prefixSumNat p a =
      ∑ j : Fin n with a ≤ j.val ∧ j.val < b, p j := by
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => j.val < a)
      (Finset.univ.filter fun j : Fin n => a ≤ j.val ∧ j.val < b) :=
    Finset.disjoint_filter.mpr fun j _ h1 h2 => not_le.mpr h1 h2.1
  have hunion : (Finset.univ.filter fun j : Fin n => j.val < b) =
      (Finset.univ.filter fun j : Fin n => j.val < a) ∪
      (Finset.univ.filter fun j : Fin n => a ≤ j.val ∧ j.val < b) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hadd : prefixSumNat p b = prefixSumNat p a +
      ∑ j : Fin n with a ≤ j.val ∧ j.val < b, p j := by
    rw [prefixSumNat, hunion, Finset.sum_union hdisj, prefixSumNat]
  linarith

private theorem exists_aasNextEnd (p : Fin n → ℝ) (start : ℕ) (target : ℝ) :
    ∃ e : ℕ, e = n ∨ (start ≤ e ∧ e ≤ n ∧ target ≤ prefixSumNat p e - prefixSumNat p start) :=
  ⟨n, Or.inl rfl⟩

/-- Smallest cutoff `e ∈ [start, n]` achieving work at least `target` from `start` (or `n` if the
remaining jobs total less than `target`). -/
private noncomputable def aasNextEnd (p : Fin n → ℝ) (start : ℕ) (target : ℝ) : ℕ := by
  classical exact Nat.find (exists_aasNextEnd p start target)

private theorem aasNextEnd_le_n (p : Fin n → ℝ) (start : ℕ) (target : ℝ) :
    aasNextEnd p start target ≤ n := by
  classical
  rcases Nat.find_spec (exists_aasNextEnd p start target) with h | ⟨_, h, _⟩
  · exact h.le
  · exact h

private theorem start_le_aasNextEnd (p : Fin n → ℝ) {start : ℕ} (hstart : start ≤ n)
    (target : ℝ) : start ≤ aasNextEnd p start target := by
  classical
  dsimp only [aasNextEnd]
  rcases Nat.find_spec (exists_aasNextEnd p start target) with h | ⟨h, _, _⟩
  · rw [h]; exact hstart
  · exact h

private theorem target_le_of_aasNextEnd_lt (p : Fin n → ℝ) {start : ℕ} {target : ℝ}
    (hlt : aasNextEnd p start target < n) :
    target ≤ prefixSumNat p (aasNextEnd p start target) - prefixSumNat p start := by
  classical
  rcases Nat.find_spec (exists_aasNextEnd p start target) with h | ⟨_, _, h⟩
  · exact absurd h hlt.ne
  · exact h

private theorem lt_target_of_lt_aasNextEnd (p : Fin n → ℝ) {start : ℕ} {target : ℝ}
    {e : ℕ} (hse : start ≤ e) (he : e < aasNextEnd p start target) :
    prefixSumNat p e - prefixSumNat p start < target := by
  classical
  have hnot := Nat.find_min (exists_aasNextEnd p start target) he
  have hlt_n : e < n := lt_of_lt_of_le he (aasNextEnd_le_n p start target)
  by_contra hge
  exact hnot (Or.inr ⟨hse, hlt_n.le, not_lt.mp hge⟩)

private theorem aasNextEnd_le_of_target {p : Fin n → ℝ} {start e : ℕ} {target : ℝ}
    (hse : start ≤ e) (hen : e ≤ n) (ht : target ≤ prefixSumNat p e - prefixSumNat p start) :
    aasNextEnd p start target ≤ e := by
  classical
  exact Nat.find_min' (exists_aasNextEnd p start target) (Or.inr ⟨hse, hen, ht⟩)

/-- Cumulative job cutoff after the first `r` sorted machines under capacity targets `cap`
([Lavi2007], Definition 12.9 step (iii), p. 308). -/
private noncomputable def aasEndIdx (p : Fin n → ℝ) (cap : Fin m → ℝ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => if h : r < m then aasNextEnd p (aasEndIdx p cap r) (cap ⟨r, h⟩) else n

private theorem aasEndIdx_le_n (p : Fin n → ℝ) (cap : Fin m → ℝ) (r : ℕ) :
    aasEndIdx p cap r ≤ n := by
  cases r with
  | zero => exact Nat.zero_le n
  | succ r =>
    simp only [aasEndIdx]
    split_ifs
    · exact aasNextEnd_le_n _ _ _
    · exact le_rfl

private theorem aasEndIdx_mono (p : Fin n → ℝ) (cap : Fin m → ℝ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    aasEndIdx p cap r₁ ≤ aasEndIdx p cap r₂ := by
  induction r₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine ih.trans ?_
    simp only [aasEndIdx]
    split_ifs
    · exact start_le_aasNextEnd p (aasEndIdx_le_n p cap k) _
    · exact aasEndIdx_le_n p cap k

/-- Prefix monotonicity of `aasEndIdx`: if `cap₁ l ≤ cap₂ l` for all `l < r`, then
`aasEndIdx p cap₁ r ≤ aasEndIdx p cap₂ r`. -/
private theorem aasEndIdx_mono_of_cap_le {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {cap₁ cap₂ : Fin m → ℝ} {r : ℕ} (hr : r ≤ m)
    (hcap : ∀ l : Fin m, l.val < r → cap₁ l ≤ cap₂ l) :
    aasEndIdx p cap₁ r ≤ aasEndIdx p cap₂ r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    have hrm : r < m := by omega
    have hprev : aasEndIdx p cap₁ r ≤ aasEndIdx p cap₂ r :=
      ih (by omega) fun l hl => hcap l (Nat.lt_succ_of_lt hl)
    simp only [aasEndIdx, hrm, ↓reduceDIte]
    set e₂ := aasNextEnd p (aasEndIdx p cap₂ r) (cap₂ ⟨r, hrm⟩)
    by_cases he₂ : e₂ = n
    · rw [he₂]; exact aasNextEnd_le_n _ _ _
    · have hlt_n : e₂ < n := (aasNextEnd_le_n p _ _).lt_of_ne he₂
      have hstart_le : aasEndIdx p cap₁ r ≤ e₂ :=
        hprev.trans (start_le_aasNextEnd p (aasEndIdx_le_n p cap₂ r) _)
      have ht2 : cap₂ ⟨r, hrm⟩ ≤ prefixSumNat p e₂ - prefixSumNat p (aasEndIdx p cap₂ r) :=
        target_le_of_aasNextEnd_lt p hlt_n
      have hpmono : prefixSumNat p (aasEndIdx p cap₁ r) ≤ prefixSumNat p (aasEndIdx p cap₂ r) :=
        prefixSumNat_mono hp hprev
      have ht1 : cap₁ ⟨r, hrm⟩ ≤ prefixSumNat p e₂ - prefixSumNat p (aasEndIdx p cap₁ r) := by
        linarith [hcap ⟨r, hrm⟩ (Nat.lt_succ_self r)]
      exact aasNextEnd_le_of_target hstart_le hlt_n.le ht1

private theorem sum_cap_le_prefixSumNat_aasEndIdx {p : Fin n → ℝ} (cap : Fin m → ℝ) {r : ℕ}
    (hr : r ≤ m) (hlt : aasEndIdx p cap r < n) :
    (∑ l : Fin m with l.val < r, cap l) ≤ prefixSumNat p (aasEndIdx p cap r) := by
  induction r with
  | zero => simp [prefixSumNat_zero, aasEndIdx]
  | succ r ih =>
    have hrm : r < m := by omega
    have hprev_lt : aasEndIdx p cap r < n :=
      lt_of_le_of_lt (aasEndIdx_mono p cap (Nat.le_succ r)) hlt
    have hih := ih (by omega) hprev_lt
    have hstep : cap ⟨r, hrm⟩ ≤
        prefixSumNat p (aasEndIdx p cap (r + 1)) - prefixSumNat p (aasEndIdx p cap r) := by
      have hlt' : aasNextEnd p (aasEndIdx p cap r) (cap ⟨r, hrm⟩) < n := by
        simpa only [aasEndIdx, hrm, ↓reduceDIte] using hlt
      simpa only [aasEndIdx, hrm, ↓reduceDIte] using target_le_of_aasNextEnd_lt p hlt'
    have hnot : (⟨r, hrm⟩ : Fin m) ∉ Finset.univ.filter fun l : Fin m => l.val < r := by simp
    rw [filter_fin_lt_succ_eq_insert hrm, Finset.sum_insert hnot]
    linarith

/-- Sorted greedy assignment of Definition 12.9 step (iii) (p. 308): assigns job `j` to the first
sorted machine `r` with `j.val < aasEndIdx p cap (r.val + 1)` (or the last machine if `j` is a
zero-weight trailing job with `aasEndIdx p cap m ≤ j.val`). -/
private noncomputable def aasAssignSorted [NeZero m] (p : Fin n → ℝ) (cap : Fin m → ℝ)
    (j : Fin n) : Fin m := by
  classical
  exact if h : (Finset.univ.filter fun r : Fin m => j.val < aasEndIdx p cap (r.val + 1)).Nonempty
    then (Finset.univ.filter fun r : Fin m => j.val < aasEndIdx p cap (r.val + 1)).min' h
    else ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩

private theorem aasAssignSorted_eq_iff_lt [NeZero m] (p : Fin n → ℝ) (cap : Fin m → ℝ)
    {j : Fin n} (hj : j.val < aasEndIdx p cap m) (r : Fin m) :
    aasAssignSorted p cap j = r ↔
      aasEndIdx p cap r.val ≤ j.val ∧ j.val < aasEndIdx p cap (r.val + 1) := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun l : Fin m => j.val < aasEndIdx p cap (l.val + 1)
  have hS_ne : S.Nonempty := by
    refine ⟨⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    dsimp only
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))]
    exact hj
  have hdef : aasAssignSorted p cap j = S.min' hS_ne := by
    simp only [aasAssignSorted, hS_ne, ↓reduceDIte, S]
  rw [hdef]
  constructor
  · intro heq
    have hr_mem : r ∈ S := heq ▸ Finset.min'_mem S hS_ne
    refine ⟨?_, (Finset.mem_filter.mp hr_mem).2⟩
    by_contra hlt
    push Not at hlt
    rcases Nat.eq_zero_or_pos r.val with h0 | hpos
    · rw [h0, aasEndIdx] at hlt; omega
    · let rPrev : Fin m := ⟨r.val - 1, by omega⟩
      have hrPrev_mem : rPrev ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa only [rPrev, Nat.sub_add_cancel hpos] using hlt
      have hle : r ≤ rPrev := heq ▸ Finset.min'_le S rPrev hrPrev_mem
      have : r.val ≤ r.val - 1 := hle
      omega
  · rintro ⟨hlo, hhi⟩
    have hr_mem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi⟩
    refine le_antisymm (Finset.min'_le S r hr_mem) ?_
    by_contra hlt
    have hmin_lt : S.min' hS_ne < r := not_le.mp hlt
    have hmin_mem : S.min' hS_ne ∈ S := Finset.min'_mem S hS_ne
    have h1 : j.val < aasEndIdx p cap ((S.min' hS_ne).val + 1) := (Finset.mem_filter.mp hmin_mem).2
    have h2 : aasEndIdx p cap ((S.min' hS_ne).val + 1) ≤ aasEndIdx p cap r.val :=
      aasEndIdx_mono p cap hmin_lt
    omega

/-- Exact sorted work formula for `aasAssignSorted` whenever total capacity covers all jobs
(`∑ j, p j ≤ ∑ r, cap r`): machine `r` gets exact work
`prefixSumNat p (aasEndIdx p cap (r + 1)) - prefixSumNat p (aasEndIdx p cap r)`. -/
private theorem aasWorkSorted_eq [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {cap : Fin m → ℝ} (hcov : ∑ j : Fin n, p j ≤ ∑ r : Fin m, cap r) (r : Fin m) :
    (∑ j : Fin n with aasAssignSorted p cap j = r, p j) =
      prefixSumNat p (aasEndIdx p cap (r.val + 1)) - prefixSumNat p (aasEndIdx p cap r.val) := by
  have hzero_tail : ∀ j : Fin n, aasEndIdx p cap m ≤ j.val → p j = 0 := by
    intro j hj
    have hlt_n : aasEndIdx p cap m < n := lt_of_le_of_lt hj j.isLt
    have hsum_le := sum_cap_le_prefixSumNat_aasEndIdx cap le_rfl hlt_n
    have hflt_univ : (Finset.univ.filter fun l : Fin m => l.val < m) = Finset.univ := by
      ext l; simp
    rw [hflt_univ] at hsum_le
    have htail_sum : ∑ k : Fin n with aasEndIdx p cap m ≤ k.val, p k = 0 := by
      have hadd : prefixSumNat p (aasEndIdx p cap m) +
          ∑ k : Fin n with aasEndIdx p cap m ≤ k.val, p k = ∑ k : Fin n, p k := by
        have hdisj : Disjoint (Finset.univ.filter fun k : Fin n => k.val < aasEndIdx p cap m)
            (Finset.univ.filter fun k : Fin n => aasEndIdx p cap m ≤ k.val) :=
          Finset.disjoint_filter.mpr fun k _ h1 h2 => not_le.mpr h1 h2
        have hunion : (Finset.univ.filter fun k : Fin n => k.val < aasEndIdx p cap m) ∪
            (Finset.univ.filter fun k : Fin n => aasEndIdx p cap m ≤ k.val) = Finset.univ := by
          ext k
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        rw [prefixSumNat, ← Finset.sum_union hdisj, hunion]
      have hge0 : 0 ≤ ∑ k : Fin n with aasEndIdx p cap m ≤ k.val, p k :=
        Finset.sum_nonneg fun k _ => hp k
      linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hp k)).mp htail_sum j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  rw [prefixSumNat_sub_eq_filter p (aasEndIdx_mono p cap (Nat.le_succ r.val))]
  have hsub : (Finset.univ.filter fun j : Fin n =>
      aasEndIdx p cap r.val ≤ j.val ∧ j.val < aasEndIdx p cap (r.val + 1)) ⊆
      (Finset.univ.filter fun j : Fin n => aasAssignSorted p cap j = r) := by
    intro j hj
    obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hj).2
    have hlt_m : j.val < aasEndIdx p cap m :=
      lt_of_lt_of_le hhi (aasEndIdx_mono p cap (by omega))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      (aasAssignSorted_eq_iff_lt p cap hlt_m r).mpr ⟨hlo, hhi⟩⟩
  refine (Finset.sum_subset hsub ?_).symm
  intro j hj1 hj2
  have hassign : aasAssignSorted p cap j = r := (Finset.mem_filter.mp hj1).2
  by_cases hlt_m : j.val < aasEndIdx p cap m
  · exact (hj2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      (aasAssignSorted_eq_iff_lt p cap hlt_m r).mp hassign⟩)).elim
  · exact hzero_tail j (not_lt.mp hlt_m)

/-- Upper bound on sorted greedy work for `r.val ≥ 1` (`≤ 2 * T * d r`) and for `r.val = 0`
(`≤ (5 / 4) * T * d 0` when `m ≥ 2` and `d 1 ≤ (1 / 4) * d 0`, or `≤ T * d 0` when `m = 1`). -/
private theorem aasWorkSorted_upper_bound [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {d : Fin m → ℝ} (hd : ∀ r, 0 < d r) (hd_anti : Antitone d)
    (hgap : ∀ r : Fin m, 0 < r.val → d r ≤ (1 / 4 : ℝ) * d ⟨0, NeZero.pos m⟩) (r : Fin m) :
    let T := makespanLB p d
    let cap : Fin m → ℝ := fun l => T * d l
    (r.val = 0 → (∑ j : Fin n with aasAssignSorted p cap j = r, p j) ≤ (5 / 4 : ℝ) * cap r) ∧
      (0 < r.val → (∑ j : Fin n with aasAssignSorted p cap j = r, p j) ≤ 2 * cap r) := by
  intro T cap
  have hT : 0 ≤ T := makespanLB_nonneg hp hd
  have hcov : ∑ j : Fin n, p j ≤ ∑ l : Fin m, cap l := by
    simpa only [cap, Finset.mul_sum] using sum_jobs_le_makespanLB_mul_sum_speeds hp hd
  have hwork := aasWorkSorted_eq hp hcov r
  rw [hwork]
  set e0 := aasEndIdx p cap r.val
  set e1 := aasEndIdx p cap (r.val + 1)
  have he01 : e0 ≤ e1 := aasEndIdx_mono p cap (Nat.le_succ r.val)
  have hcap_nonneg : 0 ≤ cap r := mul_nonneg hT (hd r).le
  -- Handle `e0 = e1` immediately (work = 0).
  rcases he01.eq_or_lt with heq | hlt
  · rw [heq, sub_self]
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  -- Otherwise `e0 < e1 ≤ n`, so `e1 - 1 ≥ e0` and `e1 - 1 < n`.
  have he1_le_n : e1 ≤ n := aasEndIdx_le_n p cap (r.val + 1)
  let jLast : Fin n := ⟨e1 - 1, by omega⟩
  have he1_eq : e1 = jLast.val + 1 := by simp [jLast]; omega
  have hprev_lt : prefixSumNat p jLast.val - prefixSumNat p e0 < cap r := by
    have hlt_next : jLast.val < aasNextEnd p e0 (cap r) := by
      have hsub : e1 - 1 < e1 := Nat.sub_lt (by omega) zero_lt_one
      simpa only [e1, aasEndIdx, r.isLt, ↓reduceDIte, jLast] using hsub
    exact lt_target_of_lt_aasNextEnd p (show e0 ≤ e1 - 1 by omega) hlt_next
  have hdiff_eq : prefixSumNat p e1 - prefixSumNat p e0 =
      (prefixSumNat p jLast.val - prefixSumNat p e0) + p jLast := by
    rw [he1_eq, prefixSumNat_succ p jLast.isLt]; ring
  rw [hdiff_eq]
  obtain ⟨ij, hij_p, hij_pref⟩ := exists_jobLB_minimizer p d jLast
  have hB_le : jobPrefix p jLast ≤ T * speedPrefix d ij :=
    (div_le_iff₀ (speedPrefix_pos hd ij)).mp hij_pref
  constructor
  · intro hr0
    have hr_eq0 : r = ⟨0, NeZero.pos m⟩ := Fin.ext hr0
    have he0_zero : e0 = 0 := by simp [e0, hr0, aasEndIdx]
    by_cases hover : prefixSumNat p e1 ≤ cap r
    · rw [he0_zero, prefixSumNat_zero, sub_zero] at hdiff_eq ⊢
      linarith
    · push Not at hover
      have hsp0 : speedPrefix d ⟨0, NeZero.pos m⟩ = d ⟨0, NeZero.pos m⟩ := by
        have hflt : (Finset.univ.filter fun l : Fin m => l ≤ (⟨0, NeZero.pos m⟩ : Fin m)) =
            {⟨0, NeZero.pos m⟩} := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, Fin.le_def]
          omega
        rw [speedPrefix, hflt, Finset.sum_singleton]
      have hij_pos : 0 < ij.val := by
        by_contra hij0
        have hij_eq : ij = ⟨0, NeZero.pos m⟩ := Fin.ext (by omega)
        rw [hij_eq, hsp0] at hB_le
        rw [← prefixSumNat_eq_jobPrefix, ← he1_eq] at hB_le
        rw [hr_eq0] at hover
        dsimp only [cap] at hover
        linarith
      have hd_ij : d ij ≤ (1 / 4 : ℝ) * d r := hr_eq0 ▸ hgap ij hij_pos
      have hp_last : p jLast ≤ (1 / 4 : ℝ) * cap r := by
        have h1 : p jLast ≤ T * d ij := (div_le_iff₀ (hd ij)).mp hij_p
        have h2 : T * d ij ≤ T * ((1 / 4 : ℝ) * d r) := mul_le_mul_of_nonneg_left hd_ij hT
        dsimp only [cap]; linarith
      linarith
  · intro hr_pos
    rcases (hp jLast).eq_or_lt with hp0 | hp_pos
    · rw [← hp0, add_zero]; linarith
    · -- Show `r ≤ ij` so `d ij ≤ d r` and `p jLast ≤ T * d r = cap r`.
      have he0_lt_n : e0 < n := lt_of_lt_of_le hlt he1_le_n
      have hsum_before : T * speedBefore d r ≤ prefixSumNat p e0 := by
        have h1 := sum_cap_le_prefixSumNat_aasEndIdx cap r.isLt.le he0_lt_n
        simpa only [cap, speedBefore, Finset.mul_sum, Fin.lt_def] using h1
      have hB_gt : T * speedBefore d r < jobPrefix p jLast := by
        rw [← prefixSumNat_eq_jobPrefix, ← he1_eq, he1_eq, prefixSumNat_succ p jLast.isLt]
        have hle_j : prefixSumNat p e0 ≤ prefixSumNat p jLast.val :=
          prefixSumNat_mono hp (by simp [jLast]; omega)
        linarith
      have hr_le_ij : r ≤ ij := by
        by_contra hlt_ij
        have h1 : T * speedPrefix d ij ≤ T * speedBefore d r :=
          mul_le_mul_of_nonneg_left (speedBefore_le_speedPrefix_of_lt hd (not_le.mp hlt_ij)) hT
        linarith
      have hp_last : p jLast ≤ cap r := by
        have h1 : p jLast ≤ T * d ij := (div_le_iff₀ (hd ij)).mp hij_p
        have h2 : T * d ij ≤ T * d r := mul_le_mul_of_nonneg_left (hd_anti hr_le_ij) hT
        exact h1.trans h2
      linarith

end GreedyPrefix

/-! #### Observation 1, Approximation (`5`), Monotonicity (Lem. 12.10), and Theorem 12.11 -/

/-- **Observation 1 of §12.2.1** ([Lavi2007], p. 308): lowering any non-fastest machine's virtual
speed increases `makespanLB` by at most a factor of `5 / 4`. -/
private theorem makespanLB_aas_slow_le {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₀ i : M} (hne : i ≠ i₀)
    {s : M → ℝ} (hs : ∀ m, 0 < s m) {β : ℝ} (hβ : 0 < β) :
    haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
    let p := w ∘ descOrderEquiv w
    let d := aasVirtualSpeedFrom i₀ s
    let d' := Function.update d i β
    makespanLB p (d' ∘ descOrderEquiv d') ≤ (5 / 4 : ℝ) * makespanLB p (d ∘ descOrderEquiv d) := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  intro p d d'
  set ed := descOrderEquiv d
  set ed' := descOrderEquiv d'
  set T := makespanLB p (d ∘ ed)
  have hp : ∀ j, 0 ≤ p j := fun j => hw _
  have hd : ∀ m, 0 < d m := aasVirtualSpeedFrom_pos hs
  have hd' : ∀ m, 0 < d' m := fun m => by
    rcases eq_or_ne m i with rfl | hmi
    · simpa [d'] using hβ
    · simpa [d', Function.update_of_ne hmi] using hd m
  have hT0 : 0 ≤ T := makespanLB_nonneg hp fun r => hd (ed r)
  have hed0 : ed ⟨0, Fintype.card_pos⟩ = i₀ := descOrderEquiv_aasVirtualSpeedFrom_zero hs
  set r₀ : Fin (Fintype.card M) := ed.symm i
  have hr₀_pos : 0 < r₀.val := by
    by_contra h0
    have hr0_val : r₀.val = 0 := by omega
    have hr0_eq : r₀ = ⟨0, Fintype.card_pos⟩ := Fin.ext hr0_val
    have : i = i₀ := by rw [← ed.apply_symm_apply i, ← hed0]; exact congrArg ed hr0_eq
    exact hne this
  have hcard_ge2 : 2 ≤ Fintype.card M := by have := r₀.isLt; omega
  let xOrig : Fin (Fintype.card J) → Fin (Fintype.card M) → ℝ := fun j r =>
    if p j = 0 then (if r = ⟨0, Fintype.card_pos⟩ then 1 else 0)
    else fracJobWork p (d ∘ ed) j r / p j
  have hxO_nonneg : ∀ j r, 0 ≤ xOrig j r := fun j r => by
    dsimp only [xOrig]; split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact div_nonneg (fracJobWork_nonneg _ _ _ _) (hp j)
  have hxO_sum : ∀ j, ∑ r : Fin (Fintype.card M), xOrig j r = 1 := fun j => by
    dsimp only [xOrig]
    by_cases hp0 : p j = 0
    · simp only [hp0, ↓reduceIte]
      rw [Fintype.sum_eq_single ⟨0, Fintype.card_pos⟩
        (fun r hr => by simp only [hr, ↓reduceIte])]
      simp only [↓reduceIte]
    · simp only [hp0, ↓reduceIte, ← Finset.sum_div]
      rw [sum_fracJobWork_eq hp (s := d ∘ ed) (fun r => hd (ed r)) j]
      exact div_self hp0
  have hxO_mul : ∀ j r, xOrig j r * p j = fracJobWork p (d ∘ ed) j r := fun j r => by
    dsimp only [xOrig]
    by_cases hp0 : p j = 0
    · simp only [hp0, mul_zero]
      have hle := Finset.single_le_sum (fun k _ => fracJobWork_nonneg p (d ∘ ed) j k)
        (Finset.mem_univ r)
      rw [sum_fracJobWork_eq hp (s := d ∘ ed) (fun k => hd (ed k)) j, hp0] at hle
      exact (le_antisymm hle (fracJobWork_nonneg _ _ _ _)).symm
    · simp only [hp0, ↓reduceIte]
      exact div_mul_cancel₀ _ hp0
  have hxO_job : ∀ j r, 0 < xOrig j r → p j / d (ed r) ≤ T := fun j r hpos => by
    by_cases hp0 : p j = 0
    · rw [hp0, zero_div]; exact hT0
    · have hfw : 0 < fracJobWork p (d ∘ ed) j r := by
        have hpj : 0 < p j := (hp j).lt_of_ne' hp0
        have := mul_pos hpos hpj
        rwa [hxO_mul] at this
      exact job_div_speed_le_makespanLB_of_fracJobWork_pos hp (s := d ∘ ed)
        (fun k => hd (ed k)) (antitone_comp_descOrderEquiv d) hfw
  let xShiftM : Fin (Fintype.card J) → M → ℝ := fun j m =>
    let r := ed.symm m
    if r.val = 0 then xOrig j ⟨0, Fintype.card_pos⟩ + xOrig j ⟨1, by omega⟩
    else if h : r.val < r₀.val then xOrig j ⟨r.val + 1, by omega⟩
    else if r = r₀ then 0
    else xOrig j r
  let xNew : Fin (Fintype.card J) → Fin (Fintype.card M) → ℝ := fun j k => xShiftM j (ed' k)
  refine makespanLB_le_of_fracFeasible hp (antitone_comp_descOrderEquiv w)
    (fun k => hd' (ed' k)) (by positivity) xNew ?_ ?_ ?_ ?_
  · intro j k
    dsimp only [xNew, xShiftM]
    split_ifs
    · exact add_nonneg (hxO_nonneg _ _) (hxO_nonneg _ _)
    · exact hxO_nonneg _ _
    · exact le_rfl
    · exact hxO_nonneg _ _
  · intro j
    have hrew : ∑ k : Fin (Fintype.card M), xNew j k = ∑ m : M, xShiftM j m :=
      Equiv.sum_comp ed' (xShiftM j)
    rw [hrew, ← Equiv.sum_comp ed (xShiftM j)]
    have hsum_eq : ∑ r : Fin (Fintype.card M), xShiftM j (ed r) =
        ∑ r : Fin (Fintype.card M), xOrig j r := by
      have hterm : ∀ r : Fin (Fintype.card M), xShiftM j (ed r) =
          if r.val = 0 then xOrig j ⟨0, Fintype.card_pos⟩ + xOrig j ⟨1, by omega⟩
          else if h : r.val < r₀.val then xOrig j ⟨r.val + 1, by omega⟩
          else if r = r₀ then 0
          else xOrig j r := fun r => by simp [xShiftM]
      simp_rw [hterm]
      have hsplit_left :
          (∑ r : Fin (Fintype.card M) with r.val ≤ r₀.val,
            if r.val = 0 then xOrig j ⟨0, Fintype.card_pos⟩ + xOrig j ⟨1, by omega⟩
            else if h : r.val < r₀.val then xOrig j ⟨r.val + 1, by omega⟩
            else if r = r₀ then 0
            else xOrig j r) =
          ∑ r : Fin (Fintype.card M) with r.val ≤ r₀.val, xOrig j r := by
        have hmem_r0 : r₀ ∈ Finset.univ.filter fun r : Fin (Fintype.card M) => r.val ≤ r₀.val :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
        rw [← Finset.add_sum_erase _ _ hmem_r0]
        have hr0_val : (if r₀.val = 0 then xOrig j ⟨0, Fintype.card_pos⟩ + xOrig j ⟨1, by omega⟩
            else if h : r₀.val < r₀.val then xOrig j ⟨r₀.val + 1, by omega⟩
            else if r₀ = r₀ then 0 else xOrig j r₀) = 0 := by
          simp [hr₀_pos.ne']
        rw [hr0_val, zero_add]
        have h0_mem : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card M)) ∈
            (Finset.univ.filter fun r : Fin (Fintype.card M) => r.val ≤ r₀.val).erase r₀ :=
          Finset.mem_erase.mpr ⟨fun h => hr₀_pos.ne' (congrArg Fin.val h).symm,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩
        rw [← Finset.add_sum_erase _ _ h0_mem]
        simp only [↓reduceIte]
        have hmid : (∑ r ∈ ((Finset.univ.filter fun r : Fin (Fintype.card M) =>
              r.val ≤ r₀.val).erase r₀).erase ⟨0, Fintype.card_pos⟩,
            if r.val = 0 then xOrig j ⟨0, Fintype.card_pos⟩ + xOrig j ⟨1, by omega⟩
            else if h : r.val < r₀.val then xOrig j ⟨r.val + 1, by omega⟩
            else if r = r₀ then 0 else xOrig j r) =
            ∑ s ∈ ((Finset.univ.filter fun s : Fin (Fintype.card M) =>
              s.val ≤ r₀.val).erase ⟨0, Fintype.card_pos⟩).erase ⟨1, by omega⟩, xOrig j s := by
          refine Finset.sum_nbij'
            (fun r => if h : r.val + 1 < Fintype.card M then ⟨r.val + 1, h⟩ else r)
            (fun s => ⟨s.val - 1, by omega⟩) ?_ ?_ ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            have hne0 : r.val ≠ 0 := fun hv => hr.1 (Fin.ext hv)
            have hner : r.val ≠ r₀.val := fun hv => hr.2.1 (Fin.ext hv)
            have hlt : r.val + 1 < Fintype.card M := by have := r₀.isLt; omega
            simp only [hlt, ↓reduceDIte]
            refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
              fun h => by have := congrArg Fin.val h; dsimp at this; omega, by omega⟩
          · intro s hs
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            have hne1 : s.val ≠ 1 := fun hv => hs.1 (Fin.ext hv)
            have hne0 : s.val ≠ 0 := fun hv => hs.2.1 (Fin.ext hv)
            refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
              fun h => by have := congrArg Fin.val h; dsimp at this; omega, by omega⟩
          · intro r hr
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hr
            have hner : r.val ≠ r₀.val := fun hv => hr.2.1 (Fin.ext hv)
            have hlt : r.val + 1 < Fintype.card M := by have := r₀.isLt; omega
            ext; simp [hlt]
          · intro s hs
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hs
            have hne0 : s.val ≠ 0 := fun hv => hs.2.1 (Fin.ext hv)
            have hlt : s.val - 1 + 1 < Fintype.card M := by have := s.isLt; omega
            ext; simp only [hlt, ↓reduceDIte]; omega
          · intro r hr
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hr
            have hne0 : r.val ≠ 0 := fun hv => hr.1 (Fin.ext hv)
            have hner : r.val ≠ r₀.val := fun hv => hr.2.1 (Fin.ext hv)
            have hlt_r0 : r.val < r₀.val := by omega
            have hlt_m : r.val + 1 < Fintype.card M := by have := r₀.isLt; omega
            simp only [hne0, hlt_r0, hlt_m, ↓reduceIte, ↓reduceDIte]
        rw [hmid]
        have h0_mem' : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card M)) ∈
            Finset.univ.filter fun s : Fin (Fintype.card M) => s.val ≤ r₀.val :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩
        have h1_mem' : (⟨1, by omega⟩ : Fin (Fintype.card M)) ∈
            (Finset.univ.filter fun s : Fin (Fintype.card M) => s.val ≤ r₀.val).erase
              ⟨0, Fintype.card_pos⟩ :=
          Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff],
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀_pos⟩⟩
        rw [← Finset.add_sum_erase _ _ h0_mem', ← Finset.add_sum_erase _ _ h1_mem']
        ring
      have hdisj : Disjoint (Finset.univ.filter fun r : Fin (Fintype.card M) => r.val ≤ r₀.val)
          (Finset.univ.filter fun r : Fin (Fintype.card M) => r₀.val < r.val) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt.mpr h1 h2
      have hunion : (Finset.univ.filter fun r : Fin (Fintype.card M) => r.val ≤ r₀.val) ∪
          (Finset.univ.filter fun r : Fin (Fintype.card M) => r₀.val < r.val) = Finset.univ := by
        ext r
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj, hsplit_left]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hgt : r₀.val < r.val := (Finset.mem_filter.mp hr).2
      have hne0 : r.val ≠ 0 := by omega
      have hnotlt : ¬ r.val < r₀.val := by omega
      have hner0 : r ≠ r₀ := fun h => by subst h; omega
      simp [hne0, hnotlt, hner0]
    rw [hsum_eq, hxO_sum]
  · -- Per-job ratio `p j / d' (ed' k) ≤ (5/4) * T` whenever `xNew j k > 0`.
    intro j k hpos
    set m := ed' k
    set r := ed.symm m
    have hm_ne_i : m ≠ i := by
      intro hmi
      have hr_eq : r = r₀ := by simp only [r, r₀, hmi]
      have : xNew j k = 0 := by
        change (if r.val = 0 then xOrig j ⟨0, Fintype.card_pos⟩ + xOrig j ⟨1, by omega⟩
          else if h : r.val < r₀.val then xOrig j ⟨r.val + 1, by omega⟩
          else if r = r₀ then 0 else xOrig j r) = 0
        split_ifs with h0 hlt
        · have := congrArg Fin.val hr_eq; omega
        · have := congrArg Fin.val hr_eq; omega
        · rfl
      linarith
    have hd'_eq : d' m = d m := Function.update_of_ne hm_ne_i _ _
    have hdm_eq : d m = d (ed r) := by simp [r]
    change p j / d' m ≤ (5 / 4 : ℝ) * T
    rw [hd'_eq, hdm_eq]
    have hleT : p j / d (ed r) ≤ T := by
      dsimp only [xNew, xShiftM] at hpos
      change 0 < (if r.val = 0 then xOrig j ⟨0, Fintype.card_pos⟩ + xOrig j ⟨1, by omega⟩
        else if h : r.val < r₀.val then xOrig j ⟨r.val + 1, by omega⟩
        else if r = r₀ then 0 else xOrig j r) at hpos
      split_ifs at hpos with h0 hlt hr0
      · have hr_eq0 : r = ⟨0, Fintype.card_pos⟩ := Fin.ext h0
        rcases lt_or_ge 0 (xOrig j ⟨0, Fintype.card_pos⟩) with h0pos | h0le
        · exact hr_eq0 ▸ hxO_job j ⟨0, Fintype.card_pos⟩ h0pos
        · have h1pos : 0 < xOrig j ⟨1, by omega⟩ := by linarith
          have h1 := hxO_job j ⟨1, by omega⟩ h1pos
          have hd_le : d (ed ⟨1, by omega⟩) ≤ d (ed r) :=
            antitone_comp_descOrderEquiv d (by simp [hr_eq0])
          exact (div_le_div_of_nonneg_left (hp j) (hd _) hd_le).trans h1
      · have h1 := hxO_job j ⟨r.val + 1, by omega⟩ hpos
        have hd_le : d (ed ⟨r.val + 1, by omega⟩) ≤ d (ed r) :=
          antitone_comp_descOrderEquiv d (by simp [Fin.le_def])
        exact (div_le_div_of_nonneg_left (hp j) (hd _) hd_le).trans h1
      · linarith
      · exact hxO_job j r hpos
    linarith
  · -- Per-machine load `(∑ j, xNew j k * p j) / d' (ed' k) ≤ (5/4) * T`.
    intro k
    set m := ed' k
    set r := ed.symm m
    have hload_orig : ∀ l : Fin (Fintype.card M),
        ∑ j : Fin (Fintype.card J), xOrig j l * p j ≤ T * d (ed l) := fun l => by
      simp_rw [hxO_mul]
      rw [sum_fracJobWork_jobs hp (s := d ∘ ed) (fun q => hd (ed q)) l]
      exact min_le_left _ _
    by_cases hmi : m = i
    · have hr_eq : r = r₀ := by simp only [r, r₀, hmi]
      have hsum0 : ∑ j : Fin (Fintype.card J), xNew j k * p j = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have : xNew j k = 0 := by
            change (if r.val = 0 then xOrig j ⟨0, Fintype.card_pos⟩ + xOrig j ⟨1, by omega⟩
              else if h : r.val < r₀.val then xOrig j ⟨r.val + 1, by omega⟩
              else if r = r₀ then 0 else xOrig j r) = 0
            split_ifs with h0 hlt
            · have := congrArg Fin.val hr_eq; omega
            · have := congrArg Fin.val hr_eq; omega
            · rfl
          rw [this, zero_mul]
      rw [hsum0, zero_div]
      positivity
    · have hm_ne_i : m ≠ i := hmi
      have hd'_eq : d' m = d (ed r) :=
        (Function.update_of_ne hm_ne_i _ _).trans (by simp [r])
      change (∑ j : Fin (Fintype.card J), xNew j k * p j) / d' m ≤ (5 / 4 : ℝ) * T
      rw [hd'_eq, div_le_iff₀ (hd (ed r))]
      by_cases h0 : r.val = 0
      · have hr_eq0 : r = ⟨0, Fintype.card_pos⟩ := Fin.ext h0
        have hsum : ∑ j : Fin (Fintype.card J), xNew j k * p j =
            (∑ j, xOrig j ⟨0, Fintype.card_pos⟩ * p j) +
            (∑ j, xOrig j ⟨1, by omega⟩ * p j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have : xNew j k = xOrig j ⟨0, Fintype.card_pos⟩ + xOrig j ⟨1, by omega⟩ := by
            simp only [xNew, xShiftM, m, r, h0, ↓reduceIte]
          rw [this, add_mul]
        rw [hsum]
        have h1ne0 : ed ⟨1, by omega⟩ ≠ i₀ := by
          intro heq
          have h := ed.injective (heq.trans hed0.symm)
          have := congrArg Fin.val h; simp at this
        have hq : d (ed ⟨1, by omega⟩) ≤ (1 / 4 : ℝ) * d (ed r) := by
          rw [hr_eq0, hed0]
          exact aasVirtualSpeedFrom_le_quarter_self hs h1ne0
        have hl0 : ∑ j, xOrig j ⟨0, Fintype.card_pos⟩ * p j ≤ T * d (ed r) := by
          simpa only [← hr_eq0] using hload_orig ⟨0, Fintype.card_pos⟩
        have hl1 := hload_orig ⟨1, by omega⟩
        have h1' : T * d (ed ⟨1, by omega⟩) ≤ T * ((1 / 4 : ℝ) * d (ed r)) :=
          mul_le_mul_of_nonneg_left hq hT0
        linarith
      · by_cases hlt : r.val < r₀.val
        · have hsum : ∑ j : Fin (Fintype.card J), xNew j k * p j =
              ∑ j, xOrig j ⟨r.val + 1, by omega⟩ * p j :=
            Finset.sum_congr rfl fun j _ => by
              have : xNew j k = xOrig j ⟨r.val + 1, by omega⟩ := by
                simp only [xNew, xShiftM, m, r, h0, hlt, ↓reduceIte, ↓reduceDIte]
              rw [this]
          rw [hsum]
          have hd_le : d (ed ⟨r.val + 1, by omega⟩) ≤ d (ed r) :=
            antitone_comp_descOrderEquiv d (by simp [Fin.le_def])
          have h1 := hload_orig ⟨r.val + 1, by omega⟩
          have h2 : T * d (ed ⟨r.val + 1, by omega⟩) ≤ T * d (ed r) :=
            mul_le_mul_of_nonneg_left hd_le hT0
          have h3 : 0 ≤ T * d (ed r) := mul_nonneg hT0 (hd (ed r)).le
          linarith
        · have hner0 : r ≠ r₀ := fun h => hm_ne_i (by
            have := congrArg ed h; simpa [r, r₀] using this)
          have hsum : ∑ j : Fin (Fintype.card J), xNew j k * p j =
              ∑ j, xOrig j r * p j :=
            Finset.sum_congr rfl fun j _ => by
              have : xNew j k = xOrig j r := by
                simp only [xNew, xShiftM, m, r, h0, hlt, hner0, ↓reduceIte, ↓reduceDIte]
              rw [this]
          rw [hsum]
          have h1 := hload_orig r
          have h3 : 0 ≤ T * d (ed r) := mul_nonneg hT0 (hd (ed r)).le
          linarith

/-- Andelman–Azar–Sorani schedule parameterized by a designated fastest machine `i₀` and speed
vector `s : M → ℝ`. -/
private noncomputable def aasAllocFrom {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] (w : J → ℝ) (i₀ : M) (s : M → ℝ) (j : J) : M :=
  haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  let d := aasVirtualSpeedFrom i₀ s
  let ed := descOrderEquiv d
  let eJ := descOrderEquiv w
  let p := w ∘ eJ
  let T := makespanLB p (d ∘ ed)
  ed (aasAssignSorted p (fun r => T * (d ∘ ed) r) (eJ.symm j))

/-- The **Andelman–Azar–Sorani deterministic schedule** ([Lavi2007], Definition 12.9, p. 308):
picks the fastest machine `i₀` (breaking ties by `LinearOrder M`), computes virtual speeds `d`,
sorts machines by `(d, index)`, and runs greedy capacity-`T_LB(d) * d_r` assignment. -/
noncomputable def aasAlloc {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] (w : J → ℝ) (c : M → ℝ) (j : J) : M :=
  let s : M → ℝ := fun k => (c k)⁻¹
  let i₀ : M := descOrderEquiv s ⟨0, Fintype.card_pos⟩
  aasAllocFrom w i₀ s j

/-- Work assigned to machine `i` under `aasAlloc`. -/
@[expose] noncomputable def aasWork {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] (w : J → ℝ) (c : M → ℝ) (i : M) : ℝ :=
  work w (aasAlloc w c) i

private theorem work_aasAllocFrom_eq {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₀ : M} {s : M → ℝ}
    (hs : ∀ m, 0 < s m) (i : M) :
    haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
    let d := aasVirtualSpeedFrom i₀ s
    let ed := descOrderEquiv d
    let p := w ∘ descOrderEquiv w
    let T := makespanLB p (d ∘ ed)
    let cap : Fin (Fintype.card M) → ℝ := fun r => T * (d ∘ ed) r
    work w (aasAllocFrom w i₀ s) i =
      prefixSumNat p (aasEndIdx p cap ((ed.symm i).val + 1)) -
        prefixSumNat p (aasEndIdx p cap (ed.symm i).val) := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  intro d ed p T cap
  set eJ := descOrderEquiv w
  have hwork : work w (aasAllocFrom w i₀ s) i =
      ∑ j : Fin (Fintype.card J) with aasAssignSorted p cap j = ed.symm i, p j := by
    rw [work]
    refine (Finset.sum_equiv eJ ?_ ?_).symm
    · intro j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change aasAssignSorted p cap j = ed.symm i ↔
        ed (aasAssignSorted p cap (eJ.symm (eJ j))) = i
      rw [eJ.symm_apply_apply]
      exact ⟨fun h => by rw [h, ed.apply_symm_apply], fun h => by rw [← h, ed.symm_apply_apply]⟩
    · intro j _; rfl
  rw [hwork]
  have hcov : ∑ j : Fin (Fintype.card J), p j ≤ ∑ r : Fin (Fintype.card M), cap r := by
    have := sum_jobs_le_makespanLB_mul_sum_speeds (p := p) (s := d ∘ ed) (fun j => hw (eJ j))
      (fun r => aasVirtualSpeedFrom_pos hs (ed r))
    simpa only [cap, Finset.mul_sum] using this
  exact aasWorkSorted_eq (fun j => hw (eJ j)) hcov (ed.symm i)

private theorem work_aasAllocFrom_bounds {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₀ : M} {s : M → ℝ}
    (hs : ∀ m, 0 < s m) (i : M) :
    haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
    let d := aasVirtualSpeedFrom i₀ s
    let ed := descOrderEquiv d
    let T := makespanLB (w ∘ descOrderEquiv w) (d ∘ ed)
    (i = i₀ → work w (aasAllocFrom w i₀ s) i ≤ (5 / 4 : ℝ) * (T * d i)) ∧
      (i ≠ i₀ → work w (aasAllocFrom w i₀ s) i ≤ 2 * (T * d i)) := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  intro d ed T
  set eJ := descOrderEquiv w
  set p := w ∘ eJ
  set cap : Fin (Fintype.card M) → ℝ := fun r => T * (d ∘ ed) r
  have hed0 : ed ⟨0, Fintype.card_pos⟩ = i₀ := descOrderEquiv_aasVirtualSpeedFrom_zero hs
  have hgap : ∀ r : Fin (Fintype.card M), 0 < r.val →
      (d ∘ ed) r ≤ (1 / 4 : ℝ) * (d ∘ ed) ⟨0, Fintype.card_pos⟩ := fun r hr => by
    simp only [Function.comp_apply, hed0]
    have hne : ed r ≠ i₀ := fun heq => by
      have hval : r.val = 0 := congrArg Fin.val (ed.injective (heq.trans hed0.symm))
      omega
    exact aasVirtualSpeedFrom_le_quarter_self hs hne
  have hwork : work w (aasAllocFrom w i₀ s) i =
      ∑ j : Fin (Fintype.card J) with aasAssignSorted p cap j = ed.symm i, p j := by
    rw [work]
    refine (Finset.sum_equiv eJ ?_ ?_).symm
    · intro j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change aasAssignSorted p cap j = ed.symm i ↔
        ed (aasAssignSorted p cap (eJ.symm (eJ j))) = i
      rw [eJ.symm_apply_apply]
      exact ⟨fun h => by rw [h, ed.apply_symm_apply], fun h => by rw [← h, ed.symm_apply_apply]⟩
    · intro j _; rfl
  rw [hwork]
  obtain ⟨h0, hpos⟩ := aasWorkSorted_upper_bound (p := p) (d := d ∘ ed) (fun j => hw (eJ j))
    (fun r => aasVirtualSpeedFrom_pos hs (ed r)) (antitone_comp_descOrderEquiv d) hgap (ed.symm i)
  have hcap_i : T * (d ∘ ed) (ed.symm i) = T * d i := by simp
  constructor
  · intro hi
    have hr0 : (ed.symm i).val = 0 := by
      have : ed.symm i = ⟨0, Fintype.card_pos⟩ := by rw [hi, ← hed0, ed.symm_apply_apply]
      simp [this]
    have h0' := h0 hr0
    change ∑ j with aasAssignSorted p cap j = ed.symm i, p j ≤ (5 / 4 : ℝ) * cap (ed.symm i) at h0'
    rwa [show cap (ed.symm i) = T * d i from hcap_i] at h0'
  · intro hne
    have hrpos : 0 < (ed.symm i).val := by
      by_contra h0'
      have hv : (ed.symm i).val = 0 := by omega
      have : ed.symm i = ⟨0, Fintype.card_pos⟩ := Fin.ext hv
      exact hne (by rw [← ed.apply_symm_apply i, this, hed0])
    have hpos' := hpos hrpos
    change ∑ j with aasAssignSorted p cap j = ed.symm i, p j ≤ 2 * cap (ed.symm i) at hpos'
    rwa [show cap (ed.symm i) = T * d i from hcap_i] at hpos'

/-- **Theorem 12.11 (`5`-approximation)** ([Lavi2007], §12.2.1, pp. 308–309):
`aasAlloc w c` achieves makespan at most `5 * makespanLBOf w c ≤ 5 * optRelatedMakespan w c`. -/
theorem relatedMakespan_aasAlloc_le {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {c : M → ℝ} (hc : c ∈ posCosts) :
    relatedMakespan w c (aasAlloc w c) ≤ 5 * optRelatedMakespan w c := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (makespanLBOf_le_optRelatedMakespan hw hc)
    (by norm_num))
  rw [relatedMakespan_le_iff]
  intro i
  set s : M → ℝ := fun k => (c k)⁻¹
  have hs : ∀ m, 0 < s m := fun m => inv_pos.mpr (hc m)
  set i₀ : M := descOrderEquiv s ⟨0, Fintype.card_pos⟩
  have hmax : ∀ m, s m ≤ s i₀ := descOrderEquiv_zero_max s
  set d := aasVirtualSpeedFrom i₀ s
  set ed := descOrderEquiv d
  set p := w ∘ descOrderEquiv w
  set Td := makespanLB p (d ∘ ed)
  set Ts := makespanLB p (s ∘ descOrderEquiv s)
  -- `Td ≤ (5 / 2) * Ts` since `(2 / 5) * s m ≤ d m` for all `m`.
  have hTd_le : Td ≤ (5 / 2 : ℝ) * Ts := by
    have hscaled : makespanLB p (fun k => (2 / 5 : ℝ) * (s ∘ descOrderEquiv s) k) =
        Ts / (2 / 5 : ℝ) := makespanLB_const_mul p (s ∘ descOrderEquiv s) (by norm_num)
    have hle_scaled : Td ≤ makespanLB p (fun k => (2 / 5 : ℝ) * (s ∘ descOrderEquiv s) k) := by
      refine makespanLB_anti_of_le (fun j => hw _) (fun k => mul_pos (by norm_num) (hs _)) ?_
      intro k
      have hmono := descOrderEquiv_mono_of_le (two_fifths_mul_le_aasVirtualSpeedFrom hs hmax) k
      rw [descOrderEquiv_const_mul s (by norm_num : (0 : ℝ) < 2 / 5)] at hmono
      exact hmono
    rw [hscaled] at hle_scaled
    linarith
  obtain ⟨hb0, hbne⟩ := work_aasAllocFrom_bounds (i₀ := i₀) hw hs i
  have hci : c i * s i = 1 := mul_inv_cancel₀ (hc i).ne'
  have hTd0 : 0 ≤ Td := makespanLB_nonneg (fun j => hw _) fun r => aasVirtualSpeedFrom_pos hs (ed r)
  change c i * work w (aasAllocFrom w i₀ s) i ≤ 5 * Ts
  by_cases hi0 : i = i₀
  · have hdi : d i = (8 / 5 : ℝ) * s i := by simp [d, aasVirtualSpeedFrom, hi0]
    have hw_le : work w (aasAllocFrom w i₀ s) i ≤ 2 * Td * s i := by
      have := hb0 hi0; change work w (aasAllocFrom w i₀ s) i ≤ (5 / 4 : ℝ) * (Td * d i) at this
      rw [hdi] at this; linarith
    calc c i * work w (aasAllocFrom w i₀ s) i
      _ ≤ c i * (2 * Td * s i) := mul_le_mul_of_nonneg_left hw_le (hc i).le
      _ = 2 * Td * (c i * s i) := by ring
      _ = 2 * Td := by rw [hci, mul_one]
      _ ≤ 5 * Ts := by linarith
  · have hdi_le : d i ≤ s i := aasVirtualSpeedFrom_le_of_ne hs hi0
    have hw_le : work w (aasAllocFrom w i₀ s) i ≤ 2 * Td * s i := by
      have h1 := hbne hi0; change work w (aasAllocFrom w i₀ s) i ≤ 2 * (Td * d i) at h1
      have h2 : Td * d i ≤ Td * s i := mul_le_mul_of_nonneg_left hdi_le hTd0
      linarith
    calc c i * work w (aasAllocFrom w i₀ s) i
      _ ≤ c i * (2 * Td * s i) := mul_le_mul_of_nonneg_left hw_le (hc i).le
      _ = 2 * Td * (c i * s i) := by ring
      _ = 2 * Td := by rw [hci, mul_one]
      _ ≤ 5 * Ts := by linarith

/-- Case A of Lemma 12.10: when the designated fastest machine `i₀` slows down to `x ≤ s i₀`, its
assigned work under `aasAllocFrom w i₀` does not increase. -/
private theorem aasWorkFrom_mono_fastest {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₀ : M} {s : M → ℝ}
    (hs : ∀ m, 0 < s m) {x : ℝ} (hx : 0 < x) (hxle : x ≤ s i₀) :
    work w (aasAllocFrom w i₀ (Function.update s i₀ x)) i₀ ≤ work w (aasAllocFrom w i₀ s) i₀ := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  set s' := Function.update s i₀ x
  have hs' : ∀ m, 0 < s' m := fun m => by
    rcases eq_or_ne m i₀ with rfl | hne
    · simpa [s'] using hx
    · simpa [s', Function.update_of_ne hne] using hs m
  set d := aasVirtualSpeedFrom i₀ s
  set d' := aasVirtualSpeedFrom i₀ s'
  set ed := descOrderEquiv d
  set ed' := descOrderEquiv d'
  set p := w ∘ descOrderEquiv w
  set T := makespanLB p (d ∘ ed)
  set T' := makespanLB p (d' ∘ ed')
  set γ := x / s i₀
  have hγ : 0 < γ := div_pos hx (hs i₀)
  obtain ⟨hd'_self, hd'_ge⟩ := aasVirtualSpeedFrom_update_fastest_ge hs hx hxle
  -- `T' ≤ T / γ`, hence `T' * d' i₀ ≤ T * d i₀`.
  have hT'_le : T' ≤ T / γ := by
    have hscaled : makespanLB p (fun k => γ * (d ∘ ed) k) = T / γ :=
      makespanLB_const_mul p (d ∘ ed) hγ
    rw [← hscaled]
    refine makespanLB_anti_of_le (fun j => hw _)
      (fun k => mul_pos hγ (aasVirtualSpeedFrom_pos hs (ed k))) ?_
    intro k
    have hmono := descOrderEquiv_mono_of_le hd'_ge k
    rw [descOrderEquiv_const_mul d hγ] at hmono
    exact hmono
  have hcap0_le : T' * d' i₀ ≤ T * d i₀ := by
    have hd'_eq : d' i₀ = γ * d i₀ := hd'_self
    rw [hd'_eq]
    calc T' * (γ * d i₀)
      _ ≤ (T / γ) * (γ * d i₀) :=
          mul_le_mul_of_nonneg_right hT'_le (mul_pos hγ (aasVirtualSpeedFrom_pos hs i₀)).le
      _ = T * d i₀ := by field_simp [hγ.ne']
  rw [work_aasAllocFrom_eq hw hs' i₀, work_aasAllocFrom_eq hw hs i₀]
  have hed0 : ed ⟨0, Fintype.card_pos⟩ = i₀ := descOrderEquiv_aasVirtualSpeedFrom_zero (i₀ := i₀) hs
  have hed'0 : ed' ⟨0, Fintype.card_pos⟩ = i₀ :=
    descOrderEquiv_aasVirtualSpeedFrom_zero (i₀ := i₀) hs'
  have hr0 : ed.symm i₀ = ⟨0, Fintype.card_pos⟩ := by rw [← hed0, ed.symm_apply_apply]
  have hr0' : ed'.symm i₀ = ⟨0, Fintype.card_pos⟩ := by rw [← hed'0, ed'.symm_apply_apply]
  change prefixSumNat p (aasEndIdx p (fun r => T' * (d' ∘ ed') r) ((ed'.symm i₀).val + 1)) -
      prefixSumNat p (aasEndIdx p (fun r => T' * (d' ∘ ed') r) (ed'.symm i₀).val) ≤
    prefixSumNat p (aasEndIdx p (fun r => T * (d ∘ ed) r) ((ed.symm i₀).val + 1)) -
      prefixSumNat p (aasEndIdx p (fun r => T * (d ∘ ed) r) (ed.symm i₀).val)
  rw [hr0, hr0']
  simp only [aasEndIdx, prefixSumNat_zero, sub_zero, Fintype.card_pos, ↓reduceDIte]
  refine prefixSumNat_mono (fun j => hw _) ?_
  have hcap_le : ∀ l : Fin (Fintype.card M), l.val < 1 →
      T' * (d' ∘ ed') l ≤ T * (d ∘ ed) l := fun l hl => by
    have hl0 : l = ⟨0, Fintype.card_pos⟩ := Fin.ext (Nat.lt_one_iff.mp hl)
    rw [hl0]
    simp only [Function.comp_apply, hed0, hed'0]
    exact hcap0_le
  simpa only [aasEndIdx, Fintype.card_pos, ↓reduceDIte] using
    aasEndIdx_mono_of_cap_le (p := p) (fun j => hw _) (r := 1) Fintype.card_pos hcap_le

/-- Case B of Lemma 12.10: when a non-fastest machine `i ≠ i₀` slows down to `x ≤ s i`, its
assigned work under `aasAllocFrom w i₀` does not increase. -/
private theorem aasWorkFrom_mono_nonfastest {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₀ i : M} (hne : i ≠ i₀)
    {s : M → ℝ} (hs : ∀ m, 0 < s m) {x : ℝ} (hx : 0 < x) (hxle : x ≤ s i) :
    work w (aasAllocFrom w i₀ (Function.update s i x)) i ≤ work w (aasAllocFrom w i₀ s) i := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  set s' := Function.update s i x
  have hs' : ∀ m, 0 < s' m := fun m => by
    rcases eq_or_ne m i with rfl | hmi
    · simpa [s'] using hx
    · simpa [s', Function.update_of_ne hmi] using hs m
  set d := aasVirtualSpeedFrom i₀ s
  set d' := aasVirtualSpeedFrom i₀ s'
  obtain ⟨hd'_other, hd'_cases⟩ := aasVirtualSpeedFrom_update_ne_cases hs hne hx hxle
  rcases hd'_cases with hd'_eq | hd'_drop
  · -- Same breakpoint: `d' = d` identically!
    have hdeq : d' = d := funext fun m => by
      rcases eq_or_ne m i with rfl | hmi
      · exact hd'_eq
      · exact hd'_other m hmi
    have hwork_eq : work w (aasAllocFrom w i₀ s') i = work w (aasAllocFrom w i₀ s) i := by
      rw [work_aasAllocFrom_eq hw hs' i, work_aasAllocFrom_eq hw hs i]
      simp only [d', d] at hdeq
      simp only [hdeq]
    exact hwork_eq.le
  · -- Dropped at least one breakpoint: `d' = Function.update d i (d' i)`, `d' i ≤ (2/5) * d i`.
    have hd'_upd : d' = Function.update d i (d' i) := funext fun m => by
      rcases eq_or_ne m i with rfl | hmi
      · simp
      · rw [Function.update_of_ne hmi]; exact hd'_other m hmi
    have hd_pos : 0 < d i := aasVirtualSpeedFrom_pos hs i
    have hd'_pos : 0 < d' i := aasVirtualSpeedFrom_pos hs' i
    have hd'_lt : d' i < d i := by linarith
    set ed := descOrderEquiv d
    set ed' := descOrderEquiv d'
    set p := w ∘ descOrderEquiv w
    set T := makespanLB p (d ∘ ed)
    set T' := makespanLB p (d' ∘ ed')
    set cap : Fin (Fintype.card M) → ℝ := fun r => T * (d ∘ ed) r
    set cap' : Fin (Fintype.card M) → ℝ := fun r => T' * (d' ∘ ed') r
    have hp : ∀ j, 0 ≤ p j := fun j => hw _
    have hT0 : 0 ≤ T := makespanLB_nonneg hp fun r => aasVirtualSpeedFrom_pos hs (ed r)
    -- `T ≤ T' ≤ (5 / 4) * T`.
    have hT_le_T' : T ≤ T' := by
      refine makespanLB_anti_of_le hp (fun r => aasVirtualSpeedFrom_pos hs' (ed' r)) ?_
      intro k
      refine descOrderEquiv_mono_of_le (fun m => ?_) k
      rw [hd'_upd]
      rcases eq_or_ne m i with rfl | hmi
      · simpa using hd'_lt.le
      · simp [Function.update_of_ne hmi]
    have hT'_le : T' ≤ (5 / 4 : ℝ) * T := by
      have h := makespanLB_aas_slow_le hw hne hs hd'_pos
      change makespanLB p (Function.update d i (d' i) ∘
        descOrderEquiv (Function.update d i (d' i))) ≤ (5 / 4 : ℝ) * T at h
      rwa [← hd'_upd] at h
    by_cases hfull : aasEndIdx p cap ((ed.symm i).val + 1) < Fintype.card J
    · -- Machine `i` was full under `d`: `work ≥ T * d i`, while `work' ≤ 2 * T' * d' i ≤ T * d i`.
      have hge : T * d i ≤ work w (aasAllocFrom w i₀ s) i := by
        rw [work_aasAllocFrom_eq hw hs i]
        change T * d i ≤ prefixSumNat p (aasEndIdx p cap ((ed.symm i).val + 1)) -
          prefixSumNat p (aasEndIdx p cap (ed.symm i).val)
        have hlt' : aasNextEnd p (aasEndIdx p cap (ed.symm i).val) (cap (ed.symm i)) <
            Fintype.card J := by
          simpa only [aasEndIdx, (ed.symm i).isLt, ↓reduceDIte] using hfull
        have ht := target_le_of_aasNextEnd_lt p hlt'
        have hcap_eq : cap (ed.symm i) = T * d i := by simp [cap]
        have hstep_eq : aasEndIdx p cap ((ed.symm i).val + 1) =
            aasNextEnd p (aasEndIdx p cap (ed.symm i).val) (cap (ed.symm i)) := by
          simp only [aasEndIdx, (ed.symm i).isLt, ↓reduceDIte]
        rw [hstep_eq, ← hcap_eq]
        exact ht
      have hle : work w (aasAllocFrom w i₀ s') i ≤ 2 * (T' * d' i) :=
        (work_aasAllocFrom_bounds hw hs' i).2 hne
      have hprod : 2 * (T' * d' i) ≤ T * d i := by
        have h1 : T' * d' i ≤ ((5 / 4 : ℝ) * T) * ((2 / 5 : ℝ) * d i) :=
          mul_le_mul hT'_le hd'_drop hd'_pos.le (by positivity)
        linarith
      exact hle.trans (hprod.trans hge)
    · have he1_eq : aasEndIdx p cap ((ed.symm i).val + 1) = Fintype.card J :=
        le_antisymm (aasEndIdx_le_n p cap _) (not_lt.mp hfull)
      obtain ⟨hpref_eq, hrank_le⟩ := descOrderEquiv_update_prefix_eq hd'_lt
      have hed'_eq : ed' = descOrderEquiv (Function.update d i (d' i)) :=
        congrArg descOrderEquiv hd'_upd
      have hpref_eq' : ∀ k : Fin (Fintype.card M), k < ed.symm i → ed' k = ed k := fun k hk => by
        rw [hed'_eq]; exact hpref_eq k hk
      have hrank_le' : ed.symm i ≤ ed'.symm i := by
        rw [hed'_eq]; exact hrank_le
      have hcap_le : ∀ l : Fin (Fintype.card M), l.val < (ed.symm i).val → cap l ≤ cap' l := by
        intro l hl
        have hlt_l : l < ed.symm i := hl
        have hne_l : ed l ≠ i := fun h => hlt_l.ne (by rw [← h, ed.symm_apply_apply])
        have hd_eq : (d' ∘ ed') l = (d ∘ ed) l := by
          simp only [Function.comp_apply, hpref_eq' l hlt_l]
          rw [hd'_upd, Function.update_of_ne hne_l]
        simp only [cap, cap', hd_eq]
        exact mul_le_mul_of_nonneg_right hT_le_T' (aasVirtualSpeedFrom_pos hs (ed l)).le
      have hstart_le : aasEndIdx p cap (ed.symm i).val ≤ aasEndIdx p cap' (ed'.symm i).val :=
        (aasEndIdx_mono_of_cap_le hp (ed.symm i).isLt.le hcap_le).trans
          (aasEndIdx_mono p cap' hrank_le')
      rw [work_aasAllocFrom_eq hw hs' i, work_aasAllocFrom_eq hw hs i]
      change prefixSumNat p (aasEndIdx p cap' ((ed'.symm i).val + 1)) -
          prefixSumNat p (aasEndIdx p cap' (ed'.symm i).val) ≤
        prefixSumNat p (aasEndIdx p cap ((ed.symm i).val + 1)) -
          prefixSumNat p (aasEndIdx p cap (ed.symm i).val)
      rw [he1_eq]
      have h1 : prefixSumNat p (aasEndIdx p cap' ((ed'.symm i).val + 1)) ≤
          prefixSumNat p (Fintype.card J) :=
        prefixSumNat_mono hp (aasEndIdx_le_n p cap' _)
      have h2 : prefixSumNat p (aasEndIdx p cap (ed.symm i).val) ≤
          prefixSumNat p (aasEndIdx p cap' (ed'.symm i).val) :=
        prefixSumNat_mono hp hstart_le
      linarith

/-- Bridge step of Case C of Lemma 12.10: when `s i₁ = s i₂` (both maximal), switching the
designated fastest machine from `i₁` to `i₂` does not increase machine `i₁`'s assigned work. -/
private theorem aasWorkFrom_swap_fastest {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {i₁ i₂ : M} (hne : i₁ ≠ i₂)
    {s : M → ℝ} (hs : ∀ m, 0 < s m) (heq : s i₁ = s i₂) :
    work w (aasAllocFrom w i₂ s) i₁ ≤ work w (aasAllocFrom w i₁ s) i₁ := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  set d₁ := aasVirtualSpeedFrom i₁ s
  set d₂ := aasVirtualSpeedFrom i₂ s
  set e₁ := descOrderEquiv d₁
  set e₂ := descOrderEquiv d₂
  set p := w ∘ descOrderEquiv w
  set T₁ := makespanLB p (d₁ ∘ e₁)
  set T₂ := makespanLB p (d₂ ∘ e₂)
  have hT_eq : T₂ = T₁ := by
    have hcomp : d₂ = d₁ ∘ Equiv.swap i₁ i₂ := funext (aasVirtualSpeedFrom_swap hs heq)
    have hsorted : d₂ ∘ e₂ = d₁ ∘ e₁ := funext fun k => by
      have h := descOrderEquiv_comp_equiv d₁ (Equiv.swap i₁ i₂) k
      dsimp only [e₂, e₁, Function.comp_apply] at h ⊢
      rw [hcomp]
      exact h
    simp only [T₂, T₁, hsorted]
  set cap₁ : Fin (Fintype.card M) → ℝ := fun r => T₁ * (d₁ ∘ e₁) r
  have he1_0 : e₁ ⟨0, Fintype.card_pos⟩ = i₁ :=
    descOrderEquiv_aasVirtualSpeedFrom_zero (i₀ := i₁) hs
  have hr0 : e₁.symm i₁ = ⟨0, Fintype.card_pos⟩ := by rw [← he1_0, e₁.symm_apply_apply]
  by_cases hfull : aasEndIdx p cap₁ 1 < Fintype.card J
  · have hge : T₁ * d₁ i₁ ≤ work w (aasAllocFrom w i₁ s) i₁ := by
      rw [work_aasAllocFrom_eq hw hs i₁]
      change T₁ * d₁ i₁ ≤ prefixSumNat p (aasEndIdx p cap₁ ((e₁.symm i₁).val + 1)) -
        prefixSumNat p (aasEndIdx p cap₁ (e₁.symm i₁).val)
      rw [hr0]
      have hlt' : aasNextEnd p (aasEndIdx p cap₁ 0) (cap₁ ⟨0, Fintype.card_pos⟩) <
          Fintype.card J := by
        simpa only [aasEndIdx, Fintype.card_pos, ↓reduceDIte] using hfull
      have ht := target_le_of_aasNextEnd_lt p hlt'
      have hcap0 : cap₁ ⟨0, Fintype.card_pos⟩ = T₁ * d₁ i₁ := by
        simp only [cap₁, Function.comp_apply, he1_0]
      have hstep : aasEndIdx p cap₁ 1 =
          aasNextEnd p (aasEndIdx p cap₁ 0) (cap₁ ⟨0, Fintype.card_pos⟩) := by
        simp only [aasEndIdx, Fintype.card_pos, ↓reduceDIte]
      rw [show ((⟨0, Fintype.card_pos⟩ : Fin (Fintype.card M)).val + 1) = 1 from rfl,
        hstep, ← hcap0]
      exact ht
    have hle : work w (aasAllocFrom w i₂ s) i₁ ≤ 2 * (T₂ * d₂ i₁) :=
      (work_aasAllocFrom_bounds hw hs i₁).2 hne
    have hd1 : d₁ i₁ = (8 / 5 : ℝ) * s i₁ := by simp [d₁, aasVirtualSpeedFrom]
    have hd2 : d₂ i₁ = (2 / 5 : ℝ) * s i₁ := by
      have hexp : aasExponent (s i₂) (s i₁) = 1 :=
        aasExponent_eq_one_of_ge (hs i₂) (hs i₁) (by linarith [hs i₁])
      simp only [d₂, aasVirtualSpeedFrom, hne, ↓reduceIte]
      rw [hexp, pow_one, ← heq]
      ring
    have hT1_nonneg : 0 ≤ T₁ :=
      makespanLB_nonneg (fun j => hw _) fun r => aasVirtualSpeedFrom_pos hs (e₁ r)
    rw [hT_eq, hd2] at hle
    rw [hd1] at hge
    nlinarith [hs i₁]
  · -- Machine `i₁` took ALL jobs under `d₁`, so its work equals `∑ j, w j ≥ work₂`!
    have he1_eq : aasEndIdx p cap₁ 1 = Fintype.card J :=
      le_antisymm (aasEndIdx_le_n p cap₁ 1) (not_lt.mp hfull)
    have hwork1 : work w (aasAllocFrom w i₁ s) i₁ = ∑ j : Fin (Fintype.card J), p j := by
      rw [work_aasAllocFrom_eq hw hs i₁, hr0]
      simp only [aasEndIdx, prefixSumNat_zero, sub_zero, Fintype.card_pos, ↓reduceDIte]
      have : aasNextEnd p 0 (cap₁ ⟨0, Fintype.card_pos⟩) = Fintype.card J := by
        simpa only [aasEndIdx, Fintype.card_pos, ↓reduceDIte] using he1_eq
      rw [this, prefixSumNat_ge_n p le_rfl]
    have hwork2_le : work w (aasAllocFrom w i₂ s) i₁ ≤ ∑ j : Fin (Fintype.card J), p j := by
      set cap₂ : Fin (Fintype.card M) → ℝ := fun r => T₂ * (d₂ ∘ e₂) r
      rw [work_aasAllocFrom_eq hw hs i₁]
      change prefixSumNat p (aasEndIdx p cap₂ ((e₂.symm i₁).val + 1)) -
          prefixSumNat p (aasEndIdx p cap₂ (e₂.symm i₁).val) ≤ ∑ j : Fin (Fintype.card J), p j
      have h1 : prefixSumNat p (aasEndIdx p cap₂ ((e₂.symm i₁).val + 1)) ≤
          ∑ j : Fin (Fintype.card J), p j := by
        rw [← prefixSumNat_ge_n p le_rfl]
        exact prefixSumNat_mono (fun j => hw _) (aasEndIdx_le_n p cap₂ _)
      have h2 : 0 ≤ prefixSumNat p (aasEndIdx p cap₂ (e₂.symm i₁).val) :=
        Finset.sum_nonneg fun j _ => hw _
      linarith
    linarith

/-- **Lemma 12.10** ([Lavi2007], §12.2.1, p. 309): the Andelman–Azar–Sorani deterministic work
rule `aasWork w` is antitone in each machine's unit cost `c i` (equivalently, monotone
nondecreasing in its speed `s i = 1 / c i`). -/
theorem aasWork_isAntitoneWork {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    IsAntitoneWork (aasWork (M := M) (J := J) w) := by
  intro c hc i a ha b hb hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  set ca := Function.update c i a
  set cb := Function.update c i b
  have hca : ca ∈ posCosts := update_mem_posCosts hc i ha
  have hcb : cb ∈ posCosts := update_mem_posCosts hc i hb
  set sa : M → ℝ := fun k => (ca k)⁻¹
  set sb : M → ℝ := fun k => (cb k)⁻¹
  have hsa : ∀ k, 0 < sa k := fun k => inv_pos.mpr (hca k)
  have hsb : ∀ k, 0 < sb k := fun k => inv_pos.mpr (hcb k)
  have hsb_eq : sb = Function.update sa i b⁻¹ := funext fun k => by
    rcases eq_or_ne k i with rfl | hne
    · simp [sa, sb, cb]
    · simp [sa, sb, ca, cb, Function.update_of_ne hne]
  have hlt_s : b⁻¹ < sa i := by
    simpa only [sa, ca, Function.update_self] using inv_strictAnti₀ ha hlt
  set ia := descOrderEquiv sa ⟨0, Fintype.card_pos⟩
  set ib := descOrderEquiv sb ⟨0, Fintype.card_pos⟩
  change work w (aasAllocFrom w ib sb) i ≤ work w (aasAllocFrom w ia sa) i
  by_cases hia : i = ia
  · rw [← hia]
    by_cases hib : i = ib
    · rw [← hib, hsb_eq]
      exact aasWorkFrom_mono_fastest hw hsa (inv_pos.mpr hb) hlt_s.le
    · have hsib_le : sa ib ≤ sa i := hia ▸ descOrderEquiv_zero_max sa ib
      have hbi_le_sib : b⁻¹ ≤ sa ib := by
        have h1 : sb i ≤ sb ib := descOrderEquiv_zero_max sb i
        rw [hsb_eq, Function.update_self, Function.update_of_ne (Ne.symm hib)] at h1
        exact h1
      set sMid := Function.update sa i (sa ib)
      have hsMid : ∀ m, 0 < sMid m := fun m => by
        rcases eq_or_ne m i with rfl | hmi
        · simpa [sMid] using hsa ib
        · simpa [sMid, Function.update_of_ne hmi] using hsa m
      have hsMid_eq : sMid i = sMid ib := by
        simp [sMid, Function.update_of_ne (Ne.symm hib)]
      have hsb_mid : sb = Function.update sMid i b⁻¹ := by
        rw [hsb_eq]; simp [sMid]
      have hstep1 : work w (aasAllocFrom w i sMid) i ≤ work w (aasAllocFrom w i sa) i :=
        aasWorkFrom_mono_fastest hw hsa (hsa ib) hsib_le
      have hstep2 : work w (aasAllocFrom w ib sMid) i ≤ work w (aasAllocFrom w i sMid) i :=
        aasWorkFrom_swap_fastest hw hib hsMid hsMid_eq
      have hstep3 : work w (aasAllocFrom w ib sb) i ≤ work w (aasAllocFrom w ib sMid) i := by
        rw [hsb_mid]
        exact aasWorkFrom_mono_nonfastest hw hib hsMid (inv_pos.mpr hb)
          (by simpa [sMid] using hbi_le_sib)
      exact hstep3.trans (hstep2.trans hstep1)
  · have hib_eq : ib = ia := by
      have hmax_ia : ∀ m, sb m ≤ sb ia := fun m => by
        rw [hsb_eq]
        by_cases hmi : m = i
        · rw [hmi, Function.update_self, Function.update_of_ne (Ne.symm hia)]
          exact hlt_s.le.trans (descOrderEquiv_zero_max sa i)
        · rw [Function.update_of_ne hmi, Function.update_of_ne (Ne.symm hia)]
          exact descOrderEquiv_zero_max sa m
      have hsb_eq_max : sb ib = sb ia :=
        le_antisymm (hmax_ia ib) (descOrderEquiv_zero_max sb ia)
      have hle1 : ib ≤ ia := descOrderEquiv_zero_tie sb hsb_eq_max.symm
      have hib_ne_i : ib ≠ i := by
        intro heq
        rw [heq, hsb_eq, Function.update_self, Function.update_of_ne (Ne.symm hia)] at hsb_eq_max
        have := descOrderEquiv_zero_max sa i
        linarith
      have hsa_eq_max : sa ib = sa ia := by
        simpa only [hsb_eq, Function.update_of_ne hib_ne_i,
          Function.update_of_ne (Ne.symm hia)] using hsb_eq_max
      have hle2 : ia ≤ ib := descOrderEquiv_zero_tie sa hsa_eq_max
      exact le_antisymm hle1 hle2
    rw [hib_eq, hsb_eq]
    exact aasWorkFrom_mono_nonfastest hw hia hsa (inv_pos.mpr hb) hlt_s.le

/-- With at least two machines (`[Nontrivial M]`), `aasWork w` assigns zero work to machine `i`
whenever `c i` is sufficiently large. -/
theorem aasWork_eq_zero_of_large_cost {M J : Type*} [Fintype M] [LinearOrder M] [Nontrivial M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {c : M → ℝ}
    (hc : c ∈ posCosts) (i : M) :
    ∃ C : ℝ, ∀ x : ℝ, C < x → aasWork w (Function.update c i x) i = 0 := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨k₀, hk₀⟩ := exists_ne i
  set p := w ∘ descOrderEquiv w
  have hp : ∀ j, 0 ≤ p j := fun j => hw _
  let posJobs : Finset (Fin (Fintype.card J)) := Finset.univ.filter fun j => 0 < p j
  by_cases hne : posJobs.Nonempty
  · let jStar : Fin (Fintype.card J) := posJobs.max' hne
    have hjStar_pos : 0 < p jStar := (Finset.mem_filter.mp (posJobs.max'_mem hne)).2
    have hP_eq : ∑ j : Fin (Fintype.card J), p j = jobPrefix p jStar := jobPrefix_max_pos_eq hp hne
    let cMax : ℝ := Finset.univ.sup' Finset.univ_nonempty c
    have hcMax_pos : 0 < cMax := (hc i).trans_le (Finset.le_sup' c (Finset.mem_univ i))
    let P : ℝ := ∑ j : Fin (Fintype.card J), p j
    let T0 : ℝ := max (p jStar * ((5 / 2 : ℝ) * cMax)) (P * ((5 / 2 : ℝ) * c k₀))
    let C : ℝ := max ((5 / 2 : ℝ) * cMax) (T0 / p jStar)
    refine ⟨C, fun x hx => ?_⟩
    have hx_gt_cMax : (5 / 2 : ℝ) * cMax < x := (le_max_left _ _).trans_lt hx
    have hx_pos : 0 < x := by linarith
    have hx_gt_T0 : T0 < p jStar * x := by
      have := (div_lt_iff₀ hjStar_pos).mp ((le_max_right _ _).trans_lt hx)
      linarith
    set cx := Function.update c i x
    have hcx : cx ∈ posCosts := update_mem_posCosts hc i hx_pos
    set sx : M → ℝ := fun r => (cx r)⁻¹
    have hsx : ∀ r, 0 < sx r := fun r => inv_pos.mpr (hcx r)
    set i₀ : M := descOrderEquiv sx ⟨0, Fintype.card_pos⟩
    have hmax : ∀ m, sx m ≤ sx i₀ := descOrderEquiv_zero_max sx
    have hi_ne_i0 : i ≠ i₀ := by
      intro heq
      have hle := hmax k₀
      rw [← heq] at hle
      simp only [sx, cx, Function.update_self, Function.update_of_ne hk₀] at hle
      have hck : c k₀ < x := by
        have := Finset.le_sup' c (Finset.mem_univ k₀)
        linarith
      have := inv_strictAnti₀ (hc k₀) hck
      linarith
    set d := aasVirtualSpeedFrom i₀ sx
    have hd : ∀ m, 0 < d m := aasVirtualSpeedFrom_pos hsx
    set ed := descOrderEquiv d
    -- Since `d i ≤ sx i = x⁻¹ < (2/5) * cMax⁻¹ ≤ (2/5) * sx r ≤ d r` for all `r ≠ i`,
    -- machine `i` is strictly the slowest virtual machine!
    have hdi_lt : ∀ r : M, r ≠ i → d i < d r := fun r hr => by
      have h1 : d i ≤ x⁻¹ := by
        simpa only [sx, cx, Function.update_self] using aasVirtualSpeedFrom_le_of_ne hsx hi_ne_i0
      have h2 : (2 / 5 : ℝ) * (c r)⁻¹ ≤ d r := by
        simpa only [sx, cx, Function.update_of_ne hr] using
          two_fifths_mul_le_aasVirtualSpeedFrom hsx hmax r
      have h3 : x⁻¹ < (2 / 5 : ℝ) * (c r)⁻¹ := by
        have hcr : (5 / 2 : ℝ) * c r < x := by
          have := Finset.le_sup' c (Finset.mem_univ r); linarith
        have hinv := inv_strictAnti₀ (mul_pos (by norm_num) (hc r)) hcr
        have heq : ((5 / 2 : ℝ) * c r)⁻¹ = (2 / 5 : ℝ) * (c r)⁻¹ := by
          field_simp [(hc r).ne']
        linarith
      linarith
    have hrank_last : ∀ r : Fin (Fintype.card M), r ≠ ed.symm i → r < ed.symm i := fun r hr => by
      have hne_i : ed r ≠ i := fun h => hr (by rw [← h, ed.symm_apply_apply])
      have hle : r ≤ ed.symm i := by
        rw [le_iff_descRel d r (ed.symm i), Equiv.apply_symm_apply]
        exact Or.inl (hdi_lt (ed r) hne_i)
      exact hle.lt_of_ne hr
    -- `jobLB p (d ∘ ed) jStar ≤ T0` (evaluated at `ed.symm k₀`).
    have hjobLB_le_T0 : jobLB p (d ∘ ed) jStar ≤ T0 := by
      let rk : Fin (Fintype.card M) := ed.symm k₀
      have hdk : (2 / 5 : ℝ) * (c k₀)⁻¹ ≤ d k₀ := by
        simpa only [sx, cx, Function.update_of_ne hk₀] using
          two_fifths_mul_le_aasVirtualSpeedFrom hsx hmax k₀
      have hpos_ck : (0 : ℝ) < (2 / 5 : ℝ) * (c k₀)⁻¹ :=
        mul_pos (by norm_num) (inv_pos.mpr (hc k₀))
      refine (Finset.inf'_le _ (Finset.mem_univ rk)).trans (max_le ?_ ?_)
      · have h1 : p jStar / d k₀ ≤ p jStar / ((2 / 5 : ℝ) * (c k₀)⁻¹) :=
          div_le_div_of_nonneg_left hjStar_pos.le hpos_ck hdk
        have h2 : p jStar / ((2 / 5 : ℝ) * (c k₀)⁻¹) = p jStar * ((5 / 2 : ℝ) * c k₀) := by
          field_simp [(hc k₀).ne']
        have h3 : p jStar * ((5 / 2 : ℝ) * c k₀) ≤ p jStar * ((5 / 2 : ℝ) * cMax) := by
          have := Finset.le_sup' c (Finset.mem_univ k₀)
          nlinarith
        simpa only [Function.comp_apply, Equiv.apply_symm_apply, rk] using
          (h1.trans_eq h2).trans (h3.trans (le_max_left _ _))
      · have hsp_ge : (2 / 5 : ℝ) * (c k₀)⁻¹ ≤ speedPrefix (d ∘ ed) rk := by
          rw [speedPrefix]
          have hmem : rk ∈ Finset.univ.filter fun l : Fin (Fintype.card M) => l ≤ rk :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ rk, le_rfl⟩
          exact hdk.trans (by
            simpa only [Function.comp_apply, Equiv.apply_symm_apply, rk] using
              Finset.single_le_sum (fun l _ => (hd (ed l)).le) hmem)
        have h1 : jobPrefix p jStar / speedPrefix (d ∘ ed) rk ≤
            P / ((2 / 5 : ℝ) * (c k₀)⁻¹) := by
          rw [← hP_eq]
          exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun j _ => hp j) hpos_ck hsp_ge
        have h2 : P / ((2 / 5 : ℝ) * (c k₀)⁻¹) = P * ((5 / 2 : ℝ) * c k₀) := by
          field_simp [(hc k₀).ne']
        exact (h1.trans_eq h2).trans (le_max_right _ _)
    obtain ⟨rMin, -, hrMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun r : Fin (Fintype.card M) =>
        max (p jStar / (d ∘ ed) r) (jobPrefix p jStar / speedPrefix (d ∘ ed) r))
    have hrMin_le_T0 :
        max (p jStar / (d ∘ ed) rMin) (jobPrefix p jStar / speedPrefix (d ∘ ed) rMin) ≤ T0 :=
      hrMin.symm.trans_le hjobLB_le_T0
    have hrMin_ne : rMin ≠ ed.symm i := by
      intro heq
      have h1 : p jStar / d i ≤ T0 := by
        simpa only [heq, Function.comp_apply, Equiv.apply_symm_apply] using
          (le_max_left _ _).trans hrMin_le_T0
      have hdi_le : d i ≤ x⁻¹ := by
        simpa only [sx, cx, Function.update_self] using aasVirtualSpeedFrom_le_of_ne hsx hi_ne_i0
      have h2 : p jStar * x ≤ p jStar / d i := by
        rw [← div_inv_eq_mul]
        exact div_le_div_of_nonneg_left hjStar_pos.le (hd i) hdi_le
      linarith
    have hrMin_lt : rMin < ed.symm i := hrank_last rMin hrMin_ne
    set T := makespanLB p (d ∘ ed)
    set cap : Fin (Fintype.card M) → ℝ := fun r => T * (d ∘ ed) r
    have hP_le_before : P ≤ ∑ l : Fin (Fintype.card M) with l.val < (ed.symm i).val, cap l := by
      have h1 : jobPrefix p jStar / speedPrefix (d ∘ ed) rMin ≤ T :=
        (le_max_right _ _).trans (hrMin.symm.trans_le (jobLB_le_makespanLB p (d ∘ ed) jStar))
      have h2 : P ≤ T * speedPrefix (d ∘ ed) rMin := by
        dsimp only [P]; rw [hP_eq]
        exact (div_le_iff₀ (speedPrefix_pos (fun r => hd (ed r)) rMin)).mp h1
      have h3 : T * speedPrefix (d ∘ ed) rMin ≤ T * speedBefore (d ∘ ed) (ed.symm i) :=
        mul_le_mul_of_nonneg_left
          (speedBefore_le_speedPrefix_of_lt (fun r => hd (ed r)) hrMin_lt)
          (makespanLB_nonneg hp fun r => hd (ed r))
      simpa only [cap, speedBefore, Finset.mul_sum, Fin.lt_def] using h2.trans h3
    have hpref_eq_P : prefixSumNat p (aasEndIdx p cap (ed.symm i).val) = P := by
      by_cases hlt : aasEndIdx p cap (ed.symm i).val < Fintype.card J
      · have hle1 := sum_cap_le_prefixSumNat_aasEndIdx cap (ed.symm i).isLt.le hlt
        have hle2 : prefixSumNat p (aasEndIdx p cap (ed.symm i).val) ≤ P := by
          dsimp only [P]; rw [← prefixSumNat_ge_n p le_rfl]
          exact prefixSumNat_mono hp (aasEndIdx_le_n p cap _)
        exact le_antisymm hle2 (hP_le_before.trans hle1)
      · exact prefixSumNat_ge_n p (not_lt.mp hlt)
    have hpref_next_eq_P : prefixSumNat p (aasEndIdx p cap ((ed.symm i).val + 1)) = P := by
      refine le_antisymm ?_ ?_
      · dsimp only [P]; rw [← prefixSumNat_ge_n p le_rfl]
        exact prefixSumNat_mono hp (aasEndIdx_le_n p cap _)
      · rw [← hpref_eq_P]
        exact prefixSumNat_mono hp (aasEndIdx_mono p cap (Nat.le_succ _))
    change work w (aasAllocFrom w i₀ sx) i = 0
    rw [work_aasAllocFrom_eq hw hsx i, hpref_eq_P, hpref_next_eq_P, sub_self]
  · refine ⟨0, fun x _ => ?_⟩
    have hw0 : ∀ j : J, w j = 0 := fun j => by
      have h : p ((descOrderEquiv w).symm j) = 0 := le_antisymm
        (not_lt.mp fun hpos => hne ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩) (hp _)
      simpa [p] using h
    simp [aasWork, work, hw0]

/-- With at least two machines (`[Nontrivial M]`), `aasWork w` has an integrable tail on every
`(a, ∞)`. -/
theorem aasWork_hasIntegrableTail {M J : Type*} [Fintype M] [LinearOrder M] [Nontrivial M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    HasIntegrableTail (aasWork (M := M) (J := J) w) :=
  hasIntegrableTail_of_antitone_of_eventually_zero (aasWork_isAntitoneWork hw)
    fun _ hc i => aasWork_eq_zero_of_large_cost hw hc i

/-- The **Andelman–Azar–Sorani deterministic mechanism** ([Lavi2007], Definition 12.9 &
Theorem 12.11, pp. 308–309): pairs `aasWork w` with Archer–Tardos payments. -/
@[expose] noncomputable def aasMechanism {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] (w : J → ℝ) : CostMechanism M :=
  archerTardosMechanism (aasWork w)

/-- **Theorem 12.11 (deterministic truthfulness)** ([Lavi2007], §12.2.1, p. 309): for `m ≥ 2`
related machines and nonnegative job weights, `aasMechanism w` is DSIC. -/
theorem aasMechanism_isDSIC {M J : Type*} [Fintype M] [LinearOrder M] [Nontrivial M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (aasMechanism (M := M) (J := J) w).IsDSIC :=
  archerTardosMechanism_isDSIC (aasWork_isAntitoneWork hw) (aasWork_hasIntegrableTail hw)

/-- **Theorem 12.11 (individual rationality)** ([Lavi2007], §12.2.1, p. 309). -/
theorem aasMechanism_isIR {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (aasMechanism (M := M) (J := J) w).IsIR :=
  archerTardosMechanism_isIR fun c _ i => work_nonneg hw (aasAlloc w c) i

end AndelmanAzarSorani

end Cslib.GameTheory.Mechanism.RelatedScheduling
