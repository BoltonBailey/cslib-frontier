/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LTCodes.Basic
public import CslibFrontier.Probability.Product

import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform

/-!
# LT Codes: Random Code Ensemble and Release-Time Law

This module defines the random LT code ensemble (`ltSymbolPMF`, `ltGraphPMF`) [Luby2002] and the
canonical release-step distribution (`releaseStep`, `releaseTimePMF`) with exact marginal formulas
matching `μ(1)` (`releaseTimePMF_zero_toReal`) and `ltReleaseProb` (`releaseTimePMF_succ_toReal`).

## Main definitions

* `ltSymbolPMF`, `ltGraphPMF`: single coded-symbol and `N`-symbol i.i.d. LT code ensemble.
* `releaseStep`, `releaseTimePMF`: canonical release-step map and induced marginal distribution.

## Main results

* `releaseStep_eq_iff`: exact element-and-singleton-tail characterization of `releaseStep hK A = t`.
* `releaseTimePMF_zero_toReal`, `releaseTimePMF_succ_toReal`: exact marginals of `releaseTimePMF`
  matching `μ(1)` at step `0` and `ltReleaseProb` at steps `1 ≤ t`.

## References

* M. Luby, *LT Codes*, Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer
  Science (FOCS 2002), pp. 271–280, doi:10.1109/SFCS.2002.1181950 [Luby2002].
-/

public section

namespace Cslib.Code.LTCodes

open scoped BigOperators ENNReal
open Cslib.Probability.PMF (uniformOfFinset uniformOfFinset_apply mem_support_uniformOfFinset_iff)

/-! ### Random LT Code Ensemble -/

/-- Single random LT coded symbol neighbor subset: draw degree `d ← μ` on `1..K`, then draw
a uniform `d`-element subset of `Fin K`. -/
@[expose] noncomputable def ltSymbolPMF {K : ℕ}
    (μ : PMF (Finset.Icc 1 K)) : PMF (Finset (Fin K)) :=
  μ.bind fun d =>
    uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard d.val)
      (Finset.powersetCard_nonempty.mpr (by
        simpa [Finset.card_univ, Fintype.card_fin] using (Finset.mem_Icc.mp d.property).2))

/-- Random LT bipartite code graph drawing `N` i.i.d. coded symbols from `ltSymbolPMF μ`. -/
@[expose] noncomputable def ltGraphPMF {K : ℕ} (N : ℕ)
    (μ : PMF (Finset.Icc 1 K)) : PMF (Fin N → Finset (Fin K)) :=
  Cslib.Probability.PMF.pi fun _ : Fin N => ltSymbolPMF μ

/-! ### Release Step and Exact Marginal Distribution -/

/-- Canonical release step of a subset `A ⊆ Fin K` along `0, 1, ..., K - 1`:
`0` if `|A| ≤ 1`, and `secondMax(A) + 1` if `|A| ≥ 2`. -/
@[expose] def releaseStep {K : ℕ} (hK : 1 ≤ K) (A : Finset (Fin K)) : Fin K :=
  if h : 2 ≤ A.card then
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    let b := A.max' hne
    have hne' : (A.erase b).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.max'_mem A hne)]
      omega)
    let a := (A.erase b).max' hne'
    have hab : a < b := lt_of_le_of_ne
      (Finset.le_max' A a (Finset.mem_of_mem_erase (Finset.max'_mem _ hne')))
      (Finset.ne_of_mem_erase (Finset.max'_mem _ hne'))
    ⟨a.val + 1, by omega⟩
  else ⟨0, hK⟩

/-- Marginal release-step PMF induced by `ltSymbolPMF μ`. -/
@[expose] noncomputable def releaseTimePMF {K : ℕ} (hK : 1 ≤ K)
    (μ : PMF (Finset.Icc 1 K)) : PMF (Fin K) :=
  (ltSymbolPMF μ).map (releaseStep hK)

/-- Characterization of `releaseStep hK A = t` for `1 ≤ t.val`: `⟨t.val - 1, _⟩ ∈ A` and `A` has
exactly one element with value `≥ t.val`. -/
theorem releaseStep_eq_iff {K : ℕ} (hK : 1 ≤ K) (A : Finset (Fin K)) {t : Fin K}
    (ht : 1 ≤ t.val) :
    releaseStep hK A = t ↔
      ⟨t.val - 1, by omega⟩ ∈ A ∧ (A.filter fun s : Fin K => t.val ≤ s.val).card = 1 := by
  set p : Fin K := ⟨t.val - 1, by omega⟩
  have hp : p.val = t.val - 1 := rfl
  unfold releaseStep
  split_ifs with h2
  · have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    set b := A.max' hne
    have hne' : (A.erase b).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.max'_mem A hne)]
      omega)
    set a := (A.erase b).max' hne'
    obtain ⟨hab', haA⟩ := Finset.mem_erase.mp (Finset.max'_mem _ hne')
    have hab : a.val < b.val := Fin.lt_def.mp (lt_of_le_of_ne (Finset.le_max' A a haA) hab')
    constructor
    · intro h
      have ha1 : a.val + 1 = t.val := congrArg Fin.val h
      refine ⟨(Fin.ext (by omega) : a = p) ▸ haA, ?_⟩
      rw [show A.filter (fun s : Fin K => t.val ≤ s.val) = {b} by
          ext s
          simp only [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ⟨hsA, hst⟩ => by_contra fun hsb => ?_,
            fun h => h ▸ ⟨Finset.max'_mem A hne, by omega⟩⟩
          have : s.val ≤ a.val := Finset.le_max' _ s (Finset.mem_erase.mpr ⟨hsb, hsA⟩)
          omega,
        Finset.card_singleton]
    · rintro ⟨hpA, hcard1⟩
      obtain ⟨b', hb'⟩ := Finset.card_eq_one.mp hcard1
      have hmem {s : Fin K} (hs : s ∈ A) : t.val ≤ s.val ↔ s = b' := by
        simpa [hs] using Finset.ext_iff.mp hb' s
      obtain ⟨hb'A, hbt⟩ := Finset.mem_filter.mp (hb' ▸ Finset.mem_singleton_self b')
      have hbb' : b = b' := (hmem (Finset.max'_mem A hne)).mp
        (le_trans hbt (Finset.le_max' A b' hb'A))
      have ha_le : a.val ≤ p.val := by
        by_contra hlt
        exact hab' (hbb'.symm ▸ (hmem haA).mp (by omega))
      have hp_le : p.val ≤ a.val := Finset.le_max' _ p
        (Finset.mem_erase.mpr ⟨hbb' ▸ ne_of_lt (show p.val < b'.val by omega), hpA⟩)
      exact Fin.ext (show a.val + 1 = t.val by omega)
  · refine ⟨fun h => absurd (show (0 : ℕ) = t.val from congrArg Fin.val h) (by omega),
      fun ⟨hpA, hcard1⟩ => ?_⟩
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard1
    obtain ⟨hbA, hbt⟩ := Finset.mem_filter.mp (hb ▸ Finset.mem_singleton_self b)
    exact absurd
      (Finset.one_lt_card.mpr ⟨p, hpA, b, hbA, ne_of_lt (show p.val < b.val by omega)⟩) h2

/-- For `b ≥ t` and `H` below `t - 1`, the set `insert b (insert (t - 1) H)` has part `{b}` at
values `≥ t`, part `H` below `t - 1`, and cardinality `H.card + 2`. -/
private theorem insert_insert_releaseStep {K : ℕ} {t : Fin K} (ht : 1 ≤ t.val) {b : Fin K}
    {H : Finset (Fin K)} (hb : t.val ≤ b.val) (hH : ∀ s ∈ H, s.val < t.val - 1) :
    let A := insert b (insert (⟨t.val - 1, by omega⟩ : Fin K) H)
    A.filter (fun s : Fin K => t.val ≤ s.val) = {b} ∧
      A.filter (fun s : Fin K => s.val < t.val - 1) = H ∧ A.card = H.card + 2 := by
  set p : Fin K := ⟨t.val - 1, by omega⟩
  have hp : p.val = t.val - 1 := rfl
  have hpH : p ∉ H := fun hm => absurd (hH p hm) (by omega)
  have hbH : b ∉ insert p H := fun hm => (Finset.mem_insert.mp hm).elim
    (fun h => absurd (congrArg Fin.val h) (by omega)) (fun h => absurd (hH b h) (by omega))
  refine ⟨?_, ?_, by rw [Finset.card_insert_of_notMem hbH, Finset.card_insert_of_notMem hpH]⟩
  · simp only [Finset.filter_insert, hb, ↓reduceIte, show ¬ t.val ≤ p.val by omega,
      Finset.filter_eq_empty_iff.mpr fun s hs =>
        not_le.mpr (lt_of_lt_of_le (hH s hs) (by omega : t.val - 1 ≤ t.val))]
    rfl
  · simp only [Finset.filter_insert, show ¬ b.val < t.val - 1 by omega,
      show ¬ p.val < t.val - 1 by omega, ↓reduceIte, Finset.filter_true_of_mem hH]

/-- Exact count of `d`-subsets with `releaseStep = t` (`1 ≤ t.val`). -/
private theorem card_powersetCard_releaseStep {K d : ℕ} (hK : 1 ≤ K) {t : Fin K} (ht : 1 ≤ t.val) :
    (((Finset.univ : Finset (Fin K)).powersetCard d).filter
      fun A => releaseStep hK A = t).card =
      if 2 ≤ d then (K - t.val) * (t.val - 1).choose (d - 2) else 0 := by
  set p : Fin K := ⟨t.val - 1, by omega⟩
  by_cases hd : 2 ≤ d
  · set T := (Finset.univ.filter fun s : Fin K => t.val ≤ s.val) ×ˢ
      (Finset.univ.filter fun s : Fin K => s.val < t.val - 1).powersetCard (d - 2)
    have hT {b : Fin K} {H : Finset (Fin K)} :
        (b, H) ∈ T ↔ t.val ≤ b.val ∧ (∀ s ∈ H, s.val < t.val - 1) ∧ H.card = d - 2 := by
      simp [T, Finset.mem_powersetCard, Finset.subset_iff]
    have hcardT : T.card = (K - t.val) * (t.val - 1).choose (d - 2) := by
      rw [Finset.card_product, Finset.card_powersetCard,
        Cslib.ForMathlib.Fin.card_filter_le_val, Fin.card_filter_val_lt_of_le (by omega)]
    rw [ite_eq_left hd, ← hcardT]
    refine (Finset.card_bij (fun bH _ => insert bH.1 (insert p bH.2)) ?_ ?_ ?_).symm
    · rintro ⟨b, H⟩ hbH
      obtain ⟨hb, hH, hHc⟩ := hT.mp hbH
      obtain ⟨hf1, -, hc⟩ := insert_insert_releaseStep ht hb hH
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc.trans (by omega)⟩,
          (releaseStep_eq_iff hK _ ht).mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self p H),
              by rw [hf1, Finset.card_singleton]⟩⟩
    · rintro ⟨b, H⟩ h ⟨b', H'⟩ h' heq
      have f := insert_insert_releaseStep ht (hT.mp h).1 (hT.mp h).2.1
      have f' := insert_insert_releaseStep ht (hT.mp h').1 (hT.mp h').2.1
      exact Prod.ext (Finset.singleton_injective (f.1.symm.trans (heq ▸ f'.1)))
        (f.2.1.symm.trans (heq ▸ f'.2.1))
    · intro A hA
      obtain ⟨hAd, hpA, hcard⟩ : A.card = d ∧ p ∈ A ∧
          (A.filter fun s : Fin K => t.val ≤ s.val).card = 1 := by
        simpa [Finset.mem_powersetCard, releaseStep_eq_iff hK A ht] using hA
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
      have hbA := Finset.mem_filter.mp (hb ▸ Finset.mem_singleton_self b)
      set H := A.filter fun s : Fin K => s.val < t.val - 1
      have hAeq : insert b (insert p H) = A := by
        ext s
        simp only [H, Finset.mem_insert, Finset.mem_filter]
        refine ⟨fun hs => hs.elim (· ▸ hbA.1) fun hs => hs.elim (· ▸ hpA) And.left, fun hs => ?_⟩
        rcases lt_trichotomy s.val (t.val - 1) with hlt | heq | hgt
        · exact Or.inr (Or.inr ⟨hs, hlt⟩)
        · exact Or.inr (Or.inl (Fin.ext heq))
        · exact Or.inl (Finset.mem_singleton.mp (hb ▸ Finset.mem_filter.mpr ⟨hs, by omega⟩))
      have hHc := (insert_insert_releaseStep (H := H) ht hbA.2
        fun s hs => (Finset.mem_filter.mp hs).2).2.2
      rw [hAeq, hAd] at hHc
      exact ⟨(b, H), hT.mpr ⟨hbA.2, fun s hs => (Finset.mem_filter.mp hs).2, by omega⟩, hAeq⟩
  · simp only [hd, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A hA hrel
    have hc := (Finset.mem_powersetCard.mp hA).2
    have : (releaseStep hK A).val = 0 := by simp [releaseStep, show ¬ (2 ≤ A.card) by omega]
    omega

/-- `releaseTimePMF` rewritten as a bind over degree `d ← μ` followed by mapping `releaseStep`. -/
private theorem releaseTimePMF_eq_bind {K : ℕ} (hK : 1 ≤ K) (μ : PMF (Finset.Icc 1 K)) :
    releaseTimePMF hK μ = μ.bind fun d =>
      (uniformOfFinset ((Finset.univ : Finset (Fin K)).powersetCard d.val)
        (Finset.powersetCard_nonempty.mpr (by
          simpa [Finset.card_univ, Fintype.card_fin] using (Finset.mem_Icc.mp d.property).2))).map
        (releaseStep hK) := by
  rw [releaseTimePMF, ltSymbolPMF, PMF.map_bind]

/-- Exact release probability at step `0`: equals `μ(1)`. -/
theorem releaseTimePMF_zero_toReal {K : ℕ} (hK : 1 ≤ K) (μ : PMF (Finset.Icc 1 K)) :
    (releaseTimePMF hK μ ⟨0, hK⟩).toReal =
      (μ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩).toReal := by
  rw [releaseTimePMF_eq_bind, Cslib.Probability.PMF.bind_apply_toReal,
    Finset.sum_eq_single ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩]
  · rw [Cslib.Probability.PMF.map_apply_eq_toOuterMeasure,
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun A hA => by
        have hc : A.card = 1 :=
          (Finset.mem_powersetCard.mp ((mem_support_uniformOfFinset_iff _ _).mp hA)).2
        simp [releaseStep, hc],
      ENNReal.toReal_one, mul_one]
  · intro d _ hdne
    have hd2 : 2 ≤ d.val := by
      have := (Finset.mem_Icc.mp d.property).1
      have : d.val ≠ 1 := fun h => hdne (Subtype.ext h)
      omega
    rw [Cslib.Probability.PMF.map_apply_eq_toOuterMeasure,
      Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun A hA hrel => by
        have hc := (Finset.mem_powersetCard.mp ((mem_support_uniformOfFinset_iff _ _).mp hA)).2
        have hv := congrArg Fin.val hrel
        simp only [releaseStep, show 2 ≤ A.card by omega, ↓reduceDIte] at hv
        omega,
      ENNReal.toReal_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Exact release probability at step `t` (`1 ≤ t.val`): equals `ltReleaseProb K w (K - t.val)`. -/
theorem releaseTimePMF_succ_toReal {K : ℕ} (hK : 1 ≤ K) (μ : PMF (Finset.Icc 1 K))
    {t : Fin K} (ht : 1 ≤ t.val) :
    (releaseTimePMF hK μ t).toReal =
      ltReleaseProb K (fun d => if h : d ∈ Finset.Icc 1 K then (μ ⟨d, h⟩).toReal else 0)
        (K - t.val) := by
  rw [releaseTimePMF_eq_bind, Cslib.Probability.PMF.bind_apply_toReal]
  trans ∑ d ∈ Finset.Icc 1 K,
      (if h : d ∈ Finset.Icc 1 K then (μ ⟨d, h⟩).toReal else 0) *
        if 2 ≤ d then (((K - t.val : ℕ) : ℝ) * ((t.val - 1).choose (d - 2) : ℝ)) /
          (K.choose d : ℝ) else 0
  · rw [← Finset.sum_coe_sort (Finset.Icc 1 K)]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [d.property, ↓reduceDIte]
    congr 1
    rw [Cslib.Probability.PMF.map_apply_eq_toOuterMeasure,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    change ((((Finset.univ : Finset (Fin K)).powersetCard d.val).filter
      fun A => releaseStep hK A = t).card : ℝ) / (K.choose d.val : ℝ) = _
    rw [card_powersetCard_releaseStep hK ht]
    split_ifs <;> push_cast <;> simp
  · rw [ltReleaseProb, ← Finset.sum_subset (s₁ := Finset.Icc 2 (K - (K - t.val) + 1))
      (Finset.Icc_subset_Icc (by omega) (by omega))]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hd' := Finset.mem_Icc.mp hd
      simp only [hd'.1, ↓reduceIte, show K - (K - t.val) - 1 = t.val - 1 by omega]
    · intro d _ hnot
      by_cases hd2 : 2 ≤ d
      · simp only [Finset.mem_Icc] at hnot
        simp [hd2, Nat.choose_eq_zero_of_lt (by omega : t.val - 1 < d - 2)]
      · simp [hd2]

end Cslib.Code.LTCodes
