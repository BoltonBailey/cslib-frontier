/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LTCodes.Coupling

import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.UniformSplit
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# LT Codes: Sequential Chernoff Coupling and Interval-Drop Bounds

This module develops the sequential Chernoff coupling between the abstract LT peeling ripple process
and independent Bernoulli "good-hit" indicators [Luby2002]:

* Deterministic padding (`padFinset`) and single-step / multi-step coupled arrival processes
  (`coupledArrStep`, `coupledArrFold`, `coupledRunFrom`) whose first marginal matches
  `rippleRunFrom` and whose second marginal is a product of independent coins (`goodHitPMF`).

## Main results

* `step0_fail_le`: step-`0` ripple initialization concentration bound.
* `interval_drop_prob_le`: Chernoff lower-tail bound for ripple drops over an arbitrary step
  interval `(s, t]` under a uniform per-step good-hit drift lower bound.

## References

* M. Luby, *LT Codes*, Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer
  Science (FOCS 2002), pp. 271–280, doi:10.1109/SFCS.2002.1181950 [Luby2002].
-/

public section

namespace Cslib.Code.LTCodes

open scoped BigOperators ENNReal
open Cslib.Probability.PMF (coin coin_apply coin_apply_toReal natRatioI uniformOfFinset
  uniformOfFinset_apply mem_support_uniformOfFinset_iff uniformOfFinset_split_subset)

/-! ### Helper Lemmas and Deterministic Padding -/

/-- Cardinality of `univ \ P` inside `Fin K`. -/
private theorem card_univ_sdiff {K : ℕ} (P : Finset (Fin K)) :
    (Finset.univ \ P).card = K - P.card := by
  have hcard : (Finset.univ \ P).card = (Finset.univ : Finset (Fin K)).card - P.card := by
    finset_card [Finset.subset_univ P]
  rwa [Finset.card_univ, Fintype.card_fin] at hcard

/-- Splitting `{i ∈ S | i.val < k + 1}` at index `⟨k, hk⟩`. -/
private theorem filter_lt_succ {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hk : k < N) :
    (S.filter fun i : Fin N => i.val < k + 1) =
      if (⟨k, hk⟩ : Fin N) ∈ S then insert ⟨k, hk⟩ (S.filter fun i : Fin N => i.val < k)
      else S.filter fun i : Fin N => i.val < k := by
  by_cases hS : (⟨k, hk⟩ : Fin N) ∈ S
  · simp only [hS, ↓reduceIte]
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
    constructor
    · rintro ⟨hiS, hlt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact Or.inr ⟨hiS, h⟩
      · exact Or.inl h
    · rintro (heq | ⟨hiS, hlt⟩)
      · have hi : i = ⟨k, hk⟩ := Fin.ext heq
        subst hi
        exact ⟨hS, Nat.lt_succ_self k⟩
      · exact ⟨hiS, Nat.lt_succ_of_lt hlt⟩
  · simp only [hS, ↓reduceIte]
    ext i
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hiS, hlt⟩ => ⟨hiS, ?_⟩, fun ⟨hiS, hlt⟩ => ⟨hiS, Nat.lt_succ_of_lt hlt⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | heq
    · exact h
    · exact absurd ((Fin.ext heq : i = ⟨k, hk⟩) ▸ hiS) hS

/-- Deterministic superset padding of `R ⊆ U` to cardinality `B` (`R.card ≤ B ≤ U.card`). -/
private noncomputable def padFinset {K : ℕ} (U R : Finset (Fin K)) (B : ℕ) : Finset (Fin K) :=
  if h : R ⊆ U ∧ R.card ≤ B ∧ B ≤ U.card then
    (Finset.exists_subsuperset_card_eq h.1 h.2.1 h.2.2).choose
  else U

/-- Specification of `padFinset`: `R ⊆ padFinset U R B ⊆ U` and `(padFinset U R B).card = B`. -/
private theorem padFinset_spec {K : ℕ} {U R : Finset (Fin K)} {B : ℕ}
    (hRU : R ⊆ U) (hRB : R.card ≤ B) (hBU : B ≤ U.card) :
    R ⊆ padFinset U R B ∧ padFinset U R B ⊆ U ∧ (padFinset U R B).card = B := by
  simp only [padFinset, hRU, hRB, hBU, and_self, ↓reduceDIte]
  exact (Finset.exists_subsuperset_card_eq hRU hRB hBU).choose_spec

/-- Nonemptiness of `padFinset U R B` when `1 ≤ B ≤ U.card`. -/
private theorem padFinset_nonempty {K : ℕ} {U R : Finset (Fin K)} {B : ℕ}
    (hRU : R ⊆ U) (hRB : R.card ≤ B) (hBU : B ≤ U.card) (hB1 : 1 ≤ B) :
    (padFinset U R B).Nonempty :=
  Finset.card_pos.mp (by
    rw [(padFinset_spec hRU hRB hBU).2.2]
    omega)

/-- Nonemptiness of `U \ padFinset U R B` when `B < U.card`. -/
private theorem sdiff_padFinset_nonempty {K : ℕ} {U R : Finset (Fin K)} {B : ℕ}
    (hRU : R ⊆ U) (hRB : R.card ≤ B) (hBU : B < U.card) :
    (U \ padFinset U R B).Nonempty := by
  have hSpec := padFinset_spec hRU hRB hBU.le
  have hcard : (U \ padFinset U R B).card = U.card - (padFinset U R B).card := by
    finset_card [hSpec.2.1]
  exact Finset.card_pos.mp (by
    rw [hcard, hSpec.2.2]
    omega)

/-- Single-symbol coupled arrival step for index `j : Fin N` at step set `A` on universe `U`. -/
private noncomputable def coupledArrStep {K N : ℕ} (A : Finset (Fin N)) (U : Finset (Fin K))
    (B : ℕ) (hBU : B < U.card) (hB1 : 1 ≤ B) (j : Fin N) (R : Finset (Fin K))
    (g : Fin N → Bool) : PMF (Finset (Fin K) × (Fin N → Bool)) :=
  if j ∈ A then
    (coin (natRatioI (U.card - B) U.card (Nat.sub_le _ _))).bind fun gj =>
      (if h : R ⊆ U ∧ R.card ≤ B then
        if gj then
          uniformOfFinset (U \ padFinset U R B) (sdiff_padFinset_nonempty h.1 h.2 hBU)
        else
          uniformOfFinset (padFinset U R B) (padFinset_nonempty h.1 h.2 hBU.le hB1)
      else uniformOfFinset U (Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le B) hBU))).map
        fun yj => (insert yj R, Function.update g j gj)
  else PMF.pure (R, Function.update g j false)

/-- First marginal of `coupledArrStep`: drawing `yj` uniformly from `U` when `j ∈ A`. -/
private theorem coupledArrStep_fst {K N : ℕ} (A : Finset (Fin N)) (U : Finset (Fin K))
    (B : ℕ) (hBU : B < U.card) (hB1 : 1 ≤ B) (j : Fin N) (R : Finset (Fin K))
    (g : Fin N → Bool) :
    (coupledArrStep A U B hBU hB1 j R g).map Prod.fst =
      if j ∈ A then
        (uniformOfFinset U (Finset.card_pos.mp (by omega))).map fun yj => insert yj R
      else PMF.pure R := by
  unfold coupledArrStep
  by_cases hj : j ∈ A
  · simp only [hj, ↓reduceIte, PMF.map_bind, PMF.map_comp]
    have hfn (gj : Bool) :
        (Prod.fst ∘ fun yj : Fin K => (insert yj R, Function.update g j gj)) =
          fun yj => insert yj R := rfl
    simp_rw [hfn]
    by_cases h : R ⊆ U ∧ R.card ≤ B
    · simp only [h, and_self, ↓reduceDIte]
      have hSpec := padFinset_spec h.1 h.2 hBU.le
      have hSne := padFinset_nonempty h.1 h.2 hBU.le hB1
      have hUSne := sdiff_padFinset_nonempty h.1 h.2 hBU
      have hsp := uniformOfFinset_split_subset hSpec.2.1 hSne hUSne
      have hEq : (coin (natRatioI (U.card - B) U.card (Nat.sub_le _ _))).bind
          (fun gj => if gj then uniformOfFinset (U \ padFinset U R B) hUSne
            else uniformOfFinset (padFinset U R B) hSne) =
          uniformOfFinset U (Finset.card_pos.mp (by omega)) := by
        rw [hsp]
        congr 1
        simp [natRatioI, hSpec.2.2]
      rw [← hEq, PMF.map_bind]
    · simp only [h, ↓reduceDIte]
      exact PMF.bind_const _ _
  · simp [hj, PMF.map]

/-- Second marginal of `coupledArrStep`: flipping an independent coin at coordinate `j`. -/
private theorem coupledArrStep_snd {K N : ℕ} (A : Finset (Fin N)) (U : Finset (Fin K))
    (B : ℕ) (hBU : B < U.card) (hB1 : 1 ≤ B) (j : Fin N) (R : Finset (Fin K))
    (g : Fin N → Bool) :
    (coupledArrStep A U B hBU hB1 j R g).map Prod.snd =
      (if j ∈ A then coin (natRatioI (U.card - B) U.card (Nat.sub_le _ _)) else PMF.pure false).map
        (Function.update g j) := by
  unfold coupledArrStep
  by_cases hj : j ∈ A
  · simp only [hj, ↓reduceIte, PMF.map_bind, PMF.map_comp]
    rw [PMF.map]
    congr 1
    funext gj
    exact PMF.map_const _ _
  · simp [hj, PMF.map]

/-- Support invariant of `coupledArrStep`: preserves `R ⊆ R' ⊆ U`, preserves other `g` entries, and
increments `R.card` by `1` whenever `j ∈ A`, `g' j = true`, and `R'.card < B`. -/
private theorem coupledArrStep_support {K N : ℕ} {A : Finset (Fin N)} {U : Finset (Fin K)}
    {B : ℕ} {hBU : B < U.card} {hB1 : 1 ≤ B} {j : Fin N} {R : Finset (Fin K)}
    {g : Fin N → Bool} {p : Finset (Fin K) × (Fin N → Bool)}
    (hp : p ∈ (coupledArrStep A U B hBU hB1 j R g).support) :
    (R ⊆ U → R ⊆ p.1 ∧ p.1 ⊆ U) ∧
    (∀ i, i ≠ j → p.2 i = g i) ∧
    (R ⊆ U → p.1.card < B → R.card + (if j ∈ A ∧ p.2 j = true then 1 else 0) ≤ p.1.card) := by
  unfold coupledArrStep at hp
  by_cases hj : j ∈ A
  · simp only [hj, ↓reduceIte] at hp
    supp_cases hp with ⟨gj, _, yj, hbr, hpeq⟩
    subst hpeq
    rcases hbr with ⟨h, ⟨rfl, hy⟩ | ⟨hgj, hy⟩⟩ | ⟨h, hy⟩
    · have hyU : yj ∈ U := (Finset.mem_sdiff.mp ((mem_support_uniformOfFinset_iff _ _).mp hy)).1
      refine ⟨fun hRU => ⟨Finset.subset_insert yj R, Finset.insert_subset_iff.mpr ⟨hyU, hRU⟩⟩,
        fun i hi => Function.update_of_ne hi true g, fun hRU hlt => ?_⟩
      simp only [hj, true_and, Function.update_self, ↓reduceIte]
      have hRB : R.card ≤ B := le_trans (Finset.card_le_card (Finset.subset_insert yj R)) hlt.le
      have hSpec := padFinset_spec hRU hRB hBU.le
      have hnm : yj ∉ R := fun hm =>
        (Finset.mem_sdiff.mp ((mem_support_uniformOfFinset_iff _ _).mp hy)).2 (hSpec.1 hm)
      rw [Finset.card_insert_of_notMem hnm]
    · have hyU : yj ∈ U :=
        (padFinset_spec h.1 h.2 hBU.le).2.1 ((mem_support_uniformOfFinset_iff _ _).mp hy)
      refine ⟨fun hRU => ⟨Finset.subset_insert yj R, Finset.insert_subset_iff.mpr ⟨hyU, hRU⟩⟩,
        fun i hi => Function.update_of_ne hi gj g, fun hRU _ => ?_⟩
      simp only [hj, true_and, Function.update_self, hgj]
      exact Finset.card_le_card (Finset.subset_insert yj R)
    · have hyU : yj ∈ U := (mem_support_uniformOfFinset_iff _ _).mp hy
      refine ⟨fun hRU => ⟨Finset.subset_insert yj R, Finset.insert_subset_iff.mpr ⟨hyU, hRU⟩⟩,
        fun i hi => Function.update_of_ne hi gj g, fun hRU hlt =>
          absurd ⟨hRU, le_trans (Finset.card_le_card (Finset.subset_insert yj R)) hlt.le⟩ h⟩
  · simp only [hj, ↓reduceIte] at hp
    supp_cases hp
    exact ⟨fun hRU => ⟨Finset.Subset.rfl, hRU⟩, fun i hi => Function.update_of_ne hi false g,
      fun _ _ => by simp [hj]⟩

/-! ### Folded Arrival Coupling Over `Fin N` -/

/-- Sequential fold of `coupledArrStep` over indices `0, ..., k - 1`. -/
private noncomputable def coupledArrFold {K N : ℕ} (A : Finset (Fin N)) (U : Finset (Fin K))
    (B : ℕ) (hBU : B < U.card) (hB1 : 1 ≤ B) :
    (k : ℕ) → k ≤ N → Finset (Fin K) → (Fin N → Bool) → PMF (Finset (Fin K) × (Fin N → Bool))
  | 0, _, R, g => PMF.pure (R, g)
  | k + 1, hk, R, g =>
    (coupledArrStep A U B hBU hB1 ⟨k, hk⟩ R g).bind fun p =>
      coupledArrFold A U B hBU hB1 k (by omega) p.1 p.2

/-- Helper: inductive step of `coupledArrFold_fst` at index `j = ⟨k, hk⟩`. -/
private theorem coupledArrFold_fst_step {K N : ℕ} (A : Finset (Fin N)) (U : Finset (Fin K))
    (hUne : U.Nonempty) {k : ℕ} (hk : k < N) (R : Finset (Fin K)) :
    let u := uniformOfFinset U hUne
    (if (⟨k, hk⟩ : Fin N) ∈ A then u.map fun yj => insert yj R else PMF.pure R).bind
      (fun R' => (Cslib.Probability.PMF.pi fun _ : Fin N => u).map fun y =>
        R' ∪ (A.filter fun i : Fin N => i.val < k).image y) =
      (Cslib.Probability.PMF.pi fun _ : Fin N => u).map fun y =>
        R ∪ (A.filter fun i : Fin N => i.val < k + 1).image y := by
  intro u
  set j : Fin N := ⟨k, hk⟩
  by_cases hj : j ∈ A
  · simp only [hj, ↓reduceIte, PMF.bind_map, Function.comp_def]
    have hind := Cslib.Probability.PMF.bind_map_pi_eq_map_eval (fun _ : Fin N => u) j
      (fun v y => insert v R ∪ (A.filter fun i : Fin N => i.val < k).image y)
      fun v y₁ y₂ h => by
        congr 1
        refine Finset.image_congr fun i hi => h i fun he => ?_
        have := (Finset.mem_filter.mp hi).2
        subst he
        dsimp [j] at this
        omega
    rw [hind]
    congr 1
    funext y
    have hfilt := filter_lt_succ A hk
    simp only [show (⟨k, hk⟩ : Fin N) ∈ A from hj, ↓reduceIte] at hfilt
    rw [hfilt, Finset.image_insert, Finset.union_insert, Finset.insert_union]
  · simp only [hj, ↓reduceIte, PMF.pure_bind]
    congr 1
    funext y
    congr 2
    have hfilt := filter_lt_succ A hk
    simp only [show ¬ (⟨k, hk⟩ : Fin N) ∈ A from hj, ↓reduceIte] at hfilt
    exact hfilt.symm

/-- First marginal of `coupledArrFold`: uniform `U`-targets for `{j ∈ A | j < k}`. -/
private theorem coupledArrFold_fst {K N : ℕ} (A : Finset (Fin N)) (U : Finset (Fin K))
    (B : ℕ) (hBU : B < U.card) (hB1 : 1 ≤ B) (k : ℕ) (hk : k ≤ N) (R : Finset (Fin K))
    (g : Fin N → Bool) :
    (coupledArrFold A U B hBU hB1 k hk R g).map Prod.fst =
      (Cslib.Probability.PMF.pi fun _ : Fin N =>
        uniformOfFinset U (Finset.card_pos.mp (by omega))).map fun y =>
          R ∪ (A.filter fun j : Fin N => j.val < k).image y := by
  induction k generalizing R g with
  | zero =>
    simp only [coupledArrFold, PMF.map, PMF.pure_bind, Function.comp_apply]
    have hemp : (A.filter fun j : Fin N => j.val < 0) = ∅ := by
      ext j
      simp
    simp_rw [hemp, Finset.image_empty, Finset.union_empty]
    exact (PMF.map_const _ R).symm
  | succ k ih =>
    rw [coupledArrFold, PMF.map_bind]
    have hrec : (fun p : Finset (Fin K) × (Fin N → Bool) =>
        (coupledArrFold A U B hBU hB1 k (by omega) p.1 p.2).map Prod.fst) =
        (fun R' => (Cslib.Probability.PMF.pi fun _ : Fin N =>
          uniformOfFinset U (Finset.card_pos.mp (by omega))).map fun y =>
            R' ∪ (A.filter fun j : Fin N => j.val < k).image y) ∘ Prod.fst :=
      funext fun p => ih (by omega) p.1 p.2
    rw [hrec, ← PMF.bind_map, coupledArrStep_fst]
    exact coupledArrFold_fst_step A U _ hk R

/-- Second marginal of `coupledArrFold`: independent coins on `{j | j < k}`. -/
private theorem coupledArrFold_snd {K N : ℕ} (A : Finset (Fin N)) (U : Finset (Fin K))
    (B : ℕ) (hBU : B < U.card) (hB1 : 1 ≤ B) (k : ℕ) (hk : k ≤ N) (R : Finset (Fin K))
    (g : Fin N → Bool) :
    (coupledArrFold A U B hBU hB1 k hk R g).map Prod.snd =
      Cslib.Probability.PMF.pi fun j : Fin N =>
        if j.val < k then
          if j ∈ A then coin (natRatioI (U.card - B) U.card (Nat.sub_le _ _)) else PMF.pure false
        else PMF.pure (g j) := by
  induction k generalizing R g with
  | zero =>
    simp only [coupledArrFold, PMF.map, PMF.pure_bind, Function.comp_apply, Nat.not_lt_zero,
      ↓reduceIte]
    exact (Cslib.Probability.PMF.pi_pure g).symm
  | succ k ih =>
    rw [coupledArrFold, PMF.map_bind]
    have hrec : (fun p : Finset (Fin K) × (Fin N → Bool) =>
        (coupledArrFold A U B hBU hB1 k (by omega) p.1 p.2).map Prod.snd) =
        (fun g' => Cslib.Probability.PMF.pi fun i : Fin N =>
          if i.val < k then
            if i ∈ A then coin (natRatioI (U.card - B) U.card (Nat.sub_le _ _)) else PMF.pure false
          else PMF.pure (g' i)) ∘ Prod.snd :=
      funext fun p => ih (by omega) p.1 p.2
    rw [hrec, ← PMF.bind_map, coupledArrStep_snd, PMF.bind_map]
    set j : Fin N := ⟨k, hk⟩
    set p_next : Fin N → PMF Bool := fun i =>
      if i.val < k + 1 then
        if i ∈ A then coin (natRatioI (U.card - B) U.card (Nat.sub_le _ _)) else PMF.pure false
      else PMF.pure (g i)
    have hpj : p_next j = (if j ∈ A then coin (natRatioI (U.card - B) U.card (Nat.sub_le _ _))
        else PMF.pure false) := by simp [p_next, j]
    have hupd (gj : Bool) : (fun i : Fin N =>
        if i.val < k then
          if i ∈ A then coin (natRatioI (U.card - B) U.card (Nat.sub_le _ _)) else PMF.pure false
        else PMF.pure (Function.update g j gj i)) = Function.update p_next j (PMF.pure gj) := by
      funext i
      by_cases hij : i = j
      · subst hij
        simp [j]
      · have hne : i.val ≠ k := fun h => hij (Fin.ext h)
        simp only [Function.update_of_ne hij, p_next, show i.val < k + 1 ↔ i.val < k by omega]
    have hcomp : ((fun g' => Cslib.Probability.PMF.pi fun i : Fin N =>
        if i.val < k then
          if i ∈ A then coin (natRatioI (U.card - B) U.card (Nat.sub_le _ _)) else PMF.pure false
        else PMF.pure (g' i)) ∘ Function.update g j) =
        fun gj => Cslib.Probability.PMF.pi (Function.update p_next j (PMF.pure gj)) :=
      funext fun gj => congrArg Cslib.Probability.PMF.pi (hupd gj)
    rw [hcomp, ← hpj]
    exact Cslib.Probability.PMF.pi_bind_update p_next j

/-- Helper: splitting `{i : Fin N | i < k + 1 ∧ i ∈ A ∧ p i = true}` at `k`. -/
private theorem card_filter_lt_succ {N : ℕ} (A : Finset (Fin N)) {k : ℕ} (hk : k < N)
    (p : Fin N → Bool) :
    (Finset.univ.filter fun i : Fin N => i.val < k + 1 ∧ i ∈ A ∧ p i = true).card =
      (Finset.univ.filter fun i : Fin N => i.val < k ∧ i ∈ A ∧ p i = true).card +
        (if (⟨k, hk⟩ : Fin N) ∈ A ∧ p ⟨k, hk⟩ = true then 1 else 0) := by
  let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N => i ∈ A ∧ p i = true
  have hS (m : ℕ) : (Finset.univ.filter fun i : Fin N => i.val < m ∧ i ∈ A ∧ p i = true) =
      S.filter fun i : Fin N => i.val < m := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hS (k + 1), hS k, filter_lt_succ S hk]
  by_cases hgood : (⟨k, hk⟩ : Fin N) ∈ A ∧ p ⟨k, hk⟩ = true
  · have hmem : (⟨k, hk⟩ : Fin N) ∈ S := by
      simp [S, hgood.1, hgood.2]
    have hnot : (⟨k, hk⟩ : Fin N) ∉ S.filter fun i : Fin N => i.val < k := by
      simp
    simp only [hgood, hmem, ↓reduceIte, Finset.card_insert_of_notMem hnot, and_self]
  · have hnot : (⟨k, hk⟩ : Fin N) ∉ S := by
      simp [S, hgood]
    simp [hgood, hnot]

/-- Support invariant of `coupledArrFold`. -/
private theorem coupledArrFold_support {K N : ℕ} {A : Finset (Fin N)} {U : Finset (Fin K)}
    {B : ℕ} {hBU : B < U.card} {hB1 : 1 ≤ B} {k : ℕ} {hk : k ≤ N} {R : Finset (Fin K)}
    {g : Fin N → Bool} {p : Finset (Fin K) × (Fin N → Bool)}
    (hp : p ∈ (coupledArrFold A U B hBU hB1 k hk R g).support) :
    (R ⊆ U → R ⊆ p.1 ∧ p.1 ⊆ U) ∧
    (∀ i : Fin N, k ≤ i.val → p.2 i = g i) ∧
    (R ⊆ U → p.1.card < B →
      R.card + (Finset.univ.filter fun i : Fin N => i.val < k ∧ i ∈ A ∧ p.2 i = true).card ≤
        p.1.card) := by
  induction k generalizing R g with
  | zero =>
    simp only [coupledArrFold, PMF.mem_support_pure_iff] at hp
    subst hp
    exact ⟨fun h => ⟨Finset.Subset.rfl, h⟩, fun _ _ => rfl, fun _ _ => by simp⟩
  | succ k ih =>
    rw [coupledArrFold, PMF.mem_support_bind_iff] at hp
    obtain ⟨q, hq, hp'⟩ := hp
    have hs1 := coupledArrStep_support hq
    have hs2 := ih hp'
    refine ⟨fun hRU => ⟨(hs1.1 hRU).1.trans (hs2.1 (hs1.1 hRU).2).1, (hs2.1 (hs1.1 hRU).2).2⟩,
      fun i hi => by
        rw [hs2.2.1 i (by omega),
          hs1.2.1 i (fun h => by
            have := congrArg Fin.val h
            dsimp at this
            omega)],
      fun hRU hlt => ?_⟩
    have hqlt : q.1.card < B :=
      lt_of_le_of_lt (Finset.card_le_card (hs2.1 (hs1.1 hRU).2).1) hlt
    have h1 := hs1.2.2 hRU hqlt
    have h2 := hs2.2.2 (hs1.1 hRU).2 hlt
    have hpk : p.2 ⟨k, hk⟩ = q.2 ⟨k, hk⟩ := hs2.2.1 ⟨k, hk⟩ le_rfl
    have hsplit := card_filter_lt_succ A hk p.2
    rw [hpk] at hsplit
    omega

/-! ### Multi-Step Coupled Ripple Process -/

/-- Multi-step coupled ripple process over `m` steps starting at `s'` with cap `B`. -/
private noncomputable def coupledRunFrom {K N : ℕ} (τ : Fin N → Fin K) (B : ℕ) (hB1 : 1 ≤ B) :
    (s' m : ℕ) → s' + m ≤ K → (∀ u, s' ≤ u → u < s' + m → B < K - u) → RippleState K →
    PMF (RippleState K × (Fin N → Bool))
  | _, 0, _, _, st => PMF.pure (st, fun _ => false)
  | s', m + 1, hsm, hBK, st =>
    if hU : B < (Finset.univ \ st.processed).card then
      (coupledArrFold (Finset.univ.filter fun j : Fin N => (τ j).val = s')
        (Finset.univ \ st.processed) B hU hB1 N le_rfl st.ripplePre (fun _ => false)).bind fun p =>
        (coupledRunFrom τ B hB1 (s' + 1) m (by omega)
          (fun u h1 h2 => hBK u (by omega) (by omega))
          (rippleUpdate s' st p.1)).map fun q =>
            (q.1, fun j => if (τ j).val = s' then p.2 j else q.2 j)
    else PMF.pure (st, fun _ => false)

/-- First marginal of `coupledRunFrom` equals `rippleRunFrom`. -/
private theorem coupledRunFrom_fst {K N : ℕ} (τ : Fin N → Fin K) (B : ℕ) (hB1 : 1 ≤ B)
    (s' m : ℕ) (hsm : s' + m ≤ K) (hBK : ∀ u, s' ≤ u → u < s' + m → B < K - u)
    (st : RippleState K) (hPc : st.processed.card = s')
    (hRU : st.ripplePre ⊆ Finset.univ \ st.processed) :
    (coupledRunFrom τ B hB1 s' m hsm hBK st).map Prod.fst = rippleRunFrom τ s' m st := by
  induction m generalizing s' st with
  | zero => simp [coupledRunFrom, rippleRunFrom, PMF.map]
  | succ m ih =>
    have hUcard : (Finset.univ \ st.processed).card = K - s' := by
      rw [card_univ_sdiff, hPc]
    have hBU : B < (Finset.univ \ st.processed).card := hUcard ▸ hBK s' le_rfl (by omega)
    have hUne : (Finset.univ \ st.processed).Nonempty := Finset.card_pos.mp (by omega)
    rw [coupledRunFrom, rippleRunFrom, rippleStepPMF]
    simp only [hBU, hUne, ↓reduceDIte, PMF.map_bind, PMF.bind_map]
    have hstep (p : Finset (Fin K) × (Fin N → Bool))
        (hp : p ∈ (coupledArrFold (Finset.univ.filter fun j : Fin N => (τ j).val = s')
          (Finset.univ \ st.processed) B hBU hB1 N le_rfl st.ripplePre (fun _ => false)).support) :
        ((coupledRunFrom τ B hB1 (s' + 1) m (by omega)
            (fun u h1 h2 => hBK u (by omega) (by omega)) (rippleUpdate s' st p.1)).map
            (fun q => (q.1, fun j => if (τ j).val = s' then p.2 j else q.2 j))).map Prod.fst =
          rippleRunFrom τ (s' + 1) m (rippleUpdate s' st p.1) := by
      rw [PMF.map_comp]
      have hsup := (coupledArrFold_support hp).1 hRU
      have hinv := rippleUpdate_inv_of_subset s' st p.1 hPc hRU hUne hsup.2
      exact ih (s' + 1) (by omega) (fun u h1 h2 => hBK u (by omega) (by omega)) _ hinv.1 hinv.2
    rw [Cslib.Probability.PMF.bind_congr_on_support _ _ _ hstep]
    change (coupledArrFold _ _ B hBU hB1 N le_rfl st.ripplePre _).bind
      ((fun R' => rippleRunFrom τ (s' + 1) m (rippleUpdate s' st R')) ∘ Prod.fst) = _
    rw [← PMF.bind_map, coupledArrFold_fst, PMF.bind_map]
    congr 1
    funext y
    have hfilt : ((Finset.univ.filter fun j : Fin N => (τ j).val = s').filter
        fun j : Fin N => j.val < N) = Finset.univ.filter fun j : Fin N => (τ j).val = s' := by
      ext j
      simp
    rw [hfilt]
    have hupd : rippleUpdate s' st
        (st.ripplePre ∪ (Finset.univ.filter fun j : Fin N => (τ j).val = s').image y) =
        rippleUpdate s' st ((Finset.univ.filter fun j : Fin N => (τ j).val = s').image y) :=
      rippleUpdate_union_self s' st _
    simp only [Function.comp_apply, hupd]

/-- Helper: merging step-`s'` coins with `[s' + 1, s' + 1 + m)` coins in `coupledRunFrom_snd`. -/
private theorem coupledRunFrom_snd_merge {K N : ℕ} (τ : Fin N → Fin K) (B s' m : ℕ)
    {U : Finset (Fin K)} (hUc : U.card = K - s') :
    (Cslib.Probability.PMF.pi fun j : Fin N =>
      if j.val < N then
        if j ∈ Finset.univ.filter (fun j : Fin N => (τ j).val = s') then
          coin (natRatioI (U.card - B) U.card (Nat.sub_le _ _))
        else PMF.pure false
      else PMF.pure false).bind (fun g₁ =>
      (Cslib.Probability.PMF.pi fun j : Fin N =>
        if s' + 1 ≤ (τ j).val ∧ (τ j).val < s' + 1 + m then
          coin (natRatioI (K - (τ j).val - B) (K - (τ j).val) (Nat.sub_le _ _))
        else PMF.pure false).map fun g' j => if (τ j).val = s' then g₁ j else g' j) =
      Cslib.Probability.PMF.pi fun j : Fin N =>
        if s' ≤ (τ j).val ∧ (τ j).val < s' + (m + 1) then
          coin (natRatioI (K - (τ j).val - B) (K - (τ j).val) (Nat.sub_le _ _))
        else PMF.pure false := by
  have hmap_pi (g₁ : Fin N → Bool) :
      (Cslib.Probability.PMF.pi fun j : Fin N =>
        if s' + 1 ≤ (τ j).val ∧ (τ j).val < s' + 1 + m then
          coin (natRatioI (K - (τ j).val - B) (K - (τ j).val) (Nat.sub_le _ _))
        else PMF.pure false).map (fun g' j => if (τ j).val = s' then g₁ j else g' j) =
      Cslib.Probability.PMF.pi fun j : Fin N =>
        if (τ j).val = s' then PMF.pure (g₁ j)
        else if s' + 1 ≤ (τ j).val ∧ (τ j).val < s' + 1 + m then
          coin (natRatioI (K - (τ j).val - B) (K - (τ j).val) (Nat.sub_le _ _))
        else PMF.pure false := by
    rw [← Cslib.Probability.PMF.pi_map (f := fun j b => if (τ j).val = s' then g₁ j else b)]
    congr 1
    funext j
    by_cases hjt : (τ j).val = s'
    · simp only [hjt, ↓reduceIte]
      exact PMF.map_const _ _
    · simp only [hjt, ↓reduceIte]
      exact PMF.map_id _
  simp_rw [hmap_pi]
  rw [← Cslib.Probability.PMF.pi_bind (kernel := fun j bj =>
    if (τ j).val = s' then PMF.pure bj
    else if s' + 1 ≤ (τ j).val ∧ (τ j).val < s' + 1 + m then
      coin (natRatioI (K - (τ j).val - B) (K - (τ j).val) (Nat.sub_le _ _))
    else PMF.pure false)]
  congr 1
  funext j
  simp only [j.isLt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hjt : (τ j).val = s'
  · simp only [hjt, ↓reduceIte, show s' ≤ s' ∧ s' < s' + (m + 1) by omega, and_self,
      PMF.bind_pure, hUc]
  · simp only [hjt, ↓reduceIte, PMF.pure_bind,
      show (s' + 1 ≤ (τ j).val ∧ (τ j).val < s' + 1 + m) ↔
          (s' ≤ (τ j).val ∧ (τ j).val < s' + (m + 1))
        by omega]

/-- Second marginal of `coupledRunFrom`: independent coins on `{j | s' ≤ τ j < s' + m}`. -/
private theorem coupledRunFrom_snd {K N : ℕ} (τ : Fin N → Fin K) (B : ℕ) (hB1 : 1 ≤ B)
    (s' m : ℕ) (hsm : s' + m ≤ K) (hBK : ∀ u, s' ≤ u → u < s' + m → B < K - u)
    (st : RippleState K) (hPc : st.processed.card = s')
    (hRU : st.ripplePre ⊆ Finset.univ \ st.processed) :
    (coupledRunFrom τ B hB1 s' m hsm hBK st).map Prod.snd =
      Cslib.Probability.PMF.pi fun j : Fin N =>
        if s' ≤ (τ j).val ∧ (τ j).val < s' + m then
          coin (natRatioI (K - (τ j).val - B) (K - (τ j).val) (Nat.sub_le _ _))
        else PMF.pure false := by
  induction m generalizing s' st with
  | zero =>
    simp only [coupledRunFrom, PMF.map, PMF.pure_bind, Function.comp_apply, add_zero]
    have hfn : (fun j : Fin N =>
        if s' ≤ (τ j).val ∧ (τ j).val < s' then
          coin (natRatioI (K - (τ j).val - B) (K - (τ j).val) (Nat.sub_le _ _))
        else PMF.pure false) = fun _ => PMF.pure false := by
      funext j
      simp [show ¬ (s' ≤ (τ j).val ∧ (τ j).val < s') by omega]
    rw [hfn]
    exact (Cslib.Probability.PMF.pi_pure fun _ : Fin N => false).symm
  | succ m ih =>
    have hUcard : (Finset.univ \ st.processed).card = K - s' := by
      rw [card_univ_sdiff, hPc]
    have hBU : B < (Finset.univ \ st.processed).card := hUcard ▸ hBK s' le_rfl (by omega)
    have hUne : (Finset.univ \ st.processed).Nonempty := Finset.card_pos.mp (by omega)
    rw [coupledRunFrom]
    simp only [hBU, ↓reduceDIte, PMF.map_bind]
    have hinner (p : Finset (Fin K) × (Fin N → Bool))
        (hp : p ∈ (coupledArrFold (Finset.univ.filter fun j : Fin N => (τ j).val = s')
          (Finset.univ \ st.processed) B hBU hB1 N le_rfl st.ripplePre (fun _ => false)).support) :
        ((coupledRunFrom τ B hB1 (s' + 1) m (by omega)
            (fun u h1 h2 => hBK u (by omega) (by omega)) (rippleUpdate s' st p.1)).map
            (fun q => (q.1, fun j => if (τ j).val = s' then p.2 j else q.2 j))).map Prod.snd =
          (Cslib.Probability.PMF.pi fun j : Fin N =>
            if s' + 1 ≤ (τ j).val ∧ (τ j).val < s' + 1 + m then
              coin (natRatioI (K - (τ j).val - B) (K - (τ j).val) (Nat.sub_le _ _))
            else PMF.pure false).map (fun g' j => if (τ j).val = s' then p.2 j else g' j) := by
      have hsup := (coupledArrFold_support hp).1 hRU
      have hinv := rippleUpdate_inv_of_subset s' st p.1 hPc hRU hUne hsup.2
      rw [PMF.map_comp,
        show (Prod.snd ∘ fun q : RippleState K × (Fin N → Bool) =>
            (q.1, fun j => if (τ j).val = s' then p.2 j else q.2 j)) =
          (fun g' j => if (τ j).val = s' then p.2 j else g' j) ∘ Prod.snd from rfl,
        ← PMF.map_comp, ih (s' + 1) (by omega) _ _ hinv.1 hinv.2]
    rw [Cslib.Probability.PMF.bind_congr_on_support _ _ _ hinner]
    change (coupledArrFold _ _ B hBU hB1 N le_rfl st.ripplePre _).bind
      ((fun g₁ => (Cslib.Probability.PMF.pi fun j : Fin N =>
        if s' + 1 ≤ (τ j).val ∧ (τ j).val < s' + 1 + m then
          coin (natRatioI (K - (τ j).val - B) (K - (τ j).val) (Nat.sub_le _ _))
        else PMF.pure false).map
          (fun g' j => if (τ j).val = s' then g₁ j else g' j)) ∘ Prod.snd) = _
    rw [← PMF.bind_map, coupledArrFold_snd]
    exact coupledRunFrom_snd_merge τ B s' m hUcard

/-- Helper: `rippleUpdate` decreases ripple size by at most `1` when `st.ripplePre ⊆ R'`. -/
private theorem rippleUpdate_card_le_ripplePre_add_one {K : ℕ} (s' : ℕ) {st : RippleState K}
    {R' : Finset (Fin K)} (hsub : st.ripplePre ⊆ R') :
    R'.card ≤ (rippleUpdate s' st R').ripplePre.card + 1 := by
  rw [rippleUpdate_ripplePre_eq]
  have hu : st.ripplePre ∪ R' = R' := Finset.union_eq_right.mpr hsub
  simp only [hu]
  split_ifs with hR hU
  · rw [Finset.card_erase_of_mem (Finset.min'_mem R' hR)]
    omega
  · have h0 : R'.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hR)
    omega
  · omega

/-- Helper: splitting the good-hit count over `[s', s' + (m + 1))` into step `s'` and the tail. -/
private theorem card_filter_window_split {K N : ℕ} (τ : Fin N → Fin K) (s' m : ℕ)
    (p q : Fin N → Bool) :
    (Finset.univ.filter fun j : Fin N => s' ≤ (τ j).val ∧ (τ j).val < s' + (m + 1) ∧
        (if (τ j).val = s' then p j else q j) = true).card =
      (Finset.univ.filter fun j : Fin N => (τ j).val = s' ∧ p j = true).card +
      (Finset.univ.filter fun j : Fin N =>
        s' + 1 ≤ (τ j).val ∧ (τ j).val < s' + 1 + m ∧ q j = true).card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun j hj1 hj2 => by
    simp only [Finset.mem_filter] at hj1 hj2
    omega)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  by_cases hjt : (τ j).val = s'
  · simp only [hjt, ↓reduceIte]
    exact ⟨fun ⟨_, _, hp⟩ => Or.inl ⟨trivial, hp⟩,
      fun h => h.elim (fun ⟨_, hp⟩ => ⟨le_rfl, by omega, hp⟩) (fun ⟨h1, _⟩ => by omega)⟩
  · simp only [hjt, ↓reduceIte, false_and, false_or]
    exact ⟨fun ⟨h1, h2, hq⟩ => ⟨by omega, by omega, hq⟩,
      fun ⟨h1, h2, hq⟩ => ⟨by omega, by omega, hq⟩⟩

/-- Support invariant of `coupledRunFrom`: when all ripples on `[s', s' + m)` stay `< B`, the
good hits lower-bound the net ripple increase. -/
private theorem coupledRunFrom_support_inv {K N : ℕ} {τ : Fin N → Fin K} {B : ℕ} {hB1 : 1 ≤ B}
    {s' m : ℕ} (hm1 : 1 ≤ m) {hsm : s' + m ≤ K} {hBK : ∀ u, s' ≤ u → u < s' + m → B < K - u}
    {st : RippleState K} (hPc : st.processed.card = s')
    (hRU : st.ripplePre ⊆ Finset.univ \ st.processed)
    {res : RippleState K × (Fin N → Bool)}
    (hres : res ∈ (coupledRunFrom τ B hB1 s' m hsm hBK st).support)
    (hlt : ∀ u : Fin K, s' ≤ u.val → u.val < s' + m → (res.1.histRipple u).card < B) :
    st.ripplePre.card + (Finset.univ.filter fun j : Fin N =>
        s' ≤ (τ j).val ∧ (τ j).val < s' + m ∧ res.2 j = true).card ≤
      (res.1.histRipple ⟨s' + m - 1, by omega⟩).card + (m - 1) := by
  induction m generalizing s' st res with
  | zero => omega
  | succ m ih =>
    have hUcard : (Finset.univ \ st.processed).card = K - s' := by
      rw [card_univ_sdiff, hPc]
    have hBU : B < (Finset.univ \ st.processed).card := hUcard ▸ hBK s' le_rfl (by omega)
    have hUne : (Finset.univ \ st.processed).Nonempty := Finset.card_pos.mp (by omega)
    rw [coupledRunFrom] at hres
    simp only [hBU, ↓reduceDIte] at hres
    supp_cases hres with ⟨p, hp, q, hq_sup, rfl⟩
    have hpsup := coupledArrFold_support hp
    have hinv := rippleUpdate_inv_of_subset s' st p.1 hPc hRU hUne (hpsup.1 hRU).2
    have hq_fst : q.1 ∈ (rippleRunFrom τ (s' + 1) m (rippleUpdate s' st p.1)).support := by
      rw [← coupledRunFrom_fst τ B hB1 (s' + 1) m (by omega)
        (fun u h1 h2 => hBK u (by omega) (by omega)) _ hinv.1 hinv.2, PMF.mem_support_map_iff]
      exact ⟨q, hq_sup, rfl⟩
    have hhist_s' : q.1.histRipple ⟨s', by omega⟩ = p.1 := by
      rw [rippleRunFrom_preserves_hist τ (s' + 1) m _ (s₀ := ⟨s', by omega⟩) (by
        dsimp
        omega)
        hq_fst, rippleUpdate_histRipple_eq]
      simp only [show s' < K by omega, ↓reduceDIte, Function.update_self]
      exact Finset.union_eq_right.mpr (hpsup.1 hRU).1
    have hstep_cnt := hpsup.2.2 hRU (hhist_s' ▸ hlt ⟨s', by omega⟩ le_rfl (by
      dsimp
      omega))
    simp only [Fin.is_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hstep_cnt
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have h0 : (Finset.univ.filter fun j : Fin N =>
          s' + 1 ≤ (τ j).val ∧ (τ j).val < s' + 1 + 0 ∧ q.2 j = true).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ => by omega)
      rw [card_filter_window_split τ s' 0 p.2 q.2, h0, add_zero,
        show (⟨s' + 1 - 1, by omega⟩ : Fin K) = ⟨s', by omega⟩ from Fin.ext rfl, hhist_s']
      omega
    · have hrec := ih hmpos hinv.1 hinv.2 hq_sup fun u h1 h2 => hlt u (by omega) (by omega)
      have hpop := rippleUpdate_card_le_ripplePre_add_one s' (hpsup.1 hRU).1
      have hidx : (⟨s' + 1 + m - 1, by omega⟩ : Fin K) = ⟨s' + (m + 1) - 1, by omega⟩ :=
        Fin.ext (show s' + 1 + m - 1 = s' + (m + 1) - 1 by omega)
      rw [hidx] at hrec
      dsimp only
      rw [card_filter_window_split τ s' m p.2 q.2]
      omega

/-- Any `res` in the support of `coupledRunFrom` has `res.2 j = false` outside `[s', s' + m)`. -/
private theorem coupledRunFrom_snd_filter_le {K N : ℕ} {τ : Fin N → Fin K} {B : ℕ} {hB1 : 1 ≤ B}
    {s' m : ℕ} {hsm : s' + m ≤ K} {hBK : ∀ u, s' ≤ u → u < s' + m → B < K - u}
    {st : RippleState K} (hPc : st.processed.card = s')
    (hRU : st.ripplePre ⊆ Finset.univ \ st.processed) {res : RippleState K × (Fin N → Bool)}
    (hres : res ∈ (coupledRunFrom τ B hB1 s' m hsm hBK st).support) :
    (Finset.univ.filter fun j : Fin N => res.2 j = true).card ≤
      (Finset.univ.filter fun j : Fin N =>
        s' ≤ (τ j).val ∧ (τ j).val < s' + m ∧ res.2 j = true).card := by
  refine Finset.card_le_card fun j hj => ?_
  have hj' := (Finset.mem_filter.mp hj).2
  have hmem : res.2 ∈ ((coupledRunFrom τ B hB1 s' m hsm hBK st).map Prod.snd).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨res, hres, rfl⟩
  rw [coupledRunFrom_snd τ B hB1 s' m hsm hBK st hPc hRU] at hmem
  have hjm := (Cslib.Probability.PMF.mem_support_pi_iff _ res.2).mp hmem j
  by_cases hwin : s' ≤ (τ j).val ∧ (τ j).val < s' + m
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hwin.1, hwin.2, hj'⟩
  · simp only [hwin, ↓reduceIte, PMF.mem_support_pure_iff] at hjm
    exact absurd (hj'.symm.trans hjm) (by decide)

/-! ### Good-Hit Bernoulli PMF and Chernoff Tail Bounds -/

/-- Single-symbol good-hit Bernoulli PMF over window `[s', s' + m)` with cap `B`. -/
private noncomputable def goodHitPMF {K : ℕ} (hK : 1 ≤ K) (μ : PMF (Finset.Icc 1 K))
    (s' m B : ℕ) : PMF Bool :=
  (releaseTimePMF hK μ).bind fun r =>
    if s' ≤ r.val ∧ r.val < s' + m then
      coin (natRatioI (K - r.val - B) (K - r.val) (Nat.sub_le _ _))
    else PMF.pure false

/-- Exact `true` probability of `goodHitPMF`. -/
private theorem goodHitPMF_true_toReal {K : ℕ} (hK : 1 ≤ K) (μ : PMF (Finset.Icc 1 K))
    (s' m B : ℕ) :
    (goodHitPMF hK μ s' m B true).toReal =
      ∑ r : Fin K, (releaseTimePMF hK μ r).toReal *
        if s' ≤ r.val ∧ r.val < s' + m then
          ((K - r.val - B : ℕ) : ℝ) / ((K - r.val : ℕ) : ℝ)
        else 0 := by
  rw [goodHitPMF, Cslib.Probability.PMF.bind_apply_toReal]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  split_ifs with h
  · rw [coin_apply_toReal]
    rfl
  · simp [PMF.pure_apply]

/-- Generic Chernoff lower-tail bound for `pi (fun _ : Fin N => goodHitPMF hK μ s' m B)`. -/
private theorem goodHit_chernoff_le {K N : ℕ} {hK : 1 ≤ K} {μ : PMF (Finset.Icc 1 K)}
    {s' m B : ℕ} {μ_c δ_c : ℝ}
    (hmean : μ_c ≤ (N : ℝ) * (goodHitPMF hK μ s' m B true).toReal) (hδc : 0 ≤ δ_c) :
    ((Cslib.Probability.PMF.pi fun _ : Fin N => goodHitPMF hK μ s' m B).toOuterMeasure
      {g | ((Finset.univ.filter fun j : Fin N => g j = true).card : ℝ) ≤ (1 - δ_c) * μ_c}).toReal
      ≤ Real.exp (-(δ_c ^ 2 * μ_c / 2)) := by
  let score : Fin N → Bool → ℝ := fun _ b => if b then 1 else 0
  have hscore : ∀ j b, b ∈ (goodHitPMF hK μ s' m B).support → score j b ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ b _ => by cases b <;> simp [score]
  have hμ : μ_c ≤ ∑ j : Fin N, ∑ b : Bool, (goodHitPMF hK μ s' m B b).toReal * score j b := by
    have hinner (j : Fin N) : ∑ b : Bool, (goodHitPMF hK μ s' m B b).toReal * score j b =
        (goodHitPMF hK μ s' m B true).toReal := by simp [score]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hmean
  have hset : {g : Fin N → Bool |
        ((Finset.univ.filter fun j : Fin N => g j = true).card : ℝ) ≤ (1 - δ_c) * μ_c} =
      {g : Fin N → Bool | ∑ j : Fin N, score j (g j) ≤ (1 - δ_c) * μ_c} := by
    ext g
    simp only [Set.mem_ofPred_eq, score, Finset.sum_boole]
  rw [hset]
  exact Cslib.Probability.PMF.pi_sum_le_one_sub_mul _ score hscore hμ hδc

/-! ### Splitting Ripple Runs -/

/-- Split a run from the initial state after its first `a` steps. -/
private theorem rippleRunFrom_split {K N : ℕ} (τ : Fin N → Fin K) {a n : ℕ} (han : a ≤ n) :
    rippleRunFrom τ 0 n (rippleInit K) =
      (rippleRunFrom τ 0 a (rippleInit K)).bind (rippleRunFrom τ a (n - a)) := by
  have h := rippleRunFrom_add τ 0 a (n - a) (rippleInit K)
  rwa [Nat.add_sub_cancel' han, zero_add] at h

/-- A suffix run from step `a` keeps the ripple history before `a`, so an event determined by that
history is no likelier after the suffix than before it. -/
private theorem toOuterMeasure_bind_rippleRunFrom_le {K N : ℕ} (τ : Fin N → Fin K) (a n : ℕ)
    (p : PMF (RippleState K)) {E : Set (RippleState K)}
    (hE : ∀ st fin : RippleState K,
      (∀ u : Fin K, u.val < a → fin.histRipple u = st.histRipple u) → fin ∈ E → st ∈ E) :
    (p.bind (rippleRunFrom τ a n)).toOuterMeasure E ≤ p.toOuterMeasure E :=
  (Cslib.Probability.PMF.toOuterMeasure_bind_le_mul_ennreal _ _ E E le_rfl
    (fun _ _ _ => Cslib.Probability.PMF.toOuterMeasure_le_one _ _) fun st _ hst =>
      Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun fin hfin hfE =>
        hst (hE st fin (fun _ hu => rippleRunFrom_preserves_hist τ a n st hu hfin) hfE)).trans
    (mul_one _).le

/-! ### Step-0 Ripple Initialization Bound -/

/-- Per-schedule bound for `step0_fail_le` comparing step-`0` ripple size to good-hit coins. -/
private theorem step0_per_tau_le {K N B : ℕ} (hK : 1 ≤ K) (hB1 : 1 ≤ B) (hBK : B < K)
    (τ : Fin N → Fin K) :
    ((rippleRunFrom τ 0 K (rippleInit K)).toOuterMeasure
      {fin | (fin.histRipple ⟨0, hK⟩).card < B}).toReal ≤
      ((Cslib.Probability.PMF.pi fun j : Fin N =>
        if 0 ≤ (τ j).val ∧ (τ j).val < 0 + 1 then
          coin (natRatioI (K - (τ j).val - B) (K - (τ j).val) (Nat.sub_le _ _))
        else PMF.pure false).toOuterMeasure
        {g | ((Finset.univ.filter fun j : Fin N => g j = true).card : ℝ) ≤
          (1 - (1 / 2 : ℝ)) * (2 * (B : ℝ))}).toReal := by
  have h1 : (rippleRunFrom τ 0 K (rippleInit K)).toOuterMeasure
        {fin | (fin.histRipple ⟨0, hK⟩).card < B} ≤
      (rippleRunFrom τ 0 1 (rippleInit K)).toOuterMeasure
        {st | (st.histRipple ⟨0, hK⟩).card < B} := by
    rw [rippleRunFrom_split τ hK]
    refine toOuterMeasure_bind_rippleRunFrom_le τ 1 (K - 1) _ fun st fin hhist hfin => ?_
    change (st.histRipple ⟨0, hK⟩).card < B
    rw [← hhist ⟨0, hK⟩ Nat.one_pos]
    exact hfin
  have h1r := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) h1
  refine h1r.trans ?_
  rw [← coupledRunFrom_fst τ B hB1 0 1 hK (fun u h1 h2 => by omega) (rippleInit K)
      Finset.card_empty (by simp [rippleInit]), PMF.toOuterMeasure_map_apply,
    ← coupledRunFrom_snd τ B hB1 0 1 hK (fun u h1 h2 => by omega) (rippleInit K)
      Finset.card_empty (by simp [rippleInit]), PMF.toOuterMeasure_map_apply]
  refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono_on_support _ fun res hsup hlt => ?_
  change (res.1.histRipple ⟨0, hK⟩).card < B at hlt
  have hinv := coupledRunFrom_support_inv le_rfl Finset.card_empty (by simp [rippleInit]) hsup
    fun u h1 h2 => by
      have hu : u = ⟨0, hK⟩ := Fin.ext (by
        dsimp
        omega)
      rwa [hu]
  have hsub := coupledRunFrom_snd_filter_le Finset.card_empty (by simp [rippleInit]) hsup
  have hnat : (Finset.univ.filter fun j : Fin N => res.2 j = true).card ≤ B := by
    simp only [rippleInit, Finset.card_empty, zero_add, Nat.sub_self, add_zero] at hinv
    simp only [zero_add] at hsub
    omega
  have hR : ((Finset.univ.filter fun j : Fin N => res.2 j = true).card : ℝ) ≤ (B : ℝ) :=
    Nat.cast_le.mpr hnat
  change ((Finset.univ.filter fun j : Fin N => res.2 j = true).card : ℝ) ≤
    (1 - (1 / 2 : ℝ)) * (2 * (B : ℝ))
  linarith

/-- **Step-0 Ripple Initialization Bound**: if `B < K` and the expected good hits at step `0`
are at least `2 * B`, then `Pr[|R_0| < B] ≤ exp (-B / 4)`. -/
theorem step0_fail_le {K N B : ℕ} (hK : 1 ≤ K) (hBK : B < K)
    (μ : PMF (Finset.Icc 1 K))
    (hmean : 2 * (B : ℝ) ≤
      (N : ℝ) * (releaseTimePMF hK μ ⟨0, hK⟩).toReal * (((K - B : ℕ) : ℝ) / (K : ℝ))) :
    ((abstractRipplePMF N hK μ).toOuterMeasure
      {fin | (fin.histRipple ⟨0, hK⟩).card < B}).toReal ≤ Real.exp (-(B : ℝ) / 4) := by
  rcases Nat.eq_zero_or_pos B with rfl | hB1
  · have hzero : (abstractRipplePMF N hK μ).toOuterMeasure
        {fin | (fin.histRipple ⟨0, hK⟩).card < 0} = 0 :=
      Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ _ h =>
        Nat.not_lt_zero _ h
    rw [hzero, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · rw [abstractRipplePMF, Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
    refine (Finset.sum_le_sum fun τ _ =>
      mul_le_mul_of_nonneg_left (step0_per_tau_le hK hB1 hBK τ) ENNReal.toReal_nonneg).trans ?_
    rw [← Cslib.Probability.PMF.toOuterMeasure_bind_toReal,
      ← Cslib.Probability.PMF.pi_bind (kernel := fun (_ : Fin N) (r : Fin K) =>
        if 0 ≤ r.val ∧ r.val < 0 + 1 then
          coin (natRatioI (K - r.val - B) (K - r.val) (Nat.sub_le _ _))
        else PMF.pure false)]
    have hmean' : 2 * (B : ℝ) ≤ (N : ℝ) * (goodHitPMF hK μ 0 1 B true).toReal := by
      rw [goodHitPMF_true_toReal, Finset.sum_eq_single (⟨0, hK⟩ : Fin K)]
      · simpa [mul_assoc] using hmean
      · intro r _ hr
        simp [show r.val ≠ 0 from fun h => hr (Fin.ext h)]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hch := goodHit_chernoff_le hmean' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact hch.trans (Real.exp_le_exp.mpr (by linarith))

/-! ### Interval-Drop Chernoff Bound -/

/-- If `st_s` is reachable after `s + 1` steps and `|R_s| ≥ B`, then `st_s.ripplePre.card ≥ B - 1`.
-/
private theorem sub_one_le_card_ripplePre_of_hist {K N s B : ℕ} {τ : Fin N → Fin K} {hsK : s < K}
    {st_s : RippleState K} (hst_s : st_s ∈ (rippleRunFrom τ 0 (s + 1) (rippleInit K)).support)
    (hB : B ≤ (st_s.histRipple ⟨s, hsK⟩).card) : B - 1 ≤ st_s.ripplePre.card := by
  have hsp : rippleRunFrom τ 0 (s + 1) (rippleInit K) =
      (rippleRunFrom τ 0 s (rippleInit K)).bind (rippleStepPMF τ s) := by
    have h := rippleRunFrom_add τ 0 s 1 (rippleInit K)
    simp only [zero_add, rippleRunFrom, PMF.bind_pure] at h
    exact h
  rw [hsp, PMF.mem_support_bind_iff] at hst_s
  obtain ⟨st_prev, hst_prev, hstep_s⟩ := hst_s
  have hinv_p := rippleRunFrom_support_inv τ 0 s (rippleInit K) (by omega)
    Finset.card_empty (by simp [rippleInit]) hst_prev
  have hU : (Finset.univ \ st_prev.processed).Nonempty :=
    Finset.card_pos.mp (by
      rw [card_univ_sdiff, hinv_p.1]
      omega)
  rw [rippleStepPMF] at hstep_s
  simp only [hU, ↓reduceDIte, PMF.mem_support_map_iff] at hstep_s
  obtain ⟨y, _, rfl⟩ := hstep_s
  rw [rippleUpdate_histRipple_eq] at hB
  simp only [hsK, ↓reduceDIte, Function.update_self] at hB
  rw [rippleUpdate_ripplePre_eq]
  split_ifs with hR
  · rw [Finset.card_erase_of_mem (Finset.min'_mem _ hR)]
    omega
  · have h0 : (st_prev.ripplePre ∪ _).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hR)
    omega

/-- Coupled bound on the middle stage `[s + 1, t + 1)` from a reachable `st_s` with `|R_s| ≥ B`. -/
private theorem interval_drop_mid_le {K N s t B C_lo : ℕ} {τ : Fin N → Fin K}
    (hst : s < t) (htK : t < K) (hB1 : 1 ≤ B) (hBK : B < K - t) (hCB : C_lo < B)
    {st_s : RippleState K}
    (hst_s : st_s ∈ (rippleRunFrom τ 0 (s + 1) (rippleInit K)).support)
    (hB : B ≤ (st_s.histRipple ⟨s, by omega⟩).card) :
    (rippleRunFrom τ (s + 1) (t - s) st_s).toOuterMeasure
        {fin | B ≤ (fin.histRipple ⟨s, by omega⟩).card ∧
          (∀ u : Fin K, s < u.val → u.val ≤ t → (fin.histRipple u).card < B) ∧
          (fin.histRipple ⟨t, htK⟩).card ≤ C_lo} ≤
      (Cslib.Probability.PMF.pi fun j : Fin N =>
        if s + 1 ≤ (τ j).val ∧ (τ j).val < s + 1 + (t - s) then
          coin (natRatioI (K - (τ j).val - B) (K - (τ j).val) (Nat.sub_le _ _))
        else PMF.pure false).toOuterMeasure
        {g | ((Finset.univ.filter fun j : Fin N => g j = true).card : ℝ) ≤
          ((t - s : ℕ) : ℝ) - ((B - C_lo : ℕ) : ℝ)} := by
  set m := t - s
  have hBK' : ∀ u, s + 1 ≤ u → u < s + 1 + m → B < K - u := fun u h1 h2 => by omega
  have hinv_s := rippleRunFrom_support_inv τ 0 (s + 1) (rippleInit K) (by omega)
    Finset.card_empty (by simp [rippleInit]) hst_s
  have hst_s_pre := sub_one_le_card_ripplePre_of_hist hst_s hB
  rw [← coupledRunFrom_fst τ B hB1 (s + 1) m (by omega) hBK' st_s (by simpa using hinv_s.1)
    hinv_s.2, PMF.toOuterMeasure_map_apply,
    ← coupledRunFrom_snd τ B hB1 (s + 1) m (by omega) hBK' st_s (by simpa using hinv_s.1) hinv_s.2,
    PMF.toOuterMeasure_map_apply]
  refine PMF.toOuterMeasure_mono _ fun res ⟨hcond, hsup⟩ => ?_
  have hinv_c := coupledRunFrom_support_inv (by omega)
    (by simpa using hinv_s.1) hinv_s.2 hsup fun u h1 h2 => hcond.2.1 u (by omega) (by omega)
  rw [show (⟨s + 1 + m - 1, by omega⟩ : Fin K) = ⟨t, htK⟩ from Fin.ext (by
    dsimp
    omega)]
    at hinv_c
  have hsub := coupledRunFrom_snd_filter_le (by simpa using hinv_s.1) hinv_s.2 hsup
  have hnat : (Finset.univ.filter fun j : Fin N => res.2 j = true).card + (B - C_lo) ≤ m := by
    have := hcond.2.2
    omega
  change ((Finset.univ.filter fun j : Fin N => res.2 j = true).card : ℝ) ≤
    (m : ℝ) - ((B - C_lo : ℕ) : ℝ)
  rw [le_sub_iff_add_le]
  exact_mod_cast hnat

/-- Per-schedule bound for `interval_drop_prob_le`. -/
private theorem interval_drop_per_tau_le {K N s t B C_lo : ℕ} (τ : Fin N → Fin K)
    (hst : s < t) (htK : t < K) (hB1 : 1 ≤ B) (hBK : B < K - t) (hCB : C_lo < B) :
    ((rippleRunFrom τ 0 K (rippleInit K)).toOuterMeasure
      {fin | B ≤ (fin.histRipple ⟨s, by omega⟩).card ∧
        (∀ u : Fin K, s < u.val → u.val ≤ t → (fin.histRipple u).card < B) ∧
        (fin.histRipple ⟨t, htK⟩).card ≤ C_lo}).toReal ≤
      ((Cslib.Probability.PMF.pi fun j : Fin N =>
        if s + 1 ≤ (τ j).val ∧ (τ j).val < s + 1 + (t - s) then
          coin (natRatioI (K - (τ j).val - B) (K - (τ j).val) (Nat.sub_le _ _))
        else PMF.pure false).toOuterMeasure
        {g | ((Finset.univ.filter fun j : Fin N => g j = true).card : ℝ) ≤
          ((t - s : ℕ) : ℝ) - ((B - C_lo : ℕ) : ℝ)}).toReal := by
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  rw [rippleRunFrom_split τ (by omega : t + 1 ≤ K)]
  refine (toOuterMeasure_bind_rippleRunFrom_le τ (t + 1) _ _ fun st fin hhist hfin => ?_).trans ?_
  · obtain ⟨hs, hmid, ht⟩ := hfin
    refine ⟨?_, fun u h1 h2 => ?_, ?_⟩
    · rwa [← hhist ⟨s, by omega⟩ (Nat.lt_succ_of_lt hst)]
    · rw [← hhist u (by omega)]
      exact hmid u h1 h2
    · rwa [← hhist ⟨t, htK⟩ (Nat.lt_succ_self t)]
  rw [rippleRunFrom_split τ (by omega : s + 1 ≤ t + 1), Nat.add_sub_add_right]
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_mul_ennreal _ _
    {st : RippleState K | B ≤ (st.histRipple ⟨s, by omega⟩).card} _
    (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
    (fun st_s hst_s hB => interval_drop_mid_le hst htK hB1 hBK hCB hst_s hB)
    fun st_s _ hB => Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun fin hfin hE => hB ?_).trans (one_mul _).le
  change B ≤ (st_s.histRipple ⟨s, by omega⟩).card
  rw [← rippleRunFrom_preserves_hist τ (s + 1) (t - s) st_s (s₀ := ⟨s, by omega⟩)
    (Nat.lt_succ_self s) hfin]
  exact hE.1

/-- Lower bound on the expected number of good hits over `(s, t]` when every step has rate `≥ 1`. -/
private theorem sub_le_interval_goodHit_mean {K N s t B : ℕ} (hK : 1 ≤ K) (hst : s < t)
    (htK : t < K) {μ : PMF (Finset.Icc 1 K)}
    (hrate : ∀ u : Fin K, s < u.val → u.val ≤ t →
      (1 : ℝ) ≤ (N : ℝ) * (releaseTimePMF hK μ u).toReal *
        (((K - u.val - B : ℕ) : ℝ) / ((K - u.val : ℕ) : ℝ))) :
    ((t - s : ℕ) : ℝ) ≤ (N : ℝ) * (goodHitPMF hK μ (s + 1) (t - s) B true).toReal := by
  set m := t - s with hm
  rw [goodHitPMF_true_toReal, Finset.mul_sum]
  have hcard :
      (Finset.univ.filter fun r : Fin K => s + 1 ≤ r.val ∧ r.val < s + 1 + m).card = m := by
    rw [Fin.card_filter_val_Ico (by omega : s + 1 + m ≤ K)]
    omega
  calc (m : ℝ) = ∑ _r ∈ Finset.univ.filter (fun r : Fin K => s + 1 ≤ r.val ∧ r.val < s + 1 + m),
        (1 : ℝ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    _ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin K => s + 1 ≤ r.val ∧ r.val < s + 1 + m),
        (N : ℝ) * ((releaseTimePMF hK μ r).toReal *
          if s + 1 ≤ r.val ∧ r.val < s + 1 + m then
            ((K - r.val - B : ℕ) : ℝ) / ((K - r.val : ℕ) : ℝ) else 0) :=
      Finset.sum_le_sum fun r hr => by
        have hr' := (Finset.mem_filter.mp hr).2
        simp only [hr'.1, hr'.2, and_self, ↓reduceIte, ← mul_assoc]
        exact hrate r (by omega) (by omega)
    _ ≤ ∑ r : Fin K, (N : ℝ) * ((releaseTimePMF hK μ r).toReal *
        if s + 1 ≤ r.val ∧ r.val < s + 1 + m then
          ((K - r.val - B : ℕ) : ℝ) / ((K - r.val : ℕ) : ℝ) else 0) :=
      Finset.sum_le_univ_sum_of_nonneg fun r =>
        mul_nonneg (Nat.cast_nonneg N)
          (mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity))

/-- **Interval-Drop Chernoff Bound**: for `s < t < K`, `B < K - t`, `C_lo < B`, if every
step `u ∈ (s, t]` has expected good-hit rate `≥ 1`, then the probability that the ripple starts
`≥ B` at `s`, stays `< B` on `(s, t]`, and ends `≤ C_lo` at `t` is at most
`exp (-(B - C_lo)² / (2 (t - s)))`. -/
theorem interval_drop_prob_le {K N s t B C_lo : ℕ} (hK : 1 ≤ K) (hst : s < t) (htK : t < K)
    (hBK : B < K - t) (hCB : C_lo < B) (μ : PMF (Finset.Icc 1 K))
    (hrate : ∀ u : Fin K, s < u.val → u.val ≤ t →
      (1 : ℝ) ≤ (N : ℝ) * (releaseTimePMF hK μ u).toReal *
        (((K - u.val - B : ℕ) : ℝ) / ((K - u.val : ℕ) : ℝ))) :
    ((abstractRipplePMF N hK μ).toOuterMeasure
      {fin | B ≤ (fin.histRipple ⟨s, by omega⟩).card ∧
        (∀ u : Fin K, s < u.val → u.val ≤ t → (fin.histRipple u).card < B) ∧
        (fin.histRipple ⟨t, htK⟩).card ≤ C_lo}).toReal ≤
      Real.exp (-(((B - C_lo : ℕ) : ℝ) ^ 2 / (2 * ((t - s : ℕ) : ℝ)))) := by
  have hB1 : 1 ≤ B := by omega
  have hm0 : ((t - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [abstractRipplePMF, Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  refine (Finset.sum_le_sum fun τ _ =>
    mul_le_mul_of_nonneg_left (interval_drop_per_tau_le τ hst htK hB1 hBK hCB)
      ENNReal.toReal_nonneg).trans ?_
  rw [← Cslib.Probability.PMF.toOuterMeasure_bind_toReal,
    ← Cslib.Probability.PMF.pi_bind (kernel := fun (_ : Fin N) (r : Fin K) =>
      if s + 1 ≤ r.val ∧ r.val < s + 1 + (t - s) then
        coin (natRatioI (K - r.val - B) (K - r.val) (Nat.sub_le _ _))
      else PMF.pure false)]
  have hch := goodHit_chernoff_le (sub_le_interval_goodHit_mean hK hst htK hrate)
    (by positivity : (0 : ℝ) ≤ ((B - C_lo : ℕ) : ℝ) / ((t - s : ℕ) : ℝ))
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hm0] at hch
  refine hch.trans (Real.exp_le_exp.mpr (le_of_eq ?_))
  field_simp

end Cslib.Code.LTCodes
