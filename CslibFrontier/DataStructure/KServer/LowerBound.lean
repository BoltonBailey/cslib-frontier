/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.KServer.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Deterministic lower bound `k / (k - h + 1)` for the `k`-server problem

This file proves Theorem 6 of [Manasse, McGeoch and Sleator, *Competitive algorithms for server
problems*][ManasseMcGeochSleator1990] (and Corollary 7): on any metric space with at least `k + 1`
points, no deterministic online `k`-server algorithm can achieve a competitive ratio smaller than
`k / (k - h + 1)` against an offline adversary with `1 ≤ h ≤ k` servers, regardless of the
additive constant (`exists_ratio_violation_kh`, `not_competitive_kh_of_lt`,
`not_isCompetitiveAnyInit_kh_of_lt`). When `h = k`, this specializes to the ratio `k`
(`exists_ratio_violation`, `not_isCompetitiveFrom_of_lt`, `not_isCompetitive_of_lt`,
`not_isCompetitiveAnyInit_of_lt`). See also [Borodin and El-Yaniv, *Online Computation and
Competitive Analysis*, Chapter 10][BorodinElYaniv1998].

## Proof structure

1. **Lazy normalization (`lazify`, `cost_lazify_le`).** Any online strategy `A` can be simulated
   by one that moves at most one server per request, and only when the request is uncovered. By
   the triangle inequality this never costs more than `A`.
2. **Adversary.** Fix `k + 1` points `S` (the initial `k` distinct positions and one more point
   `z`). The adversary always requests the unique point of `S` not covered by the lazy simulation.
   The simulation then pays exactly the length of the request path, and at least `1` per request
   (`lazy_costFrom_ge`).
3. **The `C(k, h - 1)` shadow ensemble (`shadowStates`, `shadowSet`, `shadowHCost`).** For each
   `h`-element subset `C ⊆ S` containing the previous request `q`, `shadowStates` from an injective
   enumeration of `C` stays on `C` when a request hits `C` and otherwise moves the server at `q` to
   the new request `r` (`shadowStates_spec_set`). Summing step costs over `shadowSet S h q` yields
   `C(k - 1, h - 1) * pathLen M q rs` (`sum_shadowHCost`), so from any `h`-server start `t₀` some
   valid schedule costs at most `(C(k - 1, h - 1) / C(k, h - 1)) * pathLen = ((k - h + 1) / k) *
   pathLen` plus an initial transition constant (`exists_shadowH_le`).

## Main definitions

* `Cslib.DataStructure.KServer.lazify`: lazy normalization of an online strategy.
* `Cslib.DataStructure.KServer.shadowStates`: the offline shadow schedule.

## Main results

* `cost_lazify_le`: the lazy simulation never costs more than the original strategy.
* `exists_shadowH_le`: some `h`-server shadow schedule costs at most a `(k - h + 1) / k` fraction
  of the request path plus an initial transition constant.
* `exists_ratio_violation_kh`, `exists_ratio_violation`: no rational ratio `p / q < k / (k - h + 1)`
  (and `p / q < k` when `h = k`) with any additive constant.
* `not_competitive_kh_of_lt`, `not_isCompetitiveAnyInit_kh_of_lt`,
  `not_isCompetitiveFrom_of_lt`, `not_isCompetitive_of_lt`, `not_isCompetitiveAnyInit_of_lt`:
  no integer ratio `c < k / (k - h + 1)` (and `c < k` when `h = k`).

## References

* [M. S. Manasse, L. A. McGeoch and D. D. Sleator, *Competitive algorithms for server
  problems*][ManasseMcGeochSleator1990]
* [A. Borodin and R. El-Yaniv, *Online Computation and Competitive Analysis*][BorodinElYaniv1998]
-/

public section

namespace Cslib.DataStructure.KServer

open Cslib.DataStructure.Online

variable {α : Type} (M : NatMetric α) {k : Nat}

/-! ### Lazy normalization -/

/-- One lazy response at current configuration `c` when the simulated strategy is at `a`: stay
if `r` is covered, otherwise move the server whose label covers `r` in `a`. -/
noncomputable def lazyNext (c a : Fin k → α) (r : α) : Fin k → α :=
  open Classical in
  if ∃ i, c i = r then c
  else Function.extend a (fun j => Function.update c j r) (fun _ => c) r

private theorem moveCost_update_add_le (c a : Fin k → α) (j : Fin k) (r : α) (hj : a j = r) :
    moveCost M c (Function.update c j r) + moveCost M (Function.update c j r) a ≤
      moveCost M c a := by
  unfold moveCost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = j
  · subst hi
    simp only [Function.update_self, hj, M.dist_self, Nat.add_zero, le_refl]
  · simp only [Function.update_of_ne hi, M.dist_self, Nat.zero_add, le_refl]

theorem lazyNext_spec (c a : Fin k → α) (r : α) (ha : ∃ j, a j = r) :
    (∃ i, lazyNext c a r i = r) ∧
      (lazyNext c a r = c ∨ ∃ j, a j = r ∧ lazyNext c a r = Function.update c j r) := by
  classical
  by_cases hc : ∃ i, c i = r
  · simp only [lazyNext, hc, ↓reduceIte, true_or, and_true]
  · simp only [lazyNext, hc, ↓reduceIte, Function.extend_def, ha, ↓reduceDIte]
    exact ⟨⟨_, Function.update_self ..⟩, Or.inr ⟨_, Classical.choose_spec ha, rfl⟩⟩

/-- One lazy step costs no more than following the simulated strategy, measured with the
distance between the two configurations as a potential. -/
theorem moveCost_lazyNext_add_le (c a a' : Fin k → α) (r : α) (ha : ∃ j, a' j = r) :
    moveCost M c (lazyNext c a' r) + moveCost M (lazyNext c a' r) a' ≤
      moveCost M c a + moveCost M a a' := by
  have htri := moveCost_triangle M c a a'
  rcases (lazyNext_spec c a' r ha).2 with h | ⟨j, hj, h⟩
  · rw [h, moveCost_self]; omega
  · have := moveCost_update_add_le M c a' j r hj
    rw [h]; omega

/-- Lazy normalization of an online strategy: simulate `A` and move at most one server per
request, only when the request is uncovered. -/
noncomputable def lazify (A : DetStrategy (problem M k)) : DetStrategy (problem M k) where
  Mem := A.Mem × (Fin k → α)
  ValidMem x := A.ValidMem x.1
  project x := x.2
  init s := (A.init s, s)
  step x r := (A.step x.1 r, lazyNext x.2 (A.project (A.step x.1 r)) r)
  valid_init _ := ⟨(A.valid_init trivial).1, rfl⟩
  valid_step r hm := ⟨(A.valid_step r hm).1,
    (lazyNext_spec _ _ r (A.valid_step r hm).2).1⟩

private theorem costFrom_lazify_le (A : DetStrategy (problem M k)) (m : A.Mem) (hm : A.ValidMem m)
    (c : Fin k → α) (reqs : List α) :
    (lazify M A).costFrom (m, c) reqs ≤ A.costFrom m reqs + moveCost M c (A.project m) := by
  induction reqs generalizing m c with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have hstep := A.valid_step r hm
    have h1 := ih (A.step m r) hstep.1 (lazyNext c (A.project (A.step m r)) r)
    have h2 := moveCost_lazyNext_add_le M c (A.project m) (A.project (A.step m r)) r hstep.2
    change moveCost M c (lazyNext c (A.project (A.step m r)) r) +
        (lazify M A).costFrom (A.step m r, lazyNext c (A.project (A.step m r)) r) rs ≤
      moveCost M (A.project m) (A.project (A.step m r)) + A.costFrom (A.step m r) rs +
        moveCost M c (A.project m)
    omega

/-- The lazy simulation never costs more than the original strategy. -/
theorem cost_lazify_le (A : DetStrategy (problem M k)) (s₀ : Fin k → α) (reqs : List α) :
    (lazify M A).cost s₀ reqs ≤ A.cost s₀ reqs := by
  rw [(lazify M A).cost_eq_costFrom trivial, A.cost_eq_costFrom trivial]
  simpa [lazify, (A.valid_init (P := problem M k) trivial).2, moveCost_self] using
    costFrom_lazify_le M A (A.init s₀) (A.valid_init trivial).1 s₀ reqs

/-! ### Offline shadow schedules -/

section Shadow

variable [DecidableEq α]

/-- Move every server located at `x` to `y`. -/
def relocate (s : Fin k → α) (x y : α) : Fin k → α :=
  fun i => if s i = x then y else s i

/-- Shadow schedule: stay when the request is covered, otherwise move the server at the
previous request `q` to the new request. -/
def shadowStates (s : Fin k → α) (q : α) : List α → List (Fin k → α)
  | [] => []
  | r :: rs =>
    let s' := if ∃ i, s i = r then s else relocate s q r
    s' :: shadowStates s' r rs

/-- The `C(k, h - 1)` subsets of `S` of cardinality `h` that contain the active request `q`. -/
def shadowSet (S : Finset α) (h : Nat) (q : α) : Finset (Finset α) :=
  (S.powersetCard h).filter (q ∈ ·)

/-- One set-level shadow transition from `C` (covering `q`) upon request `r`: stay if `r ∈ C`,
otherwise replace `q` by `r`. -/
private def shadowStepSet (C : Finset α) (q r : α) : Finset α :=
  if r ∈ C then C else insert r (C.erase q)

/-- Total cost of the `h`-server shadow schedule on `C` after previous request `q`. -/
def shadowHCost (C : Finset α) (q : α) : List α → Nat
  | [] => 0
  | r :: rs =>
    if r ∈ C then shadowHCost (shadowStepSet C q r) r rs
    else M.dist q r + shadowHCost (shadowStepSet C q r) r rs

/-- Length of the path `q, r₁, r₂, …`. -/
def pathLen (q : α) : List α → Nat
  | [] => 0
  | r :: rs => M.dist q r + pathLen r rs

private theorem moveCost_relocate {s : Fin k → α} (hs : Function.Injective s) {q r : α}
    (hq : ∃ i, s i = q) : moveCost M s (relocate s q r) = M.dist q r := by
  obtain ⟨i, rfl⟩ := hq
  unfold moveCost relocate
  refine (Fintype.sum_eq_single i fun j hj => ?_).trans (by simp only [↓reduceIte])
  rw [ite_eq_right fun h => hj (hs h), M.dist_self]

private theorem relocate_injective {s : Fin k → α} (hs : Function.Injective s) {q r : α}
    (hr : ∀ i, s i ≠ r) : Function.Injective (relocate s q r) := by
  intro i j hij
  unfold relocate at hij
  split_ifs at hij with hi hj hj
  · exact hs (hi.trans hj.symm)
  · exact absurd hij.symm (hr j)
  · exact absurd hij (hr i)
  · exact hs hij

private theorem mem_range_relocate_iff {s : Fin k → α} {q r x : α} (hq : ∃ i, s i = q) :
    (∃ i, relocate s q r i = x) ↔ x = r ∨ (x ≠ q ∧ ∃ i, s i = x) := by
  obtain ⟨i₀, hi₀⟩ := hq
  unfold relocate
  constructor
  · rintro ⟨i, hi⟩
    split_ifs at hi with h
    · exact Or.inl hi.symm
    · exact Or.inr ⟨hi ▸ h, i, hi⟩
  · rintro (rfl | ⟨hxq, i, rfl⟩)
    · exact ⟨i₀, ite_eq_left hi₀⟩
    · exact ⟨i, ite_eq_right hxq⟩

/-- Every `h`-server injective configuration covering `C` executes `shadowStates` validly with
cost `shadowHCost M C q rs`. -/
theorem shadowStates_spec_set {h : Nat} {rs : List α} :
    ∀ {s : Fin h → α} {C : Finset α} {q : α}, Function.Injective s →
      (∀ x, (∃ i, s i = x) ↔ x ∈ C) → q ∈ C →
      (problem M h).ValidSchedule s rs (shadowStates s q rs) ∧
        (problem M h).scheduleCost s rs (shadowStates s q rs) = shadowHCost M C q rs := by
  induction rs with
  | nil => intro s C q _ _ _; exact ⟨trivial, rfl⟩
  | cons r rs ih =>
    intro s C q hs hrange hqC
    have hq : ∃ i, s i = q := (hrange q).2 hqC
    by_cases hrC : r ∈ C
    · have hcov : ∃ i, s i = r := (hrange r).2 hrC
      obtain ⟨hv, hc⟩ := ih hs hrange hrC
      simp only [shadowStates, hcov, ↓reduceIte, shadowHCost, shadowStepSet, hrC]
      refine ⟨⟨hcov, hv⟩, ?_⟩
      change moveCost M s s + _ = _
      rw [moveCost_self, hc, Nat.zero_add]
    · have hcov : ¬ ∃ i, s i = r := fun hc => hrC ((hrange r).1 hc)
      have hnot : ∀ i, s i ≠ r := fun i hi => hcov ⟨i, hi⟩
      have hinj := relocate_injective hs (q := q) hnot
      have hrange' : ∀ x, (∃ i, relocate s q r i = x) ↔ x ∈ insert r (C.erase q) := fun x => by
        rw [mem_range_relocate_iff hq, Finset.mem_insert, Finset.mem_erase, hrange x]
      obtain ⟨hv, hc⟩ := ih hinj hrange' (Finset.mem_insert_self r (C.erase q))
      simp only [shadowStates, hcov, ↓reduceIte, shadowHCost, shadowStepSet, hrC]
      refine ⟨⟨(mem_range_relocate_iff hq).2 (Or.inl rfl), hv⟩, ?_⟩
      change moveCost M s (relocate s q r) + _ = _
      rw [moveCost_relocate M hs hq, hc]

private theorem card_shadowSet {T : Finset α} {h : Nat} {q : α} (hq : q ∈ T) (hh : 1 ≤ h) :
    (shadowSet T h q).card = (T.card - 1).choose (h - 1) := by
  simpa [shadowSet] using
    Finset.card_filter_powersetCard_subset {q} T h (by simpa using hq) (by simpa using hh)

private theorem shadowStepSet_mem {S : Finset α} {h : Nat} {q r : α} (hrS : r ∈ S)
    {C : Finset α} (hC : C ∈ shadowSet S h q) :
    shadowStepSet C q r ∈ shadowSet S h r := by
  simp only [shadowSet, Finset.mem_filter, Finset.mem_powersetCard] at hC ⊢
  unfold shadowStepSet
  split_ifs with hrC
  · exact ⟨hC.1, hrC⟩
  · refine ⟨⟨Finset.insert_subset_iff.2 ⟨hrS, (Finset.erase_subset q C).trans hC.1.1⟩, ?_⟩,
      Finset.mem_insert_self r _⟩
    have hqnr : r ∉ C.erase q := fun hmem => hrC (Finset.erase_subset q C hmem)
    rw [Finset.card_insert_of_notMem hqnr, Finset.card_erase_add_one hC.2, hC.1.2]

private theorem shadowStepSet_involutive {S : Finset α} {h : Nat} {q r : α}
    {C : Finset α} (hC : C ∈ shadowSet S h q) :
    shadowStepSet (shadowStepSet C q r) r q = C := by
  have hqC : q ∈ C := (Finset.mem_filter.1 hC).2
  by_cases hrC : r ∈ C
  · simp only [shadowStepSet, hrC, hqC, ↓reduceIte]
  · have hqr : q ≠ r := fun h => hrC (h ▸ hqC)
    have hqnr : r ∉ C.erase q := fun hmem => hrC (Finset.erase_subset q C hmem)
    have hq_not_mem : q ∉ insert r (C.erase q) := fun hmem => by
      rcases Finset.mem_insert.1 hmem with rfl | hmem
      · exact hqr rfl
      · exact (Finset.mem_erase.1 hmem).1 rfl
    simp only [shadowStepSet, hrC, hq_not_mem, ↓reduceIte, Finset.erase_insert hqnr,
      Finset.insert_erase hqC]

/-- Exact combinatorial step sum: summing `shadowHCost` over all `h`-subsets of the `(k + 1)`-point
set `S` containing `q` gives `C(k - 1, h - 1) * pathLen M q rs`. -/
theorem sum_shadowHCost (S : Finset α) (hS : S.card = k + 1) {h : Nat} (hh1 : 1 ≤ h)
    {rs : List α} (hrs : ∀ r ∈ rs, r ∈ S) :
    ∀ {q : α}, q ∈ S →
      ∑ C ∈ shadowSet S h q, shadowHCost M C q rs = (k - 1).choose (h - 1) * pathLen M q rs := by
  induction rs with
  | nil => intro q _; simp only [shadowHCost, pathLen, Nat.mul_zero, Finset.sum_const_zero]
  | cons r rs ih =>
    intro q hqS
    have hrS := hrs r List.mem_cons_self
    have ih' := ih (fun x hx => hrs x (List.mem_cons_of_mem r hx)) hrS
    have hstep_sum :
        ∑ C ∈ shadowSet S h q, shadowHCost M (shadowStepSet C q r) r rs =
          ∑ C' ∈ shadowSet S h r, shadowHCost M C' r rs := by
      refine Finset.sum_nbij' (fun C => shadowStepSet C q r) (fun C' => shadowStepSet C' r q)
        (fun _ hC => shadowStepSet_mem hrS hC) (fun _ hC' => shadowStepSet_mem hqS hC')
        (fun _ hC => shadowStepSet_involutive hC) (fun _ hC' => shadowStepSet_involutive hC')
        fun _ _ => rfl
    have hsplit :
        ∑ C ∈ shadowSet S h q, shadowHCost M C q (r :: rs) =
          (∑ C ∈ shadowSet S h q, if r ∈ C then 0 else M.dist q r) +
            ∑ C ∈ shadowSet S h q, shadowHCost M (shadowStepSet C q r) r rs := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun C _ => ?_
      simp only [shadowHCost]
      split_ifs <;> omega
    rw [hsplit, hstep_sum, ih']
    have hfirst :
        ∑ C ∈ shadowSet S h q, (if r ∈ C then 0 else M.dist q r) =
          (k - 1).choose (h - 1) * M.dist q r := by
      by_cases hrq : r = q
      · subst hrq
        have hzero : ∀ C ∈ shadowSet S h r, (if r ∈ C then 0 else M.dist r r) = 0 := fun C hC =>
          ite_eq_left (Finset.mem_filter.1 hC).2
        rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, M.dist_self, Nat.mul_zero]
      · have hfilt : (shadowSet S h q).filter (r ∉ ·) = shadowSet (S.erase r) h q := by
          ext C
          simp only [shadowSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
          tauto
        have hsum_ite :
            ∑ C ∈ shadowSet S h q, (if r ∈ C then 0 else M.dist q r) =
              ((shadowSet S h q).filter (r ∉ ·)).card * M.dist q r := by
          rw [Finset.sum_ite, Finset.sum_const_zero, Nat.zero_add, Finset.sum_const, smul_eq_mul]
        rw [hsum_ite, hfilt, card_shadowSet (Finset.mem_erase.2 ⟨Ne.symm hrq, hqS⟩) hh1,
          Finset.card_erase_of_mem hrS, hS]
        rfl
    rw [hfirst, pathLen, Nat.mul_add]

private theorem card_insert_image {s₀ : Fin k → α} (hs₀ : Function.Injective s₀) {z : α}
    (hz : ∀ i, s₀ i ≠ z) : (insert z (Finset.univ.image s₀)).card = k + 1 := by
  rw [Finset.card_insert_of_notMem (by simpa using hz), Finset.card_image_of_injective _ hs₀,
    Finset.card_univ, Fintype.card_fin]

private theorem range_iff_insert_image {s₀ : Fin k → α} {z : α} (hz : ∀ i, s₀ i ≠ z) (x : α) :
    (∃ i, s₀ i = x) ↔ x ∈ insert z (Finset.univ.image s₀) ∧ x ≠ z := by
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  grind

private noncomputable def shadowConfig {h : Nat} (C : Finset α) (hC : C.card = h) :
    Fin h → α :=
  fun j => ((C.equivFinOfCardEq hC).symm j).val

omit [DecidableEq α] in
private theorem shadowConfig_spec {h : Nat} {C : Finset α} (hC : C.card = h) :
    Function.Injective (shadowConfig C hC) ∧
      ∀ x, (∃ j, shadowConfig C hC j = x) ↔ x ∈ C := by
  refine ⟨Subtype.val_injective.comp (C.equivFinOfCardEq hC).symm.injective, fun x => ?_⟩
  constructor
  · rintro ⟨j, rfl⟩
    exact ((C.equivFinOfCardEq hC).symm j).property
  · intro hx
    refine ⟨C.equivFinOfCardEq hC ⟨x, hx⟩, ?_⟩
    simp only [shadowConfig, Equiv.symm_apply_apply]

omit [DecidableEq α] in
private theorem moveCost_le_dist_sum {h : Nat} (t₀ s₁ : Fin h → α) {S : Finset α} (z : α)
    (hs₁_inj : Function.Injective s₁) (hs₁S : ∀ j, s₁ j ∈ S) :
    moveCost M t₀ s₁ ≤ (∑ j : Fin h, M.dist (t₀ j) z) + ∑ x ∈ S, M.dist z x := by
  classical
  calc
    moveCost M t₀ s₁ ≤ ∑ j : Fin h, (M.dist (t₀ j) z + M.dist z (s₁ j)) :=
      Finset.sum_le_sum fun j _ => M.dist_triangle _ _ _
    _ = (∑ j : Fin h, M.dist (t₀ j) z) + ∑ j : Fin h, M.dist z (s₁ j) := Finset.sum_add_distrib
    _ ≤ (∑ j : Fin h, M.dist (t₀ j) z) + ∑ x ∈ S, M.dist z x := by
      refine Nat.add_le_add_left ?_ _
      rw [← Finset.sum_image (f := fun x => M.dist z x) (g := s₁) fun _ _ _ _ h => hs₁_inj h]
      exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 fun j _ => hs₁S j)

/-- Averaging over the `C(k, h - 1)` shadow schedules: from any `h`-server start `t₀`, on
`z :: rest` with requests in `S = insert z (image s₀)`, some valid offline `h`-server schedule
satisfies `C(k, h - 1) * cost ≤ C(k, h - 1) * initBound + C(k - 1, h - 1) * pathLen M z rest`. -/
theorem exists_shadowH_le {s₀ : Fin k → α} (hs₀ : Function.Injective s₀) {z : α}
    (hz : ∀ i, s₀ i ≠ z) {h : Nat} (hh1 : 1 ≤ h) (hhk : h ≤ k) (t₀ : Fin h → α)
    {rest : List α} (hrest : ∀ r ∈ rest, r ∈ insert z (Finset.univ.image s₀)) :
    ∃ offStates, (problem M h).ValidSchedule t₀ (z :: rest) offStates ∧
      k.choose (h - 1) * (problem M h).scheduleCost t₀ (z :: rest) offStates ≤
        k.choose (h - 1) *
            ((∑ j : Fin h, M.dist (t₀ j) z) +
              ∑ x ∈ insert z (Finset.univ.image s₀), M.dist z x) +
          (k - 1).choose (h - 1) * pathLen M z rest := by
  set S := insert z (Finset.univ.image s₀)
  have hS := card_insert_image hs₀ hz
  have hzS : z ∈ S := Finset.mem_insert_self _ _
  have hcard : (shadowSet S h z).card = k.choose (h - 1) := by
    rw [card_shadowSet hzS hh1, hS, Nat.add_sub_cancel]
  have hpos : 0 < (shadowSet S h z).card := by
    rw [hcard]
    exact Nat.choose_pos (by omega)
  obtain ⟨C₀, hC₀mem, hC₀min⟩ :=
    Finset.exists_min_image (shadowSet S h z) (fun C => shadowHCost M C z rest)
      (Finset.card_pos.1 hpos)
  have hC₀ : C₀ ⊆ S ∧ C₀.card = h ∧ z ∈ C₀ := by
    simpa only [shadowSet, Finset.mem_filter, Finset.mem_powersetCard, and_assoc] using hC₀mem
  obtain ⟨hinj, hrange⟩ := shadowConfig_spec hC₀.2.1
  set s₁ := shadowConfig C₀ hC₀.2.1
  obtain ⟨hv, hc⟩ := shadowStates_spec_set M (rs := rest) hinj hrange hC₀.2.2
  refine ⟨s₁ :: shadowStates s₁ z rest, ⟨(hrange z).2 hC₀.2.2, hv⟩, ?_⟩
  change k.choose (h - 1) * (moveCost M t₀ s₁ + (problem M h).scheduleCost s₁ rest _) ≤ _
  rw [hc, Nat.mul_add]
  have hinit := Nat.mul_le_mul_left (k.choose (h - 1))
    (moveCost_le_dist_sum M t₀ s₁ z hinj fun j => hC₀.1 ((hrange (s₁ j)).1 ⟨j, rfl⟩))
  have havg : k.choose (h - 1) * shadowHCost M C₀ z rest ≤
      (k - 1).choose (h - 1) * pathLen M z rest := by
    rw [← sum_shadowHCost M S hS hh1 hrest hzS, ← hcard]
    calc
      (shadowSet S h z).card * shadowHCost M C₀ z rest
        = ∑ _C ∈ shadowSet S h z, shadowHCost M C₀ z rest := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ C ∈ shadowSet S h z, shadowHCost M C z rest :=
          Finset.sum_le_sum fun C hC => hC₀min C hC
  exact Nat.add_le_add hinit havg

end Shadow

/-! ### The adversary: request the uncovered point -/

open Classical in
/-- A point of `S` not occupied by `c` (default `x₀` if none). -/
private noncomputable def uncovered (S : Finset α) (x₀ : α) (c : Fin k → α) : α :=
  if h : ∃ x ∈ S, ∀ i, c i ≠ x then Classical.choose h else x₀

private theorem uncovered_spec {S : Finset α} (hS : S.card = k + 1) (x₀ : α) (c : Fin k → α) :
    uncovered S x₀ c ∈ S ∧ ∀ i, c i ≠ uncovered S x₀ c := by
  classical
  have hlt : (Finset.univ.image c).card < S.card := by grind [Finset.card_univ, Fintype.card_fin]
  obtain ⟨x, hxS, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have h : ∃ x ∈ S, ∀ i, c i ≠ x :=
    ⟨x, hxS, fun i hi => hx (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)⟩
  unfold uncovered
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

private theorem uncovered_unique {S : Finset α} (hS : S.card = k + 1) {c : Fin k → α}
    (hc : Function.Injective c) (hcS : ∀ i, c i ∈ S) {x y : α} (hx : x ∈ S) (hy : y ∈ S)
    (hxc : ∀ i, c i ≠ x) (hyc : ∀ i, c i ≠ y) : x = y := by
  classical
  by_contra hxy
  have hsub : Finset.univ.image c ⊆ (S.erase x).erase y := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
    exact Finset.mem_erase.2 ⟨hyc i, Finset.mem_erase.2 ⟨hxc i, hcS i⟩⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : ((S.erase x).erase y).card + 1 + 1 = k + 1 := by
    rw [Finset.card_erase_add_one (Finset.mem_erase.2 ⟨Ne.symm hxy, hy⟩),
      Finset.card_erase_add_one hx, hS]
  exact Nat.not_succ_le_self (k + 1)
    ((Nat.add_le_add_right (Nat.add_le_add_right h1 1) 1).trans_eq h2)

/-- One step of the lazy simulation on the uncovered request: the configuration stays injective
inside `S`, and the cost is the distance from the request to the next uncovered point. -/
private theorem lazy_uncovered_step {S : Finset α} (hS : S.card = k + 1) (x₀ : α)
    {c a : Fin k → α} (hc : Function.Injective c) (hcS : ∀ i, c i ∈ S)
    (ha : ∃ j, a j = uncovered S x₀ c) :
    let r := uncovered S x₀ c
    let c' := lazyNext c a r
    Function.Injective c' ∧ (∀ i, c' i ∈ S) ∧ moveCost M c c' = M.dist r (uncovered S x₀ c') ∧
      r ≠ uncovered S x₀ c' := by
  intro r c'
  obtain ⟨hrS, hrc⟩ := uncovered_spec hS x₀ c
  rcases (lazyNext_spec c a r ha).2 with h | ⟨j, _, hc'⟩
  · exact (lazyNext_spec c a r ha).1.elim fun i hi =>
      False.elim (hrc i ((congrFun h i).symm.trans hi))
  · change c' = Function.update c j r at hc'
    have hinj : Function.Injective c' := by
      intro i₁ i₂ hi
      simp only [hc', Function.update_apply] at hi
      split_ifs at hi with h₁ h₂ h₂
      · exact h₁.trans h₂.symm
      · exact absurd hi.symm (hrc i₂)
      · exact absurd hi (hrc i₁)
      · exact hc hi
    have hc'S : ∀ i, c' i ∈ S := fun i => by
      rw [hc', Function.update_apply]
      split_ifs
      exacts [hrS, hcS i]
    obtain ⟨hr'S, hr'c⟩ := uncovered_spec hS x₀ c'
    have hcj : uncovered S x₀ c' = c j := by
      refine uncovered_unique hS hinj hc'S hr'S (hcS j) hr'c fun i hi => ?_
      rw [hc', Function.update_apply] at hi
      split_ifs at hi with hij
      exacts [hrc j hi.symm, hij (hc hi)]
    refine ⟨hinj, hc'S, ?_, hcj ▸ fun h => hrc j h.symm⟩
    rw [hcj, hc', moveCost_update, M.dist_comm]

/-- Against the uncovered-point adversary, the lazy simulation pays the request path length, and
at least `1` per request. -/
private theorem lazy_costFrom_ge {S : Finset α} (hS : S.card = k + 1) (x₀ : α)
    (A : DetStrategy (problem M k)) (n : Nat) :
    ∀ (m : A.Mem) (c : Fin k → α), A.ValidMem m → Function.Injective c → (∀ i, c i ∈ S) →
      pathLen M (uncovered S x₀ c)
          ((lazify M A).adaptiveRequestsFrom (uncovered S x₀) (m, c) n).tail ≤
        (lazify M A).costFrom (m, c)
          ((lazify M A).adaptiveRequestsFrom (uncovered S x₀) (m, c) n) ∧
      n ≤ (lazify M A).costFrom (m, c)
        ((lazify M A).adaptiveRequestsFrom (uncovered S x₀) (m, c) n) := by
  induction n with
  | zero => intro m c _ _ _; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ n ih =>
    intro m c hm hc hcS
    set r := uncovered S x₀ c
    have hstep := A.valid_step r hm
    set c' := lazyNext c (A.project (A.step m r)) r
    obtain ⟨hinj, hc'S, hcost, hne⟩ : Function.Injective c' ∧ (∀ i, c' i ∈ S) ∧
        moveCost M c c' = M.dist r (uncovered S x₀ c') ∧ r ≠ uncovered S x₀ c' :=
      lazy_uncovered_step M hS x₀ hc hcS hstep.2
    obtain ⟨ih1, ih2⟩ := ih (A.step m r) c' hstep.1 hinj hc'S
    have hpos := M.dist_pos_of_ne hne
    change pathLen M r ((lazify M A).adaptiveRequestsFrom (uncovered S x₀) (A.step m r, c') n) ≤
        moveCost M c c' + (lazify M A).costFrom (A.step m r, c')
          ((lazify M A).adaptiveRequestsFrom (uncovered S x₀) (A.step m r, c') n) ∧
      n + 1 ≤ moveCost M c c' + (lazify M A).costFrom (A.step m r, c')
          ((lazify M A).adaptiveRequestsFrom (uncovered S x₀) (A.step m r, c') n)
    refine ⟨?_, by omega⟩
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      change M.dist r (uncovered S x₀ c') + pathLen M (uncovered S x₀ c')
        ((lazify M A).adaptiveRequestsFrom (uncovered S x₀) (A.step m r, c') (n + 1)).tail ≤ _
      rw [hcost]
      omega

/-! ### The lower bound -/

/-- **Manasse–McGeoch–Sleator lower bound, general `(k, h)` rational form**
([ManasseMcGeochSleator1990], Section 5, Theorem 6, pp. 220–222; Corollary 7, p. 222). Let `s₀`
place the `k` online servers on distinct points and let `z` be a further point. For every
`1 ≤ h ≤ k`, every offline initial configuration `t₀`, every deterministic online `k`-server
strategy `A`, every rational ratio `p / q < k / (k - h + 1)`, and every additive constant `b`, some
request sequence and valid `h`-server offline schedule from `t₀` satisfy
`p * OPT_h + b < q * cost_A`.

Source deviations: the paper states Theorem 6 as an exact ratio bound on a sequence of prefixes
with one offline `h`-server algorithm choosing its initial configuration, whereas here we formalize
the competitive-factor consequence of p. 222 directly (for every `p / q < k / (k - h + 1)`, additive
constant `b`, and arbitrary fixed initial offline configuration `t₀`), take distinct online initial
positions `hs₀` explicitly rather than WLOG, and state distances using `NatMetric` (integer
distances). -/
theorem exists_ratio_violation_kh {s₀ : Fin k → α} (hs₀ : Function.Injective s₀) {z : α}
    (hz : ∀ i, s₀ i ≠ z) {h : Nat} (hh1 : 1 ≤ h) (hhk : h ≤ k) (t₀ : Fin h → α)
    (A : DetStrategy (problem M k)) {p q : Nat} (hpq : p * (k - h + 1) < k * q) (b : Nat) :
    ∃ reqs offStates, (problem M h).ValidSchedule t₀ reqs offStates ∧
      p * (problem M h).scheduleCost t₀ reqs offStates + b < q * A.cost s₀ reqs := by
  classical
  set S := insert z (Finset.univ.image s₀)
  have hS := card_insert_image hs₀ hz
  have hs₀S : ∀ i, s₀ i ∈ S := fun i => ((range_iff_insert_image hz (s₀ i)).1 ⟨i, rfl⟩).1
  have hu : uncovered S z s₀ = z := by
    obtain ⟨h1, h2⟩ := uncovered_spec hS z s₀
    exact uncovered_unique hS hs₀ hs₀S h1 (Finset.mem_insert_self _ _) h2 hz
  set N := k.choose (h - 1)
  set K := (k - 1).choose (h - 1)
  have hNpos : 0 < N := Nat.choose_pos (by omega)
  have hbinom : K * k = N * (k - h + 1) := by
    have hmul := Nat.choose_mul_succ_eq (k - 1) (h - 1)
    have hk1 : k - 1 + 1 = k := by omega
    have hkh : k - (h - 1) = k - h + 1 := by omega
    rwa [hk1, hkh] at hmul
  have hpk : p * K < q * N := Nat.lt_of_mul_lt_mul_right (a := k) (by
    have hmul := Nat.mul_lt_mul_of_pos_left hpq hNpos
    rwa [Nat.mul_left_comm N p, ← hbinom, ← Nat.mul_assoc, Nat.mul_comm k q,
      ← Nat.mul_assoc, Nat.mul_comm N q] at hmul)
  set I := (∑ j : Fin h, M.dist (t₀ j) z) + ∑ x ∈ S, M.dist z x
  refine exists_ratio_violation_of_linear_bound (N := N) (K := K) (I₀ := N * I) hpk
    (fun n => ?_) b
  set reqs := (lazify M A).adaptiveRequests (uncovered S z) s₀ (n + 1)
  have hmem : ∀ r ∈ reqs, r ∈ S := fun r hr =>
    (lazify M A).mem_adaptiveRequests (Q := (· ∈ S))
      (fun {_} _ => (uncovered_spec hS z _).1) trivial hr
  have hhead : reqs = z :: reqs.tail := congrArg (· :: reqs.tail) hu
  obtain ⟨off, hv, hoff⟩ := exists_shadowH_le M hs₀ hz hh1 hhk t₀ (rest := reqs.tail)
    fun r hr => hmem r (List.mem_of_mem_tail hr)
  rw [← hhead] at hv hoff
  obtain ⟨h1, h2⟩ := lazy_costFrom_ge M hS z A (n + 1) (A.init s₀) s₀
    (A.valid_init trivial).1 hs₀ hs₀S
  rw [hu] at h1
  have hA := ((lazify M A).cost_eq_costFrom trivial reqs).symm.trans_le (cost_lazify_le M A s₀ reqs)
  exact ⟨reqs, off, hv, hoff.trans (Nat.add_le_add_left (Nat.mul_le_mul_left K (h1.trans hA)) _),
    Nat.lt_of_succ_le (h2.trans hA)⟩

/-- From `k` distinct initial positions avoiding some further point, no deterministic online
`k`-server strategy achieves competitive ratio `c` against `h` offline servers (`1 ≤ h ≤ k`) when
`c * (k - h + 1) < k`, whatever the additive constant `b`. -/
theorem not_competitive_kh_of_lt {s₀ : Fin k → α} (hs₀ : Function.Injective s₀) {z : α}
    (hz : ∀ i, s₀ i ≠ z) {h : Nat} (hh1 : 1 ≤ h) (hhk : h ≤ k) (t₀ : Fin h → α)
    (A : DetStrategy (problem M k)) {c : Nat} (hc : c * (k - h + 1) < k) (b : Nat) :
    ¬ ∀ reqs offStates, (problem M h).ValidSchedule t₀ reqs offStates →
      A.cost s₀ reqs ≤ c * (problem M h).scheduleCost t₀ reqs offStates + b :=
  not_competitive_of_ratio_violation <|
    exists_ratio_violation_kh M hs₀ hz hh1 hhk t₀ A (p := c) (q := 1) (by rwa [Nat.mul_one]) b

/-- On any metric with `k + 1` distinct points, no deterministic online `k`-server strategy
achieves competitive ratio `c` against `h` offline servers (`1 ≤ h ≤ k`) across arbitrary initial
configurations when `c * (k - h + 1) < k`. -/
theorem not_isCompetitiveAnyInit_kh_of_lt {s : Fin (k + 1) → α} (hs : Function.Injective s)
    {h : Nat} (hh1 : 1 ≤ h) (hhk : h ≤ k) (A : DetStrategy (problem M k)) {c : Nat}
    (hc : c * (k - h + 1) < k) (b : Nat) :
    ¬ ∀ s₀ t₀ reqs offStates, (problem M h).ValidSchedule t₀ reqs offStates →
      A.cost s₀ reqs ≤ c * (problem M h).scheduleCost t₀ reqs offStates + b := by
  intro hcomp
  refine not_competitive_kh_of_lt M (s₀ := s ∘ Fin.castSucc) (hs.comp (Fin.castSucc_injective k))
    (z := s (Fin.last k)) (fun i hi => (Fin.castSucc_lt_last i).ne (hs hi)) hh1 hhk
    (fun j => s (Fin.castLE (Nat.le_succ_of_le hhk) j)) A hc b ?_
  exact hcomp _ _

/-- **Manasse–McGeoch–Sleator lower bound, rational form (`h = k`).** Let `s₀` place the `k`
servers on distinct points and let `z` be a further point. For every deterministic online strategy
`A`, every rational ratio `p / q < k` and every additive constant `b`, some request sequence and
valid offline schedule from `s₀` satisfy `p * OPT + b < q * cost_A`. -/
theorem exists_ratio_violation {s₀ : Fin k → α} (hs₀ : Function.Injective s₀) {z : α}
    (hz : ∀ i, s₀ i ≠ z) (A : DetStrategy (problem M k)) {p q : Nat} (hpq : p < k * q)
    (b : Nat) :
    ∃ reqs offStates, (problem M k).ValidSchedule s₀ reqs offStates ∧
      p * (problem M k).scheduleCost s₀ reqs offStates + b < q * A.cost s₀ reqs :=
  exists_ratio_violation_kh M hs₀ hz (by rcases k with _ | k <;> omega) le_rfl s₀ A
    (by rw [Nat.sub_self, Nat.zero_add, Nat.mul_one]; exact hpq) b

/-- **Manasse–McGeoch–Sleator lower bound.** From `k` distinct initial positions avoiding some
further point, no deterministic online `k`-server strategy is `(c, b)`-competitive for `c < k`. -/
theorem not_isCompetitiveFrom_of_lt {s₀ : Fin k → α} (hs₀ : Function.Injective s₀) {z : α}
    (hz : ∀ i, s₀ i ≠ z) (A : DetStrategy (problem M k)) {c : Nat} (hc : c < k) (b : Nat) :
    ¬ A.IsCompetitiveFrom s₀ c b :=
  not_competitive_of_ratio_violation <|
    exists_ratio_violation M hs₀ hz A (p := c) (q := 1) (by rwa [Nat.mul_one]) b

/-- On any metric with `k + 1` distinct points, no deterministic online `k`-server strategy is
`(c, b)`-competitive for `c < k`. -/
theorem not_isCompetitive_of_lt {s : Fin (k + 1) → α} (hs : Function.Injective s)
    (A : DetStrategy (problem M k)) {c : Nat} (hc : c < k) (b : Nat) :
    ¬ A.IsCompetitive c b := fun h =>
  not_isCompetitiveFrom_of_lt M (s₀ := s ∘ Fin.castSucc) (hs.comp (Fin.castSucc_injective k))
    (z := s (Fin.last k)) (fun i hi => (Fin.castSucc_lt_last i).ne (hs hi)) A hc b (h _ trivial)

/-- The lower bound also refutes competitiveness against offline schedules from arbitrary
initial configurations. -/
theorem not_isCompetitiveAnyInit_of_lt {s : Fin (k + 1) → α} (hs : Function.Injective s)
    (A : DetStrategy (problem M k)) {c : Nat} (hc : c < k) (b : Nat) :
    ¬ A.IsCompetitiveAnyInit c b := fun h =>
  not_isCompetitive_of_lt M hs A hc b h.toIsCompetitive

end Cslib.DataStructure.KServer
