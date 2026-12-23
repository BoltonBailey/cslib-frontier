/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.ListUpdate.Bit
public import CslibFrontier.DataStructure.Online.Behavioral
public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.DataStructure.ListUpdate.LowerBound
import CslibFrontier.DataStructure.Online.KuhnAndYao
import CslibFrontier.Foundations.Data.BitString.Flip
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.SumRing

/-!
# Behavioural `BIT`, Teia's `3/2` Randomized Lower Bound, and `Transpose`

Extends `CslibFrontier.DataStructure.ListUpdate.Bit` with three classical list-update results
([Borodin and El-Yaniv][BorodinElYaniv1998], [Sleator and Tarjan][SleatorTarjan1985],
[Teia][Teia1993]):

1. **Behavioural `BIT`:** defines the behavioural presentation `bitBehavioral` on top of
   `Cslib.DataStructure.ListUpdate.bitStep` / `bitDet` / `bit`, proves exact expected-cost
   equivalence (`expectedCost_bitBehavioral_eq`), and deduces `(7 / 4, 0)`-competitiveness
   (`bitBehavioral_isCompetitive`) from `Cslib.DataStructure.ListUpdate.bit_isCompetitive`.
2. **Teia (1993) oblivious randomized lower bound for every nonempty universe (1 ≤ n):** excludes
   `(c, b)`-competitiveness for every `c < (3 n + 5) / (2 (n + 3))` (`→ 3 / 2`) and every
   finite `b ≠ ⊤` across both mixed and behavioural strategies via the finite-horizon
   Kuhn–Yao compiler (`not_isCompetitive_rand_of_lt_teia`,
   `not_isCompetitive_behavioral_of_lt_teia`, `exists_card_not_isCompetitive_of_lt_three_halves`).
3. **Sleator–Tarjan (1985) `Transpose`:** fails `(c, b)`-competitiveness whenever `3 c < 2 n`
   (`transposeStrategy_not_isCompetitive_of_lt`).

Only [SleatorTarjan1985] (§2, pp. 203 & 205) has been verified against a primary PDF; the
remaining primary texts were not inspected firsthand and no internal chapter or theorem numbers
are claimed as verified for them.

## Main definitions

* `Cslib.DataStructure.ListUpdate.BitBehavioralMem`, `bitBehavioral`: behavioural presentation of
  `BIT`, sampling its parity bit table on the first request.
* `Cslib.DataStructure.ListUpdate.teiaPhaseReqs`, `teiaPhaseEnd`, `teiaPhaseSchedule`,
  `teiaReqs`, `teiaSchedule`: Teia's multi-phase oblivious input distribution and offline schedule.
* `Cslib.DataStructure.ListUpdate.transpose`, `transposeStrategy`: Sleator–Tarjan `Transpose`.

## Main results

* `expectedCost_bitBehavioral_eq`, `bitBehavioral_isCompetitive`.
* `validSchedule_teiaSchedule`, `two_mul_sum_teiaPhaseSchedule_cost`,
  `teiaPhase_amortized_lower_bound`, `not_isCompetitive_rand_of_lt_teia`,
  `not_isCompetitive_behavioral_of_lt_teia`, `exists_card_not_isCompetitive_of_lt_three_halves`.
* `transposeStrategy_not_isCompetitive_of_lt`.

## References

* [A. Borodin and R. El-Yaniv, *Online Computation and Competitive Analysis*][BorodinElYaniv1998]
  (locator not verified against primary text).
* [D. D. Sleator and R. E. Tarjan, *Amortized Efficiency of List Update and Paging
  Rules*][SleatorTarjan1985], Comm. ACM 28(2):202-208, §2, pp. 203 & 205 (Transpose
  counterexample).
* [B. Teia, *A lower bound for randomized list update algorithms*][Teia1993] (locator not
  verified against primary text).
* [A. C.-C. Yao, *Probabilistic computations: toward a unified measure of complexity*][Yao1977]
  (locator not verified against primary text).
-/

public section

namespace Cslib.DataStructure.ListUpdate

open Finset Cslib.DataStructure.Online Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Shared Boolean-table sum helpers -/

section BoolTableHelpers

variable {α : Type} [Fintype α] [DecidableEq α]

private theorem card_bool_fun : Fintype.card (α → Bool) = 2 ^ Fintype.card α := by
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_bool]

private theorem card_fin_bool_fun (K : ℕ) :
    Fintype.card (Fin K → α → Bool) = 2 ^ (K * Fintype.card α) := by
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_bool_fun,
    ← pow_mul, mul_comm]

private theorem isArrangement_project_of_validMem [Nonempty α] (A : DetStrategy (problem α))
    {m : A.Mem} (hm : A.ValidMem m) : IsArrangement (A.project m) :=
  (A.valid_step (Classical.arbitrary α) hm).2.1

private theorem two_mul_sum_single_bool (r : α) (f : Bool → ℕ) :
    2 * ∑ b : α → Bool, f (b r) = (f false + f true) * 2 ^ Fintype.card α := by
  have h := Cslib.BitString.sum_update_false_add_update_true r (fun b => f (b r))
  simp only [Function.update_self, Finset.sum_const, Finset.card_univ, card_bool_fun,
    smul_eq_mul] at h
  linarith

private theorem four_mul_sum_update_pair (x y : α) (g : (α → Bool) → ℕ) :
    4 * ∑ u : α → Bool, g u =
      ∑ u : α → Bool,
        (g (Function.update (Function.update u x false) y false) +
         g (Function.update (Function.update u x false) y true) +
         g (Function.update (Function.update u x true) y false) +
         g (Function.update (Function.update u x true) y true)) := by
  have hy := Cslib.BitString.sum_update_false_add_update_true y g
  have hx := Cslib.BitString.sum_update_false_add_update_true x
    (fun u => g (Function.update u y false) + g (Function.update u y true))
  simp_rw [← add_assoc] at hx
  omega

end BoolTableHelpers

/-! ### 1. Behavioural presentation of `BIT` -/

section BitBehavioral

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Controller memory for the behavioural presentation of `BIT`: the current list arrangement
together with the per-item parity bit table once sampled on the first request. -/
structure BitBehavioralMem (α : Type) where
  /-- Current list arrangement. -/
  list : List α
  /-- Parity bit table (`none` before the first request, `some b` thereafter). -/
  bits : Option (α → Bool)

/-- Behavioural presentation of `BIT`, sampling its parity bit table uniformly on the first
request and then running `Cslib.DataStructure.ListUpdate.bitStep`. -/
@[expose] noncomputable def bitBehavioral (α : Type) [Fintype α] [DecidableEq α] :
    BehavioralStrategy (problem α) where
  Mem := BitBehavioralMem α
  ValidMem m := IsArrangement m.list
  project m := m.list
  init s₀ := ⟨s₀, none⟩
  step m r := match m.bits with
    | some b => PMF.pure (let m' := bitStep ⟨m.list, b⟩ r; ⟨m'.list, some m'.bits⟩)
    | none => (PMF.uniformOfFintype (α → Bool)).map fun b₀ =>
        let m' := bitStep ⟨m.list, b₀⟩ r; ⟨m'.list, some m'.bits⟩
  valid_init hs₀ := ⟨hs₀, rfl⟩
  valid_step {m} r hm m' hm' := by
    rcases m with ⟨l, _ | b⟩
    · simp only [PMF.mem_support_map_iff] at hm'
      obtain ⟨b₀, -, rfl⟩ := hm'
      have hnext : IsArrangement (bitStep ⟨l, b₀⟩ r).list := isArrangement_bitStep hm r
      exact ⟨hnext, hm, hnext⟩
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hm'
      subst hm'
      have hnext : IsArrangement (bitStep ⟨l, b⟩ r).list := isArrangement_bitStep hm r
      exact ⟨hnext, hm, hnext⟩

private theorem expectedCostFrom_bitBehavioral_some (l : List α) (b : α → Bool) (reqs : List α) :
    (bitBehavioral α).expectedCostFrom ⟨l, some b⟩ reqs =
      ((bitDet α b).costFrom ⟨l, b⟩ reqs : ℝ≥0∞) := by
  induction reqs generalizing l b with
  | nil =>
    change (0 : ℝ≥0∞) = ((0 : ℕ) : ℝ≥0∞)
    exact Nat.cast_zero.symm
  | cons r rs ih =>
    change (∑' m', PMF.pure (⟨(bitStep ⟨l, b⟩ r).list, some (bitStep ⟨l, b⟩ r).bits⟩ :
        BitBehavioralMem α) m' *
      ((stepCost l r m'.list : ℝ≥0∞) + (bitBehavioral α).expectedCostFrom m' rs)) = _
    rw [Cslib.Probability.PMF.tsum_pure_mul, ih (bitStep ⟨l, b⟩ r).list (bitStep ⟨l, b⟩ r).bits,
      bitDet_costFrom_eq _ b, ← Nat.cast_add]
    rfl

/-- The behavioural and mixed presentations of `BIT` incur identical expected cost on every
request sequence. -/
theorem expectedCost_bitBehavioral_eq {s₀ : List α} (reqs : List α) :
    (bitBehavioral α).expectedCost s₀ reqs = RandStrategy.expectedCost (bit α) s₀ reqs := by
  rw [expectedCost_bit_eq_sum]
  cases reqs with
  | nil =>
    change (0 : ℝ≥0∞) = (∑ b : α → Bool, ((bitDet α b).cost s₀ [] : ℝ≥0∞)) /
      (Fintype.card (α → Bool) : ℝ≥0∞)
    have hz (b : α → Bool) : (bitDet α b).cost s₀ [] = 0 := rfl
    simp_rw [hz, Nat.cast_zero, Finset.sum_const_zero, ENNReal.zero_div]
  | cons r rs =>
    change (∑' m', ((PMF.uniformOfFintype (α → Bool)).map fun b₀ =>
        (⟨(bitStep ⟨s₀, b₀⟩ r).list, some (bitStep ⟨s₀, b₀⟩ r).bits⟩ : BitBehavioralMem α)) m' *
        ((stepCost s₀ r m'.list : ℝ≥0∞) + (bitBehavioral α).expectedCostFrom m' rs)) = _
    rw [Cslib.Probability.PMF.tsum_map_mul, tsum_fintype, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₀ _ => ?_
    have hcost : (bitDet α b₀).cost s₀ (r :: rs) = (bitDet α b₀).costFrom ⟨s₀, b₀⟩ (r :: rs) := rfl
    rw [PMF.uniformOfFintype_apply, expectedCostFrom_bitBehavioral_some,
      hcost, bitDet_costFrom_eq _ b₀, mul_comm, ← Nat.cast_add]
    rfl

/-- The behavioural presentation of `BIT` is `(7 / 4, 0)`-competitive. -/
theorem bitBehavioral_isCompetitive (α : Type) [Fintype α] [DecidableEq α] :
    (bitBehavioral α).IsCompetitive (7 / 4) 0 := by
  intro s₀ hs₀ reqs states hv
  rw [expectedCost_bitBehavioral_eq]
  exact bit_isCompetitive s₀ hs₀ reqs states hv

end BitBehavioral

/-! ### 2. Teia's `(3n + 5) / (2(n + 3)) → 3/2` oblivious randomized lower bound -/

section Teia

variable {α : Type} [Fintype α] [DecidableEq α]

/-- One Teia phase from reference list `L` under coin table `u : α → Bool`. -/
@[expose] def teiaPhaseReqs (L : List α) (u : α → Bool) : List α :=
  L.flatMap fun a => if u a then [a, a, a] else [a]

/-- Reference offline list at the end of a Teia phase. -/
@[expose] def teiaPhaseEnd (L : List α) (u : α → Bool) : List α :=
  L.foldl (fun cur a => if u a then moveToFront a cur else cur) L

/-- Valid offline state trajectory serving `teiaPhaseReqs L u` from `L`. -/
@[expose] def teiaPhaseSchedule (L : List α) (u : α → Bool) : List (List α) :=
  (L.foldl
    (fun (acc : List α × List (List α)) a =>
      if u a then
        let cur' := moveToFront a acc.1
        (cur', acc.2 ++ [cur', cur', cur'])
      else (acc.1, acc.2 ++ [acc.1]))
    (L, [])).2

/-- Multi-phase Teia request sequence over `N` independent coin tables. -/
@[expose] def teiaReqs (s₀ : List α) : {N : ℕ} → (Fin N → α → Bool) → List α
  | 0, _ => []
  | _ + 1, us =>
      teiaPhaseReqs s₀ (us 0) ++ teiaReqs (teiaPhaseEnd s₀ (us 0)) (Fin.tail us)

/-- Multi-phase Teia offline schedule serving `teiaReqs s₀ us` from `s₀`. -/
@[expose] def teiaSchedule (s₀ : List α) : {N : ℕ} → (Fin N → α → Bool) → List (List α)
  | 0, _ => []
  | _ + 1, us =>
      teiaPhaseSchedule s₀ (us 0) ++ teiaSchedule (teiaPhaseEnd s₀ (us 0)) (Fin.tail us)

private def teiaFold (u : α → Bool) (cur : List α) (xs : List α) : List α × List (List α) :=
  xs.foldl
    (fun (acc : List α × List (List α)) a =>
      if u a then
        let cur' := moveToFront a acc.1
        (cur', acc.2 ++ [cur', cur', cur'])
      else (acc.1, acc.2 ++ [acc.1]))
    (cur, [])

omit [Fintype α] in
private theorem teiaFold_fst (u : α → Bool) (cur xs : List α) :
    (teiaFold u cur xs).1 = xs.foldl (fun c a => if u a then moveToFront a c else c) cur := by
  have hgen : ∀ (acc : List α × List (List α)) (ys : List α),
      (ys.foldl (fun (acc : List α × List (List α)) a =>
        if u a then let cur' := moveToFront a acc.1; (cur', acc.2 ++ [cur', cur', cur'])
        else (acc.1, acc.2 ++ [acc.1])) acc).1 =
      ys.foldl (fun c a => if u a then moveToFront a c else c) acc.1 := by
    intro acc ys
    induction ys generalizing acc with
    | nil => rfl
    | cons a ys ih =>
      simp only [List.foldl_cons]
      cases u a <;> exact ih _
  exact hgen (cur, []) xs

omit [Fintype α] in
private theorem teiaFold_snd_cons (u : α → Bool) (cur : List α) (a : α) (xs : List α) :
    (teiaFold u cur (a :: xs)).2 =
      (if u a then [moveToFront a cur, moveToFront a cur, moveToFront a cur] else [cur]) ++
        (teiaFold u (if u a then moveToFront a cur else cur) xs).2 := by
  have hgen : ∀ (c : List α) (pref : List (List α)) (ys : List α),
      (ys.foldl (fun (acc : List α × List (List α)) x =>
        if u x then let cur' := moveToFront x acc.1; (cur', acc.2 ++ [cur', cur', cur'])
        else (acc.1, acc.2 ++ [acc.1])) (c, pref)).2 =
      pref ++ (teiaFold u c ys).2 := by
    intro c pref ys
    induction ys generalizing c pref with
    | nil => simp only [List.foldl_nil, teiaFold, List.append_nil]
    | cons x ys ih =>
      simp only [teiaFold, List.foldl_cons]
      cases hux : u x
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
        rw [ih c (pref ++ [c]), ih c [c], List.append_assoc]
      · simp only [↓reduceIte, List.nil_append]
        rw [ih (moveToFront x c) (pref ++ [moveToFront x c, moveToFront x c, moveToFront x c]),
          ih (moveToFront x c) [moveToFront x c, moveToFront x c, moveToFront x c],
          List.append_assoc]
  simp only [teiaFold, List.foldl_cons]
  cases hua : u a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
  · exact hgen cur [cur] xs
  · exact hgen (moveToFront a cur) [moveToFront a cur, moveToFront a cur, moveToFront a cur] xs

omit [Fintype α] in
private theorem isArrangement_teiaPhaseEnd_aux (u : α → Bool) {cur : List α}
    (hcur : IsArrangement cur) (xs : List α) :
    IsArrangement (xs.foldl (fun c a => if u a then moveToFront a c else c) cur) := by
  induction xs generalizing cur with
  | nil => exact hcur
  | cons a xs ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact ih (isArrangement_moveToFront hcur a)
    · exact ih hcur

private theorem validSchedule_teiaFold (u : α → Bool) {cur : List α} (hcur : IsArrangement cur)
    (xs : List α) :
    (problem α).ValidSchedule cur (teiaPhaseReqs xs u) (teiaFold u cur xs).2 ∧
      (problem α).finalState cur (teiaFold u cur xs).2 = (teiaFold u cur xs).1 := by
  induction xs generalizing cur with
  | nil => exact ⟨trivial, rfl⟩
  | cons a xs ih =>
    rw [teiaFold_snd_cons, teiaFold_fst, List.foldl_cons]
    simp only [teiaPhaseReqs, List.flatMap_cons]
    cases hua : u a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append]
      obtain ⟨hv, hfin⟩ := ih hcur
      refine ⟨⟨⟨hcur, hcur⟩, hv⟩, ?_⟩
      change (problem α).finalState cur (teiaFold u cur xs).2 = _
      rwa [teiaFold_fst] at hfin
    · simp only [↓reduceIte, List.cons_append, List.nil_append]
      have hm := isArrangement_moveToFront hcur a
      obtain ⟨hv, hfin⟩ := ih hm
      refine ⟨⟨⟨hcur, hm⟩, ⟨hm, hm⟩, ⟨hm, hm⟩, hv⟩, ?_⟩
      change (problem α).finalState (moveToFront a cur) (teiaFold u (moveToFront a cur) xs).2 = _
      rwa [teiaFold_fst] at hfin

theorem validSchedule_teiaSchedule {s₀ : List α} (hs₀ : IsArrangement s₀) {N : ℕ}
    (us : Fin N → α → Bool) :
    (problem α).ValidSchedule s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us) := by
  induction N generalizing s₀ with
  | zero => trivial
  | succ N ih =>
    obtain ⟨hv1, hfin1⟩ := validSchedule_teiaFold (us 0) hs₀ s₀
    have hend : (teiaFold (us 0) s₀ s₀).1 = teiaPhaseEnd s₀ (us 0) := teiaFold_fst (us 0) s₀ s₀
    have hv2 := ih (isArrangement_teiaPhaseEnd_aux (us 0) hs₀ s₀) (Fin.tail us)
    have hfin1' : (problem α).finalState s₀ (teiaPhaseSchedule s₀ (us 0)) =
        teiaPhaseEnd s₀ (us 0) := hfin1.trans hend
    exact (problem α).validSchedule_append hv1 (by rwa [hfin1'])

omit [Fintype α] in
private theorem pairwise_idxOf_lt {l : List α} (hl : l.Nodup) :
    l.Pairwise (fun a b => l.idxOf a < l.idxOf b) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.nodup_cons.mp hl
    refine List.Pairwise.cons (fun b hb => ?_) ?_
    · have hba : b ≠ a := fun h => hat (h ▸ hb)
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hba.symm]
      exact Nat.succ_pos _
    · exact (ih ht).imp_of_mem fun {x y} hx hy hlt => by
        have hxa : x ≠ a := fun h => hat (h ▸ hx)
        have hya : y ≠ a := fun h => hat (h ▸ hy)
        rw [List.idxOf_cons_ne _ hxa.symm, List.idxOf_cons_ne _ hya.symm]
        exact Nat.succ_lt_succ hlt

private theorem scheduleCost_teiaFold_eq {L cur : List α} (hL : IsArrangement L)
    (hcur : IsArrangement cur) (u : α → Bool) (xs : List α)
    (hpre : ∀ a ∈ xs, ∀ y, cur.idxOf y < cur.idxOf a ↔ L.idxOf y < L.idxOf a)
    (hpair : xs.Pairwise (fun a b => L.idxOf a < L.idxOf b)) :
    (problem α).scheduleCost cur (teiaPhaseReqs xs u) (teiaFold u cur xs).2 =
      (xs.map fun a => L.idxOf a + 1 + if u a then 2 else 0).sum := by
  induction xs generalizing cur with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpair
    have hidx_a : cur.idxOf a = L.idxOf a := by
      rw [← card_filter_idxOf_lt hcur a, ← card_filter_idxOf_lt hL a]
      congr 1; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpre a List.mem_cons_self]
    rw [teiaFold_snd_cons]
    simp only [teiaPhaseReqs, List.flatMap_cons, List.map_cons, List.sum_cons]
    cases hua : u a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, add_zero]
      change stepCost cur a cur +
          (problem α).scheduleCost cur (teiaPhaseReqs xs u) (teiaFold u cur xs).2 = _
      rw [stepCost, inversions_self, zero_add, hidx_a,
        ih hcur (fun b hb => hpre b (List.mem_cons_of_mem a hb)) htail]
    · have hm := isArrangement_moveToFront hcur a
      have hpre' : ∀ b ∈ xs, ∀ y,
          (moveToFront a cur).idxOf y < (moveToFront a cur).idxOf b ↔ L.idxOf y < L.idxOf b := by
        intro b hb y
        have hab : L.idxOf a < L.idxOf b := hhead b hb
        have hba : b ≠ a := fun h => lt_irrefl _ (h ▸ hab)
        by_cases hya : y = a
        · subst hya
          rw [idxOf_moveToFront_self, idxOf_moveToFront_of_ne hba]
          exact ⟨fun _ => hab, fun _ => Nat.succ_pos _⟩
        · rw [idxOf_moveToFront_lt_iff hya hba cur, hpre b (List.mem_cons_of_mem a hb)]
      simp only [↓reduceIte, List.cons_append, List.nil_append]
      have h1 : stepCost cur a (moveToFront a cur) = L.idxOf a + 1 := by
        rw [stepCost_moveToFront hcur a, hidx_a]
      have h2 : stepCost (moveToFront a cur) a (moveToFront a cur) = 1 := by
        simp only [stepCost, inversions_self, idxOf_moveToFront_self, zero_add]
      change stepCost cur a (moveToFront a cur) +
          (stepCost (moveToFront a cur) a (moveToFront a cur) +
            (stepCost (moveToFront a cur) a (moveToFront a cur) +
              (problem α).scheduleCost (moveToFront a cur) (teiaPhaseReqs xs u)
                (teiaFold u (moveToFront a cur) xs).2)) = _
      rw [h1, h2, ih hm hpre' htail]
      omega

private theorem sum_idxOf_arrangement {L : List α} (hL : IsArrangement L) :
    2 * ∑ a : α, L.idxOf a = Fintype.card α * (Fintype.card α - 1) := by
  have heq : ∑ a : α, L.idxOf a = ∑ k ∈ Finset.range (Fintype.card α), k := by
    refine Finset.sum_bij (fun a _ => L.idxOf a) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a _
      rw [Finset.mem_range, ← hL.length_eq]
      exact List.idxOf_lt_length_of_mem (hL.2 a)
    · intro a₁ _ a₂ _ h
      exact hL.idxOf_inj.mp h
    · intro k hk
      rw [Finset.mem_range, ← hL.length_eq] at hk
      exact ⟨L[k], Finset.mem_univ _, hL.1.idxOf_getElem k hk⟩
  rw [heq, mul_comm, Finset.sum_range_id_mul_two]

/-- Exact expected offline phase cost `n (n + 3) / 2`. -/
theorem two_mul_sum_teiaPhaseSchedule_cost {L : List α} (hL : IsArrangement L) :
    2 * ∑ u : α → Bool, (problem α).scheduleCost L (teiaPhaseReqs L u) (teiaPhaseSchedule L u) =
      2 ^ Fintype.card α * (Fintype.card α * (Fintype.card α + 3)) := by
  have hcost : ∀ u : α → Bool,
      (problem α).scheduleCost L (teiaPhaseReqs L u) (teiaPhaseSchedule L u) =
        ∑ a : α, (L.idxOf a + 1 + if u a then 2 else 0) := fun u => by
    have h1 := scheduleCost_teiaFold_eq hL hL u L (fun _ _ _ => Iff.rfl) (pairwise_idxOf_lt hL.1)
    change (problem α).scheduleCost L (teiaPhaseReqs L u) (teiaFold u L L).2 = _
    rw [h1, ← List.sum_toFinset _ hL.1]
    congr 1
    ext a
    simp only [List.mem_toFinset, Finset.mem_univ, hL.2 a]
  simp_rw [hcost]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ a : α,
      2 * ∑ u : α → Bool, (L.idxOf a + 1 + if u a then 2 else 0) =
        (2 * L.idxOf a + 4) * 2 ^ Fintype.card α := fun a => by
    have h := two_mul_sum_single_bool a (fun c => L.idxOf a + 1 + if c then 2 else 0)
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
    rw [h]; ring
  rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_idxOf_arrangement hL, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · simp [h0]
  · have hsub : Fintype.card α * (Fintype.card α - 1) + Fintype.card α * 4 =
        Fintype.card α * (Fintype.card α + 3) := by
      have : Fintype.card α - 1 + 4 = Fintype.card α + 3 := by omega
      rw [← mul_add, this]
    rw [hsub, mul_comm]

/-! #### Pairwise decomposition for Teia's single-phase lower bound -/

private def ordBit (l : List α) (x y : α) : Bool :=
  decide (l.idxOf x < l.idxOf y)

private def invBit (l l' : List α) (x y : α) : ℕ :=
  if ordBit l x y = ordBit l' x y then 0 else 1

private def pairStepCost (x y : α) (s : List α) (r : α) (s' : List α) : ℕ :=
  invBit s s' x y +
    (if r = x ∧ s'.idxOf y < s'.idxOf x then 1 else 0) +
    (if r = y ∧ s'.idxOf x < s'.idxOf y then 1 else 0)

private def pairCostFrom (A : DetStrategy (problem α)) (x y : α) : A.Mem → List α → ℕ
  | _, [] => 0
  | m, r :: rs =>
      pairStepCost x y (A.project m) r (A.project (A.step m r)) +
        pairCostFrom A x y (A.step m r) rs

private def orderedPairs (L : List α) : Finset (α × α) :=
  univ.filter fun p => L.idxOf p.1 < L.idxOf p.2

private theorem pairCostFrom_append (A : DetStrategy (problem α)) (x y : α) (m : A.Mem)
    (rs₁ rs₂ : List α) :
    pairCostFrom A x y m (rs₁ ++ rs₂) =
      pairCostFrom A x y m rs₁ + pairCostFrom A x y (A.runMem m rs₁) rs₂ := by
  induction rs₁ generalizing m with
  | nil => simp only [List.nil_append, pairCostFrom, zero_add]; rfl
  | cons r rs ih =>
    change pairStepCost x y (A.project m) r (A.project (A.step m r)) +
        pairCostFrom A x y (A.step m r) (rs ++ rs₂) =
      pairStepCost x y (A.project m) r (A.project (A.step m r)) +
        pairCostFrom A x y (A.step m r) rs +
        pairCostFrom A x y (A.runMem (A.step m r) rs) rs₂
    rw [ih (A.step m r), add_assoc]

private theorem invBit_le_pairCostFrom (A : DetStrategy (problem α)) (x y : α)
    (m : A.Mem) (rs : List α) :
    invBit (A.project m) (A.project (A.runMem m rs)) x y ≤ pairCostFrom A x y m rs := by
  induction rs generalizing m with
  | nil =>
    change invBit (A.project m) (A.project m) x y ≤ 0
    simp only [invBit, ↓reduceIte, le_refl]
  | cons r rs ih =>
    change invBit (A.project m) (A.project (A.runMem (A.step m r) rs)) x y ≤
      pairStepCost x y (A.project m) r (A.project (A.step m r)) +
        pairCostFrom A x y (A.step m r) rs
    have htri : invBit (A.project m) (A.project (A.runMem (A.step m r) rs)) x y ≤
        invBit (A.project m) (A.project (A.step m r)) x y +
          invBit (A.project (A.step m r)) (A.project (A.runMem (A.step m r) rs)) x y := by
      simp only [invBit]
      cases ordBit (A.project m) x y <;> cases ordBit (A.project (A.step m r)) x y <;>
        cases ordBit (A.project (A.runMem (A.step m r) rs)) x y <;> decide
    have hih := ih (A.step m r)
    have hps : invBit (A.project m) (A.project (A.step m r)) x y ≤
        pairStepCost x y (A.project m) r (A.project (A.step m r)) := by
      simp only [pairStepCost]; omega
    omega

omit [Fintype α] in
private theorem invBit_eq_of_arrangements {l l' : List α} (hl : IsArrangement l)
    (hl' : IsArrangement l') {x y : α} (hxy : x ≠ y) :
    invBit l l' x y =
      if (l.idxOf x < l.idxOf y ∧ l'.idxOf y < l'.idxOf x) ∨
         (l.idxOf y < l.idxOf x ∧ l'.idxOf x < l'.idxOf y) then 1 else 0 := by
  have h1 : l.idxOf x ≠ l.idxOf y := fun h => hxy (hl.idxOf_inj.mp h)
  have h2 : l'.idxOf x ≠ l'.idxOf y := fun h => hxy (hl'.idxOf_inj.mp h)
  simp only [invBit, ordBit]
  by_cases hlt1 : l.idxOf x < l.idxOf y <;> by_cases hlt2 : l'.idxOf x < l'.idxOf y
  · have h3 : ¬ l'.idxOf y < l'.idxOf x := by omega
    have h4 : ¬ l.idxOf y < l.idxOf x := by omega
    simp only [hlt1, hlt2, h3, h4, decide_true, ↓reduceIte, and_false, false_and, or_self]
  · have h3 : l'.idxOf y < l'.idxOf x := by omega
    simp only [hlt1, hlt2, h3, decide_true, decide_false, Bool.true_eq_false, ↓reduceIte,
      and_self, true_or]
  · have h3 : l.idxOf y < l.idxOf x := by omega
    simp only [hlt1, hlt2, h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
      and_self, or_true]
  · have h3 : ¬ l'.idxOf x < l'.idxOf y := hlt2
    simp only [hlt1, h3, decide_false, ↓reduceIte, false_and, and_false, or_self]

private theorem sum_invBit_orderedPairs {L l l' : List α} (hL : IsArrangement L)
    (hl : IsArrangement l) (hl' : IsArrangement l') :
    ∑ p ∈ orderedPairs L, invBit l l' p.1 p.2 = inversions l l' := by
  have hpart : inversionSet l l' =
      (orderedPairs L).filter
          (fun p => l.idxOf p.1 < l.idxOf p.2 ∧ l'.idxOf p.2 < l'.idxOf p.1) ∪
        ((orderedPairs L).filter
          (fun p => l.idxOf p.2 < l.idxOf p.1 ∧ l'.idxOf p.1 < l'.idxOf p.2)).map
          (Equiv.prodComm α α).toEmbedding := by
    ext ⟨x, y⟩
    simp only [mem_inversionSet, Finset.mem_union, Finset.mem_filter, orderedPairs,
      Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.prodComm_apply]
    constructor
    · intro ⟨h1, h2⟩
      have hxy : x ≠ y := fun h => by subst h; exact lt_irrefl _ h1
      have hLne : L.idxOf x ≠ L.idxOf y := fun h => hxy (hL.idxOf_inj.mp h)
      rcases lt_or_gt_of_ne hLne with hLlt | hLgt
      · exact Or.inl ⟨hLlt, h1, h2⟩
      · exact Or.inr ⟨(y, x), ⟨hLgt, h1, h2⟩, rfl⟩
    · rintro (⟨_, h1, h2⟩ | ⟨⟨a, b⟩, ⟨_, h1, h2⟩, hEq⟩)
      · exact ⟨h1, h2⟩
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact ⟨h1, h2⟩
  have hdisj : Disjoint
      ((orderedPairs L).filter
        fun p => l.idxOf p.1 < l.idxOf p.2 ∧ l'.idxOf p.2 < l'.idxOf p.1)
      (((orderedPairs L).filter
        fun p => l.idxOf p.2 < l.idxOf p.1 ∧ l'.idxOf p.1 < l'.idxOf p.2).map
        (Equiv.prodComm α α).toEmbedding) := by
    refine Finset.disjoint_left.2 fun ⟨x, y⟩ h1 h2 => ?_
    simp only [Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, Equiv.prodComm_apply] at h1 h2
    obtain ⟨⟨a, b⟩, ⟨hLba, _, _⟩, hEq⟩ := h2
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    omega
  rw [inversions, hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map,
    Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hxy : p.1 ≠ p.2 := by
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    intro h; rw [h] at hp; exact lt_irrefl _ hp
  rw [invBit_eq_of_arrangements hl hl' hxy]
  by_cases h1 : l.idxOf p.1 < l.idxOf p.2 ∧ l'.idxOf p.2 < l'.idxOf p.1
  · have h2 : ¬ (l.idxOf p.2 < l.idxOf p.1 ∧ l'.idxOf p.1 < l'.idxOf p.2) := by omega
    rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2, add_zero]
  · by_cases h2 : l.idxOf p.2 < l.idxOf p.1 ∧ l'.idxOf p.1 < l'.idxOf p.2
    · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
    · rw [ite_eq_right (not_or.mpr ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2, add_zero]

private theorem stepCost_eq_one_add_sum_pairStepCost {L s s' : List α} (hL : IsArrangement L)
    (hs : IsArrangement s) (hs' : IsArrangement s') (r : α) :
    stepCost s r s' = 1 + ∑ p ∈ orderedPairs L, pairStepCost p.1 p.2 s r s' := by
  have hpos : s'.idxOf r =
      ∑ p ∈ orderedPairs L,
        ((if r = p.1 ∧ s'.idxOf p.2 < s'.idxOf p.1 then 1 else 0) +
         (if r = p.2 ∧ s'.idxOf p.1 < s'.idxOf p.2 then 1 else 0)) := by
    rw [← card_filter_idxOf_lt hs' r, Finset.sum_add_distrib, ← Finset.card_filter,
      ← Finset.card_filter]
    have hsplit : (univ.filter fun z => s'.idxOf z < s'.idxOf r) =
        ((orderedPairs L).filter
          fun p => r = p.1 ∧ s'.idxOf p.2 < s'.idxOf p.1).image Prod.snd ∪
        ((orderedPairs L).filter
          fun p => r = p.2 ∧ s'.idxOf p.1 < s'.idxOf p.2).image Prod.fst := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
        orderedPairs, Prod.exists]
      constructor
      · intro hz
        have hzr : z ≠ r := fun h => lt_irrefl _ (h ▸ hz)
        have hLne : L.idxOf z ≠ L.idxOf r := fun h => hzr (hL.idxOf_inj.mp h)
        rcases lt_or_gt_of_ne hLne with h1 | h1
        · exact Or.inr ⟨z, r, ⟨h1, rfl, hz⟩, rfl⟩
        · exact Or.inl ⟨r, z, ⟨h1, rfl, hz⟩, rfl⟩
      · rintro (⟨a, b, ⟨_, rfl, hz⟩, rfl⟩ | ⟨a, b, ⟨_, rfl, hz⟩, rfl⟩) <;> exact hz
    have hdisj : Disjoint
        (((orderedPairs L).filter
          fun p => r = p.1 ∧ s'.idxOf p.2 < s'.idxOf p.1).image Prod.snd)
        (((orderedPairs L).filter
          fun p => r = p.2 ∧ s'.idxOf p.1 < s'.idxOf p.2).image Prod.fst) := by
      refine Finset.disjoint_left.2 fun z h1 h2 => ?_
      simp only [Finset.mem_image, Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and,
        Prod.exists] at h1 h2
      obtain ⟨_, _, ⟨hL1, rfl, _⟩, rfl⟩ := h1
      obtain ⟨_, _, ⟨hL2, rfl, _⟩, rfl⟩ := h2
      omega
    have hinj1 : Set.InjOn Prod.snd
        (((orderedPairs L).filter
          fun p => r = p.1 ∧ s'.idxOf p.2 < s'.idxOf p.1) : Set (α × α)) := by
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq
      simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
      exact Prod.ext (h1.2.1.symm.trans h2.2.1) hEq
    have hinj2 : Set.InjOn Prod.fst
        (((orderedPairs L).filter
          fun p => r = p.2 ∧ s'.idxOf p.1 < s'.idxOf p.2) : Set (α × α)) := by
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq
      simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
      exact Prod.ext hEq (h1.2.1.symm.trans h2.2.1)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
      Finset.card_image_of_injOn hinj2]
  sum_ring [pairStepCost, stepCost, hpos, sum_invBit_orderedPairs hL hs hs']

private theorem costFrom_eq_length_add_sum_pairCostFrom {L : List α} (hL : IsArrangement L)
    (A : DetStrategy (problem α)) {m : A.Mem} (hm : A.ValidMem m) (reqs : List α) :
    A.costFrom m reqs = reqs.length + ∑ p ∈ orderedPairs L, pairCostFrom A p.1 p.2 m reqs := by
  induction reqs generalizing m with
  | nil =>
    change 0 = 0 + ∑ p ∈ orderedPairs L, 0
    simp only [Finset.sum_const_zero, add_zero]
  | cons r rs ih =>
    obtain ⟨hm', hs, hs'⟩ := A.valid_step r hm
    change stepCost (A.project m) r (A.project (A.step m r)) + A.costFrom (A.step m r) rs =
      (rs.length + 1) + ∑ p ∈ orderedPairs L,
        (pairStepCost p.1 p.2 (A.project m) r (A.project (A.step m r)) +
          pairCostFrom A p.1 p.2 (A.step m r) rs)
    sum_ring [ih hm', stepCost_eq_one_add_sum_pairStepCost hL hs hs' r]

omit [Fintype α] in
private theorem ordBit_foldl_teia (u : α → Bool) {x y : α} :
    ∀ (xs : List α) {cur : List α}, IsArrangement cur →
      (x ∉ xs → y ∉ xs →
        ordBit (xs.foldl (fun c a => if u a then moveToFront a c else c) cur) x y =
          ordBit cur x y) := by
  intro xs
  induction xs with
  | nil => intro cur _ _ _; rfl
  | cons a xs ih =>
    intro cur hcur hx hy
    have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self)
    have hya : y ≠ a := fun h => hy (h ▸ List.mem_cons_self)
    have hx' : x ∉ xs := fun h => hx (List.mem_cons_of_mem a h)
    have hy' : y ∉ xs := fun h => hy (List.mem_cons_of_mem a h)
    simp only [List.foldl_cons]
    cases hua : u a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hcur hx' hy'
    · simp only [↓reduceIte]
      rw [ih (isArrangement_moveToFront hcur a) hx' hy']
      simp only [ordBit, idxOf_moveToFront_lt_iff hxa hya cur]

omit [Fintype α] in
private theorem split_ordered_pair {L : List α} (hL : IsArrangement L) {x y : α}
    (hxy : L.idxOf x < L.idxOf y) :
    ∃ L₁ L₂ L₃ : List α, L = L₁ ++ x :: (L₂ ++ y :: L₃) ∧
      x ∉ L₁ ∧ x ∉ L₂ ∧ x ∉ L₃ ∧ y ∉ L₁ ∧ y ∉ L₂ ∧ y ∉ L₃ := by
  have hne : x ≠ y := fun h => lt_irrefl _ (h ▸ hxy)
  obtain ⟨L₁, L₂₃, hL1⟩ := List.append_of_mem (hL.2 x)
  have hnd1 : (L₁ ++ x :: L₂₃).Nodup := hL1 ▸ hL.1
  have hx1 : x ∉ L₁ := fun h => (List.nodup_append.mp hnd1).2.2 x h x List.mem_cons_self rfl
  have hy_mem : y ∈ L₂₃ := by
    rcases List.mem_append.mp (hL1 ▸ hL.2 y) with hy1 | hy23
    · exfalso
      have hiy : (L₁ ++ x :: L₂₃).idxOf y < L₁.length := by
        rw [List.idxOf_append_of_mem hy1]; exact List.idxOf_lt_length_of_mem hy1
      have hix : (L₁ ++ x :: L₂₃).idxOf x = L₁.length := by
        rw [List.idxOf_append_of_notMem hx1, List.idxOf_cons_self, add_zero]
      rw [hL1] at hxy; omega
    · rcases List.mem_cons.mp hy23 with rfl | hy'
      · exact absurd rfl hne
      · exact hy'
  obtain ⟨L₂, L₃, hL2⟩ := List.append_of_mem hy_mem
  have hL_eq : L = L₁ ++ x :: (L₂ ++ y :: L₃) := by rw [hL1, hL2]
  have hnd : (L₁ ++ x :: (L₂ ++ y :: L₃)).Nodup := hL_eq ▸ hL.1
  have hx23 : x ∉ L₂ ++ y :: L₃ := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have hnd23 : (L₂ ++ y :: L₃).Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
  refine ⟨L₁, L₂, L₃, hL_eq, hx1, fun h => hx23 (List.mem_append_left _ h),
    fun h => hx23 (List.mem_append_right _ (List.mem_cons_of_mem y h)),
    fun h => (List.nodup_append.mp hnd).2.2 y h y
      (List.mem_cons_of_mem x (List.mem_append_right _ List.mem_cons_self)) rfl,
    fun h => (List.nodup_append.mp hnd23).2.2 y h y List.mem_cons_self rfl,
    (List.nodup_cons.mp (List.nodup_append.mp hnd23).2.1).1⟩

omit [Fintype α] in
private theorem ordBit_teiaPhaseEnd {L : List α} (hL : IsArrangement L) (u : α → Bool)
    {x y : α} (hxy : L.idxOf x < L.idxOf y) :
    ordBit (teiaPhaseEnd L u) x y = !u y := by
  have hne : x ≠ y := fun h => lt_irrefl _ (h ▸ hxy)
  obtain ⟨L₁, L₂, L₃, hL_eq, hx1, hx2, hx3, hy1, hy2, hy3⟩ := split_ordered_pair hL hxy
  set cx := L₁.foldl (fun c a => if u a then moveToFront a c else c) L
  set cx' := if u x then moveToFront x cx else cx
  set cy := L₂.foldl (fun c a => if u a then moveToFront a c else c) cx'
  set cy' := if u y then moveToFront y cy else cy
  have hfold : teiaPhaseEnd L u =
      L₃.foldl (fun c a => if u a then moveToFront a c else c) cy' := by
    have hstep : teiaPhaseEnd L u =
        (L₁ ++ x :: (L₂ ++ y :: L₃)).foldl (fun c a => if u a then moveToFront a c else c) L := by
      unfold teiaPhaseEnd; conv_lhs => arg 3; rw [hL_eq]
    rw [hstep, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
  have hcx : IsArrangement cx := isArrangement_teiaPhaseEnd_aux u hL L₁
  have hcx' : IsArrangement cx' := by
    dsimp only [cx']; split_ifs
    · exact isArrangement_moveToFront hcx x
    · exact hcx
  have hcy : IsArrangement cy := isArrangement_teiaPhaseEnd_aux u hcx' L₂
  have hcy' : IsArrangement cy' := by
    dsimp only [cy']; split_ifs
    · exact isArrangement_moveToFront hcy y
    · exact hcy
  rw [hfold, ordBit_foldl_teia u L₃ hcy' hx3 hy3]
  dsimp only [cy']
  cases huy : u y
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [ordBit_foldl_teia u L₂ hcx' hx2 hy2]
    dsimp only [cx']
    cases hux : u x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ordBit_foldl_teia u L₁ hL hx1 hy1]
      simp only [ordBit, hxy, decide_true]
    · simp only [↓reduceIte, ordBit, idxOf_moveToFront_self, idxOf_moveToFront_of_ne hne.symm,
        Nat.succ_pos, decide_true]
  · simp only [↓reduceIte, Bool.not_true, ordBit, idxOf_moveToFront_self,
      idxOf_moveToFront_of_ne hne, Nat.not_lt_zero, decide_false]

private theorem pair_y_arith {b0 b1 b2 b3 b4 b5 : Bool} {c1 c3 : ℕ}
    (h1 : (if b1 = b4 then 0 else 1) ≤ c1) (h3 : (if b3 = b5 then 0 else 1) ≤ c3) :
    (if b0 then 3 else 1) ≤
      ((if b0 = b1 then 0 else 1) + (if b1 then 1 else 0) + c1) + (if b4 then 0 else 1) +
      ((if b0 = b1 then 0 else 1) + (if b1 then 1 else 0) +
        (((if b1 = b2 then 0 else 1) + (if b2 then 1 else 0)) +
          (((if b2 = b3 then 0 else 1) + (if b3 then 1 else 0)) + c3))) +
      (if b5 then 1 else 0) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at h1 h3 ⊢ <;> omega

private theorem pairCost_y_sum (A : DetStrategy (problem α)) {x y : α} (hxy : x ≠ y)
    (m : A.Mem) (suf : List α) :
    (if ordBit (A.project m) x y then 3 else 1) ≤
      pairCostFrom A x y m (y :: suf) +
        (if ordBit (A.project (A.runMem m (y :: suf))) x y then 0 else 1) +
      pairCostFrom A x y m (y :: y :: y :: suf) +
        (if ordBit (A.project (A.runMem m (y :: y :: y :: suf))) x y then 1 else 0) := by
  have h1 := invBit_le_pairCostFrom A x y (A.step m y) suf
  have h3 := invBit_le_pairCostFrom A x y (A.step (A.step (A.step m y) y) y) suf
  have hstep (m₀ : A.Mem) : pairStepCost x y (A.project m₀) y (A.project (A.step m₀ y)) =
      invBit (A.project m₀) (A.project (A.step m₀ y)) x y +
        (if ordBit (A.project (A.step m₀ y)) x y then 1 else 0) := by
    simp only [pairStepCost, hxy.symm, false_and, ↓reduceIte, add_zero, true_and, ordBit,
      decide_eq_true_iff]
  change (if ordBit (A.project m) x y then 3 else 1) ≤
    (pairStepCost x y (A.project m) y (A.project (A.step m y)) +
      pairCostFrom A x y (A.step m y) suf) +
      (if ordBit (A.project (A.runMem (A.step m y) suf)) x y then 0 else 1) +
    (pairStepCost x y (A.project m) y (A.project (A.step m y)) +
      (pairStepCost x y (A.project (A.step m y)) y (A.project (A.step (A.step m y) y)) +
        (pairStepCost x y (A.project (A.step (A.step m y) y)) y
            (A.project (A.step (A.step (A.step m y) y) y)) +
          pairCostFrom A x y (A.step (A.step (A.step m y) y) y) suf))) +
      (if ordBit (A.project (A.runMem (A.step (A.step (A.step m y) y) y) suf)) x y then 1 else 0)
  rw [hstep m, hstep (A.step m y), hstep (A.step (A.step m y) y)]
  exact pair_y_arith h1 h3

private theorem pairCost_xy_sum (A : DetStrategy (problem α)) {x y : α} (hxy : x ≠ y)
    {m : A.Mem} (hm : A.ValidMem m) (mid suf : List α) :
    (if ordBit (A.project m) x y then 6 else 10) ≤
      (pairCostFrom A x y m ((x :: mid) ++ (y :: suf)) +
        (if ordBit (A.project (A.runMem m ((x :: mid) ++ (y :: suf)))) x y then 0 else 1)) +
      (pairCostFrom A x y m ((x :: mid) ++ (y :: y :: y :: suf)) +
        (if ordBit (A.project (A.runMem m ((x :: mid) ++ (y :: y :: y :: suf)))) x y
          then 1 else 0)) +
      (pairCostFrom A x y m ((x :: x :: x :: mid) ++ (y :: suf)) +
        (if ordBit (A.project (A.runMem m ((x :: x :: x :: mid) ++ (y :: suf)))) x y
          then 0 else 1)) +
      (pairCostFrom A x y m ((x :: x :: x :: mid) ++ (y :: y :: y :: suf)) +
        (if ordBit (A.project (A.runMem m ((x :: x :: x :: mid) ++ (y :: y :: y :: suf)))) x y
          then 1 else 0)) := by
  simp_rw [pairCostFrom_append, DetStrategy.runMem_append (P := problem α)]
  have hm₁ : A.ValidMem (A.step m x) := (A.valid_step x hm).1
  have hm₂ : A.ValidMem (A.step (A.step m x) x) := (A.valid_step x hm₁).1
  have hm₃ : A.ValidMem (A.step (A.step (A.step m x) x) x) := (A.valid_step x hm₂).1
  have hy0 := pairCost_y_sum A hxy (A.runMem (A.step m x) mid) suf
  have hy1 := pairCost_y_sum A hxy (A.runMem (A.step (A.step (A.step m x) x) x) mid) suf
  have hmid0 := invBit_le_pairCostFrom A x y (A.step m x) mid
  have hmid1 := invBit_le_pairCostFrom A x y (A.step (A.step (A.step m x) x) x) mid
  have hneg_lt (l : List α) (hl : IsArrangement l) :
      (l.idxOf y < l.idxOf x) ↔ ordBit l x y = false := by
    have hne : l.idxOf x ≠ l.idxOf y := fun h => hxy (hl.idxOf_inj.mp h)
    simp only [ordBit, decide_eq_false_iff_not]; omega
  have hstep (m₀ : A.Mem) (hm₀ : A.ValidMem m₀) :
      pairStepCost x y (A.project m₀) x (A.project (A.step m₀ x)) =
        invBit (A.project m₀) (A.project (A.step m₀ x)) x y +
          (if ordBit (A.project (A.step m₀ x)) x y then 0 else 1) := by
    have h1 := hneg_lt (A.project (A.step m₀ x)) (A.valid_step x hm₀).2.2
    simp only [pairStepCost, hxy, false_and, ↓reduceIte, add_zero, true_and, h1]
    cases ordBit (A.project (A.step m₀ x)) x y <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  have hrun_x (m₀ : A.Mem) (rs : List α) :
      A.runMem m₀ (x :: rs) = A.runMem (A.step m₀ x) rs := rfl
  have hpc_x (m₀ : A.Mem) (rs : List α) :
      pairCostFrom A x y m₀ (x :: rs) =
        pairStepCost x y (A.project m₀) x (A.project (A.step m₀ x)) +
          pairCostFrom A x y (A.step m₀ x) rs := rfl
  simp_rw [hrun_x, hpc_x, hstep m hm, hstep (A.step m x) hm₁,
    hstep (A.step (A.step m x) x) hm₂]
  simp only [invBit] at hmid0 hmid1 ⊢
  revert hy0 hy1 hmid0 hmid1
  cases ordBit (A.project m) x y <;> cases ordBit (A.project (A.step m x)) x y <;>
    cases ordBit (A.project (A.step (A.step m x) x)) x y <;>
    cases ordBit (A.project (A.step (A.step (A.step m x) x) x)) x y <;>
    cases ordBit (A.project (A.runMem (A.step m x) mid)) x y <;>
    cases ordBit (A.project (A.runMem (A.step (A.step (A.step m x) x) x) mid)) x y <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;> omega

omit [Fintype α] [DecidableEq α] in
private theorem teiaPhaseReqs_congr {xs : List α} {u₁ u₂ : α → Bool}
    (h : ∀ a ∈ xs, u₁ a = u₂ a) : teiaPhaseReqs xs u₁ = teiaPhaseReqs xs u₂ := by
  simp only [teiaPhaseReqs]
  exact List.flatMap_congr fun a ha => by rw [h a ha]

omit [Fintype α] in
private theorem teiaPhaseReqs_update_pair {L L₁ L₂ L₃ : List α} {x y : α} (hne : x ≠ y)
    (hL_eq : L = L₁ ++ x :: (L₂ ++ y :: L₃))
    (hx1 : x ∉ L₁) (hx2 : x ∉ L₂) (hx3 : x ∉ L₃)
    (hy1 : y ∉ L₁) (hy2 : y ∉ L₂) (hy3 : y ∉ L₃)
    (u : α → Bool) (bx by_ : Bool) :
    teiaPhaseReqs L (Function.update (Function.update u x bx) y by_) =
      teiaPhaseReqs L₁ u ++ (((if bx then [x, x, x] else [x]) ++ teiaPhaseReqs L₂ u) ++
        ((if by_ then [y, y, y] else [y]) ++ teiaPhaseReqs L₃ u)) := by
  have hu1 : teiaPhaseReqs L₁ (Function.update (Function.update u x bx) y by_) =
      teiaPhaseReqs L₁ u :=
    teiaPhaseReqs_congr fun a ha => by
      rw [Function.update_of_ne (fun h : a = y => hy1 (h ▸ ha)),
        Function.update_of_ne (fun h : a = x => hx1 (h ▸ ha))]
  have hu2 : teiaPhaseReqs L₂ (Function.update (Function.update u x bx) y by_) =
      teiaPhaseReqs L₂ u :=
    teiaPhaseReqs_congr fun a ha => by
      rw [Function.update_of_ne (fun h : a = y => hy2 (h ▸ ha)),
        Function.update_of_ne (fun h : a = x => hx2 (h ▸ ha))]
  have hu3 : teiaPhaseReqs L₃ (Function.update (Function.update u x bx) y by_) =
      teiaPhaseReqs L₃ u :=
    teiaPhaseReqs_congr fun a ha => by
      rw [Function.update_of_ne (fun h : a = y => hy3 (h ▸ ha)),
        Function.update_of_ne (fun h : a = x => hx3 (h ▸ ha))]
  have hux : Function.update (Function.update u x bx) y by_ x = bx := by
    rw [Function.update_of_ne hne, Function.update_self]
  have huy : Function.update (Function.update u x bx) y by_ y = by_ := Function.update_self ..
  conv_lhs => rw [hL_eq]
  simp only [teiaPhaseReqs, List.flatMap_append, List.flatMap_cons, hux, huy]
  change teiaPhaseReqs L₁ _ ++ ((if bx then [x, x, x] else [x]) ++
    (teiaPhaseReqs L₂ _ ++ ((if by_ then [y, y, y] else [y]) ++ teiaPhaseReqs L₃ _))) = _
  rw [hu1, hu2, hu3]
  simp only [teiaPhaseReqs, List.append_assoc]

private theorem pair_four_sum_bound (A : DetStrategy (problem α)) {m : A.Mem} (hm : A.ValidMem m)
    {L : List α} (hL : IsArrangement L) {x y : α} (hxy : L.idxOf x < L.idxOf y) :
    2 ^ Fintype.card α * (4 * invBit (A.project m) L x y + 6) ≤
      4 * ∑ u : α → Bool,
        (pairCostFrom A x y m (teiaPhaseReqs L u) +
          invBit (A.project (A.runMem m (teiaPhaseReqs L u))) (teiaPhaseEnd L u) x y) := by
  have hne : x ≠ y := fun h => lt_irrefl _ (h ▸ hxy)
  obtain ⟨L₁, L₂, L₃, hL_eq, hx1, hx2, hx3, hy1, hy2, hy3⟩ := split_ordered_pair hL hxy
  rw [four_mul_sum_update_pair x y]
  have hterm (u : α → Bool) :
      4 * invBit (A.project m) L x y + 6 ≤
        ∑ p : Bool × Bool,
          (pairCostFrom A x y m
              (teiaPhaseReqs L (Function.update (Function.update u x p.1) y p.2)) +
            invBit (A.project (A.runMem m
              (teiaPhaseReqs L (Function.update (Function.update u x p.1) y p.2))))
              (teiaPhaseEnd L (Function.update (Function.update u x p.1) y p.2)) x y) := by
    let pre := teiaPhaseReqs L₁ u
    let mid := teiaPhaseReqs L₂ u
    let suf := teiaPhaseReqs L₃ u
    have hreqs (bx by_ : Bool) :=
      teiaPhaseReqs_update_pair hne hL_eq hx1 hx2 hx3 hy1 hy2 hy3 u bx by_
    have hend (bx by_ : Bool) (l' : List α) :
        invBit l' (teiaPhaseEnd L (Function.update (Function.update u x bx) y by_)) x y =
          if ordBit l' x y then (if by_ then 1 else 0) else (if by_ then 0 else 1) := by
      simp only [invBit, ordBit_teiaPhaseEnd hL _ hxy, Function.update_self]
      cases ordBit l' x y <;> cases by_ <;> rfl
    set mx := A.runMem m pre
    have hmx : A.ValidMem mx := A.validMem_runMem hm pre
    have hpre_inv : invBit (A.project m) (A.project mx) x y ≤ pairCostFrom A x y m pre :=
      invBit_le_pairCostFrom A x y m pre
    have hxy_sum := pairCost_xy_sum A hne hmx mid suf
    have hinv_m : invBit (A.project m) L x y = if ordBit (A.project m) x y then 0 else 1 := by
      simp only [invBit, ordBit, hxy, decide_true]
      rfl
    have htri : (if ordBit (A.project m) x y then 0 else 1) ≤
        invBit (A.project m) (A.project mx) x y +
          (if ordBit (A.project mx) x y then 0 else 1) := by
      simp only [invBit]
      cases ordBit (A.project m) x y <;> cases ordBit (A.project mx) x y <;> decide
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, hend, hreqs,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, hinv_m]
    simp_rw [pairCostFrom_append A x y m (teiaPhaseReqs L₁ u),
      DetStrategy.runMem_append (P := problem α) A m (teiaPhaseReqs L₁ u)]
    dsimp only [mx, pre, mid, suf] at hxy_sum htri hpre_inv ⊢
    simp only [List.cons_append] at hxy_sum
    revert hxy_sum htri
    cases ordBit (A.project (A.runMem m (teiaPhaseReqs L₁ u))) x y <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  calc 2 ^ Fintype.card α * (4 * invBit (A.project m) L x y + 6)
      = ∑ _ : α → Bool, (4 * invBit (A.project m) L x y + 6) := by
          rw [Finset.sum_const, Finset.card_univ, card_bool_fun, smul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun u _ => by
        simpa only [Fintype.sum_prod_type, Fintype.sum_bool, add_assoc] using
          (hterm u).trans_eq (by simp only [Fintype.sum_prod_type, Fintype.sum_bool]; ring)

private theorem card_orderedPairs {L : List α} (hL : IsArrangement L) :
    2 * (orderedPairs L).card = Fintype.card α * (Fintype.card α - 1) := by
  have hdisj :
      Disjoint (orderedPairs L) ((orderedPairs L).map (Equiv.prodComm α α).toEmbedding) := by
    refine Finset.disjoint_left.2 fun ⟨x, y⟩ h1 h2 => ?_
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, Equiv.prodComm_apply] at h1 h2
    obtain ⟨⟨a, b⟩, hba, hEq⟩ := h2
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    omega
  have hunion : orderedPairs L ∪ (orderedPairs L).map (Equiv.prodComm α α).toEmbedding =
      (univ : Finset α).offDiag := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Equiv.coe_toEmbedding, Equiv.prodComm_apply,
      Finset.mem_offDiag]
    constructor
    · rintro (h | ⟨⟨a, b⟩, h, hEq⟩)
      · intro heq; rw [heq] at h; exact lt_irrefl _ h
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        intro heq; rw [heq] at h; exact lt_irrefl _ h
    · intro hne
      have hLne : L.idxOf x ≠ L.idxOf y := fun h => hne (hL.idxOf_inj.mp h)
      rcases lt_or_gt_of_ne hLne with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨(y, x), h1, rfl⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.offDiag_card, Finset.card_univ,
    ← Nat.mul_sub_one, ← two_mul] at hcard
  exact hcard

private theorem sum_length_teiaPhaseReqs {L : List α} (hL : IsArrangement L) :
    ∑ u : α → Bool, (teiaPhaseReqs L u).length = 2 * Fintype.card α * 2 ^ Fintype.card α := by
  have hlen : ∀ u : α → Bool, (teiaPhaseReqs L u).length = ∑ a : α, if u a then 3 else 1 := by
    intro u
    have hflat : (teiaPhaseReqs L u).length = (L.map fun a => if u a then 3 else 1).sum := by
      simp only [teiaPhaseReqs, List.length_flatMap]
      congr 1; refine List.map_congr_left fun a _ => ?_
      cases u a <;> rfl
    rw [hflat, ← List.sum_toFinset _ hL.1]
    congr 1; ext a; simp only [List.mem_toFinset, Finset.mem_univ, hL.2 a]
  simp_rw [hlen]
  rw [Finset.sum_comm]
  have hterm : ∀ a : α, ∑ u : α → Bool, (if u a then 3 else 1) = 2 * 2 ^ Fintype.card α :=
    fun a => by
      have h := two_mul_sum_single_bool a (fun c => if c then 3 else 1)
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      omega
  rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- **Teia (1993) unit-exact single-phase online amortized lower bound**. -/
theorem teiaPhase_amortized_lower_bound (A : DetStrategy (problem α)) {m : A.Mem}
    (hm : A.ValidMem m) {L : List α} (hL : IsArrangement L) :
    2 ^ Fintype.card α * (4 * inversions (A.project m) L +
        Fintype.card α * (3 * Fintype.card α + 5)) ≤
      4 * ∑ u : α → Bool,
        (A.costFrom m (teiaPhaseReqs L u) +
          inversions (A.project (A.runMem m (teiaPhaseReqs L u))) (teiaPhaseEnd L u)) := by
  rcases isEmpty_or_nonempty α with hempty | hne
  · have hc0 : Fintype.card α = 0 := Fintype.card_eq_zero
    have hinv0 : inversions (A.project m) L = 0 := by
      have h2 := two_mul_inversions_le (A.project m) L
      rw [hc0, zero_mul] at h2; omega
    rw [hc0, hinv0]; simp only [mul_zero, add_zero, zero_mul, Nat.zero_le]
  have hm_arr : IsArrangement (A.project m) := isArrangement_project_of_validMem A hm
  have hdecomp : ∀ u : α → Bool,
      A.costFrom m (teiaPhaseReqs L u) +
          inversions (A.project (A.runMem m (teiaPhaseReqs L u))) (teiaPhaseEnd L u) =
        (teiaPhaseReqs L u).length +
          ∑ p ∈ orderedPairs L,
            (pairCostFrom A p.1 p.2 m (teiaPhaseReqs L u) +
              invBit (A.project (A.runMem m (teiaPhaseReqs L u))) (teiaPhaseEnd L u) p.1 p.2) := by
    intro u
    have hend : IsArrangement (teiaPhaseEnd L u) := isArrangement_teiaPhaseEnd_aux u hL L
    rw [costFrom_eq_length_add_sum_pairCostFrom hL A hm,
      ← sum_invBit_orderedPairs hL
        (isArrangement_project_of_validMem A (A.validMem_runMem hm (teiaPhaseReqs L u))) hend,
      add_assoc, ← Finset.sum_add_distrib]
  simp_rw [hdecomp]
  rw [Finset.sum_add_distrib, Finset.sum_comm, sum_length_teiaPhaseReqs hL]
  conv_rhs => rw [mul_add, Finset.mul_sum]
  have hpairs :
      ∑ p ∈ orderedPairs L, 2 ^ Fintype.card α * (4 * invBit (A.project m) L p.1 p.2 + 6) ≤
        ∑ p ∈ orderedPairs L,
          4 * ∑ u : α → Bool,
            (pairCostFrom A p.1 p.2 m (teiaPhaseReqs L u) +
              invBit (A.project (A.runMem m (teiaPhaseReqs L u))) (teiaPhaseEnd L u) p.1 p.2) :=
    Finset.sum_le_sum fun p hp =>
      pair_four_sum_bound A hm hL (Finset.mem_filter.mp hp).2
  have hlhs_pairs :
      ∑ p ∈ orderedPairs L, 2 ^ Fintype.card α * (4 * invBit (A.project m) L p.1 p.2 + 6) =
        2 ^ Fintype.card α *
          (4 * inversions (A.project m) L + 3 * (Fintype.card α * (Fintype.card α - 1))) := by
    rw [← card_orderedPairs hL, ← sum_invBit_orderedPairs hL hm_arr hL]
    sum_ring [mul_add]
  rw [hlhs_pairs] at hpairs
  have hcomb :
      2 ^ Fintype.card α *
          (4 * inversions (A.project m) L + 3 * (Fintype.card α * (Fintype.card α - 1)) +
            8 * Fintype.card α) ≤
        4 * (2 * Fintype.card α * 2 ^ Fintype.card α) +
          ∑ p ∈ orderedPairs L,
            4 * ∑ u : α → Bool,
              (pairCostFrom A p.1 p.2 m (teiaPhaseReqs L u) +
                invBit (A.project (A.runMem m (teiaPhaseReqs L u)))
                  (teiaPhaseEnd L u) p.1 p.2) := by
    linarith
  refine le_trans ?_ hcomb
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · simp [h0]
  · have harith : 3 * (Fintype.card α * (Fintype.card α - 1)) + 8 * Fintype.card α =
        Fintype.card α * (3 * Fintype.card α + 5) := by
      have : 3 * (Fintype.card α - 1) + 8 = 3 * Fintype.card α + 5 := by omega
      calc 3 * (Fintype.card α * (Fintype.card α - 1)) + 8 * Fintype.card α
          = Fintype.card α * (3 * (Fintype.card α - 1) + 8) := by ring
        _ = Fintype.card α * (3 * Fintype.card α + 5) := by rw [this]
    rw [add_assoc, harith]

/-! #### Multi-phase Teia sums and Yao compilation -/

private theorem two_mul_sum_teiaSchedule_cost {s₀ : List α} (hs₀ : IsArrangement s₀) (K : ℕ) :
    2 * ∑ us : Fin K → α → Bool,
        (problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us) =
      2 ^ (K * Fintype.card α) * (K * Fintype.card α * (Fintype.card α + 3)) := by
  induction K generalizing s₀ with
  | zero =>
    change 2 * ∑ _ : Fin 0 → α → Bool, 0 =
      2 ^ (0 * Fintype.card α) * (0 * Fintype.card α * (Fintype.card α + 3))
    simp only [Finset.sum_const_zero, mul_zero, zero_mul]
  | succ K ih =>
    have hsplit :
        ∑ us : Fin (K + 1) → α → Bool,
            (problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us) =
          ∑ u : α → Bool, ∑ rest : Fin K → α → Bool,
            ((problem α).scheduleCost s₀ (teiaPhaseReqs s₀ u) (teiaPhaseSchedule s₀ u) +
              (problem α).scheduleCost (teiaPhaseEnd s₀ u) (teiaReqs (teiaPhaseEnd s₀ u) rest)
                (teiaSchedule (teiaPhaseEnd s₀ u) rest)) := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv fun _ => α → Bool).symm _ _ fun us => ?_
      obtain ⟨hv1, hfin1⟩ := validSchedule_teiaFold (us 0) hs₀ s₀
      have hlen1 : (teiaPhaseSchedule s₀ (us 0)).length = (teiaPhaseReqs s₀ (us 0)).length :=
        hv1.length_eq
      have hfin1' : (problem α).finalState s₀ (teiaPhaseSchedule s₀ (us 0)) =
          teiaPhaseEnd s₀ (us 0) := hfin1.trans (teiaFold_fst (us 0) s₀ s₀)
      simp only [Fin.consEquiv_symm_apply, teiaReqs, teiaSchedule]
      rw [(problem α).scheduleCost_append hlen1, hfin1']
    have h1 : 2 * ∑ u : α → Bool, ∑ rest : Fin K → α → Bool,
        ((problem α).scheduleCost s₀ (teiaPhaseReqs s₀ u) (teiaPhaseSchedule s₀ u) +
          (problem α).scheduleCost (teiaPhaseEnd s₀ u) (teiaReqs (teiaPhaseEnd s₀ u) rest)
            (teiaSchedule (teiaPhaseEnd s₀ u) rest)) =
        2 ^ (K * Fintype.card α) * (2 * ∑ u : α → Bool,
            (problem α).scheduleCost s₀ (teiaPhaseReqs s₀ u) (teiaPhaseSchedule s₀ u)) +
          ∑ u : α → Bool, 2 * ∑ rest : Fin K → α → Bool,
            (problem α).scheduleCost (teiaPhaseEnd s₀ u) (teiaReqs (teiaPhaseEnd s₀ u) rest)
              (teiaSchedule (teiaPhaseEnd s₀ u) rest) := by
      sum_ring [card_fin_bool_fun]
    rw [hsplit, h1, two_mul_sum_teiaPhaseSchedule_cost hs₀,
      Finset.sum_congr rfl fun u _ =>
        ih (s₀ := teiaPhaseEnd s₀ u) (isArrangement_teiaPhaseEnd_aux u hs₀ s₀),
      show 2 ^ ((K + 1) * Fintype.card α) = 2 ^ (K * Fintype.card α) * 2 ^ Fintype.card α by
        rw [← pow_add]; congr 1; ring]
    sum_ring [card_bool_fun]

private theorem teia_multiphase_lower_bound (A : DetStrategy (problem α)) {m : A.Mem}
    (hm : A.ValidMem m) {s₀ : List α} (hs₀ : IsArrangement s₀) (K : ℕ) :
    2 ^ (K * Fintype.card α) * (4 * inversions (A.project m) s₀ +
        K * Fintype.card α * (3 * Fintype.card α + 5)) ≤
      4 * ∑ us : Fin K → α → Bool,
        (A.costFrom m (teiaReqs s₀ us) +
          inversions (A.project (A.runMem m (teiaReqs s₀ us)))
            ((problem α).finalState s₀ (teiaSchedule s₀ us))) := by
  induction K generalizing m s₀ with
  | zero =>
    simp only [Nat.zero_mul, pow_zero, one_mul, add_zero, teiaReqs, teiaSchedule,
      Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
    change 4 * inversions (A.project m) s₀ ≤ 4 * (0 + inversions (A.project m) s₀)
    omega
  | succ K ih =>
    have hsplit :
        ∑ us : Fin (K + 1) → α → Bool,
            (A.costFrom m (teiaReqs s₀ us) +
              inversions (A.project (A.runMem m (teiaReqs s₀ us)))
                ((problem α).finalState s₀ (teiaSchedule s₀ us))) =
          ∑ u : α → Bool, ∑ rest : Fin K → α → Bool,
            (A.costFrom m (teiaPhaseReqs s₀ u) +
              (A.costFrom (A.runMem m (teiaPhaseReqs s₀ u)) (teiaReqs (teiaPhaseEnd s₀ u) rest) +
                inversions (A.project (A.runMem (A.runMem m (teiaPhaseReqs s₀ u))
                    (teiaReqs (teiaPhaseEnd s₀ u) rest)))
                  ((problem α).finalState (teiaPhaseEnd s₀ u)
                    (teiaSchedule (teiaPhaseEnd s₀ u) rest)))) := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv fun _ => α → Bool).symm _ _ fun us => ?_
      obtain ⟨_, hfin1⟩ := validSchedule_teiaFold (us 0) hs₀ s₀
      have hfin1' : (problem α).finalState s₀ (teiaPhaseSchedule s₀ (us 0)) =
          teiaPhaseEnd s₀ (us 0) := hfin1.trans (teiaFold_fst (us 0) s₀ s₀)
      simp only [Fin.consEquiv_symm_apply, teiaReqs, teiaSchedule]
      rw [DetStrategy.costFrom_append, DetStrategy.runMem_append, Problem.finalState_append,
        hfin1', add_assoc]
    rw [hsplit]
    have hstep_ih : ∀ u : α → Bool,
        2 ^ (K * Fintype.card α) *
            (4 * (A.costFrom m (teiaPhaseReqs s₀ u) +
                inversions (A.project (A.runMem m (teiaPhaseReqs s₀ u))) (teiaPhaseEnd s₀ u)) +
              K * Fintype.card α * (3 * Fintype.card α + 5)) ≤
          4 * ∑ rest : Fin K → α → Bool,
            (A.costFrom m (teiaPhaseReqs s₀ u) +
              (A.costFrom (A.runMem m (teiaPhaseReqs s₀ u)) (teiaReqs (teiaPhaseEnd s₀ u) rest) +
                inversions (A.project (A.runMem (A.runMem m (teiaPhaseReqs s₀ u))
                    (teiaReqs (teiaPhaseEnd s₀ u) rest)))
                  ((problem α).finalState (teiaPhaseEnd s₀ u)
                    (teiaSchedule (teiaPhaseEnd s₀ u) rest)))) := fun u => by
      have hend : IsArrangement (teiaPhaseEnd s₀ u) := isArrangement_teiaPhaseEnd_aux u hs₀ s₀
      have hih := ih (A.validMem_runMem hm (teiaPhaseReqs s₀ u)) hend
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_fin_bool_fun,
        smul_eq_mul, mul_add]
      have hcomm : 4 * (2 ^ (K * Fintype.card α) * A.costFrom m (teiaPhaseReqs s₀ u)) =
          2 ^ (K * Fintype.card α) * (4 * A.costFrom m (teiaPhaseReqs s₀ u)) := by ring
      rw [mul_add, mul_add] at hih ⊢
      linarith
    have hsum_ih := Finset.sum_le_sum fun u (_ : u ∈ univ) => hstep_ih u
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, card_bool_fun, smul_eq_mul] at hsum_ih
    have hphase := teiaPhase_amortized_lower_bound A hm hs₀
    have hmul_phase := Nat.mul_le_mul_left (2 ^ (K * Fintype.card α)) hphase
    have hpow : 2 ^ (K * Fintype.card α) * 2 ^ Fintype.card α = 2 ^ ((K + 1) * Fintype.card α) := by
      rw [← pow_add]; congr 1; ring
    have hlhs :
        2 ^ ((K + 1) * Fintype.card α) * (4 * inversions (A.project m) s₀ +
            (K + 1) * Fintype.card α * (3 * Fintype.card α + 5)) =
          2 ^ (K * Fintype.card α) * (2 ^ Fintype.card α * (4 * inversions (A.project m) s₀ +
              Fintype.card α * (3 * Fintype.card α + 5))) +
            2 ^ (K * Fintype.card α) *
              (2 ^ Fintype.card α * (K * Fintype.card α * (3 * Fintype.card α + 5))) := by
      rw [← mul_assoc (2 ^ (K * Fintype.card α)), ← mul_assoc (2 ^ (K * Fintype.card α)), hpow]
      ring
    rw [hlhs]
    have hstep2 := Nat.add_le_add_right hmul_phase
      (2 ^ (K * Fintype.card α) *
        (2 ^ Fintype.card α * (K * Fintype.card α * (3 * Fintype.card α + 5))))
    have hstep2' :
        2 ^ (K * Fintype.card α) *
            (2 ^ Fintype.card α * (4 * inversions (A.project m) s₀ +
                Fintype.card α * (3 * Fintype.card α + 5))) +
          2 ^ (K * Fintype.card α) *
            (2 ^ Fintype.card α * (K * Fintype.card α * (3 * Fintype.card α + 5))) ≤
          2 ^ (K * Fintype.card α) *
            (4 * ∑ u : α → Bool,
                (A.costFrom m (teiaPhaseReqs s₀ u) +
                  inversions (A.project (A.runMem m (teiaPhaseReqs s₀ u))) (teiaPhaseEnd s₀ u)) +
              2 ^ Fintype.card α * (K * Fintype.card α * (3 * Fintype.card α + 5))) := by
      rw [mul_add (2 ^ (K * Fintype.card α))]; exact hstep2
    exact hstep2'.trans hsum_ih

private theorem exists_teia_rat_gap {n : ℕ} {c : ℝ≥0∞}
    (hc : c < ((3 * n + 5 : ℕ) : ℝ≥0∞) / ((2 * (n + 3) : ℕ) : ℝ≥0∞)) :
    ∃ M : ℕ, 0 < M ∧
      c < (((3 * n + 5) * M - 1 : ℕ) : ℝ≥0∞) / ((2 * (n + 3) * M : ℕ) : ℝ≥0∞) := by
  have hq0 : ((2 * (n + 3) : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqtop : ((2 * (n + 3) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hc_mul : c * ((2 * (n + 3) : ℕ) : ℝ≥0∞) < ((3 * n + 5 : ℕ) : ℝ≥0∞) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hq0) (Or.inl hqtop)).mp hc
  set δ : ℝ≥0∞ := ((3 * n + 5 : ℕ) : ℝ≥0∞) - c * ((2 * (n + 3) : ℕ) : ℝ≥0∞)
  have hδ0 : δ ≠ 0 := (tsub_pos_of_lt hc_mul).ne'
  have hδtop : δ ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) tsub_le_self
  obtain ⟨M0, hM0⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top ENNReal.one_ne_top hδ0)
  set M := M0 + 1
  have hM_gt : (1 : ℝ≥0∞) < (M : ℝ≥0∞) * δ := by
    have h1 : (1 : ℝ≥0∞) < (M0 : ℝ≥0∞) * δ :=
      (ENNReal.div_lt_iff (Or.inl hδ0) (Or.inl hδtop)).mp hM0
    exact h1.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ M0)) zero_le)
  refine ⟨M, Nat.succ_pos M0, ?_⟩
  have hq_pos : 0 < 2 * (n + 3) * M := by positivity
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (Nat.cast_ne_zero.mpr hq_pos.ne'))
    (Or.inl (ENNReal.natCast_ne_top _))]
  have hsplit : ((3 * n + 5 : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) =
      c * ((2 * (n + 3) : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) + (M : ℝ≥0∞) * δ := by
    rw [mul_comm (M : ℝ≥0∞) δ, ← add_mul, add_tsub_cancel_of_le hc_mul.le]
  have h1le : 1 ≤ (3 * n + 5) * M := by nlinarith
  have hp_add : (((3 * n + 5) * M - 1 : ℕ) : ℝ≥0∞) + 1 =
      ((3 * n + 5 : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) := by
    have : (3 * n + 5) * M - 1 + 1 = (3 * n + 5) * M := Nat.sub_add_cancel h1le
    exact_mod_cast this
  have hq_cast : ((2 * (n + 3) * M : ℕ) : ℝ≥0∞) = ((2 * (n + 3) : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) := by
    push_cast
    rfl
  have hlt_add : c * ((2 * (n + 3) * M : ℕ) : ℝ≥0∞) + 1 <
      (((3 * n + 5) * M - 1 : ℕ) : ℝ≥0∞) + 1 := by
    rw [hp_add, hsplit, hq_cast, ← mul_assoc]
    exact ENNReal.add_lt_add_left
      (ENNReal.mul_ne_top (ne_top_of_lt (hc_mul.trans_le le_top)) (ENNReal.natCast_ne_top M))
      hM_gt
  exact lt_of_add_lt_add_right hlt_add

private theorem teia_uniform_scheduleCost_ge (hα : 1 ≤ Fintype.card α) {s₀ : List α}
    (hs₀ : IsArrangement s₀) {N K : ℕ} (hNK : N ≤ K) :
    (N : ℝ≥0∞) ≤ ∑ us : Fin K → α → Bool,
      PMF.uniformOfFintype (Fin K → α → Bool) us *
        ((problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us) : ℝ≥0∞) := by
  set n := Fintype.card α
  have h2pow : ((2 ^ (K * n) : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  have h2top : ((2 ^ (K * n) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hopt := two_mul_sum_teiaSchedule_cost hs₀ K
  have h2N : 2 * N ≤ K * n * (n + 3) := by
    have h4 : 2 ≤ n * (n + 3) := by nlinarith
    calc 2 * N ≤ 2 * K := Nat.mul_le_mul_left 2 hNK
      _ ≤ (n * (n + 3)) * K := Nat.mul_le_mul_right K h4
      _ = K * n * (n + 3) := by ring
  have hge' : N * 2 ^ (K * n) ≤
      ∑ us : Fin K → α → Bool,
        (problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us) := by
    have h2mul : 2 * (N * 2 ^ (K * n)) ≤
        2 * ∑ us : Fin K → α → Bool,
          (problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us) := by
      rw [hopt, show 2 * (N * 2 ^ (K * n)) = 2 ^ (K * n) * (2 * N) by ring]
      exact Nat.mul_le_mul_left _ h2N
    omega
  simp_rw [PMF.uniformOfFintype_apply, card_fin_bool_fun]
  rw [← Finset.mul_sum, ← Nat.cast_sum]
  have hcast : ((N * 2 ^ (K * n) : ℕ) : ℝ≥0∞) ≤
      ((∑ us : Fin K → α → Bool,
        (problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us) : ℕ) : ℝ≥0∞) :=
    Nat.cast_le.mpr hge'
  have hmul := mul_le_mul_of_nonneg_left (a := ((2 ^ (K * n) : ℕ) : ℝ≥0∞)⁻¹) hcast zero_le
  rw [Nat.cast_mul, mul_comm (N : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel h2pow h2top,
    one_mul] at hmul
  exact hmul

private theorem teia_uniform_det_ratio_le {s₀ : List α} (hs₀ : IsArrangement s₀)
    {M K : ℕ} (hM : 0 < M) (hKM : 2 * M * Fintype.card α ≤ K) (A : DetStrategy (problem α)) :
    let n := Fintype.card α
    let p := (3 * n + 5) * M - 1
    let q := 2 * (n + 3) * M
    (p : ℝ≥0∞) * ∑ us : Fin K → α → Bool,
        PMF.uniformOfFintype (Fin K → α → Bool) us *
          ((problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us) : ℝ≥0∞) ≤
      (q : ℝ≥0∞) * ∑ us : Fin K → α → Bool,
        PMF.uniformOfFintype (Fin K → α → Bool) us * (A.cost s₀ (teiaReqs s₀ us) : ℝ≥0∞) := by
  intro n p q
  simp_rw [PMF.uniformOfFintype_apply, card_fin_bool_fun]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm (p : ℝ≥0∞), mul_left_comm (q : ℝ≥0∞)]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_mul, ← Nat.cast_mul]
  refine Nat.cast_le.mpr ?_
  have hopt := two_mul_sum_teiaSchedule_cost hs₀ K
  have hdet := teia_multiphase_lower_bound A (A.valid_init hs₀).1 hs₀ K
  rw [(A.valid_init hs₀).2, inversions_self, mul_zero, zero_add] at hdet
  have hsum_inv :
      4 * ∑ us : Fin K → α → Bool,
          inversions (A.project (A.runMem (A.init s₀) (teiaReqs s₀ us)))
            ((problem α).finalState s₀ (teiaSchedule s₀ us)) ≤
        2 * n * (n - 1) * 2 ^ (K * n) := by
    have h1 : 2 * ∑ us : Fin K → α → Bool,
        inversions (A.project (A.runMem (A.init s₀) (teiaReqs s₀ us)))
          ((problem α).finalState s₀ (teiaSchedule s₀ us)) ≤
        ∑ _ : Fin K → α → Bool, (n * (n - 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun us _ => two_mul_inversions_le _ _
    rw [Finset.sum_const, Finset.card_univ, card_fin_bool_fun, smul_eq_mul] at h1
    linarith
  simp_rw [fun us => A.cost_eq_costFrom hs₀ (teiaReqs s₀ us)]
  rw [Finset.sum_add_distrib, mul_add] at hdet
  have hA_lb :
      2 ^ (K * n) * (K * n * (3 * n + 5)) ≤
        4 * ∑ us : Fin K → α → Bool, A.costFrom (A.init s₀) (teiaReqs s₀ us) +
          2 * n * (n - 1) * 2 ^ (K * n) := by linarith
  have hpq_gap : 2 * p * (n + 3) + 2 * (n + 3) = q * (3 * n + 5) := by
    have h1le : 1 ≤ (3 * n + 5) * M := by nlinarith
    dsimp only [p, q]
    zify [h1le]
    ring
  have hK_big : 2 * q * n * (n - 1) ≤ K * n * (2 * (n + 3)) := by
    calc 2 * q * n * (n - 1) = (2 * M * n) * (n - 1) * (2 * (n + 3)) := by dsimp only [q]; ring
      _ ≤ K * n * (2 * (n + 3)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hKM (Nat.sub_le n 1))
  have hL1 : 4 * (p * ∑ us : Fin K → α → Bool,
      (problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us)) =
      2 ^ (K * n) * (K * n * (2 * p * (n + 3))) := by
    calc 4 * (p * ∑ us : Fin K → α → Bool,
            (problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us))
        = 2 * p * (2 * ∑ us : Fin K → α → Bool,
            (problem α).scheduleCost s₀ (teiaReqs s₀ us) (teiaSchedule s₀ us)) := by ring
      _ = 2 * p * (2 ^ (K * n) * (K * n * (n + 3))) := by rw [hopt]
      _ = 2 ^ (K * n) * (K * n * (2 * p * (n + 3))) := by ring
  have hR1 :
      2 ^ (K * n) * (K * n * (q * (3 * n + 5))) ≤
        4 * (q * ∑ us : Fin K → α → Bool, A.costFrom (A.init s₀) (teiaReqs s₀ us)) +
          2 ^ (K * n) * (2 * q * n * (n - 1)) := by
    have hqmul := Nat.mul_le_mul_left q hA_lb
    linarith
  have hmid :
      2 ^ (K * n) * (K * n * (2 * p * (n + 3))) + 2 ^ (K * n) * (2 * q * n * (n - 1)) ≤
        2 ^ (K * n) * (K * n * (q * (3 * n + 5))) := by
    rw [← mul_add, ← hpq_gap]
    refine Nat.mul_le_mul_left _ ?_
    rw [show K * n * (2 * p * (n + 3) + 2 * (n + 3)) =
        K * n * (2 * p * (n + 3)) + K * n * (2 * (n + 3)) by ring]
    exact Nat.add_le_add_left hK_big _
  omega

private theorem teia_yao_family (hα : 1 ≤ Fintype.card α) {s₀ : List α} (hs₀ : IsArrangement s₀)
    {c : ℝ≥0∞}
    (hc : c < ((3 * Fintype.card α + 5 : ℕ) : ℝ≥0∞) / ((2 * (Fintype.card α + 3) : ℕ) : ℝ≥0∞)) :
    ∃ p q : ℕ, 0 < q ∧ c < (p : ℝ≥0∞) / (q : ℝ≥0∞) ∧
      ∀ N : ℕ, ∃ (ι : Type) (_ : Fintype ι) (ν : PMF ι)
        (reqs : ι → List α) (states : ι → List (List α)),
        (∀ i, (problem α).ValidSchedule s₀ (reqs i) (states i)) ∧
        (N : ℝ≥0∞) ≤ ∑ i, ν i * ((problem α).scheduleCost s₀ (reqs i) (states i) : ℝ≥0∞) ∧
        ∀ A : DetStrategy (problem α),
          (p : ℝ≥0∞) * ∑ i, ν i * ((problem α).scheduleCost s₀ (reqs i) (states i) : ℝ≥0∞) ≤
            (q : ℝ≥0∞) * ∑ i, ν i * (A.cost s₀ (reqs i) : ℝ≥0∞) := by
  obtain ⟨M, hM, hc_pq⟩ := exists_teia_rat_gap hc
  refine ⟨(3 * Fintype.card α + 5) * M - 1, 2 * (Fintype.card α + 3) * M, by positivity, hc_pq,
    fun N => ?_⟩
  set K := N + 2 * M * Fintype.card α
  exact ⟨Fin K → α → Bool, inferInstance, PMF.uniformOfFintype (Fin K → α → Bool),
    teiaReqs s₀, teiaSchedule s₀, fun us => validSchedule_teiaSchedule hs₀ us,
    teia_uniform_scheduleCost_ge hα hs₀ (Nat.le_add_right N _),
    teia_uniform_det_ratio_le hs₀ hM (Nat.le_add_left _ N)⟩

/-- **Teia finite-`n` randomized lower bound (mixed strategies)**. -/
theorem not_isCompetitive_rand_of_lt_teia (hα : 1 ≤ Fintype.card α)
    (μ : RandStrategy (problem α)) {c b : ℝ≥0∞}
    (hc : c < ((3 * Fintype.card α + 5 : ℕ) : ℝ≥0∞) / ((2 * (Fintype.card α + 3) : ℕ) : ℝ≥0∞))
    (hb : b ≠ ⊤) : ¬ RandStrategy.IsCompetitive μ c b := by
  intro hcomp
  obtain ⟨p, q, hq, hcpq, hadv⟩ := teia_yao_family hα isArrangement_univ_toList hc
  exact not_isCompetitiveFrom_rand_of_yao hq hadv μ hcpq hb (hcomp _ isArrangement_univ_toList)

/-- **Teia finite-`n` randomized lower bound (behavioural strategies)**. -/
theorem not_isCompetitive_behavioral_of_lt_teia (hα : 1 ≤ Fintype.card α)
    (B : BehavioralStrategy (problem α)) {c b : ℝ≥0∞}
    (hc : c < ((3 * Fintype.card α + 5 : ℕ) : ℝ≥0∞) / ((2 * (Fintype.card α + 3) : ℕ) : ℝ≥0∞))
    (hb : b ≠ ⊤) : ¬ B.IsCompetitive c b := by
  intro hcomp
  obtain ⟨p, q, hq, hcpq, hadv⟩ := teia_yao_family hα isArrangement_univ_toList hc
  exact not_isCompetitiveFrom_behavioral_of_yao isArrangement_univ_toList hq hadv B hcpq hb
    (hcomp _ isArrangement_univ_toList)

/-- **Teia asymptotic `3 / 2` randomized list-update barrier** (all `c < 3 / 2`, `b ≠ ⊤`). -/
theorem exists_card_not_isCompetitive_of_lt_three_halves {c : ℝ≥0∞} (hc : c < 3 / 2) :
    ∃ n₀ : ℕ, ∀ (β : Type) [Fintype β] [DecidableEq β], n₀ ≤ Fintype.card β →
      (∀ (μ : RandStrategy (problem β)) {b : ℝ≥0∞}, b ≠ ⊤ → ¬ RandStrategy.IsCompetitive μ c b) ∧
      (∀ (B : BehavioralStrategy (problem β)) {b : ℝ≥0∞}, b ≠ ⊤ → ¬ B.IsCompetitive c b) := by
  have hc2 : c * 2 < 3 :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)).mp hc
  set δ : ℝ≥0∞ := 3 - c * 2
  have hδ0 : δ ≠ 0 := (tsub_pos_of_lt hc2).ne'
  have hδtop : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top tsub_le_self
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt
    (ENNReal.div_ne_top ENNReal.ofNat_ne_top hδ0 : (4 : ℝ≥0∞) / δ ≠ ⊤)
  refine ⟨m + 1, fun β _ _ hβ => ?_⟩
  have hn1 : 1 ≤ Fintype.card β := by omega
  have hlt :
      c < ((3 * Fintype.card β + 5 : ℕ) : ℝ≥0∞) /
        ((2 * (Fintype.card β + 3) : ℕ) : ℝ≥0∞) := by
    have hq0 : ((2 * (Fintype.card β + 3) : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqtop : ((2 * (Fintype.card β + 3) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hq0) (Or.inl hqtop)]
    have h4lt : (4 : ℝ≥0∞) < ((Fintype.card β : ℕ) : ℝ≥0∞) * δ := by
      have h1 : (4 : ℝ≥0∞) < (m : ℝ≥0∞) * δ :=
        (ENNReal.div_lt_iff (Or.inl hδ0) (Or.inl hδtop)).mp hm
      exact h1.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le)
    have hsplit : ((3 * Fintype.card β + 5 : ℕ) : ℝ≥0∞) =
        c * 2 * (Fintype.card β : ℝ≥0∞) + (Fintype.card β : ℝ≥0∞) * δ + 5 := by
      have h3 : (3 : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞) =
          c * 2 * (Fintype.card β : ℝ≥0∞) + (Fintype.card β : ℝ≥0∞) * δ := by
        rw [mul_comm (Fintype.card β : ℝ≥0∞) δ, ← add_mul, add_tsub_cancel_of_le hc2.le]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h3]
    have hlhs : c * ((2 * (Fintype.card β + 3) : ℕ) : ℝ≥0∞) =
        c * 2 * (Fintype.card β : ℝ≥0∞) + 3 * (c * 2) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]; ring
    have h3c2 : 3 * (c * 2) < 9 := by
      calc 3 * (c * 2) = (c * 2) * 3 := mul_comm _ _
        _ < 3 * 3 := ENNReal.mul_lt_mul_left (by norm_num) ENNReal.ofNat_ne_top hc2
        _ = 9 := by norm_num
    have htail : 3 * (c * 2) < (Fintype.card β : ℝ≥0∞) * δ + 5 := by
      calc 3 * (c * 2) < 9 := h3c2
        _ = 4 + 5 := by norm_num
        _ < (Fintype.card β : ℝ≥0∞) * δ + 5 :=
            ENNReal.add_lt_add_right ENNReal.ofNat_ne_top h4lt
    rw [hlhs, hsplit, add_assoc]
    exact ENNReal.add_lt_add_left
      (ENNReal.mul_ne_top (ne_top_of_lt (hc2.trans_le le_top)) (ENNReal.natCast_ne_top _)) htail
  exact ⟨fun μ _ hb => not_isCompetitive_rand_of_lt_teia hn1 μ hlt hb,
    fun B _ hb => not_isCompetitive_behavioral_of_lt_teia hn1 B hlt hb⟩

end Teia

/-! ### 3. Sleator–Tarjan `Transpose` `Ω(n)` non-competitiveness -/

section Transpose

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Swap `r` with its immediate predecessor in `l`. -/
@[expose] def transpose : α → List α → List α
  | _, [] => []
  | _, [a] => [a]
  | r, a :: b :: xs => if b = r then b :: a :: xs else a :: transpose r (b :: xs)

omit [Fintype α] in
private theorem perm_transpose (r : α) (l : List α) : (transpose r l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl []
  | cons a t ih =>
    cases t with
    | nil => exact List.Perm.refl [a]
    | cons b xs =>
      simp only [transpose]
      split_ifs
      · exact List.Perm.swap a b xs
      · exact List.Perm.cons a ih

omit [Fintype α] in
theorem isArrangement_transpose {l : List α} (hl : IsArrangement l) (r : α) :
    IsArrangement (transpose r l) :=
  ⟨(perm_transpose r l).nodup_iff.mpr hl.1, fun x => (perm_transpose r l).mem_iff.mpr (hl.2 x)⟩

/-- Deterministic `Transpose` online list-update strategy (Sleator and Tarjan, 1985). -/
@[expose] def transposeStrategy (α : Type) [Fintype α] [DecidableEq α] :
    DetStrategy (problem α) where
  Mem := List α
  ValidMem := IsArrangement
  project := id
  init := id
  step l r := transpose r l
  valid_init hs₀ := ⟨hs₀, rfl⟩
  valid_step {_l} r hm :=
    ⟨isArrangement_transpose hm r, hm, isArrangement_transpose hm r⟩

omit [Fintype α] in
private theorem transpose_append_two (pre : List α) (x y : α) (hy : y ∉ pre) (hxy : x ≠ y) :
    transpose y (pre ++ [x, y]) = pre ++ [y, x] := by
  induction pre with
  | nil => simp only [List.nil_append, transpose, ↓reduceIte]
  | cons a t ih =>
    have hyt : y ∉ t := fun h => hy (List.mem_cons_of_mem a h)
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append, transpose, hxy, ↓reduceIte]
    | cons b t' =>
      have hyb : y ≠ b := fun h => hyt (h ▸ List.mem_cons_self)
      simp only [List.cons_append, transpose, hyb.symm, ↓reduceIte]
      exact congrArg (a :: ·) (ih hyt)

omit [Fintype α] [DecidableEq α] in
private theorem nodup_append_two {pre : List α} {x y : α} (hnd : (pre ++ [x, y]).Nodup) :
    x ≠ y ∧ x ∉ pre ∧ y ∉ pre := by
  refine ⟨?_, fun h => (List.nodup_append.mp hnd).2.2 x h x List.mem_cons_self rfl,
    fun h => (List.nodup_append.mp hnd).2.2 y h y
      (List.mem_cons_of_mem x List.mem_cons_self) rfl⟩
  have h1 := (List.nodup_append.mp hnd).2.1
  simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at h1
  exact h1.1

omit [Fintype α] in
private theorem idxOf_append_two {pre : List α} {u v : α}
    (harr : IsArrangement (pre ++ [u, v])) (z : α) :
    (pre ++ [u, v]).idxOf z =
      if z ∈ pre then pre.idxOf z else if z = u then pre.length else pre.length + 1 := by
  have huv : u ≠ v := (nodup_append_two harr.1).1
  by_cases hz : z ∈ pre
  · rw [ite_eq_left hz, List.idxOf_append_of_mem hz]
  · rw [ite_eq_right hz, List.idxOf_append_of_notMem hz]
    by_cases hzu : z = u
    · subst hzu; simp only [↓reduceIte, List.idxOf_cons_self, add_zero]
    · have hzv : z = v := by
        rcases List.mem_append.mp (harr.2 z) with h1 | h2
        · exact absurd h1 hz
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact absurd rfl hzu
          · exact List.mem_singleton.mp h3
      subst hzv
      simp only [hzu, ↓reduceIte, List.idxOf_cons_ne _ huv, List.idxOf_cons_self]

private theorem inversions_swap_tail {pre : List α} {x y : α}
    (harr : IsArrangement (pre ++ [x, y])) :
    inversions (pre ++ [x, y]) (pre ++ [y, x]) = 1 := by
  obtain ⟨hxy, hx, hy⟩ := nodup_append_two harr.1
  have harr' : IsArrangement (pre ++ [y, x]) := by
    rw [← transpose_append_two pre x y hy hxy]
    exact isArrangement_transpose harr y
  have hset : inversionSet (pre ++ [x, y]) (pre ++ [y, x]) = {(x, y)} := by
    ext ⟨a, b⟩
    simp only [mem_inversionSet, Finset.mem_singleton, Prod.mk.injEq]
    rw [idxOf_append_two harr a, idxOf_append_two harr b,
      idxOf_append_two harr' a, idxOf_append_two harr' b]
    constructor
    · intro ⟨h1, h2⟩
      by_cases ha : a ∈ pre <;> by_cases hb : b ∈ pre
      · simp only [ha, hb, ↓reduceIte] at h1 h2; omega
      · have hlt : pre.idxOf a < pre.length := List.idxOf_lt_length_of_mem ha
        simp only [ha, hb, ↓reduceIte] at h1 h2
        split_ifs at h2 <;> omega
      · have hlt : pre.idxOf b < pre.length := List.idxOf_lt_length_of_mem hb
        simp only [ha, hb, ↓reduceIte] at h1 h2
        split_ifs at h1 <;> omega
      · simp only [ha, hb, ↓reduceIte] at h1 h2
        have hmem_xy (z : α) (hz : z ∉ pre) : z = x ∨ z = y := by
          rcases List.mem_append.mp (harr.2 z) with h' | h'
          · exact absurd h' hz
          · rcases List.mem_cons.mp h' with rfl | h''
            · exact Or.inl rfl
            · exact Or.inr (List.mem_singleton.mp h'')
        rcases hmem_xy a ha with rfl | rfl <;> rcases hmem_xy b hb with rfl | rfl <;>
          simp only [hxy, hxy.symm, ↓reduceIte] at h1 h2
        all_goals first | exact ⟨rfl, rfl⟩ | omega
    · rintro ⟨rfl, rfl⟩
      simp only [hx, hy, ↓reduceIte, hxy, hxy.symm]; omega
  rw [inversions, hset, Finset.card_singleton]

private def altReqs (y x : α) : ℕ → List α
  | 0 => []
  | k + 1 => y :: x :: altReqs y x k

private theorem transposeStrategy_cost_alt {pre : List α} {x y : α}
    (harr : IsArrangement (pre ++ [x, y])) (k : ℕ) :
    (transposeStrategy α).costFrom (pre ++ [x, y]) (altReqs y x k) = 2 * k * Fintype.card α := by
  obtain ⟨hxy, hx, hy⟩ := nodup_append_two harr.1
  have hlen : pre.length + 2 = Fintype.card α := by
    simpa only [List.length_append, List.length_cons, List.length_nil] using harr.length_eq
  have harr' : IsArrangement (pre ++ [y, x]) := by
    rw [← transpose_append_two pre x y hy hxy]
    exact isArrangement_transpose harr y
  induction k with
  | zero =>
    change 0 = 2 * 0 * Fintype.card α
    simp only [mul_zero, zero_mul]
  | succ k ih =>
    change stepCost (pre ++ [x, y]) y (transpose y (pre ++ [x, y])) +
        (stepCost (transpose y (pre ++ [x, y])) x (transpose x (transpose y (pre ++ [x, y]))) +
          (transposeStrategy α).costFrom (transpose x (transpose y (pre ++ [x, y])))
            (altReqs y x k)) = _
    rw [transpose_append_two pre x y hy hxy, transpose_append_two pre y x hx hxy.symm, ih]
    have hstep1 : stepCost (pre ++ [x, y]) y (pre ++ [y, x]) = Fintype.card α := by
      rw [stepCost, inversions_swap_tail harr, List.idxOf_append_of_notMem hy,
        List.idxOf_cons_self]
      omega
    have hstep2 : stepCost (pre ++ [y, x]) x (pre ++ [x, y]) = Fintype.card α := by
      rw [stepCost, inversions_swap_tail harr', List.idxOf_append_of_notMem hx,
        List.idxOf_cons_self]
      omega
    rw [hstep1, hstep2]
    ring

/-- **Sleator–Tarjan (1985) non-competitiveness of `Transpose`** (`3 * c < 2 * n`). -/
theorem transposeStrategy_not_isCompetitive_of_lt {c b : ℕ}
    (hc : 3 * c < 2 * Fintype.card α) : ¬ (transposeStrategy α).IsCompetitive c b := by
  by_cases hα : 2 ≤ Fintype.card α
  swap
  · have hc0 : c = 0 := by omega
    exact not_isCompetitive_of_lt (transposeStrategy α) (by rw [hc0, zero_mul]; omega) b
  intro hcomp
  let s₀ : List α := (Finset.univ : Finset α).toList
  have hs₀ : IsArrangement s₀ := isArrangement_univ_toList
  have hlen : 2 ≤ s₀.length := by rw [hs₀.length_eq]; exact hα
  obtain ⟨pre, x, y, hsplit⟩ : ∃ pre x y, s₀ = pre ++ [x, y] := by
    rcases hrev : s₀.reverse with _ | ⟨y, _ | ⟨x, rpre⟩⟩
    · have := congrArg List.length hrev; simp only [List.length_reverse, List.length_nil] at this
      omega
    · have := congrArg List.length hrev
      simp only [List.length_reverse, List.length_cons, List.length_nil] at this; omega
    · refine ⟨rpre.reverse, x, y, ?_⟩
      have := congrArg List.reverse hrev
      simpa only [List.reverse_reverse, List.reverse_cons, List.append_assoc,
        List.singleton_append] using this
  have harr : IsArrangement (pre ++ [x, y]) := hsplit ▸ hs₀
  have hperm : (y :: x :: pre).Perm (pre ++ [x, y]) := by
    have h1 : (y :: x :: pre).Perm (x :: y :: pre) := List.Perm.swap x y pre
    have h2 : (x :: y :: pre).Perm (pre ++ [x, y]) := by
      simpa only [List.cons_append, List.nil_append] using
        List.perm_append_comm (l₁ := [x, y]) (l₂ := pre)
    exact h1.trans h2
  have hτ : IsArrangement (y :: x :: pre) :=
    ⟨hperm.nodup_iff.mpr harr.1, fun z => hperm.mem_iff.mpr (harr.2 z)⟩
  have hxy : x ≠ y := (nodup_append_two harr.1).1
  set k := c * (Fintype.card α * (Fintype.card α - 1)) + b + 1
  set reqs := altReqs y x k
  have halg : (transposeStrategy α).cost s₀ reqs = 2 * k * Fintype.card α := by
    rw [(transposeStrategy α).cost_eq_costFrom hs₀, hsplit]
    exact transposeStrategy_cost_alt harr k
  have hopt_sum_aux : ∀ m : ℕ,
      ((altReqs y x m).map fun r => (y :: x :: pre).idxOf r + 1).sum = 3 * m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm =>
      simp only [altReqs, List.map_cons, List.sum_cons, List.idxOf_cons_self,
        List.idxOf_cons_ne _ hxy.symm, ihm]
      ring
  have hopt_sum : (reqs.map fun r => (y :: x :: pre).idxOf r + 1).sum = 3 * k := hopt_sum_aux k
  have hopt_le := scheduleCost_static_le s₀ (y :: x :: pre) reqs
  rw [hopt_sum] at hopt_le
  have hI := two_mul_inversions_le s₀ (y :: x :: pre)
  have hle := hcomp s₀ hs₀ reqs (List.replicate reqs.length (y :: x :: pre))
    (validSchedule_static hs₀ hτ reqs)
  rw [halg] at hle
  have h1 :
      2 * (c * (problem α).scheduleCost s₀ reqs (List.replicate reqs.length (y :: x :: pre)) + b) ≤
      c * (Fintype.card α * (Fintype.card α - 1)) + 6 * c * k + 2 * b := by
    have hmul := Nat.mul_le_mul_left (2 * c) hopt_le
    have hI' := Nat.mul_le_mul_left c hI
    linarith
  have h2 : 2 * (2 * k * Fintype.card α) = 4 * k * Fintype.card α := by ring
  have h3 : 6 * c * k + 2 * k ≤ 4 * k * Fintype.card α := by
    have hmul := Nat.mul_le_mul_right k (show 6 * c + 2 ≤ 4 * Fintype.card α by omega)
    have hexp : (6 * c + 2) * k = 6 * c * k + 2 * k := by ring
    linarith
  have hk_eq : k = c * (Fintype.card α * (Fintype.card α - 1)) + b + 1 := rfl
  have hle2 : 4 * k * Fintype.card α ≤
      2 * (c * (problem α).scheduleCost s₀ reqs
        (List.replicate reqs.length (y :: x :: pre)) + b) := by
    linarith [hle, h2]
  omega

end Transpose

end Cslib.DataStructure.ListUpdate
