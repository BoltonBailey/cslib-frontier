/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.GameTheory.Cooperative.MulticastCostSharing.Basic
import CslibFrontier.Foundations.Data.Nat.Radix.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `(k + 1)`-Bit Deterministic Cut Communication Lower Bound for `SH` on Path Trees

Deterministic two-party communication complexity lower bound for the Shapley (`SH`) multicast
mechanism across a single cut link ([FeigenbaumPapadimitriouShenker2001];
[FeigenbaumSchapiraShenker2007], Theorem 14.1 deterministic half).

## Main definitions

* `Cslib.GameTheory.pathRootedTree`, `Cslib.GameTheory.pathMulticast`: `(k + 2)`-node path rooted
  tree and multicast cost-sharing instance.
* `Cslib.GameTheory.pathBottomShare`, `Cslib.GameTheory.pathBidProfile`: bottom-receiver Shapley
  share and two-party bid profile on `pathMulticast k`.

## Main results

* `Cslib.GameTheory.pathBottomShare_injective`: injectivity of `pathBottomShare k` on
  `Cslib.BitString k`.
* `Cslib.GameTheory.mem_pathMulticast_shMechanism_serviced_iff`: exact characterization of bottom
  receiver service under `shMechanism`.
* `Cslib.GameTheory.le_ecomplexityFun_pathMulticast_shServiced`: `(k + 1)`-bit deterministic cut
  communication lower bound for `SH`.

## References

* [J. Feigenbaum, C. H. Papadimitriou, S. Shenker, *Sharing the Cost of Multicast
  Transmissions*][FeigenbaumPapadimitriouShenker2001]
* [J. Feigenbaum, M. Schapira, S. Shenker, *Distributed Algorithmic Mechanism
  Design*][FeigenbaumSchapiraShenker2007]
-/

public section

open Cslib.ForMathlib.Nat (eq_of_sum_mul_pow_eq)

namespace Cslib.GameTheory

open Finset

section PathLowerBound

private theorem pred_iterate_fin (k m : ℕ) (w : Fin (k + 2)) :
    ((fun u : Fin (k + 2) => (⟨u.val - 1, by omega⟩ : Fin (k + 2)))^[m] w) =
      ⟨w.val - m, by omega⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    ext
    dsimp
    omega

/-- Rooted path tree `0 — 1 — 2 — … — k — (k + 1)` on `Fin (k + 2)` with root `0`. -/
def pathRootedTree (k : ℕ) : RootedTree (Fin (k + 2)) where
  root := ⟨0, by omega⟩
  parent v := ⟨v.val - 1, by omega⟩
  parent_root := rfl
  reaches_root v := ⟨v.val, (pred_iterate_fin k v.val v).trans (Fin.ext (Nat.sub_self v.val))⟩

private theorem pathRootedTree_isAncestor_iff (k : ℕ) (u w : Fin (k + 2)) :
    (pathRootedTree k).IsAncestor u w ↔ u.val ≤ w.val := by
  refine ⟨?_, fun hle => ⟨w.val - u.val,
    (pred_iterate_fin k _ w).trans (Fin.ext (Nat.sub_sub_self hle))⟩⟩
  rintro ⟨m, rfl⟩
  simp [pathRootedTree, pred_iterate_fin]

/-- Fixed `(k + 2)`-node **path multicast instance** `pathMulticast k`:
- `k` spine nodes `1 .. k` on Alice's side, with link cost `((k + 1)!) * ((k + 1)! + 1) ^ (v - 1)`
  and one Alice receiver `Sum.inl t` at `t + 1`;
- bottom node `k + 1` on Bob's side (link cost `0`), housing Bob's receiver `Sum.inr ()`. -/
def pathMulticast (k : ℕ) : MulticastInstance (Fin (k + 2)) (Fin k ⊕ Unit) where
  tree := pathRootedTree k
  edgeCost v :=
    if v.val = 0 ∨ v.val = k + 1 then 0
    else (((k + 1).factorial : ℕ) : ℝ) * ((((k + 1).factorial + 1 : ℕ) : ℝ) ^ (v.val - 1))
  edgeCost_root := by simp [pathRootedTree]
  edgeCost_nonneg v := by
    split_ifs
    · exact le_rfl
    · positivity
  loc
    | Sum.inl t => ⟨t.val + 1, by omega⟩
    | Sum.inr () => ⟨k + 1, by omega⟩

/-- Exact `shShare` of Bob's bottom receiver `Sum.inr ()` when Alice's active spine receivers are
`{t : Fin k | x t = true}`. -/
noncomputable def pathBottomShare (k : ℕ) (x : Cslib.BitString k) : ℝ :=
  (pathMulticast k).shShare
    (((Finset.univ.filter fun t : Fin k => x t = true).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
      {Sum.inr ()})
    (Sum.inr ())

/-- Two-party bid profile on `pathMulticast k` induced by Alice's `x : BitString k` and Bob's
`y : BitString k`: Alice's active receivers bid `1 + ∑ edgeCost`, Alice's inactive receivers bid
`0`, and Bob's bottom receiver bids `pathBottomShare k y`. -/
noncomputable def pathBidProfile (k : ℕ) (x y : Cslib.BitString k) : Fin k ⊕ Unit → ℝ
  | Sum.inl t =>
    if x t = true then 1 + ∑ v : Fin (k + 2), (pathMulticast k).edgeCost v else 0
  | Sum.inr () => pathBottomShare k y

private def pathSuffixCount (k : ℕ) (z : Cslib.BitString k) (t : Fin k) : ℕ :=
  1 + (Finset.univ.filter fun r : Fin k => t ≤ r ∧ z r = true).card

private theorem pathSuffixCount_bounds (k : ℕ) (z : Cslib.BitString k) (t : Fin k) :
    1 ≤ pathSuffixCount k z t ∧ pathSuffixCount k z t ≤ k + 1 := by
  have hle := Finset.card_le_univ (Finset.univ.filter fun r : Fin k => t ≤ r ∧ z r = true)
  rw [Fintype.card_fin] at hle
  exact ⟨Nat.le_add_right 1 _, (Nat.add_comm 1 k).symm ▸ Nat.add_le_add_left hle 1⟩

private theorem pathBottomShare_eq_radix (k : ℕ) (z : Cslib.BitString k) :
    pathBottomShare k z =
      ((∑ n : Fin k, ((k + 1).factorial / pathSuffixCount k z n) *
        ((k + 1).factorial + 1) ^ n.val : ℕ) : ℝ) := by
  set L : ℕ := (k + 1).factorial
  let Sz : Finset (Fin k ⊕ Unit) :=
    ((Finset.univ.filter fun t : Fin k => z t = true).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
      {Sum.inr ()}
  unfold pathBottomShare
  rw [MulticastInstance.shShare_apply]
  simp only [Sz, show Sum.inr () ∈ Sz by simp [Sz], ↓reduceIte, Finset.sum_filter]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hlast : (pathMulticast k).edgeCost (Fin.last (k + 1)) = 0 := by simp [pathMulticast]
  have hzero : (pathMulticast k).edgeCost ((0 : Fin (k + 1)).castSucc) = 0 := by
    simp [pathMulticast]
  simp only [hlast, hzero, zero_div, ite_self, add_zero, zero_add,
    Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  refine Finset.sum_congr rfl fun n _ => ?_
  set vn : Fin (k + 2) := n.succ.castSucc
  have hanc_bot : (pathMulticast k).tree.IsAncestor vn ((pathMulticast k).loc (Sum.inr ())) :=
    (pathRootedTree_isAncestor_iff k vn ⟨k + 1, by omega⟩).mpr (Nat.add_le_add_right n.isLt.le 1)
  have hedge : (pathMulticast k).edgeCost vn = (L : ℝ) * ((L + 1 : ℝ) ^ n.val) := by
    have hne : ¬ (n.val + 1 = 0 ∨ n.val + 1 = k + 1) := by omega
    simp only [pathMulticast, vn, Fin.val_castSucc, Fin.val_succ, hne, ↓reduceIte,
      Nat.add_sub_cancel]
    push_cast [L]
    rfl
  have hcard_Sz : (Sz.filter fun j =>
      (pathMulticast k).tree.IsAncestor vn ((pathMulticast k).loc j)).card =
      pathSuffixCount k z n := by
    rw [Finset.filter_union, Finset.filter_map, Finset.filter_singleton, ite_eq_left hanc_bot,
      Finset.card_union_of_disjoint (by simp), Finset.card_map, Finset.card_singleton, add_comm]
    refine congrArg (1 + Finset.card ·) ?_
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Function.Embedding.coeFn_mk, pathMulticast, pathRootedTree_isAncestor_iff, vn,
      Fin.val_castSucc, Fin.val_succ, Fin.le_def]
    grind
  rw [ite_eq_left hanc_bot, hedge, hcard_Sz]
  have hb := pathSuffixCount_bounds k z n
  rw [div_eq_iff (Nat.cast_pos.mpr (by omega : 0 < pathSuffixCount k z n)).ne']
  have hcast : ((L / pathSuffixCount k z n : ℕ) : ℝ) * (pathSuffixCount k z n : ℝ) = (L : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_factorial hb.1 hb.2)
  rw [← hcast]
  ring

/-- `pathBottomShare k` is injective on `BitString k`: distinct active receiver subsets along the
spine induce distinct Shapley shares at the bottom node. -/
theorem pathBottomShare_injective (k : ℕ) : Function.Injective (pathBottomShare k) := by
  intro x x' heq
  set L : ℕ := (k + 1).factorial
  rw [pathBottomShare_eq_radix, pathBottomShare_eq_radix] at heq
  have hdig_eq := eq_of_sum_mul_pow_eq (s := Finset.univ) (e := Fin.val)
    Fin.val_injective.injOn (fun n _ => Nat.lt_succ_of_le (Nat.div_le_self L _))
    (fun n _ => Nat.lt_succ_of_le (Nat.div_le_self L _)) (Nat.cast_injective heq)
  have hcnt_eq : ∀ t : Fin k, pathSuffixCount k x t = pathSuffixCount k x' t := fun t => by
    have hbx := pathSuffixCount_bounds k x t
    have hbx' := pathSuffixCount_bounds k x' t
    rw [← Nat.div_div_self (Nat.dvd_factorial hbx.1 hbx.2) (Nat.factorial_ne_zero _),
      hdig_eq t (Finset.mem_univ t),
      Nat.div_div_self (Nat.dvd_factorial hbx'.1 hbx'.2) (Nat.factorial_ne_zero _)]
  have hdiff (z : Cslib.BitString k) (t : Fin k) :
      pathSuffixCount k z t = (if z t = true then 1 else 0) +
        if h : t.val + 1 < k then pathSuffixCount k z ⟨t.val + 1, h⟩ else 1 := by
    have hsplit : (Finset.univ.filter fun r : Fin k => t ≤ r ∧ z r = true).card =
        (if z t = true then 1 else 0) +
          (Finset.univ.filter fun r : Fin k => t < r ∧ z r = true).card := by
      rw [Finset.card_filter, Finset.card_filter,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t)]
      simp only [le_refl, true_and, lt_self_iff_false, false_and, ↓reduceIte, zero_add]
      exact congrArg (_ + ·) <| Finset.sum_congr rfl fun r hr => by
        simp [lt_iff_le_and_ne, (Finset.mem_erase.mp hr).1.symm]
    dsimp only [pathSuffixCount]
    by_cases hnext : t.val + 1 < k
    · have hfl : (Finset.univ.filter fun r : Fin k => t < r ∧ z r = true) =
          Finset.univ.filter fun r : Fin k => (⟨t.val + 1, hnext⟩ : Fin k) ≤ r ∧ z r = true := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def,
          Nat.succ_le_iff]
      rw [dite_eq_left hnext, hsplit, hfl]
      omega
    · have hem : (Finset.univ.filter fun r : Fin k => t < r ∧ z r = true) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun r hr =>
          hnext (Nat.lt_of_le_of_lt (Finset.mem_filter.mp hr).2.1 r.isLt)
      rw [dite_eq_right hnext, hsplit, hem, Finset.card_empty]
      omega
  funext t
  have h1 := hcnt_eq t
  rw [hdiff x t, hdiff x' t] at h1
  by_cases hnext : t.val + 1 < k
  · simp only [hnext, ↓reduceDIte, hcnt_eq ⟨t.val + 1, hnext⟩] at h1
    cases hx : x t <;> cases hx' : x' t <;> simp [hx, hx'] at h1 ⊢
  · simp only [hnext, ↓reduceDIte] at h1
    cases hx : x t <;> cases hx' : x' t <;> simp [hx, hx'] at h1 ⊢

/-- On `pathBidProfile k x y`, Bob's bottom receiver `Sum.inr ()` is served by `shMechanism` iff
`pathBottomShare k x ≤ pathBottomShare k y`. -/
theorem mem_pathMulticast_shMechanism_serviced_iff (k : ℕ) (x y : Cslib.BitString k) :
    Sum.inr () ∈ (pathMulticast k).shMechanism.serviced (pathBidProfile k x y) ↔
      pathBottomShare k x ≤ pathBottomShare k y := by
  set I := pathMulticast k
  set b := pathBidProfile k x y
  rw [I.shMechanism_serviced]
  let Sx : Finset (Fin k ⊕ Unit) :=
    (Finset.univ.filter fun t : Fin k => x t = true).map ⟨Sum.inl, Sum.inl_injective⟩
  have hgreat := I.shScheme.isGreatest_isWilling_moulinServiced I.shScheme_isCrossMonotone b
  have hSx_will : ∀ S : Finset (Fin k ⊕ Unit), ∀ j ∈ Sx, I.shScheme.share S j ≤ b j :=
    fun S j hj => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hj
      have h1 : I.shScheme.share S (Sum.inl t) ≤ I.toCostSharingGame.cost S :=
        if hjS : Sum.inl t ∈ S then
          (Finset.single_le_sum (fun j _ => I.shScheme_isNonneg S j) hjS).trans_eq
            ((I.shScheme.isBudgetBalanced_one_iff _).mp I.shScheme_isBudgetBalanced S)
        else by simp [MulticastInstance.shShare_apply, hjS, I.toCostSharingGame_isNonneg S]
      have hle_tot : I.shScheme.share S (Sum.inl t) ≤ ∑ v, I.edgeCost v :=
        h1.trans <| I.toCostSharingGame_cost_eq_sum S ▸ Finset.sum_le_sum fun v _ => by
          split_ifs <;> [exact le_rfl; exact I.edgeCost_nonneg v]
      simp only [Function.Embedding.coeFn_mk, b, pathBidProfile, (Finset.mem_filter.mp ht).2,
        ↓reduceIte]
      linarith
  have hinact : ∀ S : Finset (Fin k ⊕ Unit), I.shScheme.IsWilling b S →
      ∀ t : Fin k, x t = false → Sum.inl t ∉ S := fun S hw t hxt hmem => by
    have hw_t := hw (Sum.inl t) hmem
    simp only [MulticastInstance.shScheme_share, MulticastInstance.shShare_apply, hmem, ↓reduceIte,
      b, pathBidProfile, hxt, Bool.false_eq_true] at hw_t
    let vt : Fin (k + 2) := ⟨t.val + 1, by omega⟩
    have hvt_pos : 0 < I.edgeCost vt := by
      simp only [I, pathMulticast, vt, show ¬ (t.val + 1 = 0 ∨ t.val + 1 = k + 1) by omega,
        ↓reduceIte]
      positivity
    have hcard_pos : (0 : ℝ) < ((S.filter fun j => I.tree.IsAncestor vt (I.loc j)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr
        ⟨Sum.inl t, Finset.mem_filter.mpr ⟨hmem, I.tree.isAncestor_refl vt⟩⟩
    exact not_le_of_gt (lt_of_lt_of_le (div_pos hvt_pos hcard_pos) (Finset.single_le_sum
      (f := fun v => I.edgeCost v / ((S.filter fun j => I.tree.IsAncestor v (I.loc j)).card : ℝ))
      (fun v _ => div_nonneg (I.edgeCost_nonneg v) (Nat.cast_nonneg _))
      (show vt ∈ Finset.univ.filter fun v => I.tree.IsAncestor v (I.loc (Sum.inl t)) from
        Finset.mem_filter.mpr ⟨Finset.mem_univ vt, I.tree.isAncestor_refl vt⟩))) hw_t
  refine ⟨fun hinr => ?_, fun hle =>
    hgreat.2 (fun j hj => (Finset.mem_union.mp hj).elim (hSx_will _ j) fun h => by
      rw [Finset.mem_singleton.mp h, MulticastInstance.shScheme_share]
      exact hle) (Finset.mem_union_right Sx (Finset.mem_singleton_self _))⟩
  have hsub : I.shScheme.moulinServiced b ⊆ Sx ∪ {Sum.inr ()} := fun j hj => by
    cases j with
    | inl t =>
      cases hxt : x t
      · exact absurd hj (hinact _ hgreat.1 t hxt)
      · exact Finset.mem_union_left _
          (Finset.mem_map.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hxt⟩, rfl⟩)
    | inr u =>
      cases u
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have heq_serv : I.shScheme.moulinServiced b = Sx ∪ {Sum.inr ()} :=
    le_antisymm hsub (Finset.union_subset (hgreat.2 (hSx_will Sx))
      (Finset.singleton_subset_iff.mpr hinr))
  have hw_bot := hgreat.1 (Sum.inr ()) hinr
  rwa [heq_serv, MulticastInstance.shScheme_share] at hw_bot

/-- **`(k + 1)`-bit deterministic cut communication lower bound for `SH` on path trees**
([FeigenbaumPapadimitriouShenker2001]; [FeigenbaumSchapiraShenker2007]): for `0 < k`, any
deterministic two-party protocol across the bottom cut link of `pathMulticast k` deciding whether
Bob's receiver `Sum.inr ()` is served by `shMechanism` exchanges at least `k + 1` bits. -/
theorem le_ecomplexityFun_pathMulticast_shServiced {k : ℕ} (hk : 0 < k) :
    (k + 1 : ℕ∞) ≤ Cslib.Communication.Protocol.ecomplexityFun
      (fun x y : Cslib.BitString k =>
        decide (Sum.inr () ∈ (pathMulticast k).shMechanism.serviced (pathBidProfile k x y))) := by
  rw [show (fun x y : Cslib.BitString k =>
      decide (Sum.inr () ∈ (pathMulticast k).shMechanism.serviced (pathBidProfile k x y))) =
      fun x y : Cslib.BitString k => decide (pathBottomShare k x ≤ pathBottomShare k y) from
    funext fun _ => funext fun _ => by simp only [mem_pathMulticast_shMechanism_serviced_iff]]
  have hfool : Cslib.Communication.IsFoolingSet
      (fun x y : Cslib.BitString k => decide (pathBottomShare k x ≤ pathBottomShare k y)) true
      ((Finset.univ : Finset (Cslib.BitString k)).image fun x => (x, x)) :=
    ⟨fun _ hp => by
       obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp
       simp,
     fun _ hp _ hq h₁ h₂ => by
       obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp
       obtain ⟨x', -, rfl⟩ := Finset.mem_image.mp hq
       simp only [decide_eq_true_eq] at h₁ h₂
       rw [pathBottomShare_injective k (le_antisymm h₁ h₂)]⟩
  have hne : pathBottomShare k (fun _ => false) ≠ pathBottomShare k (fun _ => true) := fun h => by
    have := congrFun (pathBottomShare_injective k h) ⟨0, hk⟩
    simp at this
  have hz : ∃ x y : Cslib.BitString k,
      decide (pathBottomShare k x ≤ pathBottomShare k y) ≠ true :=
    (lt_or_gt_of_ne hne).elim (fun h => ⟨fun _ => true, fun _ => false, by simp [not_le.mpr h]⟩)
      (fun h => ⟨fun _ => false, fun _ => true, by simp [not_le.mpr h]⟩)
  exact hfool.succ_le_ecomplexity hz (by
    rw [Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h,
      Finset.card_univ, Cslib.BitString.card])

end PathLowerBound

end Cslib.GameTheory
