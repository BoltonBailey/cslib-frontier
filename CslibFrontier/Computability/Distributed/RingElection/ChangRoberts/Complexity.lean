/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.RingElection.ChangRoberts.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Computability.Distributed.RingElection.ChangRoberts.Safety
import CslibFrontier.Foundations.Data.Fin.OfNat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Worst-Case, Best-Case, and `n H_n` Average-Case Message Complexity

Worst-case `n (n + 1) / 2` bound (`crAllInit_messages_le`), exact evaluations on `Fin.rev`
(`n (n + 1) / 2`) and `id` (`2 n - 1`), and exact uniform permutation average
`∑ k ∈ Finset.Icc 1 n, (n : ℚ) / k` (`crAllInit_avg_totalMsgs_eq`) for simultaneous all-initiator
unidirectional FIFO ring election (steps towards [Chang and Roberts][ChangRoberts1979]).

## Main results

* `Cslib.Distributed.RingElection.crAllInit_messages_le`: operational worst-case
  `≤ n * (n + 1) / 2` bound step from `crAllInit uid`.
* `Cslib.Distributed.RingElection.crAllInit_totalMsgs_rev_eq`,
  `Cslib.Distributed.RingElection.crAllInit_totalMsgs_id_eq`: tight `n * (n + 1) / 2` and
  `2 * n - 1` evaluation steps for `crAllInitTotalMsgs`.
* `Cslib.Distributed.RingElection.crAllInit_avg_totalMsgs_eq`: `n H_n` permutation-average step for
  `crAllInitTotalMsgs`.

## References

* [E. Chang, R. Roberts, *An Improved Algorithm for Decentralized Extrema-Finding in Circular
  Configurations of Processes*][ChangRoberts1979]
-/

public section

namespace Cslib.Distributed.RingElection

open Cslib
open Cslib.ForMathlib.Fin (ofNat_eq_ofNat_iff_of_lt)

/-! ### Tight worst-case and best-case message bounds -/

private theorem crForwardedMsgs_le_append {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (uid : Fin n → U) (cfg : CRConfig n U) (s₁ s₂ : List (Fin n)) :
    crForwardedMsgs uid cfg s₁ ≤ crForwardedMsgs uid cfg (s₁ ++ s₂) := by
  induction s₁ generalizing cfg with
  | nil => exact Nat.zero_le _
  | cons t rest ih => exact Nat.add_le_add_left (ih _) _

private theorem crAllInitTotalMsgs_le {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {uid : Fin n → U} (huid : Function.Injective uid) :
    crAllInitTotalMsgs uid ≤ n * (n + 1) / 2 := by
  have hhop_le : ∀ s : Fin n,
      crHops uid s ≤ 1 + (Finset.univ.filter fun j : Fin n => uid j < uid s).card := by
    intro s
    obtain ⟨h1, hn, _, hlt⟩ := crHops_spec uid s
    let passed := (Finset.Ico 1 (crHops uid s)).image fun k : ℕ => s + Fin.ofNat n k
    have hsub : passed ⊆ Finset.univ.filter fun j : Fin n => uid j < uid s := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
      rw [Finset.mem_Ico] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt k hk.1 hk.2⟩
    have hinj : Set.InjOn (fun k : ℕ => s + Fin.ofNat n k) (Finset.Ico 1 (crHops uid s)) :=
      fun k₁ hk₁ k₂ hk₂ h => by
        simp only [Finset.coe_Ico, Set.mem_Ico] at hk₁ hk₂
        exact (ofNat_eq_ofNat_iff_of_lt (by omega) (by omega)).mp (add_left_cancel h)
    have hcard : passed.card = crHops uid s - 1 := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
    have hle := Finset.card_le_card hsub
    omega
  have hsum_le : crAllInitTotalMsgs uid ≤
      n + ∑ s : Fin n, (Finset.univ.filter fun j : Fin n => uid j < uid s).card := by
    calc crAllInitTotalMsgs uid
        ≤ ∑ s : Fin n, (1 + (Finset.univ.filter fun j : Fin n => uid j < uid s).card) :=
          Finset.sum_le_sum fun s _ => hhop_le s
      _ = n + ∑ s : Fin n, (Finset.univ.filter fun j : Fin n => uid j < uid s).card := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hordered : (∑ s : Fin n, (Finset.univ.filter fun j : Fin n => uid j < uid s).card) =
      n.choose 2 := by
    calc
      _ = (Finset.univ.filter fun p : Fin n × Fin n => uid p.1 < uid p.2).card := by
        simp only [Finset.card_filter, Fintype.sum_prod_type_right]
      _ = _ := by
        have h := @Fintype.card_product_filter_lt (Fin n) inferInstance (LinearOrder.lift' uid huid)
        rw [Fintype.card_fin] at h
        exact h
  calc crAllInitTotalMsgs uid ≤ n + n.choose 2 := hordered ▸ hsum_le
    _ = (n + 1).choose 2 := by rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    _ = _ := by rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

/-- A worst-case operational message-bound step for simultaneous all-initiator unidirectional FIFO
ring election (a step towards [Chang and Roberts][ChangRoberts1979], not the cited endpoint): in
every execution `(crLTS uid).MTr (crAllInit uid) sched cfg`, total messages transmitted satisfy
`crAllInitMsgs uid sched ≤ n * (n + 1) / 2`. -/
theorem crAllInit_messages_le {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {uid : Fin n → U} (huid : Function.Injective uid) {sched : List (Fin n)} {cfg : CRConfig n U}
    (hmtr : (crLTS uid).MTr (crAllInit uid) sched cfg) :
    crAllInitMsgs uid sched ≤ n * (n + 1) / 2 := by
  obtain ⟨tail, cfg', htail, hterm⟩ := (crAllInit_terminates huid).1 sched cfg hmtr
  have hfull := (crAllInit_execMsgs_eq_totalMsgs huid (hmtr.comp (crLTS uid) htail) hterm).1
  have hle : crAllInitMsgs uid sched ≤ crAllInitMsgs uid (sched ++ tail) :=
    Nat.add_le_add_left (crForwardedMsgs_le_append uid (crAllInit uid) sched tail) n
  exact (hle.trans_eq hfull).trans (crAllInitTotalMsgs_le huid)

/-- A reverse-ordered evaluation step for `crAllInitTotalMsgs` (a step towards
[Chang and Roberts][ChangRoberts1979], not the cited endpoint): when identifiers decrease along the
clockwise traversal direction (`Fin.rev : Fin n → Fin n`), every node `s` sends its token
`n - s.val` hops to node `0`, giving `n * (n + 1) / 2` total messages. -/
theorem crAllInit_totalMsgs_rev_eq (n : ℕ) [NeZero n] :
    crAllInitTotalMsgs (Fin.rev : Fin n → Fin n) = n * (n + 1) / 2 := by
  have hhop : ∀ s : Fin n, crHops (Fin.rev : Fin n → Fin n) s = n - s.val := by
    intro s
    have hs_lt : s.val < n := s.isLt
    have hs_mem : s ∈ Finset.univ.filter (fun j : Fin n => Fin.rev s ≤ Fin.rev j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, le_rfl⟩
    refine arcLen_eq_of_isFirst hs_mem (by omega) ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_rev]
      rw [Fin.add_ofNat, Fin.val_ofNat, Nat.add_sub_cancel' hs_lt.le, Nat.mod_self]
      omega
    · intro k hk1 hk2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_rev, not_le]
      rw [Fin.add_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  have hsum : crAllInitTotalMsgs (Fin.rev : Fin n → Fin n) = ∑ i ∈ Finset.range n, (n - i) := by
    rw [crAllInitTotalMsgs, ← Fin.sum_univ_eq_sum_range (fun i => n - i) n]
    exact Finset.sum_congr rfl fun s _ => hhop s
  rw [hsum]
  have hgauss : ∀ m : ℕ, 2 * (∑ i ∈ Finset.range m, (m - i)) = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ']
      have hsub : (∑ x ∈ Finset.range m, (m + 1 - (x + 1))) = ∑ x ∈ Finset.range m, (m - x) :=
        Finset.sum_congr rfl fun _ _ => Nat.succ_sub_succ_eq_sub _ _
      rw [hsub, Nat.sub_zero, mul_add]
      linarith
  have hm := hgauss n
  omega

/-- An increasing-order evaluation step for `crAllInitTotalMsgs` (a step towards
[Chang and Roberts][ChangRoberts1979], not the cited endpoint): when identifiers increase clockwise
(`id : Fin n → Fin n`), nodes `0, …, n - 2` travel `1` hop while node `n - 1` travels `n` hops,
giving `2 * n - 1` total messages. -/
theorem crAllInit_totalMsgs_id_eq (n : ℕ) [NeZero n] :
    crAllInitTotalMsgs (id : Fin n → Fin n) = 2 * n - 1 := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with rfl | hn2
  · have h0 : crHops (id : Fin 1 → Fin 1) 0 = 1 := by
      obtain ⟨h1, hle, _, _⟩ := crHops_spec (id : Fin 1 → Fin 1) 0
      omega
    rw [crAllInitTotalMsgs, Fin.sum_univ_one, h0]
  · have hhop : ∀ s : Fin n,
        crHops (id : Fin n → Fin n) s = if s.val = n - 1 then n else 1 := by
      intro s
      split_ifs with hs
      · refine (crHops_eq_n_iff_max Function.injective_id s).mpr fun j => ?_
        simp only [id, Fin.le_def, hs]
        omega
      · have hs_lt : s.val < n := s.isLt
        have hs_mem : s ∈ Finset.univ.filter (fun j : Fin n => s ≤ j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ s, le_rfl⟩
        refine arcLen_eq_of_isFirst hs_mem le_rfl ?_ fun k hk1 hk2 => by omega
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        rw [Fin.add_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
    let sLast : Fin n := ⟨n - 1, by omega⟩
    have hhop' : ∀ s : Fin n,
        crHops (id : Fin n → Fin n) s = 1 + if s = sLast then n - 1 else 0 := fun s => by
      simp only [hhop s, Fin.ext_iff, sLast]
      split_ifs <;> omega
    simp only [crAllInitTotalMsgs, hhop', Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    omega

/-! ### Exact `n H_n` average-case message complexity -/

/-- For `v ≤ u`, swapping `v` and `u` stabilizes `{w | v ≤ w}`: `v ≤ swap v u w ↔ v ≤ w`. -/
private theorem le_swap_iff_le {n : ℕ} {v u : Fin n} (hvu : v ≤ u) (w : Fin n) :
    v ≤ Equiv.swap v u w ↔ v ≤ w := by
  by_cases hwv : w = v
  · subst hwv
    rw [Equiv.swap_apply_left]
    exact ⟨fun _ => le_rfl, fun _ => hvu⟩
  · by_cases hwu : w = u
    · subst hwu
      rw [Equiv.swap_apply_right]
      exact ⟨fun _ => hvu, fun _ => le_rfl⟩
    · rw [Equiv.swap_apply_of_ne_of_ne hwv hwu]

/-- Exact cleared-denominator per-rank expectation: for the `r`-th largest UID `v`
(`r = n - v.val`), `r * ∑ σ, crHops (⇑σ) (σ.symm v) = n * n!`. -/
private theorem mul_sum_crHops_perm_eq {n : ℕ} [NeZero n] (v : Fin n) :
    (n - v.val) * (∑ σ : Equiv.Perm (Fin n), crHops (⇑σ) (σ.symm v)) =
      n * Nat.factorial n := by
  let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n => v ≤ u
  have hS_card : S.card = n - v.val := by
    simp only [S, Finset.filter_le_eq_Ici, Fin.card_Ici]
  have hswap_sum : ∀ u ∈ S,
      (∑ σ : Equiv.Perm (Fin n), crHops (⇑σ) (σ.symm v)) =
      ∑ σ : Equiv.Perm (Fin n),
        arcLen (Finset.univ.filter fun i : Fin n => v ≤ σ i) (σ.symm u) := by
    intro u hu
    have hvu : v ≤ u := (Finset.mem_filter.mp hu).2
    let postSwap : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      { toFun := fun σ => σ.trans (Equiv.swap v u)
        invFun := fun σ => σ.trans (Equiv.swap v u)
        left_inv := fun σ => by ext x; simp only [Equiv.trans_apply, Equiv.swap_apply_self]
        right_inv := fun σ => by ext x; simp only [Equiv.trans_apply, Equiv.swap_apply_self] }
    rw [← Equiv.sum_comp postSwap]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsymm : (postSwap σ).symm v = σ.symm u := by
      change (σ.trans (Equiv.swap v u)).symm v = σ.symm u
      rw [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_left]
    have happ : (postSwap σ) (σ.symm u) = v := by
      change (σ.trans (Equiv.swap v u)) (σ.symm u) = v
      rw [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.swap_apply_right]
    have hfilt :
        (Finset.univ.filter fun j : Fin n => (postSwap σ) ((postSwap σ).symm v) ≤ (postSwap σ) j) =
        Finset.univ.filter fun j : Fin n => v ≤ σ j := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsymm, happ]
      exact le_swap_iff_le hvu (σ j)
    rw [crHops, hfilt, hsymm]
  calc (n - v.val) * (∑ σ : Equiv.Perm (Fin n), crHops (⇑σ) (σ.symm v))
      = S.card * (∑ σ : Equiv.Perm (Fin n), crHops (⇑σ) (σ.symm v)) := by rw [hS_card]
    _ = ∑ u ∈ S, ∑ σ : Equiv.Perm (Fin n), crHops (⇑σ) (σ.symm v) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ u ∈ S, ∑ σ : Equiv.Perm (Fin n),
          arcLen (Finset.univ.filter fun i : Fin n => v ≤ σ i) (σ.symm u) :=
          Finset.sum_congr rfl fun u hu => hswap_sum u hu
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ u ∈ S,
          arcLen (Finset.univ.filter fun i : Fin n => v ≤ σ i) (σ.symm u) := Finset.sum_comm
    _ = ∑ σ : Equiv.Perm (Fin n),
          ∑ a ∈ (Finset.univ.filter fun i : Fin n => v ≤ σ i),
            arcLen (Finset.univ.filter fun i : Fin n => v ≤ σ i) a := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          refine Finset.sum_nbij (fun u => σ.symm u) ?_ ?_ ?_ fun _ _ => rfl
          · intro u hu
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            simpa only [Equiv.apply_symm_apply] using hu
          · intro u₁ _ u₂ _ heq
            exact σ.symm.injective heq
          · intro a ha
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
            exact ⟨σ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, σ.symm_apply_apply a⟩
    _ = ∑ _σ : Equiv.Perm (Fin n), n := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hne : (Finset.univ.filter fun i : Fin n => v ≤ σ i).Nonempty :=
            ⟨σ.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
          exact sum_arcLen_eq hne
    _ = n * Nat.factorial n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            smul_eq_mul, mul_comm]

/-- An average-case step for simultaneous all-initiator unidirectional FIFO ring election (a step
towards [Chang and Roberts][ChangRoberts1979], not the cited endpoint): averaged uniformly over all
`n!` identifier permutations `σ : Equiv.Perm (Fin n)`, `crAllInitTotalMsgs` equals
`∑ k ∈ Finset.Icc 1 n, (n : ℚ) / k`. -/
theorem crAllInit_avg_totalMsgs_eq (n : ℕ) [NeZero n] :
    (∑ σ : Equiv.Perm (Fin n), (crAllInitTotalMsgs (⇑σ) : ℚ)) / (Nat.factorial n : ℚ) =
      ∑ k ∈ Finset.Icc 1 n, (n : ℚ) / k := by
  have hfact_ne : (Nat.factorial n : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsum_swap : (∑ σ : Equiv.Perm (Fin n), (crAllInitTotalMsgs (⇑σ) : ℚ)) =
      ∑ v : Fin n, ∑ σ : Equiv.Perm (Fin n), (crHops (⇑σ) (σ.symm v) : ℚ) := by
    have h1 : ∀ σ : Equiv.Perm (Fin n),
        (crAllInitTotalMsgs (⇑σ) : ℚ) = ∑ v : Fin n, (crHops (⇑σ) (σ.symm v) : ℚ) := by
      intro σ
      rw [crAllInitTotalMsgs]
      push_cast
      exact (Equiv.sum_comp σ.symm fun i => (crHops (⇑σ) i : ℚ)).symm
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hsum_swap, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  have hterm : ∀ v : Fin n,
      (∑ σ : Equiv.Perm (Fin n), (crHops (⇑σ) (σ.symm v) : ℚ)) / (Nat.factorial n : ℚ) =
        (n : ℚ) / ((n - v.val : ℕ) : ℚ) := by
    intro v
    have hpos : (n - v.val : ℕ) ≠ 0 := by omega
    have hr_ne : ((n - v.val : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos
    have hnat := congrArg (Nat.cast (R := ℚ)) (mul_sum_crHops_perm_eq v)
    push_cast at hnat
    rw [div_eq_div_iff hfact_ne hr_ne]
    linarith
  simp_rw [hterm]
  refine Finset.sum_nbij (fun v : Fin n => n - v.val) ?_ ?_ ?_ fun _ _ => rfl
  · intro v _
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro v₁ _ v₂ _ heq
    dsimp only at heq
    have := v₁.isLt
    have := v₂.isLt
    ext
    omega
  · intro k hk
    simp only [Finset.coe_Icc, Set.mem_Icc] at hk
    exact ⟨⟨n - k, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩

end Cslib.Distributed.RingElection
