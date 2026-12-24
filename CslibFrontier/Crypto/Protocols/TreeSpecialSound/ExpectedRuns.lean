/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.TreeSpecialSound.Extractor
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.Ring

/-!
# AFK22 Unconditional Expected-Run Bound (`E[runs] ≤ ks.prod`)

Proves the unconditional expected-run bound `E[runs] ≤ ks.prod` for the recursive
without-replacement multi-round tree-finder `treeExtract` from
`CslibFrontier/Crypto/Protocols/TreeSpecialSound/Extractor.lean` (step toward #12979 and
[AFK2022]; the companion extraction-probability bound `(ε - κ_tree) / (1 - κ_tree)` and
Markov-truncated worst-case bounds follow in a subsequent PR), both in extended nonnegatives
(`treeExtract_expected_runs_ennreal_le`) and as a summable real expectation
(`treeExtract_expected_runs_le`).

The single-round step couples `treeExtract` to `detExtract` via
`treeExtract_round_map_eq_detExtract` and bounds the expected call cost of `detExtract k` over
uniform permutations `π : Fin |C| ≃ C` by `(k / |C|) · ∑ c, (ω c).2` via swap double counting
(`detExtract_expected_runs_ennreal_le`).

## Main results

* `Cslib.Crypto.Protocols.TreeSpecialSound.detExtract_expected_runs_ennreal_le`: single-round
  expected call-cost bound `≤ (k / |C|) · ∑ c, (ω c).2` for `detExtract k` over uniform `π`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.summable_treeExtract_runs`,
  `.treeExtract_expected_runs_ennreal_le`, `.treeExtract_expected_runs_le`: summability and
  unconditional expected-run bound `E[runs] ≤ ks.prod` in `ℝ≥0∞` and `ℝ`.

## References

* [T. Attema, S. Fehr, M. Klooß, *Fiat-Shamir Transformation of Multi-Round Interactive
  Proofs*][AFK2022], *J. Cryptol.* 36:36 (2023) open-access extended version of TCC 2022 (LNCS
  13747, pp. 113-142), Section 2.7 (printed/PDF pp. 15-16; Lemma 1 on p. 15), Section 3
  (printed/PDF pp. 16-21; Figure 2 and Lemma 2 on pp. 17-19), Section 5 (printed/PDF pp. 23-29;
  Lemma 5 on pp. 24-28), Section 6.1 (printed/PDF pp. 29-34; Figure 4 on p. 30, Proposition 2
  giving `E[runs] <= prod k_i` at `Q = 0` on pp. 32-34, and Theorem 2 on p. 34), and Section 6.2
  (arbitrary per-round challenge sets, Theorem 3, printed/PDF pp. 34-35).
-/

public section

namespace Cslib.Crypto.Protocols.TreeSpecialSound

open Cslib Cslib.Probability
open scoped BigOperators ENNReal

/-! ## 1. Deterministic Query Cost and Swap Double Counting -/

private def queriedCond {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    (good : C → Bool) (k : ℕ) (c : C) (π : Fin (Fintype.card C) ≃ C) : Prop :=
  let S : Finset C := insert c (Finset.univ.filter fun x => good x = true)
  π ⟨0, Fintype.card_pos⟩ ∈ S ∧
    (Finset.univ.filter fun j : Fin (Fintype.card C) => j < π.symm c ∧ π j ∈ S).card < k

private instance {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    (good : C → Bool) (k : ℕ) (c : C) (π : Fin (Fintype.card C) ≃ C) :
    Decidable (queriedCond good k c π) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem detScan_cost_eq {C : Type} {M : ℕ} (ω : C → Bool × Fin (M + 1)) :
    ∀ (need : ℕ) (cs : List C) (acc : ℕ),
      (detScan ω need cs acc).2 =
        acc + ∑ i : Fin cs.length,
          if (cs.take i.val).countP (fun c => (ω c).1) < need then (ω cs[i.val]).2.val else 0
  | 0, cs, acc => by
    simp only [detScan, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, Nat.add_zero]
  | _ + 1, [], acc => by
    simp only [detScan, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]
  | need + 1, c :: cs', acc => by
    by_cases hc : (ω c).1 = true
    · simp only [detScan, hc, ↓reduceIte, List.length_cons, Fin.sum_univ_succ, List.take_zero,
        List.countP_nil, Nat.zero_lt_succ, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
        List.take_succ_cons, List.countP_cons, List.getElem_cons_succ, Nat.add_lt_add_iff_right]
      rw [detScan_cost_eq ω need cs' (acc + (ω c).2.val), Nat.add_assoc]
    · have hcf : (ω c).1 = false := Bool.eq_false_iff.mpr hc
      simp only [detScan, hcf, Bool.false_eq_true, ↓reduceIte, List.length_cons, Fin.sum_univ_succ,
        List.take_zero, List.countP_nil, Nat.zero_lt_succ, Fin.val_zero, List.getElem_cons_zero,
        Fin.val_succ, List.take_succ_cons, List.countP_cons, List.getElem_cons_succ, Nat.add_zero]
      rw [detScan_cost_eq ω (need + 1) cs' (acc + (ω c).2.val), Nat.add_assoc]

private theorem countP_take_ofFn_eq_card {C : Type} {n : ℕ} (f : Fin n → C) (p : C → Bool) :
    ∀ m ≤ n, ((List.ofFn f).take m).countP p =
      (Finset.univ.filter fun j : Fin n => j.val < m ∧ p (f j) = true).card
  | 0, _ => by
    simp only [List.take_zero, List.countP_nil, Nat.not_lt_zero, false_and, Finset.filter_false,
      Finset.card_empty]
  | m + 1, hm => by
    have hlt : m < (List.ofFn f).length := by
      rw [List.length_ofFn]
      exact Nat.lt_of_succ_le hm
    rw [List.take_succ_eq_append_getElem hlt, List.countP_append, List.countP_singleton,
      List.getElem_ofFn, countP_take_ofFn_eq_card f p m (Nat.le_of_succ_le hm)]
    have hpart : (Finset.univ.filter fun j : Fin n => j.val < m + 1 ∧ p (f j) = true) =
        (Finset.univ.filter fun j : Fin n => j.val < m ∧ p (f j) = true) ∪
          (if p (f ⟨m, hm⟩) = true then {⟨m, hm⟩} else ∅) := by
      ext j
      split_ifs with hp <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton, Finset.notMem_empty, or_false, Nat.lt_succ_iff, le_iff_lt_or_eq,
          Fin.ext_iff]
      · exact ⟨fun ⟨h, hT⟩ => h.elim (fun h1 => Or.inl ⟨h1, hT⟩) Or.inr,
          fun h => h.elim (fun ⟨h1, hT⟩ => ⟨Or.inl h1, hT⟩) fun heq =>
            ⟨Or.inr heq, (Fin.ext heq : j = ⟨m, hm⟩) ▸ hp⟩⟩
      · exact ⟨fun ⟨h, hT⟩ =>
            ⟨h.resolve_right fun heq => hp ((Fin.ext heq : j = ⟨m, hm⟩) ▸ hT), hT⟩,
          fun ⟨h1, hT⟩ => ⟨Or.inl h1, hT⟩⟩
    rw [hpart]
    split_ifs with hp
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, false_and,
          not_false_eq_true])), Finset.card_singleton]
    · simp only [Finset.union_empty, Nat.add_zero]

private theorem detExtract_cost_eq_sum_queried {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    {M : ℕ} (k' : ℕ) (ω : C → Bool × Fin (M + 1)) (π : Fin (Fintype.card C) ≃ C) :
    (detExtract (k' + 1) ω π).2 =
      ∑ c : C, if queriedCond (fun x => (ω x).1) (k' + 1) c π then (ω c).2.val else 0 := by
  classical
  have hLen : (List.ofFn π).tail.length + 1 = Fintype.card C := by
    simp only [List.length_tail, List.length_ofFn]
    exact Nat.sub_add_cancel Fintype.card_pos
  rw [← Equiv.sum_comp (Equiv.trans (finCongr hLen) π), Fin.sum_univ_succ]
  have hQ0 : queriedCond (fun x => (ω x).1) (k' + 1) (π ⟨0, Fintype.card_pos⟩) π := by
    refine ⟨Finset.mem_insert_self _ _, ?_⟩
    rw [π.symm_apply_apply, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
      fun j hj => Fin.not_lt_zero j (Finset.mem_filter.mp hj).2.1)]
    exact Nat.succ_pos k'
  have hcast0 : (finCongr hLen) 0 = (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card C)) := rfl
  simp only [Equiv.trans_apply, hcast0, hQ0, ↓reduceIte, detExtract]
  split_ifs with hc0
  · rw [detScan_cost_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hjLt : j.val + 1 < Fintype.card C := by omega
    have hcastS : (finCongr hLen) j.succ = ⟨j.val + 1, hjLt⟩ := rfl
    have hGet : (List.ofFn π).tail[j.val] = π ⟨j.val + 1, hjLt⟩ := by
      rw [List.getElem_tail, List.getElem_ofFn]
    have hHead : List.ofFn π = π ⟨0, Fintype.card_pos⟩ :: (List.ofFn π).tail := by
      have hne : List.ofFn π ≠ [] := by
        simp only [ne_eq, List.ofFn_eq_nil_iff]
        exact Fintype.card_pos.ne'
      exact ((List.cons_head_tail hne).symm).trans (by
        rw [List.head_eq_getElem, List.getElem_ofFn])
    have hTake : ((List.ofFn π).tail.take j.val).countP (fun c => (ω c).1) + 1 =
        (Finset.univ.filter fun l : Fin (Fintype.card C) =>
          l < ⟨j.val + 1, hjLt⟩ ∧
            π l ∈ insert (π ⟨j.val + 1, hjLt⟩)
              (Finset.univ.filter fun x => (ω x).1 = true)).card := by
      have h1 : ((List.ofFn π).take (j.val + 1)).countP (fun c => (ω c).1) =
          ((List.ofFn π).tail.take j.val).countP (fun c => (ω c).1) + 1 :=
        (congrArg (fun l => (l.take (j.val + 1)).countP (fun c => (ω c).1)) hHead).trans (by
          simp only [List.take_succ_cons, List.countP_cons, hc0, ↓reduceIte])
      rw [← h1, countP_take_ofFn_eq_card π (fun c => (ω c).1) (j.val + 1) hjLt.le]
      exact congrArg Finset.card (Finset.ext fun l => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Finset.mem_insert]
        exact ⟨fun ⟨hl, hT⟩ => ⟨hl, Or.inr hT⟩, fun ⟨hl, h⟩ =>
          ⟨hl, h.resolve_left fun hEq => hl.ne (congrArg Fin.val (π.injective hEq))⟩⟩)
    have hQiff : queriedCond (fun x => (ω x).1) (k' + 1) (π ⟨j.val + 1, hjLt⟩) π ↔
        ((List.ofFn π).tail.take j.val).countP (fun c => (ω c).1) < k' := by
      dsimp only [queriedCond]
      rw [π.symm_apply_apply, ← hTake]
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, hc0, or_true,
        true_and, Nat.add_lt_add_iff_right]
    rw [hGet]
    exact if_congr (by simpa only [hcastS] using hQiff.symm) (by rw [hcastS]) rfl
  · symm
    refine Nat.add_eq_left.mpr (Finset.sum_eq_zero fun j _ => ite_eq_right_iff.mpr fun hQ => ?_)
    have h0 := hQ.1
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at h0
    rcases h0 with hEq | hT
    · exact absurd (congrArg Fin.val (π.injective hEq)) (Nat.zero_ne_add_one j.val)
    · exact absurd hT hc0

private theorem swap_mem_S_iff {C : Type} [DecidableEq C] (S : Finset C) {c x : C}
    (hcS : c ∈ S) (hx : x ∈ S) (y : C) : Equiv.swap c x y ∈ S ↔ y ∈ S := by
  by_cases h1 : y = c
  · simp only [h1, Equiv.swap_apply_left, hx, hcS]
  · by_cases h2 : y = x
    · simp only [h2, Equiv.swap_apply_right, hcS, hx]
    · simp only [Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem card_filter_lt_card_le {N : ℕ} (A : Finset (Fin N)) (k : ℕ) :
    (A.filter fun j => (A.filter fun l => l < j).card < k).card ≤ k := by
  let f : Fin N → ℕ := fun j => (A.filter fun l => l < j).card
  have hmono : StrictMonoOn f A := fun a ha b _ hab =>
    Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun l hl => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hl).1, lt_trans (Finset.mem_filter.mp hl).2 hab⟩).mpr
      ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩, fun h => lt_irrefl a (Finset.mem_filter.mp h).2⟩
  exact (Finset.card_le_card_of_injOn f
    (fun _ hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (hmono.injOn.mono (Finset.filter_subset _ _))).trans_eq (Finset.card_range k)

private theorem queriedCond_swap_iff {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    (good : C → Bool) (k : ℕ) (c : C) (π : Fin (Fintype.card C) ≃ C)
    (x : C) (hx : x ∈ insert c (Finset.univ.filter fun y => good y = true)) :
    let S := insert c (Finset.univ.filter fun y => good y = true)
    let A := Finset.univ.filter fun j : Fin (Fintype.card C) => π j ∈ S
    queriedCond good k c (π.trans (Equiv.swap c x)) ↔
      π ⟨0, Fintype.card_pos⟩ ∈ S ∧ (A.filter fun l => l < π.symm x).card < k := by
  intro S A
  have hcS : c ∈ S := Finset.mem_insert_self c _
  have hSymm : (π.trans (Equiv.swap c x)).symm c = π.symm x := by
    rw [Equiv.symm_trans_apply]
    exact congrArg π.symm ((Equiv.symm_apply_eq _).mpr (Equiv.swap_apply_right c x).symm)
  have hA : (Finset.univ.filter fun j : Fin (Fintype.card C) =>
      j < (π.trans (Equiv.swap c x)).symm c ∧ (π.trans (Equiv.swap c x)) j ∈ S) =
      A.filter fun j => j < π.symm x := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hSymm, A, Equiv.trans_apply,
      swap_mem_S_iff S hcS hx]
    exact and_comm
  dsimp only [queriedCond]
  rw [Equiv.trans_apply, swap_mem_S_iff S hcS hx, hA]

private theorem card_filter_queriedCond_le {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    (good : C → Bool) (k : ℕ) (c : C) :
    Fintype.card C * (Finset.univ.filter fun π : Fin (Fintype.card C) ≃ C =>
        queriedCond good k c π).card ≤
      k * Fintype.card (Fin (Fintype.card C) ≃ C) := by
  classical
  let N := Fintype.card C
  let i0 : Fin N := ⟨0, Fintype.card_pos⟩
  let S : Finset C := insert c (Finset.univ.filter fun x => good x = true)
  have hcS : c ∈ S := Finset.mem_insert_self c _
  let cntQ := (Finset.univ.filter fun π : Fin N ≃ C => queriedCond good k c π).card
  let fiberC := (Finset.univ.filter fun π : Fin N ≃ C => π i0 = c).card
  have hFiberEq (x : C) : (Finset.univ.filter fun π : Fin N ≃ C => π i0 = x).card = fiberC :=
    Finset.card_equiv (Equiv.equivCongr (Equiv.refl _) (Equiv.swap x c)) fun π => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.equivCongr_apply_apply,
        Equiv.refl_symm, Equiv.refl_apply]
      exact ⟨fun h => by rw [h, Equiv.swap_apply_left], fun h => by
        simpa only [Equiv.swap_apply_right, Equiv.swap_apply_self] using
          congrArg (Equiv.swap x c) h⟩
  have hSwap (x : C) : (Finset.univ.filter fun π : Fin N ≃ C =>
      queriedCond good k c (π.trans (Equiv.swap c x))).card = cntQ :=
    Finset.card_equiv (Equiv.equivCongr (Equiv.refl _) (Equiv.swap c x)) fun π => by
      have heq : (Equiv.equivCongr (Equiv.refl (Fin N)) (Equiv.swap c x)) π =
          π.trans (Equiv.swap c x) := Equiv.ext fun _ => rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq]
  have hFiberCard (T : Finset C) :
      (Finset.univ.filter fun π : Fin N ≃ C => π i0 ∈ T).card = T.card * fiberC := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun π : Fin N ≃ C => π i0 ∈ T)
      (f := fun π : Fin N ≃ C => π i0) (t := T) (fun _ hπ => (Finset.mem_filter.mp hπ).2)]
    exact (Finset.sum_congr rfl fun x hx => (congrArg Finset.card (Finset.ext fun π => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hx, h⟩⟩)).trans (hFiberEq x)).trans
      (by simp only [Finset.sum_const, smul_eq_mul])
  have hInner (π : Fin N ≃ C) (h0 : π i0 ∈ S) :
      (∑ x ∈ S, if queriedCond good k c (π.trans (Equiv.swap c x)) then 1 else 0) ≤ k := by
    let A := Finset.univ.filter fun j : Fin N => π j ∈ S
    refine (le_of_eq ?_).trans (card_filter_lt_card_le A k)
    rw [Finset.card_filter]
    exact Finset.sum_bij (fun x _ => π.symm x)
      (fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Equiv.apply_symm_apply]⟩)
      (fun _ _ _ _ h => π.symm.injective h)
      (fun j hj => ⟨π j, (Finset.mem_filter.mp hj).2, π.symm_apply_apply j⟩)
      fun x hx => if_congr ((queriedCond_swap_iff good k c π x hx).trans (and_iff_right h0)) rfl rfl
  have hDouble : S.card * cntQ ≤ S.card * fiberC * k := by
    rw [← hFiberCard S, show S.card * cntQ = ∑ π : Fin N ≃ C,
        ∑ x ∈ S, if queriedCond good k c (π.trans (Equiv.swap c x)) then 1 else 0 from by
      rw [Finset.sum_comm]
      exact (Finset.sum_const cntQ).symm.trans (Finset.sum_congr rfl fun x _ => by
        rw [← hSwap x, Finset.card_filter]),
      ← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.filter fun π : Fin N ≃ C => π i0 ∈ S)) fun π _ hNot =>
        Finset.sum_eq_zero fun x hx => ite_eq_right_iff.mpr fun hQ => absurd
          (Finset.mem_filter.mpr ⟨Finset.mem_univ π,
            (swap_mem_S_iff S hcS hx (π i0)).mp (hQ : queriedCond good k c _).1⟩) hNot]
    exact (Finset.sum_le_sum fun π hπ => hInner π (Finset.mem_filter.mp hπ).2).trans_eq
      (by simp only [Finset.sum_const, smul_eq_mul])
  have hCancel : cntQ ≤ fiberC * k :=
    Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc] using hDouble)
      (Finset.card_pos.mpr ⟨c, hcS⟩)
  rw [show Fintype.card (Fin N ≃ C) = N * fiberC by
    simpa only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] using hFiberCard Finset.univ]
  calc N * cntQ ≤ N * (fiberC * k) := Nat.mul_le_mul_left N hCancel
    _ = k * (N * fiberC) := by ring

/-! ## 2. Single-Round and Multi-Round Expected-Run Bounds (`E[runs] ≤ ks.prod`) -/

/-- Single-round expected call cost of `detExtract k` over uniform permutations `π` is at most
`(k / |C|) · ∑ c, (ω c).2` (holds for all `k : ℕ`, including `k = 0`). -/
theorem detExtract_expected_runs_ennreal_le {C : Type} [Fintype C] [Nonempty C]
    [DecidableEq C] {M : ℕ} (k : ℕ) (ω : C → Bool × Fin (M + 1)) :
    (∑ π : Fin (Fintype.card C) ≃ C,
      (@PMF.uniformOfFintype (Fin (Fintype.card C) ≃ C) _
        ⟨(Fintype.equivFin C).symm⟩ π) * ((detExtract k ω π).2 : ℝ≥0∞)) ≤
      ((k : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞)) * ∑ c : C, ((ω c).2.val : ℝ≥0∞) := by
  classical
  cases k with
  | zero =>
    simp only [detExtract, Nat.cast_zero, mul_zero, Finset.sum_const_zero, zero_le]
  | succ k' =>
    let N := Fintype.card C
    have hNon : Nonempty (Fin N ≃ C) := ⟨(Fintype.equivFin C).symm⟩
    have hStep : ∀ π : Fin N ≃ C, ((detExtract (k' + 1) ω π).2 : ℝ≥0∞) =
        ∑ c : C, if queriedCond (fun x => (ω x).1) (k' + 1) c π then
          ((ω c).2.val : ℝ≥0∞) else 0 := fun π => by
      rw [detExtract_cost_eq_sum_queried, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ => by simp only [Nat.cast_ite, Nat.cast_zero]
    simp_rw [hStep, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    simp_rw [mul_ite, mul_zero, ← Finset.sum_filter, Probability.PMF.uniformOfFintype_apply,
      Finset.sum_const, nsmul_eq_mul]
    rw [← mul_assoc, mul_comm _ (((ω c).2.val : ℝ≥0∞)), mul_comm (((k' + 1 : ℕ) : ℝ≥0∞) / _)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [← div_eq_mul_inv, ENNReal.div_le_iff_le_mul
      (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _)),
      div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
      (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _))]
    exact_mod_cast by
      simpa only [Nat.mul_comm] using card_filter_queriedCond_le (fun x => (ω x).1) (k' + 1) c

/-- Summability of run counts under `treeExtract` (immediate from the hard `maxExtractRuns rs`
cap). -/
theorem summable_treeExtract_runs {Resp : Type} {rs : List RoundSpec} {ks : List ℕ}
    (hLen : ks.length = rs.length) (P : InteractiveProver Resp rs)
    (check : AllMsgs rs → AllChals rs → Resp → Bool) :
    Summable fun out : Option (TranscriptTree Resp rs ks) × ℕ =>
      (treeExtract hLen P check out).toReal * (out.2 : ℝ) := by
  refine ((Probability.PMF.summable_toReal (treeExtract hLen P check)).mul_right
    (maxExtractRuns rs : ℝ)).of_nonneg_of_le
    (fun _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) fun out => ?_
  by_cases hMem : out ∈ (treeExtract hLen P check).support
  · exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast treeExtract_cost_le hMem) ENNReal.toReal_nonneg
  · rw [((treeExtract hLen P check).apply_eq_zero_iff out).mpr hMem,
      ENNReal.toReal_zero, zero_mul, zero_mul]

/-- **Unconditional expected-run bound in `ℝ≥0∞`** (step toward #12979 / [AFK2022], *J. Cryptol.*
36:36 (2023) open-access extended version, Section 6.1 Proposition 2 at `Q = 0`, printed/PDF
pp. 32-34, and Section 6.2, pp. 34-35): for any multi-round prover `P`, the expected number of
base-leaf calls made by `treeExtract` is at most `ks.prod`. -/
theorem treeExtract_expected_runs_ennreal_le {Resp : Type} :
    ∀ {rs : List RoundSpec} {ks : List ℕ} (hLen : ks.length = rs.length)
      (P : InteractiveProver Resp rs) (check : AllMsgs rs → AllChals rs → Resp → Bool),
      ∑' out : Option (TranscriptTree Resp rs ks) × ℕ,
        treeExtract hLen P check out * (out.2 : ℝ≥0∞) ≤ (ks.prod : ℝ≥0∞)
  | [], [], _, .done resp, check => by
    rw [treeExtract_done, Probability.PMF.tsum_map_mul, List.prod_nil, Nat.cast_one]
    exact (tsum_le_tsum fun _ => by
      split_ifs <;> simp only [Nat.cast_one, mul_one, le_refl]).trans_eq resp.tsum_coe
  | hd :: _, 0 :: _, hLen, .step _ first _, _ => by
    rw [treeExtract_zero, Probability.PMF.tsum_map_mul]
    simp only [Nat.cast_zero, mul_zero, tsum_zero, List.prod_cons, zero_mul, le_refl]
  | hd :: tl, (k' + 1) :: rest, hLen, .step State first next, check => by
    classical
    let M := maxExtractRuns tl
    let N := Fintype.card hd.Chal
    have hNon : Nonempty (Fin N ≃ hd.Chal) := ⟨(Fintype.equivFin hd.Chal).symm⟩
    let pSubFn : (hd.Msg × State) → ∀ _ : hd.Chal, PMF (Bool × Fin (M + 1)) := fun p c =>
      (treeExtract (Nat.succ.inj hLen) (next p.2 c)
        fun ms cs r => check (p.1, ms) (c, cs) r).map (summary M)
    have hMapRuns : ∑' out : Option (TranscriptTree Resp (hd :: tl) ((k' + 1) :: rest)) × ℕ,
        treeExtract hLen (.step State first next) check out * (out.2 : ℝ≥0∞) =
      ∑' x : Bool × ℕ, ((treeExtract hLen (.step State first next) check).map
        fun out => (out.1.isSome, out.2)) x * (x.2 : ℝ≥0∞) :=
      (Probability.PMF.tsum_map_mul (treeExtract hLen (.step State first next) check)
        (fun out => (out.1.isSome, out.2)) (fun x => (x.2 : ℝ≥0∞))).symm
    rw [hMapRuns, treeExtract_round_map_eq_detExtract (Nat.succ.inj hLen) first next check,
      Probability.PMF.tsum_bind_mul, List.prod_cons, Nat.cast_mul]
    refine (tsum_le_tsum fun p => mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq
      (by rw [ENNReal.tsum_mul_right, first.tsum_coe, one_mul])
    rw [Probability.PMF.tsum_bind_mul]
    simp_rw [Probability.PMF.tsum_map_mul, tsum_fintype]
    calc ∑ ω, Probability.PMF.pi (pSubFn p) ω *
            ∑ π, (@PMF.uniformOfFintype (Fin N ≃ hd.Chal) _ hNon π) *
              ((detExtract (k' + 1) ω π).2 : ℝ≥0∞)
        ≤ ∑ ω, Probability.PMF.pi (pSubFn p) ω *
            ((((k' + 1 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) * ∑ c : hd.Chal, ((ω c).2.val : ℝ≥0∞)) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (detExtract_expected_runs_ennreal_le (k' + 1) ω) zero_le
      _ = (((k' + 1 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) *
            ∑ c : hd.Chal, ∑ a : Bool × Fin (M + 1), pSubFn p c a * (a.2.val : ℝ≥0∞) := by
          simp_rw [mul_left_comm _ (((k' + 1 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)), ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => by
            rw [← tsum_fintype (L := .unconditional _), ← tsum_fintype (L := .unconditional _),
              ← Probability.PMF.tsum_map_mul (Probability.PMF.pi (pSubFn p))
                (fun ω => ω c) (fun a => (a.2.val : ℝ≥0∞)),
              Probability.PMF.pi_map_eval]
      _ ≤ (((k' + 1 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) * ∑ _ : hd.Chal, (rest.prod : ℝ≥0∞) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) zero_le
          rw [← tsum_fintype (L := .unconditional _), Probability.PMF.tsum_map_mul]
          refine (tsum_le_tsum fun out =>
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.min_le_left _ _)) zero_le).trans
            (treeExtract_expected_runs_ennreal_le (Nat.succ.inj hLen) (next p.2 c)
              fun ms cs r => check (p.1, ms) (c, cs) r)
      _ = ((k' + 1 : ℕ) : ℝ≥0∞) * (rest.prod : ℝ≥0∞) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← mul_assoc, ENNReal.div_mul_cancel
            (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]

/-- **Unconditional expected-run bound in `ℝ`** (step toward #12979 / [AFK2022], *J. Cryptol.*
36:36 (2023) open-access extended version, Section 6.1 Proposition 2 at `Q = 0`, printed/PDF
pp. 32-34, and Section 6.2, pp. 34-35): for any multi-round prover `P`, the expected number of
base-leaf calls made by `treeExtract` is at most `K = ks.prod`. -/
theorem treeExtract_expected_runs_le {Resp : Type}
    {rs : List RoundSpec} {ks : List ℕ} (hLen : ks.length = rs.length)
    (P : InteractiveProver Resp rs) (check : AllMsgs rs → AllChals rs → Resp → Bool) :
    ∑' out : Option (TranscriptTree Resp rs ks) × ℕ,
      (treeExtract hLen P check out).toReal * (out.2 : ℝ) ≤ (ks.prod : ℝ) := by
  have hNonneg : ∀ out : Option (TranscriptTree Resp rs ks) × ℕ,
      0 ≤ (treeExtract hLen P check out).toReal * (out.2 : ℝ) := fun _ =>
    mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hOfR : ENNReal.ofReal (∑' out : Option (TranscriptTree Resp rs ks) × ℕ,
      (treeExtract hLen P check out).toReal * (out.2 : ℝ)) ≤ (ks.prod : ℝ≥0∞) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hNonneg (summable_treeExtract_runs hLen P check)]
    refine (le_of_eq (tsum_congr fun out => ?_)).trans
      (treeExtract_expected_runs_ennreal_le hLen P check)
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
      ENNReal.ofReal_natCast]
  rwa [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at hOfR

end Cslib.Crypto.Protocols.TreeSpecialSound
