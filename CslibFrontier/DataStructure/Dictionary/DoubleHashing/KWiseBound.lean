/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.DoubleHashing.Basic
public import CslibFrontier.Probability.KWiseIndependent
import CslibFrontier.DataStructure.Dictionary.DoubleHashing.BFSWitness
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Data.Nat.OddMulMod
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Probability.KWiseIndependent.Restriction
import CslibFrontier.Probability.PMF.UniformBound
import Mathlib.Data.Sym.Card

/-!
# `(2 * L + 1)`-Wise Independent Probe-Count Bound for Odd-Stride Double Hashing

Bounds expected probes (`≤ 2`) for power-of-two odd-stride double hashing `oddStridePerm` under
`(2 * maxProbeCutoff n_max + 1)`-wise independent hash families ([SchmidtSiegel1990], Theorem 1
and Appendix A, Lemma A), combining `Nat.card_odd_mul_mod_eq_le`, a `Sym`-indexed union bound over
BFS dependency witnesses, and `probeCount_le_sum_hasBFSWitness`.

## Main results

* `Cslib.DataStructure.Dictionary.DoubleHashing.sum_probeCount_oddStride_le_of_kWiseIndependent`:
  seed-sum probe-count bound `≤ 2 * Fintype.card (Θ₁ × Θ₂)`.
* `Cslib.DataStructure.Dictionary.DoubleHashing.expect_probeCount_oddStride_of_kWiseIndependent`:
  expected probe count `≤ 2` under `PMF.uniformOfFintype (Θ₁ × Θ₂)`.
-/

public section

namespace Cslib.DataStructure.Dictionary.DoubleHashing

open Cslib.DataStructure.Dictionary.UniformProbing
open Cslib.Probability
open scoped BigOperators ENNReal

section WitnessCounting

private abbrev HashPair (M : ℕ) : Type := Fin (2 ^ M) × Fin (2 ^ (M - 1))

private noncomputable abbrev oddProbe (M : ℕ) (ps : HashPair M) (i : ℕ) : Fin (2 ^ M) :=
  probeAt (Nat.two_pow_pos M) (oddStridePermOfPair M ps.1 ps.2) i

private noncomputable abbrev tuplePerm (M : ℕ) {n : ℕ} (ps : Fin n → HashPair M) (i : Fin n) :
    Equiv.Perm (Fin (2 ^ M)) :=
  oddStridePermOfPair M (ps i).1 (ps i).2

open Classical in
private noncomputable def stepFiber (M w : ℕ) (q : List (Fin (2 ^ M))) (slot_b : Fin (2 ^ M))
    (d : ℕ) : Finset (HashPair M) :=
  Finset.univ.filter fun ps =>
    bfsStep (Nat.two_pow_pos M) w q slot_b d (oddStridePermOfPair M ps.1 ps.2)

private theorem card_filter_prod_oddProbe_le (M : ℕ) {F : Finset (HashPair M)}
    {S : Finset (Fin (2 ^ (M - 1)))} (d : ℕ) (slot : Fin (2 ^ M))
    (hF : ∀ ps ∈ F, ps.2 ∈ S ∧ oddProbe M ps d = slot) : F.card ≤ S.card := by
  refine Finset.card_le_card_of_injOn Prod.snd (fun ps hps => (hF ps hps).1) ?_
  rintro ⟨p₁, s₁⟩ h₁ ⟨p₂, s₂⟩ h₂ (rfl : s₁ = s₂)
  have heq := (hF _ h₁).2.trans (hF _ h₂).2.symm
  simp only [oddProbe, probeAt, oddStridePermOfPair_apply, oddStrideSeq, Fin.ext_iff] at heq
  exact Prod.ext (Fin.ext ((Nat.ModEq.add_right_cancel' _ heq).eq_of_lt_of_lt p₁.isLt p₂.isLt)) rfl

private theorem card_filter_two_probes_eq_le (M : ℕ) {j₁ k_b : ℕ} (hjk : j₁ < k_b)
    (hkb : k_b < 2 ^ M) (slot₁ slot₂ : Fin (2 ^ M)) :
    (Finset.univ.filter fun ps : HashPair M =>
      oddProbe M ps j₁ = slot₁ ∧ oddProbe M ps k_b = slot₂).card ≤ k_b - j₁ := by
  refine (card_filter_prod_oddProbe_le M k_b slot₂
    (S := Finset.univ.filter fun s : Fin (2 ^ (M - 1)) =>
      ((k_b - j₁) * (2 * s.val + 1)) % 2 ^ M = (slot₂.val + 2 ^ M - slot₁.val) % 2 ^ M)
    fun ⟨p, s⟩ hps => ?_).trans (Nat.card_odd_mul_mod_eq_le M _ _ (by omega))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hps ⊢
  have hmod {idx} (hidx : idx < 2 ^ M) {sl : Fin (2 ^ M)} (h : oddProbe M (p, s) idx = sl) :
      p.val + idx * (2 * s.val + 1) ≡ sl.val [MOD 2 ^ M] := by
    simpa [oddProbe, probeAt_eq_of_lt (Nat.two_pow_pos M) _ hidx, oddStrideSeq, Fin.ext_iff,
      Nat.ModEq, Nat.mod_eq_of_lt sl.isLt] using h
  refine ⟨(hmod (hjk.trans hkb) hps.1).add_left_cancel ?_, hps.2⟩
  calc p.val + j₁ * (2 * s.val + 1) + (k_b - j₁) * (2 * s.val + 1)
      = p.val + k_b * (2 * s.val + 1) := by
        rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' hjk.le]
    _ ≡ slot₂.val + 2 ^ M [MOD 2 ^ M] := (hmod hkb hps.2).trans Nat.add_modEq_right.symm
    _ = slot₁.val + (slot₂.val + 2 ^ M - slot₁.val) := by have := slot₁.isLt; omega

private theorem card_stepFiber_le (M : ℕ) {w : ℕ} (hw : w ≤ 2 ^ M) (q : List (Fin (2 ^ M)))
    (hq : q.toFinset.card ≤ w) (slot_b : Fin (2 ^ M)) (d : ℕ) :
    (stepFiber M w q slot_b d).card ≤ 2 ^ (M - 1) + w ^ 4 := by
  classical
  let F₁ : Finset (HashPair M) := Finset.univ.filter (oddProbe M · d = slot_b)
  let P (k_b j₁ : Fin w) (slot₁ : Fin (2 ^ M)) : Finset (HashPair M) :=
    Finset.univ.filter fun ps =>
      j₁.val < k_b.val ∧ oddProbe M ps j₁.val = slot₁ ∧ oddProbe M ps k_b.val = slot_b
  have hsub : stepFiber M w q slot_b d ⊆ F₁ ∪ Finset.univ.biUnion fun k_b =>
      Finset.univ.biUnion fun j₁ => q.toFinset.biUnion (P k_b j₁) := by
    intro ps hps
    rw [stepFiber, Finset.mem_filter] at hps
    simp only [bfsStep, F₁, P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion] at hps ⊢
    exact hps.imp_right fun ⟨k_b, j₁, hlt, hmem, heq⟩ => ⟨k_b, j₁, _, hmem, hlt, rfl, heq⟩
  have hF₁ : F₁.card ≤ 2 ^ (M - 1) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      card_filter_prod_oddProbe_le M d slot_b (S := Finset.univ) fun ps hps =>
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hps).2⟩
  have hP (k_b j₁ : Fin w) (slot₁ : Fin (2 ^ M)) : (P k_b j₁ slot₁).card ≤ w := by
    by_cases hlt : j₁.val < k_b.val
    · simp only [P, hlt, true_and]
      exact (card_filter_two_probes_eq_le M hlt (k_b.isLt.trans_le hw) slot₁ slot_b).trans
        ((Nat.sub_le _ _).trans k_b.isLt.le)
    · simp [P, mt Fin.val_fin_lt.mpr hlt]
  calc (stepFiber M w q slot_b d).card
      ≤ F₁.card + _ := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    _ ≤ 2 ^ (M - 1) + Fintype.card (Fin w) * (Fintype.card (Fin w) * (q.toFinset.card * w)) :=
        Nat.add_le_add hF₁ (Finset.card_biUnion_le_card_mul _ _ _ fun k_b _ =>
          Finset.card_biUnion_le_card_mul _ _ _ fun j₁ _ =>
            Finset.card_biUnion_le_card_mul _ _ _ fun slot₁ _ => hP k_b j₁ slot₁)
    _ ≤ 2 ^ (M - 1) + w * (w * (w * w)) := by
        rw [Fintype.card_fin]
        gcongr
    _ = 2 ^ (M - 1) + w ^ 4 := by ring

private noncomputable def validTuples (M w : ℕ) (h : Fin (w + 1) → ℕ) :
    (b : ℕ) → b ≤ w → Finset (Fin (b + 1) → HashPair M)
  | 0, _ => Finset.univ
  | b + 1, hb =>
      (validTuples M w h b (Nat.le_of_succ_le hb)).biUnion fun ps =>
        let q := bfsQueue (Nat.two_pow_pos M) w h b (Nat.le_of_succ_le hb) (tuplePerm M ps)
        (stepFiber M w q (q.getD b ⟨0, Nat.two_pow_pos M⟩) (h ⟨b + 1, Nat.succ_lt_succ hb⟩)).image
          (Fin.snoc (α := fun _ => HashPair M) ps)

private theorem card_validTuples_le (M : ℕ) {w : ℕ} (hw : w ≤ 2 ^ M) (h : Fin (w + 1) → ℕ)
    (hsum : ∑ a : Fin (w + 1), h a = w) :
    ∀ (b : ℕ) (hb : b ≤ w),
      (validTuples M w h b hb).card ≤ (2 ^ M * 2 ^ (M - 1)) * (2 ^ (M - 1) + w ^ 4) ^ b
  | 0, _ => by simp [validTuples, Fintype.card_pi]
  | b + 1, hb => by
      have ih := card_validTuples_le M hw h hsum b (Nat.le_of_succ_le hb)
      calc (validTuples M w h (b + 1) hb).card
          ≤ (validTuples M w h b (Nat.le_of_succ_le hb)).card * (2 ^ (M - 1) + w ^ 4) :=
            Finset.card_biUnion_le_card_mul _ _ _ fun ps _ =>
              Finset.card_image_le.trans <| card_stepFiber_le M hw _
                ((card_toFinset_bfsQueue_le (Nat.two_pow_pos M) w h (Nat.le_of_succ_le hb)
                  (tuplePerm M ps)).trans_eq hsum) _ _
        _ ≤ (2 ^ M * 2 ^ (M - 1)) * (2 ^ (M - 1) + w ^ 4) ^ (b + 1) := by
            rw [pow_succ (2 ^ (M - 1) + w ^ 4), ← mul_assoc]
            gcongr

private theorem mem_validTuples_of_bfsWitnessFor {U M w : ℕ} {x₀ : Fin U} {h : Fin (w + 1) → ℕ}
    {x : Fin w → Fin U} {p : Fin U → Fin (2 ^ M)} {s : Fin U → Fin (2 ^ (M - 1))}
    (hev : bfsWitnessFor (Nat.two_pow_pos M) (oddStridePerm p s) x₀ w h x) :
    let f : Fin (w + 1) → HashPair M := fun a => (p (Fin.cases x₀ x a), s (Fin.cases x₀ x a))
    ∀ (b : ℕ) (hb : b ≤ w), (fun i : Fin (b + 1) => f (i.castLE (Nat.succ_le_succ hb))) ∈
      validTuples M w h b hb := by
  classical
  have hperm (u : Fin U) : oddStridePerm p s u = oddStridePermOfPair M (p u) (s u) :=
    Equiv.ext fun _ => by simp
  intro f b hb
  induction b with
  | zero => exact Finset.mem_univ _
  | succ b ih =>
    have hbw := Nat.le_of_succ_le hb
    refine Finset.mem_biUnion.mpr ⟨_, ih hbw, Finset.mem_image.mpr
      ⟨f ⟨b + 1, Nat.succ_lt_succ hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩⟩
    · rw [show tuplePerm M (fun i : Fin (b + 1) => f (i.castLE (Nat.succ_le_succ hbw))) =
          fun i => oddStridePerm p s (Fin.cases x₀ x (i.castLE (Nat.succ_le_succ hbw))) from
          funext fun _ => (hperm _).symm, ← hperm]
      exact hev ⟨b, hb⟩
    · funext i
      cases i using Fin.lastCases
      · exact Fin.snoc_last _ _
      · simp

open scoped Classical in
private theorem card_filter_bfsWitnessFor_le
    {Θ₁ Θ₂ : Type*} [Fintype Θ₁] [Fintype Θ₂] {U M k w : ℕ}
    {h₁ : Θ₁ → Fin U → Fin (2 ^ M)} {h₂ : Θ₂ → Fin U → Fin (2 ^ (M - 1))}
    (hh₁ : IsKWiseIndependentHash k h₁) (hh₂ : IsKWiseIndependentHash k h₂)
    (hwk : w + 1 ≤ k) (hwM : w ≤ 2 ^ M) (x₀ : Fin U) (h : Fin (w + 1) → ℕ)
    (hsum : ∑ a : Fin (w + 1), h a = w) (x : Fin w → Fin U) (hx : Function.Injective x)
    (hne : ∀ b : Fin w, x b ≠ x₀) :
    (Finset.univ.filter fun θ : Θ₁ × Θ₂ =>
      bfsWitnessFor (Nat.two_pow_pos M) (oddStridePerm (h₁ θ.1) (h₂ θ.2)) x₀ w h x).card *
      (2 ^ M * 2 ^ (M - 1)) ^ w ≤ (2 ^ (M - 1) + w ^ 4) ^ w * Fintype.card (Θ₁ × Θ₂) := by
  let xExt : Fin (w + 1) → Fin U := Fin.cases x₀ x
  have hxExt : Function.Injective xExt := Fin.cons_injective_iff.mpr ⟨fun ⟨b, hb⟩ => hne b hb, hx⟩
  have : Nonempty (Fin (2 ^ M)) := ⟨⟨0, Nat.two_pow_pos M⟩⟩
  have : Nonempty (Fin (2 ^ (M - 1))) := ⟨⟨0, Nat.two_pow_pos (M - 1)⟩⟩
  let V := validTuples M w h w le_rfl
  let evalSeed (θ : Θ₁ × Θ₂) : Fin (w + 1) → HashPair M :=
    fun a => (h₁ θ.1 (xExt a), h₂ θ.2 (xExt a))
  let F (ps : Fin (w + 1) → HashPair M) : Finset (Θ₁ × Θ₂) := Finset.univ.filter (evalSeed · = ps)
  set S_ev := Finset.univ.filter fun θ : Θ₁ × Θ₂ =>
    bfsWitnessFor (Nat.two_pow_pos M) (oddStridePerm (h₁ θ.1) (h₂ θ.2)) x₀ w h x
  have hsub : S_ev ⊆ V.biUnion F := fun θ hθ => Finset.mem_biUnion.mpr ⟨evalSeed θ,
    mem_validTuples_of_bfsWitnessFor (Finset.mem_filter.mp hθ).2 w le_rfl,
    Finset.mem_filter.mpr ⟨Finset.mem_univ θ, rfl⟩⟩
  have hF_eq (ps : Fin (w + 1) → HashPair M) :
      (F ps).card * (2 ^ M * 2 ^ (M - 1)) ^ (w + 1) = Fintype.card (Θ₁ × Θ₂) := by
    have hprod : F ps =
        (Finset.univ.filter fun θ₁ => (fun a => h₁ θ₁ (xExt a)) = fun a => (ps a).1) ×ˢ
        (Finset.univ.filter fun θ₂ => (fun a => h₂ θ₂ (xExt a)) = fun a => (ps a).2) := by
      ext ⟨θ₁, θ₂⟩
      simp [F, evalSeed, funext_iff, Prod.ext_iff, forall_and]
    have h1 := (hh₁.comp hxExt).card_filter_eq_of_card_le (by simpa using hwk) fun a => (ps a).1
    have h2 := (hh₂.comp hxExt).card_filter_eq_of_card_le (by simpa using hwk) fun a => (ps a).2
    simp only [Fintype.card_fin] at h1 h2
    rw [hprod, Finset.card_product, mul_pow, Fintype.card_prod, ← h1, ← h2]
    ring
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (Nat.two_pow_pos M) (Nat.two_pow_pos (M - 1)))
  calc 2 ^ M * 2 ^ (M - 1) * (S_ev.card * (2 ^ M * 2 ^ (M - 1)) ^ w)
      = S_ev.card * (2 ^ M * 2 ^ (M - 1)) ^ (w + 1) := by ring
    _ ≤ (∑ ps ∈ V, (F ps).card) * (2 ^ M * 2 ^ (M - 1)) ^ (w + 1) :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = V.card * Fintype.card (Θ₁ × Θ₂) := by
        simp only [Finset.sum_mul, hF_eq, Finset.sum_const, smul_eq_mul]
    _ ≤ ((2 ^ M * 2 ^ (M - 1)) * (2 ^ (M - 1) + w ^ 4) ^ w) * Fintype.card (Θ₁ × Θ₂) :=
        Nat.mul_le_mul_right _ (card_validTuples_le M hwM h hsum w le_rfl)
    _ = _ := by ring

private theorem card_sym_le_four_pow (w : ℕ) : Fintype.card (Sym (Fin (w + 1)) w) ≤ 4 ^ w := by
  calc Fintype.card (Sym (Fin (w + 1)) w)
      = (2 * w).choose w := by
        rw [Sym.card_sym_eq_choose, Fintype.card_fin, show w + 1 + w - 1 = 2 * w by omega]
    _ ≤ 2 ^ (2 * w) := Nat.choose_le_two_pow _ _
    _ = 4 ^ w := pow_mul 2 2 w

open scoped Classical in
private theorem four_pow_mul_card_hasBFSWitness_le
    {Θ₁ Θ₂ : Type*} [Fintype Θ₁] [Fintype Θ₂] {U M n_max k w : ℕ}
    {h₁ : Θ₁ → Fin U → Fin (2 ^ M)} {h₂ : Θ₂ → Fin U → Fin (2 ^ (M - 1))}
    (hh₁ : IsKWiseIndependentHash k h₁) (hh₂ : IsKWiseIndependentHash k h₂)
    (hM : 1 ≤ M) (hload : 32 * n_max ≤ 2 ^ M) (hw4 : 2 * w ^ 4 ≤ 2 ^ M)
    (hwk : w + 1 ≤ k) {D : Finset (Fin U)} (hD : D.card ≤ n_max) (x₀ : Fin U) :
    4 ^ w * (Finset.univ.filter fun θ : Θ₁ × Θ₂ =>
      HasBFSWitness (Nat.two_pow_pos M) (oddStridePerm (h₁ θ.1) (h₂ θ.2)) D x₀ w).card ≤
      Fintype.card (Θ₁ × Θ₂) := by
  have hwM : w ≤ 2 ^ M := (Nat.le_self_pow (n := 4) (by norm_num) w).trans (by omega)
  let X_set : Finset (Fin w → Fin U) :=
    (Fintype.piFinset fun _ : Fin w => D.erase x₀).filter Function.Injective
  have hX_card : X_set.card ≤ n_max ^ w := (Finset.card_filter_le _ _).trans <| by
    simpa [Fintype.card_piFinset] using Nat.pow_le_pow_left ((Finset.card_erase_le).trans hD) w
  let E (m : Sym (Fin (w + 1)) w) (x : Fin w → Fin U) : Finset (Θ₁ × Θ₂) :=
    Finset.univ.filter fun θ =>
      bfsWitnessFor (Nat.two_pow_pos M) (oddStridePerm (h₁ θ.1) (h₂ θ.2))
        x₀ w (fun a => m.val.count a) x
  set S_wit := Finset.univ.filter fun θ : Θ₁ × Θ₂ =>
    HasBFSWitness (Nat.two_pow_pos M) (oddStridePerm (h₁ θ.1) (h₂ θ.2)) D x₀ w
  have hsub : S_wit ⊆ Finset.univ.biUnion fun m => X_set.biUnion fun x => E m x := by
    intro θ hθ
    obtain ⟨h, _, hsum, x, hx_inj, hx_mem, hev⟩ := (Finset.mem_filter.mp hθ).2
    refine Finset.mem_biUnion.mpr ⟨⟨∑ a, Multiset.replicate (h a) a, by simp [hsum]⟩,
      Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hx_mem, hx_inj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ θ, ?_⟩⟩⟩
    simpa [Multiset.count_sum', Multiset.count_replicate] using hev
  have hE_le (m : Sym (Fin (w + 1)) w) {x} (hx : x ∈ X_set) :
      (E m x).card * (2 ^ M * 2 ^ (M - 1)) ^ w ≤
        (2 ^ (M - 1) + w ^ 4) ^ w * Fintype.card (Θ₁ × Θ₂) := by
    have hsum : ∑ a : Fin (w + 1), m.val.count a = w := by
      rw [← Finset.sum_subset (Finset.subset_univ m.val.toFinset)
        (fun _ _ h => Multiset.count_eq_zero.mpr (by simpa using h)),
        Multiset.toFinset_sum_count_eq, m.prop]
    exact card_filter_bfsWitnessFor_le hh₁ hh₂ hwk hwM x₀ _ hsum x (Finset.mem_filter.mp hx).2
      fun b => (Finset.mem_erase.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 b)).1
  have h2M_eq : 2 ^ M = 2 * 2 ^ (M - 1) := by rw [← pow_succ', Nat.sub_add_cancel hM]
  have hstep_base : 16 * n_max * (2 ^ (M - 1) + w ^ 4) ≤ 2 ^ M * 2 ^ (M - 1) :=
    (Nat.mul_le_mul (by omega : 16 * n_max ≤ 2 ^ (M - 1))
      (Nat.add_le_add_left (by omega : w ^ 4 ≤ 2 ^ (M - 1)) _)).trans_eq
      (by rw [← Nat.two_mul, ← h2M_eq, Nat.mul_comm])
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := w)
    (Nat.mul_pos (Nat.two_pow_pos M) (Nat.two_pow_pos (M - 1))))
  calc (4 ^ w * S_wit.card) * (2 ^ M * 2 ^ (M - 1)) ^ w
      ≤ 4 ^ w * ((∑ m : Sym (Fin (w + 1)) w, ∑ x ∈ X_set, (E m x).card) *
          (2 ^ M * 2 ^ (M - 1)) ^ w) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))))
    _ ≤ 4 ^ w * (4 ^ w * (n_max ^ w * ((2 ^ (M - 1) + w ^ 4) ^ w * Fintype.card (Θ₁ × Θ₂)))) := by
        refine Nat.mul_le_mul_left _ ?_
        simp only [Finset.sum_mul]
        exact ((Finset.sum_le_card_nsmul _ _ _ fun m _ =>
          Finset.sum_le_card_nsmul _ _ _ fun x hx => hE_le m hx).trans_eq (by simp)).trans
          (Nat.mul_le_mul (card_sym_le_four_pow w) (Nat.mul_le_mul_right _ hX_card))
    _ = (4 * 4 * n_max * (2 ^ (M - 1) + w ^ 4)) ^ w * Fintype.card (Θ₁ × Θ₂) := by
        simp only [mul_pow]
        ring
    _ ≤ Fintype.card (Θ₁ × Θ₂) * (2 ^ M * 2 ^ (M - 1)) ^ w :=
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hstep_base w)).trans_eq (Nat.mul_comm _ _)

private theorem sum_Ico_le_of_two_pow_mul_le {a b B : ℕ} {f : ℕ → ℕ}
    (h : ∀ w ∈ Finset.Ico a b, 2 ^ (w - a + 1) * f w ≤ B) : ∑ w ∈ Finset.Ico a b, f w ≤ B := by
  rcases le_total b a with hba | hab
  · simp [Finset.Ico_eq_empty_of_le hba]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [← show ∑ i ∈ Finset.range n, f (a + i) = ∑ w ∈ Finset.Ico a (a + n), f w by
      simpa only [Nat.Ico_zero_eq_range, zero_add, Nat.add_comm n a] using
        Finset.sum_Ico_add f 0 n a]
    refine (Nat.sum_range_le_of_pow_mul_le (b := 2) (c := B) (d := 1) (by decide) fun i hi => by
      simpa only [Nat.add_sub_cancel_left] using
        h (a + i) (Finset.mem_Ico.mpr ⟨Nat.le_add_right a i, Nat.add_lt_add_left hi a⟩)).trans
      (by simpa only [pow_one, Nat.reduceSub, Nat.div_one] using Nat.div_mul_le_self B 2)

private theorem mul_two_pow_succ_le_four_pow (w : ℕ) : w * 2 ^ (w + 1) ≤ 4 ^ w := by
  have h2w : 2 * w ≤ 2 ^ w := match w with
    | 0 | 1 | 2 => by decide
    | _ + 3 => (Nat.two_mul_lt_two_pow (by omega)).le
  calc w * 2 ^ (w + 1) = (2 * w) * 2 ^ w := by ring
    _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ h2w
    _ = (2 * 2) ^ w := (mul_pow 2 2 w).symm

private theorem four_mul_n_max_sq_le_four_pow_maxProbeCutoff (n_max : ℕ) :
    4 * n_max * (n_max + 1) ≤ 4 ^ maxProbeCutoff n_max := by
  have hclog := Nat.le_pow_clog (b := 2) (by decide) (max n_max 4)
  calc 4 * n_max * (n_max + 1)
      ≤ (16 * 2 ^ Nat.clog 2 (max n_max 4)) * (16 * 2 ^ Nat.clog 2 (max n_max 4)) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ = (2 * 2) ^ maxProbeCutoff n_max := by
        rw [mul_pow, maxProbeCutoff, pow_add]
        ring

end WitnessCounting

open scoped Classical in
/-- **Seed-Sum Probe-Count Bound under `(2 * L + 1)`-Wise Independence**:
for `1 ≤ M`, `32 * max n_max 4 ≤ 2 ^ M`, `2 * (2 * maxProbeCutoff n_max) ^ 4 ≤ 2 ^ M`, and
any `(2 * maxProbeCutoff n_max + 1)`-wise independent hash families `h₁` and `h₂`, the sum of
`probeCount (T θ) u (oddStridePerm (h₁ θ.1) (h₂ θ.2) u)` over all `θ : Θ₁ × Θ₂` is at most
`2 * Fintype.card (Θ₁ × Θ₂)`. -/
theorem sum_probeCount_oddStride_le_of_kWiseIndependent
    {Θ₁ Θ₂ : Type*} [Fintype Θ₁] [Fintype Θ₂] {U M n_max : ℕ}
    {h₁ : Θ₁ → Fin U → Fin (2 ^ M)} {h₂ : Θ₂ → Fin U → Fin (2 ^ (M - 1))}
    (hh₁ : Cslib.Probability.IsKWiseIndependentHash (2 * maxProbeCutoff n_max + 1) h₁)
    (hh₂ : Cslib.Probability.IsKWiseIndependentHash (2 * maxProbeCutoff n_max + 1) h₂)
    (hM : 1 ≤ M) (hload : 32 * max n_max 4 ≤ 2 ^ M)
    (hw4 : 2 * (2 * maxProbeCutoff n_max) ^ 4 ≤ 2 ^ M)
    {s : Dictionary.State U} {T : Θ₁ × Θ₂ → Table U (2 ^ M)}
    (hrep : ∀ θ, OrderedTableRep (oddStridePerm (h₁ θ.1) (h₂ θ.2)) s (T θ))
    (hdom : (Dictionary.dom s).card ≤ n_max) (u : Fin U) :
    (∑ θ : Θ₁ × Θ₂, probeCount (T θ) u (oddStridePerm (h₁ θ.1) (h₂ θ.2) u)) ≤
      2 * Fintype.card (Θ₁ × Θ₂) := by
  let L := maxProbeCutoff n_max
  let D := (Dictionary.dom s).erase u
  let C (x₀ : Fin U) (w : ℕ) : ℕ :=
    (Finset.univ.filter fun θ : Θ₁ × Θ₂ =>
      HasBFSWitness (Nat.two_pow_pos M) (oddStridePerm (h₁ θ.1) (h₂ θ.2)) D x₀ w).card
  have hC_bound (x₀ : Fin U) {w : ℕ} (hw : w < 2 * L) :
      4 ^ w * C x₀ w ≤ Fintype.card (Θ₁ × Θ₂) :=
    four_pow_mul_card_hasBFSWitness_le hh₁ hh₂ hM
      ((Nat.mul_le_mul_left 32 (le_max_left n_max 4)).trans hload)
      ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hw.le 4)).trans hw4) (by omega)
      (Finset.card_erase_le.trans hdom) x₀
  have hnorm_two : 2 * (∑ w ∈ Finset.Ico 1 L, w * C u w) ≤ Fintype.card (Θ₁ × Θ₂) := by
    rw [Finset.mul_sum]
    refine sum_Ico_le_of_two_pow_mul_le fun w hw => ?_
    obtain ⟨hw1, hwL⟩ := Finset.mem_Ico.mp hw
    calc 2 ^ (w - 1 + 1) * (2 * (w * C u w)) = (w * 2 ^ (w + 1)) * C u w := by
          rw [Nat.sub_add_cancel hw1]
          ring
      _ ≤ 4 ^ w * C u w := Nat.mul_le_mul_right _ (mul_two_pow_succ_le_four_pow w)
      _ ≤ Fintype.card (Θ₁ × Θ₂) := hC_bound u (by omega)
  have hov_x₀ (x₀ : Fin U) :
      4 ^ L * (∑ w ∈ Finset.Ico L (2 * L), C x₀ w) ≤ 2 * Fintype.card (Θ₁ × Θ₂) := by
    rw [Finset.mul_sum]
    refine sum_Ico_le_of_two_pow_mul_le fun w hw => ?_
    obtain ⟨hwL, hw2L⟩ := Finset.mem_Ico.mp hw
    calc 2 ^ (w - L + 1) * (4 ^ L * C x₀ w) = 2 * ((2 ^ (w - L) * 4 ^ L) * C x₀ w) := by ring
      _ ≤ 2 * ((4 ^ (w - L) * 4 ^ L) * C x₀ w) := by
          gcongr
          decide
      _ = 2 * (4 ^ w * C x₀ w) := by rw [← pow_add, Nat.sub_add_cancel hwL]
      _ ≤ 2 * Fintype.card (Θ₁ × Θ₂) := Nat.mul_le_mul_left 2 (hC_bound x₀ hw2L)
  have hov_two :
      2 * (n_max * ∑ x₀ ∈ insert u (Dictionary.dom s), ∑ w ∈ Finset.Ico L (2 * L), C x₀ w) ≤
        Fintype.card (Θ₁ × Θ₂) := by
    have hsum_4L := (Finset.sum_le_card_nsmul _ _ _ fun x₀ _ => hov_x₀ x₀).trans
      (Nat.mul_le_mul_right _ ((Finset.card_insert_le u _).trans (Nat.add_le_add_right hdom 1)))
    rw [← Finset.mul_sum] at hsum_4L
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n := L) (by decide : 0 < 4))
    linarith [Nat.mul_le_mul_left (2 * n_max) hsum_4L,
      Nat.mul_le_mul_right (Fintype.card (Θ₁ × Θ₂))
        (four_mul_n_max_sq_le_four_pow_maxProbeCutoff n_max)]
  have hpt :
      (∑ θ : Θ₁ × Θ₂, probeCount (T θ) u (oddStridePerm (h₁ θ.1) (h₂ θ.2) u)) ≤
        Fintype.card (Θ₁ × Θ₂) + (∑ w ∈ Finset.Ico 1 L, w * C u w) +
        n_max * (∑ x₀ ∈ insert u (Dictionary.dom s), ∑ w ∈ Finset.Ico L (2 * L), C x₀ w) := by
    refine (Finset.sum_le_sum fun θ _ => probeCount_le_sum_hasBFSWitness (Nat.two_pow_pos M)
      (hrep θ) hdom u (L := L) ((by decide : 1 ≤ 4).trans (Nat.le_add_left 4 _))).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      ← Finset.mul_sum]
    congr 2
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => by simp [C, D, Finset.sum_ite, mul_comm]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ =>
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => by simp [C, D])
  omega

/-- **Expected Probe-Count Bound under `(2 * L + 1)`-Wise Independence**:
under the hypotheses of `sum_probeCount_oddStride_le_of_kWiseIndependent`, the expected probe count
of `u` under `PMF.uniformOfFintype (Θ₁ × Θ₂)` is at most `2` ([SchmidtSiegel1990], Theorem 1). -/
theorem expect_probeCount_oddStride_of_kWiseIndependent
    {Θ₁ Θ₂ : Type*} [Fintype Θ₁] [Fintype Θ₂] [Nonempty Θ₁] [Nonempty Θ₂] {U M n_max : ℕ}
    {h₁ : Θ₁ → Fin U → Fin (2 ^ M)} {h₂ : Θ₂ → Fin U → Fin (2 ^ (M - 1))}
    (hh₁ : Cslib.Probability.IsKWiseIndependentHash (2 * maxProbeCutoff n_max + 1) h₁)
    (hh₂ : Cslib.Probability.IsKWiseIndependentHash (2 * maxProbeCutoff n_max + 1) h₂)
    (hM : 1 ≤ M) (hload : 32 * max n_max 4 ≤ 2 ^ M)
    (hw4 : 2 * (2 * maxProbeCutoff n_max) ^ 4 ≤ 2 ^ M)
    {s : Dictionary.State U} {T : Θ₁ × Θ₂ → Table U (2 ^ M)}
    (hrep : ∀ θ, OrderedTableRep (oddStridePerm (h₁ θ.1) (h₂ θ.2)) s (T θ))
    (hdom : (Dictionary.dom s).card ≤ n_max) (u : Fin U) :
    (∑' θ : Θ₁ × Θ₂,
      PMF.uniformOfFintype (Θ₁ × Θ₂) θ *
        (probeCount (T θ) u (oddStridePerm (h₁ θ.1) (h₂ θ.2) u) : ℝ≥0∞)) ≤ 2 :=
  PMF.tsum_uniformOfFintype_le_of_sum_le
    (sum_probeCount_oddStride_le_of_kWiseIndependent hh₁ hh₂ hM hload hw4 hrep hdom u)

end Cslib.DataStructure.Dictionary.DoubleHashing
