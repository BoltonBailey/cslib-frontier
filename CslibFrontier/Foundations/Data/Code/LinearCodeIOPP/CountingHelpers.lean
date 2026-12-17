/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Internal Counting, Slicing, and Soundness Tail Helpers for `LinearCodeIOPP`

Internal proof-support module (imported proof-only by downstream `LinearCodeIOPP` modules and not
re-exported by `LinearCodeIOPP.lean`) collecting cross-module finite counting, threshold splitting,
equivalence-slice bijections, multi-round verifier tail bounds, unit-weight gap identities, and
minimum-weight codeword extraction.
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- Complement fraction identity `1 - k / n = (n - k) / n` for `k ≤ n` and `0 < n`. -/
theorem one_sub_natDiv_eq_sub_div {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Nat.cast_sub hk]
  field_simp [hn_pos.ne']

/-- Unit-weight (`B = 1`, `A_thr = n - e`) proximity-gap denominator identity. -/
theorem unitWeight_gap_eq {n d e r : ℕ} (hn : 0 < n) (he : e ≤ n) :
    (((n - e : ℕ) : ℝ) / ((1 : ℕ) * n)) ^ (r + 2) - (1 - (d : ℝ) / n) =
      (1 - (e : ℝ) / n) ^ (r + 2) - (1 - (d : ℝ) / n) := by
  rw [Nat.cast_one, one_mul, ← one_sub_natDiv_eq_sub_div hn he]

/-- Partition of coordinates into joint agreement and joint disagreement sets for two word families
`u, v : κ → ι → F`. -/
theorem card_disagree_add_agree {F ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq F]
    (u v : κ → ι → F) :
    (Finset.univ.filter (fun i : ι => ∀ j : κ, u j i = v j i)).card +
      (Finset.univ.filter (fun i : ι => ∃ j : κ, u j i ≠ v j i)).card = Fintype.card ι := by
  classical
  simpa only [not_forall, Finset.card_univ] using
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (p := fun i : ι => ∀ j : κ, u j i = v j i)

/-- Threshold-splitting upper bound for a real-valued sum on a finite set: elements where `f x > M`
contribute at most `U`, and the remaining elements contribute at most `M`. -/
theorem sum_filter_split_le_of_threshold {α : Type*} (s : Finset α) (f : α → ℝ) (U M : ℝ)
    [DecidablePred (fun x => M < f x)] (hU : ∀ x ∈ s, f x ≤ U) :
    ∑ x ∈ s, f x ≤
      ((s.filter (fun x => M < f x)).card : ℝ) * U +
        ((s.card : ℝ) - ((s.filter (fun x => M < f x)).card : ℝ)) * M := by
  classical
  set T := s.filter (fun x => M < f x)
  have hsub : T ⊆ s := Finset.filter_subset _ _
  have hsplit : ∑ x ∈ s, f x = ∑ x ∈ T, f x + ∑ x ∈ s \ T, f x :=
    ((add_comm _ _).trans (Finset.sum_sdiff hsub)).symm
  rw [hsplit]
  have h1 : ∑ x ∈ T, f x ≤ (T.card : ℝ) * U := by
    calc ∑ x ∈ T, f x ≤ ∑ _x ∈ T, U := Finset.sum_le_sum (fun x hx => hU x (hsub hx))
      _ = (T.card : ℝ) * U := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_sdiff : ((s \ T).card : ℝ) = (s.card : ℝ) - (T.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub]
    exact Nat.cast_sub (Finset.card_le_card hsub)
  have h2 : ∑ x ∈ s \ T, f x ≤ ((s.card : ℝ) - (T.card : ℝ)) * M := by
    calc ∑ x ∈ s \ T, f x ≤ ∑ _x ∈ s \ T, M := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have hnot : ¬ (M < f x) := fun hlt =>
            (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hlt⟩)
          exact le_of_not_gt hnot
      _ = ((s \ T).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((s.card : ℝ) - (T.card : ℝ)) * M := by rw [hcard_sdiff]
  linarith

/-- Nonnegative-threshold corollary of `sum_filter_split_le_of_threshold`, dropping the negative
`- |T| * M` term. -/
theorem sum_filter_split_le_card_mul {α : Type*} (s : Finset α) (f : α → ℝ) (U M : ℝ)
    [DecidablePred (fun x => M < f x)] (hU : ∀ x ∈ s, f x ≤ U) (hM : 0 ≤ M) :
    ∑ x ∈ s, f x ≤ ((s.filter (fun x => M < f x)).card : ℝ) * U + (s.card : ℝ) * M := by
  have h := sum_filter_split_le_of_threshold s f U M hU
  have hdrop : (((s.filter (fun x => M < f x)).card : ℝ)) * M ≥ 0 :=
    mul_nonneg (Nat.cast_nonneg _) hM
  linarith

/-- Slicing cardinality identity along an equivalence `e : β × γ ≃ α`. -/
theorem card_eq_sum_equiv_slice {α β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq α]
    (e : β × γ ≃ α) (S : Finset α) :
    S.card = ∑ b : β, (Finset.univ.filter (fun c : γ => e (b, c) ∈ S)).card := by
  classical
  have : Fintype α := Fintype.ofEquiv (β × γ) e
  calc S.card
      = ∑ a : α, if a ∈ S then 1 else 0 := by
          simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
    _ = ∑ p : β × γ, if e p ∈ S then 1 else 0 :=
          Fintype.sum_equiv e.symm _ _ (fun a => by simp only [Equiv.apply_symm_apply])
    _ = ∑ b : β, ∑ c : γ, if e (b, c) ∈ S then 1 else 0 := Fintype.sum_prod_type _
    _ = ∑ b : β, (Finset.univ.filter (fun c : γ => e (b, c) ∈ S)).card := by
          simp only [Finset.card_filter]

/-- Upper bound `|S| ≤ M ^ t` for a set of `t`-tuples whose coordinates all land in a finset `Good`
of size at most `M`. -/
theorem card_filter_pi_le_pow {β : Type*} [Fintype β] {t M : ℕ}
    (P : (Fin t → β) → Prop) [DecidablePred P] (Good : Finset β)
    (hGood : Good.card ≤ M) (hsub : ∀ qs, P qs → ∀ ℓ : Fin t, qs ℓ ∈ Good) :
    (Finset.univ.filter P).card ≤ M ^ t := by
  classical
  have hsub_pi : Finset.univ.filter P ⊆ Fintype.piFinset (fun _ : Fin t => Good) := by
    intro qs hqs
    exact Fintype.mem_piFinset.mpr (hsub qs (Finset.mem_filter.mp hqs).2)
  calc (Finset.univ.filter P).card
      ≤ (Fintype.piFinset (fun _ : Fin t => Good)).card := Finset.card_le_card hsub_pi
    _ = Good.card ^ t := by rw [Fintype.card_piFinset_const]
    _ ≤ M ^ t := Nat.pow_le_pow_left hGood t

/-- Soundness acceptance-set tail bound splitting over bad verifier challenges `Bad` and good
challenges whose accepted `t`-query tuples number at most `M ^ t`. -/
theorem card_acc_le_bad_add_good_pow {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {t M : ℕ}
    (Acc : Finset (α × (Fin t → β))) (Bad : Finset α)
    (hgood : ∀ a ∉ Bad, (Finset.univ.filter (fun qs : Fin t → β => (a, qs) ∈ Acc)).card ≤ M ^ t) :
    Acc.card ≤ Bad.card * (Fintype.card β) ^ t + Fintype.card α * M ^ t := by
  have hslice : Acc.card =
      ∑ a : α, (Finset.univ.filter (fun qs : Fin t → β => (a, qs) ∈ Acc)).card :=
    card_eq_sum_equiv_slice (Equiv.refl _) Acc
  rw [hslice]
  have hsplit :
      ∑ a : α, (Finset.univ.filter (fun qs : Fin t → β => (a, qs) ∈ Acc)).card =
        ∑ a ∈ Bad, (Finset.univ.filter (fun qs : Fin t → β => (a, qs) ∈ Acc)).card +
        ∑ a ∈ Finset.univ \ Bad,
          (Finset.univ.filter (fun qs : Fin t → β => (a, qs) ∈ Acc)).card :=
    ((add_comm _ _).trans (Finset.sum_sdiff (Finset.subset_univ Bad))).symm
  rw [hsplit]
  refine add_le_add ?_ ?_
  · calc ∑ a ∈ Bad, (Finset.univ.filter (fun qs : Fin t → β => (a, qs) ∈ Acc)).card
        ≤ ∑ _a ∈ Bad, (Fintype.card β) ^ t := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          have hle := Finset.card_le_univ
            (Finset.univ.filter (fun qs : Fin t → β => (a, qs) ∈ Acc))
          rwa [Fintype.card_fun, Fintype.card_fin] at hle
      _ = Bad.card * (Fintype.card β) ^ t := by rw [Finset.sum_const, smul_eq_mul]
  · calc ∑ a ∈ Finset.univ \ Bad,
            (Finset.univ.filter (fun qs : Fin t → β => (a, qs) ∈ Acc)).card
        ≤ ∑ _a ∈ Finset.univ \ Bad, M ^ t :=
          Finset.sum_le_sum (fun a ha => hgood a (Finset.mem_sdiff.mp ha).2)
      _ = (Finset.univ \ Bad).card * M ^ t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Fintype.card α * M ^ t := Nat.mul_le_mul_right _ (Finset.card_le_univ _)

/-- Extract a nonzero minimum-weight codeword of exact Hamming weight `d` from a linear code `C`
whose `minDist` equals `(d : ℕ∞)`. -/
theorem exists_minDist_witness_of_nontrivial {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d : ℕ}
    (hmin : minDist (C : Set (ι → F)) = (d : ℕ∞)) :
    ∃ c ∈ C, c ≠ 0 ∧ hammingDist c 0 = d := by
  have hnt : (C : Set (ι → F)).Nontrivial := by
    rw [← Set.not_subsingleton_iff, ← minDist_eq_top_iff, hmin]
    exact ENat.natCast_ne_top d
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_hammingDist_eq_minDist hnt
  refine ⟨x - y, C.sub_mem hx hy, sub_ne_zero.mpr hxy, ?_⟩
  have hhd : hammingDist (x - y) 0 = hammingDist x y := by
    simp only [hammingDist, Pi.sub_apply, Pi.zero_apply, ne_eq, sub_eq_zero]
  rw [hhd]
  exact ENat.natCast_inj.mp (hdist.trans hmin)

end Cslib.Code.LinearCodeIOPP
