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
import CslibFrontier.Foundations.Data.Hamming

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
  rw [Nat.cast_sub hk]
  field_simp [(Nat.cast_pos.2 hn).ne']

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
  rw [← Finset.sum_sdiff hsub, add_comm]
  refine add_le_add
    ((Finset.sum_le_sum fun x hx => hU x (hsub hx)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
    ((Finset.sum_le_sum fun x hx => le_of_not_gt fun hlt =>
      (Finset.mem_sdiff.1 hx).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hx).1, hlt⟩)).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub,
    Nat.cast_sub (Finset.card_le_card hsub)]

/-- Nonnegative-threshold corollary of `sum_filter_split_le_of_threshold`, dropping the negative
`- |T| * M` term. -/
theorem sum_filter_split_le_card_mul {α : Type*} (s : Finset α) (f : α → ℝ) (U M : ℝ)
    [DecidablePred (fun x => M < f x)] (hU : ∀ x ∈ s, f x ≤ U) (hM : 0 ≤ M) :
    ∑ x ∈ s, f x ≤ ((s.filter (fun x => M < f x)).card : ℝ) * U + (s.card : ℝ) * M := by
  linarith [sum_filter_split_le_of_threshold s f U M hU,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (s.filter (fun x => M < f x)).card) hM]

/-- Slicing cardinality identity along an equivalence `e : β × γ ≃ α`. -/
theorem card_eq_sum_equiv_slice {α β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq α]
    (e : β × γ ≃ α) (S : Finset α) :
    S.card = ∑ b : β, (Finset.univ.filter (fun c : γ => e (b, c) ∈ S)).card := by
  classical
  have : Fintype α := Fintype.ofEquiv (β × γ) e
  calc S.card = ∑ a : α, if a ∈ S then 1 else 0 := by simp
    _ = ∑ p : β × γ, if e p ∈ S then 1 else 0 :=
          Fintype.sum_equiv e.symm _ _ fun a => by simp only [Equiv.apply_symm_apply]
    _ = ∑ b : β, (Finset.univ.filter (fun c : γ => e (b, c) ∈ S)).card := by
          simp only [Fintype.sum_prod_type, Finset.card_filter]

/-- Upper bound `|S| ≤ M ^ t` for a set of `t`-tuples whose coordinates all land in a finset `Good`
of size at most `M`. -/
theorem card_filter_pi_le_pow {β : Type*} [Fintype β] {t M : ℕ}
    (P : (Fin t → β) → Prop) [DecidablePred P] (Good : Finset β)
    (hGood : Good.card ≤ M) (hsub : ∀ qs, P qs → ∀ ℓ : Fin t, qs ℓ ∈ Good) :
    (Finset.univ.filter P).card ≤ M ^ t := by
  classical
  have hsub_pi : Finset.univ.filter P ⊆ Fintype.piFinset (fun _ : Fin t => Good) := fun qs hqs =>
    Fintype.mem_piFinset.2 (hsub qs (Finset.mem_filter.1 hqs).2)
  exact ((Finset.card_le_card hsub_pi).trans_eq (Fintype.card_piFinset_const Good t)).trans
    (Nat.pow_le_pow_left hGood t)

/-- Soundness acceptance-set tail bound splitting over bad verifier challenges `Bad` and good
challenges whose accepted `t`-query tuples number at most `M ^ t`. -/
theorem card_acc_le_bad_add_good_pow {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {t M : ℕ}
    (Acc : Finset (α × (Fin t → β))) (Bad : Finset α)
    (hgood : ∀ a ∉ Bad, (Finset.univ.filter (fun qs : Fin t → β => (a, qs) ∈ Acc)).card ≤ M ^ t) :
    Acc.card ≤ Bad.card * (Fintype.card β) ^ t + Fintype.card α * M ^ t := by
  rw [card_eq_sum_equiv_slice (Equiv.refl _) Acc]
  simp only [Equiv.refl_apply]
  rw [← Finset.sum_sdiff (Finset.subset_univ Bad), add_comm]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum fun a _ => ?_).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
    have hle := Finset.card_le_univ (Finset.univ.filter (fun qs : Fin t → β => (a, qs) ∈ Acc))
    rwa [Fintype.card_fun, Fintype.card_fin] at hle
  · exact ((Finset.sum_le_sum fun a ha => hgood a (Finset.mem_sdiff.1 ha).2).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])).trans
      (Nat.mul_le_mul_right _ (Finset.card_le_univ _))

/-- Extract a nonzero minimum-weight codeword of exact Hamming weight `d` from a linear code `C`
whose `minDist` equals `(d : ℕ∞)`. -/
theorem exists_minDist_witness_of_nontrivial {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d : ℕ}
    (hmin : minDist (C : Set (ι → F)) = (d : ℕ∞)) :
    ∃ c ∈ C, c ≠ 0 ∧ hammingDist c 0 = d := by
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_hammingDist_eq_minDist <|
    (Set.not_subsingleton_iff.1 <| minDist_eq_top_iff.not.1 (hmin ▸ ENat.natCast_ne_top d))
  refine ⟨x - y, C.sub_mem hx hy, sub_ne_zero.2 hxy, ?_⟩
  rw [hammingDist_zero_right, Cslib.ForMathlib.hammingNorm_sub]
  exact ENat.natCast_inj.1 (hdist.trans hmin)

end Cslib.Code.LinearCodeIOPP
