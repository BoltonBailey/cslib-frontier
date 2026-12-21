/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CountingHelpers
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import Mathlib.Tactic.Positivity

/-!
# Weighted Mutual Correlated Agreement and Universal Relaxed Ceiling for Curves

Establishes the positive curve proximity-gap theorems for general linear codes over arbitrary
fields using the discrete-Jensen Lagrange collinearity engine from
`CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine`:

1. `weighted_mca_curve_linear` (Theorem 1): weighted Mutual Correlated Agreement for degree-`r`
   curves up to `(A_thr / (B * n))^(r + 2) > 1 - d / n` with exception count at most
   `curveMcaBound n d r B A_thr`.
2. `unweighted_mca_line_beyond_unique` (Corollary 2): affine-line (`r = 1`) specialization up to
   `(1 - e / n)^3 > 1 - d / n`, strictly beating `δ / 3` for all `δ ∈ (0, 1)` and strictly
   exceeding the unique-decoding radius `δ / 2` whenever `δ > 3 - √5`.
3. `relaxed_correlatedAgreement_curve_universal` (Theorem 7): universal relaxed correlated
   agreement ceiling above `θ_{r + 2}(δ)` holding for every linear code without any minimum
   distance assumption.

## Main results

* `Cslib.Code.LinearCodeIOPP.weighted_mca_curve_linear`: weighted Mutual Correlated Agreement for
  degree-`r` curves in arbitrary linear codes.
* `Cslib.Code.LinearCodeIOPP.unweighted_mca_line_beyond_unique`: unweighted affine-line MCA up to
  `1 - (1 - δ)^(1/3)`.
* `Cslib.Code.LinearCodeIOPP.relaxed_correlatedAgreement_curve_universal`: universal relaxed
  correlated-agreement ceiling approaching `1 - (1 - θ)^(r + 1)`.
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- Scaled falling-factorial lower bound comparing `fallingMax (r + 2) (M * α)` against
`(α^(r + 2) - η / 2) * (r + 2)! * C(M, r + 2)`. -/
private lemma fallingMax_scaled_lower_bound {r M : ℕ} {α η : ℝ}
    (hM_ge : r + 2 ≤ M) (hα1 : α ≤ 1)
    (hrx_le : ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℝ) / ((M : ℝ) - (r + 1 : ℝ))) ≤ η / 2)
    (hx_le_α : (r + 1 : ℝ) / ((M : ℝ) - (r + 1 : ℝ)) ≤ α) :
    (α ^ (r + 2) - η / 2) *
        (((Nat.factorial (r + 2) : ℕ) : ℝ) * ((Nat.choose M (r + 2) : ℕ) : ℝ)) ≤
      fallingMax (r + 2) ((M : ℝ) * α) := by
  have hMsub_pos : (0 : ℝ) < (M : ℝ) - (r + 1 : ℝ) :=
    sub_pos.2 (lt_of_lt_of_le (by linarith) (by exact_mod_cast hM_ge : (r + 2 : ℝ) ≤ M))
  set x : ℝ := (r + 1 : ℝ) / ((M : ℝ) - (r + 1 : ℝ))
  rw [← fallingMax_natCast (r + 2) M]
  refine (mul_le_mul_of_nonneg_right
    (show α ^ (r + 2) - η / 2 ≤ (α - x) ^ (r + 2) by
      linarith [pow_sub_ge_sub_mul (by positivity : 0 ≤ x) hx_le_α hα1 (r + 2)])
    (fallingMax_nonneg _ _)).trans ?_
  rw [fallingMax_natCast_eq_prod hM_ge,
    show (α - x) ^ (r + 2) = ∏ _j ∈ Finset.range (r + 2), (α - x) by
      rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j hj => mul_nonneg (by linarith) ?_) (fun j hj => ?_)
  · have : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.1 hj).le.trans hM_ge
    linarith
  · have hj_le : (j : ℝ) ≤ (r + 1 : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hxM : x * ((M : ℝ) - (r + 1 : ℝ)) = (r + 1 : ℝ) := div_mul_cancel₀ _ hMsub_pos.ne'
    exact le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) j, show (0 : ℝ) ≤ x by positivity])
      (le_max_right _ _)

/-- Double-counting lower bound on average coordinate agreement frequency from bounded integer
weights `w i ≤ B` and per-point agreement threshold `A_thr`. -/
private lemma weighted_avg_agree_le {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {r B A_thr : ℕ} (hn : 0 < Fintype.card ι) (hB : 0 < B)
    (w : ι → ℕ) (hw : ∀ i, w i ≤ B)
    (u : Fin (r + 1) → ι → F) (c : F → ι → F) (S : Finset F)
    (hc : ∀ β ∈ S, A_thr ≤ wtAgree w (curveEval u β) (c β)) :
    (S.card : ℝ) * ((A_thr : ℝ) / ((B : ℝ) * Fintype.card ι)) ≤
      (∑ i : ι, ((S.filter (fun β => curveEval u β i = c β i)).card : ℝ)) /
        (Fintype.card ι : ℝ) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hn
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.2 hB
  have hnat_sum : S.card * A_thr ≤
      B * ∑ i : ι, (S.filter (fun β => curveEval u β i = c β i)).card :=
    calc S.card * A_thr = ∑ _β ∈ S, A_thr := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ β ∈ S, wtAgree w (curveEval u β) (c β) := Finset.sum_le_sum hc
      _ ≤ ∑ β ∈ S, B * (Finset.univ.filter (fun i => curveEval u β i = c β i)).card :=
          Finset.sum_le_sum fun β _ => (Finset.sum_le_sum fun i _ => hw i).trans_eq
            (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
      _ = B * ∑ i : ι, (S.filter (fun β => curveEval u β i = c β i)).card := by
          rw [← Finset.mul_sum]
          congr 1
          simp only [Finset.card_filter]
          exact Finset.sum_comm
  rw [le_div_iff₀ hn_pos,
    show (S.card : ℝ) * ((A_thr : ℝ) / ((B : ℝ) * Fintype.card ι)) * Fintype.card ι =
      (S.card : ℝ) * (A_thr : ℝ) / (B : ℝ) by field_simp, div_le_iff₀ hB_pos, mul_comm _ (B : ℝ)]
  exact_mod_cast hnat_sum

/-- Double-counting identity between `k`-subsets of `S` extending into
`Good ⊆ S.powersetCard (k + 1)` and elements of `Good`. -/
private lemma sum_powersetCard_extensions {α : Type*} [DecidableEq α]
    (S : Finset α) (k : ℕ) (Good : Finset (Finset α))
    (hGood : Good ⊆ S.powersetCard (k + 1)) :
    ∑ R ∈ S.powersetCard k, (S.filter (fun β => β ∉ R ∧ insert β R ∈ Good)).card =
      (k + 1) * Good.card := by
  rw [← Finset.card_sigma,
    show (k + 1) * Good.card = (Good.sigma fun T => T).card by
      rw [Finset.card_sigma,
        Finset.sum_congr rfl fun T hT => (Finset.mem_powersetCard.1 (hGood hT)).2,
        Finset.sum_const, smul_eq_mul, mul_comm]]
  refine Finset.card_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩)
    (fun p hp => by
      simp only [Finset.mem_sigma, Finset.mem_filter] at hp ⊢
      exact ⟨hp.2.2.2, Finset.mem_insert_self _ _⟩)
    (fun ⟨R₁, β₁⟩ hp₁ ⟨R₂, β₂⟩ hp₂ heq => by
      obtain ⟨hins, rfl⟩ := Sigma.mk.inj_iff.1 heq
      simp only [Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
      exact Sigma.ext
        (by rw [← Finset.erase_insert hp₁.2.2.1, ← Finset.erase_insert hp₂.2.2.1, hins]) HEq.rfl)
    (fun ⟨T, β⟩ hTβ => by
      obtain ⟨hT, hβ⟩ := Finset.mem_sigma.1 hTβ
      obtain ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.1 (hGood hT)
      refine ⟨⟨T.erase β, β⟩, Finset.mem_sigma.2 ⟨Finset.mem_powersetCard.2
        ⟨(Finset.erase_subset β T).trans hTS, by rw [Finset.card_erase_of_mem hβ, hTcard]; omega⟩,
        Finset.mem_filter.2 ⟨hTS hβ, Finset.notMem_erase β T, by rwa [Finset.insert_erase hβ]⟩⟩,
        by simp [Finset.insert_erase hβ]⟩)

/-- Discrete-Jensen lower bound on the number of `(r + 2)`-subsets of `S` with shared curve
agreement strictly exceeding `n - d`: whenever `|S| > r + 1 + 2 (r + 1)(r + 2) / η`, at least a
fraction `η / (2 δ)` of `S.powersetCard (r + 2)` has shared agreement `> n - d`. -/
private lemma card_goodTuples_ge_of_jensen {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {d r B A_thr : ℕ} (hn : 0 < Fintype.card ι) (hdn : d ≤ Fintype.card ι)
    (hB : 0 < B) (hA : A_thr ≤ B * Fintype.card ι)
    (w : ι → ℕ) (hw : ∀ i, w i ≤ B)
    (u : Fin (r + 1) → ι → F) (c : F → ι → F) (S : Finset F)
    (hc_agree : ∀ β ∈ S, A_thr ≤ wtAgree w (curveEval u β) (c β))
    (hη : 0 < ((A_thr : ℝ) / ((B : ℝ) * Fintype.card ι)) ^ (r + 2) -
      (1 - (d : ℝ) / Fintype.card ι))
    (hM2 : 2 * (r + 1 : ℝ) * (r + 2 : ℝ) /
        (((A_thr : ℝ) / ((B : ℝ) * Fintype.card ι)) ^ (r + 2) -
          (1 - (d : ℝ) / Fintype.card ι)) < (S.card : ℝ) - (r + 1 : ℝ)) :
    let n := Fintype.card ι
    let η := ((A_thr : ℝ) / ((B : ℝ) * n)) ^ (r + 2) - (1 - (d : ℝ) / n)
    let δ := (d : ℝ) / n
    let PT := S.powersetCard (r + 2)
    let GoodT := PT.filter (fun T =>
      n - d < (Finset.univ.filter (fun i : ι => ∀ β ∈ T, curveEval u β i = c β i)).card)
    (η / (2 * δ)) * (PT.card : ℝ) ≤ (GoodT.card : ℝ) := by
  classical
  intro n η δ PT GoodT
  set M := S.card
  set α : ℝ := (A_thr : ℝ) / ((B : ℝ) * n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.2 hB
  have hα_le1 : α ≤ 1 := (div_le_one (mul_pos hB_pos hn_pos)).2 (by exact_mod_cast hA)
  have hd_pos : (0 : ℝ) < d := (div_pos_iff_of_pos_right hn_pos).1 <| by
    have : α ^ (r + 2) ≤ 1 := pow_le_one₀ (by positivity) hα_le1
    linarith
  have hMsub_pos : (0 : ℝ) < (M : ℝ) - (r + 1 : ℝ) := lt_trans (by positivity) hM2
  have hM_ge : r + 2 ≤ M := (Nat.cast_lt (α := ℝ)).1 (by rwa [Nat.cast_add_one, ← sub_pos])
  set x : ℝ := (r + 1 : ℝ) / ((M : ℝ) - (r + 1 : ℝ))
  have hrx_le : ((r + 2 : ℕ) : ℝ) * x ≤ η / 2 := by
    have := (div_lt_iff₀ hη).1 hM2
    rw [Nat.cast_add, Nat.cast_ofNat, mul_div_assoc', div_le_iff₀ hMsub_pos]
    linarith
  have hx_le_α : x ≤ α := by
    have : α ^ (r + 2) ≤ α := pow_succ' α (r + 1) ▸
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hα_le1)
    have : δ ≤ 1 := (div_le_one hn_pos).2 (Nat.cast_le.2 hdn)
    have : (r + 2 : ℝ) * x ≤ η / 2 := by exact_mod_cast hrx_le
    nlinarith [show (0 : ℝ) ≤ x by positivity]
  have hjensen := jensen_choose_sum hn (r + 2)
    (fun i => (S.filter (fun β => curveEval u β i = c β i)).card)
    ((M : ℝ) * α) (weighted_avg_agree_le hn hB w hw u c S hc_agree)
  have hfall := fallingMax_scaled_lower_bound hM_ge hα_le1 hrx_le hx_le_α
  let sharedAgree : Finset F → ℕ :=
    fun T => (Finset.univ.filter (fun i : ι => ∀ β ∈ T, curveEval u β i = c β i)).card
  have hsum_lb : (n : ℝ) * (α ^ (r + 2) - η / 2) * (PT.card : ℝ) ≤
      ∑ T ∈ PT, (sharedAgree T : ℝ) := by
    refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (Nat.factorial_pos (r + 2)))
    rw [Finset.card_powersetCard,
      show ∑ T ∈ PT, (sharedAgree T : ℝ) = ∑ i : ι, ((Nat.choose _ (r + 2) : ℕ) : ℝ) by
        exact_mod_cast sum_sharedAgree_powersetCard u c S]
    exact ((show ((Nat.factorial (r + 2) : ℕ) : ℝ) * ((n : ℝ) * (α ^ (r + 2) - η / 2) *
          ((Nat.choose M (r + 2) : ℕ) : ℝ)) = (n : ℝ) * ((α ^ (r + 2) - η / 2) *
          (((Nat.factorial (r + 2) : ℕ) : ℝ) * ((Nat.choose M (r + 2) : ℕ) : ℝ))) by
        ring).trans_le (mul_le_mul_of_nonneg_left hfall hn_pos.le)).trans hjensen
  have hsum_ub := sum_filter_split_le_of_threshold PT (fun T => (sharedAgree T : ℝ))
    (n : ℝ) ((n - d : ℕ) : ℝ) (fun _ _ => by exact_mod_cast Finset.card_filter_le Finset.univ _)
  rw [show PT.filter (fun T => ((n - d : ℕ) : ℝ) < (sharedAgree T : ℝ)) = GoodT from
      Finset.filter_congr fun _ _ => Nat.cast_lt, Nat.cast_sub hdn] at hsum_ub
  rw [show (η / (2 * δ)) * (PT.card : ℝ) = ((n : ℝ) * (η / 2) * (PT.card : ℝ)) / (d : ℝ) by
      dsimp only [δ]
      field_simp [hn_pos.ne', hd_pos.ne'], div_le_iff₀ hd_pos]
  nlinarith [show (n : ℝ) * (α ^ (r + 2) - η / 2) - ((n : ℝ) - (d : ℝ)) = (n : ℝ) * (η / 2) by
    dsimp only [η]
    field_simp [hn_pos.ne']
    ring]

/-- Averaging over `(r + 1)`-subsets: if `GoodT ⊆ S.powersetCard (r + 2)` has density at least `ρ`,
then some `R ∈ S.powersetCard (r + 1)` extends into `GoodT` in at least `ρ * (|S| - (r + 1))`
ways. -/
private lemma exists_good_extension_base {α : Type*} [DecidableEq α]
    (S : Finset α) (r : ℕ) (hM : r + 2 ≤ S.card)
    (GoodT : Finset (Finset α)) (hGood : GoodT ⊆ S.powersetCard (r + 2))
    {ρ : ℝ} (hGood_lb : ρ * ((S.powersetCard (r + 2)).card : ℝ) ≤ (GoodT.card : ℝ)) :
    ∃ R ∈ S.powersetCard (r + 1),
      ρ * ((S.card : ℝ) - (r + 1 : ℝ)) ≤
        ((S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card : ℝ) := by
  have hchoose_real : ((r + 2 : ℕ) : ℝ) * ((S.powersetCard (r + 2)).card : ℝ) =
      ((S.card : ℝ) - (r + 1 : ℝ)) * ((S.powersetCard (r + 1)).card : ℝ) := by
    rw [Finset.card_powersetCard, Finset.card_powersetCard,
      ← show ((S.card - (r + 1) : ℕ) : ℝ) = (S.card : ℝ) - (r + 1 : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]]
    exact_mod_cast (by linarith [Nat.choose_succ_right_eq S.card (r + 1)] :
      (r + 2) * Nat.choose S.card (r + 2) = (S.card - (r + 1)) * Nat.choose S.card (r + 1))
  refine Finset.exists_le_of_card_mul_le_sum
    (Finset.card_pos.1 (Finset.card_powersetCard .. ▸ Nat.choose_pos (by omega))) ?_
  rw [show ∑ R ∈ S.powersetCard (r + 1),
        ((S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card : ℝ) =
      ((r + 2 : ℕ) : ℝ) * (GoodT.card : ℝ) by
    exact_mod_cast sum_powersetCard_extensions S (r + 1) GoodT hGood]
  exact (show ((S.powersetCard (r + 1)).card : ℝ) * (ρ * ((S.card : ℝ) - (r + 1 : ℝ))) =
      ((r + 2 : ℕ) : ℝ) * (ρ * ((S.powersetCard (r + 2)).card : ℝ)) by
    linear_combination ρ * hchoose_real.symm).trans_le
    (mul_le_mul_of_nonneg_left hGood_lb (Nat.cast_nonneg _))

/-- Upgrade an `(r + 1)`-subset `R ⊆ S` with strictly more than `r * (B * n - A_thr + 1)` total
collinear extensions into `(r + 2)`-subsets of shared agreement `> n - d` to a weighted correlated
agreement codeword tuple explaining every `β ∈ R`. -/
private lemma corrAgreeWt_of_good_extensions {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d r B A_thr : ℕ}
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (w : ι → ℕ) (hw : ∀ i, w i ≤ B)
    (u : Fin (r + 1) → ι → F) (c : F → ι → F) (S R : Finset F)
    (hRS : R ⊆ S) (hRcard : R.card = r + 1)
    (hc_mem : ∀ β ∈ S, c β ∈ C) (hc_agree : ∀ β ∈ S, A_thr ≤ wtAgree w (curveEval u β) (c β))
    (GoodT : Finset (Finset F))
    (hGood : ∀ T ∈ GoodT, T ⊆ S ∧ T.card = r + 2 ∧
      Fintype.card ι - d <
        (Finset.univ.filter (fun i : ι => ∀ β ∈ T, curveEval u β i = c β i)).card)
    (hKgt : r * (B * Fintype.card ι - A_thr + 1) <
      r + 1 + (S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card) :
    let v := lagrangeCodeTuple (r := r) R c
    IsCorrAgreeWt C w A_thr u v ∧ ∀ β ∈ R, c β = curveEval v β := by
  intro v
  let A' := R ∪ S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)
  have hA'card : A'.card = r + 1 + (S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card := by
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_left.2 fun _ hR hE => (Finset.mem_filter.1 hE).2.1 hR), hRcard]
  have hA'coll : ∀ β ∈ A', c β = curveEval v β := fun β hβ => by
    rcases Finset.mem_union.1 hβ with hβR | hβE
    · exact (curveEval_lagrangeCodeTuple_at_node hRcard c hβR).symm
    · obtain ⟨hTS, hTcard, hTagree⟩ := hGood (insert β R) (Finset.mem_filter.1 hβE).2.2
      exact collinear_of_shared_agree_gt hmin u c (insert β R) hTcard
        (fun γ hγ => hc_mem γ (hTS hγ)) hTagree R (Finset.subset_insert β R) hRcard β
        (Finset.mem_insert_self β R)
  exact ⟨corrAgreeWt_of_collinear_subset w hw u v
      (fun j => lagrangeCodeTuple_mem R c (fun β hβ => hc_mem β (hRS hβ)) j) A' (hA'card ▸ hKgt)
      fun β hβ =>
        hA'coll β hβ ▸ hc_agree β ((Finset.union_subset hRS (Finset.filter_subset _ _)) hβ),
    fun β hβ => hA'coll β (Finset.mem_union_left _ hβ)⟩

/-- **Theorem 1 (Weighted Mutual Correlated Agreement for Degree-`r` Curves in General Linear
Codes).** For every linear code `C` with `d ≤ minDist C` over any field `F`, any degree `r ≥ 1`,
any `B`-bounded integer weight function `w : ι → {0, …, B}`, and any weighted agreement threshold
`A_thr ≤ B * n` satisfying `(A_thr / (B * n))^(r + 2) > 1 - d / n`, every finite set `S ⊆ F` of
Mutual Correlated Agreement exceptions on the degree-`r` curve `∑ β^j u_j` has cardinality at most
`curveMcaBound n d r B A_thr`. -/
theorem weighted_mca_curve_linear
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d r B A_thr : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (hr : 1 ≤ r) (hB : 0 < B) (hA : A_thr ≤ B * Fintype.card ι)
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (w : ι → ℕ) (hw : ∀ i, w i ≤ B)
    (hη : 0 < ((A_thr : ℝ) / (B * Fintype.card ι)) ^ (r + 2) - (1 - (d : ℝ) / Fintype.card ι))
    (u : Fin (r + 1) → ι → F) (S : Finset F)
    (hS : ∀ β ∈ S, ∃ c ∈ C, A_thr ≤ wtAgree w (curveEval u β) c ∧
      ∀ v : Fin (r + 1) → ι → F, IsCorrAgreeWt C w A_thr u v → c ≠ curveEval v β) :
    (S.card : ℝ) ≤ curveMcaBound (Fintype.card ι) d r B A_thr := by
  classical
  by_contra hgt
  push Not at hgt
  set n := Fintype.card ι
  set M := S.card
  set δ : ℝ := (d : ℝ) / n
  set η : ℝ := ((A_thr : ℝ) / ((B : ℝ) * n)) ^ (r + 2) - (1 - δ)
  have hδ_pos : 0 < δ := div_pos (Nat.cast_pos.2 hd) (Nat.cast_pos.2 hn)
  have hM_split : (2 * δ * r * ((B * n - A_thr + 1 : ℕ) : ℝ)) / η +
      (2 * (r + 1 : ℝ) * (r + 2 : ℝ)) / η < (M : ℝ) - (r + 1 : ℝ) := by
    rw [← add_div]
    linarith [show (r + 1 : ℝ) +
      (2 * δ * r * ((B * n - A_thr + 1 : ℕ) : ℝ) + 2 * (r + 1 : ℝ) * (r + 2 : ℝ)) / η < M from hgt]
  have hM2 : 2 * (r + 1 : ℝ) * (r + 2 : ℝ) / η < (M : ℝ) - (r + 1 : ℝ) := by
    linarith [show (0 : ℝ) ≤ 2 * δ * r * ((B * n - A_thr + 1 : ℕ) : ℝ) / η by positivity]
  have hM_ge_r2 : r + 2 ≤ M := (Nat.cast_lt (α := ℝ)).1 <| by
    rw [Nat.cast_add_one]
    linarith [show (0 : ℝ) < 2 * (r + 1 : ℝ) * (r + 2 : ℝ) / η by positivity]
  choose c_wit hc_mem hc_agree hc_unexp using hS
  let c : F → ι → F := fun β => if h : β ∈ S then c_wit β h else 0
  have hc_agree' : ∀ β ∈ S, A_thr ≤ wtAgree w (curveEval u β) (c β) := fun β hβ => by
    simpa only [c, hβ, ↓reduceDIte] using hc_agree β hβ
  let GoodT := (S.powersetCard (r + 2)).filter (fun T =>
    n - d < (Finset.univ.filter (fun i : ι => ∀ β ∈ T, curveEval u β i = c β i)).card)
  obtain ⟨R, hRPR, hRext⟩ := exists_good_extension_base S r hM_ge_r2 GoodT
    (Finset.filter_subset _ _)
    (card_goodTuples_ge_of_jensen hn hdn hB hA w hw u c S hc_agree' hη hM2)
  have hKgt : r * (B * n - A_thr + 1) <
      r + 1 + (S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card := by
    have hM1 : (2 * δ / η) * (r * ((B * n - A_thr + 1 : ℕ) : ℝ)) < (M : ℝ) - (r + 1 : ℝ) := by
      linarith [show (0 : ℝ) < 2 * (r + 1 : ℝ) * (r + 2 : ℝ) / η by positivity,
        show (2 * δ * r * ((B * n - A_thr + 1 : ℕ) : ℝ)) / η =
          (2 * δ / η) * (r * ((B * n - A_thr + 1 : ℕ) : ℝ)) by ring]
    have hmul := mul_lt_mul_of_pos_left hM1 (div_pos hη (by positivity : 0 < 2 * δ))
    rw [show (η / (2 * δ)) * ((2 * δ / η) * ((r : ℝ) * ((B * n - A_thr + 1 : ℕ) : ℝ))) =
      (r : ℝ) * ((B * n - A_thr + 1 : ℕ) : ℝ) by field_simp [hη.ne', hδ_pos.ne']] at hmul
    exact_mod_cast (by
      push_cast at hmul ⊢
      linarith :
      ((r * (B * n - A_thr + 1) : ℕ) : ℝ) <
        ((r + 1 + (S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card : ℕ) : ℝ))
  obtain ⟨hRS, hRcard⟩ := Finset.mem_powersetCard.1 hRPR
  obtain ⟨hcorr, hRcoll⟩ := corrAgreeWt_of_good_extensions hmin w hw u c S R hRS hRcard
    (fun β hβ => by simpa only [c, hβ, ↓reduceDIte] using hc_mem β hβ) hc_agree' GoodT
    (fun T hT => ⟨(Finset.mem_powersetCard.1 (Finset.mem_filter.1 hT).1).1,
      (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hT).1).2, (Finset.mem_filter.1 hT).2⟩) hKgt
  obtain ⟨β₀, hβ₀⟩ := Finset.card_pos.1 (by omega : 0 < R.card)
  exact (show IsCorrAgreeWt C w A_thr u _ → c β₀ ≠ curveEval _ β₀ by
    simpa only [c, hRS hβ₀, ↓reduceDIte] using hc_unexp β₀ (hRS hβ₀) _) hcorr (hRcoll β₀ hβ₀)

/-- **Corollary 2 (Affine-Line MCA Beyond `δ/3` and Past the Unique-Decoding Radius `δ/2`).**
Instantiating Theorem 1 at `r = 1`, `B = 1`, `w ≡ 1` yields full unweighted Mutual Correlated
Agreement for affine lines in every linear code up to `(1 - e/n)^3 > 1 - d/n`, strictly beating
`δ/3` for all `δ ∈ (0, 1)` and strictly exceeding `δ/2` for all `δ > 3 - √5`. -/
theorem unweighted_mca_line_beyond_unique
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (he : e ≤ Fintype.card ι) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 3 - (1 - (d : ℝ) / Fintype.card ι))
    (u : Fin 2 → ι → F) (S : Finset F)
    (hS : ∀ β ∈ S, ∃ c ∈ C, hammingDist (curveEval u β) c ≤ e ∧
      ∀ v : Fin 2 → ι → F, IsCorrAgree C e u v → c ≠ curveEval v β) :
    (S.card : ℝ) ≤ curveMcaBound (Fintype.card ι) d 1 1 (Fintype.card ι - e) :=
  weighted_mca_curve_linear hn hd hdn le_rfl one_pos (by omega) hmin (fun _ => 1) (fun _ => le_rfl)
    (by rwa [unitWeight_gap_eq hn he]) u S fun β hβ => by
      obtain ⟨c, hcC, hdist, hunexp⟩ := hS β hβ
      have := wtAgree_one_add_hammingDist (curveEval u β) c
      exact ⟨c, hcC, by omega, fun v hv => hunexp v (isCorrAgree_of_wt_one he hv)⟩

/-- **Theorem 7 (Universal Relaxed Correlated-Agreement Ceiling Above `θ_{r+2}(δ)`).**
For any linear code `C` (without any minimum-distance assumption) and any `M ≥ r + 1` points
`S ⊆ F` where `curveEval u β` lies within distance `e` of `C`, there exists a codeword tuple
`v : Fin (r + 1) → ι → F` in `C` whose correlated disagreement fraction is at most
`1 - (∏_{j=0}^r max 0 (M * (1 - e/n) - j)) / (∏_{j=0}^r (M - j))`. -/
theorem relaxed_correlatedAgreement_curve_universal
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {r e : ℕ}
    (hn : 0 < Fintype.card ι) (he : e ≤ Fintype.card ι)
    (u : Fin (r + 1) → ι → F) (S : Finset F) (hM : r + 1 ≤ S.card)
    (hS : ∀ β ∈ S, ∃ c ∈ C, hammingDist (curveEval u β) c ≤ e) :
    ∃ v : Fin (r + 1) → ι → F, (∀ j, v j ∈ C) ∧
      ((Finset.univ.filter (fun i => ∃ j, u j i ≠ v j i)).card : ℝ) / (Fintype.card ι : ℝ) ≤
        1 - (∏ j ∈ Finset.range (r + 1),
              max (0 : ℝ) ((S.card : ℝ) * (1 - (e : ℝ) / Fintype.card ι) - (j : ℝ))) /
            (∏ j ∈ Finset.range (r + 1), ((S.card : ℝ) - (j : ℝ))) := by
  classical
  set n := Fintype.card ι
  set M := S.card
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  choose c_wit hc_mem hc_dist using hS
  let c : F → ι → F := fun β => if h : β ∈ S then c_wit β h else 0
  have hc_wt : ∀ β ∈ S, n - e ≤ wtAgree (fun _ => 1) (curveEval u β) (c β) := fun β hβ => by
    have := wtAgree_one_add_hammingDist (curveEval u β) (c β)
    have : hammingDist (curveEval u β) (c β) ≤ e := by
      simpa only [c, hβ, ↓reduceDIte] using hc_dist β hβ
    omega
  have hsum_g : (M : ℝ) * (1 - (e : ℝ) / n) ≤
      (∑ i : ι, ((S.filter (fun β => curveEval u β i = c β i)).card : ℝ)) / n := by
    have havg := weighted_avg_agree_le hn one_pos (fun _ => 1) (fun _ => le_rfl) u c S hc_wt
    rwa [Nat.cast_one, one_mul, ← one_sub_natDiv_eq_sub_div hn he] at havg
  have hjensen := jensen_choose_sum hn (r + 1) _ ((M : ℝ) * (1 - (e : ℝ) / n)) hsum_g
  let PR := S.powersetCard (r + 1)
  let sharedAgree : Finset F → ℕ :=
    fun R => (Finset.univ.filter (fun i : ι => ∀ β ∈ R, curveEval u β i = c β i)).card
  have hPR_pos : 0 < PR.card := by rw [Finset.card_powersetCard]; exact Nat.choose_pos hM
  have hprod_M : (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ))) =
      ((Nat.factorial (r + 1) : ℕ) : ℝ) * (PR.card : ℝ) := by
    rw [Finset.card_powersetCard, ← fallingMax_natCast (r + 1) M, fallingMax_natCast_eq_prod hM]
  have hsum_ge : (PR.card : ℝ) * ((n : ℝ) * fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
      (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ)))) ≤ ∑ R ∈ PR, (sharedAgree R : ℝ) := by
    have hfact_pos : (0 : ℝ) < ((Nat.factorial (r + 1) : ℕ) : ℝ) :=
      Nat.cast_pos.2 (Nat.factorial_pos _)
    have hPR_ne : (PR.card : ℝ) ≠ 0 := (Nat.cast_pos.2 hPR_pos).ne'
    rw [show ∑ R ∈ PR, (sharedAgree R : ℝ) = ∑ i : ι, ((Nat.choose _ (r + 1) : ℕ) : ℝ) by
        exact_mod_cast sum_sharedAgree_powersetCard u c S,
      hprod_M,
      show (PR.card : ℝ) * ((n : ℝ) * fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
          (((Nat.factorial (r + 1) : ℕ) : ℝ) * (PR.card : ℝ))) =
        (n : ℝ) * fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
          ((Nat.factorial (r + 1) : ℕ) : ℝ) by field_simp [hfact_pos.ne', hPR_ne]]
    exact (div_le_iff₀' hfact_pos).2 hjensen
  obtain ⟨R, hRPR, hRagr⟩ := Finset.exists_le_of_card_mul_le_sum (Finset.card_pos.1 hPR_pos) hsum_ge
  obtain ⟨hRS, hRcard⟩ := Finset.mem_powersetCard.1 hRPR
  let v := lagrangeCodeTuple (r := r) R c
  refine ⟨v, fun j => lagrangeCodeTuple_mem R c
    (fun β hβ => by simpa only [c, hRS hβ, ↓reduceDIte] using hc_mem β (hRS hβ)) j, ?_⟩
  have hcard_agr : sharedAgree R ≤
      (Finset.univ.filter (fun i : ι => ∀ j : Fin (r + 1), u j i = v j i)).card :=
    Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      lagrange_coeff_eq_of_agree hRcard u c i (Finset.mem_filter.1 hi).2⟩
  have hdis_real :
      (sharedAgree R : ℝ) +
      ((Finset.univ.filter (fun i : ι => ∃ j : Fin (r + 1), u j i ≠ v j i)).card : ℝ) ≤ n := by
    exact_mod_cast (Nat.add_le_add_right hcard_agr _).trans_eq
      (by convert card_disagree_add_agree u v)
  rw [div_le_iff₀ hn_pos]
  change _ ≤ (1 - fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
    (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ)))) * (n : ℝ)
  rw [sub_mul, one_mul, div_mul_eq_mul_div, mul_comm _ (n : ℝ)]
  linarith

end Cslib.Code.LinearCodeIOPP
