/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.Quantum.PermutationInversion
public import Mathlib.Data.Fintype.Perm
import CslibFrontier.Foundations.GroupTheory.Perm.Counting
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.Chebyshev

/-!
# Average-Case Quantum Query Lower Bounds for Inverting a Random Permutation

This module gives an original **uniform average-case** strengthening of Ambainis's worst-case
permutation-inversion lower bound
(`CslibFrontier.Computability.QueryComplexity.Quantum.PermutationInversion`, [Ambainis2002],
Section 6.2, Theorem 7) over `π : Equiv.Perm ι` accessed through black-box value queries:

1. **Balanced-subpartition distinguishing bound (`sq_sub_avgMeasureProb_permInv_le`):** For any
   equal-size nonempty sets `I₀, I₁ : Finset ι` (not necessarily disjoint), any target `target : ι`,
   any event `S`, and any `T`-query value-query algorithm, the difference between the average
   acceptance probability conditioned on `π.symm target ∈ I₀` and that conditioned on
   `π.symm target ∈ I₁` obeys `(avgAcc₀ - avgAcc₁) ^ 2 ≤ 4 * T / √(#I₀)`.
   For disjoint sets, the proof applies the weighted progress bound
   `valueWeightedProgress_zero_sub_le` directly to Ambainis's transposition relation
   `permInvPermRel I₀ I₁ target` without passing to a worst-case pair, bounds each pair's acceptance
   gap via `norm_inner_sq_add_sq_measureProb_sub_le_one`, and aggregates over the `#I₀`-regular
   bipartite relation by Cauchy–Schwarz; overlapping sets reduce to the disjoint symmetric
   difference `(I₀ \ I₁, I₁ \ I₀)` by cancelling the common `I₀ ∩ I₁` sum.
2. **Balanced-partition decision bound (`avgCorrect_permInv_bound`):** When
   `I₀ ∪ I₁ = Finset.univ` (`Disjoint I₀ I₁`, `#I₀ = #I₁`), the uniform average probability
   `avgCorr` of correctly predicting whether `π.symm target ∈ I₀` obeys
   `(2 * avgCorr - 1) ^ 2 ≤ 4 * T / √(#I₀)`.
3. **Average-case full inversion (`avgSucc_permInversion_bound`,
   `avgSucc_permInversion_measureOut_bound`):** Averaging a disjoint pair of subsets of size
   `⌊|ι| / 2⌋` over all relabelings `τ : Equiv.Perm ι` yields, for every finite type `ι` (of even
   or odd cardinality) and any classical readout `out` whose uniform average inversion probability
   `avgSucc` over `π : Equiv.Perm ι` satisfies `1 / 2 ≤ avgSucc`,
   `(2 * avgSucc - 1) ^ 2 * √⌊|ι| / 2⌋ ≤ 4 * T`
   (sharp at `|ι| = 1` with `avgSucc = 1, T = 0` and at `|ι| = 2` with `avgSucc = 1 / 2, T = 0`).
   At average success `avgSucc ≥ 2 / 3`, this gives `|ι| / 2 ≤ 1296 * T ^ 2` for all `ι` and
   `|ι| ≤ 3888 * T ^ 2` for `2 ≤ |ι|` (`avgPermInversion_div_two_lower_bound`,
   `avgPermInversion_lower_bound`, `avgPermInversion_measureOut_lower_bound`), matching the
   worst-case constants of `PermutationInversion.lean`.

## Main results

* `Cslib.Quantum.sq_sub_avgMeasureProb_permInv_le`.
* `Cslib.Quantum.avgCorrect_permInv_bound`.
* `Cslib.Quantum.avgSucc_permInversion_bound`,
  `Cslib.Quantum.avgSucc_permInversion_measureOut_bound`.
* `Cslib.Quantum.avgPermInversion_div_two_lower_bound`,
  `Cslib.Quantum.avgPermInversion_lower_bound`,
  `Cslib.Quantum.avgPermInversion_measureOut_lower_bound`.

## References

* [A. Ambainis, *Quantum lower bounds by quantum arguments*][Ambainis2002], Section 6.2, Theorem 7
  (`arXiv:quant-ph/0002066v1`).
-/

public section

namespace Cslib.Quantum

open Finset

/-! ### Combinatorial fiber counts for `permInvLeft`, `permInvRight`, and `permInvPermRel` -/

section Combinatorics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `#(permInvLeft I target)` equals `#I` times the common point-stabilizer cardinality. -/
private theorem card_permInvLeft_eq_mul (I : Finset ι) (target o : ι) :
    #(permInvLeft I target) = #I * #{π : Equiv.Perm ι | π.symm o = o} := by
  have hfib (x y : ι) : #{π : Equiv.Perm ι | π.symm y = x} = (Fintype.card ι - 1).factorial :=
    (congrArg card (filter_congr fun _ _ => (Equiv.symm_apply_eq _).trans eq_comm)).trans
      (Equiv.Perm.card_filter_apply_eq x y)
  have hu : permInvLeft I target =
      I.biUnion fun i => univ.filter fun π : Equiv.Perm ι => π.symm target = i := by
    ext π
    simp [permInvLeft]
  rw [hu, card_biUnion]
  · simp only [hfib, sum_const, smul_eq_mul]
  · intro i _ j _ hij
    exact disjoint_left.mpr fun π h₁ h₂ =>
      hij ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)

private theorem card_permInvLeft_congr {I J : Finset ι} (hcard : #I = #J) (t₁ t₂ : ι) :
    #(permInvLeft I t₁) = #(permInvLeft J t₂) := by
  rw [card_permInvLeft_eq_mul I t₁ t₁, card_permInvLeft_eq_mul J t₂ t₁, hcard]

private theorem card_permInvLeft_pos {I : Finset ι} (hne : I.Nonempty) (target : ι) :
    0 < #(permInvLeft I target) := by
  obtain ⟨i, hi⟩ := hne
  exact Finset.card_pos.mpr
    ⟨Equiv.swap i target, mem_filter.mpr ⟨mem_univ _, by simp [Equiv.symm_swap, hi]⟩⟩

private theorem card_permInvPermRel_eq (I₀ I₁ : Finset ι) (target : ι) :
    #(permInvPermRel I₀ I₁ target) = #(permInvLeft I₀ target) * #I₁ := by
  rw [permInvPermRel, card_biUnion]
  · rw [sum_congr rfl fun π _ => card_image_of_injective _ fun j₁ j₂ hj => by
          simpa only [symm_mul_swap_self] using
            congrArg (fun τ : Equiv.Perm ι => τ.symm target) (Prod.mk.inj hj).2,
        sum_const, smul_eq_mul]
  · intro π₁ _ π₂ _ hne
    exact disjoint_left.mpr fun _ h₁ h₂ => by
      obtain ⟨_, -, rfl⟩ := mem_image.mp h₁
      obtain ⟨_, -, h₂⟩ := mem_image.mp h₂
      exact hne (Prod.mk.inj h₂).1.symm

end Combinatorics

/-! ### Average progress drop and balanced-subpartition lower bounds -/

/-- Pairwise product bound for the inverse-degree adversary weights on `permInvPermRel`. -/
private theorem one_le_mul_invDeg_weight_permInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I₀ I₁ : Finset ι} (hdisj : Disjoint I₀ I₁) (hcard : #I₀ = #I₁) (hne₀ : I₀.Nonempty)
    (target : ι) :
    let R := (permInvPermRel I₀ I₁ target).map (permPairEmb ι)
    ∀ p ∈ R, ∀ i, p.1 i ≠ p.2 i →
      (1 : ℝ) ^ 2 ≤
        (√(#I₀ : ℝ) / (#{q ∈ R | q.1 i ≠ q.2 i ∧ q.1 = p.1} : ℝ)) *
        (√(#I₀ : ℝ) / (#{q ∈ R | q.1 i ≠ q.2 i ∧ q.2 = p.2} : ℝ)) := by
  intro R p hp i hi
  have hm_pos : (0 : ℝ) < #I₀ := Nat.cast_pos.mpr (Finset.card_pos.mpr hne₀)
  obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
  have hp₁ : (0 : ℝ) < #{r ∈ R | r.1 i ≠ r.2 i ∧ r.1 = (permPairEmb ι q).1} :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, mem_filter.mpr ⟨hp, hi, rfl⟩⟩)
  have hp₂ : (0 : ℝ) < #{r ∈ R | r.1 i ≠ r.2 i ∧ r.2 = (permPairEmb ι q).2} :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, mem_filter.mpr ⟨hp, hi, rfl⟩⟩)
  have hmul : #{r ∈ R | r.1 i ≠ r.2 i ∧ r.1 = (permPairEmb ι q).1} *
      #{r ∈ R | r.1 i ≠ r.2 i ∧ r.2 = (permPairEmb ι q).2} ≤ #I₀ := by
    refine (le_of_eq ?_).trans
      ((card_permInvPermRel_diff_mul_le hdisj hq (by simpa only [permPairEmb_apply] using hi)).trans
        (by rw [← hcard, max_self]))
    congr 1 <;>
      · simp only [R, filter_map, card_map]
        exact congrArg card (filter_congr fun _ _ => by simp [DFunLike.coe_fn_eq])
  simp only [one_pow, div_mul_div_comm, Real.mul_self_sqrt hm_pos.le]
  exact (one_le_div (mul_pos hp₁ hp₂)).mpr (by exact_mod_cast hmul)

/-- Weighted adversary progress bound summed over `permInvPermRel I₀ I₁ target` (`#I₀ = #I₁`). -/
private theorem sum_one_sub_norm_inner_permInvPermRel_le {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (step : ι → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    {I₀ I₁ : Finset ι} (hdisj : Disjoint I₀ I₁) (hcard : #I₀ = #I₁) (hne₀ : I₀.Nonempty)
    (target : ι) :
    ∑ p ∈ permInvPermRel I₀ I₁ target,
      (1 - ‖inner ℂ (runValue step U ψ₀ ⇑p.1 T) (runValue step U ψ₀ ⇑p.2 T)‖) ≤
      2 * (T : ℝ) * (#(permInvLeft I₀ target) : ℝ) * √(#I₀ : ℝ) := by
  let Rperm := permInvPermRel I₀ I₁ target
  let R := Rperm.map (permPairEmb ι)
  let wt (sel : ((ι → ι) × (ι → ι)) → (ι → ι)) (p : (ι → ι) × (ι → ι)) (i : ι) : ℝ :=
    √(#I₀ : ℝ) / (#{q ∈ R | q.1 i ≠ q.2 i ∧ sel q = sel p} : ℝ)
  have htel := valueWeightedProgress_zero_sub_le step U hψ₀ R (fun _ => 1)
    (wt Prod.fst) (wt Prod.snd) (fun _ => √(#I₀ : ℝ)) (fun _ => √(#I₀ : ℝ))
    (fun _ _ => zero_le_one) (fun _ _ _ _ => by positivity) (fun _ _ _ _ => by positivity)
    (one_le_mul_invDeg_weight_permInv hdisj hcard hne₀ target)
    (fun _ _ _ =>
      sum_le_of_eq_div_card (Real.sqrt_nonneg _) fun _ hp => (mem_filter.mp hp).2.2 ▸ rfl)
    (fun _ _ _ =>
      sum_le_of_eq_div_card (Real.sqrt_nonneg _) fun _ hp => (mem_filter.mp hp).2.2 ▸ rfl)
    T
  rw [valueWeightedProgress_zero step U hψ₀ R (fun _ => 1)] at htel
  have hfst : #(R.image Prod.fst) ≤ #(permInvLeft I₀ target) :=
    (card_le_card (t := (permInvLeft I₀ target).image fun π : Equiv.Perm ι => (⇑π : ι → ι))
      fun _ hx => by
        obtain ⟨_, hp, rfl⟩ := mem_image.mp hx
        obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
        exact mem_image.mpr
          ⟨q.1, mem_filter.mpr ⟨mem_univ _, (mem_permInvPermRel.mp hq).1⟩, by simp⟩
    ).trans card_image_le
  have hsnd : #(R.image Prod.snd) ≤ #(permInvLeft I₀ target) :=
    ((card_le_card (t := (permInvRight I₁ target).image fun σ : Equiv.Perm ι => (⇑σ : ι → ι))
      fun _ hy => by
        obtain ⟨_, hp, rfl⟩ := mem_image.mp hy
        obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
        exact mem_image.mpr
          ⟨q.2, mem_filter.mpr ⟨mem_univ _, (mem_permInvPermRel.mp hq).2.1⟩, by simp⟩
    ).trans card_image_le).trans_eq (card_permInvLeft_congr hcard.symm target target)
  have hlhs : ∑ p ∈ Rperm,
      (1 - ‖inner ℂ (runValue step U ψ₀ ⇑p.1 T) (runValue step U ψ₀ ⇑p.2 T)‖) =
      (∑ _p ∈ R, (1 : ℝ)) - valueWeightedProgress step U ψ₀ R (fun _ => 1) T := by
    rw [valueWeightedProgress, sum_sub_distrib, sum_map, sum_map]
    simp only [permPairEmb_apply, one_mul]
  rw [hlhs]
  refine htel.trans ?_
  simp only [sum_const, nsmul_eq_mul, ← add_mul, ← mul_assoc]
  calc (T : ℝ) * (#(R.image Prod.fst) + #(R.image Prod.snd)) * √(#I₀ : ℝ)
      ≤ (T : ℝ) * (#(permInvLeft I₀ target) + #(permInvLeft I₀ target)) * √(#I₀ : ℝ) := by
        gcongr
    _ = 2 * (T : ℝ) * (#(permInvLeft I₀ target) : ℝ) * √(#I₀ : ℝ) := by ring

/-- Fiber sum of `acc p.1` over `permInvPermRel I₀ I₁ target` when `I₁` is nonempty. -/
private theorem sum_fst_permInvPermRel_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I₀ I₁ : Finset ι} (hne₁ : I₁.Nonempty) (target : ι) (acc : Equiv.Perm ι → ℝ) :
    ∑ p ∈ permInvPermRel I₀ I₁ target, acc p.1 =
      (#I₁ : ℝ) * ∑ π ∈ permInvLeft I₀ target, acc π := by
  let Rperm := permInvPermRel I₀ I₁ target
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := permInvLeft I₀ target)
    (fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_permInvPermRel.mp hp).1⟩), mul_sum]
  refine sum_congr rfl fun π hπ => ?_
  obtain ⟨j₀, hj₀⟩ := hne₁
  have hp₀ : (π, π * Equiv.swap (π.symm target) j₀) ∈ Rperm :=
    mem_permInvPermRel.mpr ⟨(mem_filter.mp hπ).2, by rwa [symm_mul_swap_self],
      by rw [symm_mul_swap_self]⟩
  have hcf : #{p ∈ Rperm | p.1 = π} = #I₁ := card_permInvPermRel_fst hp₀
  exact (sum_congr rfl fun _ hx => congrArg acc (mem_filter.mp hx).2).trans
    (by rw [sum_const, hcf, nsmul_eq_mul])

/-- Exact fiber sum of `acc p.1 - acc p.2` over the `#I₀`-regular relation
`permInvPermRel I₀ I₁ target` (`#I₀ = #I₁ > 0`). -/
private theorem sum_sub_permInvPermRel_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I₀ I₁ : Finset ι} (hcard : #I₀ = #I₁) (hne₀ : I₀.Nonempty) (target : ι)
    (acc : Equiv.Perm ι → ℝ) :
    ∑ p ∈ permInvPermRel I₀ I₁ target, (acc p.1 - acc p.2) =
      (#I₀ : ℝ) * ((∑ π ∈ permInvLeft I₀ target, acc π) -
        ∑ σ ∈ permInvRight I₁ target, acc σ) := by
  have hne₁ : I₁.Nonempty := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hne₀)
  have h₁ : ∑ p ∈ permInvPermRel I₀ I₁ target, acc p.1 =
      (#I₀ : ℝ) * ∑ π ∈ permInvLeft I₀ target, acc π := by
    rw [sum_fst_permInvPermRel_eq hne₁ target acc, hcard]
  have h₂ : ∑ p ∈ permInvPermRel I₀ I₁ target, acc p.2 =
      (#I₀ : ℝ) * ∑ σ ∈ permInvRight I₁ target, acc σ := by
    have hswap := sum_fst_permInvPermRel_eq (I₀ := I₁) (I₁ := I₀) hne₀ target acc
    rw [← permInvPermRel_swap I₀ I₁ target, sum_map] at hswap
    exact hswap
  rw [sum_sub_distrib, h₁, h₂, mul_sub]

/-- Disjoint-set case of `sq_sub_avgMeasureProb_permInv_le`. -/
private theorem sq_sub_avgMeasureProb_permInv_le_of_disjoint {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (step : ι → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S : Finset (ι × V × W))
    {I₀ I₁ : Finset ι} (hdisj : Disjoint I₀ I₁) (hcard : #I₀ = #I₁) (hne₀ : I₀.Nonempty)
    (target : ι) :
    ((∑ π ∈ permInvLeft I₀ target, measureProb (runValue step U ψ₀ ⇑π T) S) /
        (#(permInvLeft I₀ target) : ℝ) -
      (∑ σ ∈ permInvRight I₁ target, measureProb (runValue step U ψ₀ ⇑σ T) S) /
        (#(permInvRight I₁ target) : ℝ)) ^ 2 ≤
      4 * (T : ℝ) / √(#I₀ : ℝ) := by
  have hfinal_norm : ∀ π : Equiv.Perm ι, ‖runValue step U ψ₀ ⇑π T‖ = 1 := fun _ => by
    rw [norm_runValue, hψ₀]
  let Rperm := permInvPermRel I₀ I₁ target
  let acc (π : Equiv.Perm ι) : ℝ := measureProb (runValue step U ψ₀ ⇑π T) S
  have hm_pos : (0 : ℝ) < #I₀ := Nat.cast_pos.mpr (Finset.card_pos.mpr hne₀)
  have hsqrt_pos : 0 < √(#I₀ : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hL_eq : #(permInvLeft I₀ target) = #(permInvRight I₁ target) :=
    card_permInvLeft_congr hcard target target
  have hL_pos : (0 : ℝ) < #(permInvLeft I₀ target) :=
    Nat.cast_pos.mpr (card_permInvLeft_pos hne₀ target)
  have hR_card : (#Rperm : ℝ) = (#(permInvLeft I₀ target) : ℝ) * (#I₀ : ℝ) := by
    rw [card_permInvPermRel_eq, ← hcard, Nat.cast_mul]
  have hR_pos : (0 : ℝ) < #Rperm := hR_card ▸ mul_pos hL_pos hm_pos
  set gap : ℝ := (∑ π ∈ permInvLeft I₀ target, acc π) / (#(permInvLeft I₀ target) : ℝ) -
    (∑ σ ∈ permInvRight I₁ target, acc σ) / (#(permInvRight I₁ target) : ℝ)
  have hsum : ∑ p ∈ Rperm, (acc p.1 - acc p.2) = (#Rperm : ℝ) * gap := by
    rw [sum_sub_permInvPermRel_eq hcard hne₀ target acc, hR_card]
    simp only [gap, ← hL_eq]
    field_simp
  have hsq : ∑ p ∈ Rperm, (acc p.1 - acc p.2) ^ 2 ≤
      4 * (T : ℝ) * (#(permInvLeft I₀ target) : ℝ) * √(#I₀ : ℝ) := by
    have hstep : ∀ p ∈ Rperm,
        (acc p.1 - acc p.2) ^ 2 ≤
          2 * (1 - ‖inner ℂ (runValue step U ψ₀ ⇑p.1 T) (runValue step U ψ₀ ⇑p.2 T)‖) :=
      fun p _ => by
        have hov := norm_inner_sq_add_sq_measureProb_sub_le_one
          (hfinal_norm p.1) (hfinal_norm p.2) S
        nlinarith [sq_nonneg
          (1 - ‖inner ℂ (runValue step U ψ₀ ⇑p.1 T) (runValue step U ψ₀ ⇑p.2 T)‖)]
    have hdrop := sum_one_sub_norm_inner_permInvPermRel_le step U hψ₀ T hdisj hcard hne₀ target
    have hle := (sum_le_sum hstep).trans_eq (mul_sum _ _ _).symm
    linarith
  have hcs : ((#Rperm : ℝ) * gap) ^ 2 ≤
      (#Rperm : ℝ) * (4 * (T : ℝ) * (#(permInvLeft I₀ target) : ℝ) * √(#I₀ : ℝ)) := by
    rw [← hsum]
    exact (sq_sum_le_card_mul_sum_sq (s := Rperm) (f := fun p => acc p.1 - acc p.2)).trans
      (by gcongr)
  have hdiv : gap ^ 2 ≤
      4 * (T : ℝ) * (#(permInvLeft I₀ target) : ℝ) * √(#I₀ : ℝ) / (#Rperm : ℝ) := by
    rw [le_div_iff₀ hR_pos]
    exact le_of_mul_le_mul_left (by nlinarith) hR_pos
  refine hdiv.trans_eq ?_
  rw [hR_card, div_eq_div_iff (mul_ne_zero hL_pos.ne' hm_pos.ne') hsqrt_pos.ne']
  have hsq_sqrt : √(#I₀ : ℝ) * √(#I₀ : ℝ) = (#I₀ : ℝ) := Real.mul_self_sqrt hm_pos.le
  linear_combination 4 * (T : ℝ) * (#(permInvLeft I₀ target) : ℝ) * hsq_sqrt

/-- Cancelling the common `I₀ ∩ I₁` permutations reduces the numerator difference on `(I₀, I₁)`
to the disjoint symmetric difference `(I₀ \ I₁, I₁ \ I₀)`. -/
private theorem sum_permInvLeft_sub_eq_sdiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I₀ I₁ : Finset ι) (target : ι) (acc : Equiv.Perm ι → ℝ) :
    (∑ π ∈ permInvLeft I₀ target, acc π) - (∑ σ ∈ permInvRight I₁ target, acc σ) =
      (∑ π ∈ permInvLeft (I₀ \ I₁) target, acc π) -
        (∑ σ ∈ permInvRight (I₁ \ I₀) target, acc σ) := by
  have hsplit (J K : Finset ι) :
      ∑ π ∈ permInvLeft J target, acc π =
        (∑ π ∈ permInvLeft (J \ K) target, acc π) + ∑ π ∈ permInvLeft (J ∩ K) target, acc π := by
    have hdisjP : Disjoint (permInvLeft (J \ K) target) (permInvLeft (J ∩ K) target) :=
      disjoint_left.mpr fun _ h₁ h₂ =>
        (mem_sdiff.mp (mem_filter.mp h₁).2).2 (mem_inter.mp (mem_filter.mp h₂).2).2
    have hunionP : permInvLeft (J \ K) target ∪ permInvLeft (J ∩ K) target =
        permInvLeft J target := by
      ext π
      by_cases hK : π.symm target ∈ K <;> simp [permInvLeft, hK]
    rw [← hunionP, sum_union hdisjP]
  change (∑ π ∈ permInvLeft I₀ target, acc π) - (∑ σ ∈ permInvLeft I₁ target, acc σ) =
    (∑ π ∈ permInvLeft (I₀ \ I₁) target, acc π) - (∑ σ ∈ permInvLeft (I₁ \ I₀) target, acc σ)
  rw [hsplit I₀ I₁, hsplit I₁ I₀, inter_comm I₁ I₀]
  ring

/-- **Average-case quantum query lower bound for equal-size permutation-inversion subsets:**
for any `T`-query value-query algorithm and any equal-size nonempty sets `I₀, I₁ : Finset ι`
(not necessarily disjoint), the squared gap between the average acceptance probabilities on
`permInvLeft I₀ target` and `permInvRight I₁ target` is at most `4 * T / √(#I₀)`. -/
theorem sq_sub_avgMeasureProb_permInv_le {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (step : ι → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S : Finset (ι × V × W))
    {I₀ I₁ : Finset ι} (hcard : #I₀ = #I₁) (hne₀ : I₀.Nonempty)
    (target : ι) :
    ((∑ π ∈ permInvLeft I₀ target, measureProb (runValue step U ψ₀ ⇑π T) S) /
        (#(permInvLeft I₀ target) : ℝ) -
      (∑ σ ∈ permInvRight I₁ target, measureProb (runValue step U ψ₀ ⇑σ T) S) /
        (#(permInvRight I₁ target) : ℝ)) ^ 2 ≤
      4 * (T : ℝ) / √(#I₀ : ℝ) := by
  set A : Finset ι := I₀ \ I₁
  set B : Finset ι := I₁ \ I₀
  let acc (π : Equiv.Perm ι) : ℝ := measureProb (runValue step U ψ₀ ⇑π T) S
  have hcardAB : #A = #B := by finset_card
  have hdiff : (∑ π ∈ permInvLeft I₀ target, acc π) - (∑ σ ∈ permInvRight I₁ target, acc σ) =
      (∑ π ∈ permInvLeft A target, acc π) - (∑ σ ∈ permInvRight B target, acc σ) :=
    sum_permInvLeft_sub_eq_sdiff I₀ I₁ target acc
  have hL_eq : #(permInvLeft I₀ target) = #(permInvRight I₁ target) :=
    card_permInvLeft_congr hcard target target
  rcases A.eq_empty_or_nonempty with hA0 | hAne
  · have hB0 : B = ∅ := card_eq_zero.mp (hcardAB.symm.trans (by simp [hA0]))
    have hzero : (∑ π ∈ permInvLeft I₀ target, acc π) / (#(permInvLeft I₀ target) : ℝ) -
        (∑ σ ∈ permInvRight I₁ target, acc σ) / (#(permInvRight I₁ target) : ℝ) = 0 := by
      rw [← hL_eq, ← sub_div, hdiff, hA0, hB0]
      simp [permInvLeft, permInvRight]
    rw [hzero, sq, mul_zero]
    positivity
  · have hbase := sq_sub_avgMeasureProb_permInv_le_of_disjoint step U hψ₀ T S
      disjoint_sdiff_sdiff hcardAB hAne target
    have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr (Finset.card_pos.mpr hAne)
    have hI₀_pos : (0 : ℝ) < #I₀ := Nat.cast_pos.mpr (Finset.card_pos.mpr hne₀)
    have hLA_eq : #(permInvLeft A target) = #(permInvRight B target) :=
      card_permInvLeft_congr hcardAB target target
    have hstab_pos : (0 : ℝ) < #{π : Equiv.Perm ι | π.symm target = target} :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)
    have hratio : (#(permInvLeft A target) : ℝ) / (#(permInvLeft I₀ target) : ℝ) =
        (#A : ℝ) / (#I₀ : ℝ) := by
      rw [card_permInvLeft_eq_mul A target target, card_permInvLeft_eq_mul I₀ target target,
        Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hstab_pos.ne']
    have hscale :
        (∑ π ∈ permInvLeft I₀ target, acc π) / (#(permInvLeft I₀ target) : ℝ) -
          (∑ σ ∈ permInvRight I₁ target, acc σ) / (#(permInvRight I₁ target) : ℝ) =
        ((#A : ℝ) / (#I₀ : ℝ)) *
          ((∑ π ∈ permInvLeft A target, acc π) / (#(permInvLeft A target) : ℝ) -
            (∑ σ ∈ permInvRight B target, acc σ) / (#(permInvRight B target) : ℝ)) := by
      have hLA_pos : (0 : ℝ) < #(permInvLeft A target) :=
        Nat.cast_pos.mpr (card_permInvLeft_pos hAne target)
      rw [← hL_eq, ← sub_div, hdiff, ← hLA_eq, ← sub_div, ← hratio]
      field_simp
    rw [hscale, mul_pow]
    have hA_le : (#A : ℝ) ≤ #I₀ := Nat.cast_le.mpr (card_le_card sdiff_subset)
    calc ((#A : ℝ) / (#I₀ : ℝ)) ^ 2 *
            ((∑ π ∈ permInvLeft A target, acc π) / (#(permInvLeft A target) : ℝ) -
              (∑ σ ∈ permInvRight B target, acc σ) / (#(permInvRight B target) : ℝ)) ^ 2
        ≤ ((#A : ℝ) / (#I₀ : ℝ)) ^ 2 * (4 * (T : ℝ) / √(#A : ℝ)) := by gcongr
      _ = 4 * (T : ℝ) * ((#A : ℝ) * √(#A : ℝ)) / (#I₀ : ℝ) ^ 2 := by
          field_simp
          rw [Real.sq_sqrt hA_pos.le]
          ring
      _ ≤ 4 * (T : ℝ) * ((#I₀ : ℝ) * √(#I₀ : ℝ)) / (#I₀ : ℝ) ^ 2 := by gcongr
      _ = 4 * (T : ℝ) / √(#I₀ : ℝ) := by
          field_simp
          rw [Real.sq_sqrt hI₀_pos.le]

/-! ### Balanced-partition average-case decision lower bounds -/

/-- **Average-case quantum query lower bound for a balanced permutation-inversion partition:**
for any balanced partition `I₀, I₁` of `ι` (`Disjoint I₀ I₁`, `I₀ ∪ I₁ = univ`, `#I₀ = #I₁`),
the uniform average probability `avgCorr` over `π : Equiv.Perm ι` of correctly deciding whether
`π.symm target ∈ I₀` obeys `(2 * avgCorr - 1) ^ 2 ≤ 4 * T / √(#I₀)`. -/
theorem avgCorrect_permInv_bound {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (step : ι → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S : Finset (ι × V × W))
    {I₀ I₁ : Finset ι} (hdisj : Disjoint I₀ I₁) (hunion : I₀ ∪ I₁ = univ)
    (hcard : #I₀ = #I₁) (target : ι) :
    let avgCorr : ℝ :=
      (∑ π : Equiv.Perm ι,
        if π.symm target ∈ I₀ then measureProb (runValue step U ψ₀ ⇑π T) S
        else 1 - measureProb (runValue step U ψ₀ ⇑π T) S) / (Fintype.card (Equiv.Perm ι) : ℝ)
    (2 * avgCorr - 1) ^ 2 ≤ 4 * (T : ℝ) / √(#I₀ : ℝ) := by
  intro avgCorr
  have hne₀ : I₀.Nonempty := by
    rcases mem_union.mp (hunion.symm ▸ mem_univ target) with h₀ | h₁
    · exact ⟨target, h₀⟩
    · exact Finset.card_pos.mp (hcard.symm ▸ Finset.card_pos.mpr ⟨target, h₁⟩)
  have hdisjP : Disjoint (permInvLeft I₀ target) (permInvRight I₁ target) :=
    disjoint_left.mpr fun _ h₁ h₂ =>
      disjoint_left.mp hdisj (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
  have hunionP : permInvLeft I₀ target ∪ permInvRight I₁ target = univ := by
    ext π
    simpa [permInvLeft, permInvRight] using mem_union.mp (hunion.symm ▸ mem_univ (π.symm target))
  have hL_eq : #(permInvLeft I₀ target) = #(permInvRight I₁ target) :=
    card_permInvLeft_congr hcard target target
  have hL_pos : (0 : ℝ) < #(permInvLeft I₀ target) :=
    Nat.cast_pos.mpr (card_permInvLeft_pos hne₀ target)
  have htot : Fintype.card (Equiv.Perm ι) = 2 * #(permInvLeft I₀ target) := by finset_card
  let acc (π : Equiv.Perm ι) : ℝ := measureProb (runValue step U ψ₀ ⇑π T) S
  have hsum : ∑ π : Equiv.Perm ι, (if π.symm target ∈ I₀ then acc π else 1 - acc π) =
      (∑ π ∈ permInvLeft I₀ target, acc π) +
        ((#(permInvLeft I₀ target) : ℝ) - ∑ σ ∈ permInvRight I₁ target, acc σ) := by
    rw [← hunionP, sum_union hdisjP]
    congr 1
    · exact sum_congr rfl fun π hπ => by simp [(mem_filter.mp hπ).2]
    · calc ∑ σ ∈ permInvRight I₁ target, (if σ.symm target ∈ I₀ then acc σ else 1 - acc σ)
          = ∑ σ ∈ permInvRight I₁ target, (1 - acc σ) :=
            sum_congr rfl fun σ hσ => by
              simp [show σ.symm target ∉ I₀ from fun h =>
                disjoint_left.mp hdisj h (mem_filter.mp hσ).2]
        _ = (#(permInvLeft I₀ target) : ℝ) - ∑ σ ∈ permInvRight I₁ target, acc σ := by
            rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hL_eq]
  have heq : 2 * avgCorr - 1 =
      (∑ π ∈ permInvLeft I₀ target, acc π) / (#(permInvLeft I₀ target) : ℝ) -
      (∑ σ ∈ permInvRight I₁ target, acc σ) / (#(permInvRight I₁ target) : ℝ) := by
    dsimp only [avgCorr]
    rw [hsum, htot, ← hL_eq, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring
  rw [heq]
  exact sq_sub_avgMeasureProb_permInv_le step U hψ₀ T S hcard hne₀ target

/-! ### Average-case full permutation inversion across all finite types (even or odd `|ι|`) -/

/-- Averaging `∑ π ∈ permInvLeft (J.map τ) target, p π` over all relabelings `τ : Equiv.Perm ι`
counts every permutation `π` with multiplicity `#(permInvLeft J target)`. -/
private theorem sum_permInvLeft_map_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (target : ι) (p : Equiv.Perm ι → ℝ) :
    ∑ τ : Equiv.Perm ι, ∑ π ∈ permInvLeft (J.map τ.toEmbedding) target, p π =
      (#(permInvLeft J target) : ℝ) * ∑ π : Equiv.Perm ι, p π := by
  have hmem : ∀ (τ π : Equiv.Perm ι),
      π ∈ permInvLeft (J.map τ.toEmbedding) target ↔ τ ∈ permInvLeft J (π.symm target) := by
    intro τ π
    simp only [permInvLeft, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨a, ha, h⟩ => by simpa [← h] using ha,
      fun h => ⟨τ.symm (π.symm target), h, τ.apply_symm_apply _⟩⟩
  calc ∑ τ : Equiv.Perm ι, ∑ π ∈ permInvLeft (J.map τ.toEmbedding) target, p π
      = ∑ τ : Equiv.Perm ι, ∑ π : Equiv.Perm ι,
          if τ ∈ permInvLeft J (π.symm target) then p π else 0 :=
        sum_congr rfl fun τ _ => by
          rw [← sum_filter]
          refine congrArg (∑ π ∈ ·, p π) ?_
          ext π
          simp [hmem τ π]
    _ = ∑ π : Equiv.Perm ι, (#(permInvLeft J (π.symm target)) : ℝ) * p π := by
        rw [sum_comm]
        exact sum_congr rfl fun π _ => by
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    _ = (#(permInvLeft J target) : ℝ) * ∑ π : Equiv.Perm ι, p π := by
        rw [mul_sum]
        exact sum_congr rfl fun π _ => by
          rw [card_permInvLeft_congr rfl (π.symm target) target]

/-- By averaging a disjoint pair of `m`-subsets over `Equiv.Perm ι`, there exist disjoint
`I₀, I₁ : Finset ι` of size `m` whose conditioned averages of `p` sum to at least twice the uniform
average of `p`. -/
private theorem exists_disjoint_permInv_avg_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 0 < m) (h2m : 2 * m ≤ Fintype.card ι) (target : ι) (p : Equiv.Perm ι → ℝ) :
    ∃ I₀ I₁ : Finset ι, Disjoint I₀ I₁ ∧ #I₀ = m ∧ #I₁ = m ∧
      2 * ((∑ π : Equiv.Perm ι, p π) / (Fintype.card (Equiv.Perm ι) : ℝ)) ≤
        (∑ π ∈ permInvLeft I₀ target, p π) / (#(permInvLeft I₀ target) : ℝ) +
          (∑ σ ∈ permInvRight I₁ target, p σ) / (#(permInvRight I₁ target) : ℝ) := by
  obtain ⟨J₀, -, hJ₀⟩ := exists_subset_card_eq (show m ≤ #(univ : Finset ι) by finset_card)
  obtain ⟨J₁, hJ₁_sub, hJ₁⟩ := exists_subset_card_eq (show m ≤ #(univ \ J₀) by finset_card)
  have hdisjJ : Disjoint J₀ J₁ :=
    disjoint_left.mpr fun _ h₀ h₁ => (mem_sdiff.mp (hJ₁_sub h₁)).2 h₀
  set L : ℕ := #(permInvLeft J₀ target)
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr
    (card_permInvLeft_pos (Finset.card_pos.mp (hJ₀ ▸ hm)) target)
  let g (τ : Equiv.Perm ι) : ℝ :=
    (∑ π ∈ permInvLeft (J₀.map τ.toEmbedding) target, p π) / (L : ℝ) +
      (∑ σ ∈ permInvRight (J₁.map τ.toEmbedding) target, p σ) / (L : ℝ)
  set c : ℝ := 2 * ((∑ π : Equiv.Perm ι, p π) / (Fintype.card (Equiv.Perm ι) : ℝ))
  have hsum_g : ∑ _τ : Equiv.Perm ι, c ≤ ∑ τ : Equiv.Perm ι, g τ := by
    have hN : (0 : ℝ) < Fintype.card (Equiv.Perm ι) := Nat.cast_pos.mpr Fintype.card_pos
    have hR : ∀ τ : Equiv.Perm ι, permInvRight (J₁.map τ.toEmbedding) target =
        permInvLeft (J₁.map τ.toEmbedding) target := fun _ => rfl
    have hL₁ : #(permInvLeft J₁ target) = L := card_permInvLeft_congr (hJ₁.trans hJ₀.symm) _ _
    refine le_of_eq ?_
    simp only [c, g, sum_const, nsmul_eq_mul, sum_add_distrib, ← sum_div, hR,
      sum_permInvLeft_map_eq, hL₁, card_univ]
    field_simp
    ring
  obtain ⟨τ, -, hτ⟩ := exists_le_of_sum_le univ_nonempty hsum_g
  refine ⟨J₀.map τ.toEmbedding, J₁.map τ.toEmbedding,
    by simpa [Finset.disjoint_iff_inter_eq_empty, ← Finset.map_inter] using hdisjJ,
    by rw [card_map, hJ₀], by rw [card_map, hJ₁], ?_⟩
  rwa [show #(permInvLeft (J₀.map τ.toEmbedding) target) = L from
      card_permInvLeft_congr (card_map _) target target,
    show #(permInvRight (J₁.map τ.toEmbedding) target) = L from
      card_permInvLeft_congr (by rw [card_map, hJ₁, hJ₀]) target target]

/-- **Average-case quantum query lower bound for inverting a uniformly random permutation**
(original uniform average-case strengthening of [Ambainis2002], Section 6.2, Theorem 7): for any
finite type `ι`, target `target : ι`, and classical readout `out : (ι × V × W) → ι` whose uniform
average success probability `avgSucc` over `π : Equiv.Perm ι` satisfies `1 / 2 ≤ avgSucc`,
`(2 * avgSucc - 1) ^ 2 * √⌊|ι| / 2⌋ ≤ 4 * T`. -/
theorem avgSucc_permInversion_bound {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (step : ι → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : (ι × V × W) → ι) (target : ι)
    (havg : (1 / 2 : ℝ) ≤
      (∑ π : Equiv.Perm ι,
        measureProb (runValue step U ψ₀ ⇑π T) (univ.filter fun x => out x = π.symm target)) /
        (Fintype.card (Equiv.Perm ι) : ℝ)) :
    let avgSucc : ℝ :=
      (∑ π : Equiv.Perm ι,
        measureProb (runValue step U ψ₀ ⇑π T) (univ.filter fun x => out x = π.symm target)) /
        (Fintype.card (Equiv.Perm ι) : ℝ)
    (2 * avgSucc - 1) ^ 2 * √((Fintype.card ι / 2 : ℕ) : ℝ) ≤ 4 * (T : ℝ) := by
  intro avgSucc
  classical
  have hfinal_norm : ∀ π : Equiv.Perm ι, ‖runValue step U ψ₀ ⇑π T‖ = 1 := fun _ => by
    rw [norm_runValue, hψ₀]
  set m : ℕ := Fintype.card ι / 2
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · simp [hm0]
  let p (π : Equiv.Perm ι) : ℝ :=
    measureProb (runValue step U ψ₀ ⇑π T) (univ.filter fun x => out x = π.symm target)
  obtain ⟨I₀, I₁, hdisj, hI₀, hI₁, hge⟩ :=
    exists_disjoint_permInv_avg_ge hm (Nat.mul_div_le _ 2) target p
  let S : Finset (ι × V × W) := univ.filter fun x => out x ∈ I₀
  have hne₀ : I₀.Nonempty := Finset.card_pos.mp (hI₀ ▸ hm)
  have hL₀_pos : (0 : ℝ) < #(permInvLeft I₀ target) :=
    Nat.cast_pos.mpr (card_permInvLeft_pos hne₀ target)
  have hL₁_pos : (0 : ℝ) < #(permInvRight I₁ target) :=
    Nat.cast_pos.mpr (card_permInvLeft_pos (Finset.card_pos.mp (hI₁ ▸ hm)) target)
  have hle₀ : (∑ π ∈ permInvLeft I₀ target, p π) / (#(permInvLeft I₀ target) : ℝ) ≤
      (∑ π ∈ permInvLeft I₀ target, measureProb (runValue step U ψ₀ ⇑π T) S) /
        (#(permInvLeft I₀ target) : ℝ) := by
    gcongr with π hπ
    exact measureProb_mono _ fun x hx =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2 ▸ (mem_filter.mp hπ).2⟩
  have hle₁ : (∑ σ ∈ permInvRight I₁ target, measureProb (runValue step U ψ₀ ⇑σ T) S) /
        (#(permInvRight I₁ target) : ℝ) ≤
      1 - (∑ σ ∈ permInvRight I₁ target, p σ) / (#(permInvRight I₁ target) : ℝ) := by
    have hpt : ∀ σ ∈ permInvRight I₁ target,
        measureProb (runValue step U ψ₀ ⇑σ T) S ≤ 1 - p σ := fun σ hσ => by
      have hd : (univ.filter fun x => out x = σ.symm target) ⊆ Sᶜ := fun _ hx =>
        mem_compl.mpr fun hS => disjoint_left.mp hdisj
          (mem_filter.mp hS).2 ((mem_filter.mp hx).2 ▸ (mem_filter.mp hσ).2)
      have hu : p σ ≤ 1 - measureProb (runValue step U ψ₀ ⇑σ T) S := by
        refine (measureProb_mono (runValue step U ψ₀ ⇑σ T) hd).trans ?_
        rw [measureProb_compl, hfinal_norm σ, one_pow]
      linarith
    calc (∑ σ ∈ permInvRight I₁ target, measureProb (runValue step U ψ₀ ⇑σ T) S) /
            (#(permInvRight I₁ target) : ℝ)
        ≤ (∑ σ ∈ permInvRight I₁ target, (1 - p σ)) / (#(permInvRight I₁ target) : ℝ) := by
          gcongr with σ hσ
          exact hpt σ hσ
      _ = 1 - (∑ σ ∈ permInvRight I₁ target, p σ) / (#(permInvRight I₁ target) : ℝ) := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sub_div, div_self hL₁_pos.ne']
  have hbase := sq_sub_avgMeasureProb_permInv_le step U hψ₀ T S (hI₀.trans hI₁.symm)
    hne₀ target
  rw [hI₀, le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))] at hbase
  have hgap : 2 * avgSucc - 1 ≤
      (∑ π ∈ permInvLeft I₀ target, measureProb (runValue step U ψ₀ ⇑π T) S) /
        (#(permInvLeft I₀ target) : ℝ) -
      (∑ σ ∈ permInvRight I₁ target, measureProb (runValue step U ψ₀ ⇑σ T) S) /
        (#(permInvRight I₁ target) : ℝ) := by linarith
  exact (mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hgap) (Real.sqrt_nonneg _)).trans hbase

/-- Real-valued readout probability for `measureOut` equals `measureProb` on the matching fiber. -/
private theorem measureOut_permInv_toReal {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (step : ι → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : (ι × V × W) → ι) (target : ι) (π : Equiv.Perm ι) :
    (measureOut (runValue step U ψ₀ ⇑π T) (by rw [norm_runValue, hψ₀]) out
        (π.symm target)).toReal =
      measureProb (runValue step U ψ₀ ⇑π T) (univ.filter fun x => out x = π.symm target) := by
  rw [measureOut_eq_ofReal_measureProb, ENNReal.toReal_ofReal (measureProb_nonneg _ _)]

/-- `PMF` (`measureOut`) form of `avgSucc_permInversion_bound`. -/
theorem avgSucc_permInversion_measureOut_bound {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (step : ι → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : (ι × V × W) → ι) (target : ι)
    (havg : (1 / 2 : ℝ) ≤
      (∑ π : Equiv.Perm ι,
        (measureOut (runValue step U ψ₀ ⇑π T) (by rw [norm_runValue, hψ₀]) out
          (π.symm target)).toReal) / (Fintype.card (Equiv.Perm ι) : ℝ)) :
    let avgSucc : ℝ :=
      (∑ π : Equiv.Perm ι,
        (measureOut (runValue step U ψ₀ ⇑π T) (by rw [norm_runValue, hψ₀]) out
          (π.symm target)).toReal) / (Fintype.card (Equiv.Perm ι) : ℝ)
    (2 * avgSucc - 1) ^ 2 * √((Fintype.card ι / 2 : ℕ) : ℝ) ≤ 4 * (T : ℝ) := by
  simp_rw [measureOut_permInv_toReal step U hψ₀ T out target] at havg ⊢
  exact avgSucc_permInversion_bound step U hψ₀ T out target havg

/-- **Bounded-error (`2 / 3`) average-case permutation-inversion lower bound (`⌊|ι| / 2⌋` form):**
any `T`-query quantum algorithm inverting a uniformly random permutation `π : Equiv.Perm ι` at
`target` with average success probability at least `2 / 3` satisfies `|ι| / 2 ≤ 1296 * T ^ 2`. -/
theorem avgPermInversion_div_two_lower_bound {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (step : ι → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : (ι × V × W) → ι) (target : ι)
    (havg : (2 / 3 : ℝ) ≤
      (∑ π : Equiv.Perm ι,
        measureProb (runValue step U ψ₀ ⇑π T) (univ.filter fun x => out x = π.symm target)) /
        (Fintype.card (Equiv.Perm ι) : ℝ)) :
    Fintype.card ι / 2 ≤ 1296 * T ^ 2 := by
  have hbase := avgSucc_permInversion_bound step U hψ₀ T out target (by linarith)
  have h19 : (1 / 9 : ℝ) * √((Fintype.card ι / 2 : ℕ) : ℝ) ≤ 4 * (T : ℝ) :=
    (mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)).trans hbase
  have hsq : √((Fintype.card ι / 2 : ℕ) : ℝ) ^ 2 ≤ (36 * (T : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith [Real.sqrt_nonneg ((Fintype.card ι / 2 : ℕ) : ℝ)]) (by linarith)
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  exact_mod_cast (by linarith : ((Fintype.card ι / 2 : ℕ) : ℝ) ≤ 1296 * (T : ℝ) ^ 2)

/-- **Bounded-error (`2 / 3`) average-case permutation-inversion lower bound:** for `2 ≤ |ι|`, any
`T`-query quantum algorithm inverting a uniformly random permutation `π : Equiv.Perm ι` at `target`
with average success probability at least `2 / 3` satisfies `|ι| ≤ 3888 * T ^ 2`. -/
theorem avgPermInversion_lower_bound {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (hcard : 2 ≤ Fintype.card ι)
    (step : ι → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : (ι × V × W) → ι) (target : ι)
    (havg : (2 / 3 : ℝ) ≤
      (∑ π : Equiv.Perm ι,
        measureProb (runValue step U ψ₀ ⇑π T) (univ.filter fun x => out x = π.symm target)) /
        (Fintype.card (Equiv.Perm ι) : ℝ)) :
    Fintype.card ι ≤ 3888 * T ^ 2 := by
  have h := avgPermInversion_div_two_lower_bound step U hψ₀ T out target havg
  omega

/-- `PMF` (`measureOut`) form of `avgPermInversion_lower_bound`. -/
theorem avgPermInversion_measureOut_lower_bound {ι V W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
    (hcard : 2 ≤ Fintype.card ι)
    (step : ι → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : (ι × V × W) → ι) (target : ι)
    (havg : (2 / 3 : ℝ) ≤
      (∑ π : Equiv.Perm ι,
        (measureOut (runValue step U ψ₀ ⇑π T) (by rw [norm_runValue, hψ₀]) out
          (π.symm target)).toReal) / (Fintype.card (Equiv.Perm ι) : ℝ)) :
    Fintype.card ι ≤ 3888 * T ^ 2 := by
  simp_rw [measureOut_permInv_toReal step U hψ₀ T out target] at havg
  exact avgPermInversion_lower_bound hcard step U hψ₀ T out target havg

end Cslib.Quantum
