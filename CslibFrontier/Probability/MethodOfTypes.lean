/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
public import Mathlib.Topology.Basic
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Foundations.Data.Nat.Factorial

/-!
# Method of Types for Finite-Alphabet Distributions

This module provides the standard combinatorial and entropic foundations of the method of types for
finite-alphabet distributions in `Cslib.Probability.PMF`:

- `typeClass N count`: the `Finset` of length-`N` sequences `x : Fin N → Ω` whose empirical counts
  match `count : Ω → ℕ`.
- `empiricalPMF N hN count hsum`: the empirical distribution `ω ↦ count ω / N`.
- `typeClass_card_mul_prod_factorial`: multinomial cardinality identity
  `|(typeClass N count)| · ∏ ω, (count ω)! = N!`, and `typeClass_nonempty`.
- `prod_empiricalPMF_pow_eq_rpow`: `∏ ω, P(ω)^(count ω) = 2^(-N · H(P))` for the empirical
  distribution `P`.
- `typeClass_prob_le_self`: under the i.i.d. product law of `empiricalPMF N hN count hsum`, the
  type class `typeClass N count` maximizes probability among all types of length `N`.
- `typeClass_entropy_sandwich`:
  `(N + 1)^(-|Ω|) · 2^(N · H(P)) ≤ |(typeClass N count)| ≤ 2^(N · H(P))`.
- `roundCount`, `roundCount_sum`, `roundCount_abs_sub_le`, and `tendsto_empiricalPMF_roundCount`:
  rounding an arbitrary finite distribution `P : PMF Ω` to an `N`-type whose empirical PMFs converge
  pointwise to `P` at rate `|Ω| / N`.
-/

open Filter

namespace Cslib.Probability.PMF

public section

/-- The type class of length-`N` sequences `x : Fin N → Ω` whose symbol multiplicities equal
`count : Ω → ℕ`. -/
def typeClass {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (N : ℕ) (count : Ω → ℕ) :
    Finset (Fin N → Ω) :=
  Finset.univ.filter fun x : Fin N → Ω =>
    ∀ ω : Ω, (Finset.univ.filter fun t : Fin N => x t = ω).card = count ω

/-- Membership characterization for `typeClass`. -/
theorem mem_typeClass_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {N : ℕ} {count : Ω → ℕ}
    {x : Fin N → Ω} :
    x ∈ typeClass N count ↔
      ∀ ω : Ω, (Finset.univ.filter fun t : Fin N => x t = ω).card = count ω := by
  simp [typeClass]

/-- The empirical `PMF` on `Ω` induced by nonnegative symbol counts summing to `N > 0`. -/
noncomputable def empiricalPMF {Ω : Type*} [Fintype Ω] (N : ℕ) (hN : 0 < N)
    (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) : PMF Ω :=
  PMF.ofFintype (fun ω => ENNReal.ofReal ((count ω : ℝ) / (N : ℝ))) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.sum_div,
      ← Nat.cast_sum, hsum, div_self (Nat.cast_ne_zero.mpr hN.ne'), ENNReal.ofReal_one]

/-- Pointwise `ENNReal` probability mass of `empiricalPMF`. -/
theorem empiricalPMF_apply {Ω : Type*} [Fintype Ω] (N : ℕ) (hN : 0 < N)
    (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) (ω : Ω) :
    empiricalPMF N hN count hsum ω = ENNReal.ofReal ((count ω : ℝ) / (N : ℝ)) := by
  simp [empiricalPMF]

/-- Pointwise real probability mass of `empiricalPMF`. -/
@[simp]
theorem empiricalPMF_toReal {Ω : Type*} [Fintype Ω] (N : ℕ) (hN : 0 < N)
    (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) (ω : Ω) :
    (empiricalPMF N hN count hsum ω).toReal = (count ω : ℝ) / (N : ℝ) :=
  empiricalPMF_apply N hN count hsum ω ▸ ENNReal.toReal_ofReal (by positivity)

private lemma typeClass_succ_fiber_card {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (count : Ω → ℕ) (ω₀ : Ω) (hpos : 0 < count ω₀) :
    ((typeClass (N + 1) count).filter fun x => x (Fin.last N) = ω₀).card =
      (typeClass N (Function.update count ω₀ (count ω₀ - 1))).card := by
  have hiff : ∀ x : Fin (N + 1) → Ω, x (Fin.last N) = ω₀ →
      (x ∈ typeClass (N + 1) count ↔
        (fun t : Fin N => x t.castSucc) ∈
          typeClass N (Function.update count ω₀ (count ω₀ - 1))) := fun x hx => by
    simp only [mem_typeClass_iff, Finset.card_filter, Fin.sum_univ_castSucc, hx,
      Function.update_apply]
    exact forall_congr' fun ω => by split_ifs <;> grind
  refine Finset.card_bij (fun x _ => fun t : Fin N => x t.castSucc)
    (fun x hx => (hiff x (Finset.mem_filter.mp hx).2).mp (Finset.mem_filter.mp hx).1)
    (fun x₁ hx₁ x₂ hx₂ heq => funext <| Fin.lastCases
      ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
      (congrFun heq))
    (fun y hy => ⟨Fin.snoc y ω₀, Finset.mem_filter.mpr
      ⟨(hiff _ (Fin.snoc_last ..)).mpr (by simpa [Fin.snoc_castSucc] using hy), Fin.snoc_last ..⟩,
      funext fun t => Fin.snoc_castSucc _ _ t⟩)

private lemma typeClass_succ_card_eq_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (count : Ω → ℕ) :
    (typeClass (N + 1) count).card =
      ∑ ω₀ : Ω, (if 0 < count ω₀ then
        (typeClass N (Function.update count ω₀ (count ω₀ - 1))).card else 0) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (N + 1) → Ω => x (Fin.last N))
    (s := typeClass (N + 1) count) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ω₀ _ => ?_
  split_ifs with hpos
  · exact typeClass_succ_fiber_card N count ω₀ hpos
  · refine Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun x hx hlast => hpos ?_
    rw [← mem_typeClass_iff.mp hx ω₀]
    exact Finset.card_pos.mpr ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩⟩

/-- Multinomial cardinality identity: `(typeClass N count).card * ∏ ω, (count ω)! = N!`. -/
theorem typeClass_card_mul_prod_factorial {Ω : Type*} [Fintype Ω] [DecidableEq Ω] :
    ∀ (N : ℕ) (count : Ω → ℕ), (∑ ω : Ω, count ω = N) →
      (typeClass N count).card * ∏ ω : Ω, (count ω).factorial = N.factorial := by
  intro N
  induction N with
  | zero =>
    intro count hsum
    have h0 : ∀ ω : Ω, count ω = 0 := fun ω =>
      Finset.sum_eq_zero_iff.mp hsum ω (Finset.mem_univ ω)
    have heq : typeClass 0 count = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun _ => mem_typeClass_iff.mpr fun ω => by simp [h0 ω]
    simp [heq, h0]
  | succ N ih =>
    intro count hsum
    rw [typeClass_succ_card_eq_sum, Finset.sum_mul, Nat.factorial_succ, ← hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω₀ _ => ?_
    split_ifs with hpos
    · let c' := Function.update count ω₀ (count ω₀ - 1)
      have hsum' : ∑ ω : Ω, c' ω = N := by
        have := Finset.sum_apply_update_add_of_mem (Finset.mem_univ ω₀) (fun _ n => n) count
          (count ω₀ - 1)
        dsimp only [c'] at this ⊢
        omega
      have hprod : ∏ ω : Ω, (count ω).factorial = count ω₀ * ∏ ω : Ω, (c' ω).factorial := by
        rw [← Finset.mul_prod_erase Finset.univ (fun ω => (count ω).factorial) (Finset.mem_univ ω₀),
          ← Finset.mul_prod_erase Finset.univ (fun ω => (c' ω).factorial) (Finset.mem_univ ω₀),
          Finset.prod_congr rfl fun ω hω => (congrArg Nat.factorial
            (Function.update_of_ne (Finset.ne_of_mem_erase hω) (count ω₀ - 1) count) :
              (c' ω).factorial = (count ω).factorial),
          show c' ω₀ = count ω₀ - 1 from Function.update_self .., ← mul_assoc,
          Nat.mul_factorial_pred hpos.ne']
      rw [hprod, mul_left_comm, ih c' hsum']
    · simp [Nat.eq_zero_of_not_pos hpos]

/-- Every valid count vector summing to `N` realizes a nonempty type class. -/
theorem typeClass_nonempty {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) :
    (typeClass N count).Nonempty :=
  Finset.card_pos.mp <| Nat.pos_of_ne_zero fun h0 =>
    (Nat.factorial_pos N).ne' <| by
      simpa [h0] using (typeClass_card_mul_prod_factorial N count hsum).symm

/-- For the empirical distribution `P`, the i.i.d. probability of any sequence of its own type
equals `2 ^ (-(N * H(P)))`. -/
theorem prod_empiricalPMF_pow_eq_rpow {Ω : Type*} [Fintype Ω]
    (N : ℕ) (hN : 0 < N) (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) :
    let P := empiricalPMF N hN count hsum
    ∏ ω : Ω, ((P ω).toReal) ^ (count ω) = (2 : ℝ) ^ (-((N : ℝ) * entropy P)) := by
  intro P
  rw [entropy_eq_sum_surprisal]
  simp only [surprisal, mul_neg, Finset.sum_neg_distrib, neg_neg]
  rw [Finset.mul_sum, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine Finset.prod_congr rfl fun ω _ => ?_
  by_cases hc : count ω = 0
  · simp [P, hc]
  · rw [← mul_assoc, empiricalPMF_toReal, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne'),
      mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
        (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)) (Nat.cast_pos.mpr hN)),
      Real.rpow_natCast]

/-- Under the i.i.d. product distribution of `empiricalPMF N hN count hsum`, the type class
`typeClass N count` maximizes probability among all length-`N` type classes. -/
theorem typeClass_prob_le_self {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (hN : 0 < N) (count cNat : Ω → ℕ)
    (hsum : ∑ ω : Ω, count ω = N) (hsum_c : ∑ ω : Ω, cNat ω = N) :
    let P := empiricalPMF N hN count hsum
    ((typeClass N cNat).card : ℝ) * (∏ ω : Ω, ((P ω).toReal) ^ (cNat ω)) ≤
      ((typeClass N count).card : ℝ) * (∏ ω : Ω, ((P ω).toReal) ^ (count ω)) := by
  intro P
  have hcard_le : (typeClass N cNat).card * (∏ ω : Ω, (count ω) ^ (cNat ω)) ≤
      (typeClass N count).card * (∏ ω : Ω, (count ω) ^ (count ω)) := by
    refine Nat.le_of_mul_le_mul_left ?_
      (Nat.mul_pos (Finset.prod_pos (s := Finset.univ) fun ω _ => Nat.factorial_pos (count ω))
        (Finset.prod_pos (s := Finset.univ) fun ω _ => Nat.factorial_pos (cNat ω)))
    convert Nat.mul_le_mul_left N.factorial
        (show (∏ ω : Ω, (count ω).factorial) * ∏ ω : Ω, (count ω) ^ (cNat ω) ≤
            (∏ ω : Ω, (cNat ω).factorial) * ∏ ω : Ω, (count ω) ^ (count ω) by
          simpa only [Finset.prod_mul_distrib] using
            Finset.prod_le_prod fun ω _ => Nat.factorial_mul_pow_le (count ω) (cNat ω)) using 1
    · rw [← typeClass_card_mul_prod_factorial N cNat hsum_c]
      ring
    · rw [← typeClass_card_mul_prod_factorial N count hsum]
      ring
  simp_rw [P, empiricalPMF_toReal, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, hsum_c, hsum, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)

private lemma sum_prod_pmf_on_typeClass {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (P : PMF Ω) (c : Ω → ℕ) :
    ∑ x ∈ typeClass N c, ∏ t : Fin N, (P (x t)).toReal =
      ((typeClass N c).card : ℝ) * ∏ ω : Ω, ((P ω).toReal) ^ (c ω) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.prod_fiberwise_of_maps_to (g := x) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2],
    Finset.prod_const, mem_typeClass_iff.mp hx ω]

private lemma sum_prod_pmf_eq_one {Ω : Type*} [Fintype Ω] (N : ℕ) (P : PMF Ω) :
    ∑ x : Fin N → Ω, ∏ t : Fin N, (P (x t)).toReal = 1 := by
  simpa [Fintype.card_fin, sum_toReal P] using
    (Fintype.prod_sum fun (_ : Fin N) (ω : Ω) => (P ω).toReal).symm

private lemma typeClass_entropy_upper {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (hN : 0 < N) (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) :
    let P := empiricalPMF N hN count hsum
    ((typeClass N count).card : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * entropy P) := by
  intro P
  refine (div_le_one (by positivity : 0 < (2 : ℝ) ^ ((N : ℝ) * entropy P))).mp ?_
  rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
    ← prod_empiricalPMF_pow_eq_rpow N hN count hsum,
    ← sum_prod_pmf_on_typeClass N P count, ← sum_prod_pmf_eq_one N P]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity

private lemma typeClass_sum_le_self_of_emp {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (hN : 0 < N) (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) (cNat : Ω → ℕ) :
    let P := empiricalPMF N hN count hsum
    (∑ x ∈ typeClass N cNat, ∏ t : Fin N, (P (x t)).toReal) ≤
      ((typeClass N count).card : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * entropy P)) := by
  intro P
  rcases (typeClass N cNat).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · simp only [h, Finset.sum_empty]
    positivity
  · have hsum_c : ∑ ω : Ω, cNat ω = N := by
      simpa [Finset.sum_congr rfl fun ω _ => mem_typeClass_iff.mp hx₀ ω] using
        (Finset.card_eq_sum_card_fiberwise (f := x₀) (s := Finset.univ)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    rw [sum_prod_pmf_on_typeClass, ← prod_empiricalPMF_pow_eq_rpow N hN count hsum]
    exact typeClass_prob_le_self N hN count cNat hsum hsum_c

/-- **Method-of-Types cardinality sandwich**: for `P = empiricalPMF N hN count hsum`,
`(N + 1)^(-|Ω|) · 2^(N · H(P)) ≤ |(typeClass N count)| ≤ 2^(N · H(P))`. -/
theorem typeClass_entropy_sandwich {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (hN : 0 < N) (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) :
    let P := empiricalPMF N hN count hsum
    ((N + 1 : ℝ) ^ (Fintype.card Ω))⁻¹ * (2 : ℝ) ^ ((N : ℝ) * entropy P) ≤
      ((typeClass N count).card : ℝ) ∧
    ((typeClass N count).card : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * entropy P) := by
  intro P
  refine ⟨?_, typeClass_entropy_upper N hN count hsum⟩
  let empOf : (Fin N → Ω) → (Ω → Fin (N + 1)) := fun x ω =>
    ⟨(Finset.univ.filter fun t : Fin N => x t = ω).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (by simp))⟩
  rw [inv_mul_le_iff₀ (by positivity), ← one_mul ((2 : ℝ) ^ _), ← le_div_iff₀ (by positivity),
    div_eq_mul_inv, mul_assoc, ← Real.rpow_neg (by norm_num)]
  calc (1 : ℝ)
      = ∑ x : Fin N → Ω, ∏ t : Fin N, (P (x t)).toReal := (sum_prod_pmf_eq_one N P).symm
    _ = ∑ c : Ω → Fin (N + 1), ∑ x ∈ typeClass N (fun ω => (c ω).val),
          ∏ t : Fin N, (P (x t)).toReal := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := empOf) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr ?_ fun _ _ => rfl
        ext x
        simp [mem_typeClass_iff, empOf, funext_iff, Fin.ext_iff]
    _ ≤ ∑ _c : Ω → Fin (N + 1),
          ((typeClass N count).card : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * entropy P)) :=
        Finset.sum_le_sum fun c _ => typeClass_sum_le_self_of_emp N hN count hsum _
    _ = _ := by simp [Fintype.card_fin]

/-- Floor-rounding a `PMF Ω` to an `N`-type by flooring all symbols except `ω₀` and assigning the
remainder to `ω₀`. -/
noncomputable def roundCount {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (ω₀ : Ω) (N : ℕ) (ω : Ω) : ℕ :=
  if ω = ω₀ then
    N - ∑ ω' ∈ Finset.univ.erase ω₀, Nat.floor ((N : ℝ) * (P ω').toReal)
  else
    Nat.floor ((N : ℝ) * (P ω).toReal)

/-- The rounded symbol counts sum to `N`. -/
theorem roundCount_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (ω₀ : Ω) (N : ℕ) : ∑ ω : Ω, roundCount P ω₀ N ω = N := by
  have hle : ∑ ω' ∈ Finset.univ.erase ω₀, Nat.floor ((N : ℝ) * (P ω').toReal) ≤ N := by
    exact_mod_cast (calc
      ∑ ω' ∈ Finset.univ.erase ω₀, (Nat.floor ((N : ℝ) * (P ω').toReal) : ℝ)
        ≤ ∑ ω' ∈ Finset.univ.erase ω₀, (N : ℝ) * (P ω').toReal :=
          Finset.sum_le_sum fun _ _ => Nat.floor_le (by positivity)
      _ ≤ ∑ ω' : Ω, (N : ℝ) * (P ω').toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ = (N : ℝ) := by rw [← Finset.mul_sum, sum_toReal P, mul_one])
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω₀),
    Finset.sum_congr rfl (g := fun ω' => Nat.floor ((N : ℝ) * (P ω').toReal))
      fun ω' hω' => by simp [roundCount, Finset.ne_of_mem_erase hω']]
  simp only [roundCount, ↓reduceIte]
  omega

private lemma roundCount_sub_bounds_of_ne {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (ω₀ ω : Ω) (hω : ω ≠ ω₀) (k : ℕ) :
    0 ≤ (P ω).toReal - (roundCount P ω₀ (k + 1) ω : ℝ) / ((k + 1 : ℕ) : ℝ) ∧
    (P ω).toReal - (roundCount P ω₀ (k + 1) ω : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
      1 / ((k + 1 : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  simp only [roundCount, hω, ↓reduceIte]
  have hfl := Nat.floor_le (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) * (P ω).toReal)
  have hlt := Nat.lt_floor_add_one (((k + 1 : ℕ) : ℝ) * (P ω).toReal)
  refine ⟨sub_nonneg.mpr <| (div_le_iff₀ hNpos).mpr (by linarith), ?_⟩
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos]
  linarith

/-- Quantitative pointwise approximation error for `roundCount`:
`|roundCount P ω₀ (k + 1) ω / (k + 1) - P(ω)| ≤ |Ω| / (k + 1)`. -/
theorem roundCount_abs_sub_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (ω₀ ω : Ω) (k : ℕ) :
    |(roundCount P ω₀ (k + 1) ω : ℝ) / ((k + 1 : ℕ) : ℝ) - (P ω).toReal| ≤
      (Fintype.card Ω : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  by_cases hω : ω = ω₀
  · subst hω
    have hdiff : (roundCount P ω (k + 1) ω : ℝ) / ((k + 1 : ℕ) : ℝ) - (P ω).toReal =
        ∑ ω' ∈ Finset.univ.erase ω,
          ((P ω').toReal - (roundCount P ω (k + 1) ω' : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_erase_eq_sub (Finset.mem_univ ω),
        Finset.sum_erase_eq_sub (Finset.mem_univ ω), sum_toReal P, ← Finset.sum_div,
        ← Nat.cast_sum, roundCount_sum, div_self (by positivity)]
      ring
    rw [hdiff, abs_of_nonneg (Finset.sum_nonneg fun ω' hω' =>
      (roundCount_sub_bounds_of_ne P ω ω' (Finset.ne_of_mem_erase hω') k).1)]
    calc _ ≤ ∑ _ω' ∈ Finset.univ.erase ω, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun ω' hω' =>
            (roundCount_sub_bounds_of_ne P ω ω' (Finset.ne_of_mem_erase hω') k).2
      _ ≤ (Fintype.card Ω : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          gcongr
          exact_mod_cast Finset.card_le_univ _
  · obtain ⟨hlo, hhi⟩ := roundCount_sub_bounds_of_ne P ω₀ ω hω k
    have hdiv1 : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (Fintype.card Ω : ℝ) / ((k + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨ω₀⟩) (by positivity)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The empirical distributions associated with `roundCount P ω₀ (k + 1)` converge pointwise to `P`
as `k → ∞`. -/
theorem tendsto_empiricalPMF_roundCount {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (ω₀ : Ω) (ω : Ω) :
    Tendsto (fun k : ℕ =>
      (empiricalPMF (k + 1) (Nat.succ_pos k) (roundCount P ω₀ (k + 1))
        (roundCount_sum P ω₀ (k + 1)) ω).toReal) atTop (nhds ((P ω).toReal)) := by
  simp_rw [empiricalPMF_toReal]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (roundCount_abs_sub_le P ω₀ ω) <| by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (Fintype.card Ω : ℝ))).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))

end

end Cslib.Probability.PMF
