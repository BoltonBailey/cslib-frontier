/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Complexity.Classes.S2P.GSTSDefeaters.Internal.Primitives
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empirical Acceptance Estimation, Hoeffding Concentration, and Stage-2 Adaptive Walk

Provides the internal probabilistic estimation layer for the GSTS split-coin `5 / 48` randomized
`SAT` defeater (`GSTSDefeaters.Randomized`):

* Exact acceptance and error counts (`accCount`, `errCount`) and the thresholded empirical
  estimator `estV` with its `1 / 16` accuracy predicate `GoodEst`.
* Hoeffding concentration bounds for Stage-1 (`card_bad_R1_le`) and Stage-2 adaptive self-reduction
  walks (`randWalk`, `stage2Query`, `card_bad_R2_le`, `stage2_accept_pool_good`).
-/

public section

namespace Cslib.Complexity.GSTSDefeaters.Internal

open Finset Cslib.Logic.PL Turing.MultiTapeTM
open scoped GSTSDefeaters.Internal

/-! ### Stage-1 / Stage-2 sample sizes and empirical acceptance estimation -/

/-- Stage-1 sample count `128 * (pinBound m + 6)`. -/
abbrev stage1K (m : ℕ) : ℕ := 128 * (pinBound m + 6)

/-- Stage-2 sample count per pool `128 * (L + 6)`. -/
abbrev stage2K (L : ℕ) : ℕ := 128 * (L + 6)

/-- Stage-1 coin bit-length `stage1K m * p.eval (pinBound m)`. -/
abbrev stage1Bits (p : Polynomial ℕ) (m : ℕ) : ℕ := stage1K m * p.eval (pinBound m)

/-- Stage-2 coin bit-length `(2 * L + 1) * (stage2K L * p.eval (pinBound L))`. -/
abbrev stage2Bits (p : Polynomial ℕ) (L : ℕ) : ℕ :=
  (2 * L + 1) * (stage2K L * p.eval (pinBound L))

section Estimator

variable (V : CNF ℕ × List Bool → Bool) (p : Polynomial ℕ)

/-- Number of coin strings on which verifier `V` accepts formula `φ`. -/
@[expose] def accCount (φ : CNF ℕ) : ℕ :=
  ((univ : Finset (BitString (p.eval (encCNF φ).length))).filter fun rV =>
    V (φ, List.ofFn rV) = true).card

open scoped Classical in
/-- Number of coin strings on which verifier `V` disagrees with `decide (φ ∈ SAT)`. -/
@[expose] noncomputable def errCount (φ : CNF ℕ) : ℕ :=
  ((univ : Finset (BitString (p.eval (encCNF φ).length))).filter fun rV =>
    V (φ, List.ofFn rV) ≠ decide (φ ∈ SAT)).card

open scoped Classical in
/-- For satisfiable `φ`, acceptance and error counts sum to `2 ^ (p.eval (encCNF φ).length)`. -/
theorem accCount_add_errCount_of_mem_SAT {φ : CNF ℕ} (hφ : φ ∈ SAT) :
    accCount V p φ + errCount V p φ = 2 ^ (p.eval (encCNF φ).length) := by
  unfold accCount errCount
  simp only [decide_eq_true hφ]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (BitString (p.eval (encCNF φ).length))))
    (p := fun rV => V (φ, List.ofFn rV) = true)
  simpa only [Finset.card_univ, Cslib.BitString.card, Bool.not_eq_true] using hpart

open scoped Classical in
/-- For an unsatisfiable formula, error count equals acceptance count. -/
theorem errCount_eq_accCount_of_notMem_SAT {φ : CNF ℕ} (hφ : φ ∉ SAT) :
    errCount V p φ = accCount V p φ := by
  unfold accCount errCount
  congr 1
  ext rV
  simp [decide_eq_false hφ]

private def estCount (k pmax : ℕ) (pool : List Bool) (φ : CNF ℕ) : ℕ :=
  (List.range k).countP fun j =>
    V (φ, (pool.drop (j * pmax)).take (p.eval (encCNF φ).length))

/-- Thresholded empirical decider (`≥ 3/4` when `b = true`, `≥ 1/4` when `b = false`). -/
def estV (b : Bool) (k pmax : ℕ) (pool : List Bool) (φ : CNF ℕ) : Bool :=
  let c := estCount V p k pmax pool φ
  if b then decide (3 * k ≤ 4 * c) else decide (k ≤ 4 * c)

/-- Empirical acceptance estimate lies strictly within `k / 16` of its expectation. -/
def GoodEst (k pmax : ℕ) (pool : List Bool) (φ : CNF ℕ) : Prop :=
  |(estCount V p k pmax pool φ : ℝ) -
      (k : ℝ) * ((accCount V p φ : ℝ) / (2 : ℝ) ^ (p.eval (encCNF φ).length))| <
    (k : ℝ) / 16

open scoped Classical in
private theorem goodEst_err_ineq {V : CNF ℕ × List Bool → Bool} {p : Polynomial ℕ}
    {k pmax : ℕ} {pool : List Bool} {φ : CNF ℕ} (hgood : GoodEst V p k pmax pool φ) :
    let D : ℝ := (2 : ℝ) ^ p.eval (encCNF φ).length
    let c : ℝ := estCount V p k pmax pool φ
    (φ ∈ SAT → 15 * (k : ℝ) * D - 16 * (k : ℝ) * errCount V p φ < 16 * D * c ∧
      16 * D * c < 17 * (k : ℝ) * D - 16 * (k : ℝ) * errCount V p φ) ∧
    (φ ∉ SAT → 16 * (k : ℝ) * errCount V p φ - (k : ℝ) * D < 16 * D * c ∧
      16 * D * c < 16 * (k : ℝ) * errCount V p φ + (k : ℝ) * D) := by
  have hpos : (0 : ℝ) < 16 * (2 : ℝ) ^ p.eval (encCNF φ).length := by positivity
  have habs := abs_lt.1 hgood
  have h1 := mul_lt_mul_of_pos_left habs.1 hpos
  have h2 := mul_lt_mul_of_pos_left habs.2 hpos
  have hcancel : (16 * (2 : ℝ) ^ p.eval (encCNF φ).length) *
      ((k : ℝ) * ((accCount V p φ : ℝ) / (2 : ℝ) ^ p.eval (encCNF φ).length)) =
      16 * (k : ℝ) * (accCount V p φ : ℝ) := by field_simp
  refine ⟨fun hsat => ?_, fun hnsat => ?_⟩
  · have := accCount_add_errCount_of_mem_SAT V p hsat
    constructor <;> cast_nlinarith
  · rw [errCount_eq_accCount_of_notMem_SAT V p hnsat]
    constructor <;> linarith

open scoped Classical in
/-- Whenever `GoodEst` holds and `estV` errs on `φ`, the true error rate of `V` exceeds `1 / 6`. -/
theorem err_gt_sixth_of_goodEst_ne {b : Bool} {k pmax : ℕ}
    {pool : List Bool} {φ : CNF ℕ} (hgood : GoodEst V p k pmax pool φ)
    (hne : estV V p b k pmax pool φ ≠ decide (φ ∈ SAT)) :
    2 ^ (p.eval (encCNF φ).length) < 6 * errCount V p φ := by
  have hkpos : (0 : ℝ) < k := by linarith [lt_of_le_of_lt (abs_nonneg _) hgood]
  have hDnn : (0 : ℝ) ≤ (2 : ℝ) ^ p.eval (encCNF φ).length := by positivity
  obtain ⟨hS, hN⟩ := goodEst_err_ineq hgood
  suffices (2 : ℝ) ^ p.eval (encCNF φ).length < 6 * (errCount V p φ : ℝ) by
    exact_mod_cast this
  by_cases hsat : φ ∈ SAT
  · obtain ⟨hlo, _⟩ := hS hsat
    have hlt : 4 * estCount V p k pmax pool φ < 3 * k := by
      have hestF : estV V p b k pmax pool φ = false :=
        Bool.eq_false_iff.2 fun h => hne (by simp [h, hsat])
      dsimp only [estV] at hestF
      split_ifs at hestF <;> simp only [decide_eq_false_iff_not, not_le] at hestF <;> omega
    cast_nlinarith
  · obtain ⟨_, hhi⟩ := hN hsat
    have hle : k ≤ 4 * estCount V p k pmax pool φ := by
      have hestT : estV V p b k pmax pool φ = true :=
        Bool.eq_true_of_not_eq_false fun h => hne (by simp [h, hsat])
      dsimp only [estV] at hestT
      split_ifs at hestT <;> simp only [decide_eq_true_eq] at hestT <;> omega
    cast_nlinarith

open scoped Classical in
/-- Whenever `GoodEst` holds and `V` has error at least `1 / 3` on `ψ`, the matched threshold
`estV` errs on `ψ`. -/
theorem estV_ne_of_goodEst_of_err_ge_third {k pmax : ℕ}
    {pool : List Bool} {ψ : CNF ℕ} (hgood : GoodEst V p k pmax pool ψ)
    (herr : 2 ^ (p.eval (encCNF ψ).length) ≤ 3 * errCount V p ψ) :
    estV V p (decide (ψ ∈ SAT)) k pmax pool ψ ≠ decide (ψ ∈ SAT) := by
  have hkpos : (0 : ℝ) < k := by linarith [lt_of_le_of_lt (abs_nonneg _) hgood]
  have hDpos : (0 : ℝ) < (2 : ℝ) ^ p.eval (encCNF ψ).length := by positivity
  obtain ⟨hS, hN⟩ := goodEst_err_ineq hgood
  by_cases hsat : ψ ∈ SAT
  · obtain ⟨_, hhi⟩ := hS hsat
    have hc : 4 * estCount V p k pmax pool ψ < 3 * k := by
      exact_mod_cast (show (4 : ℝ) * estCount V p k pmax pool ψ < 3 * k by cast_nlinarith)
    simp [estV, hsat, hc]
  · obtain ⟨hlo, _⟩ := hN hsat
    have hc : k < 4 * estCount V p k pmax pool ψ := by
      exact_mod_cast (show (k : ℝ) < 4 * estCount V p k pmax pool ψ by cast_nlinarith)
    simp [estV, hsat, hc.le]

/-- Polynomial-time computability of `estV`. -/
@[scoped fun_prop]
theorem computableInPolyTime_estV (hV : ComputableInPolyTime V encPSAT encBool)
    {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → Bool} {k pmax : γ → ℕ} {pool : γ → List Bool} {φ : γ → CNF ℕ}
    (hb : ComputableInPolyTime b encIn encBool) (hk : ComputableInPolyTime k encIn encUnary)
    (hpmax : ComputableInPolyTime pmax encIn encUnary)
    (hpool : ComputableInPolyTime pool encIn encBits)
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => estV V p (b x) (k x) (pmax x) (pool x) (φ x))
      encIn encBool := by
  polytime [estV, estCount]

/-! ### Bit-block splitting and Hoeffding counting bounds -/

private theorem estCount_ofFn_eq_card {k pmax : ℕ} {φ : CNF ℕ}
    (hp : p.eval (encCNF φ).length ≤ pmax) (r : BitString (k * pmax)) :
    estCount V p k pmax (List.ofFn r) φ =
      ((univ : Finset (Fin k)).filter fun j =>
        V (φ, (List.ofFn (Cslib.BitString.blocksEquiv r j)).take (p.eval (encCNF φ).length)) =
          true).card := by
  unfold estCount
  rw [List.countP_range_eq_card_filter]
  congr 1
  ext j
  have h := congrArg (List.take (p.eval (encCNF φ).length)) (Cslib.BitString.listBlock_ofFn r j)
  dsimp only [Cslib.BitString.listBlock] at h
  rw [List.take_take, Nat.min_eq_left hp] at h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h, Cslib.BitString.blocksEquiv_apply]

open scoped Classical in
private theorem card_bad_goodEst_le (φ : CNF ℕ) (k pmax : ℕ)
    (hp : p.eval (encCNF φ).length ≤ pmax) :
    (((univ : Finset (BitString (k * pmax))).filter fun r =>
      ¬ GoodEst V p k pmax (List.ofFn r) φ).card : ℝ) ≤
      2 * (2 : ℝ) ^ (k * pmax) * Real.exp (-(k : ℝ) / 128) := by
  let score : Fin k → BitString pmax → ℝ :=
    fun _ w => if V (φ, (List.ofFn w).take (p.eval (encCNF φ).length)) = true then 1 else 0
  have hscore : ∀ i w, w ∈ (Probability.PMF.uniformOfFintype (BitString pmax)).support →
      score i w ∈ Set.Icc (0 : ℝ) 1 := fun _ w _ => by
    dsimp only [score]
    split_ifs <;> norm_num
  have hmean_one : ∀ i : Fin k,
      ∑ w : BitString pmax,
        (Probability.PMF.uniformOfFintype (BitString pmax) w).toReal * score i w =
        (accCount V p φ : ℝ) / (2 : ℝ) ^ (p.eval (encCNF φ).length) := fun i => by
    have hsum : ∑ w : BitString pmax, score i w =
        (accCount V p φ : ℝ) * (2 : ℝ) ^ (pmax - p.eval (encCNF φ).length) := by
      dsimp only [score, accCount]
      rw [Finset.sum_boole, Cslib.BitString.card_filter_take hp fun u => V (φ, u) = true]
      push_cast
      ring
    simp only [Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Cslib.BitString.card, ← Finset.mul_sum, hsum]
    rw [Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ pmax =
      (2 : ℝ) ^ (p.eval (encCNF φ).length) * (2 : ℝ) ^ (pmax - p.eval (encCNF φ).length) by
      rw [← pow_add, Nat.add_sub_of_le hp]]
    field_simp
  have hhoeff := Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul
    (p := fun _ : Fin k => Probability.PMF.uniformOfFintype (BitString pmax))
    score hscore (γ := 1 / 16) (by norm_num)
  simp only [hmean_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hhoeff
  have hcard := Probability.PMF.card_filter_pi_le_of_toOuterMeasure_le _ hhoeff
  rw [Finset.card_equiv (Cslib.BitString.blocksEquiv (m := k) (k := pmax))
      (t := univ.filter fun f =>
      (k : ℝ) * (1 / 16) ≤ |∑ i, score i (f i) -
        (k : ℝ) * ((accCount V p φ : ℝ) / (2 : ℝ) ^ (p.eval (encCNF φ).length))|) fun r => by
      have hsum : ∑ i : Fin k, score i (Cslib.BitString.blocksEquiv r i) =
          (estCount V p k pmax (List.ofFn r) φ : ℝ) := by
        rw [estCount_ofFn_eq_card V p hp r]
        dsimp only [score]
        rw [Finset.sum_boole]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodEst, hsum, not_lt,
        div_eq_mul_inv, one_mul]]
  rw [show ((Fintype.card (BitString pmax) : ℝ) ^ Fintype.card (Fin k)) = (2 : ℝ) ^ (k * pmax) by
      simp only [Cslib.BitString.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
        mul_comm],
    show -2 * (k : ℝ) * (1 / 16 : ℝ) ^ 2 = -(k : ℝ) / 128 by ring] at hcard
  linarith

/-! ### Numerical exponential bounds and Stage-1 union bound -/

private theorem mul_two_exp_neg_add_six_le {c : ℝ} {n : ℕ} (hc : c * Real.exp (-(n : ℝ)) ≤ 3) :
    c * (2 * Real.exp (-((n + 6 : ℕ) : ℝ))) ≤ 1 / 24 := by
  have hinv : (Real.exp 1)⁻¹ ≤ 2 / 5 := by
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have h6 : Real.exp (-6) ≤ 64 / 15625 := by
    have hpow := pow_le_pow_left₀ (inv_nonneg.2 (Real.exp_pos 1).le) hinv 6
    rw [show Real.exp (-6) = ((Real.exp 1)⁻¹) ^ 6 by
      rw [Real.exp_neg, show (6 : ℝ) = (6 : ℕ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul,
        inv_pow]]
    linarith [show (2 / 5 : ℝ) ^ 6 = 64 / 15625 by norm_num]
  have hexp : Real.exp (-((n + 6 : ℕ) : ℝ)) = Real.exp (-(n : ℝ)) * Real.exp (-6) := by
    push_cast
    rw [show -((n : ℝ) + 6) = -(n : ℝ) + (-6) by ring, Real.exp_add]
  have hpos : (0 : ℝ) ≤ Real.exp (-6) := (Real.exp_pos _).le
  rw [hexp]
  nlinarith

private theorem stage1_union_bound (m' : ℕ) :
    (2 : ℝ) ^ (m' + 1) * (2 * Real.exp (-((m' + 6 : ℕ) : ℝ))) ≤ 1 / 24 := by
  refine mul_two_exp_neg_add_six_le ?_
  have hpow : ((2 : ℝ) / Real.exp 1) ^ m' ≤ 1 := pow_le_one₀ (by positivity) (by
    rw [div_le_one (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9])
  have hexp : Real.exp (-(m' : ℝ)) = ((Real.exp 1)⁻¹) ^ m' := by
    rw [Real.exp_neg, show (m' : ℝ) = (m' : ℕ) * (1 : ℝ) by ring, Real.exp_natCast_mul, inv_pow]
  rw [hexp, show (2 : ℝ) ^ (m' + 1) * ((Real.exp 1)⁻¹) ^ m' = 2 * ((2 : ℝ) / Real.exp 1) ^ m' by
    rw [pow_succ, div_pow, div_eq_mul_inv, inv_pow]
    ring]
  linarith

private theorem stage2_union_bound (L : ℕ) :
    ((2 * L + 1 : ℕ) : ℝ) * (2 * Real.exp (-((L + 6 : ℕ) : ℝ))) ≤ 1 / 24 := by
  refine mul_two_exp_neg_add_six_le ?_
  have hcoef : ((2 * L + 1 : ℕ) : ℝ) ≤ 3 * ((L : ℝ) + 1) := by cast_linarith
  have hprod : ((L : ℝ) + 1) * Real.exp (-(L : ℝ)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (L : ℝ)]
  have hmul := mul_le_mul_of_nonneg_right hcoef (Real.exp_pos (-(L : ℝ))).le
  linarith

private theorem card_sigma_bitString_le (m' : ℕ) :
    Fintype.card (Σ ℓ : Fin (m' + 1), BitString ℓ.val) ≤ 2 ^ (m' + 1) := by
  rw [Fintype.card_sigma]
  simp only [Cslib.BitString.card]
  rw [Fin.sum_univ_eq_sum_range (f := fun i => 2 ^ i)]
  exact (Nat.geomSum_lt le_rfl fun _ => Finset.mem_range.1).le

private theorem card_bad_le_of_biUnion {α ι : Type*} [Fintype ι] [DecidableEq α]
    {s : Finset α} {badAt : ι → Finset α} {N : ℕ} {C K : ℝ}
    (hsub : s ⊆ (univ : Finset ι).biUnion badAt)
    (hcard : (Fintype.card ι : ℝ) ≤ C)
    (hterm : ∀ i : ι, ((badAt i).card : ℝ) ≤ (2 : ℝ) ^ N * K)
    (hK : 0 ≤ K) (hbound : C * K ≤ 1 / 24) :
    24 * s.card ≤ 2 ^ N := by
  have hsum : (s.card : ℝ) ≤ (Fintype.card ι : ℝ) * ((2 : ℝ) ^ N * K) :=
    calc (s.card : ℝ)
        ≤ ∑ i : ι, ((badAt i).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _i : ι, ((2 : ℝ) ^ N * K) := Finset.sum_le_sum fun i _ => hterm i
      _ = (Fintype.card ι : ℝ) * ((2 : ℝ) ^ N * K) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_right hcard (show (0 : ℝ) ≤ (2 : ℝ) ^ N * K by positivity)
  have h2 := mul_le_mul_of_nonneg_right hbound (show (0 : ℝ) ≤ (2 : ℝ) ^ N by positivity)
  exact_mod_cast (show (24 : ℝ) * (s.card : ℝ) ≤ (2 : ℝ) ^ N by linarith)

open scoped Classical in
/-- Stage-1 Hoeffding union bound over all formulas of encoded length at most `pinBound m`. -/
theorem card_bad_R1_le (m : ℕ) :
    24 * ((univ : Finset (BitString (stage1Bits p m))).filter fun R₁ =>
      ∃ θ : CNF ℕ, (encCNF θ).length ≤ pinBound m ∧
        ¬ GoodEst V p (stage1K m) (p.eval (pinBound m)) (List.ofFn R₁) θ).card ≤
      2 ^ stage1Bits p m := by
  let m' := pinBound m
  let FormIdx := Σ ℓ : Fin (m' + 1), BitString ℓ.val
  let decIdx (idx : FormIdx) : CNF ℕ := cnfDecoder.decode (List.ofFn idx.2)
  let badAt (idx : FormIdx) : Finset (BitString (stage1Bits p m)) :=
    if (encCNF (decIdx idx)).length ≤ m' then
      univ.filter fun R₁ => ¬ GoodEst V p (stage1K m) (p.eval m') (List.ofFn R₁) (decIdx idx)
    else ∅
  refine card_bad_le_of_biUnion (badAt := badAt) (C := (2 : ℝ) ^ (m' + 1))
    (K := 2 * Real.exp (-((m' + 6 : ℕ) : ℝ))) ?_ (by exact_mod_cast card_sigma_bitString_le m')
    ?_ (by positivity) (stage1_union_bound m')
  · intro R₁ hR₁
    obtain ⟨θ, hθlen, hbad⟩ := (Finset.mem_filter.1 hR₁).2
    let idx : FormIdx := ⟨⟨(encCNF θ).length, Nat.lt_succ_of_le hθlen⟩, fun i => (encCNF θ)[i.val]⟩
    refine Finset.mem_biUnion.2 ⟨idx, Finset.mem_univ _, ?_⟩
    simp [badAt, decIdx, idx, m', cnfDecoder.decode_enc, hθlen, hbad]
  · intro idx
    dsimp only [badAt]
    split_ifs with hlen
    · have h := card_bad_goodEst_le V p (decIdx idx) (stage1K m) (p.eval m')
        (Polynomial.eval_mono p hlen)
      rw [show -(stage1K m : ℝ) / 128 = -((m' + 6 : ℕ) : ℝ) by
        simp only [stage1K, m']
        push_cast
        ring] at h
      linarith
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity

/-! ### Stage-2 adaptive self-reduction walk and union bound -/

section Stage2

variable (b : Bool)

/-- `k`-step prefix of the Stage-2 adaptive self-reduction walk using independent coin pools. -/
@[expose] def randWalkPrefix (k₂ p₂ : ℕ) (R₂ : List Bool) (φ : CNF ℕ) (k : ℕ) : List Bool :=
  bitWalkPrefix (fun β i =>
    estV V p b k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) R₂ (2 * i + 1))
      (pinCNF φ (β ++ [true]))) k

/-- Full Stage-2 adaptive self-reduction walk of length `φ.distinctVars.length`. -/
@[expose] def randWalk (k₂ p₂ : ℕ) (R₂ : List Bool) (φ : CNF ℕ) : List Bool :=
  randWalkPrefix V p b k₂ p₂ R₂ φ φ.distinctVars.length

/-- Formula queried at pool slot `t` of the Stage-2 adaptive self-reduction walk. -/
@[expose] def stage2Query (L k₂ p₂ : ℕ) (φ : CNF ℕ)
    (P : Fin (2 * L + 1) → BitString (k₂ * p₂)) (t : Fin (2 * L + 1)) : CNF ℕ :=
  let R₂ := List.ofFn (Cslib.BitString.blocksEquiv.symm P)
  if t.val = 0 then φ
  else if t.val % 2 = 1 then
    pinCNF φ (randWalkPrefix V p b k₂ p₂ R₂ φ ((t.val - 1) / 2) ++ [true])
  else
    pinCNF φ (randWalkPrefix V p b k₂ p₂ R₂ φ ((t.val - 2) / 2) ++ [false])

/-- Evaluates `stage2Query` at child slot `2 * j + 1` (`bit = true`) or `2 * j + 2` (`false`). -/
theorem stage2Query_child (L k₂ p₂ : ℕ) (φ : CNF ℕ)
    (P : Fin (2 * L + 1) → BitString (k₂ * p₂)) (j : ℕ) (bit : Bool)
    (hidx : cond bit (2 * j + 1) (2 * j + 2) < 2 * L + 1) :
    stage2Query V p b L k₂ p₂ φ P ⟨cond bit (2 * j + 1) (2 * j + 2), hidx⟩ =
      pinCNF φ (randWalkPrefix V p b k₂ p₂
        (List.ofFn (Cslib.BitString.blocksEquiv.symm P)) φ j ++ [bit]) := by
  dsimp only [stage2Query]
  cases bit
  · simp only [Bool.cond_false, show 2 * j + 2 ≠ 0 by omega, show (2 * j + 2) % 2 ≠ 1 by omega,
      ↓reduceIte, show (2 * j + 2 - 2) / 2 = j by omega]
  · simp only [Bool.cond_true, show 2 * j + 1 ≠ 0 by omega, show (2 * j + 1) % 2 = 1 by omega,
      ↓reduceIte, show (2 * j + 1 - 1) / 2 = j by omega]

private theorem stage2Query_indep (L k₂ p₂ : ℕ) (φ : CNF ℕ)
    (P P' : Fin (2 * L + 1) → BitString (k₂ * p₂)) (t : Fin (2 * L + 1))
    (hagree : ∀ s : Fin (2 * L + 1), s ≠ t → P s = P' s) :
    stage2Query V p b L k₂ p₂ φ P t = stage2Query V p b L k₂ p₂ φ P' t := by
  unfold stage2Query
  by_cases h0 : t.val = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hcongr : ∀ k : ℕ, 2 * k ≤ t.val →
        randWalkPrefix V p b k₂ p₂
          (List.ofFn (Cslib.BitString.blocksEquiv.symm P)) φ k =
        randWalkPrefix V p b k₂ p₂
          (List.ofFn (Cslib.BitString.blocksEquiv.symm P')) φ k := fun k hk =>
      bitWalkPrefix_congr fun j hj _ => by
        have hlt : 2 * j + 1 < t.val := by omega
        let s : Fin (2 * L + 1) := ⟨2 * j + 1, lt_trans hlt t.isLt⟩
        have hne : s ≠ t := fun heq => Nat.ne_of_lt hlt (congrArg Fin.val heq)
        have hblk :
            Cslib.BitString.listBlock (k₂ * p₂)
              (List.ofFn (Cslib.BitString.blocksEquiv.symm P)) s.val =
            Cslib.BitString.listBlock (k₂ * p₂)
              (List.ofFn (Cslib.BitString.blocksEquiv.symm P')) s.val := by
          rw [Cslib.BitString.listBlock_ofFn, Cslib.BitString.listBlock_ofFn,
            Cslib.BitString.block_blocksEquiv_symm, Cslib.BitString.block_blocksEquiv_symm,
            hagree s hne]
        exact congrArg (fun u => estV V p b k₂ p₂ u _) hblk
    split_ifs <;> congr 2 <;> exact hcongr _ (by omega)

private theorem length_stage2Query_le (L k₂ p₂ : ℕ) {φ : CNF ℕ} (hφ : (encCNF φ).length ≤ L)
    (P : Fin (2 * L + 1) → BitString (k₂ * p₂)) (t : Fin (2 * L + 1)) :
    (encCNF (stage2Query V p b L k₂ p₂ φ P t)).length ≤ pinBound L := by
  unfold stage2Query
  split_ifs
  · exact hφ.trans (le_pinBound L)
  · exact (pinCNF_lengths_in le_rfl hφ _).2
  · exact (pinCNF_lengths_in le_rfl hφ _).2

open scoped Classical in
private noncomputable def stage2BadAt (L : ℕ) (φ : CNF ℕ) (t : Fin (2 * L + 1)) :
    Finset (Fin (2 * L + 1) → BitString (stage2K L * p.eval (pinBound L))) :=
  univ.filter fun P => ¬ GoodEst V p (stage2K L) (p.eval (pinBound L)) (List.ofFn (P t))
    (stage2Query V p b L (stage2K L) (p.eval (pinBound L)) φ P t)

open scoped Classical in
private theorem card_badAt_stage2_le (L : ℕ) {φ : CNF ℕ} (hφ : (encCNF φ).length ≤ L)
    (t : Fin (2 * L + 1)) :
    ((stage2BadAt V p b L φ t).card : ℝ) ≤
      (2 : ℝ) ^ stage2Bits p L * (2 * Real.exp (-((L + 6 : ℕ) : ℝ))) := by
  let poolBits := stage2K L * p.eval (pinBound L)
  let e := Equiv.funSplitAt t (BitString poolBits)
  let fiber (rest : {s : Fin (2 * L + 1) // s ≠ t} → BitString poolBits) :
      Finset (BitString poolBits) :=
    univ.filter fun x => ¬ GoodEst V p (stage2K L) (p.eval (pinBound L)) (List.ofFn x)
      (stage2Query V p b L (stage2K L) (p.eval (pinBound L)) φ (e.symm (fun _ => false, rest)) t)
  have hsplit : (stage2BadAt V p b L φ t).card = ∑ rest, (fiber rest).card := by
    rw [Finset.card_equiv e (t := univ.filter fun pr => pr.1 ∈ fiber pr.2) fun P => by
        have hq := stage2Query_indep V p b L (stage2K L) (p.eval (pinBound L)) φ
          (e.symm (fun _ => false, (e P).2)) P t fun s hs => by simp [e, hs]
        simp only [stage2BadAt, fiber, Finset.mem_filter, Finset.mem_univ, true_and, hq]
        rfl,
      Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun rest _ => by
      simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hfiber_le : ∀ rest, ((fiber rest).card : ℝ) ≤
      2 * (2 : ℝ) ^ poolBits * Real.exp (-((L + 6 : ℕ) : ℝ)) := fun rest => by
    have h := card_bad_goodEst_le V p _ (stage2K L) (p.eval (pinBound L))
      (Polynomial.eval_mono p (length_stage2Query_le V p b L (stage2K L) (p.eval (pinBound L)) hφ
        (e.symm (fun _ => false, rest)) t))
    rw [show -(stage2K L : ℝ) / 128 = -((L + 6 : ℕ) : ℝ) by
      simp only [stage2K]
      push_cast
      ring] at h
    exact h
  have hcard_rest : (Fintype.card ({s : Fin (2 * L + 1) // s ≠ t} → BitString poolBits) : ℝ) =
      (2 : ℝ) ^ (2 * L * poolBits) := by
    have hsub : Fintype.card {s : Fin (2 * L + 1) // s ≠ t} = 2 * L := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      omega
    rw [Fintype.card_fun, Cslib.BitString.card, hsub]
    push_cast
    rw [← pow_mul, mul_comm]
  rw [hsplit, Nat.cast_sum]
  refine (Finset.sum_le_card_nsmul _ _ _ fun rest _ => hfiber_le rest).trans_eq ?_
  simp only [Finset.card_univ, nsmul_eq_mul, hcard_rest]
  rw [show (2 : ℝ) ^ stage2Bits p L = (2 : ℝ) ^ (2 * L * poolBits) * (2 : ℝ) ^ poolBits by
    rw [← pow_add]
    congr 1
    simp only [stage2Bits, poolBits]
    ring]
  ring

open scoped Classical in
/-- Stage-2 Hoeffding union bound over all `2 * L + 1` adaptive query pools. -/
theorem card_bad_R2_le (L : ℕ) {φ : CNF ℕ} (hφ : (encCNF φ).length ≤ L) :
    24 * ((univ : Finset (BitString (stage2Bits p L))).filter fun R₂ =>
      ∃ t : Fin (2 * L + 1),
        ¬ GoodEst V p (stage2K L) (p.eval (pinBound L))
          (List.ofFn (Cslib.BitString.blocksEquiv R₂ t))
          (stage2Query V p b L (stage2K L) (p.eval (pinBound L)) φ
            (Cslib.BitString.blocksEquiv R₂) t)).card ≤
      2 ^ stage2Bits p L := by
  rw [Finset.card_equiv (Cslib.BitString.blocksEquiv (m := 2 * L + 1)
        (k := stage2K L * p.eval (pinBound L)))
      (t := univ.filter fun P => ∃ t, P ∈ stage2BadAt V p b L φ t) fun R₂ => by
      simp only [stage2BadAt, Finset.mem_filter, Finset.mem_univ, true_and]]
  refine card_bad_le_of_biUnion (badAt := stage2BadAt V p b L φ) (C := ((2 * L + 1 : ℕ) : ℝ))
    (K := 2 * Real.exp (-((L + 6 : ℕ) : ℝ))) ?_ (by simp)
    (card_badAt_stage2_le V p b L hφ) (by positivity) (stage2_union_bound L)
  intro P hP
  obtain ⟨t, ht⟩ := (Finset.mem_filter.1 hP).2
  exact Finset.mem_biUnion.2 ⟨t, Finset.mem_univ t, ht⟩

/-- Tracks the accepting pool slot along the Stage-2 adaptive walk before any rejecting branch. -/
theorem stage2_accept_pool_good (L k₂ p₂ : ℕ) {φ : CNF ℕ} (hφ : (encCNF φ).length ≤ L)
    (R₂ : BitString ((2 * L + 1) * (k₂ * p₂)))
    (hd0 : estV V p b k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) (List.ofFn R₂) 0) φ = true)
    (k : ℕ) (hk : k ≤ φ.distinctVars.length)
    (hno : ∀ j < k,
      let α := randWalkPrefix V p b k₂ p₂ (List.ofFn R₂) φ j
      estV V p b k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) (List.ofFn R₂) (2 * j + 1))
        (pinCNF φ (α ++ [true])) = true ∨
      estV V p b k₂ p₂ (Cslib.BitString.listBlock (k₂ * p₂) (List.ofFn R₂) (2 * j + 2))
        (pinCNF φ (α ++ [false])) = true) :
    let P := Cslib.BitString.blocksEquiv R₂
    let α := randWalkPrefix V p b k₂ p₂ (List.ofFn R₂) φ k
    ∃ t : Fin (2 * L + 1),
      stage2Query V p b L k₂ p₂ φ P t = pinCNF φ α ∧
      estV V p b k₂ p₂ (List.ofFn (P t)) (pinCNF φ α) = true := by
  intro P
  have hsymm : List.ofFn (Cslib.BitString.blocksEquiv.symm P) = List.ofFn R₂ := by
    simp only [P, Equiv.symm_apply_apply]
  have hs : ∀ i (hi : i < 2 * L + 1),
      Cslib.BitString.listBlock (k₂ * p₂) (List.ofFn R₂) i = List.ofFn (P ⟨i, hi⟩) := fun i hi =>
    Cslib.BitString.listBlock_ofFn R₂ ⟨i, hi⟩
  cases k with
  | zero =>
    refine ⟨⟨0, by omega⟩, by simp [stage2Query, randWalkPrefix], ?_⟩
    simpa only [randWalkPrefix, bitWalkPrefix_zero, pinCNF_nil, ← hs 0 (by omega)] using hd0
  | succ j =>
    have hjL : j < L := lt_of_lt_of_le (Nat.lt_of_succ_le hk)
      ((length_distinctVars_le_encCNF φ).trans hφ)
    have ht1 : 2 * j + 1 < 2 * L + 1 := by omega
    have ht2 : 2 * j + 2 < 2 * L + 1 := by omega
    have hstep : randWalkPrefix V p b k₂ p₂ (List.ofFn R₂) φ (j + 1) =
        randWalkPrefix V p b k₂ p₂ (List.ofFn R₂) φ j ++
          [estV V p b k₂ p₂ (List.ofFn (P ⟨2 * j + 1, ht1⟩))
            (pinCNF φ (randWalkPrefix V p b k₂ p₂ (List.ofFn R₂) φ j ++ [true]))] := by
      simp only [randWalkPrefix, bitWalkPrefix_succ, hs (2 * j + 1) ht1]
    have hor := hno j (by omega)
    dsimp only at hor
    rw [hs (2 * j + 1) ht1, hs (2 * j + 2) ht2] at hor
    cases hdt : estV V p b k₂ p₂ (List.ofFn (P ⟨2 * j + 1, ht1⟩))
        (pinCNF φ (randWalkPrefix V p b k₂ p₂ (List.ofFn R₂) φ j ++ [true]))
    · refine ⟨⟨2 * j + 2, ht2⟩, ?_,
        by simpa only [hstep, hdt] using hor.resolve_left (by simp [hdt])⟩
      simpa only [Bool.cond_false, hsymm, hstep, hdt] using
        stage2Query_child V p b L k₂ p₂ φ P j false ht2
    · refine ⟨⟨2 * j + 1, ht1⟩, ?_, by simp only [hstep, hdt]⟩
      simpa only [Bool.cond_true, hsymm, hstep, hdt] using
        stage2Query_child V p b L k₂ p₂ φ P j true ht1

end Stage2

/-- Polynomial-time computability of `randWalk`. -/
theorem computableInPolyTime_randWalk (hV : ComputableInPolyTime V encPSAT encBool)
    {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → Bool} {k₂ p₂ : γ → ℕ} {R₂ : γ → List Bool} {φ : γ → CNF ℕ}
    (hb : ComputableInPolyTime b encIn encBool) (hk₂ : ComputableInPolyTime k₂ encIn encUnary)
    (hp₂ : ComputableInPolyTime p₂ encIn encUnary)
    (hR₂ : ComputableInPolyTime R₂ encIn encBits) (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => randWalk V p (b x) (k₂ x) (p₂ x) (R₂ x) (φ x))
      encIn encBits := by
  have _ := Cslib.Complexity.SAT.computableInPolyTime_distinctVars
  exact computableInPolyTime_bitWalkPrefix (encP := encIn) ComputableInPolyTime.id'
    (by polytime) (by polytime [Cslib.BitString.listBlock])

end Estimator

end Cslib.Complexity.GSTSDefeaters.Internal

end
