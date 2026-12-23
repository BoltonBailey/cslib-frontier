/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.Lean.Submodular.DoubleGreedy
public import CslibFrontier.Algorithms.ThreeSum.RealToInt.ConvToInt
public import CslibFrontier.Algorithms.ThreeSum.RealToInt.ListingToDecision
import Mathlib.Tactic.NormNum.Prime

/-!
# Hypothesis-Tightness Counterexamples: 3SUM Reductions and Double Greedy

Kernel-checked necessity counterexamples showing that dropping each structural hypothesis of
flagship theorems in `ConvToInt`, `ModeledReduction`, `LinearHash`, `ListingToDecision`, and
`DoubleGreedy` (while keeping all remaining hypotheses intact) makes the conclusion strictly
`False`.

## Mapping from flagship theorems to counterexamples

* `Cslib.Algorithms.ThreeSum.RealToInt.peeling_rounds_sq_le`:
  * Drop `hsub : ∀ P ∈ rounds, P ⊆ idxDom n`: `peeling_rounds_drop_subset` (`n = 0`, `K = 1`).
  * Drop `hpw : rounds.Pairwise Disjoint`: `peeling_rounds_drop_pairwise` (`n = 0`, `K = 1`).
  * Drop `hlb : ∀ P ∈ rounds, (n + 1) ^ 2 ≤ 2 * K * (#P) ^ 2`:
    `peeling_rounds_drop_lower_bound` (`n = 0`, `K = 0`).
* `Cslib.Algorithms.ThreeSum.RealToInt.convToInt_exponent_transfer`:
  * Drop `hε0 : 0 < ε`: `convToInt_exponent_drop_eps_pos` (`ε = 0`, `D = 1`, `n = 1`).
  * Drop `hε1 : ε ≤ 1`: `convToInt_exponent_drop_eps_le_one` (`ε = 8`, `D = 1`, `n = 2`).
  * Drop `hD : 1 ≤ D`: `convToInt_exponent_drop_D_ge_one` (`ε = 1`, `D = -1`, `n = 1`).
  * Drop `hn : 1 ≤ n`: `convToInt_exponent_drop_n_ge_one` (`ε = 1`, `D = 1`, `n = 1 / 2`).
* `Cslib.Algorithms.ThreeSum.RealToInt.realToConv_exponent_transfer`:
  * Unscaled `β = 1 / 8` schedule fails `≤ n ^ 2` at `D = 5` for every `n > 1`:
    `realToConv_unscaled_beta_fails_at_D_five`.
  * Zero-slack `α = δ * γ / 2` schedule fails the `⌈1 / γ⌉₊` scale-level bound at `ε = 99 / 100`:
    `realToConv_zero_slack_ceil_fails`.
* `Cslib.Algorithms.ThreeSum.RealToInt.linearHash_triple_eq_const_le`:
  * Drop `hp : p.Prime`: `linearHash_triple_drop_prime` (`p = 255`, `U = 51`, `m = 255`).
  * Drop `hU : 4 * U < p`: `linearHash_triple_drop_universe_bound` (`p = 53`, `U = 53`, `m = 53`).
  * Drop `hmp : m ≤ p`: `linearHash_triple_drop_range_le_prime` (`p = 5`, `U = 1`, `m = 251`).
  * Drop `hx : |x| ≤ U`: `linearHash_triple_drop_hx` (`p = 53`, `U = 0`, `m = 53`, `x = 53`).
  * Drop `hy : |y| ≤ U`: `linearHash_triple_drop_hy` (`p = 53`, `U = 0`, `m = 53`, `y = 53`).
  * Drop `hz : |z| ≤ U`: `linearHash_triple_drop_hz` (`p = 53`, `U = 0`, `m = 53`, `z = 53`).
  * Drop `hsum : x + y + z ≠ 0`: `linearHash_triple_drop_nonzero_sum`
    (`p = 53`, `U = 0`, `m = 53`, `x = y = z = 0`).
* `Cslib.Algorithms.ThreeSum.RealToInt.listing_to_decision_spec`:
  * Drop `horacle` completeness: `listing_to_decision_drop_oracle_complete` (constant-`false`
    oracle on `A = B = C = {0}`).
  * Drop `horacle` soundness: `listing_to_decision_drop_oracle_sound` (constant-`true` oracle on
    `A = {-1, 1}`, `B = C = {0}`).
  * Drop `hA : #A ≤ n`: `listing_to_decision_drop_card_A` (`n = 1`, `T = 1`, `A = {0,1,2,3,4}`).
  * Drop `hB : #B ≤ n`: `listing_to_decision_drop_card_B` (`n = 1`, `T = 1`, `B = {0,1,2,3,4}`).
  * Drop `hC : #C ≤ n`: `listing_to_decision_drop_card_C` (`n = 1`, `T = 1`, `C = {0,1,2,3,4}`).
* `Cslib.Algorithms.Lean.Submodular`:
  * `div_three_le_doubleGreedyDet`: drop `hOPT : OPT ⊆ xs.toFinset`
    (`doubleGreedyDet_drop_opt_subset`).
  * `div_two_le_expected_doubleGreedyRand`: drop `hOPT : OPT ⊆ xs.toFinset`
    (`doubleGreedyRand_drop_opt_subset`).
  * `exists_tight_doubleGreedyDet`: drop `hε : 0 < ε` (`exists_tight_doubleGreedyDet_drop_eps_pos`).
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.HypothesisTightness

open Finset

/-! ### 1. Peeling Round Bound and Exponent Transfers (`ConvToInt.lean`, `ModeledReduction.lean`) -/

section ConvToIntAndModeledReduction

open Cslib.Algorithms.ThreeSum.RealToInt

/-- Necessity of `hsub : ∀ P ∈ rounds, P ⊆ idxDom n` in `peeling_rounds_sq_le`: three pairwise
disjoint singletons outside `idxDom 0 = {0}` satisfy the size lower bound for `K = 1` yet give
`rounds.length ^ 2 = 9 > 8 = 8 * K`. -/
theorem peeling_rounds_drop_subset :
    ∃ (n K : ℕ) (rounds : List (Finset ℤ)),
      rounds.Pairwise Disjoint ∧
      (∀ P ∈ rounds, (n + 1) ^ 2 ≤ 2 * K * (#P) ^ 2) ∧
      ¬ (∀ P ∈ rounds, P ⊆ idxDom n) ∧
      ¬ (rounds.length ^ 2 ≤ 8 * K) := by
  refine ⟨0, 1, [{0}, {1}, {2}], ?_, ?_, ?_, by decide⟩
  · simp [List.pairwise_cons]
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> decide
  · intro hsub
    have h1 : (1 : ℤ) ∈ idxDom 0 := hsub {1} (by simp) (mem_singleton_self 1)
    simp only [idxDom, Nat.cast_zero, neg_zero, mem_Icc] at h1
    omega

/-- Necessity of `hpw : rounds.Pairwise Disjoint` in `peeling_rounds_sq_le`: repeating `{0}`
three times stays inside `idxDom 0` and satisfies the lower bound for `K = 1` yet gives
`rounds.length ^ 2 = 9 > 8 = 8 * K`. -/
theorem peeling_rounds_drop_pairwise :
    ∃ (n K : ℕ) (rounds : List (Finset ℤ)),
      (∀ P ∈ rounds, P ⊆ idxDom n) ∧
      (∀ P ∈ rounds, (n + 1) ^ 2 ≤ 2 * K * (#P) ^ 2) ∧
      ¬ rounds.Pairwise Disjoint ∧
      ¬ (rounds.length ^ 2 ≤ 8 * K) := by
  refine ⟨0, 1, [{0}, {0}, {0}], ?_, ?_, ?_, by decide⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> decide
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> decide
  · intro hpw
    have hd : Disjoint ({0} : Finset ℤ) {0} := (List.pairwise_cons.mp hpw).1 {0} (by simp)
    exact Finset.disjoint_left.mp hd (mem_singleton_self 0) (mem_singleton_self 0)

/-- Necessity of `hlb : ∀ P ∈ rounds, (n + 1) ^ 2 ≤ 2 * K * (#P) ^ 2` in `peeling_rounds_sq_le`:
for `n = 0`, `K = 0`, `rounds = [{0}]` is contained in `idxDom 0` and pairwise disjoint yet gives
`1 > 0`. -/
theorem peeling_rounds_drop_lower_bound :
    ∃ (n K : ℕ) (rounds : List (Finset ℤ)),
      (∀ P ∈ rounds, P ⊆ idxDom n) ∧
      rounds.Pairwise Disjoint ∧
      ¬ (∀ P ∈ rounds, (n + 1) ^ 2 ≤ 2 * K * (#P) ^ 2) ∧
      ¬ (rounds.length ^ 2 ≤ 8 * K) := by
  refine ⟨0, 0, [{0}], ?_, List.pairwise_singleton _ _, ?_, by decide⟩
  · intro P hP
    simp only [List.mem_singleton] at hP
    subst hP
    decide
  · intro hlb
    have h0 := hlb {0} (by simp)
    norm_num at h0

/-- Necessity of `hε0 : 0 < ε` in `convToInt_exponent_transfer`: at `ε = 0`, `D = 1`, `n = 1`,
`α = 0` fails `0 < α`. -/
theorem convToInt_exponent_drop_eps_pos :
    ∃ (ε D n : ℝ), ε ≤ 1 ∧ 1 ≤ D ∧ 1 ≤ n ∧ ¬ (0 < ε) ∧
      ¬ (0 < ε ^ 2 / (80 * D)) :=
  ⟨0, 1, 1, by norm_num, le_rfl, le_rfl, by norm_num, by norm_num⟩

private lemma convToInt_lhs_eq_rpow {ε n : ℝ} (hε : ε ≠ 0) (hn : 0 < n) :
    let K : ℝ := n ^ (ε / (40 * (1 : ℝ)))
    let L : ℝ := K ^ (4 / ε)
    let M : ℝ := L ^ (2 : ℝ) * K ^ (4 : ℝ)
    n * (K * L * M) ^ (1 : ℝ) = n ^ (13 / 10 + ε / 8) := by
  intro K L M
  have hK : K = n ^ (ε / 40) := by
    simp only [K, mul_one]
  have hL : L = n ^ ((1 : ℝ) / 10) := by
    simp only [L, hK, ← Real.rpow_mul hn.le]
    congr 1
    field_simp
    norm_num
  have hM : M = n ^ ((1 : ℝ) / 5 + ε / 10) := by
    simp only [M, hK, hL, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
    congr 1
    ring
  rw [hK, hL, hM, Real.rpow_one, ← Real.rpow_add hn, ← Real.rpow_add hn]
  conv_lhs =>
    lhs
    rw [← Real.rpow_one n]
  rw [← Real.rpow_add hn]
  congr 1
  ring

/-- Necessity of `hε1 : ε ≤ 1` in `convToInt_exponent_transfer`: at `ε = 8`, `D = 1`, `n = 2`,
the product term `n * (K * L * M) ^ D = 2 ^ (23 / 10)` strictly exceeds `n ^ (2 - α) = 2 ^ (6 / 5)`.
-/
theorem convToInt_exponent_drop_eps_le_one :
    ∃ (ε D n : ℝ), 0 < ε ∧ 1 ≤ D ∧ 1 ≤ n ∧ ¬ (ε ≤ 1) ∧
      let K : ℝ := n ^ (ε / (40 * D))
      let L : ℝ := K ^ (4 / ε)
      let M : ℝ := L ^ (2 : ℝ) * K ^ (4 : ℝ)
      let α : ℝ := ε ^ 2 / (80 * D)
      ¬ (n * (K * L * M) ^ D ≤ n ^ (2 - α)) := by
  refine ⟨8, 1, 2, by norm_num, le_rfl, by norm_num, by norm_num, ?_⟩
  intro K L M α hle
  have hLHS := convToInt_lhs_eq_rpow (ε := 8) (n := 2) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (K * L * M) ^ (1 : ℝ) = (2 : ℝ) ^ ((13 : ℝ) / 10 + 8 / 8) from hLHS] at hle
  have hexp := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hle
  dsimp only [α] at hexp
  norm_num at hexp

/-- Necessity of `hD : 1 ≤ D` in `convToInt_exponent_transfer`: at `ε = 1`, `D = -1`, `n = 1`,
`α = -1 / 80` fails `0 < α`. -/
theorem convToInt_exponent_drop_D_ge_one :
    ∃ (ε D n : ℝ), 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ n ∧ ¬ (1 ≤ D) ∧
      ¬ (0 < ε ^ 2 / (80 * D)) :=
  ⟨1, -1, 1, by norm_num, le_rfl, le_rfl, by norm_num, by norm_num⟩

/-- Necessity of `hn : 1 ≤ n` in `convToInt_exponent_transfer`: at `ε = 1`, `D = 1`, `n = 1 / 2`,
the product term `(1 / 2) ^ (57 / 40)` strictly exceeds `(1 / 2) ^ (159 / 80)`. -/
theorem convToInt_exponent_drop_n_ge_one :
    ∃ (ε D n : ℝ), 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ D ∧ ¬ (1 ≤ n) ∧
      let K : ℝ := n ^ (ε / (40 * D))
      let L : ℝ := K ^ (4 / ε)
      let M : ℝ := L ^ (2 : ℝ) * K ^ (4 : ℝ)
      let α : ℝ := ε ^ 2 / (80 * D)
      ¬ (n * (K * L * M) ^ D ≤ n ^ (2 - α)) := by
  refine ⟨1, 1, 1 / 2, by norm_num, le_rfl, le_rfl, by norm_num, ?_⟩
  intro K L M α hle
  have hLHS := convToInt_lhs_eq_rpow (ε := 1) (n := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) * (K * L * M) ^ (1 : ℝ) =
      (1 / 2 : ℝ) ^ ((13 : ℝ) / 10 + 1 / 8) from hLHS] at hle
  have hlt : (1 / 2 : ℝ) ^ (2 - α) < (1 / 2 : ℝ) ^ ((13 : ℝ) / 10 + 1 / 8) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num [α])
  linarith

/-- Necessity of scaling `β` by `1 / D` in `realToConv_exponent_transfer`: under the unscaled
`ε = 1` schedule (`γ = 1 / 100`, `δ = 4 * γ`, `β = 1 / 8`, `g = n ^ (1 - δ / 2)`), the degree-`D`
Lemma 3.9 / LLL work term `n ^ (3 * γ) * (g * g ^ (2 * β * D))` equals `n ^ (447 / 200)` at
`D = 5`, strictly exceeding `n ^ 2` for every `n > 1`. -/
theorem realToConv_unscaled_beta_fails_at_D_five {n : ℝ} (hn : 1 < n) :
    let γ : ℝ := 1 / 100
    let δ : ℝ := 4 * γ
    let β : ℝ := 1 / 8
    let g : ℝ := n ^ (1 - δ / 2)
    ¬ (n ^ (3 * γ) * (g * g ^ (2 * β * (5 : ℝ))) ≤ n ^ (2 : ℝ)) := by
  intro γ δ β g hle
  have hn0 : 0 ≤ n := by linarith
  have hn_pos : 0 < n := by linarith
  have hLHS : n ^ (3 * γ) * (g * g ^ (2 * β * (5 : ℝ))) = n ^ ((447 : ℝ) / 200) := by
    dsimp only [g, γ, δ, β]
    rw [← Real.rpow_mul hn0, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 1
    norm_num
  rw [hLHS] at hle
  have hexp := (Real.rpow_le_rpow_left_iff hn).mp hle
  norm_num at hexp

/-- Necessity of the `δ * γ / 4` slack in `realToConv_exponent_transfer`: at `ε = 99 / 100`,
`γ = 99 / 10000`, `δ = 4 * γ`, integer scale-level count `L = ⌈1 / γ⌉₊ = 102` satisfies
`δ / (2 * 102) < δ * γ / 2`, so the zero-slack target `α = δ * γ / 2` fails at `n = 2`. -/
theorem realToConv_zero_slack_ceil_fails :
    let γ : ℝ := (99 / 100 : ℝ) / 100
    let δ : ℝ := 4 * γ
    let α : ℝ := δ * γ / 2
    ¬ ((2 : ℝ) ^ (2 - δ / (2 * (⌈1 / γ⌉₊ : ℝ))) ≤ (2 : ℝ) ^ (2 - α)) := by
  intro γ δ α hle
  have hceil : ⌈1 / γ⌉₊ = 102 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    dsimp only [γ]
    norm_num
  rw [hceil] at hle
  have hexp := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hle
  dsimp only [α, δ, γ] at hexp
  norm_num at hexp

end ConvToIntAndModeledReduction

/-! ### 2. Almost-Additive Linear Hashing (`LinearHash.lean`) -/

section LinearHash

open Cslib.Algorithms.ThreeSum.RealToInt

private lemma linearHash_zero_of_zmod_zero {p m : ℕ} (seed : ZMod p × ZMod p) {x : ℤ}
    (hx : (x : ZMod p) = 0) : linearHash p m seed x = 0 := by
  simp only [linearHash, rawLinearHash, hx, Int.cast_zero, mul_zero, zero_add, sub_self]

private lemma card_triple_zero_of_zmod_zero {p m : ℕ} [NeZero p] {x y z : ℤ}
    (hx : (x : ZMod p) = 0) (hy : (y : ZMod p) = 0) (hz : (z : ZMod p) = 0) :
    #(Finset.univ.filter fun seed : ZMod p × ZMod p =>
      linearHash p m seed x + linearHash p m seed y + linearHash p m seed z = 0) = p ^ 2 := by
  have hall : (Finset.univ.filter fun seed : ZMod p × ZMod p =>
      linearHash p m seed x + linearHash p m seed y + linearHash p m seed z = 0) = Finset.univ := by
    ext seed
    simp only [mem_filter, mem_univ, true_and,
      linearHash_zero_of_zmod_zero seed hx, linearHash_zero_of_zmod_zero seed hy,
      linearHash_zero_of_zmod_zero seed hz, add_zero]
  rw [hall, card_univ, Fintype.card_prod, ZMod.card, sq]

private lemma card_triple_composite_ge {p d q : ℕ} [NeZero p] (hd : 0 < d) (hdq : d * q = p) :
    q * p ≤ #(Finset.univ.filter fun seed : ZMod p × ZMod p =>
      linearHash p p seed (q : ℤ) + linearHash p p seed 0 + linearHash p p seed 0 = 0) := by
  let f : Fin q × ZMod p → ZMod p × ZMod p := fun kb => (((d * kb.1.val : ℕ) : ZMod p), kb.2)
  have hle : #(Finset.univ : Finset (Fin q × ZMod p)) ≤
      #(Finset.univ.filter fun seed : ZMod p × ZMod p =>
        linearHash p p seed (q : ℤ) + linearHash p p seed 0 + linearHash p p seed 0 = 0) := by
    refine Finset.card_le_card_of_injOn f (fun kb _ => ?_) (fun kb₁ _ kb₂ _ h => ?_)
    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hmul : (((d * kb.1.val : ℕ) : ZMod p) * ((q : ℤ) : ZMod p)) = 0 := by
        rw [Int.cast_natCast, ← Nat.cast_mul, show d * kb.1.val * q = p * kb.1.val by nlinarith,
          Nat.cast_mul, ZMod.natCast_self, zero_mul]
      simp only [f, add_zero, linearHash, rawLinearHash, hmul, Int.cast_zero,
        mul_zero, zero_add, sub_self]
    · have h1 : ((d * kb₁.1.val : ℕ) : ZMod p) = ((d * kb₂.1.val : ℕ) : ZMod p) :=
        congrArg Prod.fst h
      have h2 : kb₁.2 = kb₂.2 := (Prod.mk.inj h).2
      have hlt1 : d * kb₁.1.val < p := by nlinarith [kb₁.1.isLt]
      have hlt2 : d * kb₂.1.val < p := by nlinarith [kb₂.1.isLt]
      have hv : d * kb₁.1.val = d * kb₂.1.val := by
        rw [← ZMod.val_natCast_of_lt hlt1, ← ZMod.val_natCast_of_lt hlt2, h1]
      exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left hd hv)) h2
  simpa only [card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card] using hle

/-- Necessity of `hp : p.Prime` in `linearHash_triple_eq_const_le`: for composite
`p = 255 = 5 * 51`, `U = 51`, `m = 255`, `(x, y, z) = (51, 0, 0)`, every seed `(5 * k, b)`
(`51 * 255` seeds) hashes `51` identically to `0`, giving `m * #S ≥ 51 * 255 ^ 2 > 50 * 255 ^ 2`. -/
theorem linearHash_triple_drop_prime :
    ∃ (p U m : ℕ) (_ : NeZero p) (x y z c : ℤ),
      4 * U < p ∧ 1 ≤ m ∧ m ≤ p ∧ |x| ≤ U ∧ |y| ≤ U ∧ |z| ≤ U ∧ x + y + z ≠ 0 ∧
      ¬ p.Prime ∧
      ¬ (m * #(Finset.univ.filter fun seed : ZMod p × ZMod p =>
        linearHash p m seed x + linearHash p m seed y + linearHash p m seed z = c) ≤
        50 * p ^ 2) := by
  refine ⟨255, 51, 255, inferInstance, 51, 0, 0, 0, by omega, by omega, by omega,
    by norm_num, by norm_num, by norm_num, by omega,
    fun hp => by have := hp.eq_one_or_self_of_dvd 5 (by norm_num); omega, ?_⟩
  have hcard := card_triple_composite_ge (p := 255) (d := 5) (q := 51) (by omega) (by omega)
  change 51 * 255 ≤ #(Finset.univ.filter fun seed : ZMod 255 × ZMod 255 =>
    linearHash 255 255 seed 51 + linearHash 255 255 seed 0 +
      linearHash 255 255 seed 0 = 0) at hcard
  omega

/-- Necessity of `hU : 4 * U < p` in `linearHash_triple_eq_const_le`: for prime `p = 53`,
`U = 53`, `m = 53`, `(x, y, z) = (53, 0, 0)`, wrap-around modulo `53` makes every seed hash to `0`,
giving `53 * 53 ^ 2 > 50 * 53 ^ 2`. -/
theorem linearHash_triple_drop_universe_bound :
    ∃ (p U m : ℕ) (_ : NeZero p) (x y z c : ℤ),
      p.Prime ∧ 1 ≤ m ∧ m ≤ p ∧ |x| ≤ U ∧ |y| ≤ U ∧ |z| ≤ U ∧ x + y + z ≠ 0 ∧
      ¬ (4 * U < p) ∧
      ¬ (m * #(Finset.univ.filter fun seed : ZMod p × ZMod p =>
        linearHash p m seed x + linearHash p m seed y + linearHash p m seed z = c) ≤
        50 * p ^ 2) := by
  refine ⟨53, 53, 53, inferInstance, 53, 0, 0, 0, by norm_num, by omega, by omega,
    by norm_num, by norm_num, by norm_num, by omega, by omega, ?_⟩
  rw [card_triple_zero_of_zmod_zero (by
      rw [show (53 : ℤ) = ((53 : ℕ) : ℤ) from rfl, Int.cast_natCast, ZMod.natCast_self]) rfl rfl]
  omega

/-- Necessity of `hmp : m ≤ p` in `linearHash_triple_eq_const_le`: for prime `p = 5`, `U = 1`,
`m = 251`, `(x, y, z) = (1, 0, 0)`, the `5` zero-slope seeds `(0, b)` all yield `0`, giving
`251 * #S ≥ 251 * 5 = 1255 > 1250 = 50 * 5 ^ 2`. -/
theorem linearHash_triple_drop_range_le_prime :
    ∃ (p U m : ℕ) (_ : NeZero p) (x y z c : ℤ),
      p.Prime ∧ 4 * U < p ∧ 1 ≤ m ∧ |x| ≤ U ∧ |y| ≤ U ∧ |z| ≤ U ∧ x + y + z ≠ 0 ∧
      ¬ (m ≤ p) ∧
      ¬ (m * #(Finset.univ.filter fun seed : ZMod p × ZMod p =>
        linearHash p m seed x + linearHash p m seed y + linearHash p m seed z = c) ≤
        50 * p ^ 2) := by
  refine ⟨5, 1, 251, inferInstance, 1, 0, 0, 0, by norm_num, by omega, by omega,
    by norm_num, by norm_num, by norm_num, by omega, by omega, ?_⟩
  let S := Finset.univ.filter fun seed : ZMod 5 × ZMod 5 =>
    linearHash 5 251 seed 1 + linearHash 5 251 seed 0 + linearHash 5 251 seed 0 = 0
  let f : ZMod 5 ↪ ZMod 5 × ZMod 5 :=
    ⟨fun b => (0, b), fun _ _ h => congrArg Prod.snd h⟩
  have hsub : Finset.univ.map f ⊆ S := by
    intro seed hseed
    obtain ⟨b, _, rfl⟩ := mem_map.mp hseed
    have hfb : f b = (0, b) := rfl
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [hfb]
    simp only [add_zero, linearHash, rawLinearHash, zero_mul, zero_add, sub_self]
  have hcard : 5 ≤ #S := by
    calc 5 = #(Finset.univ.map f) := by rw [card_map, card_univ, ZMod.card]
      _ ≤ #S := card_le_card hsub
  change ¬ (251 * #S ≤ 50 * 5 ^ 2)
  omega

/-- Necessity of `hx : |x| ≤ U` in `linearHash_triple_eq_const_le`: for prime `p = 53`, `U = 0`,
`m = 53`, taking `x = 53` outside `[-0, 0]` wraps to `0 (mod 53)`, giving `53 ^ 3 > 50 * 53 ^ 2`.
-/
theorem linearHash_triple_drop_hx :
    ∃ (p U m : ℕ) (_ : NeZero p) (x y z c : ℤ),
      p.Prime ∧ 4 * U < p ∧ 1 ≤ m ∧ m ≤ p ∧ |y| ≤ U ∧ |z| ≤ U ∧ x + y + z ≠ 0 ∧
      ¬ (|x| ≤ U) ∧
      ¬ (m * #(Finset.univ.filter fun seed : ZMod p × ZMod p =>
        linearHash p m seed x + linearHash p m seed y + linearHash p m seed z = c) ≤
        50 * p ^ 2) := by
  refine ⟨53, 0, 53, inferInstance, 53, 0, 0, 0, by norm_num, by omega, by omega, by omega,
    by norm_num, by norm_num, by omega, by norm_num, ?_⟩
  rw [card_triple_zero_of_zmod_zero (by
      rw [show (53 : ℤ) = ((53 : ℕ) : ℤ) from rfl, Int.cast_natCast, ZMod.natCast_self]) rfl rfl]
  omega

/-- Necessity of `hy : |y| ≤ U` in `linearHash_triple_eq_const_le`: symmetric to `hx` with
`y = 53` outside `[-0, 0]`. -/
theorem linearHash_triple_drop_hy :
    ∃ (p U m : ℕ) (_ : NeZero p) (x y z c : ℤ),
      p.Prime ∧ 4 * U < p ∧ 1 ≤ m ∧ m ≤ p ∧ |x| ≤ U ∧ |z| ≤ U ∧ x + y + z ≠ 0 ∧
      ¬ (|y| ≤ U) ∧
      ¬ (m * #(Finset.univ.filter fun seed : ZMod p × ZMod p =>
        linearHash p m seed x + linearHash p m seed y + linearHash p m seed z = c) ≤
        50 * p ^ 2) := by
  refine ⟨53, 0, 53, inferInstance, 0, 53, 0, 0, by norm_num, by omega, by omega, by omega,
    by norm_num, by norm_num, by omega, by norm_num, ?_⟩
  rw [card_triple_zero_of_zmod_zero rfl (by
      rw [show (53 : ℤ) = ((53 : ℕ) : ℤ) from rfl, Int.cast_natCast, ZMod.natCast_self]) rfl]
  omega

/-- Necessity of `hz : |z| ≤ U` in `linearHash_triple_eq_const_le`: symmetric to `hx` with
`z = 53` outside `[-0, 0]`. -/
theorem linearHash_triple_drop_hz :
    ∃ (p U m : ℕ) (_ : NeZero p) (x y z c : ℤ),
      p.Prime ∧ 4 * U < p ∧ 1 ≤ m ∧ m ≤ p ∧ |x| ≤ U ∧ |y| ≤ U ∧ x + y + z ≠ 0 ∧
      ¬ (|z| ≤ U) ∧
      ¬ (m * #(Finset.univ.filter fun seed : ZMod p × ZMod p =>
        linearHash p m seed x + linearHash p m seed y + linearHash p m seed z = c) ≤
        50 * p ^ 2) := by
  refine ⟨53, 0, 53, inferInstance, 0, 0, 53, 0, by norm_num, by omega, by omega, by omega,
    by norm_num, by norm_num, by omega, by norm_num, ?_⟩
  rw [card_triple_zero_of_zmod_zero rfl rfl (by
      rw [show (53 : ℤ) = ((53 : ℕ) : ℤ) from rfl, Int.cast_natCast, ZMod.natCast_self])]
  omega

/-- Necessity of `hsum : x + y + z ≠ 0` in `linearHash_triple_eq_const_le`: for `p = 53`, `U = 0`,
`m = 53`, `(x, y, z) = (0, 0, 0)`, every seed maps `0 + 0 + 0` to `0`, giving
`53 * 53 ^ 2 > 50 * 53 ^ 2`. -/
theorem linearHash_triple_drop_nonzero_sum :
    ∃ (p U m : ℕ) (_ : NeZero p) (x y z c : ℤ),
      p.Prime ∧ 4 * U < p ∧ 1 ≤ m ∧ m ≤ p ∧ |x| ≤ U ∧ |y| ≤ U ∧ |z| ≤ U ∧
      ¬ (x + y + z ≠ 0) ∧
      ¬ (m * #(Finset.univ.filter fun seed : ZMod p × ZMod p =>
        linearHash p m seed x + linearHash p m seed y + linearHash p m seed z = c) ≤
        50 * p ^ 2) := by
  refine ⟨53, 0, 53, inferInstance, 0, 0, 0, 0, by norm_num, by omega, by omega, by omega,
    by norm_num, by norm_num, by norm_num, by omega, ?_⟩
  rw [card_triple_zero_of_zmod_zero rfl rfl rfl]
  omega

end LinearHash

/-! ### 3. Listing-to-Decision Reduction (`ListingToDecision.lean`) -/

section ListingToDecision

open Cslib.Algorithms.ThreeSum Cslib.Algorithms.ThreeSum.RealToInt

private def exactThreeSumOracle (X Y Z : Finset ℤ) : Bool :=
  decide ((X ×ˢ Y ×ˢ Z).filter fun (a, b, c) => a + b + c = 0).Nonempty

private lemma exactThreeSumOracle_spec (X Y Z : Finset ℤ) :
    exactThreeSumOracle X Y Z = true ↔ HasThreeSetSolution X Y Z := by
  simp only [exactThreeSumOracle, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b, c⟩, h⟩
    obtain ⟨hm, hs⟩ := mem_filter.mp h
    obtain ⟨ha, hbc⟩ := mem_product.mp hm
    obtain ⟨hb, hc⟩ := mem_product.mp hbc
    exact ⟨a, ha, b, hb, c, hc, hs⟩
  · rintro ⟨a, ha, b, hb, c, hc, hs⟩
    exact ⟨(a, b, c), mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_product.mpr ⟨hb, hc⟩⟩, hs⟩⟩

private lemma listThreeSumOut_empty_of_filter_nil
    (oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool) (n T : ℕ) (A B C : Finset ℤ)
    (hfilt : ∀ i j ℓ : Fin (Nat.sqrt T + 1),
      oracle (sortedBlock A ((n + (Nat.sqrt T + 1) - 1) / (Nat.sqrt T + 1) + 1) i.val)
        (sortedBlock B ((n + (Nat.sqrt T + 1) - 1) / (Nat.sqrt T + 1) + 1) j.val)
        (sortedBlock C ((n + (Nat.sqrt T + 1) - 1) / (Nat.sqrt T + 1) + 1) ℓ.val) = false) :
    listThreeSumOut oracle n T A B C = ∅ := by
  unfold listThreeSumOut listThreeSumBoxes
  set k := Nat.sqrt T + 1
  set blkSize := (n + k - 1) / k + 1
  have hnil : ((feasibleBlockTriples A B C k blkSize).toList.map fun (i, j, ℓ) =>
      ({ first := sortedBlock A blkSize i.val, second := sortedBlock B blkSize j.val,
         third := sortedBlock C blkSize ℓ.val } : ThreeSets (Finset ℤ))).filter
      (fun b => oracle b.first b.second b.third) = [] := by
    rw [List.filter_eq_nil_iff]
    intro b hb
    obtain ⟨⟨i, j, ℓ⟩, _, rfl⟩ := List.mem_map.mp hb
    simp [hfilt i j ℓ]
  have hrun : ∀ r (s : ℕ), (runHalvingRounds oracle s r []).1 = [] := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro s
      simp only [runHalvingRounds, halveRound, List.map_nil, List.flatMap_nil, List.take_nil, ih]
  dsimp only
  rw [hnil, List.take_nil, hrun, List.map_nil, List.foldr_nil]

private lemma sort_eq_of_nodup_pairwise {S : Finset ℤ} {L : List ℤ} (hL : L.Pairwise (· ≤ ·))
    (hnd : L.Nodup) (hmem : ∀ x, x ∈ S ↔ x ∈ L) : S.sort (· ≤ ·) = L := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => le_antisymm h₁ h₂)
    (Finset.pairwise_sort _ _) hL ?_
  refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd).mpr fun x => ?_
  rw [Finset.mem_sort, hmem]

private lemma sortedBlock_five_mem_lt_four (i : Fin 2) :
    ∀ x ∈ sortedBlock ({0, 1, 2, 3, 4} : Finset ℤ) 2 i.val, x < 4 := by
  have hsort : ({0, 1, 2, 3, 4} : Finset ℤ).sort (· ≤ ·) = [0, 1, 2, 3, 4] :=
    sort_eq_of_nodup_pairwise (by decide) (by decide) fun x => by
      simp only [mem_insert, mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
  intro x hx
  unfold sortedBlock at hx
  rw [hsort] at hx
  rcases i with ⟨i, hi⟩
  interval_cases i
  · simp only [zero_mul, List.drop_zero, List.take_succ_cons, List.take_zero, List.toFinset_cons,
      List.toFinset_nil, mem_insert, notMem_empty, or_false] at hx
    omega
  · simp only [one_mul, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.toFinset_cons, List.toFinset_nil, mem_insert, notMem_empty, or_false] at hx
    omega

/-- Necessity of `horacle` completeness in `listing_to_decision_spec`: a constant-`false` oracle
on `A = B = C = {0}`, `n = T = 1` misses `(0, 0, 0)`, yielding `#out = 0 < 1 = min T #totalSols`.
-/
theorem listing_to_decision_drop_oracle_complete :
    ∃ (oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool) (n T : ℕ) (A B C : Finset ℤ),
      #A ≤ n ∧ #B ≤ n ∧ #C ≤ n ∧
      (∀ X Y Z, oracle X Y Z = true → HasThreeSetSolution X Y Z) ∧
      ¬ (∀ X Y Z, oracle X Y Z = true ↔ HasThreeSetSolution X Y Z) ∧
      let totalSols := (A ×ˢ B ×ˢ C).filter fun (a, b, c) => a + b + c = 0
      ¬ (min T #totalSols ≤ #(listThreeSumOut oracle n T A B C)) := by
  refine ⟨fun _ _ _ => false, 1, 1, {0}, {0}, {0}, by decide, by decide, by decide,
    fun _ _ _ h => (Bool.false_ne_true h).elim, ?_, ?_⟩
  · intro h
    have h0 := (h {0} {0} {0}).mpr ⟨0, mem_singleton_self 0, 0, mem_singleton_self 0,
      0, mem_singleton_self 0, rfl⟩
    exact Bool.false_ne_true h0
  · rw [listThreeSumOut_empty_of_filter_nil _ _ _ _ _ _ (fun _ _ _ => rfl)]
    decide

private lemma halveBoxStep_const_true_spec (b : ThreeSets (Finset ℤ)) :
    (halveBoxStep (fun _ _ _ => true) b).1 ≠ [] ∧
      ∀ s ∈ (halveBoxStep (fun _ _ _ => true) b).1,
        s.first ⊆ b.first ∧ s.second = b.second ∧ s.third = b.third := by
  unfold halveBoxStep
  split_ifs
  · refine ⟨List.cons_ne_nil _ _, fun s hs => ?_⟩
    obtain rfl := List.mem_singleton.mp hs
    exact ⟨Subset.rfl, rfl, rfl⟩
  · refine ⟨List.cons_ne_nil _ _, fun s hs => ?_⟩
    simp only [List.mem_append, ↓reduceIte, List.mem_singleton] at hs
    rcases hs with rfl | rfl <;>
      exact ⟨fun x hx => (Finset.mem_sort (· ≤ ·)).mp
        (by first | exact List.mem_of_mem_take (List.mem_toFinset.mp hx)
                  | exact List.mem_of_mem_drop (List.mem_toFinset.mp hx)), rfl, rfl⟩

private lemma feasibleBlockTriples_pm1_zero_nonempty :
    (feasibleBlockTriples ({-1, 1} : Finset ℤ) {0} {0} 2 2).Nonempty := by
  have hA0 : sortedBlock ({-1, 1} : Finset ℤ) 2 0 = {-1, 1} := by
    have hsort : ({-1, 1} : Finset ℤ).sort (· ≤ ·) = [-1, 1] :=
      sort_eq_of_nodup_pairwise (by decide) (by decide) fun x => by
        simp only [mem_insert, mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
    unfold sortedBlock
    rw [hsort]
    decide
  have hB0 : sortedBlock ({0} : Finset ℤ) 2 0 = {0} := by
    simp [sortedBlock, Finset.sort_singleton]
  refine ⟨(0, 0, 0), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  simp only [Fin.val_zero, hA0, hB0]
  refine ⟨by simp, by simp, by simp, ?_, ?_⟩
  · linarith [min'_le ({-1, 1} : Finset ℤ) (-1) (by simp), min'_le ({0} : Finset ℤ) 0 (by simp)]
  · linarith [le_max' ({-1, 1} : Finset ℤ) 1 (by simp), le_max' ({0} : Finset ℤ) 0 (by simp)]

private lemma mem_of_mem_sortedBlock {S : Finset ℤ} {blkSize j : ℕ} {x : ℤ}
    (hx : x ∈ sortedBlock S blkSize j) : x ∈ S :=
  (Finset.mem_sort (· ≤ ·)).mp
    (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hx)))

/-- Necessity of `horacle` soundness in `listing_to_decision_spec`: a constant-`true` oracle on
`A = {-1, 1}`, `B = C = {0}`, `n = 2`, `T = 1` returns a box whose `threeSetSols` is empty,
violating `∀ b ∈ res.1, (threeSetSols b).Nonempty`. -/
theorem listing_to_decision_drop_oracle_sound :
    ∃ (oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool) (n T : ℕ) (A B C : Finset ℤ),
      #A ≤ n ∧ #B ≤ n ∧ #C ≤ n ∧
      (∀ X Y Z, HasThreeSetSolution X Y Z → oracle X Y Z = true) ∧
      ¬ (∀ X Y Z, oracle X Y Z = true ↔ HasThreeSetSolution X Y Z) ∧
      ¬ (∀ b ∈ (listThreeSumBoxes oracle n T A B C).1, (threeSetSols b).Nonempty) := by
  refine ⟨fun _ _ _ => true, 2, 1, {-1, 1}, {0}, {0}, by decide, by decide, by decide,
    fun _ _ _ _ => rfl, ?_, ?_⟩
  · intro h
    obtain ⟨a, ha, _⟩ := (h ∅ ∅ ∅).mp rfl
    exact notMem_empty a ha
  · intro hall
    set initBoxes : List (ThreeSets (Finset ℤ)) :=
      (((feasibleBlockTriples ({-1, 1} : Finset ℤ) {0} {0} 2 2).toList.map fun t =>
        ({ first := sortedBlock ({-1, 1} : Finset ℤ) 2 t.1.val,
           second := sortedBlock ({0} : Finset ℤ) 2 t.2.1.val,
           third := sortedBlock ({0} : Finset ℤ) 2 t.2.2.val } : ThreeSets (Finset ℤ))).filter
        fun _ => true).take 1
    have hres_eq : (listThreeSumBoxes (fun _ _ _ => true) 2 1 {-1, 1} {0} {0}).1 =
        (halveRound (fun _ _ _ => true) 1 initBoxes).1 := by
      unfold listThreeSumBoxes
      have hsqrt : Nat.sqrt 1 + 1 = 2 := by norm_num
      have hclog : Nat.clog 2 2 = 1 := by simp [Nat.clog_of_one_lt]
      generalize hk : Nat.sqrt 1 + 1 = k
      obtain rfl : k = 2 := hk.symm.trans hsqrt
      simp only [show (2 + 2 - 1) / 2 + 1 = 2 by omega, hclog, runHalvingRounds, initBoxes]
    have hinit_ne : initBoxes ≠ [] := by
      obtain ⟨x, hx⟩ := feasibleBlockTriples_pm1_zero_nonempty
      simp [initBoxes, List.take_eq_nil_iff, Finset.toList_eq_nil,
        Finset.ne_empty_iff_nonempty.mpr ⟨x, hx⟩]
    obtain ⟨hd, tl, hhd⟩ := List.exists_cons_of_ne_nil hinit_ne
    obtain ⟨b, tl', htl'⟩ := List.exists_cons_of_ne_nil (halveBoxStep_const_true_spec hd).1
    have hb : b ∈ (halveRound (fun _ _ _ => true) 1 initBoxes).1 := by
      simp [halveRound, hhd, htl']
    have hbu := (halveBoxStep_const_true_spec hd).2 b (by simp [htl'])
    have hhd_mem : hd ∈ initBoxes := by simp [hhd]
    obtain ⟨⟨i, j, ℓ⟩, _, rfl⟩ :=
      List.mem_map.mp (List.mem_filter.mp (List.mem_of_mem_take hhd_mem)).1
    obtain ⟨⟨a, b', c⟩, hs⟩ := hall b (hres_eq.symm ▸ hb)
    simp only [threeSetSols, mem_filter, mem_product] at hs
    have ha' : a ∈ ({-1, 1} : Finset ℤ) := mem_of_mem_sortedBlock (hbu.1 hs.1.1)
    have hb'' : b' ∈ ({0} : Finset ℤ) := mem_of_mem_sortedBlock (hbu.2.1 ▸ hs.1.2.1)
    have hc' : c ∈ ({0} : Finset ℤ) := mem_of_mem_sortedBlock (hbu.2.2 ▸ hs.1.2.2)
    simp only [mem_insert, mem_singleton] at ha' hb'' hc'
    omega

/-- Necessity of `hA : #A ≤ n` in `listing_to_decision_spec`: with `n = T = 1` (`k = blkSize = 2`),
`A = {0, 1, 2, 3, 4}` exceeds `k * blkSize = 4`, so element `4` is never covered by any sorted
block and `(4, 0, -4)` is missed (`#out = 0 < 1 = min T #totalSols`). -/
theorem listing_to_decision_drop_card_A :
    ∃ (oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool) (n T : ℕ) (A B C : Finset ℤ),
      (∀ X Y Z, oracle X Y Z = true ↔ HasThreeSetSolution X Y Z) ∧
      #B ≤ n ∧ #C ≤ n ∧ ¬ (#A ≤ n) ∧
      let totalSols := (A ×ˢ B ×ˢ C).filter fun (a, b, c) => a + b + c = 0
      ¬ (min T #totalSols ≤ #(listThreeSumOut oracle n T A B C)) := by
  refine ⟨exactThreeSumOracle, 1, 1, {0, 1, 2, 3, 4}, {0}, {-4}, exactThreeSumOracle_spec,
    by decide, by decide, by decide, ?_⟩
  have hout : listThreeSumOut exactThreeSumOracle 1 1 {0, 1, 2, 3, 4} {0} {-4} = ∅ := by
    refine listThreeSumOut_empty_of_filter_nil _ _ _ _ _ _ fun i j ℓ => ?_
    rw [Bool.eq_false_iff]
    intro htrue
    obtain ⟨a, ha, b, hb, c, hc, hsum⟩ := (exactThreeSumOracle_spec _ _ _).mp htrue
    have ha4 : a < 4 := sortedBlock_five_mem_lt_four i a ha
    have hb0 : b = 0 := mem_singleton.mp ((Finset.mem_sort (· ≤ ·)).mp
      (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hb))))
    have hc4 : c = -4 := mem_singleton.mp ((Finset.mem_sort (· ≤ ·)).mp
      (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hc))))
    omega
  intro totalSols
  rw [hout, card_empty]
  have hmem : (4, 0, -4) ∈ totalSols := by simp [totalSols]
  have hpos : 1 ≤ #totalSols := card_pos.mpr ⟨_, hmem⟩
  omega

/-- Necessity of `hB : #B ≤ n` in `listing_to_decision_spec`: symmetric to `hA` with
`B = {0, 1, 2, 3, 4}`, `A = {0}`, `C = {-4}`. -/
theorem listing_to_decision_drop_card_B :
    ∃ (oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool) (n T : ℕ) (A B C : Finset ℤ),
      (∀ X Y Z, oracle X Y Z = true ↔ HasThreeSetSolution X Y Z) ∧
      #A ≤ n ∧ #C ≤ n ∧ ¬ (#B ≤ n) ∧
      let totalSols := (A ×ˢ B ×ˢ C).filter fun (a, b, c) => a + b + c = 0
      ¬ (min T #totalSols ≤ #(listThreeSumOut oracle n T A B C)) := by
  refine ⟨exactThreeSumOracle, 1, 1, {0}, {0, 1, 2, 3, 4}, {-4}, exactThreeSumOracle_spec,
    by decide, by decide, by decide, ?_⟩
  have hout : listThreeSumOut exactThreeSumOracle 1 1 {0} {0, 1, 2, 3, 4} {-4} = ∅ := by
    refine listThreeSumOut_empty_of_filter_nil _ _ _ _ _ _ fun i j ℓ => ?_
    rw [Bool.eq_false_iff]
    intro htrue
    obtain ⟨a, ha, b, hb, c, hc, hsum⟩ := (exactThreeSumOracle_spec _ _ _).mp htrue
    have ha0 : a = 0 := mem_singleton.mp ((Finset.mem_sort (· ≤ ·)).mp
      (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp ha))))
    have hb4 : b < 4 := sortedBlock_five_mem_lt_four j b hb
    have hc4 : c = -4 := mem_singleton.mp ((Finset.mem_sort (· ≤ ·)).mp
      (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hc))))
    omega
  intro totalSols
  rw [hout, card_empty]
  have hmem : (0, 4, -4) ∈ totalSols := by simp [totalSols]
  have hpos : 1 ≤ #totalSols := card_pos.mpr ⟨_, hmem⟩
  omega

/-- Necessity of `hC : #C ≤ n` in `listing_to_decision_spec`: symmetric to `hA` with
`C = {0, 1, 2, 3, 4}`, `A = {0}`, `B = {-4}`. -/
theorem listing_to_decision_drop_card_C :
    ∃ (oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool) (n T : ℕ) (A B C : Finset ℤ),
      (∀ X Y Z, oracle X Y Z = true ↔ HasThreeSetSolution X Y Z) ∧
      #A ≤ n ∧ #B ≤ n ∧ ¬ (#C ≤ n) ∧
      let totalSols := (A ×ˢ B ×ˢ C).filter fun (a, b, c) => a + b + c = 0
      ¬ (min T #totalSols ≤ #(listThreeSumOut oracle n T A B C)) := by
  refine ⟨exactThreeSumOracle, 1, 1, {0}, {-4}, {0, 1, 2, 3, 4}, exactThreeSumOracle_spec,
    by decide, by decide, by decide, ?_⟩
  have hout : listThreeSumOut exactThreeSumOracle 1 1 {0} {-4} {0, 1, 2, 3, 4} = ∅ := by
    refine listThreeSumOut_empty_of_filter_nil _ _ _ _ _ _ fun i j ℓ => ?_
    rw [Bool.eq_false_iff]
    intro htrue
    obtain ⟨a, ha, b, hb, c, hc, hsum⟩ := (exactThreeSumOracle_spec _ _ _).mp htrue
    have ha0 : a = 0 := mem_singleton.mp ((Finset.mem_sort (· ≤ ·)).mp
      (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp ha))))
    have hb4 : b = -4 := mem_singleton.mp ((Finset.mem_sort (· ≤ ·)).mp
      (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hb))))
    have hc4 : c < 4 := sortedBlock_five_mem_lt_four ℓ c hc
    omega
  intro totalSols
  rw [hout, card_empty]
  have hmem : (0, -4, 4) ∈ totalSols := by simp [totalSols]
  have hpos : 1 ≤ #totalSols := card_pos.mpr ⟨_, hmem⟩
  omega

end ListingToDecision

/-! ### 4. Double Greedy (`DoubleGreedy.lean`) -/

section DoubleGreedy

open Cslib.Algorithms.Lean.Submodular

private lemma isSubmodular_card_cast {α β : Type*} [DecidableEq α] [Semiring β] [PartialOrder β] :
    IsSubmodular (fun S : Finset α => (#S : β)) := by
  intro A B
  have h := Finset.card_union_add_card_inter A B
  have hc : (#(A ∪ B) : β) + (#(A ∩ B) : β) = (#A : β) + (#B : β) := by
    rw [← Nat.cast_add, ← Nat.cast_add, h]
  exact hc.le

/-- Necessity of `hOPT : OPT ⊆ xs.toFinset` in `div_three_le_doubleGreedyDet`: on `Fin 1` with
`f S = #S`, `xs = []`, and `OPT = {0}`, `doubleGreedyDet f [] = ∅` gives `0 < 1 / 3`. -/
theorem doubleGreedyDet_drop_opt_subset :
    ∃ (f : Finset (Fin 1) → ℚ) (xs : List (Fin 1)) (OPT : Finset (Fin 1)),
      IsSubmodular f ∧ 0 ≤ f ∅ ∧ 0 ≤ f xs.toFinset ∧ ¬ (OPT ⊆ xs.toFinset) ∧
      ¬ (f OPT / 3 ≤ f (doubleGreedyDet f xs)) := by
  refine ⟨fun S => (#S : ℚ), [], {0}, isSubmodular_card_cast, by norm_num, by simp,
    by decide, ?_⟩
  rw [doubleGreedyDet_nil]
  norm_num

/-- Necessity of `hOPT : OPT ⊆ xs.toFinset` in `div_two_le_expected_doubleGreedyRand`: on `Fin 1`
with `f S = #S`, `xs = []`, and `OPT = {0}`, `doubleGreedyRand f [] = PMF.pure ∅` gives expected
value `0 < 1 / 2`. -/
theorem doubleGreedyRand_drop_opt_subset :
    ∃ (f : Finset (Fin 1) → ℝ) (xs : List (Fin 1)) (OPT : Finset (Fin 1)),
      IsSubmodular f ∧ 0 ≤ f ∅ ∧ 0 ≤ f xs.toFinset ∧ ¬ (OPT ⊆ xs.toFinset) ∧
      ¬ (f OPT / 2 ≤ ∑' S, (doubleGreedyRand f xs S).toReal * f S) := by
  refine ⟨fun S => (#S : ℝ), [], {0}, isSubmodular_card_cast, by norm_num, by simp,
    by decide, ?_⟩
  rw [doubleGreedyRand_nil]
  have htsum : (∑' S : Finset (Fin 1), ((PMF.pure (∅ : Finset (Fin 1))) S).toReal * (#S : ℝ)) =
      0 := by
    rw [tsum_eq_single (∅ : Finset (Fin 1))]
    · simp
    · intro S hS
      simp [PMF.pure_apply, hS]
  rw [htsum]
  norm_num

/-- Necessity of `hε : 0 < ε` in `exists_tight_doubleGreedyDet`: at `ε = 0`,
`div_three_le_doubleGreedyDet` forbids any nonnegative submodular function on `Fin 3` from beating
the `1 / 3` lower bound strictly. -/
theorem exists_tight_doubleGreedyDet_drop_eps_pos :
    ∃ ε : ℝ, ¬ (0 < ε) ∧
      ¬ ∃ (f : Finset (Fin 3) → ℝ) (OPT : Finset (Fin 3)),
        IsSubmodular f ∧ (∀ S, 0 ≤ f S) ∧ OPT ⊆ ([0, 1, 2] : List (Fin 3)).toFinset ∧
        0 < f OPT ∧ f (doubleGreedyDet f [0, 1, 2]) < (1 / 3 + ε) * f OPT := by
  refine ⟨0, by norm_num, ?_⟩
  rintro ⟨f, OPT, hf, hnn, hOPT, _, hlt⟩
  have hge := div_three_le_doubleGreedyDet hf (hnn ∅) (hnn _) hOPT
  linarith

end DoubleGreedy

end CslibFrontierTests.HypothesisTightness
