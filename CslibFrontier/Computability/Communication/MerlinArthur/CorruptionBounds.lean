/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Corruption
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.MerlinArthur.Defs
public import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Computability.Communication.Disjointness
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.Code.Hadamard
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Klauck's corruption method and `Ω(√n)` Merlin–Arthur lower bounds

This module proves Klauck's general corruption-method lower bound for Merlin–Arthur (`MA`)
communication protocols [Klauck][Klauck2003] and derives the `m · c = Ω(n)` tradeoffs and
`Ω(√n)` `MA` / `coMA` lower bounds for Set Disjointness and Inner Product modulo 2.

## Main results

* `Cslib.Communication.Corrupted.publicCoin_le`, `.ma_lower_bound`, `.ma_amplified_lower_bound`:
  averaging corruption over public-coin verifiers and Klauck's amplified `MA` lower bound.
* `Cslib.Communication.MAProtocol.disjointness_tradeoff`,
  `.le_mul_sq_ecomplexity_disjointness_add`: `m · c = Ω(n)` and `MA_{1/3}(DISJ_n) = Ω(√n)`.
* `Cslib.Communication.corrupted_uniform_dotProduct`, `.MAProtocol.dotProduct_tradeoff`,
  `.MAProtocol.le_mul_sq_ecomplexity_dotProduct_add`,
  `.MAProtocol.le_mul_sq_coEcomplexity_dotProduct_add`: Lindsey-lemma corruption and `Ω(√n)`
  `MA` and `coMA` lower bounds for `x ⬝ᵥ y`.

## References

* [H. Klauck, *Rectangle Size Bounds and Threshold Covers in Communication Complexity*][Klauck2003]
* [A. A. Razborov, *On the distributional complexity of disjointness*][Razborov1992]
-/

public section

namespace Cslib.Communication

open Finset Probability
open scoped ENNReal

/-! ### General `Corrupted` → `MA` lower bound -/

section CorruptionMA

variable {X Y : Type*}

/-- Averaging `Corrupted` over an arbitrary (possibly infinite-support) public-coin protocol `μ`
of depth at most `c`: for every subset `S ⊆ f⁻¹(true)`,
`α * ∑_{q ∈ S} ν(q) · Pr[p(q) = 1] ≤ ∑_{f(q) = 0} ν(q) · Pr[p(q) = 1] + 2 ^ c · δ`. -/
theorem Corrupted.publicCoin_le [Fintype X] [Fintype Y]
    {ν : PMF (X × Y)} {f : X → Y → Bool} {α δ : ℝ}
    (hcorr : Corrupted ν f true α δ) (hα : 0 ≤ α)
    {μ : PublicCoin X Y Bool} {c : ℕ} (hμ : μ.depth ≤ c)
    (S : Finset (X × Y)) (hS : ∀ q ∈ S, f q.fst q.snd = true) :
    α * (∑ q ∈ S, (ν q).toReal * (μ.toOuterMeasure {p | p.run q.fst q.snd = true}).toReal) ≤
      (∑ q : X × Y, if f q.fst q.snd = false then
        (ν q).toReal * (μ.toOuterMeasure {p | p.run q.fst q.snd = true}).toReal else 0) +
      (2 : ℝ) ^ c * δ := by
  classical
  have hδ : 0 ≤ δ := hcorr.nonneg
  have hdet {p : Protocol X Y Bool} (hp : p ∈ μ.support) :
      ENNReal.ofReal α * (∑ q ∈ S, if p.run q.1 q.2 = true then ν q else 0) ≤
        (∑ q : X × Y, if f q.1 q.2 = false ∧ p.run q.1 q.2 = true then ν q else 0) +
        ENNReal.ofReal ((2 : ℝ) ^ c * δ) := by
    let w : X → Y → ℝ := fun x y =>
      α * (if f x y = true then (ν (x, y)).toReal else 0) -
        if f x y = true then 0 else (ν (x, y)).toReal
    have hdepth : p.depth ≤ c := Nat.cast_le.mp ((PublicCoin.depth_le_iff.mp hμ) p hp)
    have hcnt : (#{i | p.leafOutput i = true} : ℝ) ≤ (2 : ℝ) ^ c := by
      exact_mod_cast (card_le_univ _).trans
        (by simpa using p.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right two_pos hdepth))
    have hsum := (p.sum_filter_run_le_mul true w (K := δ) fun i _ => by
      have := hcorr {x | x ∈ p.leafAlice i} {y | y ∈ p.leafBob i}
      simp only [w, sum_sub_distrib, ← mul_sum]
      linarith).trans (mul_le_mul_of_nonneg_right hcnt hδ)
    clear hcorr
    ennreal_to_real
    rw [← sub_le_iff_le_add']
    refine le_trans ?_ hsum
    rw [mul_sum, ← univ_inter S, ← sum_ite_mem, sum_filter, ← sum_sub_distrib]
    refine sum_le_sum fun q _ => ?_
    simp only [w]
    by_cases hq : q ∈ S
    · simp only [hq, hS q hq, ↓reduceIte, Bool.true_eq_false, false_and, sub_zero]
      split_ifs <;> linarith
    · cases hfq : f q.1 q.2 <;> by_cases hpr : p.run q.1 q.2 = true <;>
        simp [hq, hpr, mul_nonneg hα ENNReal.toReal_nonneg]
  have hmeas (q : X × Y) :
      (∑' p, μ p * if p.run q.1 q.2 = true then ν q else 0) =
        ν q * μ.toOuterMeasure {p | p.run q.1 q.2 = true} := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun p => by by_cases h : p.run q.1 q.2 = true <;> simp [h, mul_comm]
  have htsum := PMF.tsum_mul_mono_support μ fun p hp => hdet hp
  simp_rw [mul_left_comm (μ _) (ENNReal.ofReal α), ENNReal.tsum_mul_left, mul_add, tsum_add,
    ENNReal.tsum_mul_right, μ.tsum_coe, one_mul, mul_sum,
    Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), hmeas] at htsum
  have hrhs : (∑ q : X × Y,
        ∑' p, μ p * if f q.1 q.2 = false ∧ p.run q.1 q.2 = true then ν q else 0) =
      ∑ q : X × Y, if f q.1 q.2 = false then
        ν q * μ.toOuterMeasure {p | p.run q.1 q.2 = true} else 0 :=
    sum_congr rfl fun q _ => by
      by_cases hfq : f q.1 q.2 = false
      · simpa only [hfq, true_and, ↓reduceIte] using hmeas q
      · simp [hfq]
  rw [hrhs] at htsum
  clear hcorr
  ennreal_to_real at htsum
  exact htsum

/-- **Klauck's corruption lower bound for `MA` protocols** [Klauck][Klauck2003]: if `f`
is `(α, δ)`-corrupted on `true` under `ν` (`0 ≤ α`), then any `MAProtocol` solving `f` with error
`η`, proof length `m = M.proofBits`, and communication cost `≤ c` satisfies
`α * (1 - η) * ν(f⁻¹(true)) ≤ 2 ^ m * η * ν(f⁻¹(false)) + 2 ^ (m + c) * δ`. -/
theorem Corrupted.ma_lower_bound [Finite X] [Finite Y]
    {ν : PMF (X × Y)} {f : X → Y → Bool} {α δ η : ℝ}
    (hcorr : Corrupted ν f true α δ) (hα : 0 ≤ α)
    {M : MAProtocol X Y} {c : ℕ} (hsol : M.Solves η f) (hM : M.commCost ≤ c) :
    α * (1 - η) * (ν.toOuterMeasure {q | f q.1 q.2 = true}).toReal ≤
      (2 : ℝ) ^ M.proofBits * η * (ν.toOuterMeasure {q | f q.1 q.2 = false}).toReal +
      (2 : ℝ) ^ (M.proofBits + c) * δ := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have hchoose : ∀ q : X × Y, ∃ w : BitString M.proofBits,
      f q.1 q.2 = true → 1 - η ≤ M.acceptProb w q.1 q.2 := fun q =>
    if h : f q.1 q.2 = true then (hsol.1 q.1 q.2 h).imp fun _ hw _ => hw
    else ⟨fun _ => false, fun h' => (h h').elim⟩
  choose wit hwit using hchoose
  let S (w : BitString M.proofBits) : Finset (X × Y) :=
    (univ.filter fun q => f q.1 q.2 = true).filter fun q => wit q = w
  have hper_w (w : BitString M.proofBits) :
      α * (1 - η) * (∑ q ∈ S w, (ν q).toReal) ≤
        η * (ν.toOuterMeasure {q | f q.1 q.2 = false}).toReal + (2 : ℝ) ^ c * δ := by
    calc α * (1 - η) * ∑ q ∈ S w, (ν q).toReal
        = α * ∑ q ∈ S w, (ν q).toReal * (1 - η) := by rw [mul_assoc, ← sum_mul, mul_comm (1 - η)]
      _ ≤ α * ∑ q ∈ S w, (ν q).toReal * M.acceptProb w q.1 q.2 := by
          gcongr with q hq
          exact (mem_filter.mp hq).2 ▸ hwit q (mem_filter.mp (mem_filter.mp hq).1).2
      _ ≤ (∑ q : X × Y, if f q.1 q.2 = false then (ν q).toReal * M.acceptProb w q.1 q.2 else 0) +
            (2 : ℝ) ^ c * δ :=
          hcorr.publicCoin_le hα ((M.depth_verifier_le_commCost w).trans hM) (S w)
            fun q hq => (mem_filter.mp (mem_filter.mp hq).1).2
      _ ≤ η * (ν.toOuterMeasure {q | f q.1 q.2 = false}).toReal + (2 : ℝ) ^ c * δ := by
          rw [PMF.toOuterMeasure_apply_toReal, mul_sum]
          gcongr with q _
          by_cases hfq : f q.1 q.2 = false
          · simpa only [hfq, Set.mem_ofPred_eq, ↓reduceIte, mul_comm (ν q).toReal] using
              mul_le_mul_of_nonneg_right (hsol.2 q.1 q.2 hfq w) ENNReal.toReal_nonneg
          · simp [hfq]
  have hpart : ∑ w : BitString M.proofBits, ∑ q ∈ S w, (ν q).toReal =
      (ν.toOuterMeasure {q | f q.1 q.2 = true}).toReal := by
    rw [sum_fiberwise_of_maps_to fun _ _ => mem_univ _, PMF.toOuterMeasure_apply_toReal, sum_filter]
    exact sum_congr rfl fun q _ => by simp
  have hsum := sum_le_sum (s := (univ : Finset (BitString M.proofBits))) fun w _ => hper_w w
  rw [← mul_sum, hpart, sum_const, card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat] at hsum
  rw [pow_add]
  linarith

/-- **Amplified Klauck corruption lower bound**: combining `MAProtocol.Solves.amplify` with
`Corrupted.ma_lower_bound` yields a free repetition parameter `r : ℕ` trading proof length against
verifier communication. -/
theorem Corrupted.ma_amplified_lower_bound [Finite X] [Finite Y]
    {ν : PMF (X × Y)} {f : X → Y → Bool} {α δ ε : ℝ}
    (hcorr : Corrupted ν f true α δ) (hα : 0 ≤ α) (hε : ε ≤ 1 / 2)
    {M : MAProtocol X Y} {c : ℕ} (hsol : M.Solves ε f) (hM : M.commCost ≤ c) (r : ℕ) :
    let η := (4 * ε * (1 - ε)) ^ r
    α * (1 - η) * (ν.toOuterMeasure {q | f q.1 q.2 = true}).toReal ≤
      (2 : ℝ) ^ M.proofBits * η * (ν.toOuterMeasure {q | f q.1 q.2 = false}).toReal +
      (2 : ℝ) ^ (M.proofBits + 2 * r * c) * δ := by
  simpa only [MAProtocol.proofBits_amplify] using
    hcorr.ma_lower_bound hα (hsol.amplify hε r) (M.commCost_amplify_le hM r)

end CorruptionMA

/-! ### Klauck's `m · c = Ω(n)` and `Ω(√n)` lower bounds -/

section KlauckLowerBounds

/-- Arithmetic reduction for amplified `1 / 3`-error `MA` protocols: with `r = 6 * (m + k)`,
`(4 * (1 / 3) * (1 - 1 / 3)) ^ r = (8 / 9) ^ (6 * (m + k)) ≤ (1 / 2) ^ (m + k)`, so both the
amplified error and its `2 ^ m`-scaled union-bound product are at most `(1 / 2) ^ k`. -/
private theorem amplified_error_one_third_le (m k : ℕ) :
    (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (6 * (m + k)) ≤ (1 / 2 : ℝ) ^ k ∧
    (2 : ℝ) ^ m * (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (6 * (m + k)) ≤ (1 / 2 : ℝ) ^ k := by
  have h89 : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (6 * (m + k)) ≤ (1 / 2 : ℝ) ^ (m + k) := by
    rw [show (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) = 8 / 9 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (8 / 9 : ℝ) ^ 6 ≤ 1 / 2) _
  have h2 : (2 : ℝ) ^ m * (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (6 * (m + k)) ≤ (1 / 2 : ℝ) ^ k :=
    (mul_le_mul_of_nonneg_left h89 (by positivity)).trans_eq <| by
      rw [pow_add, ← mul_assoc, ← mul_pow]
      norm_num
  exact ⟨(le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))).trans h2, h2⟩

/-- Convert a multiplicative `m · c` tradeoff `n ≤ A * (m + 1) * (c + 1) + B` (`A ≠ 0`) into an
`Ω(√n)` lower bound on `MAProtocol.ecomplexity ε f`. -/
private theorem le_mul_sq_ecomplexity_add_of_tradeoff {X Y : Type*} {f : X → Y → Bool}
    {ε : ℝ} {n A B : ℕ} (hA : A ≠ 0)
    (htrade : ∀ (M : MAProtocol X Y) (c : ℕ), M.Solves ε f → M.commCost ≤ c →
      n ≤ A * (M.proofBits + 1) * (c + 1) + B) :
    (n : ℕ∞) ≤ (A : ℕ∞) * (MAProtocol.ecomplexity ε f + 1) ^ 2 + (B : ℕ∞) := by
  cases h : MAProtocol.ecomplexity ε f using ENat.recTopCoe with
  | top => simp [Nat.cast_ne_zero.mpr hA]
  | coe t =>
    obtain ⟨M, hsol, hcost⟩ := ENat.iInf_subtype_le_natCast_iff.mp h.le
    have hm : M.proofBits ≤ t := Nat.cast_le.mp (le_self_add.trans hcost)
    have htr := htrade M t hsol (le_add_self.trans hcost)
    have hsq : A * (M.proofBits + 1) * (t + 1) ≤ A * (t + 1) ^ 2 := by
      rw [mul_assoc, sq]
      exact Nat.mul_le_mul_left A (Nat.mul_le_mul_right _ (by omega))
    exact_mod_cast (by omega : n ≤ A * (t + 1) ^ 2 + B)

/-- **Klauck's `MA` tradeoff for Set Disjointness** [Klauck][Klauck2003]: every
`MAProtocol` solving `disjointness` on `n`-bit strings with error `1 / 3`, proof length
`m = M.proofBits`, and verifier communication cost `≤ c` satisfies
`n ≤ 40320 * (m + 1) * (c + 1) + 2400`. -/
theorem MAProtocol.disjointness_tradeoff {n c : ℕ}
    (M : MAProtocol (BitString n) (BitString n))
    (hsol : M.Solves (1 / 3) (disjointness : BitString n → BitString n → Bool))
    (hM : M.commCost ≤ c) :
    n ≤ 40320 * (M.proofBits + 1) * (c + 1) + 2400 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  set m₀ := (n - 1) / 2
  have hmn : 2 * m₀ + 1 ≤ n := by omega
  set U := Fin (2 * m₀ + 1)
  have hU : Fintype.card U = 2 * m₀ + 1 := Fintype.card_fin _
  set k := (m₀ + 1) / 48
  let emb (s : Finset U) : BitString n := fun i => decide (i ∈ s.map (Fin.castLEEmb hmn))
  have hsol' : (M.comap emb emb).Solves (1 / 3) (fun x y : Finset U => decide (Disjoint x y)) := by
    simpa only [show (fun x y : Finset U => disjointness (emb x) (emb y)) = _ from
      funext₂ fun x y => disjointness_indicator (Fin.castLEEmb hmn) x y] using hsol.comap emb emb
  set r := 6 * (M.proofBits + 7)
  set B := M.proofBits + 2 * r * c
  have hbound :=
    (Disjointness.corrupted_hardDist hU (Nat.mul_div_le (m₀ + 1) 48)).ma_amplified_lower_bound
      (by norm_num) (by norm_num) hsol' ((M.commCost_comap_le emb emb).trans hM) r
  have hν_true := Disjointness.hardDist_toOuterMeasure_disjoint hU
  have hν_false : ((Disjointness.hardDist m₀ hU).toOuterMeasure
      {q | decide (Disjoint q.1 q.2) = false}).toReal = 1 / 2 := by
    rw [show {q : Finset U × Finset U | decide (Disjoint q.1 q.2) = false} =
        {q | decide (Disjoint q.1 q.2) = true}ᶜ by ext q; simp]
    linarith [PMF.toOuterMeasure_toReal_add_compl (Disjointness.hardDist m₀ hU)
      {q | decide (Disjoint q.1 q.2) = true}]
  dsimp only [proofBits_comap] at hbound
  rw [hν_true, hν_false] at hbound
  obtain ⟨hη_le, h2m_η⟩ := amplified_error_one_third_le M.proofBits 7
  have h109 : (109 : ℝ) / 2304 ≤ (2 : ℝ) ^ B * (27 / 32 : ℝ) ^ k := by
    norm_num at hη_le h2m_η
    linarith
  have hnat : 109 * 32 ^ k ≤ 2304 * 2 ^ B * 27 ^ k := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)] at h109
    exact_mod_cast (by linarith : (109 : ℝ) * 32 ^ k ≤ 2304 * 2 ^ B * 27 ^ k)
  have hk_le : k ≤ 5 * B + 24 :=
    (Disjointness.le_of_mul_pow_le (a := 109) (b := 2304) (d := 5) (by decide) hnat).trans
      (by omega)
  have hB : B = M.proofBits + 2 * r * c := rfl
  have hr : r = 6 * (M.proofBits + 7) := rfl
  have hn_le : n ≤ 96 * k + 94 := by omega
  nlinarith

/-- **Klauck's `MA_{1/3}(DISJ_n) = Ω(√n)` lower bound** [Klauck][Klauck2003]. -/
theorem MAProtocol.le_mul_sq_ecomplexity_disjointness_add (n : ℕ) :
    (n : ℕ∞) ≤
      40320 * (MAProtocol.ecomplexity (1 / 3)
        (disjointness : BitString n → BitString n → Bool) + 1) ^ 2 + 2400 :=
  le_mul_sq_ecomplexity_add_of_tradeoff (by norm_num) fun M _ hsol hc =>
    M.disjointness_tradeoff hsol hc

/-- **Uniform corruption of Inner Product mod 2** via Lindsey's lemma
(`BitString.sq_sum_signVal_dotProduct_le`): under the uniform distribution on
`BitString n × BitString n`, `x ⬝ᵥ y` is `(1, (1 / 2) ^ (n / 2))`-corrupted on both `true` and
`false`. -/
theorem corrupted_uniform_dotProduct (n : ℕ) (z : Bool) :
    Corrupted (PMF.uniformOfFintype (BitString n × BitString n))
      (fun x y : BitString n => x ⬝ᵥ y) z 1 ((1 / 2 : ℝ) ^ (n / 2)) := by
  intro A B
  have hmass (x y : BitString n) :
      ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal =
        ((2 : ℝ) ^ (2 * n))⁻¹ := by
    simp [PMF.uniformOfFintype_apply, ← pow_add, two_mul]
  have hdiff :
      (∑ x ∈ A, ∑ y ∈ B, if x ⬝ᵥ y = z then
        ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal else 0) -
      (∑ x ∈ A, ∑ y ∈ B, if x ⬝ᵥ y = z then 0 else
        ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal) =
      BitString.signVal z * (∑ x ∈ A, ∑ y ∈ B, BitString.signVal (x ⬝ᵥ y)) / (2 : ℝ) ^ (2 * n) := by
    simp only [← sum_sub_distrib, div_eq_mul_inv, mul_sum, sum_mul, hmass]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      cases z <;> cases x ⬝ᵥ y <;> simp [BitString.signVal]
  have hsq : (∑ x ∈ A, ∑ y ∈ B, BitString.signVal (x ⬝ᵥ y)) ^ 2 ≤ (2 : ℝ) ^ (3 * n) :=
    calc _ ≤ (#A : ℝ) * #B * 2 ^ Fintype.card (Fin n) := BitString.sq_sum_signVal_dotProduct_le A B
      _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
          rw [Fintype.card_fin]
          gcongr <;> exact_mod_cast (card_le_univ _).trans_eq (by simp)
      _ = (2 : ℝ) ^ (3 * n) := by rw [← pow_add, ← pow_add, show n + n + n = 3 * n by omega]
  rw [one_mul, ← sub_le_iff_le_add', hdiff]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, mul_pow,
    show BitString.signVal z ^ 2 = 1 by cases z <;> norm_num [BitString.signVal],
    one_mul, div_pow, one_pow, ← pow_mul, div_pow, one_pow, ← pow_mul,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans <| by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Shared `MA` tradeoff for `x ⬝ᵥ y` and `!(x ⬝ᵥ y)` (`z = true` or `z = false`). -/
private theorem dotProduct_tradeoff_aux {n c : ℕ} (z : Bool)
    (M : MAProtocol (BitString n) (BitString n))
    (hsol : M.Solves (1 / 3) (fun x y => decide (x ⬝ᵥ y = z)))
    (hM : M.commCost ≤ c) :
    n ≤ 72 * (M.proofBits + 1) * (c + 1) + 9 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  set ν := PMF.uniformOfFintype (BitString n × BitString n)
  have hcorr : Corrupted ν (fun x y => decide (x ⬝ᵥ y = z)) true 1 ((1 / 2 : ℝ) ^ (n / 2)) := by
    intro A B
    simp only [decide_eq_true_eq]
    exact corrupted_uniform_dotProduct n z A B
  set r := 6 * (M.proofBits + 3)
  have hbound := hcorr.ma_amplified_lower_bound (by norm_num) (by norm_num) hsol hM r
  have hν_true : (1 / 4 : ℝ) ≤ (ν.toOuterMeasure {q | decide (q.1 ⬝ᵥ q.2 = z) = true}).toReal := by
    simp only [decide_eq_true_eq, ν, PMF.toOuterMeasure_uniformOfFintype_toReal]
    rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul, Fintype.card_prod, BitString.card]
    have htrue := BitString.two_mul_card_dotProduct_eq_true_add_two_pow (ι := Fin n)
    have hall := card_filter_add_card_filter_not (s := (univ : Finset (BitString n × BitString n)))
      fun q => q.1 ⬝ᵥ q.2 = true
    simp only [card_univ, Fintype.card_prod, BitString.card, Fintype.card_fin,
      Bool.not_eq_true] at htrue hall
    have h2n : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
    exact_mod_cast (by cases z <;> nlinarith :
      2 ^ n * 2 ^ n ≤ #{q : BitString n × BitString n | q.1 ⬝ᵥ q.2 = z} * 4)
  have hν_false : (ν.toOuterMeasure {q | decide (q.1 ⬝ᵥ q.2 = z) = false}).toReal ≤ 1 :=
    ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)
  obtain ⟨hη_le, h2m_η⟩ := amplified_error_one_third_le M.proofBits 3
  set B := M.proofBits + 2 * r * c
  have h16 : (1 / 16 : ℝ) ≤ (2 : ℝ) ^ B * (1 / 2 : ℝ) ^ (n / 2) := by
    rw [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num] at hη_le h2m_η
    dsimp only [B, r] at hbound ⊢
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ M.proofBits *
        (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (6 * (M.proofBits + 3)) := by positivity
    nlinarith
  have hpow : (2 : ℕ) ^ (n / 2) ≤ 2 ^ (B + 4) := by
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)] at h16
    exact_mod_cast (by rw [pow_add]; linarith : (2 : ℝ) ^ (n / 2) ≤ (2 : ℝ) ^ (B + 4))
  have hdiv : n / 2 ≤ B + 4 := (Nat.pow_le_pow_iff_right one_lt_two).mp hpow
  have hB : B = M.proofBits + 2 * r * c := rfl
  have hr : r = 6 * (M.proofBits + 3) := rfl
  have h2div : n ≤ 2 * (n / 2) + 1 := by omega
  nlinarith

/-- **Klauck's `MA` tradeoff for Inner Product mod 2**: every `MAProtocol` solving `x ⬝ᵥ y` on
`n`-bit strings with error `1 / 3`, proof length `m`, and communication cost `≤ c` satisfies
`n ≤ 72 * (m + 1) * (c + 1) + 9`. -/
theorem MAProtocol.dotProduct_tradeoff {n c : ℕ}
    (M : MAProtocol (BitString n) (BitString n))
    (hsol : M.Solves (1 / 3) (fun x y : BitString n => x ⬝ᵥ y))
    (hM : M.commCost ≤ c) :
    n ≤ 72 * (M.proofBits + 1) * (c + 1) + 9 :=
  dotProduct_tradeoff_aux true M (by simpa only [Bool.decide_eq_true] using hsol) hM

/-- **`MA_{1/3}(IP_n) = Ω(√n)` lower bound**. -/
theorem MAProtocol.le_mul_sq_ecomplexity_dotProduct_add (n : ℕ) :
    (n : ℕ∞) ≤
      72 * (MAProtocol.ecomplexity (1 / 3) (fun x y : BitString n => x ⬝ᵥ y) + 1) ^ 2 + 9 :=
  le_mul_sq_ecomplexity_add_of_tradeoff (by norm_num) fun M _ hsol hc =>
    M.dotProduct_tradeoff hsol hc

/-- **`coMA_{1/3}(IP_n) = Ω(√n)` lower bound**. -/
theorem MAProtocol.le_mul_sq_coEcomplexity_dotProduct_add (n : ℕ) :
    (n : ℕ∞) ≤
      72 * (MAProtocol.coEcomplexity (1 / 3) (fun x y : BitString n => x ⬝ᵥ y) + 1) ^ 2 + 9 :=
  le_mul_sq_ecomplexity_add_of_tradeoff (by norm_num) fun M _ hsol hc =>
    dotProduct_tradeoff_aux false M (by simpa only [Bool.decide_eq_false] using hsol) hc

end KlauckLowerBounds

end Cslib.Communication
