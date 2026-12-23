/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.QueryTree
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.BitString.Rademacher
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-!
# Information-Theoretic PRG Security of Random Functions against Adaptive Query Trees

Given a uniformly random function `G : S → Y` between nonempty finite types `S` and `Y`, a
`q`-query adaptive distinguisher family `T : Y → Cslib.QueryTree S Y Bool q` receives a challenge
`y : Y` (either `G s` for uniform `s : S` or uniform `y : Y`) and makes at most `q` adaptive
queries to `G` before outputting a Boolean decision. Its signed distinguishing advantage is
`prgAdv T G = realAcceptProb T G - idealAcceptProb T G`.

Using uniform expectations (`𝔼`), one-point coordinate resampling (`Fintype.expect_expect_update`),
and oracle agreement on queried coordinates (`Cslib.QueryTree.eval_eq_of_forall_mem_queries`),
this module proves:

* **Signed expected advantage:** `|𝔼 G, prgAdv T G| ≤ q / |S|` (`abs_expect_prgAdv_le`).
* **Second-moment security:** `𝔼 G, prgAdv T G ^ 2 ≤ (8 * q + 1) / |S|` (`expect_prgAdv_sq_le`),
  lifting by convexity (`Even.convexOn_pow` and `ConvexOn.map_sum_le`) to finite randomized
  mixtures `mixPrgAdv w T` (`expect_mixPrgAdv_sq_le`).
* **High-probability Markov security:** for `0 < ε`, the fraction of oracles `G : S → Y` with
  `ε ≤ |mixPrgAdv w T G|` is at most `(8 * q + 1) / (ε ^ 2 * |S|)` (`prob_abs_mixPrgAdv_ge_le`),
  specializing at `ρ := Unit` to deterministic trees (`prob_abs_prgAdv_ge_le`).
* **`0`-query Rademacher lower bound:** for the `0`-query distinguisher returning the challenge
  bit (`zeroQueryDistinguisher N`), `Cslib.BitString.expect_sq_sum_mul_signVal` and
  `Cslib.BitString.sqrt_sum_sq_div_three_le_expect_abs_sum_mul_signVal` give exact second moment
  `1 / (4 * N)` (`zeroQuery_expect_prgAdv_sq`) and expected absolute advantage
  `1 / (2 * √(3 * N)) ≤ 𝔼 G, |prgAdv (zeroQueryDistinguisher N) G|`
  (`zeroQuery_expect_abs_prgAdv_ge`). For `N = 2 ^ n` with `8 ≤ n`, this strictly exceeds
  `2 ^ (-(3 * n / 4))` on both `Bool` (`zeroQuery_expect_abs_prgAdv_gt_two_pow`) and
  `Fin (n + r) → Bool` (`zeroQueryFirstBit_expect_abs_prgAdv_gt_two_pow`).

This is a reusable information-theoretic building block for random-function PRG security against
adaptive query trees, motivated as background infrastructure for black-box PRG/PRF arguments such
as [AlonDinurVenkitasubramaniam2026].

## Main definitions

* `Cslib.Crypto.RandomFunctionPRG.realAcceptProb`,
  `Cslib.Crypto.RandomFunctionPRG.idealAcceptProb`,
  `Cslib.Crypto.RandomFunctionPRG.prgAdv`,
  `Cslib.Crypto.RandomFunctionPRG.mixPrgAdv`: real/ideal acceptance probabilities and deterministic
  or randomized-mixture PRG distinguishing advantage for `Cslib.QueryTree S Y Bool q`.
* `Cslib.Crypto.RandomFunctionPRG.zeroQueryDistinguisher`,
  `Cslib.Crypto.RandomFunctionPRG.zeroQueryFirstBitDistinguisher`: `0`-query single-bit and
  first-bit distinguishers on `Bool` and `Fin m → Bool`.

## Main results

* `Cslib.Crypto.RandomFunctionPRG.abs_expect_prgAdv_le`: `|𝔼 G, prgAdv T G| ≤ q / |S|`.
* `Cslib.Crypto.RandomFunctionPRG.expect_prgAdv_sq_le`,
  `Cslib.Crypto.RandomFunctionPRG.expect_mixPrgAdv_sq_le`:
  second-moment security `≤ (8 * q + 1) / |S|`.
* `Cslib.Crypto.RandomFunctionPRG.prob_abs_mixPrgAdv_ge_le`,
  `Cslib.Crypto.RandomFunctionPRG.prob_abs_prgAdv_ge_le`: high-probability Markov bounds.
* `Cslib.Crypto.RandomFunctionPRG.zeroQuery_expect_prgAdv_sq`,
  `Cslib.Crypto.RandomFunctionPRG.zeroQuery_expect_abs_prgAdv_ge`,
  `Cslib.Crypto.RandomFunctionPRG.zeroQuery_expect_abs_prgAdv_gt_two_pow`,
  `Cslib.Crypto.RandomFunctionPRG.zeroQueryFirstBit_expect_abs_eq`,
  `Cslib.Crypto.RandomFunctionPRG.zeroQueryFirstBit_expect_abs_prgAdv_gt_two_pow`: `0`-query
  Rademacher second moment, `L¹` lower bound, and `n ≥ 8` exponential lower bounds.

## References

* [B. Alon, I. Dinur, M. Venkitasubramaniam, *Lower Bounds on Black-Box Constructions of
  Pseudorandom Functions*][AlonDinurVenkitasubramaniam2026]
-/

public section

namespace Cslib.Crypto.RandomFunctionPRG

open Finset Cslib Cslib.BitString
open scoped BigOperators

section Helpers

/-- Move an outer uniform expectation past two inner expectations. -/
private theorem expect_comm3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    𝔼 a, 𝔼 b, 𝔼 c, f a b c = 𝔼 b, 𝔼 c, 𝔼 a, f a b c := by
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm _ _ _

/-- Move an outer uniform expectation past three inner expectations. -/
private theorem expect_comm4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, f a b c d = 𝔼 b, 𝔼 c, 𝔼 d, 𝔼 a, f a b c d := by
  rw [expect_comm3]
  exact Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ =>
    Finset.expect_comm _ _ _

/-- Resampling a single coordinate `s` replaces `(G s, G)` with `(y, Function.update G s y)`. -/
private theorem expect_update_self {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y]
    [Nonempty Y] (s : S) (φ : Y → (S → Y) → ℝ) :
    𝔼 G : S → Y, φ (G s) G = 𝔼 G : S → Y, 𝔼 y : Y, φ y (Function.update G s y) := by
  rw [← Fintype.expect_expect_update (fun G => φ (G s) G) s]
  simp only [Function.update_self]

/-- Pull absolute value inside three nested uniform expectations. -/
private theorem abs_expect3_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    |𝔼 a, 𝔼 b, 𝔼 c, f a b c| ≤ 𝔼 a, 𝔼 b, 𝔼 c, |f a b c| :=
  (Finset.abs_expect_le _ _).trans <| Finset.expect_le_expect fun _ _ =>
    (Finset.abs_expect_le _ _).trans <| Finset.expect_le_expect fun _ _ =>
      Finset.abs_expect_le _ _

/-- Uniform average of membership in a finset `Q` of size at most `m` is at most `m / |S|`. -/
private theorem expect_mem_le_div_card {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Finset S} {m : ℕ} (hm : Q.card ≤ m) :
    𝔼 s : S, (if s ∈ Q then (1 : ℝ) else 0) ≤ (m : ℝ) / (Fintype.card S : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, sum_boole, filter_mem_eq_inter, univ_inter]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 hm) (Nat.cast_nonneg _)

/-- Any difference of products of two `0`/`1` bit values has absolute value at most `1`. -/
private theorem abs_bitVal_mul_sub_le_one (a₁ a₂ b₁ b₂ : Bool) :
    |bitVal ℝ a₁ * bitVal ℝ a₂ - bitVal ℝ b₁ * bitVal ℝ b₂| ≤ 1 := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> norm_num

/-- **Resampling discrepancy lemma:** if `G'` agrees with `G` on `t₁.queries G ∪ t₂.queries G`
whenever `¬ p`, then the product `bitVal (t₁.eval ·) * bitVal (t₂.eval ·)` changes by at most
`if p then 1 else 0`. -/
private theorem abs_eval_mul_sub_le_ite {S Y : Type*} [DecidableEq S] {q₁ q₂ : ℕ}
    (t₁ : QueryTree S Y Bool q₁) (t₂ : QueryTree S Y Bool q₂) {G G' : S → Y} {p : Prop}
    [Decidable p] (h : ¬ p → ∀ u ∈ t₁.queries G ∪ t₂.queries G, G' u = G u) :
    |bitVal ℝ (t₁.eval G') * bitVal ℝ (t₂.eval G') -
      bitVal ℝ (t₁.eval G) * bitVal ℝ (t₂.eval G)| ≤ if p then 1 else 0 := by
  split_ifs with hp
  · exact abs_bitVal_mul_sub_le_one _ _ _ _
  · rw [t₁.eval_eq_of_forall_mem_queries fun u hu => h hp u (mem_union_left _ hu),
        t₂.eval_eq_of_forall_mem_queries fun u hu => h hp u (mem_union_right _ hu),
        sub_self, abs_zero]

end Helpers

section SecurityBounds

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype Y] [Nonempty Y] {q : ℕ}

/-- Real acceptance probability `𝔼 s : S, bitVal ℝ ((T (G s)).eval G)` of a `q`-query adaptive
distinguisher family `T` on oracle `G : S → Y`. -/
@[expose] noncomputable def realAcceptProb (T : Y → QueryTree S Y Bool q) (G : S → Y) : ℝ :=
  𝔼 s : S, bitVal ℝ ((T (G s)).eval G)

/-- Ideal acceptance probability `𝔼 y : Y, bitVal ℝ ((T y).eval G)` of a `q`-query adaptive
distinguisher family `T` on oracle `G : S → Y`. -/
@[expose] noncomputable def idealAcceptProb (T : Y → QueryTree S Y Bool q) (G : S → Y) : ℝ :=
  𝔼 y : Y, bitVal ℝ ((T y).eval G)

/-- Signed PRG distinguishing advantage `realAcceptProb T G - idealAcceptProb T G`. -/
@[expose] noncomputable def prgAdv (T : Y → QueryTree S Y Bool q) (G : S → Y) : ℝ :=
  realAcceptProb T G - idealAcceptProb T G

/-- Weighted mixture PRG distinguishing advantage `∑ r, w r * prgAdv (T r) G` of a finite
randomized family of `q`-query adaptive distinguishers. -/
@[expose] noncomputable def mixPrgAdv {ρ : Type*} [Fintype ρ] (w : ρ → ℝ)
    (T : ρ → Y → QueryTree S Y Bool q) (G : S → Y) : ℝ :=
  ∑ r : ρ, w r * prgAdv (T r) G

/-- **Weighted expected PRG advantage:** multiplying `prgAdv T G` by the acceptance rate of any
`r`-query family `U : Z → QueryTree S Y Bool r` yields expected bias at most `(q + r) / |S|`. -/
private theorem abs_expect_prgAdv_mul_le {Z : Type*} [Fintype Z] [Nonempty Z] {r : ℕ}
    (T : Y → QueryTree S Y Bool q) (U : Z → QueryTree S Y Bool r) :
    |𝔼 G : S → Y, prgAdv T G * 𝔼 z : Z, bitVal ℝ ((U z).eval G)| ≤
      ((q : ℝ) + r) / (Fintype.card S : ℝ) := by
  let ψ : Y → Z → (S → Y) → ℝ := fun y z G => bitVal ℝ ((T y).eval G) * bitVal ℝ ((U z).eval G)
  have hrm : 𝔼 G : S → Y, realAcceptProb T G * 𝔼 z : Z, bitVal ℝ ((U z).eval G) =
      𝔼 G, 𝔼 y, 𝔼 z, 𝔼 s, ψ y z (Function.update G s y) := by
    simp_rw [realAcceptProb, Fintype.expect_mul_expect]
    rw [Finset.expect_comm, Finset.expect_congr rfl fun s _ =>
      expect_update_self s (fun y G => 𝔼 z, ψ y z G)]
    exact expect_comm4 _
  have him : 𝔼 G : S → Y, idealAcceptProb T G * 𝔼 z : Z, bitVal ℝ ((U z).eval G) =
      𝔼 G, 𝔼 y, 𝔼 z, 𝔼 _s : S, ψ y z G := by
    simp only [idealAcceptProb, Fintype.expect_mul_expect]
    exact Finset.expect_congr rfl fun G _ => Finset.expect_congr rfl fun y _ =>
      Finset.expect_congr rfl fun z _ => (Fintype.expect_const (ψ y z G)).symm
  rw [show (𝔼 G : S → Y, prgAdv T G * 𝔼 z : Z, bitVal ℝ ((U z).eval G)) =
      (𝔼 G, realAcceptProb T G * 𝔼 z, bitVal ℝ ((U z).eval G)) -
        𝔼 G, idealAcceptProb T G * 𝔼 z, bitVal ℝ ((U z).eval G) by
      simp only [prgAdv, sub_mul, Finset.expect_sub_distrib],
    hrm, him]
  simp only [← Finset.expect_sub_distrib]
  refine (abs_expect3_le _).trans <| Finset.expect_le univ_nonempty fun G _ =>
    Finset.expect_le univ_nonempty fun y _ => Finset.expect_le univ_nonempty fun z _ =>
      ((Finset.abs_expect_le _ _).trans <| Finset.expect_le_expect fun s _ =>
        abs_eval_mul_sub_le_ite (T y) (U z) (G' := Function.update G s y)
          (p := s ∈ (T y).queries G ∪ (U z).queries G) fun hs u hu =>
            Function.update_of_ne (ne_of_mem_of_not_mem hu hs) _ _).trans ?_
  simpa only [Nat.cast_add] using expect_mem_le_div_card <| (card_union_le _ _).trans
    (Nat.add_le_add ((T y).card_queries_le G) ((U z).card_queries_le G))

/-- **Signed expected PRG advantage:** for any `q`-query adaptive distinguisher family
`T : Y → QueryTree S Y Bool q`, `|𝔼 G, prgAdv T G| ≤ q / |S|`. -/
theorem abs_expect_prgAdv_le (T : Y → QueryTree S Y Bool q) :
    |𝔼 G : S → Y, prgAdv T G| ≤ (q : ℝ) / (Fintype.card S : ℝ) := by
  simpa only [Fintype.expect_unique, QueryTree.eval_ret, bitVal_true, mul_one,
    Nat.cast_zero, add_zero] using
    abs_expect_prgAdv_mul_le T (fun _ : Unit => (QueryTree.ret true : QueryTree S Y Bool 0))

/-- **Second-moment random-function PRG security:** for any `q`-query adaptive distinguisher family
`T : Y → QueryTree S Y Bool q`, `𝔼 G, prgAdv T G ^ 2 ≤ (8 * q + 1) / |S|`. -/
theorem expect_prgAdv_sq_le (T : Y → QueryTree S Y Bool q) :
    𝔼 G : S → Y, prgAdv T G ^ 2 ≤ (8 * (q : ℝ) + 1) / (Fintype.card S : ℝ) := by
  let ψ : Y → Y → (S → Y) → ℝ := fun y₁ y₂ G => bitVal ℝ ((T y₁).eval G) * bitVal ℝ ((T y₂).eval G)
  let Q : (S → Y) → Y → Y → Finset S := fun G y₁ y₂ => (T y₁).queries G ∪ (T y₂).queries G
  have hq_bd : 𝔼 G, 𝔼 y₁, 𝔼 y₂, 𝔼 s, (if s ∈ Q G y₁ y₂ then (1 : ℝ) else 0) ≤
      (2 * (q : ℝ)) / (Fintype.card S : ℝ) :=
    Finset.expect_le univ_nonempty fun G _ => Finset.expect_le univ_nonempty fun y₁ _ =>
      Finset.expect_le univ_nonempty fun y₂ _ => by
        simpa only [Nat.cast_add, two_mul] using expect_mem_le_div_card <| (card_union_le _ _).trans
          (Nat.add_le_add ((T y₁).card_queries_le G) ((T y₂).card_queries_le G))
  have hideal_sq : 𝔼 G : S → Y, idealAcceptProb T G ^ 2 = 𝔼 G, 𝔼 y₁, 𝔼 y₂, ψ y₁ y₂ G :=
    Finset.expect_congr rfl fun G _ => by rw [sq, idealAcceptProb, Fintype.expect_mul_expect]
  have hreal_sq : |𝔼 G : S → Y, realAcceptProb T G ^ 2 -
      𝔼 G : S → Y, idealAcceptProb T G ^ 2| ≤ (4 * (q : ℝ) + 1) / (Fintype.card S : ℝ) := by
    have hpt (s₁ s₂ : S) : |𝔼 G : S → Y, ψ (G s₁) (G s₂) G - 𝔼 G : S → Y, idealAcceptProb T G ^ 2| ≤
        (if s₁ = s₂ then (1 : ℝ) else 0) + 𝔼 G, 𝔼 y₁, 𝔼 y₂,
          ((if s₁ ∈ Q G y₁ y₂ then (1 : ℝ) else 0) + if s₂ ∈ Q G y₁ y₂ then (1 : ℝ) else 0) := by
      by_cases heq : s₁ = s₂
      · subst heq
        rw [hideal_sq, show (𝔼 G : S → Y, ψ (G s₁) (G s₁) G) =
            𝔼 G, 𝔼 _y₁ : Y, 𝔼 _y₂ : Y, ψ (G s₁) (G s₁) G by simp only [Fintype.expect_const]]
        simp only [← Finset.expect_sub_distrib, ite_true]
        refine ((abs_expect3_le _).trans <| Finset.expect_le univ_nonempty fun G _ =>
          Finset.expect_le univ_nonempty fun y₁ _ => Finset.expect_le univ_nonempty fun y₂ _ =>
            abs_bitVal_mul_sub_le_one _ _ _ _).trans (le_add_of_nonneg_right <| by positivity)
      · rw [expect_update_self s₂ (fun y₂ G => ψ (G s₁) y₂ G)]
        simp only [heq, ite_false, zero_add, Function.update_of_ne heq]
        rw [Finset.expect_comm, Finset.expect_congr rfl fun y₂ _ =>
            expect_update_self s₁ (fun y₁ G => ψ y₁ y₂ (Function.update G s₂ y₂)),
          expect_comm3, hideal_sq]
        simp only [← Finset.expect_sub_distrib]
        refine (abs_expect3_le _).trans <| Finset.expect_le_expect fun G _ =>
          Finset.expect_le_expect fun y₁ _ => Finset.expect_le_expect fun y₂ _ =>
            (abs_eval_mul_sub_le_ite (T y₁) (T y₂)
              (G' := Function.update (Function.update G s₁ y₁) s₂ y₂)
              (p := s₁ ∈ Q G y₁ y₂ ∨ s₂ ∈ Q G y₁ y₂) fun hnot u hu => by
                rw [Function.update_of_ne (ne_of_mem_of_not_mem hu fun h => hnot (Or.inr h)),
                  Function.update_of_ne (ne_of_mem_of_not_mem hu fun h => hnot (Or.inl h))])
              |>.trans (by split_ifs <;> simp_all)
    rw [show (𝔼 G : S → Y, realAcceptProb T G ^ 2) - 𝔼 G, idealAcceptProb T G ^ 2 =
        𝔼 s₁, 𝔼 s₂, (𝔼 G, ψ (G s₁) (G s₂) G - 𝔼 G, idealAcceptProb T G ^ 2) by
      simp only [Finset.expect_sub_distrib, Fintype.expect_const, sq, realAcceptProb,
        Fintype.expect_mul_expect]
      rw [expect_comm3]]
    refine ((Finset.abs_expect_le _ _).trans <| Finset.expect_le_expect fun s₁ _ =>
      (Finset.abs_expect_le _ _).trans <| Finset.expect_le_expect fun s₂ _ => hpt s₁ s₂).trans ?_
    simp_rw [Finset.expect_add_distrib, Fintype.expect_ite_eq, Fintype.expect_const,
      NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, mul_one]
    rw [expect_comm4 (α := S)]
    refine (add_le_add_right (add_le_add hq_bd hq_bd) _).trans_eq ?_
    ring
  rw [show (𝔼 G : S → Y, prgAdv T G ^ 2) =
      (𝔼 G, realAcceptProb T G ^ 2 - 𝔼 G, idealAcceptProb T G ^ 2) -
        2 * (𝔼 G, prgAdv T G * idealAcceptProb T G) by
    rw [← Finset.expect_sub_distrib, Finset.mul_expect, ← Finset.expect_sub_distrib]
    exact Finset.expect_congr rfl fun G _ => by
      simp only [prgAdv]
      ring]
  refine (sub_le_sub (abs_le.1 hreal_sq).2 (mul_le_mul_of_nonneg_left
    (abs_le.1 (abs_expect_prgAdv_mul_le T T)).1 zero_le_two)).trans_eq ?_
  ring

/-- **Second-moment security for finite randomized mixtures:** for any finite distribution `w`
(`w ≥ 0`, `∑ w = 1`) over `q`-query adaptive distinguishers `T : ρ → Y → QueryTree S Y Bool q`,
`𝔼 G, mixPrgAdv w T G ^ 2 ≤ (8 * q + 1) / |S|`. -/
theorem expect_mixPrgAdv_sq_le {ρ : Type*} [Fintype ρ] {w : ρ → ℝ}
    (hw_nonneg : ∀ r, 0 ≤ w r) (hw_sum : ∑ r, w r = 1)
    (T : ρ → Y → QueryTree S Y Bool q) :
    𝔼 G : S → Y, mixPrgAdv w T G ^ 2 ≤ (8 * (q : ℝ) + 1) / (Fintype.card S : ℝ) := by
  calc 𝔼 G : S → Y, mixPrgAdv w T G ^ 2
      ≤ 𝔼 G : S → Y, ∑ r : ρ, w r * prgAdv (T r) G ^ 2 :=
        Finset.expect_le_expect fun G _ =>
          (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le (fun r _ => hw_nonneg r) hw_sum
            (fun _ _ => Set.mem_univ _)
    _ = ∑ r : ρ, w r * 𝔼 G : S → Y, prgAdv (T r) G ^ 2 := by
        simp only [Finset.expect_sum_comm, Finset.mul_expect]
    _ ≤ ∑ r : ρ, w r * ((8 * (q : ℝ) + 1) / (Fintype.card S : ℝ)) :=
        sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (expect_prgAdv_sq_le (T r)) (hw_nonneg r)
    _ = (8 * (q : ℝ) + 1) / (Fintype.card S : ℝ) := by rw [← sum_mul, hw_sum, one_mul]

/-- **High-probability PRG security for finite randomized mixtures:** for `0 < ε`, the uniform
density of oracles `G : S → Y` with `ε ≤ |mixPrgAdv w T G|` is at most
`(8 * q + 1) / (ε ^ 2 * |S|)`. -/
theorem prob_abs_mixPrgAdv_ge_le {ρ : Type*} [Fintype ρ] {w : ρ → ℝ}
    (hw_nonneg : ∀ r, 0 ≤ w r) (hw_sum : ∑ r, w r = 1)
    (T : ρ → Y → QueryTree S Y Bool q) {ε : ℝ} (hε : 0 < ε) :
    (Finset.dens (univ.filter fun G : S → Y => ε ≤ |mixPrgAdv w T G|) : ℝ) ≤
      (8 * (q : ℝ) + 1) / (ε ^ 2 * (Fintype.card S : ℝ)) := by
  have hfilt : (univ.filter fun G : S → Y => ε ≤ |mixPrgAdv w T G|) =
      (univ.filter fun G : S → Y => ε ^ 2 ≤ mixPrgAdv w T G ^ 2) :=
    Finset.ext fun G => by simp [sq_le_sq, abs_of_pos hε]
  rw [hfilt, mul_comm (ε ^ 2), ← div_div, le_div_iff₀' (sq_pos_of_pos hε)]
  exact (Fintype.mul_dens_filter_le_expect (fun G : S → Y => sq_nonneg (mixPrgAdv w T G))
    (ε ^ 2)).trans (expect_mixPrgAdv_sq_le hw_nonneg hw_sum T)

/-- **High-probability PRG security for deterministic `q`-query distinguishers:** specialization of
`prob_abs_mixPrgAdv_ge_le` at `ρ := Unit`. -/
theorem prob_abs_prgAdv_ge_le (T : Y → QueryTree S Y Bool q) {ε : ℝ} (hε : 0 < ε) :
    (Finset.dens (univ.filter fun G : S → Y => ε ≤ |prgAdv T G|) : ℝ) ≤
      (8 * (q : ℝ) + 1) / (ε ^ 2 * (Fintype.card S : ℝ)) := by
  simpa only [mixPrgAdv, Fintype.sum_unique, one_mul] using
    prob_abs_mixPrgAdv_ge_le (ρ := Unit) (w := fun _ => 1) (fun _ => zero_le_one)
      (by simp) (fun _ => T) hε

end SecurityBounds

section ZeroQueryRademacher

/-- The `0`-query single-bit distinguisher `y ↦ .ret y` on `S = Fin N`, `Y = Bool`. -/
@[expose] def zeroQueryDistinguisher (N : ℕ) : Bool → QueryTree (Fin N) Bool Bool 0 :=
  fun y => .ret y

/-- Exact Rademacher representation of `prgAdv (zeroQueryDistinguisher N) G`:
`prgAdv = -(∑ s, (1 / (2 * N)) * signVal (G s))`. -/
private theorem zeroQuery_prgAdv_eq_neg_rademacher {N : ℕ} [NeZero N] (G : Fin N → Bool) :
    prgAdv (zeroQueryDistinguisher N) G =
      -∑ s : Fin N, (1 / (2 * (N : ℝ))) * signVal (G s) := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [prgAdv, realAcceptProb, idealAcceptProb, zeroQueryDistinguisher, QueryTree.eval_ret,
    Fintype.expect_bool, bitVal_false, bitVal_true, zero_add]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp only [signVal_eq_one_sub_two_mul_bitVal, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]
  ring

/-- **Exact second moment of the `0`-query distinguisher:**
`𝔼 G : Fin N → Bool, prgAdv (zeroQueryDistinguisher N) G ^ 2 = 1 / (4 * N)`. -/
theorem zeroQuery_expect_prgAdv_sq {N : ℕ} (hN : 1 ≤ N) :
    𝔼 G : Fin N → Bool, prgAdv (zeroQueryDistinguisher N) G ^ 2 = 1 / (4 * (N : ℝ)) := by
  have : NeZero N := ⟨by omega⟩
  simp_rw [zeroQuery_prgAdv_eq_neg_rademacher, neg_sq]
  rw [expect_sq_sum_mul_signVal, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp [hN_ne]
  ring

/-- **Rademacher `L¹` lower bound for the `0`-query distinguisher:**
for every `1 ≤ N`, `1 / (2 * √(3 * N)) ≤ 𝔼 G, |prgAdv (zeroQueryDistinguisher N) G|`. -/
theorem zeroQuery_expect_abs_prgAdv_ge {N : ℕ} (hN : 1 ≤ N) :
    1 / (2 * Real.sqrt (3 * (N : ℝ))) ≤
      𝔼 G : Fin N → Bool, |prgAdv (zeroQueryDistinguisher N) G| := by
  have : NeZero N := ⟨by omega⟩
  simp_rw [zeroQuery_prgAdv_eq_neg_rademacher, abs_neg]
  refine le_trans (Real.le_sqrt_of_sq_le ?_)
    (sqrt_sum_sq_div_three_le_expect_abs_sum_mul_signVal fun _ : Fin N => 1 / (2 * (N : ℝ)))
  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity), sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp [hN_ne]
  exact le_of_eq (by ring)

/-- **Exponential lower bound on `Bool` (`n ≥ 8`):**
for `N = 2 ^ n` with `8 ≤ n`,
`2 ^ (-(3 * n / 4)) < 𝔼 G, |prgAdv (zeroQueryDistinguisher (2 ^ n)) G|`. -/
theorem zeroQuery_expect_abs_prgAdv_gt_two_pow {n : ℕ} (hn : 8 ≤ n) :
    (2 : ℝ) ^ (-(3 * (n : ℝ) / 4)) <
      𝔼 G : Fin (2 ^ n) → Bool, |prgAdv (zeroQueryDistinguisher (2 ^ n)) G| := by
  refine lt_of_lt_of_le ?_ (zeroQuery_expect_abs_prgAdv_ge Nat.one_le_two_pow)
  rw [Real.rpow_neg zero_le_two, ← one_div,
    one_div_lt_one_div (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) :=
    (by norm_num : (16 : ℝ) = 2 ^ (4 : ℝ)).trans_le <|
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by cast_linarith [hn])
  calc (2 * Real.sqrt (3 * ((2 ^ n : ℕ) : ℝ))) ^ 2
      = 12 * (2 : ℝ) ^ (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
        ring
    _ < (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (n : ℝ) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = ((2 : ℝ) ^ (3 * (n : ℝ) / 4)) ^ 2 := by
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]
        congr 1
        push_cast
        ring

/-- The `0`-query first-bit distinguisher on `m`-bit strings (`0 < m`), returning `y ⟨0, hm⟩`. -/
@[expose] def zeroQueryFirstBitDistinguisher (N m : ℕ) (hm : 0 < m) :
    (Fin m → Bool) → QueryTree (Fin N) (Fin m → Bool) Bool 0 :=
  fun y => .ret (y ⟨0, hm⟩)

/-- **Bit-vector marginalization for the `0`-query first-bit distinguisher:** for `0 < m`,
auxiliary output bits do not change the expected absolute advantage. -/
theorem zeroQueryFirstBit_expect_abs_eq {N m : ℕ} (hm : 0 < m) :
    𝔼 G : Fin N → (Fin m → Bool),
        |prgAdv (zeroQueryFirstBitDistinguisher N m hm) G| =
      𝔼 G : Fin N → Bool, |prgAdv (zeroQueryDistinguisher N) G| := by
  let eY := Equiv.funSplitAt (⟨0, hm⟩ : Fin m) Bool
  let eF := (Equiv.piCongrRight fun _ : Fin N => eY).trans
    (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => Bool) _)
  have hpoint (G : Fin N → (Fin m → Bool)) :
      prgAdv (zeroQueryFirstBitDistinguisher N m hm) G =
        prgAdv (zeroQueryDistinguisher N) (eF G).1 := by
    unfold prgAdv realAcceptProb idealAcceptProb zeroQueryFirstBitDistinguisher
      zeroQueryDistinguisher
    simp only [QueryTree.eval_ret]
    congr 1
    rw [Fintype.expect_equiv eY (fun y => bitVal ℝ (y ⟨0, hm⟩)) (fun p => bitVal ℝ p.1)
      (fun _ => rfl), Fintype.expect_comp_fst (f := fun b : Bool => bitVal ℝ b)]
  simp_rw [hpoint]
  rw [Fintype.expect_equiv eF (fun G => |prgAdv (zeroQueryDistinguisher N) (eF G).1|)
    (fun p => |prgAdv (zeroQueryDistinguisher N) p.1|) (fun _ => rfl),
    Fintype.expect_comp_fst (f := fun G : Fin N → Bool => |prgAdv (zeroQueryDistinguisher N) G|)]

/-- **Length-expanding exponential lower bound (`n ≥ 8`):**
for any stretch `r : ℕ` and `8 ≤ n`, the `0`-query first-bit distinguisher on
`G : Fin (2 ^ n) → (Fin (n + r) → Bool)` has expected absolute advantage strictly greater than
`2 ^ (-(3 * n / 4))`. -/
theorem zeroQueryFirstBit_expect_abs_prgAdv_gt_two_pow {n r : ℕ} (hn : 8 ≤ n) :
    (2 : ℝ) ^ (-(3 * (n : ℝ) / 4)) <
      𝔼 G : Fin (2 ^ n) → (Fin (n + r) → Bool),
        |prgAdv (zeroQueryFirstBitDistinguisher (2 ^ n) (n + r) (by omega)) G| := by
  rw [zeroQueryFirstBit_expect_abs_eq (by omega)]
  exact zeroQuery_expect_abs_prgAdv_gt_two_pow hn

end ZeroQueryRademacher

section Witnesses

-- Non-vacuity witness: strictly nontrivial (`< 1`) deterministic and randomized-mixture PRG
-- security bounds on `S = Fin 256`, `Y = Bool` (`q = 1`, `ε = 1/2`).
private example :
    let w : Bool → ℝ := fun _ => 1 / 2
    let T : Bool → Bool → QueryTree (Fin 256) Bool Bool 1 :=
      fun r y => if r then .query 0 (fun b => .ret (y == b))
        else .query 1 (fun b => .ret (y != b))
    |𝔼 G, prgAdv (T true) G| ≤ 1 / 256 ∧
    𝔼 G, mixPrgAdv w T G ^ 2 ≤ 9 / 256 ∧
    (Finset.dens (univ.filter fun G : Fin 256 → Bool =>
        (1 / 2 : ℝ) ≤ |prgAdv (T true) G|) : ℝ) ≤ 9 / 64 ∧
    (Finset.dens (univ.filter fun G : Fin 256 → Bool =>
        (1 / 2 : ℝ) ≤ |mixPrgAdv w T G|) : ℝ) ≤ 9 / 64 := by
  intro w T
  have hw_nn : ∀ r : Bool, 0 ≤ w r := fun _ => by norm_num
  have hw_sum : ∑ r : Bool, w r = 1 := by norm_num [Fintype.sum_bool, w]
  exact ⟨(abs_expect_prgAdv_le (T true)).trans_eq (by norm_num [Fintype.card_fin]),
    (expect_mixPrgAdv_sq_le hw_nn hw_sum T).trans_eq (by norm_num [Fintype.card_fin]),
    (prob_abs_prgAdv_ge_le (T true) (ε := 1 / 2) (by norm_num)).trans_eq
      (by norm_num [Fintype.card_fin]),
    (prob_abs_mixPrgAdv_ge_le hw_nn hw_sum T (ε := 1 / 2) (by norm_num)).trans_eq
      (by norm_num [Fintype.card_fin])⟩

-- Concrete exact second moment and `n = 8` Rademacher lower-bound witnesses.
private example :
    𝔼 G : Fin 4 → Bool, prgAdv (zeroQueryDistinguisher 4) G ^ 2 = 1 / 16 ∧
    1 / (2 * Real.sqrt 768) ≤
      𝔼 G : Fin 256 → Bool, |prgAdv (zeroQueryDistinguisher 256) G| ∧
    (2 : ℝ) ^ (-(3 * (8 : ℝ) / 4)) <
      𝔼 G : Fin (2 ^ 8) → (Fin (8 + 4) → Bool),
        |prgAdv (zeroQueryFirstBitDistinguisher (2 ^ 8) (8 + 4) (by decide)) G| := by
  refine ⟨(zeroQuery_expect_prgAdv_sq (by decide)).trans (by norm_num), ?_,
    zeroQueryFirstBit_expect_abs_prgAdv_gt_two_pow (n := 8) (r := 4) (by decide)⟩
  simpa only [Nat.cast_ofNat, show (3 : ℝ) * 256 = 768 by norm_num] using
    zeroQuery_expect_abs_prgAdv_ge (N := 256) (by decide)

end Witnesses

end Cslib.Crypto.RandomFunctionPRG
