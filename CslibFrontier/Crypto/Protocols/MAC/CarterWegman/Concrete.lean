/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MAC.CarterWegman.RandomNonce
import CslibFrontier.Tactic.Negligible

/-!
# Concrete Information-Theoretic MAC Bounds for Carter–Wegman Constructions

This module lifts the unconditional information-theoretic Carter–Wegman MAC bounds of
[WegmanCarter1981] and [BonehShoup2023] (Sections 7.4–7.6: ideal random-function steps of
§7.4 Theorem 7.9 and §7.5.1 Theorem 7.10, plus §7.6.3 Theorem 7.12) into resource-indexed
`Game.SuccWithin` security theorems, concrete non-vacuity refutations, and growing-family
asymptotic recovery.

Computational `(t, q, ε)` reduction wrappers on top of `WordPRF` / `NonceMACScheme` or opaque
reduction schedules are intentionally omitted here pending a general concrete time/query tracking
mechanism (tracking issue `#5285`); for uniform strict-PPT computational security theorems, see
`CslibFrontier.Crypto.Protocols.MAC.CarterWegman.Nonce` and
`CslibFrontier.Crypto.Protocols.MAC.CarterWegman.RandomNonce`.

## Main definitions

* `randomNonceSharpBound`: sharp ideal randomized-nonce bound
  `Q.choose 2 / |N| + max εDuf (1 / |Y|)`.
* `WithinRandomNonceQueries`: query-budget predicate at parameter `n` for growing families of
  `RandomNonceForger`s.

## Main results

* `negligible_randomNonceSharpBound`: negligibility of `randomNonceSharpBound` along polynomially
  bounded query schedules when `|N n| > 0`, `|Y n| > 0`, and `1 / |N n|`, `1 / |Y n|`, `εDuf`
  are negligible.
* `succWithin_oneTimeGame`, `succWithin_nonceStrongGame`,
  `succWithin_randomNonceStrongGame_sharp`: concrete `Game.SuccWithin` bounds for one-time and
  ideal deterministic-nonce / randomized-nonce Carter–Wegman MACs.
* `indistinguishable_randomNonceStrongGame_of_negligible`: growing-family asymptotic recovery for
  ideal randomized-nonce Carter–Wegman under eventually polynomially bounded query schedules.
* `not_succWithin_zeroQueryGame_of_lt`, `not_succWithin_oneTimeGame_of_constDiff`,
  `not_succWithin_nonceFn_of_constDiff`: tightness and non-vacuity refutations.

## References

* [M. N. Wegman, J. L. Carter, *New Hash Functions and Their Use in Authentication and Set
  Equality*][WegmanCarter1981].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 7.4–7.6 (§7.4 Theorem 7.9, §7.5.1 Theorem 7.10, §7.6.3 Theorem 7.12).
-/

public section

namespace Cslib.Crypto.Protocols.CarterWegman

open Cslib.Probability
open scoped NNReal

/-! ### Section 1: Error Surface and Negligibility -/

/-- Sharp ideal randomized-nonce Carter–Wegman bound:
`Q.choose 2 / |N| + max εDuf (1 / |Y|)` (where `Q.choose 2 = Q * (Q - 1) / 2`). -/
@[expose] noncomputable def randomNonceSharpBound (cardN cardY : ℕ) (εDuf : ℝ≥0) (Q : ℕ) : ℝ≥0 :=
  ((Q.choose 2 : ℕ) : ℝ≥0) / (cardN : ℝ≥0) + max εDuf (cardY : ℝ≥0)⁻¹

/-- Negligibility of `randomNonceSharpBound` along any polynomially bounded query schedule `Q`
for a growing family with strictly positive nonce and tag space sizes and negligible `1 / |N n|`,
`1 / |Y n|`, and `εDuf n`. -/
theorem negligible_randomNonceSharpBound {cardN cardY Q : ℕ → ℕ} {εDuf : ℕ → ℝ≥0}
    (_hNpos : ∀ n, 0 < cardN n) (_hYpos : ∀ n, 0 < cardY n)
    (hQ : PolynomiallyBounded Q)
    (hN : Negligible fun n => (cardN n : ℝ≥0)⁻¹)
    (hY : Negligible fun n => (cardY n : ℝ≥0)⁻¹)
    (hε : Negligible εDuf) :
    Negligible fun n => randomNonceSharpBound (cardN n) (cardY n) (εDuf n) (Q n) := by
  negligible [randomNonceSharpBound]

/-! ### Section 2: Information-Theoretic `Game.SuccWithin` Bounds and Refutations -/

section InfoTheoretic

/-- Query-budget predicate at security parameter `n` for growing families of `RandomNonceForger`s:
every private coin value makes at most `Q` signing queries. -/
@[expose] def WithinRandomNonceQueries {M N Y : ℕ → Type} (n Q : ℕ)
    (F : ∀ k, RandomNonceForger (M k) (N k) (Y k)) : Prop :=
  ∀ s, ((F n).forge s).IsQueryBounded Q

private theorem not_succWithin_of_apply_pure_true {Adversary Resource : Type*}
    {game : Adversary → ℕ → Game} {Within : ℕ → Resource → Adversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource} (F : Adversary) (hw : Within n r F)
    (hprob : game F n = PMF.pure true) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin game Within ε := by
  intro hsucc
  have hle := hsucc n r F hw
  rw [hprob, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hle
  exact not_lt_of_ge hle hlt

/-- **Tightness of the zero-query `1 / |Y n|` term (`¬ Game.SuccWithin`)**: any concrete bound
strictly below `1 / |Y n|` at some `n` is refuted by a constant zero-query guess. -/
theorem not_succWithin_zeroQueryGame_of_lt {K M Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, DecidableEq (Y n)]
    [∀ n, Nonempty (M n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n)
    {ε : ℕ → Unit → ℝ≥0} {n : ℕ}
    (hlt : ε n () < (Fintype.card (Y n) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
      (fun (F : ∀ k, PMF (M k × Y k)) k => zeroQueryGame (seed k) (hash k) (F k))
      (fun _ (_ : Unit) _ => True) ε := by
  intro hsucc
  let F : ∀ k, PMF (M k × Y k) := fun k => PMF.pure (Classical.arbitrary (M k), 0)
  have hle := hsucc n () F trivial
  have heq : Game.succProbability (zeroQueryGame (seed n) (hash n) (F n)) =
      (Fintype.card (Y n) : ℝ≥0)⁻¹ := by
    rw [← NNReal.coe_inj, Game.coe_succProbability, zeroQueryGame_apply_true]
    simp
  exact not_lt_of_ge (heq ▸ hle) hlt

/-- **Concrete one-time Carter–Wegman EUF-CMA security (`Game.SuccWithin`)**
([WegmanCarter1981]; [BonehShoup2023], Theorem 7.12). -/
theorem succWithin_oneTimeGame {K M Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (Y n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n) {ε : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (seed n) (hash n) (ε n)) :
    Game.SuccWithin
      (fun (F : ∀ k, OneTimeForger (M k) (Y k)) n => oneTimeGame (seed n) (hash n) (F n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => ε n) := fun n _ F _ =>
  NNReal.coe_le_coe.mp (oneTimeGame_le (hh n) (F n))

/-- **Concrete ideal nonce-based Carter–Wegman SUF-CMA security (`Game.SuccWithin`)**
([BonehShoup2023], Attack Game 7.4 / Theorem 7.10 with a truly random function): every unbounded
`NonceForger` succeeds with probability at most `max (ε n) (1 / |Y n|)`. -/
theorem succWithin_nonceStrongGame {K M N Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (N n)] [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (N n)] [∀ n, DecidableEq (Y n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n) {ε : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (seed n) (hash n) (ε n)) :
    Game.SuccWithin
      (fun (F : ∀ k, NonceForger (M k) (N k) (Y k)) n => nonceStrongGame (seed n) (hash n) (F n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => max (ε n) (Fintype.card (Y n) : ℝ≥0)⁻¹) := fun n _ F _ =>
  NNReal.coe_le_coe.mp (by
    simpa only [Game.coe_succProbability, NNReal.coe_max, NNReal.coe_inv, NNReal.coe_natCast] using
      nonceStrongGame_le_max (hh n) (F n))

/-- **Sharp concrete ideal randomized-nonce Carter–Wegman SUF-CMA security (`Game.SuccWithin`)**
([BonehShoup2023], Theorem 7.9 with a truly random function): any `Q`-query `RandomNonceForger`
succeeds with probability at most `Q.choose 2 / |N n| + max (ε n) (1 / |Y n|)`. -/
theorem succWithin_randomNonceStrongGame_sharp {K M N Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (N n)] [∀ n, Nonempty (N n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (N n)] [∀ n, DecidableEq (Y n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n) {ε : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (seed n) (hash n) (ε n)) :
    Game.SuccWithin
      (fun (F : ∀ k, RandomNonceForger (M k) (N k) (Y k)) n =>
        randomNonceStrongGame (seed n) (hash n) (F n))
      WithinRandomNonceQueries
      (fun n Q => randomNonceSharpBound (Fintype.card (N n)) (Fintype.card (Y n)) (ε n) Q) :=
  fun n Q F hq => NNReal.coe_le_coe.mp (by
    simpa only [Game.coe_succProbability, randomNonceSharpBound, Finset.sum_range_id,
      Nat.choose_two_right, NNReal.coe_add, NNReal.coe_div, NNReal.coe_max, NNReal.coe_inv,
      NNReal.coe_natCast] using randomNonceStrongGame_le_sum_add_max (hh n) hq)

/-- **Growing-family asymptotic recovery for ideal randomized-nonce Carter–Wegman**: when
`1 / |N n|`, `1 / |Y n|`, and `ε n` are negligible, every family of eventually polynomially
query-bounded `RandomNonceForger`s has negligible SUF-CMA forgery probability. -/
theorem indistinguishable_randomNonceStrongGame_of_negligible {K M N Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (N n)] [∀ n, Nonempty (N n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (N n)] [∀ n, DecidableEq (Y n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n) {ε : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (seed n) (hash n) (ε n))
    (hN : Negligible fun n => (Fintype.card (N n) : ℝ≥0)⁻¹)
    (hY : Negligible fun n => (Fintype.card (Y n) : ℝ≥0)⁻¹)
    (hε : Negligible ε) :
    Game.Indistinguishable
      (fun (F : ∀ k, RandomNonceForger (M k) (N k) (Y k)) n =>
        randomNonceStrongGame (seed n) (hash n) (F n))
      (fun _ _ => PMF.pure false)
      (fun F => ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧
        ∀ᶠ n in Filter.atTop, WithinRandomNonceQueries n (Q n) F) :=
  ((Game.indistinguishableWithin_pure_false_iff _ _ _).mpr
      (succWithin_randomNonceStrongGame_sharp seed hash hh)).indistinguishable
    PolynomiallyBounded
    (fun _ h => h)
    (fun _ hQ => negligible_randomNonceSharpBound
      (fun _ => Fintype.card_pos) (fun _ => Fintype.card_pos) hQ hN hY hε)

/-- 1-query difference-forgery witness for `oneTimeGame`: queries `m₀`, receives `t`, and outputs
`(m₁, d + t)`. -/
private noncomputable def oneTimeDiffForger {M Y : Type} [AddGroup Y]
    (m₀ m₁ : M) (d : Y) : OneTimeForger M Y where
  query := PMF.pure m₀
  forge _ t := PMF.pure (m₁, d + t)

/-- **Non-vacuity refutation for one-time Carter–Wegman (`¬ Game.SuccWithin`)**: if two distinct
messages `m₀ ≠ m₁` have key-independent left difference `hash n k m₁ - hash n k m₀ = d`, then
`oneTimeDiffForger` wins `oneTimeGame` with probability `1`, refuting any bound `< 1`. -/
theorem not_succWithin_oneTimeGame_of_constDiff {K M Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (Y n)] [∀ n, Nonempty (M n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n)
    {n : ℕ} (m₀ m₁ : M n) (hne : m₁ ≠ m₀) (d : Y n)
    (hdiff : ∀ k, hash n k m₁ - hash n k m₀ = d)
    {ε : ℕ → Unit → ℝ≥0} (hlt : ε n () < 1) :
    ¬ Game.SuccWithin
      (fun (F : ∀ k, OneTimeForger (M k) (Y k)) k => oneTimeGame (seed k) (hash k) (F k))
      (fun _ (_ : Unit) _ => True) ε := by
  classical
  let F : ∀ k, OneTimeForger (M k) (Y k) := fun k =>
    if hk : k = n then hk ▸ oneTimeDiffForger m₀ m₁ d
    else oneTimeDiffForger (Classical.arbitrary (M k)) (Classical.arbitrary (M k)) 0
  have hprob : oneTimeGame (seed n) (hash n) (F n) = PMF.pure true := by
    have hFn : F n = oneTimeDiffForger m₀ m₁ d := by simp [F]
    rw [hFn, oneTimeGame_eq_bind_uniform]
    have hver : ∀ (t : Y n) (k : K n),
        verify (hash n) k (-hash n k m₀ + t) m₁ (d + t) = true := fun t k => by
      rw [verify_eq_true_iff, ← add_assoc, ← sub_eq_add_neg, hdiff k]
    simp [oneTimeDiffForger, PMF.pure_bind, hne, hver, PMF.bind_const]
  exact not_succWithin_of_apply_pure_true F trivial hprob hlt

/-- 1-query difference-forgery witness for `maskedNonceStrongGame`: queries `(m₀, x₀)`, receives
`t`, and outputs `((m₁, x₀), d + t)` for a predicted left hash difference `d`. -/
private noncomputable def oneQueryNonceForger {M N Y : Type} [AddGroup Y]
    (m₀ m₁ : M) (x₀ : N) (d : Y) : NonceForger M N Y where
  Coins := Unit
  coins := PMF.pure ()
  forge _ := do
    let t ← OracleComp.query (spec := fun _ : M × N => Y) (m₀, x₀)
    return ((m₁, x₀), d + t)

/-- **Non-vacuity refutation for `maskedNonceStrongGame`**: if two distinct messages `m₀ ≠ m₁`
satisfy `hash n k m₁ - hash n k m₀ = d` for all keys, then `oneQueryNonceForger` wins
`maskedNonceStrongGame` with probability `1` under every pad distribution `rfDist`. -/
theorem not_succWithin_nonceFn_of_constDiff {K M N Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (N n)]
    [∀ n, DecidableEq (Y n)] [∀ n, Nonempty (M n)] [∀ n, Nonempty (N n)]
    (seed : ∀ n, PMF (K n)) (rfDist : ∀ n, PMF (N n → Y n)) (hash : ∀ n, K n → M n → Y n)
    {n : ℕ} (m₀ m₁ : M n) (hne : m₁ ≠ m₀) (x₀ : N n) (d : Y n)
    (hdiff : ∀ k, hash n k m₁ - hash n k m₀ = d)
    {ε : ℕ → Unit → ℝ≥0} (hlt : ε n () < 1) :
    ¬ Game.SuccWithin
      (fun (F : ∀ k, NonceForger (M k) (N k) (Y k)) k =>
        maskedNonceStrongGame (seed k) (rfDist k) (hash k) (F k))
      (fun _ (_ : Unit) _ => True) ε := by
  classical
  let F : ∀ k, NonceForger (M k) (N k) (Y k) := fun k =>
    if hk : k = n then hk ▸ oneQueryNonceForger m₀ m₁ x₀ d
    else oneQueryNonceForger (Classical.arbitrary (M k)) (Classical.arbitrary (M k))
      (Classical.arbitrary (N k)) 0
  have hprob : maskedNonceStrongGame (seed n) (rfDist n) (hash n) (F n) = PMF.pure true := by
    have hFn : F n = oneQueryNonceForger m₀ m₁ x₀ d := by simp [F]
    have hrun (k : K n) (rf : N n → Y n) :
        (OracleComp.interpret (nonceFnHandler (hash n) k rf)
          (do let t ← OracleComp.query (spec := fun _ : M n × N n => Y n) (m₀, x₀)
              pure ((m₁, x₀), d + t))).run [] =
          PMF.pure (((m₁, x₀), d + sign (hash n) k (rf x₀) m₀),
            [((m₀, x₀), sign (hash n) k (rf x₀) m₀)]) := by
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure]
      rw [StateT.run, nonceFnHandler, PMF.pure_bind, List.nil_append]
    have hwin (k : K n) (rf : N n → Y n) :
        checkNonceSUF (hash n) k rf [((m₀, x₀), sign (hash n) k (rf x₀) m₀)]
          ((m₁, x₀), d + sign (hash n) k (rf x₀) m₀) = true := by
      have hver : hash n k m₁ + rf x₀ = d + (hash n k m₀ + rf x₀) := by
        rw [← add_assoc, ← eq_add_of_sub_eq (hdiff k)]
      simp [checkNonceSUF, List.contains_eq_mem, verify, sign, hver, hne]
    rw [hFn, maskedNonceStrongGame_eq]
    simp only [oneQueryNonceForger, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.pure_bind, hrun, hwin, PMF.bind_const]
  exact not_succWithin_of_apply_pure_true F trivial hprob hlt

end InfoTheoretic

end Cslib.Crypto.Protocols.CarterWegman
