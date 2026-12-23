/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LogUp.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.LinarithCast

/-!
# Concrete bounds, `< 1` regimes, ROM grinding, and word refutations for explicit LogUp checks

This module packages the **explicit-input, uncommitted, non-succinct, single-column prime-field**
word-level identity-check verifiers and lazy random-oracle Fiat-Shamir checkers in
`CslibFrontier.Crypto.Computational.LogUp.Security` into resource-indexed `Game.SuccWithin` and
`Game.IndistinguishableWithin` bounds, non-vacuous `< 1` parameter regimes, adaptive multi-query
sharpness bounds, and word-level boundary refutations.

It **falls short of concrete security for Haböck's LogUp polynomial IOP** ([Habock2022], IACR
ePrint 2022/1530) and **falls short of Bayer and Groth's committed grand-product argument**
(EUROCRYPT 2012): full committed PIOP / succinct argument security remains open.

1. **Word-level explicit-input check games, concrete bounds, and `< 1` regimes
   (`grandProdExplicitWordGame`, `logUpExplicitWordGame`):**
   * `indistinguishableWithin_grandProdExplicitWordGame_valid`,
     `succWithin_grandProdExplicitWordGame`: exact `0` completeness error on valid explicit
     instances (for every prover, since the verifier makes zero prover queries) and unconditional
     statistical soundness against all stateful provers `Cslib.Complexity.Prover Unit`.
   * `indistinguishableWithin_logUpExplicitWordGame_honest`, `succWithin_logUpExplicitWordGame`:
     concrete completeness (`|tZ.toFinset| / q + q / 2 ^ coinWidth`) and soundness
     (`(|fZ.toFinset ∪ tZ.toFinset| - 1) / q + q / 2 ^ coinWidth`).
   * `wordError_lt_one`, `wordError_defaultCoinWidth_lt_one`: explicit `< 1` parameter-regime
     thresholds `D < q` and `q ^ 2 < 2 ^ coinWidth` (satisfied automatically by
     `defaultCoinWidth q`).
2. **Concrete adaptive lazy-ROM Fiat-Shamir identity-check bounds (`fsGrandProdExplicitROMGame`,
   `fsLogUpExplicitROMGame`):**
   * `succWithin_fsGrandProdExplicitROMGame`, `succWithin_fsLogUpExplicitROMGame`: concrete
     `Q`-query lazy-ROM bounds `(Q + 1) * (D / q)` and `(Q + 1) * ((S - 1) / q)`.
   * `indistinguishable_fsGrandProdExplicitROMGame`, `indistinguishable_fsLogUpExplicitROMGame`:
     asymptotic `Game.Indistinguishable` recovery for all polynomially query-bounded adaptive ROM
     adversaries.
3. **Adaptive multi-query ROM sharpness (`fsGrandProdExplicitGrindAdv`,
   `fsLogUpExplicitGrindAdv`):** explicit `Q`-query adaptive adversaries achieving exact success
   probability `1 - (1 - 1 / q) ^ (Q + 1)` whenever `Q + 1 ≤ q` (matching
   `fsGrandProdExplicitCheck_sound_rom_le` at `D = 1, Q = 0` and
   `fsLogUpExplicitCheck_sound_rom_le` at `S = 2, Q = 0` with exact `1 / q` equality, and refuting
   strictly smaller `Q`-query `Game.SuccWithin` thresholds).
4. **Word-level necessity refutations:**
   * `not_succWithin_grandProdExplicitWordGame_of_zero_coinWidth`,
     `not_succWithin_logUpExplicitWordGame_of_zero_coinWidth`: `coinWidth = 0` lets invalid
     prime-modulus instances accept with probability `1`.
   * `grandProdExplicitWordVerifier_composite_exceeds_prime_bound`,
     `logUpExplicitWordVerifier_composite_exceeds_prime_bound`: over composite modulus `q = 8`,
     both explicit-input word verifiers accept invalid well-formed instances with probability
     strictly exceeding the prime-field soundness formula (`Nat.Prime inst.modulus` is essential).

## Scope

Carrying forward `CslibFrontier.Crypto.Protocols.LogUp` and
`CslibFrontier.Crypto.Computational.LogUp.Scheme`:

* All wrapped games operate on explicit uncommitted columns in the clear over single-column prime
  fields `ZMod q` (no polynomial commitments, no PIOP oracles, no post-`β` helper/reciprocal
  polynomials, no multivariate sumcheck over the boolean hypercube, no succinctness, no
  zero-knowledge/hiding, and no extension fields; for algebraic multi-column batching see
  `CslibFrontier.Crypto.Protocols.LogUp.BatchedAndSubtable`).
* No primary-source `register_result` entry is claimed.

## Main definitions

* `Cslib.Crypto.LogUp.grandProdExplicitWordGame`, `Cslib.Crypto.LogUp.logUpExplicitWordGame`:
  `Game` wrappers for the compiled explicit-input word-level check verifiers.
* `Cslib.Crypto.LogUp.FSGrandProdExplicitAdversary`,
  `Cslib.Crypto.LogUp.fsGrandProdExplicitROMGame`, `Cslib.Crypto.LogUp.FSLogUpExplicitAdversary`,
  `Cslib.Crypto.LogUp.fsLogUpExplicitROMGame`: `Game` wrappers for adaptive lazy-ROM Fiat-Shamir
  explicit-input identity-check adversaries.
* `Cslib.Crypto.LogUp.fsGrandProdExplicitGrindAdv`, `Cslib.Crypto.LogUp.fsLogUpExplicitGrindAdv`:
  explicit `Q`-query adaptive random-oracle grinding adversaries.

## Main results

* `Cslib.Crypto.LogUp.indistinguishableWithin_grandProdExplicitWordGame_valid`,
  `Cslib.Crypto.LogUp.succWithin_grandProdExplicitWordGame`,
  `Cslib.Crypto.LogUp.indistinguishableWithin_logUpExplicitWordGame_honest`,
  `Cslib.Crypto.LogUp.succWithin_logUpExplicitWordGame`: concrete explicit-input word-level
  completeness and soundness.
* `Cslib.Crypto.LogUp.wordError_lt_one`, `Cslib.Crypto.LogUp.wordError_defaultCoinWidth_lt_one`:
  non-vacuous `< 1` regime thresholds for word-level bounds.
* `Cslib.Crypto.LogUp.succWithin_fsGrandProdExplicitROMGame`,
  `Cslib.Crypto.LogUp.succWithin_fsLogUpExplicitROMGame`,
  `Cslib.Crypto.LogUp.indistinguishable_fsGrandProdExplicitROMGame`,
  `Cslib.Crypto.LogUp.indistinguishable_fsLogUpExplicitROMGame`: concrete and asymptotic lazy-ROM
  Fiat-Shamir explicit-input identity-check soundness.
* `Cslib.Crypto.LogUp.succProbability_fsGrandProdExplicitROMGame_grind`,
  `Cslib.Crypto.LogUp.succProbability_fsLogUpExplicitROMGame_grind`,
  `Cslib.Crypto.LogUp.not_succWithin_fsGrandProdExplicitROMGame_of_lt`,
  `Cslib.Crypto.LogUp.not_succWithin_fsLogUpExplicitROMGame_of_lt`: exact
  `1 - (1 - 1 / q) ^ (Q + 1)` adaptive multi-query sharpness and concrete refutations.
* `Cslib.Crypto.LogUp.not_succWithin_grandProdExplicitWordGame_of_zero_coinWidth`,
  `Cslib.Crypto.LogUp.not_succWithin_logUpExplicitWordGame_of_zero_coinWidth`,
  `Cslib.Crypto.LogUp.grandProdExplicitWordVerifier_composite_exceeds_prime_bound`,
  `Cslib.Crypto.LogUp.logUpExplicitWordVerifier_composite_exceeds_prime_bound`: `coinWidth` and
  primality necessity witnesses.
-/

public section

namespace Cslib.Crypto.LogUp

open Cslib Cslib.BitString Cslib.Complexity Cslib.Crypto Cslib.ProbComp Cslib.Probability
open Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Word-level games, concrete bounds, and `< 1` regimes -/

/-- Acceptance `Game` for a stateful word prover family `P` interacting with the zero-query
explicit-input check verifier `grandProdExplicitWordVerifier (coinWidth n) (inst n)`. -/
@[expose] noncomputable def grandProdExplicitWordGame (coinWidth : ℕ → ℕ)
    (inst : ℕ → GrandProdInstance) (P : ℕ → Complexity.Prover Unit) (n : ℕ) : Game :=
  ((P n).run (grandProdExplicitWordVerifier (coinWidth n) (inst n)) (P n).init).map Prod.fst

/-- Acceptance `Game` for a stateful word prover family `P` interacting with the explicit-input
check verifier `logUpExplicitWordVerifier (coinWidth n) (inst n)`. -/
@[expose] noncomputable def logUpExplicitWordGame (coinWidth : ℕ → ℕ)
    (inst : ℕ → LogUpInstance) (P : ℕ → Complexity.Prover Unit) (n : ℕ) : Game :=
  ((P n).run (logUpExplicitWordVerifier (coinWidth n) (inst n)) (P n).init).map Prod.fst

@[simp] theorem succProbability_grandProdExplicitWordGame (coinWidth : ℕ → ℕ)
    (inst : ℕ → GrandProdInstance) (P : ℕ → Complexity.Prover Unit) (n : ℕ) :
    Game.succProbability (grandProdExplicitWordGame coinWidth inst P n) =
      (Complexity.acceptProb (grandProdExplicitWordVerifier (coinWidth n) (inst n))
        (P n)).toNNReal :=
  rfl

@[simp] theorem succProbability_logUpExplicitWordGame (coinWidth : ℕ → ℕ)
    (inst : ℕ → LogUpInstance) (P : ℕ → Complexity.Prover Unit) (n : ℕ) :
    Game.succProbability (logUpExplicitWordGame coinWidth inst P n) =
      (Complexity.acceptProb (logUpExplicitWordVerifier (coinWidth n) (inst n)) (P n)).toNNReal :=
  rfl

/-- Concrete `0`-error completeness of the explicit-input game `grandProdExplicitWordGame` against
`PMF.pure true` over any prover predicate `Within` when every `inst n` is valid (falls short of a
committed grand-product argument). -/
theorem indistinguishableWithin_grandProdExplicitWordGame_valid {Resource : Type*}
    (coinWidth : ℕ → ℕ) (inst : ℕ → GrandProdInstance)
    (Within : ℕ → Resource → (ℕ → Complexity.Prover Unit) → Prop)
    (hvalid : ∀ n, (inst n).Valid) :
    Game.IndistinguishableWithin (grandProdExplicitWordGame coinWidth inst)
      (fun _ _ => _root_.PMF.pure true) Within (fun _ _ => 0) := by
  intro n r P _
  rw [Game.advantage_pure_true, Game.failProbability_eq, succProbability_grandProdExplicitWordGame]
  have h1 :
      Complexity.acceptProb (grandProdExplicitWordVerifier (coinWidth n) (inst n)) (P n) = 1 :=
    grandProdExplicitWordVerifier_complete (coinWidth n) (inst n) (hvalid n) (P n)
  simp [h1]

/-- Concrete unconditional statistical soundness of the explicit-input game
`grandProdExplicitWordGame` over prime-modulus invalid instances `inst n`, packaged as
`Game.SuccWithin` (falls short of committed grand-product argument security). -/
theorem succWithin_grandProdExplicitWordGame {Resource : Type*} (coinWidth : ℕ → ℕ)
    (inst : ℕ → GrandProdInstance) (Within : ℕ → Resource → (ℕ → Complexity.Prover Unit) → Prop)
    (hp : ∀ n, Nat.Prime (inst n).modulus) (hbad : ∀ n, ¬ (inst n).Valid) :
    Game.SuccWithin (grandProdExplicitWordGame coinWidth inst) Within
      (fun n _ => (max (inst n).left.length (inst n).right.length : ℝ≥0) /
        ((inst n).modulus : ℝ≥0) + ((inst n).modulus : ℝ≥0) / 2 ^ coinWidth n) := by
  intro n r P _
  have : NeZero (inst n).modulus := ⟨(hp n).ne_zero⟩
  have hs := grandProdExplicitWordVerifier_sound (coinWidth n) (inst n) (hp n) (hbad n) (P n)
  rw [succProbability_grandProdExplicitWordGame]
  ennreal_to_nnreal [Nat.cast_max] using hs

/-- Concrete statistical completeness of the explicit-input game `logUpExplicitWordGame` against
`PMF.pure true` for any prover predicate `Within` whose members run
`logUpExplicitHonestWordProver` (falls short of committed LogUp PIOP completeness). -/
theorem indistinguishableWithin_logUpExplicitWordGame_honest {Resource : Type*}
    (coinWidth : ℕ → ℕ) (inst : ℕ → LogUpInstance)
    (Within : ℕ → Resource → (ℕ → Complexity.Prover Unit) → Prop)
    (hp : ∀ n, Nat.Prime (inst n).modulus) (hvalid : ∀ n, (inst n).Valid)
    (hprover : ∀ n r P, Within n r P → P n = logUpExplicitHonestWordProver (inst n)) :
    Game.IndistinguishableWithin (logUpExplicitWordGame coinWidth inst)
      (fun _ _ => _root_.PMF.pure true) Within
      (fun n _ =>
        (((inst n).table.map (Nat.cast : ℕ → ZMod (inst n).modulus)).toFinset.card : ℝ≥0) /
          ((inst n).modulus : ℝ≥0) + ((inst n).modulus : ℝ≥0) / 2 ^ coinWidth n) := by
  intro n r P hW
  have : NeZero (inst n).modulus := ⟨(hp n).ne_zero⟩
  have h1 := logUpExplicitWordVerifier_complete (coinWidth n) (inst n) (hp n) (hvalid n)
  let c : ℝ≥0 :=
    (((inst n).table.map (Nat.cast : ℕ → ZMod (inst n).modulus)).toFinset.card : ℝ≥0) /
      ((inst n).modulus : ℝ≥0) + ((inst n).modulus : ℝ≥0) / 2 ^ coinWidth n
  have h1_sum : (1 : ℝ≥0∞) ≤
      Complexity.acceptProb (logUpExplicitWordVerifier (coinWidth n) (inst n))
        (logUpExplicitHonestWordProver (inst n)) + (c : ℝ≥0∞) := by
    have hcoe : (c : ℝ≥0∞) =
        (((inst n).table.map (Nat.cast : ℕ → ZMod (inst n).modulus)).toFinset.card : ℝ≥0∞) /
          (inst n).modulus + ((inst n).modulus : ℝ≥0∞) / 2 ^ coinWidth n := by
      simp [c, ENNReal.coe_div (pow_ne_zero _ two_ne_zero),
        ENNReal.coe_div (Nat.cast_ne_zero.mpr (hp n).ne_zero)]
    exact tsub_le_iff_right.mp (hcoe ▸ h1)
  have h1_nn : (1 : ℝ≥0) ≤
      (Complexity.acceptProb (logUpExplicitWordVerifier (coinWidth n) (inst n))
        (logUpExplicitHonestWordProver (inst n))).toNNReal + c := by
    have hp_ne : Complexity.acceptProb (logUpExplicitWordVerifier (coinWidth n) (inst n))
        (logUpExplicitHonestWordProver (inst n)) ≠ ⊤ :=
      _root_.PMF.apply_ne_top _ true
    ennreal_to_nnreal [] using h1_sum
  rw [Game.advantage_pure_true, Game.failProbability_eq, succProbability_logUpExplicitWordGame,
    hprover n r P hW]
  exact tsub_le_iff_left.mpr h1_nn

/-- Concrete unconditional statistical soundness of the explicit-input game `logUpExplicitWordGame`
over prime-modulus invalid instances `inst n`, packaged as `Game.SuccWithin` (falls short of
committed LogUp PIOP security). -/
theorem succWithin_logUpExplicitWordGame {Resource : Type*} (coinWidth : ℕ → ℕ)
    (inst : ℕ → LogUpInstance) (Within : ℕ → Resource → (ℕ → Complexity.Prover Unit) → Prop)
    (hp : ∀ n, Nat.Prime (inst n).modulus) (hbad : ∀ n, ¬ (inst n).Valid) :
    Game.SuccWithin (logUpExplicitWordGame coinWidth inst) Within
      (fun n _ =>
        ((((inst n).witness.map (Nat.cast : ℕ → ZMod (inst n).modulus)).toFinset ∪
          ((inst n).table.map (Nat.cast : ℕ → ZMod (inst n).modulus)).toFinset).card - 1 : ℕ) /
          ((inst n).modulus : ℝ≥0) + ((inst n).modulus : ℝ≥0) / 2 ^ coinWidth n) := by
  intro n r P _
  have : NeZero (inst n).modulus := ⟨(hp n).ne_zero⟩
  have hs := logUpExplicitWordVerifier_sound (coinWidth n) (inst n) (hp n) (hbad n) (P n)
  have hsub_cast : ((((inst n).witness.map (Nat.cast : ℕ → ZMod (inst n).modulus)).toFinset ∪
      ((inst n).table.map (Nat.cast : ℕ → ZMod (inst n).modulus)).toFinset).card - 1 : ℕ) =
      ((((inst n).witness.map (Nat.cast : ℕ → ZMod (inst n).modulus)).toFinset ∪
        ((inst n).table.map (Nat.cast : ℕ → ZMod (inst n).modulus)).toFinset).card : ℝ≥0∞) - 1 := by
    cases (((inst n).witness.map (Nat.cast : ℕ → ZMod (inst n).modulus)).toFinset ∪
      ((inst n).table.map (Nat.cast : ℕ → ZMod (inst n).modulus)).toFinset).card <;> simp
  rw [← hsub_cast] at hs
  rw [succProbability_logUpExplicitWordGame]
  ennreal_to_nnreal using hs

/-- Explicit non-vacuity `< 1` regime threshold for word-level soundness and completeness errors:
whenever `D < q` and `q ^ 2 < 2 ^ coinWidth`, `(D : ℝ≥0) / q + q / 2 ^ coinWidth < 1`. -/
theorem wordError_lt_one {D q coinWidth : ℕ} (hD : D < q)
    (hwidth : q ^ 2 < 2 ^ coinWidth) :
    (D : ℝ≥0) / (q : ℝ≥0) + (q : ℝ≥0) / 2 ^ coinWidth < 1 := by
  have hq : 0 < q := by omega
  have hlt_real : ((D : ℝ) / q + q / 2 ^ coinWidth) < 1 := by
    have h1 : (D : ℝ) / q ≤ ((q - 1 : ℕ) : ℝ) / q := by
      gcongr
      omega
    have h2 : (q : ℝ) / 2 ^ coinWidth < (1 : ℝ) / q := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast (show q * q < 2 ^ coinWidth by simpa [sq] using hwidth)
    have hnum : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by
      exact_mod_cast (by omega : q - 1 + 1 = q)
    have hsub : ((q - 1 : ℕ) : ℝ) / q + 1 / q = 1 := by
      rw [← add_div, hnum, div_self (Nat.cast_ne_zero.mpr hq.ne')]
    linarith
  exact_mod_cast hlt_real

/-- `defaultCoinWidth q` automatically keeps `(D : ℝ≥0) / q + q / 2 ^ defaultCoinWidth q < 1`
for every `D < q`. -/
theorem wordError_defaultCoinWidth_lt_one {D q : ℕ} (hD : D < q) :
    (D : ℝ≥0) / (q : ℝ≥0) + (q : ℝ≥0) / 2 ^ defaultCoinWidth q < 1 := by
  refine wordError_lt_one hD ?_
  have hpow : q < 2 ^ q.size := Nat.lt_size_self q
  calc q ^ 2 = q * q := sq q
    _ < 2 ^ q.size * 2 ^ q.size := Nat.mul_lt_mul_of_lt_of_lt hpow hpow
    _ = 2 ^ (2 * q.size) := by rw [← pow_add, two_mul]
    _ < 2 ^ defaultCoinWidth q := by
        unfold defaultCoinWidth
        exact Nat.pow_lt_pow_right (by decide) (by omega)

/-! ### Concrete adaptive lazy-ROM explicit-check games, `< 1` regimes, and asymptotic recovery -/

/-- Family of adaptive probabilistic adversaries for the explicit-input Fiat-Shamir
multiset-product identity check in the lazy random-oracle model. -/
abbrev FSGrandProdExplicitAdversary (q : ℕ → ℕ) : Type :=
  ∀ n, ProbOracleComp (fun _ : FSGrandProdExplicitQuery (q n) => ZMod (q n))
    (FSGrandProdExplicitQuery (q n))

/-- Family of adaptive probabilistic adversaries for the explicit-input Fiat-Shamir
logarithmic-derivative identity check in the lazy random-oracle model. -/
abbrev FSLogUpExplicitAdversary (q : ℕ → ℕ) : Type :=
  ∀ n, ProbOracleComp (fun _ : FSLogUpExplicitQuery (q n) => ZMod (q n))
    (FSLogUpExplicitQuery (q n))

/-- Lazy random-oracle explicit-input Fiat-Shamir multiset-product soundness `Game` at parameter
`n` (falls short of a committed grand-product argument; zero proof argument). -/
@[expose] noncomputable def fsGrandProdExplicitROMGame (q D : ℕ → ℕ) [∀ n, NeZero (q n)]
    (P : FSGrandProdExplicitAdversary q) (n : ℕ) : Game :=
  (ProbOracleComp.runWith
    (memoize fun _ : FSGrandProdExplicitQuery (q n) => PMF.uniformOfFintype (ZMod (q n)))
    (fsGrandProdExplicitCheckGame (q n) (D n) (P n)) []).map Prod.fst

/-- Lazy random-oracle explicit-input Fiat-Shamir logarithmic-derivative soundness `Game` at
parameter `n` (falls short of Fiat-Shamir compiled Haböck LogUp PIOP security). -/
@[expose] noncomputable def fsLogUpExplicitROMGame (q S : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (P : FSLogUpExplicitAdversary q) (n : ℕ) : Game :=
  (ProbOracleComp.runWith
    (memoize fun _ : FSLogUpExplicitQuery (q n) => PMF.uniformOfFintype (ZMod (q n)))
    (fsLogUpExplicitCheckGame (q n) (S n) (P n)) []).map Prod.fst

/-- Concrete adaptive lazy-ROM soundness for the explicit-input Fiat-Shamir multiset-product
check, packaged as `Game.SuccWithin` over `Q`-query adversaries (falls short of committed
grand-product argument security). -/
theorem succWithin_fsGrandProdExplicitROMGame (q D : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] :
    Game.SuccWithin (fsGrandProdExplicitROMGame q D) (fun n Q P => (P n).IsQueryBounded Q)
      (fun n Q => ((Q + 1 : ℕ) : ℝ≥0) * ((D n : ℝ≥0) / (q n : ℝ≥0))) := by
  intro n Q P hQ
  have : NeZero (q n) := ⟨(Fact.out : Nat.Prime (q n)).ne_zero⟩
  have hs := fsGrandProdExplicitCheck_sound_rom_le (q n) (D n) hQ
  rw [fsGrandProdExplicitROMGame, Game.succProbability_map_eq_toOuterMeasure]
  ennreal_to_nnreal [Nat.cast_add, Nat.cast_one] using hs

/-- Concrete adaptive lazy-ROM soundness for the explicit-input Fiat-Shamir logarithmic-derivative
check, packaged as `Game.SuccWithin` over `Q`-query adversaries (falls short of Fiat-Shamir
compiled Haböck LogUp PIOP security). -/
theorem succWithin_fsLogUpExplicitROMGame (q S : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))] :
    Game.SuccWithin (fsLogUpExplicitROMGame q S) (fun n Q P => (P n).IsQueryBounded Q)
      (fun n Q => ((Q + 1 : ℕ) : ℝ≥0) * (((S n - 1 : ℕ) : ℝ≥0) / (q n : ℝ≥0))) := by
  intro n Q P hQ
  have : NeZero (q n) := ⟨(Fact.out : Nat.Prime (q n)).ne_zero⟩
  have hs := fsLogUpExplicitCheck_sound_rom_le (q n) (S n) hQ
  have hsub : (((S n - 1 : ℕ) : ℝ≥0∞)) = (S n : ℝ≥0∞) - 1 := by
    cases S n <;> simp
  rw [← hsub] at hs
  rw [fsLogUpExplicitROMGame, Game.succProbability_map_eq_toOuterMeasure]
  ennreal_to_nnreal [Nat.cast_add, Nat.cast_one] using hs

/-- Asymptotic `Game.Indistinguishable` soundness recovery for the explicit-input game
`fsGrandProdExplicitROMGame` over all polynomially query-bounded adaptive adversaries when
`(D n : ℝ≥0) / q n` is negligible (falls short of committed grand-product argument security). -/
theorem indistinguishable_fsGrandProdExplicitROMGame (q D : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (hneg : Negligible fun n => (D n : ℝ≥0) / (q n : ℝ≥0)) :
    Game.Indistinguishable (fsGrandProdExplicitROMGame q D) (fun _ _ => _root_.PMF.pure false)
      (fun P => ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n, (P n).IsQueryBounded (Q n)) := by
  refine (succWithin_fsGrandProdExplicitROMGame q D).indistinguishable_pure_false
    PolynomiallyBounded (fun P ⟨Q, hQ, hbound⟩ => ⟨Q, hQ, hbound⟩) fun Q hQ => ?_
  have hQ1 : PolynomiallyBounded fun n => Q n + 1 := hQ.add (PolynomiallyBounded.const 1)
  simpa only [Nat.cast_add, Nat.cast_one] using hneg.polynomiallyBounded_mul hQ1

/-- Asymptotic `Game.Indistinguishable` soundness recovery for the explicit-input game
`fsLogUpExplicitROMGame` over all polynomially query-bounded adaptive adversaries when
`((S n - 1 : ℕ) : ℝ≥0) / q n` is negligible (falls short of Fiat-Shamir compiled Haböck LogUp
PIOP security). -/
theorem indistinguishable_fsLogUpExplicitROMGame (q S : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    (hneg : Negligible fun n => ((S n - 1 : ℕ) : ℝ≥0) / (q n : ℝ≥0)) :
    Game.Indistinguishable (fsLogUpExplicitROMGame q S) (fun _ _ => _root_.PMF.pure false)
      (fun P => ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n, (P n).IsQueryBounded (Q n)) := by
  refine (succWithin_fsLogUpExplicitROMGame q S).indistinguishable_pure_false
    PolynomiallyBounded (fun P ⟨Q, hQ, hbound⟩ => ⟨Q, hQ, hbound⟩) fun Q hQ => ?_
  have hQ1 : PolynomiallyBounded fun n => Q n + 1 := hQ.add (PolynomiallyBounded.const 1)
  simpa only [Nat.cast_add, Nat.cast_one] using hneg.polynomiallyBounded_mul hQ1

/-! ### Adaptive multi-query Fiat–Shamir ROM sharpness and lower bounds -/

-- Shared adaptive `k`-query random-oracle grinding loop: queries `keyFn idx`, stops early if the
-- oracle response hits `hit idx`, and otherwise advances to `idx + 1`.
private def fsGrindLoop {Query : Type} (q : ℕ) (keyFn : ℕ → Query) (hit : ℕ → ZMod q) :
    ℕ → ℕ → ProbOracleComp (fun _ : Query => ZMod q) Query
  | 0, idx => pure (keyFn idx)
  | k + 1, idx => do
    let key := keyFn idx
    let γ ← ProbOracleComp.query key
    if γ = hit idx then return key else fsGrindLoop q keyFn hit k (idx + 1)

private theorem isQueryBounded_fsGrindLoop {Query : Type} (q : ℕ) (keyFn : ℕ → Query)
    (hit : ℕ → ZMod q) :
    ∀ k idx, (fsGrindLoop q keyFn hit k idx).IsQueryBounded k
  | 0, idx => .pure (keyFn idx) 0
  | k + 1, idx => by
    simp only [fsGrindLoop]
    refine ((OracleComp.IsCostBounded.query (spec := _)
      (cost := Sum.elim (fun _ => 0) (fun _ => 1)) (.inr (keyFn idx))).bind_on_support
        (n := 1) (m := k) fun γ _ => ?_).mono (by simp [Nat.add_comm])
    split_ifs
    · exact (OracleComp.IsCostBounded.pure (keyFn idx) 0).mono (Nat.zero_le k)
    · exact isQueryBounded_fsGrindLoop q keyFn hit k (idx + 1)

private theorem toOuterMeasure_uniform_ne {q : ℕ} [NeZero q] (x : ZMod q) :
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {v : ZMod q | v ≠ x} =
      ((q - 1 : ℕ) : ℝ≥0∞) / q := by
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype, ZMod.card, div_eq_mul_inv,
    show Finset.univ.filter (· ∈ {v : ZMod q | v ≠ x}) = Finset.univ.erase x by ext; simp,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

private theorem runWith_fsGrindLoop_apply_false {Query : Type} [BEq Query] [LawfulBEq Query]
    (q : ℕ) [NeZero q] (keyFn : ℕ → Query) (hit : ℕ → ZMod q)
    (condb : Query → Bool) (check : Query → ZMod q → Bool)
    (hcond : ∀ idx, condb (keyFn idx) = true)
    (hcheck : ∀ idx v, check (keyFn idx) v = true ↔ v = hit idx) :
    ∀ k idx (cache : List (Query × ZMod q)),
      (∀ j, idx ≤ j → j ≤ idx + k → cache.lookup (keyFn j) = none) →
      (∀ j₁ j₂, idx ≤ j₁ → j₁ < j₂ → j₂ ≤ idx + k → keyFn j₁ ≠ keyFn j₂) →
      (ProbOracleComp.runWith (memoize fun _ : Query => PMF.uniformOfFintype (ZMod q))
        (do
          let key ← fsGrindLoop q keyFn hit k idx
          let v ← ProbOracleComp.query key
          return condb key && check key v) cache).toOuterMeasure {r | r.1 = false} =
        (((q - 1 : ℕ) : ℝ≥0∞) / q) ^ (k + 1)
  | 0, idx, cache, hfresh, _ => by
    have hlu : cache.lookup (keyFn idx) = none := hfresh idx le_rfl le_rfl
    simp only [fsGrindLoop, pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, memoize_of_none _ _ _ hlu, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, _root_.PMF.bind_bind, _root_.PMF.pure_bind,
      PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq,
      hcond idx, Bool.true_and]
    rw [← toOuterMeasure_uniform_ne (hit idx), pow_one, PMF.toOuterMeasure_apply]
    refine tsum_congr fun v => ?_
    by_cases hv : v = hit idx
    · subst hv
      simp [(hcheck idx (hit idx)).mpr rfl]
    · simp [hv, Bool.eq_false_iff.mpr fun h => hv ((hcheck idx v).mp h)]
  | k + 1, idx, cache, hfresh, hinj => by
    have hlu : cache.lookup (keyFn idx) = none := hfresh idx le_rfl (by omega)
    have hfresh' : ∀ γ j, idx + 1 ≤ j → j ≤ idx + 1 + k →
        ((keyFn idx, γ) :: cache).lookup (keyFn j) = none := fun γ j hj1 hj2 => by
      have hbeq : (keyFn j == keyFn idx) = false :=
        beq_false_of_ne (hinj idx j le_rfl (by omega) (by omega)).symm
      simpa [List.lookup, hbeq] using hfresh j (by omega) (by omega)
    trans ∑' γ : ZMod q, (PMF.uniformOfFintype (ZMod q)) γ *
        if γ = hit idx then 0 else (((q - 1 : ℕ) : ℝ≥0∞) / q) ^ (k + 1)
    · rw [show ProbOracleComp.runWith (memoize fun _ : Query => PMF.uniformOfFintype (ZMod q))
          (do
            let key ← fsGrindLoop q keyFn hit (k + 1) idx
            let v ← ProbOracleComp.query key
            return condb key && check key v) cache =
          (PMF.uniformOfFintype (ZMod q)).bind fun γ =>
            ProbOracleComp.runWith (memoize fun _ : Query => PMF.uniformOfFintype (ZMod q))
              (do
                let key ← if γ = hit idx then pure (keyFn idx)
                  else fsGrindLoop q keyFn hit k (idx + 1)
                let v ← ProbOracleComp.query key
                return condb key && check key v) ((keyFn idx, γ) :: cache) from by
        simp only [fsGrindLoop, bind_assoc, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, memoize_of_none _ _ _ hlu, PMF.monad_bind_eq_bind,
          PMF.monad_pure_eq_pure, _root_.PMF.bind_bind, _root_.PMF.pure_bind]
        refine congrArg _ (funext fun γ => ?_)
        split_ifs <;> simp only [pure_bind, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_pure, ProbOracleComp.runWith_query, _root_.PMF.pure_bind],
        PMF.toOuterMeasure_bind_apply]
      refine tsum_congr fun γ => congrArg (_ * ·) ?_
      by_cases hγ : γ = hit idx
      · have hc := (hcheck idx (hit idx)).mpr rfl
        simp [hγ, hcond idx, memoize_of_some _ _ _ _ List.lookup_cons_self, hc]
      · simp only [hγ, ↓reduceIte]
        exact runWith_fsGrindLoop_apply_false q keyFn hit condb check hcond hcheck k (idx + 1)
          ((keyFn idx, γ) :: cache) (hfresh' γ) fun j₁ j₂ hj1 hj12 hj2 =>
            hinj j₁ j₂ (by omega) hj12 (by omega)
    · have hconst : (∑' γ : ZMod q, (PMF.uniformOfFintype (ZMod q)) γ *
          if γ = hit idx then 0 else (((q - 1 : ℕ) : ℝ≥0∞) / q) ^ (k + 1)) =
          (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {γ : ZMod q | γ ≠ hit idx} *
            (((q - 1 : ℕ) : ℝ≥0∞) / q) ^ (k + 1) := by
        rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun γ => by by_cases hγ : γ = hit idx <;> simp [hγ]
      rw [hconst, toOuterMeasure_uniform_ne, ← pow_succ']

private theorem succProbability_runWith_fsGrindLoop {Query : Type} [BEq Query] [LawfulBEq Query]
    (q Q : ℕ) [NeZero q] (keyFn : ℕ → Query) (hit : ℕ → ZMod q)
    (condb : Query → Bool) (check : Query → ZMod q → Bool)
    (hcond : ∀ idx, condb (keyFn idx) = true)
    (hcheck : ∀ idx v, check (keyFn idx) v = true ↔ v = hit idx)
    (hinj : ∀ j₁ j₂, j₁ < j₂ → j₂ ≤ Q → keyFn j₁ ≠ keyFn j₂) :
    Game.succProbability
        ((ProbOracleComp.runWith (memoize fun _ : Query => PMF.uniformOfFintype (ZMod q))
          (do
            let key ← fsGrindLoop q keyFn hit Q 0
            let v ← ProbOracleComp.query key
            return condb key && check key v) []).map Prod.fst) =
      1 - (1 - 1 / (q : ℝ≥0)) ^ (Q + 1) := by
  let μ := ProbOracleComp.runWith (memoize fun _ : Query => PMF.uniformOfFintype (ZMod q))
    (do
      let key ← fsGrindLoop q keyFn hit Q 0
      let v ← ProbOracleComp.query key
      return condb key && check key v) []
  have hfalse : (μ.map Prod.fst) false = (((q - 1 : ℕ) : ℝ≥0∞) / q) ^ (Q + 1) := by
    rw [Probability.PMF.map_apply_eq_toOuterMeasure]
    exact runWith_fsGrindLoop_apply_false q keyFn hit condb check hcond hcheck Q 0 []
      (fun _ _ _ => rfl) fun j₁ j₂ _ hj12 hj2 =>
        hinj j₁ j₂ hj12 (by simpa only [Nat.zero_add] using hj2)
  have htrue : (μ.map Prod.fst) true = 1 - (((q - 1 : ℕ) : ℝ≥0∞) / q) ^ (Q + 1) := by
    have hsum : (μ.map Prod.fst) true + (μ.map Prod.fst) false = 1 := by
      rw [add_comm]
      simpa only [tsum_bool] using PMF.tsum_coe (μ.map Prod.fst)
    rw [← hfalse]
    exact (ENNReal.add_sub_cancel_right (_root_.PMF.apply_ne_top _ false)).symm.trans
      (congrArg (· - _) hsum)
  have hq : 0 < q := NeZero.pos q
  have hqsub : ((q - 1 : ℕ) : ℝ≥0) / (q : ℝ≥0) = 1 - 1 / (q : ℝ≥0) := by
    have h1 : (1 : ℝ≥0) / (q : ℝ≥0) ≤ 1 := div_le_self zero_le (by exact_mod_cast hq)
    rw [← NNReal.coe_inj, NNReal.coe_sub h1, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast,
      NNReal.coe_div, NNReal.coe_natCast, Nat.cast_sub hq, Nat.cast_one, sub_div,
      div_self (Nat.cast_ne_zero.mpr hq.ne')]
    simp
  have hcoe : 1 - (((q - 1 : ℕ) : ℝ≥0∞) / q) ^ (Q + 1) =
      ((1 - (1 - 1 / (q : ℝ≥0)) ^ (Q + 1) : ℝ≥0) : ℝ≥0∞) := by
    rw [← hqsub, ENNReal.coe_sub, ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_div (Nat.cast_ne_zero.mpr hq.ne')]
    simp
  rw [Game.succProbability, htrue, hcoe, ENNReal.toNNReal_coe]

/-- Explicit `Q`-query adaptive grinding adversary against `fsGrandProdExplicitCheckGame`: tries
`([0], []), …, ([Q - 1], [])` and stops as soon as `γ + idx = 1`, else outputs `([Q], [])`. -/
def fsGrandProdExplicitGrindAdv (q Q : ℕ) :
    ProbOracleComp (fun _ : FSGrandProdExplicitQuery q => ZMod q) (FSGrandProdExplicitQuery q) :=
  fsGrindLoop q (fun idx => ([(idx : ZMod q)], [])) (fun idx => 1 - (idx : ZMod q)) Q 0

/-- `fsGrandProdExplicitGrindAdv q Q` makes at most `Q` random-oracle queries. -/
theorem isQueryBounded_fsGrandProdExplicitGrindAdv (q Q : ℕ) :
    (fsGrandProdExplicitGrindAdv q Q).IsQueryBounded Q :=
  isQueryBounded_fsGrindLoop q _ _ Q 0

/-- **Exact adaptive multi-query sharpness for `fsGrandProdExplicitROMGame`:** when `1 ≤ D` and
`Q + 1 ≤ q`, `fsGrandProdExplicitGrindAdv q Q` wins with probability `1 - (1 - 1 / q) ^ (Q + 1)`
(matching `1 / q` with equality at `Q = 0, D = 1`). -/
theorem succProbability_fsGrandProdExplicitROMGame_grind (q D Q : ℕ) [NeZero q] (hD : 1 ≤ D)
    (hQ : Q + 1 ≤ q) :
    Game.succProbability (fsGrandProdExplicitROMGame (fun _ => q) (fun _ => D)
        (fun _ => fsGrandProdExplicitGrindAdv q Q) 0) =
      1 - (1 - 1 / (q : ℝ≥0)) ^ (Q + 1) := by
  let keyFn : ℕ → FSGrandProdExplicitQuery q := fun idx => ([(idx : ZMod q)], [])
  let hit : ℕ → ZMod q := fun idx => 1 - (idx : ZMod q)
  let condb : FSGrandProdExplicitQuery q → Bool := fun ab =>
    open Classical in
    decide (Multiset.ofList ab.1 ≠ Multiset.ofList ab.2 ∧ max ab.1.length ab.2.length ≤ D)
  let check : FSGrandProdExplicitQuery q → ZMod q → Bool := fun ab γ =>
    open Classical in decide ((ab.1.map (γ + ·)).prod = (ab.2.map (γ + ·)).prod)
  have heq : fsGrandProdExplicitCheckGame q D (fsGrandProdExplicitGrindAdv q Q) = (do
      let key ← fsGrindLoop q keyFn hit Q 0
      let v ← ProbOracleComp.query key
      return condb key && check key v) := by
    simp only [fsGrandProdExplicitCheckGame, fsGrandProdExplicitCheckROM,
      fsGrandProdExplicitGrindAdv, condb, check, bind_assoc, pure_bind]
    rfl
  rw [fsGrandProdExplicitROMGame, heq]
  refine succProbability_runWith_fsGrindLoop q Q keyFn hit condb check ?_ ?_ ?_
  · intro idx
    refine decide_eq_true ⟨?_, by simp [keyFn, hD]⟩
    intro hmult
    have hc := congrArg Multiset.card hmult
    simp [keyFn] at hc
  · intro idx γ
    simp only [check, keyFn, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, decide_eq_true_eq, hit, eq_sub_iff_add_eq]
  · intro j₁ j₂ hj12 hj2 hkey
    have hcast : ((j₁ : ℕ) : ZMod q) = ((j₂ : ℕ) : ZMod q) :=
      List.head_eq_of_cons_eq (Prod.ext_iff.mp hkey).1
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega

/-- Concrete `Q`-query sharpness refutation for `fsGrandProdExplicitROMGame`: no `Game.SuccWithin`
bound strictly below `1 - (1 - 1 / q n₀) ^ (Q + 1)` can hold when `1 ≤ D n₀` and `Q + 1 ≤ q n₀`.
-/
theorem not_succWithin_fsGrandProdExplicitROMGame_of_lt (q D : ℕ → ℕ) [∀ n, NeZero (q n)]
    {n₀ Q : ℕ} (ε : ℕ → ℕ → ℝ≥0) (hD : 1 ≤ D n₀) (hQ : Q + 1 ≤ q n₀)
    (hε : ε n₀ Q < 1 - (1 - 1 / (q n₀ : ℝ≥0)) ^ (Q + 1)) :
    ¬ Game.SuccWithin (fsGrandProdExplicitROMGame q D)
        (fun n K P => (P n).IsQueryBounded K) ε := by
  refine Game.SuccWithin.not_of_lt n₀ Q (fun n => fsGrandProdExplicitGrindAdv (q n) Q)
    (isQueryBounded_fsGrandProdExplicitGrindAdv (q n₀) Q) ?_
  have hprob :
      Game.succProbability
          (fsGrandProdExplicitROMGame q D (fun n => fsGrandProdExplicitGrindAdv (q n) Q) n₀) =
        1 - (1 - 1 / (q n₀ : ℝ≥0)) ^ (Q + 1) :=
    succProbability_fsGrandProdExplicitROMGame_grind (q n₀) (D n₀) Q hD hQ
  simpa only [hprob] using hε

/-- Explicit `Q`-query adaptive grinding adversary against `fsLogUpExplicitCheckGame`: tries
`(([idx + 1, idx + 1], [idx]), [1])` for `idx = 0, …, Q - 1` and stops as soon as `γ = 1 - idx`.
-/
def fsLogUpExplicitGrindAdv (q Q : ℕ) :
    ProbOracleComp (fun _ : FSLogUpExplicitQuery q => ZMod q) (FSLogUpExplicitQuery q) :=
  fsGrindLoop q (fun idx => (([(idx + 1 : ZMod q), (idx + 1 : ZMod q)], [(idx : ZMod q)]), [1]))
    (fun idx => 1 - (idx : ZMod q)) Q 0

/-- `fsLogUpExplicitGrindAdv q Q` makes at most `Q` random-oracle queries. -/
theorem isQueryBounded_fsLogUpExplicitGrindAdv (q Q : ℕ) :
    (fsLogUpExplicitGrindAdv q Q).IsQueryBounded Q :=
  isQueryBounded_fsGrindLoop q _ _ Q 0

private theorem logUpExplicitCheckCond_grind_iff (q idx : ℕ) [Fact (Nat.Prime q)] (hq : 3 ≤ q)
    (γ : ZMod q) :
    logUpExplicitCheckCond q [(idx + 1 : ZMod q), (idx + 1 : ZMod q)] [(idx : ZMod q)] [1] γ ↔
      γ = 1 - (idx : ZMod q) := by
  have h2ne : (2 : ZMod q) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)))
      (by omega)
  constructor
  · intro h
    rcases h with ⟨-, -, -, -, hnp1, hnp0, heq⟩
    have heq' : 2 * (γ + (idx + 1 : ZMod q))⁻¹ = (γ + (idx : ZMod q))⁻¹ := by
      rw [two_mul]
      simpa [Protocols.LogUp.logUpWitnessEval, Protocols.LogUp.logUpTableEval] using heq
    field_simp [hnp1 ((idx : ZMod q) + 1) (by simp), hnp0 (idx : ZMod q) (by simp)] at heq'
    exact eq_sub_of_add_eq (by linear_combination heq')
  · rintro rfl
    refine ⟨List.nodup_singleton _, by simpa using (by omega : 2 < q), rfl,
      fun j => by simpa [Fin.eq_zero j] using (by omega : 1 < q),
      fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
        subst hx
        exact (show 1 - (idx : ZMod q) + (idx + 1 : ZMod q) = 2 by ring) ▸ h2ne,
      fun y hy => by simp_all, ?_⟩
    simp only [Protocols.LogUp.logUpWitnessEval, Protocols.LogUp.logUpTableEval, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_singleton,
      Fin.sum_univ_one, Fin.val_zero, List.getD_cons_zero, Nat.cast_one, one_mul]
    rw [show 1 - (idx : ZMod q) + (idx + 1 : ZMod q) = 2 by ring]
    change (2 : ZMod q)⁻¹ + 2⁻¹ = (1 - (idx : ZMod q) + (idx : ZMod q))⁻¹
    rw [show 1 - (idx : ZMod q) + (idx : ZMod q) = 1 by ring, ← two_mul, inv_one,
      mul_inv_cancel₀ h2ne]

/-- **Exact adaptive multi-query sharpness for `fsLogUpExplicitROMGame`:** when `Nat.Prime q`,
`3 ≤ q`, `2 ≤ S`, and `Q + 1 ≤ q`, `fsLogUpExplicitGrindAdv q Q` wins with probability
`1 - (1 - 1 / q) ^ (Q + 1)` (matching `1 / q` with equality at `Q = 0, S = 2`). -/
theorem succProbability_fsLogUpExplicitROMGame_grind (q S Q : ℕ) [Fact (Nat.Prime q)]
    (hq : 3 ≤ q) (hS : 2 ≤ S) (hQ : Q + 1 ≤ q) :
    Game.succProbability (fsLogUpExplicitROMGame (fun _ => q) (fun _ => S)
        (fun _ => fsLogUpExplicitGrindAdv q Q) 0) =
      1 - (1 - 1 / (q : ℝ≥0)) ^ (Q + 1) := by
  classical
  let keyFn : ℕ → FSLogUpExplicitQuery q :=
    fun idx => (([(idx + 1 : ZMod q), (idx + 1 : ZMod q)], [(idx : ZMod q)]), [1])
  let condb : FSLogUpExplicitQuery q → Bool := fun ftm =>
    decide (¬ (ftm.1.2.Nodup ∧ ftm.1.1.length < q ∧ ∀ x ∈ ftm.1.1, x ∈ ftm.1.2) ∧
      (ftm.1.1.toFinset ∪ ftm.1.2.toFinset).card ≤ S)
  let check : FSLogUpExplicitQuery q → ZMod q → Bool := fun ftm β =>
    decide (logUpExplicitCheckCond q ftm.1.1 ftm.1.2 ftm.2 β)
  have heq : fsLogUpExplicitCheckGame q S (fsLogUpExplicitGrindAdv q Q) = (do
      let key ← fsGrindLoop q keyFn (fun idx => 1 - (idx : ZMod q)) Q 0
      let v ← ProbOracleComp.query key
      return condb key && check key v) := by
    simp only [fsLogUpExplicitCheckGame, fsLogUpExplicitCheckROM, fsLogUpExplicitGrindAdv, condb,
      check, bind_assoc, pure_bind]
    rfl
  rw [fsLogUpExplicitROMGame, heq]
  refine succProbability_runWith_fsGrindLoop q Q keyFn (fun idx => 1 - (idx : ZMod q)) condb
    check ?_ ?_ ?_
  · intro idx
    refine decide_eq_true ⟨fun h => ?_, ?_⟩
    · have hmem : (idx + 1 : ZMod q) = (idx : ZMod q) := by
        simpa [keyFn] using h.2.2 (idx + 1 : ZMod q) (by simp [keyFn])
      exact one_ne_zero (by linear_combination hmem)
    · have hsub : ((keyFn idx).1.1.toFinset ∪ (keyFn idx).1.2.toFinset) ⊆
          {(idx + 1 : ZMod q), (idx : ZMod q)} := fun x hx => by
        simpa [keyFn] using hx
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans hS)
  · intro idx γ
    simpa only [check, decide_eq_true_eq] using logUpExplicitCheckCond_grind_iff q idx hq γ
  · intro j₁ j₂ hj12 hj2 hkey
    have hv := congrArg ZMod.val
      (List.head_eq_of_cons_eq (Prod.ext_iff.mp (Prod.ext_iff.mp hkey).1).2)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega

/-- Concrete `Q`-query sharpness refutation for `fsLogUpExplicitROMGame`: no `Game.SuccWithin`
bound strictly below `1 - (1 - 1 / q n₀) ^ (Q + 1)` can hold when `Nat.Prime (q n₀)`, `3 ≤ q n₀`,
`2 ≤ S n₀`, and `Q + 1 ≤ q n₀`. -/
theorem not_succWithin_fsLogUpExplicitROMGame_of_lt (q S : ℕ → ℕ) [∀ n, Fact (Nat.Prime (q n))]
    {n₀ Q : ℕ} (ε : ℕ → ℕ → ℝ≥0) (hq : 3 ≤ q n₀) (hS : 2 ≤ S n₀) (hQ : Q + 1 ≤ q n₀)
    (hε : ε n₀ Q < 1 - (1 - 1 / (q n₀ : ℝ≥0)) ^ (Q + 1)) :
    ¬ Game.SuccWithin (fsLogUpExplicitROMGame q S)
        (fun n K P => (P n).IsQueryBounded K) ε := by
  refine Game.SuccWithin.not_of_lt n₀ Q (fun n => fsLogUpExplicitGrindAdv (q n) Q)
    (isQueryBounded_fsLogUpExplicitGrindAdv (q n₀) Q) ?_
  have hprob :
      Game.succProbability
          (fsLogUpExplicitROMGame q S (fun n => fsLogUpExplicitGrindAdv (q n) Q) n₀) =
        1 - (1 - 1 / (q n₀ : ℝ≥0)) ^ (Q + 1) :=
    succProbability_fsLogUpExplicitROMGame_grind (q n₀) (S n₀) Q hq hS hQ
  simpa only [hprob] using hε

/-! ### Word-level `coinWidth` and primality necessity refutations -/

/-- **Zero-coinWidth refutation (`grandProdExplicitWordGame`):** with `coinWidth = 0`,
`sampleModNat 0 q` deterministically yields challenge `0`, so the invalid prime-modulus instance
`⟨3, [0, 1], [0, 2]⟩` is accepted with probability `1` by `Complexity.Prover.const []`. -/
theorem not_succWithin_grandProdExplicitWordGame_of_zero_coinWidth {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → Complexity.Prover Unit) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource}
    (hw : Within n₀ r₀ (fun _ => Complexity.Prover.const [])) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (grandProdExplicitWordGame (fun _ => 0) (fun _ => ⟨3, [0, 1], [0, 2]⟩))
        Within ε := by
  refine Game.SuccWithin.not_of_lt n₀ r₀ (fun _ => Complexity.Prover.const []) hw ?_
  have h1 : Complexity.acceptProb
      (grandProdExplicitWordVerifier 0 ⟨3, [0, 1], [0, 2]⟩) (Complexity.Prover.const []) = 1 := by
    have hs : ProbComp.eval (sampleModNat 0 3) = _root_.PMF.pure 0 := by
      simp [sampleModNat, sampleBinaryNat_zero]
    have hchk : grandProdCheckWord 3 0 [0, 1] [0, 2] = true := by decide
    rw [grandProdExplicitWordVerifier, ite_eq_left_iff.mpr (fun h => absurd (by decide) h),
      acceptProb_sample_bind, hs]
    simp only [_root_.PMF.pure_apply]
    rw [tsum_eq_single 0]
    · simp [hchk, acceptProb, Prover.run_pure]
    · intro b hb
      simp [hb]
  simpa [succProbability_grandProdExplicitWordGame, h1] using hε

/-- **Zero-coinWidth refutation (`logUpExplicitWordGame`):** with `coinWidth = 0`,
`sampleModNat 0 q` deterministically yields challenge `0`, so the invalid well-formed prime-modulus
instance `⟨3, [1, 1], [2]⟩` is accepted with probability `1` by
`Complexity.Prover.const (encNatList [1])`. -/
theorem not_succWithin_logUpExplicitWordGame_of_zero_coinWidth {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → Complexity.Prover Unit) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource}
    (hw : Within n₀ r₀ (fun _ => Complexity.Prover.const (encNatList [1]))) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (logUpExplicitWordGame (fun _ => 0) (fun _ => ⟨3, [1, 1], [2]⟩))
        Within ε := by
  refine Game.SuccWithin.not_of_lt n₀ r₀
    (fun _ => Complexity.Prover.const (encNatList [1])) hw ?_
  have hp : Nat.Prime 3 := by decide
  have h1ne : (0 : ZMod 3) + (1 : ℕ) ≠ 0 := by decide
  have h2ne : (0 : ZMod 3) + (2 : ℕ) ≠ 0 := by decide
  have h2inv : (2 : ZMod 3)⁻¹ = 2 := ZMod.inv_eq_of_mul_eq_one 3 2 2 (by decide)
  have : Fact (Nat.Prime 3) := ⟨hp⟩
  have hchk : logUpFracCheckWord 3 0 [1, 1] [2] [1] = true := by
    refine (logUpFracCheckWord_iff hp (by decide : [1].length = [2].length)).mpr
      ⟨fun x hx => ?_, fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact h1ne
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact h1ne
        · cases hx
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact h2ne
      · cases hy
    · have hl : Protocols.LogUp.logUpWitnessEval ([1, 1].map (Nat.cast : ℕ → ZMod 3)) 0 = 2 := by
        simp only [Protocols.LogUp.logUpWitnessEval, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Nat.cast_one, zero_add, add_zero, inv_one]
        rfl
      have hr : Protocols.LogUp.logUpTableEval ([2].map (Nat.cast : ℕ → ZMod 3))
          (fun j => [1].getD j.val 0) 0 = 2 := by
        change (∑ j : Fin 1, _) = 2
        rw [Fin.sum_univ_one]
        change (1 : ZMod 3) * ((0 : ZMod 3) + (2 : ℕ))⁻¹ = 2
        rw [one_mul, show ((0 : ZMod 3) + (2 : ℕ)) = 2 by rfl, h2inv]
      exact hl.trans hr.symm
  have hwf : logUpWellFormedWord ⟨3, [1, 1], [2]⟩ = true := by decide
  have hlim : (encNatList [1]).length ≤ multListLimit 3 [2] := by decide
  have hadm : logUpMultsAdmissibleWord 3 [2] [1] = true := by decide
  have h1 : Complexity.acceptProb (logUpExplicitWordVerifier 0 ⟨3, [1, 1], [2]⟩)
      (Complexity.Prover.const (encNatList [1])) = 1 := by
    have hs : ProbComp.eval (sampleModNat 0 3) = _root_.PMF.pure 0 := by
      simp [sampleModNat, sampleBinaryNat_zero]
    simp only [logUpExplicitWordVerifier, hwf, ↓reduceIte, acceptProb, Prover.run_bind,
      Prover.run_map, Prover.run_query, Prover.const, Prover.stateless, StateT.run,
      _root_.PMF.pure_bind, _root_.PMF.bind_map, Function.comp_def, Prod.map_apply, id_eq]
    rw [List.take_of_length_le hlim, decodeMultsWord_encList]
    simp only [hadm, ↓reduceIte]
    change Complexity.acceptProb _ (Complexity.Prover.const (encNatList [1])) = 1
    rw [acceptProb_sample_bind, hs]
    simp only [_root_.PMF.pure_apply]
    rw [tsum_eq_single 0]
    · simp [hchk, acceptProb, Prover.run_pure]
    · intro b hb
      simp [hb]
  rw [succProbability_logUpExplicitWordGame, h1]
  simpa using hε

private theorem sampleModNat_8_four_point_exceeds {coinWidth : ℕ} (S : Finset (ZMod 8))
    (hcard : S.card = 4) {r : List Bool} {check : ℕ → Bool}
    (hchk : ∀ γ : ℕ, (γ : ZMod 8) ∈ S → check γ = true) {bound : ℝ≥0}
    (hbound : bound + (8 : ℝ≥0) / 2 ^ coinWidth < 1 / 2) :
    bound + (8 : ℝ≥0) / 2 ^ coinWidth <
      (Complexity.acceptProb
        (ProbOracleComp.sample (sampleModNat coinWidth 8) >>= fun γ => return check γ :
          FunctionOracleComp Unit Bool)
        (Complexity.Prover.const r)).toNNReal := by
  have hw3 : 3 ≤ coinWidth := by
    by_contra hlt
    have hlt' : coinWidth < 3 := Nat.lt_of_not_ge hlt
    have hreal : (bound : ℝ) + (8 : ℝ) / 2 ^ coinWidth < 1 / 2 := by exact_mod_cast hbound
    have h0 : (0 : ℝ) ≤ bound := bound.coe_nonneg
    interval_cases coinWidth <;> norm_num at hreal <;> linarith
  set p := Complexity.acceptProb
    (ProbOracleComp.sample (sampleModNat coinWidth 8) >>= fun γ => return check γ :
      FunctionOracleComp Unit Bool)
    (Complexity.Prover.const r)
  have hdist0 :
      dist ((ProbComp.eval (sampleModNat coinWidth 8)).map (Nat.cast : ℕ → ZMod 8))
        (PMF.uniformOfFintype (ZMod 8)) = 0 := by
    refine le_antisymm ?_ dist_nonneg
    have hcomp :
        ((ProbComp.eval (sampleModNat coinWidth 8)).map (Nat.cast : ℕ → ZMod 8)) =
          (PMF.uniformOfFintype (Fin (2 ^ coinWidth))).map fun x => (x.val : ZMod 8) := by
      rw [eval_sampleModNat, _root_.PMF.map_comp]
      congr 1
      ext x
      exact ZMod.natCast_mod x.val 8
    have hdvd : 8 ∣ 2 ^ coinWidth :=
      dvd_trans (by decide : 8 ∣ 2 ^ 3) (Nat.pow_dvd_pow 2 hw3)
    have hle := PMF.dist_map_natCast_uniformOfFintype_le (2 ^ coinWidth) 8
    rwa [Nat.mod_eq_zero_of_dvd hdvd, Nat.cast_zero, zero_div, ← hcomp] at hle
  have hlaw : ((ProbComp.eval (sampleModNat coinWidth 8)).map (Nat.cast : ℕ → ZMod 8)) =
      PMF.uniformOfFintype (ZMod 8) := dist_eq_zero.mp hdist0
  have hev : (1 / 2 : ℝ≥0∞) ≤ p := by
    have hunif : (PMF.uniformOfFintype (ZMod 8)).toOuterMeasure (S : Set (ZMod 8)) = 1 / 2 := by
      rw [Probability.PMF.toOuterMeasure_uniformOfFintype, ZMod.card,
        show Finset.univ.filter (· ∈ (S : Set (ZMod 8))) = S by ext x; simp, hcard,
        ← div_eq_mul_inv,
        show ((4 : ℕ) : ℝ≥0∞) / ((8 : ℕ) : ℝ≥0∞) = (4 * 1 : ℝ≥0∞) / (4 * 2) by norm_num,
        ENNReal.mul_div_mul_left 1 2 (by norm_num) (by norm_num), one_div]
    rw [← hunif, ← hlaw]
    dsimp only [p]
    rw [acceptProb_sample_bind, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun γ => ?_
    by_cases hmem : (γ : ZMod 8) ∈ S
    · simp [hmem, hchk γ hmem, acceptProb, Prover.run_pure]
    · simp only [Set.mem_preimage, Finset.mem_coe, hmem, not_false_eq_true,
        Set.indicator_of_notMem, zero_le]
  have hp_top : p ≠ ⊤ := _root_.PMF.apply_ne_top _ true
  have hhalf_le : (1 / 2 : ℝ≥0) ≤ p.toNNReal := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hp_top]
    simpa using hev
  exact hbound.trans_le hhalf_le

private theorem grandProdCheckWord_composite8_even :
    ∀ γ : ZMod 8, γ ∈ ({0, 2, 4, 6} : Finset (ZMod 8)) →
      grandProdCheckWord 8 γ.val [0, 4] [0, 0] = true := by
  decide

/-- **Primality necessity (`grandProdExplicitWordVerifier`):** over composite modulus `8`, the
invalid instance `⟨8, [0, 4], [0, 0]⟩` (`max |left| |right| = 2`) matches `grandProdCheckWord` on
all `4` even residues `{0, 2, 4, 6}` modulo `8`, so for every `coinWidth ≥ 6` its acceptance
probability (`1 / 2`) strictly exceeds the prime-modulus soundness bound
`2 / 8 + 8 / 2 ^ coinWidth`. -/
theorem grandProdExplicitWordVerifier_composite_exceeds_prime_bound {coinWidth : ℕ}
    (hw : 6 ≤ coinWidth) :
    ¬ GrandProdInstance.Valid ⟨8, [0, 4], [0, 0]⟩ ∧
      (2 : ℝ≥0) / 8 + (8 : ℝ≥0) / 2 ^ coinWidth <
        (Complexity.acceptProb (grandProdExplicitWordVerifier coinWidth ⟨8, [0, 4], [0, 0]⟩)
          (Complexity.Prover.const [])).toNNReal := by
  refine ⟨?_, ?_⟩
  · intro ⟨_, hmult⟩
    have hmem : (4 : ZMod 8) ∈ Multiset.ofList ([0, 4].map (Nat.cast : ℕ → ZMod 8)) := by decide
    rw [hmult] at hmem
    revert hmem
    decide
  · simp only [grandProdExplicitWordVerifier, decide_eq_true (by decide : 1 < 8), ↓reduceIte]
    refine sampleModNat_8_four_point_exceeds ({0, 2, 4, 6} : Finset (ZMod 8)) (by decide)
      (fun γ hmem => ?_) <| by
        have hpow : (64 : ℝ) ≤ 2 ^ coinWidth := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw
        have hdiv : (8 : ℝ) / 2 ^ coinWidth ≤ 8 / 64 := by gcongr
        cast_linarith
    have h0 := grandProdCheckWord_composite8_even (γ : ZMod 8) hmem
    have hmod : (γ : ZMod 8).val = γ % 8 := ZMod.val_natCast 8 γ
    have hmod_eq : grandProdCheckWord 8 (γ % 8) [0, 4] [0, 0] =
        grandProdCheckWord 8 γ [0, 4] [0, 0] := by
      simp only [grandProdCheckWord, grandProdEvalWord, List.foldl_cons, List.foldl_nil,
        Nat.add_zero]
      have h1 : ∀ a b : ℕ, (a % 8 * b) % 8 = (a * b) % 8 := fun a b => by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have h2 : ∀ a b : ℕ, (a * (b % 8 + 4)) % 8 = (a * (b + 4)) % 8 := fun a b => by
        rw [Nat.mul_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod]
      simp [h1, h2]
    rw [← hmod_eq, ← hmod]
    exact h0

private theorem mem_odd_mod8_cases {k : ℕ} (hk : (k : ZMod 8) ∈ ({1, 3, 5, 7} : Finset (ZMod 8))) :
    k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7 := by
  have hval := ZMod.val_natCast k (n := 8)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with h | h | h | h
  · left; rw [← hval, h]; rfl
  · right; left; rw [← hval, h]; rfl
  · right; right; left; rw [← hval, h]; rfl
  · right; right; right; rw [← hval, h]; rfl

private theorem modInv_mod8_eq (k : ℕ) (hk : (k : ZMod 8) ∈ ({1, 3, 5, 7} : Finset (ZMod 8))) :
    BinaryGcd.modInv (k % 8) 8 = k % 8 := by
  have hk_cases := mem_odd_mod8_cases hk
  have hcop : Nat.Coprime (k % 8) 8 := by rcases hk_cases with h | h | h | h <;> rw [h] <;> decide
  have hmul : ((k % 8 : ℕ) : ZMod 8) * (k % 8 : ℕ) = 1 := by
    rcases hk_cases with h | h | h | h <;> rw [h] <;> decide
  have hlt : k % 8 < 8 := Nat.mod_lt k (by decide)
  rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) hcop,
    ZMod.inv_eq_of_mul_eq_one 8 _ _ hmul, ZMod.val_natCast_of_lt hlt]

private theorem logUpFracCheckWord_composite8_odd (β : ℕ)
    (hβ : (β : ZMod 8) ∈ ({1, 3, 5, 7} : Finset (ZMod 8))) :
    logUpFracCheckWord 8 β [0, 0, 4, 4] [0] [4] = true := by
  have hβ4 : ((β + 4 : ℕ) : ZMod 8) ∈ ({1, 3, 5, 7} : Finset (ZMod 8)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.cast_add] at hβ ⊢
    rcases hβ with h | h | h | h <;> rw [h] <;> decide
  have hinv1 : BinaryGcd.modInv (β % 8) 8 = β % 8 := modInv_mod8_eq β hβ
  have hinv4 : BinaryGcd.modInv ((β + 4) % 8) 8 = (β + 4) % 8 := modInv_mod8_eq (β + 4) hβ4
  have hodd := mem_odd_mod8_cases hβ
  simp only [logUpFracCheckWord, logUpPoleFreeWord, logUpWitnessEvalWord, logUpTableEvalWord,
    List.all_cons, List.all_nil, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.add_zero, Nat.mod_add_mod, Bool.and_eq_true, decide_eq_true_eq,
    hinv1, hinv4, show (8 = 0) = False by decide, ↓reduceIte]
  rcases hodd with h | h | h | h <;> simp [Nat.add_mod, h]

/-- **Primality necessity (`logUpExplicitWordVerifier`):** over composite modulus `8`, the
well-formed invalid instance `⟨8, [0, 0, 4, 4], [0]⟩` (`|(fZ ∪ tZ).toFinset| = 2`) with
multiplicity `[4]` matches `logUpFracCheckWord` on all `4` odd residues `{1, 3, 5, 7}` modulo `8`,
so for every `coinWidth ≥ 5` its acceptance probability (`1 / 2`) strictly exceeds the
prime-modulus soundness bound `((2 - 1 : ℕ) : ℝ≥0) / 8 + 8 / 2 ^ coinWidth`. -/
theorem logUpExplicitWordVerifier_composite_exceeds_prime_bound {coinWidth : ℕ}
    (hw : 5 ≤ coinWidth) :
    (LogUpInstance.WellFormed ⟨8, [0, 0, 4, 4], [0]⟩ ∧
      ¬ LogUpInstance.Valid ⟨8, [0, 0, 4, 4], [0]⟩) ∧
      (((2 - 1 : ℕ) : ℝ≥0) / 8 + (8 : ℝ≥0) / 2 ^ coinWidth <
        (Complexity.acceptProb (logUpExplicitWordVerifier coinWidth ⟨8, [0, 0, 4, 4], [0]⟩)
          (Complexity.Prover.const (encNatList [4]))).toNNReal) := by
  refine ⟨⟨⟨by decide, by decide, by decide⟩, ?_⟩, ?_⟩
  · intro ⟨_, hsub⟩
    have h4 := hsub 4 (by simp)
    revert h4
    decide
  · have hwf : logUpWellFormedWord ⟨8, [0, 0, 4, 4], [0]⟩ = true := by decide
    have hlim : (encNatList [4]).length ≤ multListLimit 8 [0] := by decide
    have hadm : logUpMultsAdmissibleWord 8 [0] [4] = true := by decide
    simp only [logUpExplicitWordVerifier, hwf, ↓reduceIte, acceptProb, Prover.run_bind,
      Prover.run_map, Prover.run_query, Prover.const, Prover.stateless, StateT.run,
      _root_.PMF.pure_bind, _root_.PMF.bind_map, Function.comp_def, Prod.map_apply, id_eq]
    rw [List.take_of_length_le hlim, decodeMultsWord_encList]
    simp only [hadm, ↓reduceIte]
    change _ < (Complexity.acceptProb _ (Complexity.Prover.const (encNatList [4]))).toNNReal
    refine sampleModNat_8_four_point_exceeds ({1, 3, 5, 7} : Finset (ZMod 8)) (by decide)
      (fun β hmem => logUpFracCheckWord_composite8_odd β hmem) <| by
      have hpow : (32 : ℝ) ≤ 2 ^ coinWidth := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw
      have hdiv : (8 : ℝ) / 2 ^ coinWidth ≤ 8 / 32 := by gcongr
      simp only [Nat.reduceSub, Nat.cast_one]
      cast_linarith

end Cslib.Crypto.LogUp
