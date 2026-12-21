/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Byzantine.ObliviousCommonCoin
public import CslibFrontier.Init
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SuppCases

/-!
# Feldman–Micali Constant-Expected-Iteration Byzantine Agreement (`Protocol BA`, `n > 3 * t`)

This module formalizes **static-fault intermediate steps** toward Protocol `BA` and Theorem 4 of
[Feldman and Micali][FeldmanMicali1997] (§8.1–8.2, Definition 15 on p. 923, Protocol `BA` on
p. 924, and Theorem 4 with Claims T4-1–T4-5 on pp. 923–926), directly consuming
`Cslib.Distributed.Byzantine.ObliviousCommonCoin` (which in turn consumes `Gradecast` and
`GradedVSS`) as the downstream Byzantine agreement consumer for `#11037`. Adaptive mid-execution
corruption, the expected-polynomial-time Turing-machine clause of Theorem 4, and results-inventory
registration remain open under `#11037`.

## Source-to-Lean mapping

* **Local state (`BAState`, p. 924):** Each party maintains a working bit `val : Bool` and an
  optional irrevocable decision `decided : Option Bool`. Alive parties (`decided = none`) distribute
  `val`; dead parties (`decided = some d`) virtually distribute `d` (`effectiveBit`), matching
  Protocol `BA`'s last-bit cache `B_j` and "distribute `0`/`1` in next round and TERMINATE" rule.
* **Subprotocols `P_r`, `P_0`, `P_1` (`stepPr`, `stepP0`, `stepP1`, p. 924):** Each iteration
  (`iterStep`) runs `P_r` (1 bit-distribution round followed by an oblivious common coin `coin`),
  then `P_0` (1 bit-distribution round terminating with `false` below `t + 1`), then `P_1` (1
  bit-distribution round terminating with `true` at or above `|P| - t`).
* **State-adaptive Byzantine strategy (`BAStrategy`, `baRun`):** At iteration `r` from state `st`,
  the adversary commits `byzPr r st` *before* the iteration-`r` oblivious coin `coinStrat r st` is
  sampled (matching [FeldmanMicali1997] p. 927 Remark), while `byzP0 r st coin` and
  `byzP1 r st coin` may depend arbitrarily on the sampled coin outcome `coin`.
* **Claims T4-1–T4-5 and Theorem 4 (pp. 923–926):**
  1. `countOnes_le_add_faults` (Claim T4-1, pp. 924–925): honest tallies differ by at most
     `|F| ≤ t`.
  2. `inAgreement_stepPr`, `inAgreement_stepP0`, `inAgreement_stepP1` (Claim T4-2, p. 925):
     agreement on `b` is preserved by every subprotocol regardless of Byzantine messages or coins.
  3. `baRun_agreement`, `iterStep_decided_eq` (Claim T4-3 and Consistency, Definition 15(1),
     pp. 923, 925): whenever any honest party decides `d`, the network is in agreement on `d`, so
     every current and future honest decision equals `d`.
  4. `baRun_validity` and `expectedIterations_validity_eq_one` (Validity, Definition 15(2),
     p. 923): if all honest parties start with bit `b`, every honest party decides `b` in
     iteration 1 (staying decided at every `r ≥ 1`), with `expectedIterations = 1`.
  5. `iterStep_lucky_coin` (Claim T4-4, pp. 925–926) and
     `allHonestDecidedBit_stepP1_stepP0_of_inAgreement` (Claim T4-5, p. 926): each iteration reaches
     agreement in `P_r` with probability at least `p`, and `P_0` followed by `P_1` deterministically
     terminates every honest party in that same iteration.
  6. `baRun_not_allHonestDecided_le`, `tendsto_baRun_not_allHonestDecided`, and
     `expectedIterations_le`: non-termination probability after `r` iterations is at most
     `(1 - p) ^ r` (tending to `0` as `r → ∞` when `0 < p`), and `expectedIterations ≤ p⁻¹`
     (constant independent of `|P|` and `t`, contrasting with the deterministic `t + 1` round lower
     bound in `CslibFrontier.Computability.Distributed.Byzantine.RoundBound`).
  7. `feldmanMicaliBA_concrete` and `exists_feldmanMicaliBA_constant_expected_iterations`:
     end-to-end instantiation plugging `ObliviousCommonCoin.ocCoinLaw` (built from `Gradecast` +
     `GradedVSS` over `ZMod q` for a Bertrand prime `|P| < q ≤ 2 * |P|`) into Protocol `BA`,
     achieving exact agreement, iteration-1 validity, `(3 / 4) ^ r` non-termination tail, and
     expected iterations `≤ 4` for every finite party set `P` with `3 * t < Fintype.card P`.

## Deviations from [FeldmanMicali1997] §8

1. **Thresholds (`t + 1` and `|P| - t` vs. `n / 3` and `2n / 3`):** Matching `Gradecast.lean`,
   `GradedVSS.lean`, and `ObliviousCommonCoin.lean`, uses explicit thresholds `t + 1` and
   `Fintype.card P - t` under `3 * t < Fintype.card P` and `F.card ≤ t`.
2. **Adversary model and running time:** Fixes the static faulty set `F` (`F.card ≤ t`) with
   per-iteration state-adaptive Byzantine strategies (`BAStrategy` and `ocAdv`). Adaptive
   mid-execution corruption and the expected-polynomial-time Turing-machine clause of Theorem 4
   remain open under `#11037`.
3. **Iteration count vs. explicit bit-level round schedule:** Counts full `(P_r, P_0, P_1)`
   iterations (`expectedIterations ≤ p⁻¹`, yielding `≤ 4` iterations under the concrete `1 / 4`-fair
   `GradedVSS`-based coin), where each iteration executes a constant number of synchronous
   communication rounds independent of `|P|` and `t`.

## Main definitions

* `Cslib.Distributed.Byzantine.FeldmanMicaliBA.BAState`,
  `Cslib.Distributed.Byzantine.FeldmanMicaliBA.BAState.effectiveBit`,
  `Cslib.Distributed.Byzantine.FeldmanMicaliBA.initBAState`: party states and virtual distribution.
* `Cslib.Distributed.Byzantine.FeldmanMicaliBA.distInbox`,
  `Cslib.Distributed.Byzantine.FeldmanMicaliBA.countOnes`,
  `Cslib.Distributed.Byzantine.FeldmanMicaliBA.stepPr`,
  `Cslib.Distributed.Byzantine.FeldmanMicaliBA.stepP0`,
  `Cslib.Distributed.Byzantine.FeldmanMicaliBA.stepP1`,
  `Cslib.Distributed.Byzantine.FeldmanMicaliBA.iterStep`: Protocol `BA` subprotocol transitions.
* `Cslib.Distributed.Byzantine.FeldmanMicaliBA.BAStrategy`,
  `Cslib.Distributed.Byzantine.FeldmanMicaliBA.baRun`,
  `Cslib.Distributed.Byzantine.FeldmanMicaliBA.expectedIterations`,
  `Cslib.Distributed.Byzantine.FeldmanMicaliBA.ocCoinStrat`: adversary strategy, multi-iteration
  state distribution, expected iteration count, and concrete `ObliviousCommonCoin` strategy.
* `Cslib.Distributed.Byzantine.FeldmanMicaliBA.InAgreement`,
  `Cslib.Distributed.Byzantine.FeldmanMicaliBA.IsInAgreement`,
  `Cslib.Distributed.Byzantine.FeldmanMicaliBA.AllHonestDecided`,
  `Cslib.Distributed.Byzantine.FeldmanMicaliBA.AllHonestDecidedBit`,
  `Cslib.Distributed.Byzantine.FeldmanMicaliBA.AgreementInvariant`: safety and termination
  predicates.

## Main results

* `Cslib.Distributed.Byzantine.FeldmanMicaliBA.baRun_agreement`: Agreement / Consistency
  (Definition 15(1), Claim T4-3).
* `Cslib.Distributed.Byzantine.FeldmanMicaliBA.baRun_validity`: Validity at every iteration
  `r ≥ 1` (Definition 15(2)).
* `Cslib.Distributed.Byzantine.FeldmanMicaliBA.baRun_not_allHonestDecided_le`,
  `Cslib.Distributed.Byzantine.FeldmanMicaliBA.tendsto_baRun_not_allHonestDecided`,
  `Cslib.Distributed.Byzantine.FeldmanMicaliBA.expectedIterations_le`: exponential termination tail
  `(1 - p) ^ r`, almost-sure termination, and constant expected iterations `≤ p⁻¹`.
* `Cslib.Distributed.Byzantine.FeldmanMicaliBA.feldmanMicaliBA_concrete`,
  `Cslib.Distributed.Byzantine.FeldmanMicaliBA.exists_feldmanMicaliBA_constant_expected_iterations`:
  end-to-end instantiation with the `GradedVSS` + `Gradecast` oblivious common coin (`≤ 4` expected
  iterations for every finite `P` with `3 * t < Fintype.card P`, against every per-iteration
  state-adaptive static-fault adversary).

## References

* [P. Feldman, S. Micali, *An Optimal Probabilistic Protocol for Synchronous Byzantine
  Agreement*][FeldmanMicali1997]
-/

public section

namespace Cslib.Distributed.Byzantine.FeldmanMicaliBA

open scoped ENNReal
open Cslib.Distributed.Byzantine Cslib.Distributed.Byzantine.ObliviousCommonCoin
  Cslib.Probability.PMF Filter Finset

/-! ### 1. Protocol `BA` State, Subprotocols `P_r`, `P_0`, `P_1`, and Execution (§8.2, p. 924) -/

/-- Local state of one party in Feldman–Micali's Protocol `BA` (§8.2, p. 924): working bit
`val : Bool` and irrevocable decision `decided : Option Bool` (`none` while alive, `some d` once
terminated). -/
structure BAState where
  /-- Current working bit `b_i`. -/
  val : Bool
  /-- Irrevocable output bit once terminated (`none` while alive). -/
  decided : Option Bool := none
  deriving @[expose] DecidableEq

/-- Bit distributed (really if alive, virtually if dead) by a party in state `s`. -/
@[expose] def BAState.effectiveBit (s : BAState) : Bool :=
  s.decided.getD s.val

/-- Initial global state of Protocol `BA` for inputs `inp`: every party starts alive with
`val = inp i` and `decided = none`. -/
@[expose] def initBAState {P : Type*} (inp : P → Bool) (i : P) : BAState :=
  ⟨inp i, none⟩

/-- One-round bit-distribution inbox of receiver `i` indexed by sender `s`: faulty senders `s ∈ F`
inject `byz s i`, while honest senders `s ∉ F` distribute `(st s).effectiveBit`. -/
@[expose] def distInbox {P : Type*} [DecidableEq P] (F : Finset P)
    (byz : P → P → Bool) (st : P → BAState) (i s : P) : Bool :=
  if s ∈ F then byz s i else (st s).effectiveBit

/-- Tally `count_i` of `true` (`1`) messages received by party `i` in a distribution round. -/
@[expose] def countOnes {P : Type*} [Fintype P] [DecidableEq P] (F : Finset P)
    (byz : P → P → Bool) (st : P → BAState) (i : P) : ℕ :=
  (Finset.univ.filter fun s : P => distInbox F byz st i s = true).card

/-- Subprotocol `P_r` (Steps 1–2 of Protocol `BA`, p. 924): updates each alive party `i` to
`false` if `count_i < t + 1`, `coin i` if `t + 1 ≤ count_i < |P| - t`, and `true` if
`|P| - t ≤ count_i`. Terminated parties keep their irrevocable decision. -/
@[expose] def stepPr {P : Type*} [Fintype P] [DecidableEq P] (F : Finset P) (t : ℕ)
    (byz : P → P → Bool) (coin : P → Bool) (st : P → BAState) (i : P) : BAState :=
  match (st i).decided with
  | some d => ⟨d, some d⟩
  | none =>
      let c := countOnes F byz st i
      if c < t + 1 then ⟨false, none⟩
      else if c < Fintype.card P - t then ⟨coin i, none⟩
      else ⟨true, none⟩

/-- Subprotocol `P_0` (Steps 3–4 of Protocol `BA`, p. 924): for each alive party `i`, outputs
`false` and terminates if `count_i < t + 1`, sets `b_i := false` if `t + 1 ≤ count_i < |P| - t`,
and sets `b_i := true` if `|P| - t ≤ count_i`. -/
@[expose] def stepP0 {P : Type*} [Fintype P] [DecidableEq P] (F : Finset P) (t : ℕ)
    (byz : P → P → Bool) (st : P → BAState) (i : P) : BAState :=
  match (st i).decided with
  | some d => ⟨d, some d⟩
  | none =>
      let c := countOnes F byz st i
      if c < t + 1 then ⟨false, some false⟩
      else if c < Fintype.card P - t then ⟨false, none⟩
      else ⟨true, none⟩

/-- Subprotocol `P_1` (Steps 5–6 of Protocol `BA`, p. 924): for each alive party `i`, sets
`b_i := false` if `count_i < t + 1`, sets `b_i := true` if `t + 1 ≤ count_i < |P| - t`, and
outputs `true` and terminates if `|P| - t ≤ count_i`. -/
@[expose] def stepP1 {P : Type*} [Fintype P] [DecidableEq P] (F : Finset P) (t : ℕ)
    (byz : P → P → Bool) (st : P → BAState) (i : P) : BAState :=
  match (st i).decided with
  | some d => ⟨d, some d⟩
  | none =>
      let c := countOnes F byz st i
      if c < t + 1 then ⟨false, none⟩
      else if c < Fintype.card P - t then ⟨true, none⟩
      else ⟨true, some true⟩

/-- Per-iteration static-fault Byzantine strategy for Protocol `BA`:
- `byzPr r st` commits the faulty messages in `P_r` from `(r, st)` *before* the iteration-`r`
  oblivious common coin is sampled;
- `byzP0 r st coin` and `byzP1 r st coin` choose the faulty messages in `P_0` and `P_1` and may
  depend arbitrarily on the sampled coin vector `coin`. -/
structure BAStrategy (P : Type*) where
  /-- Faulty messages sent in subprotocol `P_r` (chosen before the coin flip). -/
  byzPr : ℕ → (P → BAState) → P → P → Bool
  /-- Faulty messages sent in subprotocol `P_0`. -/
  byzP0 : ℕ → (P → BAState) → (P → Bool) → P → P → Bool
  /-- Faulty messages sent in subprotocol `P_1`. -/
  byzP1 : ℕ → (P → BAState) → (P → Bool) → P → P → Bool

/-- One full iteration `P_1 ∘ P_0 ∘ P_r` of Protocol `BA` for a realized coin vector `coin`. -/
@[expose] def iterStep {P : Type*} [Fintype P] [DecidableEq P] (F : Finset P) (t : ℕ)
    (strat : BAStrategy P) (r : ℕ) (coin : P → Bool) (st : P → BAState) : P → BAState :=
  let st₁ := stepPr F t (strat.byzPr r st) coin st
  let st₂ := stepP0 F t (strat.byzP0 r st coin) st₁
  stepP1 F t (strat.byzP1 r st coin) st₂

/-- State distribution after `r` iterations of Protocol `BA` from initial inputs `inp` under
per-iteration state-adaptive coin distributions `coinStrat r st : PMF (P → Bool)`. -/
noncomputable def baRun {P : Type*} [Fintype P] [DecidableEq P] (F : Finset P) (t : ℕ)
    (coinStrat : ℕ → (P → BAState) → PMF (P → Bool))
    (strat : BAStrategy P) (inp : P → Bool) : ℕ → PMF (P → BAState)
  | 0 => PMF.pure (initBAState inp)
  | r + 1 => (baRun F t coinStrat strat inp r).bind fun st =>
      (coinStrat r st).map fun coin => iterStep F t strat r coin st

/-- Zero-iteration unfolding equation for `baRun`. -/
theorem baRun_zero {P : Type*} [Fintype P] [DecidableEq P] (F : Finset P) (t : ℕ)
    (coinStrat : ℕ → (P → BAState) → PMF (P → Bool))
    (strat : BAStrategy P) (inp : P → Bool) :
    baRun F t coinStrat strat inp 0 = PMF.pure (initBAState inp) := by
  rfl

/-- Step unfolding equation for `baRun`. -/
theorem baRun_succ {P : Type*} [Fintype P] [DecidableEq P] (F : Finset P) (t : ℕ)
    (coinStrat : ℕ → (P → BAState) → PMF (P → Bool))
    (strat : BAStrategy P) (inp : P → Bool) (r : ℕ) :
    baRun F t coinStrat strat inp (r + 1) =
      (baRun F t coinStrat strat inp r).bind fun st =>
        (coinStrat r st).map fun coin => iterStep F t strat r coin st := by
  rfl

/-- The network is in agreement on `b` (p. 924): every honest party `g ∉ F` has effective bit `b`
(`val = b` if alive, `decided = some b` if dead). -/
@[expose] def InAgreement {P : Type*} (F : Finset P) (b : Bool) (st : P → BAState) : Prop :=
  ∀ g ∉ F, (st g).effectiveBit = b

/-- The network is in agreement on some bit `b` (p. 924). -/
@[expose] def IsInAgreement {P : Type*} (F : Finset P) (st : P → BAState) : Prop :=
  ∃ b : Bool, InAgreement F b st

/-- Every honest party `g ∉ F` has decided `b`. -/
@[expose] def AllHonestDecidedBit {P : Type*} (F : Finset P) (b : Bool)
    (st : P → BAState) : Prop :=
  ∀ g ∉ F, (st g).decided = some b

/-- Every honest party `g ∉ F` has terminated (`decided.isSome`). -/
@[expose] def AllHonestDecided {P : Type*} (F : Finset P) (st : P → BAState) : Prop :=
  ∀ g ∉ F, (st g).decided.isSome

/-- Safety invariant maintained across Protocol `BA`: either no honest party has decided yet, or
the network is in agreement on some bit `d`. -/
@[expose] def AgreementInvariant {P : Type*} (F : Finset P) (st : P → BAState) : Prop :=
  (∀ g ∉ F, (st g).decided = none) ∨ IsInAgreement F st

/-- Expected number of iterations until all honest parties decide (tail-sum formula
`∑' r, Pr[¬ AllHonestDecided after r iterations]` in `ℝ≥0∞`). -/
noncomputable def expectedIterations {P : Type*} [Fintype P] [DecidableEq P]
    (F : Finset P) (t : ℕ)
    (coinStrat : ℕ → (P → BAState) → PMF (P → Bool))
    (strat : BAStrategy P) (inp : P → Bool) : ℝ≥0∞ :=
  ∑' r : ℕ, (baRun F t coinStrat strat inp r).toOuterMeasure {st | ¬ AllHonestDecided F st}

/-- Unfolding equation for `expectedIterations`. -/
theorem expectedIterations_eq {P : Type*} [Fintype P] [DecidableEq P]
    (F : Finset P) (t : ℕ)
    (coinStrat : ℕ → (P → BAState) → PMF (P → Bool))
    (strat : BAStrategy P) (inp : P → Bool) :
    expectedIterations F t coinStrat strat inp =
      ∑' r : ℕ, (baRun F t coinStrat strat inp r).toOuterMeasure
        {st | ¬ AllHonestDecided F st} := by
  rfl

/-! ### 2. Claims T4-1 through T4-5: Determinism, Safety, Validity, and Lucky Coin (pp. 924–926) -/

section Deterministic

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Claim T4-1 ([Feldman and Micali][FeldmanMicali1997], §8.2, pp. 924–925): in any bit
distribution round, the `true`-tallies of any two parties `g, G` differ by at most `F.card`. -/
theorem countOnes_le_add_faults (F : Finset P) (byz : P → P → Bool)
    (st : P → BAState) (g G : P) :
    countOnes F byz st g ≤ countOnes F byz st G + F.card :=
  (card_filter_le_sdiff_add (F := F) (fun s hs => by simp [distInbox, hs]) true).trans
    (Nat.add_le_add_right
      (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)) _)

private theorem countOnes_dichotomy {F : Finset P} {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (hF : F.card ≤ t) (byz : P → P → Bool) (st : P → BAState) :
    (∀ g ∉ F, t + 1 ≤ countOnes F byz st g) ∨
      (∀ g ∉ F, countOnes F byz st g < Fintype.card P - t) :=
  (em (∃ g₀ ∉ F, Fintype.card P - t ≤ countOnes F byz st g₀)).imp
    (fun ⟨g₀, _, hg₀⟩ g _ => by
      have := countOnes_le_add_faults F byz st g₀ g
      omega)
    fun h g hg => not_le.mp fun hge => h ⟨g, hg, hge⟩

private theorem countOnes_of_inAgreement {F : Finset P} {t : ℕ} (hF : F.card ≤ t)
    (byz : P → P → Bool) {st : P → BAState} {b : Bool} (hagree : InAgreement F b st) (g : P) :
    (b = false → countOnes F byz st g ≤ t) ∧
      (b = true → Fintype.card P - t ≤ countOnes F byz st g) :=
  ⟨fun hb => (Finset.card_le_card fun s hs => by_contra fun hsF => by
    simp [distInbox, hsF, hagree s hsF, hb] at hs).trans hF,
   fun hb => (show Fintype.card P - t ≤ (Finset.univ \ F).card by finset_card).trans
    (Finset.card_le_card fun s hs => by
      simp [distInbox, (Finset.mem_sdiff.mp hs).2, hagree s (Finset.mem_sdiff.mp hs).2, hb])⟩

/-- Decision irrevocability across `stepPr`, `stepP0`, `stepP1`, and `iterStep`. -/
theorem iterStep_decided_eq (F : Finset P) (t : ℕ) (strat : BAStrategy P) (r : ℕ)
    (coin : P → Bool) (st : P → BAState) {i : P} {d : Bool}
    (hdec : (st i).decided = some d) :
    (iterStep F t strat r coin st i).decided = some d := by
  simp [iterStep, stepPr, stepP0, stepP1, hdec]

/-- Claim T4-2 for `P_r` ([FeldmanMicali1997], §8.2, p. 925): agreement on `b` is preserved by
`stepPr` regardless of `byz` and `coin`. -/
theorem inAgreement_stepPr {F : Finset P} {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (hF : F.card ≤ t) (byz : P → P → Bool) (coin : P → Bool) {st : P → BAState} {b : Bool}
    (hagree : InAgreement F b st) :
    InAgreement F b (stepPr F t byz coin st) := fun g hgF => by
  have := hagree g hgF
  have := countOnes_of_inAgreement hF byz hagree g
  grind [stepPr, BAState.effectiveBit]

/-- Claim T4-2 and Claim T4-5 (for `false`) on `P_0` ([FeldmanMicali1997], §8.2, pp. 925–926):
agreement on `b` is preserved by `stepP0`, and when `b = false` every honest party terminates with
output `false`. -/
theorem inAgreement_stepP0 {F : Finset P} {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (hF : F.card ≤ t) (byz : P → P → Bool) {st : P → BAState} {b : Bool}
    (hagree : InAgreement F b st) :
    InAgreement F b (stepP0 F t byz st) ∧
      (b = false → AllHonestDecidedBit F false (stepP0 F t byz st)) := by
  have h (g : P) (hgF : g ∉ F) : (stepP0 F t byz st g).effectiveBit = b ∧
      (b = false → (stepP0 F t byz st g).decided = some false) := by
    have := hagree g hgF
    have := countOnes_of_inAgreement hF byz hagree g
    grind [stepP0, BAState.effectiveBit]
  exact ⟨fun g hg => (h g hg).1, fun hb g hg => (h g hg).2 hb⟩

/-- Claim T4-2 and Claim T4-5 (for `true`) on `P_1` ([FeldmanMicali1997], §8.2, pp. 925–926):
agreement on `b` is preserved by `stepP1`, and when `b = true` every honest party terminates with
output `true`. -/
theorem inAgreement_stepP1 {F : Finset P} {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (hF : F.card ≤ t) (byz : P → P → Bool) {st : P → BAState} {b : Bool}
    (hagree : InAgreement F b st) :
    InAgreement F b (stepP1 F t byz st) ∧
      (b = true → AllHonestDecidedBit F true (stepP1 F t byz st)) := by
  have h (g : P) (hgF : g ∉ F) : (stepP1 F t byz st g).effectiveBit = b ∧
      (b = true → (stepP1 F t byz st g).decided = some true) := by
    have := hagree g hgF
    have := countOnes_of_inAgreement hF byz hagree g
    grind [stepP1, BAState.effectiveBit]
  exact ⟨fun g hg => (h g hg).1, fun hb g hg => (h g hg).2 hb⟩

/-- Claim T4-5 combined (`P_0` followed by `P_1`, p. 926): whenever the network is in agreement on
`b` at the start of `P_0`, every honest party terminates with output `b` by the end of `P_1`
regardless of `byz0` and `byz1`. -/
theorem allHonestDecidedBit_stepP1_stepP0_of_inAgreement {F : Finset P} {t : ℕ}
    (h3t : 3 * t < Fintype.card P) (hF : F.card ≤ t) (byz0 byz1 : P → P → Bool)
    {st : P → BAState} {b : Bool} (hagree : InAgreement F b st) :
    AllHonestDecidedBit F b (stepP1 F t byz1 (stepP0 F t byz0 st)) := by
  obtain ⟨h0agree, h0dec⟩ := inAgreement_stepP0 h3t hF byz0 hagree
  cases b with
  | false => exact fun g hgF => by simp [stepP1, h0dec rfl g hgF]
  | true => exact (inAgreement_stepP1 h3t hF byz1 h0agree).2 rfl

/-- Claim T4-4 deterministic core ([Feldman and Micali][FeldmanMicali1997], §8.2, pp. 925–926):
from any state satisfying `AgreementInvariant F st`, there exists a lucky bit `b : Bool` such that
whenever the oblivious common coin is unanimously `b` on honest parties, `stepPr` achieves
`InAgreement F b` and `iterStep` terminates every honest party with output `b`. -/
theorem iterStep_lucky_coin {F : Finset P} {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (hF : F.card ≤ t) (strat : BAStrategy P) (r : ℕ) {st : P → BAState}
    (hinv : AgreementInvariant F st) :
    ∃ b : Bool, ∀ coin : P → Bool, (∀ g ∉ F, coin g = b) →
      AllHonestDecidedBit F b (iterStep F t strat r coin st) := by
  rcases hinv with hnone | ⟨b, hb⟩
  · exact (countOnes_dichotomy h3t hF (strat.byzPr r st) st).elim
      (fun hlo => ⟨true, fun coin hcoin =>
        allHonestDecidedBit_stepP1_stepP0_of_inAgreement h3t hF _ _
          fun g hg => by grind [stepPr, BAState.effectiveBit]⟩)
      fun hhi => ⟨false, fun coin hcoin =>
        allHonestDecidedBit_stepP1_stepP0_of_inAgreement h3t hF _ _
          fun g hg => by grind [stepPr, BAState.effectiveBit]⟩
  · exact ⟨b, fun coin _ => allHonestDecidedBit_stepP1_stepP0_of_inAgreement h3t hF _ _
      (inAgreement_stepPr h3t hF _ coin hb)⟩

end Deterministic

/-! ### 3. Safety, Validity, Exponential Tail, and Expected Iterations (Theorem 4, pp. 923–926) -/

section Probabilistic

variable {P : Type*} [Fintype P] [DecidableEq P]

private theorem baRun_support_agreementInvariant {F : Finset P} {t : ℕ}
    (h3t : 3 * t < Fintype.card P)
    (hF : F.card ≤ t) (coinStrat : ℕ → (P → BAState) → PMF (P → Bool))
    (strat : BAStrategy P) (inp : P → Bool) :
    ∀ r, ∀ st ∈ (baRun F t coinStrat strat inp r).support, AgreementInvariant F st
  | 0, st, hst => by
      supp_cases hst [baRun]
      exact Or.inl fun _ _ => rfl
  | r + 1, st', hst' => by
      supp_cases hst' [baRun] with ⟨st, hst, coin, _, rfl⟩
      set st₁ := stepPr F t (strat.byzPr r st) coin st
      set st₂ := stepP0 F t (strat.byzP0 r st coin) st₁
      have hPr : AgreementInvariant F st₁ :=
        (baRun_support_agreementInvariant h3t hF coinStrat strat inp r st hst).elim
          (fun hnone => Or.inl fun g hg => by grind [stepPr])
          fun ⟨b, hb⟩ => Or.inr ⟨b, inAgreement_stepPr h3t hF _ coin hb⟩
      have hP0 : AgreementInvariant F st₂ := hPr.elim (fun hnone =>
        (countOnes_dichotomy h3t hF (strat.byzP0 r st coin) st₁).elim
          (fun hlo => Or.inl fun g hg => by grind [stepP0])
          (fun hhi => Or.inr ⟨false, fun g hg => by grind [stepP0, BAState.effectiveBit]⟩))
        fun ⟨b, hb⟩ => Or.inr ⟨b, (inAgreement_stepP0 h3t hF _ hb).1⟩
      dsimp only [iterStep]
      exact hP0.elim (fun hnone =>
        (countOnes_dichotomy h3t hF (strat.byzP1 r st coin) st₂).elim
          (fun hlo => Or.inr ⟨true, fun g hg => by grind [stepP1, BAState.effectiveBit]⟩)
          (fun hhi => Or.inl fun g hg => by grind [stepP1]))
        fun ⟨b, hb⟩ => Or.inr ⟨b, (inAgreement_stepP1 h3t hF _ hb).1⟩

/-- Static-fault intermediate step toward Agreement / Consistency in Definition 15(1) and Claim
T4-3 of [Feldman and Micali][FeldmanMicali1997] (§8.1–8.2, pp. 923, 925; not full Theorem 4 —
adaptive corruption and expected polynomial time remain open under `#11037`): in every supported
execution state of `baRun` (for any coin strategy `coinStrat`), if any two honest parties
`i, j ∉ F` have decided `d₁` and `d₂`, then `d₁ = d₂` (and the entire network is in agreement on
`d₁`, locking all subsequent decisions to `d₁`). -/
theorem baRun_agreement {F : Finset P} {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (hF : F.card ≤ t) (coinStrat : ℕ → (P → BAState) → PMF (P → Bool))
    (strat : BAStrategy P) (inp : P → Bool) (r : ℕ)
    {st : P → BAState} (hst : st ∈ (baRun F t coinStrat strat inp r).support)
    {i j : P} (hi : i ∉ F) (hj : j ∉ F) {d₁ d₂ : Bool}
    (hdi : (st i).decided = some d₁) (hdj : (st j).decided = some d₂) :
    d₁ = d₂ ∧ InAgreement F d₁ st := by
  rcases baRun_support_agreementInvariant h3t hF coinStrat strat inp r st hst with hnone | ⟨b, hb⟩
  · exact absurd hdi (by simp [hnone i hi])
  · grind [InAgreement, BAState.effectiveBit]

/-- Static-fault intermediate step toward Validity in Definition 15(2) of
[Feldman and Micali][FeldmanMicali1997] (§8.1, p. 923; not full Theorem 4 — adaptive corruption
and expected polynomial time remain open under `#11037`): if all honest parties start with the same
bit `b`, then at every iteration `r ≥ 1` (in particular iteration `1`) and regardless of the coin
outcomes, every honest party has decided `b`. -/
theorem baRun_validity {F : Finset P} {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (hF : F.card ≤ t) (coinStrat : ℕ → (P → BAState) → PMF (P → Bool))
    (strat : BAStrategy P) {inp : P → Bool} {b : Bool}
    (hinit : ∀ i ∉ F, inp i = b) :
    ∀ r, 1 ≤ r → ∀ st ∈ (baRun F t coinStrat strat inp r).support, AllHonestDecidedBit F b st
  | 0, hr, _, _ => absurd hr (by decide)
  | 1, _, st', hst' => by
      supp_cases hst' [baRun] with ⟨coin, _, rfl⟩
      exact allHonestDecidedBit_stepP1_stepP0_of_inAgreement h3t hF _ _
        (inAgreement_stepPr h3t hF _ coin fun g hg => by
          simp [initBAState, BAState.effectiveBit, hinit g hg])
  | r + 2, _, st', hst' => by
      rw [baRun_succ] at hst'
      supp_cases hst' with ⟨st, hst, coin, _, rfl⟩
      exact fun g hg => iterStep_decided_eq F t strat (r + 1) coin st
        (baRun_validity h3t hF coinStrat strat hinit (r + 1) (Nat.succ_pos r) st hst g hg)

/-- Static-fault intermediate step toward Theorem 4 (exponential non-termination tail) of
[Feldman and Micali][FeldmanMicali1997] (§8.2, pp. 923, 926; not full Theorem 4 — adaptive
corruption and expected polynomial time remain open under `#11037`): when
`3 * t < Fintype.card P`, `F.card ≤ t`, and every iteration's coin distribution satisfies
`IsObliviousCommonCoin F p`, the probability that some honest party remains undecided after `r`
iterations is at most `(1 - p) ^ r`. -/
theorem baRun_not_allHonestDecided_le {F : Finset P} {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (hF : F.card ≤ t) {coinStrat : ℕ → (P → BAState) → PMF (P → Bool)} {p : ℝ≥0∞}
    (hcoin : ∀ r st, IsObliviousCommonCoin F p (coinStrat r st))
    (strat : BAStrategy P) (inp : P → Bool) (r : ℕ) :
    (baRun F t coinStrat strat inp r).toOuterMeasure {st | ¬ AllHonestDecided F st} ≤
      (1 - p) ^ r := by
  induction r with
  | zero => simpa only [pow_zero] using toOuterMeasure_le_one _ _
  | succ r ih =>
      rw [baRun, pow_succ]
      refine toOuterMeasure_bind_le_mul_ennreal _ _
        {st | ¬ AllHonestDecided F st} {st | ¬ AllHonestDecided F st} ih (fun st hsupp _ => ?_)
        (fun st _ h => toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ hsupp hnot => by
          supp_cases hsupp with ⟨coin, _, rfl⟩
          exact hnot fun g hgF =>
            let ⟨d, hd⟩ := Option.isSome_iff_exists.mp (Classical.not_not.mp h g hgF)
            by simp [iterStep_decided_eq F t strat r coin st hd])
      obtain ⟨b, hb⟩ := iterStep_lucky_coin h3t hF strat r
        (baRun_support_agreementInvariant h3t hF coinStrat strat inp r st hsupp)
      refine toOuterMeasure_compl_le_one_sub _ {st' | AllHonestDecided F st'}
        ((hcoin r st b).trans ?_)
      rw [PMF.toOuterMeasure_map_apply]
      exact (coinStrat r st).toOuterMeasure.mono fun coin hcb g hgF => by simp [hb coin hcb g hgF]

/-- Static-fault intermediate step toward Theorem 4 (almost-sure termination) of
[Feldman and Micali][FeldmanMicali1997] (§8.2, pp. 923, 926; not full Theorem 4 — adaptive
corruption and expected polynomial time remain open under `#11037`): whenever `0 < p`, the
probability that any honest party remains undecided after `r` iterations tends to `0` as
`r → ∞`. -/
theorem tendsto_baRun_not_allHonestDecided {F : Finset P} {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (hF : F.card ≤ t) {coinStrat : ℕ → (P → BAState) → PMF (P → Bool)} {p : ℝ≥0∞}
    (hp : 0 < p) (hcoin : ∀ r st, IsObliviousCommonCoin F p (coinStrat r st))
    (strat : BAStrategy P) (inp : P → Bool) :
    Tendsto
      (fun r => (baRun F t coinStrat strat inp r).toOuterMeasure {st | ¬ AllHonestDecided F st})
      atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne'))
    (Eventually.of_forall fun _ => bot_le)
    (Eventually.of_forall fun r => baRun_not_allHonestDecided_le h3t hF hcoin strat inp r)

/-- Static-fault intermediate step toward Theorem 4 (constant-expected-iteration termination) of
[Feldman and Micali][FeldmanMicali1997] (§8.2, pp. 923, 926; not full Theorem 4 — adaptive
corruption and expected polynomial time remain open under `#11037`): whenever
`3 * t < Fintype.card P`, `F.card ≤ t`, and every iteration's coin satisfies
`IsObliviousCommonCoin F p`, the expected number of iterations until all honest parties decide is
at most `p⁻¹` (constant independent of `|P|` and `t`). -/
theorem expectedIterations_le {F : Finset P} {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (hF : F.card ≤ t) {coinStrat : ℕ → (P → BAState) → PMF (P → Bool)} {p : ℝ≥0∞}
    (hcoin : ∀ r st, IsObliviousCommonCoin F p (coinStrat r st))
    (strat : BAStrategy P) (inp : P → Bool) :
    expectedIterations F t coinStrat strat inp ≤ p⁻¹ := by
  have hp1 : p ≤ 1 := (hcoin 0 (initBAState inp) false).trans (toOuterMeasure_le_one _ _)
  exact (tsum_le_tsum fun r => baRun_not_allHonestDecided_le h3t hF hcoin strat inp r).trans_eq
    ((ENNReal.tsum_geometric (1 - p)).trans
      (by rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hp1]))

/-- Static-fault intermediate step toward Validity in Definition 15(2) of
[Feldman and Micali][FeldmanMicali1997] (§8.1, p. 923; not full Theorem 4 — adaptive corruption
and expected polynomial time remain open under `#11037`): under unanimous honest inputs
(`∀ i ∉ F, inp i = b`), Protocol `BA` terminates deterministically in iteration `1`, so
`expectedIterations = 1`. -/
theorem expectedIterations_validity_eq_one {F : Finset P} {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (hF : F.card ≤ t) (coinStrat : ℕ → (P → BAState) → PMF (P → Bool))
    (strat : BAStrategy P) {inp : P → Bool} {b : Bool}
    (hinit : ∀ i ∉ F, inp i = b) :
    expectedIterations F t coinStrat strat inp = 1 := by
  obtain ⟨g₀, -, hg₀F⟩ : ∃ g₀ ∈ (Finset.univ : Finset P), g₀ ∉ F := by finset_card
  rw [expectedIterations, tsum_eq_single 0]
  · have hnot : ¬ AllHonestDecided F (initBAState inp) := fun h => by
      simpa [initBAState] using h g₀ hg₀F
    simp [baRun, PMF.toOuterMeasure_pure_apply, hnot]
  · exact fun r hr => toOuterMeasure_eq_zero_of_forall_notMem_support _ fun st hsupp hnot =>
      hnot fun g hg => by
        simp [baRun_validity h3t hF coinStrat strat hinit r (Nat.pos_of_ne_zero hr) st hsupp g hg]

end Probabilistic

/-! ### 4. End-to-End Instantiation with the `GradedVSS`-Based Oblivious Common Coin -/

/-- State-adaptive coin family obtained by running Protocol `OC` (`ocCoinLaw`, built on `Gradecast`
and `GradedVSS`) with a state-adaptive `OCAdversary` at each iteration of Protocol `BA`. -/
noncomputable def ocCoinStrat {P K : Type*} [Fintype P] [DecidableEq P] [Field K] [DecidableEq K]
    [Fintype K] {t : ℕ} (α : P ↪ K) (F : Finset P)
    (ocAdv : ℕ → (P → BAState) → OCAdversary P K t F) :
    ℕ → (P → BAState) → PMF (P → Bool) :=
  fun r st => ocCoinLaw α F (ocAdv r st)

/-- Pointwise unfolding equation for `ocCoinStrat`. -/
theorem ocCoinStrat_apply {P K : Type*} [Fintype P] [DecidableEq P] [Field K] [DecidableEq K]
    [Fintype K] {t : ℕ} (α : P ↪ K) (F : Finset P)
    (ocAdv : ℕ → (P → BAState) → OCAdversary P K t F) (r : ℕ) (st : P → BAState) :
    ocCoinStrat α F ocAdv r st = ocCoinLaw α F (ocAdv r st) := by
  rfl

/-- Static-fault intermediate step toward Theorem 4 (end-to-end concrete Feldman–Micali Byzantine
Agreement) of [Feldman and Micali][FeldmanMicali1997] (§§5–8; not full Theorem 4 — adaptive
corruption and expected polynomial time remain open under `#11037`): plugging Protocol `OC`
(`ObliviousCommonCoin`, built directly on `Gradecast` and `GradedVSS`) over any finite field `K`
with non-zero injective `α : P ↪ K` and `|K| ≤ 2 * |P|` into Protocol `BA` against any
per-iteration state-adaptive static-fault adversary (`ocAdv`, `strat`) yields:
1. Exact Agreement on every supported state;
2. Validity at every iteration `r ≥ 1` (in particular iteration `1`) whenever honest inputs agree;
3. Exponential non-termination tail `≤ (3 / 4) ^ r` (tending to `0`);
4. Constant expected iterations `≤ 4` independent of `|P|` and `t`. -/
theorem feldmanMicaliBA_concrete {P K : Type*} [Fintype P] [DecidableEq P]
    [Field K] [DecidableEq K] [Fintype K] {t : ℕ}
    (h3t : 3 * t < Fintype.card P) (α : P ↪ K) (hα₀ : ∀ i : P, α i ≠ 0)
    (hK2 : Fintype.card K ≤ 2 * Fintype.card P) {F : Finset P} (hF : F.card ≤ t)
    (ocAdv : ℕ → (P → BAState) → OCAdversary P K t F)
    (strat : BAStrategy P) (inp : P → Bool) :
    let coinStrat := ocCoinStrat α F ocAdv
    (∀ r, ∀ st ∈ (baRun F t coinStrat strat inp r).support,
      ∀ i ∉ F, ∀ j ∉ F, ∀ d₁ d₂,
        (st i).decided = some d₁ → (st j).decided = some d₂ → d₁ = d₂) ∧
    (∀ b, (∀ i ∉ F, inp i = b) →
      ∀ r, 1 ≤ r → ∀ st ∈ (baRun F t coinStrat strat inp r).support,
        AllHonestDecidedBit F b st) ∧
    (∀ r, (baRun F t coinStrat strat inp r).toOuterMeasure {st | ¬ AllHonestDecided F st} ≤
      (3 / 4 : ℝ≥0∞) ^ r) ∧
    expectedIterations F t coinStrat strat inp ≤ 4 := by
  intro coinStrat
  have hcoin (r st) := ocCoinLaw_isObliviousCommonCoin_quarter h3t α hα₀ hK2 hF (ocAdv r st)
  have h34 : 1 - (1 / 4 : ℝ≥0∞) = 3 / 4 := by
    ennreal_to_real
    norm_num
  exact ⟨fun r st hst i hi j hj d₁ d₂ h1 h2 =>
      (baRun_agreement h3t hF coinStrat strat inp r hst hi hj h1 h2).1,
    fun b hinit r hr st hst => baRun_validity h3t hF coinStrat strat hinit r hr st hst,
    fun r => h34 ▸ baRun_not_allHonestDecided_le h3t hF hcoin strat inp r,
    (expectedIterations_le h3t hF hcoin strat inp).trans_eq (by simp [one_div])⟩

/-- Static-fault intermediate step toward Theorem 4 (unconditional constant-expected-iteration
synchronous Byzantine agreement for `3 * t < |P|`) of [Feldman and Micali][FeldmanMicali1997]
(§§5–8; not full Theorem 4 — adaptive corruption and expected polynomial time remain open under
`#11037`): for every finite party set `P` and fault bound `t` with `3 * t < Fintype.card P`,
instantiating `K = ZMod q` via Bertrand's postulate yields a concrete `Gradecast` + `GradedVSS` +
`OC` + `BA` protocol achieving exact agreement, validity at every iteration `r ≥ 1`,
`(3 / 4) ^ r` non-termination decay, and `expectedIterations ≤ 4` against every state-adaptive
static-fault adversary (`F.card ≤ t`) — independent of `|P|` and `t` (contrasting with the
deterministic `t + 1` round lower bound in `RoundBound.lean`). -/
theorem exists_feldmanMicaliBA_constant_expected_iterations {P : Type*} [Fintype P]
    [DecidableEq P] {t : ℕ} (h3t : 3 * t < Fintype.card P) :
    ∃ (q : ℕ) (_ : Fact q.Prime) (α : P ↪ ZMod q),
      (∀ i : P, α i ≠ 0) ∧ q ≤ 2 * Fintype.card P ∧
      ∀ (F : Finset P), F.card ≤ t →
        ∀ (ocAdv : ℕ → (P → BAState) → OCAdversary P (ZMod q) t F)
          (strat : BAStrategy P) (inp : P → Bool),
          let coinStrat := ocCoinStrat α F ocAdv
          (∀ r, ∀ st ∈ (baRun F t coinStrat strat inp r).support,
            ∀ i ∉ F, ∀ j ∉ F, ∀ d₁ d₂,
              (st i).decided = some d₁ → (st j).decided = some d₂ → d₁ = d₂) ∧
          (∀ b, (∀ i ∉ F, inp i = b) →
            ∀ r, 1 ≤ r → ∀ st ∈ (baRun F t coinStrat strat inp r).support,
              AllHonestDecidedBit F b st) ∧
          (∀ r, (baRun F t coinStrat strat inp r).toOuterMeasure {st | ¬ AllHonestDecided F st} ≤
            (3 / 4 : ℝ≥0∞) ^ r) ∧
          expectedIterations F t coinStrat strat inp ≤ 4 := by
  obtain ⟨q, hq, α, hα₀, hq2n, _⟩ := exists_obliviousCommonCoin_quarter (P := P) h3t
  exact ⟨q, hq, α, hα₀, hq2n, fun F hF ocAdv strat inp =>
    feldmanMicaliBA_concrete h3t α hα₀ (by simpa [ZMod.card] using hq2n) hF ocAdv strat inp⟩

end Cslib.Distributed.Byzantine.FeldmanMicaliBA
