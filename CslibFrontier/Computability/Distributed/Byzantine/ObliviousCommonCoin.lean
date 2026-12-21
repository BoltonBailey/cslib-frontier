/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Byzantine.GradedVSS
public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpOneSubInvPow
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand

/-!
# Feldman–Micali Oblivious Common Coin (`Protocol OC`, `n > 3 * t`)

This module formalizes **static-fault intermediate steps** toward the oblivious common coin
specification and Protocol `OC` of [Feldman and Micali][FeldmanMicali1997] (§7.1–7.2, Definition 14
on p. 910, Protocol `OC` on p. 911, Lemmas 5–7 on pp. 910–921, and Theorem 3 on pp. 921–922)
directly on top of `Cslib.Distributed.Byzantine.Gradecast` and
`Cslib.Distributed.Byzantine.GradedVSS`, as part of `#11037`. Adaptive mid-execution corruption,
the expected-polynomial-time clause of Theorem 3 (`ocSum`/`ocOutput` are `noncomputable` because
they invoke `gradedROutput`), and results-inventory registration remain open under `#11037`.

## Source-to-Lean mapping

* **Oblivious common coin (`IsObliviousCommonCoin`, Definition 14, p. 910):** For a static faulty
  set `F : Finset P` and fairness parameter `p : ℝ≥0∞`, a coin output distribution
  `coinLaw : PMF (P → Bool)` satisfies `IsObliviousCommonCoin F p coinLaw` when for each bit
  `b : Bool`, the event that every honest party `i ∉ F` outputs `b` has probability at least `p`.
* **Protocol `OC` (p. 911):** Over any finite party set `P` (`3 * t < Fintype.card P`, `F.card ≤ t`)
  and finite field `K` with non-zero injective evaluation points `α : P ↪ K` (`∀ i, α i ≠ 0`):
  - Step 1 (`ocStep1Sched`, `ocVerif`): each party `h` samples independent uniform secrets
    `secrets h j : K` and bivariate polynomial randomness `polys h j : BivarRandomness K t`, and
    all `|P|²` instances of `GradedSV` execute concurrently (`ocStep1AdvViews` captures the full
    Step-1 adversarial observable views).
  - Step 2 (`ocConfList`, `ocStep2Out`): each party `j` gradecasts its confidence list
    `h ↦ verification_j^{hj}` via `Gradecast.gradecastOutput`.
  - Step 3 (`ocPlayerOK`): party `i` marks `j` as `ok` iff `i` accepts (`grade = 2`) `j`'s Step-2
    confidence list `e_j`, `|verification_i^{hj} - e_j h| ≤ 1` for all `h`, and at least `|P| - t`
    entries of `e_j` equal `2`.
  - Step 4 (`ocSum`, `ocOutput`, `ocCoinLaw`): each party `i` runs `GradedR` (`gradedROutput`) on
    all `|P|²` instances, sums the recovered secrets `value_i^{hj}` in `K` over all `h` with
    `e_j h = 2` whenever `ocPlayerOK ... i j = true`, and outputs `false` (`0`) if `SUM_{ij} = 0`
    for some `j` and `true` (`1`) otherwise.
* **Core lemmas and fairness bounds:**
  - `ocPlayerOK_honest` (Lemma 5, p. 910): every honest pair `g, G ∉ F` satisfies `player_{gG}=ok`.
  - `ocSum_eq_committedSum_of_playerOK` (Lemma 6, pp. 910–912): for each `j`, every honest `g ∉ F`
    with `player_{gj} = ok` computes the same committed sum `ocCommittedSum ... j : K`, independent
    of `g` and of `step4Byz`.
  - `ocCommittedSum_uniform_conditioned` (Lemma 7, pp. 912–921, static-fault model): conditioned on
    the Step-3 accepted-list profile `L₀`, the committed sums `{sum_j : j ∈ S(L₀)}` are jointly
    uniform and independent on `K`, proved by simultaneously shifting one honest pivot `(h_j, j)`
    per `j ∈ S(L₀)` via `GradedVSS.exists_gradedSV_secret_shift`.
  - `ocCoinLaw_false_ge` and `ocCoinLaw_true_ge` (Theorem 3 exact field-size bounds): for every
    finite field `K` with `α : P ↪ K`, `∀ i, α i ≠ 0`, unanimous `false` has probability at least
    `1 - (1 - |K|⁻¹) ^ (|P| - t)` and unanimous `true` has probability at least
    `(1 - |K|⁻¹) ^ |P|`.
  - `ocCoinLaw_isObliviousCommonCoin_exp` and `ocCoinLaw_isObliviousCommonCoin_quarter`: whenever
    `|K| ≤ 2 * |P|`, Protocol `OC` achieves constant fairness `1 - exp (-1 / 3) > 1 / 4`
    independent of `|P|`, `t`, and `adv`.
  - `exists_obliviousCommonCoin_quarter`: instantiating `K = ZMod q` for a Bertrand prime
    `|P| < q ≤ 2 * |P|` yields a `1 / 4`-fair oblivious common coin for every finite `P` with
    `3 * t < Fintype.card P`.

## Deviations from [FeldmanMicali1997] §7

1. **Field `K` vs. `[0, n - 1]` modulo `n`:** Matching `GradedVSS.lean` Deviation 1, Protocol `OC`
   here samples secrets and sums recovered values directly in the finite field `K` (checking
   `SUM_{ij} = 0` in `K`) rather than sampling in `[0, n - 1]` and reducing modulo `n`. When
   `|P| < |K| ≤ 2 * |P|` (e.g., `K = ZMod q` for a prime `|P| < q ≤ 2 * |P|`), this gives exact
   unconditional bounds `P₁ ≥ (1 - |K|⁻¹) ^ |P| > exp (-1)` and
   `P₀ ≥ 1 - (1 - |K|⁻¹) ^ (|P| - t) ≥ 1 - exp (-1 / 3) > 1 / 4` for all `|P| ≥ 1` (avoiding the
   `n = 1` degeneracy of `[0, n - 1]` and the printed p. 922 arithmetic slip `(1 - 1 / n) ^ n > e⁻¹`
   in the paper's modulo-`n` bound, where `(1 - 1 / n) ^ n < e⁻¹` for every `n ≥ 1`).
2. **Thresholds (`|P| - t` vs. `n - t` with `3 * t < |P|`):** Uses `Fintype.card P - t` in Step
   3(c), matching `Gradecast.lean` Deviation 1 and `GradedVSS.lean` Deviation 2.
3. **Adversary model and running time:** Fixes the static faulty set `F` (`F.card ≤ t`) with
   adaptive cross-instance message strategies across Steps 1, 2, and 4 (`OCAdversary`). Adaptive
   mid-execution corruption and the expected-polynomial-time clause of Theorem 3 remain open under
   `#11037`.

## Main definitions

* `Cslib.Distributed.Byzantine.ObliviousCommonCoin.IsObliviousCommonCoin`: `p`-fair oblivious
  common coin specification (Definition 14, p. 910).
* `Cslib.Distributed.Byzantine.ObliviousCommonCoin.OCRandomness`,
  `Cslib.Distributed.Byzantine.ObliviousCommonCoin.OCAdversary`: honest Step-1 randomness and
  adaptive static-fault adversary strategy for Protocol `OC`.
* `Cslib.Distributed.Byzantine.ObliviousCommonCoin.ocStep1Sched`,
  `Cslib.Distributed.Byzantine.ObliviousCommonCoin.ocVerif`,
  `Cslib.Distributed.Byzantine.ObliviousCommonCoin.ocStep2Out`,
  `Cslib.Distributed.Byzantine.ObliviousCommonCoin.ocPlayerOK`,
  `Cslib.Distributed.Byzantine.ObliviousCommonCoin.ocAcceptedProfile`,
  `Cslib.Distributed.Byzantine.ObliviousCommonCoin.ocCommittedSum`,
  `Cslib.Distributed.Byzantine.ObliviousCommonCoin.ocSum`,
  `Cslib.Distributed.Byzantine.ObliviousCommonCoin.ocOutput`,
  `Cslib.Distributed.Byzantine.ObliviousCommonCoin.ocCoinLaw`: Protocol `OC` transitions,
  Step-3 accepted-list profile and committed sums, and coin distribution.

## Main results

* `Cslib.Distributed.Byzantine.ObliviousCommonCoin.ocPlayerOK_honest`: Lemma 5 (p. 910).
* `Cslib.Distributed.Byzantine.ObliviousCommonCoin.ocSum_eq_committedSum_of_playerOK`: Lemma 6
  (pp. 910–912).
* `Cslib.Distributed.Byzantine.ObliviousCommonCoin.ocCommittedSum_uniform_conditioned`: static-fault
  step for Lemma 7 (pp. 912–921).
* `Cslib.Distributed.Byzantine.ObliviousCommonCoin.ocCoinLaw_false_ge`,
  `Cslib.Distributed.Byzantine.ObliviousCommonCoin.ocCoinLaw_true_ge`: exact per-bit lower bounds.
* `Cslib.Distributed.Byzantine.ObliviousCommonCoin.ocCoinLaw_isObliviousCommonCoin_exp`,
  `Cslib.Distributed.Byzantine.ObliviousCommonCoin.ocCoinLaw_isObliviousCommonCoin_quarter`,
  `Cslib.Distributed.Byzantine.ObliviousCommonCoin.exists_obliviousCommonCoin_quarter`: static-fault
  steps toward Theorem 3 (pp. 921–922) with explicit constant fairness independent of `|P|` and `t`.

## References

* [P. Feldman, S. Micali, *An Optimal Probabilistic Protocol for Synchronous Byzantine
  Agreement*][FeldmanMicali1997]
-/

public section

namespace Cslib.Distributed.Byzantine.ObliviousCommonCoin

open scoped ENNReal
open Cslib.Distributed.Byzantine Cslib.Distributed.Byzantine.Gradecast
  Cslib.Distributed.Byzantine.GradedVSS Cslib.Probability.PMF Finset

/-! ### 1. Oblivious Common Coin Specification (Definition 14, p. 910) -/

/-- A coin-output distribution `coinLaw : PMF (P → Bool)` is a `p`-fair oblivious common coin for
the honest parties `∉ F` (after [Feldman and Micali][FeldmanMicali1997], §7.1, Definition 14,
p. 910): for each bit `b : Bool`, the event that every honest party `i ∉ F` outputs `b` has
probability at least `p`. -/
@[expose] def IsObliviousCommonCoin {P : Type*} (F : Finset P) (p : ℝ≥0∞)
    (coinLaw : PMF (P → Bool)) : Prop :=
  ∀ b : Bool, p ≤ coinLaw.toOuterMeasure {r | ∀ i ∉ F, r i = b}

/-- Monotonicity of `IsObliviousCommonCoin` in the fairness lower bound `p`. -/
theorem IsObliviousCommonCoin.mono {P : Type*} {F : Finset P} {p q : ℝ≥0∞}
    {coinLaw : PMF (P → Bool)} (hpq : p ≤ q) (hq : IsObliviousCommonCoin F q coinLaw) :
    IsObliviousCommonCoin F p coinLaw :=
  fun b => hpq.trans (hq b)

/-! ### 2. Protocol `OC` Randomness, Adversary Model, and Execution (§7.2, p. 911) -/

/-- Honest Step-1 randomness for Protocol `OC`: for each label `(h, j) : P × P`, a secret
`secrets h j : K` and degree-`(t, t)` bivariate polynomial randomness `polys h j`. Entries with
`h ∈ F` are unused by `GradedSV` (`step2Share` uses `byzStep2` for faulty dealers). -/
@[ext]
structure OCRandomness (P K : Type*) (t : ℕ) where
  /-- Secret `s_{hj} ∈ K` assigned to `j` by dealer `h`. -/
  secrets : P → P → K
  /-- Non-secret bivariate polynomial coefficients for `GradedSV` label `(h, j)`. -/
  polys : P → P → BivarRandomness K t

instance {P K : Type*} [Fintype P] [DecidableEq P] [Fintype K] {t : ℕ} :
    Fintype (OCRandomness P K t) :=
  Fintype.ofEquiv ((P → P → K) × (P → P → BivarRandomness K t))
    ⟨fun p => ⟨p.1, p.2⟩, fun ω => (ω.secrets, ω.polys), fun _ => rfl, fun _ => rfl⟩

instance {P K : Type*} [Zero K] {t : ℕ} : Nonempty (OCRandomness P K t) :=
  ⟨⟨fun _ _ => 0, fun _ _ _ => 0⟩⟩

/-- Static-fault adversary strategy for Protocol `OC` with corrupted set `F`:
- `step1Byz` observes every faulty party `b ∈ F`'s Step-2 share pairs across all honest-dealer
  `GradedSV` executions and chooses the Step 2–9 Byzantine `GradedSV` tables for all `(h, j)`;
- `step2Byz` observes the complete Step-1 adversarial observable views `gradedSVAdvView` across all
  `(h, j)` and chooses the Step-2 Gradecast Byzantine tables for all `j`;
- `step4Byz` chooses arbitrary `GradedR` schedules for all `(h, j)` (permitted to inspect all of
  `ω`, since `gradedVSS_verifiability` fixes every verifiable secret at the end of Step 1). -/
structure OCAdversary (P K : Type*) (t : ℕ) (F : Finset P) where
  /-- Step-1 Byzantine `GradedSV` tables chosen from `F`'s Step-2 shares of honest dealers. -/
  step1Byz : ({ h : P // h ∉ F } → P → F → SharePair K t) → P → P → GradedSVByz P K t
  /-- Step-2 Byzantine Gradecast tables chosen from all `n²` Step-1 adversarial views. -/
  step2Byz : (P → P → GradedSVAdvView P K t F) → P → ByzGradecastTable P (P → Fin 3)
  /-- Step-4 `GradedR` Byzantine share schedules for all `(h, j)`. -/
  step4Byz : OCRandomness P K t → P → P → GradedRSchedule P K t

section Protocol

variable {P K : Type*} [Fintype P] [DecidableEq P] [Field K] [DecidableEq K]

/-- Honest dealers' Step-2 share pairs delivered to corrupted parties `b ∈ F` across all labels
`(h, j)`. -/
@[expose] def ocStep2AdvShares {t : ℕ} (α : P ↪ K) (F : Finset P)
    (ω : OCRandomness P K t) : { h : P // h ∉ F } → P → F → SharePair K t :=
  fun h j b =>
    let f := BivarPoly.ofSecret (ω.secrets h.val j) (ω.polys h.val j)
    ⟨f.rowVec (α b.val), f.colVec (α b.val)⟩

/-- Step-1 `GradedSV` schedule for label `(h, j)` (dealer `h`, recipient `j`) in Protocol `OC`. -/
@[expose] def ocStep1Sched {t : ℕ} (α : P ↪ K) (F : Finset P)
    (adv : OCAdversary P K t F) (ω : OCRandomness P K t) (h j : P) :
    GradedSVSchedule P K t :=
  ⟨BivarPoly.ofSecret (ω.secrets h j) (ω.polys h j),
   adv.step1Byz (ocStep2AdvShares α F ω) h j⟩

/-- Step-1 verification output `verification_i^{hj} ∈ {0, 1, 2}` of party `i` for label
`(h, j)`. -/
@[expose] def ocVerif {t : ℕ} (α : P ↪ K) (F : Finset P)
    (adv : OCAdversary P K t F) (ω : OCRandomness P K t) (h j i : P) : Fin 3 :=
  gradedSVOutput α F h (ocStep1Sched α F adv ω h j) i

/-- Step-1 adversarial observable views across all `(h, j)`. -/
@[expose] def ocStep1AdvViews {t : ℕ} (α : P ↪ K) (F : Finset P)
    (adv : OCAdversary P K t F) (ω : OCRandomness P K t) (h j : P) :
    GradedSVAdvView P K t F :=
  gradedSVAdvView α F h (ocStep1Sched α F adv ω h j)

/-- Step-2 confidence list gradecasted by honest party `j`: `h ↦ verification_j^{hj}`. -/
@[expose] def ocConfList {t : ℕ} (α : P ↪ K) (F : Finset P)
    (adv : OCAdversary P K t F) (ω : OCRandomness P K t) (j : P) : P → Fin 3 :=
  fun h => ocVerif α F adv ω h j j

/-- Step-2 Gradecast output at party `i` for party `j`'s confidence list. -/
@[expose] def ocStep2Out {t : ℕ} (α : P ↪ K) (F : Finset P)
    (adv : OCAdversary P K t F) (ω : OCRandomness P K t) (j i : P) :
    GradecastOutput (P → Fin 3) :=
  gradecastOutput F j t
    ((adv.step2Byz (ocStep1AdvViews α F adv ω) j).toSchedule
      (some (ocConfList α F adv ω j))) i

/-- Step-3 predicate `player_{ij} = ok`: party `i` accepts `j`'s Step-2 confidence list `e_j`
(grade `2`), every entry `e_j h` differs from `verification_i^{hj}` by at most `1`, and at least
`|P| - t` entries of `e_j` equal `2`. -/
@[expose] def ocPlayerOK {t : ℕ} (α : P ↪ K) (F : Finset P)
    (adv : OCAdversary P K t F) (ω : OCRandomness P K t) (i j : P) : Bool :=
  let out := ocStep2Out α F adv ω j i
  decide (out.grade = 2 ∧
    (∀ h : P, (ocVerif α F adv ω h j i).val ≤ (out.val h).val + 1 ∧
      (out.val h).val ≤ (ocVerif α F adv ω h j i).val + 1) ∧
    Fintype.card P - t ≤ (Finset.univ.filter fun h : P => out.val h = 2).card)

/-- Step-4 sum `SUM_{ij}` computed by party `i` for player `j`: `none` (`bad`) if
`player_{ij} = bad`, otherwise `some` of the sum in `K` of all recovered secrets `value_i^{hj}`
for dealers `h` with confidence `2` in `j`'s accepted confidence list. -/
noncomputable def ocSum {t : ℕ} (α : P ↪ K) (F : Finset P)
    (adv : OCAdversary P K t F) (ω : OCRandomness P K t) (i j : P) : Option K :=
  if ocPlayerOK α F adv ω i j then
    let e := (ocStep2Out α F adv ω j i).val
    some (∑ h ∈ Finset.univ.filter (fun h : P => e h = 2),
      gradedROutput α F h (ocStep1Sched α F adv ω h j) (adv.step4Byz ω h j) i)
  else none

/-- Step-4 output bit `r_i` of party `i` in Protocol `OC`: `false` (`0`) if `SUM_{ij} = some 0`
for some player `j`, and `true` (`1`) otherwise. -/
noncomputable def ocOutput {t : ℕ} (α : P ↪ K) (F : Finset P)
    (adv : OCAdversary P K t F) (ω : OCRandomness P K t) (i : P) : Bool :=
  !decide (∃ j : P, ocSum α F adv ω i j = some 0)

/-- Coin output distribution `PMF (P → Bool)` of Protocol `OC` under uniform Step-1 randomness. -/
noncomputable def ocCoinLaw [Fintype K] {t : ℕ} (α : P ↪ K) (F : Finset P)
    (adv : OCAdversary P K t F) : PMF (P → Bool) :=
  (Cslib.Probability.PMF.uniformOfFintype (OCRandomness P K t)).map
    (ocOutput α F adv)

/-- Unfolding lemma for `ocSum` when `ocPlayerOK` holds. -/
theorem ocSum_eq_some {t : ℕ} (α : P ↪ K) (F : Finset P) (adv : OCAdversary P K t F)
    (ω : OCRandomness P K t) {i j : P} (hok : ocPlayerOK α F adv ω i j = true) :
    ocSum α F adv ω i j =
      some (∑ h ∈ Finset.univ.filter (fun h : P => (ocStep2Out α F adv ω j i).val h = 2),
        gradedROutput α F h (ocStep1Sched α F adv ω h j) (adv.step4Byz ω h j) i) := by
  simp [ocSum, hok]

/-- Unfolding lemma for `ocSum` when `ocPlayerOK` fails. -/
theorem ocSum_eq_none {t : ℕ} (α : P ↪ K) (F : Finset P) (adv : OCAdversary P K t F)
    (ω : OCRandomness P K t) {i j : P} (hbad : ocPlayerOK α F adv ω i j = false) :
    ocSum α F adv ω i j = none := by
  simp [ocSum, hbad]

/-- Characterization of `ocOutput ... i = false`: some player `j` yields `ocSum ... i j = some 0`.
-/
theorem ocOutput_eq_false_iff {t : ℕ} (α : P ↪ K) (F : Finset P) (adv : OCAdversary P K t F)
    (ω : OCRandomness P K t) (i : P) :
    ocOutput α F adv ω i = false ↔ ∃ j : P, ocSum α F adv ω i j = some 0 := by
  simp [ocOutput]

/-- Characterization of `ocOutput ... i = true`: no player `j` yields `ocSum ... i j = some 0`. -/
theorem ocOutput_eq_true_iff {t : ℕ} (α : P ↪ K) (F : Finset P) (adv : OCAdversary P K t F)
    (ω : OCRandomness P K t) (i : P) :
    ocOutput α F adv ω i = true ↔ ∀ j : P, ocSum α F adv ω i j ≠ some 0 := by
  simp [ocOutput]

/-- Unfolding equation for `ocCoinLaw`. -/
theorem ocCoinLaw_eq [Fintype K] {t : ℕ} (α : P ↪ K) (F : Finset P)
    (adv : OCAdversary P K t F) :
    ocCoinLaw α F adv =
      (Cslib.Probability.PMF.uniformOfFintype (OCRandomness P K t)).map (ocOutput α F adv) := by
  rfl

/-! ### 3. Lemmas 5 and 6: Honest Acceptance and Consistent Committed Sums (pp. 910–912) -/

/-- Static-fault intermediate step toward Lemma 5 of [Feldman and Micali][FeldmanMicali1997]
(§7.2, p. 910; not full Theorem 3 — adaptive corruption and expected polynomial time remain open
under `#11037`): when `3 * t < Fintype.card P` and `F.card ≤ t`, every party `g` marks every
honest party `G ∉ F` as `ok` (`ocPlayerOK ... g G = true`). -/
theorem ocPlayerOK_honest {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) (adv : OCAdversary P K t F)
    (ω : OCRandomness P K t) {g G : P} (hG : G ∉ F) :
    ocPlayerOK α F adv ω g G = true := by
  have h2 : ocStep2Out α F adv ω G g = ⟨ocConfList α F adv ω G, 2⟩ := validity h3t hF hG _ rfl g
  simp only [ocPlayerOK, h2, decide_eq_true_eq, true_and]
  refine ⟨fun h => ?_, (show Fintype.card P - t ≤ (univ \ F).card by finset_card).trans
    (card_le_card fun h hh => mem_filter.mpr
      ⟨mem_univ _, gradedSV_acceptance h3t α hF (mem_sdiff.mp hh).2 _ G⟩)⟩
  simp only [ocConfList, ocVerif]
  set s := ocStep1Sched α F adv ω h G
  have := fun ha => gradedSV_semiunanimity h3t α hF h s (i := g) (Fin.ext ha) G
  have := fun hb => gradedSV_semiunanimity h3t α hF h s (i := G) (Fin.ext hb) g
  omega

/-- Canonical Step-3 accepted-list profile: for each player `j`, records `some e` if some honest
party `g ∉ F` sets `player_{gj} = ok` with accepted confidence list `e`, and `none` otherwise. -/
noncomputable def ocAcceptedProfile {t : ℕ} (α : P ↪ K) (F : Finset P)
    (adv : OCAdversary P K t F) (ω : OCRandomness P K t) (j : P) : Option (P → Fin 3) :=
  if h : ∃ g : P, g ∉ F ∧ ocPlayerOK α F adv ω g j = true then
    some (ocStep2Out α F adv ω j h.choose).val
  else none

/-- Committed per-player sum `sum_j ∈ K` determined by Steps 1–3 whenever `j` looks okay to at
least one honest party (Lemma 6, [FeldmanMicali1997], pp. 910–912); `0` otherwise. -/
noncomputable def ocCommittedSum {t : ℕ} (α : P ↪ K) (F : Finset P)
    (adv : OCAdversary P K t F) (ω : OCRandomness P K t) (j : P) : K :=
  if h : ∃ g : P, g ∉ F ∧ ocPlayerOK α F adv ω g j = true then
    let g := h.choose
    let e := (ocStep2Out α F adv ω j g).val
    ∑ d ∈ Finset.univ.filter (fun d : P => e d = 2),
      gradedROutput α F d (ocStep1Sched α F adv ω d j) ⟨fun _ _ => none⟩ g
  else 0

private theorem ocStep2Out_eq_of_playerOK {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) (adv : OCAdversary P K t F) (ω : OCRandomness P K t)
    {g₁ g₂ j : P} (h₁ : ocPlayerOK α F adv ω g₁ j = true)
    (h₂ : ocPlayerOK α F adv ω g₂ j = true) :
    (ocStep2Out α F adv ω j g₁).val = (ocStep2Out α F adv ω j g₂).val :=
  agreement_of_pos_grade h3t hF j _ ((of_decide_eq_true h₁).1 ▸ (by decide : 1 ≤ (2 : Fin 3).val))
    ((of_decide_eq_true h₂).1 ▸ (by decide : 1 ≤ (2 : Fin 3).val))

private theorem ocCommittedSum_eq_sum {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) (adv : OCAdversary P K t F) (ω : OCRandomness P K t)
    {g j : P} (hg : g ∉ F) (hok : ocPlayerOK α F adv ω g j = true)
    (rsched : P → GradedRSchedule P K t) (G : P) :
    ocCommittedSum α F adv ω j =
      ∑ d ∈ Finset.univ.filter (fun d : P => (ocStep2Out α F adv ω j g).val d = 2),
        gradedROutput α F d (ocStep1Sched α F adv ω d j) (rsched d) G := by
  have hex : ∃ g' : P, g' ∉ F ∧ ocPlayerOK α F adv ω g' j = true := ⟨g, hg, hok⟩
  simp only [ocCommittedSum, hex, ↓reduceDIte,
    ocStep2Out_eq_of_playerOK h3t α hF adv ω hex.choose_spec.2 hok]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨a, ha, -⟩ := gradedVSS_verifiability h3t α hF d (ocStep1Sched α F adv ω d j)
    (Nat.le_of_succ_le_succ ((Finset.mem_filter.mp hd).2 ▸ ((decide_eq_true_eq.mp hok).2.1 d).2))
  rw [ha ⟨fun _ _ => none⟩ hex.choose, ha (rsched d) G]

/-- Static-fault intermediate step toward Lemma 6 of [Feldman and Micali][FeldmanMicali1997]
(§7.2, pp. 910–912; not full Theorem 3 — adaptive corruption and expected polynomial time remain
open under `#11037`): for every player `j`, every honest party `g ∉ F` that marks `j` as `ok`
computes the exact same committed sum `ocCommittedSum α F adv ω j` (independent of `g` and of
`adv.step4Byz`). -/
theorem ocSum_eq_committedSum_of_playerOK {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) (adv : OCAdversary P K t F) (ω : OCRandomness P K t)
    {g j : P} (hg : g ∉ F) (hok : ocPlayerOK α F adv ω g j = true) :
    ocSum α F adv ω g j = some (ocCommittedSum α F adv ω j) := by
  simpa [ocSum, hok] using
    (ocCommittedSum_eq_sum h3t α hF adv ω hg hok (fun d => adv.step4Byz ω d j) g).symm

/-- Whenever an honest party `g ∉ F` marks `j` as `ok`, the canonical Step-3 profile
`ocAcceptedProfile ... j` equals `some` of `g`'s accepted Step-2 confidence list. -/
theorem ocAcceptedProfile_eq_some_of_playerOK {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (α : P ↪ K) {F : Finset P} (hF : F.card ≤ t) (adv : OCAdversary P K t F)
    (ω : OCRandomness P K t) {g j : P} (hg : g ∉ F) (hok : ocPlayerOK α F adv ω g j = true) :
    ocAcceptedProfile α F adv ω j = some (ocStep2Out α F adv ω j g).val := by
  have h : ∃ g' : P, g' ∉ F ∧ ocPlayerOK α F adv ω g' j = true := ⟨g, hg, hok⟩
  simpa [ocAcceptedProfile, h] using ocStep2Out_eq_of_playerOK h3t α hF adv ω h.choose_spec.2 hok

/-- Characterization of `(ocAcceptedProfile ... j).isSome`: some honest party marks `j` as `ok`. -/
theorem ocAcceptedProfile_isSome_iff {t : ℕ} (α : P ↪ K) (F : Finset P)
    (adv : OCAdversary P K t F) (ω : OCRandomness P K t) (j : P) :
    (ocAcceptedProfile α F adv ω j).isSome ↔
      ∃ g : P, g ∉ F ∧ ocPlayerOK α F adv ω g j = true := by
  unfold ocAcceptedProfile
  split_ifs <;> simp_all

/-! ### 4. Lemma 7: Joint Uniformity of Committed Sums via Simultaneous Secret Shifts -/

private def ocShift {t : ℕ} (pivot : P → P) (δ : P → K)
    (rΔ : P → BivarRandomness K t) (ω : OCRandomness P K t) : OCRandomness P K t :=
  ⟨fun d j => if d = pivot j then ω.secrets d j + δ j else ω.secrets d j,
   fun d j => if d = pivot j then ω.polys d j + rΔ j else ω.polys d j⟩

private theorem ocCommittedSum_eq_sum_of_profile {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (α : P ↪ K) {F : Finset P} (hF : F.card ≤ t) (adv : OCAdversary P K t F)
    (ω : OCRandomness P K t) {j : P} {e : P → Fin 3}
    (hprof : ocAcceptedProfile α F adv ω j = some e) (G : P) :
    ocCommittedSum α F adv ω j =
      ∑ d ∈ Finset.univ.filter (fun d : P => e d = 2),
        gradedROutput α F d (ocStep1Sched α F adv ω d j) ⟨fun _ _ => none⟩ G := by
  obtain ⟨g, hgF, hok⟩ := (ocAcceptedProfile_isSome_iff α F adv ω j).mp (by simp [hprof])
  rw [ocCommittedSum_eq_sum h3t α hF adv ω hgF hok (fun _ => ⟨fun _ _ => none⟩) G, Option.some.inj
    ((ocAcceptedProfile_eq_some_of_playerOK h3t α hF adv ω hgF hok).symm.trans hprof)]

private theorem ocShift_preserves_steps123 {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) (adv : OCAdversary P K t F)
    {pivot : P → P} (hpivot : ∀ j : P, pivot j ∉ F)
    (δ : P → K) (rΔ : P → BivarRandomness K t)
    (hshift : ∀ j (s : K) (r : BivarRandomness K t),
      (∀ b ∈ F,
        (BivarPoly.ofSecret (s + δ j) (r + rΔ j)).rowVec (α b) =
          (BivarPoly.ofSecret s r).rowVec (α b) ∧
        (BivarPoly.ofSecret (s + δ j) (r + rΔ j)).colVec (α b) =
          (BivarPoly.ofSecret s r).colVec (α b)) ∧
      ∀ {dealer : P}, dealer ∉ F → ∀ byz : GradedSVByz P K t,
        gradedSVAdvView α F dealer ⟨BivarPoly.ofSecret (s + δ j) (r + rΔ j), byz⟩ =
          gradedSVAdvView α F dealer ⟨BivarPoly.ofSecret s r, byz⟩)
    (ω : OCRandomness P K t) :
    ocStep2AdvShares α F (ocShift pivot δ rΔ ω) = ocStep2AdvShares α F ω ∧
      ocAcceptedProfile α F adv (ocShift pivot δ rΔ ω) = ocAcceptedProfile α F adv ω := by
  set ω' := ocShift pivot δ rΔ ω
  have hsh : ocStep2AdvShares α F ω' = ocStep2AdvShares α F ω := funext fun h => funext fun j =>
    funext fun b => by by_cases hc : h.val = pivot j <;> simp [ocStep2AdvShares, ω', ocShift, hc,
      (hshift j (ω.secrets (pivot j) j) (ω.polys (pivot j) j)).1 b.val b.property]
  have hviews : ocStep1AdvViews α F adv ω' = ocStep1AdvViews α F adv ω := funext₂ fun d j => by
    simp only [ocStep1AdvViews, ocStep1Sched, hsh]
    by_cases hc : d = pivot j
    · simpa [ω', ocShift, hc] using (hshift j (ω.secrets d j) (ω.polys d j)).2 (hc ▸ hpivot j) _
    · simp [ω', ocShift, hc]
  have hverif : ocVerif α F adv ω' = ocVerif α F adv ω := by
    ext d j i : 3
    simp only [ocVerif, ocStep1Sched, hsh]
    by_cases hc : d = pivot j <;> simp [ω', ocShift, hc, gradedSV_acceptance h3t α hF (hpivot j)]
  exact ⟨hsh, funext fun j => by
    unfold ocAcceptedProfile ocPlayerOK ocStep2Out ocConfList
    simp only [hviews, hverif]⟩

private theorem ocShift_committedSum {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) (adv : OCAdversary P K t F)
    {L₀ : P → Option (P → Fin 3)} {pivot : P → P}
    (hpivotF : ∀ j : P, pivot j ∉ F) (hpivot2 : ∀ j e, L₀ j = some e → e (pivot j) = 2)
    (δ : P → K) (rΔ : P → BivarRandomness K t) {ω : OCRandomness P K t}
    (hsh_eq : ocStep2AdvShares α F (ocShift pivot δ rΔ ω) = ocStep2AdvShares α F ω)
    (hprof_eq : ocAcceptedProfile α F adv (ocShift pivot δ rΔ ω) = ocAcceptedProfile α F adv ω)
    (hL : ocAcceptedProfile α F adv ω = L₀) {j : P} (hj : (L₀ j).isSome) :
    ocCommittedSum α F adv (ocShift pivot δ rΔ ω) j = ocCommittedSum α F adv ω j + δ j := by
  set ω' := ocShift pivot δ rΔ ω
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hj
  have hpivMem : pivot j ∈ univ.filter (e · = 2) := mem_filter.mpr ⟨mem_univ _, hpivot2 j e he⟩
  have hpiv_rec (ω₁ : OCRandomness P K t) : gradedROutput α F (pivot j)
      (ocStep1Sched α F adv ω₁ (pivot j) j) ⟨fun _ _ => none⟩ j = ω₁.secrets (pivot j) j := by
    obtain ⟨a, ha, hsec⟩ := gradedVSS_verifiability h3t α hF (pivot j)
      (ocStep1Sched α F adv ω₁ (pivot j) j) (i₀ := j)
      (by simp [gradedSV_acceptance h3t α hF (hpivotF j)])
    simpa [ocStep1Sched] using (ha _ j).trans (hsec (hpivotF j))
  rw [ocCommittedSum_eq_sum_of_profile h3t α hF adv ω' (by rw [hprof_eq, hL, he]) j,
    ocCommittedSum_eq_sum_of_profile h3t α hF adv ω (by rw [hL, he]) j,
    ← add_sum_erase _ _ hpivMem, ← add_sum_erase _ _ hpivMem, hpiv_rec ω, hpiv_rec ω',
    sum_congr rfl fun d hd => congrArg (gradedROutput α F d · ⟨fun _ _ => none⟩ j)
      (show ocStep1Sched α F adv ω' d j = ocStep1Sched α F adv ω d j by
        rw [ocStep1Sched, ocStep1Sched, hsh_eq]
        simp [ω', ocShift, (mem_erase.mp hd).1])]
  simp [ω', ocShift, add_right_comm]

private theorem card_profile_fiber_le [Fintype K] {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (α : P ↪ K) (hα₀ : ∀ i : P, α i ≠ 0) {F : Finset P} (hF : F.card ≤ t)
    (adv : OCAdversary P K t F) (L₀ : P → Option (P → Fin 3))
    (v₁ v₂ : { j : P // (L₀ j).isSome } → K) :
    (Finset.univ.filter fun ω : OCRandomness P K t =>
      ocAcceptedProfile α F adv ω = L₀ ∧
        (fun j : { j : P // (L₀ j).isSome } => ocCommittedSum α F adv ω j.val) = v₁).card ≤
    (Finset.univ.filter fun ω : OCRandomness P K t =>
      ocAcceptedProfile α F adv ω = L₀ ∧
        (fun j : { j : P // (L₀ j).isSome } => ocCommittedSum α F adv ω j.val) = v₂).card := by
  classical
  rcases em (∃ ω₀, ocAcceptedProfile α F adv ω₀ = L₀) with ⟨ω₀, hL₀⟩ | hreach
  · obtain ⟨pivot, hpiv⟩ : ∃ pivot : P → P,
        ∀ j, pivot j ∉ F ∧ ∀ e, L₀ j = some e → e (pivot j) = 2 :=
      Classical.axiomOfChoice (r := fun j d => d ∉ F ∧ ∀ e, L₀ j = some e → e d = 2) fun j => by
        cases he : L₀ j with
        | none =>
          obtain ⟨d, -, hdF⟩ : ∃ d ∈ (univ : Finset P), d ∉ F := by finset_card
          exact ⟨d, hdF, by simp⟩
        | some e =>
          obtain ⟨g, hgF, hok⟩ := (ocAcceptedProfile_isSome_iff α F adv ω₀ j).mp (by simp [hL₀, he])
          have hcnt : Fintype.card P - t ≤ (univ.filter fun d : P => e d = 2).card :=
            Option.some.inj ((ocAcceptedProfile_eq_some_of_playerOK h3t α hF adv ω₀
              hgF hok).symm.trans (hL₀ ▸ he)) ▸ (decide_eq_true_eq.mp hok).2.2
          obtain ⟨d, hd, hdF⟩ : ∃ d ∈ univ.filter (fun d => e d = 2), d ∉ F := by finset_card
          exact ⟨d, hdF, fun _ h => Option.some.inj h ▸ (mem_filter.mp hd).2⟩
    let δ : P → K := fun j => if h : (L₀ j).isSome then v₂ ⟨j, h⟩ - v₁ ⟨j, h⟩ else 0
    have hrΔ := fun j : P => exists_gradedSV_secret_shift h3t α hα₀ hF (δ j)
    refine card_le_card_of_injOn (ocShift pivot δ fun j => (hrΔ j).choose) (fun ω hω => ?_)
      (Function.LeftInverse.injective (g := ocShift pivot (-δ) (-fun j => (hrΔ j).choose))
        fun ω => by ext d j <;> simp only [ocShift, Pi.neg_apply] <;> split_ifs <;> simp).injOn
    obtain ⟨hL, hv₁⟩ := (mem_filter.mp hω).2
    have hpres := ocShift_preserves_steps123 h3t α hF adv
      (fun j => (hpiv j).1) δ _ (fun j => (hrΔ j).choose_spec) ω
    exact mem_filter.mpr ⟨mem_univ _, hpres.2.trans hL, funext fun j => by
      simp [ocShift_committedSum h3t α hF adv (fun j => (hpiv j).1) (fun j => (hpiv j).2) δ _
        hpres.1 hpres.2 hL j.property, congrFun hv₁ j, δ, j.property]⟩
  · rw [filter_eq_empty_iff.mpr fun ω _ h => hreach ⟨ω, h.1⟩]
    exact Nat.zero_le _

private theorem toOuterMeasure_profile_mem_mul [Fintype K] {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (α : P ↪ K) (hα₀ : ∀ i : P, α i ≠ 0) {F : Finset P} (hF : F.card ≤ t)
    (adv : OCAdversary P K t F) (L₀ : P → Option (P → Fin 3))
    (W : Finset ({ j : P // (L₀ j).isSome } → K)) :
    (Cslib.Probability.PMF.uniformOfFintype (OCRandomness P K t)).toOuterMeasure
        {ω | ocAcceptedProfile α F adv ω = L₀ ∧
          (fun j : { j : P // (L₀ j).isSome } => ocCommittedSum α F adv ω j.val) ∈ W} *
      (Fintype.card K : ℝ≥0∞) ^ (Finset.univ.filter fun j : P => (L₀ j).isSome).card =
    (Cslib.Probability.PMF.uniformOfFintype (OCRandomness P K t)).toOuterMeasure
        {ω | ocAcceptedProfile α F adv ω = L₀} * (W.card : ℝ≥0∞) := by
  classical
  let f (ω : OCRandomness P K t) (j : { j : P // (L₀ j).isSome }) := ocCommittedSum α F adv ω j.val
  have hcard (U : Finset ({ j : P // (L₀ j).isSome } → K)) :
      (univ.filter fun ω => ocAcceptedProfile α F adv ω = L₀ ∧ f ω ∈ U).card =
      (univ.filter fun ω => ocAcceptedProfile α F adv ω = L₀ ∧ f ω = 0).card * U.card := by
    rw [card_eq_sum_card_fiberwise (f := f) (fun ω hω => (mem_filter.mp hω).2.2),
      sum_congr rfl fun w hw => ?_, sum_const, smul_eq_mul, mul_comm]
    rw [filter_filter, filter_congr (q := fun ω => ocAcceptedProfile α F adv ω = L₀ ∧ f ω = w)
      (fun _ _ => ⟨fun ⟨⟨hL, _⟩, heq⟩ => ⟨hL, heq⟩, fun ⟨hL, heq⟩ => ⟨⟨hL, heq.symm ▸ hw⟩, heq⟩⟩)]
    exact le_antisymm (card_profile_fiber_le h3t α hα₀ hF adv L₀ w 0)
      (card_profile_fiber_le h3t α hα₀ hF adv L₀ 0 w)
  have hU := hcard univ
  simp only [mem_univ, and_true, card_univ, Fintype.card_fun, Fintype.card_subtype] at hU
  change (uniformOfFintype (OCRandomness P K t)).toOuterMeasure
      {ω | ocAcceptedProfile α F adv ω = L₀ ∧ f ω ∈ W} * _ = _
  simp only [toOuterMeasure_uniformOfFintype, Set.mem_ofPred_eq,
    hcard W, hU, Nat.cast_mul, Nat.cast_pow]
  ring

/-- Static-fault intermediate step toward Lemma 7 of [Feldman and Micali][FeldmanMicali1997]
(§7.2, pp. 912–921; not full Theorem 3 — adaptive corruption and expected polynomial time remain
open under `#11037`): conditioned on any Step-3 accepted-list profile `L₀`, the committed sums
`{sum_j : j ∈ S(L₀)}` are uniformly and independently distributed over `K`: every target vector
`v : S(L₀) → K` has exact joint probability `|K|⁻¹ ^ |S(L₀)|` times `Pr(L = L₀)`. -/
theorem ocCommittedSum_uniform_conditioned [Fintype K] {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (α : P ↪ K) (hα₀ : ∀ i : P, α i ≠ 0) {F : Finset P} (hF : F.card ≤ t)
    (adv : OCAdversary P K t F) (L₀ : P → Option (P → Fin 3))
    (v : { j : P // (L₀ j).isSome } → K) :
    (Cslib.Probability.PMF.uniformOfFintype (OCRandomness P K t)).toOuterMeasure
        {ω | ocAcceptedProfile α F adv ω = L₀ ∧
          ∀ j : { j : P // (L₀ j).isSome }, ocCommittedSum α F adv ω j.val = v j} *
      (Fintype.card K : ℝ≥0∞) ^ (Finset.univ.filter fun j : P => (L₀ j).isSome).card =
    (Cslib.Probability.PMF.uniformOfFintype (OCRandomness P K t)).toOuterMeasure
        {ω | ocAcceptedProfile α F adv ω = L₀} := by
  classical
  simpa only [mem_singleton, funext_iff, card_singleton, Nat.cast_one, mul_one] using
    toOuterMeasure_profile_mem_mul h3t α hα₀ hF adv L₀ {v}

/-! ### 5. Exact Per-Bit Lower Bounds and Constant Fairness (Theorem 3, pp. 921–922) -/

private theorem ocProfile_all_ne_zero_prob [Fintype K] {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (α : P ↪ K) (hα₀ : ∀ i : P, α i ≠ 0) {F : Finset P} (hF : F.card ≤ t)
    (adv : OCAdversary P K t F) (L₀ : P → Option (P → Fin 3))
    {T : Finset P} (hT : T ⊆ Finset.univ.filter fun j : P => (L₀ j).isSome) :
    (Cslib.Probability.PMF.uniformOfFintype (OCRandomness P K t)).toOuterMeasure
        {ω | ocAcceptedProfile α F adv ω = L₀ ∧ ∀ j ∈ T, ocCommittedSum α F adv ω j ≠ 0} =
      (Cslib.Probability.PMF.uniformOfFintype (OCRandomness P K t)).toOuterMeasure
        {ω | ocAcceptedProfile α F adv ω = L₀} *
        (1 - (Fintype.card K : ℝ≥0∞)⁻¹) ^ T.card := by
  classical
  let S := { j : P // (L₀ j).isSome }
  let GoodV : Finset (S → K) := Fintype.piFinset fun j => if j.val ∈ T then univ.erase 0 else univ
  have hc₁ : (univ.filter fun j : S => j.val ∈ T).card = T.card :=
    card_bij (fun j _ => j.val) (by simp) (fun _ _ _ _ h => Subtype.ext h) fun j hj =>
      ⟨⟨j, (mem_filter.mp (hT hj)).2⟩, by simp [hj], rfl⟩
  let c₂ := (univ.filter fun j : S => j.val ∉ T).card
  have hGood : GoodV.card = (Fintype.card K - 1) ^ T.card * (Fintype.card K) ^ c₂ := by
    simp only [GoodV, c₂, Fintype.card_piFinset, apply_ite card,
      card_erase_of_mem (mem_univ (0 : K)), card_univ, prod_ite, prod_const, hc₁]
  have hSadd : T.card + c₂ = (univ.filter fun j : P => (L₀ j).isSome).card := by
    rw [← hc₁, card_filter_add_card_filter_not, card_univ, Fintype.card_subtype]
  have hG_eq : {ω : OCRandomness P K t | ocAcceptedProfile α F adv ω = L₀ ∧
        ∀ j ∈ T, ocCommittedSum α F adv ω j ≠ 0} =
      {ω | ocAcceptedProfile α F adv ω = L₀ ∧
        (fun j : S => ocCommittedSum α F adv ω j.val) ∈ GoodV} := Set.ext fun ω =>
    and_congr_right fun _ => by
      simp only [GoodV, Fintype.mem_piFinset]
      exact ⟨fun h j => by split_ifs with hj <;> simp [h j.val, hj],
        fun h j hj => by simpa [hj] using h ⟨j, (mem_filter.mp (hT hj)).2⟩⟩
  have hmul := hG_eq.symm ▸ toOuterMeasure_profile_mem_mul h3t α hα₀ hF adv L₀ GoodV
  have hK1 : (Fintype.card K : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  ennreal_to_real
  have hK : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmulR := congrArg ENNReal.toReal hmul
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ← hSadd, pow_add,
    hGood, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hmulR
  refine mul_right_cancel₀ (pow_ne_zero T.card hK) ?_
  rw [mul_assoc, ← mul_pow, sub_mul, one_mul, inv_mul_cancel₀ hK]
  exact mul_right_cancel₀ (pow_ne_zero _ hK) (by rw [mul_assoc, hmulR, ← mul_assoc])

private theorem sum_profile_partition [Fintype K] {t : ℕ} (α : P ↪ K) (F : Finset P)
    (adv : OCAdversary P K t F) (E : Set (OCRandomness P K t)) :
    (Cslib.Probability.PMF.uniformOfFintype (OCRandomness P K t)).toOuterMeasure E =
      ∑ L₀ : P → Option (P → Fin 3),
        (Cslib.Probability.PMF.uniformOfFintype (OCRandomness P K t)).toOuterMeasure
          ({ω | ocAcceptedProfile α F adv ω = L₀} ∩ E) := by
  classical
  conv_lhs => rw [show E = ⋃ L₀ ∈ (univ : Finset (P → Option (P → Fin 3))),
      ({ω | ocAcceptedProfile α F adv ω = L₀} ∩ E) from Set.ext fun _ => by simp]
  exact toOuterMeasure_biUnion_finset _ univ
    (fun _ _ _ _ hne => Set.disjoint_left.mpr fun _ h₁ h₂ => hne (h₁.1.symm.trans h₂.1))

private theorem sum_profile_eq_one [Fintype K] {t : ℕ} (α : P ↪ K) (F : Finset P)
    (adv : OCAdversary P K t F) :
    ∑ L₀ : P → Option (P → Fin 3),
      (Cslib.Probability.PMF.uniformOfFintype (OCRandomness P K t)).toOuterMeasure
        {ω | ocAcceptedProfile α F adv ω = L₀} = 1 := by
  have h := sum_profile_partition α F adv Set.univ
  simp only [Set.inter_univ] at h
  rw [← h, PMF.toOuterMeasure_apply]
  simpa only [Set.indicator_univ] using PMF.tsum_coe _

/-- Static-fault intermediate step toward Theorem 3 (first half, unanimous `false` / `0`) of
[Feldman and Micali][FeldmanMicali1997] (§7.2, p. 922; not full Theorem 3 — adaptive corruption
and expected polynomial time remain open under `#11037`): for any finite field `K` with non-zero
injective evaluation points `α : P ↪ K`, unanimous `false` among honest parties occurs with
probability at least `1 - (1 - |K|⁻¹) ^ (|P| - t)`. -/
theorem ocCoinLaw_false_ge [Fintype K] {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (α : P ↪ K) (hα₀ : ∀ i : P, α i ≠ 0) {F : Finset P} (hF : F.card ≤ t)
    (adv : OCAdversary P K t F) :
    1 - (1 - (Fintype.card K : ℝ≥0∞)⁻¹) ^ (Fintype.card P - t) ≤
      (ocCoinLaw α F adv).toOuterMeasure {r | ∀ i ∉ F, r i = false} := by
  classical
  rw [ocCoinLaw, PMF.toOuterMeasure_map_apply]
  have hsub : (ocOutput α F adv ⁻¹' {r | ∀ i ∉ F, r i = false})ᶜ ⊆
      {ω | ∀ j ∈ univ \ F, ocCommittedSum α F adv ω j ≠ 0} := fun ω hω j hj hzero =>
    hω fun i hiF => (ocOutput_eq_false_iff ..).mpr ⟨j, (ocSum_eq_committedSum_of_playerOK h3t α hF
      adv ω hiF (ocPlayerOK_honest h3t α hF adv ω (mem_sdiff.mp hj).2)).trans (congrArg some hzero)⟩
  refine one_sub_le_toOuterMeasure_of_compl_le _ _
    (((uniformOfFintype _).toOuterMeasure.mono hsub).trans ?_)
  change (uniformOfFintype (OCRandomness P K t)).toOuterMeasure _ ≤ _
  rw [sum_profile_partition α F adv]
  refine (sum_le_sum fun L₀ _ => ?_).trans_eq
    (by rw [← sum_mul, sum_profile_eq_one α F adv, one_mul])
  rcases em (∃ ω₀, ocAcceptedProfile α F adv ω₀ = L₀) with ⟨ω₀, rfl⟩ | hreach
  · exact (ocProfile_all_ne_zero_prob h3t α hα₀ hF adv _ fun j hj => mem_filter.mpr
        ⟨mem_univ _, (ocAcceptedProfile_isSome_iff ..).mpr
          ⟨j, (mem_sdiff.mp hj).2, ocPlayerOK_honest h3t α hF adv ω₀ (mem_sdiff.mp hj).2⟩⟩).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_right_of_le_one tsub_le_self (by finset_card)) zero_le)
  · refine (toOuterMeasure_eq_zero_of_forall_notMem_support _ ?_).trans_le zero_le
    exact fun ω _ h => hreach ⟨ω, h.1⟩

/-- Static-fault intermediate step toward Theorem 3 (second half, unanimous `true` / `1`) of
[Feldman and Micali][FeldmanMicali1997] (§7.2, p. 922; not full Theorem 3 — adaptive corruption
and expected polynomial time remain open under `#11037`): for any finite field `K` with non-zero
injective evaluation points `α : P ↪ K`, unanimous `true` among honest parties occurs with
probability at least `(1 - |K|⁻¹) ^ |P|`. -/
theorem ocCoinLaw_true_ge [Fintype K] {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (α : P ↪ K) (hα₀ : ∀ i : P, α i ≠ 0) {F : Finset P} (hF : F.card ≤ t)
    (adv : OCAdversary P K t F) :
    (1 - (Fintype.card K : ℝ≥0∞)⁻¹) ^ Fintype.card P ≤
      (ocCoinLaw α F adv).toOuterMeasure {r | ∀ i ∉ F, r i = true} := by
  classical
  rw [ocCoinLaw, PMF.toOuterMeasure_map_apply, sum_profile_partition α F adv]
  refine (by rw [← sum_mul, sum_profile_eq_one α F adv, one_mul] :
      (1 - (Fintype.card K : ℝ≥0∞)⁻¹) ^ Fintype.card P = _).trans_le (sum_le_sum fun L₀ _ => ?_)
  let S := univ.filter fun j : P => (L₀ j).isSome
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_right_of_le_one tsub_le_self (card_le_univ S)) zero_le).trans ?_
  rw [← ocProfile_all_ne_zero_prob h3t α hα₀ hF adv L₀ (Subset.refl S)]
  refine (uniformOfFintype _).toOuterMeasure.mono fun ω ⟨hL, hne⟩ =>
    ⟨hL, fun i hiF => (ocOutput_eq_true_iff ..).mpr fun j hsum => ?_⟩
  by_cases hok : ocPlayerOK α F adv ω i j = true
  · exact hne j
      (mem_filter.mpr ⟨mem_univ _, hL ▸ (ocAcceptedProfile_isSome_iff ..).mpr ⟨i, hiF, hok⟩⟩)
      (Option.some.inj ((ocSum_eq_committedSum_of_playerOK h3t α hF adv ω hiF hok).symm.trans hsum))
  · simp [ocSum, hok] at hsum

/-! ### 6. Explicit Constant Fairness and Canonical Bertrand-Prime Instantiation -/

/-- Static-fault intermediate step toward Theorem 3 of [Feldman and Micali][FeldmanMicali1997]
(§7.2, pp. 921–922; not full Theorem 3 — adaptive corruption and expected polynomial time remain
open under `#11037`) with the sharp field-size constant `1 - exp (-1 / 3) ≈ 0.283`: whenever
`3 * t < Fintype.card P`, `F.card ≤ t`, and `K` is a finite field with non-zero injective
`α : P ↪ K` and `Fintype.card K ≤ 2 * Fintype.card P`, Protocol `OC` is an oblivious common coin
with fairness `ENNReal.ofReal (1 - Real.exp (-1 / 3))`. -/
theorem ocCoinLaw_isObliviousCommonCoin_exp [Fintype K] {t : ℕ}
    (h3t : 3 * t < Fintype.card P) (α : P ↪ K) (hα₀ : ∀ i : P, α i ≠ 0)
    (hK2 : Fintype.card K ≤ 2 * Fintype.card P) {F : Finset P} (hF : F.card ≤ t)
    (adv : OCAdversary P K t F) :
    IsObliviousCommonCoin F (ENNReal.ofReal (1 - Real.exp (-1 / 3))) (ocCoinLaw α F adv) := by
  have hPK : Fintype.card P < Fintype.card K :=
    Fintype.card_lt_of_injective_of_notMem α α.injective fun ⟨i, hi⟩ => hα₀ i hi
  have hK1 : (Fintype.card K : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  rintro (_ | _)
  · refine le_trans ?_ (ocCoinLaw_false_ge h3t α hα₀ hF adv)
    ennreal_to_real
    linarith [show (1 - (Fintype.card K : ℝ)⁻¹) ^ (Fintype.card P - t) ≤ Real.exp (-1 / 3) by
      simpa [neg_div] using Real.one_sub_pow_le_exp
        (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)) (by
          rw [← div_eq_mul_inv, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
          cast_linarith [show Fintype.card K ≤ 3 * (Fintype.card P - t) by omega])]
  · refine le_trans ?_ (ocCoinLaw_true_ge h3t α hα₀ hF adv)
    ennreal_to_real
    linarith [Real.add_one_le_exp (-1 / 3),
      (by simpa [Real.exp_neg] using inv_strictAnti₀ (Real.exp_pos 1) Real.exp_one_lt_three :
        (3 : ℝ)⁻¹ < Real.exp (-1)),
      Real.exp_neg_one_le_one_sub_inv_pow
        (show (Fintype.card P : ℝ) + 1 ≤ Fintype.card K by exact_mod_cast hPK)]

/-- Static-fault intermediate step toward Theorem 3 of [Feldman and Micali][FeldmanMicali1997]
(§7.2, pp. 921–922; not full Theorem 3 — adaptive corruption and expected polynomial time remain
open under `#11037`) with clean rational constant `1 / 4`: whenever `3 * t < Fintype.card P`,
`F.card ≤ t`, and `K` is a finite field with non-zero injective `α : P ↪ K` and
`Fintype.card K ≤ 2 * Fintype.card P`, Protocol `OC` is an oblivious common coin with fairness
`1 / 4` (independent of `|P|`, `t`, and `adv`). -/
theorem ocCoinLaw_isObliviousCommonCoin_quarter [Fintype K] {t : ℕ}
    (h3t : 3 * t < Fintype.card P) (α : P ↪ K) (hα₀ : ∀ i : P, α i ≠ 0)
    (hK2 : Fintype.card K ≤ 2 * Fintype.card P) {F : Finset P} (hF : F.card ≤ t)
    (adv : OCAdversary P K t F) :
    IsObliviousCommonCoin F (1 / 4 : ℝ≥0∞) (ocCoinLaw α F adv) := by
  refine (ocCoinLaw_isObliviousCommonCoin_exp h3t α hα₀ hK2 hF adv).mono ?_
  have h := Real.exp_neg_le_one_sub_add_sq_div_two (x := 1 / 3) (by norm_num)
  norm_num [neg_div] at h
  have hnn : 0 ≤ 1 - Real.exp (-1 / 3) := by linarith
  ennreal_to_real
  linarith

end Protocol

/-- Static-fault intermediate step toward Theorem 3 of [Feldman and Micali][FeldmanMicali1997]
(§7.2, pp. 921–922; not full Theorem 3 — adaptive corruption and expected polynomial time remain
open under `#11037`) via Bertrand's postulate: for every finite party set `P` with
`3 * t < Fintype.card P`, there exist a prime `q` with `|P| < q ≤ 2 * |P|` and non-zero injective
evaluation points `α : P ↪ ZMod q` such that Protocol `OC` over `ZMod q` is a `1 / 4`-fair
oblivious common coin against every static-fault adversary (`F.card ≤ t`). -/
theorem exists_obliviousCommonCoin_quarter {P : Type*} [Fintype P] [DecidableEq P] {t : ℕ}
    (h3t : 3 * t < Fintype.card P) :
    ∃ (q : ℕ) (_ : Fact q.Prime) (α : P ↪ ZMod q),
      (∀ i : P, α i ≠ 0) ∧ q ≤ 2 * Fintype.card P ∧
      ∀ (F : Finset P), F.card ≤ t → ∀ (adv : OCAdversary P (ZMod q) t F),
        IsObliviousCommonCoin F (1 / 4 : ℝ≥0∞) (ocCoinLaw α F adv) := by
  obtain ⟨q, hqPrime, hnq, hq2n⟩ := Nat.exists_prime_lt_and_le_two_mul (Fintype.card P) (by omega)
  have : Fact q.Prime := ⟨hqPrime⟩
  let e := Fintype.equivFin P
  have hval (i : P) : (((e i).val + 1 : ℕ) : ZMod q).val = (e i).val + 1 :=
    ZMod.val_natCast_of_lt (by omega)
  let α : P ↪ ZMod q := ⟨fun i => (((e i).val + 1 : ℕ) : ZMod q), fun i j hij =>
    e.injective (Fin.ext (Nat.add_right_cancel (hval i ▸ hval j ▸ congrArg ZMod.val hij)))⟩
  have hα₀ : ∀ i : P, α i ≠ 0 := fun i hi =>
    Nat.succ_ne_zero (e i).val ((hval i).symm.trans ((congrArg ZMod.val hi).trans ZMod.val_zero))
  exact ⟨q, ⟨hqPrime⟩, α, hα₀, hq2n, fun F hF adv =>
    ocCoinLaw_isObliviousCommonCoin_quarter h3t α hα₀ (by simpa [ZMod.card] using hq2n) hF adv⟩

end Cslib.Distributed.Byzantine.ObliviousCommonCoin
