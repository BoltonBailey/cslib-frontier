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
  Cslib.Distributed.Byzantine.GradedVSS Finset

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

private theorem fin3_gap_le_one {a b : Fin 3} (hab : a = 2 → 1 ≤ b.val) (hba : b = 2 → 1 ≤ a.val) :
    a.val ≤ b.val + 1 ∧ b.val ≤ a.val + 1 := by
  have ha : a.val < 3 := Fin.isLt a
  have hb : b.val < 3 := Fin.isLt b
  have h1 : a.val = 2 → 1 ≤ b.val := fun h => hab (Fin.ext h)
  have h2 : b.val = 2 → 1 ≤ a.val := fun h => hba (Fin.ext h)
  omega

/-- Static-fault intermediate step toward Lemma 5 of [Feldman and Micali][FeldmanMicali1997]
(§7.2, p. 910; not full Theorem 3 — adaptive corruption and expected polynomial time remain open
under `#11037`): when `3 * t < Fintype.card P` and `F.card ≤ t`, every party `g` marks every
honest party `G ∉ F` as `ok` (`ocPlayerOK ... g G = true`). -/
theorem ocPlayerOK_honest {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) (adv : OCAdversary P K t F)
    (ω : OCRandomness P K t) {g G : P} (hG : G ∉ F) :
    ocPlayerOK α F adv ω g G = true := by
  have h2 : ocStep2Out α F adv ω G g = ⟨ocConfList α F adv ω G, 2⟩ :=
    validity h3t hF hG _ rfl g
  have hgap : ∀ h : P, (ocVerif α F adv ω h G g).val ≤ (ocConfList α F adv ω G h).val + 1 ∧
      (ocConfList α F adv ω G h).val ≤ (ocVerif α F adv ω h G g).val + 1 := fun h =>
    fin3_gap_le_one
      (fun ha => gradedSV_semiunanimity h3t α hF h _ ha G)
      (fun hb => gradedSV_semiunanimity h3t α hF h _ hb g)
  have hcnt : Fintype.card P - t ≤
      (Finset.univ.filter fun h : P => ocConfList α F adv ω G h = 2).card := by
    have hH : Fintype.card P - t ≤ (Finset.univ \ F).card := by finset_card
    refine hH.trans (Finset.card_le_card fun h hh => ?_)
    have hhF := (Finset.mem_sdiff.mp hh).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, gradedSV_acceptance h3t α hF hhF _ G⟩
  simp only [ocPlayerOK, h2, decide_eq_true_eq, true_and]
  exact ⟨hgap, hcnt⟩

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
    (ocStep2Out α F adv ω j g₁).val = (ocStep2Out α F adv ω j g₂).val := by
  simp only [ocPlayerOK, decide_eq_true_eq] at h₁ h₂
  have hp₁ : 1 ≤ (ocStep2Out α F adv ω j g₁).grade.val := by
    rw [h₁.1]
    decide
  have hp₂ : 1 ≤ (ocStep2Out α F adv ω j g₂).grade.val := by
    rw [h₂.1]
    decide
  exact agreement_of_pos_grade h3t hF j _ hp₁ hp₂

private theorem ocVerif_pos_of_playerOK {t : ℕ} (α : P ↪ K) {F : Finset P}
    (adv : OCAdversary P K t F) (ω : OCRandomness P K t) {g j d : P}
    (hok : ocPlayerOK α F adv ω g j = true)
    (hd : (ocStep2Out α F adv ω j g).val d = 2) :
    1 ≤ (ocVerif α F adv ω d j g).val := by
  simp only [ocPlayerOK, decide_eq_true_eq] at hok
  have hgap := (hok.2.1 d).2
  rw [hd] at hgap
  change 2 ≤ _ at hgap
  omega

private theorem ocCommittedSum_eq_sum {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) (adv : OCAdversary P K t F) (ω : OCRandomness P K t)
    {g j : P} (hg : g ∉ F) (hok : ocPlayerOK α F adv ω g j = true)
    (rsched : P → GradedRSchedule P K t) (G : P) :
    ocCommittedSum α F adv ω j =
      ∑ d ∈ Finset.univ.filter (fun d : P => (ocStep2Out α F adv ω j g).val d = 2),
        gradedROutput α F d (ocStep1Sched α F adv ω d j) (rsched d) G := by
  have hex : ∃ g' : P, g' ∉ F ∧ ocPlayerOK α F adv ω g' j = true := ⟨g, hg, hok⟩
  simp only [ocCommittedSum, hex, ↓reduceDIte]
  set g₀ := hex.choose
  have hg₀ : ocPlayerOK α F adv ω g₀ j = true := hex.choose_spec.2
  have heq : (ocStep2Out α F adv ω j g₀).val = (ocStep2Out α F adv ω j g).val :=
    ocStep2Out_eq_of_playerOK h3t α hF adv ω hg₀ hok
  rw [heq]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd2 : (ocStep2Out α F adv ω j g).val d = 2 := (Finset.mem_filter.mp hd).2
  obtain ⟨a, ha, _⟩ := gradedVSS_verifiability h3t α hF d (ocStep1Sched α F adv ω d j)
    (ocVerif_pos_of_playerOK α adv ω hok hd2)
  rw [ha ⟨fun _ _ => none⟩ g₀, ha (rsched d) G]

/-- Static-fault intermediate step toward Lemma 6 of [Feldman and Micali][FeldmanMicali1997]
(§7.2, pp. 910–912; not full Theorem 3 — adaptive corruption and expected polynomial time remain
open under `#11037`): for every player `j`, every honest party `g ∉ F` that marks `j` as `ok`
computes the exact same committed sum `ocCommittedSum α F adv ω j` (independent of `g` and of
`adv.step4Byz`). -/
theorem ocSum_eq_committedSum_of_playerOK {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) (adv : OCAdversary P K t F) (ω : OCRandomness P K t)
    {g j : P} (hg : g ∉ F) (hok : ocPlayerOK α F adv ω g j = true) :
    ocSum α F adv ω g j = some (ocCommittedSum α F adv ω j) := by
  simp only [ocSum, hok, ↓reduceIte]
  exact congrArg some
    (ocCommittedSum_eq_sum h3t α hF adv ω hg hok (fun d => adv.step4Byz ω d j) g).symm

/-- Whenever an honest party `g ∉ F` marks `j` as `ok`, the canonical Step-3 profile
`ocAcceptedProfile ... j` equals `some` of `g`'s accepted Step-2 confidence list. -/
theorem ocAcceptedProfile_eq_some_of_playerOK {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (α : P ↪ K) {F : Finset P} (hF : F.card ≤ t) (adv : OCAdversary P K t F)
    (ω : OCRandomness P K t) {g j : P} (hg : g ∉ F) (hok : ocPlayerOK α F adv ω g j = true) :
    ocAcceptedProfile α F adv ω j = some (ocStep2Out α F adv ω j g).val := by
  have hex : ∃ g' : P, g' ∉ F ∧ ocPlayerOK α F adv ω g' j = true := ⟨g, hg, hok⟩
  simp only [ocAcceptedProfile, hex, ↓reduceDIte]
  exact congrArg some (ocStep2Out_eq_of_playerOK h3t α hF adv ω hex.choose_spec.2 hok)

/-- Characterization of `(ocAcceptedProfile ... j).isSome`: some honest party marks `j` as `ok`. -/
theorem ocAcceptedProfile_isSome_iff {t : ℕ} (α : P ↪ K) (F : Finset P)
    (adv : OCAdversary P K t F) (ω : OCRandomness P K t) (j : P) :
    (ocAcceptedProfile α F adv ω j).isSome ↔
      ∃ g : P, g ∉ F ∧ ocPlayerOK α F adv ω g j = true := by
  unfold ocAcceptedProfile
  split_ifs with h
  · simp [h]
  · simp [h]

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
  have he := Option.some.inj
    ((ocAcceptedProfile_eq_some_of_playerOK h3t α hF adv ω hgF hok).symm.trans hprof)
  rw [ocCommittedSum_eq_sum h3t α hF adv ω hgF hok (fun _ => ⟨fun _ _ => none⟩) G, he]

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
  have hsh : ocStep2AdvShares α F ω' = ocStep2AdvShares α F ω := by
    funext h j b
    by_cases hc : h.val = pivot j
    · simp [ocStep2AdvShares, ω', ocShift, hc,
        (hshift j (ω.secrets (pivot j) j) (ω.polys (pivot j) j)).1 b.val b.property]
    · simp [ocStep2AdvShares, ω', ocShift, hc]
  have hviews : ocStep1AdvViews α F adv ω' = ocStep1AdvViews α F adv ω := by
    funext d j
    simp only [ocStep1AdvViews, ocStep1Sched, hsh]
    by_cases hc : d = pivot j
    · simpa [ω', ocShift, hc] using (hshift j (ω.secrets d j) (ω.polys d j)).2 (hc ▸ hpivot j) _
    · simp [ω', ocShift, hc]
  have hverif : ocVerif α F adv ω' = ocVerif α F adv ω := by
    funext d j i
    simp only [ocVerif, ocStep1Sched, hsh]
    by_cases hc : d = pivot j
    · simp [ω', ocShift, hc, gradedSV_acceptance h3t α hF (hpivot j)]
    · simp [ω', ocShift, hc]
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
  rw [ocCommittedSum_eq_sum_of_profile h3t α hF adv ω' (by rw [hprof_eq, hL, he]) j,
    ocCommittedSum_eq_sum_of_profile h3t α hF adv ω (by rw [hL, he]) j]
  have hpivMem : pivot j ∈ Finset.univ.filter (fun d : P => e d = 2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpivot2 j e he⟩
  have hpiv_rec : ∀ ω₁ : OCRandomness P K t,
      gradedROutput α F (pivot j) (ocStep1Sched α F adv ω₁ (pivot j) j)
        ⟨fun _ _ => none⟩ j = ω₁.secrets (pivot j) j := fun ω₁ => by
    have hv := gradedSV_acceptance h3t α hF (hpivotF j) (ocStep1Sched α F adv ω₁ (pivot j) j) j
    obtain ⟨a, ha, hsec⟩ := gradedVSS_verifiability h3t α hF (pivot j) _ (by rw [hv]; decide)
    simpa [ocStep1Sched] using (ha ⟨fun _ _ => none⟩ j).trans (hsec (hpivotF j))
  have hrest : ∀ d ≠ pivot j, ocStep1Sched α F adv ω' d j = ocStep1Sched α F adv ω d j :=
    fun d hd => by
      simp only [ocStep1Sched, hsh_eq]
      simp [ω', ocShift, hd]
  rw [← Finset.add_sum_erase _ _ hpivMem, ← Finset.add_sum_erase _ _ hpivMem,
    hpiv_rec ω, hpiv_rec ω', Finset.sum_congr rfl fun d hd =>
      congrArg (gradedROutput α F d · ⟨fun _ _ => none⟩ j) (hrest d (Finset.mem_erase.mp hd).1)]
  simp only [ω', ocShift, ↓reduceIte, add_right_comm]

private theorem exists_pivot_of_profile {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) (adv : OCAdversary P K t F) (ω₀ : OCRandomness P K t) :
    ∃ pivot : P → P, ∀ j, pivot j ∉ F ∧
      ∀ e, ocAcceptedProfile α F adv ω₀ j = some e → e (pivot j) = 2 := by
  classical
  refine Classical.axiomOfChoice (r := fun j d => d ∉ F ∧
    ∀ e, ocAcceptedProfile α F adv ω₀ j = some e → e d = 2) fun j => ?_
  cases he : ocAcceptedProfile α F adv ω₀ j with
  | none =>
      obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < (Finset.univ \ F).card by finset_card)
      exact ⟨d, (Finset.mem_sdiff.mp hd).2, by simp⟩
  | some e =>
      obtain ⟨g, hgF, hok⟩ := (ocAcceptedProfile_isSome_iff α F adv ω₀ j).mp (by simp [he])
      have heg := Option.some.inj
        ((ocAcceptedProfile_eq_some_of_playerOK h3t α hF adv ω₀ hgF hok).symm.trans he)
      simp only [ocPlayerOK, decide_eq_true_eq, heg] at hok
      have hcnt := hok.2.2
      obtain ⟨d, hd⟩ := Finset.card_pos.mp
        (show 0 < ((Finset.univ.filter fun d : P => e d = 2) \ F).card by finset_card)
      exact ⟨d, (Finset.mem_sdiff.mp hd).2, fun _ h =>
        Option.some.inj h ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).2⟩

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
  by_cases hreach : ∃ ω₀, ocAcceptedProfile α F adv ω₀ = L₀
  · obtain ⟨ω₀, hL₀⟩ := hreach
    obtain ⟨pivot, hpiv⟩ := exists_pivot_of_profile h3t α hF adv ω₀
    rw [hL₀] at hpiv
    let δ : P → K := fun j => if h : (L₀ j).isSome then v₂ ⟨j, h⟩ - v₁ ⟨j, h⟩ else 0
    have hrΔ := fun j : P => exists_gradedSV_secret_shift h3t α hα₀ hF (δ j)
    let φ := ocShift pivot δ (fun j => (hrΔ j).choose)
    refine Finset.card_le_card_of_injOn φ (fun ω hω => ?_)
      (Function.LeftInverse.injective (g := ocShift pivot (-δ) (-fun j => (hrΔ j).choose))
        fun ω => by ext d j <;> simp only [φ, ocShift, Pi.neg_apply] <;> split_ifs <;> simp).injOn
    obtain ⟨hL, hv₁⟩ := (Finset.mem_filter.mp hω).2
    have hpres := ocShift_preserves_steps123 h3t α hF adv (fun j => (hpiv j).1) δ _
      (fun j => (hrΔ j).choose_spec) ω
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpres.2.trans hL, funext fun j => ?_⟩
    rw [ocShift_committedSum h3t α hF adv (fun j => (hpiv j).1) (fun j => (hpiv j).2) δ _
      hpres.1 hpres.2 hL j.property, congrFun hv₁ j]
    simp [δ, j.property]
  · rw [Finset.filter_eq_empty_iff.mpr fun ω _ h => hreach ⟨ω, h.1⟩]
    exact Nat.zero_le _

private theorem card_profile_mem_eq_mul [Fintype K] {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (α : P ↪ K) (hα₀ : ∀ i : P, α i ≠ 0) {F : Finset P} (hF : F.card ≤ t)
    (adv : OCAdversary P K t F) (L₀ : P → Option (P → Fin 3))
    (W : Finset ({ j : P // (L₀ j).isSome } → K)) (v : { j : P // (L₀ j).isSome } → K) :
    (Finset.univ.filter fun ω : OCRandomness P K t =>
      ocAcceptedProfile α F adv ω = L₀ ∧
        (fun j : { j : P // (L₀ j).isSome } => ocCommittedSum α F adv ω j.val) ∈ W).card =
    (Finset.univ.filter fun ω : OCRandomness P K t =>
      ocAcceptedProfile α F adv ω = L₀ ∧
        (fun j : { j : P // (L₀ j).isSome } => ocCommittedSum α F adv ω j.val) = v).card *
      W.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun ω (j : { j : P // (L₀ j).isSome }) => ocCommittedSum α F adv ω j.val)
    (fun ω hω => (Finset.mem_filter.mp hω).2.2),
    Finset.sum_congr rfl fun w hw => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.filter_filter,
    Finset.filter_congr (q := fun ω => ocAcceptedProfile α F adv ω = L₀ ∧
      (fun j : { j : P // (L₀ j).isSome } => ocCommittedSum α F adv ω j.val) = w)
      (fun _ _ => ⟨fun ⟨⟨hL, _⟩, heq⟩ => ⟨hL, heq⟩, fun ⟨hL, heq⟩ => ⟨⟨hL, heq.symm ▸ hw⟩, heq⟩⟩)]
  exact le_antisymm (card_profile_fiber_le h3t α hα₀ hF adv L₀ w v)
    (card_profile_fiber_le h3t α hα₀ hF adv L₀ v w)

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
  have hcard_eq :
      (Finset.univ.filter fun ω : OCRandomness P K t => ocAcceptedProfile α F adv ω = L₀).card =
      (Finset.univ.filter fun ω => ocAcceptedProfile α F adv ω = L₀ ∧
        ∀ j : { j : P // (L₀ j).isSome }, ocCommittedSum α F adv ω j.val = v j).card *
        (Fintype.card K) ^ (Finset.univ.filter fun j : P => (L₀ j).isSome).card := by
    simpa only [Finset.mem_univ, and_true, Finset.card_univ, Fintype.card_fun,
      Fintype.card_subtype, funext_iff] using
      card_profile_mem_eq_mul h3t α hα₀ hF adv L₀ Finset.univ v
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
  simp only [Set.mem_ofPred_eq]
  rw [hcard_eq, Nat.cast_mul, Nat.cast_pow]
  ring

/-! ### 5. Exact Per-Bit Lower Bounds and Constant Fairness (Theorem 3, pp. 921–922) -/

private theorem card_nonzero_on_subset [Fintype K] {L₀ : P → Option (P → Fin 3)}
    {T : Finset P} (hT : T ⊆ Finset.univ.filter fun j : P => (L₀ j).isSome) :
    (Finset.univ.filter fun v : { j : P // (L₀ j).isSome } → K =>
      ∀ j : { j : P // (L₀ j).isSome }, j.val ∈ T → v j ≠ 0).card =
    (Fintype.card K - 1) ^ T.card *
      (Fintype.card K) ^ ((Finset.univ.filter fun j : P => (L₀ j).isSome) \ T).card := by
  classical
  let f : { j : P // (L₀ j).isSome } → Finset K :=
    fun j => if j.val ∈ T then Finset.univ.erase 0 else Finset.univ
  have hEq : (Finset.univ.filter fun v : { j : P // (L₀ j).isSome } → K =>
      ∀ j : { j : P // (L₀ j).isSome }, j.val ∈ T → v j ≠ 0) = Fintype.piFinset f := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, f]
    refine forall_congr' fun j => ?_
    split_ifs with hj <;> simp [hj]
  have hcard_in : (Finset.univ.filter fun j : { j : P // (L₀ j).isSome } => j.val ∈ T).card =
      T.card := by
    rw [show (Finset.univ.filter fun j : { j : P // (L₀ j).isSome } => j.val ∈ T) =
        T.subtype (fun j => (L₀ j).isSome) by ext j; simp,
      Finset.card_subtype, Finset.filter_true_of_mem fun j hj => (Finset.mem_filter.mp (hT hj)).2]
  have hcard_out : (Finset.univ.filter fun j : { j : P // (L₀ j).isSome } => j.val ∉ T).card =
      ((Finset.univ.filter fun j : P => (L₀ j).isSome) \ T).card := by
    rw [show (Finset.univ.filter fun j : { j : P // (L₀ j).isSome } => j.val ∉ T) =
        ((Finset.univ.filter fun j : P => (L₀ j).isSome) \ T).subtype (fun j => (L₀ j).isSome) by
        ext j; simp [j.property],
      Finset.card_subtype, Finset.filter_true_of_mem fun j hj =>
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2]
  rw [hEq, Fintype.card_piFinset]
  simp only [f, apply_ite Finset.card, Finset.card_erase_of_mem (Finset.mem_univ (0 : K)),
    Finset.card_univ, Finset.prod_ite, Finset.prod_const, hcard_in, hcard_out]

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
  let S := Finset.univ.filter fun j : P => (L₀ j).isSome
  let GoodV : Finset ({ j : P // (L₀ j).isSome } → K) :=
    Finset.univ.filter fun v => ∀ j : { j : P // (L₀ j).isSome }, j.val ∈ T → v j ≠ 0
  let G : Finset (OCRandomness P K t) := Finset.univ.filter fun ω =>
    ocAcceptedProfile α F adv ω = L₀ ∧ ∀ j ∈ T, ocCommittedSum α F adv ω j ≠ 0
  let A : Finset (OCRandomness P K t) :=
    Finset.univ.filter fun ω => ocAcceptedProfile α F adv ω = L₀
  have hG_eq : G = Finset.univ.filter fun ω =>
      ocAcceptedProfile α F adv ω = L₀ ∧
        (fun j : { j : P // (L₀ j).isSome } => ocCommittedSum α F adv ω j.val) ∈ GoodV := by
    ext ω
    simp only [G, GoodV, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hL, hne⟩ => ⟨hL, fun j hj => hne j.val hj⟩,
      fun ⟨hL, hne⟩ => ⟨hL, fun j hj => hne ⟨j, (Finset.mem_filter.mp (hT hj)).2⟩ hj⟩⟩
  have hG_card := hG_eq ▸ card_profile_mem_eq_mul h3t α hα₀ hF adv L₀ GoodV (fun _ => 0)
  have hA_card : A.card = (Finset.univ.filter fun ω => ocAcceptedProfile α F adv ω = L₀ ∧
      (fun j : { j : P // (L₀ j).isSome } => ocCommittedSum α F adv ω j.val) = fun _ => 0).card *
      (Fintype.card K) ^ S.card := by
    simpa only [A, Finset.mem_univ, and_true, Finset.card_univ, Fintype.card_fun,
      Fintype.card_subtype] using
      card_profile_mem_eq_mul h3t α hα₀ hF adv L₀ Finset.univ (fun _ => 0)
  have hSsplit : T.card + (S \ T).card = S.card := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hT]
  have hnat : G.card * (Fintype.card K) ^ T.card = A.card * (Fintype.card K - 1) ^ T.card := by
    rw [hG_card, hA_card, card_nonzero_on_subset hT, ← hSsplit, pow_add]
    ring
  have hK0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hKtop : (Fintype.card K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hKmul : (1 - (Fintype.card K : ℝ≥0∞)⁻¹) * (Fintype.card K : ℝ≥0∞) =
      ((Fintype.card K - 1 : ℕ) : ℝ≥0∞) := by
    rw [ENNReal.sub_mul (fun _ _ => hKtop), one_mul, ENNReal.inv_mul_cancel hK0 hKtop]
    conv_lhs => rw [← Nat.sub_add_cancel Fintype.card_pos]
    rw [Nat.cast_add, Nat.cast_one, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
  refine (ENNReal.mul_left_inj (pow_ne_zero T.card hK0) (ENNReal.pow_ne_top hKtop)).mp ?_
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
  simp only [Set.mem_ofPred_eq]
  change (G.card : ℝ≥0∞) * _ * _ = (A.card : ℝ≥0∞) * _ * _ * _
  have hnat' : (G.card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞) ^ T.card =
      (A.card : ℝ≥0∞) * ((Fintype.card K - 1 : ℕ) : ℝ≥0∞) ^ T.card := by
    exact_mod_cast hnat
  rw [mul_right_comm (G.card : ℝ≥0∞), hnat', mul_assoc ((A.card : ℝ≥0∞) * _), ← mul_pow, hKmul]
  ring

private theorem sum_profile_partition [Fintype K] {t : ℕ} (α : P ↪ K) (F : Finset P)
    (adv : OCAdversary P K t F) (E : Set (OCRandomness P K t)) :
    (Cslib.Probability.PMF.uniformOfFintype (OCRandomness P K t)).toOuterMeasure E =
      ∑ L₀ : P → Option (P → Fin 3),
        (Cslib.Probability.PMF.uniformOfFintype (OCRandomness P K t)).toOuterMeasure
          ({ω | ocAcceptedProfile α F adv ω = L₀} ∩ E) := by
  classical
  have hunion : E = ⋃ L₀ ∈ (Finset.univ : Finset (P → Option (P → Fin 3))),
      ({ω | ocAcceptedProfile α F adv ω = L₀} ∩ E) := by
    ext ω
    simp
  conv_lhs => rw [hunion]
  exact Cslib.Probability.PMF.toOuterMeasure_biUnion_finset _ Finset.univ
    (fun L₁ _ L₂ _ hne => Set.disjoint_left.mpr fun ω h₁ h₂ => hne (h₁.1.symm.trans h₂.1))

private theorem sum_profile_eq_one [Fintype K] {t : ℕ} (α : P ↪ K) (F : Finset P)
    (adv : OCAdversary P K t F) :
    ∑ L₀ : P → Option (P → Fin 3),
      (Cslib.Probability.PMF.uniformOfFintype (OCRandomness P K t)).toOuterMeasure
        {ω | ocAcceptedProfile α F adv ω = L₀} = 1 := by
  have h := sum_profile_partition α F adv Set.univ
  simp only [Set.inter_univ] at h
  rw [← h, PMF.toOuterMeasure_apply]
  simp only [Set.indicator_univ]
  exact PMF.tsum_coe _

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
  let μ := Cslib.Probability.PMF.uniformOfFintype (OCRandomness P K t)
  rw [ocCoinLaw, PMF.toOuterMeasure_map_apply]
  refine Cslib.Probability.PMF.one_sub_le_toOuterMeasure_of_compl_le μ _ ?_
  have hsub :
      (ocOutput α F adv ⁻¹' {r | ∀ i ∉ F, r i = false})ᶜ ⊆
      {ω | ∀ j ∈ Finset.univ \ F, ocCommittedSum α F adv ω j ≠ 0} := by
    intro ω hω j hj hzero
    apply hω
    intro i hiF
    have hjF : j ∉ F := (Finset.mem_sdiff.mp hj).2
    have hok : ocPlayerOK α F adv ω i j = true := ocPlayerOK_honest h3t α hF adv ω hjF
    have hsum : ocSum α F adv ω i j = some 0 :=
      (ocSum_eq_committedSum_of_playerOK h3t α hF adv ω hiF hok).trans (congrArg some hzero)
    simp only [ocOutput, Bool.not_eq_false', decide_eq_true_eq]
    exact ⟨j, hsum⟩
  refine (μ.toOuterMeasure.mono hsub).trans ?_
  change μ.toOuterMeasure {ω | ∀ j ∈ Finset.univ \ F, ocCommittedSum α F adv ω j ≠ 0} ≤ _
  rw [sum_profile_partition α F adv]
  have hterm : ∀ L₀ : P → Option (P → Fin 3),
      μ.toOuterMeasure
        ({ω | ocAcceptedProfile α F adv ω = L₀} ∩
          {ω | ∀ j ∈ Finset.univ \ F, ocCommittedSum α F adv ω j ≠ 0}) ≤
      μ.toOuterMeasure {ω | ocAcceptedProfile α F adv ω = L₀} *
        (1 - (Fintype.card K : ℝ≥0∞)⁻¹) ^ (Fintype.card P - t) := by
    intro L₀
    by_cases hreach : ∃ ω₀, ocAcceptedProfile α F adv ω₀ = L₀
    · obtain ⟨ω₀, hω₀⟩ := hreach
      have hHsub : Finset.univ \ F ⊆ Finset.univ.filter fun j : P => (L₀ j).isSome := by
        intro j hj
        have hjF := (Finset.mem_sdiff.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hω₀, ocAcceptedProfile_isSome_iff]
        exact ⟨j, hjF, ocPlayerOK_honest h3t α hF adv ω₀ hjF⟩
      have hHcard : Fintype.card P - t ≤ (Finset.univ \ F).card := by finset_card
      change μ.toOuterMeasure
        {ω | ocAcceptedProfile α F adv ω = L₀ ∧
          ∀ j ∈ Finset.univ \ F, ocCommittedSum α F adv ω j ≠ 0} ≤ _
      rw [ocProfile_all_ne_zero_prob h3t α hα₀ hF adv L₀ hHsub]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right_of_le_one tsub_le_self hHcard) zero_le
    · have hemp : ({ω | ocAcceptedProfile α F adv ω = L₀} ∩
          {ω | ∀ j ∈ Finset.univ \ F, ocCommittedSum α F adv ω j ≠ 0}) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun ω h => hreach ⟨ω, h.1⟩
      rw [hemp]
      simp
  exact (Finset.sum_le_sum fun L₀ _ => hterm L₀).trans_eq
    (by rw [← Finset.sum_mul, sum_profile_eq_one α F adv, one_mul])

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
  let μ := Cslib.Probability.PMF.uniformOfFintype (OCRandomness P K t)
  rw [ocCoinLaw, PMF.toOuterMeasure_map_apply, sum_profile_partition α F adv]
  have hterm : ∀ L₀ : P → Option (P → Fin 3),
      μ.toOuterMeasure {ω | ocAcceptedProfile α F adv ω = L₀} *
        (1 - (Fintype.card K : ℝ≥0∞)⁻¹) ^ Fintype.card P ≤
      μ.toOuterMeasure
        ({ω | ocAcceptedProfile α F adv ω = L₀} ∩
          (ocOutput α F adv ⁻¹' {r | ∀ i ∉ F, r i = true})) := by
    intro L₀
    let S := Finset.univ.filter fun j : P => (L₀ j).isSome
    have hsub : {ω | ocAcceptedProfile α F adv ω = L₀ ∧
          ∀ j ∈ S, ocCommittedSum α F adv ω j ≠ 0} ⊆
        {ω | ocAcceptedProfile α F adv ω = L₀} ∩
          (ocOutput α F adv ⁻¹' {r | ∀ i ∉ F, r i = true}) := by
      rintro ω ⟨hL, hne⟩
      refine ⟨hL, fun i hiF => ?_⟩
      simp only [ocOutput, Bool.not_eq_true', decide_eq_false_iff_not, not_exists]
      intro j hsum
      by_cases hok : ocPlayerOK α F adv ω i j = true
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hL, ocAcceptedProfile_isSome_iff]
          exact ⟨i, hiF, hok⟩⟩
        have heq := (ocSum_eq_committedSum_of_playerOK h3t α hF adv ω hiF hok).symm.trans hsum
        exact hne j hjS (Option.some.inj heq)
      · simp [ocSum, hok] at hsum
    have hScard : S.card ≤ Fintype.card P := Finset.card_le_univ S
    calc
      μ.toOuterMeasure {ω | ocAcceptedProfile α F adv ω = L₀} *
          (1 - (Fintype.card K : ℝ≥0∞)⁻¹) ^ Fintype.card P
        ≤ μ.toOuterMeasure {ω | ocAcceptedProfile α F adv ω = L₀} *
          (1 - (Fintype.card K : ℝ≥0∞)⁻¹) ^ S.card :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right_of_le_one tsub_le_self hScard) zero_le
      _ = μ.toOuterMeasure {ω | ocAcceptedProfile α F adv ω = L₀ ∧
            ∀ j ∈ S, ocCommittedSum α F adv ω j ≠ 0} :=
          (ocProfile_all_ne_zero_prob h3t α hα₀ hF adv L₀ (Subset.refl S)).symm
      _ ≤ _ := μ.toOuterMeasure.mono hsub
  exact (by rw [← Finset.sum_mul, sum_profile_eq_one α F adv, one_mul] :
      (1 - (Fintype.card K : ℝ≥0∞)⁻¹) ^ Fintype.card P =
        ∑ L₀ : P → Option (P → Fin 3),
          μ.toOuterMeasure {ω | ocAcceptedProfile α F adv ω = L₀} *
            (1 - (Fintype.card K : ℝ≥0∞)⁻¹) ^ Fintype.card P).trans_le
    (Finset.sum_le_sum fun L₀ _ => hterm L₀)

/-! ### 6. Explicit Constant Fairness and Canonical Bertrand-Prime Instantiation -/

private theorem real_one_sub_exp_neg_third_le {n t q : ℕ} (h3t : 3 * t < n)
    (hq : n < q) (hq2 : q ≤ 2 * n) :
    1 - Real.exp (-1 / 3) ≤ 1 - (1 - (q : ℝ)⁻¹) ^ (n - t) := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hp1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ q by omega))
  have hnt : q ≤ 3 * (n - t) := by omega
  have hc : (1 / 3 : ℝ) ≤ (n - t : ℕ) * (q : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hqpos]
    cast_linarith [hnt]
  have hle : (1 - (q : ℝ)⁻¹) ^ (n - t) ≤ Real.exp (-1 / 3) := by
    simpa [neg_div] using Real.one_sub_pow_le_exp hp1 hc
  linarith

private theorem one_sub_exp_neg_third_le_exp_neg_one :
    1 - Real.exp (-1 / 3) ≤ Real.exp (-1) := by
  have h1 : (-1 / 3 : ℝ) + 1 ≤ Real.exp (-1 / 3) := Real.add_one_le_exp (-1 / 3)
  have h2 : (3 : ℝ)⁻¹ < Real.exp (-1) := by
    simpa [Real.exp_neg] using inv_strictAnti₀ (Real.exp_pos 1) Real.exp_one_lt_three
  linarith

private theorem quarter_le_one_sub_exp_neg_third : (1 / 4 : ℝ) ≤ 1 - Real.exp (-1 / 3) := by
  have h := Real.exp_neg_le_one_sub_add_sq_div_two (x := 1 / 3) (by norm_num)
  norm_num [neg_div] at h
  linarith

private theorem ennreal_one_sub_inv_pow {q m : ℕ} (hq : 1 ≤ q) :
    (1 - (q : ℝ≥0∞)⁻¹) ^ m = ENNReal.ofReal ((1 - (q : ℝ)⁻¹) ^ m) := by
  have hq0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
  have hbase : 0 ≤ 1 - (q : ℝ)⁻¹ := by
    have : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hq)
    linarith
  rw [ENNReal.ofReal_pow hbase, ENNReal.ofReal_sub _ hq0, ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hq), ENNReal.ofReal_natCast]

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
    Fintype.card_lt_of_injective_of_notMem α α.injective (by rintro ⟨i, hi⟩; exact hα₀ i hi)
  have hK1 : 1 ≤ Fintype.card K := by omega
  intro b
  cases b with
  | false =>
      refine le_trans ?_ (ocCoinLaw_false_ge h3t α hα₀ hF adv)
      rw [ennreal_one_sub_inv_pow hK1]
      have hpow_nn : 0 ≤ (1 - (Fintype.card K : ℝ)⁻¹) ^ (Fintype.card P - t) :=
        pow_nonneg (by
          have : (Fintype.card K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hK1)
          linarith) _
      calc
        ENNReal.ofReal (1 - Real.exp (-1 / 3))
          ≤ ENNReal.ofReal (1 - (1 - (Fintype.card K : ℝ)⁻¹) ^ (Fintype.card P - t)) :=
            ENNReal.ofReal_le_ofReal (real_one_sub_exp_neg_third_le h3t hPK hK2)
        _ = 1 - ENNReal.ofReal ((1 - (Fintype.card K : ℝ)⁻¹) ^ (Fintype.card P - t)) := by
            rw [ENNReal.ofReal_sub _ hpow_nn, ENNReal.ofReal_one]
  | true =>
      refine le_trans ?_ (ocCoinLaw_true_ge h3t α hα₀ hF adv)
      rw [ennreal_one_sub_inv_pow hK1]
      exact ENNReal.ofReal_le_ofReal
        (one_sub_exp_neg_third_le_exp_neg_one.trans
          (Real.exp_neg_one_le_one_sub_inv_pow (by exact_mod_cast hPK)))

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
  calc
    (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by ennreal_to_real
    _ ≤ ENNReal.ofReal (1 - Real.exp (-1 / 3)) :=
      ENNReal.ofReal_le_ofReal quarter_le_one_sub_exp_neg_third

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
  have hn0 : Fintype.card P ≠ 0 := by omega
  obtain ⟨q, hqPrime, hnq, hq2n⟩ := Nat.exists_prime_lt_and_le_two_mul (Fintype.card P) hn0
  have : Fact q.Prime := ⟨hqPrime⟩
  let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let α : P ↪ ZMod q :=
    ⟨fun i => (((e i).val + 1 : ℕ) : ZMod q), fun i j hij => by
      have hi : (e i).val + 1 < q := by omega
      have hj : (e j).val + 1 < q := by omega
      have hval := congrArg ZMod.val hij
      rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
      exact e.injective (Fin.ext (by omega))⟩
  have hα₀ : ∀ i : P, α i ≠ 0 := fun i hi => by
    have hlt : (e i).val + 1 < q := by omega
    have hval : (((e i).val + 1 : ℕ) : ZMod q).val = (0 : ZMod q).val := congrArg ZMod.val hi
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
    omega
  refine ⟨q, ⟨hqPrime⟩, α, hα₀, hq2n, fun F hF adv =>
    ocCoinLaw_isObliviousCommonCoin_quarter h3t α hα₀ (by simpa [ZMod.card] using hq2n) hF adv⟩

end Cslib.Distributed.Byzantine.ObliviousCommonCoin
