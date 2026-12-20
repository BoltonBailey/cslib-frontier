/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Game.Notation
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Conditioning.Observation
import CslibFrontier.Probability.HockeyStick
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Symmetric private information retrieval with client preprocessing

This file models single-server symmetric private information retrieval (SPIR) with client
preprocessing in a restricted form of the model of
[Hoover, Persiano and Yeo, Section 6.1, Definition 6.1, pp. 50–51][HooverPersianoYeo2026], and
proves an original information-theoretic storage lower bound for it. That bound is **not**
Theorem 6.2 of the source: Theorem 6.2 is stated in the random oracle model and allows an
interactive online phase in which the client uses randomness. The bound here is for the plain
model, a one-round online phase and a deterministic online client (complemented by
`RandomizedScheme` for online-randomized clients). Its proof follows the counting
argument in the proof of Theorem 6.2 (p. 52). Page numbers are the printed page numbers of
arXiv:2607.06451v3 (September 2026).

The server holds an `n`-bit database `D : Fin n → Bool` and a random value `r : R` drawn once
from `rLaw` and shared between the offline setup and online query phases (with no per-client
server storage):

* **Offline phase** (`Scheme.setup`): a randomized protocol `setup D r : ProbComp (St × Toff)`
  that outputs the client's stored state `st : St` (where "`s`-bit client storage" is modeled by
  `Fintype.card St ≤ 2 ^ s`) and the public offline communication transcript `τoff : Toff`.
* **Online phase** (`Scheme.query`, `Scheme.answer`, `Scheme.reconstruct`): on a `k`-query batch
  tuple `Q : Fin k → Fin n` (ordered, repeats allowed), the client sends the upload message
  `τu = query st Q : Tu`, the server replies with the download message `τd = answer D r τu : Td`,
  and the client outputs `reconstruct st Q τd : Fin k → Bool`.

Unlike client-preprocessing PIR in `Cslib.Crypto.Protocols.PIR.Preprocessing.Scheme`, SPIR
shares server randomness `R` across the offline and online phases, takes a `k`-tuple of queries in
a single batch, and requires **data privacy** against the client in addition to query privacy
against the server [Hoover, Persiano and Yeo, Definition 6.1, pp. 50–51][HooverPersianoYeo2026]:

* `Scheme.IsCorrectWith ε` (`Scheme.IsCorrect` for `ε = 1`): for every database `D` and batch
  tuple `Q`, `Scheme.run D Q` outputs `D ∘ Q` with probability at least `ε`. As in Definition 6.1,
  `ε` is a success probability.
* `Scheme.IsPerfectlyPrivate` (`Scheme.IsPrivateWith δ`): for every
  database `D` and query tuples `Q₀, Q₁`, the server's view `(r, τoff, τu, τd)` has the same
  distribution (`Scheme.serverView`).
* `Scheme.IsPerfectlyDataPrivate` (`Scheme.IsDataPrivateWith γ`):
  for every query tuple `Q` and databases `D₀, D₁` agreeing on `Q` (`D₀ ∘ Q = D₁ ∘ Q`), the
  client's view `(st, τoff, τu, τd)` has the same distribution (`Scheme.clientView`).

The distinguishing games `Scheme.privacyGame` and `Scheme.dataPrivacyGame` are built with
`Cslib.Crypto.Game.withSetup` over `ProbComp.eval P.rLaw`.

## Modelling choices and scope

* **Restricted model.** `Scheme` is the plain model (no random oracle and no oracle-query
  bounds), with a single-round online phase in which `query`, `answer` and `reconstruct` are
  deterministic; all client randomness is sampled during `setup` and stored in `st : St`.
  `RandomizedScheme` extends this model to allow ephemeral client online randomness `ω : Ω` drawn
  during `Query` (Definition 6.1 allows an interactive two-party `Query` protocol with online
  client randomness). By disintegrating and resampling `ω` from its conditional law given `(st,
  τu)` (`RandomizedScheme.posteriorKernel`), the original counting bound `ε ≤ Fintype.card St /
  2 ^ k` holds for every online coin space `Ω`, finite or not
  (`RandomizedScheme.correct_le_card_div_two_pow`), and is complemented by the reference-law bound
  `RandomizedScheme.correct_le_of_reference` and the Sibson `α = ∞` maximal-leakage bound
  `RandomizedScheme.sum_correct_le_expMaxLeakage`. Like `Scheme.correct_le_card_div_two_pow`,
  these bounds are original plain-model extensions, not Theorem 6.2 of [HooverPersianoYeo2026].
* **Perfect, information-theoretic notions.** `Scheme.IsPerfectlyPrivate` and
  `Scheme.IsPerfectlyDataPrivate` are exact equalities of view distributions. They hold against
  every distinguisher, with no computational assumption. Definition 6.1 defines `δ`-privacy and
  `γ`-data privacy against efficient adversaries and calls a scheme perfectly private and
  perfectly data private when `δ = 0` and `γ = 0` (p. 51); we read `δ = γ = 0` as identical view
  distributions.
* **The bound.** When `2 ≤ n`, the two perfect notions make the online transcript
  `τon = (τu, τd)` independent of both `D` and `Q` (`Scheme.eval_onlineTranscript_eq`, the first
  step of the proof of Theorem 6.2). For `k ≤ n`, fixing an injective batch tuple `Q` and counting
  the at most `Fintype.card St` possible outputs of `reconstruct · Q τd` for each `τd` gives
  `ε ≤ Fintype.card St / 2 ^ k` (`Scheme.correct_le_card_div_two_pow`). With
  `Fintype.card St ≤ 2 ^ s` this gives `ε ≤ 2 ^ (s - k)` (`Scheme.correct_le_two_pow_sub`), so in
  the restricted model no scheme is `ε`-correct for `ε > 2 ^ (s - k)`. This matches the threshold
  stated in Theorem 6.2 of arXiv:2607.06451v3 (p. 52). `Scheme.batchSPIR_limitation` restates it
  with the threshold `ε > 1 - 2 ^ (s - k)` stated in the first version, arXiv:2607.06451v1
  (p. 46), which follows for `s < k` because then `2 ^ (s - k) ≤ 1 / 2 ≤ 1 - 2 ^ (s - k)`.
* **The `2 ≤ n` hypothesis** is necessary: at `n = k = 1`, `D₀ ∘ Q = D₁ ∘ Q` forces `D₀ = D₁`, so
  a zero-storage scheme (`Fintype.card St = 1 = 2 ^ 0`, `s = 0 < k = 1`) that sends `D 0` in `τd`
  is perfectly correct, perfectly private, and vacuously perfectly data private. The statement of
  Theorem 6.2, read literally (`s < k ≤ n`), also covers this case.
* **The hypotheses are jointly satisfiable.** For every `n` and `k`, the coordinate-wise toy
  scheme `parallelToyScheme` (in `Cslib.Crypto.Protocols.PIR.Symmetric.Toy`; not from the source)
  is perfectly correct, perfectly private for every batch tuple, and perfectly data private, so
  the bound is not vacuous for genuine batches `k ≥ 2`.
* **Omitted results (#6041, #4088).** Theorem 6.2 itself (random oracle model, interactive online
  phase, online client randomness), the random-oracle lower bounds of Sections 3–5, the
  shared-randomness statements Lemma 6.3 and Theorem 6.4, the PRF inner-product toy scheme of
  Section 6.3, and the generic-2PC construction of Sections 6.4–6.5 (Theorem 6.5) are not
  formalized here.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.Scheme`: `k`-batch SPIR with client
  preprocessing in the restricted model.
* `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.Scheme.run`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.Scheme.serverView`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.Scheme.clientView`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.Scheme.onlineTranscript`: execution and
  party views (Definition 6.1).
* `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.Scheme.IsCorrectWith`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.Scheme.IsCorrect`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.Scheme.IsPerfectlyPrivate`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.Scheme.IsPerfectlyPrivateOn`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.Scheme.IsPerfectlyDataPrivate`:
  correctness, privacy, and data privacy predicates.
* `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.Scheme.privacyGame`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.Scheme.dataPrivacyGame`:
  distinguishing games (whose advantages are written with canonical `Adv[…]`).
* `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.RandomizedScheme`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.RandomizedScheme.coinPosterior`,
  `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.RandomizedScheme.posteriorKernel`:
  extension with online client randomness `Ω` and database-independent posterior resampling
  kernel.

## Main results

* `Scheme.IsPerfectlyPrivate.advantage_privacyGame_eq_zero`,
  `Scheme.IsPerfectlyDataPrivate.advantage_dataPrivacyGame_eq_zero`:
  perfect privacy and perfect data privacy imply zero distinguishing advantage.
* `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.Scheme.eval_onlineTranscript_eq`:
  when `2 ≤ n`, perfect privacy and perfect data privacy make the online transcript distribution
  independent of both `D` and `Q` (a step of the proof of Theorem 6.2).
* `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.Scheme.correct_le_card_div_two_pow`:
  the original restricted-model bound `ε ≤ Fintype.card St / 2 ^ k` (not Theorem 6.2).
* `Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing.Scheme.batchSPIR_limitation`:
  in the restricted model, no `k`-batch SPIR scheme with `Fintype.card St ≤ 2 ^ s`, `s < k ≤ n`
  and `2 ≤ n` is `ε`-correct for `ε > 1 - 2 ^ (s - k)`, the threshold of arXiv:2607.06451v1
  (not Theorem 6.2).
* `RandomizedScheme.eval_run_eq_bind_posteriorKernel`,
  `RandomizedScheme.correct_le_of_reference`,
  `RandomizedScheme.correct_le_card_div_two_pow`,
  `RandomizedScheme.sum_correct_le_expMaxLeakage`: coin-oblivious posterior resampling,
  reference-law bound, storage barrier `ε ≤ Fintype.card St / 2 ^ k` for arbitrary `Ω`, and
  exponentiated Sibson `α = ∞` maximal-leakage bound (original plain-model extensions modeled on
  the counting argument of [HooverPersianoYeo2026], not Theorem 6.2).

## References

* [A. Hoover, G. Persiano, K. Yeo, *Lower Bounds for PIR with Preprocessing from Blackbox
  Cryptography*][HooverPersianoYeo2026], Section 6.1 (Definition 6.1, pp. 50–51) and Section 6.2
  (the proof of Theorem 6.2, p. 52). FOCS 2026; page numbers from arXiv:2607.06451v3.
-/
public section

namespace Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing

open Cslib.Probability
open scoped Cslib.Crypto ENNReal NNReal

/-- Extend a `k`-bit string `y : Fin k → Bool` to an `n`-bit database, padding coordinates
`i ≥ k` with `false`. -/
private def padDB {n k : ℕ} (y : Fin k → Bool) : Fin n → Bool :=
  fun i => if hi : i.val < k then y ⟨i.val, hi⟩ else false

private theorem padDB_comp_castLE {n k : ℕ} (hkn : k ≤ n) (y : Fin k → Bool) :
    padDB (n := n) y ∘ Fin.castLE hkn = y := by
  funext j
  simp [padDB, Fin.castLE]

/-- Shared 5-step transcript-independence hybrid chain for any transcript family `transcript`
satisfying query invariance and database invariance outside the queried indices. -/
private theorem eval_eq_of_marginal {n k : ℕ} {α : Type}
    (transcript : (Fin n → Bool) → (Fin k → Fin n) → ProbComp α) (hn : 2 ≤ n)
    (hpriv_on : ∀ D Q₀ Q₁, ProbComp.eval (transcript D Q₀) = ProbComp.eval (transcript D Q₁))
    (hdpriv_on : ∀ {D₀ D₁ : Fin n → Bool} {Q : Fin k → Fin n}, D₀ ∘ Q = D₁ ∘ Q →
      ProbComp.eval (transcript D₀ Q) = ProbComp.eval (transcript D₁ Q))
    (D₀ D₁ : Fin n → Bool) (Q₀ Q₁ : Fin k → Fin n) :
    ProbComp.eval (transcript D₀ Q₀) = ProbComp.eval (transcript D₁ Q₁) := by
  have := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j₀, j₁, hj⟩ := exists_pair_ne (Fin n)
  calc ProbComp.eval (transcript D₀ Q₀)
      = ProbComp.eval (transcript D₀ fun _ => j₀) := hpriv_on _ _ _
    _ = ProbComp.eval (transcript (Function.update D₁ j₀ (D₀ j₀)) fun _ => j₀) :=
        hdpriv_on (funext fun _ => by simp)
    _ = ProbComp.eval (transcript (Function.update D₁ j₀ (D₀ j₀)) fun _ => j₁) :=
        hpriv_on _ _ _
    _ = ProbComp.eval (transcript D₁ fun _ => j₁) :=
        hdpriv_on (funext fun _ => by simp [hj.symm])
    _ = ProbComp.eval (transcript D₁ Q₁) := hpriv_on _ _ _

/-- A `k`-batch single-server symmetric private information retrieval (SPIR) scheme with client
preprocessing for `n`-bit databases `D : Fin n → Bool`, shared server randomness `R`, client
storage type `St`, offline transcript `Toff`, online upload message `Tu`, and online download
message `Td` [Hoover, Persiano and Yeo, Definition 6.1, p. 50][HooverPersianoYeo2026]. -/
structure Scheme (n k : ℕ) (R St Toff Tu Td : Type) where
  /-- Distribution of the shared offline/online server randomness `R`. -/
  rLaw : ProbComp R
  /-- Offline two-party setup protocol: given the database `D` and server randomness `r`,
  outputs the client's stored state `st : St` and the offline transcript `τoff : Toff`. -/
  setup : (Fin n → Bool) → R → ProbComp (St × Toff)
  /-- Online client query function: given the client state `st` and `k`-query batch tuple `Q`,
  computes the upload message `τu : Tu`. -/
  query : St → (Fin k → Fin n) → Tu
  /-- Online server answer function: given the database `D`, server randomness `r`, and upload
  message `τu`, computes the download message `τd : Td`. -/
  answer : (Fin n → Bool) → R → Tu → Td
  /-- Online client reconstruction function: given the client state `st`, query tuple `Q`, and
  download message `τd`, reconstructs the `k`-bit batch answer `Fin k → Bool`. -/
  reconstruct : St → (Fin k → Fin n) → Td → (Fin k → Bool)

namespace Scheme

variable {n k : ℕ} {R St Toff Tu Td : Type}
variable (P : Scheme n k R St Toff Tu Td)

/-! ### Execution, party views, and transcripts (Definition 6.1) -/

/-- Client output on database `D` and query tuple `Q` for fixed server randomness `r`. -/
@[expose] def runAt (D : Fin n → Bool) (Q : Fin k → Fin n) (r : R) :
    ProbComp (Fin k → Bool) := do
  let (st, _) ← P.setup D r
  let τu := P.query st Q
  let τd := P.answer D r τu
  pure (P.reconstruct st Q τd)

/-- Full execution of the `k`-batch SPIR scheme on database `D` and query tuple `Q`. -/
@[expose] def run (D : Fin n → Bool) (Q : Fin k → Fin n) : ProbComp (Fin k → Bool) := do
  let r ← P.rLaw
  P.runAt D Q r

/-- The server's view `(r, τoff, τu, τd)` on database `D` and query tuple `Q` for fixed server
randomness `r` [Hoover, Persiano and Yeo, Definition 6.1, p. 51][HooverPersianoYeo2026]. -/
@[expose] def serverViewAt (D : Fin n → Bool) (Q : Fin k → Fin n) (r : R) :
    ProbComp (R × Toff × Tu × Td) := do
  let (st, τoff) ← P.setup D r
  let τu := P.query st Q
  let τd := P.answer D r τu
  pure (r, τoff, τu, τd)

/-- The server's view `(r, τoff, τu, τd)` on database `D` and query tuple `Q`
[Hoover, Persiano and Yeo, Definition 6.1, p. 51][HooverPersianoYeo2026]. -/
@[expose] def serverView (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp (R × Toff × Tu × Td) := do
  let r ← P.rLaw
  P.serverViewAt D Q r

/-- The client's view `(st, τoff, τu, τd)` on database `D` and query tuple `Q` for fixed server
randomness `r` [Hoover, Persiano and Yeo, Definition 6.1, p. 51][HooverPersianoYeo2026]. -/
@[expose] def clientViewAt (D : Fin n → Bool) (Q : Fin k → Fin n) (r : R) :
    ProbComp (St × Toff × Tu × Td) := do
  let (st, τoff) ← P.setup D r
  let τu := P.query st Q
  let τd := P.answer D r τu
  pure (st, τoff, τu, τd)

/-- The client's view `(st, τoff, τu, τd)` on database `D` and query tuple `Q`
[Hoover, Persiano and Yeo, Definition 6.1, p. 51][HooverPersianoYeo2026]. -/
@[expose] def clientView (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp (St × Toff × Tu × Td) := do
  let r ← P.rLaw
  P.clientViewAt D Q r

/-- The online transcript `τon = (τu, τd)` on database `D` and query tuple `Q` for fixed server
randomness `r`. -/
def onlineTranscriptAt (D : Fin n → Bool) (Q : Fin k → Fin n) (r : R) :
    ProbComp (Tu × Td) := do
  let (st, _) ← P.setup D r
  let τu := P.query st Q
  let τd := P.answer D r τu
  pure (τu, τd)

/-- The online transcript `τon = (τu, τd)` on database `D` and query tuple `Q`
[Hoover, Persiano and Yeo, Definition 6.1, p. 50][HooverPersianoYeo2026]. -/
def onlineTranscript (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp (Tu × Td) := do
  let r ← P.rLaw
  P.onlineTranscriptAt D Q r

/-- The online download transcript `τd` on database `D` and query tuple `Q`. -/
def onlineDownload (D : Fin n → Bool) (Q : Fin k → Fin n) : ProbComp Td :=
  Prod.snd <$> P.onlineTranscript D Q

/-! ### Correctness, privacy, and data privacy predicates (Definition 6.1) -/

/-- `ε`-correctness [Hoover, Persiano and Yeo, Definition 6.1, p. 50][HooverPersianoYeo2026]:
for every database `D` and batch query tuple `Q`, the client outputs `D ∘ Q` with probability
at least `ε`. -/
@[expose] def IsCorrectWith (ε : ℝ) : Prop :=
  ∀ (D : Fin n → Bool) (Q : Fin k → Fin n),
    ε ≤ (ProbComp.eval (P.run D Q) (D ∘ Q)).toReal

/-- Perfect correctness (`ε = 1` in Definition 6.1): for every database `D` and query tuple `Q`,
`P.run D Q` outputs `D ∘ Q` with probability `1`. -/
@[expose] def IsCorrect : Prop :=
  ∀ (D : Fin n → Bool) (Q : Fin k → Fin n),
    ProbComp.eval (P.run D Q) = PMF.pure (D ∘ Q)

/-- Perfect query privacy against the server (`δ = 0` in
[Hoover, Persiano and Yeo, Definition 6.1, p. 51][HooverPersianoYeo2026]): for every database `D`
and every pair of batch query tuples `Q₀, Q₁`, the server's view distribution is identical. -/
@[expose] def IsPerfectlyPrivate : Prop :=
  ∀ (D : Fin n → Bool) (Q₀ Q₁ : Fin k → Fin n),
    ProbComp.eval (P.serverView D Q₀) = ProbComp.eval (P.serverView D Q₁)

/-- Perfect query privacy restricted to batch tuples in a set `S` (used for schemes such as Toy 1
that are private on injective query tuples `{Q | Function.Injective Q}`). -/
@[expose] def IsPerfectlyPrivateOn (S : Set (Fin k → Fin n)) : Prop :=
  ∀ (D : Fin n → Bool), ∀ Q₀ ∈ S, ∀ Q₁ ∈ S,
    ProbComp.eval (P.serverView D Q₀) = ProbComp.eval (P.serverView D Q₁)

/-- Perfect data privacy against the client (`γ = 0` in
[Hoover, Persiano and Yeo, Definition 6.1, p. 51][HooverPersianoYeo2026]): for every query tuple
`Q` and databases `D₀, D₁` agreeing on `Q` (`D₀ ∘ Q = D₁ ∘ Q`), the client's view distribution
is identical. -/
@[expose] def IsPerfectlyDataPrivate : Prop :=
  ∀ (D₀ D₁ : Fin n → Bool) (Q : Fin k → Fin n),
    D₀ ∘ Q = D₁ ∘ Q →
      ProbComp.eval (P.clientView D₀ Q) = ProbComp.eval (P.clientView D₁ Q)

theorem isCorrect_iff_isCorrectWith_one : P.IsCorrect ↔ P.IsCorrectWith 1 := by
  refine forall_congr' fun D => forall_congr' fun Q => ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, PMF.pure_apply_self, ENNReal.toReal_one]
  · rw [← PMF.map_id (ProbComp.eval (P.run D Q)), Cslib.Probability.PMF.map_eq_pure_iff]
    intro y hy
    rwa [(PMF.apply_eq_one_iff _ _).mp (le_antisymm (PMF.coe_le_one _ _)
      (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_of_le_toReal h)), Set.mem_singleton_iff] at hy

theorem IsCorrect.isCorrectWith_one {P : Scheme n k R St Toff Tu Td} (h : P.IsCorrect) :
    P.IsCorrectWith 1 :=
  P.isCorrect_iff_isCorrectWith_one.mp h

theorem isPerfectlyPrivate_iff_isPerfectlyPrivateOn_univ :
    P.IsPerfectlyPrivate ↔ P.IsPerfectlyPrivateOn Set.univ :=
  ⟨fun h D Q₀ _ Q₁ _ => h D Q₀ Q₁, fun h D Q₀ Q₁ => h D Q₀ trivial Q₁ trivial⟩

theorem IsPerfectlyPrivate.isPerfectlyPrivateOn {P : Scheme n k R St Toff Tu Td}
    (h : P.IsPerfectlyPrivate) (S : Set (Fin k → Fin n)) : P.IsPerfectlyPrivateOn S :=
  fun D Q₀ _ Q₁ _ => h D Q₀ Q₁

/-! ### Distinguishing experiments, games, and advantages (Definition 6.1) -/

/-- The server privacy distinguishing experiment for fixed server randomness `r : R`. -/
def privacyExperimentAt (D : Fin n → Bool) (Q : Fin k → Fin n)
    (adv : (R × Toff × Tu × Td) → Experiment) (r : R) : Experiment :=
  P.serverViewAt D Q r >>= adv

/-- The server privacy distinguishing experiment on database `D`, query tuple `Q`, and
distinguisher `adv`. -/
def privacyExperiment (D : Fin n → Bool) (Q : Fin k → Fin n)
    (adv : (R × Toff × Tu × Td) → Experiment) : Experiment :=
  P.rLaw >>= P.privacyExperimentAt D Q adv

/-- The server privacy game built with `Game.withSetup` over the server randomness law
`ProbComp.eval P.rLaw`. -/
noncomputable def privacyGame (D : Fin n → Bool) (Q : Fin k → Fin n)
    (adv : (R × Toff × Tu × Td) → Experiment) : Game :=
  Game.withSetup (ProbComp.eval P.rLaw) (P.privacyExperimentAt D Q adv)

theorem eval_privacyExperiment_eq_privacyGame (D : Fin n → Bool) (Q : Fin k → Fin n)
    (adv : (R × Toff × Tu × Td) → Experiment) :
    ProbComp.eval (P.privacyExperiment D Q adv) = P.privacyGame D Q adv :=
  Experiment.eval_bind_eq_withSetup P.rLaw (P.privacyExperimentAt D Q adv)

theorem privacyExperiment_eq_serverView_bind (D : Fin n → Bool) (Q : Fin k → Fin n)
    (adv : (R × Toff × Tu × Td) → Experiment) :
    P.privacyExperiment D Q adv = (P.serverView D Q >>= adv) :=
  (bind_assoc P.rLaw (P.serverViewAt D Q) adv).symm

theorem advantage_privacyGame_eq_distAdvantage (D : Fin n → Bool) (Q₀ Q₁ : Fin k → Fin n)
    (adv : (R × Toff × Tu × Td) → Experiment) :
    Adv[P.privacyGame D Q₀ adv, P.privacyGame D Q₁ adv] =
      distAdvantage (P.serverView D Q₀) (P.serverView D Q₁) adv := by
  simp only [← eval_privacyExperiment_eq_privacyGame,
    privacyExperiment_eq_serverView_bind, distAdvantage, Experiment.advantage]

/-- **Novel to this library:** concrete bounded-advantage `δ`-privacy against every server
distinguisher `adv : (R × Toff × Tu × Td) → Experiment`. Closest source:
[Hoover, Persiano and Yeo, Definition 6.1, pp. 50–51][HooverPersianoYeo2026].

Deviations from [Hoover, Persiano and Yeo, Definition 6.1][HooverPersianoYeo2026]:
1. Concrete security at fixed parameters `(n, k)` against every computationally unbounded
   `Experiment` distinguisher instead of efficient adversaries in `1^λ`.
2. Plain model without random oracle access.
3. Restricted one-round deterministic-online-client preprocessing model (`Scheme`).

Plausibility: implied with `δ = 0` by `IsPerfectlyPrivate`
(`IsPerfectlyPrivate.isPrivateWith_zero`), and falsified for concrete parameters when
query-dependent leakage exceeds `δ`. -/
@[expose] def IsPrivateWith (δ : ℝ≥0) : Prop :=
  ∀ (D : Fin n → Bool) (Q₀ Q₁ : Fin k → Fin n) (adv : (R × Toff × Tu × Td) → Experiment),
    Adv[P.privacyGame D Q₀ adv, P.privacyGame D Q₁ adv] ≤ δ

/-- Perfect privacy implies zero privacy distinguishing advantage for every distinguisher `adv`. -/
theorem IsPerfectlyPrivate.advantage_privacyGame_eq_zero {P : Scheme n k R St Toff Tu Td}
    (h : P.IsPerfectlyPrivate) (D : Fin n → Bool) (Q₀ Q₁ : Fin k → Fin n)
    (adv : (R × Toff × Tu × Td) → Experiment) :
    Adv[P.privacyGame D Q₀ adv, P.privacyGame D Q₁ adv] = 0 := by
  rw [advantage_privacyGame_eq_distAdvantage]
  exact distAdvantage_eq_zero_of_eval_eq (h D Q₀ Q₁) adv

/-- Perfect privacy on `S` implies zero privacy distinguishing advantage for every `Q₀, Q₁ ∈ S`. -/
theorem IsPerfectlyPrivateOn.advantage_privacyGame_eq_zero {P : Scheme n k R St Toff Tu Td}
    {S : Set (Fin k → Fin n)} (h : P.IsPerfectlyPrivateOn S) (D : Fin n → Bool)
    {Q₀ Q₁ : Fin k → Fin n} (hQ₀ : Q₀ ∈ S) (hQ₁ : Q₁ ∈ S)
    (adv : (R × Toff × Tu × Td) → Experiment) :
    Adv[P.privacyGame D Q₀ adv, P.privacyGame D Q₁ adv] = 0 := by
  rw [advantage_privacyGame_eq_distAdvantage]
  exact distAdvantage_eq_zero_of_eval_eq (h D Q₀ hQ₀ Q₁ hQ₁) adv

theorem IsPerfectlyPrivate.isPrivateWith_zero {P : Scheme n k R St Toff Tu Td}
    (h : P.IsPerfectlyPrivate) : P.IsPrivateWith 0 :=
  fun D Q₀ Q₁ adv => le_of_eq (h.advantage_privacyGame_eq_zero D Q₀ Q₁ adv)

/-- The client data-privacy distinguishing experiment for fixed server randomness `r : R`. -/
def dataPrivacyExperimentAt (D : Fin n → Bool) (Q : Fin k → Fin n)
    (adv : (St × Toff × Tu × Td) → Experiment) (r : R) : Experiment :=
  P.clientViewAt D Q r >>= adv

/-- The client data-privacy distinguishing experiment on database `D`, query tuple `Q`, and
distinguisher `adv`. -/
def dataPrivacyExperiment (D : Fin n → Bool) (Q : Fin k → Fin n)
    (adv : (St × Toff × Tu × Td) → Experiment) : Experiment :=
  P.rLaw >>= P.dataPrivacyExperimentAt D Q adv

/-- The client data-privacy game built with `Game.withSetup` over the server randomness law
`ProbComp.eval P.rLaw`. -/
noncomputable def dataPrivacyGame (D : Fin n → Bool) (Q : Fin k → Fin n)
    (adv : (St × Toff × Tu × Td) → Experiment) : Game :=
  Game.withSetup (ProbComp.eval P.rLaw) (P.dataPrivacyExperimentAt D Q adv)

theorem eval_dataPrivacyExperiment_eq_dataPrivacyGame (D : Fin n → Bool) (Q : Fin k → Fin n)
    (adv : (St × Toff × Tu × Td) → Experiment) :
    ProbComp.eval (P.dataPrivacyExperiment D Q adv) = P.dataPrivacyGame D Q adv :=
  Experiment.eval_bind_eq_withSetup P.rLaw (P.dataPrivacyExperimentAt D Q adv)

theorem dataPrivacyExperiment_eq_clientView_bind (D : Fin n → Bool) (Q : Fin k → Fin n)
    (adv : (St × Toff × Tu × Td) → Experiment) :
    P.dataPrivacyExperiment D Q adv = (P.clientView D Q >>= adv) :=
  (bind_assoc P.rLaw (P.clientViewAt D Q) adv).symm

theorem advantage_dataPrivacyGame_eq_distAdvantage (D₀ D₁ : Fin n → Bool) (Q : Fin k → Fin n)
    (adv : (St × Toff × Tu × Td) → Experiment) :
    Adv[P.dataPrivacyGame D₀ Q adv, P.dataPrivacyGame D₁ Q adv] =
      distAdvantage (P.clientView D₀ Q) (P.clientView D₁ Q) adv := by
  simp only [← eval_dataPrivacyExperiment_eq_dataPrivacyGame,
    dataPrivacyExperiment_eq_clientView_bind, distAdvantage, Experiment.advantage]

/-- **Novel to this library:** concrete bounded-advantage `γ`-data privacy against every client
distinguisher `adv : (St × Toff × Tu × Td) → Experiment` on databases agreeing at `Q`. Closest
source: [Hoover, Persiano and Yeo, Definition 6.1, pp. 50–51][HooverPersianoYeo2026].

Deviations from [Hoover, Persiano and Yeo, Definition 6.1][HooverPersianoYeo2026]:
1. Concrete security at fixed parameters `(n, k)` against every computationally unbounded
   `Experiment` distinguisher instead of efficient adversaries in `1^λ`.
2. Plain model without random oracle access.
3. Restricted one-round deterministic-online-client preprocessing model (`Scheme`).

Plausibility: implied with `γ = 0` by `IsPerfectlyDataPrivate`
(`IsPerfectlyDataPrivate.isDataPrivateWith_zero`), and falsified when transcripts leak out-of-query
database entries. -/
@[expose] def IsDataPrivateWith (γ : ℝ≥0) : Prop :=
  ∀ (D₀ D₁ : Fin n → Bool) (Q : Fin k → Fin n),
    D₀ ∘ Q = D₁ ∘ Q →
      ∀ (adv : (St × Toff × Tu × Td) → Experiment),
        Adv[P.dataPrivacyGame D₀ Q adv, P.dataPrivacyGame D₁ Q adv] ≤ γ

/-- Perfect data privacy implies zero data-privacy distinguishing advantage for every
distinguisher `adv` whenever `D₀ ∘ Q = D₁ ∘ Q`. -/
theorem IsPerfectlyDataPrivate.advantage_dataPrivacyGame_eq_zero {P : Scheme n k R St Toff Tu Td}
    (h : P.IsPerfectlyDataPrivate) {D₀ D₁ : Fin n → Bool} {Q : Fin k → Fin n}
    (hD : D₀ ∘ Q = D₁ ∘ Q) (adv : (St × Toff × Tu × Td) → Experiment) :
    Adv[P.dataPrivacyGame D₀ Q adv, P.dataPrivacyGame D₁ Q adv] = 0 := by
  rw [advantage_dataPrivacyGame_eq_distAdvantage]
  exact distAdvantage_eq_zero_of_eval_eq (h D₀ D₁ Q hD) adv

theorem IsPerfectlyDataPrivate.isDataPrivateWith_zero {P : Scheme n k R St Toff Tu Td}
    (h : P.IsPerfectlyDataPrivate) : P.IsDataPrivateWith 0 :=
  fun _ _ _ hD adv => le_of_eq (h.advantage_dataPrivacyGame_eq_zero hD adv)

/-! ### Transcript independence (Section 6.2, first paragraph of Proof of Theorem 6.2) -/

theorem onlineTranscript_eq_map_serverView (D : Fin n → Bool) (Q : Fin k → Fin n) :
    P.onlineTranscript D Q = (fun (_, _, τu, τd) => (τu, τd)) <$> P.serverView D Q := by
  simp only [onlineTranscript, onlineTranscriptAt, serverView, serverViewAt, map_bind, map_pure]

theorem onlineTranscript_eq_map_clientView (D : Fin n → Bool) (Q : Fin k → Fin n) :
    P.onlineTranscript D Q = (fun (_, _, τu, τd) => (τu, τd)) <$> P.clientView D Q := by
  simp only [onlineTranscript, onlineTranscriptAt, clientView, clientViewAt, map_bind, map_pure]

theorem eval_onlineTranscript_eq_map_serverView (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp.eval (P.onlineTranscript D Q) =
      (ProbComp.eval (P.serverView D Q)).map (fun (_, _, τu, τd) => (τu, τd)) := by
  rw [P.onlineTranscript_eq_map_serverView D Q, ProbComp.eval_map]

theorem eval_onlineTranscript_eq_map_clientView (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp.eval (P.onlineTranscript D Q) =
      (ProbComp.eval (P.clientView D Q)).map (fun (_, _, τu, τd) => (τu, τd)) := by
  rw [P.onlineTranscript_eq_map_clientView D Q, ProbComp.eval_map]

/-- Perfect privacy makes the online transcript distribution independent of the query tuple `Q`. -/
theorem IsPerfectlyPrivate.eval_onlineTranscript_eq {P : Scheme n k R St Toff Tu Td}
    (hpriv : P.IsPerfectlyPrivate) (D : Fin n → Bool) (Q₀ Q₁ : Fin k → Fin n) :
    ProbComp.eval (P.onlineTranscript D Q₀) = ProbComp.eval (P.onlineTranscript D Q₁) := by
  rw [P.eval_onlineTranscript_eq_map_serverView D Q₀,
    P.eval_onlineTranscript_eq_map_serverView D Q₁, hpriv D Q₀ Q₁]

/-- Perfect data privacy makes the online transcript distribution invariant under changing the
database outside `Q`. -/
theorem IsPerfectlyDataPrivate.eval_onlineTranscript_eq {P : Scheme n k R St Toff Tu Td}
    (hdpriv : P.IsPerfectlyDataPrivate) {D₀ D₁ : Fin n → Bool} {Q : Fin k → Fin n}
    (hD : D₀ ∘ Q = D₁ ∘ Q) :
    ProbComp.eval (P.onlineTranscript D₀ Q) = ProbComp.eval (P.onlineTranscript D₁ Q) := by
  rw [P.eval_onlineTranscript_eq_map_clientView D₀ Q,
    P.eval_onlineTranscript_eq_map_clientView D₁ Q, hdpriv D₀ D₁ Q hD]

/-- **Online transcript independence** (the first step of the proof of
[Hoover, Persiano and Yeo, Theorem 6.2, p. 52][HooverPersianoYeo2026]): when `2 ≤ n`, perfect
privacy and perfect data privacy imply that the online transcript `τon = (τu, τd)` has the same
distribution for all databases `D₀, D₁` and all batch query tuples `Q₀, Q₁`. -/
theorem eval_onlineTranscript_eq {P : Scheme n k R St Toff Tu Td} (hn : 2 ≤ n)
    (hpriv : P.IsPerfectlyPrivate) (hdpriv : P.IsPerfectlyDataPrivate)
    (D₀ D₁ : Fin n → Bool) (Q₀ Q₁ : Fin k → Fin n) :
    ProbComp.eval (P.onlineTranscript D₀ Q₀) = ProbComp.eval (P.onlineTranscript D₁ Q₁) :=
  eval_eq_of_marginal P.onlineTranscript hn hpriv.eval_onlineTranscript_eq
    hdpriv.eval_onlineTranscript_eq D₀ D₁ Q₀ Q₁

/-- Updating a single database entry `i` preserves the online transcript distribution when
`2 ≤ n`. -/
theorem eval_onlineTranscript_update_eq {P : Scheme n k R St Toff Tu Td} (hn : 2 ≤ n)
    (hpriv : P.IsPerfectlyPrivate) (hdpriv : P.IsPerfectlyDataPrivate)
    (D : Fin n → Bool) (i : Fin n) (b : Bool) (Q : Fin k → Fin n) :
    ProbComp.eval (P.onlineTranscript (Function.update D i b) Q) =
      ProbComp.eval (P.onlineTranscript D Q) :=
  eval_onlineTranscript_eq hn hpriv hdpriv _ _ Q Q

/-- Under `2 ≤ n`, perfect privacy, and perfect data privacy, the download transcript `τd` has the
same distribution for all databases and query tuples. -/
theorem eval_onlineDownload_eq {P : Scheme n k R St Toff Tu Td} (hn : 2 ≤ n)
    (hpriv : P.IsPerfectlyPrivate) (hdpriv : P.IsPerfectlyDataPrivate)
    (D₀ D₁ : Fin n → Bool) (Q₀ Q₁ : Fin k → Fin n) :
    ProbComp.eval (P.onlineDownload D₀ Q₀) = ProbComp.eval (P.onlineDownload D₁ Q₁) := by
  simp only [onlineDownload, ProbComp.eval_map,
    eval_onlineTranscript_eq hn hpriv hdpriv D₀ D₁ Q₀ Q₁]

/-! ### Restricted-model batch bound (after the counting argument in the proof of Theorem 6.2) -/

/-- Auxiliary joint draw of the client state `st` and online download `τd`. -/
private def stateAndDownload (D : Fin n → Bool) (Q : Fin k → Fin n) : ProbComp (St × Td) := do
  let r ← P.rLaw
  let (st, _) ← P.setup D r
  let τu := P.query st Q
  let τd := P.answer D r τu
  pure (st, τd)

/-- The finite set of all `k`-bit strings that `reconstruct` can produce on query tuple `Q` and
download message `τd` as `st` ranges over `St`. -/
private def candidateOutputs [Fintype St] (Q : Fin k → Fin n) (τd : Td) :
    Finset (Fin k → Bool) :=
  Finset.univ.image (fun st : St => P.reconstruct st Q τd)

private theorem eval_run_le_onlineDownload_candidateOutputs [Fintype St]
    (D : Fin n → Bool) (Q : Fin k → Fin n) (y : Fin k → Bool) :
    ProbComp.eval (P.run D Q) y ≤
      (ProbComp.eval (P.onlineDownload D Q)).map
        (fun τd => decide (y ∈ P.candidateOutputs Q τd)) true := by
  have hrun : ProbComp.eval (P.run D Q) =
      (ProbComp.eval (P.stateAndDownload D Q)).map (fun (st, τd) => P.reconstruct st Q τd) := by
    simp only [run, runAt, stateAndDownload, pmf_norm]
  have hdl : ProbComp.eval (P.onlineDownload D Q) =
      (ProbComp.eval (P.stateAndDownload D Q)).map Prod.snd := by
    simp only [onlineDownload, onlineTranscript, onlineTranscriptAt, stateAndDownload, pmf_norm]
  rw [hrun, hdl, PMF.map_comp, PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun ⟨st, τd⟩ => ?_
  by_cases hy : y = P.reconstruct st Q τd <;> simp [hy, candidateOutputs]

/-- Core counting bound from database-independence of the online download distribution at the
canonical injective query tuple `Fin.castLE hkn`. -/
private theorem correct_le_card_div_two_pow_of_onlineDownload_eq [Fintype St] {ε : ℝ}
    (hkn : k ≤ n)
    (hdl : ∀ D₁ D₂ : Fin n → Bool,
      ProbComp.eval (P.onlineDownload D₁ (Fin.castLE hkn)) =
        ProbComp.eval (P.onlineDownload D₂ (Fin.castLE hkn)))
    (hcorr : P.IsCorrectWith ε) :
    ε ≤ (Fintype.card St : ℝ) / 2 ^ k := by
  let Q : Fin k → Fin n := Fin.castLE hkn
  let τLaw : PMF Td := ProbComp.eval (P.onlineDownload (fun _ => false) Q)
  have hsum_ennreal :
      (∑ y : Fin k → Bool, ProbComp.eval (P.run (padDB y) Q) y) ≤ (Fintype.card St : ℝ≥0∞) := by
    calc (∑ y : Fin k → Bool, ProbComp.eval (P.run (padDB y) Q) y)
        ≤ ∑ y : Fin k → Bool, τLaw.map (fun τd => decide (y ∈ P.candidateOutputs Q τd)) true :=
          Finset.sum_le_sum fun y _ => by
            simpa only [τLaw, Q, hdl (padDB y) (fun _ => false)] using
              P.eval_run_le_onlineDownload_candidateOutputs (padDB y) Q y
      _ = ∑' τd : Td, ∑ y : Fin k → Bool,
            if true = decide (y ∈ P.candidateOutputs Q τd) then τLaw τd else 0 := by
          simp only [PMF.map_apply,
            ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
          congr!
      _ ≤ ∑' τd : Td, (Fintype.card St : ℝ≥0∞) * τLaw τd :=
          tsum_le_tsum fun τd => by
            simp only [true_eq_decide_iff, ← Finset.sum_filter, Finset.filter_univ_mem,
              Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
              (Finset.card_image_le.trans_eq Finset.card_univ)) zero_le
      _ = (Fintype.card St : ℝ≥0∞) := by rw [ENNReal.tsum_mul_left, τLaw.tsum_coe, mul_one]
  ennreal_to_real at hsum_ennreal
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k), mul_comm]
  calc (2 : ℝ) ^ k * ε = ∑ _y : Fin k → Bool, ε := by simp [Finset.sum_const]
    _ ≤ ∑ y : Fin k → Bool, (ProbComp.eval (P.run (padDB y) Q) y).toReal :=
        Finset.sum_le_sum fun y _ => by
          simpa only [Q, padDB_comp_castLE hkn y] using hcorr (padDB y) Q
    _ ≤ (Fintype.card St : ℝ) := hsum_ennreal

/-- **Restricted-model batch storage bound.** This is not Theorem 6.2 of
[Hoover, Persiano and Yeo][HooverPersianoYeo2026], which is stated in the random oracle model and
allows an interactive online phase with online client randomness. It is an original
information-theoretic bound for the plain model with a one-round online phase and a deterministic
online client, proved by the counting argument in the proof of Theorem 6.2 (p. 52): if `2 ≤ n`,
`k ≤ n`, and `P` is `ε`-correct, perfectly private, and perfectly data private with finite client
state `St`, then `ε ≤ Fintype.card St / 2 ^ k`. -/
theorem correct_le_card_div_two_pow [Fintype St] {ε : ℝ} (hn : 2 ≤ n) (hkn : k ≤ n)
    (hpriv : P.IsPerfectlyPrivate) (hdpriv : P.IsPerfectlyDataPrivate)
    (hcorr : P.IsCorrectWith ε) :
    ε ≤ (Fintype.card St : ℝ) / 2 ^ k :=
  P.correct_le_card_div_two_pow_of_onlineDownload_eq hkn
    (fun D₁ D₂ => P.eval_onlineDownload_eq hn hpriv hdpriv D₁ D₂ _ _) hcorr

/-- In the restricted model of `correct_le_card_div_two_pow` (not Theorem 6.2), with `s`-bit
client storage (`Fintype.card St ≤ 2 ^ s`), `ε ≤ 2 ^ (s - k)`. So no scheme in this model is
`ε`-correct for `ε > 2 ^ (s - k)`, which matches the threshold stated in Theorem 6.2 of
[Hoover, Persiano and Yeo, p. 52][HooverPersianoYeo2026] (arXiv:2607.06451v3). -/
theorem correct_le_two_pow_sub [Fintype St] {s : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hkn : k ≤ n)
    (hst : Fintype.card St ≤ 2 ^ s) (hpriv : P.IsPerfectlyPrivate)
    (hdpriv : P.IsPerfectlyDataPrivate) (hcorr : P.IsCorrectWith ε) :
    ε ≤ (2 : ℝ) ^ ((s : ℤ) - (k : ℤ)) := by
  have hcore := P.correct_le_card_div_two_pow hn hkn hpriv hdpriv hcorr
  have hcard : (Fintype.card St : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast hst
  rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  exact hcore.trans (div_le_div_of_nonneg_right hcard (by positivity))

/-- In the restricted model of `correct_le_card_div_two_pow` (not Theorem 6.2), a perfectly
correct, perfectly private, and perfectly data-private `k`-batch SPIR scheme with `2 ≤ n` and
`k ≤ n` requires client state size at least `2 ^ k`. -/
theorem two_pow_le_card_state [Fintype St] (hn : 2 ≤ n) (hkn : k ≤ n)
    (hpriv : P.IsPerfectlyPrivate) (hdpriv : P.IsPerfectlyDataPrivate) (hcorr : P.IsCorrect) :
    2 ^ k ≤ Fintype.card St := by
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have hle := P.correct_le_card_div_two_pow hn hkn hpriv hdpriv hcorr.isCorrectWith_one
  rwa [le_div_iff₀ hpos, one_mul, ← Nat.cast_ofNat, ← Nat.cast_pow, Nat.cast_le] at hle

/-- **Restricted-model batch limitation.** This is not Theorem 6.2 of
[Hoover, Persiano and Yeo][HooverPersianoYeo2026], which is stated in the random oracle model and
allows an interactive online phase with online client randomness (tracked in #6041 and #4088). In
the restricted model of `correct_le_card_div_two_pow` (plain model, one online round, deterministic
online client), when `2 ≤ n`, `s < k ≤ n`, `Fintype.card St ≤ 2 ^ s`, and `ε > 1 - 2 ^ (s - k)`, no
`k`-batch SPIR scheme can be simultaneously `ε`-correct, perfectly private, and perfectly data
private. Here `ε` is a success probability as in Definition 6.1, and `1 - 2 ^ (s - k)` is the
threshold stated in the first version, arXiv:2607.06451v1 (p. 46). The pinned version,
arXiv:2607.06451v3, states `ε > 2 ^ (s - k)` (p. 52); that form is `correct_le_two_pow_sub`. -/
theorem batchSPIR_limitation [Fintype St] {s : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hsk : s < k)
    (hkn : k ≤ n) (hst : Fintype.card St ≤ 2 ^ s)
    (hε : 1 - (2 : ℝ) ^ ((s : ℤ) - (k : ℤ)) < ε) (hpriv : P.IsPerfectlyPrivate)
    (hdpriv : P.IsPerfectlyDataPrivate) : ¬ P.IsCorrectWith ε := by
  intro hcorr
  have hpow : (2 : ℝ) ^ ((s : ℤ) - (k : ℤ)) ≤ 1 / 2 := by
    simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (s : ℤ) - k ≤ -1)
  linarith [P.correct_le_two_pow_sub hn hkn hst hpriv hdpriv hcorr]

end Scheme

/-- Existential form of `Scheme.batchSPIR_limitation`. This is not Theorem 6.2 of
[Hoover, Persiano and Yeo][HooverPersianoYeo2026] (random oracle model, online client randomness;
tracked in #6041 and #4088): in the restricted model of `Scheme` (plain model, one online round,
deterministic online client), for `2 ≤ n`, `s < k ≤ n`, and `ε > 1 - 2 ^ (s - k)`, there does not
exist a `k`-batch SPIR scheme with `Fintype.card St ≤ 2 ^ s` that is `ε`-correct, perfectly
private, and perfectly data private. -/
theorem not_exists_scheme_of_lt {n k s : ℕ} {R St Toff Tu Td : Type} [Fintype St] {ε : ℝ}
    (hn : 2 ≤ n) (hsk : s < k) (hkn : k ≤ n) (hst : Fintype.card St ≤ 2 ^ s)
    (hε : 1 - (2 : ℝ) ^ ((s : ℤ) - (k : ℤ)) < ε) :
    ¬ ∃ P : Scheme n k R St Toff Tu Td,
      P.IsCorrectWith ε ∧ P.IsPerfectlyPrivate ∧ P.IsPerfectlyDataPrivate := by
  rintro ⟨P, hcorr, hpriv, hdpriv⟩
  exact P.batchSPIR_limitation hn hsk hkn hst hε hpriv hdpriv hcorr

/-! ### Online-randomized client extension (`RandomizedScheme`) -/

/-- Extension of `Scheme` in which the client also draws fresh online randomness `ω : Ω` from
`ωLaw` during the `Query` phase. As in Definition 6.1, `ω` is ephemeral to the online query and
is not part of the client's preprocessing state `st : St` in `clientView`.

By disintegrating and resampling `ω` from its conditional law given `(st, τu)`
(`RandomizedScheme.posteriorKernel`), the coin-oblivious bound
`RandomizedScheme.correct_le_card_div_two_pow` establishes `ε ≤ Fintype.card St / 2 ^ k` for
every online coin space `Ω` (without any `[Fintype Ω]` assumption or `|Ω|` factor). -/
structure RandomizedScheme (n k : ℕ) (R St Ω Toff Tu Td : Type) where
  /-- Distribution of the shared offline/online server randomness `R`. -/
  rLaw : ProbComp R
  /-- Distribution of the client's ephemeral online query randomness `Ω`. -/
  ωLaw : ProbComp Ω
  /-- Offline setup protocol. -/
  setup : (Fin n → Bool) → R → ProbComp (St × Toff)
  /-- Online client query function using stored state `st` and online coins `ω`. -/
  query : St → Ω → (Fin k → Fin n) → Tu
  /-- Online server answer function. -/
  answer : (Fin n → Bool) → R → Tu → Td
  /-- Online client reconstruction function using stored state `st` and online coins `ω`. -/
  reconstruct : St → Ω → (Fin k → Fin n) → Td → (Fin k → Bool)

namespace RandomizedScheme

variable {n k : ℕ} {R St Ω Toff Tu Td : Type}
variable (P : RandomizedScheme n k R St Ω Toff Tu Td)

/-- Full execution of `P` on database `D` and batch query tuple `Q`. -/
@[expose] def run (D : Fin n → Bool) (Q : Fin k → Fin n) : ProbComp (Fin k → Bool) := do
  let r ← P.rLaw
  let (st, _) ← P.setup D r
  let ω ← P.ωLaw
  let τu := P.query st ω Q
  let τd := P.answer D r τu
  pure (P.reconstruct st ω Q τd)

/-- Server view `(r, τoff, τu, τd)` on database `D` and query tuple `Q`. -/
@[expose] def serverView (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp (R × Toff × Tu × Td) := do
  let r ← P.rLaw
  let (st, τoff) ← P.setup D r
  let ω ← P.ωLaw
  let τu := P.query st ω Q
  let τd := P.answer D r τu
  pure (r, τoff, τu, τd)

/-- Client view `(st, τoff, τu, τd)` on database `D` and query tuple `Q` (without ephemeral
online coins `ω`, matching Definition 6.1). -/
@[expose] def clientView (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp (St × Toff × Tu × Td) := do
  let r ← P.rLaw
  let (st, τoff) ← P.setup D r
  let ω ← P.ωLaw
  let τu := P.query st ω Q
  let τd := P.answer D r τu
  pure (st, τoff, τu, τd)

/-- Online transcript `τon = (τu, τd)` on database `D` and query tuple `Q`. -/
@[expose] def onlineTranscript (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp (Tu × Td) := do
  let r ← P.rLaw
  let (st, _) ← P.setup D r
  let ω ← P.ωLaw
  let τu := P.query st ω Q
  let τd := P.answer D r τu
  pure (τu, τd)

/-- `ε`-correctness for a randomized-online-client scheme. -/
@[expose] def IsCorrectWith (ε : ℝ) : Prop :=
  ∀ (D : Fin n → Bool) (Q : Fin k → Fin n),
    ε ≤ (ProbComp.eval (P.run D Q) (D ∘ Q)).toReal

/-- Perfect server privacy for a randomized-online-client scheme. -/
@[expose] def IsPerfectlyPrivate : Prop :=
  ∀ (D : Fin n → Bool) (Q₀ Q₁ : Fin k → Fin n),
    ProbComp.eval (P.serverView D Q₀) = ProbComp.eval (P.serverView D Q₁)

/-- Perfect client data privacy for a randomized-online-client scheme. -/
@[expose] def IsPerfectlyDataPrivate : Prop :=
  ∀ (D₀ D₁ : Fin n → Bool) (Q : Fin k → Fin n),
    D₀ ∘ Q = D₁ ∘ Q →
      ProbComp.eval (P.clientView D₀ Q) = ProbComp.eval (P.clientView D₁ Q)

/-- The law of the client's output given its state `s` and online transcript `τ = (τu, τd)`:
resample the online coins from their conditional law given `query s ω Q = τu`, then reconstruct. -/
noncomputable def coinPosterior (Q : Fin k → Fin n) (s : St) (τ : Tu × Td) :
    PMF (Fin k → Bool) :=
  (Cslib.Probability.PMF.conditionalSnd
    ((ProbComp.eval P.ωLaw).map fun ω => (P.query s ω Q, ω)) τ.1).map
    fun ω => P.reconstruct s ω Q τ.2

/-- The client's output law given its view `(st, τoff, τu, τd)`. It depends neither on the database
nor on the server randomness, nor on `τoff`. -/
@[expose] noncomputable def posteriorKernel (Q : Fin k → Fin n) :
    St × Toff × Tu × Td → PMF (Fin k → Bool)
  | (s, _, τu, τd) => P.coinPosterior Q s (τu, τd)

/-- Unfolding lemma for `posteriorKernel`, showing its dependence solely on `(s, τu, τd)`. -/
@[simp] theorem posteriorKernel_apply (Q : Fin k → Fin n) (s : St) (τoff : Toff)
    (τu : Tu) (τd : Td) :
    P.posteriorKernel Q (s, τoff, τu, τd) = P.coinPosterior Q s (τu, τd) := rfl

/-- `posteriorKernel` does not depend on the offline transcript `τoff`. -/
theorem posteriorKernel_indep_off (Q : Fin k → Fin n) (s : St) (τoff₀ τoff₁ : Toff)
    (τu : Tu) (τd : Td) :
    P.posteriorKernel Q (s, τoff₀, τu, τd) = P.posteriorKernel Q (s, τoff₁, τu, τd) := rfl

/-- **Posterior resampling.** The client's output is the database-independent kernel
`posteriorKernel` applied to its view. -/
theorem eval_run_eq_bind_posteriorKernel (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp.eval (P.run D Q) = (ProbComp.eval (P.clientView D Q)).bind (P.posteriorKernel Q) := by
  simp only [run, clientView, pmf_norm]
  refine congrArg _ (funext fun r => congrArg _ (funext fun x => ?_))
  simpa [posteriorKernel, coinPosterior, Function.comp_def] using
    PMF.bind_pure_eq_bind_conditionalSnd_map (ProbComp.eval P.ωLaw)
      (fun ω => P.query x.1 ω Q) (fun τu ω => P.reconstruct x.1 ω Q (P.answer D r τu))

/-- Marginal projection from `serverView` to `onlineTranscript`. -/
theorem eval_onlineTranscript_eq_map_serverView (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp.eval (P.onlineTranscript D Q) =
      (ProbComp.eval (P.serverView D Q)).map (fun (_, _, τu, τd) => (τu, τd)) := by
  simp only [onlineTranscript, serverView, pmf_norm]

/-- Marginal projection from `clientView` to `onlineTranscript`. -/
theorem eval_onlineTranscript_eq_map_clientView (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp.eval (P.onlineTranscript D Q) =
      (ProbComp.eval (P.clientView D Q)).map (fun (_, _, τu, τd) => (τu, τd)) := by
  simp only [onlineTranscript, clientView, pmf_norm]

variable {P} in
/-- Perfect privacy makes the online transcript distribution independent of the query tuple `Q`. -/
theorem IsPerfectlyPrivate.eval_onlineTranscript_eq (hpriv : P.IsPerfectlyPrivate)
    (D : Fin n → Bool) (Q₀ Q₁ : Fin k → Fin n) :
    ProbComp.eval (P.onlineTranscript D Q₀) = ProbComp.eval (P.onlineTranscript D Q₁) := by
  rw [P.eval_onlineTranscript_eq_map_serverView D Q₀,
    P.eval_onlineTranscript_eq_map_serverView D Q₁, hpriv D Q₀ Q₁]

variable {P} in
/-- Perfect data privacy makes the online transcript distribution invariant under changing `D`
outside `Q`. -/
theorem IsPerfectlyDataPrivate.eval_onlineTranscript_eq (hdpriv : P.IsPerfectlyDataPrivate)
    {D₀ D₁ : Fin n → Bool} {Q : Fin k → Fin n} (hD : D₀ ∘ Q = D₁ ∘ Q) :
    ProbComp.eval (P.onlineTranscript D₀ Q) = ProbComp.eval (P.onlineTranscript D₁ Q) := by
  rw [P.eval_onlineTranscript_eq_map_clientView D₀ Q,
    P.eval_onlineTranscript_eq_map_clientView D₁ Q, hdpriv D₀ D₁ Q hD]

variable {P} in
/-- When `2 ≤ n`, perfect privacy and perfect data privacy make `P.onlineTranscript D Q`
independent of both `D` and `Q`. -/
theorem eval_onlineTranscript_eq (hn : 2 ≤ n) (hpriv : P.IsPerfectlyPrivate)
    (hdpriv : P.IsPerfectlyDataPrivate) (D₀ D₁ : Fin n → Bool) (Q₀ Q₁ : Fin k → Fin n) :
    ProbComp.eval (P.onlineTranscript D₀ Q₀) = ProbComp.eval (P.onlineTranscript D₁ Q₁) :=
  eval_eq_of_marginal P.onlineTranscript hn hpriv.eval_onlineTranscript_eq
    hdpriv.eval_onlineTranscript_eq D₀ D₁ Q₀ Q₁

private noncomputable def postMass [Fintype St] (Q : Fin k → Fin n) (y : Fin k → Bool)
    (τ : Tu × Td) : ℝ≥0∞ :=
  min 1 (∑ s : St, P.coinPosterior Q s τ y)

private theorem eval_run_eq_bind_coinPosterior (D : Fin n → Bool) (Q : Fin k → Fin n) :
    ProbComp.eval (P.run D Q) =
      ((ProbComp.eval (P.clientView D Q)).map (fun (s, _, τu, τd) => (s, (τu, τd)))).bind
        (fun p => P.coinPosterior Q p.1 p.2) := by
  rw [P.eval_run_eq_bind_posteriorKernel, PMF.bind_map]
  rfl

private theorem eval_run_apply_le [Fintype St] (D : Fin n → Bool) (Q : Fin k → Fin n)
    (y : Fin k → Bool) :
    ProbComp.eval (P.run D Q) y ≤
      ∑' τ, ProbComp.eval (P.onlineTranscript D Q) τ * P.postMass Q y τ := by
  let M : PMF ((Tu × Td) × St) :=
    (ProbComp.eval (P.clientView D Q)).map fun (s, _, τu, τd) => ((τu, τd), s)
  have hM : ProbComp.eval (P.run D Q) = M.bind fun p => P.coinPosterior Q p.2 p.1 := by
    simp only [M, P.eval_run_eq_bind_posteriorKernel, pmf_norm]
    rfl
  have hT : ProbComp.eval (P.onlineTranscript D Q) = M.map Prod.fst := by
    simp only [M, eval_onlineTranscript_eq_map_clientView, pmf_norm]
  rw [hT, hM, PMF.bind_apply, tsum_prod']
  refine tsum_le_tsum fun τ => ?_
  rw [tsum_fintype, Cslib.Probability.PMF.map_fst_apply, tsum_fintype]
  unfold postMass
  rcases le_total 1 (∑ s : St, P.coinPosterior Q s τ y) with h | h
  · rw [min_eq_left h, mul_one]
    exact Finset.sum_le_sum fun s _ => mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
  · rw [min_eq_right h, Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun s => P.coinPosterior Q s τ y)
        (fun _ _ => zero_le) (Finset.mem_univ s)) zero_le

private theorem sum_postMass_le [Fintype St] (Q : Fin k → Fin n) (τ : Tu × Td) :
    ∑ y, P.postMass Q y τ ≤ Fintype.card St := by
  calc ∑ y, P.postMass Q y τ ≤ ∑ y, ∑ s : St, P.coinPosterior Q s τ y :=
        Finset.sum_le_sum fun y _ => min_le_right _ _
    _ = ∑ s : St, ∑ y, P.coinPosterior Q s τ y := Finset.sum_comm
    _ = Fintype.card St := by
        simp [show ∀ s, ∑ y, P.coinPosterior Q s τ y = 1 from fun s => by
          simpa [tsum_fintype] using (P.coinPosterior Q s τ).tsum_coe]

/-- **Reference-law bound** (original plain-model extension, not Theorem 6.2). If every database
`D y` (with `D y ∘ Q = y`; this hypothesis entails `Function.Injective Q` and hence `k ≤ n`) has
an online transcript `η`-close (`CloseTo`) to a fixed law `μ`, then `ε ≤ |St| / 2 ^ k + η`. -/
theorem correct_le_of_reference [Fintype St] {ε : ℝ} (Q : Fin k → Fin n)
    (D : (Fin k → Bool) → Fin n → Bool) (hD : ∀ y, D y ∘ Q = y) (μ : PMF (Tu × Td)) (η : ℝ≥0)
    (hT : ∀ y, CloseTo (ProbComp.eval (P.onlineTranscript (D y) Q)) μ η)
    (hcorr : P.IsCorrectWith ε) :
    ε ≤ (Fintype.card St : ℝ) / 2 ^ k + η := by
  have hsum : ∑ y, ProbComp.eval (P.run (D y) Q) y ≤ (Fintype.card St : ℝ≥0∞) + 2 ^ k * η := by
    calc ∑ y, ProbComp.eval (P.run (D y) Q) y
        ≤ ∑ y, (∑' τ, μ τ * P.postMass Q y τ + η) := Finset.sum_le_sum fun y _ =>
          (P.eval_run_apply_le (D y) Q y).trans
            (PMF.tsum_mul_le_add_of_closeTo (hT y) fun τ => min_le_left _ _)
      _ = ∑' τ, μ τ * ∑ y, P.postMass Q y τ + 2 ^ k * η := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), Finset.mul_sum]
      _ ≤ ∑' τ, μ τ * (Fintype.card St : ℝ≥0∞) + 2 ^ k * η := by
          gcongr with τ
          exact P.sum_postMass_le Q τ
      _ = (Fintype.card St : ℝ≥0∞) + 2 ^ k * η := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  ennreal_to_real at hsum
  have hε : (2 : ℝ) ^ k * ε ≤ ∑ y : Fin k → Bool, (ProbComp.eval (P.run (D y) Q) y).toReal := by
    calc (2 : ℝ) ^ k * ε = ∑ _y : Fin k → Bool, ε := by simp [Finset.sum_const]
      _ ≤ ∑ y : Fin k → Bool, (ProbComp.eval (P.run (D y) Q) y).toReal :=
          Finset.sum_le_sum fun y _ => by simpa only [hD y] using hcorr (D y) Q
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_add' _ _ _ hpos.ne', le_div_iff₀ hpos]
  linarith

variable {P} in
/-- **Coin-oblivious batch storage bound** (original plain-model extension, not Theorem 6.2 of
[HooverPersianoYeo2026]): if `2 ≤ n`, `k ≤ n`, and `P` is `ε`-correct, perfectly private, and
perfectly data private with finite client state `St` and arbitrary online coin space `Ω` (no
`[Fintype Ω]` assumption and no `|Ω|` factor), then `ε ≤ Fintype.card St / 2 ^ k`. -/
theorem correct_le_card_div_two_pow [Fintype St] {ε : ℝ} (hn : 2 ≤ n) (hkn : k ≤ n)
    (hpriv : P.IsPerfectlyPrivate) (hdpriv : P.IsPerfectlyDataPrivate)
    (hcorr : P.IsCorrectWith ε) :
    ε ≤ (Fintype.card St : ℝ) / 2 ^ k := by
  simpa only [NNReal.coe_zero, add_zero] using P.correct_le_of_reference (Fin.castLE hkn)
    padDB (padDB_comp_castLE hkn)
    (ProbComp.eval (P.onlineTranscript (fun _ => false) (Fin.castLE hkn))) 0
    (fun y => by
      rw [eval_onlineTranscript_eq hn hpriv hdpriv (padDB y) (fun _ => false)
        (Fin.castLE hkn) (Fin.castLE hkn)]
      exact CloseTo.refl _)
    hcorr

/-- **Exponentiated Sibson maximal-leakage bound** (original plain-model extension, not
Theorem 6.2). For every family of databases `D`, the summed recovery probability over
`y : Fin k → Bool` is at most the exponentiated Sibson `α = ∞` leakage (sum of pointwise suprema)
of the client's online view `(st, τu, τd)` (projecting out `τoff`). -/
theorem sum_correct_le_expMaxLeakage (Q : Fin k → Fin n) (D : (Fin k → Bool) → (Fin n → Bool)) :
    (∑ y : Fin k → Bool, (ProbComp.eval (P.run (D y) Q) y).toReal) ≤
      ∑' v : St × (Tu × Td),
        (Finset.univ.sup' Finset.univ_nonempty fun y =>
          ((ProbComp.eval (P.clientView (D y) Q)).map fun (s, _, τu, τd) => (s, (τu, τd)))
            v).toReal := by
  let view : (Fin k → Bool) → PMF (St × (Tu × Td)) := fun y =>
    (ProbComp.eval (P.clientView (D y) Q)).map fun (s, _, τu, τd) => (s, (τu, τd))
  set S : St × (Tu × Td) → ℝ≥0∞ := fun v =>
    Finset.univ.sup' Finset.univ_nonempty fun y => view y v
  have hSle : ∀ v, S v ≤ ∑ y, view y v := fun v =>
    Finset.sup'_le _ _ fun y _ => Finset.single_le_sum (f := fun y => view y v)
      (fun _ _ => zero_le) (Finset.mem_univ y)
  have hSv : ∀ v, S v ≠ ∞ := fun v => ne_top_of_le_ne_top
    (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _) (hSle v)
  have htot : ∑' v, S v ≠ ∞ := ne_top_of_le_ne_top (b := ∑ _y : Fin k → Bool, (1 : ℝ≥0∞)) (by simp)
    ((tsum_le_tsum hSle).trans_eq <| by
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      simp only [PMF.tsum_coe])
  have hmain : ∑ y, ProbComp.eval (P.run (D y) Q) y ≤ ∑' v, S v := by
    calc ∑ y, ProbComp.eval (P.run (D y) Q) y
        = ∑ y, ∑' v, view y v * (P.coinPosterior Q v.1 v.2) y := by
          simp only [view, P.eval_run_eq_bind_coinPosterior, PMF.bind_apply]
      _ ≤ ∑ y, ∑' v, S v * (P.coinPosterior Q v.1 v.2) y :=
          Finset.sum_le_sum fun y _ => tsum_le_tsum fun v =>
            mul_le_mul_of_nonneg_right (Finset.le_sup' (view · v) (Finset.mem_univ y)) zero_le
      _ = ∑' v, S v * ∑ y, (P.coinPosterior Q v.1 v.2) y := by
          simp only [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
            Finset.mul_sum]
      _ = ∑' v, S v := tsum_congr fun v => by
          simpa [tsum_fintype] using congrArg (S v * ·) (P.coinPosterior Q v.1 v.2).tsum_coe
  ennreal_to_real using hmain

end RandomizedScheme

/- Nontrivial infinite-`Ω := ℕ` witness (`n = 2, k = 1, St = Unit`): `ω ∈ {0, 1} ⊂ ℕ` actively
masks the upload channel in `query`, passes through `answer`, and is unmasked in `reconstruct`,
checking `correct_le_card_div_two_pow` (`1 / 2 ≤ |Unit| / 2 ^ 1`) and `sum_correct_le_expMaxLeakage`
with both sides evaluated explicitly (`LHS = 1`, `RHS = 1`). -/
private example :
    let P : RandomizedScheme 2 1 Bool Unit ℕ Unit Bool Bool :=
      { rLaw := $ᵗ Bool
        ωLaw := (fun b => if b then 0 else 1) <$> $ᵗ Bool
        setup := fun _ _ => pure ((), ())
        query := fun _ ω _ => decide (ω = 0)
        answer := fun _ r τu => xor r τu
        reconstruct := fun _ ω _ τd => fun _ => xor τd (decide (ω = 0)) }
    P.IsPerfectlyPrivate ∧ P.IsPerfectlyDataPrivate ∧ P.IsCorrectWith (1 / 2 : ℝ) ∧
      ((1 / 2 : ℝ) ≤ (Fintype.card Unit : ℝ) / 2 ^ 1) ∧
      (∑ y : Fin 1 → Bool, (ProbComp.eval (P.run (fun _ => y 0) 0) y).toReal = 1) ∧
      ((∑' v : Unit × (Bool × Bool),
        (Finset.univ.sup' Finset.univ_nonempty fun y : Fin 1 → Bool =>
          ((ProbComp.eval (P.clientView (fun _ => y 0) 0)).map
            fun (s, _, τu, τd) => (s, (τu, τd))) v).toReal) = 1) := by
  intro P
  have hev : ∀ D Q, ProbComp.eval (P.run D Q) = (PMF.uniformOfFintype Bool).map fun r _ => r := by
    intro D Q
    simp only [P, RandomizedScheme.run, pmf_norm, ProbComp.eval_uniform,
      show ∀ r b : Bool, xor (xor r b) b = r by decide, PMF.bind_const]
    exact (PMF.bind_pure_comp _ _).symm
  have h12 : ∀ D Q, (ProbComp.eval (P.run D Q) (D ∘ Q)).toReal = 1 / 2 := fun D Q => by
    rw [hev D Q, PMF.map_apply, tsum_eq_single (D (Q 0))]
    · simp [funext fun i => congrArg (D ∘ Q) (Fin.eq_zero i), PMF.uniformOfFintype_apply]
    · intro b hb
      simp [show D ∘ Q ≠ fun _ => b from fun h => hb (congrFun h 0).symm]
  have hcorr : P.IsCorrectWith (1 / 2 : ℝ) := fun D Q => le_of_eq (h12 D Q).symm
  have hcview : ∀ y : Fin 1 → Bool,
      ((ProbComp.eval (P.clientView (fun _ => y 0) 0)).map
          fun (s, _, τu, τd) => (s, (τu, τd))) =
        (PMF.uniformOfFintype Bool).bind fun r =>
          (PMF.uniformOfFintype Bool).map fun b => ((), (b, xor r b)) := fun y => by
    simp only [P, RandomizedScheme.clientView, pmf_norm, ProbComp.eval_uniform,
      show ∀ b : Bool, decide ((if b then (0 : ℕ) else 1) = 0) = b by decide]
    rfl
  have hlhs : ∑ y : Fin 1 → Bool, (ProbComp.eval (P.run (fun _ => y 0) 0) y).toReal = 1 := by
    have hpt (y : Fin 1 → Bool) : (ProbComp.eval (P.run (fun _ => y 0) 0) y).toReal = 1 / 2 := by
      have hfx : (fun _ : Fin 2 => y 0) ∘ (0 : Fin 1 → Fin 2) = y :=
        funext fun i => congrArg y (Fin.eq_zero i).symm
      simpa only [hfx] using h12 (fun _ => y 0) (0 : Fin 1 → Fin 2)
    simp [hpt]
  have hrhs : (∑' v : Unit × (Bool × Bool),
      (Finset.univ.sup' Finset.univ_nonempty fun y : Fin 1 → Bool =>
        ((ProbComp.eval (P.clientView (fun _ => y 0) 0)).map
          fun (s, _, τu, τd) => (s, (τu, τd))) v).toReal) = 1 := by
    simp [hcview, tsum_fintype, Fintype.sum_prod_type, PMF.bind_apply, PMF.map_apply,
      PMF.uniformOfFintype_apply]
    norm_num
  exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, hcorr,
    P.correct_le_card_div_two_pow (by decide) (by decide) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      hcorr, hlhs, hrhs⟩

end Cslib.Crypto.Protocols.PIR.Symmetric.Preprocessing
