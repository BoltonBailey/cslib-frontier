/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.AggregateMAC.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.XorConcrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Game.ZeroError
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Query-Budget Bounds and Separations for Restricted XOR Aggregate MACs

Packages the finite single-key (`aggMacEufCmaGame`) and fixed-sender-count (`aggMacMultiEufCmaGame`)
XOR aggregate-MAC security reductions of
`CslibFrontier/Crypto/Computational/AggregateMAC/Security.lean` into concrete `Game.SuccWithin`
bounds, boundary collapses, ideal-guessing tightness, and sharp `⟨0, 1⟩`-vs-`⟨1, 1⟩`
query-threshold separations:

* **Separated signing-query and batch-length budgets (`AggMacQueryBudget`):** Because
  `prfToAggMacDistinguisher` and `prfToAggMacMultiDistinguisher` re-query every entry of the
  output batch at verification time, a forger making `signQueries` signing calls and outputting a
  batch of length at most `batchLength` reduces to a PRF distinguisher making at most
  `signQueries + batchLength` queries (`WithinAggMacQueries`, `WithinMultiAggMacQueries`).
* **Non-trivial `1`-query concrete PRF transfers (`r.signQueries + r.batchLength ≤ 1`):**
  `aggMacEufCma_succWithin_oneQuery`, `aggMacMultiEufCma_succWithin_multiPrf_oneQuery`, and
  `aggMacMultiEufCma_succWithin_oneQuery` transfer `≤ 1`-query `Game.IndistinguishableWithin`
  bounds (`q ≤ 1 ∧ Game.WithinQueries n q D`) to `Game.SuccWithin` over
  `r.signQueries + r.batchLength ≤ 1` with additive guessing floor `1 / 2 ^ n` (and factor `t`
  over single-key PRF hybrids).
* **`2`-query key-enumeration collapse (`#4088`, `#5285`, `#5293`, `#640`):**
  `WithinAggMacQueries`, `WithinMultiAggMacQueries`, and `Game.WithinQueries` bound oracle queries
  and output batch length without bounding Turing-machine runtime or finite-control description
  size. Because `prfRealGame id family` samples an `n`-bit key and `prfMultiRealGame family t`
  samples `t` independent `n`-bit key blocks on `n`-bit inputs and outputs, the `2`-query
  key-enumeration distinguishers `Cslib.Crypto.PRF.prfTwoQueryKeyEnumDist` and
  `Cslib.Crypto.PRF.prfMultiTwoQueryKeyEnumDist` (in
  `CslibFrontier/Crypto/Computational/PseudorandomFunction/TwoQueryCollapse.lean`) achieve
  distinguishing advantage at least `1 - 1 / 2 ^ n` for every `family`, `1 ≤ n`, `0 < t`, and
  `2 ≤ q` (`Cslib.Crypto.PRF.advantage_prfTwoQueryKeyEnumDist_ge`,
  `Cslib.Crypto.PRF.advantage_prfMultiTwoQueryKeyEnumDist_ge`; at `n = 0`, `1 / 2 ^ 0 = 1`). Hence
  for every budget with `2 ≤ r.signQueries + r.batchLength` (and `1 ≤ t` in the multi-key games),
  every `ε + 1 / 2 ^ n` or `t * ε + 1 / 2 ^ n` query-only PRF transfer bound is at least `1`
  (trivial; pointwise multi-query reduction bounds live in `Security.lean`). Also, as in
  `Security.lean`, all games here are restricted to fixed-width words, list batches under
  `hasOddFreshEntry`, constant sender counts `t`, and signing-only access, distinct from
  Definition 2 and Theorem 1 of [KatzLindell2008] (pp. 4-7 of the full version: Definition 2 on
  pp. 4-5, Theorem 1 statement on p. 6, proof on pp. 6-7).
* **Boundary collapses & exact `1 / 2 ^ n` floor:** `batchLength = 0` gives exact `0` forgery
  probability for every function family and signing budget, `t = 0` gives exact `0` forgery
  probability for every budget, and at every positive tag width `0 < n`, `zeroGuessForger`
  achieves exact `1 / 2 ^ n` against an ideal random function at budget `⟨0, 1⟩`.
* **Sharp `⟨0, 1⟩` vs `⟨1, 1⟩` separation (`aggXorFamily`):** The polynomial-time,
  length-preserving XOR family `aggXorFamily key msg = List.zipWith xor key msg` is
  indistinguishable from a random function with exact `0` error at `≤ 1` query, yielding tight
  concrete `1 / 2 ^ n` security at budget `⟨0, 1⟩` for both single-key (`< 1` for `n ≥ 1`) and
  arbitrary `t`-sender games, while `1`-signing-query key recovery (`oneQueryXorForger`,
  `oneQueryMultiXorForger`) breaks `aggXorFamily` with probability `1` at budget `⟨1, 1⟩` (for
  `n ≥ 1` and `0 < t`) and refutes both `AggMacEUFCMA` and `AggMacMultiEUFCMA`.

## Main definitions

* `Cslib.Crypto.AggregateMAC.AggMacQueryBudget`: separated signing-query and output-batch budgets.
* `Cslib.Crypto.AggregateMAC.WithinAggMacQueries`,
  `Cslib.Crypto.AggregateMAC.WithinMultiAggMacQueries`: concrete forgery admissibility predicates.
* `Cslib.Crypto.AggregateMAC.zeroGuessForger`, `Cslib.Crypto.AggregateMAC.aggXorFamily`,
  `Cslib.Crypto.AggregateMAC.oneQueryXorForger`,
  `Cslib.Crypto.AggregateMAC.oneQueryMultiXorForger`: concrete ideal-tightness witness,
  one-query-PRF key-XOR family, and `(1, 1)`-query key-recovery forgers.

## Main results

* `Cslib.Crypto.AggregateMAC.isQueryBounded_prfToAggMacDistinguisher_of_within`,
  `Cslib.Crypto.AggregateMAC.isQueryBounded_prfToAggMacMultiDistinguisher_of_within`:
  `signQueries + batchLength` PRF query bounds.
* `Cslib.Crypto.AggregateMAC.aggMacEufCma_succWithin_oneQuery`,
  `Cslib.Crypto.AggregateMAC.aggMacMultiEufCma_succWithin_multiPrf_oneQuery`,
  `Cslib.Crypto.AggregateMAC.aggMacMultiEufCma_succWithin_oneQuery`: concrete `Game.SuccWithin`
  transfers in the non-trivial `r.signQueries + r.batchLength ≤ 1` regime.
* `Cslib.Crypto.AggregateMAC.succProbability_aggMacEufCmaGame_eq_zero_of_batchLength_zero`,
  `Cslib.Crypto.AggregateMAC.aggMacMultiEufCma_zero_succWithin`,
  `Cslib.Crypto.AggregateMAC.succProbability_prfIdealGame_zeroGuessForger_eq`: zero-batch and
  zero-sender collapses plus exact `1 / 2 ^ n` ideal tightness (`0 < n`).
* `Cslib.Crypto.AggregateMAC.prf_aggXorFamily_indistinguishableWithin_oneQuery`,
  `Cslib.Crypto.AggregateMAC.aggMacEufCma_aggXorFamily_zeroOne_succWithin`,
  `Cslib.Crypto.AggregateMAC.aggMacMultiEufCma_aggXorFamily_zeroOne_succWithin`,
  `Cslib.Crypto.AggregateMAC.succProbability_aggMacEufCmaGame_oneQueryXorForger`,
  `Cslib.Crypto.AggregateMAC.succProbability_aggMacMultiEufCmaGame_oneQueryMultiXorForger`,
  `Cslib.Crypto.AggregateMAC.not_aggMacEufCma_succWithin_aggXorFamily`,
  `Cslib.Crypto.AggregateMAC.not_aggMacMultiEufCma_succWithin_aggXorFamily`,
  `Cslib.Crypto.AggregateMAC.not_aggMacEufCma_aggXorFamily`,
  `Cslib.Crypto.AggregateMAC.not_aggMacMultiEufCma_aggXorFamily`: exact `0`-advantage `1`-query
  PRF theorem, tight `⟨0, 1⟩` positive bounds, and sharp `⟨1, 1⟩` / asymptotic breaks.
* `Cslib.Crypto.AggregateMAC.not_aggMacEufCma_succWithin_constZero`,
  `Cslib.Crypto.AggregateMAC.not_aggMacMultiEufCma_succWithin_constZero`: concrete `⟨0, 1⟩`
  non-vacuity refutations for `constZero`.

## References

* [KatzLindell2008]: Jonathan Katz and Yehuda Lindell, *Aggregate Message Authentication Codes*,
  CT-RSA 2008 (full version: Definition 2, pp. 4-5, and Section 3, pp. 5-7: PRF example on p. 5,
  Construction 1 on p. 6, Theorem 1 statement on p. 6, proof on pp. 6-7).
-/

public section

namespace Cslib.Crypto.AggregateMAC

open Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Primitives.AggregateMAC
open scoped NNReal

/-! ### Concrete query-budget records and admissibility predicates -/

/-- Concrete resource budget for XOR aggregate-MAC forgers, separating signing queries from the
maximum length of the candidate forgery's batch (each entry of which triggers a verification
query in `prfToAggMacDistinguisher` / `prfToAggMacMultiDistinguisher`). -/
structure AggMacQueryBudget where
  /-- Maximum number of signing-oracle queries made by `adversary n []`. -/
  signQueries : ℕ
  /-- Maximum `batch.length` among candidate forgeries in `(adversary n []).support`. -/
  batchLength : ℕ
  deriving DecidableEq

/-- Concrete query- and batch-length admissibility for a single-key `AggMacForger` on empty
auxiliary input `[]`. -/
@[expose] def WithinAggMacQueries (n : ℕ) (r : AggMacQueryBudget)
    (adversary : AggMacForger) : Prop :=
  (adversary n []).IsQueryBounded r.signQueries ∧
    ∀ f ∈ (adversary n []).support, f.batch.length ≤ r.batchLength

/-- Concrete query- and batch-length admissibility for a `t`-sender `MultiAggMacForger t` on
empty auxiliary input `[]`. -/
@[expose] def WithinMultiAggMacQueries (t n : ℕ) (r : AggMacQueryBudget)
    (adversary : MultiAggMacForger t) : Prop :=
  (adversary n []).IsQueryBounded r.signQueries ∧
    ∀ f ∈ (adversary n []).support, f.batch.length ≤ r.batchLength

/-- Monotonicity of `WithinAggMacQueries` in both signing queries and batch length. -/
theorem WithinAggMacQueries.mono {n : ℕ} {r₁ r₂ : AggMacQueryBudget}
    (hq : r₁.signQueries ≤ r₂.signQueries) (hL : r₁.batchLength ≤ r₂.batchLength)
    {adversary : AggMacForger} (h : WithinAggMacQueries n r₁ adversary) :
    WithinAggMacQueries n r₂ adversary :=
  ⟨h.1.mono hq, fun f hf => (h.2 f hf).trans hL⟩

/-- Monotonicity of `WithinMultiAggMacQueries` in both signing queries and batch length. -/
theorem WithinMultiAggMacQueries.mono {t n : ℕ} {r₁ r₂ : AggMacQueryBudget}
    (hq : r₁.signQueries ≤ r₂.signQueries) (hL : r₁.batchLength ≤ r₂.batchLength)
    {adversary : MultiAggMacForger t} (h : WithinMultiAggMacQueries t n r₁ adversary) :
    WithinMultiAggMacQueries t n r₂ adversary :=
  ⟨h.1.mono hq, fun f hf => (h.2 f hf).trans hL⟩

/-- `WithinAggMacQueries n r` bounds `prfToAggMacDistinguisher adversary n []` by
`r.signQueries + r.batchLength` PRF queries. -/
theorem isQueryBounded_prfToAggMacDistinguisher_of_within {n : ℕ} {r : AggMacQueryBudget}
    {adversary : AggMacForger} (h : WithinAggMacQueries n r adversary) :
    (prfToAggMacDistinguisher adversary n []).IsQueryBounded (r.signQueries + r.batchLength) :=
  isQueryBounded_prfToAggMacDistinguisher h.1 h.2

/-- `WithinMultiAggMacQueries t n r` bounds `prfToAggMacMultiDistinguisher t adversary n []` by
`r.signQueries + r.batchLength` multi-key PRF queries. -/
theorem isQueryBounded_prfToAggMacMultiDistinguisher_of_within {t n : ℕ} {r : AggMacQueryBudget}
    {adversary : MultiAggMacForger t} (h : WithinMultiAggMacQueries t n r adversary) :
    (prfToAggMacMultiDistinguisher t adversary n []).IsQueryBounded
      (r.signQueries + r.batchLength) :=
  isQueryBounded_prfToAggMacMultiDistinguisher h.1 h.2

/-! ### Non-trivial `1`-query concrete PRF-to-AggMac transfers -/

/-- **Single-key `1`-query concrete security transfer (`r.signQueries + r.batchLength ≤ 1`):**
if `family` is `εPRF`-indistinguishable from a random function against `≤ 1`-query distinguishers
(`q ≤ 1 ∧ Game.WithinQueries n q D`), then every forger within `AggMacQueryBudget` `r` with
`r.signQueries + r.batchLength ≤ 1` succeeds in `aggMacEufCmaGame` with probability at most
`εPRF n (r.signQueries + r.batchLength) + 1 / 2 ^ n`.

Under `Game.WithinQueries` (unbounded runtime and finite-control description size, `#4088`,
`#5285`), fixed `n`-bit keys force `1 - 1 / 2 ^ n ≤ εPRF n q` for every `family`, `1 ≤ n`, and
`2 ≤ q` (`Cslib.Crypto.PRF.advantage_prfTwoQueryKeyEnumDist_ge`), making
`εPRF n (r.signQueries + r.batchLength) + 1 / 2 ^ n ≥ 1` for all
`2 ≤ r.signQueries + r.batchLength`. Pointwise multi-query reduction bounds live in
`succProbability_aggMacEufCmaGame_le` (`Security.lean`). -/
theorem aggMacEufCma_succWithin_oneQuery {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {εPRF : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prfRealGame id family D n))
      (fun D n => ProbComp.eval (prfIdealGame id id D n))
      (fun n q D => q ≤ 1 ∧ Game.WithinQueries n q D) εPRF) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval (aggMacEufCmaGame family adversary n))
      (fun n r adversary =>
        r.signQueries + r.batchLength ≤ 1 ∧ WithinAggMacQueries n r adversary)
      (fun n r => εPRF n (r.signQueries + r.batchLength) + 1 / 2 ^ n) :=
  fun n _ adversary ⟨hle, hw⟩ =>
    (succProbability_aggMacEufCmaGame_le hlen adversary n).trans
      (add_le_add (hPRF n _ _ ⟨hle, isQueryBounded_prfToAggMacDistinguisher_of_within hw⟩) le_rfl)

private theorem succProbability_aggMacMultiEufCmaGame_le_prfMulti
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (t : ℕ) (adversary : MultiAggMacForger t) (n : ℕ) :
    Game.succProbability (ProbComp.eval (aggMacMultiEufCmaGame family t adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfMultiRealGame family t (prfToAggMacMultiDistinguisher t adversary) n))
        (ProbComp.eval (prfMultiIdealGame t (prfToAggMacMultiDistinguisher t adversary) n)) +
        1 / 2 ^ n := by
  rw [← eval_prfMultiRealGame_prfToAggMacMultiDistinguisher hlen t adversary n]
  exact (Game.succProbability_le_add_of_advantage_le (B := _) le_rfl).trans
    ((add_le_add (succProbability_prfMultiIdealGame_prfToAggMacMultiDistinguisher_le t adversary n)
      le_rfl).trans_eq (add_comm _ _))

/-- **Multi-sender `1`-query concrete security transfer from a multi-key PRF bound
(`r.signQueries + r.batchLength ≤ 1`):** if `t` keyed copies of `family` are
`εMulti`-indistinguishable from `t` independent random functions against `≤ 1`-query
distinguishers, then every `t`-sender forger within `AggMacQueryBudget` `r` with
`r.signQueries + r.batchLength ≤ 1` succeeds in `aggMacMultiEufCmaGame` with probability at most
`εMulti n (r.signQueries + r.batchLength) + 1 / 2 ^ n`.

Under `Game.WithinQueries` (`#4088`, `#5285`), for every `0 < t` and
`2 ≤ r.signQueries + r.batchLength`, `2`-query key enumeration on sender `0`'s `n`-bit key block
forces `εMulti n (r.signQueries + r.batchLength) + 1 / 2 ^ n ≥ 1`
(`Cslib.Crypto.PRF.advantage_prfMultiTwoQueryKeyEnumDist_ge`; `t = 0` already has exact forgery
probability `0` via `aggMacMultiEufCma_zero_succWithin`). -/
theorem aggMacMultiEufCma_succWithin_multiPrf_oneQuery
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (t : ℕ) {εMulti : ℕ → ℕ → ℝ≥0}
    (hMulti : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prfMultiRealGame family t D n))
      (fun D n => ProbComp.eval (prfMultiIdealGame t D n))
      (fun n q D => q ≤ 1 ∧ Game.WithinQueries n q D) εMulti) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval (aggMacMultiEufCmaGame family t adversary n))
      (fun n r adversary =>
        r.signQueries + r.batchLength ≤ 1 ∧ WithinMultiAggMacQueries t n r adversary)
      (fun n r => εMulti n (r.signQueries + r.batchLength) + 1 / 2 ^ n) :=
  fun n _ adversary ⟨hle, hw⟩ =>
    (succProbability_aggMacMultiEufCmaGame_le_prfMulti hlen t adversary n).trans
      (add_le_add
        (hMulti n _ _ ⟨hle, isQueryBounded_prfToAggMacMultiDistinguisher_of_within hw⟩) le_rfl)

/-- **Multi-sender `1`-query concrete security transfer via `t`-key PRF hybrids
(`r.signQueries + r.batchLength ≤ 1`):** from a single-key `≤ 1`-query `εPRF` bound on `family`,
every `t`-sender forger within `AggMacQueryBudget` `r` with `r.signQueries + r.batchLength ≤ 1`
succeeds in `aggMacMultiEufCmaGame` with probability at most
`t * εPRF n (r.signQueries + r.batchLength) + 1 / 2 ^ n`.

Under `Game.WithinQueries` (`#4088`, `#5285`), for every `1 ≤ t` and
`2 ≤ r.signQueries + r.batchLength`, `2`-query key enumeration on `n`-bit keys forces
`t * εPRF n (r.signQueries + r.batchLength) + 1 / 2 ^ n ≥ 1` (and `≥ 3 / 2 > 1` for `2 ≤ t` and
`1 ≤ n`; see `Cslib.Crypto.PRF.advantage_prfTwoQueryKeyEnumDist_ge`). Pointwise multi-query hybrid
bounds live in `succProbability_aggMacMultiEufCmaGame_le` (`Security.lean`). -/
theorem aggMacMultiEufCma_succWithin_oneQuery {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (t : ℕ) {εPRF : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prfRealGame id family D n))
      (fun D n => ProbComp.eval (prfIdealGame id id D n))
      (fun n q D => q ≤ 1 ∧ Game.WithinQueries n q D) εPRF) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval (aggMacMultiEufCmaGame family t adversary n))
      (fun n r adversary =>
        r.signQueries + r.batchLength ≤ 1 ∧ WithinMultiAggMacQueries t n r adversary)
      (fun n r => t * εPRF n (r.signQueries + r.batchLength) + 1 / 2 ^ n) :=
  aggMacMultiEufCma_succWithin_multiPrf_oneQuery hlen t (εMulti := fun n q => t * εPRF n q)
    fun n q D ⟨hq1, hq⟩ =>
      (advantage_prfMultiRealGame_prfMultiIdealGame_le hlen D n).trans <|
        (Finset.sum_le_sum fun j _ =>
          hPRF n q _ ⟨hq1, isQueryBounded_prfMultiReduction family t j n q D [] hq⟩).trans_eq
        (by simp)

/-! ### Boundary collapses (`batchLength = 0`, `t = 0`) and ideal `1 / 2 ^ n` tightness -/

/-- Any single-key forger restricted to empty batches (`batchLength = 0`) has exact forgery
probability `0` for every function family and every signing-query budget. -/
theorem succProbability_aggMacEufCmaGame_eq_zero_of_batchLength_zero
    (family : List Bool → List Bool → List Bool) {n q : ℕ} {adversary : AggMacForger}
    (hw : WithinAggMacQueries n ⟨q, 0⟩ adversary) :
    Game.succProbability (ProbComp.eval (aggMacEufCmaGame family adversary n)) = 0 := by
  rw [Game.succProbability_eq_zero_iff]
  simp only [aggMacEufCmaGame, pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun x hx => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith] at hx
  have hmem : x.1 ∈ (adversary n []).support :=
    OracleComp.mem_supportWith_of_mem_support_runWith _ (fun _ _ _ _ _ => trivial) hx
  simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp (hw.2 x.1 hmem)), hasOddFreshEntry]

/-- Zero-sender concrete collapse: for `t = 0` senders, `aggMacMultiEufCmaGame family 0` has
exact `0` forgery probability for every function family and every concrete resource predicate. -/
theorem aggMacMultiEufCma_zero_succWithin (family : List Bool → List Bool → List Bool)
    {Resource : Type*} (Within : ℕ → Resource → MultiAggMacForger 0 → Prop) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval (aggMacMultiEufCmaGame family 0 adversary n))
      Within (fun _ _ => 0) :=
  Game.succWithin_zero_of_eq_pure_false fun n _ adversary _ => by
    simp only [aggMacMultiEufCmaGame, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨⟨batch, _⟩, _⟩ _ => ?_
    cases batch with
    | nil => simp [hasOddFreshEntry]
    | cons e _ => exact Fin.elim0 e.key

/-- Zero-query singleton forgery guess returning `⟨[0ⁿ], 0ⁿ⟩` with no signing calls. -/
def zeroGuessForger : AggMacForger :=
  fun n _ => pure ⟨[List.replicate n false], List.replicate n false⟩

/-- `zeroGuessForger` meets the `⟨0, 1⟩` budget (`0` signing queries, batch length `1`). -/
theorem withinAggMacQueries_zeroGuessForger (n : ℕ) :
    WithinAggMacQueries n ⟨0, 1⟩ zeroGuessForger :=
  ⟨.pure _ 0, fun _ hf => by
    rcases OracleComp.eq_of_mem_supportWith_pure hf with rfl
    simp⟩

/-- `zeroGuessForger` is strict oracle PPT. -/
theorem isOraclePPT_zeroGuessForger : IsOraclePPT encAggForgery zeroGuessForger := by
  realize_ppt [zeroGuessForger]

private theorem listXor_singleton_of_length {n : ℕ} {tag : List Bool} (htag : tag.length = n) :
    Cslib.BitString.listXor n [tag] = tag :=
  List.ext_getElem (by simp [htag]) fun _ _ hi => by
    simp [Cslib.BitString.listXor, List.getElem?_eq_getElem hi]

/-! ### Non-trivial `1`-query `aggXorFamily` security and `(1, 1)`-query separation -/

/-- Key-XOR function family `aggXorFamily key msg = List.zipWith xor key msg`. -/
@[expose] def aggXorFamily (key msg : List Bool) : List Bool :=
  List.zipWith xor key msg

private theorem aggXorFamily_zero {n : ℕ} {key : List Bool} (hk : key.length = n) :
    aggXorFamily key (List.replicate n false) = key :=
  List.ext_getElem (by simp [aggXorFamily, hk]) fun _ _ _ => by simp [aggXorFamily]

/-- `aggXorFamily` preserves lengths when `query.length = key.length`. -/
theorem length_aggXorFamily (key query : List Bool) (h : query.length = key.length) :
    (aggXorFamily key query).length = key.length := by
  simp [aggXorFamily, h]

/-- `aggXorFamily` is computable in plain polynomial time. -/
theorem computableInPolyTime_aggXorFamily :
    ComputableInPolyTime (fun p : List Bool × List Bool => aggXorFamily p.1 p.2)
      (encProd encBits encBits) encBits := by
  realize_ppt [aggXorFamily]

/-- **Exact `0`-advantage `1`-query PRF theorem for `aggXorFamily`:** every distinguisher making
at most `1` external query has exact `0` distinguishing advantage between `aggXorFamily` and a
uniform random function. -/
theorem prf_aggXorFamily_indistinguishableWithin_oneQuery :
    Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prfRealGame id aggXorFamily D n))
      (fun D n => ProbComp.eval (prfIdealGame id id D n))
      (fun n q D => q ≤ 1 ∧ Game.WithinQueries n q D) (fun _ _ => 0) := by
  rw [show aggXorFamily = List.zipWith xor from rfl]
  exact PRF.prf_zipWithXor_indistinguishableWithin_oneQuery id (fun _ => le_rfl)

/-- **Exact `1 / 2 ^ n` ideal guessing tightness (`0 < n`):** against an ideal random function (and
equally against `aggXorFamily`), at every positive tag width `0 < n` the `0`-query forger
`zeroGuessForger` succeeds with probability **exactly** `1 / 2 ^ n`, matching
`succProbability_prfIdealGame_prfToAggMacDistinguisher_le` even at budget `⟨0, 1⟩`. -/
theorem succProbability_prfIdealGame_zeroGuessForger_eq {n : ℕ} (hn : 0 < n) :
    Game.succProbability
        (ProbComp.eval (prfIdealGame id id (prfToAggMacDistinguisher zeroGuessForger) n)) =
      1 / 2 ^ n := by
  rw [Game.succProbability_eq_iff_apply_true_eq,
    show ProbComp.eval (prfIdealGame id id (prfToAggMacDistinguisher zeroGuessForger) n) =
        ProbComp.eval (aggMacEufCmaGame aggXorFamily zeroGuessForger n) by
      rw [← eval_prfRealGame_prfToAggMacDistinguisher length_aggXorFamily zeroGuessForger n]
      simp only [prfRealGame, prfIdealGame, id_eq, ProbComp.eval_bind, BitString.eval_sampleList,
        ProbComp.eval_uniform]
      exact (PRF.eval_prfRealGame_zipWithXor_eq_ideal id le_rfl _
        (isQueryBounded_prfToAggMacDistinguisher_of_within
          (withinAggMacQueries_zeroGuessForger n))).symm]
  simp only [aggMacEufCmaGame, zeroGuessForger, interp_norm, pmf_norm, BitString.eval_sampleList,
    BitString.uniformList, aggMacVerifyWord, aggMacVerifyWith, prfOracle,
    hasOddFreshEntry, hn, decide_true, List.isEmpty_cons, Bool.not_false, List.nodup_singleton,
    List.length_ofFn, beq_self_eq_true, List.length_replicate, ↓reduceIte, List.map_singleton,
    List.any_cons, List.any_nil, Bool.or_false, PMF.bind_apply, PMF.pure_apply,
    show ∀ v : Fin n → Bool,
      Cslib.BitString.listXor n [aggXorFamily (List.ofFn v) (List.replicate n false)] =
        List.ofFn v from fun v => by
      rw [aggXorFamily_zero List.length_ofFn, listXor_singleton_of_length List.length_ofFn]]
  rw [tsum_eq_single (fun _ : Fin n => false) fun v hv => by
    simp [show List.ofFn v ≠ List.replicate n false from fun h =>
      hv (List.ofFn_injective (by simpa using h))]]
  simp [PMF.uniformOfFintype_apply, one_div]

/-- **Positive `(0, 1)`-query concrete security of `aggXorFamily` (single key):** every forger
making `0` signing queries and outputting a batch of length `≤ 1` succeeds in `aggMacEufCmaGame`
with probability at most `1 / 2 ^ n` (non-trivial `< 1` for every `n ≥ 1`, and tight at
`zeroGuessForger`). -/
theorem aggMacEufCma_aggXorFamily_zeroOne_succWithin :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval (aggMacEufCmaGame aggXorFamily adversary n))
      (fun n (_ : Unit) adversary => WithinAggMacQueries n ⟨0, 1⟩ adversary)
      (fun n _ => 1 / 2 ^ n) :=
  fun n _ adversary hw => by
    simpa only [zero_add] using
      aggMacEufCma_succWithin_oneQuery length_aggXorFamily
        prf_aggXorFamily_indistinguishableWithin_oneQuery n ⟨0, 1⟩ adversary ⟨le_rfl, hw⟩

/-- **Positive `(0, 1)`-query concrete security of `aggXorFamily` (`t` senders):** for arbitrary
sender count `t : ℕ`, every forger making `0` signing queries and outputting a batch of length
`≤ 1` succeeds in `aggMacMultiEufCmaGame` with probability at most `1 / 2 ^ n`. -/
theorem aggMacMultiEufCma_aggXorFamily_zeroOne_succWithin (t : ℕ) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval (aggMacMultiEufCmaGame aggXorFamily t adversary n))
      (fun n (_ : Unit) adversary => WithinMultiAggMacQueries t n ⟨0, 1⟩ adversary)
      (fun n _ => 1 / 2 ^ n) :=
  fun n _ adversary hw => by
    simpa only [mul_zero, zero_add] using
      aggMacMultiEufCma_succWithin_oneQuery length_aggXorFamily t
        prf_aggXorFamily_indistinguishableWithin_oneQuery n ⟨0, 1⟩ adversary ⟨le_rfl, hw⟩

/-- `1`-signing-query key-recovery forger against `aggXorFamily`: queries `0ⁿ` to recover `key`
and outputs the fresh `1ⁿ` batch with tag `key ⊕ 1ⁿ`. -/
def oneQueryXorForger : AggMacForger := fun n _ => do
  let tag ← List.take n <$> ProbOracleComp.query ((), List.replicate n false)
  pure ⟨[List.replicate n true], List.zipWith xor tag (List.replicate n true)⟩

/-- `1`-signing-query key-recovery forger against `aggXorFamily` on sender channel `⟨0, ht⟩`. -/
def oneQueryMultiXorForger {t : ℕ} (ht : 0 < t) : MultiAggMacForger t := fun n _ => do
  let tag ← List.take n <$> ProbOracleComp.query ((⟨0, ht⟩ : Fin t), List.replicate n false)
  pure ⟨[⟨⟨0, ht⟩, List.replicate n true⟩], List.zipWith xor tag (List.replicate n true)⟩

/-- `oneQueryXorForger` satisfies `WithinAggMacQueries n ⟨1, 1⟩` for every `n`. -/
theorem withinAggMacQueries_oneQueryXorForger (n : ℕ) :
    WithinAggMacQueries n ⟨1, 1⟩ oneQueryXorForger :=
  ⟨ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0, fun _ hf => by
    supp_cases hf [oneQueryXorForger]
    simp⟩

/-- `oneQueryMultiXorForger ht` satisfies `WithinMultiAggMacQueries t n ⟨1, 1⟩` for every `n`. -/
theorem withinMultiAggMacQueries_oneQueryMultiXorForger {t : ℕ} (ht : 0 < t) (n : ℕ) :
    WithinMultiAggMacQueries t n ⟨1, 1⟩ (oneQueryMultiXorForger ht) :=
  ⟨ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0, fun _ hf => by
    supp_cases hf [oneQueryMultiXorForger]
    simp⟩

/-- `oneQueryXorForger` is strict oracle PPT. -/
theorem isOraclePPT_oneQueryXorForger : IsOraclePPT encAggForgery oneQueryXorForger := by
  have _ : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        List.take p.1 <$> ProbOracleComp.query ((), List.replicate p.1 false)) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  realize_ppt [oneQueryXorForger]

/-- `oneQueryMultiXorForger ht` is strict oracle PPT. -/
theorem isOraclePPT_oneQueryMultiXorForger {t : ℕ} (ht : 0 < t) :
    IsOraclePPT (encMultiAggForgery t) (oneQueryMultiXorForger ht) := by
  have _ : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        List.take p.1 <$> ProbOracleComp.query ((⟨0, ht⟩ : Fin t), List.replicate p.1 false)) :=
    IsOraclePPTOn.query_take (⟨0, ht⟩ : Fin t) (by realize_ppt) (by realize_ppt)
  realize_ppt [oneQueryMultiXorForger]

/-- At budget `⟨1, 1⟩`, `oneQueryXorForger` breaks `aggMacEufCmaGame aggXorFamily` with exact
probability `1` for every `n ≥ 1`. -/
theorem succProbability_aggMacEufCmaGame_oneQueryXorForger {n : ℕ} (hn : 0 < n) :
    Game.succProbability (ProbComp.eval (aggMacEufCmaGame aggXorFamily oneQueryXorForger n)) =
      1 := by
  rw [Game.succProbability_eq_one_iff]
  simp only [aggMacEufCmaGame, oneQueryXorForger, runWith_norm, pmf_norm, macSigningOracleOn,
    macChannelSigningOracleOn, List.length_replicate, beq_self_eq_true, ↓reduceIte,
    BitString.eval_sampleList]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun key hkey => ?_
  have hk := BitString.length_of_mem_support_uniformList hkey
  have hlen : (List.zipWith xor key (List.replicate n true)).length = n := by simp [hk]
  simp [aggMacVerifyWord, aggMacVerifyWith, prfOracle, hn, hk, aggXorFamily_zero hk,
    List.take_of_length_le hk.le, listXor_singleton_of_length hlen, hasOddFreshEntry, hn.ne',
    show aggXorFamily key (List.replicate n true) =
      List.zipWith xor key (List.replicate n true) from rfl]

/-- At budget `⟨1, 1⟩`, `oneQueryMultiXorForger ht` breaks `aggMacMultiEufCmaGame aggXorFamily t`
with exact probability `1` for every `0 < t` and every `n ≥ 1`. -/
theorem succProbability_aggMacMultiEufCmaGame_oneQueryMultiXorForger {t n : ℕ} (ht : 0 < t)
    (hn : 0 < n) :
    Game.succProbability
        (ProbComp.eval (aggMacMultiEufCmaGame aggXorFamily t (oneQueryMultiXorForger ht) n)) =
      1 := by
  rw [Game.succProbability_eq_one_iff]
  simp only [aggMacMultiEufCmaGame, oneQueryMultiXorForger, runWith_norm, pmf_norm,
    aggMacMultiSigningOracle, macChannelSigningOracleOn, List.length_replicate,
    beq_self_eq_true, ↓reduceIte, BitString.eval_sampleList]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
  have hklen := BitString.length_of_mem_support_uniformList hkeys
  have hkb : (keyBlock n 0 keys).length = n := length_keyBlock hklen ht
  have hlen : (List.zipWith xor (keyBlock n 0 keys) (List.replicate n true)).length = n := by
    simp [hkb]
  simp [aggMacMultiVerifyWord, aggMacVerifyWith, aggMacMultiTagWord, prfOracle, hn, hklen, hkb,
    aggXorFamily_zero hkb, List.take_of_length_le hkb.le, listXor_singleton_of_length hlen,
    hasOddFreshEntry, hn.ne', show aggXorFamily (keyBlock n 0 keys) (List.replicate n true) =
      List.zipWith xor (keyBlock n 0 keys) (List.replicate n true) from rfl]

/-- **Concrete `⟨1, 1⟩` separation for `aggXorFamily` (single key):** while `⟨0, 1⟩`-bounded
forgers succeed with probability at most `1 / 2 ^ n`, any `Game.SuccWithin` bound strictly below
`1` at `(n, ⟨1, 1⟩)` (`n ≥ 1`) fails. -/
theorem not_aggMacEufCma_succWithin_aggXorFamily {n : ℕ} (hn : 0 < n)
    {ε : ℕ → AggMacQueryBudget → ℝ≥0} (hε : ε n ⟨1, 1⟩ < 1) :
    ¬ Game.SuccWithin (fun adv m => ProbComp.eval (aggMacEufCmaGame aggXorFamily adv m))
        WithinAggMacQueries ε :=
  Game.SuccWithin.not_of_lt n ⟨1, 1⟩ oneQueryXorForger
    (withinAggMacQueries_oneQueryXorForger n)
    (by simpa [succProbability_aggMacEufCmaGame_oneQueryXorForger hn] using hε)

/-- **Concrete `⟨1, 1⟩` separation for `aggXorFamily` (`t` senders):** for every `0 < t` and
`0 < n`, any `Game.SuccWithin` bound strictly below `1` at `(n, ⟨1, 1⟩)` fails. -/
theorem not_aggMacMultiEufCma_succWithin_aggXorFamily {t n : ℕ} (ht : 0 < t) (hn : 0 < n)
    {ε : ℕ → AggMacQueryBudget → ℝ≥0} (hε : ε n ⟨1, 1⟩ < 1) :
    ¬ Game.SuccWithin (fun adv m => ProbComp.eval (aggMacMultiEufCmaGame aggXorFamily t adv m))
        (WithinMultiAggMacQueries t) ε :=
  Game.SuccWithin.not_of_lt n ⟨1, 1⟩ (oneQueryMultiXorForger ht)
    (withinMultiAggMacQueries_oneQueryMultiXorForger ht n)
    (by simpa [succProbability_aggMacMultiEufCmaGame_oneQueryMultiXorForger ht hn] using hε)

/-- `aggXorFamily` is polynomial-time and length-preserving, yet violates `AggMacEUFCMA` via
`oneQueryXorForger`. -/
theorem not_aggMacEufCma_aggXorFamily : ¬ AggMacEUFCMA aggXorFamily := fun heuf =>
  not_negligible_const one_ne_zero <|
    negligible_of_eventually_le (heuf oneQueryXorForger isOraclePPT_oneQueryXorForger) <|
      Filter.eventually_atTop.mpr ⟨1, fun _ hn =>
        (succProbability_aggMacEufCmaGame_oneQueryXorForger hn).ge⟩

/-- For every `0 < t`, `aggXorFamily` violates `AggMacMultiEUFCMA _ t` via
`oneQueryMultiXorForger`. -/
theorem not_aggMacMultiEufCma_aggXorFamily {t : ℕ} (ht : 0 < t) :
    ¬ AggMacMultiEUFCMA aggXorFamily t := fun heuf =>
  not_negligible_const one_ne_zero <|
    negligible_of_eventually_le
      (heuf (oneQueryMultiXorForger ht) (isOraclePPT_oneQueryMultiXorForger ht)) <|
      Filter.eventually_atTop.mpr ⟨1, fun _ hn =>
        (succProbability_aggMacMultiEufCmaGame_oneQueryMultiXorForger ht hn).ge⟩

/-! ### Concrete `⟨0, 1⟩` refutations for the constant-zero family -/

/-- For every `0 < n`, the constant-zero family violates every single-key
`Game.SuccWithin WithinAggMacQueries ε` bound with `ε n ⟨0, 1⟩ < 1` at `zeroGuessForger`. -/
theorem not_aggMacEufCma_succWithin_constZero {n : ℕ} (hn : 0 < n)
    {ε : ℕ → AggMacQueryBudget → ℝ≥0} (hε : ε n ⟨0, 1⟩ < 1) :
    ¬ Game.SuccWithin
        (fun adv m => ProbComp.eval
          (aggMacEufCmaGame (fun key _ => List.replicate key.length false) adv m))
        WithinAggMacQueries ε :=
  Game.SuccWithin.not_of_lt n ⟨0, 1⟩ zeroGuessForger (withinAggMacQueries_zeroGuessForger n) <|
    hε.trans_eq (Game.succProbability_eq_one_iff.mpr <| by
      simp only [aggMacEufCmaGame, zeroGuessForger, interp_norm, pmf_norm,
        BitString.eval_sampleList]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun key hkey => ?_
      simp [aggMacVerifyWord, aggMacVerifyWith, prfOracle, hn,
        BitString.length_of_mem_support_uniformList hkey,
        listXor_singleton_of_length (List.length_replicate (n := n) (a := false)),
        hasOddFreshEntry]).symm

/-- For every `0 < t` and `0 < n`, the constant-zero family violates every `t`-sender
`Game.SuccWithin (WithinMultiAggMacQueries t) ε` bound with `ε n ⟨0, 1⟩ < 1`. -/
theorem not_aggMacMultiEufCma_succWithin_constZero {t n : ℕ} (ht : 0 < t) (hn : 0 < n)
    {ε : ℕ → AggMacQueryBudget → ℝ≥0} (hε : ε n ⟨0, 1⟩ < 1) :
    ¬ Game.SuccWithin
        (fun adv m => ProbComp.eval
          (aggMacMultiEufCmaGame (fun key _ => List.replicate key.length false) t adv m))
        (WithinMultiAggMacQueries t) ε := by
  let adv : MultiAggMacForger t :=
    fun m _ => pure ⟨[⟨⟨0, ht⟩, List.replicate m false⟩], List.replicate m false⟩
  exact Game.SuccWithin.not_of_lt n ⟨0, 1⟩ adv
    ⟨.pure _ 0, fun _ hf => by
      rcases OracleComp.eq_of_mem_supportWith_pure hf with rfl
      simp⟩ <|
    hε.trans_eq (Game.succProbability_eq_one_iff.mpr <| by
      simp only [aggMacMultiEufCmaGame, adv, interp_norm, pmf_norm, BitString.eval_sampleList]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
      have hklen := BitString.length_of_mem_support_uniformList hkeys
      simp [aggMacMultiVerifyWord, aggMacVerifyWith, aggMacMultiTagWord, prfOracle, hn, hklen,
        length_keyBlock hklen ht,
        listXor_singleton_of_length (List.length_replicate (n := n) (a := false)),
        hasOddFreshEntry]).symm

end Cslib.Crypto.AggregateMAC
