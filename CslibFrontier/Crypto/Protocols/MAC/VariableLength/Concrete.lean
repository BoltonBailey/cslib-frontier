/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MAC.VariableLength
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# Concrete query-bounded security of the variable-length blockwise MAC

This module specializes the blockwise variable-length MAC security theorem
(`CslibFrontier.Crypto.Protocols.MAC.VariableLength`) to concrete query-count and
message-length bounds `(q, maxLen)` via `BlockwiseMACForger.WithinQueries`, proving the query
expansion `q ↦ q * maxLen` of `MACScheme.blockwiseBoundedReduction` (`Game.WithinQueries`) for
arbitrary encoders `E : Encoder` and the resulting `Game.SuccWithin` transfer
(`succWithin_blockwiseGame`), alongside exact `1`- and `2`-query separations against
`noIndexEncoder`, `noLengthEncoder`, and `noIdentifierEncoder`.

## Main definitions

* `Cslib.Crypto.BlockwiseMACForger.WithinQueries`: concrete resource predicate at parameter `n`
  and budget `(q, maxLen)` requiring `IsQueryBounded q` and every signing request message to have
  length at most `maxLen`.

## Main results

* `Cslib.Crypto.isQueryBounded_blockwiseBoundedReduction`: running `blockwiseBoundedReduction E`
  on a forger within `(q, maxLen)` yields a fixed-length forger in
  `Game.WithinQueries (q * maxLen)`.
* `Cslib.Crypto.succWithin_blockwiseGame`: concrete `Game.SuccWithin` transfer from
  `Game.WithinQueries`-bounded fixed-length EUF-CMA security to
  `BlockwiseMACForger.WithinQueries`-bounded blockwise security.
* `Cslib.Crypto.withinQueries_swapBlocksAdversary`,
  `Cslib.Crypto.withinQueries_truncateAdversary`,
  `Cslib.Crypto.withinQueries_mixBlocksAdversary`: exact `1`- and `2`-query concrete witnesses
  for the insecure encoders.
* `Cslib.Crypto.not_succWithin_blockwiseGame_noIndex`,
  `Cslib.Crypto.not_succWithin_blockwiseGame_noLength`,
  `Cslib.Crypto.not_succWithin_blockwiseGame_noIdentifier`: explicit concrete `Game.SuccWithin`
  refutations for any sub-1 bound at the `1`- or `2`-query budget.

## References

* [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020],
  Construction 4.7 and Theorem 4.8 (locator not verified).
-/

public section

namespace Cslib.Crypto

open Probability BlockwiseMAC
open scoped NNReal

/-- Concrete query-count and message-length admissibility for a `BlockwiseMACForger`: at
security parameter `n` and empty auxiliary input `[]`, the forger makes at most `r.1` signing
queries, each of message length at most `r.2`. -/
@[expose] def BlockwiseMACForger.WithinQueries (n : ℕ) (r : ℕ × ℕ) (F : BlockwiseMACForger) :
    Prop :=
  (F n []).IsQueryBounded r.1 ∧ (F n []).QueriesSatisfy fun req => req.2.length ≤ r.2

private theorem isQueryBounded_blockwiseBoundedSimulator (M : MACScheme) (E : Encoder)
    (tagBound : ℕ → ℕ) (n : ℕ) (req : Unit × List Bool) (log : List (List Bool × Tag)) :
    ProbOracleComp.IsQueryBounded
      ((M.blockwiseBoundedSimulator E tagBound n req).run log) req.2.length := by
  unfold MACScheme.blockwiseBoundedSimulator StateT.run
  refine ProbOracleComp.isCostBounded_sample_bind fun r =>
    ((OracleComp.IsCostBounded.mapM fun x _ =>
      (OracleComp.isCostBounded_map_iff _ _ 1).mpr
        (ProbOracleComp.IsQueryBounded.query ((), x))).bind_pure).mono ?_
  simpa only [Nat.mul_one] using length_blockInputs_le E (M.msgLen n) r req.2

/-- Running `blockwiseBoundedReduction E tagBound F` on a forger satisfying
`BlockwiseMACForger.WithinQueries n (q, maxLen)` produces a fixed-length forger making at most
`q * maxLen` queries (`Game.WithinQueries`). -/
theorem isQueryBounded_blockwiseBoundedReduction (M : MACScheme) (E : Encoder)
    (tagBound : ℕ → ℕ) (F : BlockwiseMACForger) (n q maxLen : ℕ)
    (hF : BlockwiseMACForger.WithinQueries n (q, maxLen) F) :
    Game.WithinQueries n (q * maxLen) (M.blockwiseBoundedReduction E tagBound F) := by
  have hcost :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun req : Unit × List Bool => req.2.length)
        (F n []) (q * maxLen) :=
    hF.1.mul_of_le_of_queriesSatisfy hF.2 fun
      | .inl _, _ => Nat.zero_le _
      | .inr _, hlen => (Nat.one_mul maxLen).symm ▸ hlen
  have hrun := ProbOracleComp.IsCostBounded.run_interpret
    (handler := M.blockwiseBoundedSimulator E tagBound n)
    (cost' := fun _ => 1)
    (fun req log => isQueryBounded_blockwiseBoundedSimulator M E tagBound n req log)
    hcost []
  unfold Game.WithinQueries MACScheme.blockwiseBoundedReduction
  exact hrun.bind_pure

/-- **Concrete security of the blockwise variable-length MAC**: if `M` satisfies fixed-length
`Game.SuccWithin` EUF-CMA security against `Game.WithinQueries`-bounded forgers with bound `ε`,
then any `BlockwiseMACForger` within `(q, maxLen)` queries succeeds against
`M.blockwiseGame fullEncoder` with probability at most
`ε n (q * maxLen) + (∑ i ∈ Finset.range q, i) / 2 ^ fieldWidth (M.msgLen n)`. -/
theorem succWithin_blockwiseGame (M : MACScheme)
    {ε : ℕ → ℕ → ℝ≥0}
    (hsuff : Game.SuccWithin (fun A n => ProbComp.eval (M.eufCmaGame A n)) Game.WithinQueries ε) :
    Game.SuccWithin
      (fun (F : BlockwiseMACForger) n =>
        ProbComp.eval (M.blockwiseGame fullEncoder F.toAdversary n))
      BlockwiseMACForger.WithinQueries
      (fun n r =>
        ε n (r.1 * r.2) +
          ((∑ i ∈ Finset.range r.1, i : ℕ) : ℝ≥0) / 2 ^ fieldWidth (M.msgLen n)) := by
  intro n ⟨q, maxLen⟩ F hF
  obtain ⟨tagBound, _, htag⟩ := M.exists_tag_length_bound_of_length_eq
  have hred : Game.succProbability
      (ProbComp.eval (M.eufCmaGame (M.blockwiseBoundedReduction fullEncoder tagBound F) n)) ≤
      ε n (q * maxLen) :=
    hsuff n (q * maxLen) _
      (isQueryBounded_blockwiseBoundedReduction M fullEncoder tagBound F n q maxLen hF)
  exact (M.succProbability_blockwiseGame_le F tagBound n q hF.1 (htag n)).trans
    (add_le_add hred le_rfl)

private theorem isQueryBounded_toForger_query_bind {α : Type} (m : List Bool) (k q : ℕ)
    {next : BlockwiseMAC.Tag → FunctionOracleComp Unit α}
    (hnext : ∀ tag, (next tag).IsQueryBounded q) :
    ((do
      let raw ← (ProbOracleComp.query ((), m) : FunctionOracleComp Unit (List Bool))
      pure (tagDecoder.decode (raw.take k))) >>= next).IsQueryBounded (1 + q) :=
  ((ProbOracleComp.IsQueryBounded.query ((), m)).bind_pure).bind hnext

private theorem queriesSatisfy_toForger_query_bind {α : Type} (m : List Bool) (k bound : ℕ)
    (hm : m.length ≤ bound) {next : BlockwiseMAC.Tag → FunctionOracleComp Unit α}
    (hnext : ∀ tag, (next tag).QueriesSatisfy fun req => req.2.length ≤ bound) :
    ((do
      let raw ← (ProbOracleComp.query ((), m) : FunctionOracleComp Unit (List Bool))
      pure (tagDecoder.decode (raw.take k))) >>= next).QueriesSatisfy
      fun req => req.2.length ≤ bound :=
  OracleComp.QueriesSatisfy.bind
    (OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query hm) fun _ =>
      OracleComp.QueriesSatisfy.pure _)
    hnext

/-- `M.swapBlocksAdversary.toForger replyBound` makes `1` query of message length
`2 * fieldWidth (M.msgLen n)`. -/
theorem withinQueries_swapBlocksAdversary (M : MACScheme) (replyBound : ℕ → ℕ → ℕ) (n : ℕ) :
    BlockwiseMACForger.WithinQueries n (1, 2 * fieldWidth (M.msgLen n))
      (M.swapBlocksAdversary.toForger replyBound) := by
  unfold BlockwiseMACForger.WithinQueries BlockwiseMACAdversary.toForger
    MACScheme.swapBlocksAdversary
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure]
  exact ⟨isQueryBounded_toForger_query_bind _ _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0,
    queriesSatisfy_toForger_query_bind _ _ _ (by simp; omega) fun _ =>
      OracleComp.QueriesSatisfy.pure _⟩

/-- `M.truncateAdversary.toForger replyBound` makes `1` query of message length
`2 * fieldWidth (M.msgLen n)`. -/
theorem withinQueries_truncateAdversary (M : MACScheme) (replyBound : ℕ → ℕ → ℕ) (n : ℕ) :
    BlockwiseMACForger.WithinQueries n (1, 2 * fieldWidth (M.msgLen n))
      (M.truncateAdversary.toForger replyBound) := by
  unfold BlockwiseMACForger.WithinQueries BlockwiseMACAdversary.toForger
    MACScheme.truncateAdversary
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure]
  exact ⟨isQueryBounded_toForger_query_bind _ _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0,
    queriesSatisfy_toForger_query_bind _ _ _ (by simp; omega) fun _ =>
      OracleComp.QueriesSatisfy.pure _⟩

/-- `M.mixBlocksAdversary.toForger replyBound` makes `2` queries of message length
`2 * fieldWidth (M.msgLen n)`. -/
theorem withinQueries_mixBlocksAdversary (M : MACScheme) (replyBound : ℕ → ℕ → ℕ) (n : ℕ) :
    BlockwiseMACForger.WithinQueries n (2, 2 * fieldWidth (M.msgLen n))
      (M.mixBlocksAdversary.toForger replyBound) := by
  unfold BlockwiseMACForger.WithinQueries BlockwiseMACAdversary.toForger
    MACScheme.mixBlocksAdversary
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure]
  refine ⟨isQueryBounded_toForger_query_bind _ _ 1 fun _ =>
      isQueryBounded_toForger_query_bind _ _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0,
    queriesSatisfy_toForger_query_bind _ _ _ (by simp; omega) fun _ =>
      queriesSatisfy_toForger_query_bind _ _ _ (by simp; omega) fun _ =>
        OracleComp.QueriesSatisfy.pure _⟩

private theorem not_succWithin_blockwiseGame_of_eq_one (M : MACScheme) {E : Encoder}
    (hE : IsPolyTimeEncoder E) (A : BlockwiseMACAdversary) {ε : ℕ → ℕ × ℕ → ℝ≥0}
    {q n : ℕ}
    (hwithin : ∀ replyBound,
      BlockwiseMACForger.WithinQueries n (q, 2 * fieldWidth (M.msgLen n)) (A.toForger replyBound))
    (hwin : Pr[M.blockwiseGame E A n] = 1)
    (hlt : ε n (q, 2 * fieldWidth (M.msgLen n)) < 1) :
    ¬ Game.SuccWithin
      (fun (F : BlockwiseMACForger) n =>
        ProbComp.eval (M.blockwiseGame E F.toAdversary n))
      BlockwiseMACForger.WithinQueries ε := by
  obtain ⟨replyBound, _, hbound⟩ := M.exists_blockwiseSign_length_bound hE
  refine Game.SuccWithin.not_of_lt n (q, 2 * fieldWidth (M.msgLen n))
    (A.toForger replyBound) (hwithin replyBound) ?_
  have h1 : Game.succProbability
      (ProbComp.eval (M.blockwiseGame E (A.toForger replyBound).toAdversary n)) = 1 :=
    NNReal.coe_inj.mp (by
      rw [Game.coe_succProbability, M.eval_blockwiseGame_toForger E A replyBound n (hbound n),
        hwin, NNReal.coe_one])
  rwa [h1]

/-- Concrete non-security without the block index: `M.swapBlocksAdversary.toForger` breaks any
`BlockwiseMACForger.WithinQueries` bound strictly below `1` at `1` query of length
`2 * fieldWidth (M.msgLen n)`. -/
theorem not_succWithin_blockwiseGame_noIndex (M : MACScheme) {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hw : ∃ n, 3 ≤ fieldWidth (M.msgLen n) ∧ ε n (1, 2 * fieldWidth (M.msgLen n)) < 1) :
    ¬ Game.SuccWithin
      (fun (F : BlockwiseMACForger) n =>
        ProbComp.eval (M.blockwiseGame noIndexEncoder F.toAdversary n))
      BlockwiseMACForger.WithinQueries ε := by
  obtain ⟨n, hwn, hlt⟩ := hw
  exact not_succWithin_blockwiseGame_of_eq_one M isPolyTimeEncoder_noIndexEncoder
    M.swapBlocksAdversary (fun rb => withinQueries_swapBlocksAdversary M rb n)
    (M.blockwiseGame_noIndex n hwn) hlt

/-- Concrete non-security without the message length: `M.truncateAdversary.toForger` breaks any
`BlockwiseMACForger.WithinQueries` bound strictly below `1` at `1` query of length
`2 * fieldWidth (M.msgLen n)`. -/
theorem not_succWithin_blockwiseGame_noLength (M : MACScheme) {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hw : ∃ n, 3 ≤ fieldWidth (M.msgLen n) ∧ ε n (1, 2 * fieldWidth (M.msgLen n)) < 1) :
    ¬ Game.SuccWithin
      (fun (F : BlockwiseMACForger) n =>
        ProbComp.eval (M.blockwiseGame noLengthEncoder F.toAdversary n))
      BlockwiseMACForger.WithinQueries ε := by
  obtain ⟨n, hwn, hlt⟩ := hw
  exact not_succWithin_blockwiseGame_of_eq_one M isPolyTimeEncoder_noLengthEncoder
    M.truncateAdversary (fun rb => withinQueries_truncateAdversary M rb n)
    (M.blockwiseGame_noLength n hwn) hlt

/-- Concrete non-security without the identifier: `M.mixBlocksAdversary.toForger` breaks any
`BlockwiseMACForger.WithinQueries` bound strictly below `1` at `2` queries of length
`2 * fieldWidth (M.msgLen n)`. -/
theorem not_succWithin_blockwiseGame_noIdentifier (M : MACScheme) {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hw : ∃ n, 3 ≤ fieldWidth (M.msgLen n) ∧ ε n (2, 2 * fieldWidth (M.msgLen n)) < 1) :
    ¬ Game.SuccWithin
      (fun (F : BlockwiseMACForger) n =>
        ProbComp.eval (M.blockwiseGame noIdentifierEncoder F.toAdversary n))
      BlockwiseMACForger.WithinQueries ε := by
  obtain ⟨n, hwn, hlt⟩ := hw
  exact not_succWithin_blockwiseGame_of_eq_one M isPolyTimeEncoder_noIdentifierEncoder
    M.mixBlocksAdversary (fun rb => withinQueries_mixBlocksAdversary M rb n)
    (M.blockwiseGame_noIdentifier n hwn) hlt

end Cslib.Crypto
