/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.AggregateMAC.Scheme
public import CslibFrontier.Crypto.Computational.AggregateMAC.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Crypto.Computational.AggregateMAC.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.TwoQueryCollapse

/-!
# Tests for Fixed-Sender Signing-Only XOR Aggregate MAC Security

* Framing: the record encodings agree with the tuple encodings they replace, entry by entry by
  `rfl`, and for the `t`-sender attempt and verifier input as whole words against the tuple
  encoding of the batch of `(sender, message)` pairs.
* Word-level verification and `hasOddFreshEntry` on small inputs (`decide`), including wrong tags,
  wrong widths, even and odd multiplicities and sender separation.
* Wrong-width signing requests are rejected without logging by the two signing oracles of the
  games and by the reduction's log handler.
* Query bounds `Q + L` of the two reductions on one-query forgers.
* Quantitative clients: the echo family is broken with probability `1`, so the bounds
  `succProbability_aggMacEufCmaGame_le` and `succProbability_aggMacMultiEufCmaGame_le` force a
  PRF advantage of at least `1 - 1 / 2 ^ n`, for one key and for two senders.
-/

public section

namespace CslibFrontierTests.Crypto.AggregateMACSecurity

open Cslib Cslib.Crypto Cslib.Crypto.AggregateMAC Cslib.Crypto.Primitives.AggregateMAC
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Hoisted toy function families and forgers -/

/-- Key-ignoring message-echo function family (length-preserving and polynomial-time). -/
@[expose] def echoFamily (_ msg : List Bool) : List Bool := msg

/-- Key-XOR function family distinguishing different keys of the same width. -/
@[expose] def keyXorFamily (key msg : List Bool) : List Bool := List.zipWith xor key msg

/-- One-query forger used to check `isQueryBounded_prfToAggMacDistinguisher`. -/
@[expose] def oneQueryAggForger : AggMacForger := fun n _ => do
  let tag ← ProbOracleComp.query ((), List.replicate n false)
  pure ⟨[List.replicate n false, List.replicate n true], tag⟩

/-- One-query `2`-sender multi-key forger used to check
`isQueryBounded_prfToAggMacMultiDistinguisher`. -/
@[expose] def oneQueryMultiForger : MultiAggMacForger 2 := fun n _ => do
  let tag ← ProbOracleComp.query ((0 : Fin 2), List.replicate n false)
  pure ⟨[⟨0, List.replicate n false⟩, ⟨1, List.replicate n true⟩], tag⟩

/-- Zero-query PPT forger attacking `echoFamily` by returning `⟨[1ⁿ], 1ⁿ⟩`. -/
@[expose] def zeroQueryEchoForger : AggMacForger :=
  fun n _ => pure ⟨[List.replicate n true], List.replicate n true⟩

/-- Zero-query `2`-sender PPT forger attacking `echoFamily` by combining entries from senders
`0` and `1`: `[⟨0, 1ⁿ⟩, ⟨1, 0ⁿ⟩]` with tag `1ⁿ`. -/
@[expose] def zeroQueryMultiEchoForger : MultiAggMacForger 2 :=
  fun n _ => pure ⟨[⟨0, List.replicate n true⟩, ⟨1, List.replicate n false⟩], List.replicate n true⟩

/-! ### Definitional `enc_structure` framing checks -/

-- Encoded words match the framed tuple layouts by `rfl`.
example {t : ℕ} (e : Entry (Fin t) (List Bool)) :
    encMultiAggEntry t e = encProd (encFinEnum (Fin t)) encBits (e.key, e.msg) :=
  rfl

example (f : AggMacForgery (List Bool)) :
    encAggForgery f = encProd (encList encBits) encBits (f.batch, f.tag) :=
  rfl

/-- The batch of a `t`-sender attempt is encoded as the list of the tuple encodings of its
`(sender, message)` pairs. -/
theorem encList_encMultiAggEntry {t : ℕ} (batch : List (Entry (Fin t) (List Bool))) :
    encList (encMultiAggEntry t) batch =
      encList (encProd (encFinEnum (Fin t)) encBits) (batch.map fun e => (e.key, e.msg)) := by
  change batch.flatMap _ = (batch.map _).flatMap _
  rw [List.flatMap_map]
  rfl

example {t : ℕ} (f : AggMacForgery (Entry (Fin t) (List Bool))) :
    encMultiAggForgery t f =
      encProd (encList (encProd (encFinEnum (Fin t)) encBits)) encBits
        (f.batch.map fun e => (e.key, e.msg), f.tag) := by
  rw [encProd_apply, ← encList_encMultiAggEntry]
  rfl

example (x : AggVerifyInput) :
    encAggVerifyInput x =
      encProd encUnary (encProd encBits (encProd (encList encBits) encBits))
        (x.param, x.key, x.attempt.batch, x.attempt.tag) :=
  rfl

example {t : ℕ} (x : MultiAggVerifyInput t) :
    encMultiAggVerifyInput t x =
      encProd encUnary
        (encProd encBits (encProd (encList (encProd (encFinEnum (Fin t)) encBits)) encBits))
        (x.param, x.keys, x.attempt.batch.map fun e => (e.key, e.msg), x.attempt.tag) := by
  simp only [encProd_apply]
  rw [← encList_encMultiAggEntry]
  rfl

/-! ### Concrete word-level algorithm and freshness tests -/

example :
    aggMacVerifyWord echoFamily 2 [true, false]
        ⟨[[false, true], [true, true]], [true, false]⟩ = true := by
  decide

example :
    aggMacVerifyWord echoFamily 2 [true, false]
        ⟨[[false, true], [true, true]], [true, true]⟩ = false := by
  decide

example :
    aggMacVerifyWord echoFamily 2 [true, false]
        ⟨[[false, true], [true]], [false, true]⟩ = false := by
  decide

example :
    aggMacMultiTagWord keyXorFamily 2 [true, false, false, true]
        ⟨(0 : Fin 2), [true, true]⟩ = [false, true] := by
  decide

example :
    aggMacMultiTagWord keyXorFamily 2 [true, false, false, true]
        ⟨(1 : Fin 2), [true, true]⟩ = [true, false] := by
  decide

example :
    aggMacMultiVerifyWord keyXorFamily 2 [true, false, false, true]
        ⟨[⟨(0 : Fin 2), [true, true]⟩, ⟨(1 : Fin 2), [true, true]⟩], [true, true]⟩ = true := by
  decide

example :
    aggMacMultiVerifyWord keyXorFamily 2 [true, false, false, true]
        ⟨[⟨(0 : Fin 2), [true, true]⟩, ⟨(1 : Fin 2), [true, true]⟩], [false, false]⟩ = false := by
  decide

example : hasOddFreshEntry [] [[true, false]] = true := by decide

example : hasOddFreshEntry [] [[true, false], [true, false]] = false := by decide

example : hasOddFreshEntry [] [[true, false], [true, false], [true, false]] = true := by decide

example :
    hasOddFreshEntry [[true, false], [false, true]] [[false, true], [true, false]] = false := by
  decide

example :
    hasOddFreshEntry [[true, false]] [[true, false], [false, true], [false, true]] = false := by
  decide

example :
    hasOddFreshEntry [Entry.mk (0 : Fin 2) [true, false]]
      [Entry.mk (1 : Fin 2) [true, false]] = true := by
  decide

/-! ### Wrong-width signing requests -/

/-- The signing oracle of `aggMacEufCmaGame` rejects wrong-width requests without logging them. -/
theorem macSigningOracleOn_rejects_wrong_len :
    macSigningOracleOn (fun n msg => msg.length == n) (prfOracle echoFamily 2) 2 [true, false]
        ((), [true]) [[false, true]] =
      pure ([], [[false, true]]) := by
  simp [macSigningOracleOn, macChannelSigningOracleOn]

/-- `aggMacMultiSigningOracle` rejects wrong-width requests without logging them. -/
theorem aggMacMultiSigningOracle_rejects_wrong_len :
    aggMacMultiSigningOracle keyXorFamily 2 [true, false, false, true] ((1 : Fin 2), [true])
        [⟨0, [false, true]⟩] =
      pure ([], [⟨0, [false, true]⟩]) := by
  simp [aggMacMultiSigningOracle, macChannelSigningOracleOn]

/-- The log handler of the reductions, `macChannelLogHandlerOn` with entry logging, rejects
wrong-width requests without issuing an oracle query or modifying the logged query list. -/
theorem macChannelLogHandlerOn_rejects_wrong_len :
    macChannelLogHandlerOn (fun n msg => msg.length == n) id (Function.uncurry Entry.mk) 2
        ((), [true]) [⟨(), [false, true]⟩] =
      pure ([], [⟨(), [false, true]⟩]) := by
  simp [macChannelLogHandlerOn]

/-! ### Query-bound and quantitative security instantiations -/

/-- Query bound `(Q + L) = 1 + 2` for `prfToAggMacDistinguisher oneQueryAggForger`. -/
theorem oneQueryAggForger_distinguisher_queryBounded (n : ℕ) :
    (prfToAggMacDistinguisher oneQueryAggForger n []).IsQueryBounded (1 + 2) := by
  refine isQueryBounded_prfToAggMacDistinguisher ?_ ?_
  · refine ((ProbOracleComp.IsQueryBounded.query
      (spec := fun _ : Unit × List Bool => List Bool) ((), List.replicate n false)).bind
        fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  · intro f hf
    simp only [oneQueryAggForger, OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hf
    rcases hf with ⟨_, _, hmem⟩
    simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    simp

/-- Query bound `(Q + L) = 1 + 2` for `prfToAggMacMultiDistinguisher 2 oneQueryMultiForger`. -/
theorem oneQueryMultiForger_distinguisher_queryBounded (n : ℕ) :
    (prfToAggMacMultiDistinguisher 2 oneQueryMultiForger n []).IsQueryBounded (1 + 2) := by
  refine isQueryBounded_prfToAggMacMultiDistinguisher ?_ ?_
  · refine ((ProbOracleComp.IsQueryBounded.query
      (spec := fun _ : Fin 2 × List Bool => List Bool)
      ((0 : Fin 2), List.replicate n false)).bind
        fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  · intro f hf
    simp only [oneQueryMultiForger, OracleComp.support, OracleComp.mem_supportWith_bind_iff] at hf
    rcases hf with ⟨_, _, hmem⟩
    simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    simp

/-- `zeroQueryEchoForger` runs in strict oracle-PPT time. -/
theorem isOraclePPT_zeroQueryEchoForger :
    IsOraclePPT encAggForgery zeroQueryEchoForger := by
  apply ComputableInPolyTime.isOraclePPTOn
  have hword : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 true)
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.bitsReplicate true).comp (.fst _ _)
  have hbatch : ComputableInPolyTime (fun p : ℕ × List Bool => [List.replicate p.1 true])
      (encProd encUnary encBits) (encList encBits) :=
    (ComputableInPolyTime.cons encBits).comp (hword.prod (ComputableInPolyTime.const []))
  fun_prop

/-- `zeroQueryEchoForger` is `IsOraclePPT` and breaks `echoFamily` with probability `1`, forcing
the induced PRF distinguishing advantage against `echoFamily` to be at least `1 - 1 / 2 ^ n`. -/
theorem echoFamily_prf_distinguish_lower_bound (n : ℕ) :
    (1 : ℝ≥0) ≤
      Game.advantage
          (ProbComp.eval (prfRealGame id echoFamily
            (prfToAggMacDistinguisher zeroQueryEchoForger) n))
          (ProbComp.eval (prfIdealGame id id
            (prfToAggMacDistinguisher zeroQueryEchoForger) n)) +
        1 / 2 ^ n := by
  have hlen : ∀ key query : List Bool, query.length = key.length →
      (echoFamily key query).length = key.length := fun _ _ h => h
  have hbound := succProbability_aggMacEufCmaGame_le hlen zeroQueryEchoForger n
  have hwin : Game.succProbability
      (ProbComp.eval (aggMacEufCmaGame echoFamily zeroQueryEchoForger n)) = 1 := by
    simp only [aggMacEufCmaGame, zeroQueryEchoForger, OracleComp.interpret_pure, StateT.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, BitString.eval_sampleList]
    have htag (key : List Bool) :
        Cslib.BitString.listXor n [prfOracle echoFamily n key (List.replicate n true)] =
          List.replicate n true := by
      have heq : [List.replicate n true] = List.ofFn (fun _ : Fin 1 => List.replicate n true) :=
        rfl
      simp only [prfOracle, echoFamily, List.length_replicate, ↓reduceIte]
      rw [heq, Cslib.BitString.listXor_eq_ofFn_sum, Fin.sum_univ_one]
      exact BitString.ofFn_ofList List.length_replicate
    have hver : ∀ key : List Bool, aggMacVerifyWord echoFamily n key
        ⟨[List.replicate n true], List.replicate n true⟩ = true := by
      intro key
      simpa [aggMacVerifyWord, aggMacVerifyWith, echoFamily] using htag key
    have hfresh : hasOddFreshEntry ([] : List (List Bool)) [List.replicate n true] = true := by
      simp [hasOddFreshEntry]
    simp_rw [hver, hfresh, Bool.and_self, PMF.bind_const]
    simp [Game.succProbability]
  simpa [hwin] using hbound

/-- End-to-end `2`-sender quantitative client: `zeroQueryMultiEchoForger` combines tags from
senders `0` and `1` and forges against `echoFamily` with probability `1`, forcing the `2`-hybrid
PRF distinguishing sum from `succProbability_aggMacMultiEufCmaGame_le` to be at least
`1 - 1 / 2 ^ n`. -/
theorem echoFamily_multi_prf_distinguish_lower_bound (n : ℕ) :
    (1 : ℝ≥0) ≤
      (∑ j ∈ Finset.range 2,
        Game.advantage
          (ProbComp.eval (prfRealGame id echoFamily
            (prfMultiReduction echoFamily 2 j
              (prfToAggMacMultiDistinguisher 2 zeroQueryMultiEchoForger)) n))
          (ProbComp.eval (prfIdealGame id id
            (prfMultiReduction echoFamily 2 j
              (prfToAggMacMultiDistinguisher 2 zeroQueryMultiEchoForger)) n))) +
        1 / 2 ^ n := by
  have hlen : ∀ key query : List Bool, query.length = key.length →
      (echoFamily key query).length = key.length := fun _ _ h => h
  have hbound := succProbability_aggMacMultiEufCmaGame_le hlen 2 zeroQueryMultiEchoForger n
  have hwin : Game.succProbability
      (ProbComp.eval (aggMacMultiEufCmaGame echoFamily 2 zeroQueryMultiEchoForger n)) = 1 := by
    simp only [aggMacMultiEufCmaGame, zeroQueryMultiEchoForger, OracleComp.interpret_pure,
      StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      BitString.eval_sampleList]
    have hxor : Cslib.BitString.listXor n [List.replicate n true, List.replicate n false] =
        List.replicate n true := by
      rw [Cslib.BitString.listXor_pair]
      refine List.ext_getElem (by simp) fun i _ hi₂ => ?_
      have hin : i < n := by simpa using hi₂
      simp [BitString.ofList, Pi.add_apply, Bool.add_eq_xor, hin]
    have hver : ∀ keys : List Bool, aggMacMultiVerifyWord echoFamily n keys
        ⟨[⟨(0 : Fin 2), List.replicate n true⟩, ⟨(1 : Fin 2), List.replicate n false⟩],
          List.replicate n true⟩ = true := by
      intro keys
      simp [aggMacMultiVerifyWord, aggMacVerifyWith, aggMacMultiTagWord, prfOracle, echoFamily,
        hxor]
    have hfresh : hasOddFreshEntry ([] : List (Entry (Fin 2) (List Bool)))
        [⟨0, List.replicate n true⟩, ⟨1, List.replicate n false⟩] = true := by
      have hne : (Entry.mk (0 : Fin 2) (List.replicate n true)) ≠
          Entry.mk (1 : Fin 2) (List.replicate n false) := fun h => by cases h
      simp [hasOddFreshEntry, hne, hne.symm]
    simp_rw [hver, hfresh, Bool.and_self, PMF.bind_const]
    simp [Game.succProbability]
  simpa [hwin] using hbound

/-- Client of the headline theorem by dot notation: against a `PseudorandomFunction`, the
strict oracle-PPT forger `zeroQueryEchoForger` succeeds with negligible probability. -/
example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (aggMacEufCmaGame family zeroQueryEchoForger n)) :=
  hprf.aggMacEufCma zeroQueryEchoForger isOraclePPT_zeroQueryEchoForger

/-- The two-sender headline theorem by dot notation. -/
example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    AggMacMultiEUFCMA family 2 :=
  hprf.aggMacMultiEufCma 2

/-- Concrete `(0, 1)`-query non-trivial `< 1` regime for `aggXorFamily` at `n = 4` (`1 / 16 < 1`),
single key and `3` senders, plus `0`-batch and `0`-sender boundary collapses. -/
private example (adv1 : AggMacForger) (hw1 : WithinAggMacQueries 4 ⟨0, 1⟩ adv1)
    (adv3 : MultiAggMacForger 3) (hw3 : WithinMultiAggMacQueries 3 4 ⟨0, 1⟩ adv3) :
    Game.succProbability (ProbComp.eval (aggMacEufCmaGame aggXorFamily adv1 4)) ≤ 1 / 16 ∧
      Game.succProbability (ProbComp.eval (aggMacMultiEufCmaGame aggXorFamily 3 adv3 4)) ≤
        1 / 16 ∧
      (1 / 16 : ℝ≥0) < 1 := by
  have h1 := aggMacEufCma_aggXorFamily_zeroOne_succWithin 4 () adv1 hw1
  have h3 := aggMacMultiEufCma_aggXorFamily_zeroOne_succWithin 3 4 () adv3 hw3
  norm_num at h1 h3 ⊢
  exact ⟨h1, h3⟩

private example :
    Game.succProbability
        (ProbComp.eval (prfIdealGame id id (prfToAggMacDistinguisher zeroGuessForger) 4)) =
      1 / 16 := by
  rw [succProbability_prfIdealGame_zeroGuessForger_eq 4]
  norm_num

private example (family : List Bool → List Bool → List Bool) (adv : AggMacForger)
    {n q : ℕ} (hw : WithinAggMacQueries n ⟨q, 0⟩ adv) :
    Game.succProbability (ProbComp.eval (aggMacEufCmaGame family adv n)) = 0 :=
  succProbability_aggMacEufCmaGame_eq_zero_of_batchLength_zero family hw

private example (family : List Bool → List Bool → List Bool) :
    Game.SuccWithin (fun adv n => ProbComp.eval (aggMacMultiEufCmaGame family 0 adv n))
      (WithinMultiAggMacQueries 0) (fun _ _ => 0) :=
  aggMacMultiEufCma_zero_succWithin family (WithinMultiAggMacQueries 0)

/-- Concrete `⟨1, 1⟩` separation for `aggXorFamily` and `⟨0, 1⟩` refutation for constant-zero. -/
private example :
    ¬ Game.SuccWithin (fun adv m => ProbComp.eval (aggMacEufCmaGame aggXorFamily adv m))
        WithinAggMacQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin (fun adv m => ProbComp.eval (aggMacMultiEufCmaGame aggXorFamily 3 adv m))
        (WithinMultiAggMacQueries 3) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (fun adv m => ProbComp.eval
          (aggMacEufCmaGame (fun key _ => List.replicate key.length false) adv m))
        WithinAggMacQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨not_aggMacEufCma_succWithin_aggXorFamily (n := 4) (by decide) (by norm_num),
    not_aggMacMultiEufCma_succWithin_aggXorFamily (t := 3) (n := 4) (by decide) (by decide)
      (by norm_num),
    not_aggMacEufCma_succWithin_constZero (n := 4) (by norm_num)⟩

/-- Positive non-vacuous `< 1` instantiation of `aggMacEufCma_succWithin_oneQuery` and
`aggMacMultiEufCma_succWithin_oneQuery` on concrete inhabited `⟨0, 1⟩` forgers at `n = 4`
(`1 / 16 < 1`), discharging the `≤ 1`-query PRF premise via `aggXorFamily`. -/
private example :
    let adv3 : MultiAggMacForger 3 :=
      fun m _ => pure ⟨[⟨0, List.replicate m false⟩], List.replicate m false⟩
    Game.succProbability (ProbComp.eval (aggMacEufCmaGame aggXorFamily zeroGuessForger 4)) ≤
        1 / 16 ∧
      Game.succProbability (ProbComp.eval (aggMacMultiEufCmaGame aggXorFamily 3 adv3 4)) ≤
        1 / 16 ∧
      (1 / 16 : ℝ≥0) < 1 := by
  intro adv3
  have hw3 : WithinMultiAggMacQueries 3 4 ⟨0, 1⟩ adv3 :=
    ⟨.pure _ 0, fun _ hf => by
      rcases OracleComp.eq_of_mem_supportWith_pure hf with rfl
      simp⟩
  have h1 := aggMacEufCma_succWithin_oneQuery length_aggXorFamily
    prf_aggXorFamily_indistinguishableWithin_oneQuery 4 ⟨0, 1⟩ zeroGuessForger
    ⟨by decide, withinAggMacQueries_zeroGuessForger 4⟩
  have h3 := aggMacMultiEufCma_succWithin_oneQuery length_aggXorFamily 3
    prf_aggXorFamily_indistinguishableWithin_oneQuery 4 ⟨0, 1⟩ adv3 ⟨by decide, hw3⟩
  norm_num at h1 h3 ⊢
  exact ⟨h1, h3⟩

/-- Negative `2`-query lower-bound witness for fixed `n`-bit keys under `Game.WithinQueries`:
for every `family` and `n`, any `Game.WithinQueries` PRF bound `εPRF` satisfies
`1 - 1 / 2 ^ n ≤ εPRF n 2`, refuting `ε = 1 / 2` at `n = 4, q = 2` for both `prfRealGame` and
`prfMultiRealGame`, and forcing `1 ≤ εPRF 4 5 + 1 / 16` and `46 / 16 ≤ 3 * εPRF 4 5 + 1 / 16`. -/
private example (family : List Bool → List Bool → List Bool) :
    (∀ (εPRF : ℕ → ℕ → ℝ≥0),
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (prfRealGame id family D n))
        (fun D n => ProbComp.eval (prfIdealGame id id D n))
        Game.WithinQueries εPRF →
      (∀ n, 1 - (1 : ℝ≥0) / 2 ^ n ≤ εPRF n 2) ∧
        (1 : ℝ≥0) ≤ εPRF 4 5 + 1 / 16 ∧
        (46 : ℝ≥0) / 16 ≤ 3 * εPRF 4 5 + 1 / 16 ∧
        (1 : ℝ≥0) < 46 / 16) ∧
    ¬ Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (prfRealGame id family D n))
        (fun D n => ProbComp.eval (prfIdealGame id id D n))
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (prfMultiRealGame family 3 D n))
        (fun D n => ProbComp.eval (prfMultiIdealGame 3 D n))
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hsub : (1 : ℝ≥0) - 1 / 2 ^ 4 = 15 / 16 := tsub_eq_of_eq_add (by norm_num)
  refine ⟨fun εPRF hPRF => ?_,
    PRF.not_prf_indistinguishableWithin_queries_of_lt id family (n := 4) (q := 2)
      (by decide) (by decide) (by rw [hsub]; norm_num),
    PRF.not_prfMulti_indistinguishableWithin_queries_of_lt family (t := 3) (n := 4) (q := 2)
      (by decide) (by decide) (by rw [hsub]; norm_num)⟩
  have h2 : ∀ n, 1 - (1 : ℝ≥0) / 2 ^ n ≤ εPRF n 2 := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (PRF.advantage_prfTwoQueryKeyEnumDist_ge id family hn).trans
        (hPRF n 2 _ (PRF.withinQueries_prfTwoQueryKeyEnumDist id family le_rfl))
  have h45 : (15 : ℝ≥0) / 16 ≤ εPRF 4 5 := by
    simpa only [hsub] using
      (PRF.advantage_prfTwoQueryKeyEnumDist_ge id family (n := 4) (by decide)).trans
        (hPRF 4 5 _ (PRF.withinQueries_prfTwoQueryKeyEnumDist id family (by decide)))
  refine ⟨h2, ?_, ?_, by norm_num⟩
  · calc (1 : ℝ≥0) = 15 / 16 + 1 / 16 := by norm_num
      _ ≤ εPRF 4 5 + 1 / 16 := add_le_add h45 le_rfl
  · calc (46 : ℝ≥0) / 16 = 3 * (15 / 16) + 1 / 16 := by norm_num
      _ ≤ 3 * εPRF 4 5 + 1 / 16 := add_le_add (mul_le_mul_of_nonneg_left h45 zero_le) le_rfl

end CslibFrontierTests.Crypto.AggregateMACSecurity
