/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.RandomOracle
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Crypto.Primitives.PRF.HashThenPRF
public import CslibFrontier.Crypto.Primitives.UHF.Computational
import CslibFrontier.Crypto.Computational.PseudorandomFunction.GuardedGame
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Foundations.Data.BitString.List.Injectivity
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.RandomOracle.Through
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.RealizeOraclePPT

/-!
# Computational security of hash-then-PRF on words

The reduction samples a private hash key and forwards the digest of each valid word to its
PRF challenger. Malformed words receive an empty reply without a call. A reply is read only
up to the declared output width, even if the challenger returns a longer word.

This is the real-game step of [BonehShoup2023], v0.6, §7.3, printed p. 264, toward (7.21).
The real law uses two independent uniform keys and the composition `PRF.hashThenPRF` from
(7.18). The hash is given on words with a polynomial-time domain test. Repeated queries are
allowed.

The query collector for Game 2 runs the same adversary against a fresh lazy random function and
outputs the distinct valid queries in its cache. It is strict PPT and its output length is bounded
by the adversary's query budget. Equation (7.22) is the ideal-game comparison: hashing before the
random function changes the adversary's success probability by at most the probability that
Game 2's collected queries contain a hash collision.

The resulting uniform strict oracle-PPT security theorem is the word form of Theorem 7.7.
The PRF key has `n` bits and the independently sampled hash key has `keyLen n` bits. The
ideal random function is sampled lazily on the valid message domain regardless of its size.
The two concrete bounds use the certified multi-query collector and the bounded fair-bit
collision-pair reduction.

## Main definitions

* `Cslib.Crypto.PRF.hashThenPRFWordReduction`: the explicit function-oracle adversary `B_F`.
* `Cslib.Crypto.PRF.hashThenPRFWordRealGame`: the real game under independent keys.
* `Cslib.Crypto.PRF.hashThenPRFWordIdealRun`: the decision and final cache in Game 2.
* `Cslib.Crypto.PRF.hashThenPRFWordIdealQueries`: the word query collector `B'_H` in Game 2.

## Main results

* `Cslib.Crypto.PRF.isOraclePPT_hashThenPRFWordReduction`: uniform strict oracle PPT.
* `Cslib.Crypto.PRF.isQueryBounded_hashThenPRFWordReduction`: at most one call per input query.
* `Cslib.Crypto.PRF.eval_prfRealGame_hashThenPRFWordReduction`: its real PRF run has the law
  of the word version of Game 0 in the proof of Theorem 7.7. At the tested level, the
  wrapper preserves real replies shorter than the fixed ideal reply width. If the real
  replies all have that width, the reply convention specializes to the source's codomain.
* `Cslib.Crypto.PRF.eval_hashThenPRFWordIdealRun_map_fst_eq_prfIdealGameOn`: projection of
  `hashThenPRFWordIdealRun` onto `Prod.fst` coincides with `prfIdealGameOn`.
* `Cslib.Crypto.PRF.isPPTOn_hashThenPRFWordIdealQueries`: a uniform strict PPT collector.
* `Cslib.Crypto.PRF.nodup_valid_of_mem_support_hashThenPRFWordIdealQueries`: collected queries
  are distinct and valid.
* `Cslib.Crypto.PRF.length_le_of_mem_support_hashThenPRFWordIdealQueries`: output length respects
  the adversary's query bound.
* `Cslib.Crypto.PRF.advantage_hashThenRandomFunctionWord_le_multiQuery`: ideal-game comparison
  for a digest with a finite key type.
* `Cslib.Crypto.PRF.advantage_prfIdealGame_hashThenPRFWordReduction_le`: the comparison of the
  two ideal games for word keys.
* `Cslib.Crypto.PRF.advantage_hashThenPRFWord_le_add_multiQuery` and
  `Cslib.Crypto.PRF.advantage_hashThenPRFWord_le_add_collision`: equations (7.20) and (7.19).
* `Cslib.Crypto.PRF.computableInPolyTime_hashThenPRFWord`: the composition's evaluator.
* `Cslib.Crypto.PRF.hashThenPRFWord_indistinguishable`: the asymptotic word security theorem.
-/

public section

namespace Cslib.Crypto.PRF

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Encode the context and key word in that order, each framed by `encProd`,
followed by the raw query word. -/
abbrev encKeyedWordInput {α : Type} (enc : α ↪ List Bool) :
    α × List Bool × List Bool ↪ List Bool :=
  encProd enc (encProd encBits encBits)

/-- Sample a private hash key at the supplied width. On accepted requests, pass the
hash to the challenger and return only the declared reply prefix. -/
noncomputable def hashThenPRFWordReductionAt (keyLen outLen : ℕ)
    (valid : List Bool → Bool) (H : List Bool → List Bool → List Bool)
    (A : FunctionOracleComp Unit Bool) : FunctionOracleComp Unit Bool := do
  let key ← ProbOracleComp.sample (BitString.sampleList keyLen)
  ProbOracleComp.simulate
    (precomposeFunctionOracleQuery valid (H key) (List.take outLen)) A

/-- The hash-then-PRF reduction with parameters scheduled by unary security level. -/
noncomputable def hashThenPRFWordReduction (keyLen outLen : ℕ → ℕ)
    (valid : ℕ → List Bool → Bool) (H : ℕ → List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) : OracleDistinguisher :=
  fun n aux => hashThenPRFWordReductionAt (keyLen n) (outLen n) (valid n) (H n) (A n aux)

/-- The reduction's query budget is at most that of the original adversary. -/
theorem isQueryBounded_hashThenPRFWordReduction (keyLen outLen : ℕ → ℕ)
    (valid : ℕ → List Bool → Bool) (H : ℕ → List Bool → List Bool → List Bool)
    {A : OracleDistinguisher} {n Q : ℕ} {aux : List Bool} (hQ : (A n aux).IsQueryBounded Q) :
    (hashThenPRFWordReduction keyLen outLen valid H A n aux).IsQueryBounded Q := by
  rw [hashThenPRFWordReduction, hashThenPRFWordReductionAt, ← Nat.zero_add Q]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind fun key => hQ.simulate fun request => ?_
  unfold precomposeFunctionOracleQuery
  split_ifs
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  · exact OracleComp.IsCostBounded.pure _ 1

/-- A property of the hash outputs on valid requests holds for every query of the
word reduction, independently of the challenger's replies. -/
theorem queriesSatisfy_hashThenPRFWordReductionAt (keyLen outLen : ℕ)
    (valid : List Bool → Bool) (H : List Bool → List Bool → List Bool)
    (A : FunctionOracleComp Unit Bool) {P : List Bool → Prop}
    (hH : ∀ key word, key.length = keyLen → valid word = true → P (H key word)) :
    (hashThenPRFWordReductionAt keyLen outLen valid H A).QueriesSatisfy (fun q => P q.2) := by
  rw [hashThenPRFWordReductionAt]
  change OracleComp.IsCostBounded _ _ (0 + 0)
  let good (q : Unit × List Bool) := P q.2
  refine (ProbOracleComp.QueriesSatisfy.sample (p := good) _).bind_on_support ?_
  intro key hkey
  rw [ProbOracleComp.support_sample, BitString.eval_sampleList] at hkey
  have hlen := BitString.length_of_mem_support_uniformList hkey
  exact ProbOracleComp.queriesSatisfy_simulate
    (fun request => queriesSatisfy_precomposeFunctionOracleQuery (hH key request.2 hlen)) _

/-- The scheduled reduction preserves a property of the hash outputs at its security level. -/
theorem queriesSatisfy_hashThenPRFWordReduction
    (keyLen outLen : ℕ → ℕ) (valid : ℕ → List Bool → Bool)
    (H : ℕ → List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) (n : ℕ) (aux : List Bool) {P : List Bool → Prop}
    (hH : ∀ key word, key.length = keyLen n → valid n word = true → P (H n key word)) :
    (hashThenPRFWordReduction keyLen outLen valid H A n aux).QueriesSatisfy (fun q => P q.2) :=
  queriesSatisfy_hashThenPRFWordReductionAt (keyLen n) (outLen n) (valid n) (H n) (A n aux) hH

private theorem runWith_hashReduction_eq_word (keyLen outLen : ℕ)
    (valid : List Bool → Bool) (H : List Bool → List Bool → List Bool)
    (A : FunctionOracleComp Unit Bool) {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (state : State) :
    ProbOracleComp.runWith oracle
        (ProbOracleComp.simulate (fun y => List.take outLen <$> ProbOracleComp.query ((), y))
          (hashReduction (fun (k : BitString keyLen) (m : List Bool) => H (List.ofFn k) m)
            (ProbOracleComp.simulate
              (fun req : Unit × List Bool =>
                if valid req.2 then ProbOracleComp.query req.2 else pure [])
              A))) state =
      ProbOracleComp.runWith oracle
        (hashThenPRFWordReductionAt keyLen outLen valid H A) state := by
  simp only [hashThenPRFWordReductionAt, hashReduction, ProbOracleComp.runWith_simulate,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_uniform,
    BitString.eval_sampleList, BitString.uniformList, PMF.bind_map, Function.comp_def]
  congr 1 with key : 1
  congr 2 with req s : 2
  unfold precomposeFunctionOracleQuery
  split_ifs <;>
    simp [ProbOracleComp.runWith_query, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure]

private theorem isOraclePPTOn_hashReduction {α : Type} {enc : α ↪ List Bool}
    {keyLen outLen : α → ℕ} {valid : α → List Bool → Bool}
    {H : α → List Bool → List Bool → List Bool}
    (hkeyLen : ComputableInPolyTime keyLen enc encUnary)
    (houtLen : ComputableInPolyTime outLen enc encUnary)
    (hvalid : ComputableInPolyTime (fun x => valid x.1 x.2) (encProd enc encBits) encBool)
    (hH : ComputableInPolyTime (fun x => H x.1 x.2.1 x.2.2)
      (encKeyedWordInput enc) encBits)
    {A : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn enc encBool A) :
    IsOraclePPTOn enc encBool (fun input =>
      ProbOracleComp.simulate (fun y => List.take (outLen input) <$> ProbOracleComp.query ((), y))
        (hashReduction
          (fun (k : BitString (keyLen input)) (m : List Bool) => H input (List.ofFn k) m)
          (ProbOracleComp.simulate
            (fun req : Unit × List Bool =>
              if valid input req.2 then ProbOracleComp.query req.2 else pure [])
            (A input)))) :=
  (by realize_oracle_ppt [hashThenPRFWordReductionAt, precomposeFunctionOracleQuery] :
    IsOraclePPTOn enc encBool fun input =>
      hashThenPRFWordReductionAt (keyLen input) (outLen input) (valid input) (H input)
        (A input)).congr fun input _ oracle state =>
    (runWith_hashReduction_eq_word (keyLen input) (outLen input) (valid input) (H input)
      (A input) oracle state).symm

/-- The hash-then-PRF reduction is strict oracle PPT in the explicit input encoding.
The hash evaluator, guard and unary widths are computed from that same input. -/
theorem isOraclePPTOn_hashThenPRFWordReductionOn {α : Type} {enc : α ↪ List Bool}
    {keyLen outLen : α → ℕ} {valid : α → List Bool → Bool}
    {H : α → List Bool → List Bool → List Bool}
    (hkeyLen : ComputableInPolyTime keyLen enc encUnary)
    (houtLen : ComputableInPolyTime outLen enc encUnary)
    (hvalid : ComputableInPolyTime (fun x => valid x.1 x.2) (encProd enc encBits) encBool)
    (hH : ComputableInPolyTime (fun x => H x.1 x.2.1 x.2.2)
      (encKeyedWordInput enc) encBits)
    {A : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn enc encBool A) :
    IsOraclePPTOn enc encBool (fun input =>
      hashThenPRFWordReductionAt (keyLen input) (outLen input) (valid input) (H input)
        (A input)) :=
  (isOraclePPTOn_hashReduction hkeyLen houtLen hvalid hH hA).congr fun input _ oracle state =>
    runWith_hashReduction_eq_word (keyLen input) (outLen input) (valid input) (H input)
      (A input) oracle state

/-- Strict oracle-PPT certification for the version scheduled by security level. -/
theorem isOraclePPT_hashThenPRFWordReduction {keyLen outLen : ℕ → ℕ}
    {valid : ℕ → List Bool → Bool} {H : ℕ → List Bool → List Bool → List Bool}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hH : ComputableInPolyTime (fun p => H p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (hashThenPRFWordReduction keyLen outLen valid H A) := by
  have hlevel := ComputableInPolyTime.fst encUnary encBits
  have hc := isOraclePPTOn_hashThenPRFWordReductionOn (hkeyLen.comp hlevel) (houtLen.comp hlevel)
    (valid := fun x => valid x.1) (H := fun x => H x.1)
    (by realize_ppt) (by realize_ppt) hA.on
  exact hc.isOraclePPT

/-- The word real game for (7.18) in [BonehShoup2023], v0.6, §7.3, printed pp. 262–264.
Sample independent uniform hash and PRF keys, giving empty replies to invalid requests. -/
@[expose] noncomputable def hashThenPRFWordRealGame (keyLen : ℕ → ℕ)
    (valid : ℕ → List Bool → Bool) (H : ℕ → List Bool → List Bool → List Bool)
    (F : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ) : ProbComp Bool := do
  let hashKey ← BitString.sampleList (keyLen n)
  let prfKey ← BitString.sampleList n
  (A n []).run fun req => pure (if valid n req.2 then
    hashThenPRF (H n) F (hashKey, prfKey) req.2 else [])

/-- Polynomial-time evaluation of the composition. The unary parameter is framed before the
framed pair of word keys and the message. -/
theorem computableInPolyTime_hashThenPRFWord
    {H : ℕ → List Bool → List Bool → List Bool} {F : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p => H p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (hF : ComputableInPolyTime (fun p => F p.1 p.2) (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun (n, keys, msg) => hashThenPRF (H n) F keys msg)
      (encProd encUnary (encProd (encProd encBits encBits) encBits)) encBits := by
  realize_ppt [hashThenPRF]

/-- Running the reduction samples one key, forwards guarded hash queries and
returns the specified prefix of each challenger reply. -/
theorem run_hashThenPRFWordReductionAt (keyLen outLen : ℕ)
    (valid : List Bool → Bool) (H : List Bool → List Bool → List Bool)
    (A : FunctionOracleComp Unit Bool)
    (oracle : Unit × List Bool → ProbComp (List Bool)) :
    (hashThenPRFWordReductionAt keyLen outLen valid H A).run oracle = (do
      let hashKey ← BitString.sampleList keyLen
      A.run fun request =>
        if valid request.2 then
          List.take outLen <$> oracle ((), H hashKey request.2)
        else pure []) := by
  simp only [hashThenPRFWordReductionAt, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_simulate]
  congr 1 with hashKey
  apply congrArg (A.run)
  funext request
  unfold precomposeFunctionOracleQuery
  split_ifs
  · simp only [ProbOracleComp.run_map, ProbOracleComp.run_query]
  · exact ProbOracleComp.run_pure _ _

/-- The execution law specialized to parameters scheduled by security level. -/
theorem run_hashThenPRFWordReduction_capped (keyLen outLen : ℕ → ℕ)
    (valid : ℕ → List Bool → Bool) (H : ℕ → List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) (n : ℕ) (aux : List Bool)
    (oracle : Unit × List Bool → ProbComp (List Bool)) :
    (hashThenPRFWordReduction keyLen outLen valid H A n aux).run oracle = (do
      let hashKey ← BitString.sampleList (keyLen n)
      (A n aux).run fun request =>
        if valid n request.2 then List.take (outLen n) <$> oracle ((), H n hashKey request.2)
        else pure []) :=
  run_hashThenPRFWordReductionAt (keyLen n) (outLen n) (valid n) (H n) (A n aux) oracle

/-- The word reduction observes only the capped prefix of each real PRF reply.
Capping the keyed evaluator before running the reduction preserves the experiment. -/
theorem prfRealGame_hashThenPRFWordReduction_take_reply (keyLen inLen outLen : ℕ → ℕ)
    (valid : ℕ → List Bool → Bool) (H : ℕ → List Bool → List Bool → List Bool)
    (F : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ) :
    prfRealGame inLen (fun key query => (F key query).take (outLen n))
      (hashThenPRFWordReduction keyLen outLen valid H A) n =
    prfRealGame inLen F (hashThenPRFWordReduction keyLen outLen valid H A) n := by
  simp only [prfRealGame, run_hashThenPRFWordReduction_capped]
  congr 1 with prfKey
  congr 1 with hashKey
  apply congrArg ((A n []).run)
  funext request
  by_cases hv : valid n request.2 = true
  · simp only [hv, ite_true, map_pure, prfOracle]
    split_ifs <;> simp [List.take_take]
  · simp [hv]

/-- Real-game step of [BonehShoup2023], v0.6, §7.3, printed p. 264. The reduction run against
the real PRF implements `hashThenPRF` under independent uniform keys. At the tested level,
valid messages hash to the required input width, and the PRF replies on those hashes fit the
cap. Invalid messages receive the empty word in both experiments. -/
theorem eval_prfRealGame_hashThenPRFWordReduction {keyLen inLen outLen : ℕ → ℕ}
    (valid : ℕ → List Bool → Bool) (H : ℕ → List Bool → List Bool → List Bool)
    (F : List Bool → List Bool → List Bool)
    (n : ℕ) (hH : ∀ key msg, key.length = keyLen n → valid n msg = true →
      (H n key msg).length = inLen n)
    (hF : ∀ key hashKey msg, key.length = n → hashKey.length = keyLen n →
      valid n msg = true → (F key (H n hashKey msg)).length ≤ outLen n)
    (A : OracleDistinguisher) :
    ProbComp.eval (prfRealGame inLen F (hashThenPRFWordReduction keyLen outLen valid H A) n) =
      ProbComp.eval (hashThenPRFWordRealGame keyLen valid H F A n) := by
  simp only [prfRealGame, hashThenPRFWordRealGame, run_hashThenPRFWordReduction_capped,
    ProbComp.eval_bind, BitString.eval_sampleList]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun hashKey hh =>
    Probability.PMF.bind_congr_on_support _ _ _ fun prfKey hf => ?_
  have hprfKey := BitString.length_of_mem_support_uniformList hf
  refine congrArg (fun oracle => ProbComp.eval ((A n []).run oracle)) (funext fun req => ?_)
  by_cases hv : valid n req.2 = true
  · have hhashKey := BitString.length_of_mem_support_uniformList hh
    have hlen := hH hashKey req.2 hhashKey hv
    have hcap := hF prfKey hashKey req.2 hprfKey hhashKey hv
    simp only [hv, ite_true, prfOracle, hlen, map_pure, List.take_of_length_le hcap, hashThenPRF]
  · simp [hv]

/-- Game 2 run for [BonehShoup2023], v0.6, §7.3, printed p. 264. Return the adversary's decision
and the final cache of a lazy random function on valid words. Malformed words receive `[]`. -/
@[expose] noncomputable def hashThenPRFWordIdealRun (outLen : ℕ → ℕ)
    (valid : ℕ → List Bool → Bool) (A : OracleDistinguisher) :
    ℕ × List Bool → ProbComp (Bool × List (List Bool × List Bool)) := fun (n, aux) =>
  ((A n aux).runState fun request =>
    cachedRandomFunctionOracle (valid n) (outLen n) request.2).run []

/-- The query-collecting step of Game 2 in [BonehShoup2023], v0.6, §7.3, printed p. 264.
Return the cache keys from the run against a fresh random function on the valid words. -/
@[expose] noncomputable def hashThenPRFWordIdealQueries (outLen : ℕ → ℕ)
    (valid : ℕ → List Bool → Bool) (A : OracleDistinguisher) :
    ℕ × List Bool → ProbComp (List (List Bool)) := fun p =>
  (fun result => result.2.map Prod.fst) <$> hashThenPRFWordIdealRun outLen valid A p

/-- Projecting the decision bit from `hashThenPRFWordIdealRun` matches `prfIdealGameOn`. -/
theorem eval_hashThenPRFWordIdealRun_map_fst_eq_prfIdealGameOn
    (outLen : ℕ → ℕ) (valid : ℕ → List Bool → Bool) (A : OracleDistinguisher) (n : ℕ) :
    (ProbComp.eval (hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst =
      ProbComp.eval (prfIdealGameOn valid outLen A n) := by
  rw [hashThenPRFWordIdealRun, prfIdealGameOn, ProbComp.eval_map,
    ProbOracleComp.eval_runState, ProbOracleComp.eval_run_interpret_eq_runWith]

/-- The query collector is uniform strict PPT when the domain test and unary width schedule are
polynomial-time and the adversary is uniform strict oracle PPT. -/
theorem isPPTOn_hashThenPRFWordIdealQueries {outLen : ℕ → ℕ} {valid : ℕ → List Bool → Bool}
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsPPTOn (encProd encUnary encBits) (encList encBits)
      (hashThenPRFWordIdealQueries outLen valid A) := by
  have _ := isPPTOn_runState_cachedSamplerOracle (prepare := id)
    (valid := fun (p : ℕ × List Bool) q => valid p.1 q)
    (sampleReply := fun p => BitString.sampleList (outLen p.1))
    hA.on (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [hashThenPRFWordIdealQueries, hashThenPRFWordIdealRun, cachedRandomFunctionOracle]

/-- A supported output contains no repeated or invalid words. -/
theorem nodup_valid_of_mem_support_hashThenPRFWordIdealQueries {outLen : ℕ → ℕ}
    {valid : ℕ → List Bool → Bool} {A : OracleDistinguisher} {n : ℕ} {aux : List Bool}
    {ms : List (List Bool)}
    (hms : ms ∈ (ProbComp.eval (hashThenPRFWordIdealQueries outLen valid A (n, aux))).support) :
    ms.Nodup ∧ ∀ msg ∈ ms, valid n msg = true := by
  rw [hashThenPRFWordIdealQueries, ProbComp.eval_map, PMF.mem_support_map_iff] at hms
  obtain ⟨⟨result, cache⟩, hrun, rfl⟩ := hms
  rw [hashThenPRFWordIdealRun, ProbOracleComp.eval_runState] at hrun
  refine ProbOracleComp.runWith_invariant _
    (fun s => (s.map Prod.fst).Nodup ∧ ∀ msg ∈ s.map Prod.fst, valid n msg = true) ?_
    (A n aux) [] (by simp) result cache hrun
  intro request s hs reply next hnext
  rcases cachedSamplerOracle_cache_of_mem_support hnext with hsame | ⟨hv, hfresh, hcons⟩
  · exact (id hsame : next = s) ▸ hs
  · rw [(id hcons : next = (request.2, reply) :: s)]
    refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hs.1⟩, List.forall_mem_cons.mpr ⟨hv, hs.2⟩⟩
    obtain ⟨entry, he, heq⟩ := List.mem_map.mp hmem
    exact (bne_iff_ne.mp (List.lookup_eq_none_iff.mp hfresh entry he)) heq.symm

/-- A supported list contains at most as many entries as the adversary can query. -/
theorem length_le_of_mem_support_hashThenPRFWordIdealQueries {outLen : ℕ → ℕ}
    {valid : ℕ → List Bool → Bool} {A : OracleDistinguisher} {n Q : ℕ} {aux : List Bool}
    (hQ : (A n aux).IsQueryBounded Q) {ms : List (List Bool)}
    (hms : ms ∈ (ProbComp.eval (hashThenPRFWordIdealQueries outLen valid A (n, aux))).support) :
    ms.length ≤ Q := by
  rw [hashThenPRFWordIdealQueries, ProbComp.eval_map, PMF.mem_support_map_iff] at hms
  obtain ⟨⟨result, cache⟩, hrun, rfl⟩ := hms
  simpa only [List.length_map] using length_le_of_mem_runState_cachedSamplerOracle hQ hrun

/-! ### The ideal-game comparison -/

private def validWordProgram (valid : List Bool → Bool) (program : FunctionOracleComp Unit Bool) :
    ProbOracleComp (fun _ : List Bool => List Bool) Bool :=
  ProbOracleComp.simulate (fun req => if valid req.2 then ProbOracleComp.query req.2 else pure [])
    program

private theorem eval_hashThenPRFWordIdealRun (outLen : ℕ → ℕ)
    (valid : ℕ → List Bool → Bool) (A : OracleDistinguisher) (n : ℕ) (aux : List Bool) :
    ProbComp.eval (hashThenPRFWordIdealRun outLen valid A (n, aux)) =
      ProbOracleComp.runWith (memoize fun _ : List Bool => BitString.uniformList (outLen n))
        (validWordProgram (valid n) (A n aux)) [] := by
  rw [hashThenPRFWordIdealRun, ProbOracleComp.eval_runState, validWordProgram,
    ProbOracleComp.runWith_simulate]
  refine congrArg (fun oracle => ProbOracleComp.runWith oracle (A n aux) [])
    (funext fun req => funext fun cache => ?_)
  by_cases h : valid n req.2 = true <;>
    simp [cachedRandomFunctionOracle, cachedSamplerOracle, h, ProbOracleComp.runWith_query,
      ProbComp.eval_memoize, BitString.eval_sampleList, ProbOracleComp.runWith_pure]

private theorem map_fst_runWith_answer_uniformList_eq_eager (inLen outLen : ℕ)
    (program : ProbOracleComp (fun _ : BitString inLen => List Bool) Bool) :
    (ProbOracleComp.runWith (RandomOracle.answer fun _ => BitString.uniformList outLen)
      program (fun _ => none)).map Prod.fst =
      (PMF.uniformOfFintype (BitString inLen → BitString outLen)).bind fun table =>
        ProbComp.eval (program.run fun q => pure (List.ofFn (table q))) := by
  let dist := fun _ : BitString inLen => BitString.uniformList outLen
  have htable := RandomOracle.interpret_prob_eq_memoize_map
    (Function.Embedding.refl (BitString inLen)) List.ofFn
    (fun _ => PMF.uniformOfFintype (BitString outLen)) dist (fun _ => rfl) program
  have hlazy := congrArg (PMF.map Prod.fst)
    (RandomOracle.run_interpret_memoize_prob dist program [])
  simp only [PMF.map_comp, Function.comp_def, RandomOracle.ofList_nil] at hlazy
  rw [← hlazy]
  simpa only [PMF.pi_uniformOfFintype, PMF.monad_bind_eq_bind, Function.Embedding.refl_apply,
    ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.eval_run, ProbComp.eval_pure]
    using htable.symm

/-- Interpret the word hash's fixed-width keys and digests for the computational UHF games.
The public setup supplies the key and digest widths. -/
@[expose] def hashThenPRFWordHash (keyLen inLen : ℕ → ℕ)
    (H : ℕ → List Bool → List Bool → List Bool) (n d : ℕ)
    (key : BitString (keyLen d)) (msg : List Bool) : BitString (inLen d) :=
  BitString.ofList (inLen d) (H n (List.ofFn key) msg)

/-- Encoding exact-width word digests as bit strings preserves the batch collision game.
Only digests of valid messages need the specified width. -/
theorem multiQueryGame_hashThenPRFWordHash_eq {keyLen inLen : ℕ → ℕ}
    {valid : ℕ → List Bool → Bool} {H : ℕ → List Bool → List Bool → List Bool}
    (guess : ℕ × ℕ → ProbComp (List (List Bool))) (n : ℕ)
    (hwidth : ∀ key msg, key.length = keyLen n → valid n msg = true →
      (H n key msg).length = inLen n) :
    UHF.multiQueryGame pure (fun k _ => valid k) (hashThenPRFWordHash keyLen inLen H) guess n =
    UHF.multiQueryGame pure (fun _ d => valid d)
      (fun k d (key : BitString (keyLen d)) msg => H k (List.ofFn key) msg) guess n := by
  refine UHF.multiQueryGame_congr ?_ ?_
  · intro d hd
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hd
    subst d
    rfl
  · intro d hd key m m' hm hm'
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hd
    subst d
    constructor
    · intro h
      have hleft := hwidth (List.ofFn key) m List.length_ofFn hm
      have hright := hwidth (List.ofFn key) m' List.length_ofFn hm'
      exact BitString.ofList_injOn _ hleft hright h
    · exact congrArg (BitString.ofList (inLen n))

/-- Exact-width encoding preserves computational single-pair UHF security. -/
theorem isComputationalUHF_hashThenPRFWordHash_iff {keyLen inLen : ℕ → ℕ}
    {valid : ℕ → List Bool → Bool} {H : ℕ → List Bool → List Bool → List Bool}
    (hwidth : ∀ n key msg, key.length = keyLen n → valid n msg = true →
      (H n key msg).length = inLen n) :
    UHF.IsComputationalUHF encUnary encBits pure (fun k _ => valid k)
        (hashThenPRFWordHash keyLen inLen H) ↔
      UHF.IsComputationalUHF encUnary encBits pure (fun _ d => valid d)
        (fun k d (key : BitString (keyLen d)) msg => H k (List.ofFn key) msg) := by
  have hGame (guess : ℕ × ℕ → ProbComp (UHF.CollisionGuess (List Bool))) (n : ℕ) :
      UHF.collisionGame pure (fun k _ => valid k) (hashThenPRFWordHash keyLen inLen H) guess n =
      UHF.collisionGame pure (fun _ d => valid d)
        (fun k d (key : BitString (keyLen d)) msg => H k (List.ofFn key) msg) guess n := by
    rw [← UHF.multiQueryGame_collisionPairToBatch, ← UHF.multiQueryGame_collisionPairToBatch]
    exact multiQueryGame_hashThenPRFWordHash_eq _ n (hwidth n)
  simp only [UHF.IsComputationalUHF, funext₂ hGame]

/-- For any hash width schedule matching `inLen n` on valid queries and any fixed oracle table
`T : BitString (inLen n) → BitString (outLen n)`, running `hashThenPRFWordReduction` against
`randomFunctionOracle (inLen n) T` has the exact law of the finite reduction `PRF.hashReduction` for
`hashThenPRFWordHash keyLen inLen H n n` on the adapted distinguisher forwarding valid requests and
returning `[]` on malformed ones. Both PRF games run `hashThenPRFWordReduction` against such a
table: `prfIdealGame` draws `T` uniformly, while `prfRealGame` uses the `BitString.ofList`-encoded
keyed family via `randomFunctionOracle_keyed` when the family has output width `outLen n`. -/
theorem interpret_hashThenPRFWordReduction_eq_hashReduction {keyLen inLen outLen : ℕ → ℕ}
    {valid : ℕ → List Bool → Bool} {H : ℕ → List Bool → List Bool → List Bool} (n : ℕ)
    (hH : ∀ key msg, key.length = keyLen n → valid n msg = true →
      (H n key msg).length = inLen n)
    (T : BitString (inLen n) → BitString (outLen n)) (A : OracleDistinguisher) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle
          (fun req : Unit × List Bool => PMF.pure (randomFunctionOracle (inLen n) T req.2)))
        (hashThenPRFWordReduction keyLen outLen valid H A n []) =
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun y => PMF.pure (T y))
        (hashReduction (hashThenPRFWordHash keyLen inLen H n n)
          (ProbOracleComp.simulate (fun req : Unit × List Bool =>
            if valid n req.2 then List.ofFn <$> ProbOracleComp.query req.2 else pure [])
            (A n []))) := by
  rw [ProbOracleComp.interpret_pure_eq_eval_run, ProbOracleComp.interpret_pure_eq_eval_run]
  simp only [run_hashThenPRFWordReduction_capped, ProbComp.eval_bind, BitString.eval_sampleList,
    BitString.uniformList, PMF.bind_map, Function.comp_def, eval_run_hashReduction,
    ProbOracleComp.run_simulate]
  refine congrArg ((PMF.uniformOfFintype (BitString (keyLen n))).bind ·) (funext fun key => ?_)
  refine congrArg (fun oracle => ProbComp.eval ((A n []).run oracle)) (funext fun req => ?_)
  by_cases hv : valid n req.2 = true
  · have hlen := hH (List.ofFn key) req.2 List.length_ofFn hv
    simp only [hv, ite_true, ProbOracleComp.run_map, ProbOracleComp.run_query,
      randomFunctionOracle, hlen, map_pure, List.take_of_length_le List.length_ofFn.le,
      hashThenPRFWordHash]
  · simp only [hv, Bool.false_eq_true, ite_false, ProbOracleComp.run_pure]

/-- Hashing valid word queries before looking up uniform replies incurs at most the
probability of a digest collision among the ideal run's distinct valid queries. The
finite hash key is independent of the adversary and may have any representation. -/
theorem advantage_hashThenRandomFunctionWord_le_multiQuery {K : ℕ → Type}
    [∀ k, Fintype (K k)] [∀ k, Nonempty (K k)] {inLen outLen : ℕ → ℕ}
    (valid : ℕ → List Bool → Bool) (H : ℕ → (k : ℕ) → K k → List Bool → BitString (inLen k))
    (A : OracleDistinguisher) (n : ℕ) :
    (Game.advantage
      ((PMF.uniformOfFintype (K n)).bind fun key =>
        (PMF.uniformOfFintype (BitString (inLen n) → BitString (outLen n))).bind fun table =>
          ProbComp.eval ((A n []).run fun req => pure (if valid n req.2 then
            List.ofFn (table (H n n key req.2)) else [])))
      ((ProbComp.eval (hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst) : ℝ≥0∞) ≤
      UHF.multiQueryGame (fun k => pure k) (fun k _ => valid k) H
        (fun p => hashThenPRFWordIdealQueries outLen valid A (p.1, [])) n true := by
  let seed := PMF.uniformOfFintype (K n)
  let law := ProbComp.eval (hashThenPRFWordIdealRun outLen valid A (n, []))
  let digest := H n n
  have hprob : UHF.multiQueryGame (fun k => pure k) (fun k _ => valid k)
        H
        (fun p => hashThenPRFWordIdealQueries outLen valid A (p.1, [])) n true =
      ∑' key, seed key * law.toOuterMeasure
        {x | RandomOracle.HasImageCollision (digest key) x.2} := by
    simp only [UHF.multiQueryGame, ProbComp.eval_pure, Game.withSetup_pure, ProbComp.eval_bind,
      ProbComp.eval_uniform, hashThenPRFWordIdealQueries, ProbComp.eval_map, PMF.bind_map,
      Function.comp_def]
    rw [PMF.bind_comm, PMF.bind_apply]
    refine tsum_congr fun key => congrArg (seed key * ·) ?_
    rw [Probability.PMF.bind_pure_decide_apply_true]
    refine law.toOuterMeasure_apply_eq_of_inter_support_eq (Set.ext fun x => ?_)
    change (_ ∧ x ∈ law.support) ↔ (RandomOracle.HasImageCollision (digest key) x.2 ∧ _)
    rw [RandomOracle.hasImageCollision_iff]
    refine and_congr_left fun hx => ?_
    have hkeys : x.2.map Prod.fst ∈
        (ProbComp.eval (hashThenPRFWordIdealQueries outLen valid A (n, []))).support := by
      rw [hashThenPRFWordIdealQueries, ProbComp.eval_map, PMF.mem_support_map_iff]
      exact ⟨x, hx, rfl⟩
    have hv := (nodup_valid_of_mem_support_hashThenPRFWordIdealQueries hkeys).2
    exact ⟨fun ⟨m, hm, m', hm', hne, _, _, heq⟩ => ⟨m, hm, m', hm', hne, heq⟩,
      fun ⟨m, hm, m', hm', hne, heq⟩ => ⟨m, hm, m', hm', hne, hv m hm, hv m' hm', heq⟩⟩
  rw [Game.advantage_comm, ← Game.closeTo_iff_coe_advantage_le, hprob]
  change CloseTo (law.map Prod.fst) _ _
  nth_rw 1 [← PMF.bind_const seed (law.map Prod.fst)]
  refine CloseTo.bind_right_tsum seed fun key _ => ?_
  have h := RandomOracle.closeTo_runWith_memoize_simulate_query (digest key)
    (BitString.uniformList (outLen n)) (validWordProgram (valid n) (A n []))
  rw [map_fst_runWith_answer_uniformList_eq_eager] at h
  have hrun (table : BitString (inLen n) → BitString (outLen n)) :
      ((validWordProgram (valid n) (A n [])).run
        fun q => pure (List.ofFn (table (H n n key q)))) =
      (A n []).run (fun req => pure (if valid n req.2 then
        List.ofFn (table (H n n key req.2)) else [])) := by
    rw [validWordProgram, ProbOracleComp.run_simulate]
    congr 1 with req
    by_cases hv : valid n req.2 = true <;> simp [hv]
  simpa only [law, eval_hashThenPRFWordIdealRun, digest, ProbOracleComp.run_simulate,
    ProbOracleComp.run_query, hrun] using h

/-- The word-model ideal-game step (7.22) of [BonehShoup2023], v0.6, §7.3, printed p. 263.
The advantage between a random function called on hashed valid words and a random function
called on the valid words themselves is bounded by the certified collector's success in
Attack Game 7.2. Digests have the PRF's input width. Both games reject invalid words and
answer repetitions consistently. -/
theorem advantage_prfIdealGame_hashThenPRFWordReduction_le {keyLen inLen outLen : ℕ → ℕ}
    (valid : ℕ → List Bool → Bool) (H : ℕ → List Bool → List Bool → List Bool)
    (n : ℕ) (hH : ∀ key msg, key.length = keyLen n → valid n msg = true →
      (H n key msg).length = inLen n)
    (A : OracleDistinguisher) :
    (Game.advantage
      (ProbComp.eval
        (prfIdealGame inLen outLen (hashThenPRFWordReduction keyLen outLen valid H A) n))
      ((ProbComp.eval (hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst) : ℝ≥0∞) ≤
      UHF.multiQueryGame (fun k => pure k) (fun k _ => valid k) (hashThenPRFWordHash keyLen inLen H)
        (fun p => hashThenPRFWordIdealQueries outLen valid A (p.1, [])) n true := by
  refine le_trans (le_of_eq ?_)
    (advantage_hashThenRandomFunctionWord_le_multiQuery valid
      (hashThenPRFWordHash keyLen inLen H) A n)
  apply congrArg (fun law =>
    (Game.advantage law
      ((ProbComp.eval (hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst) : ℝ≥0∞))
  simp only [prfIdealGame, run_hashThenPRFWordReduction_capped, ProbComp.eval_bind,
    ProbComp.eval_uniform, BitString.eval_sampleList, BitString.uniformList, PMF.bind_map,
    Function.comp_def]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun key => ?_)
  refine congrArg (PMF.bind _) (funext fun table => ?_)
  refine congrArg (fun oracle => ProbComp.eval ((A n []).run oracle)) (funext fun req => ?_)
  by_cases hv : valid n req.2 = true
  · have hwidth := hH (List.ofFn key) req.2 List.length_ofFn hv
    have hlookup := take_randomFunctionOracle_ofFn table
      (BitString.ofList (inLen n) (H n (List.ofFn key) req.2))
    simpa [hv, hashThenPRFWordHash, BitString.ofFn_ofList hwidth] using
      congrArg (pure : List Bool → ProbComp (List Bool)) hlookup
  · simp [hv]

/-! ### Concrete and asymptotic security -/

/-- Equation (7.20) of [BonehShoup2023], v0.6, §7.3, printed p. 263, in the product-key word
model with a reply-length cap. The advantage of the hash-then-PRF test is bounded by the PRF
wrapper's advantage plus the certified collector's multi-query collision success. The real game
preserves any shorter reply at level `n`, and the ideal game replies with exactly `outLen n` bits
on valid queries. The PRF wrapper's advantage includes any distinction based on reply length.
If every valid real reply at this level has length `outLen n`, the reply convention specializes
to the source's fixed codomain. -/
theorem advantage_hashThenPRFWord_le_add_multiQuery {keyLen inLen outLen : ℕ → ℕ}
    (valid : ℕ → List Bool → Bool) (H : ℕ → List Bool → List Bool → List Bool)
    (F : List Bool → List Bool → List Bool)
    (n : ℕ) (hH : ∀ key msg, key.length = keyLen n → valid n msg = true →
      (H n key msg).length = inLen n)
    (hF : ∀ key hashKey msg, key.length = n → hashKey.length = keyLen n →
      valid n msg = true → (F key (H n hashKey msg)).length ≤ outLen n)
    (A : OracleDistinguisher) :
    let B := hashThenPRFWordReduction keyLen outLen valid H A
    Game.advantage (ProbComp.eval (hashThenPRFWordRealGame keyLen valid H F A n))
        ((ProbComp.eval (hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst) ≤
      Game.advantage (ProbComp.eval (prfRealGame inLen F B n))
        (ProbComp.eval (prfIdealGame inLen outLen B n)) +
        Game.succProbability (UHF.multiQueryGame (fun k => pure k) (fun k _ => valid k)
          (hashThenPRFWordHash keyLen inLen H)
          (fun p => hashThenPRFWordIdealQueries outLen valid A (p.1, [])) n) := by
  intro B
  have hcollision := advantage_prfIdealGame_hashThenPRFWordReduction_le
    (outLen := outLen) valid H n hH A
  rw [← Game.coe_succProbability_ennreal] at hcollision
  rw [← eval_prfRealGame_hashThenPRFWordReduction valid H F n hH hF A]
  exact (Game.advantage_triangle _ (ProbComp.eval (prfIdealGame inLen outLen B n)) _).trans
    (add_le_add le_rfl (ENNReal.coe_le_coe.mp hcollision))

/-- Equation (7.19) of [BonehShoup2023], v0.6, §7.3, printed p. 262, in the product-key word
model with a reply-length cap. Lemma 7.1 proves the pair reduction by choosing a uniform pair of
distinct indices. The word implementation uses bounded fair-bit sampling for that reduction.
At level `n` the real game can return replies shorter than `outLen n`, while the ideal
game replies with exactly `outLen n` bits on valid queries. The PRF wrapper's advantage includes
any distinction based on reply length. Taking every valid real reply at this level to have
length `outLen n` recovers the source's fixed reply codomain. -/
theorem advantage_hashThenPRFWord_le_add_collision {keyLen inLen outLen : ℕ → ℕ}
    (valid : ℕ → List Bool → Bool) (H : ℕ → List Bool → List Bool → List Bool)
    (F : List Bool → List Bool → List Bool)
    (n : ℕ) (hH : ∀ key msg, key.length = keyLen n → valid n msg = true →
      (H n key msg).length = inLen n)
    (hF : ∀ key hashKey msg, key.length = n → hashKey.length = keyLen n →
      valid n msg = true → (F key (H n hashKey msg)).length ≤ outLen n)
    (A : OracleDistinguisher) (Q : ℕ) (hQ : (A n []).IsQueryBounded Q) :
    let B := hashThenPRFWordReduction keyLen outLen valid H A
    Game.advantage (ProbComp.eval (hashThenPRFWordRealGame keyLen valid H F A n))
        ((ProbComp.eval (hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst) ≤
      Game.advantage (ProbComp.eval (prfRealGame inLen F B n))
        (ProbComp.eval (prfIdealGame inLen outLen B n)) +
        ((Q : ℝ≥0) ^ 2 / 2) * Game.succProbability
          (UHF.collisionGame (fun k => pure k) (fun k _ => valid k)
            (hashThenPRFWordHash keyLen inLen H) (fun p => UHF.collisionPairReduction []
              (hashThenPRFWordIdealQueries outLen valid A (p.1, []))) n) := by
  intro B
  refine (advantage_hashThenPRFWord_le_add_multiQuery valid H F n hH hF A).trans ?_
  refine add_le_add le_rfl (UHF.succProbability_multiQueryGame_le_collisionPairReduction
    (fun k => pure k) (fun k _ => valid k) (hashThenPRFWordHash keyLen inLen H) []
    (fun p => hashThenPRFWordIdealQueries outLen valid A (p.1, [])) n
    fun _ _ _ hms => length_le_of_mem_support_hashThenPRFWordIdealQueries hQ hms)

/-- Theorem 7.7 of [BonehShoup2023], v0.6, §7.3, printed pp. 262–265, for product keys and
uniform strict oracle-PPT tests. The components provide efficient hash evaluation, domain
recognition, unary key and digest width schedules, computational UHF security, and PRF
security. The real game uses the composed evaluator with fresh independent keys. Its ideal
game uses one lazy random function on the same valid words. Invalid queries receive `[]`
in both games and repeated queries are allowed. The composition's evaluator is certified by
`computableInPolyTime_hashThenPRFWord`. -/
theorem hashThenPRFWord_indistinguishable {keyLen inLen outLen : ℕ → ℕ}
    {valid : ℕ → List Bool → Bool} {H : ℕ → List Bool → List Bool → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hH : ComputableInPolyTime (fun p => H p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits)
    (hwidth : ∀ n key msg, key.length = keyLen n → valid n msg = true →
      (H n key msg).length = inLen n)
    (hUHF : UHF.IsComputationalUHF encUnary encBits (fun k => pure k) (fun k _ => valid k)
      (hashThenPRFWordHash keyLen inLen H))
    (hPRF : PseudorandomFunctionOver inLen outLen F) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (hashThenPRFWordRealGame keyLen valid H F A n))
      (fun A n => (ProbComp.eval (hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst)
      (IsOraclePPT encBool) := by
  intro A hA
  have houtLen := hPRF.outLen_polyTime hinLen
  have hB := isOraclePPT_hashThenPRFWordReduction hkeyLen houtLen hvalid hH hA
  have hC : IsPPTOn (encProd encUnary encUnary) (encList encBits)
      (fun p => hashThenPRFWordIdealQueries outLen valid A (p.1, [])) :=
    (isPPTOn_hashThenPRFWordIdealQueries houtLen hvalid hA).preprocess
      ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.const []))
  have hcollision :=
    (hUHF.isMultiQueryUHF ComputableInPolyTime.id'.isPPTOn).negligible_succProbability _ hC
  exact negligible_of_le ((hPRF.secure _ hB).add hcollision) fun n =>
    advantage_hashThenPRFWord_le_add_multiQuery valid H F n (hwidth n)
      (fun key hashKey msg hk hh hv =>
        hk ▸ (hPRF.length_eq key _ (hk.symm ▸ hwidth n hashKey msg hh hv)).le) A

end Cslib.Crypto.PRF
