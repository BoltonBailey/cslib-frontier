/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.CachedSampler
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.MAC
public import CslibFrontier.Crypto.Game
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.RandomOracle.Through
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Shared Word-Level Hash-then-PRF and PRF-to-MAC Game-Hopping Lemmas

Generic probabilistic security games and strict-PPT reductions shared by the BLAKE3
(`Blake3Security`) and `SequenceMAC` (`SequenceHashSecurity`) security proofs. This module
complements `CslibFrontier.Crypto.Computational.PseudorandomFunction.HashThenPRF` (which formalizes
keyed CUHF-then-PRF, [BonehShoup2023] Theorem 7.7, over fixed-width bit-string keys and outputs) by
handling an unkeyed deterministic word preprocessor `hashWord` with explicit underlying collision
extraction into `collisionGameFor` and an arbitrary finite digest carrier `[Fintype Out]`:

1. **Deterministic CRHF-then-PRF (`prfAdvantage_wordHashThenPRF_le`):** composes a deterministic
   word preprocessor `hashWord` with a keyed outer function `outerEval` into `[Fintype Out]`
   (allowing arbitrary-length structured queries without `[Fintype Msg]`), proving a two-hop bound
   (`outerPRFAdvantage + collisionGameFor` success probability) with strict-PPT certificates for
   both reductions.
2. **PRF-to-MAC (`succProbability_wordMacEufCmaGame_le`):** bounds adaptive `EUF-CMA` forgery
   probability against `wordMacEufCmaGame` by `wordPRFAdvantage` plus `1 / Fintype.card Out`,
   reusing `macToPrfOnDistinguisher` and `eval_run_macToPrfOnDistinguisher` from `MAC`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 6.3 (Theorem 6.2, PRF-to-MAC), Section 7.3 (hash-then-PRF paradigm; Theorem 7.7 treats
  the keyed-CUHF case), and Section 8.1 (Definition 8.2, collision resistance).
-/

public section

namespace Cslib.Crypto.Protocols.Hash

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Encoding of a pair of bit-string messages for `collisionGameFor`. -/
abbrev encWordPair : List Bool × List Bool ↪ List Bool := encProd encBits encBits

/-- Encoding of `(n, param)` with unary `n`. -/
abbrev encParamWith {Param : Type} (encParam : Param ↪ List Bool) : ℕ × Param ↪ List Bool :=
  encProd encUnary encParam

/-- Generic word-level real PRF experiment for `evalKey : Key → List Bool → Option Out`. -/
@[expose] noncomputable def wordPRFRealGame {Key Out : Type} [Fintype Key] [Nonempty Key]
    (evalKey : Key → List Bool → Option Out) (encOut : Out ↪ List Bool)
    (A : FunctionOracleComp Unit Bool) : ProbComp Bool := do
  let key ← ProbComp.uniform Key
  A.run fun req => match evalKey key req.2 with | some d => pure (encOut d) | none => pure []

/-- Generic word-level ideal PRF experiment returning lazy uniform `Out` values on `valid`. -/
@[expose] noncomputable def wordPRFIdealGame {Out : Type} [Fintype Out] [Nonempty Out]
    (valid : List Bool → Bool) (encOut : Out ↪ List Bool)
    (A : FunctionOracleComp Unit Bool) : ProbComp Bool :=
  Prod.fst <$> (A.runState fun req =>
    cachedSamplerOracle valid (encOut <$> ProbComp.uniform Out) req.2).run []

/-- PRF distinguishing advantage between `wordPRFRealGame` and `wordPRFIdealGame`. -/
noncomputable abbrev wordPRFAdvantage {Key Out : Type} [Fintype Key] [Nonempty Key]
    [Fintype Out] [Nonempty Out] (evalKey : Key → List Bool → Option Out)
    (valid : List Bool → Bool) (encOut : Out ↪ List Bool)
    (A : FunctionOracleComp Unit Bool) : ℝ≥0 :=
  Game.advantage (ProbComp.eval (wordPRFRealGame evalKey encOut A))
    (ProbComp.eval (wordPRFIdealGame valid encOut A))

/-- Hop-1 hash-then-PRF reduction: forward valid queries through `hashWord` and cap replies at
`replyCap` bits. -/
@[expose] def wordHashToPRFAdversary (valid : List Bool → Bool) (hashWord : List Bool → List Bool)
    (replyCap : ℕ) (A : FunctionOracleComp Unit Bool) : FunctionOracleComp Unit Bool :=
  ProbOracleComp.simulate (fun req =>
    if valid req.2 then List.take replyCap <$> ProbOracleComp.query ((), hashWord req.2)
    else pure []) A

/-- Scan a list of words for the first distinct pair colliding under `f`. -/
private def findWordCollisionPair (f : List Bool → List Bool) (ws : List (List Bool)) :
    Option (List Bool × List Bool) :=
  (ws.flatMap fun a => ws.map fun b => (a, b)).find? fun p =>
    decide (p.1 ≠ p.2 ∧ f p.1 = f p.2)

/-- Extract a collision pair from an ideal-PRF query cache using `extract`. -/
private def extractCacheCollision (hashWord : List Bool → List Bool)
    (extract : List Bool → List Bool → List Bool × List Bool)
    (cache : List (List Bool × List Bool)) : List Bool × List Bool :=
  match findWordCollisionPair hashWord (cache.map Prod.fst) with
  | some q => extract q.1 q.2
  | none => ([], [])

/-- Hop-2 collision finder: run `A` in `wordPRFIdealGame` and apply `extract` to the first
distinct pair of queried words colliding under `hashWord`. -/
noncomputable def wordHashCollisionFinder {Out : Type} [Fintype Out] [Nonempty Out]
    (valid : List Bool → Bool) (hashWord : List Bool → List Bool)
    (extract : List Bool → List Bool → List Bool × List Bool) (encOut : Out ↪ List Bool)
    (A : FunctionOracleComp Unit Bool) : ProbComp (List Bool × List Bool) := do
  let res ← (A.runState fun req =>
    cachedSamplerOracle valid (encOut <$> ProbComp.uniform Out) req.2).run []
  return extractCacheCollision hashWord extract res.2

/-- Strict oracle-PPT certificate for `wordHashToPRFAdversary`. -/
theorem isOraclePPTOn_wordHashToPRFAdversary {α : Type} {encIn : α ↪ List Bool}
    {valid : α → List Bool → Bool} {hashWord : α → List Bool → List Bool} {replyCap : α → ℕ}
    (hValid : ComputableInPolyTime (fun p : α × List Bool => valid p.1 p.2)
      (encProd encIn encBits) encBool)
    (hHash : ComputableInPolyTime (fun p : α × List Bool => hashWord p.1 p.2)
      (encProd encIn encBits) encBits)
    (hCap : ComputableInPolyTime replyCap encIn encUnary)
    {A : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn encIn encBool A) :
    IsOraclePPTOn encIn encBool (fun a =>
      wordHashToPRFAdversary (valid a) (hashWord a) (replyCap a) (A a)) := by
  have hproj : ComputableInPolyTime (fun x : α × Unit × List Bool => (x.1, x.2.2))
      (encStatelessHandlerCall encIn (encFinEnum Unit)) (encProd encIn encBits) := by polytime
  refine hA.isOraclePPTOn_simulate (operationEncoding := encFinEnum Unit) (prepare := id) .id' ?_
  exact IsOraclePPTOn.ite (hValid.comp hproj)
    (IsOraclePPTOn.query_take () (hHash.comp hproj) (hCap.comp (.fst _ _))) (by realize_ppt)

/-- Strict-PPT certificate for `wordHashCollisionFinder`. -/
theorem isPPTOn_wordHashCollisionFinder {α Out : Type} [Fintype Out] [Nonempty Out]
    {encIn : α ↪ List Bool} {encOut : Out ↪ List Bool}
    {valid : α → List Bool → Bool} {hashWord : α → List Bool → List Bool}
    {extract : α → List Bool → List Bool → List Bool × List Bool}
    (hValid : ComputableInPolyTime (fun p : α × List Bool => valid p.1 p.2)
      (encProd encIn encBits) encBool)
    (hHash : ComputableInPolyTime (fun p : α × List Bool => hashWord p.1 p.2)
      (encProd encIn encBits) encBits)
    (hExtract : ComputableInPolyTime (fun p : α × List Bool × List Bool =>
      extract p.1 p.2.1 p.2.2) (encProd encIn encWordPair) encWordPair)
    (hSample : IsPPTOn encIn encBits (fun _ => encOut <$> ProbComp.uniform Out))
    {A : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn encIn encBool A) :
    IsPPTOn encIn encWordPair (fun a =>
      wordHashCollisionFinder (valid a) (hashWord a) (extract a) encOut (A a)) := by
  have _ := isPPTOn_runState_cachedSamplerOracle hA .id' hValid hSample
  have _ : ComputableInPolyTime
      (fun p : α × List (List Bool × List Bool) =>
        extractCacheCollision (hashWord p.1) (extract p.1) p.2)
      (encProd encIn (encMemoCache encBits encBits)) encWordPair := by
    let hw : α × List Bool → List Bool := fun p => hashWord p.1 p.2
    let ext : α × List Bool × List Bool → List Bool × List Bool := fun p => extract p.1 p.2.1 p.2.2
    have _ : ComputableInPolyTime hw (encProd encIn encBits) encBits := hHash
    have _ : ComputableInPolyTime ext (encProd encIn encWordPair) encWordPair := hExtract
    have hfind : ComputableInPolyTime
        (fun p : α × List (List Bool) => findWordCollisionPair (hashWord p.1) p.2)
        (encProd encIn (encList encBits)) (encSilentOption encWordPair) := by
      change ComputableInPolyTime (fun p : α × List (List Bool) =>
        (p.2.flatMap fun a => p.2.map fun b => (a, b)).find? fun q =>
          decide (q.1 ≠ q.2 ∧ hw (p.1, q.1) = hw (p.1, q.2))) _ _
      polytime
    change ComputableInPolyTime (fun p : α × List (List Bool × List Bool) =>
      match findWordCollisionPair (hashWord p.1) (p.2.map Prod.fst) with
      | some q => ext (p.1, q) | none => ([], [])) _ _
    option_match_to_elim
    polytime
  realize_ppt [wordHashCollisionFinder]

private def validWordProg {α : Type} (valid : List Bool → Bool)
    (P : FunctionOracleComp Unit α) : ProbOracleComp (fun _ : List Bool => List Bool) α :=
  ProbOracleComp.simulate (fun req => if valid req.2 then ProbOracleComp.query req.2 else pure []) P

private theorem eval_cachedSamplerRun {α : Type} (valid : List Bool → Bool)
    (sampleReply : ProbComp (List Bool)) (P : FunctionOracleComp Unit α) :
    ProbComp.eval ((P.runState fun req =>
        cachedSamplerOracle valid sampleReply req.2).run []) =
      ProbOracleComp.runWith (memoize fun _ : List Bool => ProbComp.eval sampleReply)
        (validWordProg valid P) [] := by
  rw [ProbOracleComp.eval_runState, validWordProg, ProbOracleComp.runWith_simulate]
  refine congrArg (fun oracle => ProbOracleComp.runWith oracle P [])
    (funext fun req => funext fun cache => ?_)
  by_cases h : valid req.2 = true <;>
    simp [cachedSamplerOracle, h, ProbOracleComp.runWith_query, ProbComp.eval_memoize,
      ProbOracleComp.runWith_pure]

private theorem runWith_memoize_simulate_take {α : Type} (dist : PMF (List Bool)) (cap : ℕ)
    (hdist : ∀ r ∈ dist.support, r.length ≤ cap)
    (P : ProbOracleComp (fun _ : List Bool => List Bool) α)
    (cache : List (List Bool × List Bool)) (hcache : ∀ e ∈ cache, e.2.length ≤ cap) :
    ProbOracleComp.runWith (memoize fun _ : List Bool => dist)
      (ProbOracleComp.simulate (fun w => List.take cap <$> ProbOracleComp.query w) P) cache =
    ProbOracleComp.runWith (memoize fun _ : List Bool => dist) P cache := by
  rw [ProbOracleComp.runWith_simulate]
  induction P using ProbOracleComp.induction generalizing cache with
  | pure a => rfl
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind]
    exact PMF.bind_congr_on_support _ _ _ fun i _ => ih i cache hcache
  | query_bind w cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, PMF.bind_map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun x hmem => ?_
    rcases x with ⟨r, cache'⟩
    dsimp only at hmem ⊢
    rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hmem with ⟨hlook, hc⟩ | ⟨_, hr, hc⟩
    · simp only [Prod.map_apply, id_eq] at hlook hc ⊢
      rw [hc, List.take_of_length_le (hcache (w, r) (List.mem_of_lookup_eq_some hlook))]
      exact ih r cache hcache
    · simp only [Prod.map_apply, id_eq] at hr hc ⊢
      rw [hc, List.take_of_length_le (hdist r hr)]
      exact ih r ((w, r) :: cache) (List.forall_mem_cons.mpr ⟨hdist r hr, hcache⟩)

private theorem findWordCollisionPair_spec {f : List Bool → List Bool}
    {cache : List (List Bool × List Bool)} (hcol : RandomOracle.HasImageCollision f cache) :
    ∃ p, findWordCollisionPair f (cache.map Prod.fst) = some p ∧
      p.1 ∈ cache.map Prod.fst ∧ p.2 ∈ cache.map Prod.fst ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2 := by
  obtain ⟨e₁, he₁, e₂, he₂, hne, hfeq⟩ := hcol
  have hex : ∃ p ∈ (cache.map Prod.fst).flatMap (fun a => (cache.map Prod.fst).map (a, ·)),
      decide (p.1 ≠ p.2 ∧ f p.1 = f p.2) = true :=
    ⟨(e₁.1, e₂.1), List.mem_flatMap.mpr ⟨e₁.1, List.mem_map_of_mem he₁,
      List.mem_map_of_mem (f := (e₁.1, ·)) (List.mem_map_of_mem he₂)⟩,
      decide_eq_true ⟨hne, hfeq⟩⟩
  cases hfind : findWordCollisionPair f (cache.map Prod.fst) with
  | none =>
    obtain ⟨p, hp, hpred⟩ := hex
    unfold findWordCollisionPair at hfind
    exact absurd (List.find?_eq_none.mp hfind p hp) (by simp [hpred])
  | some p =>
    unfold findWordCollisionPair at hfind
    have hsat := of_decide_eq_true
      (List.find?_some (p := fun q : List Bool × List Bool => decide (q.1 ≠ q.2 ∧ f q.1 = f q.2))
        hfind)
    obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hfind)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
    exact ⟨(a, b), rfl, ha, hb, hsat.1, hsat.2⟩

private theorem eval_wordPRFIdeal_wordHashToPRFAdversary {Out : Type} [Fintype Out] [Nonempty Out]
    (validDomain validOuter : List Bool → Bool) (hashWord : List Bool → List Bool)
    (encOut : Out ↪ List Bool) {replyCap : ℕ}
    (hValid : ∀ w, validDomain w = true → validOuter (hashWord w) = true)
    (hCap : ∀ d : Out, (encOut d).length ≤ replyCap) (A : FunctionOracleComp Unit Bool) :
    ProbComp.eval (wordPRFIdealGame validOuter encOut
        (wordHashToPRFAdversary validDomain hashWord replyCap A)) =
      (ProbOracleComp.runWith
        (RandomOracle.answer fun _ : List Bool => ProbComp.eval (encOut <$> ProbComp.uniform Out))
        (ProbOracleComp.simulate (fun w => ProbOracleComp.query (hashWord w))
          (validWordProg validDomain A)) (fun _ => none)).map Prod.fst := by
  have hsim : validWordProg validOuter (wordHashToPRFAdversary validDomain hashWord replyCap A) =
      ProbOracleComp.simulate (fun w => List.take replyCap <$> ProbOracleComp.query w)
        (ProbOracleComp.simulate (fun w => ProbOracleComp.query (hashWord w))
          (validWordProg validDomain A)) := by
    simp only [validWordProg, wordHashToPRFAdversary, ProbOracleComp.simulate_simulate]
    refine congrArg (ProbOracleComp.simulate · A) (funext fun req => ?_)
    by_cases hv : validDomain req.2 = true <;> simp [hv, hValid]
  rw [wordPRFIdealGame, ProbComp.eval_map, eval_cachedSamplerRun, hsim,
    runWith_memoize_simulate_take _ replyCap (fun r hr => by supp_cases hr; exact hCap _) _ []
      (by simp),
    RandomOracle.runWith_memoize_map_fst_eq_answer, RandomOracle.ofList_nil]

/-- **Generic Two-Hop Hash-then-PRF Word Reduction**: bounds `wordPRFAdvantage` of the composed
keyed function by `wordPRFAdvantage` of the outer keyed function on `wordHashToPRFAdversary` plus
the `collisionGameFor` success probability of `wordHashCollisionFinder`. -/
theorem prfAdvantage_wordHashThenPRF_le {Key Out TargetOut : Type}
    [Fintype Key] [Nonempty Key] [Fintype Out] [Nonempty Out] [DecidableEq TargetOut]
    (composedEval outerEval : Key → List Bool → Option Out)
    (validDomain validOuter : List Bool → Bool) (hashWord : List Bool → List Bool)
    (targetHash : Unit → List Bool → TargetOut) (targetValid : ℕ → Unit → List Bool → Bool)
    (extract : List Bool → List Bool → List Bool × List Bool)
    (encOut : Out ↪ List Bool) {replyCap : ℕ}
    (hValid : ∀ w, validDomain w = true → validOuter (hashWord w) = true)
    (hCompose : ∀ k w, composedEval k w = if validDomain w then outerEval k (hashWord w) else none)
    (hCap : ∀ d : Out, (encOut d).length ≤ replyCap)
    (hExtract : ∀ w₁ w₂, validDomain w₁ = true → validDomain w₂ = true → w₁ ≠ w₂ →
      hashWord w₁ = hashWord w₂ →
      isCollisionFor targetHash targetValid 0 () (extract w₁ w₂).1 (extract w₁ w₂).2 = true)
    (A : FunctionOracleComp Unit Bool) :
    wordPRFAdvantage composedEval validDomain encOut A ≤
      wordPRFAdvantage outerEval validOuter encOut
        (wordHashToPRFAdversary validDomain hashWord replyCap A) +
      Game.succProbability (collisionGameFor (fun _ => PMF.pure ()) targetHash targetValid
        (fun _ _ => wordHashCollisionFinder validDomain hashWord extract encOut A) 0) := by
  have hreal : ProbComp.eval (wordPRFRealGame outerEval encOut
        (wordHashToPRFAdversary validDomain hashWord replyCap A)) =
      ProbComp.eval (wordPRFRealGame composedEval encOut A) := by
    simp only [wordPRFRealGame, wordHashToPRFAdversary, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbOracleComp.run_simulate]
    refine congrArg ((PMF.uniformOfFintype Key).bind ·) (funext fun k =>
      congrArg (fun o => ProbComp.eval (A.run o)) (funext fun req => ?_))
    rw [hCompose k req.2]
    by_cases hv : validDomain req.2 = true
    · simp only [hv, ↓reduceIte, ProbOracleComp.run_map, ProbOracleComp.run_query]
      cases outerEval k (hashWord req.2) <;> simp [hCap]
    · simp [hv, ProbOracleComp.run_pure]
  have hhop2 : Game.advantage
      (ProbComp.eval (wordPRFIdealGame validOuter encOut
        (wordHashToPRFAdversary validDomain hashWord replyCap A)))
      (ProbComp.eval (wordPRFIdealGame validDomain encOut A)) ≤
      Game.succProbability (collisionGameFor (fun _ => PMF.pure ()) targetHash targetValid
        (fun _ _ => wordHashCollisionFinder validDomain hashWord extract encOut A) 0) := by
    rw [← ENNReal.coe_le_coe, Game.advantage_comm, ← Game.closeTo_iff_coe_advantage_le,
      eval_wordPRFIdeal_wordHashToPRFAdversary validDomain validOuter hashWord encOut hValid hCap A,
      wordPRFIdealGame, ProbComp.eval_map, eval_cachedSamplerRun]
    refine (RandomOracle.closeTo_runWith_memoize_simulate_query hashWord
      (ProbComp.eval (encOut <$> ProbComp.uniform Out)) (validWordProg validDomain A)).mono ?_
    rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    simp only [collisionGameFor, Game.withSetup, collisionExperiment, wordHashCollisionFinder,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind,
      PMF.toOuterMeasure_apply, PMF.bind_apply, eval_cachedSamplerRun]
    refine tsum_le_tsum (α := ℝ≥0∞) fun x => ?_
    by_cases hmem : x ∈ (ProbOracleComp.runWith
        (memoize fun _ : List Bool => ProbComp.eval (encOut <$> ProbComp.uniform Out))
        (validWordProg validDomain A) []).support
    · by_cases hcol : RandomOracle.HasImageCollision hashWord x.2
      · have hvalidAll : ∀ e ∈ x.2, validDomain e.1 = true :=
          valid_of_mem_runState_cachedSamplerOracle _ _ A (by rwa [eval_cachedSamplerRun])
        obtain ⟨⟨w₁, w₂⟩, hfind, hw₁, hw₂, hwne, hheq⟩ := findWordCollisionPair_spec hcol
        obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hw₁
        obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hw₂
        have his : isCollisionFor targetHash targetValid 0 ()
            (extractCacheCollision hashWord extract x.2).1
            (extractCacheCollision hashWord extract x.2).2 = true := by
          simp only [extractCacheCollision, hfind]
          exact hExtract e₁.1 e₂.1 (hvalidAll e₁ he₁) (hvalidAll e₂ he₂) hwne hheq
        rw [Set.indicator_of_mem
          (s := {y : Bool × List (List Bool × List Bool) |
            RandomOracle.HasImageCollision hashWord y.2}) hcol,
          his, PMF.pure_apply_self, mul_one]
      · rw [Set.indicator_of_notMem
          (s := {y : Bool × List (List Bool × List Bool) |
            RandomOracle.HasImageCollision hashWord y.2}) hcol]
        exact zero_le
    · simp only [PMF.mem_support_iff, not_not] at hmem
      simp only [Set.indicator, hmem, ite_self, zero_mul, le_rfl]
  dsimp only [wordPRFAdvantage]
  game_trans (ProbComp.eval (wordPRFIdealGame validOuter encOut
    (wordHashToPRFAdversary validDomain hashWord replyCap A))) using [
      by rw [← hreal], hhop2]

/-- Deterministic word MAC tag evaluator for `evalKey : Key → List Bool → Option Out`. -/
@[expose] def wordMacTagWord {Key Out : Type} (evalKey : Key → List Bool → Option Out)
    (encOut : Out ↪ List Bool) (key : Key) (w : List Bool) : List Bool :=
  match evalKey key w with | some d => encOut d | none => []

/-- Adaptive chosen-message forgery (`EUF-CMA`) game for a deterministic word PRF-MAC. -/
@[expose] noncomputable def wordMacEufCmaGame {Key Out : Type} [Fintype Key] [Nonempty Key]
    (evalKey : Key → List Bool → Option Out) (valid : List Bool → Bool) (encOut : Out ↪ List Bool)
    (forger : FunctionOracleComp Unit (List Bool × List Bool)) : ProbComp Bool := do
  let key ← ProbComp.uniform Key
  let ((msg, tag), queried) ← (forger.runState
    (macChannelSigningOracleOn (fun _ => valid)
      (fun req => wordMacTagWord evalKey encOut key req.2) Prod.snd 0)).run []
  return valid msg && !queried.contains msg && (wordMacTagWord evalKey encOut key msg == tag)

/-- Explicit PRF distinguisher built from an adaptive word MAC forger via
`macToPrfOnDistinguisher`. -/
@[expose] def wordMacForgerToPRFDistinguisher (valid : List Bool → Bool) (replyCap : ℕ)
    (forger : FunctionOracleComp Unit (List Bool × List Bool)) : FunctionOracleComp Unit Bool :=
  macToPrfOnDistinguisher (fun _ => valid) (fun _ => replyCap) (fun _ _ => forger) 0 []

/-- Strict oracle-PPT certificate for `wordMacForgerToPRFDistinguisher`. -/
theorem isOraclePPT_wordMacForgerToPRFDistinguisher {valid : List Bool → Bool} {replyCap : ℕ}
    (hValid : ComputableInPolyTime valid encBits encBool)
    {forger : Forger} (hForger : IsOraclePPT encWordPair forger) :
    IsOraclePPT encBool (fun n _ =>
      wordMacForgerToPRFDistinguisher valid replyCap (forger n [])) :=
  isOraclePPT_macToPrfOnDistinguisher (valid := fun _ => valid) (outLen := fun _ => replyCap)
    (hValid.comp (.snd _ _)) (.const replyCap) hForger

private noncomputable def wordIdealLogOracle {Out : Type} [Fintype Out] [Nonempty Out]
    (valid : List Bool → Bool) (encOut : Out ↪ List Bool) (replyCap : ℕ)
    (q : Unit × List Bool) :
    StateT (List (List Bool) × List (List Bool × List Bool)) PMF (List Bool) := fun state =>
  ((OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
      (fun req s => (cachedSamplerOracle valid (encOut <$> ProbComp.uniform Out) req.2 s).eval))
    ((macLogHandlerOn (fun _ => valid) (fun _ => replyCap) 0 q).run state.1)).run state.2).map
    fun res => (res.1.1, res.1.2, res.2)

private theorem wordIdealLogOracle_inv {Out : Type} [Fintype Out] [Nonempty Out]
    (valid : List Bool → Bool) (encOut : Out ↪ List Bool) (replyCap : ℕ)
    (forger : FunctionOracleComp Unit (List Bool × List Bool)) {out : List Bool × List Bool}
    {state : List (List Bool) × List (List Bool × List Bool)}
    (hmem : (out, state) ∈ ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (wordIdealLogOracle valid encOut replyCap)) forger).run ([], [])).support) :
    ∀ e ∈ state.2, e.1 ∈ state.1 := by
  rw [← ProbOracleComp.runWith_eq_run_interpret] at hmem
  refine ProbOracleComp.runWith_invariant _ (fun s => ∀ e ∈ s.2, e.1 ∈ s.1) ?_ forger ([], [])
    (by simp) out state hmem
  intro ⟨⟨⟩, msg⟩ ⟨queried, cache⟩ hst _ ⟨queried', cache'⟩ hstep
  dsimp only [wordIdealLogOracle, macLogHandlerOn, macChannelLogHandlerOn, StateT.run] at hstep
  by_cases hv : valid msg = true
  · simp only [hv, ↓reduceIte, Functor.map_map, OracleComp.interpret_map,
      ProbOracleComp.interpret_query] at hstep
    dsimp only [Functor.map, StateT.map, StateT.run] at hstep
    supp_cases hstep with ⟨_, ⟨⟨v, nextCache⟩, hans, rfl⟩, _, rfl, rfl⟩
    simp only [cachedSamplerOracle, hv, ↓reduceIte, ProbComp.eval_memoize] at hans
    rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hans with ⟨-, hc⟩ | ⟨-, -, hc⟩
    · dsimp only at hc ⊢
      exact fun e he => List.mem_cons_of_mem _ (hst e (hc ▸ he))
    · dsimp only at hc ⊢
      exact fun e he => (List.mem_cons.mp (hc ▸ he)).elim
        (fun h => by subst h; exact List.mem_cons_self)
        fun ht => List.mem_cons_of_mem _ (hst e ht)
  · simp only [Bool.eq_false_iff.mpr hv, Bool.false_eq_true, ↓reduceIte,
      OracleComp.interpret_pure] at hstep
    dsimp only [Pure.pure, StateT.pure] at hstep
    supp_cases hstep
    exact hst

private theorem succProbability_wordPRFIdeal_macForger_le {Out : Type} [Fintype Out] [Nonempty Out]
    (valid : List Bool → Bool) (encOut : Out ↪ List Bool) {replyCap : ℕ}
    (hCap : ∀ d : Out, (encOut d).length ≤ replyCap)
    (forger : FunctionOracleComp Unit (List Bool × List Bool)) :
    Game.succProbability (ProbComp.eval (wordPRFIdealGame valid encOut
        (wordMacForgerToPRFDistinguisher valid replyCap forger))) ≤
      (1 : ℝ≥0) / (Fintype.card Out : ℝ≥0) := by
  let post : (List Bool × List Bool) × List (List Bool) × List (List Bool × List Bool) →
      PMF Bool := fun ⟨(msg, tag), queried, cache⟩ =>
    if valid msg && !queried.contains msg then
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (fun req s =>
            (cachedSamplerOracle valid (encOut <$> ProbComp.uniform Out) req.2 s).eval))
        ((· == tag) <$> (List.take replyCap <$> ProbOracleComp.query ((), msg)))).run cache).map
        Prod.fst
    else PMF.pure false
  have heval : ProbComp.eval (wordPRFIdealGame valid encOut
        (wordMacForgerToPRFDistinguisher valid replyCap forger)) =
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (wordIdealLogOracle valid encOut replyCap)) forger).run ([], [])).bind post := by
    rw [wordPRFIdealGame, ProbComp.eval_map, ProbOracleComp.eval_runState,
      ProbOracleComp.runWith_eq_run_interpret]
    simp only [wordMacForgerToPRFDistinguisher, macToPrfOnDistinguisher,
      OracleComp.interpret_bind, StateT.run_bind, ProbOracleComp.run_interpret_run_interpret,
      pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨(msg, tag), queried, cache⟩ _ => ?_
    dsimp only [post]
    by_cases hcond : (valid msg && !queried.contains msg) = true
    · simp only [hcond, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte,
        OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map]
  ennreal_to_nnreal [heval, Game.succProbability] using
    PMF.bind_apply_le_on_support (f := post) (c := (1 : ℝ≥0∞) / (Fintype.card Out : ℝ≥0∞)) _
      fun x hmem => by
      rcases x with ⟨⟨msg, tag⟩, queried, cache⟩
      have hinv := wordIdealLogOracle_inv valid encOut replyCap forger hmem
      dsimp only [post]
      by_cases hcond : (valid msg && !queried.contains msg) = true
      · simp only [hcond, ↓reduceIte, Functor.map_map, OracleComp.interpret_map, StateT.run_map,
          ProbOracleComp.interpret_query, PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        have hmiss : cache.lookup msg = none := List.lookup_eq_none_iff.mpr fun e he =>
          bne_iff_ne.mpr fun heq => Bool.false_ne_true
            (hcond.2.symm.trans (List.contains_iff_mem.mpr (heq.symm ▸ hinv e he)))
        simp only [cachedSamplerOracle, hcond.1, ↓reduceIte, ProbComp.eval_map,
          ProbComp.eval_uniform, StateT.run, memoize, hmiss, ← PMF.bind_pure_comp, pmf_norm,
          List.take_of_length_le (hCap _)]
        exact (PMF.uniformOfFintype_bind_pure_apply_true_le (E := fun d => encOut d == tag)
          fun a ha b hb => encOut.injective ((beq_iff_eq.mp ha).trans (beq_iff_eq.mp hb).symm)
          ).trans_eq (by simp [one_div])
      · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte, PMF.pure_apply,
          reduceCtorEq, zero_le]

/-- **Generic PRF-to-MAC (`EUF-CMA`) Word Reduction**: adaptive chosen-message forgery against
`wordMacEufCmaGame` succeeds at most as often as `wordMacForgerToPRFDistinguisher` distinguishes
`wordPRFRealGame` from `wordPRFIdealGame` plus `1 / Fintype.card Out`. -/
theorem succProbability_wordMacEufCmaGame_le {Key Out : Type}
    [Fintype Key] [Nonempty Key] [Fintype Out] [Nonempty Out]
    (evalKey : Key → List Bool → Option Out) (valid : List Bool → Bool)
    (encOut : Out ↪ List Bool) {replyCap : ℕ}
    (hValidNone : ∀ k w, valid w = false → evalKey k w = none)
    (hCap : ∀ d : Out, (encOut d).length ≤ replyCap)
    (forger : FunctionOracleComp Unit (List Bool × List Bool)) :
    Game.succProbability (ProbComp.eval (wordMacEufCmaGame evalKey valid encOut forger)) ≤
      wordPRFAdvantage evalKey valid encOut
        (wordMacForgerToPRFDistinguisher valid replyCap forger) +
      (1 : ℝ≥0) / (Fintype.card Out : ℝ≥0) := by
  have hreal : ProbComp.eval (wordPRFRealGame evalKey encOut
        (wordMacForgerToPRFDistinguisher valid replyCap forger)) =
      ProbComp.eval (wordMacEufCmaGame evalKey valid encOut forger) := by
    simp only [wordPRFRealGame, wordMacEufCmaGame, wordMacForgerToPRFDistinguisher,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    refine congrArg ((PMF.uniformOfFintype Key).bind ·) (funext fun k => ?_)
    have hO : (fun req : Unit × List Bool =>
          (match evalKey k req.2 with | some d => pure (encOut d) | none => pure [] :
            ProbComp (List Bool))) =
        (fun req : Unit × List Bool =>
          pure (if valid req.2 then wordMacTagWord evalKey encOut k req.2 else [])) := by
      funext req
      unfold wordMacTagWord
      by_cases hv : valid req.2 = true
      · cases evalKey k req.2 <;> simp [hv]
      · simp [hv, hValidNone k req.2 (Bool.eq_false_iff.mpr hv)]
    rw [hO]
    simpa only [ProbComp.eval_pure, ← PMF.bind_pure_comp, Function.comp_def] using
      eval_run_macToPrfOnDistinguisher (valid := fun _ => valid) (outLen := fun _ => replyCap)
        (fun _ _ => forger) 0 (wordMacTagWord evalKey encOut k) fun msg _ => by
          unfold wordMacTagWord
          cases evalKey k msg <;> simp [hCap]
  rw [← hreal, ← Game.advantage_pure_false]
  game_trans (ProbComp.eval (wordPRFIdealGame valid encOut
    (wordMacForgerToPRFDistinguisher valid replyCap forger))) using [
      le_rfl,
      by simpa only [Game.advantage_pure_false] using
        succProbability_wordPRFIdeal_macForger_le valid encOut hCap forger]

/-- A 0-query forger outputting `(m, encOut out₀)` succeeds with probability `1` against
`wordMacEufCmaGame` whenever `valid m = true` and `evalKey k m = some out₀` for every key `k`. -/
theorem succProbability_wordMacEufCmaGame_const {Key Out : Type}
    [Fintype Key] [Nonempty Key]
    {evalKey : Key → List Bool → Option Out} {valid : List Bool → Bool}
    {encOut : Out ↪ List Bool} {m : List Bool} {out₀ : Out}
    (hValid : valid m = true) (hTag : ∀ k, evalKey k m = some out₀) :
    Game.succProbability (ProbComp.eval
      (wordMacEufCmaGame evalKey valid encOut (pure (m, encOut out₀)))) = 1 := by
  simp only [wordMacEufCmaGame, wordMacTagWord, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_pure, PMF.pure_bind, hValid, hTag,
    List.contains_nil, Bool.not_false, Bool.true_and, beq_self_eq_true, PMF.bind_const,
    Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- A 1-query distinguisher checking whether `m` maps to `encOut out₀` attains exact
`wordPRFAdvantage = 1 - 1 / Fintype.card Out` whenever `valid m = true` and
`evalKey k m = some out₀` for every key `k`. -/
theorem wordPRFAdvantage_const_query {Key Out : Type}
    [Fintype Key] [Nonempty Key] [Fintype Out] [Nonempty Out]
    {evalKey : Key → List Bool → Option Out} {valid : List Bool → Bool}
    {encOut : Out ↪ List Bool} {m : List Bool} {out₀ : Out}
    (hValid : valid m = true) (hTag : ∀ k, evalKey k m = some out₀) :
    wordPRFAdvantage evalKey valid encOut
      (ProbOracleComp.query ((), m) >>= fun r => pure (decide (r = encOut out₀))) =
      1 - (1 : ℝ≥0) / (Fintype.card Out : ℝ≥0) := by
  classical
  let D : FunctionOracleComp Unit Bool :=
    ProbOracleComp.query ((), m) >>= fun r => pure (decide (r = encOut out₀))
  have hreal : ProbComp.eval (wordPRFRealGame evalKey encOut D) = PMF.pure true := by
    simp only [wordPRFRealGame, D, ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_run,
      OracleComp.interpret_bind, ProbOracleComp.interpret_query, OracleComp.interpret_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, hTag, decide_true, PMF.pure_bind,
      PMF.bind_const]
  have hpmf : (ProbComp.eval (wordPRFIdealGame valid encOut D)) true =
      ((Fintype.card Out : ℝ≥0∞))⁻¹ := by
    simp only [wordPRFIdealGame, D, ProbComp.eval_map, ProbOracleComp.eval_runState,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      cachedSamplerOracle, hValid, ↓reduceIte, memoize, List.lookup_nil, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbComp.eval_uniform, pmf_norm, Function.comp_def,
      encOut.injective.eq_iff]
    exact (PMF.bind_pure_decide_eq_apply_true' (PMF.uniformOfFintype Out) out₀).trans
      (PMF.uniformOfFintype_apply out₀)
  rw [wordPRFAdvantage, hreal, Game.advantage_pure_true_left]
  have hsum := Game.succProbability_add_failProbability
    (ProbComp.eval (wordPRFIdealGame valid encOut D))
  rw [Game.succProbability, hpmf, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, ← one_div,
    add_comm] at hsum
  exact eq_tsub_of_add_eq hsum

end Cslib.Crypto.Protocols.Hash
