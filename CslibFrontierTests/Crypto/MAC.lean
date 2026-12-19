/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

import CslibFrontier.Crypto.Computational.MAC
import CslibFrontier.Crypto.Game.Forgery.VerificationQueries
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Symmetric MAC and Fresh-Message Verification Tests

Consolidated ordinary-import tests for uniform symmetric MAC schemes, PRF-to-MAC, EUF/SUF-CMA
separations, and fresh-message vs pair-freshness verification games. Private `enc_structure`
layout checks for `MAC.MultiKey` live in `CslibFrontierTests.Crypto.DHKeyExchangeSimStepEnc`.
-/

section

namespace CslibFrontierTests.Crypto.MAC

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Concrete trivial MAC scheme where every tag is accepted. Used to witness that the `MACScheme`
fields are jointly satisfiable and to verify that `OneTimeEUFCMA` and `EUFCMA` reject insecure
schemes. -/
noncomputable def trivialMACScheme : MACScheme where
  keyGen _ := pure []
  sign _ msg := pure msg
  verify _ _ _ := true
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign := by
    intro _ _ _ _ _ _ _
    rfl

/-- Concrete instantiation of `prfMAC` on the message-echo family `fun _ msg => msg`. -/
noncomputable def echoPrfMAC : MACScheme :=
  prfMAC (fun _ msg => msg) (ComputableInPolyTime.snd _ _)

-- Matching key and message lengths produce a valid tag accepted by `verify`.
example : echoPrfMAC.sign [true, false] [false, true] = pure [false, true] := by
  rfl

example : echoPrfMAC.verify [true, false] [false, true] [false, true] = true := by
  rfl

-- A wrong tag or wrong message length is rejected by `verify`.
example : echoPrfMAC.verify [true, false] [false, true] [true, true] = false := by
  rfl

example : echoPrfMAC.verify [true, false] [false] [false] = false := by
  rfl

/-- A scheduled MAC with three-bit keys, two-bit messages and one-bit tags at level three. -/
private noncomputable def scheduledMAC : MACScheme :=
  prfMACOver (fun _ => 2) (by polytime)
    (fun _ msg => msg.take 1) (by polytime)

example : scheduledMAC.sign [true, false, true] [false, true] = pure [false] := by
  rfl

example : scheduledMAC.verify [true, false, true] [false, true] [false] = true := by
  rfl

example : scheduledMAC.verify [true, false, true] [false, true, false] [false] = false := by
  rfl

-- The one-bit tag check ignores the extra bit returned by the external oracle.
example : (macToPrfOnDistinguisher (fun _ msg => msg.length == 2) (fun _ => 1)
      (fun _ _ => pure ([false, true], [false])) 3 []).run (fun _ => pure [false, true]) =
    pure true := by
  simp [macToPrfOnDistinguisher, ProbOracleComp.run, ProbOracleComp.interpret_query]

-- A wrong-length query to `echoPrfMAC.oneTimeSigningOracle 2` returns `[]` and leaves the log
-- empty, so the single answer is still available to a 2-bit query.
example : echoPrfMAC.oneTimeSigningOracle 2 [true, false] ((), [true]) [] = pure ([], []) := by
  rfl

example : echoPrfMAC.oneTimeSigningOracle 2 [true, false] ((), [false, true]) [] =
    pure ([false, true], [[false, true]]) := by
  rfl

-- After one answered query, every further query is refused.
example : echoPrfMAC.oneTimeSigningOracle 2 [true, false] ((), [false, true]) [[true, true]] =
    pure ([], [[true, true]]) := by
  rfl

-- The full tagging oracle refuses a wrong-length query without recording it.
example : echoPrfMAC.signingOracle 2 [true, false] ((), [true]) [[true, true]] =
    pure ([], [[true, true]]) := by
  rfl

-- Even an always-accepting verifier cannot bypass the game's n-bit message check.
example (n : ℕ) : trivialMACScheme.eufOneTimeGame
      (fun _ _ => ProbOracleComp.sample (pure ([], []))) (n + 1) = pure false := by
  simp [MACScheme.eufOneTimeGame, trivialMACScheme]

-- A wrong-length candidate forgery causes `macToPrfDistinguisher` to reject without making a
-- verification query.
example (n : ℕ) : macToPrfDistinguisher
      (fun _ _ => ProbOracleComp.sample (pure ([], []))) (n + 1) [] = pure false := by
  simp [macToPrfDistinguisher, macToPrfOnDistinguisher]

/-- The trivial MAC scheme is not one-time EUF-CMA secure: a zero-query PPT forger that outputs
`(0^n, [])` succeeds with probability `1`. -/
theorem not_oneTimeEUFCMA_trivialMACScheme :
    ¬ trivialMACScheme.OneTimeEUFCMA := by
  intro hsec
  let forger : Forger := fun n _ =>
    ProbOracleComp.sample (pure (List.replicate n false, []))
  have hforgerBody : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p : ℕ × List Bool => (pure (List.replicate p.1 false, []) :
        ProbComp (List Bool × List Bool))) := by
    have hpair : ComputableInPolyTime
        (fun p : ℕ × List Bool => (List.replicate p.1 false, ([] : List Bool)))
        (encProd encUnary encBits) (encProd encBits encBits) := by polytime
    exact hpair.isPPTOn
  have hforger : IsOraclePPT (encProd encBits encBits) forger :=
    hforgerBody.isOraclePPTOn.isOraclePPT
  have hneg := hsec.negligible forger hforger
  have heval (n : ℕ) :
      Game.succProbability
        (ProbComp.eval (trivialMACScheme.eufOneTimeGame forger n)) = 1 := by
    simp [MACScheme.eufOneTimeGame, trivialMACScheme, forger, Game.succProbability]
  simp only [heval] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- The trivial MAC scheme is not EUF-CMA secure. -/
theorem not_eufCMA_trivialMACScheme :
    ¬ trivialMACScheme.EUFCMA :=
  fun h => not_oneTimeEUFCMA_trivialMACScheme h.oneTimeEUFCMA

/-- The trivial MAC scheme is not SUF-CMA secure. -/
theorem not_sufCMA_trivialMACScheme :
    ¬ trivialMACScheme.SUFCMA :=
  fun h => not_eufCMA_trivialMACScheme h.eufCma

/- ### Separating fresh-message (`EUFCMA`) and fresh-pair (`SUFCMA`) freshness -/

/-- Randomized MAC scheme whose `sign` algorithm samples a uniform 1-bit tag and whose `verify`
algorithm accepts any 1-bit tag. Because each message has two distinct valid tags `[false]` and
`[true]`, querying a message and flipping the returned tag bit produces a fresh valid `(msg, tag)`
pair on a previously queried message. -/
noncomputable def randomizedTagMACScheme : MACScheme where
  keyGen _ := pure []
  sign _ _ := BitString.sampleList 1
  verify _ _ tag := tag.length == 1
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign := by
    intro _ _ _ _ _ tag htag
    rw [BitString.eval_sampleList] at htag
    simp [BitString.length_of_mem_support_uniformList htag]

/-- Adaptive forger that queries the `n`-bit message `0^n`, receives a 1-bit tag `tag`, and outputs
`(0^n, [!tag.headD false])`—a new valid tag on the previously signed message `0^n`. -/
def sameMessageNewTagForger : Forger :=
  fun n _ =>
    (fun tag => (List.replicate n false, [!tag.headD false])) <$>
      (List.take 1 <$> ProbOracleComp.query ((), List.replicate n false))

/-- `sameMessageNewTagForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_sameMessageNewTagForger :
    IsOraclePPT (encProd encBits encBits) sameMessageNewTagForger := by
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        List.take 1 <$> ProbOracleComp.query ((), List.replicate p.1 false)) :=
    IsOraclePPTOn.query_take () (by polytime) (by polytime)
  unfold sameMessageNewTagForger
  exact (hq.map_with (by polytime)).isOraclePPT

/-- In the fresh-message `eufCmaGame`, `sameMessageNewTagForger` always loses (`PMF.pure false`)
because its forgery message `0^n` was previously queried to the signing oracle. -/
theorem eval_eufCmaGame_randomizedTagMACScheme_sameMessageNewTagForger (n : ℕ) :
    ProbComp.eval (randomizedTagMACScheme.eufCmaGame sameMessageNewTagForger n) =
      PMF.pure false := by
  simp only [MACScheme.eufCmaGame, randomizedTagMACScheme, sameMessageNewTagForger,
    Functor.map_map, OracleComp.interpret_map, StateT.run_map, ProbOracleComp.interpret_query,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_map,
    Function.comp_def]
  dsimp only [StateT.run, MACScheme.signingOracle, SignatureScheme.signingOracleOn]
  simp only [List.length_replicate, beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  have hcongr : PMF.bind (ProbComp.eval (BitString.sampleList 1))
      (fun tag : List Bool =>
        PMF.pure (true &&
          !([List.replicate n false].contains (List.replicate n false)) &&
          ([!(tag.take 1).headD false].length == 1))) =
      PMF.bind (ProbComp.eval (BitString.sampleList 1)) (fun _ => PMF.pure false) := by
    refine PMF.bind_congr_on_support _ _ _ fun tag _ => ?_
    simp
  rw [hcongr, PMF.bind_const]

/-- In the strong fresh-pair `sufCmaGame`, `sameMessageNewTagForger` always wins (`PMF.pure true`)
because for every 1-bit tag `[b]` returned by the randomized signer, the output pair
`(0^n, [!b])` is valid and distinct from the recorded pair `(0^n, [b])`. -/
theorem eval_sufCmaGame_randomizedTagMACScheme_sameMessageNewTagForger (n : ℕ) :
    ProbComp.eval (randomizedTagMACScheme.sufCmaGame sameMessageNewTagForger n) =
      PMF.pure true := by
  simp only [MACScheme.sufCmaGame, randomizedTagMACScheme, sameMessageNewTagForger,
    Functor.map_map, OracleComp.interpret_map, StateT.run_map, ProbOracleComp.interpret_query,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_map,
    Function.comp_def]
  dsimp only [StateT.run, MACScheme.signingPairOracle, MACScheme.signingPairOracleOn]
  simp only [List.length_replicate, beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  have hcongr : PMF.bind (ProbComp.eval (BitString.sampleList 1))
      (fun tag : List Bool =>
        PMF.pure (true &&
          !([(List.replicate n false, tag)].contains
            (List.replicate n false, [!(tag.take 1).headD false])) &&
          ([!(tag.take 1).headD false].length == 1))) =
      PMF.bind (ProbComp.eval (BitString.sampleList 1)) (fun _ => PMF.pure true) := by
    refine PMF.bind_congr_on_support _ _ _ fun tag htag => ?_
    rw [BitString.eval_sampleList] at htag
    have hlen : tag.length = 1 := BitString.length_of_mem_support_uniformList htag
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen
    cases b <;> simp
  rw [hcongr, PMF.bind_const]

/-- On `sameMessageNewTagForger`, the EUF-CMA success probability is `0` while the SUF-CMA success
probability is `1`, strictly separating the two freshness predicates. -/
theorem succProbability_eufCma_lt_sufCma_sameMessageNewTagForger (n : ℕ) :
    Game.succProbability
        (ProbComp.eval (randomizedTagMACScheme.eufCmaGame sameMessageNewTagForger n)) <
      Game.succProbability
        (ProbComp.eval (randomizedTagMACScheme.sufCmaGame sameMessageNewTagForger n)) := by
  rw [eval_eufCmaGame_randomizedTagMACScheme_sameMessageNewTagForger,
    eval_sufCmaGame_randomizedTagMACScheme_sameMessageNewTagForger]
  simp [Game.succProbability]

/- ### Strong one-time unforgeability (`OneTimeSUFCMA`) -/

/-- The trivial MAC scheme is not strongly one-time unforgeable. -/
theorem not_oneTimeSUFCMA_trivialMACScheme :
    ¬ trivialMACScheme.OneTimeSUFCMA :=
  fun h => not_oneTimeEUFCMA_trivialMACScheme h.oneTimeEUFCMA

/-- The one-time oracle answers the first query of `sameMessageNewTagForger`, so its one-time
forgery experiment coincides definitionally with the full-query experiment and the forger always
wins `sufOneTimeGame`. -/
theorem eval_sufOneTimeGame_randomizedTagMACScheme_sameMessageNewTagForger (n : ℕ) :
    ProbComp.eval (randomizedTagMACScheme.sufOneTimeGame sameMessageNewTagForger n) =
      PMF.pure true := by
  rw [MACScheme.sufOneTimeGame_eq_forgeExperiment,
    show randomizedTagMACScheme.toForgeExperiment
        ((Signer.ofSign randomizedTagMACScheme.sign).restrict
          (·.length == randomizedTagMACScheme.msgLen n)).oneTime freshPair
        sameMessageNewTagForger n =
      randomizedTagMACScheme.toForgeExperiment
        ((Signer.ofSign randomizedTagMACScheme.sign).restrict
          (·.length == randomizedTagMACScheme.msgLen n)) freshPair sameMessageNewTagForger n
      from rfl,
    ← MACScheme.sufCmaGame_eq_forgeExperiment,
    eval_sufCmaGame_randomizedTagMACScheme_sameMessageNewTagForger]

/-- In the fresh-message one-time game the same single-query forger always loses, by the same
definitional agreement of its one-time and full-query forgery experiments. -/
theorem eval_eufOneTimeGame_randomizedTagMACScheme_sameMessageNewTagForger (n : ℕ) :
    ProbComp.eval (randomizedTagMACScheme.eufOneTimeGame sameMessageNewTagForger n) =
      PMF.pure false := by
  rw [MACScheme.eufOneTimeGame_eq_forgeExperiment,
    show randomizedTagMACScheme.toForgeExperiment
        ((Signer.ofSign randomizedTagMACScheme.sign).restrict
          (·.length == randomizedTagMACScheme.msgLen n)).oneTime freshMessage
        sameMessageNewTagForger n =
      randomizedTagMACScheme.toForgeExperiment
        ((Signer.ofSign randomizedTagMACScheme.sign).restrict
          (·.length == randomizedTagMACScheme.msgLen n)) freshMessage sameMessageNewTagForger n
      from rfl,
    ← MACScheme.eufCmaGame_eq_forgeExperiment,
    eval_eufCmaGame_randomizedTagMACScheme_sameMessageNewTagForger]

/-- **The randomized-tag scheme is not strongly one-time unforgeable**: one signing query and a
flipped tag bit forge with probability `1`. -/
theorem not_oneTimeSUFCMA_randomizedTagMACScheme :
    ¬ randomizedTagMACScheme.OneTimeSUFCMA := by
  intro hsec
  have hneg := hsec.negligible sameMessageNewTagForger isOraclePPT_sameMessageNewTagForger
  simp only [eval_sufOneTimeGame_randomizedTagMACScheme_sameMessageNewTagForger,
    Game.succProbability, PMF.pure_apply, ite_true, ENNReal.toNNReal_one] at hneg
  exact not_negligible_const one_ne_zero hneg

/- ### Schedule reindexing (`MACScheme.reindex`) -/

/-- Doubling schedule `2 * n` is computable in plain polynomial time in unary. -/
theorem computableInPolyTime_double :
    ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary := by
  polytime

/-- Doubling schedule `2 * n` is strictly monotone on `ℕ`. -/
theorem strictMono_double : StrictMono (fun n : ℕ => 2 * n) :=
  fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide)

/-- Reindexed `echoPrfMAC` authenticating `2 * n`-bit messages at parameter `n`. -/
noncomputable def doubleEchoPrfMAC : MACScheme :=
  echoPrfMAC.reindex (fun n => 2 * n) computableInPolyTime_double

example : doubleEchoPrfMAC.msgLen 3 = 6 := rfl

example : doubleEchoPrfMAC.verify [false, true] [true, false] [true, false] = true := by
  decide

example : GeneratorReindex.parameter (fun k => 2 * k) 10 = 5 := by
  simpa using GeneratorReindex.parameter_apply_of_strictMono strictMono_double 5

/- ### Two-channel logging and signing oracle (`macChannelLogHandlerOn`) -/

private def twoChannelValid : ℕ → List Bool → Bool :=
  fun n msg => msg.length == n

private def twoChannelClient :
    ℕ → List Bool → FunctionOracleComp Bool (List (List Bool)) :=
  fun n _ => do
    let t0 ← List.take n <$> ProbOracleComp.query (false, List.replicate n true)
    let bad ← List.take n <$> ProbOracleComp.query (true, [false])
    let t1 ← List.take n <$> ProbOracleComp.query (true, List.replicate n false)
    pure [t0, bad, t1]

private def twoChannelOracle : Bool × List Bool → List Bool :=
  fun ⟨ch, msg⟩ => List.replicate msg.length ch

private theorem isQueryBounded_twoChannelClient (n : ℕ) (aux : List Bool) :
    (twoChannelClient n aux).IsQueryBounded 3 := by
  have hq (req : Bool × List Bool) :
      ((List.take n <$> ProbOracleComp.query req : FunctionOracleComp Bool
          (List Bool))).IsQueryBounded
        1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query req)
  unfold twoChannelClient
  rw [show (3 : ℕ) = 1 + (1 + (1 + 0)) from rfl]
  exact (hq _).bind fun _ => (hq _).bind fun _ => (hq _).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0

theorem isQueryBounded_run_twoChannelClient (n : ℕ) (aux : List Bool) :
    ((OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (macChannelLogHandlerOn twoChannelValid id id n))
      (twoChannelClient n aux)).run []).IsQueryBounded 3 :=
  ProbOracleComp.IsCostBounded.run_interpret
    (isQueryBounded_macChannelLogHandlerOn twoChannelValid id id n)
    (isQueryBounded_twoChannelClient n aux) []

theorem isQueryBounded_run_twoChannelRejected :
    ((OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (macChannelLogHandlerOn twoChannelValid id id 2))
      (ProbOracleComp.query (true, [false]) : FunctionOracleComp Bool (List Bool))).run
      []).IsQueryBounded 0 := by
  simp only [ProbOracleComp.interpret_query, StateT.run, macChannelLogHandlerOn, twoChannelValid]
  exact OracleComp.IsCostBounded.pure _ 0

theorem isQueryBounded_run_twoChannelClient_two :
    ((OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (macChannelLogHandlerOn twoChannelValid id id 2))
      (twoChannelClient 2 [])).run []).IsQueryBounded 2 := by
  have h1 : ∀ req s,
      ((macChannelLogHandlerOn twoChannelValid id id 2 req).run s :
        FunctionOracleComp Bool (List Bool × List (Bool × List Bool))).IsQueryBounded 1 :=
    isQueryBounded_macChannelLogHandlerOn twoChannelValid id id 2
  have hrej : ∀ s,
      ((macChannelLogHandlerOn twoChannelValid id id 2 (true, [false])).run s :
        FunctionOracleComp Bool (List Bool × List (Bool × List Bool))).IsQueryBounded 0 :=
            fun s => by
    dsimp only [StateT.run, macChannelLogHandlerOn]
    rw [ite_eq_right (by decide : twoChannelValid 2 [false] ≠ true)]
    exact OracleComp.IsCostBounded.pure _ 0
  simp only [twoChannelClient, bind_assoc, map_eq_bind_pure_comp, Function.comp_def, pure_bind,
    OracleComp.interpret_bind, OracleComp.interpret_pure, ProbOracleComp.interpret_query,
    StateT.run_bind, StateT.run_pure]
  rw [show (2 : ℕ) = 1 + (0 + (1 + 0)) from rfl]
  refine (h1 (false, [true, true]) []).bind fun _ => ?_
  refine (hrej _).bind fun _ => ?_
  refine (h1 (true, [false, false]) _).bind fun _ => ?_
  exact OracleComp.IsCostBounded.pure _ 0

private theorem isOraclePPT_twoChannelClient :
    IsOraclePPT (encList encBits) twoChannelClient := by
  ppt [twoChannelClient]

theorem isOraclePPTOn_run_twoChannelClient :
    IsOraclePPTOn (encProd encUnary encBits)
      (encProd (encList encBits) (encList (encProd encBool encBits)))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (macChannelLogHandlerOn twoChannelValid id id caller.1))
          (twoChannelClient caller.1 caller.2)).run []) := by
  refine isOraclePPTOn_run_macChannelLogHandlerOn (by polytime [twoChannelValid])
    ComputableInPolyTime.id' encBool ComputableInPolyTime.id'
    isOraclePPT_twoChannelClient ComputableInPolyTime.id'

theorem eval_run_twoChannelClient_two :
    ProbComp.eval (OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifFin (fun request => pure (twoChannelOracle request)))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (macChannelLogHandlerOn twoChannelValid id id 2))
        (twoChannelClient 2 [])).run [])) =
    PMF.pure ([[false, false], [], [true, true]],
      [(true, [false, false]), (false, [true, true])]) := by
  rw [eval_run_macChannelLogHandlerOn id 2 twoChannelOracle
    (fun request hv => by
      simp only [twoChannelOracle, List.length_replicate]
      simp only [twoChannelValid, beq_iff_eq] at hv
      exact hv.le)
    (twoChannelClient 2 []) []]
  unfold twoChannelClient
  simp only [List.reduceReplicate, bind_pure_comp, Functor.map_map, bind_map_left,
    OracleComp.interpret_bind, ProbOracleComp.interpret_query, OracleComp.interpret_map,
    StateT.run_bind, StateT.run_map, ProbComp.eval_bind, ProbComp.eval_map]
  dsimp [StateT.run, Bind.bind, StateT.bind, Functor.map, StateT.map,
    macChannelSigningOracleOn, twoChannelValid, twoChannelOracle]
  simp [pmf_norm]

/- ### 1-query adaptive chosen-message attack on linear XOR MAC -/

private def xorPad (pad msg : List Bool) : List Bool :=
  msg.zipWith Bool.xor (pad ++ List.replicate msg.length false)

@[local fun_prop] private theorem computableInPolyTime_xorPad :
    ComputableInPolyTime (fun p : List Bool × List Bool => xorPad p.1 p.2)
      (encProd encBits encBits) encBits := by
  unfold xorPad
  fun_prop

private theorem xorPad_replicate_false {sk : List Bool} {n : ℕ} (hsk : sk.length = n) :
    xorPad sk (List.replicate n false) = sk := by
  apply List.ext_getElem (by simp [xorPad, hsk])
  intro i hi _
  simp only [xorPad, List.length_zipWith, List.length_replicate, List.length_append,
    Nat.min_eq_left (Nat.le_add_left _ _)] at hi
  have hi' : i < sk.length := hsk ▸ hi
  simp [xorPad, List.getElem_zipWith, List.getElem_append_left hi']

/-- A complete, strict-PPT `MACScheme` on `n`-bit messages tagging `msg` with `xorPad sk msg`.
Without signing queries, forging on a fixed `n`-bit message succeeds only with probability `2⁻ⁿ`,
yet a single adaptive chosen-message query on `0ⁿ` exposes `sk`. -/
noncomputable def xorKeyMAC : MACScheme where
  keyGen n := BitString.sampleList n
  sign sk msg := pure (xorPad sk msg)
  verify sk msg tag := tag == xorPad sk msg
  keyGen_ppt := by realize_ppt
  sign_ppt := by realize_ppt
  verify_polyTime := by realize_ppt
  verify_sign := by
    intro n sk _ msg _ tag htag
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    subst htag
    simp

/-- Uniform 1-query adaptive oracle-PPT MAC forger: queries `0ⁿ` to recover `sk = xorPad sk 0ⁿ`,
then outputs a valid forgery on the unqueried `n`-bit message `1ⁿ`. -/
noncomputable def xorKeyMACForger : Forger :=
  fun n _ => do
    let k ← List.take n <$> ProbOracleComp.query ((), List.replicate n false)
    let m := List.replicate n true
    return (m, xorPad k m)

/-- `xorKeyMACForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_xorKeyMACForger :
    IsOraclePPT (encProd encBits encBits) xorKeyMACForger := by
  realize_ppt [xorKeyMACForger]

/-- `xorKeyMACForger` achieves exact EUF-CMA forgery probability `1` against `xorKeyMAC` for every
`n ≥ 1`. -/
theorem succProbability_eufCmaGame_xorKeyMAC {n : ℕ} (hn : 1 ≤ n) :
    Game.succProbability (ProbComp.eval (xorKeyMAC.eufCmaGame xorKeyMACForger n)) = 1 := by
  have hne : List.replicate n true ≠ List.replicate n false := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [List.replicate_succ]
  have heval : ProbComp.eval (xorKeyMAC.eufCmaGame xorKeyMACForger n) = PMF.pure true := by
    simp only [MACScheme.eufCmaGame, xorKeyMAC, xorKeyMACForger, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList]
    refine (PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_).trans (PMF.bind_const _ _)
    have hskLen : sk.length = n := BitString.length_of_mem_support_uniformList hsk
    rw [ProbOracleComp.eval_run_interpret_eq_runWith]
    simp only [MACScheme.signingOracle, SignatureScheme.signingOracleOn,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, List.length_replicate, beq_self_eq_true, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Prod.map_apply, id_eq,
      xorPad_replicate_false hskLen, List.take_of_length_le hskLen.le, List.contains_cons,
      List.contains_nil, Bool.or_false, beq_eq_false_iff_ne.mpr hne, Bool.not_false,
      Bool.true_and]
  rw [heval]
  simp [Game.succProbability]

/-- Adaptive 1-query EUF-CMA refutation: `xorKeyMAC` fails canonical `MACScheme.EUFCMA` with exact
forgery probability `1` for all `n ≥ 1`. -/
theorem not_eufCma_xorKeyMAC : ¬ xorKeyMAC.EUFCMA := by
  intro h
  have hneg := h.negligible xorKeyMACForger isOraclePPT_xorKeyMACForger
  exact not_negligible_of_eventually_eq_one
    (Filter.eventually_atTop.mpr ⟨1, fun _ hn => succProbability_eufCmaGame_xorKeyMAC hn⟩) hneg

end CslibFrontierTests.Crypto.MAC

end

section

/-
# Fresh-message verification-game tests

Check the distinction between the verifier's reply and win credit in the finite game of
Boneh–Shoup Exercise 6.7. The fixture signs with tag `0`, also accepts tag `1`, and rejects tag `2`.
-/

namespace CslibFrontierTests.Crypto.MACFreshMessage

open Cslib Cslib.Crypto

private def signer : Signer Unit Bool (Fin 3) :=
  Signer.ofSign fun () _ => pure 0

private def verify : Unit → Unit → Bool → Fin 3 → Bool :=
  fun () () _ tag => tag != 2

theorem alternateTagOnSignedMessage :
    vqOracleWithFreshness signer verify freshMessage () () (.inr (false, 1))
      ⟨[(false, 0)], false⟩ = pure (true, ⟨[(false, 0)], false⟩) := by
  rfl

private def signThenVerify (msg : Bool) (tag : Fin 3) :
    Unit → ProbOracleComp (forgeVqSpec Bool (Fin 3)) Unit := fun () => do
  let _ ← ProbOracleComp.query (.inl false)
  let _ ← ProbOracleComp.query (.inr (msg, tag))
  return ()

theorem alternateTagCountsOnlyWithPairFreshness :
    (vqForgeExperimentWithFreshness (pure ((), ())) signer verify freshMessage
      (signThenVerify false 1)).eval = PMF.pure false ∧
    (vqForgeExperiment (pure ((), ())) signer verify (signThenVerify false 1)).eval =
      PMF.pure true := by
  simp only [vqForgeExperimentWithFreshness, pmf_norm, ProbOracleComp.eval_runState]
  simp [signThenVerify, signer, verify, vqOracleWithFreshness, Signer.ofSign, freshMessage,
    freshPair, runWith_norm, pmf_norm]

theorem freshMessageNeedsValidTag :
    (vqForgeExperimentWithFreshness (pure ((), ())) signer verify freshMessage
      (signThenVerify true 1)).eval = PMF.pure true ∧
    (vqForgeExperimentWithFreshness (pure ((), ())) signer verify freshMessage
      (signThenVerify true 2)).eval = PMF.pure false := by
  simp only [vqForgeExperimentWithFreshness, pmf_norm, ProbOracleComp.eval_runState]
  simp [signThenVerify, signer, verify, vqOracleWithFreshness, Signer.ofSign, freshMessage,
    runWith_norm, pmf_norm]

theorem freshnessUsesLogAtVerification :
    (vqForgeExperimentWithFreshness (pure ((), ())) signer verify freshMessage (fun () => do
      let _ ← ProbOracleComp.query (.inr (true, 1))
      let _ ← ProbOracleComp.query (.inl true)
      return ())).eval = PMF.pure true := by
  simp only [vqForgeExperimentWithFreshness, pmf_norm, ProbOracleComp.eval_runState]
  simp [signer, verify, vqOracleWithFreshness, Signer.ofSign, freshMessage, runWith_norm, pmf_norm]

theorem uniqueTagWinLawsAgree (A : Unit → ProbOracleComp (forgeVqSpec Bool Bool) Unit) :
    (vqForgeExperiment (pure ((), ())) (Signer.ofSign fun () m => pure m)
      (fun () () m tag => m == tag) A).eval =
    (vqForgeExperimentWithFreshness (pure ((), ())) (Signer.ofSign fun () m => pure m)
      (fun () () m tag => m == tag) freshMessage A).eval := by
  apply eval_vqForgeExperiment_eq_freshMessage_of_unique
  intro keys _ msg tag hvalid log program hprogram reply hreply
  simp only [Signer.ofSign, Option.some.injEq] at hprogram
  subst program
  simp_all [pmf_norm]

/-- There can be several valid tags on refused messages and invalid replies on other messages.
Neither affects agreement between the freshness policies. -/
theorem refusedValidMessageWinLawsAgree
    (A : Unit → ProbOracleComp (forgeVqSpec Bool Bool) Unit) :
    let policy : Signer Unit Bool Bool := fun () _ msg => if msg then none else some (pure false)
    let verifier : Unit → Unit → Bool → Bool → Bool := fun () () msg _ => msg
    (vqForgeExperiment (pure ((), ())) policy verifier A).eval =
      (vqForgeExperimentWithFreshness (pure ((), ())) policy verifier freshMessage A).eval := by
  apply eval_vqForgeExperiment_eq_freshMessage_of_unique
  intro keys _ msg tag hvalid log program hprogram reply hreply
  cases msg <;> simp_all

end CslibFrontierTests.Crypto.MACFreshMessage

end
