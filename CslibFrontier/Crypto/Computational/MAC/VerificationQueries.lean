/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Forgery.VerificationQueries
public import CslibFrontier.Crypto.Computational.MAC
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Finite
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# MAC security with verification queries

This module formalizes [BonehShoup2023], Section 6.2 (Attack Game 6.2 and Theorem 6.1,
pp. 220–223) and Section 6.14 (Exercise 6.2, p. 246), in the computational word-level `MACScheme`
model against uniform strict `IsOraclePPT` adversaries.

In Lean's model of Attack Game 6.2 (`MACScheme.sufCmaVqGame`), a `VqForger` interacts over a
`Bool`-tagged word channel:
* `(false, msg)` is a signing query: if `msg.length == M.msgLen n`, the challenger runs `M.sign sk
  msg`, prepends `(msg, tag)` to its query log, and returns `tag`; otherwise it returns `[]` without
  signing or logging (matching `MACScheme.signingPairOracle`).
* `(true, raw)` is a verification query, decoding
  `(msg, tag) := (undelimit raw, dropDelimited raw)`: the challenger evaluates
  `ok := (msg.length == M.msgLen n) && M.verify sk msg tag`, latches `won` when
  `ok && !log.contains (msg, tag)` holds, and replies `[ok]`. As in
  `CslibFrontier.Crypto.Game.Forgery.VerificationQueries`, replaying a previously signed pair
  `(msg, tag) ∈ log` returns `[true]` (by `M.verify_sign`) without counting as a fresh forgery, and
  wrong-length messages return `[false]` without latching `won`.

Exercise 6.7 (printed p. 248) changes win credit to message freshness. The word-level
`MACScheme.eufCmaVqGame` uses the same query adapter and finite challenger as the strong
game's typed view. Lean answers previously signed pairs, which Attack Game 6.2 excludes.
Only a valid verification on a message absent from the signing log earns a win.

Shared word-level Attack Game 6.2 adapters (`VqForger`, `VqForger.toTyped`,
`IsWordSigningQueryBounded`, `IsWordVerificationQueryBounded`, `encVqState`), the single-query
embedding (`sufToVqForgerOn`, `sufToVqForger`, `isOraclePPT_sufToVqForger`), and the uniform
planted-query reduction (`wordVqToForger`) live in
`CslibFrontier.Crypto.Computational.Forgery.VerificationQueries`.

## Main definitions

* `Cslib.Crypto.MACScheme.sufCmaVqOracle`, `Cslib.Crypto.MACScheme.sufCmaVqGame`,
  `Cslib.Crypto.MACScheme.SUFCMAVq`: the Attack Game 6.2 challenger, experiment, and security
  predicate on `MACScheme`.
* `Cslib.Crypto.MACScheme.eufCmaVqGame`: the fresh-message verification experiment.
* `Cslib.Crypto.MACScheme.vqToSufForger`: the uniform guessing reduction of Theorem 6.1, sampling
  its planted verification-query index via `ProbComp.sampleModIndex (width n) (Qv n)` and truncating
  external signing replies to `tagBound n` bits.
* `Cslib.Crypto.vqMacToPrfDistinguisher`: the direct PRF distinguisher of Exercise 6.2 for `prfMAC`.

## Main results

* `Cslib.Crypto.MACScheme.sufCmaVqGame_eq_vqForgeExperiment`: `sufCmaVqGame` has the exact law of
  `vqForgeExperiment` with `PK = Unit` and `(Signer.ofSign M.sign).restrict (·.length == M.msgLen
  n)`.
* `Cslib.Crypto.MACScheme.succProbability_eufCmaVqGame_le_sufCmaVqGame`: message freshness
  gives at most the success probability of pair freshness for the same word adversary.
* `Cslib.Crypto.MACScheme.eval_sufCmaVqGame_eq_eufCmaVqGame_of_unique_tag`: the two
  word games have the same win law when each admissible message has a unique valid tag.
* `Cslib.Crypto.MACScheme.eval_eufCmaVqGame_sufToVqForger`: submitting the final candidate
  as one verification query preserves the ordinary fresh-message win law.
* `Cslib.Crypto.MACScheme.SUFCMAVq.sufCma`: Attack Game 6.2 security implies `SUFCMA`.
* `Cslib.Crypto.MACScheme.isOraclePPT_vqToSufForger`,
  `Cslib.Crypto.MACScheme.isQueryBounded_vqToSufForger`,
  `Cslib.Crypto.MACScheme.succProbability_sufCmaVqGame_le_mul_add`,
  `Cslib.Crypto.MACScheme.succProbability_sufCmaVqGame_le_mul`,
  `Cslib.Crypto.MACScheme.SUFCMA.sufCmaVq`,
  `Cslib.Crypto.MACScheme.sufCmaVq_iff_sufCma`: Theorem 6.1 (efficiency certificate, signing-query
  bound, concrete fair-coin and exact dyadic loss bounds, and `M.SUFCMAVq ↔ M.SUFCMA`).
* `Cslib.Crypto.isOraclePPT_vqMacToPrfDistinguisher`,
  `Cslib.Crypto.isQueryBounded_vqMacToPrfDistinguisher`,
  `Cslib.Crypto.succProbability_sufCmaVqGame_prfMAC_le`,
  `Cslib.Crypto.PseudorandomFunction.sufCmaVq_prfMAC`: Exercise 6.2 (`prfMAC` security with
  verification queries with concrete bound `prfAdv + Q_v / 2 ^ n`, avoiding a `Q_v` factor on the
  PRF advantage).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 6.2 (Attack Game 6.2 and Theorem 6.1, pp. 220–223) and Section 6.14
  (Exercises 6.2 and 6.7, pp. 246 and 248).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Attack Game 6.2 on `MACScheme` (`sufCmaVqGame`, `SUFCMAVq`) -/

namespace MACScheme

/-- Stateful Attack Game 6.2 challenger oracle for `M` at security parameter `n` under secret key
`sk` ([BonehShoup2023], Section 6.2, p. 221):
* `(false, msg)`: if `msg.length == M.msgLen n`, signs `msg` under `sk`, prepends `(msg, tag)` to
  `st.log`, and returns `tag`; otherwise returns `[]` without signing or logging.
* `(true, raw)`: decodes `(msg, tag) := (undelimit raw, dropDelimited raw)`, checks
  `ok := (msg.length == M.msgLen n) && M.verify sk msg tag`, latches `st.won` when
  `ok && !st.log.contains (msg, tag)` holds, and replies `[ok]`. -/
@[expose] noncomputable def sufCmaVqOracle (M : MACScheme) (n : ℕ) (sk : List Bool)
    (request : Bool × List Bool) :
    StateT (VqOracleState (List Bool) (List Bool)) ProbComp (List Bool) :=
  fun st =>
    if request.1 then
      let msg := undelimit request.2
      let tag := dropDelimited request.2
      let ok := (msg.length == M.msgLen n) && M.verify sk msg tag
      let fresh := !st.log.contains (msg, tag)
      pure ([ok], ⟨st.log, st.won || (ok && fresh)⟩)
    else
      if request.2.length == M.msgLen n then do
        let tag ← M.sign sk request.2
        return (tag, ⟨(request.2, tag) :: st.log, st.won⟩)
      else
        return ([], st)

/-- The strong MAC experiment with verification queries ([BonehShoup2023], Section 6.2, Attack Game
6.2, p. 221): draw `sk ← M.keyGen n`, run `adversary n []` against `M.sufCmaVqOracle n sk` from
`⟨[], false⟩`, and accept iff `won` latched `true` on some fresh valid verification query. -/
@[expose] noncomputable def sufCmaVqGame (M : MACScheme) (adversary : VqForger) (n : ℕ) :
    ProbComp Bool := do
  let sk ← M.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (M.sufCmaVqOracle n sk)) (adversary n [])).run ⟨[], false⟩
  return out.2.won

/-- Running an oracle-PPT `VqForger` against `sufCmaVqOracle` is uniformly strict PPT in the unary
security parameter and secret key. -/
@[program_certificate]
theorem isPPTOn_run_sufCmaVqOracle (M : MACScheme) {adversary : VqForger}
    (hadversary : IsOraclePPT (encFinEnum Unit) adversary) :
    IsPPTOn (encProd encUnary encBits)
      (encProd (encFinEnum Unit) encVqState)
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (M.sufCmaVqOracle caller.1 caller.2)) (adversary caller.1 [])).run ⟨[], false⟩) := by
  obtain ⟨c, d, hlen⟩ := M.sign_ppt.length_le
  refine isPPTOn_run_vqOracle
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool))) (by fun_prop)
    (keyFn := fun caller : ℕ × List Bool => caller.2) (by fun_prop)
    (by
      simp only [sufCmaVqOracle, List.contains_eq_mem]
      realize_ppt)
    c d ?_ hadversary
  intro caller request st result hresult
  dsimp only [sufCmaVqOracle] at hresult
  split_ifs at hresult
  · obtain rfl : result = _ := by simpa using hresult
    exact ⟨by simp, Or.inl rfl⟩
  · exact vqOracle_sign_step_bound hlen hresult
  · obtain rfl : result = _ := by simpa using hresult
    exact ⟨by simp, Or.inl rfl⟩

/-- Run the complete MAC Attack Game 6.2 experiment on its unary security parameter for any
oracle-PPT adversary. -/
@[program_certificate]
theorem isPPTOn_sufCmaVqGame (M : MACScheme) {adversary : VqForger}
    (hadversary : IsOraclePPT (encFinEnum Unit) adversary) :
    IsPPTOn encUnary encBool (M.sufCmaVqGame adversary) :=
  M.keyGen_ppt.bind_with ((M.isPPTOn_run_sufCmaVqOracle hadversary).bind_with
    (ComputableInPolyTime.isPPTOn (by fun_prop)))

/-- The MAC Attack Game 6.2 experiment is uniformly strict PPT, independently of unused auxiliary
input. -/
@[program_certificate]
theorem isPPT_sufCmaVqGame (M : MACScheme) {adversary : VqForger}
    (hadversary : IsOraclePPT (encFinEnum Unit) adversary) :
    IsPPT encBool (fun n _ => M.sufCmaVqGame adversary n) :=
  ((M.isPPTOn_sufCmaVqGame hadversary).preprocess (ComputableInPolyTime.fst _ _)).isPPT

/-- Strong MAC unforgeability under adaptive chosen-message and verification-query attack
(`SUFCMAVq`) against uniform strict oracle-PPT adversaries ([BonehShoup2023], Section 6.2, Attack
Game 6.2, p. 221), on `M.msgLen n`-bit messages:
* signing queries `(false, msg)` with `msg.length ≠ M.msgLen n` return `[]` without signing or
  recording `msg` in `log`;
* verification queries `(true, raw)` decode `(msg, tag) := (undelimit raw, dropDelimited raw)`,
  return `[false]` without latching `won` when `msg.length ≠ M.msgLen n`, and return `[true]` (by
  `M.verify_sign`) without latching `won` when `(msg, tag) ∈ log`. -/
def SUFCMAVq (M : MACScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (M.sufCmaVqGame adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encFinEnum Unit))

/-- `SUFCMAVq` security gives negligible `sufCmaVqGame` winning probability for every oracle-PPT
`VqForger`. -/
theorem SUFCMAVq.negligible {M : MACScheme} (h : M.SUFCMAVq)
    (adversary : VqForger) (hadversary : IsOraclePPT (encFinEnum Unit) adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (M.sufCmaVqGame adversary n))) :=
  Game.Indistinguishable.negligible_succProbability h adversary hadversary

/-- Establish `SUFCMAVq` security by bounding every oracle-PPT `VqForger`'s winning probability. -/
theorem SUFCMAVq.of_negligible {M : MACScheme}
    (h : ∀ adversary, IsOraclePPT (encFinEnum Unit) adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (M.sufCmaVqGame adversary n)))) :
    M.SUFCMAVq :=
  Game.Indistinguishable.of_negligible_succProbability h

/-- At each security parameter `n`, `M.sufCmaVqGame adversary n` has the exact Boolean law of
`vqForgeExperiment` with `PK = Unit`, policy `(Signer.ofSign M.sign).restrict (·.length == M.msgLen
n)`, and verifier `fun () sk msg tag => (msg.length == M.msgLen n) && M.verify sk msg tag`. -/
theorem sufCmaVqGame_eq_vqForgeExperiment (M : MACScheme) (adversary : VqForger) (n : ℕ) :
    ProbComp.eval (M.sufCmaVqGame adversary n) =
      ProbComp.eval
        (vqForgeExperiment (((), ·) <$> M.keyGen n)
          ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n))
          (fun () sk msg tag => (msg.length == M.msgLen n) && M.verify sk msg tag)
          (fun () => adversary.toTyped n [])) := by
  simp only [sufCmaVqGame, vqForgeExperimentWithFreshness, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun sk _ => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_runState]
  dsimp only [VqForger.toTyped]
  rw [ProbOracleComp.runWith_interpret_sumHandler]
  conv_rhs =>
    rw [show (fun x : Unit × VqOracleState (List Bool) (List Bool) => PMF.pure x.2.won) =
        (fun x : Unit × VqOracleState (List Bool) (List Bool) => PMF.pure x.2.won) ∘
          (fun (a, s') => (a, VqOracleState.mk s'.log.reverse s'.won)) from rfl,
      ← PMF.bind_map]
  congr 1
  refine (ProbOracleComp.runWith_map_state _ _
    (fun st : VqOracleState (List Bool) (List Bool) =>
      ({ log := st.log.reverse, won := st.won } : VqOracleState (List Bool) (List Bool)))
    (fun ⟨b, raw⟩ st => by
      dsimp only [sufCmaVqOracle, vqOracle, vqOracleWithFreshness, StateT.run]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_query,
          ProbOracleComp.logOracle, Signer.restrict, Signer.ofSign]
        by_cases hlen : raw.length = M.msgLen n
        · simp [hlen, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
        · simp [beq_eq_false_iff_ne.mpr hlen, show (default : List Bool) = [] from rfl]
      · simp [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, freshPair])
    (adversary n []) ⟨[], false⟩).symm

/-- The word-level fresh-message verification game of [BonehShoup2023], Version 0.6,
Exercise 6.7 (printed p. 248). Run `adversary n []` using the typed query adapter and
length-restricted signing and verification of `sufCmaVqGame`. Verification replies are
total, including on pairs the source's Attack Game 6.2 excludes. A valid query wins only
if its message is absent from the signing log at the time of verification. -/
@[expose] noncomputable def eufCmaVqGame (M : MACScheme) (adversary : VqForger) (n : ℕ) :
    ProbComp Bool :=
  vqForgeExperimentWithFreshness (((), ·) <$> M.keyGen n)
    ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n))
    (fun () sk msg tag => (msg.length == M.msgLen n) && M.verify sk msg tag)
    freshMessage (fun () => adversary.toTyped n [])

/-- The same word adversary wins at most as often with message freshness as with pair
freshness. Both games give total verification replies. This compares win probabilities
for the two models and uses no restriction on the adversary's query budget. -/
theorem succProbability_eufCmaVqGame_le_sufCmaVqGame (M : MACScheme)
    (adversary : VqForger) (n : ℕ) :
    Game.succProbability (M.eufCmaVqGame adversary n).eval ≤
      Game.succProbability (M.sufCmaVqGame adversary n).eval := by
  rw [eufCmaVqGame, M.sufCmaVqGame_eq_vqForgeExperiment]
  exact succProbability_vqForgeExperimentWithFreshness_mono
    (fresh := freshMessage) (fresh' := freshPair)
    (fun _ _ _ h => freshPair_of_freshMessage h) (fun () => adversary.toTyped n [])

/-- An adversary making `0` verification queries at security parameter `n` wins `sufCmaVqGame` with
probability `0`. -/
theorem succProbability_sufCmaVqGame_zero (M : MACScheme) {adversary : VqForger} {n : ℕ}
    (hQv : IsWordVerificationQueryBounded (adversary n []) 0) :
    Game.succProbability (ProbComp.eval (M.sufCmaVqGame adversary n)) = 0 := by
  rw [M.sufCmaVqGame_eq_vqForgeExperiment]
  exact succProbability_vqForgeExperiment_zero _ _ _ fun () =>
    adversary.isVerificationQueryBounded_toTyped hQv

end MACScheme

/-! ### Direction 1: `SUFCMAVq` implies `SUFCMA` (`sufToVqForger`) -/

namespace MACScheme

private theorem signer_restrict_tagBound (M : MACScheme) {tagBound : ℕ → ℕ} {n : ℕ}
    (htagBound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ msg, msg.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ tagBound n)
    (pk : Unit) (sk : List Bool)
    (hkeys : (pk, sk) ∈ (ProbComp.eval (((), ·) <$> M.keyGen n)).support)
    (log : List (List Bool × List Bool)) (msg : List Bool) (prog : ProbComp (List Bool))
    (hprog : ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)) sk log msg = some prog)
    (tag : List Bool) (htag : tag ∈ (ProbComp.eval prog).support) :
    tag.length ≤ tagBound n := by
  simp only [ProbComp.eval_map, PMF.mem_support_map_iff, Prod.mk.injEq, true_and] at hkeys
  obtain ⟨sk, hsk, rfl⟩ := hkeys
  simp only [Signer.restrict_apply, Signer.ofSign_apply] at hprog
  split_ifs at hprog with hlen
  exact htagBound sk hsk msg (beq_iff_eq.mp hlen) tag (Option.some.inj hprog ▸ htag)

/-- When `tagBound n` upper-bounds honest tag lengths on `M.msgLen n`-bit messages, running
`sufToVqForger tagBound adversary` in `M.sufCmaVqGame` has the exact Boolean law of
`M.sufCmaGame adversary n` (and of `vqForgeExperiment ... (forgerToVq ...)`). -/
theorem eval_sufCmaVqGame_sufToVqForger (M : MACScheme) {tagBound : ℕ → ℕ} {n : ℕ}
    (htagBound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ msg, msg.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ tagBound n)
    (adversary : Forger) :
    ProbComp.eval (M.sufCmaVqGame (sufToVqForger tagBound adversary) n) =
      ProbComp.eval (M.sufCmaGame adversary n) := by
  rw [M.sufCmaVqGame_eq_vqForgeExperiment, M.sufCmaGame_eq_forgeExperiment]
  exact eval_vqForgeExperimentWithFreshness_sufToVqForgerOn _ _ _ _ (fun _ => [])
    (M.signer_restrict_tagBound htagBound) adversary

/-- With honest signing replies within `tagBound n`, submitting the ordinary forger's
final candidate as its sole verification query preserves the fresh-message win law.
The word adapter is certified by `isOraclePPT_sufToVqForger`. -/
theorem eval_eufCmaVqGame_sufToVqForger (M : MACScheme) {tagBound : ℕ → ℕ} {n : ℕ}
    (htagBound : ∀ sk ∈ (M.keyGen n).eval.support,
      ∀ msg, msg.length = M.msgLen n →
      ∀ tag ∈ (M.sign sk msg).eval.support, tag.length ≤ tagBound n)
    (adversary : Forger) :
    (M.eufCmaVqGame (sufToVqForger tagBound adversary) n).eval =
      (M.eufCmaGame adversary n).eval := by
  rw [eufCmaVqGame, M.eufCmaGame_eq_forgeExperiment]
  exact eval_vqForgeExperimentWithFreshness_sufToVqForgerOn _ _ _ _ (fun _ => [])
    (M.signer_restrict_tagBound htagBound) adversary

/-- Attack Game 6.2 security (`SUFCMAVq`) implies standard strong unforgeability (`SUFCMA`). -/
theorem SUFCMAVq.sufCma {M : MACScheme} (h : M.SUFCMAVq) : M.SUFCMA := by
  obtain ⟨tagBound, htagPoly, htagValid⟩ := M.exists_tag_length_bound_of_length_eq
  refine SUFCMA.of_negligible fun adversary hadversary =>
    (h.negligible (sufToVqForger tagBound adversary)
      (isOraclePPT_sufToVqForger htagPoly hadversary)).congr fun n =>
        congrArg Game.succProbability (M.eval_sufCmaVqGame_sufToVqForger (htagValid n) adversary)

/-! ### Direction 2: Theorem 6.1 (`SUFCMA` implies `SUFCMAVq`, `vqToSufForger`) -/

/-- Uniform Attack Game 6.2 to Attack Game 6.1 reduction ([BonehShoup2023], Section 6.2, Theorem
6.1, pp. 221–223): sample a target verification-query index `j` via
`ProbComp.sampleModIndex (width n) (Qv n)`, simulate `adversary n []`, and output the captured
`(msg, tag)` candidate. -/
noncomputable def vqToSufForger (M : MACScheme) (tagBound width Qv : ℕ → ℕ)
    (adversary : VqForger) : Forger :=
  wordVqToForger (fun n msg => msg.length == M.msgLen n) (fun n _ => tagBound n) width Qv false
    adversary

/-- `M.vqToSufForger tagBound width Qv adversary` preserves uniform strict oracle-PPT admissibility
(`IsOraclePPT`) whenever `tagBound`, `width`, and `Qv` are computable in polynomial time in unary
and `adversary` is oracle-PPT. -/
theorem isOraclePPT_vqToSufForger (M : MACScheme) {tagBound width Qv : ℕ → ℕ}
    (htagBound : ComputableInPolyTime tagBound encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hQv : ComputableInPolyTime Qv encUnary encUnary)
    {adversary : VqForger} (hadversary : IsOraclePPT (encFinEnum Unit) adversary) :
    IsOraclePPT (encProd encBits encBits) (M.vqToSufForger tagBound width Qv adversary) := by
  have hmsgLen := M.msgLen_polyTime
  exact isOraclePPT_wordVqToForger (by fun_prop)
    (htagBound.comp' (ComputableInPolyTime.fst encUnary encUnary)) hwidth hQv false hadversary

/-- `M.vqToSufForger` makes at most `Q_s` signing queries whenever `adversary n []` makes at most
`Q_s` signing queries. -/
theorem isQueryBounded_vqToSufForger (M : MACScheme) (tagBound width Qv : ℕ → ℕ)
    {adversary : VqForger} {n Q_s : ℕ}
    (hs : IsWordSigningQueryBounded (adversary n []) Q_s) :
    (M.vqToSufForger tagBound width Qv adversary n []).IsQueryBounded Q_s :=
  isQueryBounded_wordVqToForger _ _ _ _ false hs

/-- Equality witness linking `M.vqToSufForger` in `M.sufCmaGame` to the finite planted-query
reduction `vqToForgerOn` in `forgeExperiment`. -/
theorem eval_sufCmaGame_vqToSufForger_eq_forgeExperiment (M : MACScheme)
    {tagBound : ℕ → ℕ} (width Qv : ℕ → ℕ) {n : ℕ}
    (htagBound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ msg, msg.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ tagBound n)
    (adversary : VqForger) :
    ProbComp.eval (M.sufCmaGame (M.vqToSufForger tagBound width Qv adversary) n) =
      ProbComp.eval
        (forgeExperiment (((), ·) <$> M.keyGen n)
          ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n))
          (fun () sk msg tag => (msg.length == M.msgLen n) && M.verify sk msg tag)
          freshPair
          (vqToForgerOn (fun _ msg => msg.length == M.msgLen n)
            (ProbComp.sampleModIndex (width n) (Qv n))
            (fun () => adversary.toTyped n []))) := by
  simp only [sufCmaGame, forgeExperiment, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_
  have hrun := eval_wordVqToForger_run_eq (fun n msg => msg.length == M.msgLen n)
    (fun n _ => tagBound n) width Qv false adversary n []
    ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n) sk)
    (M.signingPairOracle n sk)
    (fun ⟨⟨⟩, msg⟩ extLog => by
      by_cases hmsg : msg.length = M.msgLen n
      · simp [signingPairOracle, signingPairOracleOn, ProbOracleComp.logOracle,
          Signer.restrict_apply, Signer.ofSign_apply, hmsg, ProbComp.eval_map,
          PMF.map_comp, Function.comp_def, List.reverse_append]
      · simp [signingPairOracle, signingPairOracleOn, ProbOracleComp.logOracle,
          Signer.restrict_apply, hmsg, ProbComp.eval_pure]
        rfl)
    (fun _ m prog hprog tag htag => by
      by_cases hmsg : m.length = M.msgLen n
      · simp only [Signer.restrict_apply, Signer.ofSign_apply, hmsg, beq_self_eq_true, ↓reduceIte,
          Option.some.injEq] at hprog
        exact htagBound sk hsk m hmsg tag (hprog.symm ▸ htag)
      · simp [Signer.restrict_apply, beq_eq_false_iff_ne.mpr hmsg] at hprog)
  dsimp only [vqToSufForger]
  rw [hrun, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨m, t⟩, extLog⟩ _ => ?_
  simp only [Function.comp_def, freshPair, List.contains_eq_mem, List.mem_reverse, decide_not,
    Bool.and_assoc]
  rw [Bool.and_comm (!decide ((m, t) ∈ extLog)) (M.verify sk m t)]

private theorem signer_restrict_admit (M : MACScheme) (n : ℕ)
    (keys : Unit × List Bool) (_ : keys ∈ (ProbComp.eval (((), ·) <$> M.keyGen n)).support)
    (log : List (List Bool × List Bool)) (msg : List Bool) :
    (((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)) keys.2 log msg).isSome =
      (msg.length == M.msgLen n) := by
  by_cases h : msg.length = M.msgLen n <;> simp [Signer.restrict_apply, Signer.ofSign_apply, h]

private theorem signer_restrict_verify (M : MACScheme) (n : ℕ)
    (keys : Unit × List Bool) (hkeys : keys ∈ (ProbComp.eval (((), ·) <$> M.keyGen n)).support)
    (log : List (List Bool × List Bool)) (msg : List Bool)
    (program : ProbComp (List Bool))
    (hprog : ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)) keys.2 log msg =
      some program)
    (tag : List Bool) (htag : tag ∈ (ProbComp.eval program).support) :
    ((msg.length == M.msgLen n) && M.verify keys.2 msg tag) = true := by
  simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hkeys
  obtain ⟨sk, hsk, rfl⟩ := hkeys
  simp only [Signer.restrict_apply, Signer.ofSign_apply] at hprog
  split_ifs at hprog with hlen
  obtain rfl := Option.some.inj hprog
  simp [hlen, M.verify_sign n sk hsk msg (beq_iff_eq.mp hlen) tag htag]

/-- If each in-domain message has at most one valid tag under a sampled key at `n`,
the pair-fresh and message-fresh word verification games have the same win distribution.
An accepted tag then agrees with every tag returned earlier for its message. -/
theorem eval_sufCmaVqGame_eq_eufCmaVqGame_of_unique_tag (M : MACScheme)
    (adversary : VqForger) (n : ℕ)
    (huniq : ∀ sk ∈ (M.keyGen n).eval.support, ∀ msg, msg.length = M.msgLen n →
      ∀ tag tag', M.verify sk msg tag = true → M.verify sk msg tag' = true → tag = tag') :
    (M.sufCmaVqGame adversary n).eval = (M.eufCmaVqGame adversary n).eval := by
  rw [M.sufCmaVqGame_eq_vqForgeExperiment, eufCmaVqGame]
  apply eval_vqForgeExperiment_eq_freshMessage_of_unique
  rintro ⟨⟨⟩, sk⟩ hkeys msg tag htag log program hprog tag' hreply
  have htag' := signer_restrict_verify M n ((), sk) hkeys log msg program hprog tag' hreply
  simp only [ProbComp.eval_map, PMF.mem_support_map_iff, Prod.mk.injEq, true_and] at hkeys
  obtain ⟨sk, hsk, rfl⟩ := hkeys
  simp only [Bool.and_eq_true, beq_iff_eq] at htag htag'
  exact huniq sk hsk msg htag.1 tag' tag htag'.2 htag.2

/-- **Theorem 6.1, quantitative fair-coin loss bound** ([BonehShoup2023], Section 6.2, Theorem 6.1,
pp. 221–223): when `tagBound n` bounds honest tag lengths on `M.msgLen n`-bit messages and
`adversary n []` makes at most `Qv n` verification queries, `M.sufCmaVqGame adversary n` succeeds
with probability at most `Qv n` times the `sufCmaGame` success probability of
`M.vqToSufForger tagBound width Qv adversary`, plus the fair-coin residue bias
`Qv n / 2 ^ width n`. -/
theorem succProbability_sufCmaVqGame_le_mul_add (M : MACScheme)
    {tagBound : ℕ → ℕ} (width Qv : ℕ → ℕ) {adversary : VqForger} {n : ℕ}
    (htagBound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ msg, msg.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ tagBound n)
    (hQv : IsWordVerificationQueryBounded (adversary n []) (Qv n)) :
    Game.succProbability (ProbComp.eval (M.sufCmaVqGame adversary n)) ≤
      Qv n * Game.succProbability
          (ProbComp.eval (M.sufCmaGame (M.vqToSufForger tagBound width Qv adversary) n)) +
        Qv n / 2 ^ width n := by
  simp only [Game.succProbability, ← ENNReal.coe_le_coe]
  push_cast [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ENNReal.coe_div (pow_ne_zero _ two_ne_zero)]
  rw [M.sufCmaVqGame_eq_vqForgeExperiment,
    M.eval_sufCmaGame_vqToSufForger_eq_forgeExperiment width Qv htagBound]
  exact eval_vqForgeExperiment_le_mul_sampleModIndex_add _ _ _ _
    (M.signer_restrict_admit n) (M.signer_restrict_verify n) (width n) (Qv n)
    (fun () => adversary.isVerificationQueryBounded_toTyped hQv)

/-- **Theorem 6.1, exact dyadic loss bound** ([BonehShoup2023], Section 6.2, Theorem 6.1,
pp. 221–223): proves the textbook bound `≤ Qv n * succProbability (M.sufCmaGame ...)` with no
additive error term when `Qv n = 0` (where `0` verification queries give winning probability `0`
via `M.succProbability_sufCmaVqGame_zero`) or when `Qv n` divides `2 ^ width n` (for instance a
power of two at most `2 ^ width n`, where `0 < Qv n` and
`ProbComp.sampleModIndex (width n) (Qv n)` is uniform below `Qv n`). -/
theorem succProbability_sufCmaVqGame_le_mul (M : MACScheme)
    {tagBound : ℕ → ℕ} (width Qv : ℕ → ℕ) {adversary : VqForger} {n : ℕ}
    (htagBound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ msg, msg.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ tagBound n)
    (hdvd : Qv n = 0 ∨ Qv n ∣ 2 ^ width n)
    (hQv : IsWordVerificationQueryBounded (adversary n []) (Qv n)) :
    Game.succProbability (ProbComp.eval (M.sufCmaVqGame adversary n)) ≤
      Qv n * Game.succProbability
        (ProbComp.eval (M.sufCmaGame (M.vqToSufForger tagBound width Qv adversary) n)) := by
  simp only [Game.succProbability, ← ENNReal.toNNReal_natCast, ← ENNReal.toNNReal_mul]
  refine ENNReal.toNNReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) ?_
  rw [M.sufCmaVqGame_eq_vqForgeExperiment,
    M.eval_sufCmaGame_vqToSufForger_eq_forgeExperiment width Qv htagBound]
  exact eval_vqForgeExperiment_le_mul_sampleModIndex_of_dvd _ _ _ _
    (M.signer_restrict_admit n) (M.signer_restrict_verify n) (width n) (Qv n) hdvd
    (fun () => adversary.isVerificationQueryBounded_toTyped hQv)

/-- **Verification queries do not weaken a strong MAC** ([BonehShoup2023], Section 6.2, Theorem 6.1,
pp. 221–223): every `SUFCMA`-secure `MACScheme` is `SUFCMAVq`-secure. -/
theorem SUFCMA.sufCmaVq {M : MACScheme} (h : M.SUFCMA) : M.SUFCMAVq := by
  obtain ⟨tagBound, htagPoly, htagValid⟩ := M.exists_tag_length_bound_of_length_eq
  apply SUFCMAVq.of_negligible
  intro adversary hadversary
  obtain ⟨cq, dq, hqbounds⟩ := hadversary.query_bounds
  let Qv : ℕ → ℕ := fun n => cq * (n + 2) ^ dq
  have hforger := h.negligible
    (M.vqToSufForger tagBound (fun n => n) Qv adversary)
    (M.isOraclePPT_vqToSufForger htagPoly .id' (by fun_prop) hadversary)
  have hbound (n : ℕ) :=
    M.succProbability_sufCmaVqGame_le_mul_add (fun m => m) Qv (htagValid n)
      (IsWordVerificationQueryBounded.of_isQueryBounded (by simpa [Qv] using (hqbounds n []).1))
  dsimp only [Qv] at hforger hbound
  negligible using hbound

/-- **Equivalence of MAC security with and without verification queries** ([BonehShoup2023],
Section 6.2, Theorem 6.1, pp. 221–223): for every `MACScheme`, strong unforgeability with
verification queries (`SUFCMAVq`, Attack Game 6.2) is equivalent to strong unforgeability without
verification queries (`SUFCMA`, Attack Game 6.1). -/
theorem sufCmaVq_iff_sufCma (M : MACScheme) : M.SUFCMAVq ↔ M.SUFCMA :=
  ⟨SUFCMAVq.sufCma, SUFCMA.sufCmaVq⟩

end MACScheme

/-! ### Exercise 6.2: `prfMAC` security with verification queries (`vqMacToPrfDistinguisher`) -/

private def vqMacToPrfStep (n : ℕ) (request : Bool × List Bool) :
    StateT (VqOracleState (List Bool) (List Bool)) (FunctionOracleComp Unit) (List Bool) :=
  fun st =>
    if request.1 then
      let msg := undelimit request.2
      let tag := dropDelimited request.2
      if (msg.length == n) && (tag.length == n) then
        if st.log.contains (msg, tag) then
          pure ([true], st)
        else
          (fun realTag =>
            let ok := realTag == tag
            ([ok], ⟨st.log, st.won || ok⟩)) <$>
            (List.take n <$> ProbOracleComp.query ((), msg))
      else
        pure ([false], st)
    else
      if request.2.length == n then
        (fun tag => (tag, ⟨(request.2, tag) :: st.log, st.won⟩)) <$>
          (List.take n <$> ProbOracleComp.query ((), request.2))
      else
        pure ([], st)

/-- Direct oracle reduction turning a `VqForger` against `prfMAC family` into a PRF
`OracleDistinguisher` ([BonehShoup2023], Section 6.14, Exercise 6.2, p. 246): forwards `n`-bit
signing queries `(false, msg)` and fresh `(n, n)`-bit verification queries `(true, raw)` directly to
the PRF oracle (truncating replies to `n` bits), answers replayed `(msg, tag) ∈ log` pairs with
`[true]` and wrong-length requests with `[]` / `[false]` locally, and outputs `won`. -/
def vqMacToPrfDistinguisher (adversary : VqForger) : OracleDistinguisher :=
  fun n _ => do
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (vqMacToPrfStep n))
      (adversary n [])).run ⟨[], false⟩
    return out.2.won

/-- `vqMacToPrfDistinguisher` preserves uniform strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_vqMacToPrfDistinguisher {adversary : VqForger}
    (hadversary : IsOraclePPT (encFinEnum Unit) adversary) :
    IsOraclePPT encBool (vqMacToPrfDistinguisher adversary) := by
  have _ : IsOraclePPTOn (encProd encUnary encBits)
      (encProd (encFinEnum Unit) encVqState)
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (vqMacToPrfStep caller.1))
          (adversary caller.1 [])).run ⟨[], false⟩) := by
    apply hadversary.run_interpret_preprocess_open
      (operationEncoding := encBool)
      (stateEncoding := encVqState)
      (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
      (initial := fun _ => ⟨[], false⟩)
      (resources := fun caller query => 8 * caller.1 + 8 * query.length + 12)
      (by realize_ppt)
      (by
        simp only [vqMacToPrfStep, List.contains_eq_mem]
        realize_ppt)
      (by realize_ppt)
      (fun _ _ => True) (fun _ => trivial) (by realize_ppt)
    intro caller request st _ result hresult
    dsimp only [vqMacToPrfStep] at hresult
    split_ifs at hresult
    any_goals
      rw [OracleComp.eq_of_mem_supportWith_pure hresult]
      exact ⟨trivial, by simp, by lia⟩
    · obtain ⟨_, htag, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
      obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp htag
      refine ⟨trivial, by simp, ?_⟩
      enc_len [encVqState_apply, encVqStateFields]
    · obtain ⟨tag, htag, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
      obtain ⟨rawTag, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp htag
      have htake := List.length_take_le caller.1 rawTag
      refine ⟨trivial, htake.trans (by lia), ?_⟩
      enc_len [encVqState_apply, encVqStateFields]
  realize_ppt [vqMacToPrfDistinguisher]

/-- `vqMacToPrfDistinguisher` queries the external PRF oracle only on `n`-bit signing messages and
`(n, n)`-bit verification pairs, so its PRF query count is bounded by any budget `Q` on those
well-formed requests. -/
theorem isQueryBounded_vqMacToPrfDistinguisher_of_wellFormed {adversary : VqForger} {n Q : ℕ}
    (h : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) fun req : Bool × List Bool =>
        if req.1 then
          if (undelimit req.2).length == n && (dropDelimited req.2).length == n then 1 else 0
        else
          if req.2.length == n then 1 else 0)
      (adversary n []) Q) :
    (vqMacToPrfDistinguisher adversary n []).IsQueryBounded Q := by
  unfold vqMacToPrfDistinguisher
  refine ((OracleComp.IsCostBounded.run_interpret (fun q s => ?_) h
    (⟨[], false⟩ : VqOracleState (List Bool) (List Bool))).bind
      fun _ => .pure _ 0).mono (by omega)
  rcases q with k | ⟨b, raw⟩
  · exact ((ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin k)).bind
      fun a => .pure (a, s) 0).mono (by omega)
  · dsimp only [OracleComp.sumHandler, vqMacToPrfStep, StateT.run, Sum.elim_inr]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
      first
      | exact .pure _ _
      | exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))

/-- `vqMacToPrfDistinguisher` makes at most `Q_s + Q_v` PRF queries when `adversary n []` makes at
most `Q_s` signing queries and at most `Q_v` verification queries. -/
theorem isQueryBounded_vqMacToPrfDistinguisher {adversary : VqForger} {n Q_s Q_v : ℕ}
    (hs : IsWordSigningQueryBounded (adversary n []) Q_s)
    (hv : IsWordVerificationQueryBounded (adversary n []) Q_v) :
    (vqMacToPrfDistinguisher adversary n []).IsQueryBounded (Q_s + Q_v) := by
  refine isQueryBounded_vqMacToPrfDistinguisher_of_wellFormed
    ((IsQueryBounded.of_word_signing_and_verification hs hv).of_le fun
      | .inl _ => by simp
      | .inr ⟨b, _⟩ => by cases b <;> dsimp only [Sum.elim_inr] <;> split_ifs <;> omega)

private def toBitStringVqStep (n : ℕ) (req : Bool × List Bool) :
    ProbOracleComp (forgeVqSpec (BitString n) (BitString n)) (List Bool) :=
  if req.1 then
    let msg := undelimit req.2
    let tag := dropDelimited req.2
    if (msg.length == n) && (tag.length == n) then
      (fun ok : Bool => [ok]) <$>
        ProbOracleComp.query (spec := forgeVqSpec (BitString n) (BitString n))
          (Sum.inr (BitString.ofList n msg, BitString.ofList n tag))
    else
      pure [false]
  else
    if req.2.length == n then
      List.ofFn <$>
        ProbOracleComp.query (spec := forgeVqSpec (BitString n) (BitString n))
          (Sum.inl (BitString.ofList n req.2))
    else
      pure []

private def toBitStringVq (n : ℕ) (prog : FunctionOracleComp Bool Unit) :
    ProbOracleComp (forgeVqSpec (BitString n) (BitString n)) Unit :=
  OracleComp.interpret
    (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
      (toBitStringVqStep n))
    prog

private theorem isVerificationQueryBounded_toBitStringVq {n Q_v : ℕ}
    {prog : FunctionOracleComp Bool Unit} (h : IsWordVerificationQueryBounded prog Q_v) :
    IsVerificationQueryBounded (toBitStringVq n prog) Q_v := by
  unfold IsVerificationQueryBounded toBitStringVq
  refine h.interpret fun q => ?_
  rcases q with k | ⟨b, raw⟩
  · exact ProbOracleComp.isCostBounded_sample _ (ProbComp.unifFin k)
  · cases b <;> dsimp only [OracleComp.sumHandler, toBitStringVqStep] <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
      first
      | exact .pure _ _
      | rw [map_eq_bind_pure_comp]
        exact ((ProbOracleComp.isCostBounded_query _ _).bind fun _ => .pure _ 0).mono (by simp)

private theorem eval_interpret_pure_eq_runWith {Op β : Type} {spec : Op → Type}
    (ans : (q : Op) → spec q) (M : ProbOracleComp spec β) :
    ProbComp.eval (OracleComp.interpret
      (OracleComp.sumHandler ProbComp.unifFin fun q => pure (ans q)) M) =
    (ProbOracleComp.runWith (fun q (u : Unit) => (PMF.pure (ans q)).map (·, u)) M ()).map
      Prod.fst := by
  rw [ProbOracleComp.eval_interpret, ProbOracleComp.runWith_readOnly, PMF.map_comp]
  simp only [ProbComp.eval_pure, ← OracleComp.evalWith_eq_interpret]
  exact (PMF.map_id _).symm

private def bitStringVqState (n : ℕ) (rev : Bool)
    (st : VqOracleState (BitString n) (BitString n)) :
    VqOracleState (List Bool) (List Bool) :=
  let log := st.log.map fun p => (List.ofFn p.1, List.ofFn p.2)
  ⟨if rev then log.reverse else log, st.won⟩

private theorem mem_bitStringVqState_log_iff {n : ℕ} (rev : Bool)
    (st : VqOracleState (BitString n) (BitString n)) {msg tag : List Bool}
    (hmsg : msg.length = n) (htag : tag.length = n) :
    (BitString.ofList n msg, BitString.ofList n tag) ∈ st.log ↔
      (msg, tag) ∈ (bitStringVqState n rev st).log := by
  have hinj : Function.Injective (fun p : BitString n × BitString n =>
      (List.ofFn p.1, List.ofFn p.2)) := fun _ _ h =>
    Prod.ext (List.ofFn_injective (Prod.mk.inj h).1) (List.ofFn_injective (Prod.mk.inj h).2)
  have hmem := (List.mem_map_of_injective (l := st.log) hinj
    (a := (BitString.ofList n msg, BitString.ofList n tag))).symm
  cases rev <;>
    simpa only [bitStringVqState, Bool.false_eq_true, ↓reduceIte, List.mem_reverse,
      BitString.ofFn_ofList hmsg, BitString.ofFn_ofList htag] using hmem

private theorem eval_adapt_vqMacToPrfDistinguisher_run_pure (adversary : VqForger) (n : ℕ)
    (table : BitString n → BitString n) :
    ProbComp.eval
        (((OracleCodec.bitString n).adapt (vqMacToPrfDistinguisher adversary n [])).run
          fun x => pure (table x)) =
      ProbComp.eval
        ((vqMacToPrfAdversary (fun _ => toBitStringVq n (adversary n []))).run
          fun x => pure (table x)) := by
  rw [OracleCodec.run_adapt, functionOracle_bitString]
  let oTyped : (q : BitString n ⊕ (BitString n × BitString n)) →
      StateT (VqOracleState (BitString n) (BitString n)) PMF
        (forgeVqSpec (BitString n) (BitString n) q)
    | .inl m => fun st => PMF.pure (table m, ⟨st.log ++ [(m, table m)], st.won⟩)
    | .inr (m, t) => fun st =>
      if (m, t) ∈ st.log then PMF.pure (true, st)
      else
        let ok := decide (table m = t)
        PMF.pure (ok, ⟨st.log, st.won || ok⟩)
  let oWord : Bool × List Bool →
      StateT (VqOracleState (BitString n) (BitString n)) PMF (List Bool) :=
    fun req st => ProbOracleComp.runWith oTyped (toBitStringVqStep n req) st
  have hword :
      ProbComp.eval ((vqMacToPrfDistinguisher adversary n []).run
        fun request => pure (randomFunctionOracle n table request.2)) =
      (ProbOracleComp.runWith oWord (adversary n []) ⟨[], false⟩).bind
        (fun x => PMF.pure x.2.won) := by
    simp only [vqMacToPrfDistinguisher, ProbOracleComp.run, OracleComp.interpret_bind,
      OracleComp.interpret_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      eval_interpret_pure_eq_runWith]
    have hsim := ProbOracleComp.runWith_run_interpret_map (vqMacToPrfStep n)
      (fun r (u : Unit) => (PMF.pure (randomFunctionOracle n table r.2)).map (·, u))
      oWord (bitStringVqState n true) (fun _ => ()) (fun ⟨b, raw⟩ st => by
        dsimp only [oWord, oTyped, toBitStringVqStep, vqMacToPrfStep, StateT.run]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hmsg : raw.length = n
          · simp [hmsg, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.pure_map,
              randomFunctionOracle, List.take_of_length_le (List.length_ofFn).le,
              BitString.ofFn_ofList hmsg, bitStringVqState]
          · simp [beq_eq_false_iff_ne.mpr hmsg]
        · simp only [↓reduceIte]
          by_cases hmsg : (undelimit raw).length = n
          · by_cases htag : (dropDelimited raw).length = n
            · have hmem_iff := mem_bitStringVqState_log_iff true st hmsg htag
              by_cases hmem : (BitString.ofList n (undelimit raw),
                  BitString.ofList n (dropDelimited raw)) ∈ st.log
              · have hcont : (bitStringVqState n true st).log.contains
                    (undelimit raw, dropDelimited raw) = true :=
                  List.contains_iff_mem.mpr (hmem_iff.mp hmem)
                simp only [hmsg, htag, beq_self_eq_true, Bool.and_self, ↓reduceIte]
                rw [hcont]
                simp only [↓reduceIte, hmem, ProbOracleComp.runWith_pure,
                  ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.pure_map,
                  Prod.map_apply, id_eq, bitStringVqState]
              · have hcont : (bitStringVqState n true st).log.contains
                    (undelimit raw, dropDelimited raw) = false :=
                  Bool.eq_false_iff.mpr (mt (hmem_iff.mpr ∘ List.contains_iff_mem.mp) hmem)
                have hbeq : (List.ofFn (table (BitString.ofList n (undelimit raw))) ==
                    dropDelimited raw) =
                  decide (table (BitString.ofList n (undelimit raw)) =
                    BitString.ofList n (dropDelimited raw)) := by
                  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq,
                    ← List.ofFn_injective.eq_iff, BitString.ofFn_ofList htag]
                simp only [hmsg, htag, beq_self_eq_true, Bool.and_self, ↓reduceIte]
                rw [hcont]
                simp only [Bool.false_eq_true, ↓reduceIte, hmsg, hmem, Functor.map_map,
                  ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.pure_map,
                  Prod.map_apply, id_eq, randomFunctionOracle,
                  List.take_of_length_le (List.length_ofFn).le, hbeq, bitStringVqState]
            · simp [hmsg, beq_eq_false_iff_ne.mpr htag]
          · simp [beq_eq_false_iff_ne.mpr hmsg]) (adversary n []) ⟨[], false⟩
    simp only [bitStringVqState, List.map_nil, List.reverse_nil, ↓reduceIte] at hsim
    rw [hsim]
    simp only [PMF.map_comp, PMF.bind_map, Function.comp_def]
  have htyped :
      ProbComp.eval ((vqMacToPrfAdversary (fun _ => toBitStringVq n (adversary n []))).run
        fun x => pure (table x)) =
      (ProbOracleComp.runWith oWord (adversary n []) ⟨[], false⟩).bind
        (fun x => PMF.pure x.2.won) := by
    simp only [vqMacToPrfAdversary, ProbOracleComp.run, OracleComp.interpret_bind,
      OracleComp.interpret_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      eval_interpret_pure_eq_runWith]
    have hsim := ProbOracleComp.runWith_run_interpret_map vqMacToPrfHandler
      (fun x (u : Unit) => (PMF.pure (table x)).map (·, u)) oTyped _root_.id
      (fun _ => ()) (fun
        | .inl m, st => by
          simp [oTyped, vqMacToPrfHandler, StateT.run, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query, PMF.pure_map]
        | .inr (m, t), st => by
          by_cases hmem : (m, t) ∈ st.log <;>
            simp [oTyped, vqMacToPrfHandler, StateT.run, hmem, ProbOracleComp.runWith_pure,
              ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.pure_map])
      (toBitStringVq n (adversary n [])) ⟨[], false⟩
    dsimp only [_root_.id] at hsim
    rw [hsim]
    dsimp only [toBitStringVq, oWord]
    simp only [PMF.map_comp, PMF.bind_map, Function.comp_def,
      ProbOracleComp.runWith_interpret_sumHandler]
  rw [hword, htyped]

private theorem eval_sufCmaVqGame_prfMAC_eq_vqForgeExperiment
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : VqForger) (n : ℕ) :
    ProbComp.eval ((prfMAC family hpoly).sufCmaVqGame adversary n) =
      ProbComp.eval
        (vqForgeExperiment (((), ·) <$> ProbComp.uniform (BitString n))
          (Signer.ofSign fun k m => pure (PRF.atLevel family n k m))
          (fun _ k m σ => decide (PRF.atLevel family n k m = σ))
          (fun _ => toBitStringVq n (adversary n []))) := by
  simp only [MACScheme.sufCmaVqGame_eq_vqForgeExperiment]
  simp only [vqForgeExperimentWithFreshness, ProbOracleComp.eval_runState, prfMAC, prfMACOver,
    id_eq, ProbComp.eval_uniform, BitString.eval_sampleList, BitString.uniformList, BitString,
    pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun key _ => ?_
  dsimp only [VqForger.toTyped, toBitStringVq]
  rw [ProbOracleComp.runWith_interpret_sumHandler, ProbOracleComp.runWith_interpret_sumHandler]
  conv_rhs =>
    rw [show (fun x : Unit × VqOracleState (BitString n) (BitString n) => PMF.pure x.2.won) =
        (fun x : Unit × VqOracleState (List Bool) (List Bool) => PMF.pure x.2.won) ∘
          (fun (a, s') => (a, bitStringVqState n false s')) from rfl,
      ← PMF.bind_map]
  congr 1
  refine (ProbOracleComp.runWith_map_state _ _ (bitStringVqState n false) (fun ⟨b, raw⟩ st => by
    dsimp only [toBitStringVqStep, vqOracle, vqOracleWithFreshness, StateT.run,
      ProbOracleComp.logOracle, Signer.restrict, Signer.ofSign]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_query]
      by_cases hmsg : raw.length = n
      · have hfamLen : (family (List.ofFn key) raw).length = n :=
          (hlen (List.ofFn key) raw (hmsg.trans List.length_ofFn.symm)).trans List.length_ofFn
        simp [hmsg, prfOracle, PRF.atLevel, BitString.ofFn_ofList hmsg,
          BitString.ofFn_ofList hfamLen, bitStringVqState]
      · simp [beq_eq_false_iff_ne.mpr hmsg, show (default : List Bool) = [] from rfl]
    · simp only [↓reduceIte]
      by_cases hmsg : (undelimit raw).length = n
      · have hfamLen : (family (List.ofFn key) (undelimit raw)).length = n :=
          (hlen (List.ofFn key) (undelimit raw) (hmsg.trans List.length_ofFn.symm)).trans
            List.length_ofFn
        by_cases htag : (dropDelimited raw).length = n
        · have hfresh : decide ((BitString.ofList n (undelimit raw),
                BitString.ofList n (dropDelimited raw)) ∉ st.log) =
              decide ((undelimit raw, dropDelimited raw) ∉ (bitStringVqState n false st).log) :=
            decide_eq_decide.mpr (not_congr (mem_bitStringVqState_log_iff false st hmsg htag))
          have hdec : (family (List.ofFn key) (undelimit raw) == dropDelimited raw) =
              decide (PRF.atLevel family n key (BitString.ofList n (undelimit raw)) =
                BitString.ofList n (dropDelimited raw)) := by
            rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← List.ofFn_injective.eq_iff,
              PRF.atLevel, BitString.ofFn_ofList hmsg, BitString.ofFn_ofList hfamLen,
              BitString.ofFn_ofList htag]
          simp only [hmsg, htag, beq_self_eq_true, Bool.and_self, Bool.true_and, ↓reduceIte,
            ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, freshPair,
            hfresh, hdec, ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, List.length_ofFn]
          simp only [bitStringVqState]
          congr
        · have hne : (family (List.ofFn key) (undelimit raw) == dropDelimited raw) = false :=
            beq_eq_false_iff_ne.mpr (ne_of_apply_ne List.length (hfamLen.trans_ne (Ne.symm htag)))
          simp [hmsg, beq_eq_false_iff_ne.mpr htag, hne, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query]
      · simp [beq_eq_false_iff_ne.mpr hmsg, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query]) (adversary n []) ⟨[], false⟩).symm

/-- Running `vqMacToPrfDistinguisher adversary` in `prfRealGame id family` produces the exact same
Boolean law as `(prfMAC family hpoly).sufCmaVqGame adversary n`. -/
theorem eval_prfRealGame_vqMacToPrfDistinguisher
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : VqForger) (n : ℕ) :
    ProbComp.eval (prfRealGame id family (vqMacToPrfDistinguisher adversary) n) =
      ProbComp.eval ((prfMAC family hpoly).sufCmaVqGame adversary n) := by
  rw [← PRF.eval_realExperiment_atLevel_adapt hlen (vqMacToPrfDistinguisher adversary) n]
  have hrun :
      ProbComp.eval (PRF.realExperiment (PRF.atLevel family n)
        ((OracleCodec.bitString n).adapt (vqMacToPrfDistinguisher adversary n []))) =
        ProbComp.eval (PRF.realExperiment (PRF.atLevel family n)
          (vqMacToPrfAdversary (fun _ => toBitStringVq n (adversary n [])))) := by
    simp only [PRF.realExperiment, ProbComp.eval_bind]
    exact congrArg _ (funext fun key =>
      eval_adapt_vqMacToPrfDistinguisher_run_pure adversary n (PRF.atLevel family n key))
  rw [hrun, eval_realExperiment_vqMacToPrfAdversary,
    ← eval_sufCmaVqGame_prfMAC_eq_vqForgeExperiment hpoly hlen]

private theorem advantage_vqMacToPrfDistinguisher_eq_atLevel
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : VqForger) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (prfRealGame id family (vqMacToPrfDistinguisher adversary) n))
        (ProbComp.eval (prfIdealGame id id (vqMacToPrfDistinguisher adversary) n)) =
      PRF.advantage (PRF.atLevel family n)
        (vqMacToPrfAdversary (fun _ => toBitStringVq n (adversary n []))) := by
  rw [← PRF.advantage_atLevel_adapt hlen (vqMacToPrfDistinguisher adversary) n]
  simp only [PRF.advantage, PRF.realExperiment, PRF.idealExperiment, ProbComp.eval_bind]
  congr 1 <;> exact PMF.bind_congr_on_support _ _ _ fun _ _ =>
    eval_adapt_vqMacToPrfDistinguisher_run_pure adversary n _

/-- **Quantitative PRF-to-SUFCMAVq bound for `prfMAC`** ([BonehShoup2023], Section 6.14, Exercise
6.2, p. 246): for every length-preserving keyed function `family` and every `VqForger` making at
most `Q_v` verification queries at security parameter `n`, the `sufCmaVqGame` winning probability
against `prfMAC family` is at most the PRF distinguishing advantage of
`vqMacToPrfDistinguisher adversary` plus `Q_v / 2 ^ n` (without a `Q_v` factor on the PRF
advantage). -/
theorem succProbability_sufCmaVqGame_prfMAC_le
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair : List Bool × List Bool => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {adversary : VqForger} {n Q_v : ℕ}
    (hQv : IsWordVerificationQueryBounded (adversary n []) Q_v) :
    Game.succProbability (ProbComp.eval ((prfMAC family hpoly).sufCmaVqGame adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family (vqMacToPrfDistinguisher adversary) n))
        (ProbComp.eval (prfIdealGame id id (vqMacToPrfDistinguisher adversary) n)) +
      (Q_v : ℝ≥0) / 2 ^ n := by
  rw [eval_sufCmaVqGame_prfMAC_eq_vqForgeExperiment hpoly hlen,
    advantage_vqMacToPrfDistinguisher_eq_atLevel hlen adversary n]
  refine (succProbability_vqForgeExperiment_prf_le (PRF.atLevel family n) Q_v
    (A := fun _ => toBitStringVq n (adversary n []))
    (isVerificationQueryBounded_toBitStringVq hQv)).trans_eq (congrArg _ ?_)
  simp [BitString]

/-- **Every pseudorandom function yields an `SUFCMAVq`-secure MAC via Exercise 6.2**
([BonehShoup2023], Section 6.14, Exercise 6.2, p. 246): proved directly via
`vqMacToPrfDistinguisher` and `succProbability_sufCmaVqGame_prfMAC_le` without incurring a `Q_v`
factor on the PRF advantage. -/
theorem PseudorandomFunction.sufCmaVq_prfMAC
    {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family) :
    (prfMAC family hprf.polyTime).SUFCMAVq := by
  refine MACScheme.SUFCMAVq.of_negligible fun adversary hadversary => ?_
  obtain ⟨cq, dq, hqbounds⟩ := hadversary.query_bounds
  have hdist := hprf.secure (vqMacToPrfDistinguisher adversary)
    (isOraclePPT_vqMacToPrfDistinguisher hadversary)
  have hbound (n : ℕ) :=
    succProbability_sufCmaVqGame_prfMAC_le (Q_v := cq * (n + 2) ^ dq) hprf.polyTime hprf.length_eq
      (IsWordVerificationQueryBounded.of_isQueryBounded (by simpa using (hqbounds n []).1))
  negligible using hbound

end Cslib.Crypto
