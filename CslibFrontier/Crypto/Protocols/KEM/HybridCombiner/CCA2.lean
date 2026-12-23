/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Pre- and Post-Challenge KEM IND-CCA2 and Computational `C2PRI`

This module formalizes the two component KEM security notions required by the CFRG Hybrid KEM
specification ([ConnollyBarnesGrubbs2026], Sections 6.1.1 and 6.1.2, commit `7f5e2c605c22`) in both
typed (`Cslib.Crypto.KEM`) and word-level (`WordKEM` / `IsPPT` / `IsOraclePPT`) forms, reusing
`cca2Phase1Oracle`, `cca2Phase2Oracle`, `encKEMChallenge`, `decKEMChallenge`, `ccaDecapsOracle`,
`ccaExperiment`, `addMalleableTag`, and `addMalleableTagWord` without parallel definitions:

1. **Full pre- and post-challenge KEM IND-CCA2** ([ConnollyBarnesGrubbs2026], Section 6.1.1;
   [CramerShoup2003], Section 7.1.2): a two-stage adversary `TypedKEMCCA2Adversary` /
   `KEMCCA2Adversary` makes adaptive decapsulation queries before receiving the challenge
   (`phase1`, unrestricted `cca2Phase1Oracle`) and after receiving `(pk, k_b, ct*)` (`phase2`,
   punctured `cca2Phase2Oracle` rejecting `ct*`). Zero phase-1 queries specialize cleanly to
   post-challenge IND-CCA (`ccaExperiment` / `WordKEM.ccaRealGame`), and zero queries in both stages
   specialize to IND-CPA (`KEM.cpaExperiment` / `KEMINDCPA`).
2. **Computational Ciphertext Second-Preimage Resistance (`C2PRI`)** ([ConnollyBarnesGrubbs2026],
   Section 6.1.2): given an honest key pair and encapsulation `(ct*, ss*)`, no efficient adversary
   finds a distinct valid ciphertext `ct' ≠ ct*` decapsulating to `some ss*`. Unlike unconditional
   support-wide binding (which fails for every compressing implicit-rejection KEM such as ML-KEM),
   computational `C2PRI` accommodates compressing implicit-rejection KEMs. Both the leaked-key
   `IsPPTOn` form (`WordKEM.C2PRI`, matching the `LEAK` comparison in Section 6.1.2) and the
   decapsulation-oracle `IsOraclePPTOn` form (`WordKEM.C2PRIOracle`) are provided, with an explicit
   certified reduction `c2priOracleToPlain` proving `WordKEM.C2PRI → WordKEM.C2PRIOracle` for every
   efficient `WordKEM`.

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.TypedKEMCCA2Adversary`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.typedKEMCCA2Phase1Oracle`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.typedKEMCCA2Experiment`: typed pre+post-challenge
  KEM IND-CCA2 adversary, phase-1 oracle, and experiment.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.KEMCCA2Adversary`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.KEMCCA2Adversary.IsPPT`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.KEMCCA2Adversary.IsQueryBounded`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.kemCCA2RealGame`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.kemCCA2IdealGame`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.WordKEM.INDCCA2`: word-level pre+post-challenge
  KEM IND-CCA2 games and asymptotic security predicate.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.isC2PRIWin`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.typedC2PRIExperiment`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.typedC2PRIOracleExperiment`: typed computational
  `C2PRI` winning predicate and experiments.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.C2PRIChallenge`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.encC2PRIChallenge`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.C2PRIOracleChallenge`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.encC2PRIOracleChallenge`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.c2priGame`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.c2priOracleGame`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.WordKEM.C2PRI`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.WordKEM.C2PRIOracle`: word-level computational `C2PRI`
  challenges, games, and asymptotic hardness predicates.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.c2priOracleToPlain`: explicit certified reduction from
  oracle `C2PRI` to leaked-key `C2PRI`.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.eval_typedKEMCCA2Experiment_ofPostChallenge`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.eval_typedKEMCCA2Experiment_ofCPA`: typed zero-query
  specializations to post-challenge IND-CCA and IND-CPA.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.WordKEM.INDCCA2.postChallengeINDCCA`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.WordKEM.INDCCA2.kemINDCPA`: word-level `INDCCA2`
  implies post-challenge IND-CCA and `KEMINDCPA`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPTOn_c2priOracleToPlain`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.WordKEM.C2PRI.toOracle`: certified reduction showing
  `WordKEM.C2PRI` implies `WordKEM.C2PRIOracle` for efficient `WordKEM`s.
* Checked negative witnesses for every game: `typedMalleable_cca2_advantage_ge_half`,
  `not_wordINDCCA2_addMalleableTagWord`, `not_wordINDCCA2_preChallengeLeak`,
  `typedConstKey_c2pri_succProbability_eq_one`, `typedConstKey_c2priOracle_succProbability_eq_one`,
  `not_wordC2PRI_constKey`, and `not_wordC2PRIOracle_constKey`.

## References

* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 6.1.1 and 6.1.2 (commit `7f5e2c605c22`).
* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 7.1.2 (pp. 38–39 of the
  authors' revised manuscript of August 14, 2003).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Section 1: Typed Pre- and Post-Challenge KEM IND-CCA2 -/

section TypedCCA2

variable {PK SK CT K State : Type}

/-- Two-stage adaptive pre- and post-challenge IND-CCA2 adversary against a typed `KEM PK SK CT K`
([ConnollyBarnesGrubbs2026], Section 6.1.1; [CramerShoup2003], Section 7.1.2). -/
structure TypedKEMCCA2Adversary (PK CT K State : Type) where
  /-- Phase 1: given `pk`, make unrestricted decapsulation queries and output a saved state. -/
  phase1 : PK → ProbOracleComp (fun _ : CT => Option K) State
  /-- Phase 2: given the saved state and challenge `(pk, ct*, key)`, make decapsulation queries
  rejecting `ct*` and output a distinguishing bit. -/
  phase2 : State → KEM.Challenge PK CT K → ProbOracleComp (fun _ : CT => Option K) Bool

/-- Unrestricted Phase-1 decapsulation oracle for a typed `KEM`. -/
def typedKEMCCA2Phase1Oracle (E : KEM PK SK CT K) (sk : SK) (c : CT) : ProbComp (Option K) :=
  pure (E.decaps sk c)

/-- Full pre- and post-challenge KEM IND-CCA2 experiment for a typed `KEM PK SK CT K`
([ConnollyBarnesGrubbs2026], Section 6.1.1; [CramerShoup2003], Section 7.1.2):
`b = false` supplies the honestly encapsulated key and `b = true` supplies an independent draw from
`sampleKey`, while Phase 1 uses `typedKEMCCA2Phase1Oracle` and Phase 2 uses `ccaDecapsOracle`
(rejecting `ct*`). -/
def typedKEMCCA2Experiment [DecidableEq CT] (E : KEM PK SK CT K) (sampleKey : ProbComp K)
    (A : TypedKEMCCA2Adversary PK CT K State) (b : Bool) : Experiment := do
  let keys ← E.keyGen
  let st ← (A.phase1 keys.1).run (typedKEMCCA2Phase1Oracle E keys.2)
  let encapsulated ← E.encaps keys.1
  let key ← if b then sampleKey else pure encapsulated.2
  (A.phase2 st ⟨keys.1, encapsulated.1, key⟩).run (ccaDecapsOracle E keys.2 encapsulated.1)

/-- Embed a post-challenge-only `CCAAdversary` as a `TypedKEMCCA2Adversary` making zero Phase-1
queries. -/
def TypedKEMCCA2Adversary.ofPostChallenge (A : CCAAdversary PK CT K) :
    TypedKEMCCA2Adversary PK CT K Unit where
  phase1 _ := pure ()
  phase2 _ chal := A chal

/-- Embed a zero-query IND-CPA distinguisher as a `TypedKEMCCA2Adversary`. -/
def TypedKEMCCA2Adversary.ofCPA (D : KEM.Challenge PK CT K → ProbComp Bool) :
    TypedKEMCCA2Adversary PK CT K Unit where
  phase1 _ := pure ()
  phase2 _ chal := ProbOracleComp.sample (D chal)

/-- A `TypedKEMCCA2Adversary` making zero Phase-1 queries recovers post-challenge
`ccaExperiment`. -/
@[simp, scoped grind =] theorem eval_typedKEMCCA2Experiment_ofPostChallenge [DecidableEq CT]
    (E : KEM PK SK CT K) (sampleKey : ProbComp K) (A : CCAAdversary PK CT K) (b : Bool) :
    ProbComp.eval (typedKEMCCA2Experiment E sampleKey (.ofPostChallenge A) b) =
      ProbComp.eval (ccaExperiment E sampleKey A b) := by
  simp only [typedKEMCCA2Experiment, ccaExperiment, TypedKEMCCA2Adversary.ofPostChallenge,
    ProbOracleComp.run_pure, pure_bind]

/-- A zero-query `TypedKEMCCA2Adversary` recovers `KEM.cpaExperiment`. -/
@[simp, scoped grind =] theorem eval_typedKEMCCA2Experiment_ofCPA [DecidableEq CT]
    (E : KEM PK SK CT K) (sampleKey : ProbComp K) (D : KEM.Challenge PK CT K → ProbComp Bool)
    (b : Bool) :
    ProbComp.eval (typedKEMCCA2Experiment E sampleKey (.ofCPA D) b) =
      ProbComp.eval (E.cpaExperiment sampleKey D b) := by
  simp only [typedKEMCCA2Experiment, KEM.cpaExperiment, TypedKEMCCA2Adversary.ofCPA,
    ProbOracleComp.run_pure, ProbOracleComp.run_sample, pure_bind]

end TypedCCA2

/-! ### Section 2: Word-Level Pre- and Post-Challenge KEM IND-CCA2 (`WordKEM`) -/

/-- Two-stage word-level adaptive pre- and post-challenge KEM IND-CCA2 adversary
([ConnollyBarnesGrubbs2026], Section 6.1.1; [CramerShoup2003], Section 7.1.2). Both stages query a
single-channel decapsulation oracle (`Operation = Unit`). -/
structure KEMCCA2Adversary where
  /-- Phase 1: given `(n, pk)`, make unrestricted decapsulation queries and save a state word. -/
  phase1 : ℕ → List Bool → FunctionOracleComp Unit (List Bool)
  /-- Phase 2: given `(n, state, encKEMChallenge (pk, (k, ct*)))`, make decapsulation queries
  rejecting `ct*` and output a distinguishing bit. -/
  phase2 : ℕ → List Bool → List Bool → FunctionOracleComp Unit Bool

namespace KEMCCA2Adversary

/-- Uniform strict oracle-PPT admissibility of both stages of a `KEMCCA2Adversary`. -/
structure IsPPT (A : KEMCCA2Adversary) : Prop where
  /-- Phase 1 is uniform strict oracle PPT on `(n, pk)`. -/
  phase1 : IsOraclePPT (Operation := Unit) encBits A.phase1
  /-- Phase 2 is uniform strict oracle PPT on `(n, state, challenge)`. -/
  phase2 : IsOraclePPTOn (Operation := Unit) encGuessInput encBool
    (fun ⟨n, state, chal⟩ => A.phase2 n state chal)

/-- Per-stage decapsulation-query bound `(Q₁ n, Q₂ n)` for a `KEMCCA2Adversary`. -/
def IsQueryBounded (A : KEMCCA2Adversary) (Q₁ Q₂ : ℕ → ℕ) : Prop :=
  (∀ n pk, (A.phase1 n pk).IsQueryBounded (Q₁ n)) ∧
  (∀ n state chal, (A.phase2 n state chal).IsQueryBounded (Q₂ n))

/-- Embed a post-challenge-only `OracleDistinguisher` as a `KEMCCA2Adversary` making zero Phase-1
queries. -/
def ofPostChallenge (D : OracleDistinguisher) : KEMCCA2Adversary where
  phase1 _ _ := pure []
  phase2 n _ chal := D n chal

/-- Embed a zero-query IND-CPA `Distinguisher` as a `KEMCCA2Adversary`. -/
def ofCPA (D : Distinguisher) : KEMCCA2Adversary where
  phase1 _ _ := pure []
  phase2 n _ chal := ProbOracleComp.sample (D n chal)

/-- Lifting a uniform strict oracle-PPT post-challenge distinguisher yields an admissible
`KEMCCA2Adversary`. -/
theorem isPPT_ofPostChallenge {D : OracleDistinguisher} (hD : IsOraclePPT encBool D) :
    (ofPostChallenge D).IsPPT where
  phase1 := (ComputableInPolyTime.const ([] : List Bool)).isOraclePPTOn.isOraclePPT
  phase2 := hD.on.preprocess (prepare := fun p : ℕ × List Bool × List Bool => (p.1, p.2.2))
    (by fun_prop)

/-- Lifting a uniform strict-PPT IND-CPA distinguisher yields an admissible `KEMCCA2Adversary`. -/
theorem isPPT_ofCPA {D : Distinguisher} (hD : Probability.IsPPT encBool D) :
    (ofCPA D).IsPPT :=
  isPPT_ofPostChallenge hD.on.isOraclePPTOn.isOraclePPT

/-- A lifted post-challenge adversary makes `0` Phase-1 queries. -/
theorem isQueryBounded_ofPostChallenge (D : OracleDistinguisher) {Q₂ : ℕ → ℕ}
    (hQ₂ : ∀ n chal, (D n chal).IsQueryBounded (Q₂ n)) :
    (ofPostChallenge D).IsQueryBounded (fun _ => 0) Q₂ :=
  ⟨fun _ _ => OracleComp.IsCostBounded.pure [] 0, fun n _ chal => hQ₂ n chal⟩

/-- A lifted IND-CPA distinguisher makes `0` queries in both phases. -/
theorem isQueryBounded_ofCPA (D : Distinguisher) :
    (ofCPA D).IsQueryBounded (fun _ => 0) (fun _ => 0) :=
  isQueryBounded_ofPostChallenge _ fun n chal => ProbOracleComp.IsQueryBounded.sample (D n chal)

end KEMCCA2Adversary

/-- Real pre- and post-challenge word-level KEM IND-CCA2 experiment for a `WordKEM`
([ConnollyBarnesGrubbs2026], Section 6.1.1; [CramerShoup2003], Section 7.1.2): Phase 1 runs
against `cca2Phase1Oracle` restricted to `E.ctSpace`, encapsulation produces `(kReal, ct*)`, and
Phase 2 runs on `(state, encKEMChallenge (pk, (kReal, ct*)))` against `cca2Phase2Oracle` rejecting
`ct*` and words outside `E.ctSpace`. -/
def kemCCA2RealGame (E : WordKEM) (A : KEMCCA2Adversary) (n : ℕ) : ProbComp Bool := do
  let keys ← E.keyGen n
  let stOut ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (cca2Phase1Oracle encBits
        (fun n sk q => if E.ctSpace n q then E.decaps n sk q else none) n keys.2))
    (A.phase1 n keys.1)).run ()
  let enc ← E.encaps n keys.1
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (cca2Phase2Oracle encBits
        (fun n sk q => if E.ctSpace n q then E.decaps n sk q else none) n keys.2 enc.2))
    (A.phase2 n stOut.1 (encKEMChallenge (keys.1, (enc.1, enc.2))))).run ()
  return res.1

/-- Ideal pre- and post-challenge word-level KEM IND-CCA2 experiment for a `WordKEM`: identical to
`kemCCA2RealGame` except that the challenge key supplied to Phase 2 is replaced by an independent
uniform `keyLen n`-bit string. -/
noncomputable def kemCCA2IdealGame (E : WordKEM) (keyLen : ℕ → ℕ)
    (A : KEMCCA2Adversary) (n : ℕ) : ProbComp Bool := do
  let keys ← E.keyGen n
  let stOut ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (cca2Phase1Oracle encBits
        (fun n sk q => if E.ctSpace n q then E.decaps n sk q else none) n keys.2))
    (A.phase1 n keys.1)).run ()
  let enc ← E.encaps n keys.1
  let kIdeal ← BitString.sampleList (keyLen n)
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (cca2Phase2Oracle encBits
        (fun n sk q => if E.ctSpace n q then E.decaps n sk q else none) n keys.2 enc.2))
    (A.phase2 n stOut.1 (encKEMChallenge (keys.1, (kIdeal, enc.2))))).run ()
  return res.1

/-- **Full pre- and post-challenge IND-CCA2 security** for a `WordKEM`
([ConnollyBarnesGrubbs2026], Section 6.1.1; [CramerShoup2003], Section 7.1.2): every uniform strict
oracle-PPT two-stage `KEMCCA2Adversary` has negligible distinguishing advantage between
`kemCCA2RealGame E` and `kemCCA2IdealGame E keyLen`. -/
def WordKEM.INDCCA2 (E : WordKEM) (keyLen : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (kemCCA2RealGame E A n))
    (fun A n => ProbComp.eval (kemCCA2IdealGame E keyLen A n))
    KEMCCA2Adversary.IsPPT

private theorem eval_cca2Phase1Oracle_eq_run {α : Type} (E : WordKEM) (n : ℕ) (sk : List Bool)
    (prog : FunctionOracleComp Unit α) :
    ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (cca2Phase1Oracle encBits
            (fun n sk q => if E.ctSpace n q then E.decaps n sk q else none) n sk))
        prog).run () >>= fun r => pure r.1) =
      ProbComp.eval (prog.run fun req =>
        pure (encSilentOption encBits (if E.ctSpace n req.2 then E.decaps n sk req.2 else none))) :=
  by
  simp only [cca2Phase1Oracle, runWith_norm, pmf_norm, ProbOracleComp.runWith_pure_state,
    PMF.bind_map, Function.comp_def, PMF.bind_pure]

private theorem eval_cca2Phase2Oracle_eq_run {α : Type} (E : WordKEM) (n : ℕ) (sk ct : List Bool)
    (prog : FunctionOracleComp Unit α) :
    ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (cca2Phase2Oracle encBits
            (fun n sk q => if E.ctSpace n q then E.decaps n sk q else none) n sk ct))
        prog).run () >>= fun r => pure r.1) =
      ProbComp.eval (prog.run fun req =>
        pure (if req.2 == ct then []
          else encSilentOption encBits
            (if E.ctSpace n req.2 then E.decaps n sk req.2 else none))) := by
  have hfn : (fun (q : Unit × List Bool) (s : Unit) =>
      ProbComp.eval (if (q.2 == ct) = true then pure ([], s)
        else pure (encSilentOption encBits
          (if E.ctSpace n q.2 = true then E.decaps n sk q.2 else none), s))) =
      fun q s => PMF.pure (if q.2 == ct then []
        else encSilentOption encBits (if E.ctSpace n q.2 then E.decaps n sk q.2 else none), s) := by
    funext q s
    split_ifs <;> rfl
  simp only [cca2Phase2Oracle, runWith_norm, pmf_norm, hfn, ProbOracleComp.runWith_pure_state,
    PMF.bind_map, Function.comp_def, PMF.bind_pure]

/-- Direct `ProbOracleComp.run` evaluation law for `kemCCA2RealGame` (eliminating `Unit` state
plumbing for downstream security reductions). -/
theorem eval_kemCCA2RealGame_eq_run (E : WordKEM) (A : KEMCCA2Adversary) (n : ℕ) :
    ProbComp.eval (kemCCA2RealGame E A n) =
      ProbComp.eval (do
        let keys ← E.keyGen n
        let st ← (A.phase1 n keys.1).run fun req =>
          pure (encSilentOption encBits
            (if E.ctSpace n req.2 then E.decaps n keys.2 req.2 else none))
        let enc ← E.encaps n keys.1
        (A.phase2 n st (encKEMChallenge (keys.1, (enc.1, enc.2)))).run fun req =>
          pure (if req.2 == enc.2 then []
            else encSilentOption encBits
              (if E.ctSpace n req.2 then E.decaps n keys.2 req.2 else none))) := by
  simp only [kemCCA2RealGame, ProbComp.eval_bind]
  peel_binds keys
  have h1 := eval_cca2Phase1Oracle_eq_run E n keys.2 (A.phase1 n keys.1)
  simp only [ProbComp.eval_bind, ProbComp.eval_pure] at h1
  rw [← h1, PMF.bind_bind]
  simp only [PMF.pure_bind]
  peel_binds st enc
  simpa only [ProbComp.eval_bind] using eval_cca2Phase2Oracle_eq_run E n keys.2 enc.2
    (A.phase2 n st.1 (encKEMChallenge (keys.1, (enc.1, enc.2))))

/-- Direct `ProbOracleComp.run` evaluation law for `kemCCA2IdealGame`. -/
theorem eval_kemCCA2IdealGame_eq_run (E : WordKEM) (keyLen : ℕ → ℕ) (A : KEMCCA2Adversary)
    (n : ℕ) :
    ProbComp.eval (kemCCA2IdealGame E keyLen A n) =
      ProbComp.eval (do
        let keys ← E.keyGen n
        let st ← (A.phase1 n keys.1).run fun req =>
          pure (encSilentOption encBits
            (if E.ctSpace n req.2 then E.decaps n keys.2 req.2 else none))
        let enc ← E.encaps n keys.1
        let kIdeal ← BitString.sampleList (keyLen n)
        (A.phase2 n st (encKEMChallenge (keys.1, (kIdeal, enc.2)))).run fun req =>
          pure (if req.2 == enc.2 then []
            else encSilentOption encBits
              (if E.ctSpace n req.2 then E.decaps n keys.2 req.2 else none))) := by
  simp only [kemCCA2IdealGame, ProbComp.eval_bind]
  peel_binds keys
  have h1 := eval_cca2Phase1Oracle_eq_run E n keys.2 (A.phase1 n keys.1)
  simp only [ProbComp.eval_bind, ProbComp.eval_pure] at h1
  rw [← h1, PMF.bind_bind]
  simp only [PMF.pure_bind]
  peel_binds st enc kIdeal
  simpa only [ProbComp.eval_bind] using eval_cca2Phase2Oracle_eq_run E n keys.2 enc.2
    (A.phase2 n st.1 (encKEMChallenge (keys.1, (kIdeal, enc.2))))

/-- A `KEMCCA2Adversary` making zero Phase-1 queries recovers `WordKEM.ccaRealGame`. -/
@[simp, scoped grind =] theorem eval_kemCCA2RealGame_ofPostChallenge (E : WordKEM)
    (D : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (kemCCA2RealGame E (.ofPostChallenge D) n) =
      ProbComp.eval (E.ccaRealGame D n) := by
  simp only [kemCCA2RealGame, WordKEM.ccaRealGame, kemCCARealGame, kemRealGameWith,
    kemCCAContinuation, KEMCCA2Adversary.ofPostChallenge, OracleComp.interpret_pure,
    StateT.run_pure, pure_bind, encKEMChallenge]

/-- A `KEMCCA2Adversary` making zero Phase-1 queries recovers `WordKEM.ccaIdealGame`. -/
@[simp, scoped grind =] theorem eval_kemCCA2IdealGame_ofPostChallenge (E : WordKEM)
    (keyLen : ℕ → ℕ) (D : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (kemCCA2IdealGame E keyLen (.ofPostChallenge D) n) =
      ProbComp.eval (E.ccaIdealGame keyLen D n) := by
  simp only [kemCCA2IdealGame, WordKEM.ccaIdealGame, kemCCAIdealGame, kemIdealGameWith,
    kemRealGameWith, kemCCAContinuation, KEMCCA2Adversary.ofPostChallenge,
    OracleComp.interpret_pure, StateT.run_pure, pure_bind, encKEMChallenge]

/-- A zero-query `KEMCCA2Adversary` recovers the real IND-CPA game `kemRealGame`. -/
@[simp, scoped grind =] theorem eval_kemCCA2RealGame_ofCPA (E : WordKEM) (D : Distinguisher)
    (n : ℕ) :
    ProbComp.eval (kemCCA2RealGame E (.ofCPA D) n) =
      ProbComp.eval (kemRealGame E.keyGen E.encaps D n) := by
  rw [show KEMCCA2Adversary.ofCPA D =
      KEMCCA2Adversary.ofPostChallenge (fun n ch => ProbOracleComp.sample (D n ch)) from rfl,
    eval_kemCCA2RealGame_ofPostChallenge, WordKEM.ccaRealGame, eval_kemCCARealGame_sample]

/-- A zero-query `KEMCCA2Adversary` recovers the ideal IND-CPA game `kemIdealGame`. -/
@[simp, scoped grind =] theorem eval_kemCCA2IdealGame_ofCPA (E : WordKEM) (keyLen : ℕ → ℕ)
    (D : Distinguisher) (n : ℕ) :
    ProbComp.eval (kemCCA2IdealGame E keyLen (.ofCPA D) n) =
      ProbComp.eval (kemIdealGame keyLen E.keyGen E.encaps D n) := by
  rw [show KEMCCA2Adversary.ofCPA D =
      KEMCCA2Adversary.ofPostChallenge (fun n ch => ProbOracleComp.sample (D n ch)) from rfl,
    eval_kemCCA2IdealGame_ofPostChallenge, WordKEM.ccaIdealGame, eval_kemCCAIdealGame_sample]

/-- **Full pre+post-challenge `WordKEM.INDCCA2` implies post-challenge IND-CCA**. -/
theorem WordKEM.INDCCA2.postChallengeINDCCA {E : WordKEM} {keyLen : ℕ → ℕ}
    (h : E.INDCCA2 keyLen) :
    Game.Indistinguishable
      (fun D n => ProbComp.eval (E.ccaRealGame D n))
      (fun D n => ProbComp.eval (E.ccaIdealGame keyLen D n))
      (IsOraclePPT encBool) := fun D hD =>
  (h (.ofPostChallenge D) (KEMCCA2Adversary.isPPT_ofPostChallenge hD)).congr fun _ => by grind

/-- **Full pre+post-challenge `WordKEM.INDCCA2` implies `KEMINDCPA`**. -/
theorem WordKEM.INDCCA2.kemINDCPA {E : WordKEM} {keyLen : ℕ → ℕ} (h : E.INDCCA2 keyLen) :
    KEMINDCPA keyLen E.keyGen E.encaps := fun D hD =>
  (h (.ofCPA D) (KEMCCA2Adversary.isPPT_ofCPA hD)).congr fun _ => by grind

/-! ### Section 3: Computational `C2PRI` (Typed and Word-Level) -/

section TypedC2PRI

variable {PK SK CT K : Type}

/-- Test whether a candidate ciphertext `ct'` breaks `C2PRI` ([ConnollyBarnesGrubbs2026],
Section 6.1.2) for target `(ctStar, ssStar)` under decapsulation key `sk`: `ct' ≠ ctStar` and
`E.decaps sk ct' = some ssStar`. -/
def isC2PRIWin [DecidableEq CT] [DecidableEq K] (E : KEM PK SK CT K) (sk : SK)
    (ctStar : CT) (ssStar : K) (ct' : CT) : Bool :=
  decide (ct' ≠ ctStar) && (E.decaps sk ct' == some ssStar)

/-- Characterization of `isC2PRIWin = true`. -/
@[simp, scoped grind =] theorem isC2PRIWin_eq_true_iff [DecidableEq CT] [DecidableEq K]
    {E : KEM PK SK CT K} {sk : SK} {ctStar ct' : CT} {ssStar : K} :
    isC2PRIWin E sk ctStar ssStar ct' = true ↔
      ct' ≠ ctStar ∧ E.decaps sk ct' = some ssStar := by
  simp only [isC2PRIWin, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

/-- Typed leaked-key computational `C2PRI` experiment ([ConnollyBarnesGrubbs2026], Section 6.1.2):
draw `(pk, sk) ← E.keyGen` and `(ct*, ss*) ← E.encaps pk`, run `A pk sk ct* ss*`, and accept iff
the output `ct'` satisfies `ct' ≠ ct*` and `E.decaps sk ct' = some ss*`. -/
def typedC2PRIExperiment [DecidableEq CT] [DecidableEq K] (E : KEM PK SK CT K)
    (A : PK → SK → CT → K → ProbComp CT) : Experiment := do
  let keys ← E.keyGen
  let enc ← E.encaps keys.1
  let ct' ← A keys.1 keys.2 enc.1 enc.2
  return isC2PRIWin E keys.2 enc.1 enc.2 ct'

/-- Typed decapsulation-oracle computational `C2PRI` experiment ([ConnollyBarnesGrubbs2026],
Section 6.1.2): draw `(pk, sk) ← E.keyGen` and `(ct*, ss*) ← E.encaps pk`, run `A pk ct* ss*`
with access to `typedKEMCCA2Phase1Oracle E sk`, and accept iff `isC2PRIWin`. -/
def typedC2PRIOracleExperiment [DecidableEq CT] [DecidableEq K] (E : KEM PK SK CT K)
    (A : PK → CT → K → ProbOracleComp (fun _ : CT => Option K) CT) : Experiment := do
  let keys ← E.keyGen
  let enc ← E.encaps keys.1
  let ct' ← (A keys.1 enc.1 enc.2).run (typedKEMCCA2Phase1Oracle E keys.2)
  return isC2PRIWin E keys.2 enc.1 enc.2 ct'

/-- Unconditional honest-encapsulation ciphertext-key binding implies exact `0` `C2PRI` success
probability for every adversary (connecting computational `C2PRI` to the unconditional special case
in `HybridCombiner.lean`). -/
theorem succProbability_typedC2PRIExperiment_eq_zero_of_bind [DecidableEq CT] [DecidableEq K]
    (E : KEM PK SK CT K)
    (hBind : ∀ keys ∈ (ProbComp.eval E.keyGen).support,
      ∀ enc ∈ (ProbComp.eval (E.encaps keys.1)).support,
        ∀ ct', ct' ≠ enc.1 → E.decaps keys.2 ct' ≠ some enc.2)
    (A : PK → SK → CT → K → ProbComp CT) :
    Experiment.succProbability (typedC2PRIExperiment E A) = 0 := by
  have hEval : ProbComp.eval (typedC2PRIExperiment E A) = PMF.pure false := by
    simp only [typedC2PRIExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun enc henc =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun ct' _ => ?_
    have hfalse : isC2PRIWin E keys.2 enc.1 enc.2 ct' = false := by
      by_contra hne
      obtain ⟨hneCt, hdec⟩ := isC2PRIWin_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hne)
      exact hBind keys hkeys enc henc ct' hneCt hdec
    simp only [hfalse]
  simp only [Experiment.succProbability, hEval, Game.succProbability, PMF.pure_apply,
    Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero]

end TypedC2PRI

/-- Input challenge `(1^n, pk, sk, ct*, ss*)` to a word-level leaked-key `C2PRI` adversary
([ConnollyBarnesGrubbs2026], Section 6.1.2). -/
structure C2PRIChallenge where
  /-- Security parameter, given in unary. -/
  secParam : ℕ
  /-- Honestly generated encapsulation key `ek`. -/
  pk : List Bool
  /-- Matching decapsulation key `dk`. -/
  sk : List Bool
  /-- Honestly generated challenge ciphertext `ct*`. -/
  ct : List Bool
  /-- Honestly generated challenge shared secret `ss*`. -/
  ss : List Bool
  deriving DecidableEq

/-- Framed encoding of `C2PRIChallenge`: unary `secParam`, then `pk`, `sk`, `ct`, `ss` as framed
bit strings. -/
enc_structure encC2PRIChallenge : C2PRIChallenge where
  secParam : encUnary, pk : encBits, sk : encBits, ct : encBits, ss : encBits

/-- Input challenge `(1^n, pk, ct*, ss*)` to a word-level decapsulation-oracle `C2PRI` adversary
([ConnollyBarnesGrubbs2026], Section 6.1.2). -/
structure C2PRIOracleChallenge where
  /-- Security parameter, given in unary. -/
  secParam : ℕ
  /-- Honestly generated encapsulation key `ek`. -/
  pk : List Bool
  /-- Honestly generated challenge ciphertext `ct*`. -/
  ct : List Bool
  /-- Honestly generated challenge shared secret `ss*`. -/
  ss : List Bool
  deriving DecidableEq

/-- Framed encoding of `C2PRIOracleChallenge`: unary `secParam`, then `pk`, `ct`, `ss` as framed
bit strings. -/
enc_structure encC2PRIOracleChallenge : C2PRIOracleChallenge where
  secParam : encUnary, pk : encBits, ct : encBits, ss : encBits

/-- Word-level leaked-key computational `C2PRI` experiment ([ConnollyBarnesGrubbs2026],
Section 6.1.2) for a `WordKEM` `E`: draw `(pk, sk) ← E.keyGen n` and `(ss*, ct*) ← E.encaps n pk`,
run `A ⟨n, pk, sk, ct*, ss*⟩`, and accept iff `ct' ≠ ct*`, `E.ctSpace n ct' = true`, and
`E.decaps n sk ct' = some ss*`. -/
def c2priGame (E : WordKEM) (A : C2PRIChallenge → ProbComp (List Bool)) (n : ℕ) : ProbComp Bool :=
  do
  let keys ← E.keyGen n
  let enc ← E.encaps n keys.1
  let ct' ← A ⟨n, keys.1, keys.2, enc.2, enc.1⟩
  return isC2PRIWin (E.toKEM n) keys.2 enc.2 enc.1 ct'

/-- Word-level decapsulation-oracle computational `C2PRI` experiment ([ConnollyBarnesGrubbs2026],
Section 6.1.2) for a `WordKEM` `E`: `A` receives `(n, pk, ct*, ss*)` without `sk`, queries
`cca2Phase1Oracle` restricted to `E.ctSpace`, and wins iff `isC2PRIWin`. -/
def c2priOracleGame (E : WordKEM) (A : C2PRIOracleChallenge → FunctionOracleComp Unit (List Bool))
    (n : ℕ) : ProbComp Bool := do
  let keys ← E.keyGen n
  let enc ← E.encaps n keys.1
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (cca2Phase1Oracle encBits
        (fun n sk q => if E.ctSpace n q then E.decaps n sk q else none) n keys.2))
    (A ⟨n, keys.1, enc.2, enc.1⟩)).run ()
  return isC2PRIWin (E.toKEM n) keys.2 enc.2 enc.1 res.1

/-- **Computational Ciphertext Second-Preimage Resistance (`C2PRI`)** for a `WordKEM`
([ConnollyBarnesGrubbs2026], Section 6.1.2): every uniform strict-PPT adversary given
`(1^n, pk, sk, ct*, ss*)` wins `c2priGame E` with negligible probability. Covers compressing
implicit-rejection KEMs (such as ML-KEM) where colliding ciphertexts exist information-theoretically
but are computationally hard to find. -/
def WordKEM.C2PRI (E : WordKEM) : Prop :=
  ∀ A : C2PRIChallenge → ProbComp (List Bool),
    IsPPTOn encC2PRIChallenge encBits A →
      Negligible fun n => Game.succProbability (ProbComp.eval (c2priGame E A n))

/-- **Oracle-access computational `C2PRI`** for a `WordKEM` ([ConnollyBarnesGrubbs2026],
Section 6.1.2): every uniform strict oracle-PPT adversary given `(1^n, pk, ct*, ss*)` and adaptive
access to the decapsulation oracle wins `c2priOracleGame E` with negligible probability. -/
def WordKEM.C2PRIOracle (E : WordKEM) : Prop :=
  ∀ A : C2PRIOracleChallenge → FunctionOracleComp Unit (List Bool),
    IsOraclePPTOn encC2PRIOracleChallenge encBits A →
      Negligible fun n => Game.succProbability (ProbComp.eval (c2priOracleGame E A n))

/-- Explicit reduction turning any oracle `C2PRI` adversary `A` into a leaked-key `C2PRI` adversary
by answering every decapsulation query locally using `chal.sk`. -/
def c2priOracleToPlain (E : WordKEM)
    (A : C2PRIOracleChallenge → FunctionOracleComp Unit (List Bool))
    (chal : C2PRIChallenge) : ProbComp (List Bool) := do
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (cca2Phase1Oracle encBits
        (fun n sk q => if E.ctSpace n q then E.decaps n sk q else none) chal.secParam chal.sk))
    (A ⟨chal.secParam, chal.pk, chal.ct, chal.ss⟩)).run ()
  return res.1

/-- **Uniform strict-PPT certificate** for `c2priOracleToPlain` whenever `E` is efficient. -/
theorem isPPTOn_c2priOracleToPlain {E : WordKEM} (hEff : E.Efficient)
    {A : C2PRIOracleChallenge → FunctionOracleComp Unit (List Bool)}
    (hA : IsOraclePPTOn encC2PRIOracleChallenge encBits A) :
    IsPPTOn encC2PRIChallenge encBits (c2priOracleToPlain E A) := by
  have _ := hEff.ctSpace_poly
  have _ := hEff.decaps_poly
  have hdec : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        if E.ctSpace p.1 p.2.2 then E.decaps p.1 p.2.1 p.2.2 else none)
      (encKeyedInput encBits) (encSilentOption encBits) := by
    realize_ppt
  have hrun := hA.run_interpret_preprocess_of_finite (input := encC2PRIChallenge)
    (operationEncoding := encFinEnum Unit) (stateEncoding := encFinEnum Unit)
    (prepare := fun c : C2PRIChallenge => ⟨c.secParam, c.pk, c.ct, c.ss⟩)
    (handler := fun c req state =>
      cca2Phase1Oracle encBits
        (fun n sk q => if E.ctSpace n q then E.decaps n sk q else none) c.secParam c.sk req state)
    (initial := fun _ => ())
    (by realize_ppt)
    (by realize_ppt [cca2Phase1Oracle, encHandlerCall])
    (by realize_ppt)
  exact (hrun.map (ComputableInPolyTime.fst encBits (encFinEnum Unit))).congr fun c => by
    simp only [c2priOracleToPlain, bind_pure_comp]

/-- Exact game-level reduction identity: `c2priOracleGame E A n` equals
`c2priGame E (c2priOracleToPlain E A) n`. -/
theorem eval_c2priOracleGame_eq_c2priGame (E : WordKEM)
    (A : C2PRIOracleChallenge → FunctionOracleComp Unit (List Bool)) (n : ℕ) :
    ProbComp.eval (c2priOracleGame E A n) =
      ProbComp.eval (c2priGame E (c2priOracleToPlain E A) n) := by
  simp only [c2priOracleGame, c2priGame, c2priOracleToPlain, bind_assoc, pure_bind]

/-- **Leaked-key `WordKEM.C2PRI` implies oracle-access `WordKEM.C2PRIOracle`** for every efficient
`WordKEM`. -/
theorem WordKEM.C2PRI.toOracle {E : WordKEM} (hEff : E.Efficient) (hC2PRI : E.C2PRI) :
    E.C2PRIOracle := fun A hA => by
  simpa only [eval_c2priOracleGame_eq_c2priGame] using
    hC2PRI (c2priOracleToPlain E A) (isPPTOn_c2priOracleToPlain hEff hA)

/-! ### Section 4: Checked Negative Witnesses and Non-Vacuity -/

section NegativeWitnesses

/-- Post-challenge 1-query typed `TypedKEMCCA2Adversary` breaking `addMalleableTag E`. -/
def typedMalleableCCA2Attack {PK CT K : Type} [DecidableEq K] :
    TypedKEMCCA2Adversary PK (MalleableTagCT CT) K Unit where
  phase1 _ := pure ()
  phase2 _ chal := do
    let reply ← ProbOracleComp.query ⟨chal.ct.core, !chal.ct.tag⟩
    return match reply with | some kReal => decide (kReal = chal.key) | none => false

/-- **Checked negative witness for `typedKEMCCA2Experiment`**: `typedMalleableCCA2Attack` achieves
exact advantage `1 - (Fintype.card K)⁻¹` against `addMalleableTag E` for every correct KEM `E`. -/
theorem typedMalleable_cca2_advantage_eq {PK SK CT K : Type}
    [DecidableEq CT] [DecidableEq K] [Fintype K] [Nonempty K]
    (E : KEM PK SK CT K) (hCorr : E.Correct) :
    Experiment.advantage
        (typedKEMCCA2Experiment (addMalleableTag E) ($ᵗ K) typedMalleableCCA2Attack false)
        (typedKEMCCA2Experiment (addMalleableTag E) ($ᵗ K) typedMalleableCCA2Attack true) =
      1 - (Fintype.card K : ℝ≥0)⁻¹ := by
  have hReal : ProbComp.eval (typedKEMCCA2Experiment (addMalleableTag E) ($ᵗ K)
      typedMalleableCCA2Attack false) = PMF.pure true := by
    simp only [typedKEMCCA2Experiment, addMalleableTag, typedMalleableCCA2Attack,
      Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun ck hck => ?_
    have hne : (⟨ck.1, true⟩ : MalleableTagCT CT) ≠ ⟨ck.1, false⟩ :=
      fun h => Bool.noConfusion (congrArg MalleableTagCT.tag h)
    simp only [Bool.not_false, ccaDecapsOracle_of_ne _ _ hne, ProbComp.eval_pure, PMF.pure_bind,
      hCorr keys hkeys ck hck, decide_true]
  let μ : PMF K := ProbComp.eval (do
    let keys ← E.keyGen
    let ck ← E.encaps keys.1
    return ck.2)
  have hRand : ProbComp.eval (typedKEMCCA2Experiment (addMalleableTag E) ($ᵗ K)
      typedMalleableCCA2Attack true) =
      μ.bind fun v => (PMF.uniformOfFintype K).bind fun s =>
        (PMF.pure v).map fun s' => decide (s' = s) := by
    simp only [μ, typedKEMCCA2Experiment, addMalleableTag, typedMalleableCCA2Attack, ↓reduceIte,
      ProbOracleComp.run_pure, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbComp.eval_uniform, pmf_norm]
    peel_binds keys ck s
    have hne : (⟨ck.1, true⟩ : MalleableTagCT CT) ≠ ⟨ck.1, false⟩ :=
      fun h => Bool.noConfusion (congrArg MalleableTagCT.tag h)
    simp only [Bool.not_false, ccaDecapsOracle_of_ne _ _ hne, ProbComp.eval_pure, PMF.pure_bind,
      hCorr keys keys_mem ck ck_mem]
  simp only [Experiment.advantage, hReal, hRand, Game.advantage_pure_true_left,
    Game.failProbability_eq, Game.succProbability_bind_uniformOfFintype_decide_eq]

/-- **Checked negative lower bound (`≥ 1 / 2`) for `typedKEMCCA2Experiment`** whenever
`2 ≤ Fintype.card K`. -/
theorem typedMalleable_cca2_advantage_ge_half {PK SK CT K : Type}
    [DecidableEq CT] [DecidableEq K] [Fintype K] [Nonempty K]
    (E : KEM PK SK CT K) (hCorr : E.Correct) (hCard : 2 ≤ Fintype.card K) :
    (1 / 2 : ℝ≥0) ≤ Experiment.advantage
      (typedKEMCCA2Experiment (addMalleableTag E) ($ᵗ K) typedMalleableCCA2Attack false)
      (typedKEMCCA2Experiment (addMalleableTag E) ($ᵗ K) typedMalleableCCA2Attack true) := by
  rw [typedMalleable_cca2_advantage_eq E hCorr]
  have h2 : (2 : ℝ≥0) ≤ (Fintype.card K : ℝ≥0) := by exact_mod_cast hCard
  exact le_tsub_of_add_le_left
    ((add_le_add_left (by simpa only [one_div] using inv_anti₀ (by norm_num) h2) (1 / 2)).trans_eq
      (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1))

/-- Certified 1-query post-challenge `KEMCCA2Adversary` breaking `addMalleableTagWord E`. -/
def malleableWordCCA2Attack : KEMCCA2Adversary :=
  .ofPostChallenge fun n input => do
    let (_, kChal, ctWord) := decKEMChallenge.decode input
    let reply ← List.take (n + 1) <$> ProbOracleComp.query ((), true :: ctWord.drop 1)
    return ((Decoder.option Decoder.bits).decode reply).elim false (fun kReal => kReal == kChal)

/-- **Uniform strict oracle-PPT certificate** for `malleableWordCCA2Attack`. -/
theorem isPPT_malleableWordCCA2Attack : malleableWordCCA2Attack.IsPPT := by
  apply KEMCCA2Adversary.isPPT_ofPostChallenge
  have _ := (Decoder.option Decoder.bits).computableInPolyTime
  realize_oracle_ppt

private theorem run_malleableWordCCA2Attack {E : WordKEM} (hCorr : E.Correct) (hWF : E.WellFormed)
    (n : ℕ) {keys : List Bool × List Bool} (hkeys : keys ∈ (E.keyGen n).eval.support)
    {enc : List Bool × List Bool} (henc : enc ∈ (E.encaps n keys.1).eval.support)
    (kChal : List Bool) :
    ((malleableWordCCA2Attack.phase2 n []
        (encKEMChallenge (keys.1, (kChal, false :: enc.2)))).run fun req =>
      pure (if req.2 == false :: enc.2 then []
        else encSilentOption encBits
          (if (addMalleableTagWord E).ctSpace n req.2 then
            (addMalleableTagWord E).decaps n keys.2 req.2 else none))) =
      pure (enc.1 == kChal) := by
  obtain ⟨hsp, hdec⟩ := hCorr n keys hkeys enc henc
  have hkLen := (hWF.encaps_length n keys.1 enc (hWF.pk_length n keys hkeys) henc).1
  have hne : ((true :: enc.2) == (false :: enc.2)) = false :=
    beq_false_of_ne fun h => Bool.noConfusion (List.cons.inj h).1
  have hlen : (encSilentOption encBits (some enc.1)).length ≤ n + 1 := by
    simp only [encSilentOption_some, encBits_apply, List.length_cons, hkLen, le_rfl]
  simp only [malleableWordCCA2Attack, KEMCCA2Adversary.ofPostChallenge, addMalleableTagWord,
    Decoder.decode_enc, List.drop_succ_cons, List.drop_zero, ProbOracleComp.run_bind,
    ProbOracleComp.run_map, ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure, pure_bind,
    hne, Bool.false_eq_true, ↓reduceIte, hsp, hdec, List.take_of_length_le hlen, Option.elim_some]

/-- **Exact advantage `1 - (2 ^ n)⁻¹`** of `malleableWordCCA2Attack` against
`addMalleableTagWord E`. -/
theorem advantage_malleableWordCCA2Attack_eq {E : WordKEM} (hCorr : E.Correct)
    (hWF : E.WellFormed) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (kemCCA2RealGame (addMalleableTagWord E) malleableWordCCA2Attack n))
        (ProbComp.eval (kemCCA2IdealGame (addMalleableTagWord E) id malleableWordCCA2Attack n)) =
      1 - ((2 : ℝ≥0) ^ n)⁻¹ := by
  have hReal : ProbComp.eval (kemCCA2RealGame (addMalleableTagWord E) malleableWordCCA2Attack n) =
      PMF.pure true := by
    rw [eval_kemCCA2RealGame_eq_run]
    simp only [malleableWordCCA2Attack, KEMCCA2Adversary.ofPostChallenge, addMalleableTagWord,
      ProbOracleComp.run_pure, pure_bind, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun enc henc => ?_
    simpa only [malleableWordCCA2Attack, KEMCCA2Adversary.ofPostChallenge, addMalleableTagWord,
      beq_self_eq_true, ProbComp.eval_pure] using
      congrArg ProbComp.eval (run_malleableWordCCA2Attack hCorr hWF n hkeys henc enc.1)
  let μ : PMF (BitString n) := ProbComp.eval (do
    let keys ← E.keyGen n
    let enc ← E.encaps n keys.1
    return BitString.ofList n enc.1)
  have hIdeal : ProbComp.eval (kemCCA2IdealGame (addMalleableTagWord E) id
      malleableWordCCA2Attack n) =
      μ.bind fun v => (PMF.uniformOfFintype (BitString n)).bind fun s =>
        (PMF.pure v).map fun s' => decide (s' = s) := by
    rw [eval_kemCCA2IdealGame_eq_run]
    simp only [μ, malleableWordCCA2Attack, KEMCCA2Adversary.ofPostChallenge, addMalleableTagWord,
      id_eq, ProbOracleComp.run_pure, BitString.eval_sampleList, BitString.uniformList, pure_bind,
      pmf_norm]
    peel_binds keys enc s
    have hrun := congrArg ProbComp.eval
      (run_malleableWordCCA2Attack hCorr hWF n keys_mem enc_mem (List.ofFn s))
    simp only [malleableWordCCA2Attack, KEMCCA2Adversary.ofPostChallenge, addMalleableTagWord,
      ProbComp.eval_pure] at hrun
    rw [hrun]
    have hkLen := (hWF.encaps_length n keys.1 enc (hWF.pk_length n keys keys_mem) enc_mem).1
    congr 1
    simp only [beq_eq_decide, decide_eq_decide]
    exact ⟨fun h => by rw [h, BitString.ofList_ofFn],
      fun h => by rw [← h, BitString.ofFn_ofList hkLen]⟩
  rw [hReal, hIdeal, Game.advantage_pure_true_left, Game.failProbability_eq,
    Game.succProbability_bind_uniformOfFintype_decide_eq]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

/-- **Checked negative witness for `WordKEM.INDCCA2` (Phase-2 query attack)**: wrapping any correct
well-formed `WordKEM` with `addMalleableTagWord` breaks `WordKEM.INDCCA2`. -/
theorem not_wordINDCCA2_addMalleableTagWord {E : WordKEM} (hCorr : E.Correct) (hWF : E.WellFormed) :
    ¬ (addMalleableTagWord E).INDCCA2 id := by
  intro hSec
  refine not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (negligible_of_eventually_le (hSec _ isPPT_malleableWordCCA2Attack)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩))
  dsimp only
  rw [advantage_malleableWordCCA2Attack_eq hCorr hWF n]
  exact le_tsub_of_add_le_left ((add_le_add_left (by
    simpa only [one_div] using inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) (by omega)))
    (1 / 2)).trans_eq (by norm_num))

/-- Witness `WordKEM` whose decapsulation answers a special pre-challenge trigger `[false]` with the
encapsulated key while honest ciphertexts are `[true]`: exercises Phase-1 pre-challenge queries and
saved-state propagation with `0` Phase-2 queries. -/
def preChallengeLeakWordKEM : WordKEM where
  pkLen n := n
  ctLen _ := 1
  ctSpace _ ct := ct.length == 1
  keyGen n := pure (List.replicate n false, List.replicate n false)
  encaps n _ := pure (List.replicate n false, [true])
  decaps n sk ct := if ct.length == 1 && sk.length == n then some sk else none

/-- Certified `KEMCCA2Adversary` making `1` Phase-1 query (`[false]`) and `0` Phase-2 queries,
passing the recovered key through `state` to break `preChallengeLeakWordKEM`. -/
def preChallengeLeakAttack : KEMCCA2Adversary where
  phase1 n _ := do
    let reply ← List.take (n + 1) <$> ProbOracleComp.query ((), [false])
    return ((Decoder.option Decoder.bits).decode reply).getD []
  phase2 _ state chal :=
    let (_, kChal, _) := decKEMChallenge.decode chal
    pure (state == kChal)

/-- **Uniform strict oracle-PPT certificate** for `preChallengeLeakAttack`. -/
theorem isPPT_preChallengeLeakAttack : preChallengeLeakAttack.IsPPT where
  phase1 := by
    have _ := (Decoder.option Decoder.bits).computableInPolyTime
    unfold preChallengeLeakAttack
    realize_oracle_ppt
  phase2 := by
    unfold preChallengeLeakAttack
    realize_oracle_ppt

/-- `preChallengeLeakAttack` makes at most `1` Phase-1 query and `0` Phase-2 queries. -/
private theorem isQueryBounded_preChallengeLeakAttack :
    preChallengeLeakAttack.IsQueryBounded (fun _ => 1) (fun _ => 0) := by
  refine ⟨fun n _ => ?_, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩
  simp only [preChallengeLeakAttack]
  refine OracleComp.IsCostBounded.bind ?_ (fun _ => OracleComp.IsCostBounded.pure _ 0)
  simp only [OracleComp.isCostBounded_map_iff]
  exact OracleComp.IsCostBounded.query (Sum.inr ((), [false]))

/-- **Exact advantage `1 - (2 ^ n)⁻¹`** of the Phase-1-only attacker `preChallengeLeakAttack`
against `preChallengeLeakWordKEM`. -/
theorem advantage_preChallengeLeakAttack_eq (n : ℕ) :
    Game.advantage
        (ProbComp.eval (kemCCA2RealGame preChallengeLeakWordKEM preChallengeLeakAttack n))
        (ProbComp.eval (kemCCA2IdealGame preChallengeLeakWordKEM id preChallengeLeakAttack n)) =
      1 - ((2 : ℝ≥0) ^ n)⁻¹ := by
  have hTake : (encSilentOption encBits (some (List.replicate n false))).length ≤ n + 1 := by
    simp only [encSilentOption_some, encBits_apply, List.length_cons, List.length_replicate, le_rfl]
  have hReal : ProbComp.eval (kemCCA2RealGame preChallengeLeakWordKEM preChallengeLeakAttack n) =
      PMF.pure true := by
    rw [eval_kemCCA2RealGame_eq_run]
    simp only [preChallengeLeakWordKEM, preChallengeLeakAttack, ProbOracleComp.run_bind,
      ProbOracleComp.run_map, ProbOracleComp.run_query, ProbOracleComp.run_pure, List.length_cons,
      List.length_nil, Nat.zero_add, List.length_replicate, beq_self_eq_true, Bool.and_self,
      ↓reduceIte, map_pure, pure_bind, List.take_of_length_le hTake, Decoder.decode_enc,
      Option.getD_some, ProbComp.eval_pure]
  have hIdeal : ProbComp.eval (kemCCA2IdealGame preChallengeLeakWordKEM id
      preChallengeLeakAttack n) =
      (PMF.pure (BitString.ofList n (List.replicate n false))).bind fun v =>
        (PMF.uniformOfFintype (BitString n)).bind fun s =>
          (PMF.pure v).map fun s' => decide (s' = s) := by
    rw [eval_kemCCA2IdealGame_eq_run]
    simp only [preChallengeLeakWordKEM, preChallengeLeakAttack, id_eq, ProbOracleComp.run_bind,
      ProbOracleComp.run_map, ProbOracleComp.run_query, ProbOracleComp.run_pure, List.length_cons,
      List.length_nil, Nat.zero_add, List.length_replicate, beq_self_eq_true, Bool.and_self,
      ↓reduceIte, map_pure, pure_bind, List.take_of_length_le hTake, Decoder.decode_enc,
      Option.getD_some, BitString.eval_sampleList, BitString.uniformList, pmf_norm]
    peel_binds s
    congr 1
    simp only [beq_eq_decide, decide_eq_decide]
    exact ⟨fun h => by rw [h, BitString.ofList_ofFn],
      fun h => by rw [← h, BitString.ofFn_ofList (List.length_replicate)]⟩
  rw [hReal, hIdeal, Game.advantage_pure_true_left, Game.failProbability_eq,
    Game.succProbability_bind_uniformOfFintype_decide_eq]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

/-- **Checked negative witness for `WordKEM.INDCCA2` (Phase-1 pre-challenge query attack)**. -/
theorem not_wordINDCCA2_preChallengeLeak : ¬ preChallengeLeakWordKEM.INDCCA2 id := by
  intro hSec
  refine not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (negligible_of_eventually_le (hSec _ isPPT_preChallengeLeakAttack)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩))
  dsimp only
  rw [advantage_preChallengeLeakAttack_eq n]
  exact le_tsub_of_add_le_left ((add_le_add_left (by
    simpa only [one_div] using inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) (by omega)))
    (1 / 2)).trans_eq (by norm_num))

/-- Compressing (`ctLen n = n + 1 > n`) constant-key `WordKEM` with implicit rejection on valid
ciphertexts, witnessing non-vacuity of `c2priGame`, `c2priOracleGame`, `WordKEM.C2PRI`, and
`WordKEM.C2PRIOracle`. -/
def constKeyWordKEM : WordKEM where
  pkLen n := n
  ctLen n := n + 1
  ctSpace n ct := ct.length == n + 1
  keyGen n := pure (List.replicate n false, List.replicate n false)
  encaps n _ := pure (List.replicate n false, List.replicate (n + 1) false)
  decaps n _ ct := if ct.length == n + 1 then some (List.replicate n false) else none

/-- Explicit second-preimage attacker flipping the leading bit of `ct*` for `constKeyWordKEM`. -/
def constKeyC2PRIAttack (chal : C2PRIChallenge) : ProbComp (List Bool) :=
  pure ((!(chal.ct.headD false)) :: chal.ct.tail)

/-- Oracle counterpart of `constKeyC2PRIAttack` (making `0` decapsulation queries). -/
def constKeyC2PRIOracleAttack (chal : C2PRIOracleChallenge) :
    FunctionOracleComp Unit (List Bool) :=
  pure ((!(chal.ct.headD false)) :: chal.ct.tail)

/-- **Uniform strict-PPT certificate** for `constKeyC2PRIAttack`. -/
theorem isPPTOn_constKeyC2PRIAttack : IsPPTOn encC2PRIChallenge encBits constKeyC2PRIAttack := by
  realize_ppt [constKeyC2PRIAttack]

/-- **Uniform strict oracle-PPT certificate** for `constKeyC2PRIOracleAttack`. -/
theorem isOraclePPTOn_constKeyC2PRIOracleAttack :
    IsOraclePPTOn encC2PRIOracleChallenge encBits constKeyC2PRIOracleAttack := by
  realize_oracle_ppt [constKeyC2PRIOracleAttack]

private theorem flipHead_c2priWin (n : ℕ) :
    isC2PRIWin (constKeyWordKEM.toKEM n) (List.replicate n false)
      (List.replicate (n + 1) false) (List.replicate n false)
      ((!((List.replicate (n + 1) false).headD false)) :: (List.replicate (n + 1) false).tail) =
      true := by
  rw [isC2PRIWin_eq_true_iff]
  refine ⟨fun h => ?_, ?_⟩
  · have hhead := congrArg (List.headD · false) h
    simp only [List.replicate_succ, List.headD_cons, Bool.not_false, Bool.true_eq_false] at hhead
  · simp only [WordKEM.toKEM, constKeyWordKEM, List.replicate_succ, List.headD_cons, List.tail_cons,
      List.length_cons, List.length_replicate, beq_self_eq_true, ↓reduceIte]

/-- **Checked negative witness for `typedC2PRIExperiment` (success probability = 1)**. -/
theorem typedConstKey_c2pri_succProbability_eq_one (n : ℕ) :
    Experiment.succProbability (typedC2PRIExperiment (constKeyWordKEM.toKEM n)
      fun _ _ ct _ => pure ((!(ct.headD false)) :: ct.tail)) = 1 := by
  have hkg : (constKeyWordKEM.toKEM n).keyGen =
      pure (List.replicate n false, List.replicate n false) := rfl
  have henc : (constKeyWordKEM.toKEM n).encaps (List.replicate n false) =
      pure (List.replicate (n + 1) false, List.replicate n false) := by
    simp only [WordKEM.toKEM, constKeyWordKEM, map_pure]
  have hEval : ProbComp.eval (typedC2PRIExperiment (constKeyWordKEM.toKEM n)
      fun _ _ ct _ => pure ((!(ct.headD false)) :: ct.tail)) = PMF.pure true := by
    simp only [typedC2PRIExperiment, hkg, henc, pure_bind, ProbComp.eval_pure, flipHead_c2priWin n]
  simp only [Experiment.succProbability, hEval, Game.succProbability, PMF.pure_apply, ↓reduceIte,
    ENNReal.toNNReal_one]

/-- **Checked negative witness for `typedC2PRIOracleExperiment` (success probability = 1)**. -/
theorem typedConstKey_c2priOracle_succProbability_eq_one (n : ℕ) :
    Experiment.succProbability (typedC2PRIOracleExperiment (constKeyWordKEM.toKEM n)
      fun _ ct _ => pure ((!(ct.headD false)) :: ct.tail)) = 1 := by
  have hEq : typedC2PRIOracleExperiment (constKeyWordKEM.toKEM n)
      (fun _ ct _ => pure ((!(ct.headD false)) :: ct.tail)) =
      typedC2PRIExperiment (constKeyWordKEM.toKEM n)
        (fun _ _ ct _ => pure ((!(ct.headD false)) :: ct.tail)) := by
    simp only [typedC2PRIOracleExperiment, typedC2PRIExperiment, ProbOracleComp.run_pure]
  rw [hEq]
  exact typedConstKey_c2pri_succProbability_eq_one n

/-- **Checked negative witness for `c2priGame` (success probability = 1)**. -/
theorem succProbability_c2priGame_constKey_eq_one (n : ℕ) :
    Game.succProbability (ProbComp.eval (c2priGame constKeyWordKEM constKeyC2PRIAttack n)) = 1 := by
  have hkg : constKeyWordKEM.keyGen n = pure (List.replicate n false, List.replicate n false) := rfl
  have henc : constKeyWordKEM.encaps n (List.replicate n false) =
      pure (List.replicate n false, List.replicate (n + 1) false) := rfl
  have hEval : ProbComp.eval (c2priGame constKeyWordKEM constKeyC2PRIAttack n) = PMF.pure true := by
    simp only [c2priGame, hkg, henc, constKeyC2PRIAttack, pure_bind, ProbComp.eval_pure,
      flipHead_c2priWin n]
  simp only [hEval, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- **Checked negative witness for `c2priOracleGame` (success probability = 1)**. -/
theorem succProbability_c2priOracleGame_constKey_eq_one (n : ℕ) :
    Game.succProbability
      (ProbComp.eval (c2priOracleGame constKeyWordKEM constKeyC2PRIOracleAttack n)) = 1 := by
  have hkg : constKeyWordKEM.keyGen n = pure (List.replicate n false, List.replicate n false) := rfl
  have henc : constKeyWordKEM.encaps n (List.replicate n false) =
      pure (List.replicate n false, List.replicate (n + 1) false) := rfl
  have hEval : ProbComp.eval (c2priOracleGame constKeyWordKEM constKeyC2PRIOracleAttack n) =
      PMF.pure true := by
    simp only [c2priOracleGame, hkg, henc, constKeyC2PRIOracleAttack, OracleComp.interpret_pure,
      StateT.run_pure, pure_bind, ProbComp.eval_pure, flipHead_c2priWin n]
  simp only [hEval, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- **Checked refutation of `WordKEM.C2PRI`** for `constKeyWordKEM`. -/
theorem not_wordC2PRI_constKey : ¬ constKeyWordKEM.C2PRI := by
  intro hSec
  have hneg := hSec constKeyC2PRIAttack isPPTOn_constKeyC2PRIAttack
  simp only [succProbability_c2priGame_constKey_eq_one] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- **Checked refutation of `WordKEM.C2PRIOracle`** for `constKeyWordKEM`. -/
theorem not_wordC2PRIOracle_constKey : ¬ constKeyWordKEM.C2PRIOracle := by
  intro hSec
  have hneg := hSec constKeyC2PRIOracleAttack isOraclePPTOn_constKeyC2PRIOracleAttack
  simp only [succProbability_c2priOracleGame_constKey_eq_one] at hneg
  exact not_negligible_const one_ne_zero hneg

private example :
    -- `constKeyWordKEM` is efficient, well-formed, correct, and compressing (`ctLen n > n`)
    constKeyWordKEM.Efficient ∧ constKeyWordKEM.WellFormed ∧ constKeyWordKEM.Correct ∧
      (∀ n, n < constKeyWordKEM.ctLen n) ∧
    -- `preChallengeLeakWordKEM` is efficient, well-formed, and correct, with a (1, 0)-query attack
    preChallengeLeakWordKEM.Efficient ∧ preChallengeLeakWordKEM.WellFormed ∧
      preChallengeLeakWordKEM.Correct ∧
      preChallengeLeakAttack.IsQueryBounded (fun _ => 1) (fun _ => 0) := by
  have hConstWF : constKeyWordKEM.WellFormed :=
    ⟨fun _ _ h => by supp_cases h [constKeyWordKEM]; exact List.length_replicate,
     fun _ _ _ _ h => by
       supp_cases h [constKeyWordKEM]; exact ⟨List.length_replicate, List.length_replicate⟩,
     fun _ _ h => by simpa only [constKeyWordKEM, beq_iff_eq] using h,
     fun _ _ _ _ h => by
       simp only [constKeyWordKEM] at h; split_ifs at h
       exact (Option.some.inj h).symm ▸ List.length_replicate⟩
  have hConstCorr : constKeyWordKEM.Correct := fun _ _ _ _ h => by
    supp_cases h [constKeyWordKEM]
    simp only [constKeyWordKEM, List.length_replicate, beq_self_eq_true, ↓reduceIte, and_self]
  have hPreWF : preChallengeLeakWordKEM.WellFormed :=
    ⟨fun _ _ h => by supp_cases h [preChallengeLeakWordKEM]; exact List.length_replicate,
     fun _ _ _ _ h => by
       supp_cases h [preChallengeLeakWordKEM]; exact ⟨List.length_replicate, rfl⟩,
     fun _ _ h => by simpa only [preChallengeLeakWordKEM, beq_iff_eq] using h,
     fun _ _ _ _ h => by
       simp only [preChallengeLeakWordKEM] at h; split_ifs at h with hlen
       exact (Option.some.inj h).symm ▸ (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hlen).2)⟩
  have hPreCorr : preChallengeLeakWordKEM.Correct := fun _ _ hk _ he => by
    supp_cases hk [preChallengeLeakWordKEM]
    supp_cases he [preChallengeLeakWordKEM]
    simp only [preChallengeLeakWordKEM, List.length_cons, List.length_nil, Nat.zero_add,
      List.length_replicate, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self]
  refine ⟨⟨by realize_ppt [constKeyWordKEM], by realize_ppt [constKeyWordKEM],
      by realize_ppt [constKeyWordKEM], by realize_ppt [constKeyWordKEM],
      by realize_ppt [constKeyWordKEM], by realize_ppt [constKeyWordKEM]⟩,
    hConstWF, hConstCorr, fun n => Nat.lt_succ_self n,
    ⟨by realize_ppt [preChallengeLeakWordKEM], by realize_ppt [preChallengeLeakWordKEM],
      by realize_ppt [preChallengeLeakWordKEM], by realize_ppt [preChallengeLeakWordKEM],
      by realize_ppt [preChallengeLeakWordKEM], by realize_ppt [preChallengeLeakWordKEM]⟩,
    hPreWF, hPreCorr, isQueryBounded_preChallengeLeakAttack⟩

end NegativeWitnesses

end Cslib.Crypto.Protocols.KEM.HybridCombiner
