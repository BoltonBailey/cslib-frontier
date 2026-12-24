/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Configuration
public import CslibFrontier.Computability.Probabilistic.Realization.OpenOracleSimulation
public import CslibFrontier.Crypto.Computational.GMW.Simulator
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Crypto.Computational.GMW.Soundness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Sequential soundness amplification for the 3-copy GMW zero-knowledge protocol

This module sequentially composes `k n` independent executions of the 3-copy masked-3SAT GMW
protocol (`CslibFrontier.Crypto.Computational.GMW.Protocol`), where `generator` maps seeds of
length `m` to words of length `length m`. Perfect completeness (`acceptProb = 1`) is preserved for
every `k`. If `3 * m + 1 ≤ length m` for all `m`, the soundness error drops from `1 / 3` to
`(1 / 3) ^ (k n)` against arbitrary unbounded stateful provers, again for every `k`.

Computational zero-knowledge is proved in
`CslibFrontier.Crypto.Computational.GMW.Sequential.Simulator`, which builds `gmwSeqSimulator` from
the single-session attempts of `CslibFrontier.Crypto.Computational.GMW.Simulator` and the
machine-slicing primitives of Section 2 below. It holds
against arbitrary uniform strict oracle PPT malicious verifiers when the map `f` from instances to
formulas is computable in polynomial time and `k` is computable in polynomial time in unary
(`ComputableInPolyTime k encUnary encUnary`), and it is conditional: under `PseudorandomGenerator`
it covers instance, witness and auxiliary-input families computable in polynomial time from the
unary parameter, and under `AdvicePRG` it covers arbitrary such families of polynomially bounded
length. In both cases the witnesses are valid `ThreeSAT` witnesses.

## Main definitions

* `Cslib.Crypto.GMW.seqStep`, `Cslib.Crypto.GMW.runSeq`: multi-session deterministic state handler
  for `k` sequential two-round GMW sessions.
* `Cslib.Crypto.GMW.gmwSeqProver`, `Cslib.Crypto.GMW.gmwSeqInteract`: honest sequential prover and
  its `ProbComp` interaction realization.
* `Cslib.Crypto.GMW.gmwSeqVerifier`: sequentially amplified GMW verifier running `gmwVerifier`
  `k n` times and accepting iff all `k n` executions accept.
* `Cslib.Crypto.GMW.encBudgetedConfig`: the encoding of a machine configuration with its remaining
  step and query budgets, the state of `oneSessionStep`.

## Main results

* `Cslib.Crypto.GMW.isOraclePPTOn_gmwSeqVerifier`: `gmwSeqVerifier` is `IsOraclePPTOn`.
* `Cslib.Crypto.GMW.isPPTOn_gmwSeqInteract`: `gmwSeqInteract` is `IsPPTOn`.
* `Cslib.Crypto.GMW.acceptProb_gmwSeqVerifier_gmwSeqProver`: perfect completeness
  (`acceptProb = 1`).
* `Cslib.Crypto.GMW.acceptProb_replicate_all_succ_eq_tsum`,
  `Cslib.Crypto.GMW.acceptProb_replicate_all_le_within`,
  `Cslib.Crypto.GMW.acceptProb_replicate_all_le`, `Cslib.Crypto.GMW.acceptProb_gmwSeqVerifier_le`:
  sequential soundness amplification (`acceptProb ≤ (1 / 3) ^ (k n)`).
-/

@[expose] public section

namespace Cslib.Crypto.GMW

open Probability Complexity Logic.PL Turing.MultiTapeTM Turing.MultiTapeMachine
open scoped NNReal ENNReal

/-! ### Section 1: Sequential multi-session prover, verifier, completeness, and soundness -/

/-- Multi-session deterministic transition for sequential two-round GMW executions.
The state `(inRound2, coinsList)` tracks whether the current session is waiting for its first
query (`false`) or second query (`true`), together with the remaining list of per-session prover
`ProverCoins`. Once `coinsList` is exhausted, subsequent queries return `[]`. -/
def seqStep (reply1 reply2 : ProverCoins → List Bool → List Bool)
    (q : List Bool) (s : Bool × List ProverCoins) :
    List Bool × (Bool × List ProverCoins) :=
  match s.2 with
  | [] => ([], (false, []))
  | coins :: rest =>
    if s.1 then
      (reply2 coins (BitString.listRow 3 0 q), (false, rest))
    else
      (reply1 coins q, (true, coins :: rest))

/-- Run a `FunctionOracleComp Unit` program against `seqStep` with honest GMW reply functions inside
`ProbComp`. -/
def runSeq {α : Type} (generator : List Bool → List Bool) (s m : ℕ) (φ : CNF ℕ)
    (prog : FunctionOracleComp Unit α)
    (st : Bool × List ProverCoins) :
    ProbComp (α × (Bool × List ProverCoins)) :=
  (OracleComp.interpret (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
    (fun q state => pure (seqStep (honestReply1 generator m φ) (honestReply2 s φ) q.2 state)))
    prog).run st

@[simp] theorem runSeq_pure {α : Type} (generator : List Bool → List Bool) (s m : ℕ) (φ : CNF ℕ)
    (a : α) (st : Bool × List ProverCoins) :
    runSeq generator s m φ (pure a) st = pure (a, st) := rfl

theorem runSeq_bind {α β : Type} (generator : List Bool → List Bool) (s m : ℕ) (φ : CNF ℕ)
    (prog : FunctionOracleComp Unit α) (next : α → FunctionOracleComp Unit β)
    (st : Bool × List ProverCoins) :
    runSeq generator s m φ (prog >>= next) st =
      (runSeq generator s m φ prog st >>= fun x => runSeq generator s m φ (next x.1) x.2) := by
  simp only [runSeq, OracleComp.interpret_bind, StateT.run_bind]

theorem runSeq_map {α β : Type} (generator : List Bool → List Bool) (s m : ℕ) (φ : CNF ℕ)
    (f : α → β) (prog : FunctionOracleComp Unit α)
    (st : Bool × List ProverCoins) :
    runSeq generator s m φ (f <$> prog) st =
      Prod.map f id <$> runSeq generator s m φ prog st := by
  simp only [runSeq, OracleComp.interpret_map, StateT.run_map]
  rfl

@[simp] theorem runSeq_sample {α : Type} (generator : List Bool → List Bool) (s m : ℕ) (φ : CNF ℕ)
    (prog : ProbComp α) (st : Bool × List ProverCoins) :
    runSeq generator s m φ (ProbOracleComp.sample prog) st = (·, st) <$> prog := by
  simp only [runSeq, ProbOracleComp.interpret_sample, OracleComp.run_interpret_lift,
    ProbComp.interpret_unifFin]

@[simp] theorem runSeq_query (generator : List Bool → List Bool) (s m : ℕ) (φ : CNF ℕ)
    (q : Unit × List Bool) (st : Bool × List ProverCoins) :
    runSeq generator s m φ (ProbOracleComp.query q) st =
      pure (seqStep (honestReply1 generator m φ) (honestReply2 s φ) q.2 st) := by
  simp only [runSeq, ProbOracleComp.interpret_query]
  rfl

theorem eval_runSeq {α : Type} (generator : List Bool → List Bool) (s m : ℕ) (φ : CNF ℕ)
    (prog : FunctionOracleComp Unit α) (st : Bool × List ProverCoins) :
    ProbComp.eval (runSeq generator s m φ prog st) =
      ProbOracleComp.runWith
        (fun q state =>
          PMF.pure (seqStep (honestReply1 generator m φ) (honestReply2 s φ) q.2 state))
        prog st := by
  simpa [runSeq] using ProbOracleComp.eval_run_interpret_eq_runWith
    (fun q state => pure (seqStep (honestReply1 generator m φ) (honestReply2 s φ) q.2 state))
    prog st

/-- The honest sequential GMW prover for `k` executions on a 3SAT formula `φ` and witness `w`.
On the first query it samples `k` independent `ProverCoins` from `sampleHonestCoins s φ w` and
answers up to `k` two-round sessions via `seqStep`. -/
noncomputable def gmwSeqProver (generator : List Bool → List Bool) (s m : ℕ)
    (φ : CNF ℕ) (w : List Bool) (k : ℕ) : Prover Unit where
  State := Option (Bool × List ProverCoins)
  init := none
  respond q state := match state with
    | none =>
      (ProbComp.eval (OracleComp.replicate k (sampleHonestCoins s φ w))).map fun coinsList =>
        let step := seqStep (honestReply1 generator m φ) (honestReply2 s φ) q.2 (false, coinsList)
        (step.1, some step.2)
    | some st =>
      let step := seqStep (honestReply1 generator m φ) (honestReply2 s φ) q.2 st
      PMF.pure (step.1, some step.2)

theorem run_gmwSeqProver_fst {α : Type} (generator : List Bool → List Bool) (s m : ℕ)
    (φ : CNF ℕ) (w : List Bool) (k : ℕ) (prog : FunctionOracleComp Unit α) :
    ((gmwSeqProver generator s m φ w k).run prog
        (gmwSeqProver generator s m φ w k).init).map Prod.fst =
      ProbComp.eval (do
        let coinsList ← OracleComp.replicate k (sampleHonestCoins s φ w)
        Prod.fst <$> runSeq generator s m φ prog (false, coinsList)) := by
  simpa only [Prover.run, gmwSeqProver, eval_runSeq, pmf_norm] using
    ProbOracleComp.runWith_map_fst_simulation_of_invariant
      (gmwSeqProver generator s m φ w k).respond _
      (fun
        | none => (ProbComp.eval (OracleComp.replicate k (sampleHonestCoins s φ w))).map (false, ·)
        | some st => PMF.pure st)
      (fun _ => True) (by simp)
      (fun _ st _ => by cases st <;> simp [gmwSeqProver, PMF.bind_map, Function.comp_def])
      prog none trivial

/-- The PPT program realizing `gmwSeqProver`'s interaction with a verifier `prog`. -/
noncomputable def gmwSeqInteract (generator : List Bool → List Bool) (s m : ℕ) (φ : CNF ℕ)
    (w : List Bool) (k : ℕ) (prog : FunctionOracleComp Unit (List Bool)) : ProbComp
    (List Bool) := do
  let coinsList ← OracleComp.replicate k (sampleHonestCoins s φ w)
  let p ← runSeq generator s m φ prog (false, coinsList)
  return p.1

theorem eval_gmwSeqInteract (generator : List Bool → List Bool) (s m : ℕ) (φ : CNF ℕ)
    (w : List Bool) (k : ℕ) (prog : FunctionOracleComp Unit (List Bool)) :
    ProbComp.eval (gmwSeqInteract generator s m φ w k prog) =
      ((gmwSeqProver generator s m φ w k).run prog
        (gmwSeqProver generator s m φ w k).init).map Prod.fst := by
  simpa only [gmwSeqInteract, bind_pure_comp] using
    (run_gmwSeqProver_fst generator s m φ w k prog).symm

/-- Encode the multi-session prover state `(inRound2, coinsList)`. -/
abbrev encSeqState : (Bool × List ProverCoins) ↪ List Bool :=
  encProd encBool (encList encProverCoins)

/-- `seqStep` with the honest GMW reply functions is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_seqStep {α : Type} {input : α ↪ List Bool}
    {generator : List Bool → List Bool} {s m : α → ℕ} {φ : α → CNF ℕ}
    {q : α → List Bool} {st : α → Bool × List ProverCoins}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hs : ComputableInPolyTime s input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hφ : ComputableInPolyTime φ input encCNF)
    (hq : ComputableInPolyTime q input encBits)
    (hst : ComputableInPolyTime st input encSeqState) :
    ComputableInPolyTime
      (fun a => seqStep (honestReply1 generator (m a) (φ a)) (honestReply2 (s a) (φ a))
        (q a) (st a))
      input (encProd encBits encSeqState) := by
  have h : ComputableInPolyTime
      (fun a => if (st a).2.isEmpty then ([], (false, []))
        else if (st a).1 then
          (honestReply2 (s a) (φ a) ((st a).2.headD ⟨[], []⟩) (BitString.listRow 3 0 (q a)),
            (false, (st a).2.tail))
        else (honestReply1 generator (m a) (φ a) ((st a).2.headD ⟨[], []⟩) (q a), (true, (st a).2)))
      input (encProd encBits encSeqState) := by fun_prop
  exact (congrArg (ComputableInPolyTime · _ _) (funext fun a => by
    rcases h' : (st a).2 with _ | ⟨_, _⟩ <;> simp [seqStep, h'])).mp h

theorem isPPTOn_runSeq_honest {α Caller : Type} {enc : α ↪ List Bool}
    {input : Caller ↪ List Bool}
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool)}
    {generator : List Bool → List Bool}
    {n s m : Caller → ℕ} {a : Caller → α} {z : Caller → List Bool}
    {φ : Caller → CNF ℕ} {coinsList : Caller → List ProverCoins}
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, a, z) => Vstar n a z))
    (hg : ComputableInPolyTime generator encBits encBits)
    (hn : ComputableInPolyTime n input encUnary)
    (hs : ComputableInPolyTime s input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (ha : ComputableInPolyTime a input enc)
    (hz : ComputableInPolyTime z input encBits)
    (hφ : ComputableInPolyTime φ input encCNF)
    (hcoins : ComputableInPolyTime coinsList input (encList encProverCoins)) :
    IsPPTOn input (encProd encBits encSeqState)
      (fun c => runSeq generator (s c) (m c) (φ c)
        (Vstar (n c) (a c) (z c)) (false, coinsList c)) := by
  refine hV.run_interpret_preprocess_of_bounded_growth (operationEncoding := encFinEnum Unit)
    (stateEncoding := encSeqState) (prepare := fun c => (n c, a c, z c)) (growth := fun _ _ => 0)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun _ _ => True) (fun _ => trivial) (.const 0) fun _ _ state _ _ hresult => ?_
  supp_cases hresult
  rcases state with ⟨_ | _, _ | ⟨_, _⟩⟩ <;> simp [seqStep, encSeqState]

section

attribute [local fun_prop] isPPTOn_runSeq_honest

/-- `gmwSeqInteract` is uniform strict PPT whenever `k` is computable in polynomial time. -/
theorem isPPTOn_gmwSeqInteract {α : Type} {enc : α ↪ List Bool}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ} {f : α → CNF ℕ}
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool)}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = length s.length)
    (hf : ComputableInPolyTime f enc encCNF)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, a, z) => Vstar n a z)) :
    IsPPTOn (encInstanceWitnessAuxInput enc) encBits
      (fun (n, a, w, z) =>
        gmwSeqInteract generator (n + 7) (length (n + 7)) (f a) w (k n)
          (Vstar n a z)) := by
  have _ := PRG.polyTime_length hg hlen
  realize_ppt [gmwSeqInteract]

end

/-- The sequentially amplified GMW verifier: execute `gmwVerifier` `k n` times and accept iff all
`k n` executions accept. -/
noncomputable def gmwSeqVerifier {α : Type} (generator : List Bool → List Bool) (length : ℕ → ℕ)
    (f : α → CNF ℕ) (k : ℕ → ℕ) (n : ℕ) (a : α) : FunctionOracleComp Unit Bool :=
  (fun bs => bs.all id) <$> OracleComp.replicate (k n) (gmwVerifier generator length f n a)

@[fun_prop]
theorem isOraclePPTOn_gmwSeqVerifier {α : Type} {enc : α ↪ List Bool}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ} {f : α → CNF ℕ}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = length s.length)
    (hf : ComputableInPolyTime f enc encCNF)
    (hk : ComputableInPolyTime k encUnary encUnary) :
    IsOraclePPTOn (encProd encUnary enc) encBool
      (fun p : ℕ × α => gmwSeqVerifier generator length f k p.1 p.2) := by
  have _ := isOraclePPTOn_gmwVerifier (enc := enc) hg hlen hf
  realize_oracle_ppt [gmwSeqVerifier]

private theorem runSeq_gmwVerifier {α : Type} (generator : List Bool → List Bool)
    (length : ℕ → ℕ) (f : α → CNF ℕ) (n : ℕ) (a : α)
    (coins : ProverCoins) (rest : List ProverCoins) :
    runSeq generator (n + 7) (length (n + 7)) (f a)
        (gmwVerifier generator length f n a) (false, coins :: rest) =
      (fun p => (p.1, (false, rest))) <$>
        runTwoRound (honestReply1 generator (length (n + 7)) (f a) coins)
          (honestReply2 (n + 7) (f a) coins)
          (gmwVerifier generator length f n a) .init := by
  simp only [gmwVerifier, runSeq_bind, runSeq_sample, runSeq_query, runSeq_pure,
    runTwoRound_bind, runTwoRound_sample, runTwoRound_query, runTwoRound_pure,
    seqStep, twoRoundStep, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq,
    bind_map_left, map_bind, pure_bind, map_pure]

/-- **Completeness of the sequentially amplified GMW protocol.** When
`ThreeSAT.verifier (f a, w) = true`, `gmwSeqProver` makes `gmwSeqVerifier` accept with
probability `1`. -/
theorem acceptProb_gmwSeqVerifier_gmwSeqProver {α : Type} {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ seed, (generator seed).length = length seed.length)
    (f : α → CNF ℕ) (k : ℕ → ℕ) (n : ℕ) (a : α) {w : List Bool}
    (hw : ThreeSAT.verifier (f a, w) = true) :
    acceptProb (gmwSeqVerifier generator length f k n a)
      (gmwSeqProver generator (n + 7) (length (n + 7)) (f a) w (k n)) = 1 := by
  have hsupp := (PMF.apply_eq_one_iff _ true).mp (by
    simpa only [acceptProb, run_gmwProver_fst] using acceptProb_gmwVerifier_gmwProver hlen f n a hw)
  rw [acceptProb, run_gmwSeqProver_fst, PMF.apply_eq_one_iff]
  refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨PMF.support_nonempty _, fun b hb => ?_⟩
  supp_cases hb [gmwSeqVerifier, runSeq_map, Functor.map_map, Prod.map_fst] with
    ⟨cs, hcs, q, hq, rfl⟩
  generalize k n = K at hcs hq
  induction K generalizing cs q with
  | zero =>
    supp_cases hq [OracleComp.replicate, List.replicate_zero, List.mapM_nil, runSeq_pure]
    rfl
  | succ K ih =>
    supp_cases hcs [OracleComp.replicate_succ] with ⟨c, hc, cs', hcs', rfl⟩
    supp_cases hq [OracleComp.replicate_succ, runSeq_bind, runSeq_map, runSeq_gmwVerifier,
      bind_map_left] with ⟨p, hp, q', hq', rfl⟩
    have hp1 : p.1 = true := Set.mem_singleton_iff.mp <| hsupp ▸ by
      simpa only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] using
        ⟨c, hc, p, hp, rfl⟩
    simp [hp1, ih cs' q' hcs' hq']

/-- One-step state-threaded decomposition for the acceptance probability of `(k + 1)`-fold
sequential repetition of `verifier`. -/
theorem acceptProb_replicate_all_succ_eq_tsum {Operation : Type}
    (verifier : FunctionOracleComp Operation Bool) (P : Prover Operation) (k : ℕ) :
    acceptProb ((fun bs => bs.all id) <$> OracleComp.replicate (k + 1) verifier) P =
      ∑' st : P.State, ProbOracleComp.runWith P.respond verifier P.init (true, st) *
        acceptProb ((fun bs => bs.all id) <$> OracleComp.replicate k verifier)
          { P with init := st } := by
  rw [show ((fun bs => bs.all id) <$> OracleComp.replicate (k + 1) verifier) =
      (verifier >>= fun b => (fun bs => b && bs.all id) <$> OracleComp.replicate k verifier) by
      simp [OracleComp.replicate_succ, map_bind, Functor.map_map],
    acceptProb_eq_acceptProbWith, ProbOracleComp.acceptProbWith_bind, tsum_prod', tsum_bool]
  simp [acceptProb_eq_acceptProbWith, ProbOracleComp.acceptProbWith, PMF.map_comp, PMF.map_apply]

/-- **State-invariant sequential soundness amplification for interactive proofs.** If provers
satisfying an invariant `Adm` (closed under reachable accepting next states `(true, st)`) make
`verifier` accept with probability at most `c`, then running `verifier` `k` times sequentially and
accepting iff all `k` executions accept has soundness error at most `c ^ k` against every prover
satisfying `Adm`. -/
theorem acceptProb_replicate_all_le_within {Operation : Type}
    {verifier : FunctionOracleComp Operation Bool} {c : ℝ≥0∞}
    (Adm : Prover Operation → Prop)
    (hInit : ∀ P : Prover Operation, ∀ st : P.State, Adm P →
      (true, st) ∈ (P.run verifier P.init).support → Adm { P with init := st })
    (hV : ∀ P : Prover Operation, Adm P → acceptProb verifier P ≤ c) :
    ∀ k (P : Prover Operation), Adm P →
      acceptProb ((fun bs => bs.all id) <$> OracleComp.replicate k verifier) P ≤ c ^ k := by
  intro k P hP
  induction k generalizing P with
  | zero => simp [acceptProb, OracleComp.replicate]
  | succ k ih =>
    rw [acceptProb_replicate_all_succ_eq_tsum, pow_succ', ← Prover.run_eq_runWith]
    refine (tsum_le_tsum (g := fun st => (P.run verifier P.init) (true, st) * c ^ k) fun st =>
      (em ((true, st) ∈ (P.run verifier P.init).support)).elim
        (fun h => mul_le_mul_right (ih _ (hInit P st hP h)) _)
        (fun h => by simp [(PMF.apply_eq_zero_iff _ _).mpr h])).trans ?_
    rw [ENNReal.tsum_mul_right, ← acceptProb_eq_tsum]
    exact mul_le_mul_left (hV P hP) _

/-- **Sequential soundness amplification for interactive proofs.** If no stateful prover makes
`verifier` accept with probability greater than `c`, then running `verifier` `k` times sequentially
and accepting iff all `k` executions accept has soundness error at most `c ^ k` against every
unbounded stateful prover `P`. -/
theorem acceptProb_replicate_all_le {Operation : Type}
    {verifier : FunctionOracleComp Operation Bool} {c : ℝ≥0∞}
    (hV : ∀ P : Prover Operation, acceptProb verifier P ≤ c)
    (k : ℕ) (P : Prover Operation) :
    acceptProb ((fun bs => bs.all id) <$> OracleComp.replicate k verifier) P ≤ c ^ k :=
  acceptProb_replicate_all_le_within (fun _ => True) (fun _ _ _ _ => trivial)
    (fun Q _ => hV Q) k P trivial

/-- **Soundness of the sequentially amplified GMW protocol.** When `f a ∉ ThreeSAT` and
`3 * m + 1 ≤ length m` for all `m`, no unbounded stateful prover `P` makes `gmwSeqVerifier`
accept with probability greater than `(1 / 3) ^ (k n)`. -/
theorem acceptProb_gmwSeqVerifier_le {α : Type} {generator : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ seed, (generator seed).length = length seed.length)
    (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    (f : α → CNF ℕ) (k : ℕ → ℕ) (n : ℕ) (a : α) (hnot : f a ∉ ThreeSAT) (P : Prover Unit) :
    acceptProb (gmwSeqVerifier generator length f k n a) P ≤ (1 / 3 : ℝ≥0∞) ^ (k n) :=
  acceptProb_replicate_all_le (acceptProb_gmwVerifier_le hlen hstretch f n a hnot) (k n) P

/-! ### Section 2: Query-budgeted machine slicing (`sessionStep`) -/

/-- Query handler for `oneSessionStep`: truncates the oracle reply to `limit` bits and
decrements the remaining query budget `q` by `1`. -/
noncomputable def sessionQueryHandler (limit : ℕ) (req : Unit × List Bool) (q : ℕ) :
    FunctionOracleComp Unit (List Bool × ℕ) :=
  (fun ans => (ans, q - 1)) <$> (List.take limit <$> ProbOracleComp.query req)

/-- One step of the query-budgeted machine simulation: if both the remaining step budget `rem`
and query budget `q` are positive, executes one machine step via `OpenOracleSimulation.step`
with `sessionQueryHandler limit` and decrements `rem`; otherwise returns `(rem, q, cfg)`
unchanged. -/
noncomputable def oneSessionStep {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (limit : ℕ)
    (st : ℕ × ℕ × FiniteConfig k Bool Control Unit) :
    FunctionOracleComp Unit (ℕ × ℕ × FiniteConfig k Bool Control Unit) :=
  let (rem, q, cfg) := st
  if rem = 0 || q = 0 then
    pure (rem, q, cfg)
  else
    (fun p => (rem - 1, p.2, p.1)) <$>
      OpenOracleSimulation.step machine sessionQueryHandler limit (cfg, q)

/-- Run `machine` for up to `rem` steps or until `q` oracle queries have been made,
truncating each oracle reply to `limit` bits, and returning the remaining step count and
finite configuration. -/
noncomputable def sessionStep {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (limit rem q : ℕ)
    (cfg : FiniteConfig k Bool Control Unit) :
    FunctionOracleComp Unit (ℕ × FiniteConfig k Bool Control Unit) :=
  (fun (rem, _, cfg) => (rem, cfg)) <$>
    OracleComp.iterate rem (oneSessionStep machine limit) (rem, q, cfg)

@[simp] theorem sessionStep_zero_rem {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (limit q : ℕ)
    (cfg : FiniteConfig k Bool Control Unit) :
    sessionStep machine limit 0 q cfg = pure (0, cfg) := rfl

@[simp] theorem sessionStep_zero_q {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (limit rem : ℕ)
    (cfg : FiniteConfig k Bool Control Unit) :
    sessionStep machine limit rem 0 cfg = pure (rem, cfg) := by
  have h : ∀ n, OracleComp.iterate n (oneSessionStep machine limit) (rem, 0, cfg) =
      pure (rem, 0, cfg) :=
    Nat.rec rfl fun _ ih => by simp [OracleComp.iterate_succ_bind, oneSessionStep, ih]
  simp [sessionStep, h]

theorem sessionStep_succ {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (limit rem q : ℕ)
    (cfg : FiniteConfig k Bool Control Unit) :
    sessionStep machine limit (rem + 1) (q + 1) cfg =
      (OpenOracleSimulation.step machine sessionQueryHandler limit (cfg, q + 1) >>= fun p =>
        sessionStep machine limit rem p.2 p.1) := by
  simp only [sessionStep, OracleComp.iterate_succ_bind, oneSessionStep,
    Nat.add_one_ne_zero, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    Nat.add_sub_cancel, map_bind, bind_map_left]

/-- When `rem ≤ q`, the query budget `q` is never exhausted before `rem` steps, so
`sessionStep` produces the exact same output program as `machine.finiteRunFrom` with
`limit`-truncated replies. -/
theorem sessionStep_eq_finiteRunFrom {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (limit rem q : ℕ)
    (cfg : FiniteConfig k Bool Control Unit) (h : rem ≤ q) :
    (fun p => p.2.tapes.output) <$> sessionStep machine limit rem q cfg =
      machine.finiteRunFrom
        (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op word => List.take limit <$> ProbOracleComp.query (op, word)) rem cfg := by
  induction rem generalizing q cfg with
  | zero => simp [finiteRunFrom]
  | succ rem ih =>
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [sessionStep_succ, finiteRunFrom, OracleComp.iterate_succ_bind, map_bind, map_bind]
    rcases hs : cfg.tapes.state with _ | control
    · simpa only [OpenOracleSimulation.step, finiteRunFrom, finiteStep, hs, pure_bind] using
        ih (q' + 1) cfg (by omega)
    · simp only [OpenOracleSimulation.step, finiteStep, hs, bind_pure_comp, bind_map_left,
        bind_assoc]
      refine congrArg (Bind.bind _) (funext fun coin => ?_)
      rcases machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols coin with ⟨action, symbol, move⟩ | ⟨channel, next⟩
      · simpa only [finiteRunFrom, pure_bind] using ih (q' + 1) _ (by omega)
      · simp only [sessionQueryHandler, Functor.map_map, bind_map_left, Nat.add_sub_cancel]
        exact congrArg (Bind.bind _) (funext fun ans => ih q' _ (by omega))

/-- Starting from `FiniteConfig.init machine.initial word` with `T ≤ q`, `sessionStep`
produces the exact same `ProbOracleComp` program as `machine.runOracle T word`. -/
theorem sessionStep_init_eq_runOracle {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (T q : ℕ)
    (word : List Bool) (h : T ≤ q) :
    (fun p => p.2.tapes.output) <$>
        sessionStep machine T T q (FiniteConfig.init machine.initial word) =
      machine.runOracle T word := by
  rw [sessionStep_eq_finiteRunFrom machine T T q _ h,
    _root_.Turing.MultiTapePTM.finiteRunFrom_take_runOracle]

/-- Every finite configuration `cfg` satisfies `FiniteConfig.SpaceBound L L 0 cfg` where
`L := (encFiniteConfig cfg).length`. -/
theorem spaceBound_of_encFiniteConfig {k : ℕ} {Control : Type} [Finite Control]
    (cfg : FiniteConfig k Bool Control Unit) :
    FiniteConfig.SpaceBound (encFiniteConfig cfg).length (encFiniteConfig cfg).length 0 cfg := by
  have htape (t : Cslib.Turing.BiTape Bool) : t.spaceUsed ≤ (encBiTape encBool t).length + 1 := by
    have hst (s : Cslib.Turing.StackTape Bool) := SizedListEncoding.length_le
      (encA := encSilentOption encBool) (encL := encList (encSilentOption encBool)) s.toList
    have ⟨_, _⟩ : _ ∧ _ := ⟨hst t.left, hst t.right⟩
    enc_len [Cslib.Turing.BiTape.spaceUsed, Cslib.Turing.StackTape.length,
      encBiTape_apply, encStackTape_apply]
  refine ⟨by enc_len [encFiniteConfig_apply, encFiniteCfg_apply], fun tape => ?_,
    by enc_len [encFiniteConfig_apply, encFiniteCfg_apply], fun ch => ?_, fun ch => ?_⟩
  · have ⟨_, _⟩ : _ ∧ _ := ⟨htape (cfg.tapes.workTapes tape),
      length_le_encPi (encBiTape encBool) cfg.tapes.workTapes tape⟩
    enc_len [encFiniteConfig_apply, encFiniteCfg_apply]
  all_goals
    have h := length_le_encPi (encProd encBits (encBiTape encBool)) cfg.channels ch
    have := htape (cfg.channels ch).2
    enc_len [encFiniteConfig_apply] at h ⊢

/-- One step of `oneSessionStep` preserves the countdown and `FiniteConfig.SpaceBound`. -/
theorem mem_support_oneSessionStep {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (limit : ℕ)
    {W T rem q rem' q' : ℕ} {cfg cfg' : FiniteConfig k Bool Control Unit}
    (hrem : rem ≤ T) (hcfg : FiniteConfig.SpaceBound W (T - rem) limit cfg)
    (hnext : (rem', q', cfg') ∈ OracleComp.support (oneSessionStep machine limit (rem, q, cfg))) :
    rem' ≤ rem ∧ q' ≤ q ∧ FiniteConfig.SpaceBound W (T - rem') limit cfg' := by
  simp only [oneSessionStep] at hnext
  split_ifs at hnext with hzero
  · supp_cases hnext
    exact ⟨le_rfl, le_rfl, hcfg⟩
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hzero
    supp_cases hnext [OpenOracleSimulation.step] with ⟨p, hp, rfl, rfl, rfl⟩
    have hstep : T - (rem - 1) = (T - rem) + 1 := by omega
    split at hp
    · supp_cases hp
      exact ⟨by omega, le_rfl, hcfg.mono le_rfl (by omega) le_rfl⟩
    · supp_cases hp with ⟨coin, _, hp⟩
      split at hp
      · supp_cases hp
        exact ⟨by omega, le_rfl, hstep ▸ hcfg.step ..⟩
      · supp_cases hp [sessionQueryHandler, Functor.map_map]
        exact ⟨by omega, by omega, hstep ▸ hcfg.receive _ _ _ (List.length_take_le _ _)⟩

/-- State `(rem, q, cfg)` of `oneSessionStep`, with both budgets in unary: the remaining step
budget `rem`, the remaining query budget `q`, then the machine's finite configuration encoded by
`encFiniteConfig`. Both budgets are framed. -/
noncomputable abbrev encBudgetedConfig {k : ℕ} {Control : Type} [Finite Control] :
    ℕ × ℕ × FiniteConfig k Bool Control Unit ↪ List Bool :=
  encProd encUnary (encProd encUnary encFiniteConfig)

/-- `oneSessionStep` is uniform strict oracle PPT. -/
theorem isOraclePPTOn_oneSessionStep {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) :
    IsOraclePPTOn
      (encProd encUnary encBudgetedConfig)
      encBudgetedConfig
      (fun p => oneSessionStep machine p.1 p.2) := by
  have hstep := OpenOracleSimulation.isOraclePPTOn_step machine
    (input := encUnary) (operationEncoding := encFinEnum Unit) (stateEncoding := encUnary)
    (handler := sessionQueryHandler) (by realize_ppt [sessionQueryHandler])
  realize_ppt [oneSessionStep]

/-- Private structured view of the `sessionStep` input `(limit, rem, queries, cfg)`. -/
private structure SessionInput (k : ℕ) (Control : Type) where
  /-- Reply length truncation bound (unary `encUnary`). -/
  limit : ℕ
  /-- Remaining step budget (unary `encUnary`). -/
  rem : ℕ
  /-- Remaining query budget (unary `encUnary`). -/
  queries : ℕ
  /-- Initial multi-tape PTM finite configuration (`encFiniteConfig`). -/
  cfg : FiniteConfig k Bool Control Unit

noncomputable section

variable {k : ℕ} {Control : Type} [Finite Control]

/-- Bit-for-bit encoding of `SessionInput` matching `encProd encUnary encBudgetedConfig`: framed
unary `limit`, framed unary `rem`, framed unary `queries`, then `encFiniteConfig` `cfg`. -/
private enc_structure encSessionInput : SessionInput k Control where
  limit : encUnary,
  rem : encUnary,
  queries : encUnary,
  cfg : (encFiniteConfig : FiniteConfig k Bool Control Unit ↪ List Bool)

end

section

attribute [local fun_prop] encSessionInput_limit_polyTime encSessionInput_rem_polyTime
  encSessionInput_queries_polyTime encSessionInput_cfg_polyTime encSessionInput_mk_polyTime

/-- `sessionStep` is uniform strict oracle PPT. -/
theorem isOraclePPTOn_sessionStep {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) :
    IsOraclePPTOn
      (encProd encUnary encBudgetedConfig)
      (encProd encUnary encFiniteConfig)
      (fun p => sessionStep machine p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let encIn := encSessionInput (k := k) (Control := Control)
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Unit)
  exact (((IsOraclePPTOn.iterateWith_spec (input := encIn) (stateEncoding := encBudgetedConfig)
    (count := (·.rem)) (initial := fun a => (a.rem, a.queries, a.cfg))
    (step := fun a => oneSessionStep machine a.limit) (by realize_ppt)
    (by realize_ppt [encBudgetedConfig])
    ((isOraclePPTOn_oneSessionStep machine).preprocess
      (prepare := fun p : SessionInput k Control × _ => (p.1.limit, p.2)) (by realize_ppt))
    (fun a _ (r, q, c) => r ≤ a.rem ∧ q ≤ a.queries ∧ FiniteConfig.SpaceBound
      (encFiniteConfig a.cfg).length ((encFiniteConfig a.cfg).length + a.rem - r) a.limit c)
    (fun a => ⟨le_rfl, le_rfl, (spaceBound_of_encFiniteConfig a.cfg).mono le_rfl (by omega)
      (Nat.zero_le _)⟩)
    (fun a _ ⟨r, q, c⟩ _ ⟨hr, hq, hc⟩ _ hnext =>
      let ⟨h1, h2, h3⟩ :=
        mem_support_oneSessionStep machine a.limit (hr.trans (Nat.le_add_left _ _)) hc hnext
      ⟨h1.trans hr, h2.trans hq, h3⟩)
    (size := fun a => cf * (2 * ((encIn a).length + 1)) + 6 * ((encIn a).length + 1))
    (PolyBounded.of_forall_le (2 * cf + 6) 1 fun _ => le_of_eq (by ring))
    (fun a _ ⟨r, q, c⟩ _ ⟨h1, h2, h3⟩ => by
      have hcf' := (hcf _ _ a.limit c h3).trans (Nat.mul_le_mul_left cf
        (show _ ≤ 2 * ((encIn a).length + 1) by
          enc_len [encIn, encSessionInput_apply, encSessionInputFields]))
      enc_len [encIn, encBudgetedConfig, encSessionInput_apply,
        encSessionInputFields] at hcf' ⊢)).1.map
    (f := fun (r, _, c) => (r, c)) (by realize_ppt [encBudgetedConfig])).of_eq
    fun _ => rfl).preprocess
    (prepare := fun (l, r, q, c) => (⟨l, r, q, c⟩ : SessionInput k Control))
    (ComputableInPolyTime.of_eq (encIn := encProd encUnary encBudgetedConfig)
      fun (_, _, _, _) => rfl)

end

/-- Every state reachable by `sessionStep` preserves the countdown and `FiniteConfig.SpaceBound`. -/
theorem mem_support_sessionStep {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (limit q : ℕ)
    {W T : ℕ} {st st' : ℕ × FiniteConfig k Bool Control Unit}
    (hrem : st.1 ≤ T)
    (hcfg : FiniteConfig.SpaceBound W (T - st.1) limit st.2)
    (hst' : st' ∈ OracleComp.support (sessionStep machine limit st.1 q st.2)) :
    st'.1 ≤ T ∧ FiniteConfig.SpaceBound W (T - st'.1) limit st'.2 := by
  supp_cases hst' [sessionStep] with ⟨full, hfull, rfl⟩
  exact OracleComp.iterate_invariant
    (fun _ (s : ℕ × ℕ × FiniteConfig k Bool Control Unit) =>
      s.1 ≤ T ∧ FiniteConfig.SpaceBound W (T - s.1) limit s.2.2) ⟨hrem, hcfg⟩
    (fun _ _ _ ⟨hs1, hs2⟩ _ hnext =>
      let ⟨h1, _, h3⟩ := mem_support_oneSessionStep machine limit hs1 hs2 hnext
      ⟨h1.trans hs1, h3⟩) full hfull

/-- Running `runSeq` from the exhausted prover state `(false, [])` answers every query with `[]`,
independently of `generator`, `s`, `m`, and `φ`. -/
theorem runSeq_nil_fst {α : Type} (generator : List Bool → List Bool) (s m : ℕ) (φ : CNF ℕ)
    (prog : FunctionOracleComp Unit α) :
    Prod.fst <$> runSeq generator s m φ prog (false, []) = prog.run (fun _ => pure []) := by
  induction prog using ProbOracleComp.induction with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    simpa only [runSeq_bind, runSeq_sample, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      bind_map_left, map_bind] using congrArg (Bind.bind _) (funext ih)
  | query_bind _ _ ih =>
    simpa only [runSeq_bind, runSeq_query, seqStep, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, pure_bind] using ih []

/-- Complete any remaining steps of a sliced machine run against the exhausted prover state
`(false, [])` and return the final output tape. -/
noncomputable def finishSessionRun {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (limit : ℕ)
    (st : ℕ × FiniteConfig k Bool Control Unit) : ProbComp (List Bool) :=
  ((fun p => p.2.tapes.output) <$> sessionStep machine limit st.1 limit st.2).run
    (fun _ => pure [])

/-- `finishSessionRun` is uniform strict PPT. -/
theorem isPPTOn_finishSessionRun {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) :
    IsPPTOn (encProd encUnary (encProd encUnary encFiniteConfig)) encBits
      (fun p => finishSessionRun machine p.1 p.2) := by
  have _ := isOraclePPTOn_sessionStep machine
  exact IsOraclePPTOn.isPPTOn_runEmptyOracle (by realize_ppt)

private theorem runSeq_sessionStep_split {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit)
    (generator : List Bool → List Bool) (s m limit : ℕ) (φ : CNF ℕ)
    (inRound2 : Bool) (rem Q : ℕ) (cfg : FiniteConfig k Bool Control Unit)
    (coins : ProverCoins) (rest : List ProverCoins) (msg1 : List Bool) :
    Prod.fst <$> runSeq generator s m φ
        (sessionStep machine limit rem (Q + cond inRound2 1 2) cfg) (inRound2, coins :: rest) =
      (runTwoRound (honestReply1 generator m φ coins) (honestReply2 s φ coins)
        (sessionStep machine limit rem (cond inRound2 1 2) cfg) ⟨cond inRound2 1 0, msg1⟩ >>=
        fun p => Prod.fst <$> runSeq generator s m φ
          (sessionStep machine limit p.1.1 Q p.1.2) (false, rest)) := by
  induction rem generalizing inRound2 cfg with
  | zero => simp [runSeq, runTwoRound]
  | succ rem ih =>
    have hQ : Q + cond inRound2 1 2 = (Q + cond inRound2 0 1) + 1 := by cases inRound2 <;> rfl
    have hq : cond inRound2 1 2 = cond inRound2 0 1 + 1 := by cases inRound2 <;> rfl
    rw [hQ, sessionStep_succ, hq, sessionStep_succ]
    simp only [OpenOracleSimulation.step]
    split
    · simpa only [pure_bind, ← hQ, ← hq] using ih inRound2 cfg
    · simp only [bind_pure_comp, bind_map_left, runSeq_bind, runTwoRound_bind, runSeq_sample,
        runTwoRound_sample, map_bind, bind_assoc]
      refine congrArg (Bind.bind _) (funext fun coin => ?_)
      split
      · simpa only [pure_bind, runSeq_pure, runTwoRound_pure, ← hQ, ← hq] using ih inRound2 _
      · cases inRound2 <;> simp only [Bool.cond_false, Bool.cond_true, Nat.add_zero,
          sessionQueryHandler, Functor.map_map, runSeq_map, runTwoRound_map, runSeq_query,
          runTwoRound_query, seqStep, twoRoundStep, Bool.false_eq_true, ↓reduceIte,
          Nat.add_sub_cancel, Prod.map, id_eq, beq_self_eq_true, Nat.reduceBEq,
          sessionStep_zero_q, runTwoRound_pure, map_pure, pure_bind]
        simpa only [Bool.cond_true] using ih true _

/-- Any result in the support of `runTwoRound` lies in `OracleComp.support prog`. -/
theorem mem_support_runTwoRound {β : Type} (f1 f2 : List Bool → List Bool)
    (prog : FunctionOracleComp Unit β) (s s' : TwoRoundState) {result : β}
    (h : (result, s') ∈ (ProbComp.eval (runTwoRound f1 f2 prog s)).support) :
    result ∈ OracleComp.support prog :=
  ProbOracleComp.mem_support_of_mem _ (eval_runTwoRound f1 f2 prog s ▸ h)

/-- An output that `acceptGuess` keeps from `runTwoRound` lies in `OracleComp.support prog`. -/
theorem mem_support_acceptGuess_runTwoRound {β : Type} (f1 f2 : List Bool → List Bool)
    (prog : FunctionOracleComp Unit β) (ch_guess : List Bool) (s : TwoRoundState) {result : β}
    (h : some result ∈
      (ProbComp.eval (acceptGuess ch_guess <$> runTwoRound f1 f2 prog s)).support) :
    result ∈ OracleComp.support prog := by
  supp_cases h with ⟨⟨view, st⟩, hp, hacc⟩
  exact (acceptGuess_eq_some.mp hacc).2 ▸ mem_support_runTwoRound f1 f2 prog s st hp

theorem mem_support_gmwSimWithPads {β : Type} (generator : List Bool → List Bool)
    (s m : ℕ) (φ : CNF ℕ) (prog : FunctionOracleComp Unit β) (pads : List (List Bool)) {result : β}
    (h : some result ∈ (ProbComp.eval (gmwSimWithPads generator s m φ prog pads)).support) :
    result ∈ OracleComp.support prog := by
  supp_cases h [gmwSimWithPads] with ⟨ch_guess, _, coins, _, ⟨view, st⟩, hp, hacc⟩
  exact (acceptGuess_eq_some.mp hacc).2 ▸ mem_support_runTwoRound _ _ prog _ st hp

theorem mem_support_gmwSimAttempt {β : Type} (generator : List Bool → List Bool)
    (s m : ℕ) (φ : CNF ℕ) (prog : FunctionOracleComp Unit β) {result : β}
    (h : some result ∈ (ProbComp.eval (gmwSimAttempt generator s m φ prog)).support) :
    result ∈ OracleComp.support prog := by
  supp_cases h [gmwSimAttempt] with ⟨pads, _, h⟩
  exact mem_support_gmwSimWithPads generator s m φ prog pads h

theorem mem_support_gmwRealWithPads {β : Type} (generator : List Bool → List Bool)
    (s m : ℕ) (φ : CNF ℕ) (w : List Bool) (prog : FunctionOracleComp Unit β)
    (pads : List (List Bool)) {result : β}
    (h : some result ∈ (ProbComp.eval (gmwRealWithPads generator s m φ w prog pads)).support) :
    result ∈ OracleComp.support prog := by
  supp_cases h [gmwRealWithPads] with
    ⟨ch_guess, _, m₀, _, m₁, _, m₂, _, seeds, _, ⟨view, st⟩, hp, hacc⟩
  exact (acceptGuess_eq_some.mp hacc).2 ▸ mem_support_runTwoRound _ _ prog _ st hp

/-- One session of the honest sequential execution on `(rem, cfg)` with fresh prover coins. -/
noncomputable def realSessionStep {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit)
    (generator : List Bool → List Bool) (s m limit : ℕ) (φ : CNF ℕ) (w : List Bool)
    (st : ℕ × FiniteConfig k Bool Control Unit) :
    ProbComp (ℕ × FiniteConfig k Bool Control Unit) := do
  let coins ← sampleHonestCoins s φ w
  Prod.fst <$> runTwoRound (honestReply1 generator m φ coins) (honestReply2 s φ coins)
    (sessionStep machine limit st.1 2 st.2) .init

/-- One session of the simulated sequential execution on `(rem, cfg)`, repeating
`gmwSimAttempt` `att` times and falling back to `st` on failure. -/
noncomputable def simSessionStep {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit)
    (generator : List Bool → List Bool) (s m limit att : ℕ) (φ : CNF ℕ)
    (st : ℕ × FiniteConfig k Bool Control Unit) :
    ProbComp (ℕ × FiniteConfig k Bool Control Unit) :=
  firstSuccess st <$>
    OracleComp.replicate att
      (gmwSimAttempt generator s m φ (sessionStep machine limit st.1 2 st.2))

/-- Peeling `K` sessions of `runSeq` on `sessionStep` into `OracleComp.iterate K realSessionStep`
followed by running against `fun _ => pure []`. -/
theorem eval_replicate_runSeq_sessionStep {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit)
    (generator : List Bool → List Bool) (s m limit : ℕ) (φ : CNF ℕ) (w : List Bool)
    (K : ℕ) (st : ℕ × FiniteConfig k Bool Control Unit) :
    ProbComp.eval (do
      let coinsList ← OracleComp.replicate K (sampleHonestCoins s φ w)
      Prod.fst <$> runSeq generator s m φ
        (sessionStep machine limit st.1 (limit + 2 * K) st.2) (false, coinsList)) =
    ProbComp.eval (do
      let st' ← OracleComp.iterate K (realSessionStep machine generator s m limit φ w) st
      (sessionStep machine limit st'.1 limit st'.2).run (fun _ => pure [])) := by
  induction K generalizing st with
  | zero => simp [runSeq_nil_fst]
  | succ K ih =>
    rw [show limit + 2 * (K + 1) = (limit + 2 * K) + cond false 1 2 from
        (by omega : limit + 2 * (K + 1) = (limit + 2 * K) + 2),
      OracleComp.replicate_succ, OracleComp.iterate_succ_bind]
    simp only [bind_assoc, bind_map_left, runSeq_sessionStep_split (msg1 := [false, false, false])]
    simp only [realSessionStep, bind_assoc, bind_map_left, Bool.cond_false, pmf_norm]
    pmf_swap with coins p
    simpa only [pmf_norm] using ih p.1

/-- `gmwSeqInteract` on a clocked machine run `machine.runOracle T word` has the exact same output
distribution as `K` iterations of `realSessionStep` followed by `finishSessionRun`. -/
theorem eval_gmwSeqInteract_runOracle_eq_iterate_realSessionStep {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit)
    (generator : List Bool → List Bool) (s m T K : ℕ) (φ : CNF ℕ) (w word : List Bool) :
    ProbComp.eval (gmwSeqInteract generator s m φ w K (machine.runOracle T word)) =
      ProbComp.eval (do
        let st' ← OracleComp.iterate K
          (realSessionStep machine generator s m T φ w)
          (T, FiniteConfig.init machine.initial word)
        finishSessionRun machine T st') := by
  rw [← sessionStep_init_eq_runOracle machine T (T + 2 * K) word (by omega)]
  simpa only [pmf_norm, gmwSeqInteract, finishSessionRun, ProbOracleComp.run_map, runSeq_map,
    Functor.map_map, Prod.map_fst, bind_pure_comp] using
    congrArg (PMF.map fun p : ℕ × FiniteConfig k Bool Control Unit => p.2.tapes.output)
      (eval_replicate_runSeq_sessionStep machine generator s m T φ w K
        (T, FiniteConfig.init machine.initial word))

end Cslib.Crypto.GMW
