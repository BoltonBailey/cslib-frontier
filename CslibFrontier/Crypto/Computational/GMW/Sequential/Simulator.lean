/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GMW.Sequential
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.Iteration.Chain
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Multi-session zero-knowledge simulator and PRG reduction for sequentially amplified GMW

This module constructs the multi-session zero-knowledge simulator `gmwSeqSimulator` and the
single-challenge PRG reduction `gmwSeqViewReduction` for the `k n`-fold sequentially composed GMW
protocol (`CslibFrontier.Crypto.Computational.GMW.Sequential`).

Given any uniform strict oracle PPT malicious verifier `Vstar` (`IsOraclePPTOn`), we extract its
clocked multi-tape probabilistic oracle Turing machine and run `k n` sequential sessions on its
configuration state `(rem, cfg)` via `sessionStep`, followed by `finishSessionRun` to complete any
remaining machine steps after the `k n` sessions are exhausted.

Because all `k n * ((n + 1) * totalLen (f a))` unopened commitment pads across the `k n` sessions
and `n + 1` challenge-guessing attempts per session are drawn independently of the adaptive machine
state, we flatten all unopened pads into a single list pre-sampled via `OracleComp.replicate` and
consume `totalLen (f a)` pads per attempt via `List.take` and `List.drop` (`attemptWithPadsStep`,
`sessionWithPadsStep`, `runAllSessionsWithPads`). Applying `sequenceTest` once to this flat pad
sequence yields the single-challenge reduction `gmwSeqViewReduction` with exact dyadic hybrid loss
`dyadicSize (k n * ((n + 1) * totalLen (f a)))` and multi-session rejection-sampling error at most
`(k n : ℝ≥0) * (7 / 8) ^ (n + 1)`.

## Main definitions

* `Cslib.Crypto.GMW.realPRGPadsSessionStep`: single-session hybrid repeating `gmwRealPRGPads`
  `att` times with fallback `st`.
* `Cslib.Crypto.GMW.attemptWithPadsStep`, `Cslib.Crypto.GMW.sessionWithPadsStep`,
  `Cslib.Crypto.GMW.runAllSessionsWithPads`: pre-sampled pad consumption across attempts and
  sessions.
* `Cslib.Crypto.GMW.gmwSeqSimulator`: witness-free multi-session simulator for any uniform strict
  oracle PPT malicious verifier `Vstar`.
* `Cslib.Crypto.GMW.gmwSeqViewReduction`: single-challenge PRG distinguisher for the `k n`-session
  view hybrid.

## Main results

* `Cslib.Crypto.GMW.gmwSeqView_advantage_le`: unconditional finite multi-session view-advantage
  bound.
* `Cslib.Crypto.GMW.isPPTOn_gmwSeqSimulator`: strict full-input PPT certificate for
  `gmwSeqSimulator`.
* `Cslib.Crypto.GMW.isPPTOn_gmwSeqViewReduction`: strict full-input PPT certificate for
  `gmwSeqViewReduction`.
* `Cslib.Crypto.GMW.AdvicePRG.gmwSeqView_negligible`: auxiliary-input zero-knowledge view
  indistinguishability under `AdvicePRG`.
* `Cslib.Crypto.GMW.gmwSeqView_indistinguishable_gmwSeqSimulator`: uniform-family view
  indistinguishability under `PseudorandomGenerator`.
-/

@[expose] public section

namespace Cslib.Crypto.GMW

open Probability Complexity Logic.PL Turing.MultiTapeTM
open _root_.Turing.MultiTapeMachine _root_.Turing.MultiTapePTM
open scoped NNReal ENNReal

/-! ### Step 1: Multi-session rejection-sampling hybrid -/

/-- One session of the intermediate hybrid on `(rem, cfg)`, repeating `gmwRealPRGPads` `att`
times and falling back to `st` on failure. -/
noncomputable def realPRGPadsSessionStep {tapes : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit)
    (generator : List Bool → List Bool) (s m limit att : ℕ) (φ : CNF ℕ) (w : List Bool)
    (st : ℕ × FiniteConfig tapes Bool Control Unit) :
    ProbComp (ℕ × FiniteConfig tapes Bool Control Unit) :=
  firstSuccess st <$>
    OracleComp.replicate att
      (gmwRealPRGPads generator s m φ w (sessionStep machine limit st.1 2 st.2))

/-- An attempt of the intermediate hybrid is an honest session tagged by an independent
`guessCoin`. -/
theorem eval_gmwRealPRGPads_sessionStep {tapes : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit)
    (generator : List Bool → List Bool) (s m limit : ℕ) (φ : CNF ℕ) (w : List Bool)
    (st : ℕ × FiniteConfig tapes Bool Control Unit) :
    ProbComp.eval (gmwRealPRGPads generator s m φ w (sessionStep machine limit st.1 2 st.2)) =
      (ProbComp.eval (realSessionStep machine generator s m limit φ w st)).bind
        (tagWith guessCoin) := by
  rw [eval_game0Pads_eq_eval_game0, eval_game0]
  rfl

/-- Across `K` sequential sessions, replacing `realSessionStep` with `realPRGPadsSessionStep`
changes the acceptance probability of any post-processing game `post` by at most
`(K : ℝ≥0) * (7 / 8) ^ att`. -/
theorem advantage_iterate_realSessionStep_realPRGPadsSessionStep_le
    {tapes : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit)
    (generator : List Bool → List Bool) (s m limit att : ℕ) (φ : CNF ℕ) (w : List Bool)
    (K : ℕ) (st : ℕ × FiniteConfig tapes Bool Control Unit)
    (post : ℕ × FiniteConfig tapes Bool Control Unit → PMF Bool) :
    Game.advantage
      ((ProbComp.eval (OracleComp.iterate K
        (realSessionStep machine generator s m limit φ w) st)).bind post)
      ((ProbComp.eval (OracleComp.iterate K
        (realPRGPadsSessionStep machine generator s m limit att φ w) st)).bind post) ≤
      (K : ℝ≥0) * (7 / 8 : ℝ≥0) ^ att := by
  induction K generalizing st with
  | zero => simp [OracleComp.iterate_zero]
  | succ K ih =>
    simp only [OracleComp.iterate_succ_bind, ProbComp.eval_bind, PMF.bind_bind]
    refine (Game.advantage_triangle _
      ((ProbComp.eval (realPRGPadsSessionStep machine generator s m limit att φ w st)).bind
        fun st' => (ProbComp.eval (OracleComp.iterate K
          (realSessionStep machine generator s m limit φ w) st')).bind post) _).trans ?_
    refine (add_le_add (b := (7 / 8 : ℝ≥0) ^ att) ?_
      (Game.advantage_bind_le_nnreal _ _ _ ih)).trans_eq (by push_cast; ring)
    rw [Game.advantage_comm, ← guessCoin_false_toNNReal]
    exact Game.advantage_bind_firstSuccess_replicate_le st
      (eval_gmwRealPRGPads_sessionStep machine generator s m limit φ w st) _ att

/-! ### Step 2: Flattening unopened pads across attempts and sessions -/

theorem eval_replicate_add_take_drop {α β : Type} (A B : ℕ) (d : ProbComp α)
    (f : List α → List α → ProbComp β) :
    ProbComp.eval (do
      let zs ← OracleComp.replicate (A + B) d
      f (zs.take A) (zs.drop A)) =
    ProbComp.eval (do
      let xs ← OracleComp.replicate A d
      let ys ← OracleComp.replicate B d
      f xs ys) := by
  induction A generalizing f with
  | zero => simp [OracleComp.replicate_zero]
  | succ A ih =>
    rw [Nat.succ_add, OracleComp.replicate_succ, OracleComp.replicate_succ]
    simp only [bind_assoc, bind_map_left, List.take_succ_cons, List.drop_succ_cons,
      ProbComp.eval_bind]
    exact congrArg (PMF.bind _) (funext fun x => by
      simpa only [ProbComp.eval_bind] using ih (fun xs ys => f (x :: xs) ys))

/-- One attempt of a session consuming `totalLen φ` pre-sampled pads from `state.2` and updating
the first-success accumulator `state.1`. -/
noncomputable def attemptWithPadsStep {tapes : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit)
    (generator : List Bool → List Bool) (s m limit : ℕ) (φ : CNF ℕ) (w : List Bool)
    (st : ℕ × FiniteConfig tapes Bool Control Unit)
    (state : Option (ℕ × FiniteConfig tapes Bool Control Unit) × List (List Bool)) :
    ProbComp (Option (ℕ × FiniteConfig tapes Bool Control Unit) × List (List Bool)) := do
  let res ← gmwRealWithPads generator s m φ w (sessionStep machine limit st.1 2 st.2)
    (state.2.take (totalLen φ))
  return (state.1.or res, state.2.drop (totalLen φ))

/-- One session of `att` attempts consuming `att * totalLen φ` pre-sampled pads from `state.2` and
updating the machine configuration `state.1`. -/
noncomputable def sessionWithPadsStep {tapes : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit)
    (generator : List Bool → List Bool) (s m limit att : ℕ) (φ : CNF ℕ) (w : List Bool)
    (state : (ℕ × FiniteConfig tapes Bool Control Unit) × List (List Bool)) :
    ProbComp ((ℕ × FiniteConfig tapes Bool Control Unit) × List (List Bool)) := do
  let p ← OracleComp.iterate att
    (attemptWithPadsStep machine generator s m limit φ w state.1) (none, state.2)
  return (p.1.getD state.1, p.2)

/-- Run all `K` sessions on a pre-sampled flat list of `pads`, starting from the initial machine
configuration `(limit, FiniteConfig.init machine.initial word)`, and finish with
`finishSessionRun`. -/
noncomputable def runAllSessionsWithPads {tapes : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit)
    (generator : List Bool → List Bool) (s m limit att K : ℕ) (φ : CNF ℕ) (w word : List Bool)
    (pads : List (List Bool)) : ProbComp (List Bool) := do
  let p ← OracleComp.iterate K
    (sessionWithPadsStep machine generator s m limit att φ w)
    ((limit, FiniteConfig.init machine.initial word), pads)
  finishSessionRun machine limit p.1

theorem eval_replicate_iterate_attemptWithPadsStep {tapes : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit)
    (generator : List Bool → List Bool) (s m limit : ℕ) (φ : CNF ℕ) (w : List Bool)
    (st : ℕ × FiniteConfig tapes Bool Control Unit)
    (d_pad : ProbComp (List Bool)) (att B : ℕ)
    (acc : Option (ℕ × FiniteConfig tapes Bool Control Unit)) :
    ProbComp.eval (do
      let pads ← OracleComp.replicate (att * totalLen φ + B) d_pad
      OracleComp.iterate att (attemptWithPadsStep machine generator s m limit φ w st)
        (acc, pads)) =
    ProbComp.eval (do
      let attempts ← OracleComp.replicate att (do
        let p ← OracleComp.replicate (totalLen φ) d_pad
        gmwRealWithPads generator s m φ w (sessionStep machine limit st.1 2 st.2) p)
      let rest ← OracleComp.replicate B d_pad
      return (attempts.foldl Option.or acc, rest)) := by
  induction att generalizing acc with
  | zero => simp [OracleComp.iterate_zero, OracleComp.replicate_zero]
  | succ att ih =>
    rw [show (att + 1) * totalLen φ + B = totalLen φ + (att * totalLen φ + B) by ring]
    simp only [OracleComp.iterate_succ_bind, attemptWithPadsStep, bind_assoc, pure_bind]
    rw [eval_replicate_add_take_drop (totalLen φ) (att * totalLen φ + B) d_pad
      (fun p pads' => do
        let res ← gmwRealWithPads generator s m φ w (sessionStep machine limit st.1 2 st.2) p
        OracleComp.iterate att (attemptWithPadsStep machine generator s m limit φ w st)
          (acc.or res, pads'))]
    simp only [OracleComp.replicate_succ, bind_assoc, bind_map_left, List.foldl_cons,
      ProbComp.eval_bind]
    pmf_swap with p res
    simpa only [ProbComp.eval_bind] using ih (acc.or res)

theorem eval_replicate_sessionWithPadsStep {tapes : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit)
    (generator : List Bool → List Bool) (s m limit att : ℕ) (φ : CNF ℕ) (w : List Bool)
    (st : ℕ × FiniteConfig tapes Bool Control Unit)
    (d_pad : ProbComp (List Bool)) (B : ℕ) :
    ProbComp.eval (do
      let pads ← OracleComp.replicate (att * totalLen φ + B) d_pad
      sessionWithPadsStep machine generator s m limit att φ w (st, pads)) =
    ProbComp.eval (do
      let st' ← firstSuccess st <$> OracleComp.replicate att (do
        let p ← OracleComp.replicate (totalLen φ) d_pad
        gmwRealWithPads generator s m φ w (sessionStep machine limit st.1 2 st.2) p)
      let rest ← OracleComp.replicate B d_pad
      return (st', rest)) := by
  have hfold (xs : List (Option (ℕ × FiniteConfig tapes Bool Control Unit))) :
      (xs.foldl Option.or none).getD st = firstSuccess st xs := by
    suffices ∀ acc, (xs.foldl Option.or acc).getD st = acc.getD (firstSuccess st xs) from this none
    induction xs with
    | nil =>
      intro acc
      rfl
    | cons x xs ih =>
      intro acc
      cases acc <;> cases x <;> simp [firstSuccess, ih]
  simpa only [pmf_norm, sessionWithPadsStep, bind_pure_comp, bind_map_left, hfold] using
    congrArg (PMF.map fun p => (p.1.getD st, p.2))
      (eval_replicate_iterate_attemptWithPadsStep machine generator s m limit φ w st d_pad att B
        none)

theorem eval_replicate_iterate_sessionWithPadsStep {tapes : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit)
    (generator : List Bool → List Bool) (s m limit att : ℕ) (φ : CNF ℕ) (w : List Bool)
    (d_pad : ProbComp (List Bool)) (K : ℕ)
    (st : ℕ × FiniteConfig tapes Bool Control Unit) :
    ProbComp.eval (do
      let pads ← OracleComp.replicate (K * (att * totalLen φ)) d_pad
      Prod.fst <$> OracleComp.iterate K
        (sessionWithPadsStep machine generator s m limit att φ w) (st, pads)) =
    ProbComp.eval (OracleComp.iterate K (fun cur =>
      firstSuccess cur <$> OracleComp.replicate att (do
        let p ← OracleComp.replicate (totalLen φ) d_pad
        gmwRealWithPads generator s m φ w (sessionStep machine limit cur.1 2 cur.2) p)) st) := by
  induction K generalizing st with
  | zero => simp [OracleComp.iterate_zero, OracleComp.replicate_zero]
  | succ K ih =>
    rw [show (K + 1) * (att * totalLen φ) = att * totalLen φ + K * (att * totalLen φ) by ring]
    simp only [OracleComp.iterate_succ_bind, map_bind]
    have hstep := congrArg (·.bind fun p => ProbComp.eval (Prod.fst <$> OracleComp.iterate K
      (sessionWithPadsStep machine generator s m limit att φ w) p))
      (eval_replicate_sessionWithPadsStep machine generator s m limit att φ w st d_pad
        (K * (att * totalLen φ)))
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind] at hstep ⊢
    rw [hstep]
    exact congrArg (PMF.bind _) (funext fun st' => by simpa only [ProbComp.eval_bind] using ih st')

theorem eval_replicate_runAllSessionsWithPads_prg {tapes : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit)
    (generator : List Bool → List Bool) (s m limit att K : ℕ) (φ : CNF ℕ) (w word : List Bool) :
    ProbComp.eval (do
      let pads ← OracleComp.replicate (K * (att * totalLen φ))
        (generator <$> BitString.sampleList s)
      runAllSessionsWithPads machine generator s m limit att K φ w word pads) =
    ProbComp.eval (do
      let st' ← OracleComp.iterate K
        (realPRGPadsSessionStep machine generator s m limit att φ w)
        (limit, FiniteConfig.init machine.initial word)
      finishSessionRun machine limit st') := by
  have hbind := congrArg (·.bind fun st' => ProbComp.eval (finishSessionRun machine limit st'))
    (eval_replicate_iterate_sessionWithPadsStep machine generator s m limit att φ w
      (generator <$> BitString.sampleList s) K (limit, FiniteConfig.init machine.initial word))
  simp only [pmf_norm, runAllSessionsWithPads] at hbind ⊢
  exact hbind

theorem eval_replicate_runAllSessionsWithPads_uniform {tapes : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit)
    (generator : List Bool → List Bool) (s m limit att K : ℕ) (φ : CNF ℕ) (w word : List Bool)
    (hw : ThreeSAT.verifier (φ, w) = true) :
    ProbComp.eval (do
      let pads ← OracleComp.replicate (K * (att * totalLen φ)) (BitString.sampleList m)
      runAllSessionsWithPads machine generator s m limit att K φ w word pads) =
    ProbComp.eval (do
      let st' ← OracleComp.iterate K
        (simSessionStep machine generator s m limit att φ)
        (limit, FiniteConfig.init machine.initial word)
      finishSessionRun machine limit st') := by
  have hiter := eval_replicate_iterate_sessionWithPadsStep machine generator s m limit att φ w
    (BitString.sampleList m) K (limit, FiniteConfig.init machine.initial word)
  rw [ProbComp.eval_iterate_congr (step' := simSessionStep machine generator s m limit att φ)
    fun cur => by
      simpa only [simSessionStep, gmwRealUniformPads, ProbComp.eval_map] using
        congrArg (PMF.map (firstSuccess cur))
          (ProbComp.eval_replicate_congr (count := att)
            (eval_game1_eq_eval_gmwSimAttempt generator (s := s) (m := m) hw
              (sessionStep machine limit cur.1 2 cur.2)))] at hiter
  simpa only [pmf_norm, runAllSessionsWithPads] using
    congrArg (·.bind fun st' => ProbComp.eval (finishSessionRun machine limit st')) hiter

/-! ### Step 3: Strict polynomial-time certificates for session and multi-session loops -/

private abbrev SessionCtx (α : Type) (tapes : ℕ) (Control : Type) :=
  α × (ℕ × (ℕ × FiniteConfig tapes Bool Control Unit))

private noncomputable def VstarSession {α : Type} {tapes : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit)
    (_ : ℕ) (x : SessionCtx α tapes Control) (_ : List Bool) :
    FunctionOracleComp Unit (ℕ × FiniteConfig tapes Bool Control Unit) :=
  sessionStep machine x.2.1 x.2.2.1 2 x.2.2.2

private theorem isOraclePPTOn_VstarSession {α : Type} {enc : α ↪ List Bool}
    {tapes : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit) :
    IsOraclePPTOn
      (encProd encUnary (encProd
        (encProd enc (encProd encUnary (encProd encUnary encFiniteConfig))) encBits))
      (encProd encUnary encFiniteConfig)
      (fun p => VstarSession (α := α) machine p.1 p.2.1 p.2.2) := by
  have hss := isOraclePPTOn_sessionStep machine
  realize_ppt [VstarSession]

theorem isPPTOn_simSessionStep {α Param : Type} {enc : α ↪ List Bool}
    {input : Param ↪ List Bool} {tapes : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit)
    {generator : List Bool → List Bool} {length : ℕ → ℕ} {f : α → CNF ℕ}
    {n limit att : Param → ℕ} {a : Param → α}
    {st : Param → ℕ × FiniteConfig tapes Bool Control Unit}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = length s.length)
    (hf : ComputableInPolyTime f enc encCNF)
    (hn : ComputableInPolyTime n input encUnary)
    (hlimit : ComputableInPolyTime limit input encUnary)
    (hatt : ComputableInPolyTime att input encUnary)
    (ha : ComputableInPolyTime a input enc)
    (hst : ComputableInPolyTime st input (encProd encUnary encFiniteConfig)) :
    IsPPTOn input (encProd encUnary encFiniteConfig) (fun p =>
      simSessionStep machine generator (n p + 7) (length (n p + 7))
        (limit p) (att p) (f (a p)) (st p)) := by
  let encSt := encProd encUnary (encFiniteConfig (k := tapes) (State := Control) (Oracle := Unit))
  have hsingle := (isPPTOn_gmwSimAttempt (Vstar := VstarSession (α := α) machine) hg hlen
    (hf.comp' (.fst enc _)) (isOraclePPTOn_VstarSession (α := α) (enc := enc) machine)).preprocess
    (prepare := fun p => (n p, (a p, limit p, st p), ([] : List Bool))) (by realize_ppt)
  dsimp only [VstarSession] at hsingle
  have hrep := hsingle.replicate hatt
  have hfs := computableInPolyTime_firstSuccess (enc := encSt)
    (input := encProd input (encList (encSilentOption encSt)))
    (d := fun p => st p.1) (attempts := Prod.snd) (by realize_ppt) (by realize_ppt)
  realize_ppt [simSessionStep]

theorem mem_support_simSessionStep {tapes : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit)
    (generator : List Bool → List Bool) (s m limit att : ℕ) (φ : CNF ℕ)
    {st st' : ℕ × FiniteConfig tapes Bool Control Unit}
    (hst' : st' ∈ (ProbComp.eval (simSessionStep machine generator s m limit att φ st)).support) :
    st' = st ∨ st' ∈ OracleComp.support (sessionStep machine limit st.1 2 st.2) := by
  simp only [simSessionStep, ProbComp.eval_map, PMF.mem_support_map_iff] at hst'
  obtain ⟨xs, hxs, rfl⟩ := hst'
  exact (firstSuccess_eq_or_mem st xs).imp_right fun h =>
    mem_support_gmwSimAttempt generator s m φ _
      (((ProbComp.mem_support_replicate_iff _ _ _).mp hxs).2 _ h)

private theorem length_encSessionState_le {tapes : ℕ} {Control : Type} [Finite Control] :
    ∃ C : ℕ, ∀ (W T : ℕ) (st : ℕ × FiniteConfig tapes Bool Control Unit),
      st.1 ≤ T → FiniteConfig.SpaceBound W (T - st.1) T st.2 →
      (encProd encUnary encFiniteConfig st).length ≤ C * (W + T + 1) := by
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := tapes) (State := Control) (Oracle := Unit)
  refine ⟨2 * cf + 3, fun W T st h1 h2 => ?_⟩
  have hcfg : (encFiniteConfig st.2).length ≤ cf * (2 * (W + T + 1)) :=
    (hcf W (T - st.1) T st.2 h2).trans (Nat.mul_le_mul_left cf (by omega))
  have hring : (2 * cf + 3) * (W + T + 1) = cf * (2 * (W + T + 1)) + 3 * (W + T + 1) := by ring
  enc_len

theorem isPPTOn_iterate_simSessionStep_finishSessionRun {α Param : Type}
    {enc : α ↪ List Bool} {input : Param ↪ List Bool}
    {tapes : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit)
    {generator : List Bool → List Bool} {length : ℕ → ℕ} {f : α → CNF ℕ}
    {n T att K : Param → ℕ} {a : Param → α} {word : Param → List Bool}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = length s.length)
    (hf : ComputableInPolyTime f enc encCNF)
    (hn : ComputableInPolyTime n input encUnary)
    (hT : ComputableInPolyTime T input encUnary)
    (hatt : ComputableInPolyTime att input encUnary)
    (hK : ComputableInPolyTime K input encUnary)
    (ha : ComputableInPolyTime a input enc)
    (hword : ComputableInPolyTime word input encBits) :
    IsPPTOn input encBits (fun p => do
      let st' ← OracleComp.iterate (K p)
        (simSessionStep machine generator (n p + 7) (length (n p + 7)) (T p) (att p) (f (a p)))
        (T p, FiniteConfig.init machine.initial (word p))
      finishSessionRun machine (T p) st') := by
  let encSt := encProd encUnary (encFiniteConfig (k := tapes) (State := Control) (Oracle := Unit))
  obtain ⟨C, hC⟩ := length_encSessionState_le (tapes := tapes) (Control := Control)
  have hp1 := ComputableInPolyTime.fst input encSt
  have hstep := isPPTOn_simSessionStep machine hg hlen hf
    (hn.comp' hp1) (hT.comp' hp1) (hatt.comp' hp1) (ha.comp' hp1) (.snd input encSt)
  have hiter := (IsPPTOn.iterateWith_spec (input := input) (stateEncoding := encSt) (count := K)
    (initial := fun p => (T p, FiniteConfig.init machine.initial (word p)))
    (step := fun p => simSessionStep machine generator (n p + 7) (length (n p + 7)) (T p) (att p)
      (f (a p)))
    hK (by realize_ppt) hstep
    (fun p _ st => st.1 ≤ T p ∧ FiniteConfig.SpaceBound (word p).length (T p - st.1) (T p) st.2)
    (fun p => ⟨le_rfl, by simpa only [Nat.sub_self] using
      FiniteConfig.spaceBound_init machine.initial (word p) (T p)⟩)
    (fun p _ st _ hst next hnext => (mem_support_simSessionStep _ _ _ _ _ _ _ hnext).elim
      (· ▸ hst) (mem_support_sessionStep machine (T p) 2 hst.1 hst.2))
    (size := fun p => C * ((word p).length + T p + 1)) (by growth_poly)
    (fun p _ st _ ⟨h1, h2⟩ => hC _ _ st h1 h2)).1
  have hfin := isPPTOn_finishSessionRun machine
  realize_ppt

theorem length_enc_of_mem_support_sessionStep {tapes : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit) :
    ∃ C : ℕ, ∀ (limit q : ℕ) (st res : ℕ × FiniteConfig tapes Bool Control Unit),
      res ∈ OracleComp.support (sessionStep machine limit st.1 q st.2) →
      (encSilentOption (encProd encUnary encFiniteConfig) (some res)).length ≤
        C * (limit + (encProd encUnary encFiniteConfig st).length + 1) := by
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := tapes) (State := Control) (Oracle := Unit)
  refine ⟨4 * cf + 6, fun limit q st res hres => ?_⟩
  let L₀ := (encFiniteConfig st.2).length
  obtain ⟨hrem, hsb⟩ := mem_support_sessionStep machine limit q (T := L₀ + st.1)
    (Nat.le_add_left _ _) (by
      rw [Nat.add_sub_cancel]
      exact (spaceBound_of_encFiniteConfig st.2).mono le_rfl le_rfl (Nat.zero_le _)) hres
  have hcfg : (encFiniteConfig res.2).length ≤
      cf * (2 * (limit + (encProd encUnary encFiniteConfig st).length + 1)) :=
    (hcf L₀ (L₀ + st.1 - res.1) limit res.2 hsb).trans (Nat.mul_le_mul_left cf (by enc_len [L₀]))
  have hring : (4 * cf + 6) * (limit + (encProd encUnary encFiniteConfig st).length + 1) =
      2 * (cf * (2 * (limit + (encProd encUnary encFiniteConfig st).length + 1))) +
        6 * (limit + (encProd encUnary encFiniteConfig st).length + 1) := by ring
  enc_len [L₀] at hcfg hring ⊢

theorem isPPTOn_attemptWithPadsStep {α Param : Type}
    {enc : α ↪ List Bool} {input : Param ↪ List Bool}
    {tapes : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit)
    {generator : List Bool → List Bool} {f : α → CNF ℕ}
    {n s m limit : Param → ℕ} {a : Param → α} {w : Param → List Bool}
    {st : Param → ℕ × FiniteConfig tapes Bool Control Unit}
    {state : Param → Option (ℕ × FiniteConfig tapes Bool Control Unit) × List (List Bool)}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hf : ComputableInPolyTime f enc encCNF)
    (hn : ComputableInPolyTime n input encUnary)
    (hs : ComputableInPolyTime s input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hlimit : ComputableInPolyTime limit input encUnary)
    (ha : ComputableInPolyTime a input enc)
    (hw : ComputableInPolyTime w input encBits)
    (hst : ComputableInPolyTime st input (encProd encUnary encFiniteConfig))
    (hstate : ComputableInPolyTime state input
      (encProd (encSilentOption (encProd encUnary encFiniteConfig)) (encList encBits))) :
    IsPPTOn input (encProd (encSilentOption (encProd encUnary encFiniteConfig)) (encList encBits))
      (fun p => attemptWithPadsStep machine generator (s p) (m p) (limit p)
        (f (a p)) (w p) (st p) (state p)) := by
  have htot := computableInPolyTime_totalLen hf
  have hreal := isPPTOn_gmwRealWithPads (Vstar := VstarSession (α := α) machine) hg
    (isOraclePPTOn_VstarSession (α := α) (enc := enc) machine)
    hn hs hm (a := fun p => (a p, limit p, st p)) (z := fun _ => [])
    (φ := fun p => f (a p)) (pads := fun p => (state p).2.take (totalLen (f (a p))))
    (by realize_ppt) (by realize_ppt) hw (by realize_ppt) (by realize_ppt)
  dsimp only [VstarSession] at hreal
  realize_ppt [attemptWithPadsStep, Option.or]

theorem mem_support_attemptWithPadsStep {tapes : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit)
    (generator : List Bool → List Bool) (s m limit : ℕ) (φ : CNF ℕ) (w : List Bool)
    (st : ℕ × FiniteConfig tapes Bool Control Unit)
    {state next : Option (ℕ × FiniteConfig tapes Bool Control Unit) × List (List Bool)}
    (hnext : next ∈
      (ProbComp.eval (attemptWithPadsStep machine generator s m limit φ w st state)).support) :
    (∀ v, next.1 = some v →
      state.1 = some v ∨ v ∈ OracleComp.support (sessionStep machine limit st.1 2 st.2)) ∧
    (encList encBits next.2).length ≤ (encList encBits state.2).length := by
  simp only [attemptWithPadsStep, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hnext
  obtain ⟨res, hres, rfl⟩ := hnext
  refine ⟨fun v hv => ?_, length_encList_sublist encBits (List.drop_sublist _ _)⟩
  cases h1 : state.1 with
  | some u => exact Or.inl (by simpa [h1] using hv)
  | none =>
    simp only [h1, Option.or] at hv
    subst hv
    exact Or.inr (mem_support_gmwRealWithPads generator s m φ w _ _ hres)

theorem isPPTOn_sessionWithPadsStep_and_support {α Param : Type}
    {enc : α ↪ List Bool} {input : Param ↪ List Bool}
    {tapes : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit)
    {generator : List Bool → List Bool} {f : α → CNF ℕ}
    {n s m limit att : Param → ℕ} {a : Param → α} {w : Param → List Bool}
    {state : Param → (ℕ × FiniteConfig tapes Bool Control Unit) × List (List Bool)}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hf : ComputableInPolyTime f enc encCNF)
    (hn : ComputableInPolyTime n input encUnary)
    (hs : ComputableInPolyTime s input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hlimit : ComputableInPolyTime limit input encUnary)
    (hatt : ComputableInPolyTime att input encUnary)
    (ha : ComputableInPolyTime a input enc)
    (hw : ComputableInPolyTime w input encBits)
    (hstate : ComputableInPolyTime state input
      (encProd (encProd encUnary encFiniteConfig) (encList encBits))) :
    IsPPTOn input (encProd (encProd encUnary encFiniteConfig) (encList encBits))
      (fun p => sessionWithPadsStep machine generator (s p) (m p) (limit p) (att p)
        (f (a p)) (w p) (state p)) ∧
    ∀ p next, next ∈ (ProbComp.eval (sessionWithPadsStep machine generator
        (s p) (m p) (limit p) (att p) (f (a p)) (w p) (state p))).support →
      (next.1 = (state p).1 ∨
        next.1 ∈ OracleComp.support
          (Function.uncurry (fun rem cfg => sessionStep machine (limit p) rem 2 cfg)
            (state p).1)) ∧
      (encList encBits next.2).length ≤ (encList encBits (state p).2).length := by
  let encSt := encProd encUnary (encFiniteConfig (k := tapes) (State := Control) (Oracle := Unit))
  let encLoop := encProd (encSilentOption encSt) (encList encBits)
  obtain ⟨C, hC⟩ := length_enc_of_mem_support_sessionStep machine
  have hp1 := ComputableInPolyTime.fst input encLoop
  have hstep := isPPTOn_attemptWithPadsStep machine hg hf
    (hn.comp' hp1) (hs.comp' hp1) (hm.comp' hp1) (hlimit.comp' hp1)
    (ha.comp' hp1) (hw.comp' hp1) (hstate.comp' hp1).fst' (.snd input encLoop)
  -- `growth_poly` reads `hstPoly` and `hpadsPoly` from the local context.
  have hstPoly := (hstate.fst').polyBounded_length
  have hpadsPoly := (hstate.snd').polyBounded_length
  have hiter := IsPPTOn.iterateWith_spec (input := input) (stateEncoding := encLoop) (count := att)
    (initial := fun p => (none, (state p).2))
    (step := fun p => attemptWithPadsStep machine generator (s p) (m p) (limit p)
      (f (a p)) (w p) (state p).1)
    hatt (by realize_ppt) hstep
    (fun p _ cur =>
      (∀ v, cur.1 = some v →
        v ∈ OracleComp.support (sessionStep machine (limit p) (state p).1.1 2 (state p).1.2)) ∧
      (encList encBits cur.2).length ≤ (encList encBits (state p).2).length)
    (fun _ => ⟨by rintro _ ⟨⟩, le_rfl⟩)
    (fun p _ cur _ hcur next hnext =>
      let ⟨h1, h2⟩ := mem_support_attemptWithPadsStep machine generator
        (s p) (m p) (limit p) (f (a p)) (w p) (state p).1 hnext
      ⟨fun v hv => (h1 v hv).elim (hcur.1 v) id, h2.trans hcur.2⟩)
    (size := fun p => 2 * (C * (limit p + (encSt (state p).1).length + 1) + 1) +
      (encList encBits (state p).2).length)
    (by growth_poly)
    (fun p _ cur _ ⟨h1, h2⟩ => by
      have hopt : (encSilentOption encSt cur.1).length ≤
          C * (limit p + (encSt (state p).1).length + 1) := by
        cases hopt_eq : cur.1 with
        | none => simp [encSilentOption]
        | some v => exact hC (limit p) 2 (state p).1 v (h1 v hopt_eq)
      enc_len [encLoop])
  refine ⟨?_, fun p next hnext => ?_⟩
  · have hiter1 := hiter.1
    realize_ppt [sessionWithPadsStep]
  · simp only [sessionWithPadsStep, bind_pure_comp, ProbComp.eval_map,
      PMF.mem_support_map_iff] at hnext
    obtain ⟨cur, hcur, rfl⟩ := hnext
    obtain ⟨h1, h2⟩ := hiter.2 p cur hcur
    exact ⟨by cases hopt : cur.1 with
      | none => exact Or.inl rfl
      | some v => exact Or.inr (h1 v hopt), h2⟩

theorem isPPTOn_runAllSessionsWithPads {α Param : Type}
    {enc : α ↪ List Bool} {input : Param ↪ List Bool}
    {tapes : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM tapes Bool Control Unit)
    {generator : List Bool → List Bool} {f : α → CNF ℕ}
    {n s m T att K : Param → ℕ} {a : Param → α} {w word : Param → List Bool}
    {pads : Param → List (List Bool)}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hf : ComputableInPolyTime f enc encCNF)
    (hn : ComputableInPolyTime n input encUnary)
    (hs : ComputableInPolyTime s input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hT : ComputableInPolyTime T input encUnary)
    (hatt : ComputableInPolyTime att input encUnary)
    (hK : ComputableInPolyTime K input encUnary)
    (ha : ComputableInPolyTime a input enc)
    (hw : ComputableInPolyTime w input encBits)
    (hword : ComputableInPolyTime word input encBits)
    (hpads : ComputableInPolyTime pads input (encList encBits)) :
    IsPPTOn input encBits (fun p =>
      runAllSessionsWithPads machine generator (s p) (m p) (T p) (att p) (K p)
        (f (a p)) (w p) (word p) (pads p)) := by
  let encOuter := encProd (encProd encUnary
    (encFiniteConfig (k := tapes) (State := Control) (Oracle := Unit))) (encList encBits)
  obtain ⟨C, hC⟩ := length_encSessionState_le (tapes := tapes) (Control := Control)
  have hp1 := ComputableInPolyTime.fst input encOuter
  have hstep := isPPTOn_sessionWithPadsStep_and_support machine hg hf
    (hn.comp' hp1) (hs.comp' hp1) (hm.comp' hp1) (hT.comp' hp1) (hatt.comp' hp1)
    (ha.comp' hp1) (hw.comp' hp1) (.snd input encOuter)
  have hiter := (IsPPTOn.iterateWith_spec (input := input) (stateEncoding := encOuter) (count := K)
    (initial := fun p => ((T p, FiniteConfig.init machine.initial (word p)), pads p))
    (step := fun p => sessionWithPadsStep machine generator (s p) (m p) (T p) (att p)
      (f (a p)) (w p))
    hK (by realize_ppt) hstep.1
    (fun p _ cur => cur.1.1 ≤ T p ∧
      FiniteConfig.SpaceBound (word p).length (T p - cur.1.1) (T p) cur.1.2 ∧
      (encList encBits cur.2).length ≤ (encList encBits (pads p)).length)
    (fun p => ⟨le_rfl, by simpa only [Nat.sub_self] using
      FiniteConfig.spaceBound_init machine.initial (word p) (T p), le_rfl⟩)
    (fun p _ cur _ hcur next hnext =>
      let ⟨h1, h2⟩ := hstep.2 (p, cur) next hnext
      h1.elim (fun heq => ⟨heq ▸ hcur.1, heq ▸ hcur.2.1, h2.trans hcur.2.2⟩) fun hmem =>
        let ⟨hrem, hsb⟩ := mem_support_sessionStep machine (T p) 2 hcur.1 hcur.2.1 hmem
        ⟨hrem, hsb, h2.trans hcur.2.2⟩)
    (size := fun p => 2 * (C * ((word p).length + T p + 1)) + 1 + (encList encBits (pads p)).length)
    (by growth_poly)
    (fun p _ cur _ ⟨h1, h2, h3⟩ => by
      have hst := hC _ _ cur.1 h1 h2
      enc_len [encOuter] at hst ⊢)).1
  have hfin := isPPTOn_finishSessionRun machine
  realize_ppt [runAllSessionsWithPads]

/-! ### Step 4: Multi-session simulator `gmwSeqSimulator` and reduction `gmwSeqViewReduction` -/

/-- Witness-free multi-session simulator for the `k n`-fold sequentially composed GMW protocol.
For any uniform strict oracle PPT malicious verifier `Vstar` (`IsOraclePPTOn`), it extracts a
realizing multi-tape probabilistic oracle Turing machine and polynomial clock, executes `k n`
sequential simulated sessions (`simSessionStep` with `n + 1` attempts per session) on the machine
configuration, and finishes any remaining machine steps with `finishSessionRun`. -/
noncomputable def gmwSeqSimulator {α : Type} (enc : α ↪ List Bool)
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (f : α → CNF ℕ) (k : ℕ → ℕ)
    (Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool))
    (n : ℕ) (a : α) (z : List Bool) : ProbComp (List Bool) := by
  classical
  let encIn := encProd encUnary (encProd enc encBits)
  by_cases hV : IsOraclePPTOn encIn encBits (fun (n, a, z) => Vstar n a z)
  · have hW := hV.exists_halting_polyClock
    let tapes := hW.choose
    let Control := hW.choose_spec.choose
    letI : Finite Control := hW.choose_spec.choose_spec.choose
    let machine := hW.choose_spec.choose_spec.choose_spec.choose
    let c := hW.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let d := hW.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let word := encIn (n, a, z)
    let T := c * (word.length + 1) ^ d
    exact do
      let st' ← OracleComp.iterate (k n)
        (simSessionStep machine generator (n + 7) (length (n + 7)) T (n + 1) (f a))
        (T, FiniteConfig.init machine.initial word)
      finishSessionRun machine T st'
  · exact pure []

/-- `gmwSeqSimulator` is a uniform strict PPT program whenever `generator`, `f`, and `k` are
polynomial-time computable and `Vstar` is uniform strict oracle PPT. -/
theorem isPPTOn_gmwSeqSimulator {α : Type} {enc : α ↪ List Bool}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ} {f : α → CNF ℕ}
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool)}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = length s.length)
    (hf : ComputableInPolyTime f enc encCNF)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, a, z) => Vstar n a z)) :
    IsPPTOn (encInstanceAuxInput enc) encBits
      (fun (n, a, z) => gmwSeqSimulator enc generator length f k Vstar n a z) := by
  let encIn := encProd encUnary (encProd enc encBits)
  have hW := hV.exists_halting_polyClock
  have : Finite hW.choose_spec.choose := hW.choose_spec.choose_spec.choose
  let machine := hW.choose_spec.choose_spec.choose_spec.choose
  let c := hW.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let d := hW.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hmain := isPPTOn_iterate_simSessionStep_finishSessionRun (input := encIn) machine hg hlen hf
    (n := Prod.fst) (T := fun p => c * ((encIn p).length + 1) ^ d) (att := fun p => p.1 + 1)
    (K := fun p => k p.1) (a := fun p => p.2.1) (word := encIn)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (ComputableInPolyTime.of_eq fun _ => rfl)
  exact (congrArg (IsPPTOn _ _) (funext fun ⟨n, a, z⟩ => by
    simp only [gmwSeqSimulator, encIn, hV, ↓reduceDIte, machine, c, d])).mp hmain

/-- Single-challenge PRG distinguisher for the `k n`-session GMW view hybrid.
It uses `sequenceTest` to splice `challenge` into the flat sequence of
`k n * ((n + 1) * totalLen (f a))` unopened pads, runs `runAllSessionsWithPads` on the verifier's
realizing machine, and passes the resulting view to `adversary n a z`. -/
noncomputable def gmwSeqViewReduction {α : Type} (enc : α ↪ List Bool)
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (f : α → CNF ℕ) (k : ℕ → ℕ)
    (Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool))
    (adversary : ℕ → α → List Bool → List Bool → ProbComp Bool)
    (n : ℕ) (a : α) (w z : List Bool) (challenge : List Bool) : ProbComp Bool := by
  classical
  let encIn := encProd encUnary (encProd enc encBits)
  by_cases hV : IsOraclePPTOn encIn encBits (fun (n, a, z) => Vstar n a z)
  · have hW := hV.exists_halting_polyClock
    let tapes := hW.choose
    let Control := hW.choose_spec.choose
    letI : Finite Control := hW.choose_spec.choose_spec.choose
    let machine := hW.choose_spec.choose_spec.choose_spec.choose
    let c := hW.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let d := hW.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let word := encIn (n, a, z)
    let T := c * (word.length + 1) ^ d
    exact sequenceTest
      (BitString.sampleList (length (n + 7)))
      (generator <$> BitString.sampleList (n + 7))
      (k n * ((n + 1) * totalLen (f a)))
      (fun pads => do
        let view ← runAllSessionsWithPads machine generator
          (n + 7) (length (n + 7)) T (n + 1) (k n) (f a) w word pads
        adversary n a z view)
      challenge
  · exact pure false

/-- **Pointwise finite multi-session GMW view reduction** for every valid instance, witness, and
auxiliary word. Across `k n` sequential executions, the distinguishing advantage between the real
view of any uniform strict oracle PPT malicious verifier `Vstar` and `gmwSeqSimulator` is bounded
by `(k n : ℝ≥0) * (7 / 8) ^ (n + 1)` plus `dyadicSize (k n * ((n + 1) * totalLen (f a)))` times
the PRG advantage of `gmwSeqViewReduction` at seed length `n + 7`. -/
theorem gmwSeqView_advantage_le {α : Type} {enc : α ↪ List Bool}
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (f : α → CNF ℕ) (k : ℕ → ℕ)
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool)}
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, a, z) => Vstar n a z))
    (adversary : ZKDistinguisher α)
    (n : ℕ) (a : α) (w z : List Bool) (hw : ThreeSAT.verifier (f a, w) = true) :
    Game.advantage
        (distinguishingGame
          (zkRealView (gmwSeqProver generator (n + 7) (length (n + 7)) (f a) w (k n))
            (Vstar n a z))
          (adversary n a z))
        (distinguishingGame
          (ProbComp.eval (gmwSeqSimulator enc generator length f k Vstar n a z))
          (adversary n a z)) ≤
      (k n : ℝ≥0) * (7 / 8 : ℝ≥0) ^ (n + 1) +
        (dyadicSize (k n * ((n + 1) * totalLen (f a))) : ℝ≥0) *
          Game.advantage
            (ProbComp.eval ((generator <$> BitString.sampleList (n + 7)) >>=
              gmwSeqViewReduction enc generator length f k Vstar adversary n a w z))
            (ProbComp.eval (BitString.sampleList (length (n + 7)) >>=
              gmwSeqViewReduction enc generator length f k Vstar adversary n a w z)) := by
  let encIn := encProd encUnary (encProd enc encBits)
  have hW := hV.exists_halting_polyClock
  let machine := hW.choose_spec.choose_spec.choose_spec.choose
  let c := hW.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let d := hW.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let word := encIn (n, a, z)
  let T := c * (word.length + 1) ^ d
  let st₀ : ℕ × FiniteConfig hW.choose Bool hW.choose_spec.choose Unit :=
    (T, FiniteConfig.init machine.initial word)
  let post st' := (ProbComp.eval (finishSessionRun machine T st')).bind
    (fun view => ProbComp.eval (adversary n a z view))
  have hmach : ProbComp.eval (gmwSeqInteract generator (n + 7) (length (n + 7)) (f a) w (k n)
      (Vstar n a z)) = ProbComp.eval (gmwSeqInteract generator (n + 7) (length (n + 7)) (f a) w
      (k n) (machine.runOracle T word)) := by
    simp only [gmwSeqInteract, ProbComp.eval_bind, eval_runSeq]
    refine congrArg (PMF.bind _) (funext fun cs => congrArg (PMF.map Prod.fst) ?_)
    simpa only [coe_encBits, id_map, machine, c, d, T, word, encIn, encInstanceAuxInput] using
      (ProbOracleComp.runWith_map _ encBits (Vstar n a z) (false, cs)).trans
        (hW.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec (n, a, z)
          (Bool × List ProverCoins) _ (false, cs)).1
  rw [zkRealView, ← eval_gmwSeqInteract, hmach,
    eval_gmwSeqInteract_runOracle_eq_iterate_realSessionStep]
  simp only [pmf_norm, gmwSeqSimulator, gmwSeqViewReduction, hV, ↓reduceDIte,
    distinguishingGame_eq_bind]
  have hseq := sequenceTest_advantage (BitString.sampleList (length (n + 7)))
    (generator <$> BitString.sampleList (n + 7)) (k n * ((n + 1) * totalLen (f a)))
    (fun pads => runAllSessionsWithPads machine generator (n + 7) (length (n + 7)) T (n + 1) (k n)
      (f a) w word pads >>= adversary n a z)
  simp only [Experiment.advantage] at hseq
  rw [← bind_assoc, ProbComp.eval_bind, eval_replicate_runAllSessionsWithPads_prg,
    ProbComp.eval_bind, ← bind_assoc, ProbComp.eval_bind,
    eval_replicate_runAllSessionsWithPads_uniform _ _ _ _ _ _ _ _ _ _ hw] at hseq
  simp only [pmf_norm] at hseq
  refine (Game.advantage_triangle _
    ((ProbComp.eval (OracleComp.iterate (k n)
      (realPRGPadsSessionStep machine generator (n + 7) (length (n + 7)) T (n + 1) (f a) w)
      st₀)).bind post) _).trans ?_
  rw [← hseq]
  exact add_le_add (advantage_iterate_realSessionStep_realPRGPadsSessionStep_le machine
    generator (n + 7) (length (n + 7)) T (n + 1) (f a) w (k n) st₀ post) le_rfl

private theorem isPPTOn_gmwSeqViewReduction_aux {α Aux : Type}
    {enc : α ↪ List Bool} {encAux : Aux ↪ List Bool}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ} {f : α → CNF ℕ}
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool)}
    {adversary : ℕ → α → List Bool → List Bool → ProbComp Bool}
    {zV zA : Aux → List Bool}
    (hzV : ComputableInPolyTime zV encAux encBits)
    (hzA : ComputableInPolyTime zA encAux encBits)
    (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = length s.length)
    (hf : ComputableInPolyTime f enc encCNF)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, a, z) => Vstar n a z))
    (hadv : IsPPTOn (encProd (encInstanceAuxInput enc) encBits) encBool
      (fun ((n, a, z'), view) => adversary n a z' view)) :
    IsPPTOn
      (encProd (encProd encUnary (encProd enc (encProd encBits encAux))) encBits) encBool
      (fun ((n, a, w, aux), challenge) =>
        gmwSeqViewReduction enc generator length f k Vstar
          (fun n a _ view => adversary n a (zA aux) view) n a w (zV aux) challenge) := by
  let encIn := encProd encUnary (encProd enc encBits)
  let input := encProd encUnary (encProd enc (encProd encBits encAux))
  have hW := hV.exists_halting_polyClock
  have : Finite hW.choose_spec.choose := hW.choose_spec.choose_spec.choose
  let machine := hW.choose_spec.choose_spec.choose_spec.choose
  let c := hW.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let d := hW.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have htotal := computableInPolyTime_totalLen hf
  have hlength := PRG.polyTime_length hg hlen
  let wordFn (p : ℕ × (α × (List Bool × Aux))) : List Bool := encIn (p.1, p.2.1, zV p.2.2.2)
  have hwordFn : ComputableInPolyTime wordFn input encBits :=
    ComputableInPolyTime.encoding_comp (by realize_ppt [input, encIn])
  let runFn (p : (ℕ × (α × (List Bool × Aux))) × List Bool) (xs : List (List Bool)) :=
    runAllSessionsWithPads machine generator (p.1.1 + 7) (length (p.1.1 + 7))
      (c * ((wordFn p.1).length + 1) ^ d) (p.1.1 + 1) (k p.1.1) (f p.1.2.1) p.1.2.2.1
      (wordFn p.1) xs
  have hrun : IsPPTOn (encProd (encProd input encBits) (encList encBits)) encBits
      (fun q => runFn q.1 q.2) :=
    isPPTOn_runAllSessionsWithPads machine hg hf (n := fun q => q.1.1.1)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hseq := isPPTOn_sequenceTest (input := encProd input encBits) (sample := encBits)
    (replacement := fun p => BitString.sampleList (length (p.1.1 + 7)))
    (original := fun p => generator <$> BitString.sampleList (p.1.1 + 7))
    (count := fun p => k p.1.1 * ((p.1.1 + 1) * totalLen (f p.1.2.1)))
    (test := fun p xs => runFn p xs >>= adversary p.1.1 p.1.2.1 (zA p.1.2.2.2))
    (challenge := Prod.snd)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact (congrArg (IsPPTOn _ _) (funext fun ⟨⟨n, a, w, aux⟩, challenge⟩ => by
    simp only [gmwSeqViewReduction, encIn, hV, ↓reduceDIte, machine, c, d, wordFn, runFn])).mp hseq

/-- `gmwSeqViewReduction` has a strict uniform clock polynomial in its complete encoded input
`((1^n, (a, (w, z))), challenge)`. -/
theorem isPPTOn_gmwSeqViewReduction {α : Type} {enc : α ↪ List Bool}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ} {f : α → CNF ℕ}
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool)}
    {adversary : ZKDistinguisher α}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = length s.length)
    (hf : ComputableInPolyTime f enc encCNF)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, a, z) => Vstar n a z))
    (hadv : adversary.IsPPT enc) :
    IsPPTOn
      (encProd (encInstanceWitnessAuxInput enc) encBits) encBool
      (fun ((n, a, w, z), challenge) =>
        gmwSeqViewReduction enc generator length f k Vstar adversary n a w z challenge) :=
  (congrArg (IsPPTOn _ _) (funext fun ⟨⟨_, _, _, _⟩, _⟩ => by
    simp only [gmwSeqViewReduction])).mp (isPPTOn_gmwSeqViewReduction_aux
      (.id' (encIn := encBits)) (.id' (encIn := encBits)) hg hlen hf hk hV hadv)

/-- Under `AdvicePRG enc generator length`, the `k n`-session real GMW interaction view and
`gmwSeqSimulator` have negligible distinguishing advantage against every full-input uniform strict
PPT distinguisher across all polynomially bounded valid instance, witness, verifier-auxiliary, and
distinguisher-auxiliary families. -/
theorem AdvicePRG.gmwSeqView_negligible {α : Type} {enc : α ↪ List Bool}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ} {f : α → CNF ℕ}
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool)}
    {adversary : ZKDistinguisher α}
    (hAdv : AdvicePRG enc generator length)
    (hf : ComputableInPolyTime f enc encCNF)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, a, z) => Vstar n a z))
    (hadv : adversary.IsPPT enc)
    {a : ℕ → α} {w z z' : ℕ → List Bool}
    (ha : PolynomiallyBounded (fun n => (enc (a n)).length))
    (hw : PolynomiallyBounded (fun n => (w n).length))
    (hz : PolynomiallyBounded (fun n => (z n).length))
    (hz' : PolynomiallyBounded (fun n => (z' n).length))
    (hw_sat : ∀ n, ThreeSAT.verifier (f (a n), w n) = true) :
    Negligible (fun n => Game.advantage
      (distinguishingGame
        (zkRealView (gmwSeqProver generator (n + 7) (length (n + 7)) (f (a n)) (w n) (k n))
          (Vstar n (a n) (z n)))
        (adversary n (a n) (z' n)))
      (distinguishingGame
        (ProbComp.eval (gmwSeqSimulator enc generator length f k Vstar n (a n) (z n)))
        (adversary n (a n) (z' n)))) := by
  have haux : PolynomiallyBounded (fun n => (encProd encBits encBits (z n, z' n)).length) := by
    simpa only [length_encProd, encBits_apply] using
      (((PolynomiallyBounded.const 2).mul hz).add (.const 1)).add hz'
  have hneg := hAdv.negligible_encoded
    (isPPTOn_gmwSeqViewReduction_aux (.fst encBits encBits) (.snd encBits encBits)
      hAdv.1 hAdv.2.1 hf hk hV hadv) ha hw haux
  dsimp only at hneg
  have hcount_poly : PolynomiallyBounded (fun n => totalLen (f (a n))) :=
    ((computableInPolyTime_totalLen hf).polyBounded.comp
      ⟨_, ha, fun _ => le_rfl⟩).polynomiallyBounded
  negligible using fun n =>
    gmwSeqView_advantage_le generator length f k hV
      (fun m a _ view => adversary m a (z' n) view) n (a n) (w n) (z n) (hw_sat n)

/-- **Zero-knowledge simulation of the sequentially amplified GMW protocol.** For any uniform strict
oracle PPT malicious verifier `Vstar` and any deterministic polynomial-time families of instances
`a`, valid `ThreeSAT` witnesses `w`, and auxiliary inputs `z`, the `k n`-session real interaction
view of `Vstar` with `gmwSeqProver` is computationally indistinguishable from
`gmwSeqSimulator`. -/
theorem gmwSeqView_indistinguishable_gmwSeqSimulator {α : Type} {enc : α ↪ List Bool}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    {f : α → CNF ℕ} (hf : ComputableInPolyTime f enc encCNF)
    (hk : ComputableInPolyTime k encUnary encUnary)
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool)}
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, a, z) => Vstar n a z))
    {a : ℕ → α} {w z : ℕ → List Bool}
    (ha : ComputableInPolyTime a encUnary enc)
    (hw_comp : ComputableInPolyTime w encUnary encBits)
    (hz : ComputableInPolyTime z encUnary encBits)
    (hw_sat : ∀ n, ThreeSAT.verifier (f (a n), w n) = true) :
    ComputationallyIndistinguishable
      (fun n => zkRealView (gmwSeqProver generator (n + 7) (length (n + 7)) (f (a n)) (w n) (k n))
        (Vstar n (a n) (z n)))
      (fun n => ProbComp.eval (gmwSeqSimulator enc generator length f k Vstar n (a n) (z n))) := by
  intro adversary hadversary
  have hred : IsPPT encBool (fun n challenge =>
      gmwSeqViewReduction enc generator length f k Vstar (fun n _ _ view => adversary n view)
        n (a n) (w n) (z n) challenge) :=
    (isPPTOn_gmwSeqViewReduction (adversary := fun n _ _ view => adversary n view)
      hG.polyTime hG.length_eq hf hk hV (by realize_ppt [ZKDistinguisher.IsPPT])).preprocess
      (input := encProd encUnary encBits)
      (prepare := fun p => ((p.1, a p.1, w p.1, z p.1), p.2)) (by realize_ppt)
  have hneg := (hG.indistinguishable.shift 7) _ hred
  simp only [pmf_norm, distinguishingGame_eq_bind, generatorEnsemble] at hneg
  have hcount_poly : PolynomiallyBounded (fun n => totalLen (f (a n))) :=
    ((computableInPolyTime_totalLen hf).comp ha).polynomiallyBounded
  negligible using fun n => by
    simpa only [pmf_norm, BitString.eval_sampleList] using
      gmwSeqView_advantage_le generator length f k hV (fun n _ _ view => adversary n view)
        n (a n) (w n) (z n) (hw_sat n)

end Cslib.Crypto.GMW
