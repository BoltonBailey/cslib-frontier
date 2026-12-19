/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Security
import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind

/-!
# Interactive reductions in the plain model

In the plain model neither party has oracles, and a run is an ordinary probabilistic program.
`Interactive.plainLaw` is the law of a prover-side program, and
`Interactive.World.plain_eval_execute` computes the law of a whole execution from the law of the
prover's run. The main result is that round-by-round soundness implies soundness with the sum of
the per-round errors (`Interactive.Verifier.RbrSound.sound`), against arbitrary prover strategies.

## Main definitions

* `Interactive.plainLaw`: the law of a program without oracles.
* `Interactive.Reduction.honestTranscript`, `Interactive.Reduction.PerfectHVZK`: honest plain-model
  transcript distribution and exact honest-verifier zero knowledge.

## Main results

* `Interactive.World.plain_eval_execute`: the law of an execution in the plain model.
* `Interactive.Reduction.honestTranscript_eq_plainLaw`, `Interactive.Reduction.PerfectHVZK.hvzk`,
  `Interactive.Reduction.HVZK.mono`: plain-model honest-transcript marginal and HVZK bridges.
* `Interactive.rbrFrom_le`: from a doomed prefix, the rest of a run wins with probability at most
  the remaining errors.
* `Interactive.Verifier.RbrSound.sound`: round-by-round soundness implies soundness.

## References

* [R. Canetti, Y. Chen, J. Holmgren, A. Lombardi, G. N. Rothblum, R. D. Rothblum, D. Wichs,
  *Fiat–Shamir: from practice to theory*][CanettiCHLRRW2019]
-/

@[expose] public section

namespace Cslib.Interactive

open scoped ENNReal
open Spec

/-- The law of a program without external oracles: its private coins are fair. -/
noncomputable def plainLaw {α : Type} (p : ProbOracleComp OracleSpec.empty α) : PMF α :=
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun e => e.elim) p

/-- The law of a joint program in the plain model. -/
private noncomputable def runLaw {α : Type}
    (p : ProbOracleComp (OracleSpec.empty ⊕ₒ OracleSpec.empty) α) : PMF α :=
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
    (OracleComp.sumHandler (fun e => e.elim) fun e => e.elim)) p

private theorem plain_eval {α : Type}
    (p : ProbOracleComp (OracleSpec.empty ⊕ₒ OracleSpec.empty) α) :
    World.plain.eval p = runLaw p := by
  have h := OracleComp.run_interpret_stateless (m := PMF) (State := Unit)
    (OracleComp.sumHandler ProbComp.unifOracle
      (OracleComp.sumHandler (fun e => e.elim) fun e => e.elim)) p ()
  have hh : (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
      World.plain.impl) =
      fun q s => (fun a => (a, s)) <$> OracleComp.sumHandler ProbComp.unifOracle
        (OracleComp.sumHandler (fun e => e.elim) fun e => e.elim) q := by
    funext q s
    rcases q with n | e | e
    · rfl
    · exact e.elim
    · exact e.elim
  unfold World.eval
  rw [ProbOracleComp.runWith_eq_run_interpret]
  erw [hh, h]
  exact (PMF.map_comp _ _ _).trans (PMF.map_id _)

private theorem runLaw_liftProver {α : Type} (p : ProbOracleComp OracleSpec.empty α) :
    runLaw (liftProver (oV := OracleSpec.empty) p) = plainLaw p := by
  rw [runLaw, liftProver, OracleComp.interpret_interpret, plainLaw]
  congr 1
  funext q
  rcases q with _ | e
  · simp [OracleComp.sumHandler]
  · exact e.elim


/-- A returned value has a point law. -/
@[simp] theorem plainLaw_pure {α : Type} (a : α) :
    plainLaw (pure a : ProbOracleComp OracleSpec.empty α) = PMF.pure a := rfl

/-- Sequencing is `PMF.bind`. -/
@[simp] theorem plainLaw_bind {α β : Type} (p : ProbOracleComp OracleSpec.empty α)
    (f : α → ProbOracleComp OracleSpec.empty β) :
    plainLaw (p >>= f) = (plainLaw p).bind fun a => plainLaw (f a) :=
  OracleComp.interpret_bind _ _ _

/-- Postprocessing is `PMF.map`. -/
@[simp] theorem plainLaw_map {α β : Type} (f : α → β) (p : ProbOracleComp OracleSpec.empty α) :
    plainLaw (f <$> p) = (plainLaw p).map f :=
  OracleComp.interpret_map _ _ _

/-- Embedded sampling has the law of the sampled program. -/
@[simp] theorem plainLaw_sample {α : Type} (p : ProbComp α) :
    plainLaw (ProbOracleComp.sample (spec := OracleSpec.empty) p) = ProbComp.eval p :=
  (ProbOracleComp.interpret_sample _ _ _).trans
    (OracleComp.evalWith_eq_interpret _ _).symm

private theorem runLaw_pure {α : Type} (a : α) :
    runLaw (pure a : ProbOracleComp (OracleSpec.empty ⊕ₒ OracleSpec.empty) α) = PMF.pure a := rfl

private theorem runLaw_bind {α β : Type}
    (p : ProbOracleComp (OracleSpec.empty ⊕ₒ OracleSpec.empty) α)
    (f : α → ProbOracleComp (OracleSpec.empty ⊕ₒ OracleSpec.empty) β) :
    runLaw (p >>= f) = (runLaw p).bind fun a => runLaw (f a) :=
  OracleComp.interpret_bind _ _ _

private theorem runLaw_output {s : Spec} {StmtIn StmtOut : Type}
    (V : Verifier OracleSpec.empty s StmtIn StmtOut)
    (x : StmtIn) (τ : Transcript s) :
    runLaw (V.output (oP := OracleSpec.empty) x τ) = PMF.pure (V.outputOn x τ) := by
  rw [runLaw, Verifier.output, OracleComp.interpret_interpret]
  let answer := OracleComp.sumHandler (m := Id) (spec₁ := OracleSpec.empty) (fun e => e.elim)
    (Transcript.answer s τ)
  refine Eq.trans ?_ (OracleComp.interpret_pure_eq_evalPure (m := PMF) answer
    (V.decide x (Transcript.challenges s τ)))
  congr 1
  funext q
  rcases q with e | _
  · exact e.elim
  · rfl

private theorem toOuterMeasure_bind_pure {α β : Type} (p : PMF α) (g : α → β) (t : Set β) :
    (p.bind fun a => PMF.pure (g a)).toOuterMeasure t = p.toOuterMeasure (g ⁻¹' t) := by
  rw [← PMF.toOuterMeasure_map_apply]
  rfl

/-- **The law of an execution in the plain model**: run the prover's strategy against the
challenge samplers, then apply the verifier's decision to the transcript. -/
theorem World.plain_eval_execute {s : Spec} {StmtIn StmtOut α : Type}
    (V : Verifier OracleSpec.empty s StmtIn StmtOut) (x : StmtIn)
    (P : ProbOracleComp OracleSpec.empty (ProverStrategy (ProbOracleComp OracleSpec.empty) s α)) :
    World.plain.eval (V.execute (oP := OracleSpec.empty) x P) =
      (plainLaw (P >>= runStrategy s V.samplers)).map fun r => ⟨r.1, V.outputOn x r.1, r.2⟩ := by
  rw [plain_eval]
  simp only [Verifier.execute, runLaw_bind, runLaw_liftProver, runLaw_output, runLaw_pure,
    PMF.pure_bind, plainLaw_bind, PMF.map_bind]
  rfl

/-- From a doomed prefix, the rest of a run wins with probability at most the remaining errors. -/
theorem rbrFrom_le : ∀ (s : Spec) (smp : PerChallenge ProbComp s)
    (ε : PerChallenge (fun _ => ℝ≥0∞) s) (S : Prefix s → Prop) (wins : Transcript s → Prop),
    RbrFrom s smp ε S wins → ¬ S (Prefix.empty s) →
    ∀ {α : Type} (st : ProverStrategy (ProbOracleComp OracleSpec.empty) s α),
      (plainLaw (runStrategy s smp st)).toOuterMeasure {r | wins r.1} ≤ PerChallenge.sum s ε
  | [], _, _, _, _, h, hS, _, _ => by simp [runStrategy, h hS]
  | .prover _ _ :: s, smp, ε, S, wins, h, hS, _, st => by
    simp only [runStrategy, plainLaw_bind]
    refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun ⟨msg, st'⟩ => ?_
    simp only [plainLaw_pure, toOuterMeasure_bind_pure]
    exact rbrFrom_le s smp ε _ _ (h.2 msg) (h.1 hS msg) st'
  | .verifier C :: s, smp, ε, S, wins, h, hS, _, st => by
    simp only [runStrategy, plainLaw_bind, plainLaw_sample]
    refine (Probability.PMF.toOuterMeasure_bind_le_add _ _
      {c | S (some (c, Prefix.empty s))} _ (PerChallenge.sum s ε.2) fun c _ hc => ?_).trans
      (add_le_add (h.1 hS) le_rfl)
    refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun st' => ?_
    simp only [plainLaw_pure, toOuterMeasure_bind_pure]
    exact rbrFrom_le s smp.2 ε.2 _ _ (h.2 c) hc st'

/-- **Round-by-round soundness implies soundness**, with the sum of the per-round errors. -/
theorem Verifier.RbrSound.sound {s : Spec} {StmtIn StmtOut : Type}
    {V : Verifier OracleSpec.empty s StmtIn StmtOut} {langIn : Set StmtIn}
    {langOut : Set StmtOut} {ε : PerChallenge (fun _ => ℝ≥0∞) s}
    (h : V.RbrSound langIn langOut ε) :
    V.Sound (oP := OracleSpec.empty) World.plain langIn langOut (PerChallenge.sum s ε) := by
  obtain ⟨S, hinit, hround⟩ := h
  intro x hx α P
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind]
  exact Probability.PMF.toOuterMeasure_bind_le _ _ _ fun st =>
    rbrFrom_le s V.samplers ε (S x) _ (hround x) (hinit x hx) st

/-! ### Plain-model honest transcripts and perfect HVZK -/

/-- The distribution of transcripts in an honest plain-model run of `R` on `(x, w)`. -/
noncomputable abbrev Reduction.honestTranscript {s : Spec} {StmtIn WitIn StmtOut WitOut : Type}
    (R : Reduction OracleSpec.empty OracleSpec.empty s StmtIn WitIn StmtOut WitOut)
    (x : StmtIn) (w : WitIn) : PMF (Transcript s) :=
  (World.plain.eval (R.run x w)).map Execution.transcript

/-- In the plain model, `R.honestTranscript x w` is the first marginal of running `R.prover x w`
against `R.verifier.samplers`. -/
theorem Reduction.honestTranscript_eq_plainLaw {s : Spec} {StmtIn WitIn StmtOut WitOut : Type}
    (R : Reduction OracleSpec.empty OracleSpec.empty s StmtIn WitIn StmtOut WitOut)
    (x : StmtIn) (w : WitIn) :
    R.honestTranscript x w =
      (plainLaw (R.prover x w >>= runStrategy s R.verifier.samplers)).map Prod.fst := by
  rw [Reduction.honestTranscript, Reduction.run, World.plain_eval_execute, PMF.map_comp]
  rfl

/-- Perfect honest-verifier zero knowledge in the plain model: on every valid `(x, w)` in `relIn`,
the simulator's transcript law equals the honest transcript law. -/
def Reduction.PerfectHVZK {s : Spec} {StmtIn WitIn StmtOut WitOut : Type}
    (R : Reduction OracleSpec.empty OracleSpec.empty s StmtIn WitIn StmtOut WitOut)
    (relIn : StmtIn → WitIn → Prop) (Sim : StmtIn → ProbComp (Transcript s)) : Prop :=
  ∀ x w, relIn x w → R.honestTranscript x w = ProbComp.eval (Sim x)

/-- Perfect HVZK implies `0`-error statistical HVZK. -/
theorem Reduction.PerfectHVZK.hvzk {s : Spec} {StmtIn WitIn StmtOut WitOut : Type}
    {R : Reduction OracleSpec.empty OracleSpec.empty s StmtIn WitIn StmtOut WitOut}
    {relIn : StmtIn → WitIn → Prop} {Sim : StmtIn → ProbComp (Transcript s)}
    (h : R.PerfectHVZK relIn Sim) : R.HVZK relIn Sim 0 := by
  intro x w hxw
  rw [← Reduction.honestTranscript, h x w hxw]
  exact Probability.CloseTo.refl _

/-- Enlarging the statistical error preserves `Reduction.HVZK`. -/
theorem Reduction.HVZK.mono {s : Spec} {StmtIn WitIn StmtOut WitOut : Type}
    {R : Reduction OracleSpec.empty OracleSpec.empty s StmtIn WitIn StmtOut WitOut}
    {relIn : StmtIn → WitIn → Prop} {Sim : StmtIn → ProbComp (Transcript s)} {ε δ : ℝ≥0∞}
    (h : R.HVZK relIn Sim ε) (hle : ε ≤ δ) : R.HVZK relIn Sim δ :=
  fun x w hxw => (h x w hxw).mono hle

end Cslib.Interactive
