/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Efficient
public import CslibFrontier.Computability.Interactive.Sequential
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.EventBind

/-!
# Auxiliary-input zero knowledge and product composition for interactive reductions

This module extends the public-coin interactive reduction core (`Cslib.Interactive`) in two
directions from the zero-knowledge roadmap:

1. **Auxiliary-input zero knowledge** ([Goldreich2001], §4.3.3, Definition 4.3.10;
   [AroraBarak09], Chapter 9):
   * `Reduction.PerfectHVZK`, `Reduction.AuxHVZK`, `Reduction.PerfectAuxHVZK`: exact and
     statistical (`CloseTo`) honest-verifier zero knowledge in the plain model when the simulator
     (and error bound) may depend on an auxiliary input `z : Aux`. Every `HVZK` / `PerfectHVZK`
     reduction is automatically `AuxHVZK` / `PerfectAuxHVZK` by ignoring `z`
     (`Reduction.HVZK.auxHVZK`, `Reduction.PerfectHVZK.perfectAuxHVZK`), and conversely
     instantiating at any `z₀ : Aux` recovers `HVZK` / `PerfectHVZK`.
   * `VerifierStrategy`, `runAgainst`, `Reduction.viewOf`, `Reduction.UnboundedAuxZK`: statistical
     malicious-verifier auxiliary-input zero knowledge in the plain model, with unbounded
     verifiers and an unbounded simulator, where a strategy tree of the verifier's role adaptively
     chooses challenges and outputs an arbitrary view. It is not the computational definition of
     [Goldreich2001], whose verifiers and simulators are efficient. Embedding the honest
     verifier's challenge samplers (`honestVerifierStrategy`) proves that `Reduction.UnboundedAuxZK`
     implies `Reduction.AuxHVZK` (`Reduction.UnboundedAuxZK.auxHVZK`).
   * `AuxSimulatorRealizedBy`, `Reduction.EfficientAuxHVZK`: uniform strict-PPT realization of an
     auxiliary-input simulator family over encoded statements and auxiliary inputs up to
     statistical error `δ`, with `Reduction.EfficientHVZK.efficientAuxHVZK` lifting any
     `EfficientHVZK` certificate.
   * `HVZKAdversary`, `HVZKAdversary.IsPPT`, `Reduction.chvzkRealGame`, `Reduction.chvzkSimGame`,
     `Reduction.cauxhvzkSimGame`, `Reduction.ComputationalHVZK`, `Reduction.ComputationalAuxHVZK`:
     computational honest-verifier zero knowledge over a parameter distribution `setup : ℕ → PMF I`
     against pre-setup polynomially bounded non-uniform advice `advice : ℕ → List Bool`
     (`(advice n).length ≤ b n`) composed with uniform strict-PPT two-stage adversaries whose
     chooser reads `(1^n, i, advice n)` and selects `(x, w)` (or abstains) with saved state
     `state : σ`, fixing the auxiliary-input domain to `List Bool` (under `encBits`) matching
     [Goldreich2001], Definition 4.3.10; `ComputationalAuxHVZK` passes `advice n` directly to the
     simulator `program`, whereas `ComputationalHVZK` withholds `advice n` from `program`. The
     statistical-to-computational bridges require non-negligible setup mass on valid `(x, w)` pairs
     whose statement and witness encodings fit below a polynomial cap
     (`SimulatorRealizedBy.computationalHVZK`, `AuxSimulatorRealizedBy.computationalAuxHVZK`,
     `Reduction.EfficientHVZK.exists_computationalHVZK`,
     `Reduction.EfficientAuxHVZK.exists_computationalAuxHVZK`,
     `Reduction.EfficientHVZK.exists_computationalHVZK_zero`) and the lifting theorem
     `Reduction.ComputationalHVZK.computationalAuxHVZK`.
2. **Product (AND) composition of interactive reductions** (`Verifier.seqProd`,
   `Reduction.seqProd`) over `s₁ ++ s₂` for product relations `relProd` (alongside the disjunctive
   relation `relDisj`):
   * Completeness errors add (`Reduction.Complete.seqProd`), preserving perfect completeness.
   * Soundness error against `language (relProd relIn₁ relIn₂)` is `max ε₁ ε₂`
     (`Verifier.Sound.seqProd`), since a false product statement is false in at least one
     coordinate.
   * Straight-line knowledge soundness composes with the product extractor
     `Verifier.extractSeqProd` and error `κ₁ + κ₂` (`Verifier.KnowledgeSound.seqProd`).
   * `HVZK`, `PerfectHVZK`, `AuxHVZK`, and `PerfectAuxHVZK` compose via independent transcript
     simulation (`simSeqProd`, `auxSimSeqProd`) with additive statistical errors
     (`Reduction.HVZK.seqProd`, `Reduction.PerfectHVZK.seqProd`, `Reduction.AuxHVZK.seqProd`,
     `Reduction.PerfectAuxHVZK.seqProd`).

## Main definitions

* `Cslib.Interactive.Reduction.AuxHVZK`, `Cslib.Interactive.Reduction.PerfectAuxHVZK`.
* `Cslib.Interactive.VerifierStrategy`, `Cslib.Interactive.runAgainst`,
  `Cslib.Interactive.Reduction.viewOf`, `Cslib.Interactive.Reduction.UnboundedAuxZK`,
  `Cslib.Interactive.honestVerifierStrategy`.
* `Cslib.Interactive.Encoding.HasAdmissibleInputs`, `Cslib.Interactive.Encoding.encStatementAux`,
  `Cslib.Interactive.Encoding.encChooserInput`, `Cslib.Interactive.encChooserOutput`,
  `Cslib.Interactive.Encoding.encGuessInput`, `Cslib.Interactive.HVZKAdversary`,
  `Cslib.Interactive.HVZKAdversary.IsPPT`, `Cslib.Interactive.Reduction.chvzkRealGame`,
  `Cslib.Interactive.Reduction.chvzkSimGame`, `Cslib.Interactive.Reduction.cauxhvzkSimGame`,
  `Cslib.Interactive.AuxSimulatorRealizedBy`,
  `Cslib.Interactive.Reduction.EfficientAuxHVZK`, `Cslib.Interactive.Reduction.ComputationalHVZK`,
  `Cslib.Interactive.Reduction.ComputationalAuxHVZK`.
* `Cslib.Interactive.relProd`, `Cslib.Interactive.relDisj`,
  `Cslib.Interactive.Verifier.liftFirst`, `Cslib.Interactive.Verifier.liftSecond`,
  `Cslib.Interactive.Verifier.seqProd`, `Cslib.Interactive.Reduction.liftFirst`,
  `Cslib.Interactive.Reduction.liftSecond`, `Cslib.Interactive.Reduction.seqProd`,
  `Cslib.Interactive.Verifier.extractSeqProd`, `Cslib.Interactive.simSeqProd`,
  `Cslib.Interactive.auxSimSeqProd`.

## Main results

* `Cslib.Interactive.Reduction.HVZK.auxHVZK`,
  `Cslib.Interactive.Reduction.PerfectHVZK.perfectAuxHVZK`,
  `Cslib.Interactive.Reduction.UnboundedAuxZK.auxHVZK`,
  `Cslib.Interactive.Reduction.EfficientHVZK.efficientAuxHVZK`,
  `Cslib.Interactive.Reduction.ComputationalHVZK.computationalAuxHVZK`,
  `Cslib.Interactive.SimulatorRealizedBy.computationalHVZK`,
  `Cslib.Interactive.AuxSimulatorRealizedBy.computationalAuxHVZK`,
  `Cslib.Interactive.Reduction.EfficientHVZK.exists_computationalHVZK`,
  `Cslib.Interactive.Reduction.EfficientAuxHVZK.exists_computationalAuxHVZK`,
  `Cslib.Interactive.Reduction.EfficientHVZK.exists_computationalHVZK_zero`.
* `Cslib.Interactive.Reduction.Complete.seqProd`,
  `Cslib.Interactive.Verifier.Sound.seqProd`,
  `Cslib.Interactive.Verifier.KnowledgeSound.seqProd`,
  `Cslib.Interactive.Reduction.HVZK.seqProd`,
  `Cslib.Interactive.Reduction.PerfectHVZK.seqProd`,
  `Cslib.Interactive.Reduction.AuxHVZK.seqProd`,
  `Cslib.Interactive.Reduction.PerfectAuxHVZK.seqProd`.

## References

* [O. Goldreich, *Foundations of Cryptography: Volume 1, Basic Tools*][Goldreich2001],
  Section 4.3.3 (Auxiliary-Input Zero-Knowledge, Definition 4.3.10).
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 9.
* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
-/

@[expose] public section

namespace Cslib.Interactive

open scoped ENNReal NNReal
open Spec Probability Turing.MultiTapeTM Crypto

variable {s : Spec} {StmtIn WitIn StmtOut WitOut Aux View : Type}

/-! ### Part 1: Auxiliary-input zero knowledge -/

/-- **Auxiliary-input honest-verifier zero knowledge** ([Goldreich2001], §4.3.3, Definition 4.3.10
for an honest verifier) with statistical error `ε x z`, in the plain model: on every `(x, w)` in
`relIn` and every auxiliary input `z : Aux`, the simulator `Sim x z` produces transcripts within
statistical distance `ε x z` of the honest transcript distribution. -/
def Reduction.AuxHVZK
    (R : Reduction OracleSpec.empty OracleSpec.empty s StmtIn WitIn StmtOut WitOut)
    (relIn : StmtIn → WitIn → Prop)
    (Sim : StmtIn → Aux → ProbComp (Transcript s)) (ε : StmtIn → Aux → ℝ≥0∞) : Prop :=
  ∀ x w z, relIn x w → CloseTo (R.honestTranscript x w) (ProbComp.eval (Sim x z)) (ε x z)

/-- **Perfect auxiliary-input honest-verifier zero knowledge** in the plain model: on every
`(x, w)` in `relIn` and every auxiliary input `z : Aux`, the simulator `Sim x z` reproduces the
honest transcript distribution exactly. -/
def Reduction.PerfectAuxHVZK
    (R : Reduction OracleSpec.empty OracleSpec.empty s StmtIn WitIn StmtOut WitOut)
    (relIn : StmtIn → WitIn → Prop)
    (Sim : StmtIn → Aux → ProbComp (Transcript s)) : Prop :=
  ∀ x w z, relIn x w → R.honestTranscript x w = ProbComp.eval (Sim x z)

/-- Perfect auxiliary-input HVZK implies `0`-error statistical `AuxHVZK`. -/
theorem Reduction.PerfectAuxHVZK.auxHVZK
    {R : Reduction OracleSpec.empty OracleSpec.empty s StmtIn WitIn StmtOut WitOut}
    {relIn : StmtIn → WitIn → Prop} {Sim : StmtIn → Aux → ProbComp (Transcript s)}
    (h : R.PerfectAuxHVZK relIn Sim) : R.AuxHVZK relIn Sim (fun _ _ => 0) := by
  intro x w z hxw
  rw [h x w z hxw]
  exact CloseTo.refl _

/-- Enlarging the error bound pointwise preserves `Reduction.AuxHVZK`. -/
theorem Reduction.AuxHVZK.mono
    {R : Reduction OracleSpec.empty OracleSpec.empty s StmtIn WitIn StmtOut WitOut}
    {relIn : StmtIn → WitIn → Prop} {Sim : StmtIn → Aux → ProbComp (Transcript s)}
    {ε δ : StmtIn → Aux → ℝ≥0∞} (h : R.AuxHVZK relIn Sim ε) (hle : ∀ x z, ε x z ≤ δ x z) :
    R.AuxHVZK relIn Sim δ :=
  fun x w z hxw => (h x w z hxw).mono (hle x z)

/-- **Every `HVZK` reduction is automatically `AuxHVZK`**: an honest-verifier simulator only needs
the statement `x` and can ignore the auxiliary input `z`. -/
theorem Reduction.HVZK.auxHVZK
    {R : Reduction OracleSpec.empty OracleSpec.empty s StmtIn WitIn StmtOut WitOut}
    {relIn : StmtIn → WitIn → Prop} {Sim : StmtIn → ProbComp (Transcript s)} {ε : ℝ≥0∞}
    (h : R.HVZK relIn Sim ε) :
    R.AuxHVZK relIn (fun x (_ : Aux) => Sim x) (fun _ _ => ε) :=
  fun x w _ hxw => h x w hxw

/-- **Every `PerfectHVZK` reduction is automatically `PerfectAuxHVZK`** by ignoring the auxiliary
input `z`. -/
theorem Reduction.PerfectHVZK.perfectAuxHVZK
    {R : Reduction OracleSpec.empty OracleSpec.empty s StmtIn WitIn StmtOut WitOut}
    {relIn : StmtIn → WitIn → Prop} {Sim : StmtIn → ProbComp (Transcript s)}
    (h : R.PerfectHVZK relIn Sim) :
    R.PerfectAuxHVZK relIn (fun x (_ : Aux) => Sim x) :=
  fun x w _ hxw => h x w hxw

/-- Instantiating an `AuxHVZK` simulator at a fixed auxiliary input `z₀` yields `HVZK` when the
error bound at `z₀` is at most `ε`. -/
theorem Reduction.AuxHVZK.hvzk
    {R : Reduction OracleSpec.empty OracleSpec.empty s StmtIn WitIn StmtOut WitOut}
    {relIn : StmtIn → WitIn → Prop} {Sim : StmtIn → Aux → ProbComp (Transcript s)}
    {ε : StmtIn → Aux → ℝ≥0∞} {ε₀ : ℝ≥0∞}
    (h : R.AuxHVZK relIn Sim ε) (z₀ : Aux) (hle : ∀ x, ε x z₀ ≤ ε₀) :
    R.HVZK relIn (fun x => Sim x z₀) ε₀ :=
  fun x w hxw => (h x w z₀ hxw).mono (hle x)

/-- Instantiating a `PerfectAuxHVZK` simulator at any `z₀ : Aux` yields `PerfectHVZK`. -/
theorem Reduction.PerfectAuxHVZK.perfectHVZK
    {R : Reduction OracleSpec.empty OracleSpec.empty s StmtIn WitIn StmtOut WitOut}
    {relIn : StmtIn → WitIn → Prop} {Sim : StmtIn → Aux → ProbComp (Transcript s)}
    (h : R.PerfectAuxHVZK relIn Sim) (z₀ : Aux) :
    R.PerfectHVZK relIn (fun x => Sim x z₀) :=
  fun x w hxw => h x w z₀ hxw

/-- Under `AuxHVZK`, any randomized Boolean distinguisher `D : StmtIn → Aux → Transcript s → Game`
(receiving the statement, the auxiliary input, and the transcript) has distinguishing advantage at
most `ε x z` on every valid `(x, w)`. -/
theorem Reduction.AuxHVZK.coe_advantage_le
    {R : Reduction OracleSpec.empty OracleSpec.empty s StmtIn WitIn StmtOut WitOut}
    {relIn : StmtIn → WitIn → Prop} {Sim : StmtIn → Aux → ProbComp (Transcript s)}
    {ε : StmtIn → Aux → ℝ≥0∞} (h : R.AuxHVZK relIn Sim ε)
    (D : StmtIn → Aux → Transcript s → Game) {x : StmtIn} {w : WitIn} (z : Aux)
    (hxw : relIn x w) :
    (Game.advantage ((R.honestTranscript x w).bind (D x z))
      ((ProbComp.eval (Sim x z)).bind (D x z)) : ℝ≥0∞) ≤ ε x z :=
  Game.coe_advantage_bind_le_of_closeTo (h x w z hxw) (D x z)

/-! ### Malicious-verifier auxiliary-input zero knowledge in the plain model -/

/-- A strategy of the verifier's role over the rounds `s`, in the monad `m`, ending with an output
of type `α` (its view). It receives each prover message and chooses each challenge. -/
@[reducible] def VerifierStrategy (m : Type → Type) : Spec → Type → Type
  | [], α => m α
  | .prover M _ :: s, α => M → m (VerifierStrategy m s α)
  | .verifier C :: s, α => m (C × VerifierStrategy m s α)

/-- Run a prover strategy against a verifier strategy, returning the transcript and both outputs. -/
def runAgainst {m : Type → Type} [Monad m] {α β : Type} :
    (s : Spec) → ProverStrategy m s α → VerifierStrategy m s β → m (Transcript s × α × β)
  | [], a, v => do
    let v : m β := v
    let b ← v
    return ((), a, b)
  | .prover M _ :: s, p, v => do
    let p : m (M × ProverStrategy m s α) := p
    let v : M → m (VerifierStrategy m s β) := v
    let (msg, p') ← p
    let v' ← v msg
    let r ← runAgainst s p' v'
    return ((msg, r.1), r.2)
  | .verifier C :: s, p, v => do
    let p : C → m (ProverStrategy m s α) := p
    let v : m (C × VerifierStrategy m s β) := v
    let (c, v') ← v
    let p' ← p c
    let r ← runAgainst s p' v'
    return ((c, r.1), r.2)

/-- The law of a malicious verifier's view after interacting with the honest prover of `R` on
`(x, w)` and auxiliary input `z : Aux`. -/
noncomputable def Reduction.viewOf
    (R : Reduction OracleSpec.empty OracleSpec.empty s StmtIn WitIn StmtOut WitOut)
    (Vstar : StmtIn → Aux →
      ProbOracleComp OracleSpec.empty (VerifierStrategy (ProbOracleComp OracleSpec.empty) s View))
    (x : StmtIn) (w : WitIn) (z : Aux) : PMF View :=
  plainLaw do
    let p ← R.prover x w
    let v ← Vstar x z
    let (_, _, view) ← runAgainst s p v
    return view

/-- **Statistical malicious-verifier auxiliary-input zero knowledge, with an unbounded simulator
and verifier**, in the plain model: for every malicious verifier `Vstar`, every valid `(x, w)` in
`relIn`, and every auxiliary input `z : Aux`, the simulator `Sim Vstar x z` reproduces `Vstar`'s
view within statistical distance `ε x z`. Neither `Vstar` nor `Sim` is required to be efficient,
and closeness is statistical, so this is not the computational auxiliary-input definition of
[Goldreich2001], §4.3.3, Definition 4.3.10, whose verifiers and simulators are efficient. An
efficient variant is not formalized. -/
def Reduction.UnboundedAuxZK
    (R : Reduction OracleSpec.empty OracleSpec.empty s StmtIn WitIn StmtOut WitOut)
    (relIn : StmtIn → WitIn → Prop)
    (Sim : (StmtIn → Aux →
        ProbOracleComp OracleSpec.empty
          (VerifierStrategy (ProbOracleComp OracleSpec.empty) s View)) →
      StmtIn → Aux → ProbComp View)
    (ε : StmtIn → Aux → ℝ≥0∞) : Prop :=
  ∀ Vstar x w z, relIn x w →
    CloseTo (R.viewOf Vstar x w z) (ProbComp.eval (Sim Vstar x z)) (ε x z)

/-- Map a function over the output view of a `VerifierStrategy`. -/
def VerifierStrategy.map {m : Type → Type} [Functor m] {α β : Type} :
    (s : Spec) → (α → β) → VerifierStrategy m s α → VerifierStrategy m s β
  | [], f, v => (f <$> (v : m α) : m β)
  | .prover M _ :: s, f, v => fun msg : M =>
    (VerifierStrategy.map s f <$> (v : M → m (VerifierStrategy m s α)) msg :
      m (VerifierStrategy m s β))
  | .verifier C :: s, f, v =>
    ((fun p => (p.1, VerifierStrategy.map s f p.2)) <$> (v : m (C × VerifierStrategy m s α)) :
      m (C × VerifierStrategy m s β))

/-- Running against a mapped `VerifierStrategy` maps the verifier's output in `plainLaw`. -/
theorem plainLaw_runAgainst_map : ∀ (s : Spec) {α β γ : Type} (f : β → γ)
    (p : ProverStrategy (ProbOracleComp OracleSpec.empty) s α)
    (v : VerifierStrategy (ProbOracleComp OracleSpec.empty) s β),
    plainLaw (runAgainst s p (VerifierStrategy.map s f v)) =
      (plainLaw (runAgainst s p v)).map fun (τ, a, b) => (τ, a, f b)
  | [], _, _, _, f, a, v => by
    simp [VerifierStrategy.map, runAgainst, PMF.map_comp, Function.comp_def]
  | .prover M _ :: s, _, _, _, f, p, v => by
    simp only [VerifierStrategy.map, runAgainst, plainLaw_bind, plainLaw_map, plainLaw_pure,
      PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]
    congr 1
    funext x
    congr 1
    funext v'
    rw [plainLaw_runAgainst_map s f x.2 v']
    simp [PMF.bind_map, Function.comp_def]
  | .verifier C :: s, _, _, _, f, p, v => by
    simp only [VerifierStrategy.map, runAgainst, plainLaw_bind, plainLaw_map, plainLaw_pure,
      PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]
    congr 1
    funext x
    congr 1
    funext p'
    rw [plainLaw_runAgainst_map s f p' x.2]
    simp [PMF.bind_map, Function.comp_def]

/-- The honest public-coin verifier's challenge samplers embedded as a `VerifierStrategy` whose
output view is the complete transcript `Transcript s`. -/
def honestVerifierStrategy :
    (s : Spec) → PerChallenge ProbComp s →
      VerifierStrategy (ProbOracleComp OracleSpec.empty) s (Transcript s)
  | [], _ => (pure () : ProbOracleComp OracleSpec.empty Unit)
  | .prover M _ :: s, smp => fun msg : M =>
    (pure (VerifierStrategy.map s (msg, ·) (honestVerifierStrategy s smp)) :
      ProbOracleComp OracleSpec.empty
        (VerifierStrategy (ProbOracleComp OracleSpec.empty) s (M × Transcript s)))
  | .verifier C :: s, smp =>
    ((fun c => (c, VerifierStrategy.map s (c, ·) (honestVerifierStrategy s smp.2))) <$>
      ProbOracleComp.sample smp.1 :
        ProbOracleComp OracleSpec.empty
          (C × VerifierStrategy (ProbOracleComp OracleSpec.empty) s (C × Transcript s)))

/-- Running a prover strategy against `honestVerifierStrategy` has the same law as `runStrategy`,
recording the transcript as the verifier's output view as well. -/
theorem plainLaw_runAgainst_honestVerifierStrategy :
    ∀ (s : Spec) (smp : PerChallenge ProbComp s) {α : Type}
      (p : ProverStrategy (ProbOracleComp OracleSpec.empty) s α),
      plainLaw (runAgainst s p (honestVerifierStrategy s smp)) =
        (plainLaw (runStrategy s smp p)).map fun r => (r.1, r.2, r.1)
  | [], _, _, a => by
    simp [honestVerifierStrategy, runAgainst, runStrategy]
  | .prover M _ :: s, smp, _, p => by
    simp only [honestVerifierStrategy, runAgainst, runStrategy, plainLaw_bind, plainLaw_pure,
      PMF.pure_bind, PMF.map_bind]
    congr 1
    funext x
    rw [plainLaw_runAgainst_map, plainLaw_runAgainst_honestVerifierStrategy s smp x.2]
    simp [PMF.bind_map, Function.comp_def]
  | .verifier C :: s, smp, _, p => by
    simp only [honestVerifierStrategy, runAgainst, runStrategy, plainLaw_bind, plainLaw_map,
      plainLaw_pure, plainLaw_sample, PMF.bind_map, PMF.map_bind, Function.comp_def]
    congr 1
    funext c
    congr 1
    funext p'
    rw [plainLaw_runAgainst_map, plainLaw_runAgainst_honestVerifierStrategy s smp.2 p']
    simp [PMF.bind_map, Function.comp_def]

/-- The view of `honestVerifierStrategy` on `(x, w)` is `R.honestTranscript x w`. -/
theorem Reduction.viewOf_honestVerifierStrategy
    (R : Reduction OracleSpec.empty OracleSpec.empty s StmtIn WitIn StmtOut WitOut)
    (x : StmtIn) (w : WitIn) (z : Aux) :
    R.viewOf (fun _ _ => pure (honestVerifierStrategy s R.verifier.samplers)) x w z =
      R.honestTranscript x w := by
  rw [Reduction.viewOf, Reduction.honestTranscript_eq_plainLaw]
  simp only [plainLaw_bind, plainLaw_pure, PMF.pure_bind, PMF.map_bind]
  congr 1
  funext p
  rw [plainLaw_runAgainst_honestVerifierStrategy, PMF.bind_map]
  rfl

/-- **Statistical malicious-verifier auxiliary-input zero knowledge (`Reduction.UnboundedAuxZK`)
implies honest-verifier auxiliary-input zero knowledge (`Reduction.AuxHVZK`).** -/
theorem Reduction.UnboundedAuxZK.auxHVZK
    {R : Reduction OracleSpec.empty OracleSpec.empty s StmtIn WitIn StmtOut WitOut}
    {relIn : StmtIn → WitIn → Prop}
    {Sim : (StmtIn → Aux →
        ProbOracleComp OracleSpec.empty
          (VerifierStrategy (ProbOracleComp OracleSpec.empty) s (Transcript s))) →
      StmtIn → Aux → ProbComp (Transcript s)}
    {ε : StmtIn → Aux → ℝ≥0∞}
    (h : R.UnboundedAuxZK relIn Sim ε) :
    R.AuxHVZK relIn
      (Sim (fun _ _ => pure (honestVerifierStrategy s R.verifier.samplers))) ε := by
  intro x w z hxw
  rw [← R.viewOf_honestVerifierStrategy x w z]
  exact h _ x w z hxw

/-! ### Efficient and computational auxiliary-input HVZK -/

section Indexed

variable {I : Type} {sI : I → Spec} {StmtI WitI StmtOutI WitOutI AuxI : I → Type}

/-- Family index, encoded statement and auxiliary input word `(i, x, z)`: the index under
`enc.index`, then `x` and `z` as bit words (`enc.index` and `x` framed, `z` unframed). An
auxiliary-input simulator reads this triple (`AuxSimulatorRealizedBy`,
`Reduction.EfficientAuxHVZK`, and `Reduction.ComputationalAuxHVZK`). -/
abbrev Encoding.encStatementAux (enc : Encoding I sI StmtI) :
    I × List Bool × List Bool ↪ List Bool :=
  encProd enc.index (encProd encBits encBits)

/-- The program `program` realizes the auxiliary-input simulator family `Sim` on encodings up to
statistical distance `δ`: on `(i, enc.statement i x, encAux i z)`, its output is within `δ i` of
the encoded transcript sampled by `Sim i x z`. -/
def AuxSimulatorRealizedBy (enc : Encoding I sI StmtI) (encAux : ∀ i, AuxI i ↪ List Bool)
    (Sim : ∀ i, StmtI i → AuxI i → ProbComp (Transcript (sI i)))
    (program : I × List Bool × List Bool → ProbComp (List Bool)) (δ : I → ℝ≥0∞) : Prop :=
  ∀ i x z, CloseTo ((ProbComp.eval (Sim i x z)).map (enc.transcript i))
    (ProbComp.eval (program (i, enc.statement i x, encAux i z))) (δ i)

/-- A program realizing an `AuxHVZK` simulator up to `δ` is `ε i + δ i`-close to the honest encoded
transcript for every valid `(x, w)` and auxiliary input `z`. -/
theorem AuxSimulatorRealizedBy.closeTo_run
    {R : ∀ i, Reduction OracleSpec.empty OracleSpec.empty (sI i) (StmtI i) (WitI i) (StmtOutI i)
      (WitOutI i)}
    {rel : ∀ i, StmtI i → WitI i → Prop} {enc : Encoding I sI StmtI}
    {encAux : ∀ i, AuxI i ↪ List Bool}
    {Sim : ∀ i, StmtI i → AuxI i → ProbComp (Transcript (sI i))}
    {program : I × List Bool × List Bool → ProbComp (List Bool)} {ε δ : I → ℝ≥0∞}
    (hzk : ∀ i, (R i).AuxHVZK (rel i) (Sim i) (fun _ _ => ε i))
    (h : AuxSimulatorRealizedBy enc encAux Sim program δ)
    {i : I} {x : StmtI i} {w : WitI i} (z : AuxI i) (hxw : rel i x w) :
    CloseTo (((R i).honestTranscript x w).map (enc.transcript i))
      (ProbComp.eval (program (i, enc.statement i x, encAux i z))) (ε i + δ i) :=
  ((hzk i x w z hxw).map (enc.transcript i)).trans (h i x z)

/-- A `SimulatorRealizedBy` witness lifts to `AuxSimulatorRealizedBy` by ignoring the encoded
auxiliary input. -/
theorem SimulatorRealizedBy.auxSimulatorRealizedBy
    {enc : Encoding I sI StmtI} (encAux : ∀ i, AuxI i ↪ List Bool)
    {Sim : ∀ i, StmtI i → ProbComp (Transcript (sI i))}
    {program : I × List Bool → ProbComp (List Bool)} {δ : I → ℝ≥0∞}
    (h : SimulatorRealizedBy enc Sim program δ) :
    AuxSimulatorRealizedBy enc encAux (fun i x _ => Sim i x)
      (fun (i, xw, _) => program (i, xw)) δ :=
  fun i x _ => h i x

/-- **Efficient auxiliary-input honest-verifier zero knowledge**, with simulation error `ε` and
realization error `δ`. At every index `i`, `Sim i` is an `ε i`-`AuxHVZK` simulator for `R i`, and
one uniform strict PPT program of `(i, enc.statement i x, encAux i z)` realizes the simulator
family on encoded transcripts up to `δ`. -/
structure Reduction.EfficientAuxHVZK
    (R : ∀ i, Reduction OracleSpec.empty OracleSpec.empty (sI i) (StmtI i) (WitI i) (StmtOutI i)
      (WitOutI i))
    (rel : ∀ i, StmtI i → WitI i → Prop) (enc : Encoding I sI StmtI)
    (encAux : ∀ i, AuxI i ↪ List Bool)
    (Sim : ∀ i, StmtI i → AuxI i → ProbComp (Transcript (sI i))) (ε δ : I → ℝ≥0∞) : Prop where
  /-- `Sim i` is an `ε i`-AuxHVZK simulator at every index. -/
  auxHVZK : ∀ i, (R i).AuxHVZK (rel i) (Sim i) (fun _ _ => ε i)
  /-- One uniform strict PPT program of the index, statement and auxiliary input realizes `Sim` up
  to `δ`. -/
  realized : ∃ program,
    IsPPTOn enc.encStatementAux encBits program ∧
      AuxSimulatorRealizedBy enc encAux Sim program δ

/-- **Every `EfficientHVZK` reduction is automatically `EfficientAuxHVZK`**: the simulator and its
strict PPT realizing program ignore the auxiliary input. -/
theorem Reduction.EfficientHVZK.efficientAuxHVZK
    {R : ∀ i, Reduction OracleSpec.empty OracleSpec.empty (sI i) (StmtI i) (WitI i) (StmtOutI i)
      (WitOutI i)}
    {rel : ∀ i, StmtI i → WitI i → Prop} {enc : Encoding I sI StmtI}
    (encAux : ∀ i, AuxI i ↪ List Bool)
    {Sim : ∀ i, StmtI i → ProbComp (Transcript (sI i))} {ε δ : I → ℝ≥0∞}
    (h : Reduction.EfficientHVZK R rel enc Sim ε δ) :
    Reduction.EfficientAuxHVZK R rel enc encAux (fun i x _ => Sim i x) ε δ where
  auxHVZK i := (h.hvzk i).auxHVZK
  realized := by
    obtain ⟨program, hppt, hreal⟩ := h.realized
    refine ⟨fun (i, xw, _) => program (i, xw), ?_, hreal.auxSimulatorRealizedBy encAux⟩
    exact hppt.preprocess (prepare := fun p : I × List Bool × List Bool => (p.1, p.2.1))
      (by fun_prop)

/-- The setup has non-negligible mass on indices admitting a valid statement-witness pair `(x, w)`
whose encoded statement `enc.statement i x` and encoded witness `encW i w` both fit within a common
polynomial cap `b n`. The event can omit negligible bad setup draws. Bounding both statement and
witness encodings prevents vacuity when a strict-PPT chooser cannot write any valid witness onto
its output tape. -/
def Encoding.HasAdmissibleInputs (enc : Encoding I sI StmtI)
    (rel : ∀ i, StmtI i → WitI i → Prop) (encW : ∀ i, WitI i ↪ List Bool)
    (setup : ℕ → PMF I) : Prop :=
  ∃ b : ℕ → ℕ, PolynomiallyBounded b ∧ ∃ event : ℕ → Set I,
    (∀ n i, i ∈ event n → ∃ x w, rel i x w ∧
      (enc.statement i x).length ≤ b n ∧ (encW i w).length ≤ b n) ∧
    ¬ Negligible (fun n => ((setup n).toOuterMeasure (event n)).toNNReal)

/-- A polynomial cap valid on the whole support gives admissibility with mass one. -/
theorem Encoding.HasAdmissibleInputs.of_support {enc : Encoding I sI StmtI}
    {rel : ∀ i, StmtI i → WitI i → Prop} {encW : ∀ i, WitI i ↪ List Bool}
    {setup : ℕ → PMF I} (b : ℕ → ℕ) (hb : PolynomiallyBounded b)
    (h : ∀ n i, i ∈ (setup n).support → ∃ x w, rel i x w ∧
      (enc.statement i x).length ≤ b n ∧ (encW i w).length ≤ b n) :
    enc.HasAdmissibleInputs rel encW setup := by
  refine ⟨b, hb, fun n => (setup n).support, h, ?_⟩
  have hone (n : ℕ) : (setup n).toOuterMeasure (setup n).support = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.Subset.refl _)
  simp only [hone, ENNReal.toNNReal_one]
  exact not_negligible_const one_ne_zero

/-- Chooser input `(1^n, i, advice)`: unary security parameter `n`, index `i` under `enc.index`,
and pre-setup advice word `advice` (`n` and `i` framed, `advice` unframed). -/
abbrev Encoding.encChooserInput (enc : Encoding I sI StmtI) :
    ℕ × I × List Bool ↪ List Bool :=
  encProd encUnary (encProd enc.index encBits)

/-- Chooser output `(opt, state)`: optional chosen `(x, w)` bit-word pair under
`encSilentOption (encProd encBits encBits)` (framed; `none` as `[]`, `some (xw, ww)` with `true`
tag, `xw` framed, `ww` unframed), followed by the saved private state `state` under `encσ`. -/
abbrev encChooserOutput {σ : Type} (encσ : σ ↪ List Bool) :
    Option (List Bool × List Bool) × σ ↪ List Bool :=
  encProd (encSilentOption (encProd encBits encBits)) encσ

/-- Distinguisher input `((1^n, state), (i, x), τ)`: unary security parameter `n` paired with
saved state `state` under `encσ`, then `(i, x)` under `encProd enc.index encBits` (all framed),
and the encoded transcript `τ` unframed. -/
abbrev Encoding.encGuessInput {σ : Type} (enc : Encoding I sI StmtI) (encσ : σ ↪ List Bool) :
    (ℕ × σ) × (I × List Bool) × List Bool ↪ List Bool :=
  encProd (encProd encUnary encσ) (encProd (encProd enc.index encBits) encBits)

/-- Two-stage adversary family for computational (auxiliary-input) HVZK over `setup`: at security
parameter `n`, drawn index `i : I`, and pre-setup advice word `adv : List Bool`, `choose n i adv`
either abstains (`none`) or selects a statement-witness pair `(x, w)` together with a saved
private state `state : σ`; `guess n state i xw τw` outputs a Boolean guess from the saved state,
index, encoded statement `xw`, and encoded transcript `τw`. -/
structure HVZKAdversary (I : Type) (StmtI WitI : I → Type) (σ : Type) where
  /-- First stage: given `(n, i, advice n)`, optionally choose `(x, w)` and save `state`. -/
  choose : ℕ → (i : I) → List Bool → ProbComp (Option (StmtI i × WitI i) × σ)
  /-- Second stage: distinguish honest from simulated encoded transcripts `τw`. -/
  guess : ℕ → σ → I → List Bool → List Bool → ProbComp Bool

/-- Uniform strict-PPT admissibility of a two-stage `HVZKAdversary`: one machine runs `choose` on
`(1^n, i, advice)` writing the encoded `(x, w)` option and saved state, and one machine runs
`guess` on `((1^n, state), (i, xw), τw)`, charging the full encoded saved state and inputs. -/
structure HVZKAdversary.IsPPT {σ : Type} (enc : Encoding I sI StmtI)
    (encW : ∀ i, WitI i ↪ List Bool) (encσ : σ ↪ List Bool)
    (A : HVZKAdversary I StmtI WitI σ) : Prop where
  /-- The choice stage is uniform strict PPT on `(1^n, i, advice)`. -/
  choose : IsPPTOn enc.encChooserInput (encChooserOutput encσ)
    fun ⟨n, i, adv⟩ =>
      (Prod.map (Option.map fun ⟨x, w⟩ => (enc.statement i x, encW i w)) id) <$>
        A.choose n i adv
  /-- The guessing stage is uniform strict PPT on `((1^n, state), (i, xw), τw)`. -/
  guess : IsPPTOn (enc.encGuessInput encσ) encBool
    fun ⟨⟨n, state⟩, ⟨i, xw⟩, τw⟩ => A.guess n state i xw τw

open Classical in
/-- Real transcript-distinguishing game for `R` over `setup` with pre-setup advice `advice` and
two-stage adversary `A` at security parameter `n`: draw `i ← setup n`, run
`(opt, state) ← A.choose n i (advice n)`, and on `some (x, w)` satisfying `rel i x w`, feed an
honest encoded transcript of `R i` on `(x, w)` to `A.guess`; abstain with `false` otherwise. -/
noncomputable def Reduction.chvzkRealGame {σ : Type}
    (R : ∀ i, Reduction OracleSpec.empty OracleSpec.empty (sI i) (StmtI i) (WitI i) (StmtOutI i)
      (WitOutI i))
    (rel : ∀ i, StmtI i → WitI i → Prop) (enc : Encoding I sI StmtI)
    (setup : ℕ → PMF I) (advice : ℕ → List Bool)
    (A : HVZKAdversary I StmtI WitI σ) (n : ℕ) : Game :=
  (setup n).bind fun i =>
    (ProbComp.eval (A.choose n i (advice n))).bind fun (opt, state) =>
      match opt with
      | some (x, w) =>
        if rel i x w then
          (((R i).honestTranscript x w).map (enc.transcript i)).bind
            fun τw => ProbComp.eval (A.guess n state i (enc.statement i x) τw)
        else PMF.pure false
      | none => PMF.pure false

open Classical in
/-- Simulated transcript-distinguishing game for `ComputationalHVZK`: the simulator `program`
receives `(i, enc.statement i x)` and does not see the pre-setup advice `advice n` or saved
`state`. -/
noncomputable def Reduction.chvzkSimGame {σ : Type}
    (rel : ∀ i, StmtI i → WitI i → Prop) (enc : Encoding I sI StmtI)
    (setup : ℕ → PMF I) (program : I × List Bool → ProbComp (List Bool))
    (advice : ℕ → List Bool) (A : HVZKAdversary I StmtI WitI σ) (n : ℕ) : Game :=
  (setup n).bind fun i =>
    (ProbComp.eval (A.choose n i (advice n))).bind fun (opt, state) =>
      match opt with
      | some (x, w) =>
        if rel i x w then
          (ProbComp.eval (program (i, enc.statement i x))).bind
            fun τw => ProbComp.eval (A.guess n state i (enc.statement i x) τw)
        else PMF.pure false
      | none => PMF.pure false

open Classical in
/-- Simulated transcript-distinguishing game for `ComputationalAuxHVZK`: the simulator `program`
receives `(i, enc.statement i x, advice n)` directly, while `state` remains private to `A`. -/
noncomputable def Reduction.cauxhvzkSimGame {σ : Type}
    (rel : ∀ i, StmtI i → WitI i → Prop) (enc : Encoding I sI StmtI)
    (setup : ℕ → PMF I) (program : I × List Bool × List Bool → ProbComp (List Bool))
    (advice : ℕ → List Bool) (A : HVZKAdversary I StmtI WitI σ) (n : ℕ) : Game :=
  (setup n).bind fun i =>
    (ProbComp.eval (A.choose n i (advice n))).bind fun (opt, state) =>
      match opt with
      | some (x, w) =>
        if rel i x w then
          (ProbComp.eval (program (i, enc.statement i x, advice n))).bind
            fun τw => ProbComp.eval (A.guess n state i (enc.statement i x) τw)
        else PMF.pure false
      | none => PMF.pure false

/-- **Computational honest-verifier zero knowledge** over an indexed family of reductions and a
parameter distribution `setup : ℕ → PMF I` (parameterized by `setup` and witness encoding `encW` as
in `SigmaProtocol.ComputationalSpecialHVZK`; deterministic index families use
`setup n = PMF.pure (idx n)`, and paired `(secParam, sysParam)` families such as `I = ℕ × F.Desc`
use `(groupSetup n).map (n, ·)`): one uniform strict PPT simulator `program` on
`(i, enc.statement i x)` produces encoded transcripts computationally indistinguishable from honest
encoded transcripts when `i ← setup n`, across all polynomially bounded pre-setup non-uniform
advice families `advice : ℕ → List Bool` (`(advice n).length ≤ b n`) and all uniform strict-PPT
two-stage adversaries `A : HVZKAdversary I StmtI WitI σ` whose chooser reads `(1^n, i, advice n)`.

Branches where `A.choose n i (advice n)` returns `none` or `¬ rel i x w` abstain by outputting
`PMF.pure false` in both games (analogous to `SigmaProtocol.chvzkExperiment`). Because `advice n`
is fixed before `i ← setup n` is drawn and `A.choose` is uniform strict PPT in `(1^n, i, advice n)`,
adversaries cannot extract a secret setup trapdoor of `i` for free. The `admissible` field excludes
asymptotically universal abstention by requiring non-negligible setup mass on valid `(x, w)` pairs
whose statement and witness encodings both fit below some polynomial cap.

Material deviations from [Goldreich2001], §4.3.3, Definition 4.3.10 (locator not verified against
the book text) and from `SigmaProtocol.ComputationalSpecialHVZK`:
* Honest-verifier only (compares honest transcripts against a single simulator rather than
  quantifying over malicious PPT verifiers);
* Indexed by security parameter `n : ℕ` and `setup : ℕ → PMF I` rather than single-protocol
  instance length `|x|` (cf. `Crypto.InstanceAuxiliaryInputZeroKnowledge`);
* Pre-setup non-uniform advice `advice : ℕ → List Bool` is polynomially bounded in `n` and fed to a
  uniform strict-PPT two-stage chooser `A.choose` reading `(1^n, i, advice n)` (generalizing
  `SigmaProtocol.ComputationalSpecialHVZK`'s advice-free two-stage chooser with pre-setup advice),
  and `A.guess` is charged for its full encoded input `((1^n, state), (i, x), τ)`. -/
structure Reduction.ComputationalHVZK
    (R : ∀ i, Reduction OracleSpec.empty OracleSpec.empty (sI i) (StmtI i) (WitI i) (StmtOutI i)
      (WitOutI i))
    (rel : ∀ i, StmtI i → WitI i → Prop) (enc : Encoding I sI StmtI)
    (encW : ∀ i, WitI i ↪ List Bool) (setup : ℕ → PMF I)
    (program : I × List Bool → ProbComp (List Bool)) : Prop where
  /-- Valid bounded statement-witness pairs have non-negligible setup mass. -/
  admissible : enc.HasAdmissibleInputs rel encW setup
  /-- The simulator program is uniform strict PPT in `(i, enc.statement i x)`. -/
  ppt : IsPPTOn (encProd enc.index encBits) encBits program
  /-- Honest and simulated encoded transcripts drawn over `i ← setup n` have negligible
  distinguishing advantage across all polynomially bounded pre-setup advice families and uniform
  strict-PPT two-stage adversaries. -/
  indistinguishable :
    ∀ {σ : Type} (encσ : σ ↪ List Bool) (b : ℕ → ℕ), PolynomiallyBounded b →
      ∀ (advice : ℕ → List Bool), (∀ n, (advice n).length ≤ b n) →
        ∀ A : HVZKAdversary I StmtI WitI σ, A.IsPPT enc encW encσ →
          Negligible (fun n => Game.advantage
            (Reduction.chvzkRealGame R rel enc setup advice A n)
            (Reduction.chvzkSimGame rel enc setup program advice A n))

/-- **Computational auxiliary-input honest-verifier zero knowledge** over an indexed family of
reductions and a parameter distribution `setup : ℕ → PMF I`: one uniform strict PPT simulator
`program` on `(i, enc.statement i x, advice n)` produces encoded transcripts that are
computationally indistinguishable from honest encoded transcripts when `i ← setup n`, across all
polynomially bounded pre-setup non-uniform advice families `advice : ℕ → List Bool`
(`(advice n).length ≤ b n`) and all uniform strict-PPT two-stage adversaries
`A : HVZKAdversary I StmtI WitI σ` whose chooser reads `(1^n, i, advice n)`.

Fixing the auxiliary-input domain to `List Bool` (under `encBits`) matches [Goldreich2001], §4.3.3,
Definition 4.3.10 and prevents a caller from choosing a degenerate `AuxI := fun _ => Unit` or a
secret-bearing subtype. Branches where `A.choose n i (advice n)` returns `none` or `¬ rel i x w`
abstain by outputting `PMF.pure false` in both games. Because `advice n` is fixed prior to
`i ← setup n` and `A.choose` is uniform strict PPT, randomized setups with secret trapdoors are
supported. The `admissible` field requires non-negligible setup mass admitting valid `(x, w)` pairs
whose statement and witness encodings both fit below some polynomial cap.

Material deviations from [Goldreich2001], §4.3.3, Definition 4.3.10 (locator not verified against
the book text) and from `SigmaProtocol.ComputationalSpecialHVZK`:
* Honest-verifier only rather than quantifying over malicious PPT verifiers;
* Indexed by security parameter `n : ℕ` and `setup : ℕ → PMF I` rather than single-protocol
  instance length `|x|` (cf. `Crypto.InstanceAuxiliaryInputZeroKnowledge`);
* Pre-setup non-uniform advice `advice : ℕ → List Bool` is polynomially bounded in `n` and fed to a
  uniform strict-PPT two-stage chooser `A.choose` reading `(1^n, i, advice n)`, and `A.guess` is
  charged for its full encoded input `((1^n, state), (i, x), τ)`;
* As in [Goldreich2001], Definition 4.3.10, the non-bypassable pre-setup advice
  `advice n : List Bool` is shared directly with both `program` and `A.choose` (unlike
  `ComputationalHVZK`, which withholds `advice n` from `program`), while `state : σ` remains
  private to `A`. -/
structure Reduction.ComputationalAuxHVZK
    (R : ∀ i, Reduction OracleSpec.empty OracleSpec.empty (sI i) (StmtI i) (WitI i) (StmtOutI i)
      (WitOutI i))
    (rel : ∀ i, StmtI i → WitI i → Prop) (enc : Encoding I sI StmtI)
    (encW : ∀ i, WitI i ↪ List Bool) (setup : ℕ → PMF I)
    (program : I × List Bool × List Bool → ProbComp (List Bool)) : Prop where
  /-- Valid bounded statement-witness pairs have non-negligible setup mass. -/
  admissible : enc.HasAdmissibleInputs rel encW setup
  /-- The simulator program is uniform strict PPT in `(i, enc.statement i x, advice n)`. -/
  ppt : IsPPTOn enc.encStatementAux encBits program
  /-- Honest and simulated encoded transcripts drawn over `i ← setup n` have negligible
  distinguishing advantage across all polynomially bounded pre-setup advice families and uniform
  strict-PPT two-stage adversaries. -/
  indistinguishable :
    ∀ {σ : Type} (encσ : σ ↪ List Bool) (b : ℕ → ℕ), PolynomiallyBounded b →
      ∀ (advice : ℕ → List Bool), (∀ n, (advice n).length ≤ b n) →
        ∀ A : HVZKAdversary I StmtI WitI σ, A.IsPPT enc encW encσ →
          Negligible (fun n => Game.advantage
            (Reduction.chvzkRealGame R rel enc setup advice A n)
            (Reduction.cauxhvzkSimGame rel enc setup program advice A n))

/-- Every `ComputationalHVZK` reduction is automatically `ComputationalAuxHVZK`: the simulator
ignores the pre-setup advice `advice n : List Bool` while `A.choose` still receives it. -/
theorem Reduction.ComputationalHVZK.computationalAuxHVZK
    {R : ∀ i, Reduction OracleSpec.empty OracleSpec.empty (sI i) (StmtI i) (WitI i) (StmtOutI i)
      (WitOutI i)}
    {rel : ∀ i, StmtI i → WitI i → Prop} {enc : Encoding I sI StmtI}
    {encW : ∀ i, WitI i ↪ List Bool} {setup : ℕ → PMF I}
    {program : I × List Bool → ProbComp (List Bool)}
    (h : Reduction.ComputationalHVZK R rel enc encW setup program) :
    Reduction.ComputationalAuxHVZK R rel enc encW setup
      (fun (i, xw, _) => program (i, xw)) where
  admissible := h.admissible
  ppt := h.ppt.preprocess (prepare := fun p : I × List Bool × List Bool => (p.1, p.2.1))
    (by fun_prop)
  indistinguishable := h.indistinguishable

/-- Statistical `SimulatorRealizedBy` with total error `ε i + δ i` bounded by a negligible sequence
along an admissible `setup` implies `Reduction.ComputationalHVZK` (against arbitrary, even unbounded
two-stage adversaries). -/
theorem SimulatorRealizedBy.computationalHVZK
    {R : ∀ i, Reduction OracleSpec.empty OracleSpec.empty (sI i) (StmtI i) (WitI i) (StmtOutI i)
      (WitOutI i)}
    {rel : ∀ i, StmtI i → WitI i → Prop} {enc : Encoding I sI StmtI}
    {encW : ∀ i, WitI i ↪ List Bool}
    {Sim : ∀ i, StmtI i → ProbComp (Transcript (sI i))}
    {program : I × List Bool → ProbComp (List Bool)} {ε δ : I → ℝ≥0∞}
    {setup : ℕ → PMF I}
    (hzk : ∀ i, (R i).HVZK (rel i) (Sim i) (ε i))
    (hppt : IsPPTOn (encProd enc.index encBits) encBits program)
    (hreal : SimulatorRealizedBy enc Sim program δ)
    (hvalid : enc.HasAdmissibleInputs rel encW setup)
    (hnegl : ∃ η : ℕ → ℝ≥0, Negligible η ∧
      ∀ n, ∀ i ∈ (setup n).support, ε i + δ i ≤ η n) :
    Reduction.ComputationalHVZK R rel enc encW setup program where
  admissible := hvalid
  ppt := hppt
  indistinguishable _ _ _ advice _ A _ := by
    obtain ⟨η, hη, hle⟩ := hnegl
    refine negligible_of_le hη fun n =>
      Game.advantage_bind_le_of_support (setup n) _ _ fun i hi =>
        Game.advantage_bind_le_nnreal (ProbComp.eval (A.choose n i (advice n))) _ _
          fun ⟨opt, state⟩ => ?_
    rcases opt with _ | ⟨x, w⟩
    · simp
    · dsimp only
      split_ifs with hrel
      · exact Game.advantage_bind_le_of_closeTo
          ((hreal.closeTo_run hzk hrel).mono (hle n i hi)) _
      · simp

/-- Statistical `AuxSimulatorRealizedBy` over `List Bool` auxiliary inputs (`encBits`) with total
error `ε i + δ i` bounded by a negligible sequence along an admissible `setup` implies
`Reduction.ComputationalAuxHVZK` (even for unbounded two-stage adversaries). -/
theorem AuxSimulatorRealizedBy.computationalAuxHVZK
    {R : ∀ i, Reduction OracleSpec.empty OracleSpec.empty (sI i) (StmtI i) (WitI i) (StmtOutI i)
      (WitOutI i)}
    {rel : ∀ i, StmtI i → WitI i → Prop} {enc : Encoding I sI StmtI}
    {encW : ∀ i, WitI i ↪ List Bool}
    {Sim : ∀ i, StmtI i → List Bool → ProbComp (Transcript (sI i))}
    {program : I × List Bool × List Bool → ProbComp (List Bool)} {ε δ : I → ℝ≥0∞}
    {setup : ℕ → PMF I}
    (hzk : ∀ i, (R i).AuxHVZK (rel i) (Sim i) (fun _ _ => ε i))
    (hppt : IsPPTOn enc.encStatementAux encBits program)
    (hreal : AuxSimulatorRealizedBy enc (fun _ => encBits) Sim program δ)
    (hvalid : enc.HasAdmissibleInputs rel encW setup)
    (hnegl : ∃ η : ℕ → ℝ≥0, Negligible η ∧
      ∀ n, ∀ i ∈ (setup n).support, ε i + δ i ≤ η n) :
    Reduction.ComputationalAuxHVZK R rel enc encW setup program where
  admissible := hvalid
  ppt := hppt
  indistinguishable _ _ _ advice _ A _ := by
    obtain ⟨η, hη, hle⟩ := hnegl
    refine negligible_of_le hη fun n =>
      Game.advantage_bind_le_of_support (setup n) _ _ fun i hi =>
        Game.advantage_bind_le_nnreal (ProbComp.eval (A.choose n i (advice n))) _ _
          fun ⟨opt, state⟩ => ?_
    rcases opt with _ | ⟨x, w⟩
    · simp
    · dsimp only
      split_ifs with hrel
      · exact Game.advantage_bind_le_of_closeTo
          ((hreal.closeTo_run hzk (advice n) hrel).mono (hle n i hi)) _
      · simp

/-- **Efficient statistical `EfficientHVZK` implies `ComputationalHVZK`** whenever `ε + δ` is
bounded by a negligible function along an admissible `setup`. -/
theorem Reduction.EfficientHVZK.exists_computationalHVZK
    {R : ∀ i, Reduction OracleSpec.empty OracleSpec.empty (sI i) (StmtI i) (WitI i) (StmtOutI i)
      (WitOutI i)}
    {rel : ∀ i, StmtI i → WitI i → Prop} {enc : Encoding I sI StmtI}
    {encW : ∀ i, WitI i ↪ List Bool}
    {Sim : ∀ i, StmtI i → ProbComp (Transcript (sI i))} {ε δ : I → ℝ≥0∞}
    {setup : ℕ → PMF I}
    (h : Reduction.EfficientHVZK R rel enc Sim ε δ)
    (hvalid : enc.HasAdmissibleInputs rel encW setup)
    (hnegl : ∃ η : ℕ → ℝ≥0, Negligible η ∧
      ∀ n, ∀ i ∈ (setup n).support, ε i + δ i ≤ η n) :
    ∃ program, Reduction.ComputationalHVZK R rel enc encW setup program := by
  obtain ⟨program, hppt, hreal⟩ := h.realized
  exact ⟨program, hreal.computationalHVZK h.hvzk hppt hvalid hnegl⟩

/-- **Efficient statistical `EfficientAuxHVZK` over `List Bool` (`encBits`) implies
`ComputationalAuxHVZK`** whenever `ε + δ` is bounded by a negligible function along an admissible
`setup`. -/
theorem Reduction.EfficientAuxHVZK.exists_computationalAuxHVZK
    {R : ∀ i, Reduction OracleSpec.empty OracleSpec.empty (sI i) (StmtI i) (WitI i) (StmtOutI i)
      (WitOutI i)}
    {rel : ∀ i, StmtI i → WitI i → Prop} {enc : Encoding I sI StmtI}
    {encW : ∀ i, WitI i ↪ List Bool}
    {Sim : ∀ i, StmtI i → List Bool → ProbComp (Transcript (sI i))} {ε δ : I → ℝ≥0∞}
    {setup : ℕ → PMF I}
    (h : Reduction.EfficientAuxHVZK R rel enc (fun _ => encBits) Sim ε δ)
    (hvalid : enc.HasAdmissibleInputs rel encW setup)
    (hnegl : ∃ η : ℕ → ℝ≥0, Negligible η ∧
      ∀ n, ∀ i ∈ (setup n).support, ε i + δ i ≤ η n) :
    ∃ program, Reduction.ComputationalAuxHVZK R rel enc encW setup program := by
  obtain ⟨program, hppt, hreal⟩ := h.realized
  exact ⟨program, hreal.computationalAuxHVZK h.auxHVZK hppt hvalid hnegl⟩

/-- **Efficient statistical `EfficientHVZK` with zero error (`ε = 0`, `δ = 0`) implies
`ComputationalHVZK`** over every admissible parameter distribution `setup`. -/
theorem Reduction.EfficientHVZK.exists_computationalHVZK_zero
    {R : ∀ i, Reduction OracleSpec.empty OracleSpec.empty (sI i) (StmtI i) (WitI i) (StmtOutI i)
      (WitOutI i)}
    {rel : ∀ i, StmtI i → WitI i → Prop} {enc : Encoding I sI StmtI}
    {encW : ∀ i, WitI i ↪ List Bool}
    {Sim : ∀ i, StmtI i → ProbComp (Transcript (sI i))}
    (setup : ℕ → PMF I)
    (h : Reduction.EfficientHVZK R rel enc Sim (fun _ => 0) (fun _ => 0))
    (hvalid : enc.HasAdmissibleInputs rel encW setup) :
    ∃ program, Reduction.ComputationalHVZK R rel enc encW setup program :=
  h.exists_computationalHVZK hvalid ⟨0, negligible_zero, fun _ _ _ => by simp⟩

end Indexed

/-! ### Part 2: Product (AND) and disjunctive (OR) relations and product composition -/

variable {ιP ιV : Type} {oP : OracleSpec ιP} {oV : OracleSpec ιV}
  {s₁ s₂ : Spec} {S₁ W₁ S₁' W₁' S₂ W₂ S₂' W₂' : Type}

/-- The product (AND) of two relations: `(x₁, x₂)` is related to `(w₁, w₂)` when both components
are related. -/
def relProd (rel₁ : S₁ → W₁ → Prop) (rel₂ : S₂ → W₂ → Prop) :
    S₁ × S₂ → W₁ × W₂ → Prop :=
  fun x w => rel₁ x.1 w.1 ∧ rel₂ x.2 w.2

/-- The disjunctive (OR) relation on product statements `S₁ × S₂` with sum witnesses `W₁ ⊕ W₂`:
`Sum.inl w₁` witnesses `x.1` in `rel₁` and `Sum.inr w₂` witnesses `x.2` in `rel₂`. -/
def relDisj (rel₁ : S₁ → W₁ → Prop) (rel₂ : S₂ → W₂ → Prop) :
    S₁ × S₂ → W₁ ⊕ W₂ → Prop :=
  fun x w => match w with
    | .inl w₁ => rel₁ x.1 w₁
    | .inr w₂ => rel₂ x.2 w₂

/-- The language of a product relation is the Cartesian product of the component languages. -/
@[simp] theorem language_relProd (rel₁ : S₁ → W₁ → Prop) (rel₂ : S₂ → W₂ → Prop) :
    language (relProd rel₁ rel₂) = language rel₁ ×ˢ language rel₂ := by
  ext ⟨x₁, x₂⟩
  simp only [language, relProd, Set.mem_ofPred_eq, Set.mem_prod, Prod.exists]
  exact ⟨fun ⟨w₁, w₂, h₁, h₂⟩ => ⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩,
    fun ⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩ => ⟨w₁, w₂, h₁, h₂⟩⟩

/-- A pair `(x₁, x₂)` is outside `language (relProd rel₁ rel₂)` iff `x₁ ∉ language rel₁` or
`x₂ ∉ language rel₂`. -/
theorem notMem_language_relProd {rel₁ : S₁ → W₁ → Prop} {rel₂ : S₂ → W₂ → Prop}
    {x : S₁ × S₂} :
    x ∉ language (relProd rel₁ rel₂) ↔ x.1 ∉ language rel₁ ∨ x.2 ∉ language rel₂ := by
  rw [language_relProd, Set.mem_prod, not_and_or]

/-- A pair `(x₁, x₂)` belongs to `language (relDisj rel₁ rel₂)` iff `x₁ ∈ language rel₁` or
`x₂ ∈ language rel₂`. -/
@[simp] theorem mem_language_relDisj {rel₁ : S₁ → W₁ → Prop} {rel₂ : S₂ → W₂ → Prop}
    {x : S₁ × S₂} :
    x ∈ language (relDisj rel₁ rel₂) ↔ x.1 ∈ language rel₁ ∨ x.2 ∈ language rel₂ := by
  simp only [language, relDisj, Set.mem_ofPred_eq, Sum.exists]

/-- Lift a verifier `V₁` on the first coordinate to a verifier on `S₁ × S₂` that passes `x.2`
through unchanged. -/
def Verifier.liftFirst (V₁ : Verifier oV s₁ S₁ S₁') :
    Verifier oV s₁ (S₁ × S₂) (S₁' × S₂) where
  samplers := V₁.samplers
  decide x c := (fun o => o.map (·, x.2)) <$> V₁.decide x.1 c

/-- Lift a verifier `V₂` on the second coordinate to a verifier on `S₁' × S₂` that passes `y.1`
through unchanged. -/
def Verifier.liftSecond (V₂ : Verifier oV s₂ S₂ S₂') :
    Verifier oV s₂ (S₁' × S₂) (S₁' × S₂') where
  samplers := V₂.samplers
  decide y c := (fun o => o.map (y.1, ·)) <$> V₂.decide y.2 c

/-- **Product composition of verifiers** over `s₁ ++ s₂`: run `V₁` on `x.1` in the first phase and
`V₂` on `x.2` in the second phase, accepting with `some (y₁, y₂)` when both accept. -/
def Verifier.seqProd (V₁ : Verifier oV s₁ S₁ S₁') (V₂ : Verifier oV s₂ S₂ S₂') :
    Verifier oV (s₁ ++ s₂) (S₁ × S₂) (S₁' × S₂') :=
  (V₁.liftFirst (S₂ := S₂)).append (V₂.liftSecond (S₁' := S₁'))

/-- Lift a reduction `R₁` on the first coordinate to a reduction on `(S₁ × S₂, W₁ × W₂)` that
threads `(x.2, w.2)` through unchanged. -/
def Reduction.liftFirst (R₁ : Reduction oP oV s₁ S₁ W₁ S₁' W₁') :
    Reduction oP oV s₁ (S₁ × S₂) (W₁ × W₂) (S₁' × S₂) (W₁' × W₂) where
  prover x w := do
    let st ← R₁.prover x.1 w.1
    ProverStrategy.bindLeaf s₁ st fun _ yw => pure ((yw.1, x.2), (yw.2, w.2))
  verifier := R₁.verifier.liftFirst

/-- Lift a reduction `R₂` on the second coordinate to a reduction on `(S₁' × S₂, W₁' × W₂)` that
threads `(y.1, w.1)` through unchanged. -/
def Reduction.liftSecond (R₂ : Reduction oP oV s₂ S₂ W₂ S₂' W₂') :
    Reduction oP oV s₂ (S₁' × S₂) (W₁' × W₂) (S₁' × S₂') (W₁' × W₂') where
  prover y w := do
    let st ← R₂.prover y.2 w.2
    ProverStrategy.bindLeaf s₂ st fun _ yw => pure ((y.1, yw.1), (w.1, yw.2))
  verifier := R₂.verifier.liftSecond

/-- **Product (AND) composition of interactive reductions** over `s₁ ++ s₂`: run `R₁` on the first
coordinate and then `R₂` on the second coordinate. -/
def Reduction.seqProd (R₁ : Reduction oP oV s₁ S₁ W₁ S₁' W₁')
    (R₂ : Reduction oP oV s₂ S₂ W₂ S₂' W₂') :
    Reduction oP oV (s₁ ++ s₂) (S₁ × S₂) (W₁ × W₂) (S₁' × S₂') (W₁' × W₂') :=
  (R₁.liftFirst (S₂ := S₂) (W₂ := W₂)).append (R₂.liftSecond (S₁' := S₁') (W₁' := W₁'))

@[simp] theorem Reduction.verifier_seqProd (R₁ : Reduction oP oV s₁ S₁ W₁ S₁' W₁')
    (R₂ : Reduction oP oV s₂ S₂ W₂ S₂' W₂') :
    (R₁.seqProd R₂).verifier = R₁.verifier.seqProd R₂.verifier :=
  rfl

@[simp] theorem Verifier.outputOn_liftFirst (V₁ : Verifier OracleSpec.empty s₁ S₁ S₁')
    (x : S₁ × S₂) (τ₁ : Transcript s₁) :
    (V₁.liftFirst (S₂ := S₂)).outputOn x τ₁ = (V₁.outputOn x.1 τ₁).map (·, x.2) := by
  simp only [Verifier.outputOn, Verifier.liftFirst]
  exact OracleComp.interpret_map (m := Id) _ _ _

@[simp] theorem Verifier.outputOn_liftSecond (V₂ : Verifier OracleSpec.empty s₂ S₂ S₂')
    (y : S₁' × S₂) (τ₂ : Transcript s₂) :
    (V₂.liftSecond (S₁' := S₁')).outputOn y τ₂ = (V₂.outputOn y.2 τ₂).map (y.1, ·) := by
  simp only [Verifier.outputOn, Verifier.liftSecond]
  exact OracleComp.interpret_map (m := Id) _ _ _

/-- The output of `V₁.seqProd V₂` on a transcript `τ` pairs the outputs of `V₁` and `V₂` on the two
halves of `τ`. -/
theorem Verifier.outputOn_seqProd (V₁ : Verifier OracleSpec.empty s₁ S₁ S₁')
    (V₂ : Verifier OracleSpec.empty s₂ S₂ S₂') (x : S₁ × S₂) (τ : Transcript (s₁ ++ s₂)) :
    (V₁.seqProd V₂).outputOn x τ =
      (V₁.outputOn x.1 (Transcript.split s₁ s₂ τ).1).bind fun y₁ =>
        (V₂.outputOn x.2 (Transcript.split s₁ s₂ τ).2).map fun y₂ => (y₁, y₂) := by
  rw [Verifier.seqProd, outputOn_append, Verifier.outputOn_liftFirst]
  cases V₁.outputOn x.1 (Transcript.split s₁ s₂ τ).1 <;> simp

/-- `(V₁.seqProd V₂).outputOn x τ = some y` iff `V₁` outputs `some y.1` on the first half and `V₂`
outputs `some y.2` on the second half. -/
theorem Verifier.outputOn_seqProd_eq_some_iff (V₁ : Verifier OracleSpec.empty s₁ S₁ S₁')
    (V₂ : Verifier OracleSpec.empty s₂ S₂ S₂') (x : S₁ × S₂) (τ : Transcript (s₁ ++ s₂))
    (y : S₁' × S₂') :
    (V₁.seqProd V₂).outputOn x τ = some y ↔
      V₁.outputOn x.1 (Transcript.split s₁ s₂ τ).1 = some y.1 ∧
        V₂.outputOn x.2 (Transcript.split s₁ s₂ τ).2 = some y.2 := by
  rw [Verifier.outputOn_seqProd]
  cases h₁ : V₁.outputOn x.1 (Transcript.split s₁ s₂ τ).1 <;>
    cases h₂ : V₂.outputOn x.2 (Transcript.split s₁ s₂ τ).2 <;>
    simp [Prod.ext_iff]

private theorem Verifier.plainLaw_run_seqProd
    (V₁ : Verifier OracleSpec.empty s₁ S₁ S₁') (V₂ : Verifier OracleSpec.empty s₂ S₂ S₂')
    {α : Type}
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (s₁ ++ s₂) α)) :
    plainLaw (P >>= runStrategy (s₁ ++ s₂) (V₁.seqProd V₂).samplers) =
      (plainLaw ((ProverStrategy.split s₁ s₂ ·) <$> P >>= runStrategy s₁ V₁.samplers)).bind
        fun (τ₁, st) => (plainLaw (runStrategy s₂ V₂.samplers st)).map
          fun (τ₂, a) => (Transcript.append s₁ s₂ τ₁ τ₂, a) :=
  (V₁.liftFirst (S₂ := S₂)).plainLaw_run_append (V₂.liftSecond (S₁' := S₁')) P

/-- Plain-model execution law of `R₁.liftFirst`. -/
theorem Reduction.plainLaw_run_liftFirst
    (R₁ : Reduction OracleSpec.empty OracleSpec.empty s₁ S₁ W₁ S₁' W₁')
    (x : S₁ × S₂) (w : W₁ × W₂) :
    plainLaw ((R₁.liftFirst (S₂ := S₂) (W₂ := W₂)).prover x w >>=
        runStrategy s₁ (R₁.liftFirst (S₂ := S₂) (W₂ := W₂)).verifier.samplers) =
      (plainLaw (R₁.prover x.1 w.1 >>= runStrategy s₁ R₁.verifier.samplers)).map
        fun (τ, y₁, w₁) => (τ, ((y₁, x.2), (w₁, w.2))) := by
  simp only [Reduction.liftFirst, Verifier.liftFirst, bind_assoc, plainLaw_bind, PMF.map_bind]
  congr 1
  funext st
  rw [← plainLaw_bind]
  exact plainLaw_bindLeaf_pure_run _ _ _ _

/-- Plain-model execution law of `R₂.liftSecond`. -/
theorem Reduction.plainLaw_run_liftSecond
    (R₂ : Reduction OracleSpec.empty OracleSpec.empty s₂ S₂ W₂ S₂' W₂')
    (y : S₁' × S₂) (w : W₁' × W₂) :
    plainLaw ((R₂.liftSecond (S₁' := S₁') (W₁' := W₁')).prover y w >>=
        runStrategy s₂ (R₂.liftSecond (S₁' := S₁') (W₁' := W₁')).verifier.samplers) =
      (plainLaw (R₂.prover y.2 w.2 >>= runStrategy s₂ R₂.verifier.samplers)).map
        fun (τ, y₂, w₂) => (τ, ((y.1, y₂), (w.1, w₂))) := by
  simp only [Reduction.liftSecond, Verifier.liftSecond, bind_assoc, plainLaw_bind, PMF.map_bind]
  congr 1
  funext st
  rw [← plainLaw_bind]
  exact plainLaw_bindLeaf_pure_run _ _ _ _

/-- `R₁.liftFirst` preserves completeness with the same error. -/
theorem Reduction.Complete.liftFirst
    {R₁ : Reduction OracleSpec.empty OracleSpec.empty s₁ S₁ W₁ S₁' W₁'}
    {relIn₁ : S₁ → W₁ → Prop} {relOut₁ : S₁' → W₁' → Prop} {rel₂ : S₂ → W₂ → Prop} {ε₁ : ℝ≥0∞}
    (h₁ : R₁.Complete World.plain relIn₁ relOut₁ ε₁) :
    (R₁.liftFirst (S₂ := S₂) (W₂ := W₂)).Complete World.plain
      (relProd relIn₁ rel₂) (relProd relOut₁ rel₂) ε₁ := by
  rintro ⟨x₁, x₂⟩ ⟨w₁, w₂⟩ ⟨hx₁, hx₂⟩
  have hl := h₁ x₁ w₁ hx₁
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hl ⊢
  rw [Reduction.plainLaw_run_liftFirst, PMF.toOuterMeasure_map_apply]
  refine le_of_eq_of_le (congrArg _ ?_) hl
  ext r
  cases h : R₁.verifier.outputOn x₁ r.1 <;>
    simp [Reduction.liftFirst, Verifier.outputOn_liftFirst, h, relProd, hx₂]

/-- `R₂.liftSecond` preserves completeness with the same error. -/
theorem Reduction.Complete.liftSecond
    {R₂ : Reduction OracleSpec.empty OracleSpec.empty s₂ S₂ W₂ S₂' W₂'}
    {rel₁ : S₁' → W₁' → Prop} {relIn₂ : S₂ → W₂ → Prop} {relOut₂ : S₂' → W₂' → Prop} {ε₂ : ℝ≥0∞}
    (h₂ : R₂.Complete World.plain relIn₂ relOut₂ ε₂) :
    (R₂.liftSecond (S₁' := S₁') (W₁' := W₁')).Complete World.plain
      (relProd rel₁ relIn₂) (relProd rel₁ relOut₂) ε₂ := by
  rintro ⟨y₁, x₂⟩ ⟨w₁, w₂⟩ ⟨hy₁, hx₂⟩
  have hl := h₂ x₂ w₂ hx₂
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hl ⊢
  rw [Reduction.plainLaw_run_liftSecond, PMF.toOuterMeasure_map_apply]
  refine le_of_eq_of_le (congrArg _ ?_) hl
  ext r
  cases h : R₂.verifier.outputOn x₂ r.1 <;>
    simp [Reduction.liftSecond, Verifier.outputOn_liftSecond, h, relProd, hy₁]

/-- **Completeness of product composition (`Reduction.seqProd`)**: completeness errors add up. -/
theorem Reduction.Complete.seqProd
    {R₁ : Reduction OracleSpec.empty OracleSpec.empty s₁ S₁ W₁ S₁' W₁'}
    {R₂ : Reduction OracleSpec.empty OracleSpec.empty s₂ S₂ W₂ S₂' W₂'}
    {relIn₁ : S₁ → W₁ → Prop} {relOut₁ : S₁' → W₁' → Prop}
    {relIn₂ : S₂ → W₂ → Prop} {relOut₂ : S₂' → W₂' → Prop} {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : R₁.Complete World.plain relIn₁ relOut₁ ε₁)
    (h₂ : R₂.Complete World.plain relIn₂ relOut₂ ε₂) :
    (R₁.seqProd R₂).Complete World.plain
      (relProd relIn₁ relIn₂) (relProd relOut₁ relOut₂) (ε₁ + ε₂) :=
  h₁.liftFirst.append h₂.liftSecond

/-- **Perfect completeness of product composition**: if both `R₁` and `R₂` are perfectly complete,
so is `R₁.seqProd R₂`. -/
theorem Reduction.Complete.seqProd_zero
    {R₁ : Reduction OracleSpec.empty OracleSpec.empty s₁ S₁ W₁ S₁' W₁'}
    {R₂ : Reduction OracleSpec.empty OracleSpec.empty s₂ S₂ W₂ S₂' W₂'}
    {relIn₁ : S₁ → W₁ → Prop} {relOut₁ : S₁' → W₁' → Prop}
    {relIn₂ : S₂ → W₂ → Prop} {relOut₂ : S₂' → W₂' → Prop}
    (h₁ : R₁.Complete World.plain relIn₁ relOut₁ 0)
    (h₂ : R₂.Complete World.plain relIn₂ relOut₂ 0) :
    (R₁.seqProd R₂).Complete World.plain (relProd relIn₁ relIn₂) (relProd relOut₁ relOut₂) 0 := by
  simpa using h₁.seqProd h₂

/-- **Soundness of product composition (`Verifier.seqProd`)**: on any pair `(x₁, x₂) ∉ L₁ ×ˢ L₂`,
either `x₁ ∉ L₁` (bounded by `ε₁`) or `x₂ ∉ L₂` (bounded by `ε₂`), so the soundness error of
`V₁.seqProd V₂` is at most `max ε₁ ε₂`. -/
theorem Verifier.Sound.seqProd
    {V₁ : Verifier OracleSpec.empty s₁ S₁ S₁'} {V₂ : Verifier OracleSpec.empty s₂ S₂ S₂'}
    {L₁ : Set S₁} {L₁' : Set S₁'} {L₂ : Set S₂} {L₂' : Set S₂'} {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : V₁.Sound (oP := OracleSpec.empty) World.plain L₁ L₁' ε₁)
    (h₂ : V₂.Sound (oP := OracleSpec.empty) World.plain L₂ L₂' ε₂) :
    (V₁.seqProd V₂).Sound (oP := OracleSpec.empty) World.plain (L₁ ×ˢ L₂) (L₁' ×ˢ L₂')
      (max ε₁ ε₂) := by
  rintro ⟨x₁, x₂⟩ hx α P
  rw [Set.mem_prod, not_and_or] at hx
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, Verifier.plainLaw_run_seqProd]
  rcases hx with hx₁ | hx₂
  · have hl₁ := h₁ x₁ hx₁ _ ((ProverStrategy.split s₁ s₂ ·) <$> P)
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hl₁
    refine le_trans (Probability.PMF.toOuterMeasure_bind_failure_le _ _
        ((fun r : Transcript s₁ × _ => Execution.mk r.1 (V₁.outputOn x₁ r.1) r.2) ⁻¹'
          {r | ∃ x' ∈ L₁', r.output = some x'})ᶜ _ 0 fun r₁ _ hr₁ => ?_)
      (by simpa only [compl_compl, add_zero] using hl₁.trans (le_max_left ε₁ ε₂))
    rw [PMF.toOuterMeasure_map_apply]
    refine (MeasureTheory.measure_mono_null ?_ MeasureTheory.measure_empty).le
    rintro r₂ ⟨⟨y₁, y₂⟩, ⟨hy₁, _⟩, hout⟩
    rw [Verifier.outputOn_seqProd_eq_some_iff, Spec.Transcript.split_append] at hout
    exact hr₁ ⟨y₁, hy₁, hout.1⟩
  · refine le_trans (Probability.PMF.toOuterMeasure_bind_le _ _ _ fun r₁ => ?_) (le_max_right ε₁ ε₂)
    rw [PMF.toOuterMeasure_map_apply]
    have hl₂ := h₂ x₂ hx₂ α (pure r₁.2)
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hl₂
    simp only [plainLaw_bind, plainLaw_pure, PMF.pure_bind] at hl₂
    refine le_trans (MeasureTheory.measure_mono ?_) hl₂
    rintro r₂ ⟨⟨y₁, y₂⟩, ⟨_, hy₂⟩, hout⟩
    rw [Verifier.outputOn_seqProd_eq_some_iff, Spec.Transcript.split_append] at hout
    exact ⟨y₂, hy₂, hout.2⟩

/-- Product straight-line extractor: extract the first witness from the first half of the
transcript and the second witness from the second half. -/
def Verifier.extractSeqProd (E₁ : S₁ → Transcript s₁ → W₁' → W₁)
    (E₂ : S₂ → Transcript s₂ → W₂' → W₂) :
    S₁ × S₂ → Transcript (s₁ ++ s₂) → W₁' × W₂' → W₁ × W₂ :=
  fun x τ wOut =>
    (E₁ x.1 (Transcript.split s₁ s₂ τ).1 wOut.1,
     E₂ x.2 (Transcript.split s₁ s₂ τ).2 wOut.2)

/-- **Straight-line knowledge soundness of product composition (`Verifier.seqProd`)**: running both
extractors recovers a valid witness pair `(w₁, w₂)` with error at most `κ₁ + κ₂`. Both
extractors must return a witness value even when their respective verifiers reject. -/
theorem Verifier.KnowledgeSound.seqProd
    {V₁ : Verifier OracleSpec.empty s₁ S₁ S₁'} {V₂ : Verifier OracleSpec.empty s₂ S₂ S₂'}
    {relIn₁ : S₁ → W₁ → Prop} {relOut₁ : S₁' → W₁' → Prop}
    {relIn₂ : S₂ → W₂ → Prop} {relOut₂ : S₂' → W₂' → Prop}
    {E₁ : S₁ → Transcript s₁ → W₁' → W₁} {E₂ : S₂ → Transcript s₂ → W₂' → W₂}
    {κ₁ κ₂ : ℝ≥0∞}
    (h₁ : V₁.KnowledgeSound relIn₁ relOut₁ E₁ κ₁)
    (h₂ : V₂.KnowledgeSound relIn₂ relOut₂ E₂ κ₂) :
    (V₁.seqProd V₂).KnowledgeSound (relProd relIn₁ relIn₂) (relProd relOut₁ relOut₂)
      (Verifier.extractSeqProd E₁ E₂) (κ₁ + κ₂) := by
  rintro ⟨x₁, x₂⟩ P
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, Verifier.plainLaw_run_seqProd]
  let T₁ : Set (Transcript (s₁ ++ s₂) × (W₁' × W₂')) := {r |
    (∃ y₁, V₁.outputOn x₁ (Transcript.split s₁ s₂ r.1).1 = some y₁ ∧ relOut₁ y₁ r.2.1) ∧
      ¬ relIn₁ x₁ (E₁ x₁ (Transcript.split s₁ s₂ r.1).1 r.2.1)}
  let T₂ : Set (Transcript (s₁ ++ s₂) × (W₁' × W₂')) := {r |
    (∃ y₂, V₂.outputOn x₂ (Transcript.split s₁ s₂ r.1).2 = some y₂ ∧ relOut₂ y₂ r.2.2) ∧
      ¬ relIn₂ x₂ (E₂ x₂ (Transcript.split s₁ s₂ r.1).2 r.2.2)}
  have hsub : (fun r : Transcript (s₁ ++ s₂) × (W₁' × W₂') =>
        Execution.mk r.1 ((V₁.seqProd V₂).outputOn (x₁, x₂) r.1) r.2) ⁻¹'
      {r : Execution (s₁ ++ s₂) (S₁' × S₂') (W₁' × W₂') |
        (∃ y, r.output = some y ∧ relProd relOut₁ relOut₂ y r.result) ∧
        ¬ relProd relIn₁ relIn₂ (x₁, x₂)
          (Verifier.extractSeqProd E₁ E₂ (x₁, x₂) r.transcript r.result)} ⊆
      T₁ ∪ T₂ := by
    rintro ⟨τ, w₁', w₂'⟩ ⟨⟨⟨y₁, y₂⟩, hout, hy₁, hy₂⟩, hnot⟩
    rw [Verifier.outputOn_seqProd_eq_some_iff] at hout
    simp only [relProd, Verifier.extractSeqProd, not_and_or] at hnot
    exact hnot.imp (fun hn₁ => ⟨⟨y₁, hout.1, hy₁⟩, hn₁⟩) fun hn₂ => ⟨⟨y₂, hout.2, hy₂⟩, hn₂⟩
  refine le_trans (MeasureTheory.measure_mono hsub)
    (le_trans (MeasureTheory.measure_union_le _ _) (add_le_add ?_ ?_))
  · let P₁ : ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty) s₁ W₁') :=
      (ProverStrategy.split s₁ s₂ ·) <$> P >>= fun st₁ => ProverStrategy.bindLeaf s₁ st₁
        fun _ st₂ => (fun r₂ => r₂.2.1) <$> runStrategy s₂ V₂.samplers st₂
    have hl₁ := h₁ x₁ P₁
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hl₁
    have hlaw₁ : plainLaw (P₁ >>= runStrategy s₁ V₁.samplers) =
        (plainLaw ((ProverStrategy.split s₁ s₂ ·) <$> P >>= runStrategy s₁ V₁.samplers)).bind
          fun r₁ => (plainLaw (runStrategy s₂ V₂.samplers r₁.2)).map
            fun r₂ => (r₁.1, r₂.2.1) :=
      plainLaw_split_bindLeaf_run s₁ s₂ V₁.samplers V₂.samplers P fun _ r₂ => r₂.2.1
    rw [hlaw₁] at hl₁
    refine le_trans (le_of_eq ?_) hl₁
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun r₁ => ?_
    congr 1
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    congr 1
    ext r₂
    simp [T₁, Spec.Transcript.split_append]
  · refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun r₁ => ?_
    rw [PMF.toOuterMeasure_map_apply]
    let P₂ : ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty) s₂ W₂') :=
      ProverStrategy.bindLeaf s₂ r₁.2 fun _ wOut => pure wOut.2
    have hl₂ := h₂ x₂ P₂
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hl₂
    have hlaw₂ : plainLaw (P₂ >>= runStrategy s₂ V₂.samplers) =
        (plainLaw (runStrategy s₂ V₂.samplers r₁.2)).map fun r₂ => (r₂.1, r₂.2.2) :=
      plainLaw_bindLeaf_pure_run s₂ V₂.samplers r₁.2 fun _ wOut => wOut.2
    rw [hlaw₂, PMF.toOuterMeasure_map_apply] at hl₂
    convert hl₂ using 2
    ext r₂
    simp [T₂, Spec.Transcript.split_append]

/-- The honest transcript of `R₁.seqProd R₂` on `(x, w)` is the concatenation of independent
honest transcripts of `R₁` on `(x.1, w.1)` and `R₂` on `(x.2, w.2)`. -/
theorem Reduction.honestTranscript_seqProd
    (R₁ : Reduction OracleSpec.empty OracleSpec.empty s₁ S₁ W₁ S₁' W₁')
    (R₂ : Reduction OracleSpec.empty OracleSpec.empty s₂ S₂ W₂ S₂' W₂')
    (x : S₁ × S₂) (w : W₁ × W₂) :
    (R₁.seqProd R₂).honestTranscript x w =
      (R₁.honestTranscript x.1 w.1).bind fun τ₁ =>
        (R₂.honestTranscript x.2 w.2).map fun τ₂ =>
          Transcript.append s₁ s₂ τ₁ τ₂ := by
  rw [Reduction.honestTranscript_eq_plainLaw, Reduction.honestTranscript_eq_plainLaw,
    Reduction.honestTranscript_eq_plainLaw, Reduction.seqProd, Reduction.plainLaw_run_append,
    Reduction.plainLaw_run_liftFirst, PMF.bind_map, PMF.map_bind, PMF.bind_map]
  congr 1
  funext ⟨τ, y₁, w₁⟩
  simp only [Function.comp_def, Reduction.plainLaw_run_liftSecond, PMF.map_comp]

/-- Product simulator for `Reduction.seqProd`: run `Sim₁` on `x.1` and `Sim₂` on `x.2`, and
concatenate their transcripts. -/
def simSeqProd (Sim₁ : S₁ → ProbComp (Transcript s₁))
    (Sim₂ : S₂ → ProbComp (Transcript s₂)) (x : S₁ × S₂) :
    ProbComp (Transcript (s₁ ++ s₂)) := do
  let τ₁ ← Sim₁ x.1
  let τ₂ ← Sim₂ x.2
  return Transcript.append s₁ s₂ τ₁ τ₂

/-- Product auxiliary-input simulator for `Reduction.seqProd`: run `Sim₁` on `(x.1, z)` and `Sim₂`
on `(x.2, z)`, and concatenate their transcripts. -/
def auxSimSeqProd (Sim₁ : S₁ → Aux → ProbComp (Transcript s₁))
    (Sim₂ : S₂ → Aux → ProbComp (Transcript s₂)) (x : S₁ × S₂) (z : Aux) :
    ProbComp (Transcript (s₁ ++ s₂)) := do
  let τ₁ ← Sim₁ x.1 z
  let τ₂ ← Sim₂ x.2 z
  return Transcript.append s₁ s₂ τ₁ τ₂

@[simp] theorem eval_auxSimSeqProd (Sim₁ : S₁ → Aux → ProbComp (Transcript s₁))
    (Sim₂ : S₂ → Aux → ProbComp (Transcript s₂)) (x : S₁ × S₂) (z : Aux) :
    ProbComp.eval (auxSimSeqProd Sim₁ Sim₂ x z) =
      (ProbComp.eval (Sim₁ x.1 z)).bind fun τ₁ =>
        (ProbComp.eval (Sim₂ x.2 z)).map fun τ₂ => Transcript.append s₁ s₂ τ₁ τ₂ := by
  simp [auxSimSeqProd, ProbComp.eval_bind]

@[simp] theorem eval_simSeqProd (Sim₁ : S₁ → ProbComp (Transcript s₁))
    (Sim₂ : S₂ → ProbComp (Transcript s₂)) (x : S₁ × S₂) :
    ProbComp.eval (simSeqProd Sim₁ Sim₂ x) =
      (ProbComp.eval (Sim₁ x.1)).bind fun τ₁ =>
        (ProbComp.eval (Sim₂ x.2)).map fun τ₂ => Transcript.append s₁ s₂ τ₁ τ₂ :=
  eval_auxSimSeqProd (fun x₁ (_ : Unit) => Sim₁ x₁) (fun x₂ (_ : Unit) => Sim₂ x₂) x ()

/-- **Auxiliary-input HVZK of product composition (`Reduction.seqProd`)**: independent
auxiliary-input simulation preserves `AuxHVZK` with error `ε₁ x.1 z + ε₂ x.2 z`. -/
theorem Reduction.AuxHVZK.seqProd
    {R₁ : Reduction OracleSpec.empty OracleSpec.empty s₁ S₁ W₁ S₁' W₁'}
    {R₂ : Reduction OracleSpec.empty OracleSpec.empty s₂ S₂ W₂ S₂' W₂'}
    {relIn₁ : S₁ → W₁ → Prop} {relIn₂ : S₂ → W₂ → Prop}
    {Sim₁ : S₁ → Aux → ProbComp (Transcript s₁)} {Sim₂ : S₂ → Aux → ProbComp (Transcript s₂)}
    {ε₁ : S₁ → Aux → ℝ≥0∞} {ε₂ : S₂ → Aux → ℝ≥0∞}
    (h₁ : R₁.AuxHVZK relIn₁ Sim₁ ε₁) (h₂ : R₂.AuxHVZK relIn₂ Sim₂ ε₂) :
    (R₁.seqProd R₂).AuxHVZK (relProd relIn₁ relIn₂) (auxSimSeqProd Sim₁ Sim₂)
      (fun x z => ε₁ x.1 z + ε₂ x.2 z) := by
  rintro ⟨x₁, x₂⟩ ⟨w₁, w₂⟩ z ⟨hx₁, hx₂⟩
  rw [Reduction.honestTranscript_seqProd, eval_auxSimSeqProd]
  exact CloseTo.bind (h₁ x₁ w₁ z hx₁) fun τ₁ _ =>
    (h₂ x₂ w₂ z hx₂).map (Transcript.append s₁ s₂ τ₁)

/-- **Perfect auxiliary-input HVZK of product composition (`Reduction.seqProd`)**. -/
theorem Reduction.PerfectAuxHVZK.seqProd
    {R₁ : Reduction OracleSpec.empty OracleSpec.empty s₁ S₁ W₁ S₁' W₁'}
    {R₂ : Reduction OracleSpec.empty OracleSpec.empty s₂ S₂ W₂ S₂' W₂'}
    {relIn₁ : S₁ → W₁ → Prop} {relIn₂ : S₂ → W₂ → Prop}
    {Sim₁ : S₁ → Aux → ProbComp (Transcript s₁)} {Sim₂ : S₂ → Aux → ProbComp (Transcript s₂)}
    (h₁ : R₁.PerfectAuxHVZK relIn₁ Sim₁) (h₂ : R₂.PerfectAuxHVZK relIn₂ Sim₂) :
    (R₁.seqProd R₂).PerfectAuxHVZK (relProd relIn₁ relIn₂) (auxSimSeqProd Sim₁ Sim₂) := by
  rintro ⟨x₁, x₂⟩ ⟨w₁, w₂⟩ z ⟨hx₁, hx₂⟩
  rw [Reduction.honestTranscript_seqProd, eval_auxSimSeqProd, h₁ x₁ w₁ z hx₁, h₂ x₂ w₂ z hx₂]

/-- **HVZK of product composition (`Reduction.seqProd`)**: independent transcript simulation
preserves `HVZK` with the sum of the statistical errors. -/
theorem Reduction.HVZK.seqProd
    {R₁ : Reduction OracleSpec.empty OracleSpec.empty s₁ S₁ W₁ S₁' W₁'}
    {R₂ : Reduction OracleSpec.empty OracleSpec.empty s₂ S₂ W₂ S₂' W₂'}
    {relIn₁ : S₁ → W₁ → Prop} {relIn₂ : S₂ → W₂ → Prop}
    {Sim₁ : S₁ → ProbComp (Transcript s₁)} {Sim₂ : S₂ → ProbComp (Transcript s₂)}
    {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : R₁.HVZK relIn₁ Sim₁ ε₁) (h₂ : R₂.HVZK relIn₂ Sim₂ ε₂) :
    (R₁.seqProd R₂).HVZK (relProd relIn₁ relIn₂) (simSeqProd Sim₁ Sim₂) (ε₁ + ε₂) :=
  ((h₁.auxHVZK (Aux := Unit)).seqProd h₂.auxHVZK).hvzk () fun _ => le_rfl

/-- **Perfect HVZK of product composition (`Reduction.seqProd`)**. -/
theorem Reduction.PerfectHVZK.seqProd
    {R₁ : Reduction OracleSpec.empty OracleSpec.empty s₁ S₁ W₁ S₁' W₁'}
    {R₂ : Reduction OracleSpec.empty OracleSpec.empty s₂ S₂ W₂ S₂' W₂'}
    {relIn₁ : S₁ → W₁ → Prop} {relIn₂ : S₂ → W₂ → Prop}
    {Sim₁ : S₁ → ProbComp (Transcript s₁)} {Sim₂ : S₂ → ProbComp (Transcript s₂)}
    (h₁ : R₁.PerfectHVZK relIn₁ Sim₁) (h₂ : R₂.PerfectHVZK relIn₂ Sim₂) :
    (R₁.seqProd R₂).PerfectHVZK (relProd relIn₁ relIn₂) (simSeqProd Sim₁ Sim₂) :=
  ((h₁.perfectAuxHVZK (Aux := Unit)).seqProd h₂.perfectAuxHVZK).perfectHVZK ()

end Cslib.Interactive
