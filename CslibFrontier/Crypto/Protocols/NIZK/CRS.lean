/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.TwoStage
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Common-reference-string non-interactive zero-knowledge proofs

A CRS-model non-interactive zero-knowledge proof system (NIZK) for statements `X` with witnesses
`W` has an honest reference-string generator `setup`, a prover `prove crs x w`, a deterministic
verifier `verify crs x π`, and a simulator pair: `simSetup` outputs a reference string with a
trapdoor and `simProve crs trap x` proves without a witness. This is the interface used by the
Naor–Yung double-encryption paradigm [NaorYung1990] (1995 journal manuscript §3.3, printed
pp. 12–13), with the single-theorem adaptive zero-knowledge and adaptive soundness games of the
efficient adaptive single-theorem NIZK proof systems of [Sahai1999] (MIT author PDF §2,
Definitions 2.1 and 2.2, PDF p. 3), together with reference-string indistinguishability.

Zero knowledge is the advantage of a two-stage distinguisher (`Cslib.Crypto.TwoStage`): it chooses
a statement and witness from the reference string, then guesses from the proof. The real game uses
`setup` and `prove`; the simulated game uses `simSetup` and `simProve`. Reference-string
indistinguishability compares `setup` with the reference-string marginal of `simSetup` through
`Cslib.Crypto.distAdvantage`. Adaptive soundness is the probability that a prover, given an honest
reference string, outputs a false statement with an accepting proof.

The word-level family `WordCRSNIZK` fixes all types to bit strings and indexes the scheme by the
security parameter. Its asymptotic notions quantify over uniform strict PPT adversaries, and `IsZK`
also requires both simulator algorithms (`simSetup` and `simProve`) to be uniform strict PPT. Zero
knowledge implies reference-string indistinguishability whenever true statements can be sampled
with witnesses: the distinguisher submits a sampled statement and ignores the proof
(`Cslib.Crypto.Protocols.WordCRSNIZK.IsZK.isCRSIndist`).

Unlike `Cslib.Complexity.CRSProtocol`, which models a uniformly random common string and
statistical zero knowledge for complexity classes, this interface has a trapdoor simulator and
computational security games.

## Main definitions

* `Cslib.Crypto.Protocols.CRSNIZK`: a CRS-model NIZK with simulator.
* `Cslib.Crypto.Protocols.CRSNIZK.Complete`, `Cslib.Crypto.Protocols.CRSNIZK.zkAdvantage`,
  `Cslib.Crypto.Protocols.CRSNIZK.soundnessExperiment`: perfect completeness, the adaptive
  single-theorem zero-knowledge advantage, and the adaptive soundness experiment.
* `Cslib.Crypto.Protocols.WordCRSNIZK`, `Cslib.Crypto.Protocols.WordCRSNIZK.IsPPT`,
  `Cslib.Crypto.Protocols.WordCRSNIZK.IsZK`, `Cslib.Crypto.Protocols.WordCRSNIZK.IsCRSIndist`,
  `Cslib.Crypto.Protocols.WordCRSNIZK.IsSound`: word-level families and their asymptotic security.

## Main results

* `Cslib.Crypto.Protocols.WordCRSNIZK.IsZK.isCRSIndist`: zero knowledge implies reference-string
  indistinguishability for relations with a uniform strict PPT sampler of true statements.

## References

* [M. Naor and M. Yung, *Public-key cryptosystems provably secure against chosen ciphertext
  attacks*][NaorYung1990] (STOC '90; 1995 journal manuscript §3.3, printed pp. 12–13).
* [A. Sahai, *Non-malleable non-interactive zero knowledge and adaptive chosen-ciphertext
  security*][Sahai1999] (FOCS '99; MIT author PDF §2, Definitions 2.1–2.2, PDF p. 3).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- A CRS-model non-interactive zero-knowledge proof system with reference strings `CRS`,
simulation trapdoors `Trap`, statements `X`, witnesses `W` and proofs `Pi`. -/
structure CRSNIZK (CRS Trap X W Pi : Type) where
  /-- Honest reference-string generation. -/
  setup : ProbComp CRS
  /-- The prover on reference string `crs`, statement `x` and witness `w`. -/
  prove : CRS → X → W → ProbComp Pi
  /-- The deterministic verifier on reference string `crs`, statement `x` and proof `π`. -/
  verify : CRS → X → Pi → Bool
  /-- Simulated reference-string generation, with a trapdoor. -/
  simSetup : ProbComp (CRS × Trap)
  /-- The witness-free proof simulator on reference string `crs`, trapdoor `trap` and statement
  `x`. -/
  simProve : CRS → Trap → X → ProbComp Pi

namespace CRSNIZK

variable {CRS Trap X W Pi σ : Type}

/-- Perfect completeness for the relation `Rel w x`: every honest proof of a true statement under
an honest reference string is accepted. -/
def Complete (N : CRSNIZK CRS Trap X W Pi) (Rel : W → X → Prop) : Prop :=
  ∀ crs ∈ (ProbComp.eval N.setup).support, ∀ x w, Rel w x →
    ∀ π ∈ (ProbComp.eval (N.prove crs x w)).support, N.verify crs x π = true

/-- A zero-knowledge distinguisher is valid for `Rel` when every statement and witness it chooses
satisfy `Rel`. -/
def ValidZKAdversary (Rel : W → X → Prop) (D : TwoStage CRS (X × W) Pi Bool σ) : Prop :=
  ∀ crs x w st, ((x, w), st) ∈ (ProbComp.eval (D.choose crs)).support → Rel w x

/-- The real single-theorem adaptive zero-knowledge experiment: an honest reference string and an
honest proof of the chosen statement. -/
def zkRealExperiment (N : CRSNIZK CRS Trap X W Pi) (D : TwoStage CRS (X × W) Pi Bool σ) :
    Experiment := do
  let crs ← N.setup
  let ((x, w), st) ← D.choose crs
  let π ← N.prove crs x w
  D.guess st π

/-- The simulated single-theorem adaptive zero-knowledge experiment: a simulated reference string
and a simulated proof of the chosen statement. -/
def zkSimExperiment (N : CRSNIZK CRS Trap X W Pi) (D : TwoStage CRS (X × W) Pi Bool σ) :
    Experiment := do
  let (crs, trap) ← N.simSetup
  let ((x, _), st) ← D.choose crs
  let π ← N.simProve crs trap x
  D.guess st π

/-- The single-theorem adaptive zero-knowledge advantage of `D`. -/
noncomputable def zkAdvantage (N : CRSNIZK CRS Trap X W Pi)
    (D : TwoStage CRS (X × W) Pi Bool σ) : ℝ≥0 :=
  Experiment.advantage (N.zkRealExperiment D) (N.zkSimExperiment D)

/-- The advantage of `D` in distinguishing honest reference strings from simulated ones. -/
noncomputable def crsAdvantage (N : CRSNIZK CRS Trap X W Pi) (D : CRS → Experiment) : ℝ≥0 :=
  distAdvantage N.setup (Prod.fst <$> N.simSetup) D

open Classical in
/-- The adaptive soundness experiment: given an honest reference string, the prover `B` wins when
it outputs a statement outside the language of `Rel` with an accepting proof. -/
noncomputable def soundnessExperiment (N : CRSNIZK CRS Trap X W Pi) (Rel : W → X → Prop)
    (B : CRS → ProbComp (Option (X × Pi))) : Experiment := do
  let crs ← N.setup
  let out ← B crs
  return match out with
    | none => false
    | some (x, π) => N.verify crs x π && decide (¬∃ w, Rel w x)

end CRSNIZK

/-- A word-level CRS-model NIZK family: at each security parameter, a `CRSNIZK` over bit
strings. -/
abbrev WordCRSNIZK : Type :=
  ℕ → CRSNIZK (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)

namespace WordCRSNIZK

/-- The framed input `(1ⁿ, crs, x, y)` of the prover, verifier and simulator: `1ⁿ` (in unary),
`crs` and `x` are framed with `Cslib.Encoding.delimit`, and `y` (`w`, `π` or `trap`) sits unframed
at the tail via right-nested `encProd`. -/
abbrev encCallInput : ℕ × List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBits encBits))

/-- A word-level NIZK family is efficient when its algorithms are uniform strict PPT and its
verifier is polynomial-time. -/
structure IsPPT (N : WordCRSNIZK) : Prop where
  /-- Honest setup is uniform strict PPT. -/
  setup : IsPPTOn encUnary encBits fun n => (N n).setup
  /-- The prover is uniform strict PPT on `(1ⁿ, crs, x, w)`. -/
  prove : IsPPTOn encCallInput encBits fun (n, crs, x, w) => (N n).prove crs x w
  /-- The verifier is polynomial-time on `(1ⁿ, crs, x, π)`. -/
  verify : ComputableInPolyTime (fun (n, crs, x, π) => (N n).verify crs x π) encCallInput encBool
  /-- Simulated setup is uniform strict PPT. -/
  simSetup : IsPPTOn encUnary (encProd encBits encBits) fun n => (N n).simSetup
  /-- The simulator is uniform strict PPT on `(1ⁿ, crs, trap, x)`. -/
  simProve : IsPPTOn encCallInput encBits fun (n, crs, trap, x) => (N n).simProve crs trap x

/-- Perfect completeness of every member of the family for the relation family `Rel n w x`. -/
def Complete (N : WordCRSNIZK) (Rel : ℕ → List Bool → List Bool → Prop) : Prop :=
  ∀ n, (N n).Complete (Rel n)

open scoped Classical in
/-- Adaptive single-theorem zero knowledge for `Rel` ([Sahai1999], MIT author PDF §2,
Definition 2.2, PDF p. 3): both simulator algorithms `simSetup` and `simProve` are uniform strict
PPT, and every valid uniform strict PPT two-stage distinguisher, which sees the reference string,
chooses a true statement with a witness and receives one proof, has negligible advantage between the
honest and simulated games. Differs from Definition 2.2 in quantifying over uniform strict PPT
machines (`IsPPTOn` and `TwoStage.IsPPT`) rather than non-uniform polynomial-time circuits, and in
passing `crs` explicitly to `simProve`. Score an invalid chooser as zero at that parameter
only. In particular, an empty relation at one length cannot hide leakage at other lengths. -/
def IsZK (N : WordCRSNIZK) (Rel : ℕ → List Bool → List Bool → Prop) : Prop :=
  IsPPTOn encUnary (encProd encBits encBits) (fun n => (N n).simSetup) ∧
    IsPPTOn encCallInput encBits (fun (n, crs, trap, x) => (N n).simProve crs trap x) ∧
    ∀ D : ℕ → TwoStage (List Bool) (List Bool × List Bool) (List Bool) Bool (List Bool),
      TwoStage.IsPPT encBits (encProd encBits encBits) encBits encBool encBits D →
      Negligible fun n =>
        if CRSNIZK.ValidZKAdversary (Rel n) (D n) then (N n).zkAdvantage (D n) else 0

/-- Eventually valid distinguishers have negligible unguarded advantage. -/
theorem IsZK.negligible_of_eventually_valid {N : WordCRSNIZK}
    {Rel : ℕ → List Bool → List Bool → Prop} (hZK : N.IsZK Rel)
    (D : ℕ → TwoStage (List Bool) (List Bool × List Bool) (List Bool) Bool (List Bool))
    (hD : TwoStage.IsPPT encBits (encProd encBits encBits) encBits encBool encBits D)
    (hv : Filter.Eventually (fun n => CRSNIZK.ValidZKAdversary (Rel n) (D n)) Filter.atTop) :
    Negligible fun n => (N n).zkAdvantage (D n) :=
  (hZK.2.2 D hD).congr' (hv.mono fun _ hn => by simp [hn])

/-- Reference-string indistinguishability: every uniform strict PPT distinguisher has negligible
advantage between honest and simulated reference strings. -/
def IsCRSIndist (N : WordCRSNIZK) : Prop :=
  ∀ D : ℕ → List Bool → Experiment,
    IsPPTOn (encProd encUnary encBits) encBool (fun (n, crs) => D n crs) →
    Negligible fun n => (N n).crsAdvantage (D n)

/-- Adaptive soundness for `Rel` ([Sahai1999], MIT author PDF §2, Definition 2.1, PDF p. 3): every
uniform strict PPT prover that sees an honest reference string outputs a false statement with an
accepting proof with negligible probability. Differs from Definition 2.1 in drawing `crs` from
`setup` rather than uniformly from `{0, 1}^{f(k)}`, and in quantifying over uniform strict PPT
provers (`IsPPTOn`) rather than arbitrary provers. -/
def IsSound (N : WordCRSNIZK) (Rel : ℕ → List Bool → List Bool → Prop) : Prop :=
  ∀ B : ℕ → List Bool → ProbComp (Option (List Bool × List Bool)),
    IsPPTOn (encProd encUnary encBits) (encSilentOption (encProd encBits encBits))
      (fun (n, crs) => B n crs) →
    Negligible fun n => Experiment.succProbability ((N n).soundnessExperiment (Rel n) (B n))

/-- **Zero knowledge implies reference-string indistinguishability** for a relation whose true
statements have a uniform strict PPT sampler `S` of statement–witness pairs: a reference-string
distinguisher becomes a zero-knowledge distinguisher that submits a sampled pair and ignores the
proof, with the same advantage. -/
theorem IsZK.isCRSIndist {N : WordCRSNIZK} {Rel : ℕ → List Bool → List Bool → Prop}
    (hZK : N.IsZK Rel) (S : ℕ → ProbComp (List Bool × List Bool))
    (hS : IsPPTOn encUnary (encProd encBits encBits) S)
    (hRel : ∀ n, ∀ p ∈ (ProbComp.eval (S n)).support, Rel n p.2 p.1) : N.IsCRSIndist := by
  intro D hD
  let Z : ℕ → TwoStage (List Bool) (List Bool × List Bool) (List Bool) Bool (List Bool) :=
    fun n => { choose := fun crs => (fun p => (p, crs)) <$> S n, guess := fun crs _ => D n crs }
  have hZ : TwoStage.IsPPT encBits (encProd encBits encBits) encBits encBool encBits Z :=
    ⟨by realize_ppt [Z], by realize_ppt [Z]⟩
  have hvalid : ∀ n, CRSNIZK.ValidZKAdversary (Rel n) (Z n) := by
    intro n crs x w st h
    supp_cases h [Z] with ⟨p, hp, rfl, -⟩
    exact hRel n _ hp
  refine (hZK.negligible_of_eventually_valid Z hZ
    (Filter.Eventually.of_forall hvalid)).congr fun n => ?_
  simp only [CRSNIZK.zkAdvantage, CRSNIZK.crsAdvantage, distAdvantage, Experiment.advantage,
    CRSNIZK.zkRealExperiment, CRSNIZK.zkSimExperiment, Z, pmf_norm, PMF.bind_const]

end WordCRSNIZK

end Cslib.Crypto.Protocols
