/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sigma
public import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Cases

/-!
# Dependent-fiber captured-input bind for strict PPT and oracle PPT programs

When a probabilistic or oracle program outputs a value in a fiber `β a` whose encoding `encB a`
depends on the caller's input `a : α`, pairing the input with the output produces a dependent pair
`Σ a, β a` encoded by `encSigma encA encB`. The combinators here are the dependent-fiber companions
to `IsPPTOn.bind_with` and `IsOraclePPTOn.bind_with`, together with optional-fiber branch binds.

## Main results

* `Cslib.Probability.IsPPTOn.dbind`: dependent-fiber captured-input bind for closed strict PPT
  programs.
* `Cslib.Probability.IsOraclePPTOn.dbind`: dependent-fiber captured-input bind for strict oracle
  PPT programs.
* `Cslib.Probability.IsOraclePPTOn.dsample`: sample a dependent-fiber closed strict PPT program
  inside a strict oracle PPT program.
* `Cslib.Probability.IsPPTOn.dbind_option`: branch on a dependent-fiber optional closed strict PPT
  program while retaining the caller's input.
* `Cslib.Probability.IsOraclePPTOn.dsample_option`: sample and branch on a dependent-fiber optional
  closed strict PPT program inside a strict oracle PPT program.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

/-- Dependent-fiber captured-input bind for closed strict PPT programs. -/
theorem IsPPTOn.dbind {α γ : Type} {β : α → Type}
    {encA : α ↪ List Bool} {encB : ∀ a, β a ↪ List Bool} {encC : γ ↪ List Bool}
    {first : ∀ a, ProbComp (β a)} {second : ∀ a, β a → ProbComp γ}
    (hfirst : IsPPTOn encA encBits (fun a => encB a <$> first a))
    (hsecond : ComputableInPolyTime (Sigma.fst (β := β)) (encSigma encA encB) encA →
      ComputableInPolyTime (fun x : Σ a, β a => encB x.1 x.2) (encSigma encA encB) encBits →
      IsPPTOn (encSigma encA encB) encC (fun x => second x.1 x.2)) :
    IsPPTOn encA encC (fun a => first a >>= second a) := by
  have hpair : IsPPTOn encA (encSigma encA encB)
      (fun a => (⟨a, ·⟩ : β a → Sigma β) <$> first a) := by
    refine hfirst.keep_input.congr_enc id (fun _ => rfl) fun a => ?_
    simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, encSigma_apply, encProd_apply,
      encBits_apply, id_eq]
  refine (hpair.bind (hsecond (ComputableInPolyTime.sigmaFst encA encB)
    ComputableInPolyTime.sigmaSnd)).congr fun a => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
  rfl

/-- Dependent-fiber captured-input bind for strict oracle PPT programs. -/
theorem IsOraclePPTOn.dbind {Op α γ : Type} [DecidableEq Op] {β : α → Type}
    {encA : α ↪ List Bool} {encB : ∀ a, β a ↪ List Bool} {encC : γ ↪ List Bool}
    {first : ∀ a, FunctionOracleComp Op (β a)} {second : ∀ a, β a → FunctionOracleComp Op γ}
    (hfirst : IsOraclePPTOn encA encBits (fun a => encB a <$> first a))
    (hsecond : ComputableInPolyTime (Sigma.fst (β := β)) (encSigma encA encB) encA →
      ComputableInPolyTime (fun x : Σ a, β a => encB x.1 x.2) (encSigma encA encB) encBits →
      IsOraclePPTOn (encSigma encA encB) encC (fun x => second x.1 x.2)) :
    IsOraclePPTOn encA encC (fun a => first a >>= second a) := by
  have hpair : IsOraclePPTOn encA (encSigma encA encB)
      (fun a => (⟨a, ·⟩ : β a → Sigma β) <$> first a) := by
    refine hfirst.keep_input.congr_enc id (fun _ => rfl) fun a State oracle s => ?_
    simp only [ProbOracleComp.runWith_map, PMF.map_comp]
    congr 1
  refine (hpair.bind (hsecond (ComputableInPolyTime.sigmaFst encA encB)
    ComputableInPolyTime.sigmaSnd)).congr fun a State oracle s => ?_
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, PMF.bind_map]
  rfl

/-- Sample a dependent-fiber closed strict PPT program and bind into a strict oracle PPT
continuation. -/
theorem IsOraclePPTOn.dsample {Op α γ : Type} [DecidableEq Op] {β : α → Type}
    {encA : α ↪ List Bool} {encB : ∀ a, β a ↪ List Bool} {encC : γ ↪ List Bool}
    {first : ∀ a, ProbComp (β a)} {second : ∀ a, β a → FunctionOracleComp Op γ}
    (hfirst : IsPPTOn encA encBits (fun a => encB a <$> first a))
    (hsecond : ComputableInPolyTime (Sigma.fst (β := β)) (encSigma encA encB) encA →
      ComputableInPolyTime (fun x : Σ a, β a => encB x.1 x.2) (encSigma encA encB) encBits →
      IsOraclePPTOn (encSigma encA encB) encC (fun x => second x.1 x.2)) :
    IsOraclePPTOn encA encC (fun a => ProbOracleComp.sample (first a) >>= second a) :=
  IsOraclePPTOn.dbind
    (by
      have : Finite Op := (hsecond (ComputableInPolyTime.sigmaFst encA encB)
        ComputableInPolyTime.sigmaSnd).finite_operations
      simpa only [ProbOracleComp.sample_map] using hfirst.isOraclePPTOn (Operation := Op))
    hsecond

/-- Branch on a dependent-fiber optional closed strict PPT program, retaining the caller's input. -/
theorem IsPPTOn.dbind_option {α γ : Type} {β : α → Type}
    {encA : α ↪ List Bool} {encB : ∀ a, β a ↪ List Bool} {encC : γ ↪ List Bool}
    {first : ∀ a, ProbComp (Option (β a))}
    {onNone : α → ProbComp γ} {onSome : ∀ a, β a → ProbComp γ}
    (hfirst : IsPPTOn encA encBits (fun a => encSilentOption (encB a) <$> first a))
    (hnone : IsPPTOn encA encC onNone)
    (hsome : ComputableInPolyTime (Sigma.fst (β := β)) (encSigma encA encB) encA →
      ComputableInPolyTime (fun x : Σ a, β a => encB x.1 x.2) (encSigma encA encB) encBits →
      IsPPTOn (encSigma encA encB) encC (fun x => onSome x.1 x.2)) :
    IsPPTOn encA encC (fun a => do
      match ← first a with
      | none => onNone a
      | some b => onSome a b) := by
  refine IsPPTOn.dbind hfirst fun hfst _ => ?_
  have hmatch : IsPPTOn (encSigma encA (fun a => encSilentOption (encB a))) encC
      (fun x => (sigmaOptionToOptionSigma x).elim (onNone x.1) (fun z => onSome z.1 z.2)) :=
    IsPPTOn.optionElim
      ComputableInPolyTime.sigmaOptionToOptionSigma
      (hnone.preprocess hfst)
      ((hsome (ComputableInPolyTime.sigmaFst encA encB) ComputableInPolyTime.sigmaSnd).preprocess
        (ComputableInPolyTime.snd _ _))
  exact hmatch.congr fun ⟨_, o⟩ => by cases o <;> rfl

/-- Sample and branch on a dependent-fiber optional closed strict PPT program inside a strict
oracle PPT program, retaining the caller's input. -/
theorem IsOraclePPTOn.dsample_option {Op α γ : Type} [DecidableEq Op]
    {β : α → Type} {encA : α ↪ List Bool} {encB : ∀ a, β a ↪ List Bool} {encC : γ ↪ List Bool}
    {first : ∀ a, ProbComp (Option (β a))}
    {onNone : α → FunctionOracleComp Op γ} {onSome : ∀ a, β a → FunctionOracleComp Op γ}
    (hfirst : IsPPTOn encA encBits (fun a => encSilentOption (encB a) <$> first a))
    (hnone : IsOraclePPTOn encA encC onNone)
    (hsome : ComputableInPolyTime (Sigma.fst (β := β)) (encSigma encA encB) encA →
      ComputableInPolyTime (fun x : Σ a, β a => encB x.1 x.2) (encSigma encA encB) encBits →
      IsOraclePPTOn (encSigma encA encB) encC (fun x => onSome x.1 x.2)) :
    IsOraclePPTOn encA encC (fun a => do
      match ← ProbOracleComp.sample (first a) with
      | none => onNone a
      | some b => onSome a b) := by
  refine IsOraclePPTOn.dsample hfirst fun hfst _ => ?_
  have hmatch : IsOraclePPTOn (encSigma encA (fun a => encSilentOption (encB a))) encC
      (fun x => (sigmaOptionToOptionSigma x).elim (onNone x.1) (fun z => onSome z.1 z.2)) :=
    IsOraclePPTOn.optionElim
      ComputableInPolyTime.sigmaOptionToOptionSigma
      (hnone.preprocess hfst)
      ((hsome (ComputableInPolyTime.sigmaFst encA encB) ComputableInPolyTime.sigmaSnd).preprocess
        (ComputableInPolyTime.snd _ _))
  exact hmatch.congr fun ⟨_, o⟩ _ _ _ => by cases o <;> rfl

end Cslib.Probability
