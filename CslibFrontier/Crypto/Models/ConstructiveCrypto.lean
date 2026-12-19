/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SSP.Basic
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Constructive Cryptography infrastructure and call-bounded UC adapters

Original library infrastructure and intermediate steps inspired by U. Maurer and R. Renner,
*Abstract Cryptography* (ICS 2011) and U. Maurer, *Constructive Cryptography* (TOSCA 2011), built
over `Cslib.Crypto.Protocols.UC.Machine`, `Cslib.Crypto.Protocols.SSP.par`, and `Cslib.Crypto.Game`
(not registered cited endpoints).

## Model and scope

* `ConstructsWith 𝒟 𝒮 π R S ε` models the single concrete two-interface fixed-parameter
  indistinguishability clause (`∃ σ, 𝒮 σ ∧ ∀ D, 𝒟 D → distAdvantage D (π.attachLeft R)
  (σ.attachRight S) ≤ ε`) in pure `ℝ≥0` via `Game.advantage`, without a separate honest-only
  (`⊥`-filtered) availability clause, asymptotic security-parameter family, or running-time model.
* The UC comparison in `UCBridge` targets only this library's call-bounded, computationally
  unbounded, static-corruption, fixed-`n`-party statistical relations `UC.EmulatesWithin` and
  `UC.EmulatesDummyWithin`, not computational strict-PPT `UC.Computational.Realizes` or
  `UC.Computational.EmulatesOn`. Forward steps (`ucEmulatesWithin_to_ccConstructs`,
  `ucEmulatesDummyWithin_to_ccConstructs`) instantiate pointwise `ConstructsWith` witnesses at fixed
  `(pZ, C, κ)` with honest converter `Converter.id`, while reverse transfers
  (`emulatesDummyWithin_of_routed_distAdvantage_le`, `emulatesWithin_of_routed_distAdvantage_le`)
  consume an explicit uniform call-bounded converter family and routed `distAdvantage` bound rather
  than `ConstructsWith`.
* Query-budget preservation lemmas for serial/parallel CC combinators on `ucDistClass`/`ucSimClass`,
  computational strict-PPT CC/UC bridges, and honest-only availability clauses are tracked in
  #18300.

## Main definitions and results

* Core algebra: `Resource`, `Converter`, `Distinguisher`, `distAdvantage`, `ConstructsWith`,
  `Constructs`, `distAdvantage_{self,comm,le_one,triangle,eq_zero_of_exec_eq}`,
  `exec_attachLeft_attachRight`, `ConstructsWith.{refl,comp_serial,comp_parallel}`,
  `Constructs.{refl,comp_serial,comp_parallel}`.
* Call-bounded statistical UC adapters: `ucRoutedProtoToResource`, `ucAdvToConverter`,
  `ucProtoToResource`, `ucEnvToDist`, `ucDistClass`, `ucSimClass`,
  `ucEmulatesWithin_to_ccConstructs`, `ucEmulatesDummyWithin_to_ccConstructs`,
  `ccResourceToUCProto`, `ccConverterToUCAdv`, `emulatesDummyWithin_of_routed_distAdvantage_le`,
  `emulatesWithin_of_routed_distAdvantage_le`.
* Concrete instantiation and negative witnesses: `otp_exec_eq`, `otp_constructs_confChannel`,
  `nonSimulatable_resource_advantage_one`, `not_constructs_deadChannel`,
  `plaintextChannel_eavesdrop_advantage_ge`, `plaintextChannel_not_constructs_confChannel`.
-/

public section

namespace Cslib.Crypto.Models.ConstructiveCrypto

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open OracleComp (sumHandler)
open scoped NNReal

/-! ### Private machine-simulation helpers -/

section Helpers

variable {ιI ιE ιE₁ ιE₂ ιL ιR ιK : Type}
  {I : ιI → Type} {E : ιE → Type} {E₁ : ιE₁ → Type} {E₂ : ιE₂ → Type}
  {L : ιL → Type} {R : ιR → Type} {K : ιK → Type} {α : Type}

private theorem sample_closeProgram_eq_self (p : ProbOracleComp OracleSpec.empty α) :
    ProbOracleComp.sample (UC.Machine.closeProgram p) = p :=
  (UC.Machine.simulate_closed ProbOracleComp.query p).symm.trans
    (ProbOracleComp.simulate_query_self p)

private theorem liftLeftProgram_eq_simulate (R : ιR → Type) (p : ProbOracleComp L α) :
    UC.Machine.liftLeftProgram R p =
      ProbOracleComp.simulate (fun q => ProbOracleComp.query (spec := L ⊕ₒ R) (.inl q)) p := by
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret, UC.Machine.liftLeftProgram]
  exact congrArg (fun h => OracleComp.interpret h p) (funext fun q => by
    rcases q with n | q <;> simp only [sumHandler, ProbOracleComp.sample_unifFin])

private theorem runFrom_simulate_same (M₁ : UC.Machine I E₁) (M₂ : UC.Machine I E₂)
    (φ : M₂.State → M₁.State) (σ : (q : ιE₂) → ProbOracleComp E₁ (E₂ q))
    (h : ∀ q s, M₁.runFrom (σ q) (φ s) = Prod.map _root_.id φ <$> (M₂.handle q).run s)
    (prog : ProbOracleComp E₂ α) (s : M₂.State) :
    M₁.runFrom (ProbOracleComp.simulate σ prog) (φ s) =
      Prod.map _root_.id φ <$> M₂.runFrom prog s := by
  simpa only [ProbOracleComp.simulate_query_self] using
    UC.Machine.runFrom_simulate_left M₁ M₂ φ σ ProbOracleComp.query
      (fun q s => by rw [ProbOracleComp.simulate_query_self]; exact h q s) prog s

private theorem runFrom_simulate_const (M : UC.Machine I E₁) (s : M.State)
    (σ : (q : ιK) → ProbOracleComp E₁ (K q)) (τ : (q : ιK) → ProbOracleComp I (K q))
    (hstep : ∀ q, M.runFrom (σ q) s = (fun a => (a, s)) <$> τ q)
    (prog : ProbOracleComp K α) :
    M.runFrom (ProbOracleComp.simulate σ prog) s =
      (fun a => (a, s)) <$> ProbOracleComp.simulate τ prog := by
  have h := UC.Machine.runFrom_simulate_left M (UC.Machine.id K) (fun _ => s) σ τ
    (fun q _ => by
      change M.runFrom (σ q) s = Prod.map _root_.id (fun _ => s) <$>
        ProbOracleComp.simulate τ ((fun a => (a, PUnit.unit)) <$> ProbOracleComp.query q)
      rw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, Functor.map_map, hstep q]
      rfl) prog PUnit.unit
  erw [UC.Machine.runFrom_id, ProbOracleComp.simulate_map, Functor.map_map] at h
  exact h

private theorem runFrom_forward_query {S : Type} (M : UC.Machine I E) (q : ιE) (s' : S)
    (s : M.State) :
    Equiv.prodAssoc _ _ _ <$> M.runFrom ((StateT.lift (ProbOracleComp.query q)).run s') s =
      (fun p => (p.1, (s', p.2))) <$> (M.handle q).run s := by
  rw [StateT.run_lift, bind_pure_comp, UC.Machine.runFrom_map, UC.Machine.runFrom_query,
    Functor.map_map]
  rfl

private theorem runFrom_closed_side {S' : Type} (M : UC.Machine OracleSpec.empty E)
    (p : ProbOracleComp OracleSpec.empty (α × S')) (s : M.State) :
    Equiv.prodAssoc _ _ _ <$> M.runFrom (ProbOracleComp.sample (UC.Machine.closeProgram p)) s =
      (fun x => (x.1, (x.2, s))) <$> p := by
  rw [UC.Machine.runFrom_sample, Functor.map_map]
  conv_rhs => rw [← sample_closeProgram_eq_self p]
  rfl

private theorem runFrom_query_lift (M : UC.Machine I E) (q : ιE) (s : M.State)
    (p : ProbOracleComp I (E q)) (h : (M.handle q).run s = (StateT.lift p).run s) :
    M.runFrom (ProbOracleComp.query q) s = (fun a => (a, s)) <$> p :=
  (UC.Machine.runFrom_query M q s).trans
    (h.trans ((StateT.run_lift p s).trans (bind_pure_comp _ _)))

private theorem runFrom_par_step {ιI₁ ιI₂ : Type} {I₁ : ιI₁ → Type} {I₂ : ιI₂ → Type}
    {S₁ S₂ T₁ β : Type} (M : UC.Machine OracleSpec.empty E₁)
    (M₂ : UC.Machine OracleSpec.empty (I₁ ⊕ₒ I₂))
    (φ : M.State → M₂.State) (σ : (q : ιE₁) → ProbOracleComp (I₁ ⊕ₒ I₂) (E₁ q))
    (h : ∀ q s, M₂.runFrom (σ q) (φ s) = Prod.map _root_.id φ <$> (M.handle q).run s)
    (g : β × S₁ → β × S₂) (k : β × (S₁ × M.State) → β × T₁) (f : T₁ → S₂ × M₂.State)
    (hcomm : ∀ b s₁ s',
      ((g (b, s₁)).1, ((g (b, s₁)).2, φ s')) = Prod.map _root_.id f (k (b, (s₁, s'))))
    {prog' : ProbOracleComp (I₁ ⊕ₒ I₂) (β × S₁)} {prog : ProbOracleComp E₁ (β × S₁)}
    (hlift : prog' = ProbOracleComp.simulate σ prog) (s : M.State) :
    Equiv.prodAssoc _ _ _ <$> M₂.runFrom (g <$> prog') (φ s) =
      Prod.map _root_.id f <$> (k <$> (Equiv.prodAssoc _ _ _ <$> M.runFrom prog s)) := by
  rw [hlift, UC.Machine.runFrom_map, runFrom_simulate_same M₂ M φ σ h prog s, Functor.map_map,
    Functor.map_map, Functor.map_map, Functor.map_map]
  exact congrArg (· <$> M.runFrom prog s) (funext fun ⟨⟨b, s₁⟩, s'⟩ => hcomm b s₁ s')

private theorem eval_run_eq_bind_fst (M : UC.Machine OracleSpec.empty E) {γ : Type}
    (μ : PMF γ) (g : γ → M.State) (hinit : M.init.eval = μ.bind (fun k => PMF.pure (g k)))
    (p : ProbOracleComp E α) :
    (M.run p).eval = μ.bind fun k => (UC.Machine.closeEval (M.runFrom p (g k))).map Prod.fst := by
  rw [UC.Machine.eval_run_eq_bind_closeEval, hinit, PMF.bind_bind]
  exact congrArg (PMF.bind μ) (funext fun _ => PMF.pure_bind _ _)

end Helpers

/-! ### Core Constructive Cryptography objects and algebra -/

/-- A probabilistic interactive resource exporting the oracle interface `E`. -/
structure Resource {ιE : Type} (E : ιE → Type) : Type 1 where
  /-- The underlying closed interactive machine implementing the resource. -/
  machine : UC.Machine OracleSpec.empty E
/-- An interface-transforming converter importing `I` and exporting `E`. -/
structure Converter {ιI ιE : Type} (I : ιI → Type) (E : ιE → Type) : Type 1 where
  /-- The underlying interactive machine translating queries of `E` into calls to `I`. -/
  machine : UC.Machine I E
/-- A probabilistic interactive distinguisher interacting with `E` and outputting a decision bit. -/
structure Distinguisher {ιE : Type} (E : ιE → Type) : Type where
  /-- The interactive oracle program run by the distinguisher. -/
  program : ProbOracleComp E Bool

section CoreAlgebra

variable {ιI ιJ ιE ι₁ ι₂ ιI₁ ιI₂ ιE₁ ιE₂ : Type}
  {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type} {E₁ : ι₁ → Type} {E₂ : ι₂ → Type}
  {I₁ : ιI₁ → Type} {I₂ : ιI₂ → Type} {O₁ : ιE₁ → Type} {O₂ : ιE₂ → Type}

/-- The identity converter forwarding every query of `E` unchanged. -/
@[expose] def Converter.id (E : ιE → Type) : Converter E E := ⟨UC.Machine.id E⟩
/-- Sequential composition `π₂.comp π₁`: answers `E` by running `π₂` on top of `π₁`. -/
@[expose] def Converter.comp (π₂ : Converter J E) (π₁ : Converter I J) : Converter I E :=
  ⟨π₂.machine.comp π₁.machine⟩
/-- Attach converter `π : Converter I E` to resource `R : Resource I`. -/
@[expose] def Converter.attach (π : Converter I E) (R : Resource I) : Resource E :=
  ⟨π.machine.comp R.machine⟩

/-- Parallel composition of two independent resources `R₁` and `R₂` over `E₁ ⊕ₒ E₂`. -/
@[expose] def Resource.par (R₁ : Resource E₁) (R₂ : Resource E₂) : Resource (E₁ ⊕ₒ E₂) :=
  ⟨SSP.par R₁.machine R₂.machine⟩
/-- Parallel composition of two independent converters `π₁` and `π₂` over `I₁ ⊕ₒ I₂`. -/
@[expose] def Converter.par (π₁ : Converter I₁ O₁) (π₂ : Converter I₂ O₂) :
    Converter (I₁ ⊕ₒ I₂) (O₁ ⊕ₒ O₂) :=
  ⟨{ State := π₁.machine.State × π₂.machine.State
     init := π₁.machine.init >>= fun s₁ => π₂.machine.init >>= fun s₂ => pure (s₁, s₂)
     handle
       | .inl q₁ => fun s => (fun p => (p.1, (p.2, s.2))) <$>
           UC.Machine.liftLeftProgram I₂ ((π₁.machine.handle q₁).run s.1)
       | .inr q₂ => fun s => (fun p => (p.1, (s.1, p.2))) <$>
           UC.Machine.liftRightProgram I₁ ((π₂.machine.handle q₂).run s.2) }⟩
/-- Converter attaching an independent side resource `R₂` on the right of interface `E₁`. -/
@[expose] def Converter.withRight (E₁ : ι₁ → Type) (R₂ : Resource E₂) :
    Converter E₁ (E₁ ⊕ₒ E₂) :=
  ⟨{ State := R₂.machine.State, init := R₂.machine.init
     handle | .inl q₁ => StateT.lift (ProbOracleComp.query (spec := E₁) q₁)
            | .inr q₂ => fun s₂ =>
                ProbOracleComp.sample (UC.Machine.closeProgram ((R₂.machine.handle q₂).run s₂)) }⟩
/-- Converter attaching an independent side resource `R₁` on the left of interface `E₂`. -/
@[expose] def Converter.withLeft (R₁ : Resource E₁) (E₂ : ι₂ → Type) :
    Converter E₂ (E₁ ⊕ₒ E₂) :=
  ⟨{ State := R₁.machine.State, init := R₁.machine.init
     handle | .inl q₁ => fun s₁ =>
                ProbOracleComp.sample (UC.Machine.closeProgram ((R₁.machine.handle q₁).run s₁))
            | .inr q₂ => StateT.lift (ProbOracleComp.query (spec := E₂) q₂) }⟩

/-- Closed Boolean probabilistic program obtained by running distinguisher `D` against `R`. -/
@[expose] def Distinguisher.run (D : Distinguisher E) (R : Resource E) : ProbComp Bool :=
  R.machine.run D.program
/-- Boolean security game (`PMF Bool`) obtained by evaluating distinguisher `D` against `R`. -/
@[expose] noncomputable def Distinguisher.exec (D : Distinguisher E) (R : Resource E) : Game :=
  (D.run R).eval
/-- Distinguishing advantage `|Pr[D(R) = true] - Pr[D(S) = true]|` in `ℝ≥0`. -/
@[expose] noncomputable def distAdvantage (D : Distinguisher E) (R S : Resource E) : ℝ≥0 :=
  Game.advantage (D.exec R) (D.exec S)
/-- Absorb converter `π` into distinguisher `D`, yielding a distinguisher for interface `I`. -/
@[expose] def Distinguisher.precomp (D : Distinguisher E) (π : Converter I E) : Distinguisher I :=
  ⟨π.machine.link D.program⟩
/-- Absorb a parallel right-hand resource `R₂` into distinguisher `D` on `E₁ ⊕ₒ E₂`. -/
@[expose] def Distinguisher.liftLeft (D : Distinguisher (E₁ ⊕ₒ E₂)) (R₂ : Resource E₂) :
    Distinguisher E₁ := D.precomp (Converter.withRight E₁ R₂)
/-- Absorb a parallel left-hand resource `R₁` into distinguisher `D` on `E₁ ⊕ₒ E₂`. -/
@[expose] def Distinguisher.liftRight (R₁ : Resource E₁) (D : Distinguisher (E₁ ⊕ₒ E₂)) :
    Distinguisher E₂ := D.precomp (Converter.withLeft R₁ E₂)

/-- Sequential converter composition `π₂ ∘ᶜ π₁`. -/
scoped infixr:90 " ∘ᶜ " => Converter.comp
/-- Parallel resource composition `R₁ ∥ᵣ R₂`. -/
scoped infixr:70 " ∥ᵣ " => Resource.par
/-- Parallel converter composition `π₁ ∥ᶜ π₂`. -/
scoped infixr:70 " ∥ᶜ " => Converter.par

/-! #### Algebraic and pseudometric laws -/

/-- Attaching the identity converter leaves every distinguisher game unchanged. -/
@[simp, scoped grind =] theorem exec_attach_id (D : Distinguisher E) (R : Resource E) :
    D.exec ((Converter.id E).attach R) = D.exec R := by
  simp only [Distinguisher.exec, Distinguisher.run, Converter.attach, Converter.id,
    UC.Machine.run_comp, UC.Machine.link_id]
/-- Attaching a sequential composition preserves every distinguisher game. -/
@[simp, scoped grind =] theorem exec_attach_comp (D : Distinguisher E)
    (π₂ : Converter J E) (π₁ : Converter I J) (R : Resource I) :
    D.exec ((π₂.comp π₁).attach R) = D.exec (π₂.attach (π₁.attach R)) := by
  simp only [Distinguisher.exec, Distinguisher.run, Converter.attach, Converter.comp,
    UC.Machine.run_comp, UC.Machine.link_comp]
/-- Game evaluation of `D.precomp π` against `R` equals evaluation of `D` against `π.attach R`. -/
@[simp, scoped grind =] theorem exec_precomp (D : Distinguisher E)
    (π : Converter I E) (R : Resource I) : (D.precomp π).exec R = D.exec (π.attach R) := by
  simp only [Distinguisher.exec, Distinguisher.run, Distinguisher.precomp, Converter.attach,
    UC.Machine.run_comp]
private theorem distAdvantage_precomp (D : Distinguisher E) (π : Converter I E) (R S : Resource I) :
    distAdvantage (D.precomp π) R S = distAdvantage D (π.attach R) (π.attach S) := by
  simp only [distAdvantage, exec_precomp]
/-- A resource has zero distinguishing advantage against itself. -/
@[simp, scoped grind =] theorem distAdvantage_self (D : Distinguisher E) (R : Resource E) :
    distAdvantage D R R = 0 := Game.advantage_self _
/-- Distinguishing advantage is symmetric. -/
theorem distAdvantage_comm (D : Distinguisher E) (R S : Resource E) :
    distAdvantage D R S = distAdvantage D S R := Game.advantage_comm _ _
/-- Distinguishing advantage is at most `1`. -/
theorem distAdvantage_le_one (D : Distinguisher E) (R S : Resource E) :
    distAdvantage D R S ≤ 1 := Game.advantage_le_one _ _
scoped grind_pattern distAdvantage_le_one => distAdvantage D R S
/-- Triangle inequality for distinguishing advantage. -/
theorem distAdvantage_triangle (D : Distinguisher E) (R S T : Resource E) :
    distAdvantage D R T ≤ distAdvantage D R S + distAdvantage D S T :=
  Game.advantage_triangle _ _ _
/-- Equal distinguisher output distributions imply zero distinguishing advantage. -/
@[scoped grind =] theorem distAdvantage_eq_zero_of_exec_eq {D : Distinguisher E} {R S : Resource E}
    (h : D.exec R = D.exec S) : distAdvantage D R S = 0 := by
  rw [distAdvantage, h, Game.advantage_self]

/-- Parallel interchange: `(π₁ ∥ᶜ π₂).attach (R₁ ∥ᵣ R₂)` matches `(π₁ R₁) ∥ᵣ (π₂ R₂)`. -/
@[simp, scoped grind =] theorem exec_attach_par (D : Distinguisher (O₁ ⊕ₒ O₂))
    (π₁ : Converter I₁ O₁) (π₂ : Converter I₂ O₂) (R₁ : Resource I₁) (R₂ : Resource I₂) :
    D.exec ((π₁.par π₂).attach (R₁.par R₂)) = D.exec ((π₁.attach R₁).par (π₂.attach R₂)) := by
  let f : (π₁.machine.State × R₁.machine.State) × (π₂.machine.State × R₂.machine.State) →
      (π₁.machine.State × π₂.machine.State) × (R₁.machine.State × R₂.machine.State) :=
    fun ((sπ₁, sR₁), (sπ₂, sR₂)) => ((sπ₁, sπ₂), (sR₁, sR₂))
  refine UC.Machine.eval_run_map_state _ _ f ?_ ?_ D.program
  · simp only [Converter.attach, Converter.par, Resource.par, SSP.par, UC.Machine.comp, pmf_norm, f]
    pmf_swap
  · intro q ⟨⟨sπ₁, sR₁⟩, ⟨sπ₂, sR₂⟩⟩
    rcases q with q₁ | q₂
    · exact runFrom_par_step R₁.machine (SSP.par R₁.machine R₂.machine) (fun s => (s, sR₂)) _
        (fun _ _ => by erw [UC.Machine.runFrom_query]; rfl)
        (fun p => (p.1, (p.2, sπ₂))) (fun p => (p.1, (p.2, (sπ₂, sR₂)))) f (fun _ _ _ => rfl)
        (liftLeftProgram_eq_simulate I₂ _) sR₁
    · exact runFrom_par_step R₂.machine (SSP.par R₁.machine R₂.machine) (fun s => (sR₁, s)) _
        (fun _ _ => by erw [UC.Machine.runFrom_query]; rfl)
        (fun p => (p.1, (sπ₁, p.2))) (fun p => (p.1, ((sπ₁, sR₁), p.2))) f (fun _ _ _ => rfl)
        (UC.Machine.liftRightProgram_eq_simulate I₁ _) sR₂

/-- Evaluating `D.liftLeft R₂` against `R₁` equals evaluating `D` against `R₁ ∥ᵣ R₂`. -/
@[simp, scoped grind =] theorem exec_liftLeft (D : Distinguisher (E₁ ⊕ₒ E₂))
    (R₁ : Resource E₁) (R₂ : Resource E₂) : (D.liftLeft R₂).exec R₁ = D.exec (R₁.par R₂) := by
  rw [Distinguisher.liftLeft, exec_precomp]
  let f : R₁.machine.State × R₂.machine.State → R₂.machine.State × R₁.machine.State := Prod.swap
  refine UC.Machine.eval_run_map_state _ _ f (by simp only [Resource.par, SSP.par,
    Converter.attach, Converter.withRight, UC.Machine.comp, pmf_norm, f, Prod.swap]) ?_ D.program
  intro q ⟨s₁, s₂⟩
  rcases q with q₁ | q₂
  · exact (runFrom_forward_query R₁.machine q₁ s₂ s₁).trans (by
      simp only [Resource.par, SSP.par, StateT.run, Functor.map_map]; rfl)
  · exact (runFrom_closed_side R₁.machine ((R₂.machine.handle q₂).run s₂) s₁).trans (by
      simp only [Resource.par, SSP.par, StateT.run, Functor.map_map]; rfl)

/-- Evaluating `D.liftRight R₁` against `R₂` equals evaluating `D` against `R₁ ∥ᵣ R₂`. -/
@[simp, scoped grind =] theorem exec_liftRight (R₁ : Resource E₁)
    (D : Distinguisher (E₁ ⊕ₒ E₂)) (R₂ : Resource E₂) :
    (D.liftRight R₁).exec R₂ = D.exec (R₁.par R₂) := by
  rw [Distinguisher.liftRight, exec_precomp]
  refine UC.Machine.eval_run_map_state ((Converter.withLeft R₁ E₂).attach R₂).machine
    (R₁.par R₂).machine _root_.id (by
      simp only [Resource.par, SSP.par, Converter.attach, Converter.withLeft, UC.Machine.comp,
        pmf_norm]
      pmf_swap) ?_ D.program
  intro q ⟨s₁, s₂⟩
  rcases q with q₁ | q₂
  · exact (runFrom_closed_side R₂.machine ((R₁.machine.handle q₁).run s₁) s₂).trans (by
      simp only [Resource.par, SSP.par, StateT.run, Functor.map_map]; rfl)
  · exact (runFrom_forward_query R₂.machine q₂ s₁ s₂).trans (by
      simp only [Resource.par, SSP.par, StateT.run, Functor.map_map]; rfl)

end CoreAlgebra

/-! ### Two-interface resources, construction relation, and composition theorems -/

section TwoInterface

variable {ιH₁ ιH₂ ιH₃ ιE₁ ιE₂ ιE₃ ιH₁' ιH₂' ιE₁' ιE₂' : Type}
  {H₁ : ιH₁ → Type} {H₂ : ιH₂ → Type} {H₃ : ιH₃ → Type}
  {E₁ : ιE₁ → Type} {E₂ : ιE₂ → Type} {E₃ : ιE₃ → Type}
  {H₁' : ιH₁' → Type} {H₂' : ιH₂' → Type} {E₁' : ιE₁' → Type} {E₂' : ιE₂' → Type}

/-- Lift a converter `π` on the honest (left) interface past adversarial interface `E`. -/
@[expose] def Converter.liftLeft (π : Converter H₁ H₂) (E : ιE₁ → Type) :
    Converter (H₁ ⊕ₒ E) (H₂ ⊕ₒ E) := ⟨UC.Machine.liftLeft E π.machine⟩
/-- Lift a converter `σ` on the adversarial (right) interface past honest interface `H`. -/
@[expose] def Converter.liftRight (H : ιH₁ → Type) (σ : Converter E₁ E₂) :
    Converter (H ⊕ₒ E₁) (H ⊕ₒ E₂) := ⟨UC.Machine.liftRight H σ.machine⟩
/-- Attach protocol converter `π` to the honest (left) interface of `R`. -/
@[expose] def Converter.attachLeft (π : Converter H₁ H₂) (R : Resource (H₁ ⊕ₒ E₁)) :
    Resource (H₂ ⊕ₒ E₁) := (π.liftLeft E₁).attach R
/-- Attach simulator converter `σ` to the adversarial (right) interface of `R`. -/
@[expose] def Converter.attachRight (σ : Converter E₁ E₂) (R : Resource (H₁ ⊕ₒ E₁)) :
    Resource (H₁ ⊕ₒ E₂) := (σ.liftRight H₁).attach R

/-- Wire-reassociation converter `(H₁ ⊕ₒ E₁) ⊕ₒ (H₂ ⊕ₒ E₂) → (H₁ ⊕ₒ H₂) ⊕ₒ (E₁ ⊕ₒ E₂)`. -/
@[expose] def Converter.reassocTwo :
    Converter ((H₁ ⊕ₒ E₁) ⊕ₒ (H₂ ⊕ₒ E₂)) ((H₁ ⊕ₒ H₂) ⊕ₒ (E₁ ⊕ₒ E₂)) :=
  ⟨{ State := PUnit, init := pure PUnit.unit
     handle | .inl (.inl h₁) => StateT.lift (ProbOracleComp.query (Sum.inl (Sum.inl h₁)))
            | .inl (.inr h₂) => StateT.lift (ProbOracleComp.query (Sum.inr (Sum.inl h₂)))
            | .inr (.inl e₁) => StateT.lift (ProbOracleComp.query (Sum.inl (Sum.inr e₁)))
            | .inr (.inr e₂) => StateT.lift (ProbOracleComp.query (Sum.inr (Sum.inr e₂))) }⟩
/-- Parallel composition of two-interface resources, grouping honest and adversarial ports. -/
@[expose] def Resource.parTwo (R₁ : Resource (H₁ ⊕ₒ E₁)) (R₂ : Resource (H₂ ⊕ₒ E₂)) :
    Resource ((H₁ ⊕ₒ H₂) ⊕ₒ (E₁ ⊕ₒ E₂)) :=
  ⟨{ State := R₁.machine.State × R₂.machine.State
     init := R₁.machine.init >>= fun s₁ => R₂.machine.init >>= fun s₂ => pure (s₁, s₂)
     handle
       | .inl (.inl h₁) => fun s =>
           (fun p => (p.1, (p.2, s.2))) <$> (R₁.machine.handle (.inl h₁)).run s.1
       | .inl (.inr h₂) => fun s =>
           (fun p => (p.1, (s.1, p.2))) <$> (R₂.machine.handle (.inl h₂)).run s.2
       | .inr (.inl e₁) => fun s =>
           (fun p => (p.1, (p.2, s.2))) <$> (R₁.machine.handle (.inr e₁)).run s.1
       | .inr (.inr e₂) => fun s =>
           (fun p => (p.1, (s.1, p.2))) <$> (R₂.machine.handle (.inr e₂)).run s.2 }⟩

/-- Absorb a parallel right-hand two-interface resource `R₂` into distinguisher `D`. -/
@[expose] def Distinguisher.liftLeftTwo (D : Distinguisher ((H₁ ⊕ₒ H₂) ⊕ₒ (E₁ ⊕ₒ E₂)))
    (R₂ : Resource (H₂ ⊕ₒ E₂)) : Distinguisher (H₁ ⊕ₒ E₁) :=
  (D.precomp Converter.reassocTwo).liftLeft R₂
/-- Absorb a parallel left-hand two-interface resource `R₁` into distinguisher `D`. -/
@[expose] def Distinguisher.liftRightTwo (R₁ : Resource (H₁ ⊕ₒ E₁))
    (D : Distinguisher ((H₁ ⊕ₒ H₂) ⊕ₒ (E₁ ⊕ₒ E₂))) : Distinguisher (H₂ ⊕ₒ E₂) :=
  (D.precomp Converter.reassocTwo).liftRight R₁
/-- Attaching the identity converter on the honest side preserves `exec`. -/
@[simp, scoped grind =] theorem exec_attachLeft_id (D : Distinguisher (H₁ ⊕ₒ E₁))
    (R : Resource (H₁ ⊕ₒ E₁)) : D.exec ((Converter.id H₁).attachLeft R) = D.exec R := by
  simp only [Converter.attachLeft, Converter.liftLeft, Converter.id, UC.Machine.liftLeft_id]
  exact exec_attach_id D R
/-- Attaching the identity converter on the adversarial side preserves `exec`. -/
@[simp, scoped grind =] theorem exec_attachRight_id (D : Distinguisher (H₁ ⊕ₒ E₁))
    (R : Resource (H₁ ⊕ₒ E₁)) : D.exec ((Converter.id E₁).attachRight R) = D.exec R := by
  simp only [Converter.attachRight, Converter.liftRight, Converter.id, UC.Machine.liftRight_id]
  exact exec_attach_id D R
/-- Sequential honest-side attachment associates cleanly. -/
@[simp, scoped grind =] theorem exec_attachLeft_comp (D : Distinguisher (H₃ ⊕ₒ E₁))
    (π₂ : Converter H₂ H₃) (π₁ : Converter H₁ H₂) (R : Resource (H₁ ⊕ₒ E₁)) :
    D.exec ((π₂.comp π₁).attachLeft R) = D.exec (π₂.attachLeft (π₁.attachLeft R)) := by
  simp only [Converter.attachLeft, Converter.liftLeft, Converter.comp, UC.Machine.liftLeft_comp]
  exact exec_attach_comp D _ _ R
/-- Sequential adversarial-side attachment associates cleanly. -/
@[simp, scoped grind =] theorem exec_attachRight_comp (D : Distinguisher (H₁ ⊕ₒ E₃))
    (σ₂ : Converter E₂ E₃) (σ₁ : Converter E₁ E₂) (R : Resource (H₁ ⊕ₒ E₁)) :
    D.exec ((σ₂.comp σ₁).attachRight R) = D.exec (σ₂.attachRight (σ₁.attachRight R)) := by
  simp only [Converter.attachRight, Converter.liftRight, Converter.comp, UC.Machine.liftRight_comp]
  exact exec_attach_comp D _ _ R

private theorem exec_reassocTwo_par (D : Distinguisher ((H₁ ⊕ₒ H₂) ⊕ₒ (E₁ ⊕ₒ E₂)))
    (R₁ : Resource (H₁ ⊕ₒ E₁)) (R₂ : Resource (H₂ ⊕ₒ E₂)) :
    D.exec (Converter.reassocTwo.attach (R₁.par R₂)) = D.exec (R₁.parTwo R₂) := by
  let f : R₁.machine.State × R₂.machine.State → PUnit × (R₁.machine.State × R₂.machine.State) :=
    fun s => (PUnit.unit, s)
  refine UC.Machine.eval_run_map_state _ _ f (by simp only [Converter.reassocTwo, Converter.attach,
    Resource.par, SSP.par, Resource.parTwo, UC.Machine.comp, pmf_norm, f]) ?_ D.program
  intro q ⟨s₁, s₂⟩
  rcases q with (h₁ | h₂) | (e₁ | e₂) <;>
    · dsimp only [Converter.reassocTwo, Converter.attach, Resource.par, Resource.parTwo,
        UC.Machine.comp, StateT.run, StateT.lift, f]
      erw [bind_pure_comp, UC.Machine.runFrom_map, UC.Machine.runFrom_query]
      simp only [SSP.par, StateT.run, Functor.map_map]; rfl

private theorem distAdvantage_liftLeftTwo (D : Distinguisher ((H₁ ⊕ₒ H₂) ⊕ₒ (E₁ ⊕ₒ E₂)))
    (R₁ S₁ : Resource (H₁ ⊕ₒ E₁)) (R₂ : Resource (H₂ ⊕ₒ E₂)) :
    distAdvantage (D.liftLeftTwo R₂) R₁ S₁ = distAdvantage D (R₁.parTwo R₂) (S₁.parTwo R₂) := by
  simp only [distAdvantage, Distinguisher.liftLeftTwo, exec_liftLeft, exec_precomp,
    exec_reassocTwo_par]

private theorem distAdvantage_liftRightTwo (R₁ : Resource (H₁ ⊕ₒ E₁))
    (D : Distinguisher ((H₁ ⊕ₒ H₂) ⊕ₒ (E₁ ⊕ₒ E₂)))
    (R₂ S₂ : Resource (H₂ ⊕ₒ E₂)) :
    distAdvantage (D.liftRightTwo R₁) R₂ S₂ = distAdvantage D (R₁.parTwo R₂) (R₁.parTwo S₂) := by
  simp only [distAdvantage, Distinguisher.liftRightTwo, exec_liftRight, exec_precomp,
    exec_reassocTwo_par]

private def reassocQuery :
    (q : (ιH₁ ⊕ ιH₂) ⊕ (ιE₁ ⊕ ιE₂)) →
    ProbOracleComp ((H₁ ⊕ₒ E₁) ⊕ₒ (H₂ ⊕ₒ E₂)) (((H₁ ⊕ₒ H₂) ⊕ₒ (E₁ ⊕ₒ E₂)) q)
  | .inl (.inl h₁) => ProbOracleComp.query (Sum.inl (Sum.inl h₁))
  | .inl (.inr h₂) => ProbOracleComp.query (Sum.inr (Sum.inl h₂))
  | .inr (.inl e₁) => ProbOracleComp.query (Sum.inl (Sum.inr e₁))
  | .inr (.inr e₂) => ProbOracleComp.query (Sum.inr (Sum.inr e₂))

private theorem reassocTwo_handle (q : (ιH₁ ⊕ ιH₂) ⊕ (ιE₁ ⊕ ιE₂)) :
    ((Converter.reassocTwo (H₁ := H₁) (H₂ := H₂) (E₁ := E₁) (E₂ := E₂)).machine.handle q).run
        PUnit.unit =
      (fun a => (a, PUnit.unit)) <$> reassocQuery q := by
  rcases q with (h₁ | h₂) | (e₁ | e₂) <;>
    exact (StateT.run_lift _ _).trans (bind_pure_comp _ _)

private theorem runFrom_reassocTwo {α : Type}
    (p : ProbOracleComp ((H₁ ⊕ₒ H₂) ⊕ₒ (E₁ ⊕ₒ E₂)) α) :
    let M := (Converter.reassocTwo (H₁ := H₁) (H₂ := H₂) (E₁ := E₁) (E₂ := E₂)).machine
    M.runFrom p (PUnit.unit : M.State) =
      (fun a => (a, PUnit.unit)) <$> ProbOracleComp.simulate reassocQuery p := by
  intro M
  have h := runFrom_simulate_const M PUnit.unit ProbOracleComp.query reassocQuery
    (fun q => (UC.Machine.runFrom_query M q PUnit.unit).trans (reassocTwo_handle q)) p
  rwa [ProbOracleComp.simulate_query_self] at h

/-- Left/right commutation: honest protocol attachment and adversarial simulation commute. -/
theorem exec_attachLeft_attachRight (D : Distinguisher (H₂ ⊕ₒ E₂))
    (π : Converter H₁ H₂) (σ : Converter E₁ E₂) (R : Resource (H₁ ⊕ₒ E₁)) :
    D.exec (π.attachLeft (σ.attachRight R)) = D.exec (σ.attachRight (π.attachLeft R)) := by
  rw [Converter.attachLeft, Converter.attachRight, ← exec_attach_comp,
    Converter.attachRight, Converter.attachLeft, ← exec_attach_comp]
  refine UC.Machine.comp_right_eval_run_map_state _ _ R.machine Prod.swap ?_ ?_ D.program
  · simp only [Converter.comp, Converter.liftLeft, Converter.liftRight, UC.Machine.liftLeft,
      UC.Machine.liftRight, UC.Machine.comp, pmf_norm, Prod.swap]
    pmf_swap
  · intro q ⟨sσ, sπ⟩
    rcases q with h₂ | e₂
    · change Equiv.prodAssoc _ _ _ <$> (σ.liftRight H₁).machine.runFrom
          (UC.Machine.liftLeftProgram E₂ ((π.machine.handle h₂).run sπ)) sσ =
        Prod.map _root_.id Prod.swap <$> (Equiv.prodAssoc _ _ _ <$>
          (π.liftLeft E₁).machine.runFrom
            ((StateT.lift (ProbOracleComp.query (.inl h₂))).run sσ) sπ)
      rw [liftLeftProgram_eq_simulate, runFrom_simulate_const (σ.liftRight H₁).machine sσ
        (fun h₁ => ProbOracleComp.query (Sum.inl h₁)) (fun h₁ => ProbOracleComp.query (Sum.inl h₁))
        (fun _ => runFrom_query_lift _ _ _ _ rfl)]
      erw [runFrom_forward_query]
      simp only [Converter.liftLeft, UC.Machine.liftLeft, StateT.run, liftLeftProgram_eq_simulate,
        Functor.map_map]; rfl
    · change Equiv.prodAssoc _ _ _ <$> (σ.liftRight H₁).machine.runFrom
          ((StateT.lift (ProbOracleComp.query (.inr e₂))).run sπ) sσ =
        Prod.map _root_.id Prod.swap <$> (Equiv.prodAssoc _ _ _ <$> (π.liftLeft E₁).machine.runFrom
          (UC.Machine.liftRightProgram H₂ ((σ.machine.handle e₂).run sσ)) sπ)
      rw [UC.Machine.liftRightProgram_eq_simulate, runFrom_simulate_const (π.liftLeft E₁).machine sπ
        (fun e₁ => ProbOracleComp.query (Sum.inr e₁)) (fun e₁ => ProbOracleComp.query (Sum.inr e₁))
        (fun _ => runFrom_query_lift _ _ _ _ rfl)]
      erw [runFrom_forward_query]
      simp only [Converter.liftRight, UC.Machine.liftRight, StateT.run,
        UC.Machine.liftRightProgram_eq_simulate, Functor.map_map]; rfl

private theorem exec_reassoc_comm
    (D : Distinguisher ((H₁' ⊕ₒ H₂') ⊕ₒ (E₁' ⊕ₒ E₂')))
    (A : Converter ((H₁ ⊕ₒ H₂) ⊕ₒ (E₁ ⊕ₒ E₂)) ((H₁' ⊕ₒ H₂') ⊕ₒ (E₁' ⊕ₒ E₂')))
    (B : Converter ((H₁ ⊕ₒ E₁) ⊕ₒ (H₂ ⊕ₒ E₂)) ((H₁' ⊕ₒ E₁') ⊕ₒ (H₂' ⊕ₒ E₂')))
    (R₁ : Resource (H₁ ⊕ₒ E₁)) (R₂ : Resource (H₂ ⊕ₒ E₂))
    (f : B.machine.State → A.machine.State)
    (hinit : A.machine.init.eval = B.machine.init.eval.map f)
    (hstep : ∀ q s,
      ProbOracleComp.simulate reassocQuery ((A.machine.handle q).run (f s)) =
        Prod.map _root_.id f <$> B.machine.runFrom (reassocQuery q) s) :
    D.exec (A.attach (R₁.parTwo R₂)) =
      D.exec (Converter.reassocTwo.attach (B.attach (R₁.par R₂))) := by
  rw [← exec_precomp D A, ← exec_reassocTwo_par _ R₁ R₂, exec_precomp, ← exec_attach_comp,
    ← exec_attach_comp]
  let g : PUnit × B.machine.State → A.machine.State × PUnit := fun ⟨_, s⟩ => (f s, PUnit.unit)
  refine UC.Machine.comp_right_eval_run_map_state _ _ (R₁.par R₂).machine g ?_ ?_ D.program
  · simp only [Converter.comp, Converter.reassocTwo, UC.Machine.comp, pmf_norm, hinit, g]
  · intro q ⟨(), s⟩
    change Equiv.prodAssoc _ _ _ <$>
        Converter.reassocTwo.machine.runFrom ((A.machine.handle q).run (f s)) PUnit.unit =
      Prod.map _root_.id g <$> (Equiv.prodAssoc _ _ _ <$>
        B.machine.runFrom ((Converter.reassocTwo.machine.handle q).run PUnit.unit) s)
    rw [runFrom_reassocTwo, reassocTwo_handle, UC.Machine.runFrom_map, hstep q s,
      Functor.map_map, Functor.map_map, Functor.map_map]
    erw [Functor.map_map]
    rfl

/-- Parallel honest-side interchange law for two-interface resources. -/
@[simp, scoped grind =] theorem exec_attachLeft_parTwo
    (D : Distinguisher ((H₁' ⊕ₒ H₂') ⊕ₒ (E₁ ⊕ₒ E₂)))
    (π₁ : Converter H₁ H₁') (π₂ : Converter H₂ H₂')
    (R₁ : Resource (H₁ ⊕ₒ E₁)) (R₂ : Resource (H₂ ⊕ₒ E₂)) :
    D.exec ((π₁.par π₂).attachLeft (R₁.parTwo R₂)) =
      D.exec ((π₁.attachLeft R₁).parTwo (π₂.attachLeft R₂)) := by
  rw [← exec_reassocTwo_par D (π₁.attachLeft R₁) (π₂.attachLeft R₂)]
  simp only [Converter.attachLeft]
  rw [← exec_precomp D Converter.reassocTwo, ← exec_attach_par, exec_precomp]
  refine exec_reassoc_comm D _ _ R₁ R₂ _root_.id (PMF.map_id _).symm
    fun q ⟨s₁, s₂⟩ => ?_
  rcases q with (h₁ | h₂) | (e₁ | e₂) <;>
    · simp only [Converter.liftLeft, Converter.par, UC.Machine.liftLeft, reassocQuery,
        UC.Machine.runFrom_query, StateT.run, StateT.lift, bind_pure_comp,
        liftLeftProgram_eq_simulate, UC.Machine.liftRightProgram_eq_simulate,
        ProbOracleComp.simulate_map, ProbOracleComp.simulate_simulate,
        ProbOracleComp.simulate_query, Functor.map_map]
      rfl

/-- Parallel adversarial-side interchange law for two-interface resources. -/
@[simp, scoped grind =] theorem exec_attachRight_parTwo
    (D : Distinguisher ((H₁ ⊕ₒ H₂) ⊕ₒ (E₁' ⊕ₒ E₂')))
    (σ₁ : Converter E₁ E₁') (σ₂ : Converter E₂ E₂')
    (R₁ : Resource (H₁ ⊕ₒ E₁)) (R₂ : Resource (H₂ ⊕ₒ E₂)) :
    D.exec ((σ₁.par σ₂).attachRight (R₁.parTwo R₂)) =
      D.exec ((σ₁.attachRight R₁).parTwo (σ₂.attachRight R₂)) := by
  rw [← exec_reassocTwo_par D (σ₁.attachRight R₁) (σ₂.attachRight R₂)]
  simp only [Converter.attachRight]
  rw [← exec_precomp D Converter.reassocTwo, ← exec_attach_par, exec_precomp]
  refine exec_reassoc_comm D _ _ R₁ R₂ _root_.id (PMF.map_id _).symm
    fun q ⟨s₁, s₂⟩ => ?_
  rcases q with (h₁ | h₂) | (e₁ | e₂) <;>
    · simp only [Converter.liftRight, Converter.par, UC.Machine.liftRight, reassocQuery,
        UC.Machine.runFrom_query, StateT.run, StateT.lift, bind_pure_comp,
        liftLeftProgram_eq_simulate, UC.Machine.liftRightProgram_eq_simulate,
        ProbOracleComp.simulate_map, ProbOracleComp.simulate_simulate,
        ProbOracleComp.simulate_query, Functor.map_map]
      rfl

/-! #### Maurer–Renner resource construction and composition theorems -/

/-- Concrete two-interface Constructive Cryptography security predicate: protocol converter `π`
constructs ideal resource `S` from real resource `R` within error `ε : ℝ≥0` via some simulator
`σ ∈ 𝒮` against all distinguishers `D ∈ 𝒟`.

Models only the single two-interface fixed-parameter indistinguishability clause directly (without
a separate honest-only `⊥`-filtered availability clause, asymptotic security-parameter family, or
running-time model; see #18300 for query-budgeted and computational extensions). -/
@[expose] def ConstructsWith (𝒟 : Distinguisher (H₂ ⊕ₒ E₁) → Prop) (𝒮 : Converter E₂ E₁ → Prop)
    (π : Converter H₁ H₂) (R : Resource (H₁ ⊕ₒ E₁)) (S : Resource (H₂ ⊕ₒ E₂)) (ε : ℝ≥0) : Prop :=
  ∃ σ : Converter E₂ E₁, 𝒮 σ ∧
    ∀ D : Distinguisher (H₂ ⊕ₒ E₁), 𝒟 D → distAdvantage D (π.attachLeft R) (σ.attachRight S) ≤ ε
/-- Unconstrained (information-theoretic) specialization of `ConstructsWith` over all distinguishers
and simulators, modeling the single two-interface fixed-parameter indistinguishability clause. -/
@[expose] def Constructs (π : Converter H₁ H₂)
    (R : Resource (H₁ ⊕ₒ E₁)) (S : Resource (H₂ ⊕ₒ E₂)) (ε : ℝ≥0) : Prop :=
  ConstructsWith (fun _ => True) (fun _ => True) π R S ε
/-- Every resource constructs itself with zero error whenever `𝒮` contains `Converter.id`. -/
theorem ConstructsWith.refl {𝒟 : Distinguisher (H₁ ⊕ₒ E₁) → Prop} {𝒮 : Converter E₁ E₁ → Prop}
    (R : Resource (H₁ ⊕ₒ E₁)) (hid : 𝒮 (Converter.id E₁)) :
    ConstructsWith 𝒟 𝒮 (Converter.id H₁) R R 0 := by
  refine ⟨Converter.id E₁, hid, fun D _ => ?_⟩
  rw [distAdvantage, exec_attachLeft_id, exec_attachRight_id, Game.advantage_self]
/-- Serial composition of `ConstructsWith` with additive error `ε₁ + ε₂`. -/
theorem ConstructsWith.comp_serial
    {𝒟₁ : Distinguisher (H₂ ⊕ₒ E₁) → Prop} {𝒟₂ : Distinguisher (H₃ ⊕ₒ E₂) → Prop}
    {𝒟 : Distinguisher (H₃ ⊕ₒ E₁) → Prop} {𝒮₁ : Converter E₂ E₁ → Prop}
    {𝒮₂ : Converter E₃ E₂ → Prop} {𝒮 : Converter E₃ E₁ → Prop}
    {π₁ : Converter H₁ H₂} {π₂ : Converter H₂ H₃}
    {R : Resource (H₁ ⊕ₒ E₁)} {S : Resource (H₂ ⊕ₒ E₂)} {T : Resource (H₃ ⊕ₒ E₃)} {ε₁ ε₂ : ℝ≥0}
    (h₁ : ConstructsWith 𝒟₁ 𝒮₁ π₁ R S ε₁) (h₂ : ConstructsWith 𝒟₂ 𝒮₂ π₂ S T ε₂)
    (h𝒟₁ : ∀ D, 𝒟 D → 𝒟₁ (D.precomp (π₂.liftLeft E₁)))
    (h𝒟₂ : ∀ σ₁, 𝒮₁ σ₁ → ∀ D, 𝒟 D → 𝒟₂ (D.precomp (σ₁.liftRight H₃)))
    (h𝒮 : ∀ σ₁ σ₂, 𝒮₁ σ₁ → 𝒮₂ σ₂ → 𝒮 (σ₁.comp σ₂)) :
    ConstructsWith 𝒟 𝒮 (π₂.comp π₁) R T (ε₁ + ε₂) := by
  obtain ⟨σ₁, hσ₁, hadv₁⟩ := h₁
  obtain ⟨σ₂, hσ₂, hadv₂⟩ := h₂
  refine ⟨σ₁.comp σ₂, h𝒮 σ₁ σ₂ hσ₁ hσ₂, fun D hD => ?_⟩
  have h1 : distAdvantage D (π₂.attachLeft (π₁.attachLeft R))
      (π₂.attachLeft (σ₁.attachRight S)) ≤ ε₁ := by
    change distAdvantage D ((π₂.liftLeft E₁).attach _) ((π₂.liftLeft E₁).attach _) ≤ ε₁
    rw [← distAdvantage_precomp]
    exact hadv₁ _ (h𝒟₁ D hD)
  have h2 : distAdvantage D (π₂.attachLeft (σ₁.attachRight S))
      (σ₁.attachRight (σ₂.attachRight T)) ≤ ε₂ := by
    rw [distAdvantage, exec_attachLeft_attachRight]
    change distAdvantage D ((σ₁.liftRight H₃).attach _) ((σ₁.liftRight H₃).attach _) ≤ ε₂
    rw [← distAdvantage_precomp]
    exact hadv₂ _ (h𝒟₂ σ₁ hσ₁ D hD)
  rw [distAdvantage, exec_attachLeft_comp, exec_attachRight_comp]
  exact (distAdvantage_triangle D _ _ _).trans (add_le_add h1 h2)
/-- Parallel composition of `ConstructsWith` with additive error `ε₁ + ε₂`. -/
theorem ConstructsWith.comp_parallel
    {𝒟₁ : Distinguisher (H₁' ⊕ₒ E₁) → Prop} {𝒟₂ : Distinguisher (H₂' ⊕ₒ E₂) → Prop}
    {𝒟 : Distinguisher ((H₁' ⊕ₒ H₂') ⊕ₒ (E₁ ⊕ₒ E₂)) → Prop} {𝒮₁ : Converter E₁' E₁ → Prop}
    {𝒮₂ : Converter E₂' E₂ → Prop} {𝒮 : Converter (E₁' ⊕ₒ E₂') (E₁ ⊕ₒ E₂) → Prop}
    {π₁ : Converter H₁ H₁'} {π₂ : Converter H₂ H₂'}
    {R₁ : Resource (H₁ ⊕ₒ E₁)} {S₁ : Resource (H₁' ⊕ₒ E₁')}
    {R₂ : Resource (H₂ ⊕ₒ E₂)} {S₂ : Resource (H₂' ⊕ₒ E₂')} {ε₁ ε₂ : ℝ≥0}
    (h₁ : ConstructsWith 𝒟₁ 𝒮₁ π₁ R₁ S₁ ε₁) (h₂ : ConstructsWith 𝒟₂ 𝒮₂ π₂ R₂ S₂ ε₂)
    (h𝒟₁ : ∀ D, 𝒟 D → 𝒟₁ (D.liftLeftTwo (π₂.attachLeft R₂)))
    (h𝒟₂ : ∀ σ₁, 𝒮₁ σ₁ → ∀ D, 𝒟 D → 𝒟₂ (D.liftRightTwo (σ₁.attachRight S₁)))
    (h𝒮 : ∀ σ₁ σ₂, 𝒮₁ σ₁ → 𝒮₂ σ₂ → 𝒮 (σ₁.par σ₂)) :
    ConstructsWith 𝒟 𝒮 (π₁.par π₂) (R₁.parTwo R₂) (S₁.parTwo S₂) (ε₁ + ε₂) := by
  obtain ⟨σ₁, hσ₁, hadv₁⟩ := h₁
  obtain ⟨σ₂, hσ₂, hadv₂⟩ := h₂
  refine ⟨σ₁.par σ₂, h𝒮 σ₁ σ₂ hσ₁ hσ₂, fun D hD => ?_⟩
  have h1 : distAdvantage D ((π₁.attachLeft R₁).parTwo (π₂.attachLeft R₂))
      ((σ₁.attachRight S₁).parTwo (π₂.attachLeft R₂)) ≤ ε₁ := by
    rw [← distAdvantage_liftLeftTwo]
    exact hadv₁ _ (h𝒟₁ D hD)
  have h2 : distAdvantage D ((σ₁.attachRight S₁).parTwo (π₂.attachLeft R₂))
      ((σ₁.attachRight S₁).parTwo (σ₂.attachRight S₂)) ≤ ε₂ := by
    rw [← distAdvantage_liftRightTwo]
    exact hadv₂ _ (h𝒟₂ σ₁ hσ₁ D hD)
  rw [distAdvantage, exec_attachLeft_parTwo, exec_attachRight_parTwo]
  exact (distAdvantage_triangle D _ _ _).trans (add_le_add h1 h2)
/-- Unconstrained reflexivity: every resource constructs itself with zero error. -/
theorem Constructs.refl (R : Resource (H₁ ⊕ₒ E₁)) : Constructs (Converter.id H₁) R R 0 :=
  ConstructsWith.refl R trivial
/-- Unconstrained serial composition with additive error `ε₁ + ε₂`. -/
theorem Constructs.comp_serial {π₁ : Converter H₁ H₂} {π₂ : Converter H₂ H₃}
    {R : Resource (H₁ ⊕ₒ E₁)} {S : Resource (H₂ ⊕ₒ E₂)} {T : Resource (H₃ ⊕ₒ E₃)} {ε₁ ε₂ : ℝ≥0}
    (h₁ : Constructs π₁ R S ε₁) (h₂ : Constructs π₂ S T ε₂) :
    Constructs (π₂.comp π₁) R T (ε₁ + ε₂) :=
  ConstructsWith.comp_serial h₁ h₂ (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial)
/-- Unconstrained parallel composition with additive error `ε₁ + ε₂`. -/
theorem Constructs.comp_parallel {π₁ : Converter H₁ H₁'} {π₂ : Converter H₂ H₂'}
    {R₁ : Resource (H₁ ⊕ₒ E₁)} {S₁ : Resource (H₁' ⊕ₒ E₁')}
    {R₂ : Resource (H₂ ⊕ₒ E₂)} {S₂ : Resource (H₂' ⊕ₒ E₂')} {ε₁ ε₂ : ℝ≥0}
    (h₁ : Constructs π₁ R₁ S₁ ε₁) (h₂ : Constructs π₂ R₂ S₂ ε₂) :
    Constructs (π₁.par π₂) (R₁.parTwo R₂) (S₁.parTwo S₂) (ε₁ + ε₂) :=
  ConstructsWith.comp_parallel h₁ h₂ (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial)

end TwoInterface

/-! ### Adapters with call-bounded statistical UC (`UC.EmulatesWithin`) -/

section UCBridge

variable {n : ℕ} {In Out NetQ NetR NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type}

/-- Embed a statically corruption-routed UC protocol at `(κ, C)` as a two-interface CC resource. -/
@[expose] def ucRoutedProtoToResource (π : UC.Protocol n In Out NetQ NetR)
    (κ : ℕ) (C : Finset (Fin n)) :
    Resource (UC.partySpec n In Out ⊕ₒ
      UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) :=
  ⟨UC.corruptRouter C (π κ C)⟩
/-- Embed a UC adversary or simulator at `(κ, C)` as an adversarial-side CC converter. -/
@[expose] def ucAdvToConverter (A : UC.Adversary n AdvQ AdvR NetQ NetR)
    (κ : ℕ) (C : Finset (Fin n)) : Converter (UC.netSpec NetQ NetR) (UC.netSpec AdvQ AdvR) :=
  ⟨A κ C⟩
/-- Embed a UC protocol paired with an execution adversary at `(C, κ)` as a CC resource. -/
@[expose] def ucProtoToResource (π : UC.Protocol n In Out NetQ NetR)
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (C : Finset (Fin n)) (κ : ℕ) :
    Resource (UC.partySpec n In Out ⊕ₒ UC.netSpec AdvQ AdvR) :=
  (ucAdvToConverter A κ C).attachRight (ucRoutedProtoToResource π κ C)
/-- Embed a UC environment at `(κ, z)` as a CC distinguisher. -/
@[expose] def ucEnvToDist (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    Distinguisher (UC.partySpec n In Out ⊕ₒ UC.netSpec AdvQ AdvR) := ⟨Z κ z⟩
/-- Call-bounded CC distinguisher class matching `UC.Environment.PolyBounded pZ` at `κ`. -/
@[expose] def ucDistClass (pZ : Polynomial ℕ) (κ : ℕ) :
    Distinguisher (UC.partySpec n In Out ⊕ₒ UC.netSpec AdvQ AdvR) → Prop :=
  fun D => OracleComp.IsQueryBounded D.program (pZ.eval κ)
/-- Bounded CC simulator class matching `UC.SimPolyBound g pA` at `κ`. -/
@[expose] def ucSimClass (g pA : Polynomial ℕ) (κ : ℕ) :
    Converter (UC.netSpec NetQ NetR) (UC.netSpec AdvQ AdvR) → Prop :=
  fun σ => σ.machine.IsBounded (g.eval (κ + pA.eval κ))
/-- Interface lemma identifying `distAdvantage` on embedded UC objects with `UC.advantage`. -/
@[simp, scoped grind =] theorem distAdvantage_ucToCC
    (π : UC.Protocol n In Out NetQ₁ NetR₁) (φ : UC.Protocol n In Out NetQ₂ NetR₂)
    (A : UC.ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (S : UC.ExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    distAdvantage (ucEnvToDist Z κ z) (ucProtoToResource π A C κ) (ucProtoToResource φ S C κ) =
      UC.advantage π φ A S C Z κ z := rfl
/-- Interface lemma identifying `ucAdvToConverter` on `UC.dummyAdversary` with `Converter.id`. -/
@[simp, scoped grind =] theorem ucAdvToConverter_dummy (κ : ℕ) (C : Finset (Fin n)) :
    ucAdvToConverter (UC.dummyAdversary n NetQ NetR) κ C = Converter.id (UC.netSpec NetQ NetR) :=
  rfl

private def singletonEnv (κ : ℕ)
    (D : Distinguisher (UC.partySpec n In Out ⊕ₒ UC.netSpec AdvQ AdvR)) :
    UC.Environment n In Out AdvQ AdvR :=
  fun κ' _ => if κ' = κ then D.program else pure false
private theorem singletonEnv_polyBounded {pZ : Polynomial ℕ} {κ : ℕ}
    {D : Distinguisher (UC.partySpec n In Out ⊕ₒ UC.netSpec AdvQ AdvR)}
    (hD : ucDistClass pZ κ D) : (singletonEnv κ D).PolyBounded pZ := fun κ' _ => by
  dsimp only [singletonEnv]
  split_ifs with hκ
  · subst hκ
    exact hD
  · exact OracleComp.IsCostBounded.pure false _

/-- Step transferring call-bounded statistical `UC.EmulatesWithin` into a pointwise fixed-parameter
`ConstructsWith` witness at `(A, C, κ, pZ)` with honest converter `Converter.id` (does not cover
computational strict-PPT `UC.Computational.EmulatesOn`; see #18300). -/
theorem ucEmulatesWithin_to_ccConstructs
    {π : UC.Protocol n In Out NetQ₁ NetR₁} {φ : UC.Protocol n In Out NetQ₂ NetR₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : UC.EmulatesWithin π φ g ε) (A : UC.ExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR)
    (pA : Polynomial ℕ) (hA : A.PolyBounded pA) (pZ : Polynomial ℕ) (C : Finset (Fin n)) (κ : ℕ) :
    ConstructsWith (ucDistClass pZ κ) (ucSimClass g pA κ) (Converter.id (UC.partySpec n In Out))
      (ucProtoToResource π A C κ) (ucRoutedProtoToResource φ κ C) (ε pA pZ κ) := by
  obtain ⟨S, pS, hS, hSg, hadv⟩ := h AdvQ AdvR A pA hA
  refine ⟨ucAdvToConverter S κ C, (hS κ C).mono (hSg κ), fun D hD => ?_⟩
  have hrun : (ucEnvToDist (singletonEnv κ D) κ []).program = D.program := by
    simp only [ucEnvToDist, singletonEnv, ↓reduceIte]
  have h1 := hadv C (singletonEnv κ D) pZ (singletonEnv_polyBounded hD) κ []
  rw [← distAdvantage_ucToCC] at h1
  rw [distAdvantage, exec_attachLeft_id]
  simpa only [distAdvantage, Distinguisher.exec, Distinguisher.run, ucProtoToResource, hrun]
    using h1

/-- Step transferring call-bounded statistical `UC.EmulatesDummyWithin` into a pointwise
fixed-parameter `ConstructsWith` witness at `(C, κ, pZ)` with honest converter `Converter.id` (does
not cover computational strict-PPT `UC.Computational.EmulatesOn`; see #18300). -/
theorem ucEmulatesDummyWithin_to_ccConstructs
    {π : UC.Protocol n In Out NetQ₁ NetR₁} {φ : UC.Protocol n In Out NetQ₂ NetR₂}
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : UC.EmulatesDummyWithin π φ pD ε) (pZ : Polynomial ℕ) (C : Finset (Fin n)) (κ : ℕ) :
    ConstructsWith (ucDistClass pZ κ) (fun σ => σ.machine.IsBounded (pD.eval κ))
      (Converter.id (UC.partySpec n In Out))
      (ucRoutedProtoToResource π κ C) (ucRoutedProtoToResource φ κ C) (ε pZ κ) := by
  obtain ⟨S_D, hSD, hadv⟩ := h
  refine ⟨ucAdvToConverter S_D κ C, hSD κ C, fun D hD => ?_⟩
  have hrun : (ucEnvToDist (singletonEnv κ D) κ []).program = D.program := by
    simp only [ucEnvToDist, singletonEnv, ↓reduceIte]
  have h1 := hadv C (singletonEnv κ D) pZ (singletonEnv_polyBounded hD) κ []
  rw [← distAdvantage_ucToCC] at h1
  rw [distAdvantage, exec_attachLeft_id, ← exec_attachRight_id D (ucRoutedProtoToResource π κ C),
    ← ucAdvToConverter_dummy κ C]
  simpa only [distAdvantage, Distinguisher.exec, Distinguisher.run, ucProtoToResource, hrun]
    using h1

/-! #### Reverse embedding into call-bounded statistical UC -/

/-- Reverse embedding: CC resource family to `UC.Protocol`. -/
@[expose] def ccResourceToUCProto
    (R : ℕ → Finset (Fin n) → Resource (UC.partySpec n In Out ⊕ₒ UC.netSpec NetQ NetR)) :
    UC.Protocol n In Out NetQ NetR := fun κ C => (R κ C).machine
/-- Reverse embedding: CC converter family to `UC.Adversary`. -/
@[expose] def ccConverterToUCAdv
    (σ : ℕ → Finset (Fin n) → Converter (UC.netSpec NetQ NetR) (UC.netSpec AdvQ AdvR)) :
    UC.Adversary n AdvQ AdvR NetQ NetR := fun κ C => (σ κ C).machine

/-- Transfer a uniform call-bounded converter family `σ` and uniform routed `distAdvantage` bound
into call-bounded statistical `UC.EmulatesDummyWithin` (takes an explicit family `σ` and bound
`hadv` directly rather than pointwise `ConstructsWith`). -/
theorem emulatesDummyWithin_of_routed_distAdvantage_le
    (R₁ : ℕ → Finset (Fin n) → Resource (UC.partySpec n In Out ⊕ₒ UC.netSpec NetQ₁ NetR₁))
    (R₂ : ℕ → Finset (Fin n) → Resource (UC.partySpec n In Out ⊕ₒ UC.netSpec NetQ₂ NetR₂))
    (σ : ℕ → Finset (Fin n) → Converter
      (UC.netSpec (UC.RoutedNetQ n In NetQ₂) (UC.RoutedNetR Out NetR₂))
      (UC.netSpec (UC.RoutedNetQ n In NetQ₁) (UC.RoutedNetR Out NetR₁)))
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0)
    (hσ : ∀ κ C, (σ κ C).machine.IsBounded (pD.eval κ))
    (hadv : ∀ pZ C κ D, ucDistClass pZ κ D →
      distAdvantage D (ucRoutedProtoToResource (ccResourceToUCProto R₁) κ C)
        ((σ κ C).attachRight (ucRoutedProtoToResource (ccResourceToUCProto R₂) κ C)) ≤ ε pZ κ) :
    UC.EmulatesDummyWithin (ccResourceToUCProto R₁) (ccResourceToUCProto R₂) pD ε := by
  refine ⟨ccConverterToUCAdv σ, hσ, fun C Z pZ hZ κ z => ?_⟩
  have hbound := hadv pZ C κ (ucEnvToDist Z κ z) (hZ κ z)
  rw [distAdvantage, ← exec_attachRight_id (ucEnvToDist Z κ z)
    (ucRoutedProtoToResource (ccResourceToUCProto R₁) κ C), ← ucAdvToConverter_dummy κ C] at hbound
  exact hbound

/-- Transfer a uniform call-bounded converter family `σ` and uniform routed `distAdvantage` bound
into call-bounded statistical `UC.EmulatesWithin` via dummy-adversary completeness (takes an
explicit family `σ` and bound `hadv` directly rather than pointwise `ConstructsWith`). -/
theorem emulatesWithin_of_routed_distAdvantage_le
    (R₁ : ℕ → Finset (Fin n) → Resource (UC.partySpec n In Out ⊕ₒ UC.netSpec NetQ₁ NetR₁))
    (R₂ : ℕ → Finset (Fin n) → Resource (UC.partySpec n In Out ⊕ₒ UC.netSpec NetQ₂ NetR₂))
    (σ : ℕ → Finset (Fin n) → Converter
      (UC.netSpec (UC.RoutedNetQ n In NetQ₂) (UC.RoutedNetR Out NetR₂))
      (UC.netSpec (UC.RoutedNetQ n In NetQ₁) (UC.RoutedNetR Out NetR₁)))
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0)
    (hσ : ∀ κ C, (σ κ C).machine.IsBounded (pD.eval κ))
    (hadv : ∀ pZ C κ D, ucDistClass pZ κ D →
      distAdvantage D (ucRoutedProtoToResource (ccResourceToUCProto R₁) κ C)
        ((σ κ C).attachRight (ucRoutedProtoToResource (ccResourceToUCProto R₂) κ C)) ≤ ε pZ κ) :
    UC.EmulatesWithin (ccResourceToUCProto R₁) (ccResourceToUCProto R₂)
      (UC.compSimPoly pD) (fun pA pZ => ε (UC.absorbPoly pZ pA)) :=
  (emulatesDummyWithin_of_routed_distAdvantage_le R₁ R₂ σ pD ε hσ hadv).emulatesWithin

end UCBridge

/-! ### Concrete instantiation: One-Time Pad constructing a confidential channel -/

section OneTimePad

/-- Honest-interface queries to a shared one-time secret key resource. -/
inductive KeyQuery where
  /-- Alice fetches the shared secret key. -/ | alice
  /-- Bob fetches the shared secret key. -/ | bob
  deriving DecidableEq
/-- Honest oracle interface of the shared secret key resource over `G`. -/
abbrev keyHonestSpec (G : Type) : KeyQuery → Type := fun _ => G
/-- Honest-interface queries to a one-shot channel from Alice to Bob over `G`. -/
inductive ChanHonestQ (G : Type) where
  /-- Alice sends a single message `m` (subsequent sends are ignored). -/ | send (m : G)
  /-- Bob reads the channel's pending message, if any. -/ | recv
  deriving DecidableEq
/-- Honest oracle interface of a one-shot channel over `G`. -/
abbrev chanHonestSpec (G : Type) : ChanHonestQ G → Type | .send _ => Unit | .recv => Option G
/-- Adversarial-interface query to an authenticated channel: Eve reads the payload. -/
inductive ChanEveQ where
  /-- Eve reads the payload currently on the channel, if any. -/ | eavesdrop
  deriving DecidableEq
/-- Adversarial oracle interface of an authenticated channel over `G`. -/
abbrev chanEveSpec (G : Type) : ChanEveQ → Type := fun _ => Option G
/-- Adversarial-interface query to an ideal confidential channel. -/
inductive ConfEveQ where
  /-- Eve checks whether Alice has sent a message yet. -/ | hasSent
  deriving DecidableEq
/-- Adversarial oracle interface of an ideal confidential channel (leaking only presence). -/
abbrev confEveSpec : ConfEveQ → Type := fun _ => Bool

/-- Shared uniform secret key resource over a finite additive group `G`, invisible to Eve. -/
@[expose] noncomputable def keyResource (G : Type) [AddCommGroup G] [Fintype G] :
    Resource (keyHonestSpec G ⊕ₒ OracleSpec.empty) :=
  ⟨{ State := G, init := ProbComp.uniform G
     handle | .inl .alice => fun k => pure (k, k) | .inl .bob => fun k => pure (k, k)
            | .inr e => Empty.elim e }⟩
/-- One-shot authenticated channel over `G`: Alice's first message reaches Bob and Eve verbatim. -/
@[expose] def authChannel (G : Type) : Resource (chanHonestSpec G ⊕ₒ chanEveSpec G) :=
  ⟨{ State := Option G, init := pure none
     handle | .inl (.send m) => fun st => pure ((), st.or (some m))
            | .inl .recv => fun st => pure (st, st) | .inr .eavesdrop => fun st => pure (st, st) }⟩
/-- One-shot ideal confidential channel over `G`: delivers to Bob and leaks presence to Eve. -/
@[expose] def confChannel (G : Type) : Resource (chanHonestSpec G ⊕ₒ confEveSpec) :=
  ⟨{ State := Option G, init := pure none
     handle | .inl (.send m) => fun st => pure ((), st.or (some m))
            | .inl .recv => fun st => pure (st, st)
            | .inr .hasSent => fun st => pure (st.isSome, st) }⟩
/-- One-time pad honest protocol converter: Alice sends `m + k`, Bob unmasks `c - k`. -/
@[expose] def otpConverter (G : Type) [AddCommGroup G] :
    Converter (keyHonestSpec G ⊕ₒ chanHonestSpec G) (chanHonestSpec G) :=
  ⟨{ State := PUnit, init := pure PUnit.unit
     handle
       | .send m => fun s => do
           let k ← ProbOracleComp.query (spec := keyHonestSpec G ⊕ₒ chanHonestSpec G) (.inl .alice)
           let _ ← ProbOracleComp.query (spec := keyHonestSpec G ⊕ₒ chanHonestSpec G)
             (.inr (.send (m + k)))
           return ((), s)
       | .recv => fun s => do
           match ← ProbOracleComp.query (spec := keyHonestSpec G ⊕ₒ chanHonestSpec G)
             (.inr .recv) with
           | none => return (none, s)
           | some c =>
               let k ← ProbOracleComp.query (spec := keyHonestSpec G ⊕ₒ chanHonestSpec G)
                 (.inl .bob)
               return (some (c - k), s) }⟩
/-- One-time pad adversarial simulator: samples a fresh uniform dummy ciphertext `cSim ∈ G`. -/
@[expose] noncomputable def otpSimulator (G : Type) [AddCommGroup G] [Fintype G] :
    Converter confEveSpec (OracleSpec.empty ⊕ₒ chanEveSpec G) :=
  ⟨{ State := G, init := ProbComp.uniform G
     handle | .inl e => Empty.elim e
            | .inr .eavesdrop => fun cSim => do
                let sent ← ProbOracleComp.query (spec := confEveSpec) .hasSent
                return (if sent then some cSim else none, cSim) }⟩
private noncomputable def otpLazyMachine (G : Type) [AddCommGroup G] [Fintype G] :
    UC.Machine OracleSpec.empty (chanHonestSpec G ⊕ₒ (OracleSpec.empty ⊕ₒ chanEveSpec G)) :=
  { State := Option (G × G), init := pure none
    handle
      | .inl (.send m) => fun
          | none => ProbOracleComp.sample (ProbComp.uniform G) >>= fun c => pure ((), some (m, c))
          | some mc => pure ((), some mc)
      | .inl .recv => fun st => pure (st.map Prod.fst, st) | .inr (.inl e) => Empty.elim e
      | .inr (.inr .eavesdrop) => fun st => pure (st.map Prod.snd, st) }
private theorem otp_equiv_lazy {G α : Type} [AddCommGroup G] [Fintype G]
    (M : UC.Machine OracleSpec.empty (chanHonestSpec G ⊕ₒ (OracleSpec.empty ⊕ₒ chanEveSpec G)))
    (before : G → M.State) (after : G → G → M.State) (enc : G → G → G)
    (henc : ∀ m, Function.Bijective (enc m))
    (hb_send : ∀ k m, (M.handle (.inl (.send m))).run (before k) = pure ((), after k m))
    (hb_recv : ∀ k, (M.handle (.inl .recv)).run (before k) = pure (none, before k))
    (hb_eav : ∀ k, (M.handle (.inr (.inr .eavesdrop))).run (before k) = pure (none, before k))
    (ha_send : ∀ k m m', (M.handle (.inl (.send m'))).run (after k m) = pure ((), after k m))
    (ha_recv : ∀ k m, (M.handle (.inl .recv)).run (after k m) = pure (some m, after k m))
    (ha_eav : ∀ k m, (M.handle (.inr (.inr .eavesdrop))).run (after k m) =
      pure (some (enc m k), after k m))
    (prog : ProbOracleComp (chanHonestSpec G ⊕ₒ (OracleSpec.empty ⊕ₒ chanEveSpec G)) α) :
    (ProbComp.uniform G).eval.bind (fun k =>
        (UC.Machine.closeEval (M.runFrom prog (before k))).map Prod.fst) =
      (UC.Machine.closeEval
        ((otpLazyMachine G).runFrom prog (none : (otpLazyMachine G).State))).map Prod.fst := by
  let L := otpLazyMachine G
  let s₀ : L.State := none
  change _ = (UC.Machine.closeEval (L.runFrom prog s₀)).map Prod.fst
  have hafter : ∀ (p : ProbOracleComp _ α) (k m : G),
      (UC.Machine.closeEval (M.runFrom p (after k m))).map Prod.fst =
        (UC.Machine.closeEval (L.runFrom p (some (m, enc m k) : L.State))).map Prod.fst := by
    intro p k m
    have hinter := UC.Machine.runFrom_intertwine M L (fun _ => True)
      (fun s₁ s₂ => s₁ = after k m ∧ s₂ = (some (m, enc m k) : L.State)) p
      (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
      (after k m) (some (m, enc m k) : L.State) ⟨rfl, rfl⟩
      (fun x => pure x.1) (fun x => pure x.1) (fun _ _ _ _ => rfl)
      (fun q _ _ _ _ _ ⟨hs₁, hs₂⟩ hcont => by
        rcases hs₁, hs₂ with ⟨rfl, rfl⟩
        rcases q with (m' | _) | (e | _)
        · erw [ha_send k m m', pure_bind, pure_bind]
          exact hcont () _ _ ⟨rfl, rfl⟩
        · erw [ha_recv k m, pure_bind, pure_bind]
          exact hcont (some m) _ _ ⟨rfl, rfl⟩
        · exact Empty.elim e
        · erw [ha_eav k m, pure_bind, pure_bind]
          exact hcont (some (enc m k)) _ _ ⟨rfl, rfl⟩)
    simpa only [← map_eq_pure_bind, UC.Machine.closeEval_map] using
      congrArg UC.Machine.closeEval hinter
  induction prog using ProbOracleComp.induction with
  | pure a =>
    simp only [UC.Machine.runFrom_pure, UC.Machine.closeEval_pure, PMF.pure_map, PMF.bind_const]
  | sample_bind n cont ih =>
    simp only [UC.Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
    pmf_swap
    exact ih _
  | query_bind q cont ih =>
    rcases q with (m | _) | (e | _)
    · have hR : (UC.Machine.closeEval (L.runFrom
            (ProbOracleComp.query (.inl (.send m)) >>= cont) s₀)).map Prod.fst =
          (ProbComp.uniform G).eval.bind fun c =>
            (UC.Machine.closeEval (L.runFrom (cont ()) (some (m, c) : L.State))).map Prod.fst := by
        rw [UC.Machine.closeEval_runFrom_query_bind]
        simp only [L, s₀, otpLazyMachine, StateT.run, UC.Machine.closeEval_bind,
          UC.Machine.closeEval_sample, UC.Machine.closeEval_pure, PMF.map_bind, PMF.bind_bind,
          PMF.pure_bind]
      simp only [UC.Machine.runFrom_query_bind_of_pure M (hb_send _ m), hafter, hR,
        ProbComp.eval_uniform]
      exact PMF.uniformOfFintype_bind_bijective (henc m) (fun _ => rfl)
    · have hL : (L.handle (.inl .recv)).run s₀ = pure (none, s₀) := rfl
      rw [UC.Machine.runFrom_query_bind_of_pure L hL]
      simpa only [UC.Machine.runFrom_query_bind_of_pure M (hb_recv _)] using ih none
    · exact Empty.elim e
    · have hL : (L.handle (.inr (.inr .eavesdrop))).run s₀ = pure (none, s₀) := rfl
      rw [UC.Machine.runFrom_query_bind_of_pure L hL]
      simpa only [UC.Machine.runFrom_query_bind_of_pure M (hb_eav _)] using ih none
/-- Exact game equivalence for the one-time pad against any adaptive distinguisher. -/
theorem otp_exec_eq (G : Type) [AddCommGroup G] [Fintype G]
    (D : Distinguisher (chanHonestSpec G ⊕ₒ (OracleSpec.empty ⊕ₒ chanEveSpec G))) :
    D.exec ((otpConverter G).attachLeft ((keyResource G).parTwo (authChannel G))) =
      D.exec ((otpSimulator G).attachRight (confChannel G)) := by
  let Mreal := ((otpConverter G).attachLeft ((keyResource G).parTwo (authChannel G))).machine
  let Mideal := ((otpSimulator G).attachRight (confChannel G)).machine
  have hreal : D.exec ((otpConverter G).attachLeft ((keyResource G).parTwo (authChannel G))) =
      (UC.Machine.closeEval
        ((otpLazyMachine G).runFrom D.program (none : (otpLazyMachine G).State))).map Prod.fst := by
    rw [Distinguisher.exec, Distinguisher.run, eval_run_eq_bind_fst Mreal (ProbComp.uniform G).eval
      (fun k => ((PUnit.unit, (k, (none : Option G))) : Mreal.State)) (by
        simp only [Mreal, otpConverter, keyResource, authChannel, Converter.attachLeft,
          Converter.liftLeft, Converter.attach, Resource.parTwo, UC.Machine.liftLeft,
          UC.Machine.comp, pmf_norm])]
    exact otp_equiv_lazy Mreal (fun k => ((PUnit.unit, (k, (none : Option G))) : Mreal.State))
      (fun k m => ((PUnit.unit, (k, some (m + k))) : Mreal.State))
      (fun m k => m + k) (fun m => (Equiv.addLeft m).bijective) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ _ => rfl) (fun k m => by
        change (pure (some (m + k - k), (PUnit.unit, (k, some (m + k)))) :
          ProbOracleComp OracleSpec.empty (Option G × Mreal.State)) = _
        rw [add_sub_cancel_right]) (fun _ _ => rfl) D.program
  have hideal : D.exec ((otpSimulator G).attachRight (confChannel G)) =
      (UC.Machine.closeEval
        ((otpLazyMachine G).runFrom D.program (none : (otpLazyMachine G).State))).map Prod.fst := by
    rw [Distinguisher.exec, Distinguisher.run, eval_run_eq_bind_fst Mideal (ProbComp.uniform G).eval
      (fun c => ((c, (none : Option G)) : Mideal.State)) (by
        simp only [Mideal, otpSimulator, confChannel, Converter.attachRight, Converter.liftRight,
          Converter.attach, UC.Machine.liftRight, UC.Machine.comp, pmf_norm])]
    exact otp_equiv_lazy Mideal (fun c => ((c, (none : Option G)) : Mideal.State))
      (fun c m => ((c, some m) : Mideal.State)) (fun _ c => c) (fun _ => Function.bijective_id)
      (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) D.program
  exact hreal.trans hideal.symm
/-- One-time pad constructs `confChannel` from `keyResource` and `authChannel` with exact error
`0`. -/
theorem otp_constructs_confChannel (G : Type) [AddCommGroup G] [Fintype G] :
    Constructs (otpConverter G) ((keyResource G).parTwo (authChannel G)) (confChannel G) 0 := by
  refine ⟨otpSimulator G, trivial, fun D _ => ?_⟩
  rw [distAdvantage_eq_zero_of_exec_eq (otp_exec_eq G D)]

end OneTimePad

/-! ### Checked negative witnesses (non-simulatable resources) -/

section NegativeWitnesses

/-- Broken dead channel dropping every sent message on `recv` and reporting `false` to Eve. -/
@[expose] def deadChannel (G : Type) : Resource (chanHonestSpec G ⊕ₒ confEveSpec) :=
  ⟨{ State := PUnit, init := pure PUnit.unit
     handle | .inl (.send _) => fun s => pure ((), s) | .inl .recv => fun s => pure (none, s)
            | .inr .hasSent => fun s => pure (false, s) }⟩
/-- Concrete two-query honest distinguisher checking whether Alice's message `m` reaches Bob. -/
@[expose] def deliveryDistinguisher {G : Type} [DecidableEq G] (m : G) :
    Distinguisher (chanHonestSpec G ⊕ₒ chanEveSpec G) where
  program := do
    let _ ← ProbOracleComp.query (.inl (.send m))
    let r ← ProbOracleComp.query (.inl .recv)
    return decide (r = some m)
/-- Exact advantage `1` negative witness: no simulator can simulate delivery on `deadChannel`. -/
theorem nonSimulatable_resource_advantage_one {G : Type} [DecidableEq G] (m : G)
    (σ : Converter confEveSpec (chanEveSpec G)) :
    distAdvantage (deliveryDistinguisher m)
      ((Converter.id (chanHonestSpec G)).attachLeft (authChannel G))
      (σ.attachRight (deadChannel G)) = 1 := by
  have hreal : (deliveryDistinguisher m).exec
      ((Converter.id (chanHonestSpec G)).attachLeft (authChannel G)) = PMF.pure true := by
    let s₀ : (authChannel G).machine.State := none
    let s₁ : (authChannel G).machine.State := some m
    rw [exec_attachLeft_id, Distinguisher.exec, Distinguisher.run, deliveryDistinguisher]
    dsimp only
    rw [UC.Machine.eval_run_of_init_pure _ _ (ProbComp.eval_pure s₀),
      UC.Machine.runFrom_query_bind_of_pure (authChannel G).machine (v := ((), s₁)) rfl,
      UC.Machine.runFrom_query_bind_of_pure (authChannel G).machine (v := (some m, s₁)) rfl,
      UC.Machine.runFrom_pure, UC.Machine.closeEval_pure, PMF.pure_map]
    simp only [decide_true]
  have hideal : (deliveryDistinguisher m).exec (σ.attachRight (deadChannel G)) =
      PMF.pure false := by
    let Mid := (σ.attachRight (deadChannel G)).machine
    rw [Distinguisher.exec, Distinguisher.run, deliveryDistinguisher]
    dsimp only
    rw [eval_run_eq_bind_fst Mid σ.machine.init.eval (fun sσ => ((sσ, PUnit.unit) : Mid.State)) (by
        simp only [Mid, deadChannel, Converter.attachRight, Converter.liftRight, Converter.attach,
          UC.Machine.liftRight, UC.Machine.comp, pmf_norm])]
    drop_uniform with sσ
    let s : Mid.State := (sσ, PUnit.unit)
    change (UC.Machine.closeEval (Mid.runFrom _ s)).map Prod.fst = _
    rw [UC.Machine.runFrom_query_bind_of_pure Mid (v := ((), s)) rfl,
      UC.Machine.runFrom_query_bind_of_pure Mid (v := (none, s)) rfl,
      UC.Machine.runFrom_pure, UC.Machine.closeEval_pure, PMF.pure_map]
    simp only [reduceCtorEq, decide_false]
  rw [distAdvantage, hreal, hideal, Game.advantage_pure_false]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
/-- No construction with error `< 1` can realize `deadChannel` from `authChannel`. -/
theorem not_constructs_deadChannel {G : Type} [Nonempty G] {ε : ℝ≥0} (hε : ε < 1) :
    ¬ Constructs (Converter.id (chanHonestSpec G)) (authChannel G) (deadChannel G) ε := by
  classical
  rintro ⟨σ, -, hadv⟩
  obtain ⟨m⟩ := ‹Nonempty G›
  have hle := hadv (deliveryDistinguisher m) trivial
  rw [nonSimulatable_resource_advantage_one m σ] at hle
  exact not_lt_of_ge hle hε
/-- Concrete eavesdropping distinguisher testing whether Eve recovers a uniform message `m ∈ G`. -/
@[expose] noncomputable def eavesdropDistinguisher (G : Type)
    [Fintype G] [Nonempty G] [DecidableEq G] :
    Distinguisher (chanHonestSpec G ⊕ₒ chanEveSpec G) where
  program := do
    let m ← ProbOracleComp.sample (ProbComp.uniform G)
    let _ ← ProbOracleComp.query (.inl (.send m))
    let e ← ProbOracleComp.query (.inr .eavesdrop)
    return decide (e = some m)
/-- Non-interference of `confChannel`: Eve's view after Alice sends `m` is independent of `m`. -/
theorem confChannel_liftRight_indep_msg {G α : Type} (prog : ProbOracleComp confEveSpec α)
    (m m₀ : G) :
    (confChannel G).machine.runFrom (UC.Machine.liftRightProgram (chanHonestSpec G) prog)
        (some m : (confChannel G).machine.State) =
      Prod.map _root_.id (fun _ => (some m : (confChannel G).machine.State)) <$>
        (confChannel G).machine.runFrom (UC.Machine.liftRightProgram (chanHonestSpec G) prog)
          (some m₀ : (confChannel G).machine.State) := by
  let s₁ : (confChannel G).machine.State := some m
  let s₀ : (confChannel G).machine.State := some m₀
  change (confChannel G).machine.runFrom _ s₁ =
    Prod.map _root_.id (fun _ => s₁) <$> (confChannel G).machine.runFrom _ s₀
  induction prog using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind k cont ih =>
    uc_norm
    exact bind_congr fun x => by rw [ih x, map_eq_pure_bind]
  | query_bind q cont ih =>
    cases q
    have h1 : ((confChannel G).machine.handle (.inr .hasSent)).run s₁ = pure (true, s₁) := rfl
    have h0 : ((confChannel G).machine.handle (.inr .hasSent)).run s₀ = pure (true, s₀) := rfl
    rw [UC.Machine.liftRightProgram_bind, UC.Machine.liftRightProgram_query,
      UC.Machine.runFrom_query_bind_of_pure _ h1, UC.Machine.runFrom_query_bind_of_pure _ h0]
    exact ih true
/-- Confidentiality negative witness: plaintext transmission over `authChannel G` cannot be
simulated on `confChannel G`; every simulator suffers advantage `≥ 1 - (Fintype.card G : ℝ≥0)⁻¹`. -/
theorem plaintextChannel_eavesdrop_advantage_ge
    (G : Type) [Fintype G] [Nonempty G] [DecidableEq G]
    (σ : Converter confEveSpec (chanEveSpec G)) :
    1 - (Fintype.card G : ℝ≥0)⁻¹ ≤
      distAdvantage (eavesdropDistinguisher G)
        ((Converter.id (chanHonestSpec G)).attachLeft (authChannel G))
        (σ.attachRight (confChannel G)) := by
  obtain ⟨m₀⟩ := ‹Nonempty G›
  let Mid := (σ.attachRight (confChannel G)).machine
  have hreal : (eavesdropDistinguisher G).exec
      ((Converter.id (chanHonestSpec G)).attachLeft (authChannel G)) = PMF.pure true := by
    rw [exec_attachLeft_id, Distinguisher.exec, Distinguisher.run, eavesdropDistinguisher]
    dsimp only
    rw [UC.Machine.eval_run_sample_bind]
    drop_uniform with m
    rw [UC.Machine.eval_run_of_init_pure _ _
      (ProbComp.eval_pure (none : (authChannel G).machine.State))]
    erw [UC.Machine.runFrom_query_bind_of_pure (authChannel G).machine
      (v := ((), (some m : (authChannel G).machine.State))) rfl,
      UC.Machine.runFrom_query_bind_of_pure (authChannel G).machine
        (v := (some m, (some m : (authChannel G).machine.State))) rfl,
      UC.Machine.runFrom_pure, UC.Machine.closeEval_pure, PMF.pure_map]
    simp only [decide_true]
  let μ : PMF (Option G) := σ.machine.init.eval.bind fun sσ =>
    (UC.Machine.closeEval ((confChannel G).machine.runFrom
      (UC.Machine.liftRightProgram (chanHonestSpec G) ((σ.machine.handle .eavesdrop).run sσ))
      (some m₀ : (confChannel G).machine.State))).map (fun ((e, _), _) => e)
  have hideal : (eavesdropDistinguisher G).exec (σ.attachRight (confChannel G)) =
      μ.bind fun e => (PMF.uniformOfFintype G).map (fun m => decide (e = some m)) := by
    rw [Distinguisher.exec, Distinguisher.run, eavesdropDistinguisher,
      UC.Machine.eval_run_sample_bind, ProbComp.eval_uniform]
    have hpt : ∀ m : G, (Mid.run (ProbOracleComp.query (.inl (.send m)) >>= fun _ =>
        ProbOracleComp.query (.inr .eavesdrop) >>= fun e => pure (decide (e = some m)))).eval =
        μ.bind (fun e => PMF.pure (decide (e = some m))) := fun m => by
      rw [eval_run_eq_bind_fst Mid σ.machine.init.eval (fun sσ => ((sσ, none) : Mid.State)) (by
        simp only [Mid, confChannel, Converter.attachRight, Converter.liftRight, Converter.attach,
          UC.Machine.liftRight, UC.Machine.comp, pmf_norm])]
      simp only [μ, pmf_norm]
      refine congrArg (PMF.bind σ.machine.init.eval) (funext fun sσ => ?_)
      let s₁ : Mid.State := (sσ, some m)
      erw [UC.Machine.runFrom_query_bind_of_pure Mid (v := ((), s₁)) rfl,
        UC.Machine.closeEval_runFrom_query_bind]
      have h2 : (Mid.handle (.inr .eavesdrop)).run s₁ = Equiv.prodAssoc _ _ _ <$>
          (confChannel G).machine.runFrom (UC.Machine.liftRightProgram (chanHonestSpec G)
            ((σ.machine.handle .eavesdrop).run sσ)) (some m : (confChannel G).machine.State) := rfl
      rw [h2, confChannel_liftRight_indep_msg _ m m₀]
      erw [Functor.map_map, UC.Machine.closeEval_map, PMF.bind_map, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ((e, _), _) => ?_)
      simp only [UC.Machine.runFrom_pure, UC.Machine.closeEval_pure, PMF.pure_map, Function.comp]
      rfl
    change (PMF.uniformOfFintype G).bind (fun m => (Mid.run _).eval) = _
    simp only [hpt]
    pmf_swap
  rw [distAdvantage, hreal, hideal, Game.advantage_pure_true_left, Game.failProbability_eq]
  refine tsub_le_tsub_left ?_ 1
  have hle : (μ.bind fun e => (PMF.uniformOfFintype G).map (fun m => decide (e = some m))) true ≤
      (Fintype.card G : ENNReal)⁻¹ := by
    rw [PMF.bind_apply]
    refine (tsum_le_tsum fun e =>
      mul_le_mul_of_nonneg_left (c := (Fintype.card G : ENNReal)⁻¹) ?_ zero_le).trans_eq ?_
    · rw [← PMF.bind_pure_comp]
      exact PMF.uniformOfFintype_bind_pure_apply_true_le fun m₁ hm₁ m₂ hm₂ => by
        simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hm₁ hm₂
        exact Option.some.inj (hm₁.symm.trans hm₂)
    · rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  ennreal_to_nnreal [Game.succProbability] using hle
/-- Plaintext over `authChannel G` cannot construct `confChannel G` with error `< 1 - 1 / |G|`. -/
theorem plaintextChannel_not_constructs_confChannel (G : Type) [Fintype G] [Nonempty G] {ε : ℝ≥0}
    (hε : ε < 1 - (Fintype.card G : ℝ≥0)⁻¹) :
    ¬ Constructs (Converter.id (chanHonestSpec G)) (authChannel G) (confChannel G) ε := by
  classical
  rintro ⟨σ, -, hadv⟩
  exact not_lt_of_ge
    ((plaintextChannel_eavesdrop_advantage_ge G σ).trans (hadv (eavesdropDistinguisher G) trivial))
    hε

/-! #### Checked non-vacuity and negative examples -/

private example :
    Constructs ((Converter.id (chanHonestSpec (ZMod 2))).comp (otpConverter (ZMod 2)))
      ((keyResource (ZMod 2)).parTwo (authChannel (ZMod 2))) (confChannel (ZMod 2)) (0 + 0) :=
  Constructs.comp_serial (otp_constructs_confChannel (ZMod 2)) (Constructs.refl _)
private example :
    Constructs ((otpConverter (ZMod 2)).par (otpConverter (ZMod 2)))
      (((keyResource (ZMod 2)).parTwo (authChannel (ZMod 2))).parTwo
        ((keyResource (ZMod 2)).parTwo (authChannel (ZMod 2))))
      ((confChannel (ZMod 2)).parTwo (confChannel (ZMod 2))) 0 := by
  simpa only [add_zero] using
    Constructs.comp_parallel (otp_constructs_confChannel (ZMod 2))
      (otp_constructs_confChannel (ZMod 2))
private example :
    ¬ Constructs (Converter.id (chanHonestSpec (ZMod 2)))
      (authChannel (ZMod 2)) (deadChannel (ZMod 2)) 0 :=
  not_constructs_deadChannel (G := ZMod 2) (by norm_num)
private example :
    ¬ Constructs (Converter.id (chanHonestSpec (ZMod 2)))
      (authChannel (ZMod 2)) (confChannel (ZMod 2)) 0 :=
  plaintextChannel_not_constructs_confChannel (ZMod 2) (by rw [ZMod.card 2]; norm_num)
private example (σ : Converter confEveSpec (chanEveSpec (ZMod 2))) :
    (1 / 2 : ℝ≥0) ≤ distAdvantage (eavesdropDistinguisher (ZMod 2))
      ((Converter.id (chanHonestSpec (ZMod 2))).attachLeft (authChannel (ZMod 2)))
      (σ.attachRight (confChannel (ZMod 2))) := by
  have h := plaintextChannel_eavesdrop_advantage_ge (ZMod 2) σ
  have hval : (1 : ℝ≥0) - (Fintype.card (ZMod 2) : ℝ≥0)⁻¹ = 1 / 2 := by
    rw [ZMod.card 2]; apply NNReal.eq; norm_num
  rwa [hval] at h

end NegativeWitnesses

end Cslib.Crypto.Models.ConstructiveCrypto
