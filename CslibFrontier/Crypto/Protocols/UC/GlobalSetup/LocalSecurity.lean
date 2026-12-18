/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Local

/-!
# Classical security without a global setup

The empty global port preserves and reflects call-bounded emulation, dummy-adversary emulation,
and ideal-functionality realization in both concrete and asymptotic forms. The forward direction
projects an arbitrary global simulator back to a local one; the reverse direction also projects
the adversary and tester. In each case the simulator is chosen before the corruption set, tester,
and auxiliary input. Embedding plain adversaries and environments via `Ambient.adversary` and
`Ambient.environment` also preserves exact call budgets for any setup interface `B`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Ambient

open scoped NNReal

variable {n : ℕ} {In Out NQ NR AQ AR J Q α : Type} {I : J → Type} {B : Q → Type}

private def remove : (j : J ⊕ Empty) → ProbOracleComp I ((I ⊕ₒ OracleSpec.empty) j)
  | .inl i => ProbOracleComp.query i
  | .inr e => e.elim

private theorem extra_remove (p : ProbOracleComp (I ⊕ₒ OracleSpec.empty) α) :
    ProbOracleComp.simulate (extra OracleSpec.empty) (ProbOracleComp.simulate remove p)
      = p := by
  rw [ProbOracleComp.simulate_simulate]
  refine Eq.trans ?_ (ProbOracleComp.simulate_query_self _)
  congr 1
  funext q
  rcases q with i | e
  · erw [remove, ProbOracleComp.simulate_query]
    rfl
  · exact e.elim

private theorem bound_extra (B : Q → Type) (p : ProbOracleComp I α) (m : ℕ) :
    OracleComp.IsQueryBounded (ProbOracleComp.simulate (extra B) p) m ↔
      OracleComp.IsQueryBounded p m := by
  induction p generalizing m with
  | pure a => exact iff_of_true (.pure a m) (.pure a m)
  | liftBind q cont ih =>
    rcases q with k | i
    · have h1 : PFunctor.FreeM.liftBind (Sum.inl k) cont =
          ProbOracleComp.sample (ProbComp.unifFin k) >>= cont := by
        rw [ProbOracleComp.sample_unifFin]
        rfl
      have hq : ProbOracleComp.simulate (extra B) (PFunctor.FreeM.liftBind (Sum.inl k) cont) =
          PFunctor.FreeM.liftBind (Sum.inl k) fun a =>
            ProbOracleComp.simulate (extra B) (cont a) := by
        rw [h1, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
          ProbOracleComp.sample_unifFin]
        rfl
      rw [hq]
      simp only [OracleComp.IsQueryBounded, OracleComp.IsCostBounded.liftBind_iff]
      exact and_congr_right fun _ => forall_congr' fun a => ih a _
    · have h2 : PFunctor.FreeM.liftBind (Sum.inr i) cont = ProbOracleComp.query i >>= cont := rfl
      have hq : ProbOracleComp.simulate (extra B) (PFunctor.FreeM.liftBind (Sum.inr i) cont) =
          PFunctor.FreeM.liftBind (Sum.inr (Sum.inl i)) fun a =>
            ProbOracleComp.simulate (extra B) (cont a) := by
        rw [h2, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
        rfl
      rw [hq]
      simp only [OracleComp.IsQueryBounded, OracleComp.IsCostBounded.liftBind_iff]
      exact and_congr_right fun _ => forall_congr' fun a => ih a _

private def restrict (M : Machine (I ⊕ₒ OracleSpec.empty) (netSpec AQ AR)) :
    Machine I (netSpec AQ AR) where
  State := M.State
  init := M.init
  handle q s := ProbOracleComp.simulate remove ((M.handle q).run s)

private theorem adversary_surjective :
    Function.Surjective (adversary (n := n) (NQ := NQ) (NR := NR) (AQ := AQ) (AR := AR)
      OracleSpec.empty) := by
  intro A
  refine ⟨fun κ C => restrict (A κ C), ?_⟩
  unfold adversary extend restrict
  simp only [StateT.run, extra_remove]

private theorem environment_surjective :
    Function.Surjective (environment (n := n) (In := In) (Out := Out)
      (AQ := AQ) (AR := AR) OracleSpec.empty) := by
  intro Z
  refine ⟨fun κ z => ProbOracleComp.simulate remove (Z κ z), ?_⟩
  unfold environment
  simp only [extra_remove]

/-- The injected adversary retains its exact activation bound over any setup interface `B`. -/
theorem adversary_polyBounded (B : Q → Type) (A : Adversary n AQ AR NQ NR) (p : Polynomial ℕ) :
    (adversary B A).PolyBounded p ↔ A.PolyBounded p :=
  forall_congr' fun κ => forall_congr' fun C =>
    and_congr_right fun _ => forall_congr' fun q => forall_congr' fun s =>
      bound_extra B (((A κ C).handle q).run s) _

/-- The injected environment retains its exact execution bound over any setup interface `B`. -/
theorem environment_polyBounded (B : Q → Type) (Z : Environment n In Out AQ AR) (p : Polynomial ℕ) :
    (environment B Z).PolyBounded p ↔ Z.PolyBounded p :=
  forall_congr' fun κ => forall_congr' fun z => bound_extra B (Z κ z) _

/-- Empty global setup preserves and reflects emulation with the same concrete bounds. -/
theorem gEmulatesWithin_empty_iff {MQ MR : Type} (π : Protocol n In Out NQ NR)
    (φ : Protocol n In Out MQ MR) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) :
    GEmulatesWithin emptySetup π φ g ε ↔ EmulatesWithin π φ g ε := by
  simp only [GEmulatesWithin, EmulatesWithin, adversary_surjective.forall,
    adversary_surjective.exists, environment_surjective.forall, adversary_polyBounded,
    environment_polyBounded, gAdvantage, advantage, globalExec_empty]

/-- Empty global setup preserves and reflects concrete dummy-adversary emulation with identical
simulator budget and error. -/
theorem gEmulatesDummyWithin_empty_iff {MQ MR : Type} (π : Protocol n In Out NQ NR)
    (φ : Protocol n In Out MQ MR) (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) :
    GEmulatesDummyWithin emptySetup π φ pD ε ↔ EmulatesDummyWithin π φ pD ε := by
  have hdummy : gDummyAdversary n (RoutedNetQ n In NQ) (RoutedNetR Out NR) OracleSpec.empty =
      adversary OracleSpec.empty (dummyAdversary n (RoutedNetQ n In NQ) (RoutedNetR Out NR)) :=
    (adversary_dummyAdversary OracleSpec.empty).symm
  simp only [GEmulatesDummyWithin, EmulatesDummyWithin, hdummy, adversary_surjective.exists,
    environment_surjective.forall, adversary_polyBounded, environment_polyBounded,
    gAdvantage, advantage, globalExec_empty]

/-- Empty global setup preserves and reflects concrete ideal-functionality realization with
identical simulator overhead and error. -/
theorem gRealizesWithin_empty_iff {BackQ BackR : Type} (π : Protocol n In Out NQ NR)
    (F : IdealFunctionality n In Out BackQ BackR) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) :
    GRealizesWithin emptySetup π F g ε ↔ RealizesWithin π F g ε :=
  gEmulatesWithin_empty_iff π F.toProtocol g ε

/-- Empty global setup preserves and reflects asymptotic UC emulation. -/
theorem gEmulates_empty_iff {MQ MR : Type} (π : Protocol n In Out NQ NR)
    (φ : Protocol n In Out MQ MR) :
    GEmulates emptySetup π φ ↔ Emulates π φ := by
  simp only [GEmulates, Emulates, adversary_surjective.forall, adversary_surjective.exists,
    environment_surjective.forall, adversary_polyBounded, environment_polyBounded,
    gAdvantage, advantage, globalExec_empty]

/-- Empty global setup preserves and reflects asymptotic dummy-adversary UC emulation. -/
theorem gEmulatesDummy_empty_iff {MQ MR : Type} (π : Protocol n In Out NQ NR)
    (φ : Protocol n In Out MQ MR) :
    GEmulatesDummy emptySetup π φ ↔ EmulatesDummy π φ := by
  rw [← gEmulates_iff_gEmulatesDummy, ← emulates_iff_emulatesDummy, gEmulates_empty_iff]

/-- Empty global setup preserves and reflects asymptotic ideal-functionality UC realization. -/
theorem gRealizes_empty_iff {BackQ BackR : Type} (π : Protocol n In Out NQ NR)
    (F : IdealFunctionality n In Out BackQ BackR) :
    GRealizes emptySetup π F ↔ Realizes π F :=
  gEmulates_empty_iff π F.toProtocol

end Cslib.Crypto.Protocols.UC.Ambient
