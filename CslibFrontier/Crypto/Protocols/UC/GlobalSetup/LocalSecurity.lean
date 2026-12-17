/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Local
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount

/-!
# Classical security without a global setup

The empty global port preserves and reflects call-bounded emulation. The forward
direction projects an arbitrary global simulator back to a local one. The reverse
direction also projects the adversary and tester. In each case the simulator is
chosen before the corruption set, tester and auxiliary input.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Ambient

open scoped NNReal

variable {n : ℕ} {In Out NQ NR AQ AR J α : Type} {I : J → Type}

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

private theorem bound_extra (p : ProbOracleComp I α) (m : ℕ) :
    OracleComp.IsQueryBounded (ProbOracleComp.simulate (extra OracleSpec.empty) p) m ↔
      OracleComp.IsQueryBounded p m := by
  constructor
  · intro h
    have hr : ProbOracleComp.simulate remove
        (ProbOracleComp.simulate (extra OracleSpec.empty) p) = p := by
      rw [ProbOracleComp.simulate_simulate]
      refine Eq.trans ?_ (ProbOracleComp.simulate_query_self _)
      congr 1
    rw [← hr]
    refine ProbOracleComp.isQueryBounded_simulate_withSamples ?_ h
    rintro (i | e)
    · exact .query _
    · exact e.elim
  · intro h
    exact ProbOracleComp.isQueryBounded_simulate_withSamples (fun _ => .query _) h

private def restrict (M : Machine (I ⊕ₒ OracleSpec.empty) (netSpec AQ AR)) :
    Machine I (netSpec AQ AR) where
  State := M.State
  init := M.init
  handle q s := ProbOracleComp.simulate remove ((M.handle q).run s)

private theorem adversary_surjective :
    Function.Surjective (adversary (n := n) (In := In) (Out := Out)
      (NQ := NQ) (NR := NR) (AQ := AQ) (AR := AR)) := by
  intro A
  refine ⟨fun κ C => restrict (A κ C), ?_⟩
  unfold adversary extend restrict
  simp only [StateT.run, extra_remove]

private theorem environment_surjective :
    Function.Surjective (environment (n := n) (In := In) (Out := Out)
      (AQ := AQ) (AR := AR)) := by
  intro Z
  refine ⟨fun κ z => ProbOracleComp.simulate remove (Z κ z), ?_⟩
  unfold environment
  simp only [extra_remove]

/-- The injected adversary retains its exact activation bound. -/
theorem adversary_polyBounded (A : ExecAdversary n In Out NQ NR AQ AR) (p : Polynomial ℕ) :
    (adversary A).PolyBounded p ↔ A.PolyBounded p :=
  forall_congr' fun κ => forall_congr' fun C =>
    and_congr_right fun _ => forall_congr' fun q => forall_congr' fun s =>
      bound_extra (((A κ C).handle q).run s) _

/-- The injected environment retains its exact execution bound. -/
theorem environment_polyBounded (Z : Environment n In Out AQ AR) (p : Polynomial ℕ) :
    (environment Z).PolyBounded p ↔ Z.PolyBounded p :=
  forall_congr' fun κ => forall_congr' fun z => bound_extra (Z κ z) _

/-- Empty global setup preserves and reflects emulation with the same concrete bounds. -/
theorem gEmulatesWithin_empty_iff {MQ MR : Type} (π : Protocol n In Out NQ NR)
    (φ : Protocol n In Out MQ MR) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) :
    GEmulatesWithin emptySetup π φ g ε ↔ EmulatesWithin π φ g ε := by
  simp only [GEmulatesWithin, EmulatesWithin, adversary_surjective.forall,
    adversary_surjective.exists, environment_surjective.forall, adversary_polyBounded,
    environment_polyBounded, gAdvantage, advantage, globalExec_empty]

end Cslib.Crypto.Protocols.UC.Ambient
