/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

public import CslibFrontier.GameTheory.Security.ProtocolAdoption
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Checked instances and boundary witnesses for security protocol adoption games

Concrete non-vacuous checks for `CslibFrontier.GameTheory.Security.ProtocolAdoption`:

1. **5-agent symmetric DNSSEC-like bootstrapping trap (`v(k) = k`, `r = 0`, `c = 5/2`):**
   * Zero adoption and universal adoption are both strict pure Nash equilibria, universal adoption
     strictly Pareto-dominates zero adoption and is a Strong Nash equilibrium, zero adoption fails
     `IsStrongEquilibrium`, and no partial-adoption profile is a pure Nash equilibrium.
   * A club/organization `C = {0, 1, 2}` of size `3` reaches critical mass (`3 > 5/2`), has a
     strictly beneficial coalitional deviation from zero adoption, and tips the remaining two
     endpoints to universal adoption in one wave.
2. **SSH/IPsec intraorganizational-benefit bootstrapping (`Fin 5`):**
   * Giving a 2-endpoint organization `{0, 1}` intraorganizational benefit `intrinsic = 3` (while
     outsiders have `intrinsic = 0`, `adoptCost = 5/2`, `netBenefit k = k`) eliminates the
     zero-adoption trap, reaches universal adoption in 2 waves, and makes `fun _ => true` the
     **unique** pure Nash equilibrium.
3. **Heterogeneous boundary witness (`Fin 2`):**
   * When agents have asymmetric adoption costs (`adoptCost = ![1/2, 5/2]`, `netBenefit k = k`),
     the partial profile `![true, false]` is a strict pure Nash equilibrium, confirming that
     symmetry is essential for `eq_const_of_isPureNash_symmetricAdoptionSpec`.
-/

public section

namespace CslibFrontierTests.GameTheory.ProtocolAdoption

open Cslib.GameTheory Finset

/-- Linear network externality `v(k) = (k : ℝ)`. -/
abbrev linearExt (k : ℕ) : ℝ := (k : ℝ)

theorem strictMono_linearExt : StrictMono linearExt := fun _ _ h => Nat.cast_lt.mpr h

/-- Five-agent symmetric protocol adoption instance (`r = 0`, `c = 5/2`, `v(k) = k`). -/
noncomputable abbrev dnssecTrap : ProtocolAdoptionSpec (Fin 5) :=
  symmetricAdoptionSpec (Fin 5) 0 (5 / 2) linearExt

theorem dnssecTrap_and_club_checked :
    dnssecTrap.toPayoffGame.IsStrictPureNash (fun _ => false) ∧
    dnssecTrap.toPayoffGame.IsStrictPureNash (fun _ => true) ∧
    dnssecTrap.toCostGame.IsStrongNash (fun _ => true) ∧
    ¬ dnssecTrap.toCostGame.IsStrongEquilibrium (fun _ => false) ∧
    ¬ dnssecTrap.toPayoffGame.IsPureNash ![true, true, false, false, false] ∧
    dnssecTrap.toCostGame.IsStrictlyBeneficialDeviation (fun _ => false) {0, 1, 2}
      (fun _ => true) ∧
    dnssecTrap.bestResponseLow (fun _ => strictMono_linearExt.monotone)
      (fun i => decide (i ∈ ({0, 1, 2} : Finset (Fin 5)))) = (fun _ => true) := by
  have hMono : ∀ i : Fin 5, Monotone (dnssecTrap.netBenefit i) :=
    fun _ => strictMono_linearExt.monotone
  obtain ⟨hFalse, hTrue, _, hStrong, hNotStrong⟩ :=
    dnssecTrap.bootstrappingTrap_and_strongNash hMono
      (fun _ => by norm_num [dnssecTrap, symmetricAdoptionSpec, linearExt])
      (fun _ => by norm_num [dnssecTrap, symmetricAdoptionSpec, linearExt])
  have hNoPartial : ¬ dnssecTrap.toPayoffGame.IsPureNash ![true, true, false, false, false] := by
    intro hN
    rcases eq_const_of_isPureNash_symmetricAdoptionSpec strictMono_linearExt hN with hT | hF
    · have h2 := hT 2; simp at h2
    · have h0 := hF 0; simp at h0
  have hCard : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
  obtain ⟨hDev, hWave, _⟩ :=
    dnssecTrap.club_bootstrapping_and_tipping hMono (C := {0, 1, 2}) (by decide)
      (fun _ _ => by rw [hCard]; norm_num [dnssecTrap, symmetricAdoptionSpec, linearExt])
      (fun _ _ => by rw [hCard]; norm_num [dnssecTrap, symmetricAdoptionSpec, linearExt])
  exact ⟨hFalse, hTrue, hStrong, hNotStrong, hNoPartial, hDev, hWave⟩

/-- Five-agent SSH/IPsec organizational-bootstrapping instance: endpoints `{0, 1}` receive
intraorganizational benefit `3` (`> 5/2`), outsiders receive `0`, and `v(k) = k`. -/
noncomputable abbrev sshOrgBootstrap : ProtocolAdoptionSpec (Fin 5) where
  adoptCost := fun _ => 5 / 2
  intrinsic := fun i => if i ∈ ({0, 1} : Finset (Fin 5)) then 3 else 0
  netBenefit := fun _ => linearExt

theorem sshOrgBootstrap_unique_equilibrium :
    (sshOrgBootstrap.bestResponseLow (fun _ => strictMono_linearExt.monotone))^[2]
      (fun _ => false) = (fun _ => true) ∧
    sshOrgBootstrap.toPayoffGame.IsStrictPureNash (fun _ => true) ∧
    (∀ s, sshOrgBootstrap.toPayoffGame.IsPureNash s → s = fun _ => true) := by
  have hCard : ({0, 1} : Finset (Fin 5)).card = 2 := by decide
  exact sshOrgBootstrap.intraorg_bootstrapping_unique_equilibrium
    (fun _ => strictMono_linearExt.monotone) (C := {0, 1})
    (fun i hi => by simp only [hi, ↓reduceIte, linearExt]; norm_num)
    (fun j hj => by simp only [hj, ↓reduceIte, hCard, linearExt]; norm_num)

/-- Boundary witness: heterogeneous costs (`adoptCost = ![1/2, 5/2]`) admit the non-extreme strict
pure Nash equilibrium `![true, false]`. -/
theorem heterogeneous_partial_pureNash :
    let G : ProtocolAdoptionSpec (Fin 2) := {
      adoptCost := ![1 / 2, 5 / 2]
      intrinsic := fun _ => 0
      netBenefit := fun _ => linearExt
    }
    G.toPayoffGame.IsStrictPureNash ![true, false] := by
  intro G
  rw [G.isStrictPureNash_toPayoffGame_iff]
  have hcnt : ProtocolAdoptionSpec.adopterCount ![true, false] = 1 := by decide
  intro i
  rw [hcnt]
  fin_cases i
  · exact ⟨fun _ => by norm_num [G, linearExt], fun h => by simp at h⟩
  · exact ⟨fun h => by simp at h, fun _ => by norm_num [G, linearExt]⟩

end CslibFrontierTests.GameTheory.ProtocolAdoption
