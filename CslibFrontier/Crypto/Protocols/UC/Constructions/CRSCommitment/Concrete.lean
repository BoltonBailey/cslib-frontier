/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Security

/-!
# Concrete Corrupt-Committer Security for CRS-Hybrid Dual-Mode DDH UC Commitment

Original library infrastructure (no cited theorem) packaging the unconditional concrete UC
real-vs-ideal bound for `crsCommitProtocol F d` realizing `fcom` (`CRSCommitment.Security`) in the
single-session local $\mathcal{F}_{\mathrm{crs}}$-hybrid pull-based word-port UC model (`#11047`,
`#6043`, `#4088`):

* `crsCommit_corrupt_indistinguishableWithin`: unconditional `Game.IndistinguishableWithin` bound
  over an arbitrary tester admissibility predicate `Within` whenever committer `0 ∈ C` (`0` for
  `C = {0, 1}` and statistical `(F.order (d κ))⁻¹ + 1 / 2 ^ κ` for `C = {0}`).

## Main results

* `Cslib.Crypto.Protocols.UC.crsCommit_corrupt_indistinguishableWithin`: unconditional
  `Game.IndistinguishableWithin` security for corrupt-committer sets `0 ∈ C`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]:
  $\mathcal{F}_{\mathrm{crs}}$-hybrid UC commitment context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Unconditional corrupt-committer UC bound -/

/-- Unconditional concrete `Game.IndistinguishableWithin` bound whenever committer `0 ∈ C` over
an arbitrary resource predicate `Within`: `0` for `C = {0, 1}` and statistical
`(F.order (d κ))⁻¹ + 1 / 2 ^ κ` for `C = {0}`. -/
theorem crsCommit_corrupt_indistinguishableWithin {F : PrimeOrderGroupFamily} (d : ℕ → F.Desc)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR
      AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) {Res : Type*}
    (Within : ℕ → Res →
      Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR × Computational.Sampler → Prop) :
    Game.IndistinguishableWithin
      (fun tester κ => Computational.sampled (exec (crsCommitProtocol F d) A C tester.1) tester.2 κ)
      (fun tester κ =>
        Computational.sampled (exec fcom.toProtocol (compSim (crsCommitSim F d) A) C tester.1)
          tester.2 κ)
      Within
      (fun κ _ =>
        if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) := by
  intro κ _ tester _
  simp only [Computational.sampled]
  have hreal (z) := exec_eq_exec_dummy (crsCommitProtocol F d) A C tester.1 κ z
  have hideal (z) := exec_compSim fcom.toProtocol (crsCommitSim F d) A C tester.1 κ z
  simpa only [hreal, hideal, h0, ↓reduceIte] using
    advantage_crsCommit_dummy_le F d C (absorbAdversary C A tester.1) tester.2 κ

end Cslib.Crypto.Protocols.UC
