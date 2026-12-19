/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Reduction.RealWorld
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Reduction.IdealWorld
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Reduction.MultiDDH

/-!
# Concrete tight single-DDH reduction for all-honest multi-session UC DHKE

This module re-exports the all-honest (`C = ∅`) multi-session Diffie–Hellman reduction hierarchy
(`Reduction.Defs`, `Reduction.RealWorld`, `Reduction.IdealWorld`, `Reduction.MultiDDH`) and proves
the headline **tight single-DDH** concrete advantage bound `advantage_dhMulti_le_of_queryBounded`
for the shared-setup lazy multi-session Diffie–Hellman protocol `dhMultiReal F gen SID` against
`fkeGroupMulti F gen SID` and `dhMultiSim F SID` (#11047, #8377, #6043, #5293).

Using `SSP.parFinLazy` and first-touch slot allocation (`SSP.allocMachine`), any
`Q κ`-query-bounded interaction with the per-session Diffie–Hellman tuple oracle collapses to
`Q κ + 1` pre-sampled independent sessions, whose joint distinguishing advantage reduces directly
via `PrimeOrderGroupFamily.MultiDDH` to **one** `PrimeOrderGroupFamily.DDH` call
(`multiDDHToDDHDistinguisher`) with **DDH factor `1`** (no `Q κ` session-count loss factor on the
DDH advantage), plus the expected inverse group order
`(∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal` and exponent/shift approximation error
`10 * (Q κ + 1) / 2 ^ κ`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DhTriple`, `Cslib.Crypto.Protocols.UC.DhMultiTriples`: public
  per-session tuple and multi-tuple challenge container exported for PPT certification without
  `import all` (sharing `Cslib.Crypto.Protocols.UC.DhFlags`).
* `Cslib.Crypto.Protocols.UC.dhMultiChallenge`: all-honest (`C = ∅`) executable word-model
  challenge machine backing the Multi-DDH distinguisher.
* `Cslib.Crypto.Protocols.UC.dhMultiMultiDDHDistinguisher`: explicit `MultiDDHDistinguisher` built
  from `(Q, A, Z, aux)`.
* `Cslib.Crypto.Protocols.UC.dhMultiDistinguisherOfQueryBounded`: explicit single-DDH
  random-self-reduction distinguisher built via `multiDDHToDDHDistinguisher`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_dhMultiReal_empty`,
  `Cslib.Crypto.Protocols.UC.eval_exec_dhMultiIdeal_empty`: exact lazy `parFinLazy` tuple-world
  identities for the all-honest real and ideal multi-session executions.
* `Cslib.Crypto.Protocols.UC.advantage_dhMulti_prog_le_of_queryBounded`,
  `Cslib.Crypto.Protocols.UC.advantage_dhMulti_le_of_queryBounded`: tight factor-`1` concrete DDH
  reduction bounds (`DDH + E[1/|G|] + 10 * (Q κ + 1) / 2 ^ κ`).

## References

* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002.
* [R. Canetti, *Universally Composable Security*][Canetti2020].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 and Section 10.11 (Exercise 10.11, Multi-DDH random self-reducibility).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped ENNReal NNReal

/-- **Tight single-DDH concrete reduction for all-honest multi-session UC DHKE** (#11047, #8377,
#6043, #5293): for any `Q κ`-query-bounded absorbed execution `absorbAdversary ∅ A Z κ aux`, the
all-honest (`C = ∅`) distinguishing advantage between `dhMultiReal F gen SID` with `A` and
`(fkeGroupMulti F gen SID).toProtocol` with `compSim (dhMultiSim F SID) A` is bounded by **1** ×
the DDH advantage of `dhMultiDistinguisherOfQueryBounded F SID Q A Z aux` plus the expected
inverse group order and `10 * (Q κ + 1) / 2 ^ κ`. -/
theorem advantage_dhMulti_le_of_queryBounded (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (Q : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (aux : List Bool)
    (hQ : ProbOracleComp.IsQueryBounded (absorbAdversary ∅ A Z κ aux) (Q κ)) :
    advantage (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
        A (compSim (dhMultiSim F SID) A) ∅ Z κ aux ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
          (dhMultiDistinguisherOfQueryBounded F SID Q A Z aux) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
          (dhMultiDistinguisherOfQueryBounded F SID Q A Z aux) κ) +
        (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (10 * (Q κ + 1) : ℝ≥0) / 2 ^ κ := by
  unfold advantage
  rw [eval_exec_dhMultiReal_empty, eval_exec_dhMultiIdeal_empty]
  exact advantage_dhMulti_prog_le_of_queryBounded F gen Q
    (fun n => absorbAdversary ∅ A Z n aux) κ hQ

end Cslib.Crypto.Protocols.UC
