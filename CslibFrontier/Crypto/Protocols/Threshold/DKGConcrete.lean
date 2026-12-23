/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Threshold.DKG
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Game-level concrete security for Distributed Key Generation

This module packages the simulation-based DKG security results and non-rushing, intermediate-step
`Π_sdkg` theorems of `Cslib.Crypto.Protocols.Threshold.DKG` (`#5684`) at the game level
(`Cslib.Crypto.Game.IndistinguishableWithin`):

* **Non-rushing, fixed-qualified-set / complaint-disqualification intermediate steps toward
  `Π_sdkg` (`sdkgStatic_indistinguishableWithin`,
  `sdkgNonRushingDisqual_indistinguishableWithin`)**:
  Game-level `ε = 0` packaging of `sdkgStaticRealExec_eq_idealExecution` /
  `sdkgStatic_perfectlySimulatedBy` and `sdkgNonRushingDisqualRealExec_eq_idealExecution` /
  `sdkgNonRushingDisqual_perfectlySimulatedBy` over arbitrary `{Resource, Within}` (an intermediate
  non-rushing step toward [BonehShoup2023], Theorem 22.12 tracked in `#5684`, **not** full `Π_sdkg`;
  no runtime or query bounds and no computational/ROM key-extraction bounds are claimed).

Boundary non-vacuity refutations (`Q = ∅` on `sdkgStaticRealExec` and `g = 0` on
`sdkgNonRushingDisqualRealExec`) and downstream `Game.IndistinguishableWithin.of_reduction`
composition are checked directly in `CslibFrontierTests.Crypto.AdaptiveSigAndBatchTests`.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.DKG.dkgRealGameFam`,
  `Cslib.Crypto.Protocols.Threshold.DKG.dkgIdealGameFam`: indexed real and ideal DKG Boolean
  game families for `Game.IndistinguishableWithin`.

## Main results

* `Cslib.Crypto.Protocols.Threshold.DKG.sdkgStatic_indistinguishableWithin`: `ε = 0`
  game-level indistinguishability for the non-rushing, honest-format intermediate `Π_sdkg` step
  (`#5684`) with `Q n` containing an honest dealer `hStar n ∈ Q n \ C n` and authorized `L n`.
* `Cslib.Crypto.Protocols.Threshold.DKG.sdkgNonRushingDisqual_indistinguishableWithin`: `ε = 0`
  game-level indistinguishability for the non-rushing, disqualify-on-complaint intermediate
  `Π_sdkg` step (`#5684`) for `g ≠ 0` and honest majority.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Attack Game 22.7, Definition 22.16, Theorem 22.12 (`Π_sdkg`; locators attributed via `#5684`,
  as noted in `Cslib.Crypto.Protocols.Threshold.DKG`).
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.DKG

open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Probability
open Finset
open scoped ENNReal NNReal

/-! ### 1. Indexed DKG experiments -/

/-- Real-world DKG Boolean experiment indexed by a distinguisher family `dist`. -/
@[expose] noncomputable def dkgRealGameFam
    {Party PK VK SK : ℕ → Type*} {Adv View : ∀ n, Finset (Party n) → Type*}
    (realExec : ∀ n, RealExecution (Party n) (PK n) (VK n) (SK n) (Adv n) (View n))
    (C : ∀ n, Finset (Party n)) (adv : ∀ n, Adv n (C n))
    (dist : ∀ n, Distinguisher (Party n) (PK n) (VK n) (SK n) (View n (C n)) (C n))
    (n : ℕ) : Game :=
  realGame (realExec n) (C n) (adv n) (dist n)

/-- Ideal-world DKG Boolean experiment indexed by a distinguisher family `dist`. -/
@[expose] noncomputable def dkgIdealGameFam
    {Party PK VK SK : ℕ → Type*} {View : ∀ n, Finset (Party n) → Type*}
    (keyGen : ∀ n, IdealKeyGen (Party n) (PK n) (VK n) (SK n))
    (C : ∀ n, Finset (Party n))
    (sim : ∀ n, Simulator (Party n) (PK n) (VK n) (SK n) (View n (C n)) (C n))
    (dist : ∀ n, Distinguisher (Party n) (PK n) (VK n) (SK n) (View n (C n)) (C n))
    (n : ℕ) : Game :=
  idealGame (keyGen n) (C n) (sim n) (dist n)

/-! ### 2. Game-level `ε = 0` `{Resource, Within}` simulation for intermediate `Π_sdkg` steps -/

/-- **Non-rushing, fixed-qualified-set, consistent-input intermediate step** toward
[BonehShoup2023], Theorem 22.12 (`Π_sdkg`, tracked in `#5684`; **not** full malicious `Π_sdkg`):
game-level `ε = 0` packaging of `sdkgStaticRealExec_eq_idealExecution` for `Q n` containing an
honest qualified dealer `hStar n ∈ Q n \ C n` and authorized interpolation set
`(params n).threshold ≤ (L n).card`, over arbitrary `{Resource, Within}` (no computational/ROM
unforgeability or key-extraction bounds are claimed). -/
theorem sdkgStatic_indistinguishableWithin
    {F Party G : ℕ → Type*} {Resource : Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)] [∀ n, DecidableEq (Party n)]
    (params : ∀ n, Params (F n) (Party n)) (g h : ∀ n, G n)
    (Q C L : ∀ n, Finset (Party n)) (hStar : ∀ n, Party n)
    (hhQ : ∀ n, hStar n ∈ Q n) (hhC : ∀ n, hStar n ∉ C n)
    (hL : ∀ n, (params n).threshold ≤ (L n).card)
    (corruptCoins : ∀ n, {j : Party n // j ∈ Q n ∩ C n} → DealerCoins (params n))
    (Within : ℕ → Resource →
      (∀ n, Distinguisher (Party n) (G n) (Party n → G n) (F n)
        (SDKGView (params n) (G n) (Q n) (C n)) (C n)) → Prop) :
    Game.IndistinguishableWithin
      (dkgRealGameFam (fun n => sdkgStaticRealExec (params n) (g n) (h n) (Q n)) C corruptCoins)
      (dkgIdealGameFam (fun n => dlKeyGen (params n) (g n)) C
        (fun n => sdkgStaticSimulator (params n) (g n) (h n) (Q n) (hStar n) (L n)
          (corruptCoins n)))
      Within (fun _ _ => 0) := by
  intro n _ dist _
  exact le_of_eq ((dkgAdvantage_eq_zero_iff (dlKeyGen (params n) (g n))
    (sdkgStaticRealExec (params n) (g n) (h n) (Q n)) (C n) (corruptCoins n)
    (sdkgStaticSimulator (params n) (g n) (h n) (Q n) (hStar n) (L n) (corruptCoins n))).mpr
    (sdkgStaticRealExec_eq_idealExecution (params n) (g n) (h n) (Q n) (C n)
      (hhQ n) (hhC n) (hL n) (corruptCoins n)) (dist n))

/-- **Malicious non-rushing static dealers with complaint-based disqualification**, an
intermediate step toward [BonehShoup2023], Theorem 22.12 (`Π_sdkg`, tracked in `#5684`; **not**
full `Π_sdkg`): game-level `ε = 0` packaging of `sdkgNonRushingDisqualRealExec_eq_idealExecution`
under `g n ≠ 0`, `authorized (params n) (Finset.univ \ C n)`, and `hStar n ∉ C n`, over arbitrary
`{Resource, Within}` (no computational/ROM unforgeability or key-extraction bounds are claimed). -/
theorem sdkgNonRushingDisqual_indistinguishableWithin
    {F Party G : ℕ → Type*} {Resource : Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)] [∀ n, DecidableEq (Party n)]
    (params : ∀ n, Params (F n) (Party n)) (g : ∀ n, G n) (hg : ∀ n, g n ≠ 0) (h : ∀ n, G n)
    (C : ∀ n, Finset (Party n)) (hC : ∀ n, authorized (params n) (Finset.univ \ C n))
    (hStar : ∀ n, Party n) (hhC : ∀ n, hStar n ∉ C n)
    (corruptMsgs : ∀ n, {j : Party n // j ∈ C n} → DealerMessages (params n) (G n))
    (Within : ℕ → Resource →
      (∀ n, Distinguisher (Party n) (G n) (Party n → G n) (F n)
        (SDKGNonRushingDisqualFullView (params n) (G n) (C n)) (C n)) → Prop) :
    Game.IndistinguishableWithin
      (dkgRealGameFam (fun n => sdkgNonRushingDisqualRealExec (params n) (g n) (h n)) C
        corruptMsgs)
      (dkgIdealGameFam (fun n => dlKeyGen (params n) (g n)) C
        (fun n => sdkgNonRushingDisqualSimulator (params n) (g n) (h n) (hStar n)
          (corruptMsgs n)))
      Within (fun _ _ => 0) := by
  intro n _ dist _
  exact le_of_eq ((dkgAdvantage_eq_zero_iff (dlKeyGen (params n) (g n))
    (sdkgNonRushingDisqualRealExec (params n) (g n) (h n)) (C n) (corruptMsgs n)
    (sdkgNonRushingDisqualSimulator (params n) (g n) (h n) (hStar n) (corruptMsgs n))).mpr
    (sdkgNonRushingDisqualRealExec_eq_idealExecution (params n) (hg n) (h n) (C n) (hC n)
      (hhC n) (corruptMsgs n)) (dist n))

end Cslib.Crypto.Protocols.Threshold.DKG
