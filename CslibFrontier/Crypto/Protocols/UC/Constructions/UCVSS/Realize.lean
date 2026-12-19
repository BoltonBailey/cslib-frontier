/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.Protocol
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.Realize.Internal.Corrupt
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.Realize.Internal.Honest

/-!
# Exact `0`-Error UC Simulation of `fvssCommitted` by `vssProtocol`

This module constructs the constant `2`-call dummy-adversary simulator `vssSim` and proves exact
`0`-error execution equality (`eval_exec_vssProtocol_eq_ideal`) between the `(fsmt, fbc)`-hybrid
Feldman VSS protocol `vssProtocol`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCVSS/Protocol.lean`) with `dummyAdversary` and
the committed-secret ideal VSS functionality `fvssCommitted`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/VSS.lean`) with `vssSim` in this library's
statistical, call-bounded, static-corruption, pull-only UC port model (`#6043`, `#11047`).

The internal simulation proof is organized under `Realize/Internal/`:
* `Realize.Internal.Kernel`: simulator step handlers, call-budget bound, single-step kernel
  bridge, and shared deal/open synchronization (`SharedOpenInv`, `SharedOpenOps`).
* `Realize.Internal.Corrupt`: corrupt-dealer realization kernel (`dealer ∈ C`).
* `Realize.Internal.Honest`: honest-dealer realization kernel (`dealer ∉ C`).

## Model and scope

* **Statistical, call-bounded port model (`#6043`, `#11047`).** Participants have unbounded local
  computation; call budgets (`vssSim_isBounded`, `Machine.IsBounded`) count external oracle queries
  and private random samples only. Corruptions `C : Finset (Fin n)` are static, and message
  delivery is pull-only.
* **Corruption bounds (`dealer ∉ C → C.card ≤ params.threshold` and
  `dealer ∈ C → params.threshold + C.card < n`).** When the dealer is honest (`dealer ∉ C`),
  `vssSim` samples uniform shares on a `params.threshold`-element superset `T ⊇ C`, interpolates
  the unique Feldman commitment vector `Shamir.Feldman.interpCoeffCommitOfShares` from
  `stS.submittedLeak = some (s • g)` and those shares, and answers honest-party openings using
  `stS.openedSecret`. When the dealer is corrupt (`dealer ∈ C`), `vssSim` extracts the committed
  secret from the `n - C.card ≥ params.threshold + 1` verified honest shares.
* **Early-open limitation of `fvssCommitted` (`#11047`).** As documented in
  `CslibFrontier/Crypto/Protocols/UC/Functionality/VSS.lean`, `fvssCommitted` unlocks
  `openedSecret` on the **first single honest `.openReq`** after `.deliverDeal` without tracking a
  threshold `t` in the functionality itself; thus `simOpenCont` gives full `(n, t)`-threshold
  privacy (no leakage beyond `s • g`, which uniquely determines `s` when `g ≠ 0` in the
  unbounded-computation statistical model) during dealing and at maximal corruption
  `C.card = params.threshold`, and strictly weaker partial-open privacy when
  `C.card < params.threshold`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.UCVSS.vssSim`: constant `2`-call dummy-adversary simulator against
  `fvssCommitted`.

## Main results

* `Cslib.Crypto.Protocols.UC.UCVSS.vssSim_isBounded`: every activation of `vssSim` makes at most
  `2` calls (counting backdoor queries and private coin samples).
* `Cslib.Crypto.Protocols.UC.UCVSS.eval_exec_vssProtocol_eq_ideal`: exact `0`-error execution
  equality between `corruptRouter C (vssProtocol ...)` and `execMachine (fvssCommitted ...) vssSim`
  for every environment program whenever `dealer ∉ C → C.card ≤ params.threshold` and
  `dealer ∈ C → params.threshold + C.card < n`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and dummy-adversary
  completeness.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Lemma 22.1, Corollary 22.2 (pp. 928–929) and Section 22.5.2
  (pp. 977–978).
-/

public section

namespace Cslib.Crypto.Protocols.UC.UCVSS

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.SecretSharing
open Internal

/-- Constant `2`-call dummy-adversary simulator for `vssProtocol` realizing `fvssCommitted`. -/
noncomputable def vssSim (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) :
    Adversary n (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
      (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))
      (RoutedNetQ n (VSSInput F) (VSSBackQ n F)) (RoutedNetR (VSSOutput F) (VSSBackR n F G)) :=
  fun κ C =>
    let ctx : VSSCtx n F G := ⟨dealer, params, g, codec, κ, C⟩
    { State := ctx.SState
      init := pure { net := ctx.initNet }
      handle := fun q st => simHandle ctx q st }

/-- Every activation of `vssSim` makes at most `2` calls (counting backdoor queries and coins). -/
theorem vssSim_isBounded (n : ℕ) (dealer : Fin n) (F G : Type) [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n)) (g : G)
    (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n)) :
    (vssSim n dealer F G params g codec κ C).IsBounded 2 :=
  ⟨.pure _ _, fun q st => simHandle_isQueryBounded ⟨dealer, params, g, codec, κ, C⟩ q st⟩

/-- **Exact `0`-error execution simulation of `vssProtocol` against `fvssCommitted`:** for every
static corruption set `C` satisfying `dealer ∉ C → C.card ≤ params.threshold` and
`dealer ∈ C → params.threshold + C.card < n`, every `g ≠ 0`, and every environment program,
running `vssProtocol` with `dummyAdversary` matches running `fvssCommitted` with `vssSim`. -/
theorem eval_exec_vssProtocol_eq_ideal {n : ℕ} (dealer : Fin n) {F G : Type} [Field F]
    [Fintype F] [AddCommGroup G] [Module F G] [DecidableEq G] (params : Shamir.Params F (Fin n))
    {g : G} (hg : g ≠ 0) (codec : ShareCodec F) (κ : ℕ) (C : Finset (Fin n))
    (hC : dealer ∉ C → C.card ≤ params.threshold)
    (hSum : dealer ∈ C → params.threshold + C.card < n) {α : Type}
    (program : ProbOracleComp
      (execSpec n (VSSInput F) (VSSOutput F)
        (RoutedNetQ n (VSSInput F) (VSSFullNetQ n F G params.threshold))
        (RoutedNetR (VSSOutput F) (VSSFullNetR n F G params.threshold))) α) :
    ((corruptRouter C (vssProtocol n dealer F G params g codec κ C)).run program).eval =
      ((execMachine (fvssCommitted n dealer F G g).toProtocol (vssSim n dealer F G params g codec)
        κ C).run program).eval := by
  let ctx : VSSCtx n F G := ⟨dealer, params, g, codec, κ, C⟩
  by_cases hd : dealer ∈ C
  · exact eval_exec_vssProtocol_eq_ideal_corrupt (ctx := ctx) hg hd (hSum hd) program
  · exact eval_exec_vssProtocol_eq_ideal_honest (ctx := ctx) hg hd (hC hd) program

end Cslib.Crypto.Protocols.UC.UCVSS
