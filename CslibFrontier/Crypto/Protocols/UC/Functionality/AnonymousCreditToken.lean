/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.PPT

/-!
# Ideal UC Anonymous Credit Token Functionality (`fact`)

Umbrella module re-exporting the note-faithful `(V4)` ideal anonymous credit token functionality
(`Core`: typed ports, per-credential note ledger, conservation, single-use consumption, and
immediate spend-view invariance) together with its total binary `WordPort` presentations and
uniform strict-PPT certificate (`PPT`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.ACTSpendResult`, `Cslib.Crypto.Protocols.UC.ACTInput`,
  `Cslib.Crypto.Protocols.UC.ACTOutput`, `Cslib.Crypto.Protocols.UC.ACTIssueView`,
  `Cslib.Crypto.Protocols.UC.ACTSpendView`, `Cslib.Crypto.Protocols.UC.ACTBackQ`,
  `Cslib.Crypto.Protocols.UC.ACTBackR`: typed party and backdoor ports.
* `Cslib.Crypto.Protocols.UC.ACTIssuePhase`, `Cslib.Crypto.Protocols.UC.ACTIssueEntry`,
  `Cslib.Crypto.Protocols.UC.ACTSpendPhase`, `Cslib.Crypto.Protocols.UC.ACTSpendEntry`,
  `Cslib.Crypto.Protocols.UC.ACTNote`, `Cslib.Crypto.Protocols.UC.ACTState`,
  `Cslib.Crypto.Protocols.UC.resolveConflictingSpends`,
  `Cslib.Crypto.Protocols.UC.ACTState.settleIssue`,
  `Cslib.Crypto.Protocols.UC.ACTState.acceptSpend`,
  `Cslib.Crypto.Protocols.UC.ACTState.settleSpend`,
  `Cslib.Crypto.Protocols.UC.factOnInput`, `Cslib.Crypto.Protocols.UC.factOnBackdoor`,
  `Cslib.Crypto.Protocols.UC.fact`: note-faithful state machine and ideal functionality.
* `Cslib.Crypto.Protocols.UC.actInputPort`, `Cslib.Crypto.Protocols.UC.actPartyPort`,
  `Cslib.Crypto.Protocols.UC.actBackPort`: total binary `WordPort` presentations.

## Main results

* `Cslib.Crypto.Protocols.UC.fact_polyBounded`: zero oracle call budget per activation.
* `Cslib.Crypto.Protocols.UC.ACTState.inv_init`,
  `Cslib.Crypto.Protocols.UC.ACTState.Inv.onInput`,
  `Cslib.Crypto.Protocols.UC.ACTState.Inv.onBackdoor`,
  `Cslib.Crypto.Protocols.UC.ACTState.Inv.spent_le_granted`,
  `Cslib.Crypto.Protocols.UC.ACTState.Inv.spendRefund_consumes_note`: exact credit conservation,
  separate `(V4)` credit/refund bounds on live notes, handle uniqueness, and immediate single-use
  consumption at issuer acceptance across all transitions and static corruption sets.
* `Cslib.Crypto.Protocols.UC.factOnBackdoor_poll_mapSpendPrivate`,
  `Cslib.Crypto.Protocols.UC.factOnInput_zero_pollPendingSpend_mapSpendPrivate`,
  `Cslib.Crypto.Protocols.UC.factOnInput_zero_spendRefund_none_mapSpendPrivate`,
  `Cslib.Crypto.Protocols.UC.factOnInput_spendReq_swap_views`: equality of immediate backdoor and
  issuer spend views under private client/note relabelings and matched admissible submissions.
* `Cslib.Crypto.Protocols.UC.fact_isPPT`: uniform strict-PPT certificate (with binary `encNat` for
  `maxCredit` and all credit quantities and handles).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and delayed
  output conventions.
* [*VOLE-ACT*][VOLEACT2026]: anonymous credit token issuance, single-use spending, separate `(V4)`
  credit/refund range bounds, and credit conservation.
-/
