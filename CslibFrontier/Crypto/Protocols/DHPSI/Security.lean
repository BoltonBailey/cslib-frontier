/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.DHPSI.Security.PeerBridge

/-!
# Adaptive random-oracle security of word-level Diffie–Hellman PSI

This umbrella module re-exports the semi-honest static-corruption security analysis in the adaptive
random-oracle model (ROM) for two-message and three-message word-level Diffie–Hellman Private Set
Intersection (`DH-PSI`, classically attributed to Meadows (1986) and Huberman–Franklin–Hogg (1999),
primary papers not consulted at source) over any `DecodablePrimeOrderGroupFamily` `F`, under
`F.DDH setup`.

## Architecture

The development is decomposed into five internal layers re-exported through this umbrella module:

* `CslibFrontier.Crypto.Protocols.DHPSI.Security.Defs`: adaptive ROM environments, party views,
  simulator input types, `dhpsiROOracle`, real/ideal games, security predicates, and the core
  `simp` normalization layer.
* `CslibFrontier.Crypto.Protocols.DHPSI.Security.Oracle`: birthday collision bounds, cache
  invariants, collision-free finalization, query commutation/deduplication, replay helpers, and
  certified uniform strict oracle-PPT simulators.
* `CslibFrontier.Crypto.Protocols.DHPSI.Security.Hybrid.Oracle`: chronological hybrid
  specifications, PPT/exact/unified stateful RO handlers, state-coupling simulation, and the DDH
  distinguisher certificate.
* `CslibFrontier.Crypto.Protocols.DHPSI.Security.Hybrid`: hybrid game equivalence, telescoping,
  endpoint characterizations, and the main DDH hybrid theorem
  (`negligible_advantage_dhpsiHybrid_of_DDH`).
* `CslibFrontier.Crypto.Protocols.DHPSI.Security.PeerBridge`: unified peer-role and two- and
  three-message protocol bridges exporting the four `DDH` security theorems.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.dhpsiClient2Secure`: adaptive ROM semi-honest client
  security for 2-message `DH-PSI`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.dhpsiClient3Secure`: adaptive ROM semi-honest client
  security for 3-message `DH-PSI`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.dhpsiServer2Secure`: adaptive ROM semi-honest server
  security for 2-message `DH-PSI`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.dhpsiServer3Secure`: adaptive ROM semi-honest server
  security for 3-message `DH-PSI`.

## References

Unregistered formalization; Meadows (1986) and Huberman–Franklin–Hogg (1999) were not consulted at
source.
-/
