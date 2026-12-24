/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.SaltedPrograms
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Salted
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.DetPrograms
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Det
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.ConservationForger
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.BindingPrograms
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Conservation

/-!
# Strict PPT word reductions for classical ROM hash-and-sign trapdoor signatures

Barrel module re-exporting the submodules under
`CslibFrontier/Crypto/Protocols/UOV/HashAndSignPolyTime/`:

* `Basic`: word encodings, strict parsers, `WordTrapdoorPreimageSystem`, `wordDetScheme`,
  and `wordSaltedScheme`.
* `SaltedPrograms`, `Salted`: salted ROM EUF-CMA word reductions, PPT certificates, and
  `wordSaltedScheme_eufCma_of_wordPreimageSimulatable`.
* `DetPrograms`, `Det`: deterministic unsalted ROM EUF-CMA word reductions, PPT
  certificates, and `wordDetScheme_eufCma_of_wordPreimageSimulatable`.
* `ConservationForger`, `BindingPrograms`, `Conservation`: extracted+ROM VOLE-ACT
  target-forgery and commitment-binding reductions, PPT certificates, exact `PMF`
  equalities, and extracted+ROM credit conservation steps
  (`negligible_romExtractedConservationWord_detScheme_of_wordPreimageSimulatable`,
  `negligible_romExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable`).

## Scope

This module promotes the finite typed classical-ROM reductions of `HashAndSign.lean` to strict
(oracle-)PPT word reductions and adversaries over a generic `WordTrapdoorPreimageSystem` (no
concrete UOV instance supplied) in the classical no-retry ROM under novel
`WordPreimageSimulatable` (`PS`) alongside `WordPreimageResistant` (after `[KosugeXagawa2022]`,
Figs. 3-4, Defs. 4 & 7, Thm. 1). The word-level schemes `wordDetScheme` (no PRF derandomization)
and `wordSaltedScheme` (in `SignCoins`) themselves retain the idealized, non-PPT `wordInvTable`
(`PMF.pi`) signing interface; the typed query-bounded theorems and idealized inversion-table
schemes (`detScheme`, `saltedScheme`) in `HashAndSign.lean` keep their existing scope.
-/
