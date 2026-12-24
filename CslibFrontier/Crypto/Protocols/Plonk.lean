/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Plonk.PIOP
public import CslibFrontier.Crypto.Protocols.Plonk.KZG

/-!
# PLONK Univariate PIOP and KZG Compilation

Hub module re-exporting the PLONK 3-wire arithmetization, multiplicative-subgroup univariate PIOP,
and KZG polynomial-commitment compilation:

* `CslibFrontier.Crypto.Protocols.Plonk.PIOP`: circuit arithmetization, bivariate permutation
  polynomial identity, univariate PIOP completeness, and `(3 * n + 4 * D + 2) / |F|` soundness
  for degree bound `n ≤ D` (`(7 * n + 2) / |F|` at `D = n`).
* `CslibFrontier.Crypto.Protocols.Plonk.KZG`: KZG-compiled preprocessing, honest prover,
  constant-size proof and `O(1)`-pairing algebraic verifier, known-polynomial `τ`-free
  shifted-trapdoor extraction, and known-polynomial `(3 * n + 4 * tSrs + 3) / q`
  escape-probability bound for degree-`≤ tSrs` commitments.
-/
