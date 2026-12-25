/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security.WordVRF
public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security.Simulation
public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security.Reduction

/-!
# Randomized-Base Word-Level VRF and Pseudorandomness without Post-Challenge Queries

This module re-exports the randomized-base word-level Verifiable Random Function construction,
strict-PPT `q`-DBDHI reduction distinguisher, oracle simulation, and pre-challenge adaptive
pseudorandomness reduction split across:

- `CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security.WordVRF`: algebraic parameter
  bridge (`dyParams`), structured key/output encodings (`WordSecretKey`, `WordPublicKey`,
  `WordKeyPair`, `WordEvalOutput`), word-level algorithms (`dyWordKeyGen`, `dyWordEvalWithProof`,
  and canonical-membership `dyWordVerify` over `BiDecodablePairingGroupFamily`), polynomial-time /
  strict-PPT certificates, completeness, unconditional raw bit-string uniqueness, and the
  pre-challenge pseudorandomness games (`dyVrfRealGame`, `dyVrfIdealGame`).
- `CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security.Simulation`: the explicit
  `q`-DBDHI reduction distinguisher (`dyVrfToQDBDHIDistinguisher`), its strict-PPT certificate
  (`dyVrfToQDBDHIDistinguisher_isPPT`), oracle bisimulation via `IdenticalUntilBad`, and the
  single-guess shifted-polynomial simulation bound (`qDbdhiSlice_advantage_le`).
- `CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security.Reduction`: statistical
  `sampleExp` replacement hops, dyadic challenge-guessing scaling, the exposed conditioned game
  `qDbdhiAtDesc` with `qDbdhiGame_eq_bind_qDbdhiAtDesc`, the concrete advantage bound
  (`dyVrf_advantage_le`), and the asymptotic theorem
  (`PairingGroupFamily.QDBDHI.dyVrfPreChallengeSecure`).

This development is inspired by [DodisYampolskiy2005] (Definition 1, Definition 5, Construction
in Section 4.2, and Theorem 2, pp. 416–431), and differs materially in three respects (so
`PairingGroupFamily.QDBDHI.dyVrfPreChallengeSecure` is presented as an original result, not as a
theorem of that paper):

1. **No post-challenge oracle queries:** `VRFAdversary.guess` receives only `yStarWord` and
   `stateWord` and has no access to a post-challenge evaluation oracle (unlike
   [DodisYampolskiy2005], Definition 1(3) and Theorem 2's Guess stage).
2. **Randomized base in `pk`:** `dyWordKeyGen` generates fresh random nonzero scalars `δ, s` putting
   `δ • g₀` in `pk.baseWord` and `s • g₁` in `pk.pkWord` (`sk = ⟨δ, s⟩`), whereas
   [DodisYampolskiy2005] fixes a single generator `g` in the public parameters (`PK = g^s`,
   `SK = s`). Over a `BiDecodablePairingGroupFamily`, verification `dyWordVerify` checks canonical
   input range (`x < order d`), canonical group membership (`isElem₀` on `pk.baseWord` and
   `out.proofWord`, `isElem₁` on `pk.pkWord`), and non-identity (`pk.baseWord != encode₀ d 0` and
   `pk.pkWord != encode₁ d 0`), so uniqueness holds unconditionally for arbitrary raw bit strings
   `pk`, `out₁`, `out₂` without decodability premises.
3. **Asymmetric / zero-inclusive novel `QDBDHI`:** `PairingGroupFamily.QDBDHI` exposes `α • g₁` in
   `G₁`, draws `α` uniformly from `ZMod q` (with `0⁻¹ = 0`) rather than `(ZMod q)ˣ`, and permits
   arbitrary `setup`.

## Main definitions

- `Cslib.Crypto.DodisYampolskiyVRF.dyParams`
- `Cslib.Crypto.DodisYampolskiyVRF.WordSecretKey`,
  `Cslib.Crypto.DodisYampolskiyVRF.encWordSecretKey`
- `Cslib.Crypto.DodisYampolskiyVRF.WordPublicKey`,
  `Cslib.Crypto.DodisYampolskiyVRF.encWordPublicKey`
- `Cslib.Crypto.DodisYampolskiyVRF.WordKeyPair`,
  `Cslib.Crypto.DodisYampolskiyVRF.encWordKeyPair`
- `Cslib.Crypto.DodisYampolskiyVRF.WordEvalOutput`,
  `Cslib.Crypto.DodisYampolskiyVRF.encWordEvalOutput`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordKeyGen`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordEvalWithProof`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordVerify`
- `Cslib.Crypto.DodisYampolskiyVRF.WordChooseInput`,
  `Cslib.Crypto.DodisYampolskiyVRF.encWordChooseInput`
- `Cslib.Crypto.DodisYampolskiyVRF.WordChoice`,
  `Cslib.Crypto.DodisYampolskiyVRF.encWordChoice`
- `Cslib.Crypto.DodisYampolskiyVRF.WordGuessInput`,
  `Cslib.Crypto.DodisYampolskiyVRF.encWordGuessInput`
- `Cslib.Crypto.DodisYampolskiyVRF.VRFAdversary`
- `Cslib.Crypto.DodisYampolskiyVRF.VRFAdversary.IsPPT`
- `Cslib.Crypto.DodisYampolskiyVRF.dyVrfOracle`
- `Cslib.Crypto.DodisYampolskiyVRF.dyVrfRealExperiment`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyVrfIdealExperiment`
- `Cslib.Crypto.DodisYampolskiyVRF.dyVrfRealGame`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyVrfIdealGame`
- `Cslib.Crypto.DodisYampolskiyVRF.dyVrfToQDBDHIDistinguisher`
- `Cslib.Crypto.DodisYampolskiyVRF.qDbdhiAtDesc`

## Main results

- `Cslib.Crypto.DodisYampolskiyVRF.of_mem_support_dyWordKeyGen`
- `Cslib.Crypto.DodisYampolskiyVRF.isPPTOn_dyWordKeyGen`
- `Cslib.Crypto.DodisYampolskiyVRF.computableInPolyTime_dyWordEvalWithProof`
- `Cslib.Crypto.DodisYampolskiyVRF.computableInPolyTime_dyWordVerify`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordEvalWithProof_eq_evalWithProof`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordVerify_eq_true_iff`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordVerify_iff_verify`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordVerify_dyWordEvalWithProof`
- `Cslib.Crypto.DodisYampolskiyVRF.dyWordVerify_unique`
- `Cslib.Crypto.DodisYampolskiyVRF.dyVrfToQDBDHIDistinguisher_isPPT`
- `Cslib.Crypto.DodisYampolskiyVRF.dyVrf_advantage_le`
- `Cslib.Crypto.PairingGroupFamily.QDBDHI.dyVrfPreChallengeSecure`

## Implementation notes

Downstream clients import `CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security` for
the complete word-level VRF and security reduction API, or `Security.WordVRF` alone when only the
word-level algorithms, completeness, uniqueness, and game definitions are needed.
-/
