/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.Basic
public import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.Verify
public import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.Prove
public import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.Extract
public import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.TreeExtract

/-!
# Word-Level Bulletproofs Inner-Product Argument (IPA) and Polynomial-Time Certificates

Umbrella module re-exporting the word-level realization of the Bulletproofs inner-product argument
(IPA) from `CslibFrontier/Crypto/Protocols/BulletproofIPA.lean` over any
`F : PrimeOrderGroupFamily`:

1. `CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.Basic`: word-level data types
   (`IPAGensWord`, `IPAWitnessWord`, `IPARoundWord`, `IPAProofWord`), `enc_structure` encodings,
   `Prop`-valued validity/boundedness structures (`IPAGensWord.IsValid`, `IPARoundWord.IsValid`,
   `IPAWitnessWord.IsBounded`), generator setup sampling (`ipaSampleGensWord`, `ipaIdealGensLaw`),
   and single-step commitment and witness folding (`ipaCommitWord`, `ipaFoldWitnessWord`).
2. `CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.Verify`: membership-checked
   recursive `k`-round word-level verifier (`ipaVerifyWord` over a `CanonicalElemMembership F`),
   raw-word equivalence to `ipaVerify`, unconditional `ComputableInPolyTime` certificate, and
   the canonical-input-only helper `ipaVerifyWordUnchecked`.
3. `CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.Prove`: scalar-matrix `k`-round
   word-level prover (`ipaProveWord`), uniform `ComputableInPolyTime` certificate, faithfulness
   to `ipaProve`, and word-level completeness (`ipaVerifyWord_ipaProveWord_eq_true`).
4. `CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.Extract`: pure-scalar 4-transcript
   step extractor (`IPABasisDecompWord`, `IPAExtractResultWord`, `ipaExtractStepWord`), uniform
   `ComputableInPolyTime` certificate, and witness/relation soundness specifications.
5. `CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.TreeExtract`: flat level-by-level
   `4 ^ k`-leaf tree representation (`IPATreeNodeWord`, `IPATreeWord`), bottom-up pure-scalar tree
   extractor (`ipaExtractTreeWord`), uniform `ComputableInPolyTime` certificate, and
   witness/relation soundness specifications.

## Implementation notes

Downstream callers such as `CslibFrontier.Crypto.Computational.BulletproofIPA.Security` may import
this umbrella module for the full word-level IPA API or import individual sub-modules under
`Scheme/` directly.
-/
