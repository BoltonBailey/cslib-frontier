/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.S2P.Histree.Canonical
public import CslibFrontier.Computability.Complexity.Classes.S2P.Histree.Encoding
public import CslibFrontier.Computability.Complexity.Classes.S2P.Histree.Eval
public import CslibFrontier.Computability.Complexity.Classes.S2P.Histree.Select

/-!
# Zeyong Li's GGM `Histree` succinct description and deterministic symmetric selector

Public barrel re-exporting Zeyong Li's succinct `Histree` description
(`Cslib.Complexity.HistreeDesc`), GGM evaluation (`Cslib.Complexity.ggmEval`,
`Cslib.Complexity.evalDesc`), canonical post-order construction
(`Cslib.Complexity.canonicalHistreeDesc`), deterministic symmetric selector
(`Cslib.Complexity.selectDesc`), and polynomial-time certificates [Li2024]:

* `CslibFrontier.Computability.Complexity.Classes.S2P.Histree.Encoding`:
  `Cslib.Complexity.HistreeDesc`, `Cslib.Complexity.encHistreeDesc`, fixed-width codec
  (`Cslib.Complexity.descBitLen`, `Cslib.Complexity.encodeDesc`, `Cslib.Complexity.decodeDesc`),
  lexicographic binary-value order (`Cslib.Complexity.binaryValue_lt_of_prefix_false_true`,
  `Cslib.Complexity.wordLt_iff_binaryValue_lt`), and codec polynomial-time certificates.
* `CslibFrontier.Computability.Complexity.Classes.S2P.Histree.Eval`: clamped doubling map
  (`Cslib.Complexity.clampOut`), GGM tree evaluation (`Cslib.Complexity.ggmStep`,
  `Cslib.Complexity.ggmEval`), post-order comparison (`Cslib.Complexity.postOrderLt`,
  `Cslib.Complexity.descStopLt`), succinct evaluation (`Cslib.Complexity.evalDesc`), and their
  polynomial-time certificates.
* `CslibFrontier.Computability.Complexity.Classes.S2P.Histree.Canonical`: canonical post-order
  construction (`Cslib.Complexity.canonicalHistreeDesc`) and its well-formedness, out-of-range
  failure, leaf-evaluation, and internal lex-minimal preimage invariants.
* `CslibFrontier.Computability.Complexity.Classes.S2P.Histree.Select`: first-disagreement scanner
  (`Cslib.Complexity.findFirstDiff`), binary-tree descent (`Cslib.Complexity.descentStep`),
  deterministic symmetric selector (`Cslib.Complexity.selectDesc`), master soundness
  (`Cslib.Complexity.selectDesc_honest`), and polynomial-time certificates.

## References

* [Z. Li, *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly
  Uniform*][Li2024]
-/
