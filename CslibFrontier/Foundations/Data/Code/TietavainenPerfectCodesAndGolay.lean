/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.BinaryGolay
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Classification
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.DoublyEven
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Lloyd
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.TernaryGolay

/-!
# Tietäväinen–van Lint–Zinoviev–Leontiev Classification, Lloyd's Theorem, and Golay Codes

Umbrella module re-exporting a self-contained, purely algebraic, kernel-checked formalization
(without `Real` or `Complex`) of:

1. **General nonlinear perfect codes, Steiner systems, and sphere packing:**
   `IsPerfectCode`, `IsSteinerSystem`, and the exact sphere-packing identity
   `card_mul_sphereVol_eq_of_isPerfectCode`.
2. **Explicit Binary and Ternary Golay codes and Witt Steiner `5`-designs:**
   - Turyn's extended binary Golay `[24, 12, 8]_2` code (`extBinaryGolay24`), its dimension,
     self-duality, doubly-even weights, minimum weight `8`, exact weight distribution
     `(1, 759, 2576, 759, 1)`, punctured `3`-perfect `[23, 12, 7]_2` code
     (`exists_binaryGolay23_perfect`), and the `759`-octad Witt Steiner system `S(5, 8, 24)`
     (`exists_steinerSystem_5_8_24`).
   - Pless's Paley-`5` symmetry extended ternary Golay `[12, 6, 6]_3` code (`extTernaryGolay12`),
     its dimension, self-duality, weights divisible by `3`, minimum weight `6`, exact weight
     distribution `(1, 264, 440, 24)`, punctured `2`-perfect `[11, 6, 5]_3` code
     (`exists_ternaryGolay11_perfect`), and the `132`-hexad Witt Steiner system `S(5, 6, 12)`
     (`exists_steinerSystem_5_6_12`).
3. **All-alphabet nonlinear Lloyd's theorem (`lloyd_theorem`):**
   For every finite alphabet `α` of cardinality `q ≥ 2` (prime power or composite) and every
   `e`-perfect code `C` of length `n ≥ e ≥ 1`, Lloyd's polynomial `lloydPoly q n e` splits
   completely into `e` distinct integer roots in `{1, …, n}`.
4. **Complete prime-power perfect-code classification (`exists_nontrivial_perfectCode_primePow_iff`,
   `isPerfectCode_primePow_classification`):**
   Over every prime-power alphabet `|α| = p^f`, a nontrivial `e`-perfect code of length `n ≥ 1`
   (`e ≥ 1`) exists if and only if `(n, q, e)` has `q`-ary Hamming parameters, odd binary
   repetition parameters, binary Golay parameters `(23, 2, 3)`, or ternary Golay parameters
   `(11, 3, 2)`, together with exact code-cardinality classification including `#C = 1 ↔ n ≤ e`.

## Submodule structure

* `Basic`: `codeWordWeight`, `codeWordDist`, `IsPerfectCode`, `IsSteinerSystem`, `lloydPoly`,
  sphere-packing identity, finite-field linear-code puncturing (`IsLinearPerfectCode`), and
  shared `ZMod 2` weight helpers.
* `DoublyEven`: generator criterion for doubly-even binary spans
  (`four_dvd_codeWordWeight_of_mem_span`).
* `BinaryGolay`: `extCyclicHamming8`, Turyn's `extBinaryGolay24`, `exists_binaryGolay23_perfect`,
  `exists_steinerSystem_5_8_24`, and `extBinaryGolay24_properties`.
* `TernaryGolay`: `paley5Entry`, Pless's `extTernaryGolay12`, `exists_ternaryGolay11_perfect`,
  `exists_steinerSystem_5_6_12`, and `extTernaryGolay12_properties`.
* `Lloyd`: all-alphabet nonlinear Lloyd's theorem (`lloyd_theorem`) via character-kernel sums and
  active Krawtchouk degree counts.
* `HammingAndRepetition`: constructive `q`-ary Hamming and odd binary repetition perfect codes,
  trivial-code cardinality characterization, and the `e = 1` prime-power classification.
* `PadicArithmetic`: elementary `p`-adic valuation, prime-to-`p` part, Legendre's factorial bound,
  valuation spacing, and prime-power Lloyd root product and block-length lower bounds.
* `LloydRoots`: monic Krawtchouk 3-term recurrence, exact Vieta mean/variance of Lloyd roots,
  and extreme-root ratio bounds (`PrimePowRootRatio`).
* `NonBinaryElimination`: variance-vs-exponential elimination of all prime-power parameters
  `q ≥ 3, e ≥ 2` except ternary Golay `(11, 3, 2)`.
* `BinaryRootGaps`: binary divisibility (`e + 1 ∣ n + 1`), Lloyd root symmetry, Krawtchouk gap
  exclusion (`1`, `2`, and at most two gaps of `3`), `6e + 5 ≤ n` for `e ≥ 4`, and the centered
  variance-ratio bound.
* `BinaryElimination`: odd-part pigeonhole bounds and finite-case elimination leaving only binary
  Golay `(23, 2, 3)`.
* `Classification`: final assembly of `isPerfectCode_primePow_classification` and
  `exists_nontrivial_perfectCode_primePow_iff`.

## Main definitions

* `Cslib.Code.TietavainenGolay.codeWordWeight`, `Cslib.Code.TietavainenGolay.codeWordDist`:
  `Real`-free Hamming weight and distance on `Fin n → α`.
* `Cslib.Code.TietavainenGolay.IsPerfectCode`, `Cslib.Code.TietavainenGolay.IsSteinerSystem`:
  unrestricted `e`-perfect codes on `Fin n → α` and Steiner systems `S(t, k, v)`.
* `Cslib.Code.TietavainenGolay.lloydPoly`: Lloyd polynomial in `ℚ[X]`, defined as a partial sum
  of `Polynomial.krawtchoukPoly`.
* `Cslib.Code.TietavainenGolay.extCyclicHamming8`, `Cslib.Code.TietavainenGolay.extBinaryGolay24`:
  extended cyclic `[8, 4, 4]_2` Hamming codes and Turyn's extended binary Golay `[24, 12, 8]_2`
  code.
* `Cslib.Code.TietavainenGolay.paley5Entry`, `Cslib.Code.TietavainenGolay.extTernaryGolay12`:
  Paley-`5` conference matrix entries and Pless's extended ternary Golay `[12, 6, 6]_3` code.

## Main results

* `Cslib.Code.TietavainenGolay.card_mul_sphereVol_eq_of_isPerfectCode`: exact Hamming
  sphere-packing cardinality identity for unrestricted `e`-perfect codes.
* `Cslib.Code.TietavainenGolay.extBinaryGolay24_properties`,
  `Cslib.Code.TietavainenGolay.exists_binaryGolay23_perfect`,
  `Cslib.Code.TietavainenGolay.exists_steinerSystem_5_8_24`: dimension, self-duality, doubly-even
  weight enumerator `(1, 759, 2576, 759, 1)`, punctured `3`-perfect `G_{23}`, and Witt
  `S(5, 8, 24)`.
* `Cslib.Code.TietavainenGolay.extTernaryGolay12_properties`,
  `Cslib.Code.TietavainenGolay.exists_ternaryGolay11_perfect`,
  `Cslib.Code.TietavainenGolay.exists_steinerSystem_5_6_12`: dimension, self-duality, weight
  enumerator `(1, 264, 440, 24)`, punctured `2`-perfect `G_{11}`, and Witt `S(5, 6, 12)`.
* `Cslib.Code.TietavainenGolay.lloyd_theorem`: all-alphabet (`∀ q ≥ 2`) nonlinear Lloyd's theorem.
* `Cslib.Code.TietavainenGolay.exists_nontrivial_perfectCode_primePow_iff`,
  `Cslib.Code.TietavainenGolay.isPerfectCode_primePow_classification`: complete
  Tietäväinen–van Lint–Zinoviev–Leontiev prime-power perfect-code `iff` and cardinality
  classification.

## Implementation notes

* All submodules live in the `Cslib.Code.TietavainenGolay` namespace; this umbrella re-exports
  the public definitions, Golay/Steiner constructions, Lloyd's theorem, and prime-power
  classification while remaining `Real`-free and kernel-checked.

## References

* M. J. E. Golay, *Notes on digital coding*, Proc. IRE 37 (1949), 657.
* S. P. Lloyd, *Binary block coding*, Bell Syst. Tech. J. 36 (1957), 517–535.
* E. F. Assmus and H. F. Mattson, *On tactical configurations and error-correcting codes*, 1967.
* J. H. van Lint, *Coding Theory*, Lecture Notes in Mathematics 201, Springer, 1971.
* H. W. Lenstra Jr., *Two theorems on perfect codes*, Discrete Math. 3 (1972), 125–132.
* V. Pless, *Symmetry codes over GF(3) and new five-designs*, J. Combin. Theory Ser. A 12 (1972).
* A. Tietäväinen, *On the nonexistence of perfect codes over finite fields*, SIAM J. Appl. Math.
  24 (1973), 88–96.
* V. A. Zinoviev and V. K. Leontiev, *The nonexistence of perfect codes over Galois fields*,
  Probl. Control Inform. Theory 2 (1973), 123–132.
-/

assert_not_exists Real
