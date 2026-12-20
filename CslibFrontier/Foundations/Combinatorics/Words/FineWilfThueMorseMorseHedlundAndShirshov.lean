/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.FibonacciPalindromesAndBalance
public import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.FibonacciWord
public import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.FineWilf
public import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.MorseHedlund
public import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.Shirshov
public import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.ShirshovTokens
public import CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov.ThueMorse

/-!
# Fine–Wilf Periodicity, Thue–Morse–Prouhet, Morse–Hedlund & Fibonacci Words, and Shirshov's Theorem

Umbrella module re-exporting strictly zero-`Real`, zero-`Complex`, and completely computable
(`0 noncomputable`) combinatorics on finite and infinite words (complementing the lexicographic
prefix-interval utilities in `CslibFrontier/Foundations/Data/List/Lex.lean`). Sub-modules under
`CslibFrontier.Foundations.Combinatorics.Words.FineWilfThueMorseMorseHedlundAndShirshov`:

* `FineWilf`: closed-form unit-exact binary extremal counterexample (`fineWilfExtremalWord`,
  `fineWilfExtremalWord_spec_and_iff`) witnessing sharpness of Mathlib's Fine–Wilf periodicity
  theorem (`List.HasPeriod.gcd`).
* `ThueMorse`: infinite-word slices (`wordSlice`, `IsInfWordFactor`; finite word powers `wordPow`
  come from `Words.Power`),
  the Prouhet–Thue–Morse binary word (`thueMorse`, `thueMorse_recurrence`,
  `prouhet_thueMorse_power_sums`, `thueMorse_overlapFree_and_cubeFree`), the binary
  unavoidable-square threshold (`binary_square_threshold_four`), and Thue's ternary square-free
  word (`thueTernary`, `thueTernary_surjective_and_squareFree`).
* `MorseHedlund`: eventual periodicity (`IsEventuallyPeriodic`), Morse and Hedlund's (1940)
  factor-complexity dichotomy (`morse_hedlund_eventuallyPeriodic_iff`), and periodic power factors.
* `FibonacciWord`: finite and infinite Fibonacci words (`fibFinite`, `fibWord`, `fibFactors`),
  morphism fixed-point properties (`fibFinite_and_fibWord_spec`), reversal closure, unique
  right-special factor, and exact `n + 1` complexity (`fibFactors_mem_and_card`).
* `FibonacciPalindromesAndBalance`: Droubay and Pirillo's (1999) exact palindrome counts
  (`fibFactors_palindrome_card`), aperiodicity of `fibWord`, `thueMorse`, and `thueTernary`, and
  strict `1`-balance (`fibWord_not_eventuallyPeriodic_and_balanced`).
* `ShirshovTokens`: Shirshov's `ℓ`-divided words (`IsShirshovDivided`,
  `instDecidableIsShirshovDivided`), primitive-recursive unavoidability threshold (`shirshovStep`,
  `shirshovThreshold`), and the prefix-free zero-headed token alphabet (`ShirshovTok`, `decTok`,
  `shirshov_promote_divided`, `shirshov_tokenize`).
* `Shirshov`: Shirshov's (1957) word-unavoidability theorem (`shirshov_unavoidability`), sharpness
  bounds, and Thue–Morse / Thue-ternary corollaries (`shirshov_sharpness_and_thue_corollaries`).

## Main results

* `Cslib.Combinatorics.Words.fineWilfExtremalWord_spec_and_iff`.
* `Cslib.Combinatorics.Words.thueMorse_recurrence`, `prouhet_thueMorse_power_sums`,
  `thueMorse_overlapFree_and_cubeFree`, `binary_square_threshold_four`,
  `thueTernary_surjective_and_squareFree`.
* `Cslib.Combinatorics.Words.morse_hedlund_eventuallyPeriodic_iff`, `fibFinite_and_fibWord_spec`,
  `fibFactors_mem_and_card`, `fibWord_not_eventuallyPeriodic_and_balanced`,
  `fibFactors_palindrome_card`.
* `Cslib.Combinatorics.Words.shirshov_unavoidability`, `shirshov_sharpness_and_thue_corollaries`.

## References

* E. Prouhet, *Mémoire sur quelques relations entre les puissances des nombres*, *C. R. Acad.
  Sci. Paris* 33 (1851)
* A. Thue, *Über unendliche Zeichenreihen*, *Norske Vid. Selsk. Skr.* (1906), and *Über die
  gegenseitige Lage gleicher Teile gewisser Zeichenreihen*, *Norske Vid. Selsk. Skr.* (1912)
* M. Morse, *Recurrent geodesics on a surface of negative curvature*, *Trans. AMS* 22 (1921)
* M. Morse, G. A. Hedlund, *Symbolic dynamics II: Sturmian trajectories*, *Amer. J. Math.* 62
  (1940)
* A. I. Shirshov, *On certain nonassociative nil-rings and algebraic algebras*, *Mat. Sb.* 41(83)
  / *On rings with identity relations*, *Mat. Sb.* 43(85) (1957)
* N. J. Fine, H. S. Wilf, *Uniqueness theorems for periodic functions*, *Proc. AMS* 16 (1965)
* X. Droubay, G. Pirillo, *Palindromes and Sturmian words*, *Theoret. Comput. Sci.* 223 (1999)
-/
