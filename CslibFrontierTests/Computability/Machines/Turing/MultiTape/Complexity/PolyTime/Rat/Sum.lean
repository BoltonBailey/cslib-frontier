/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import Mathlib.Tactic.FailIfNoProgress

/-!
# Ordinary-import clients for `PolyTime.Rat.Sum`

Concrete round-trip and malformed-input checks for `Decoder.rat`, mixed-sign rational summation
(`(-1 / 2) + (1 / 3) = -1 / 6`), unary rational encodings and reduced quotients, binary/list
extrema, and polynomial-time compositions via `fun_prop`.
-/

namespace CslibFrontierTests.PolyTimeRatSum

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Total rational decoder on mixed-sign and boundary words -/

example :
    Decoder.rat.decode (encRat (-1 / 2 : ℚ)) = -1 / 2 ∧
    Decoder.rat.decode (encRat (1 / 3 : ℚ)) = 1 / 3 ∧
    Decoder.rat.decode (encRat (-1 / 6 : ℚ)) = -1 / 6 ∧
    Decoder.rat.decode (encRat (0 : ℚ)) = 0 := by
  decide +kernel

example :
    (Decoder.list Decoder.rat).decode (encList encRat [-1 / 2, 1 / 3]) = [-1 / 2, 1 / 3] ∧
    ((Decoder.list Decoder.rat).decode (encList encRat [-1 / 2, 1 / 3])).sum = -1 / 6 := by
  decide +kernel

-- Boundary words: empty word, zero denominator, and unreduced fraction all decode totally.
example :
    Decoder.rat.decode [] = 0 ∧
    Decoder.rat.decode (encPair encIntBin encNat (3, 0)) = 0 ∧
    Decoder.rat.decode (encPair encIntBin encNat (-2, 4)) = -1 / 2 ∧
    Decoder.rat.decode (encPair encIntBin encNat (0, 5)) = 0 := by
  decide +kernel

example (q : ℚ) : Decoder.rat.decode (encRat q) = q :=
  Decoder.rat.decode_enc q

/-! ### Unary rational encoding and reduced quotients -/

example :
    encRatUnary (-1 / 2 : ℚ) = encRatUnaryData ((true, 1), 2) ∧
    (encRatUnary (0 : ℚ)).length = 8 ∧
    (encRatUnary (-1 / 2 : ℚ)).length = 11 ∧
    (encRatUnary (1 / 3 : ℚ)).length = 12 ∧
    (encRat (-1 / 2 : ℚ)).length ≤ (encRatUnary (-1 / 2 : ℚ)).length := by
  decide +kernel

-- Boundary on unary quotient formation: division by zero yields `0` and reducible ratios reduce.
example :
    ((3 : ℚ) / (0 : ℚ)) = 0 ∧
    ((4 : ℚ) / (6 : ℚ)).num = 2 ∧
    ((4 : ℚ) / (6 : ℚ)).den = 3 := by
  decide +kernel

example (q : ℚ) : q.den ≤ (encRatUnary q).length ∧ (encRat q).length ≤ (encRatUnary q).length :=
  ⟨den_le_length_encRatUnary q, length_encRat_le_encRatUnary q⟩

/-! ### Mixed-sign rational summation and list extrema -/

example :
    ([-1 / 2, 1 / 3] : List ℚ).sum = -1 / 6 ∧
    ([-1 / 2, 1 / 3, 1 / 6] : List ℚ).sum = 0 ∧
    ([] : List ℚ).sum = 0 ∧
    ([-1 / 2, 1 / 3, -5 / 6] : List ℚ).foldl max (-1 : ℚ) = 1 / 3 ∧
    ([-1 / 2, 1 / 3, -5 / 6] : List ℚ).foldl min (0 : ℚ) = -5 / 6 ∧
    ([] : List ℚ).foldl max (-1 / 2 : ℚ) = -1 / 2 ∧
    ([] : List ℚ).foldl min (1 / 3 : ℚ) = 1 / 3 := by
  decide +kernel

/-! ### Polynomial-time certificates and `fun_prop` compositions -/

example : ComputableInPolyTime (fun xs : List ℚ => xs.sum) (encList encRat) encRat := by
  fun_prop

example : ComputableInPolyTime (fun w : List Bool => ((Decoder.list Decoder.rat).decode w).sum)
    encBits encRat := by
  fun_prop

example : ComputableInPolyTime (fun l : List (List Bool) => (l.map Decoder.rat.decode).sum)
    (encList encBits) encRat := by
  fun_prop

example : ComputableInPolyTime
    (fun l : List (ℕ × ℕ) => (l.map fun p => (p.1 : ℚ) / (p.2 : ℚ)).sum)
    (encList (encPair encUnary encUnary)) encRat :=
  rat_sum.comp (.map (ratUnary_to_rat.comp ratUnary_divNat))

example : ComputableInPolyTime (fun q : ℚ => q.den) encRatUnary encUnary := by
  fun_prop

example : ComputableInPolyTime (fun q : ℚ => q) encRatUnary encRat := by
  fun_prop

example : ComputableInPolyTime
    (fun p : ℕ × ℕ => ((p.1 : ℚ) / (p.2 : ℚ)).den)
    (encPair encUnary encUnary) encUnary :=
  ratUnary_den.comp (ratUnary_divNat' (.fst _ _) (.snd _ _))

example : ComputableInPolyTime
    (fun p : ℚ × ℚ => (p.1.den : ℚ) / (p.2.den : ℚ))
    (encPair encRatUnary encRatUnary) encRatUnary := by
  fun_prop

example : ComputableInPolyTime (fun p : ℚ × ℚ => max p.1 p.2 - min p.1 p.2)
    (encPair encRat encRat) encRat := by
  fun_prop

example : ComputableInPolyTime
    (fun p : ℚ × List ℚ => p.2.foldl max p.1 - p.2.foldl min p.1)
    (encPair encRat (encList encRat)) encRat :=
  rat_sub' rat_listMaxD rat_listMinD

-- Boundary check: binary-to-unary conversion on `ℚ` is exponential and must fail `fun_prop`.
example : True := by
  fail_if_success
    exact (by fun_prop : ComputableInPolyTime (fun q : ℚ => q) encRat encRatUnary)
  trivial

end CslibFrontierTests.PolyTimeRatSum
