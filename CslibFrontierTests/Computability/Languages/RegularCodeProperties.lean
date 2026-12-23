/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.Computability.Languages.Code.DependenceDecision
import CslibFrontier.Computability.Languages.Code.RegularFinite
import CslibFrontier.Computability.Languages.Code.RegularIntercode
import CslibFrontier.Computability.Languages.Code.RegularSemaphore
import CslibFrontier.Computability.Languages.Code.RegularSyntacticMonoid
import CslibFrontier.Computability.Languages.Code.ImplicationalConditions
meta import CslibFrontier.Computability.Languages.Code.DependenceDecision
meta import CslibFrontier.Computability.Languages.Code.RegularFinite
meta import CslibFrontier.Computability.Languages.Code.RegularIntercode
meta import CslibFrontier.Computability.Languages.Code.RegularOutfix
meta import CslibFrontier.Computability.Languages.Code.RegularPSCodes
meta import CslibFrontier.Computability.Languages.Code.RegularSemaphore
meta import CslibFrontier.Computability.Languages.Code.RegularSolid
meta import CslibFrontier.Computability.Languages.Code.RegularSyntacticMonoid
meta import CslibFrontier.Computability.Languages.Code.RegularTwoCode

/-!
# Executable checks for the regular-language code-property decision procedures

Runs the decision procedures of `CslibFrontier.Computability.Languages.Code.RegularOutfix`,
`RegularSemaphore`, `RegularSolid`, `RegularIntercode`, `RegularPSCodes` and `RegularFinite`
(Jürgensen–Konstantinidis, Table 9.1) on
small DFAs over `Bool`: one accepting `0*1`, a right semaphore code that is neither s-infix nor
solid; one accepting `{1}`, which is solid and uniform but not a semaphore code; one accepting
`10*`, a left semaphore code that is not p-infix; one accepting `{0, 01, 10}`, which is neither
overlap-free nor a `4`-ps-code; one accepting `{01, 10}`, which is infix-free but not comma-free
and not an intercode of any index (`(01)ⁿ⁺¹ = 0 (10)ⁿ 1`); and one accepting `{0, 1101011}`, an
intercode of index `2` that is not comma-free; and one accepting `{01, 0010}`, an outfix code
that is not a `p₂`-, `s₂`-, `i₂`- or `o₂`-code (`0010 = 0·0·1·0`). The `n`-code procedure for
finite languages runs on `{0, 01, 10}`, a `2`-code that is not a `3`-code (`0·10 = 01·0`).
The `2`- and `3`-ps-code procedures run on `0⁺` and `{0, 010}` (not `2`-ps-codes), on `0⁺1⁺` and
`{0, 01, 10}` (`2`-ps-codes that are not `3`-ps-codes), on `{00, 001, 11, 011}` (a `3`-ps-code
that is not a `4`-ps-code) and on the prefix code `0*1`.

The `2`-code procedure (`RegularTwoCode`) accepts `0*1`, `{1}`, `{0, 01, 10}`, `{01, 10}` and
`{01}`. It rejects `{ε, 1}` and `0*` (empty word), `0⁺` (`0`, `00`), `(01)⁺` (powers of a word
that is not a letter) and `{01, 010101}` (the powers `(01)¹` and `(01)³`, found only after
exploring the orbit past an intermediate rejecting state).

The procedure of Proposition 8.1(2) (`PointedPredicate.IsInvariant.decidableAccepts`, in
`RegularSyntacticMonoid`) runs with the implicational conditions `I_i` and `I_solid`: `I_i` holds
on `{1}` and `{01, 10}` and fails on `{0, 01, 10}` and `0⁺`; `I_solid` holds on `{1}` and fails
on `{01, 10}`. Its non-erasing hypothesis is discharged by `decide`; the syntactic morphism of
`0*` erases `0`.

The procedure of Theorem 9.2 (`PointedPredicate.IsInvariant.decidableNotMemAccepts`, in
`DependenceDecision`) runs for the dependence systems of p-infix codes (`I_pi`) and of s-infix
codes (`I_si`), on every branch: the empty language (independent for both), `0*1` and `1*0`
(p-infix codes that are not s-infix codes), `01*` (an s-infix code), `0⁺` (neither; non-erasing
syntactic morphism) and the words containing `1` (neither; the syntactic morphism erases `0`).
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.RegularCodeProperties

open Cslib.Language

/-- A DFA for `0*1`: state `0` reads zeros, `1` accepts, `2` is a sink. -/
def zeroStarOne : DFA Bool (Fin 3) :=
  ⟨fun q b => if q = 0 then (if b then 1 else 0) else 2, 0, {1}⟩

instance : DecidablePred (· ∈ zeroStarOne.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1))

/-- A DFA for the singleton `{1}`. -/
def single : DFA Bool (Fin 3) :=
  ⟨fun q b => if q = 0 ∧ b then 1 else 2, 0, {1}⟩

instance : DecidablePred (· ∈ single.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1))

#guard decide (IsRightSemaphore zeroStarOne.accepts)
#guard !decide (IsLeftSemaphore zeroStarOne.accepts)
#guard decide (IsPInfix zeroStarOne.accepts)
#guard !decide (IsSInfix zeroStarOne.accepts)
#guard !decide (IsCommaFree zeroStarOne.accepts)
#guard !decide (IsSolid zeroStarOne.accepts)
#guard decide (IsOverlapFree zeroStarOne.accepts)
#guard !(decidableExistsForallLengthEqAccepts zeroStarOne).decide
#guard decide (IsNPSCode 4 zeroStarOne.accepts)

#guard !decide (IsRightSemaphore single.accepts)
#guard !decide (IsLeftSemaphore single.accepts)
#guard decide (IsPInfix single.accepts)
#guard decide (IsSInfix single.accepts)
#guard decide (IsCommaFree single.accepts)
#guard decide (IsSolid single.accepts)
#guard (decidableExistsForallLengthEqAccepts single).decide

/-- A DFA for `10*`: state `0` reads the leading one, `1` accepts and reads zeros, `2` is a
sink. -/
def oneZeroStar : DFA Bool (Fin 3) :=
  ⟨fun q b => if q = 0 then (if b then 1 else 2) else if q = 1 ∧ !b then 1 else 2, 0, {1}⟩

instance : DecidablePred (· ∈ oneZeroStar.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1))

/-- A DFA over the words of length at most two: state `1` is `0`, `2` is `1`, `3` is `01`,
`4` is `10` and `5` is a sink. -/
def upToTwo (acc : Set (Fin 6)) : DFA Bool (Fin 6) :=
  ⟨fun q b => match q.val, b with
    | 0, false => 1 | 0, true => 2 | 1, true => 3 | 2, false => 4 | _, _ => 5, 0, acc⟩

/-- A DFA for `{0, 01, 10}`. -/
def zeroOneTen : DFA Bool (Fin 6) := upToTwo {1, 3, 4}

instance : DecidablePred (· ∈ zeroOneTen.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1 ∨ q = 3 ∨ q = 4))

/-- A DFA for `{01, 10}`. -/
def oneTen : DFA Bool (Fin 6) := upToTwo {3, 4}

instance : DecidablePred (· ∈ oneTen.accept) :=
  fun q => inferInstanceAs (Decidable (q = 3 ∨ q = 4))

#guard decide (IsLeftSemaphore oneZeroStar.accepts)
#guard !decide (IsPInfix oneZeroStar.accepts)

#guard !decide (IsOverlapFree zeroOneTen.accepts)
#guard !decide (IsNPSCode 4 zeroOneTen.accepts)
#guard !decide (IsPInfix zeroOneTen.accepts)

#guard decide (IsInfixFree oneTen.accepts)
#guard !decide (IsCommaFree oneTen.accepts)
#guard !decide (IsIntercode 1 oneTen.accepts)
#guard !decide (IsIntercode 2 oneTen.accepts)
#guard !decide (IsIntercode 3 oneTen.accepts)

#guard decide (IsIntercode 0 single.accepts)
#guard decide (IsIntercode 2 single.accepts)
#guard !decide (IsIntercode 0 zeroStarOne.accepts)

/-- A DFA for `{0, 1101011}`: state `1` is `0`, states `2`–`8` read `1101011` (state `8`
accepts), and `9` is a sink. -/
def zeroOrWord : DFA Bool (Fin 10) :=
  ⟨fun q b => match q.val, b with
    | 0, false => 1 | 0, true => 2 | 2, true => 3 | 3, false => 4 | 4, true => 5
    | 5, false => 6 | 6, true => 7 | 7, true => 8 | _, _ => 9, 0, {1, 8}⟩

instance : DecidablePred (· ∈ zeroOrWord.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1 ∨ q = 8))

#guard !decide (IsCommaFree zeroOrWord.accepts)
#guard !decide (IsIntercode 1 zeroOrWord.accepts)
#guard decide (IsIntercode 2 zeroOrWord.accepts)
#guard decide (IsIntercode 3 zeroOrWord.accepts)

#guard decide (IsHypercode single.accepts)
#guard decide (IsHypercode oneTen.accepts)
#guard !decide (IsHypercode zeroOneTen.accepts)
#guard !decide (IsHypercode zeroStarOne.accepts)

/-- A DFA for `{01, 0010}`: states `1`–`5` are `0`, `01`, `00`, `001`, `0010`, and `6` is a
sink. -/
def zeroOneOrWord : DFA Bool (Fin 7) :=
  ⟨fun q b => match q.val, b with
    | 0, false => 1 | 1, true => 2 | 1, false => 3 | 3, true => 4 | 4, false => 5
    | _, _ => 6, 0, {2, 5}⟩

instance : DecidablePred (· ∈ zeroOneOrWord.accept) :=
  fun q => inferInstanceAs (Decidable (q = 2 ∨ q = 5))

#guard decide (IsOutfixFree zeroOneOrWord.accepts)
#guard !decide (IsHypercode zeroOneOrWord.accepts)

#guard decide (IsAntichain (PShuffle 2) oneTen.accepts)
#guard decide (IsAntichain (SShuffle 2) oneTen.accepts)
#guard decide (IsAntichain (IShuffle 2) oneTen.accepts)
#guard decide (IsAntichain (OShuffle 2) oneTen.accepts)
#guard !decide (IsAntichain (PShuffle 2) zeroOneOrWord.accepts)
#guard !decide (IsAntichain (SShuffle 2) zeroOneOrWord.accepts)
#guard !decide (IsAntichain (IShuffle 2) zeroOneOrWord.accepts)
#guard !decide (IsAntichain (OShuffle 2) zeroOneOrWord.accepts)
#guard !decide (IsAntichain (PShuffle 2) zeroStarOne.accepts)
#guard !decide (IsAntichain (OShuffle 3) zeroStarOne.accepts)

#guard decide (IsNCode 2 (({[false], [false, true], [true, false]} : Finset (List Bool)) :
  Set (List Bool)))
#guard !decide (IsNCode 3 (({[false], [false, true], [true, false]} : Finset (List Bool)) :
  Set (List Bool)))

/-- A DFA for `0⁺`: state `1` accepts and reads zeros, `2` is a sink. -/
def zeroPlus : DFA Bool (Fin 3) :=
  ⟨fun q b => if !b ∧ q ≠ 2 then 1 else 2, 0, {1}⟩

instance : DecidablePred (· ∈ zeroPlus.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1))

/-- A DFA for `{0, 010}`: states `1`–`3` are `0`, `01`, `010`, and `4` is a sink. -/
def zeroOrZeroOneZero : DFA Bool (Fin 5) :=
  ⟨fun q b => match q.val, b with
    | 0, false => 1 | 1, true => 2 | 2, false => 3 | _, _ => 4, 0, {1, 3}⟩

instance : DecidablePred (· ∈ zeroOrZeroOneZero.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1 ∨ q = 3))

/-- A DFA for `0⁺1⁺`: state `1` reads zeros, `2` accepts and reads ones, `3` is a sink. -/
def zeroPlusOnePlus : DFA Bool (Fin 4) :=
  ⟨fun q b => match q.val, b with
    | 0, false => 1 | 1, false => 1 | 1, true => 2 | 2, true => 2 | _, _ => 3, 0, {2}⟩

instance : DecidablePred (· ∈ zeroPlusOnePlus.accept) :=
  fun q => inferInstanceAs (Decidable (q = 2))

/-- A DFA for `{00, 001, 11, 011}`: states `1`–`7` are `0`, `00`, `001`, `1`, `11`, `01`,
`011`, and `8` is a sink. -/
def threePSWord : DFA Bool (Fin 9) :=
  ⟨fun q b => match q.val, b with
    | 0, false => 1 | 0, true => 4 | 1, false => 2 | 1, true => 6 | 2, true => 3
    | 4, true => 5 | 6, true => 7 | _, _ => 8, 0, {2, 3, 5, 7}⟩

instance : DecidablePred (· ∈ threePSWord.accept) :=
  fun q => inferInstanceAs (Decidable (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7))

#guard !decide (IsNPSCode 2 zeroPlus.accepts)
#guard !decide (IsNPSCode 3 zeroPlus.accepts)
#guard !decide (IsNPSCode 2 zeroOrZeroOneZero.accepts)
#guard decide (IsNPSCode 2 zeroPlusOnePlus.accepts)
#guard !decide (IsNPSCode 3 zeroPlusOnePlus.accepts)
#guard decide (IsNPSCode 2 zeroOneTen.accepts)
#guard !decide (IsNPSCode 3 zeroOneTen.accepts)
#guard decide (IsNPSCode 3 threePSWord.accepts)
#guard !decide (IsNPSCode 4 threePSWord.accepts)
#guard decide (IsNPSCode 2 zeroStarOne.accepts)
#guard decide (IsNPSCode 3 zeroStarOne.accepts)

/-- A DFA for `0*`: state `0` accepts and reads zeros, `1` is a sink. -/
def zeroStar : DFA Bool (Fin 2) :=
  ⟨fun q b => if !b ∧ q = 0 then 0 else 1, 0, {0}⟩

instance : DecidablePred (· ∈ zeroStar.accept) :=
  fun q => inferInstanceAs (Decidable (q = 0))

#guard decide (∀ w, single.accepts.homSyntacticMonoid w = 1 → w = 1)
#guard decide (∀ w, zeroPlus.accepts.homSyntacticMonoid w = 1 → w = 1)
#guard !decide (∀ w, zeroStar.accepts.homSyntacticMonoid w = 1 → w = 1)

/-- A DFA for `{ε, 1}`. -/
def emptyOrOne : DFA Bool (Fin 6) := upToTwo {0, 2}

instance : DecidablePred (· ∈ emptyOrOne.accept) :=
  fun q => inferInstanceAs (Decidable (q = 0 ∨ q = 2))

/-- A DFA for sets of powers `(01)ⁿ` with `n ≤ 3`: state `2k` has read `(01)ᵏ`, state `2k + 1`
has read `(01)ᵏ0`, and `7` is a sink. -/
def zeroOnePowers (acc : Set (Fin 8)) : DFA Bool (Fin 8) :=
  ⟨fun q b => if q.val < 6 ∧ (q.val % 2 == 0) = !b then q + 1 else 7, 0, acc⟩

/-- A DFA for `{01, 010101}`. -/
def zeroOneOneThree : DFA Bool (Fin 8) := zeroOnePowers {2, 6}

instance : DecidablePred (· ∈ zeroOneOneThree.accept) :=
  fun q => inferInstanceAs (Decidable (q = 2 ∨ q = 6))

/-- A DFA for `{01}`. -/
def zeroOneOnly : DFA Bool (Fin 8) := zeroOnePowers {2}

instance : DecidablePred (· ∈ zeroOneOnly.accept) :=
  fun q => inferInstanceAs (Decidable (q = 2))

/-- A DFA for `(01)⁺`: state `1` has read an odd-length prefix, `2` accepts, `3` is a sink. -/
def zeroOnePlus : DFA Bool (Fin 4) :=
  ⟨fun q b => match q.val, b with
    | 0, false => 1 | 2, false => 1 | 1, true => 2 | _, _ => 3, 0, {2}⟩

instance : DecidablePred (· ∈ zeroOnePlus.accept) :=
  fun q => inferInstanceAs (Decidable (q = 2))

#guard decide (IsNCode 2 (zeroStarOne.accepts : Set (List Bool)))
#guard decide (IsNCode 2 (single.accepts : Set (List Bool)))
#guard decide (IsNCode 2 (zeroOneTen.accepts : Set (List Bool)))
#guard decide (IsNCode 2 (oneTen.accepts : Set (List Bool)))
#guard decide (IsNCode 2 (zeroOneOnly.accepts : Set (List Bool)))
#guard !decide (IsNCode 2 (emptyOrOne.accepts : Set (List Bool)))
#guard !decide (IsNCode 2 (zeroStar.accepts : Set (List Bool)))
#guard !decide (IsNCode 2 (zeroPlus.accepts : Set (List Bool)))
#guard !decide (IsNCode 2 (zeroOnePlus.accepts : Set (List Bool)))
#guard !decide (IsNCode 2 (zeroOneOneThree.accepts : Set (List Bool)))

/-- The condition `I_i` is decidable on finite pointed monoids. -/
def decInfix (N : Type) [Monoid N] [Fintype N] [DecidableEq N] (A : Set N)
    [DecidablePred (· ∈ A)] : Decidable (infixCondition N A) :=
  inferInstanceAs (Decidable (∀ u ∈ A, ∀ x y : N, x * u * y ∈ A → x = 1 ∧ y = 1))

/-- The condition `I_solid` is decidable on finite pointed monoids. -/
def decSolid (N : Type) [Monoid N] [Fintype N] [DecidableEq N] (A : Set N)
    [DecidablePred (· ∈ A)] : Decidable (solidCondition N A) :=
  inferInstanceAs (Decidable ((∀ u ∈ A, ∀ x y : N, x * u * y ∈ A → x = 1 ∧ y = 1) ∧
    ∀ x y z : N, x * y ∈ A → y * z ∈ A → x = 1 ∨ z = 1 ∨ y = 1))

#guard (isInvariant_infixCondition.decidableAccepts decInfix single (by decide)).decide
#guard (isInvariant_infixCondition.decidableAccepts decInfix oneTen (by decide)).decide
#guard !(isInvariant_infixCondition.decidableAccepts decInfix zeroOneTen (by decide)).decide
#guard !(isInvariant_infixCondition.decidableAccepts decInfix zeroPlus (by decide)).decide
#guard (isInvariant_solidCondition.decidableAccepts decSolid single (by decide)).decide
#guard !(isInvariant_solidCondition.decidableAccepts decSolid oneTen (by decide)).decide

/-! ### Theorem 9.2: independence via invariant predicates -/

/-- A DFA for `1*0`. -/
def oneStarZero : DFA Bool (Fin 3) :=
  ⟨fun q b => if q = 0 then (if b then 0 else 1) else 2, 0, {1}⟩

instance : DecidablePred (· ∈ oneStarZero.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1))

/-- A DFA for `01*`. -/
def zeroOneStar : DFA Bool (Fin 3) :=
  ⟨fun q b => if q = 0 ∧ !b then 1 else if q = 1 ∧ b then 1 else 2, 0, {1}⟩

instance : DecidablePred (· ∈ zeroOneStar.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1))

/-- A DFA for the words containing `1`. -/
def containsOne : DFA Bool (Fin 3) :=
  ⟨fun q b => if b ∨ q = 1 then 1 else 0, 0, {1}⟩

instance : DecidablePred (· ∈ containsOne.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1))

/-- A DFA accepting nothing. -/
def emptyLang : DFA Bool (Fin 3) :=
  ⟨fun _ _ => 0, 0, {1}⟩

instance : DecidablePred (· ∈ emptyLang.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1))

/-- The DFAs of this section, `zeroStarOne` and `zeroPlus` start in the non-accepting state `0`,
so none of them accepts the empty word. -/
theorem startNotAccept : (0 : Fin 3) ∉ ({1} : Set (Fin 3)) := by decide

/-- The condition `I_pi` is decidable on finite pointed monoids. -/
def decPInfix (N : Type) [Monoid N] [Fintype N] [DecidableEq N] (A : Set N)
    [DecidablePred (· ∈ A)] : Decidable (pInfixCondition N A) :=
  inferInstanceAs (Decidable (∀ u ∈ A, ∀ x y : N, x * u * y ∈ A → y = 1))

/-- The condition `I_si` is decidable on finite pointed monoids. -/
def decSInfix (N : Type) [Monoid N] [Fintype N] [DecidableEq N] (A : Set N)
    [DecidablePred (· ∈ A)] : Decidable (sInfixCondition N A) :=
  inferInstanceAs (Decidable (∀ u ∈ A, ∀ x y : N, x * u * y ∈ A → x = 1))

/-- Theorem 9.2 for the dependence system of p-infix codes. -/
def decPInfixAccepts {Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA Bool Q)
    [DecidablePred (· ∈ M.accept)] (h0 : [] ∉ M.accepts) :
    Decidable (M.accepts ∉ {L : Language Bool | ¬IsPInfix L}) :=
  isInvariant_pInfixCondition.decidableNotMemAccepts decPInfix
    (fun _ _ => not_not.trans pInfixCondition_iff.symm)
    (fun _ _ hu hL => homSyntacticMonoid_nonErasing_of_isPrefixFree
      (not_not.mp hL).isPrefixFree hu) M h0

/-- Theorem 9.2 for the dependence system of s-infix codes. -/
def decSInfixAccepts {Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA Bool Q)
    [DecidablePred (· ∈ M.accept)] (h0 : [] ∉ M.accepts) :
    Decidable (M.accepts ∉ {L : Language Bool | ¬IsSInfix L}) :=
  isInvariant_sInfixCondition.decidableNotMemAccepts decSInfix
    (fun _ _ => not_not.trans sInfixCondition_iff.symm)
    (fun _ _ hu hL => homSyntacticMonoid_nonErasing_of_isSuffixFree
      (not_not.mp hL).isSuffixFree hu) M h0

#guard (decPInfixAccepts emptyLang startNotAccept).decide
#guard (decPInfixAccepts zeroStarOne startNotAccept).decide
#guard (decPInfixAccepts oneStarZero startNotAccept).decide
#guard !(decPInfixAccepts zeroPlus startNotAccept).decide
#guard !(decPInfixAccepts containsOne startNotAccept).decide

#guard (decSInfixAccepts emptyLang startNotAccept).decide
#guard (decSInfixAccepts zeroOneStar startNotAccept).decide
#guard !(decSInfixAccepts zeroStarOne startNotAccept).decide
#guard !(decSInfixAccepts zeroPlus startNotAccept).decide
#guard !(decSInfixAccepts containsOne startNotAccept).decide

-- The words containing `1` take the erasing branch: the syntactic morphism erases `0`.
#guard !decide (∀ w, containsOne.accepts.homSyntacticMonoid w = 1 → w = 1)

end CslibFrontierTests.RegularCodeProperties
