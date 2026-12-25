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
import CslibFrontier.Computability.Languages.Code.MultitapeDecidability
meta import CslibFrontier.Computability.Languages.Code.DependenceDecision
meta import CslibFrontier.Computability.Languages.Code.MultitapeDecidability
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

Theorems 9.3 and 9.4 (`MultitapeDecidability`) run with the two-tape automaton `prefixPairNFA`
for the pairs `(x, y)` with `x` a proper prefix of `y` or `x = y = ε`, a relation `ω_D` for prefix
dependence (Table 9.2, finite-state row). Theorem 9.4 accepts the empty language, `0*1` and
`{01, 10}` as prefix codes and rejects `{0, 01, 10}` (`0` is a prefix of `01`) and `0*` (empty
word); Theorem 9.3 finds `ω_D ∩ {1} × 0*1` empty and `ω_D ∩ 0⁺ × 0*1` nonempty.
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

/-! ### Theorems 9.3 and 9.4: a two-tape automaton for prefix codes -/

/-- The states of `prefixPairNFA`; `pending a` waits for the letter `a` on tape `1`. -/
inductive PrefixPairState where
  | init
  | common
  | pending (a : Bool)
  | tail
  deriving DecidableEq, Fintype

/-- The transitions of `prefixPairNFA`: from `common` read a letter on tape `0` and then the
same letter on tape `1`, or read a letter on tape `1` alone and move to `tail`, which reads the
rest of tape `1`. -/
def prefixPairMove : PrefixPairState → TapeAction 2 Bool → PrefixPairState → Bool
  | .common, some (i, a), .pending b => decide (i = 0) && a == b
  | .pending a, some (i, b), .common => decide (i = 1) && a == b
  | .common, some (i, _), .tail => decide (i = 1)
  | .tail, some (i, _), .tail => decide (i = 1)
  | _, _, _ => false

/-- A two-tape automaton accepting the pairs `(x, y)` such that `x` is a proper prefix of `y`
(from `common`) or `x = y = ε` (from `init`). -/
def prefixPairNFA : NFA (TapeAction 2 Bool) PrefixPairState where
  step q a := {q' | prefixPairMove q a q' = true}
  start := {.init, .common}
  accept := {.init, .tail}

instance (q : PrefixPairState) (a : TapeAction 2 Bool) :
    DecidablePred (· ∈ prefixPairNFA.step q a) :=
  fun q' => inferInstanceAs (Decidable (prefixPairMove q a q' = true))

instance : DecidablePred (· ∈ prefixPairNFA.start) :=
  fun q => inferInstanceAs (Decidable (q = .init ∨ q = .common))

instance : DecidablePred (· ∈ prefixPairNFA.accept) :=
  fun q => inferInstanceAs (Decidable (q = .init ∨ q = .tail))

/-- What a path of `prefixPairNFA` from a state to an accepting state reads on the two tapes. -/
def PrefixPairInv : PrefixPairState → List Bool → List Bool → Prop
  | .init, x, y => x = [] ∧ y = []
  | .common, x, y => ∃ b z, y = x ++ b :: z
  | .pending a, x, y => ∃ b z, y = a :: (x ++ b :: z)
  | .tail, x, _ => x = []

theorem prefixPairInv_of_path {q q' : PrefixPairState} {w : List (TapeAction 2 Bool)}
    (P : prefixPairNFA.Path q q' w) (hq' : q' ∈ prefixPairNFA.accept) :
    PrefixPairInv q (tapeWord 0 w) (tapeWord 1 w) := by
  induction P with
  | nil q =>
    rcases hq' with rfl | rfl
    exacts [⟨rfl, rfl⟩, rfl]
  | cons t q u a x ht P ih =>
    have ih := ih hq'
    change prefixPairMove q a t = true at ht
    rcases a with _ | ⟨i, d⟩
    · rcases q <;> rcases t <;> simp [prefixPairMove] at ht
    fin_cases i <;> rcases q with _ | _ | c | _ <;> rcases t with _ | _ | e | _ <;>
      simp only [prefixPairMove, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        Bool.false_eq_true] at ht <;> simp_all [PrefixPairInv]

theorem exists_path_tail (z : List Bool) : ∃ w, Nonempty (prefixPairNFA.Path .tail .tail w) ∧
    tapeWord 0 w = [] ∧ tapeWord 1 w = z := by
  induction z with
  | nil => exact ⟨[], ⟨.nil _⟩, rfl, rfl⟩
  | cons b z ih =>
    obtain ⟨w, ⟨P⟩, h0, h1⟩ := ih
    exact ⟨some (1, b) :: w, ⟨.cons _ _ _ _ _ rfl P⟩, by simpa, by simpa⟩

theorem exists_path_common (x : List Bool) (b : Bool) (z : List Bool) :
    ∃ w, Nonempty (prefixPairNFA.Path .common .tail w) ∧
      tapeWord 0 w = x ∧ tapeWord 1 w = x ++ b :: z := by
  induction x with
  | nil =>
    obtain ⟨w, ⟨P⟩, h0, h1⟩ := exists_path_tail z
    exact ⟨some (1, b) :: w, ⟨.cons _ _ _ _ _ rfl P⟩, by simpa, by simpa⟩
  | cons a x ih =>
    obtain ⟨w, ⟨P⟩, h0, h1⟩ := ih
    refine ⟨some (0, a) :: some (1, a) :: w,
      ⟨.cons (.pending a) _ _ _ _ (by simp [prefixPairNFA, prefixPairMove])
        (.cons _ _ _ _ _ (by simp [prefixPairNFA, prefixPairMove]) P)⟩, ?_, ?_⟩ <;>
      simp [h0, h1]

/-- The relation of `prefixPairNFA`: proper-prefix pairs and `(ε, ε)`. -/
theorem mem_multitapeAccepts_prefixPairNFA {t : Fin 2 → List Bool} :
    t ∈ multitapeAccepts prefixPairNFA ↔ t 0 = [] ∧ t 1 = [] ∨ t 0 ≠ t 1 ∧ t 0 <+: t 1 := by
  constructor
  · rintro ⟨w, hw, ht⟩
    obtain ⟨q, hq, q', hq', ⟨P⟩⟩ := NFA.accepts_iff_exists_path.mp hw
    have h := prefixPairInv_of_path P hq'
    rw [ht 0, ht 1] at h
    rcases hq with rfl | rfl
    · exact Or.inl h
    · obtain ⟨b, z, h⟩ := h
      refine Or.inr ⟨fun he => ?_, ⟨b :: z, h.symm⟩⟩
      rw [he] at h
      simpa using congrArg List.length h
  · rintro (⟨h0, h1⟩ | ⟨hne, z, hz⟩)
    · refine ⟨[], NFA.accepts_iff_exists_path.mpr ⟨.init, .inl rfl, .init, .inl rfl, ⟨.nil _⟩⟩,
        fun i => ?_⟩
      fin_cases i <;> simp [h0, h1]
    · obtain _ | ⟨b, z⟩ := z
      · exact absurd (by simpa using hz) hne
      obtain ⟨w, ⟨P⟩, h0, h1⟩ := exists_path_common (t 0) b z
      refine ⟨w, NFA.accepts_iff_exists_path.mpr ⟨.common, .inr rfl, .tail, .inr rfl, ⟨P⟩⟩,
        fun i => ?_⟩
      fin_cases i
      exacts [h0, h1.trans hz]

/-- The relation of `prefixPairNFA` is a relation `ω_D` (p. 579) for prefix dependence. -/
theorem range_mem_prefixDependent :
    ∀ t ∈ multitapeAccepts prefixPairNFA, Set.range t ∈ prefixDependent := by
  intro t ht
  rcases mem_multitapeAccepts_prefixPairNFA.mp ht with ⟨h0, -⟩ | ⟨hne, hp⟩
  · exact Or.inl ⟨0, h0⟩
  · exact Or.inr ⟨t 0, ⟨0, rfl⟩, t 1, ⟨1, rfl⟩, hne, hp⟩

theorem pair_mem_multitapeAccepts {x y : List Bool} (hne : x ≠ y) (hp : x <+: y) :
    ![x, y] ∈ multitapeAccepts prefixPairNFA :=
  mem_multitapeAccepts_prefixPairNFA.mpr (Or.inr ⟨hne, hp⟩)

theorem exists_mem_multitapeAccepts :
    ∀ L ∈ prefixDependent, L.encard ≤ 2 →
      ∃ t ∈ multitapeAccepts prefixPairNFA, Set.range t = L := by
  have pair {L : Set (List Bool)} {x y} (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) (hp : x <+: y)
      (hL : L.encard ≤ 2) : ∃ t ∈ multitapeAccepts prefixPairNFA, Set.range t = L := by
    refine ⟨_, pair_mem_multitapeAccepts hne hp, ?_⟩
    rw [Matrix.range_cons_cons_empty]
    exact (Set.toFinite _).eq_of_subset_of_encard_le (Set.pair_subset hx hy)
      (by rw [Set.encard_pair hne]; exact hL)
  rintro L (hε | ⟨x, hx, y, hy, hne, hp⟩) hL
  · by_cases hs : L ⊆ {[]}
    · refine ⟨![[], []], mem_multitapeAccepts_prefixPairNFA.mpr (Or.inl ⟨rfl, rfl⟩), ?_⟩
      rw [Matrix.range_cons_cons_empty, Set.pair_eq_singleton]
      exact (Set.singleton_subset_iff.mpr hε).antisymm hs
    · obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp hs
      exact pair hε hy (Ne.symm hy') List.nil_prefix hL
  · exact pair hx hy hne hp hL

/-- Theorem 9.4 for prefix dependence: decides whether `L(M)` is a prefix code not containing
`ε`. -/
def decPrefixByMultitape {Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA Bool Q)
    [DecidablePred (· ∈ M.accept)] : Decidable ((M.accepts : Set (List Bool)) ∉ prefixDependent) :=
  decidableNotMemAcceptsOfMultitape prefixPairNFA isNDependenceSystem_prefix
    range_mem_prefixDependent exists_mem_multitapeAccepts M

#guard (decPrefixByMultitape emptyLang).decide
#guard (decPrefixByMultitape zeroStarOne).decide
#guard (decPrefixByMultitape oneTen).decide
#guard !(decPrefixByMultitape zeroOneTen).decide
#guard !(decPrefixByMultitape zeroStar).decide

instance (i : Fin 2) : DecidablePred (· ∈ (![single, zeroStarOne] i).accept) :=
  fun q => decidable_of_iff (q = 1) (by fin_cases i <;> exact Iff.rfl)

instance (i : Fin 2) : DecidablePred (· ∈ (![zeroPlus, zeroStarOne] i).accept) :=
  fun q => decidable_of_iff (q = 1) (by fin_cases i <;> exact Iff.rfl)

-- Theorem 9.3 directly: `{1} × 0*1` has no proper-prefix pair, `0⁺ × 0*1` has `(0, 01)`.
#guard decide (multitapeAccepts prefixPairNFA ∩
  Set.univ.pi (fun i => ((![single, zeroStarOne] i).accepts : Set (List Bool))) = ∅)
#guard !decide (multitapeAccepts prefixPairNFA ∩
  Set.univ.pi (fun i => ((![zeroPlus, zeroStarOne] i).accepts : Set (List Bool))) = ∅)

end CslibFrontierTests.RegularCodeProperties
