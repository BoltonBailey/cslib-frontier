/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import Mathlib.Computability.DFA
public import CslibFrontier.Computability.Languages.QuotientBy

import CslibFrontier.Computability.Languages.RegularLanguage

/-!
# Prefixes, suffixes and infixes of regular languages

Yu [Yu1997, §4.2, Theorem 4.3 (1)–(3)] states that the regular languages are closed under taking
all prefixes, all suffixes and all infixes (factors) of their words.

## Main definitions

* `Cslib.ForMathlib.Language.prefixes L`, `Cslib.ForMathlib.Language.suffixes L`,
  `Cslib.ForMathlib.Language.infixes L`.

## Main results

* `Cslib.ForMathlib.Language.IsRegular.prefixes`, `Cslib.ForMathlib.Language.IsRegular.suffixes`,
  `Cslib.ForMathlib.Language.IsRegular.infixes` [Yu1997, §4.2, Theorem 4.3 (1)–(3)].

## Implementation notes

Yu realizes each operation by a finite transducer. Here the prefixes are defined as the right
quotient `Cslib.ForMathlib.Language.rightQuotientBy` of `L` by all words and the suffixes as its
left quotient `Cslib.ForMathlib.Language.leftQuotientBy`, so regularity is the quotient closure in
`RegularLanguage.lean`; the infixes are the suffixes of the prefixes.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §4.2][Yu1997]
-/

@[expose] public section

namespace Cslib.ForMathlib.Language

variable {α : Type*} {L : Language α}

/-- The prefixes of the words of `L`: its right quotient by all words. -/
def prefixes (L : Language α) : Language α :=
  rightQuotientBy L ⊤

/-- The suffixes of the words of `L`: its left quotient by all words. -/
def suffixes (L : Language α) : Language α :=
  leftQuotientBy L ⊤

/-- The infixes (factors) of the words of `L`: the suffixes of its prefixes. -/
def infixes (L : Language α) : Language α :=
  suffixes (prefixes L)

@[simp] theorem mem_prefixes {x : List α} : x ∈ prefixes L ↔ ∃ y, x ++ y ∈ L :=
  ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, trivial, hy⟩⟩

@[simp] theorem mem_suffixes {y : List α} : y ∈ suffixes L ↔ ∃ x, x ++ y ∈ L :=
  ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, trivial, hx⟩⟩

@[simp] theorem mem_infixes {y : List α} : y ∈ infixes L ↔ ∃ x z, x ++ y ++ z ∈ L := by
  simp only [infixes, mem_suffixes, mem_prefixes]

/-- **Prefix closure** [Yu1997, §4.2, Theorem 4.3 (1)]. -/
theorem IsRegular.prefixes (h : L.IsRegular) : (prefixes L).IsRegular :=
  Cslib.Language.IsRegular.rightQuotient ⊤ h

/-- **Suffix closure** [Yu1997, §4.2, Theorem 4.3 (2)]. -/
theorem IsRegular.suffixes (h : L.IsRegular) : (suffixes L).IsRegular :=
  Cslib.Language.IsRegular.leftQuotient ⊤ h

/-- **Infix closure** [Yu1997, §4.2, Theorem 4.3 (3)]. -/
theorem IsRegular.infixes (h : L.IsRegular) : (infixes L).IsRegular :=
  IsRegular.suffixes (IsRegular.prefixes h)

end Cslib.ForMathlib.Language

end
