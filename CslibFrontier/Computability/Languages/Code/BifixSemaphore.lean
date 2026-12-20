/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.BifixMaximal
public import CslibFrontier.Computability.Languages.Code.Semaphore

/-!
# Maximal bifix infix codes are semaphore codes

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 10.3(k), p. 584] state that a
maximal bifix code that is an infix code is a right semaphore code and an s-infix code, or a left
semaphore code and a p-infix code. The proof combines:

* Theorem 10.3(j): a maximal bifix code is a maximal prefix code or a maximal suffix code;
* an infix code is both p-infix and s-infix;
* a p-infix code that is a maximal prefix code equals the right semaphore code
  `X* K \ X* K X⁺` it generates, hence is a right semaphore code (the direction of
  Theorem 10.3(g), (i) needed here), and dually for s-infix codes and maximal suffix codes.

## Main results

* `Cslib.Language.IsMaximalBifixCode.isRightSemaphore_or_isLeftSemaphore`: Theorem 10.3(k) of
  [JurgensenKonstantinidis1997].
* `Cslib.Language.IsPInfix.isRightSemaphore_of_isMaximalPrefixCode`,
  `Cslib.Language.IsSInfix.isLeftSemaphore_of_isMaximalSuffixCode`: the proof steps above, i.e.
  the direction of Theorem 10.3(g), (i) used for part (k).

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

variable {α : Type*} {K : Set (List α)}

/-- A p-infix code that is a maximal prefix code is a right semaphore code. -/
theorem IsPInfix.isRightSemaphore_of_isMaximalPrefixCode (hpi : IsPInfix K)
    (hmp : IsMaximalPrefixCode K) : IsRightSemaphore K := by
  have hR := isRightSemaphore_rightSemaphoreOf hmp.2.1
  have heq : rightSemaphoreOf K = K := by
    refine Set.Subset.antisymm (fun w hw => ?_) (subset_rightSemaphoreOf hpi)
    by_contra hwK
    refine hmp.2.2 w hwK (fun h => hR.1 (h ▸ hw)) fun x hx y hy => ?_
    have hsub := Set.insert_subset hw (subset_rightSemaphoreOf hpi)
    exact hR.2.1 x (hsub hx) y (hsub hy)
  exact heq ▸ hR

/-- An s-infix code that is a maximal suffix code is a left semaphore code. -/
theorem IsSInfix.isLeftSemaphore_of_isMaximalSuffixCode (hsi : IsSInfix K)
    (hms : IsMaximalSuffixCode K) : IsLeftSemaphore K := by
  have hL := isLeftSemaphore_leftSemaphoreOf hms.2.1
  have heq : leftSemaphoreOf K = K := by
    refine Set.Subset.antisymm (fun w hw => ?_) (subset_leftSemaphoreOf hsi)
    by_contra hwK
    refine hms.2.2 w hwK (fun h => hL.1 (h ▸ hw)) fun x hx y hy => ?_
    have hsub := Set.insert_subset hw (subset_leftSemaphoreOf hsi)
    exact hL.2.1 x (hsub hx) y (hsub hy)
  exact heq ▸ hL

/-- **[JurgensenKonstantinidis1997, Theorem 10.3(k)]** A maximal bifix code that is an infix
code is a right semaphore code and an s-infix code, or a left semaphore code and a p-infix
code. The source fixes a finite alphabet with more than one letter; this statement holds over any
alphabet `α` (over an empty alphabet only the empty language qualifies). -/
theorem IsMaximalBifixCode.isRightSemaphore_or_isLeftSemaphore (h : IsMaximalBifixCode K)
    (hi : IsInfixFree K) :
    (IsRightSemaphore K ∧ IsSInfix K) ∨ (IsLeftSemaphore K ∧ IsPInfix K) := by
  obtain ⟨hpi, hsi⟩ := isInfixFree_iff_isPInfix_and_isSInfix.mp hi
  rcases h.isMaximalPrefixCode_or_isMaximalSuffixCode with hp | hs
  · exact Or.inl ⟨hpi.isRightSemaphore_of_isMaximalPrefixCode hp, hsi⟩
  · exact Or.inr ⟨hsi.isLeftSemaphore_of_isMaximalSuffixCode hs, hpi⟩

end Cslib.Language
