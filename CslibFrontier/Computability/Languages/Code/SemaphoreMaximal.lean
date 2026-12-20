/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.KraftMaximal
public import CslibFrontier.Computability.Languages.Code.Semaphore

/-!
# Maximal p-infix codes are the nonempty right semaphore codes

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 10.3, pp. 583–584] collect
results relating maximality in different classes of codes. This module proves three of them,
parts (g), (h) and (i), for p-infix codes and right semaphore codes (`Cslib.Language.IsPInfix`,
`Cslib.Language.IsRightSemaphore`). The statements for s-infix codes and left semaphore codes are
dual and are not formalized here.

The source works over alphabets with at least two letters and with languages of nonempty words.
The Lean statements allow any alphabet; only (i) needs `[Nonempty α]`. For (h) we prove the
maximal-prefix-code conclusion. The source also states there that such a code is maximal among
right semaphore codes, which is not stated separately here.

## Main definitions

* `Cslib.Language.IsMaximalPInfix`: a p-infix code of nonempty words to which no nonempty word
  can be added without losing the p-infix property.

## Main results

* `Cslib.Language.IsRightSemaphore.isMaximalPrefixCode`: Theorem 10.3(h), every nonempty right
  semaphore code is a maximal prefix code.
* `Cslib.Language.isMaximalPInfix_iff`: Theorem 10.3(i), over a nonempty alphabet the maximal
  p-infix codes are exactly the nonempty right semaphore codes.
* `Cslib.Language.isMaximalPInfix_iff_isPInfix_and_isMaximalPrefixCode`: Theorem 10.3(g), a
  language is a maximal p-infix code iff it is a p-infix code and a maximal prefix code.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

variable {α : Type*} {K : Set (List α)}

/-- A *maximal p-infix code*: a p-infix code of nonempty words to which no nonempty word can be
added without losing the p-infix property. -/
def IsMaximalPInfix (K : Set (List α)) : Prop :=
  IsPInfix K ∧ [] ∉ K ∧ ∀ w ∉ K, w ≠ [] → ¬ IsPInfix (insert w K)

/-- Jürgensen–Konstantinidis, Theorem 10.3(h): every nonempty right semaphore code is a maximal
prefix code. -/
theorem IsRightSemaphore.isMaximalPrefixCode (hK : IsRightSemaphore K) (hne : K.Nonempty) :
    IsMaximalPrefixCode K := by
  refine ⟨hK.2.1, hK.1, fun w hw _ hpf => ?_⟩
  obtain ⟨k, hk⟩ := hne
  obtain ⟨k', hk', x, hx⟩ := hK.2.2 w k hk
  have hw' : w <+: k' ++ x := ⟨k, hx⟩
  rcases List.prefix_or_prefix_of_prefix hw' (List.prefix_append k' x) with h | h
  · exact hw (hpf w (Set.mem_insert _ _) k' (Set.mem_insert_of_mem _ hk') h ▸ hk')
  · exact hw (hpf k' (Set.mem_insert_of_mem _ hk') w (Set.mem_insert _ _) h ▸ hk')

/-- Jürgensen–Konstantinidis, Theorem 10.3(i): over a nonempty alphabet, the maximal p-infix
codes are exactly the nonempty right semaphore codes. -/
theorem isMaximalPInfix_iff [Nonempty α] :
    IsMaximalPInfix K ↔ IsRightSemaphore K ∧ K.Nonempty := by
  constructor
  · rintro ⟨hpi, hε, hmax⟩
    have hR := isRightSemaphore_rightSemaphoreOf hε
    have heq : rightSemaphoreOf K = K := by
      refine Set.Subset.antisymm (fun w hw => ?_) (subset_rightSemaphoreOf hpi)
      by_contra hwK
      refine hmax w hwK (fun h => hR.1 (h ▸ hw)) (hR.isPInfix.anti ?_)
      exact Set.insert_subset hw (subset_rightSemaphoreOf hpi)
    refine ⟨heq ▸ hR, ?_⟩
    rw [← Set.ne_empty_iff_nonempty]
    rintro rfl
    obtain ⟨a⟩ := ‹Nonempty α›
    refine hmax [a] (Set.notMem_empty _) (List.cons_ne_nil _ _) ?_
    rintro v hv u₁ u₂ h
    simp only [insert_empty_eq, Set.mem_singleton_iff] at hv h
    have := congrArg List.length h
    simp only [hv, List.length_append, List.length_singleton] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  · rintro ⟨hK, hne⟩
    exact ⟨hK.isPInfix, hK.1, fun w hw hw0 hpi =>
      (hK.isMaximalPrefixCode hne).2.2 w hw hw0 hpi.isPrefixFree⟩

/-- Jürgensen–Konstantinidis, Theorem 10.3(g): a language is a maximal p-infix code iff it is a
p-infix code and a maximal prefix code. -/
theorem isMaximalPInfix_iff_isPInfix_and_isMaximalPrefixCode :
    IsMaximalPInfix K ↔ IsPInfix K ∧ IsMaximalPrefixCode K := by
  constructor
  · intro h
    refine ⟨h.1, h.1.isPrefixFree, h.2.1, fun w hw hw0 hpf => ?_⟩
    have : Nonempty α := ⟨w.head hw0⟩
    obtain ⟨hR, hne⟩ := isMaximalPInfix_iff.mp h
    exact (hR.isMaximalPrefixCode hne).2.2 w hw hw0 hpf
  · rintro ⟨hpi, hmp⟩
    exact ⟨hpi, hmp.2.1, fun w hw hw0 h => hmp.2.2 w hw hw0 h.isPrefixFree⟩

end Cslib.Language
