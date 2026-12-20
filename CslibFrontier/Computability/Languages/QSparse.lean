/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Slice
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Exact-length sparsity

A language is `q`-sparse when it has at most `q n` words of each length `n`. This is the
count in [Atserias and Müller, Section 1.1][AtseriasMuller2025]: a problem `Q` is `q`-sparse when
`|Q ∩ {0,1}^n| ≤ q n` for every `n`. It is not the census class `Cslib.Complexity.SPARSE`,
which bounds the number of words of length at most `n` by a polynomial.

## Main definitions

* `Cslib.ForMathlib.Language.sliceFinset`: the words of one length.
* `Cslib.ForMathlib.Language.IsQSparse`: the exact-length sparsity bound.

## Main results

* `Cslib.ForMathlib.Language.isQSparse_mono`, `Cslib.ForMathlib.Language.isQSparse_of_le`:
  monotonicity in the bound and the language.

## References

* [A. Atserias, M. Müller, *Simple general magnification of circuit lower
  bounds*][AtseriasMuller2025]
-/

public section

open Cslib Finset

namespace Cslib.ForMathlib.Language

variable {L M : Language Bool}

/-- The words of length `n` that belong to `L`. -/
noncomputable def sliceFinset (L : Language Bool) (n : ℕ) : Finset (BitString n) :=
  univ.filter fun x => L.slice n x = true

@[simp] theorem mem_sliceFinset {n : ℕ} {x : BitString n} :
    x ∈ sliceFinset L n ↔ L.slice n x = true := by
  simp [sliceFinset, _root_.Language.slice_eq_true_iff]

/-- `L` is `q`-sparse when it has at most `q n` words of each length `n`
[Atserias and Müller, Section 1.1][AtseriasMuller2025]. -/
def IsQSparse (q : ℕ → ℕ) (L : Language Bool) : Prop :=
  ∀ n, (sliceFinset L n).card ≤ q n

theorem isQSparse_iff {q : ℕ → ℕ} : IsQSparse q L ↔ ∀ n, (sliceFinset L n).card ≤ q n :=
  Iff.rfl

theorem IsQSparse.card_le {q : ℕ → ℕ} (h : IsQSparse q L) (n : ℕ) :
    (sliceFinset L n).card ≤ q n := h n

theorem isQSparse_mono {q r : ℕ → ℕ} (h : ∀ n, q n ≤ r n) (hL : IsQSparse q L) :
    IsQSparse r L :=
  fun n => (hL n).trans (h n)

theorem isQSparse_of_le {q : ℕ → ℕ} (hLM : L ≤ M) (hM : IsQSparse q M) : IsQSparse q L := by
  intro n
  refine (card_le_card fun x hx => ?_).trans (hM n)
  rw [mem_sliceFinset, _root_.Language.slice_eq_true_iff] at hx ⊢
  exact hLM hx

end Cslib.ForMathlib.Language
