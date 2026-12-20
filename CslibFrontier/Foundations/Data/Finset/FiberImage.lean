/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Double counting for image fibres

This module provides a finite double-counting identity relating sums of second-label image
cardinalities over first-label fibres to the pair-image cardinality.

## Main results

* `Cslib.ForMathlib.Finset.sum_card_image_filter_eq_card_image_prod`: summing second-label image
  cardinalities across first-label fibres equals the cardinality of the pair image.
-/

public section

namespace Cslib.ForMathlib.Finset

open _root_.Finset

/-- Sum the number of distinct second labels in each first-label fibre. This counts the distinct
ordered pairs of labels, even when several source elements carry the same pair. -/
theorem sum_card_image_filter_eq_card_image_prod {α β γ : Type*}
    [DecidableEq β] [DecidableEq γ] (S : Finset α) (f : α → β) (g : α → γ) :
    (∑ b ∈ S.image f, ((S.filter fun x => f x = b).image g).card) =
      (S.image fun x => (f x, g x)).card := by
  classical
  let P := S.image fun x => (f x, g x)
  have hproj : P.image Prod.fst = S.image f := by
    simp only [P, image_image, Function.comp_def]
  have hfibre (b : β) : ((S.filter fun x => f x = b).image g).card =
      (P.filter fun p => p.1 = b).card := by
    have himg : (P.filter fun p => p.1 = b).image Prod.snd =
        (S.filter fun x => f x = b).image g := by
      rw [filter_image, image_image]
      rfl
    rw [← himg]
    exact card_image_of_injOn fun _ hp _ hq h =>
      Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h
  calc
    _ = ∑ b ∈ P.image Prod.fst, (P.filter fun p => p.1 = b).card := by
      rw [hproj]
      exact sum_congr rfl fun b _ => hfibre b
    _ = P.card := (card_eq_sum_card_image Prod.fst P).symm

end Cslib.ForMathlib.Finset
