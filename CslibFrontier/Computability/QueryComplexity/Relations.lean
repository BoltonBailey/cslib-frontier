/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.QueryComplexity.OneSided
import CslibFrontier.Computability.DecisionTree.Certificate
import CslibFrontier.Computability.DecisionTree.Restrict
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Relations between block sensitivity, certificate and decision tree complexity

Block sensitivity bounds certificate and decision tree complexity polynomially, so that the three
are polynomially related [BuhrmanDeWolf2002]. For a value `b`, the one-sided measures `s_b(f)`,
`bs_b(f)` and `C_b(f)` are the largest sensitivity, block sensitivity and certificate complexity
of `f` at an input of value `b`.

* `C(f) ≤ s(f) bs(f)`, due to Nisan [Nisan1991]
  (`QueryComplexity.certificateComplexity_le_sensitivity_mul_blockSensitivity`). Take a largest
  family of pairwise disjoint minimal sensitive blocks at `x`. Every coordinate of a block `B` of
  it is sensitive at `x` with `B` flipped, an input of value `¬f(x)`, so `|B| ≤ s_{¬f(x)}(f)`
  (`QueryComplexity.IsMinimalSensitiveBlock.card_le_sensitivityFor`). The union of the family is a
  certificate for `x`: an input agreeing with `x` on it but with a different value differs from
  `x` on a sensitive block disjoint from the family, which contains a minimal one and would
  enlarge the family. This gives the one-sided form `C_b(f) ≤ s_{¬b}(f) bs_b(f)`
  (`QueryComplexity.certificateComplexityFor_le_sensitivityFor_mul_blockSensitivityFor`).
* `D(f) ≤ bs₀(f) C₁(f) ≤ C(f) bs(f)`
  (`DecisionTree.complexity_le_blockSensitivityFor_mul_certificateComplexityFor`). This is a
  one-sided form of the bound `D(f) ≤ C₁(f) bs(f)` of Beals, Buhrman, Cleve, Mosca and de Wolf
  [BealsBuhrmanCleveMoscaDeWolf2001] ([BuhrmanDeWolf2002], Theorem 11). Query a smallest
  certificate of an input of value `1`. Every input of value `0` of the function restricted by the
  answers has one more sensitive block in the original function, the coordinates of the
  certificate on which it differs from the input of value `1`, so its block sensitivity has
  dropped.

With `D(¬f) = D(f)` this turns `D(f) ≤ bs₀(f) C₁(f)` into its dual `D(f) ≤ bs₁(f) C₀(f)`
(`DecisionTree.complexity_le_blockSensitivityFor_not_mul_certificateComplexityFor`), hence
`D(f) ≤ min(C₀(f), C₁(f)) bs(f)`, and with the one-sided Nisan bound it gives
`D(f) ≤ bs_{¬b}(f) s_{¬b}(f) bs_b(f)`, in particular `D(f) ≤ bs₀(f) bs₁(f) s(f)`.
With `C(f) ≤ s(f) bs(f) ≤ bs(f)²` it gives `D(f) ≤ s(f) bs(f)² ≤ bs(f)³`
(`DecisionTree.complexity_le_sensitivity_mul_blockSensitivity_sq`,
`DecisionTree.complexity_le_blockSensitivity_pow_three`; [BuhrmanDeWolf2002], Corollary 1).

## Main results

* `Cslib.QueryComplexity.certificateComplexityAt_le_sensitivityFor_mul_blockSensitivityAt`:
  `C(f, x) ≤ s_{¬f(x)}(f) bs(f, x)`.
* `Cslib.QueryComplexity.certificateComplexityFor_le_sensitivityFor_mul_blockSensitivityFor`:
  `C_b(f) ≤ s_{¬b}(f) bs_b(f)`.
* `Cslib.QueryComplexity.certificateComplexityAt_le_sensitivity_mul_blockSensitivityAt`:
  `C(f, x) ≤ s(f) bs(f, x)`.
* `Cslib.QueryComplexity.certificateComplexity_le_sensitivity_mul_blockSensitivity`:
  `C(f) ≤ s(f) bs(f)`.
* `Cslib.QueryComplexity.certificateComplexity_le_blockSensitivity_sq`: `C(f) ≤ bs(f)²`.
* `Cslib.DecisionTree.complexity_le_blockSensitivityFor_mul_certificateComplexityFor`:
  `D(f) ≤ bs₀(f) C₁(f)`.
* `Cslib.DecisionTree.complexity_le_blockSensitivityFor_not_mul_certificateComplexityFor`:
  `D(f) ≤ bs_{¬b}(f) C_b(f)`.
* `Cslib.DecisionTree.complexity_le_min_certificateComplexityFor_mul_blockSensitivity`:
  `D(f) ≤ min(C₀(f), C₁(f)) bs(f)`.
* `Cslib.DecisionTree.complexity_le_blockSensitivityFor_mul_sensitivityFor_mul_blockSensitivityFor`:
  `D(f) ≤ bs_{¬b}(f) s_{¬b}(f) bs_b(f)`.
* `Cslib.DecisionTree.complexity_le_blockSensitivityFor_mul_blockSensitivityFor_mul_sensitivity`:
  `D(f) ≤ bs₀(f) bs₁(f) s(f)`.
* `Cslib.DecisionTree.complexity_le_certificateComplexity_mul_blockSensitivity`:
  `D(f) ≤ C(f) bs(f)`.
* `Cslib.DecisionTree.complexity_le_sensitivity_mul_blockSensitivity_sq`: `D(f) ≤ s(f) bs(f)²`.
* `Cslib.DecisionTree.complexity_le_blockSensitivity_pow_three`: `D(f) ≤ bs(f)³`.

## References

* [N. Nisan, *CREW PRAMs and decision trees*][Nisan1991]
* [R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf, *Quantum lower bounds by
  polynomials*][BealsBuhrmanCleveMoscaDeWolf2001]
* [H. Buhrman, R. de Wolf, *Complexity measures and decision tree complexity:
  a survey*][BuhrmanDeWolf2002]
-/

public section

namespace Cslib

open Finset BitString

variable {n : ℕ}

/-- Flipping the coordinates on which `y` differs from `x` turns `x` into `y`. -/
theorem BitString.flipBlock_filter_ne (x y : BitString n) : flipBlock
    {i | y i ≠ x i} x = y := by
  funext i
  cases hx : x i <;> cases hy : y i <;> simp [flipBlock, hx, hy]

namespace QueryComplexity

variable {f : BooleanFunction n} {x : BitString n}

/-! ### `C(f) ≤ s(f) bs(f)` -/

/-- A sensitive block contains a minimal sensitive block. -/
theorem IsSensitiveBlock.exists_isMinimalSensitiveBlock_subset {B : Block n}
    (hB : IsSensitiveBlock f x B) : ∃ C ⊆ B, IsMinimalSensitiveBlock f x C := by
  obtain ⟨C, hC, hmin⟩ := exists_min_image (B.powerset.filter (IsSensitiveBlock f x)) card
    ⟨B, by simp [hB]⟩
  simp only [mem_filter, mem_powerset] at hC hmin
  exact ⟨C, hC.1, hC.2, fun D hDC hD =>
    (card_lt_card hDC).not_ge (hmin D ⟨hDC.subset.trans hC.1, hD⟩)⟩

/-- A sensitive block is nonempty. -/
theorem IsSensitiveBlock.nonempty {B : Block n} (hB : IsSensitiveBlock f x B) : B.Nonempty :=
  ne_empty_iff_nonempty.1 fun h => hB (by rw [h, flipBlock_empty])

/-- A minimal sensitive block at `x` has at most `s_{¬f(x)}(f)` coordinates: they are all
sensitive at `x` with the block flipped, where `f` has the other value. -/
theorem IsMinimalSensitiveBlock.card_le_sensitivityFor {B : Block n}
    (hB : IsMinimalSensitiveBlock f x B) : #B ≤ sensitivityFor f (!f x) :=
  (card_le_sensitivityAt fun _ => hB.isSensitiveCoord_flipBlock).trans
    (sensitivityAt_le_sensitivityFor (by cases h : f x <;> simpa [IsSensitiveBlock, h] using hB.1))

/-- Adding a sensitive block disjoint from every member keeps a family sensitive. -/
theorem IsSensitiveFamily.insert {F : Finset (Block n)} {B : Block n}
    (hF : IsSensitiveFamily f x F) (hB : IsSensitiveBlock f x B)
    (hdisj : ∀ C ∈ F, Disjoint B C) : IsSensitiveFamily f x (insert B F) :=
  ⟨fun C hC => (mem_insert.1 hC).elim (· ▸ hB) (hF.1 C),
    coe_insert B F ▸ hF.2.insert fun C hC _ => hdisj C hC⟩

/-- **One-sided Nisan bound at an input**: `C(f, x) ≤ s_{¬f(x)}(f) bs(f, x)`. -/
theorem certificateComplexityAt_le_sensitivityFor_mul_blockSensitivityAt (f : BooleanFunction n)
    (x : BitString n) :
    certificateComplexityAt f x ≤ sensitivityFor f (!f x) * blockSensitivityAt f x := by
  -- a largest family of pairwise disjoint minimal sensitive blocks
  obtain ⟨F, hF, hmax⟩ := exists_max_image
    ((sensitiveFamilies f x).filter fun F => ∀ B ∈ F, IsMinimalSensitiveBlock f x B) card
    ⟨∅, by simp [IsSensitiveFamily]⟩
  simp only [mem_filter, mem_sensitiveFamilies] at hF hmax
  have hcert : IsCertificate f x (F.biUnion id) := fun y hy => by_contra fun hne => by
    obtain ⟨C, hCsub, hC⟩ := IsSensitiveBlock.exists_isMinimalSensitiveBlock_subset
      (B := ({i | y i ≠ x i} : Finset (Fin n))) (by rwa [IsSensitiveBlock, flipBlock_filter_ne])
    have hdisj (B) (hBF : B ∈ F) : Disjoint C B := disjoint_left.2 fun i hiC hiB =>
      (mem_filter.1 (hCsub hiC)).2 (hy i (mem_biUnion.2 ⟨B, hBF, hiB⟩))
    have hCF : C ∉ F := fun h => hC.1.nonempty.ne_empty (disjoint_self.1 (hdisj C h))
    have := card_insert_of_notMem hCF ▸ hmax _ ⟨hF.1.insert hC.1 hdisj,
      fun B hB => (mem_insert.1 hB).elim (· ▸ hC) (hF.2 B)⟩
    omega
  exact (certificateComplexityAt_le hcert).trans <| card_biUnion_le.trans <|
    (sum_le_card_nsmul _ _ _ fun B hB => (hF.2 B hB).card_le_sensitivityFor).trans
      (show #F * sensitivityFor f (!f x) ≤ _ from
        mul_comm #F _ ▸ Nat.mul_le_mul_left _ (card_le_blockSensitivityAt hF.1))

/-- **Nisan's bound at an input**: `C(f, x) ≤ s(f) bs(f, x)`. -/
theorem certificateComplexityAt_le_sensitivity_mul_blockSensitivityAt (f : BooleanFunction n)
    (x : BitString n) : certificateComplexityAt f x ≤ sensitivity f * blockSensitivityAt f x := by
  grw [certificateComplexityAt_le_sensitivityFor_mul_blockSensitivityAt,
    sensitivityFor_le_sensitivity]

/-- **Nisan's bound**: `C(f) ≤ s(f) bs(f)`. -/
theorem certificateComplexity_le_sensitivity_mul_blockSensitivity (f : BooleanFunction n) :
    certificateComplexity f ≤ sensitivity f * blockSensitivity f :=
  Finset.sup_le fun x _ => by
    grw [certificateComplexityAt_le_sensitivity_mul_blockSensitivityAt,
      blockSensitivityAt_le_blockSensitivity]

/-- `C(f) ≤ bs(f)²`. -/
theorem certificateComplexity_le_blockSensitivity_sq (f : BooleanFunction n) :
    certificateComplexity f ≤ blockSensitivity f ^ 2 := by
  grw [certificateComplexity_le_sensitivity_mul_blockSensitivity,
    sensitivity_le_blockSensitivity, ← sq]

/-- **One-sided Nisan bound**: `C_b(f) ≤ s_{¬b}(f) bs_b(f)`. -/
theorem certificateComplexityFor_le_sensitivityFor_mul_blockSensitivityFor
    (f : BooleanFunction n) (b : Bool) :
    certificateComplexityFor f b ≤ sensitivityFor f (!b) * blockSensitivityFor f b :=
  Finset.sup_le fun x hx => (mem_filter.1 hx).2 ▸ by
    grw [certificateComplexityAt_le_sensitivityFor_mul_blockSensitivityAt,
      blockSensitivityAt_le_blockSensitivityFor rfl]

/-! ### Restricting by answers on a sensitive block -/

/-- Flipping a block in the free coordinates commutes with filling in `S`. -/
private theorem piecewise_flipBlock (S B : Finset (Fin n)) (a z : BitString n) :
    S.piecewise a (flipBlock B z) = flipBlock (B \ S) (S.piecewise a z) := by
  funext i
  by_cases hiS : i ∈ S <;> by_cases hiB : i ∈ B <;> simp [hiS, hiB]

/-- Restricting the coordinates in `S` lowers block sensitivity at an input whenever the filled
input has a sensitive block contained in `S`. This block can be added to every sensitive family
of the restricted function after removing the fixed coordinates from its blocks. -/
theorem blockSensitivityAt_comp_piecewise_add_one_le {S B₀ : Finset (Fin n)}
    (a z : BitString n) (hB₀S : B₀ ⊆ S) (hB₀ : IsSensitiveBlock f (S.piecewise a z) B₀) :
    blockSensitivityAt (fun y => f (S.piecewise a y)) z + 1 ≤
      blockSensitivityAt f (S.piecewise a z) := by
  obtain ⟨F, hF, hFcard⟩ := exists_mem_eq_sup (sensitiveFamilies (fun y => f (S.piecewise a y)) z)
    ⟨∅, by simp [IsSensitiveFamily]⟩ card
  rw [mem_sensitiveFamilies] at hF
  have hsens (B : Block n) (hB : B ∈ F) : IsSensitiveBlock f (S.piecewise a z) (B \ S) := by
    simpa only [IsSensitiveBlock, piecewise_flipBlock] using hF.1 B hB
  have hdisj : ∀ B ∈ F.image (· \ S), Disjoint B₀ B :=
    forall_mem_image.2 fun _ _ => disjoint_sdiff_self_right.mono_left hB₀S
  have hB₀F : B₀ ∉ F.image (· \ S) := fun h =>
    hB₀.nonempty.ne_empty (disjoint_self.1 (hdisj B₀ h))
  have hinj : Set.InjOn (· \ S) F := fun B₁ hB₁ B₂ hB₂ h => by_contra fun hne =>
    (hsens B₁ hB₁).nonempty.ne_empty
      (disjoint_self.1 ((hF.2 hB₁ hB₂ hne).mono sdiff_subset ((le_of_eq h).trans sdiff_subset)))
  have h := card_le_blockSensitivityAt (IsSensitiveFamily.insert
    ⟨forall_mem_image.2 hsens,
      coe_image (s := F) (f := (· \ S)) ▸ hF.2.image_of_le fun _ => sdiff_subset⟩ hB₀ hdisj)
  rwa [card_insert_of_notMem hB₀F, card_image_of_injOn hinj, ← hFcard] at h

/-- Restricting by the answers to a certificate of an input of value `1` lowers `bs₀(f)`. -/
private theorem blockSensitivityFor_comp_piecewise_false_le {w : BitString n} {S : Finset (Fin n)}
    (hS : IsCertificate f w S) (hw : f w = true) (a : BitString n) {m : ℕ}
    (hm : blockSensitivityFor f false ≤ m + 1) :
    blockSensitivityFor (fun y => f (S.piecewise a y)) false ≤ m :=
  Finset.sup_le fun z hz => Nat.le_of_add_le_add_right <|
    (blockSensitivityAt_comp_piecewise_add_one_le (B₀ := {i ∈ S | S.piecewise a z i ≠ w i})
      a z (filter_subset _ S) (by
        rw [IsSensitiveBlock, hS _ fun i hi => ?_, hw, show f (S.piecewise a z) = false from
          (mem_filter.1 hz).2]
        · decide
        cases ha : a i <;> cases hw' : w i <;> simp [flipBlock, hi, ha, hw'])).trans
      ((blockSensitivityAt_le_blockSensitivityFor (mem_filter.1 hz).2).trans hm)

end QueryComplexity

namespace DecisionTree

open QueryComplexity

/-- **Decision tree complexity from block sensitivity and certificates**: `D(f) ≤ bs₀(f) C₁(f)`, a
one-sided form of the bound `D(f) ≤ C₁(f) bs(f)` of Beals, Buhrman, Cleve, Mosca and de Wolf
[BealsBuhrmanCleveMoscaDeWolf2001]. -/
theorem complexity_le_blockSensitivityFor_mul_certificateComplexityFor (f : BooleanFunction n) :
    complexity f ≤ blockSensitivityFor f false * certificateComplexityFor f true := by
  suffices ∀ m (f : BooleanFunction n), blockSensitivityFor f false ≤ m →
      complexity f ≤ m * certificateComplexityFor f true from this _ f le_rfl
  intro m
  induction m with
  | zero =>
    intro f hf
    refine (complexity_eq_zero_iff.2 fun x y => by_contra fun hxy => ?_).trans_le (Nat.zero_le _)
    wlog hx : f x = false generalizing x y
    · exact this y x (Ne.symm hxy) (by grind)
    have := (card_singleton _ ▸ card_le_blockSensitivityAt
      (F := {({i | y i ≠ x i} : Finset (Fin n))})
      ⟨by simp [IsSensitiveBlock, flipBlock_filter_ne, Ne.symm hxy], by simp⟩).trans
      ((blockSensitivityAt_le_blockSensitivityFor hx).trans hf)
    omega
  | succ m ih =>
    intro f hf
    by_cases h1 : ∃ x, f x = true
    · obtain ⟨w, hw⟩ := h1
      obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq f w
      -- query the certificate of `w`, then continue with a tree for the restricted function
      refine (complexity_le_card_add S (d := m * certificateComplexityFor f true) fun a =>
        (ih _ (blockSensitivityFor_comp_piecewise_false_le hS hw a hf)).trans
          (Nat.mul_le_mul_left m (certificateComplexityFor_restrict_le S a true))).trans ?_
      grw [hScard, certificateComplexityAt_le_certificateComplexityFor hw, Nat.succ_mul, add_comm]
    · exact (complexity_eq_zero_iff.2 fun x y => by grind).trans_le (Nat.zero_le _)

/-- **Decision tree complexity from one-sided measures**: `D(f) ≤ bs_{¬b}(f) C_b(f)` for either
value `b`. For `b = 1` this is `D(f) ≤ bs₀(f) C₁(f)`, a one-sided form of the bound of Beals,
Buhrman, Cleve, Mosca and de Wolf [BealsBuhrmanCleveMoscaDeWolf2001]; negating the function gives
the dual `D(f) ≤ bs₁(f) C₀(f)`. -/
theorem complexity_le_blockSensitivityFor_not_mul_certificateComplexityFor
    (f : BooleanFunction n) (b : Bool) :
    complexity f ≤ blockSensitivityFor f (!b) * certificateComplexityFor f b := by
  cases b
  · simpa only [complexity_not, blockSensitivityFor_not, certificateComplexityFor_not,
      Bool.not_true] using
      complexity_le_blockSensitivityFor_mul_certificateComplexityFor (fun y => !f y)
  · exact complexity_le_blockSensitivityFor_mul_certificateComplexityFor f

/-- `D(f) ≤ C_b(f) bs(f)` for either value `b` [BealsBuhrmanCleveMoscaDeWolf2001]. -/
theorem complexity_le_certificateComplexityFor_mul_blockSensitivity (f : BooleanFunction n)
    (b : Bool) : complexity f ≤ certificateComplexityFor f b * blockSensitivity f := by
  grw [complexity_le_blockSensitivityFor_not_mul_certificateComplexityFor f b,
    blockSensitivityFor_le_blockSensitivity, mul_comm]

/-- `D(f) ≤ min(C₀(f), C₁(f)) bs(f)`. -/
theorem complexity_le_min_certificateComplexityFor_mul_blockSensitivity (f : BooleanFunction n) :
    complexity f ≤
      min (certificateComplexityFor f false) (certificateComplexityFor f true) *
        blockSensitivity f := by
  rcases min_choice (certificateComplexityFor f false) (certificateComplexityFor f true) with h | h
    <;> simpa [h] using complexity_le_certificateComplexityFor_mul_blockSensitivity f _

/-- `D(f) ≤ bs_{¬b}(f) s_{¬b}(f) bs_b(f)`, from `D(f) ≤ bs_{¬b}(f) C_b(f)` and the one-sided Nisan
bound. -/
theorem complexity_le_blockSensitivityFor_mul_sensitivityFor_mul_blockSensitivityFor
    (f : BooleanFunction n) (b : Bool) :
    complexity f ≤
      blockSensitivityFor f (!b) * sensitivityFor f (!b) * blockSensitivityFor f b := by
  grw [complexity_le_blockSensitivityFor_not_mul_certificateComplexityFor f b,
    certificateComplexityFor_le_sensitivityFor_mul_blockSensitivityFor, ← Nat.mul_assoc]

/-- `D(f) ≤ bs₀(f) bs₁(f) s(f)`. -/
theorem complexity_le_blockSensitivityFor_mul_blockSensitivityFor_mul_sensitivity
    (f : BooleanFunction n) :
    complexity f ≤ blockSensitivityFor f false * blockSensitivityFor f true * sensitivity f := by
  grw [complexity_le_blockSensitivityFor_mul_sensitivityFor_mul_blockSensitivityFor f true,
    sensitivityFor_le_sensitivity, Nat.mul_right_comm, Bool.not_true]

/-- `D(f) ≤ C(f) bs(f)` [BealsBuhrmanCleveMoscaDeWolf2001]. -/
theorem complexity_le_certificateComplexity_mul_blockSensitivity (f : BooleanFunction n) :
    complexity f ≤ certificateComplexity f * blockSensitivity f := by
  grw [complexity_le_certificateComplexityFor_mul_blockSensitivity f true,
    certificateComplexityFor_le_certificateComplexity]

/-- `D(f) ≤ s(f) bs(f)²`, from `D(f) ≤ C(f) bs(f)` and Nisan's `C(f) ≤ s(f) bs(f)`. -/
theorem complexity_le_sensitivity_mul_blockSensitivity_sq (f : BooleanFunction n) :
    complexity f ≤ sensitivity f * blockSensitivity f ^ 2 := by
  grw [complexity_le_certificateComplexity_mul_blockSensitivity,
    certificateComplexity_le_sensitivity_mul_blockSensitivity, Nat.mul_assoc, ← sq]

/-- **Decision tree complexity is at most the cube of block sensitivity**: `D(f) ≤ bs(f)³`
[BealsBuhrmanCleveMoscaDeWolf2001]. -/
theorem complexity_le_blockSensitivity_pow_three (f : BooleanFunction n) :
    complexity f ≤ blockSensitivity f ^ 3 := by
  grw [complexity_le_certificateComplexity_mul_blockSensitivity,
    certificateComplexity_le_blockSensitivity_sq, ← pow_succ]

end DecisionTree

end Cslib
