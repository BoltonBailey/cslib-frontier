/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Foundations.LinearAlgebra.SignPatterns
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Pairwise
import Mathlib.Order.Preorder.Finite

/-!
# Simultaneous certificates for Boolean functions with a low-rank sign representation

Suppose each row of a Boolean matrix depends on at most `C` bits of the column index.
Nonconstant rows with disjoint sets of relevant bits realize all sign patterns, so a
rank-`R` sign representation limits any such collection to `R` rows. Fixing the bits used by
a maximal collection removes at least one relevant bit from every nonconstant row.

## Main results

* `Cslib.BitString.exists_simultaneous_certificate` is an original bound of `C * C * R` bits
  that suffice at any one input to determine the values of every row simultaneously.
-/

public section

namespace Cslib.BitString

open Finset Function

variable {ι A K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The union of a maximal disjoint family of nonconstant rows meets the support of
every nonconstant row. Rank controls the number of rows in that family. -/
private theorem exists_hitting_set (f : A → (ι → Bool) → Bool) (B : A → (ι → Bool) → K)
    (S : A → Finset ι) (C R : ℕ) (hcard : ∀ a, (S a).card ≤ C)
    (hdep : ∀ a, DependsOn (f a) (S a : Set ι))
    (hpos : ∀ a x, 0 < B a x ↔ f a x = true)
    (hrank : ∀ s : Finset A, LinearIndependent K (fun a : ↥s => B a.val) → s.card ≤ R) :
    ∃ U : Finset ι, U.card ≤ C * R ∧ ∀ a, Disjoint (S a) U → ∀ y z, f a y = f a z := by
  classical
  let P : Set (Finset A) := {s | (s : Set A).PairwiseDisjoint S ∧
    ∀ a ∈ s, Surjective (f a)}
  have bound (s : Finset A) (hs : s ∈ P) : s.card ≤ R := by
    apply hrank
    apply linearIndependent_of_forall_exists_pos_iff
    intro t
    -- Paste one witness per row to realize exactly the positive set t.
    choose x hx using fun a : s => hs.2 a a.property (decide (a ∈ t))
    let y := fun i => decide (∃ a : s, i ∈ S a ∧ x a i = true)
    refine ⟨LinearMap.proj (φ := fun _ : ι → Bool => K) y, fun a => ?_⟩
    have hxy : f a y = f a (x a) := hdep a fun i hi => Bool.eq_iff_iff.mpr <| by
      simp only [y, decide_eq_true_eq]
      exact ⟨fun ⟨b, hb, h⟩ => Subtype.ext (hs.1.elim_finset b.property a.property i hb hi) ▸ h,
        fun h => ⟨a, hi, h⟩⟩
    exact (hpos a y).trans (by rw [hxy, hx, decide_eq_true_eq])
  have hfin : (card '' P).Finite :=
    (Set.finite_le_nat R).subset (Set.image_subset_iff.mpr bound)
  obtain ⟨s, hs, hmax⟩ := hfin.exists_maximalFor' card P ⟨∅, by simp [P]⟩
  refine ⟨s.biUnion S, ?_, fun a ha y z => ?_⟩
  · rw [mul_comm]
    exact (card_biUnion_le_card_mul s S C fun a _ => hcard a).trans
      (Nat.mul_le_mul_right C (bound s hs))
  by_contra hne
  have hdis := (disjoint_biUnion_right _ _ _).mp ha
  have has : a ∉ s := fun h => hne (hdep a fun i hi =>
    (disjoint_left.mp (hdis a h) hi hi).elim)
  have hsur : Surjective (f a) := fun b =>
    if h : f a y = b then ⟨y, h⟩ else ⟨z, by grind⟩
  have hins : insert a s ∈ P := by
    simp only [P, Set.mem_ofPred_eq, coe_insert, forall_mem_insert]
    exact ⟨hs.1.insert (fun b hb _ => hdis b hb), hsur, hs.2⟩
  have hlt := card_lt_card (ssubset_insert has)
  exact hlt.not_ge (hmax hins hlt.le)

/-- A family of `C`-juntas represented by the positive entries of a matrix of row rank at
most `R` admits, at each input, a common certificate of size at most `C * C * R`.
The certificate may depend on the input, and zero matrix entries count as false. -/
theorem exists_simultaneous_certificate (f : A → (ι → Bool) → Bool) (B : A → (ι → Bool) → K)
    (C R : ℕ) (hdep : ∀ a, ∃ S : Finset ι, S.card ≤ C ∧ DependsOn (f a) (S : Set ι))
    (hpos : ∀ a x, 0 < B a x ↔ f a x = true)
    (hrank : ∀ s : Finset A, LinearIndependent K (fun a : ↥s => B a.val) → s.card ≤ R)
    (x : ι → Bool) :
    ∃ S : Finset ι, S.card ≤ C * C * R ∧ ∀ y : ι → Bool,
      (∀ i ∈ S, y i = x i) → ∀ a, f a y = f a x := by
  classical
  induction C generalizing f B with
  | zero =>
    refine ⟨∅, by simp, fun y _ a => ?_⟩
    obtain ⟨S, hS, hd⟩ := hdep a
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hS), coe_empty] at hd
    exact hd.empty y x
  | succ C ih =>
    choose S hcard hS using hdep
    obtain ⟨U, hU, hhit⟩ := exists_hitting_set f B S _ _ hcard hS hpos hrank
    let pin := fun y => U.piecewise x y
    have hdep' (a : A) : ∃ T : Finset ι, T.card ≤ C ∧ DependsOn (f a ∘ pin) (T : Set ι) := by
      by_cases hd : Disjoint (S a) U
      · exact ⟨∅, by simp, fun _ _ _ => hhit a hd _ _⟩
      have hlt : S a \ U ⊂ S a := Finset.ssubset_iff_subset_ne.mpr
        ⟨sdiff_subset, mt Finset.sdiff_eq_self_iff_disjoint.mp hd⟩
      refine ⟨S a \ U, Nat.le_of_lt_succ ((card_lt_card hlt).trans_le (hcard a)), ?_⟩
      intro y z hyz
      apply hS a
      intro i hi
      by_cases hu : i ∈ U
      · simp [pin, hu]
      · simpa [pin, hu] using hyz i (mem_sdiff.mpr ⟨hi, hu⟩)
    obtain ⟨T, hT, ht⟩ := ih (fun a => f a ∘ pin) (fun a => B a ∘ pin) hdep'
      (fun a y => hpos a (pin y)) (fun s h =>
        hrank s (LinearIndependent.of_comp (LinearMap.funLeft K K pin) h))
    refine ⟨U ∪ T, ?_, fun y hy a => ?_⟩
    · refine (card_union_le U T).trans ((Nat.add_le_add hU hT).trans ?_)
      rw [Nat.mul_succ (C + 1) C, Nat.add_mul ((C + 1) * C), Nat.add_comm ((C + 1) * R)]
      gcongr
      exact Nat.le_succ _
    have hfix : pin y = y :=
      (U.piecewise_congr (fun i hi => (hy i (mem_union_left _ hi)).symm)
        (fun _ _ => rfl)).trans (U.piecewise_same y)
    simpa only [comp_apply, hfix, show pin x = x from U.piecewise_same x] using
      ht y (fun i hi => hy i (mem_union_right _ hi)) a

end Cslib.BitString
