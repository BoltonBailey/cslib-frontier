/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Mod6.ModSixOR

import CslibFrontier.Computability.Circuit.Boolean.Mod6.Internal
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Small
import CslibFrontier.Foundations.Data.MvPolynomial.ConsecutiveLayers
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.ZMod.PolyLift
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.FieldTheory.Finite.Basic

/-!
# Limits of the restriction method for weak OR modulo six

Original constructions showing which steps of the restriction method in
`CslibFrontier.Computability.Circuit.Boolean.Mod6.ModSixOR` cannot be sharpened in general:
the degree budget for testing ternary restrictions, the cost of successive pivots, the dimension
of forced binary zero subspaces, and the lifting of contracted pairs for quadratics.

## Main results

* `exists_ternary_restrictions_of_full_cost` shows why the degree budget for testing
  arbitrary ternary restrictions is sharp in the absence of a binary hypothesis.
* `exists_weakOR_mod6_of_full_restriction_cost` attains the same budget with weak OR
  and independent rows for arbitrarily many successive minimum-size pivots.
* `exists_weakOR_mod6_of_small_pivot_cost` forces the full cost at each stage for
  arbitrary disjoint small pivots on a modified family, even with spare blocks.
* `exists_weakOR_mod6_of_mixed_pivots` lowers the test degree on that family
  from D to exactly D/4 + 2d by grouping prefix bits with selected tail bits.
* `exists_binary_of_no_zero_subspace` limits the dimension one can force
  using only the binary degree.
* `exists_quartic_indicator_of_weakOR_mod6_deg_two` constrains the linear shift
  induced by any ternary zero of a quadratic.
* `exists_weakOR_mod6_deg_two_lift_iff` characterizes exactly when a contracted
  pair lifts to two separate inputs by testing two affine shifts of the tail.

## Implementation notes

The restriction-method helpers shared with `ModSixOR` (`pt`, `Binary`, `Ternary`,
`indicator_bound`, `pivot` and the evaluation lemmas for Boolean points) come from
`CslibFrontier.Computability.Circuit.Boolean.Mod6.Internal`, which this module imports privately.
-/

public section

namespace Cslib.Circuits.Boolean.Mod6

open Finset MvPolynomial Cslib.BitString Internal
open Cslib.ForMathlib.ZMod (liftMvPoly totalDegree_liftMvPoly_le map_liftMvPoly)
open Cslib.ForMathlib.MvPolynomial (eval_esymm_indicator eval_prod_X_indicator totalDegree_esymm_le)

variable {ι : Type*} [DecidableEq ι]

variable {R : Type*} [CommRing R]

/-! ### The cost of arbitrary ternary restrictions -/

private abbrev TailBits (d r : ℕ) := Σ A : Finset (Fin r), Bool × Fin (d - A.card)

private lemma tail_card {d r : ℕ} (hr : r ≤ d) :
    Fintype.card (TailBits d r) = (2 * d - r) * 2 ^ r := by
  let f (A : Finset (Fin r)) := d - A.card
  let e : Equiv.Perm (Finset (Fin r)) := ⟨compl, compl, compl_compl, compl_compl⟩
  have hc : ∑ A, f Aᶜ = ∑ A, f A := Fintype.sum_equiv e _ _ fun _ => rfl
  have he (A : Finset (Fin r)) : f A + f Aᶜ = 2 * d - r := by
    have ha := card_le_univ A
    unfold f
    rw [card_compl, Fintype.card_fin]
    rw [Fintype.card_fin] at ha
    omega
  simp only [TailBits, Fintype.card_sigma, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  change ∑ A, 2 * f A = _
  rw [← mul_sum, two_mul]
  conv_lhs => rhs; rw [← hc]
  rw [← sum_add_distrib]
  simp [he, Fintype.card_finset, mul_comm]

private abbrev Board (d r : ℕ) := Fin r ⊕ TailBits d r

private noncomputable def occupied {d r : ℕ} (A : Finset (Fin r)) (b : Bool) :
    Ternary (Board d r) :=
  1 - ∏ i : Fin (d - A.card), (1 - X (.inr ⟨A, b, i⟩))

private noncomputable def shiftFamily (d r : ℕ) : Ternary (Board d r) :=
  ∑ A : Finset (Fin r), (∏ i ∈ A, X (.inl i)) * (occupied A false + occupied A true)

private lemma family_degree {d r : ℕ} (hr : r ≤ d) : (shiftFamily d r).totalDegree ≤ d := by
  refine totalDegree_finsetSum_le fun A _ => ?_
  have ha := card_le_univ A
  rw [Fintype.card_fin] at ha
  unfold occupied
  total_degree

private abbrev boardPoint {d r : ℕ} (U : Finset (Fin r)) (V : Finset (TailBits d r)) :
    Board d r → ZMod 3 := Sum.elim (pt U) (pt V)

private lemma occupied_eval {d r : ℕ} (U A : Finset (Fin r)) (V : Finset (TailBits d r))
    (b : Bool) :
    eval (boardPoint U V) (occupied A b) =
      if ∀ i, (⟨A, b, i⟩ : TailBits d r) ∉ V then 0 else 1 := by
  classical
  rw [occupied, eval_sub, map_one, map_prod]
  split
  next h =>
    rw [prod_eq_one (fun i _ => by simp [boardPoint, pt, bitVal, h i]), sub_self]
  next h =>
    push Not at h
    obtain ⟨i, hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (by simp [boardPoint, pt, bitVal, hi]), sub_zero]

private lemma family_eval {d r : ℕ} (U : Finset (Fin r)) (V : Finset (TailBits d r)) :
    eval (boardPoint U V) (shiftFamily d r) =
      ∑ A ∈ U.powerset, (eval (boardPoint ∅ V) (occupied A false) +
        eval (boardPoint ∅ V) (occupied A true)) := by
  have he : U.powerset = univ.filter (· ⊆ U) := by ext; simp
  rw [shiftFamily, map_sum, he, sum_filter]
  refine sum_congr rfl fun A _ => ?_
  rw [map_mul, map_prod, map_add, occupied_eval, occupied_eval, occupied_eval, occupied_eval]
  by_cases h : A ⊆ U
  · rw [ite_eq_left h, prod_eq_one (fun i hi => by simp [boardPoint, pt, bitVal, h hi]), one_mul]
  · obtain ⟨i, hi, hn⟩ := not_subset.mp h
    rw [ite_eq_right h, prod_eq_zero hi (by simp [boardPoint, pt, bitVal, hn]), zero_mul]

private lemma summands_zero {r : ℕ} (f : Finset (Fin r) → ZMod 3)
    (h : ∀ U : Finset (Fin r), ∑ A ∈ U.powerset, f A = 0) (A : Finset (Fin r)) : f A = 0 := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have he := h A
    rw [sum_eq_single_of_mem A (mem_powerset.mpr Subset.rfl)] at he
    · exact he
    exact fun B hb hn => ih B (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hb, hn⟩)

private lemma family_zero {d r : ℕ} (V : Finset (TailBits d r)) :
    (∀ U : Finset (Fin r), eval (boardPoint U V) (shiftFamily d r) = 0) ↔ V = ∅ := by
  constructor
  · intro h
    have hz (A : Finset (Fin r)) :
        eval (boardPoint ∅ V) (occupied A false) + eval (boardPoint ∅ V) (occupied A true) = 0 := by
      simp only [family_eval] at h
      exact summands_zero _ h A
    apply eq_empty_of_forall_notMem
    rintro ⟨A, b, i⟩ hi
    have he := hz A
    rw [occupied_eval, occupied_eval] at he
    have hn : ¬∀ j, (⟨A, b, j⟩ : TailBits d r) ∉ V := fun h => h i hi
    cases b <;> rw [ite_eq_right hn] at he <;> split at he <;> contradiction
  · rintro rfl U
    rw [family_eval]
    exact sum_eq_zero fun A _ => by simp [occupied_eval]

/-- The degree budget (2d-r)·2^r is sharp for testing all restrictions to r
prefix bits of one arbitrary degree-d ternary polynomial. Every prefix is a
zero at the empty tail. There is no binary weak OR hypothesis in this example. -/
theorem exists_ternary_restrictions_of_full_cost {d r : ℕ} (hr : r ≤ d) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (P : MvPolynomial (Fin r ⊕ Y) (ZMod 3)),
      Fintype.card Y = (2 * d - r) * 2 ^ r ∧ P.totalDegree ≤ d ∧
      (∀ V : Finset Y, (∀ U : Finset (Fin r),
        eval (Sum.elim (fun i => if i ∈ U then 1 else 0) (fun j => if j ∈ V then 1 else 0)) P = 0)
          ↔ V = ∅) ∧
      ∀ Z : MvPolynomial Y (ZMod 3), eval (fun _ => 0) Z = 1 →
        (∀ V : Finset Y, eval (fun j => if j ∈ V then 1 else 0) Z ≠ 0 →
          ∀ U : Finset (Fin r), eval (Sum.elim (fun i => if i ∈ U then 1 else 0)
            (fun j => if j ∈ V then 1 else 0)) P = 0) →
        (2 * d - r) * 2 ^ r ≤ Z.totalDegree := by
  refine ⟨TailBits d r, inferInstance, inferInstance, shiftFamily d r, tail_card hr,
    family_degree hr, fun V => ?_, fun Z h0 hz => ?_⟩
  · simpa only [boardPoint, pt_eq] using family_zero V
  rw [← tail_card hr, ← card_univ]
  refine indicator_bound le_rfl (by rwa [pt_empty]) fun V _ hn => ?_
  by_contra he
  apply hn.ne_empty
  apply (family_zero V).mp
  rw [pt_eq] at he
  simpa only [boardPoint, pt_eq] using hz V he

/-! ### Coupled restrictions with maximal indicator degree -/

omit [DecidableEq ι] in
omit [DecidableEq ι] in
private lemma combine_crt {d : ℕ} {q : Binary ι} {F : Ternary ι}
    (hq : q.totalDegree ≤ d) (hf : F.totalDegree ≤ d) :
    ∃ P : MvPolynomial ι (ZMod 6), P.totalDegree ≤ d ∧
      map (ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2)) P = q ∧
      map (ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)) P = F := by
  have hQ := totalDegree_liftMvPoly_le (ZMod 6) q
  have hG := totalDegree_liftMvPoly_le (ZMod 6) F
  refine ⟨C 3 * liftMvPoly (ZMod 6) q + C 4 * liftMvPoly (ZMod 6) F,
    by total_degree, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_C, map_C, map_liftMvPoly,
      show ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2) 3 = 1 by decide,
      show ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2) 4 = 0 by decide]
    simp
  · rw [map_add, map_mul, map_mul, map_C, map_C, map_liftMvPoly,
      show ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3) 3 = 0 by decide,
      show ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3) 4 = 1 by decide]
    simp

private lemma delta_choose {p a k : ℕ} (hp : p.Prime) (hk : p ^ a = k + 1) (n : ℕ) :
    ((k + n).choose k : ZMod p) = if p ^ a ∣ n then 1 else 0 := by
  have hs : k < p ^ a := by omega
  have hd := Nat.mod_add_div n (p ^ a)
  have he : k + n = k + n % p ^ a + n / p ^ a * p ^ a := by
    rw [mul_comm (n / p ^ a), add_assoc, hd]
  rw [he, choose_period hp hs]
  split
  next h => simp [Nat.mod_eq_zero_of_dvd h]
  next h =>
    have hl := Nat.mod_lt n (by omega : 0 < p ^ a)
    rw [Nat.dvd_iff_mod_eq_zero] at h
    generalize n % p ^ a = t at *
    have ht : k + t = t - 1 + 1 * p ^ a := by
      rw [one_mul]
      omega
    rw [ht, choose_period hp hs, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- The degree p^a−1 test for divisibility of a selected Hamming weight by p^a. -/
private lemma weight_delta {p a k : ℕ} (hp : p.Prime) (hk : p ^ a = k + 1)
    [Finite ι] (T : Finset ι) :
    ∃ G : MvPolynomial ι (ZMod p), G.totalDegree ≤ k ∧ ∀ V : Finset ι,
      eval (pt V) G = if p ^ a ∣ (V ∩ T).card then 1 else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let := Fintype.ofFinite ι
  let f : Fin k ⊕ ι → MvPolynomial ι (ZMod p) :=
    Sum.elim (fun _ => 1) (fun i => if i ∈ T then X i else 0)
  refine ⟨aeval f (esymm _ (ZMod p) k), ?_, fun V => ?_⟩
  · refine (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le ?_ _).trans
      (totalDegree_esymm_le _ _ k)
    rintro (i | i)
    · simp [f]
    by_cases hi : i ∈ T <;> simp [f, hi, totalDegree_X]
  let U := (univ : Finset (Fin k)).disjSum (V ∩ T)
  have he : (fun i => eval (pt V) (f i)) = (pt U : _ → ZMod p) := by
    funext i
    rcases i with i | i
    · simp [f, U, mem_disjSum, pt, bitVal]
    by_cases hi : i ∈ T <;> simp [f, U, mem_disjSum, pt, bitVal, hi]
  have hu : U.card = k + (V ∩ T).card := by simp [U]
  rw [← aeval_eq_eval, comp_aeval_apply (f := f) (aeval (pt V))]
  simp only [aeval_eq_eval, he]
  rw [pt_eq, eval_esymm_indicator, hu, delta_choose hp hk]

variable {d r : ℕ}

private lemma pt_sum {α β : Type*} [DecidableEq α] [DecidableEq β] (U : Finset α)
    (V : Finset β) : (pt (U.disjSum V) : α ⊕ β → R) = Sum.elim (pt U) (pt V) := by
  funext i
  cases i <;> simp [pt, bitVal, mem_disjSum]

private lemma prefix_test {b a : ℕ} (ha : 2 ^ a = b + 1) (hb : r + b ≤ d) :
    ∃ q : Binary (Board d r), q.totalDegree ≤ d ∧
      ∀ (U : Finset (Fin r)) (V : Finset (TailBits d r)),
        eval (pt (U.disjSum V)) q = 0 ↔ U = ∅ ∧ 2 ^ a ∣ V.card := by
  obtain ⟨G, hd, he⟩ := weight_delta Nat.prime_two ha (univ : Finset (TailBits d r))
  let L : Binary (Board d r) := ∏ i : Fin r, (1 - X (.inl i))
  have hl : L.totalDegree ≤ r := by
    unfold L
    total_degree
  have hg := (totalDegree_rename_le (Sum.inr (α := Fin r)) G).trans hd
  refine ⟨1 - L * rename Sum.inr G, by total_degree, fun U V => ?_⟩
  have hel : eval (pt (U.disjSum V)) L = if U = ∅ then 1 else 0 := by
    unfold L
    rw [map_prod, pt_sum]
    split
    next h => simp [h, pt, bitVal]
    next h =>
      obtain ⟨i, hi⟩ := nonempty_of_ne_empty h
      exact prod_eq_zero (mem_univ i) (by simp [pt, bitVal, hi])
  rw [eval_sub, map_one, map_mul, hel, eval_rename, pt_sum]
  change 1 - _ * eval (pt V) G = 0 ↔ _
  rw [he, inter_univ]
  split_ifs <;> simp_all only [one_mul, zero_mul, sub_self, sub_zero, one_ne_zero, and_self,
    false_and, and_false]

private def side (d r : ℕ) (b : Bool) : Finset (TailBits d r) :=
  univ.filter fun i => i.2.1 = b

private def residue (V : Finset (TailBits d r)) (b : Bool) : ZMod 3 :=
  if d + 1 ∣ (V ∩ side d r b).card then 0 else 1

private noncomputable def contribution (V : Finset (TailBits d r)) (A : Finset (Fin r)) :
    ZMod 3 :=
  if A = ∅ then residue V false + residue V true
  else eval (boardPoint ∅ V) (occupied A false) + eval (boardPoint ∅ V) (occupied A true)

private noncomputable def rowValue (U : Finset (Fin r)) (V : Finset (TailBits d r)) :
    ZMod 3 := ∑ A ∈ U.powerset, contribution V A

private lemma side_count (V : Finset (TailBits d r)) :
    (V ∩ side d r false).card + (V ∩ side d r true).card = V.card := by
  have hf : V ∩ side d r false = V.filter (fun i => i.2.1 = false) := by
    ext
    simp [side]
  have ht : V ∩ side d r true = V.filter (fun i => ¬i.2.1 = false) := by
    ext
    simp [side]
  rw [hf, ht, card_filter_add_card_filter_not]

private lemma row_empty (U : Finset (Fin r)) :
    rowValue U (∅ : Finset (TailBits d r)) = 0 := by
  refine sum_eq_zero fun A _ => ?_
  simp [contribution, residue, occupied_eval]

private lemma row_origin {V : Finset (TailBits d r)} (h : rowValue ∅ V = 0) (b : Bool) :
    d + 1 ∣ (V ∩ side d r b).card := by
  simp only [rowValue, powerset_empty, sum_singleton, contribution, ↓reduceIte, residue] at h
  cases b <;> split_ifs at h <;> first | assumption | contradiction

private lemma ternary_rows {a : ℕ} (ha : 3 ^ a = d + 1) (hr : r ≤ d) :
    ∃ F : Ternary (Board d r), F.totalDegree ≤ d ∧
      ∀ (U : Finset (Fin r)) (V : Finset (TailBits d r)),
        eval (pt (U.disjSum V)) F = rowValue U V := by
  choose G hg hv using fun b => weight_delta Nat.prime_three ha (side d r b)
  let H (b : Bool) : Ternary (Board d r) := 1 - rename Sum.inr (G b) - occupied ∅ b
  have hd (b) : (H b).totalDegree ≤ d := by
    have := (totalDegree_rename_le (Sum.inr (α := Fin r)) (G b)).trans (hg b)
    unfold H occupied
    total_degree
  have he (U : Finset (Fin r)) (V : Finset (TailBits d r)) (b) :
      eval (boardPoint U V) (H b) =
        residue V b - eval (boardPoint ∅ V) (occupied ∅ b) := by
    unfold H
    rw [eval_sub, eval_sub, map_one, eval_rename, occupied_eval, occupied_eval]
    change 1 - eval (pt V) (G b) - _ = _
    rw [hv, ha, residue]
    split <;> simp
  refine ⟨shiftFamily d r + H false + H true, ?_, fun U V => ?_⟩
  · have := family_degree hr
    have := hd true
    have := hd false
    total_degree
  rw [pt_sum]
  change eval (boardPoint U V) _ = _
  rw [map_add, map_add, family_eval, he, he, rowValue,
    ← add_sum_erase _ _ (empty_mem_powerset U), ← add_sum_erase _ (contribution V)
      (empty_mem_powerset U)]
  have heq : ∑ A ∈ U.powerset.erase ∅, contribution V A =
      ∑ A ∈ U.powerset.erase ∅, (eval (boardPoint ∅ V) (occupied A false) +
        eval (boardPoint ∅ V) (occupied A true)) :=
    sum_congr rfl fun A hA => ite_eq_right (mem_erase.mp hA).1
  rw [heq, contribution, ite_eq_left rfl]
  ring

private lemma rows_zero (V : Finset (TailBits d r)) :
    (∀ U, rowValue U V = 0) ↔ V = ∅ := by
  constructor
  · intro h
    have hz := summands_zero (contribution V) h
    have hm (i : TailBits d r) (hi : i ∈ V) : i.1 = ∅ := by
      obtain ⟨A, b, j⟩ := i
      change A = ∅
      by_contra hne
      have he := hz A
      rw [contribution, ite_eq_right hne, occupied_eval, occupied_eval] at he
      have hn : ¬∀ u, (⟨A, b, u⟩ : TailBits d r) ∉ V := fun h => h j hi
      cases b <;> rw [ite_eq_right hn] at he <;> split at he <;> contradiction
    have hl (b) : (V ∩ side d r b).card = 0 := by
      let f : Fin d → TailBits d r := fun i => ⟨∅, b, i⟩
      have hs : V ∩ side d r b ⊆ univ.image f := by
        rintro ⟨A, c, i⟩ hi
        obtain ⟨hv, hs⟩ := mem_inter.mp hi
        have ha : A = ∅ := hm _ hv
        have hc : c = b := (mem_filter.mp hs).2
        subst A c
        exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
      have he := (card_le_card hs).trans card_image_le
      rw [card_fin] at he
      exact Nat.eq_zero_of_dvd_of_lt (row_origin (h ∅) b) (by omega)
    exact card_eq_zero.mp ((side_count V).symm.trans (by rw [hl, hl]))
  · rintro rfl
    exact row_empty

/-- On one chosen bit of block T the row is the constant one plus the
inclusion matrix entry for T, except in the empty block. -/
private lemma row_single (hd : r < d) (T : Finset (Fin r)) :
    ∃ j : TailBits d r, ∀ U, rowValue U {j} = 1 + if T ≠ ∅ ∧ T ⊆ U then 1 else 0 := by
  have ht := card_le_univ T
  rw [Fintype.card_fin] at ht
  let i : Fin (d - T.card) := ⟨0, by omega⟩
  let y : TailBits d r := ⟨T, false, i⟩
  have h0 : contribution {y} ∅ = 1 := by
    have h1 : ¬d + 1 ∣ 1 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 1) h
      omega
    simp [contribution, residue, side, y, h1]
  refine ⟨y, fun U => ?_⟩
  have he (A : Finset (Fin r)) (ha : A ∈ U.powerset.erase ∅) :
      contribution {y} A = if T = A then 1 else 0 := by
    rw [contribution, ite_eq_right (mem_erase.mp ha).1, occupied_eval, occupied_eval]
    have hn : ∀ j, (⟨A, true, j⟩ : TailBits d r) ∉ ({y} : Finset _) := by
      intro j h
      exact (by decide : true ≠ false)
        (congrArg (fun z : TailBits d r => z.2.1) (mem_singleton.mp h))
    rw [ite_eq_left hn, add_zero]
    split
    next h =>
      rw [ite_eq_right (show T ≠ A from by rintro rfl; exact h i (mem_singleton_self _))]
    next h =>
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact (ite_eq_left (congrArg Sigma.fst (mem_singleton.mp hj).symm)).symm
  rw [rowValue, ← add_sum_erase _ _ (empty_mem_powerset U), h0, sum_congr rfl he]
  simp [mem_erase]

private lemma row_independent (hd : r < d) (c : Finset (Fin r) → ZMod 3)
    (hc : ∀ j : TailBits d r, ∑ U, c U * rowValue U {j} = 0) :
    ∀ U, c U = 0 := by
  have hz (T : Finset (Fin r)) : ∑ U, c U * (1 + if T ≠ ∅ ∧ T ⊆ U then 1 else 0) = 0 := by
    obtain ⟨j, hv⟩ := row_single hd T
    simpa only [hv] using hc j
  have he : ∑ U, c U = 0 := by simpa using hz ∅
  have hu (T : Finset (Fin r)) : ∑ U, (if T ⊆ U then c U else 0) = 0 := by
    by_cases ht : T = ∅
    · simpa [ht] using he
    simpa [ht, mul_add, sum_add_distrib, he] using hz T
  suffices ∀ W : Finset (Fin r), c Wᶜ = 0 by
    intro U
    simpa using this Uᶜ
  intro W
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    have h := hu Wᶜ
    rw [sum_eq_single_of_mem Wᶜ (mem_univ _), ite_eq_left Subset.rfl] at h
    · exact h
    intro U _ hn
    split
    next hsub =>
      have hs := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hn⟩
      have ht : Uᶜ ⊂ W := by simpa using (Finset.compl_ssubset_compl.mpr hs)
      simpa using ih Uᶜ ht
    rfl

private lemma couple_rows {a b : ℕ} (ha : 3 ^ a = d + 1) (hb : r + 2 ^ b ≤ d + 1)
    (hsize : (2 * d - r) * 2 ^ r < 2 ^ b * 3 ^ a)
    {f : Finset (Fin r) → Finset (TailBits d r) → ZMod 3}
    (hbase : ∀ V, f ∅ V = rowValue ∅ V)
    (hF : ∃ F : Ternary (Board d r), F.totalDegree ≤ d ∧
      ∀ U V, eval (pt (U.disjSum V)) F = f U V) :
    ∃ P : MvPolynomial (Board d r) (ZMod 6), P.totalDegree ≤ d ∧ WeaklyRepresentsOR P ∧
      eval (fun _ => 0) P = 0 ∧
      ∀ (U : Finset (Fin r)) (V : Finset (TailBits d r)),
        (ZMod.cast (eval (pt (U.disjSum V)) P) : ZMod 3) = f U V := by
  have hp : 0 < 2 ^ b := by positivity
  obtain ⟨q, hq, hqv⟩ := prefix_test (d := d) (r := r) (a := b) (b := 2 ^ b - 1)
    (by omega) (by omega)
  obtain ⟨F, hf, hfv⟩ := hF
  obtain ⟨P, hd, he, he'⟩ := combine_crt hq hf
  have h2 (V : Finset (Board d r)) :
      (ZMod.cast (eval (pt V) P) : ZMod 2) = eval (pt V) q := by
    rw [← he, eval_map_castHom, ZMod.castHom_apply]
  have h3 (U : Finset (Fin r)) (V : Finset (TailBits d r)) :
      (ZMod.cast (eval (pt (U.disjSum V)) P) : ZMod 3) = f U V := by
    rw [← hfv, ← he', eval_map_castHom, ZMod.castHom_apply]
  have hz (U : Finset (Fin r)) (V : Finset (TailBits d r)) :
      eval (pt (U.disjSum V)) P = 0 ↔ U.disjSum V = ∅ := by
    rw [zmod_mul_eq_zero_iff (m := 2) (n := 3) (by decide), h2, h3, hqv, disjSum_eq_empty]
    constructor
    · rintro ⟨⟨rfl, hdiv⟩, hrow⟩
      rw [hbase] at hrow
      have hm : 3 ^ a ∣ V.card := by
        rw [ha, ← side_count V]
        exact dvd_add (row_origin hrow false) (row_origin hrow true)
      have hv := card_le_univ V
      rw [tail_card (by omega : r ≤ d)] at hv
      have hcop := (by decide : Nat.Coprime 2 3).pow b a
      exact ⟨rfl, card_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt
        (hcop.mul_dvd_of_dvd_of_dvd hdiv hm) (hv.trans_lt hsize))⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨rfl, by simp⟩, (hbase ∅).trans (row_empty _)⟩
  have h0 := (hz ∅ ∅).mpr (by simp)
  simp only [empty_disjSum, map_empty, pt_empty] at h0
  refine ⟨P, hd, ?_, h0, h3⟩
  intro V hv
  have ht := hz V.toLeft V.toRight
  rw [toLeft_disjSum_toRight] at ht
  rwa [← pt_eq, h0, ne_eq, ht]

private lemma coupled_rows {a b : ℕ} (ha : 3 ^ a = d + 1) (hb : r + 2 ^ b ≤ d + 1)
    (hsize : (2 * d - r) * 2 ^ r < 2 ^ b * 3 ^ a) :
    ∃ P : MvPolynomial (Board d r) (ZMod 6), P.totalDegree ≤ d ∧ WeaklyRepresentsOR P ∧
      eval (fun _ => 0) P = 0 ∧
      ∀ (U : Finset (Fin r)) (V : Finset (TailBits d r)),
        (ZMod.cast (eval (pt (U.disjSum V)) P) : ZMod 3) = rowValue U V := by
  have : 0 < 2 ^ b := by positivity
  exact couple_rows ha hb hsize (fun _ => rfl) (ternary_rows ha (by omega))

private lemma row_small (V : Finset (TailBits d r)) :
    V.Nonempty → V.card ≤ d → rowValue ∅ V ≠ 0 := by
  intro hn hv h
  have hz (b) : (V ∩ side d r b).card = 0 :=
      Nat.eq_zero_of_dvd_of_lt (row_origin h b)
        (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans hv))
  have he := side_count V
  rw [hz, hz] at he
  exact hn.ne_empty (card_eq_zero.mp he.symm)

/-- Full indicator cost can coexist with weak OR and independent ternary rows.
All unions of the r prefix singletons vanish modulo three at the empty tail.
All nonempty pure tail sets of size at most d are nonzeros at the empty prefix.
Thus successive minimum-size common zeros exhaust the prefix in some order.
The rows are independent even on singletons of the tail, and any polynomial
normalized at the origin and supported on their common zeros costs the full
(2d−r)·2^r degrees. The hypotheses hold for every r by choosing b = r+1 and
a sufficiently large power of three. -/
theorem exists_weakOR_mod6_of_full_restriction_cost {a b : ℕ}
    (ha : 3 ^ a = d + 1) (hr : r < d) (hb : r + 2 ^ b ≤ d + 1)
    (hsize : (2 * d - r) * 2 ^ r < 2 ^ b * 3 ^ a) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (P : MvPolynomial (Fin r ⊕ Y) (ZMod 6)),
      Fintype.card Y = (2 * d - r) * 2 ^ r ∧ P.totalDegree ≤ d ∧ WeaklyRepresentsOR P ∧
      eval (fun _ => 0) P = 0 ∧
      let f (U : Finset (Fin r)) (V : Finset Y) : ZMod 3 :=
        ZMod.cast (eval (Sum.elim (fun i => if i ∈ U then 1 else 0)
          (fun j => if j ∈ V then 1 else 0)) P)
      (∀ V, (∀ U, f U V = 0) ↔ V = ∅) ∧
      (∀ V, V.Nonempty → V.card ≤ d → f ∅ V ≠ 0) ∧
      (∀ c : Finset (Fin r) → ZMod 3, (∀ j, ∑ U, c U * f U {j} = 0) → ∀ U, c U = 0) ∧
      ∀ Z : MvPolynomial Y (ZMod 3), eval (fun _ => 0) Z = 1 →
        (∀ V : Finset Y, eval (fun j => if j ∈ V then 1 else 0) Z ≠ 0 → ∀ U, f U V = 0) →
        (2 * d - r) * 2 ^ r ≤ Z.totalDegree := by
  obtain ⟨P, hd, hw, hp, he⟩ := coupled_rows ha hb hsize
  refine ⟨TailBits d r, inferInstance, inferInstance, P, tail_card hr.le, hd, hw, hp, ?_⟩
  simp only [pt_sum] at he
  simp only [pt_eq] at he
  simp only [he]
  refine ⟨rows_zero, row_small, row_independent hr, fun Z h0 hz => ?_⟩
  rw [← tail_card hr.le, ← card_univ]
  refine indicator_bound le_rfl (by rwa [pt_empty]) fun V _ hn => ?_
  by_contra h
  rw [pt_eq] at h
  exact hn.ne_empty ((rows_zero V).mp (hz V h))

/-! ### Mixed pivots on the coupled family -/

/-- Each nonempty label gives a bit to its least prefix coordinate. Even labels
give one from each side. A separate bit of the empty label ensures every pivot
meets the second side as well. -/
private def mixedBits (d : ℕ) (i : Fin r) : Finset (TailBits d r) :=
  univ.filter fun y =>
    if h : y.1.Nonempty then
      y.1.min' h = i ∧ y.2.2.val = 0 ∧ (y.2.1 = false ∨ ¬ Odd y.1.card)
    else y.2.1 = true ∧ y.2.2.val = i.val

private lemma mixed_disjoint {i j : Fin r} (h : i ≠ j) :
    Disjoint (mixedBits d i) (mixedBits d j) := by
  refine disjoint_left.mpr fun y hi hj => ?_
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  by_cases hA : y.1.Nonempty <;> simp only [hA, ↓reduceDIte] at hi' hj'
  · exact h (hi'.1.symm.trans hj'.1)
  · exact h (Fin.ext (hi'.2.symm.trans hj'.2))

private lemma mixed_card (hd : r < d) :
    (univ.biUnion (mixedBits d (r := r))).card ≤ r + 2 * 2 ^ r := by
  let filler (i : Fin r) : TailBits d r := ⟨∅, true, ⟨i.val, by simp; omega⟩⟩
  let first (p : Bool × Finset (Fin r)) : TailBits d r :=
    ⟨p.2, p.1, ⟨0, by
      have he := card_le_univ p.2
      rw [Fintype.card_fin] at he
      omega⟩⟩
  have hs : univ.biUnion (mixedBits d (r := r)) ⊆ univ.image filler ∪ univ.image first := by
    rintro ⟨A, b, j⟩ hy
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hy
    have he := (mem_filter.mp hi).2
    split at he
    · exact mem_union_right _ (mem_image.mpr ⟨(b, A), mem_univ _, by
        exact congrArg (fun x : Fin (d - A.card) => (⟨A, b, x⟩ : TailBits d r))
          (Fin.ext he.2.1.symm)⟩)
    next hn =>
      have ha : A = ∅ := not_nonempty_iff_eq_empty.mp hn
      subst A
      exact mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, by
        have hb : b = true := he.1
        subst b
        exact congrArg (fun x : Fin d => (⟨∅, true, x⟩ : TailBits d r)) (Fin.ext he.2.symm)⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  simpa [Fintype.card_finset] using Nat.add_le_add (card_image_le (f := filler) (s := univ))
    (card_image_le (f := first) (s := univ))

private lemma mixed_hit (hd : r < d) {A U : Finset (Fin r)} (ha : A.Nonempty) (hu : A ⊆ U)
    (b : Bool) (hb : b = false ∨ ¬ Odd A.card) :
    ∃ j, (⟨A, b, j⟩ : TailBits d r) ∈ U.biUnion (mixedBits d) := by
  have hc := card_le_univ A
  rw [Fintype.card_fin] at hc
  refine ⟨⟨0, by omega⟩, mem_biUnion.mpr ⟨A.min' ha, hu (min'_mem _ ha), ?_⟩⟩
  exact mem_filter.mpr ⟨mem_univ _, by
    simp only [ha, ↓reduceDIte, true_and]
    exact hb⟩

private lemma mixed_sides (hd : r < d) {U : Finset (Fin r)} (hu : U.Nonempty) (b : Bool) :
    (U.biUnion (mixedBits d) ∩ side d r b).Nonempty := by
  obtain ⟨i, hi⟩ := hu
  cases b
  · obtain ⟨j, hj⟩ := mixed_hit hd (singleton_nonempty i) (singleton_subset_iff.mpr hi)
      false (Or.inl rfl)
    exact ⟨_, mem_inter.mpr ⟨hj, by simp [side]⟩⟩
  let y : TailBits d r := ⟨∅, true, ⟨i.val, by simp; omega⟩⟩
  exact ⟨y, mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, hi, by simp [y, mixedBits]⟩, by simp [y, side]⟩⟩

private lemma mixed_residue (hd : r < d) (hc : r + 2 * 2 ^ r ≤ d)
    {U : Finset (Fin r)} (hu : U.Nonempty) {V : Finset (TailBits d r)}
    (hv : Disjoint V (univ.biUnion (mixedBits d))) (b : Bool)
    (hm : d + 1 ∣ (V ∩ side d r b).card) :
    residue (U.biUnion (mixedBits d) ∪ V) b = 1 := by
  have hs : U.biUnion (mixedBits d) ⊆ univ.biUnion (mixedBits d) :=
    biUnion_subset_biUnion_of_subset_left _ (subset_univ _)
  have hi := (card_le_card (inter_subset_left (s₁ := U.biUnion (mixedBits d))
    (s₂ := side d r b))).trans ((card_le_card hs).trans ((mixed_card hd).trans hc))
  have hp := card_pos.mpr (mixed_sides hd hu b)
  rw [residue, union_inter_distrib_right,
    card_union_of_disjoint ((hv.symm.mono_left hs).mono inter_subset_left inter_subset_left)]
  refine ite_eq_right fun h => ?_
  exact Nat.not_succ_le_self d ((Nat.le_of_dvd hp ((Nat.dvd_add_iff_left hm).mpr h)).trans hi)

private def Vacant (V : Finset (TailBits d r)) : Prop :=
  ∀ A : Finset (Fin r), Odd A.card → ∀ j, (⟨A, true, j⟩ : TailBits d r) ∉ V

private lemma mixed_term (hd : r < d) {U A : Finset (Fin r)} (ha : A.Nonempty) (hu : A ⊆ U)
    {V : Finset (TailBits d r)} (hv : Odd A.card → ∀ j, (⟨A, true, j⟩ : TailBits d r) ∉ V) :
    contribution (U.biUnion (mixedBits d) ∪ V) A = -(-1 : ZMod 3) ^ A.card := by
  have he (b : Bool) (hb : b = false ∨ ¬ Odd A.card) :
      ¬∀ j, (⟨A, b, j⟩ : TailBits d r) ∉ U.biUnion (mixedBits d) ∪ V := by
    obtain ⟨j, hj⟩ := mixed_hit hd ha hu b hb
    exact fun h => h j (mem_union_left _ hj)
  rw [contribution, ite_eq_right ha.ne_empty, occupied_eval, occupied_eval,
    ite_eq_right (he false (.inl rfl))]
  rcases Nat.even_or_odd A.card with h | h
  · rw [ite_eq_right (he true (.inr (Nat.not_odd_iff_even.mpr h))), h.neg_one_pow]
    decide
  have hn : ∀ j, (⟨A, true, j⟩ : TailBits d r) ∉ U.biUnion (mixedBits d) ∪ V := by
    intro j hj
    obtain hm | hm := mem_union.mp hj
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hm
      have hi' := (mem_filter.mp hi).2
      simp only [ha, ↓reduceDIte] at hi'
      exact hi'.2.2.elim (by decide : true ≠ false) (fun h' => h' h)
    exact hv h j hm
  rw [ite_eq_left hn, h.neg_one_pow]
  simp

private lemma mixed_zero (hd : r < d) (hc : r + 2 * 2 ^ r ≤ d)
    {V : Finset (TailBits d r)} (hv : Disjoint V (univ.biUnion (mixedBits d)))
    (he : Vacant V) (hm : ∀ b, d + 1 ∣ (V ∩ side d r b).card) (U : Finset (Fin r)) :
    rowValue U (U.biUnion (mixedBits d) ∪ V) = 0 := by
  rcases eq_empty_or_nonempty U with rfl | hu
  · simp [rowValue, contribution, residue, hm]
  have hz : ∏ _ ∈ U, (1 + (-1 : ZMod 3)) = 0 := by
    obtain ⟨i, hi⟩ := hu
    exact prod_eq_zero hi (by simp)
  rw [rowValue, ← neg_zero, ← hz, prod_one_add (f := fun _ => (-1 : ZMod 3)), ← sum_neg_distrib]
  refine sum_congr rfl fun A ha => ?_
  rw [prod_const]
  rcases eq_empty_or_nonempty A with rfl | hn
  · rw [contribution, ite_eq_left rfl, mixed_residue hd hc hu hv false (hm false),
      mixed_residue hd hc hu hv true (hm true), card_empty]
    decide
  exact mixed_term hd hn (mem_powerset.mp ha) (he A)

/-- Toggling two prefix coordinates balances the sum of block lengths
between the odd and even labels, including the empty label. -/
private lemma odd_cost (hr : 2 ≤ r) (hd : r < d) :
    4 * ∑ A : Finset (Fin r) with Odd A.card, (d - A.card) = (2 * d - r) * 2 ^ r := by
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hij : j ≠ i := by simp [i, j]
  let T := (univ.erase i).erase j
  have hj : j ∉ T := notMem_erase _ _
  have hi : i ∉ insert j T := by simp [T, Ne.symm hij]
  have hu : insert i (insert j T) = univ := by
    rw [show insert j T = univ.erase i from insert_erase (by simp [hij]), insert_erase (mem_univ i)]
  have expand (f : ℕ → ℕ) : ∑ A : Finset (Fin r), f A.card =
      ∑ A ∈ T.powerset, (f A.card + f (A.card + 1) + (f (A.card + 1) + f (A.card + 2))) := by
    rw [← powerset_univ, ← hu, sum_powerset_insert hi, sum_powerset_insert hj,
      sum_powerset_insert hj, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun A ha => ?_
    have hs := mem_powerset.mp ha
    have hi' := notMem_mono (insert_subset_insert j hs) hi
    rw [card_insert_of_notMem hi', card_insert_of_notMem (notMem_mono hs hj),
      card_insert_of_notMem (notMem_mono (hs.trans (subset_insert j T)) hi)]
  rw [← tail_card hd.le]
  simp only [TailBits, Fintype.card_sigma, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  rw [sum_filter, expand (fun k => if Odd k then d - k else 0), mul_sum,
    expand (fun k => 2 * (d - k))]
  refine sum_congr rfl fun A ha => ?_
  have hc := card_le_univ (insert i A)
  rw [Fintype.card_fin, card_insert_of_notMem
    (notMem_mono ((mem_powerset.mp ha).trans (subset_insert j T)) hi)] at hc
  simp only [Nat.odd_iff]
  split_ifs <;> omega

private lemma vacant_mask (hr : 2 ≤ r) (hd : r < d) :
    ∃ G : Ternary (TailBits d r), 4 * G.totalDegree ≤ (2 * d - r) * 2 ^ r ∧
      eval (pt (∅ : Finset (TailBits d r))) G = 1 ∧
      ∀ V, eval (pt V) G ≠ 0 → Vacant V := by
  let g (A : Finset (Fin r)) : Ternary (TailBits d r) :=
    ∏ j : Fin (d - A.card), (1 - X ⟨A, true, j⟩)
  refine ⟨∏ A : Finset (Fin r) with Odd A.card, g A, ?_, ?_, ?_⟩
  · rw [← odd_cost hr hd]
    apply Nat.mul_le_mul_left
    refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun A _ => ?_)
    unfold g
    total_degree
  · simp [g, pt_empty]
  intro V hv A ho j hj
  apply hv
  rw [map_prod]
  refine prod_eq_zero (mem_filter.mpr ⟨mem_univ A, ho⟩) ?_
  unfold g
  rw [map_prod]
  exact prod_eq_zero (mem_univ j) (by simp [pt, bitVal, hj])

private lemma mixed_test {a : ℕ} (ha : 3 ^ a = d + 1) (hr : 2 ≤ r) (hd : r < d)
    (hc : r + 2 * 2 ^ r ≤ d) :
    ∃ Z : Ternary (TailBits d r),
      4 * Z.totalDegree ≤ (2 * d - r) * 2 ^ r + 8 * d ∧ eval (pt (∅ : Finset _)) Z = 1 ∧
      ∀ V, Disjoint V (univ.biUnion (mixedBits d)) → eval (pt V) Z ≠ 0 →
        ∀ U, rowValue U (U.biUnion (mixedBits d) ∪ V) = 0 := by
  obtain ⟨G, hg, hg0, hgv⟩ := vacant_mask hr hd
  choose W hw hwv using fun b => weight_delta Nat.prime_three ha (side d r b)
  refine ⟨G * W false * W true, ?_, ?_, fun V hv h => ?_⟩
  · have he := (totalDegree_mul (G * W false) (W true)).trans
      (Nat.add_le_add ((totalDegree_mul G (W false)).trans
        (Nat.add_le_add le_rfl (hw false))) (hw true))
    omega
  · simp [hg0, hwv]
  rw [map_mul, map_mul, hwv, hwv, ha] at h
  apply mixed_zero hd hc hv
  · exact hgv V fun he => h (by rw [he, zero_mul, zero_mul])
  intro b
  cases b <;> by_contra hn <;> simp [hn] at h

/-- If a test is to survive a pivot i, it sees all rows containing i.
Among odd labels, erasing i is injective. A smallest occupied odd label
in that order changes just one summand of its corresponding row. -/
private lemma odd_erase_lt {A T : Finset (Fin r)} {i : Fin r} (ha : Odd A.card)
    (ht : Odd T.card) (hs : T ⊆ insert i A) (hn : T ≠ A) :
    (T.erase i).card < (A.erase i).card := by
  have hsub : T.erase i ⊆ A.erase i := by
    intro j hj
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    exact mem_erase.mpr ⟨hne, (mem_insert.mp (hs hj)).resolve_left hne⟩
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => ?_⟩
  have he := congrArg Finset.card h
  rw [Nat.odd_iff] at ha ht
  apply hn
  by_cases ht' : i ∈ T <;> by_cases ha' : i ∈ A
  · simpa only [insert_erase ht', insert_erase ha'] using congrArg (insert i) h
  · rw [card_erase_of_mem ht', erase_eq_of_notMem ha'] at he
    omega
  · rw [card_erase_of_mem ha', erase_eq_of_notMem ht'] at he
    omega
  · rwa [erase_eq_of_notMem ht', erase_eq_of_notMem ha'] at h

private lemma mixed_vacant (hd : r < d) (hc : r + 2 * 2 ^ r ≤ d)
    {V : Finset (TailBits d r)} (hv : Disjoint V (univ.biUnion (mixedBits d)))
    (hm : ∀ b, d + 1 ∣ (V ∩ side d r b).card) (i : Fin r)
    (hz : ∀ U : Finset (Fin r), i ∈ U → rowValue U (U.biUnion (mixedBits d) ∪ V) = 0) :
    Vacant V := by
  classical
  let L := univ.filter (fun A : Finset (Fin r) => Odd A.card ∧
    ∃ j, (⟨A, true, j⟩ : TailBits d r) ∈ V)
  intro T ht j hj
  obtain ⟨A, ha, hmin⟩ := L.exists_min_image (fun A => (A.erase i).card)
    ⟨T, mem_filter.mpr ⟨mem_univ _, ht, j, hj⟩⟩
  obtain ⟨ho, k, hk⟩ := (mem_filter.mp ha).2
  have hn : A.Nonempty := card_pos.mp (by rw [Nat.odd_iff] at ho; omega)
  let U := insert i A
  have hu : U.Nonempty := insert_nonempty _ _
  have he : ∑ B ∈ U.powerset,
      (contribution (U.biUnion (mixedBits d) ∪ V) B - -(-1 : ZMod 3) ^ B.card) = 0 := by
    have hp : ∏ _ ∈ U, (1 + (-1 : ZMod 3)) = 0 := prod_eq_zero (mem_insert_self i A) (by simp)
    rw [prod_one_add (f := fun _ => (-1 : ZMod 3))] at hp
    simp only [prod_const] at hp
    rw [sum_sub_distrib, sum_neg_distrib, hp, neg_zero, sub_zero]
    exact hz U (mem_insert_self _ _)
  rw [sum_eq_single_of_mem A (mem_powerset.mpr (subset_insert i A))] at he
  · obtain ⟨k', hk'⟩ := mixed_hit hd hn (subset_insert i A) false (.inl rfl)
    have hl : ¬∀ j, (⟨A, false, j⟩ : TailBits d r) ∉ U.biUnion (mixedBits d) ∪ V :=
      fun h => h k' (mem_union_left _ hk')
    have hr : ¬∀ j, (⟨A, true, j⟩ : TailBits d r) ∉ U.biUnion (mixedBits d) ∪ V :=
      fun h => h k (mem_union_right _ hk)
    rw [contribution, ite_eq_right hn.ne_empty, occupied_eval, occupied_eval,
      ite_eq_right hl, ite_eq_right hr, ho.neg_one_pow] at he
    exact (by decide : (1 : ZMod 3) + 1 - -(-1) ≠ 0) he
  intro B hb hne
  apply sub_eq_zero.mpr
  rcases eq_empty_or_nonempty B with rfl | hB
  · rw [contribution, ite_eq_left rfl, mixed_residue hd hc hu hv false (hm false),
      mixed_residue hd hc hu hv true (hm true), card_empty]
    decide
  refine mixed_term hd hB (mem_powerset.mp hb) fun ho' j' hj' => ?_
  exact (odd_erase_lt ho ho' (mem_powerset.mp hb) hne).not_ge
    (hmin B (mem_filter.mpr ⟨mem_univ _, ho', j', hj'⟩))

private def blocked (d r : ℕ) : Finset (TailBits d r) :=
  (side d r true).filter fun y => Odd y.1.card

private lemma side_fiber (d r : ℕ) (b : Bool) (A : Finset (Fin r)) :
    ((side d r b).filter fun y => y.1 = A).card = d - A.card := by
  let f (j : Fin (d - A.card)) : TailBits d r := ⟨A, b, j⟩
  have he : (side d r b).filter (fun y => y.1 = A) = univ.image f := by
    ext ⟨T, c, j⟩
    constructor
    · intro h
      obtain ⟨ht, ha⟩ := mem_filter.mp h
      have ht' : T = A := ha
      have hc : c = b := (mem_filter.mp ht).2
      subst T c
      exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
    · intro h
      obtain ⟨k, _, hk⟩ := mem_image.mp h
      rw [← hk]
      simp [side, f]
  have hi : Function.Injective f := by
    intro i j h
    simpa [f] using h
  rw [he, card_image_of_injective _ hi, card_fin]

private lemma blocked_card (hr : 2 ≤ r) (hd : r < d) :
    4 * (blocked d r).card = (2 * d - r) * 2 ^ r := by
  have he := sum_card_fiberwise_eq_card_filter (side d r true)
    (univ.filter fun A : Finset (Fin r) => Odd A.card) Sigma.fst
  simp only [side_fiber, mem_filter, mem_univ, true_and] at he
  rw [blocked, ← he, odd_cost hr hd]

private lemma blocked_disjoint :
    Disjoint (blocked d r) (univ.biUnion (mixedBits d)) := by
  refine disjoint_left.mpr fun y hy hm => ?_
  obtain ⟨hb, ho⟩ := mem_filter.mp hy
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hm
  have ht := (mem_filter.mp hb).2
  have hn : y.1.Nonempty := card_pos.mp (by rw [Nat.odd_iff] at ho; omega)
  have he := (mem_filter.mp hi).2
  simp only [hn, ↓reduceDIte] at he
  exact he.2.2.elim (fun h => (by decide : true ≠ false) (ht.symm.trans h)) (fun h => h ho)

/-- Leave d further coordinates per side. Divisibility then forces these
coordinates to vanish once every blocked group is empty. -/
private lemma free_side (hr : 2 ≤ r) (hc : r + 2 * 2 ^ r + 2 ≤ d) (b : Bool) :
    ∃ T : Finset (TailBits d r), T ⊆ side d r b ∧ T.card = d ∧
      Disjoint T (blocked d r) ∧ Disjoint T (univ.biUnion (mixedBits d)) := by
  have hd : r < d := by omega
  have he := sum_card_fiberwise_eq_card_filter (side d r b) univ Sigma.fst
  simp only [side_fiber, mem_univ, filter_true] at he
  have hs : 2 * (side d r b).card = (2 * d - r) * 2 ^ r := by
    rw [← he, mul_sum, ← tail_card hd.le]
    simp only [TailBits, Fintype.card_sigma, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  let R := blocked d r ∪ univ.biUnion (mixedBits d)
  have hu : d ≤ (side d r b \ R).card := by
    have hpow : 4 ≤ 2 ^ r := (show 4 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_right (by decide) hr)
    have h1 := Nat.mul_le_mul_left (2 * d - r) hpow
    have h2 := blocked_card hr hd
    have h3 := mixed_card hd
    unfold R
    by_cases h : r = 2
    · finset_card [side d r b, blocked d r, univ.biUnion (mixedBits d (r := r))]
    have h8 : 8 ≤ 2 ^ r := (show 8 ≤ 2 ^ 3 by decide).trans (Nat.pow_le_pow_right (by decide)
      (by omega))
    have h6 := Nat.mul_le_mul_left (2 * d - r) h8
    finset_card [side d r b, blocked d r, univ.biUnion (mixedBits d (r := r))]
  obtain ⟨T, ht, he⟩ := exists_subset_card_eq hu
  exact ⟨T, ht.trans sdiff_subset, he, (disjoint_sdiff.mono_right ht).symm.mono_right
    subset_union_left, (disjoint_sdiff.mono_right ht).symm.mono_right subset_union_right⟩

private lemma mixed_floor (hr : 2 ≤ r) (hc : r + 2 * 2 ^ r + 2 ≤ d)
    (W : Ternary (TailBits d r)) (h0 : eval (pt (∅ : Finset _)) W = 1)
    (hw : ∀ V, Disjoint V (univ.biUnion (mixedBits d)) → eval (pt V) W ≠ 0 →
      ∀ U, rowValue U (U.biUnion (mixedBits d) ∪ V) = 0) :
    (2 * d - r) * 2 ^ r + 8 * d ≤ 4 * W.totalDegree := by
  have hd : r < d := by omega
  obtain ⟨L, hl, hcl, hdl, hml⟩ := free_side hr hc false
  obtain ⟨R, hr', hcr, hdr, hmr⟩ := free_side hr hc true
  have hs : Disjoint (side d r false) (side d r true) := by
    exact disjoint_left.mpr fun y hy hy' => (by decide : false ≠ true)
      ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hy').2)
  have he : ((L ∪ R) ∪ blocked d r).card ≤ W.totalDegree := by
    refine indicator_bound le_rfl h0 fun V hv hn => ?_
    by_contra hne
    have hm : Disjoint V (univ.biUnion (mixedBits d)) :=
      (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hml, hmr⟩, blocked_disjoint⟩).mono_left hv
    have hz := hw V hm hne
    have hp (b) := row_origin (V := V) (by simpa using hz ∅) b
    have hvac := mixed_vacant hd (by omega) hm hp (⟨0, by omega⟩ : Fin r) (fun U _ => hz U)
    have hsub : V ⊆ L ∪ R := by
      rintro ⟨A, b, j⟩ hy
      refine (mem_union.mp (hv hy)).resolve_right fun hb => ?_
      obtain ⟨ht, ho⟩ := mem_filter.mp hb
      have hbt : b = true := (mem_filter.mp ht).2
      subst b
      exact hvac A ho j hy
    have hl' : V ∩ side d r false ⊆ L := by
      intro y hy
      obtain ⟨hy, hb⟩ := mem_inter.mp hy
      exact (mem_union.mp (hsub hy)).resolve_right fun h => disjoint_left.mp hs hb (hr' h)
    have hr'' : V ∩ side d r true ⊆ R := by
      intro y hy
      obtain ⟨hy, hb⟩ := mem_inter.mp hy
      exact (mem_union.mp (hsub hy)).resolve_left fun h => disjoint_left.mp hs (hl h) hb
    have h1 := Nat.eq_zero_of_dvd_of_lt (hp false)
      (Nat.lt_succ_of_le ((card_le_card hl').trans hcl.le))
    have h2 := Nat.eq_zero_of_dvd_of_lt (hp true)
      (Nat.lt_succ_of_le ((card_le_card hr'').trans hcr.le))
    exact hn.ne_empty (card_eq_zero.mp ((side_count V).symm.trans (by rw [h1, h2])))
  have := blocked_card hr hd
  have hLR := hs.mono hl hr'
  finset_card [L, R, blocked d r]

/-- Restoring the two weight tests recovers all rows from just those
containing a specified pivot. This costs at most 2d degrees. -/
private lemma preserving_floor {a : ℕ} (ha : 3 ^ a = d + 1) (hr : 2 ≤ r)
    (hc : r + 2 * 2 ^ r + 2 ≤ d) (i : Fin r) (W : Ternary (TailBits d r))
    (h0 : eval (pt (∅ : Finset _)) W = 1)
    (hw : ∀ V, Disjoint V (univ.biUnion (mixedBits d)) → eval (pt V) W ≠ 0 →
      ∀ U : Finset (Fin r), i ∈ U → rowValue U (U.biUnion (mixedBits d) ∪ V) = 0) :
    (2 * d - r) * 2 ^ r ≤ 4 * W.totalDegree := by
  choose G hg hgv using fun b => weight_delta Nat.prime_three ha (side d r b)
  have hd : r < d := by omega
  have hc' : r + 2 * 2 ^ r ≤ d := by omega
  have he := mixed_floor hr hc (W * G false * G true) (by simp [h0, hgv])
  have ht := (totalDegree_mul (W * G false) (G true)).trans
    (Nat.add_le_add ((totalDegree_mul W (G false)).trans
      (Nat.add_le_add le_rfl (hg false))) (hg true))
  suffices (2 * d - r) * 2 ^ r + 8 * d ≤ 4 * (W * G false * G true).totalDegree by omega
  apply he
  intro V hv hn
  rw [map_mul, map_mul, hgv, hgv, ha] at hn
  have hw' := hw V hv fun h => hn (by simp [h])
  have hm (b) : d + 1 ∣ (V ∩ side d r b).card := by
    cases b <;> by_contra h <;> simp [h] at hn
  exact mixed_zero hd hc' hv (mixed_vacant hd hc' hv hm i hw') hm

/-- On the coupled family, minimum pivots force the full tail degree D = (2d−r)·2^r.
Allowing each prefix bit to carry a disjoint nonempty tail block instead gives
a common-zero test of minimum degree exactly D/4 + 2d. Even after charging
the blocks, the cost is strictly less than D. Requiring only the rows containing
one prescribed pivot still costs at least D/4 degrees. -/
theorem exists_weakOR_mod6_of_mixed_pivots {a b : ℕ}
    (ha : 3 ^ a = d + 1) (hr : 2 ≤ r) (hc : r + 2 * 2 ^ r + 2 ≤ d) (hb : r + 2 ^ b ≤ d + 1)
    (hsize : (2 * d - r) * 2 ^ r < 2 ^ b * 3 ^ a) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (P : MvPolynomial (Fin r ⊕ Y) (ZMod 6)),
      Fintype.card Y = (2 * d - r) * 2 ^ r ∧ P.totalDegree ≤ d ∧ WeaklyRepresentsOR P ∧
      eval (fun _ => 0) P = 0 ∧
      let f (U : Finset (Fin r)) (V : Finset Y) : ZMod 3 :=
        ZMod.cast (eval (Sum.elim (fun i => if i ∈ U then 1 else 0)
          (fun j => if j ∈ V then 1 else 0)) P)
      (∀ V, (∀ U, f U V = 0) ↔ V = ∅) ∧
      (∀ V, V.Nonempty → V.card ≤ d → f ∅ V ≠ 0) ∧
      ∃ (B : Fin r → Finset Y) (Z : MvPolynomial Y (ZMod 3)),
        (∀ i, (B i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
        (univ.biUnion B).card ≤ r + 2 * 2 ^ r ∧
        4 * Z.totalDegree = Fintype.card Y + 8 * d ∧
        Z.totalDegree + (univ.biUnion B).card < Fintype.card Y ∧ eval (fun _ => 0) Z = 1 ∧
        (∀ V, Disjoint V (univ.biUnion B) →
          eval (fun j => if j ∈ V then 1 else 0) Z ≠ 0 → ∀ U, f U (U.biUnion B ∪ V) = 0) ∧
        ∀ W : MvPolynomial Y (ZMod 3), eval (fun _ => 0) W = 1 →
          let good (U : Finset (Fin r)) := ∀ V, Disjoint V (univ.biUnion B) →
            eval (fun j => if j ∈ V then 1 else 0) W ≠ 0 → f U (U.biUnion B ∪ V) = 0
          ((∀ U, good U) → Fintype.card Y + 8 * d ≤ 4 * W.totalDegree) ∧
          (∀ i, (∀ U, i ∈ U → good U) → Fintype.card Y ≤ 4 * W.totalDegree) := by
  have hp : 4 ≤ 2 ^ r := (show 4 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_right (by decide) hr)
  have hd : r < d := by omega
  obtain ⟨P, hP, hw, h0, he⟩ := coupled_rows ha hb hsize
  obtain ⟨Z, hz, hz0, hzv⟩ := mixed_test ha hr hd (by omega)
  refine ⟨TailBits d r, inferInstance, inferInstance, P, tail_card hd.le, hP, hw, h0, ?_⟩
  simp only [pt_sum] at he
  simp only [pt_eq] at he
  simp only [he, tail_card hd.le]
  refine ⟨rows_zero, row_small, mixedBits d, Z, ?_, fun _ _ => mixed_disjoint,
    mixed_card hd, le_antisymm hz (mixed_floor hr hc Z hz0 hzv), ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := mixed_sides hd (singleton_nonempty i) true
    simpa using hi.mono inter_subset_left
  · have := Nat.mul_le_mul_left (2 * d - r) hp
    have := mixed_card hd
    omega
  · rwa [pt_empty] at hz0
  · simpa only [pt_eq] using hzv
  intro W hw0
  have hW : eval (pt (∅ : Finset _)) W = 1 := by rwa [pt_empty]
  constructor
  · exact fun h => mixed_floor hr hc W hW fun V hv hn U => h U V hv (by rwa [← pt_eq])
  · exact fun i h => preserving_floor ha hr hc i W hW fun V hv hn U hi =>
      h U hi V hv (by rwa [← pt_eq])

/-! ### Small pivots with unused zero blocks -/

/-- A truncated inclusion-exclusion sum detects all small nonempty inputs and
vanishes on weights divisible by the larger power of three. -/
private lemma weight_mask [Finite ι] {a k : ℕ} (hk : k < 3 ^ a) :
    ∃ G : Ternary ι, G.totalDegree ≤ k ∧
      (∀ V : Finset ι, 3 ^ a ∣ V.card → eval (pt V) G = 0) ∧
      ∀ V : Finset ι, V.Nonempty → V.card ≤ k → eval (pt V) G = 1 := by
  let := Fintype.ofFinite ι
  let f (n j : ℕ) := (-1 : ZMod 3) ^ j * (n.choose j : ZMod 3)
  have hs (n : ℕ) (hn : n ≤ k) :
      ∑ j ∈ range (k + 1), f n j = ((-1 : ZMod 3) + 1) ^ n := by
    rw [← sum_range_add_sum_Ico _ (Nat.succ_le_succ hn),
      sum_eq_zero (s := Ico (n + 1) (k + 1)) (fun j hj => by
        simp [f, Nat.choose_eq_zero_of_lt (mem_Ico.mp hj).1]), add_zero, add_pow]
    simp [f]
  refine ⟨1 - ∑ j ∈ range (k + 1), C ((-1 : ZMod 3) ^ j) * esymm ι _ j, ?_, ?_, ?_⟩
  · suffices (∑ j ∈ range (k + 1), C ((-1 : ZMod 3) ^ j) * esymm ι _ j).totalDegree ≤ k by
      total_degree
    refine totalDegree_finsetSum_le fun j hj => ?_
    have := totalDegree_esymm_le ι (ZMod 3) j
    have := mem_range.mp hj
    total_degree
  · rintro V ⟨t, ht⟩
    simp only [pt_eq, eval_sub, map_one, map_sum, map_mul, eval_C, eval_esymm_indicator]
    have he (j) (hj : j ∈ range (k + 1)) : f V.card j = f 0 j := by
      have : j < 3 ^ a := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) hk
      unfold f
      rw [ht, mul_comm _ t, ← zero_add (t * 3 ^ a), choose_period Nat.prime_three this]
    change 1 - ∑ j ∈ range (k + 1), f V.card j = 0
    rw [sum_congr rfl he, hs 0 (Nat.zero_le _), pow_zero, sub_self]
  · intro V hn hv
    simp only [pt_eq, eval_sub, map_one, map_sum, map_mul, eval_C, eval_esymm_indicator]
    change 1 - ∑ j ∈ range (k + 1), f V.card j = 1
    rw [hs V.card hv, neg_add_cancel, zero_pow (card_pos.mpr hn).ne', sub_zero]

/-- The squarefree truncation interpolates the bottom layers. It preserves
vanishing on any coordinate subcube through the origin. -/
private lemma interpolate_low [Finite ι] (k : ℕ) (f : Finset ι → R) :
    ∃ M : MvPolynomial ι R, M.totalDegree ≤ k ∧
      (∀ V : Finset ι, V.card ≤ k → eval (pt V) M = f V) ∧
      ∀ V : Finset ι, (∀ S ⊆ V, f S = 0) → eval (pt V) M = 0 := by
  let := Fintype.ofFinite ι
  let L := (univ : Finset (Finset ι)).filter (fun T => T.card ≤ k)
  let M : MvPolynomial ι R := ∑ T ∈ L, C (subsetMobius f T) * ∏ i ∈ T, X i
  have he (V : Finset ι) :
      eval (pt V) M = ∑ T ∈ L.filter (· ⊆ V), subsetMobius f T := by
    simp only [M, pt_eq, map_sum, map_mul, eval_C, eval_prod_X_indicator, mul_ite, mul_one,
      mul_zero, sum_filter]
  refine ⟨M, ?_, fun V hv => ?_, fun V hv => ?_⟩
  · refine totalDegree_finsetSum_le fun T ht => ?_
    have := (mem_filter.mp ht).2
    total_degree
  · have hl : L.filter (· ⊆ V) = V.powerset := by
      ext T
      simp only [L, mem_filter, mem_univ, true_and, mem_powerset]
      exact and_iff_right_of_imp fun h => (card_le_card h).trans hv
    rw [he, hl, sum_powerset_subsetMobius]
  · rw [he]
    refine sum_eq_zero fun T ht => sum_eq_zero fun S hs => ?_
    rw [hv S ((mem_powerset.mp hs).trans (mem_filter.mp ht).2), smul_zero]

/-! ### A counting obstruction for binary zero subspaces -/

private abbrev LowInputs (m d : ℕ) :=
  ((univ : Finset (Finset (Fin m))).filter fun V => V.Nonempty ∧ V.card ≤ d)

private abbrev BinaryTable (n d : ℕ) :=
  {f : Finset (Fin n) → ZMod 2 // f ∅ = 0 ∧
    ∃ P : Binary (Fin n), P.totalDegree ≤ d ∧ ∀ V, eval (pt V) P = f V}

/-- A linear left inverse lifts every assignment on the nonempty bottom
layers to a normalized polynomial on the ambient cube. -/
private lemma lift_layers {m n d : ℕ} (E : Finset (Fin m) → Finset (Fin n))
    (L : Fin m → Finset (Fin n))
    (hl : ∀ V i, ∑ j ∈ L i, (pt (E V) j : ZMod 2) = pt V i)
    (u : LowInputs m d → ZMod 2) :
    ∃ f : BinaryTable n d, ∀ V : LowInputs m d, f.val (E V.val) = u V := by
  let g (V : Finset (Fin m)) := if h : V ∈ LowInputs m d then u ⟨V, h⟩ else 0
  have h0 : g ∅ = 0 := by simp [g, LowInputs]
  obtain ⟨P, hd, he, _⟩ := interpolate_low d g
  let l (i : Fin m) : Binary (Fin n) := ∑ j ∈ L i, X j
  have hh (i) : (l i).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun _ _ => by total_degree
  let Q := aeval l P
  have hq : Q.totalDegree ≤ d :=
    (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le hh P).trans hd
  have hv (W : Finset (Fin n)) (V : Finset (Fin m))
      (h : ∀ i, ∑ j ∈ L i, (pt W j : ZMod 2) = pt V i) (hc : V.card ≤ d) :
      eval (pt W) Q = g V := by
    have hpt : (fun i => eval (pt W) (l i)) = pt V := by
      funext i
      simpa only [l, map_sum, eval_X] using h i
    unfold Q
    rw [← aeval_eq_eval, comp_aeval_apply (f := l) (aeval (pt W))]
    simp only [aeval_eq_eval, hpt, he V hc]
  refine ⟨⟨fun V => eval (pt V) Q, (hv ∅ ∅ (by simp [pt, bitVal]) (by simp)).trans h0,
    Q, hq, fun _ => rfl⟩, fun V => ?_⟩
  exact (hv _ _ (hl V.val) (mem_filter.mp V.property).2.2).trans (dite_eq_left V.property)

private lemma table_count {m n d : ℕ}
    (E : (Fin n → Finset (Fin m)) → Finset (Fin m) → Finset (Fin n))
    (h : ∀ f : BinaryTable n d, ∃ A, ∃ L : Fin m → Finset (Fin n),
      (∀ V i, ∑ j ∈ L i, (pt (E A V) j : ZMod 2) = pt V i) ∧
      ∀ V, f.val (E A V) = 0) :
    (LowInputs m d).card ≤ n * m := by
  classical
  let X := BinaryTable n d
  let Y := LowInputs m d → ZMod 2
  have : Nonempty X := ⟨⟨fun _ => 0, rfl, 0, by simp, by simp⟩⟩
  choose A L hl hz using h
  have lifts (a : Fin n → Finset (Fin m)) (u : Y) :
      ∃ g : X, (∃ f, A f = a) → ∀ V : LowInputs m d, g.val (E a V.val) = u V := by
    by_cases ha : ∃ f, A f = a
    · obtain ⟨f, rfl⟩ := ha
      obtain ⟨g, hg⟩ := lift_layers _ _ (hl f) u
      exact ⟨g, fun _ => hg⟩
    exact ⟨Classical.arbitrary X, fun hf => (ha hf).elim⟩
  choose g hg using lifts
  have add (f k : X) : ∃ z : X, z.val = f.val + k.val := by
    obtain ⟨P, hp, he⟩ := f.property.2
    obtain ⟨Q, hq, hf⟩ := k.property.2
    exact ⟨⟨f.val + k.val, by simp [f.property.1, k.property.1], P + Q,
      by total_degree, fun V => by simp [he, hf]⟩, rfl⟩
  choose plus he using add
  let encode (a : X × Y) := (plus a.1 (g (A a.1) a.2), A a.1)
  have hinj : Function.Injective encode := by
    rintro ⟨f, u⟩ ⟨k, v⟩ hfk
    obtain ⟨hp, ha⟩ := Prod.mk.inj hfk
    have hsum := congrArg Subtype.val hp
    rw [he, he, ← ha] at hsum
    have huv : u = v := by
      funext V
      have hv := congrFun hsum (E (A f) V.val)
      have hk := hz k V.val
      rw [← ha] at hk
      simpa only [Pi.add_apply, hz, hk, zero_add, hg _ _ ⟨f, rfl⟩] using hv
    subst v
    exact Prod.ext (Subtype.ext (add_right_cancel hsum)) rfl
  have hc := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_prod, Fintype.card_prod] at hc
  have hb := Nat.le_of_mul_le_mul_left hc (Fintype.card_pos (α := X))
  simp only [Y, Fintype.card_fun, ZMod.card, Fintype.card_coe, Fintype.card_finset,
    Fintype.card_fin, ← pow_mul, mul_comm m n] at hb
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb

/-- If there are more nonconstant degree-at-most-d monomials on m bits
than entries in an n by m matrix, some normalized binary polynomial
has no m-dimensional linear zero subspace. A is the binary matrix and
L is any linear left inverse. No ternary equation is assumed. -/
theorem exists_binary_of_no_zero_subspace {n m d : ℕ}
    (h : n * m < ((univ : Finset (Finset (Fin m))).filter
      fun V => V.Nonempty ∧ V.card ≤ d).card) :
    ∃ q : MvPolynomial (Fin n) (ZMod 2), q.totalDegree ≤ d ∧ eval (fun _ => 0) q = 0 ∧
      ∀ (A : Fin n → Finset (Fin m)) (L : Fin m → Finset (Fin n)),
        let x (V : Finset (Fin m)) (j : Fin n) := ((A j ∩ V).card : ZMod 2)
        (∀ V i, ∑ j ∈ L i, x V j = if i ∈ V then 1 else 0) →
        ∃ V, eval (x V) q ≠ 0 := by
  let E (A : Fin n → Finset (Fin m)) (V : Finset (Fin m)) :=
    univ.filter (fun j => ((A j ∩ V).card : ZMod 2) ≠ 0)
  have he (A V j) : (pt (E A V) j : ZMod 2) = ((A j ∩ V).card : ZMod 2) := by
    rw [pt_eq]
    simp only [E, mem_filter, mem_univ, true_and]
    exact (by decide : ∀ x : ZMod 2, (if x ≠ 0 then 1 else 0) = x) _
  dsimp only
  by_contra! hn
  apply h.not_ge
  refine table_count (d := d) E fun f => ?_
  obtain ⟨P, hd, hp⟩ := f.property.2
  obtain ⟨A, L, hl, hz⟩ := hn P hd (by rw [← pt_empty, hp, f.property.1])
  refine ⟨A, L, ?_, fun V => ?_⟩
  · intro V i
    simp only [he]
    rw [pt_eq]
    exact hl V i
  rw [← hp, funext (he A V)]
  exact hz V

/-- On small inputs cancel the nonempty labels. At a common zero the empty
prefix forces divisibility of the tail weight, disabling the correction. -/
private lemma guard_rows {a : ℕ} (ha : 3 ^ a = d + 1) (hr : r ≤ d) :
    ∃ F : Ternary (Board d r), F.totalDegree ≤ d ∧
      (∀ V, eval (pt ((∅ : Finset (Fin r)).disjSum V)) F = rowValue ∅ V) ∧
      (∀ (U : Finset (Fin r)) (V : Finset (TailBits d r)), d + 1 ∣ V.card →
        eval (pt (U.disjSum V)) F = rowValue U V) ∧
      ∀ (U : Finset (Fin r)) (V : Finset (TailBits d r)), V.Nonempty → U.card + V.card ≤ d / 2 →
        eval (pt (U.disjSum V)) F ≠ 0 := by
  let f (S : Finset (Board d r)) := rowValue S.toLeft S.toRight - rowValue ∅ S.toRight
  obtain ⟨F, hd, he⟩ := ternary_rows ha hr
  obtain ⟨G, hg, hz, ho⟩ := weight_mask (ι := TailBits d r) (show d / 2 < 3 ^ a by omega)
  obtain ⟨M, hm, hs, hv⟩ := interpolate_low (d / 2) f
  have hG := (totalDegree_rename_le (Sum.inr (α := Fin r)) G).trans hg
  let Q : Ternary (Board d r) := F - rename Sum.inr G * M
  have hQ (U : Finset (Fin r)) (V : Finset (TailBits d r)) :
      eval (pt (U.disjSum V)) Q =
        rowValue U V - eval (pt V) G * eval (pt (U.disjSum V)) M := by
    unfold Q
    rw [eval_sub, he, map_mul, eval_rename, pt_sum]
    rfl
  refine ⟨Q, ?_, fun V => ?_, fun U V h => ?_, fun U V hn h => ?_⟩
  · unfold Q
    total_degree
  · rw [hQ, hv, mul_zero, sub_zero]
    intro S hs
    have hl : S.toLeft = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      simpa using hs (mem_toLeft.mp hi)
    simp [f, hl]
  · rw [hQ, hz V (ha.symm ▸ h), zero_mul, sub_zero]
  · rw [hQ, ho V hn (by omega), one_mul, hs _ (by rw [card_disjSum]; exact h)]
    simpa [f] using row_small V hn (by omega)

/-- Select the subcube whose labels only use a fixed set of representatives. -/
private lemma label_cube {t : ℕ} (e : Fin t ↪ Fin r) (ht : t ≤ d) :
    ∃ S : Finset (TailBits d r), S.card = (2 * d - t) * 2 ^ t ∧
      ∀ y ∈ S, y.1 ⊆ univ.image e := by
  let g (y : TailBits d t) : TailBits d r :=
    ⟨y.1.map e, y.2.1, ⟨y.2.2.val, by simp⟩⟩
  have hg : Function.Injective g := by
    rintro ⟨A, b, i⟩ ⟨B, c, j⟩ h
    have ha : A = B := Finset.map_injective e (congrArg Sigma.fst h)
    subst B
    have hb : b = c := congrArg (fun z : TailBits d r => z.2.1) h
    have hi : i = j := Fin.ext (congrArg (fun z : TailBits d r => z.2.2.val) h)
    rw [hb, hi]
  refine ⟨univ.image g, by rw [card_image_of_injective _ hg, card_univ, tail_card ht], ?_⟩
  rintro _ hy x hx
  obtain ⟨y, _, rfl⟩ := mem_image.mp hy
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  exact mem_image.mpr ⟨i, mem_univ _, rfl⟩

private lemma row_inter (V : Finset (TailBits d r)) (E : Finset (Fin r))
    (hV : ∀ y ∈ V, y.1 ⊆ E) (U : Finset (Fin r)) :
    rowValue (U ∩ E) V = rowValue U V := by
  refine sum_subset (powerset_mono.mpr inter_subset_left) fun A ha hn => ?_
  have he : ¬ A ⊆ E := fun h => hn (mem_powerset.mpr (subset_inter (mem_powerset.mp ha) h))
  have ha' : A ≠ ∅ := by rintro rfl; exact he (empty_subset _)
  have hz (b : Bool) : ∀ i, (⟨A, b, i⟩ : TailBits d r) ∉ V :=
    fun _ h => he (hV _ h)
  rw [contribution, ite_eq_right ha', occupied_eval, occupied_eval,
    ite_eq_left (hz false), ite_eq_left (hz true), add_zero]

/-- On the selected labels, unions of the blocks realize every prefix row. -/
private lemma block_cube {t : ℕ} (hr : r ≤ d) (B : Fin t → Finset (Fin r))
    (hne : ∀ i, (B i).Nonempty) (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    t ≤ d ∧ ∃ S : Finset (TailBits d r), S.card = (2 * d - t) * 2 ^ t ∧
      ∀ V ⊆ S, (∀ U : Finset (Fin t), rowValue (U.biUnion B) V = 0) → V = ∅ := by
  choose g hg using hne
  have huniq (i j) (h : g i ∈ B j) : i = j := by
    by_contra hn
    exact disjoint_left.mp (hdis i j hn) (hg i) h
  let e : Fin t ↪ Fin r := ⟨g, fun i j h => huniq i j (h.symm ▸ hg j)⟩
  have ht : t ≤ r := by simpa using Fintype.card_le_of_injective e e.injective
  obtain ⟨S, hc, hs⟩ := label_cube e (ht.trans hr)
  refine ⟨ht.trans hr, S, hc, fun V hv hz => (rows_zero V).mp fun T => ?_⟩
  let U := univ.filter (fun i => g i ∈ T)
  let E := univ.image e
  have he : T ∩ E = U.biUnion B ∩ E := by
    ext x
    rw [mem_inter, mem_inter, and_congr_left_iff]
    intro hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    constructor
    · exact fun h => mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, hg i⟩
    intro h
    obtain ⟨j, hj, hm⟩ := mem_biUnion.mp h
    obtain rfl := huniq i j hm
    exact (mem_filter.mp hj).2
  have hi := row_inter V E (fun y hy => hs y (hv hy))
  rw [← hi T, he, hi, hz]

/-- Splitting off a block replaces its two slices by the original equation
and one first difference on the other blocks. -/
private lemma block_split {t : ℕ} (B : Fin t → Finset (Fin r))
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) {i : Fin t} {S : Finset (Fin t)}
    (hi : i ∉ S) (F : Ternary (Fin r ⊕ ι)) (V : Finset ι) :
    (∀ U ∈ (insert i S).powerset, eval (pt ((U.biUnion B).disjSum V)) F = 0) ↔
      (∀ U ∈ S.powerset, eval (pt ((U.biUnion B).disjSum V)) F = 0) ∧
      (∀ U ∈ S.powerset, eval (pt ((U.biUnion B).disjSum V))
        (shift (pt ((B i).disjSum (∅ : Finset ι))) F - F) = 0) := by
  have he (U : Finset (Fin t)) (hu : U ∈ S.powerset) :
      eval (pt ((U.biUnion B).disjSum V))
        (shift (pt ((B i).disjSum (∅ : Finset ι))) F - F) =
      eval (pt (((insert i U).biUnion B).disjSum V)) F -
        eval (pt ((U.biUnion B).disjSum V)) F := by
    have hd : Disjoint (B i) (U.biUnion B) :=
      (disjoint_biUnion_right _ _ _).mpr fun j hj =>
        hdis i j (fun h => hi (h ▸ mem_powerset.mp hu hj))
    have h : Disjoint ((B i).disjSum (∅ : Finset ι)) ((U.biUnion B).disjSum V) := by
      apply disjoint_left.mpr
      rintro (x | x) hx hy
      · exact disjoint_left.mp hd (inl_mem_disjSum.mp hx) (inl_mem_disjSum.mp hy)
      · exact notMem_empty _ (inr_mem_disjSum.mp hx)
    have hu' : ((B i).disjSum (∅ : Finset ι)) ∪ ((U.biUnion B).disjSum V) =
        ((insert i U).biUnion B).disjSum V := by
      ext x
      cases x <;> simp [biUnion_insert]
    rw [eval_diff h, hu']
  rw [powerset_insert, forall_mem_union, forall_mem_image]
  exact and_congr_right fun hz => forall_congr' fun U => forall_congr' fun hu =>
    by rw [he U hu, hz U hu, sub_zero]

private lemma block_test {t : ℕ} (B : Fin t → Finset (Fin r))
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (S : Finset (Fin t))
    (F : Ternary (Fin r ⊕ ι)) (hd : F.totalDegree ≤ d) (hs : S.card ≤ d) :
    ∃ Z : Ternary ι, Z.totalDegree ≤ (2 * d - S.card) * 2 ^ S.card ∧
      ∀ V : Finset ι, eval (pt V) Z = if ∀ U ∈ S.powerset,
        eval (pt ((U.biUnion B).disjSum V)) F = 0 then 1 else 0 := by
  induction S using Finset.induction_on generalizing F d with
  | empty =>
    let f : Fin r ⊕ ι → Ternary ι := Sum.elim (fun _ => 0) X
    have hf : (aeval f F).totalDegree ≤ d := by
      refine (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le ?_ _).trans hd
      rintro (i | i) <;> simp [f, totalDegree_X]
    refine ⟨1 - aeval f F ^ 2, ?_, fun V => ?_⟩
    · simp only [card_empty, tsub_zero, pow_zero, mul_one]
      total_degree
    have he : (fun i => eval (pt V) (f i)) =
        (pt ((∅ : Finset (Fin r)).disjSum V) : _ → ZMod 3) := by
      rw [pt_sum, pt_empty]
      funext i
      cases i <;> simp [f]
    rw [eval_sub, map_one, map_pow, ← aeval_eq_eval, comp_aeval_apply (f := f) (aeval (pt V))]
    simp only [aeval_eq_eval, he, powerset_empty, mem_singleton, forall_eq, biUnion_empty]
    exact (by decide : ∀ x : ZMod 3, 1 - x ^ 2 = if x = 0 then 1 else 0) _
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at hs ⊢
    obtain ⟨X, hx, hev⟩ := ih F hd (by omega)
    have hg : (shift (pt ((B i).disjSum (∅ : Finset ι))) F - F).totalDegree ≤ d - 1 :=
      (totalDegree_shift_sub_le _ F).trans (by omega)
    obtain ⟨Y, hy, hey⟩ := ih _ hg (by omega)
    refine ⟨X * Y, (totalDegree_mul _ _).trans ((Nat.add_le_add hx hy).trans ?_), fun V => ?_⟩
    · rw [← add_mul, pow_succ, ← mul_assoc, mul_right_comm _ _ 2]
      exact Nat.mul_le_mul_right _ (by omega)
    · simp only [map_mul, hev, hey, block_split B hdis hi, ite_and, ite_mul, one_mul, zero_mul]

/-- Spare zero blocks need not save any degree. Even when the pivots can
have size up to ⌊d/2⌋, all such zeros use only the prefix. Every choice of
t disjoint nonempty prefix blocks forces the full (2d−t)·2^t degree for a
normalized test supported on the common ternary zeros of all their unions.
The exact indicator attains that degree. Unused prefix bits can still be
appended as further singleton pivots. -/
theorem exists_weakOR_mod6_of_small_pivot_cost {a b : ℕ}
    (ha : 3 ^ a = d + 1) (hb : r + 2 ^ b ≤ d + 1)
    (hsize : (2 * d - r) * 2 ^ r < 2 ^ b * 3 ^ a) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (P : MvPolynomial (Fin r ⊕ Y) (ZMod 6)),
      Fintype.card Y = (2 * d - r) * 2 ^ r ∧ P.totalDegree ≤ d ∧ WeaklyRepresentsOR P ∧
      eval (fun _ => 0) P = 0 ∧
      let f (U : Finset (Fin r)) (V : Finset Y) : ZMod 3 :=
        ZMod.cast (eval (Sum.elim (fun i => if i ∈ U then 1 else 0)
          (fun j => if j ∈ V then 1 else 0)) P)
      (∀ U, f U ∅ = 0) ∧
      (∀ U V, V.Nonempty → U.card + V.card ≤ d / 2 → f U V ≠ 0) ∧
      ∀ {t : ℕ} (B : Fin t → Finset (Fin r)), (∀ i, (B i).Nonempty) →
        (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
        (∃ Z : MvPolynomial Y (ZMod 3), Z.totalDegree = (2 * d - t) * 2 ^ t ∧
          ∀ V : Finset Y, eval (fun j => if j ∈ V then 1 else 0) Z =
            if ∀ U : Finset (Fin t), f (U.biUnion B) V = 0 then 1 else 0) ∧
        ∀ Z : MvPolynomial Y (ZMod 3), eval (fun _ => 0) Z = 1 →
          (∀ V : Finset Y, eval (fun j => if j ∈ V then 1 else 0) Z ≠ 0 →
            ∀ U : Finset (Fin t), f (U.biUnion B) V = 0) →
          (2 * d - t) * 2 ^ t ≤ Z.totalDegree := by
  have hp : 0 < 2 ^ b := by positivity
  have hr : r ≤ d := by omega
  obtain ⟨F, hd, hbase, hkeep, hsmall⟩ := guard_rows ha hr
  obtain ⟨P, hdeg, hw, h0, he⟩ := couple_rows ha hb hsize hbase ⟨F, hd, fun _ _ => rfl⟩
  refine ⟨TailBits d r, inferInstance, inferInstance, P, tail_card hr, hdeg, hw, h0, ?_⟩
  simp only [← pt_eq, ← pt_sum, he]
  refine ⟨fun U => (hkeep U ∅ (by simp)).trans (row_empty U), hsmall, ?_⟩
  intro t B hn hdis
  obtain ⟨ht, S, hc, hs⟩ := block_cube hr B hn hdis
  have lower (Z : Ternary (TailBits d r)) (hzero : eval (fun _ => 0) Z = 1)
      (hz : ∀ V : Finset (TailBits d r), eval (pt V) Z ≠ 0 →
        ∀ U : Finset (Fin t), eval (pt ((U.biUnion B).disjSum V)) F = 0) :
      (2 * d - t) * 2 ^ t ≤ Z.totalDegree := by
    rw [← hc]
    refine indicator_bound le_rfl (by rwa [pt_empty]) fun V hv hn => ?_
    by_contra hne
    have h := hz V hne
    have he0 := h ∅
    rw [biUnion_empty, hbase] at he0
    have hvd : d + 1 ∣ V.card := by
      rw [← side_count V]
      exact dvd_add (row_origin he0 false) (row_origin he0 true)
    exact hn.ne_empty (hs V hv fun U => (hkeep _ V hvd).symm.trans (h U))
  refine ⟨?_, lower⟩
  obtain ⟨Z, hZ, hval⟩ := block_test B hdis univ F hd (by simpa)
  rw [card_fin] at hZ
  simp only [mem_powerset, subset_univ, forall_true_left] at hval
  refine ⟨Z, le_antisymm hZ (lower Z ?_ ?_), hval⟩
  · rw [← pt_empty, hval, ite_eq_left (fun U => (hkeep _ ∅ (by simp)).trans (row_empty _))]
  · intro V
    rw [hval]
    split
    · exact fun _ => by assumption
    · exact fun h => (h rfl).elim

/-! ### Interpolation and lifting a contracted pair -/

/-- For a quadratic, the mixed second difference does not depend on the
background input. -/
private lemma pair_diff {P : MvPolynomial ι R} (hd : P.totalDegree ≤ 2)
    {i j : ι} {V : Finset ι} (hij : i ≠ j) (hi : i ∉ V) (hj : j ∉ V) :
    eval (pt (insert i (insert j V))) P - eval (pt (insert i V)) P -
      eval (pt (insert j V)) P + eval (pt V) P =
    eval (pt {i, j}) P - eval (pt {i}) P - eval (pt {j}) P + eval (pt (∅ : Finset ι)) P := by
  have h1 : (shift (pt {i}) P - P).totalDegree ≤ 1 :=
    (totalDegree_shift_sub_le _ P).trans (by omega)
  have h := eval_const ((totalDegree_shift_sub_le (pt {j}) (shift (pt {i}) P - P)).trans
    (by omega)) V
  rw [eval_diff (disjoint_singleton_left.mpr hj), eval_diff (disjoint_empty_right _),
    union_empty, singleton_union, eval_diff (disjoint_singleton_left.mpr (by simp [hij, hi])),
    eval_diff (disjoint_singleton_left.mpr hi), eval_diff (disjoint_singleton_left.mpr
      (by simp [hij])), eval_diff (disjoint_empty_right _), union_empty, singleton_union,
    singleton_union, singleton_union] at h
  linear_combination h

private lemma quadratic_table [Finite ι] (T : Finset ι → R)
    (h : ∀ i j (V : Finset ι), i ≠ j → i ∉ V → j ∉ V →
      T (insert i (insert j V)) - T (insert i V) - T (insert j V) + T V =
        T {i, j} - T {i} - T {j} + T ∅) :
    ∃ P : MvPolynomial ι R, P.totalDegree ≤ 2 ∧ ∀ V, eval (pt V) P = T V := by
  obtain ⟨P, hd, he, _⟩ := interpolate_low 2 T
  refine ⟨P, hd, fun V => ?_⟩
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases hc : V.card ≤ 2
    · exact he V hc
    obtain ⟨i, j, hi, hj, hij⟩ := one_lt_card_iff.mp (show 1 < V.card by omega)
    let W := (V.erase i).erase j
    have hwi : i ∉ W := by simp [W]
    have hwj : j ∉ W := notMem_erase _ _
    have hv : insert i (insert j W) = V := by
      rw [show insert j W = V.erase i from insert_erase (mem_erase.mpr ⟨hij.symm, hj⟩),
        insert_erase hi]
    have hx : insert i W ⊂ V := by
      rw [← hv, insert_comm]
      exact ssubset_insert (by simp [hij.symm, hwj])
    have hy : insert j W ⊂ V := by
      rw [← hv]
      exact ssubset_insert (by simp [hij, hwi])
    have hz : W ⊂ V := Finset.ssubset_of_subset_of_ssubset (subset_insert _ _) hy
    have heq := pair_diff hd hij hwi hwj
    rw [hv, ih _ hx, ih _ hy, ih _ hz, he {i, j} (by simp [hij]), he {i} (by simp),
      he {j} (by simp), he ∅ (by simp)] at heq
    have ht := h i j W hij hwi hwj
    rw [hv] at ht
    linear_combination heq - ht

private lemma quadratic_shift {P : MvPolynomial ι R} (hd : P.totalDegree ≤ 2)
    (A : Finset ι) :
    ∃ p : ι → R, ∀ V, Disjoint A V →
      eval (pt (A ∪ V)) P = eval (pt V) P +
        (eval (pt A) P - eval (pt (∅ : Finset ι)) P) + ∑ i ∈ V, p i := by
  let Q := shift (pt A) P - P
  refine ⟨fun i => eval (pt {i}) Q - eval (pt (∅ : Finset ι)) Q, fun V hv => ?_⟩
  have h := eval_affine ((totalDegree_shift_sub_le (pt A) P).trans (by omega)) V
  rw [eval_diff hv, eval_diff (disjoint_empty_right _), union_empty] at h
  unfold Q
  simp only [eval_diff (disjoint_empty_right _), union_empty]
  linear_combination h

/-- A ternary zero of a normalized quadratic gives a linear shift p. On its
nonempty disjoint kernel inputs the quartic indicator of ternary zeros must
vanish, since a second value of three would sum to zero modulo six. -/
theorem exists_quartic_indicator_of_weakOR_mod6_deg_two (P : MvPolynomial ι (ZMod 6))
    (hd : P.totalDegree ≤ 2) (hw : WeaklyRepresentsOR P) (A : Finset ι)
    (ha : eval (fun i => if i ∈ A then 1 else 0) P = eval (fun _ => 0) P + 3) :
    ∃ (p : ι → ZMod 6) (H : MvPolynomial ι (ZMod 3)), H.totalDegree ≤ 4 ∧
      let f (V : Finset ι) := eval (fun i => if i ∈ V then 1 else 0) P - eval (fun _ => 0) P
      (∀ V, eval (fun i => if i ∈ V then 1 else 0) H = 1 - (ZMod.cast (f V) : ZMod 3) ^ 2) ∧
      ∀ V, Disjoint A V →
        f (A ∪ V) = f V + 3 + ∑ i ∈ V, p i ∧
        (V.Nonempty → ∑ i ∈ V, p i = 0 → eval (fun i => if i ∈ V then 1 else 0) H = 0) := by
  rw [← pt_eq] at ha
  simp only [← pt_eq]
  obtain ⟨p, hp⟩ := quadratic_shift hd A
  let φ := ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)
  let F := map φ (P - C (eval (fun _ => 0) P))
  have hf : F.totalDegree ≤ 2 :=
    (totalDegree_map_le _ _).trans ((totalDegree_sub_C_le _ _).trans hd)
  have he (V : Finset ι) : eval (pt V) (1 - F ^ 2) =
      1 - (ZMod.cast (eval (pt V) P - eval (fun _ => 0) P) : ZMod 3) ^ 2 := by
    unfold F φ
    rw [eval_sub, map_one, map_pow, eval_map_castHom, eval_sub, eval_C, ZMod.castHom_apply]
  refine ⟨p, 1 - F ^ 2, by total_degree, he, fun V hv => ?_⟩
  have hs := hp V hv
  rw [ha, pt_empty, add_sub_cancel_left] at hs
  refine ⟨by rw [hs]; abel, fun hn hz => ?_⟩
  have h1 := hw V hn.ne_empty
  have h2 := hw (A ∪ V) (hn.mono subset_union_right).ne_empty
  rw [← pt_eq] at h1 h2
  rw [hs, hz, add_zero] at h2
  rw [he]
  exact (by decide : ∀ x y : ZMod 6, x ≠ y → x + 3 ≠ y →
    1 - (ZMod.cast (x - y) : ZMod 3) ^ 2 = 0) _ _ h1 h2

private lemma add_endpoint (b : Bool) (U : Finset Bool) (V : Finset ι) :
    (insert b U).disjSum V = insert (Sum.inl b) (U.disjSum V) := by
  ext i
  cases i <;> simp

/-- On the endpoint face the difference from the tail is affine. -/
private lemma face_diff {P : MvPolynomial (Bool ⊕ ι) (ZMod 6)} (hd : P.totalDegree ≤ 2)
    (b : Bool) :
    ∃ l : ι → ZMod 6, ∀ V : Finset ι,
      eval (pt (({b} : Finset Bool).disjSum V)) P =
        eval (pt ((∅ : Finset Bool).disjSum V)) P +
        (eval (pt {Sum.inl b}) P - eval (pt (∅ : Finset (Bool ⊕ ι))) P) + ∑ i ∈ V, l i := by
  obtain ⟨p, hp⟩ := quadratic_shift hd {Sum.inl b}
  refine ⟨fun i => p (.inr i), fun V => ?_⟩
  have h := hp ((∅ : Finset Bool).disjSum V) (by simp)
  have he := add_endpoint b ∅ V
  rw [insert_empty_eq] at he
  rw [he]
  simpa [sum_map] using h

private abbrev face (P : MvPolynomial (Bool ⊕ ι) (ZMod 6))
    (U : Finset Bool) (V : Finset ι) := eval (pt (U.disjSum V)) P

private lemma face_sum {P : MvPolynomial (Bool ⊕ ι) (ZMod 6)}
    (hd : P.totalDegree ≤ 2) (V : Finset ι) :
    face P {false, true} V - face P {false} V - face P {true} V + face P ∅ V =
      face P {false, true} ∅ - face P {false} ∅ - face P {true} ∅ + face P ∅ ∅ := by
  have h (b : Bool) (S : Finset ι) := add_endpoint b ∅ S
  simp only [insert_empty_eq] at h
  simpa only [face, add_endpoint false {true}, h, empty_disjSum, map_empty, insert_empty_eq] using
    pair_diff hd (i := Sum.inl false) (j := Sum.inl true)
      (V := (∅ : Finset Bool).disjSum V) (by simp) (by simp) (by simp)

/-- Realize the four compatible faces by adding a single cross term. -/
private lemma assemble_faces [Finite ι] (Q : MvPolynomial ι (ZMod 6))
    (hd : Q.totalDegree ≤ 2) (a b c : ZMod 6) (p l : ι → ZMod 6) :
    ∃ P : MvPolynomial (Bool ⊕ ι) (ZMod 6), P.totalDegree ≤ 2 ∧
      ∀ V, face P ∅ V = eval (pt V) Q ∧
        face P {false} V = eval (pt V) Q + a + ∑ i ∈ V, l i ∧
        face P {true} V = eval (pt V) Q + b + ∑ i ∈ V, (p i - l i) ∧
        face P {false, true} V = eval (pt V) Q + c + ∑ i ∈ V, p i := by
  let := Fintype.ofFinite ι
  let L (f : ι → ZMod 6) : MvPolynomial (Bool ⊕ ι) (ZMod 6) :=
    ∑ i, C (f i) * X (.inr i)
  have hl (f) : (L f).totalDegree ≤ 1 := by
    refine totalDegree_finsetSum_le fun i _ => ?_
    total_degree
  have he (U : Finset Bool) (V : Finset ι) (f) :
      eval (pt (U.disjSum V)) (L f) = ∑ i ∈ V, f i := by
    simp [L, map_sum, pt, bitVal]
  have hg (U : Finset Bool) (V : Finset ι) :
      eval (pt (U.disjSum V)) (rename Sum.inr Q) = eval (pt V) Q := by
    rw [eval_rename, pt_sum]
    rfl
  let x : MvPolynomial (Bool ⊕ ι) (ZMod 6) := X (.inl false)
  let y : MvPolynomial (Bool ⊕ ι) (ZMod 6) := X (.inl true)
  refine ⟨rename Sum.inr Q + x * (C a + L l) + y * (C b + L (p - l)) +
    C (c - a - b) * x * y, ?_, fun V => ?_⟩
  · have := (totalDegree_rename_le (Sum.inr (α := Bool)) Q).trans hd
    have := hl l
    have := hl (p - l)
    unfold x y
    total_degree
  simp only [face, x, y, map_add, map_mul, eval_C, eval_X, he, hg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pt, bitVal] <;> ring

private lemma face_ne_zero {P : MvPolynomial (Bool ⊕ ι) (ZMod 6)}
    (h0 : face P ∅ ∅ = 0) :
    WeaklyRepresentsOR P ↔
      ∀ (U : Finset Bool) (V : Finset ι), U.disjSum V ≠ ∅ → face P U V ≠ 0 := by
  simp only [face, empty_disjSum, map_empty, pt_empty] at h0
  simp only [WeaklyRepresentsOR, ← pt_eq, h0]
  refine ⟨fun h U V => h _, fun h V hv => ?_⟩
  have he := h V.toLeft V.toRight
  rw [face, toLeft_disjSum_toRight] at he
  exact he hv

private lemma endpoint_shifts {P : MvPolynomial (Bool ⊕ ι) (ZMod 6)}
    (hd : P.totalDegree ≤ 2) (hw : WeaklyRepresentsOR P)
    {T : Finset ι → ZMod 6} {a b c : ZMod 6} {p : ι → ZMod 6}
    (h0 : T ∅ = 0) (ha : face P {false} ∅ = a) (hb : face P {true} ∅ = b)
    (ht : ∀ V, face P ∅ V = T V ∧ face P {false, true} V = T V + c + ∑ i ∈ V, p i) :
    ∃ l : ι → ZMod 6, ∀ V : Finset ι,
      T V + a + ∑ i ∈ V, l i ≠ 0 ∧ T V + b + ∑ i ∈ V, (p i - l i) ≠ 0 := by
  have hz := (ht ∅).1.trans h0
  have hn := (face_ne_zero hz).mp hw
  obtain ⟨l, hl⟩ := face_diff hd false
  have hA : eval (pt {Sum.inl false}) P = a := by simpa [face] using ha
  have hZ : eval (pt (∅ : Finset (Bool ⊕ ι))) P = 0 := by simpa [face] using hz
  refine ⟨l, fun V => ?_⟩
  have he : face P {false} V = T V + a + ∑ i ∈ V, l i := by
    rw [← (ht V).1, face, face, hl, hA, hZ, sub_zero]
  have hf : face P {true} V = T V + b + ∑ i ∈ V, (p i - l i) := by
    have h := face_sum hd V
    rw [(ht V).2, he, (ht V).1, (ht ∅).2, ha, hb, h0, hz, sum_empty] at h
    rw [sum_sub_distrib]
    linear_combination -h
  rw [← he, ← hf]
  exact ⟨hn _ _ (by simp), hn _ _ (by simp)⟩

/-- Exact criterion for splitting a contracted pair with value c and linear
shift p. The empty and double faces are prescribed, as are the endpoint
constants a and b. After quadratic interpolation only one linear part l
is free. The other is p − l. For a ternary zero pair take c = 3. -/
theorem exists_weakOR_mod6_deg_two_lift_iff [Finite ι] (T : Finset ι → ZMod 6)
    (h0 : T ∅ = 0) (a b c : ZMod 6) (p : ι → ZMod 6) :
    (∃ P : MvPolynomial (Bool ⊕ ι) (ZMod 6), P.totalDegree ≤ 2 ∧ WeaklyRepresentsOR P ∧
      let f (U : Finset Bool) (V : Finset ι) := eval (Sum.elim
        (fun i => if i ∈ U then 1 else 0) (fun j => if j ∈ V then 1 else 0)) P
      f {false} ∅ = a ∧ f {true} ∅ = b ∧
      ∀ V, f ∅ V = T V ∧ f {false, true} V = T V + c + ∑ i ∈ V, p i) ↔
    (∀ i j (V : Finset ι), i ≠ j → i ∉ V → j ∉ V →
      T (insert i (insert j V)) - T (insert i V) - T (insert j V) + T V =
        T {i, j} - T {i} - T {j} + T ∅) ∧
    (∀ V, V ≠ ∅ → T V ≠ 0) ∧ (∀ V, T V + c + ∑ i ∈ V, p i ≠ 0) ∧
    ∃ l : ι → ZMod 6, ∀ V : Finset ι,
      T V + a + ∑ i ∈ V, l i ≠ 0 ∧ T V + b + ∑ i ∈ V, (p i - l i) ≠ 0 := by
  simp only [← pt_eq, ← pt_sum]
  constructor
  · rintro ⟨P, hd, hw, ha, hb, ht⟩
    have hn := (face_ne_zero (P := P) ((ht ∅).1.trans h0)).mp hw
    refine ⟨?_, fun V hv => (ht V).1 ▸ hn ∅ V (by simp [hv]),
      fun V => (ht V).2 ▸ hn {false, true} V (by simp), endpoint_shifts hd hw h0 ha hb ht⟩
    intro i j V hij hi hj
    have he (W) := (ht W).1
    simp only [← he, empty_disjSum, map_insert, map_empty, map_singleton]
    exact pair_diff hd (by simpa) (by simpa) (by simpa)
  rintro ⟨h, hn, hc, l, hl⟩
  obtain ⟨Q, hq, he⟩ := quadratic_table T h
  obtain ⟨P, hd, hp⟩ := assemble_faces Q hq a b c p l
  simp only [he] at hp
  refine ⟨P, hd, ?_, ?_, ?_, fun V => ⟨(hp V).1, (hp V).2.2.2⟩⟩
  · apply (face_ne_zero ((hp ∅).1.trans h0)).mpr
    intro U V hv
    rcases (by decide : ∀ W : Finset Bool,
        W = ∅ ∨ W = {false} ∨ W = {true} ∨ W = {false, true}) U with rfl | rfl | rfl | rfl
    · rw [(hp V).1]
      exact hn V (by simpa using hv)
    · rw [(hp V).2.1]
      exact (hl V).1
    · rw [(hp V).2.2.1]
      exact (hl V).2
    · rw [(hp V).2.2.2]
      exact hc V
  · simpa only [h0, sum_empty, zero_add, add_zero, face] using (hp ∅).2.1
  · simpa only [h0, sum_empty, zero_add, add_zero, face] using (hp ∅).2.2.1

end Cslib.Circuits.Boolean.Mod6
