/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Computability.QueryComplexity.Midrijanis
import CslibFrontier.Foundations.BooleanAnalysis.CoordinateOperators
import CslibFrontier.Foundations.BooleanAnalysis.RestrictionDegree

/-!
# A local degree bound for nested Boolean functions

A family `F` is nested when `a ≤ b` implies `F a x ≤ F b x` at every input `x`. The local degree
of a coordinate `i` is the largest size of a Fourier support containing it in any member of `F`.
Give a relevant coordinate of local degree `k` weight `2 ^ (-k)` and an irrelevant one weight zero.
The sum of the weights is at most `20`, independently of the number of inputs and family members.

This original extension uses the restriction method of [Wellens2022], §3.3. Fixing one bit
preserves or increases the weight of each other coordinate on average. Choose a largest Fourier
support of size `d` and fix its bits so the total weight outside the support does not decrease.
The weight charged for these bits is at most `d / 2 ^ d`.

The indicator of the fibre at an input tests whether all family members retain their values.
Nesting makes this indicator the difference of two members, allowing the constants zero and one.
Thus it has degree at most `d`, and its block sensitivity at that input is at most `2 * d ^ 2`.
By the maximal support argument of [Midrijanis2004], fixing the chosen support lowers this
block sensitivity bound by one. Since the charges `d / 2 ^ d` are non-decreasing as `d` falls to
one, the worst case spends `2 * d ^ 2 - 2 * (d - 1) ^ 2` blocks at each degree. The budget below
sums these charges in closed form.

## Main definitions

* `Cslib.QueryComplexity.supportsAt` collects a family's Fourier supports containing a coordinate.

## Main results

* `Cslib.QueryComplexity.supportsAt_nonempty_iff` characterizes relevance by Fourier support.
* `Cslib.QueryComplexity.sum_inv_two_pow_le_of_nested` bounds the sum of the weights by `20`,
  even when the exponents are arbitrary upper bounds on the local degrees.

## References

* [Midrijanis2004], Lemma 3.
* [NisanSzegedy1994], the quadratic bound on block sensitivity.
* [Wellens2022], §3.3.
-/

public section

namespace Cslib

open Finset BitString

namespace QueryComplexity

variable {n : ℕ} {α : Type*}

open scoped Classical in
/-- Fourier supports containing `i` that occur in any member of the Boolean family `F`. -/
noncomputable def supportsAt (F : α → BooleanFunction n) (i : Fin n) :
    Finset (Finset (Fin n)) :=
  {S | i ∈ S ∧ ∃ a, fourierCoeff (fun x => bitVal ℝ (F a x)) S ≠ 0}

/-- Membership in the family of Fourier supports at a coordinate. -/
@[simp] theorem mem_supportsAt {F : α → BooleanFunction n} {i : Fin n} {S : Finset (Fin n)} :
    S ∈ supportsAt F i ↔ i ∈ S ∧ ∃ a, fourierCoeff (fun x => bitVal ℝ (F a x)) S ≠ 0 := by
  simp [supportsAt]

/-- A coordinate lies in a support exactly when flipping it can change a family member. -/
theorem supportsAt_nonempty_iff (F : α → BooleanFunction n) (i : Fin n) :
    (supportsAt F i).Nonempty ↔ ∃ a x, F a (Function.update x i (!x i)) ≠ F a x := by
  simp only [Finset.Nonempty, mem_supportsAt, ← exists_and_left,
    exists_comm (α := Finset (Fin n)), exists_mem_fourierCoeff_ne_zero_iff]
  exact exists_congr fun a => exists_congr fun x => by
    cases F a (Function.update x i (!x i)) <;> cases F a x <;> simp

private noncomputable def weightAt (F : α → BooleanFunction n) (i : Fin n) : ℝ :=
  if (supportsAt F i).Nonempty then (2 : ℝ)⁻¹ ^ (supportsAt F i).sup card else 0

private theorem weightAt_nonneg (F : α → BooleanFunction n) (i : Fin n) : 0 ≤ weightAt F i :=
  ite_nonneg (by positivity) le_rfl

/-- A surviving coordinate doubles its weight if the opposite bit value makes it irrelevant. -/
private theorem weightAt_le_update (F : α → BooleanFunction n) (i j : Fin n) (b : Bool)
    (hb : (supportsAt (fun a x => F a (Function.update x j b)) i).Nonempty) :
    weightAt F i ≤ weightAt (fun a x => F a (Function.update x j b)) i ∧
      (¬(supportsAt (fun a x => F a (Function.update x j (!b))) i).Nonempty →
        2 * weightAt F i ≤ weightAt (fun a x => F a (Function.update x j b)) i) := by
  obtain ⟨S, hs, he⟩ := exists_mem_eq_sup _ hb card
  obtain ⟨hi, a, hS⟩ := mem_supportsAt.mp hs
  let f : BitString n → ℝ := fun x => bitVal ℝ (F a x)
  have hfc (c : Bool) : fourierCoeff (fun x => f (Function.update x j c)) S =
      if j ∈ S then 0 else fourierCoeff f S + signVal c * fourierCoeff f (insert j S) := by
    rw [show (fun x => f (Function.update x j c)) =
          fun x => coordExpect j f x + signVal c * derivative j f x from funext fun x => by
        cases c <;> simp only [coordExpect, derivative, signVal_false, signVal_true] <;> ring,
      fourierCoeff_add, fourierCoeff_const_mul, fourierCoeff_coordExpect, fourierCoeff_derivative]
    split_ifs <;> ring
  have hj : j ∉ S := fun hjS => hS (by simpa [f, hjS] using hfc b)
  simp only [hj, ↓reduceIte] at hfc
  by_cases hins : fourierCoeff f (insert j S) = 0
  · have hfb : fourierCoeff f S ≠ 0 := fun h0 => hS (by simpa [h0, hins] using hfc b)
    have hu : S ∈ supportsAt F i := mem_supportsAt.mpr ⟨hi, a, hfb⟩
    exact ⟨by
      simpa only [weightAt, ite_eq_left hb,
        ite_eq_left (show (supportsAt F i).Nonempty from ⟨S, hu⟩), he] using
        pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (le_sup (f := card) hu),
      fun hn => (hn ⟨S, mem_supportsAt.mpr ⟨hi, a, fun h0 =>
        hfb (by simpa [hins] using (hfc (!b)).symm.trans h0)⟩⟩).elim⟩
  · have hu : insert j S ∈ supportsAt F i := mem_supportsAt.mpr ⟨mem_insert_of_mem hi, a, hins⟩
    have h2 : 2 * weightAt F i ≤ weightAt (fun a x => F a (Function.update x j b)) i := by
      simp only [weightAt, ite_eq_left hb,
        ite_eq_left (show (supportsAt F i).Nonempty from ⟨insert j S, hu⟩), he]
      linarith [pow_succ (2 : ℝ)⁻¹ #S ▸ pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num) (card_insert_of_notMem hj ▸ le_sup (f := card) hu)]
    exact ⟨by linarith [weightAt_nonneg F i], fun _ => h2⟩

private theorem weightAt_le_branches (F : α → BooleanFunction n) {i j : Fin n} (hij : i ≠ j) :
    2 * weightAt F i ≤ weightAt (fun a x => F a (Function.update x j false)) i +
      weightAt (fun a x => F a (Function.update x j true)) i := by
  by_cases hi : (supportsAt F i).Nonempty
  · obtain ⟨a, x, hx⟩ := (supportsAt_nonempty_iff F i).mp hi
    have hb : (supportsAt (fun a y => F a (Function.update y j (x j))) i).Nonempty :=
      (supportsAt_nonempty_iff _ _).mpr ⟨a, x, by
        simpa only [Function.update_comm hij, Function.update_eq_self] using hx⟩
    suffices 2 * weightAt F i ≤ weightAt (fun a y => F a (Function.update y j (x j))) i +
        weightAt (fun a y => F a (Function.update y j (!x j))) i by
      cases hx' : x j <;> simpa only [hx', Bool.not_true, Bool.not_false, add_comm] using this
    by_cases hc : (supportsAt (fun a y => F a (Function.update y j (!x j))) i).Nonempty
    · linarith [(weightAt_le_update F i j (x j) hb).1, (weightAt_le_update F i j (!x j) hc).1]
    · linarith [(weightAt_le_update F i j (x j) hb).2 hc,
        weightAt_nonneg (fun a y => F a (Function.update y j (!x j))) i]
  · simp only [weightAt, ite_eq_right hi, mul_zero]
    exact add_nonneg (weightAt_nonneg _ _) (weightAt_nonneg _ _)

/-- Choose the fixed bits one by one, preserving the total weight on `s`. -/
private theorem exists_restriction_le_sum_weightAt (F : α → BooleanFunction n)
    (s T : Finset (Fin n)) (h : Disjoint s T) :
    ∃ z : BitString n, ∑ i ∈ s, weightAt F i ≤
      ∑ i ∈ s, weightAt (fun a x => F a (T.piecewise z x)) i := by
  induction T using Finset.induction_on generalizing F with
  | empty => exact ⟨fun _ => false, by simp⟩
  | @insert j T hj ih =>
    rw [disjoint_insert_right] at h
    obtain ⟨b, hb⟩ : ∃ b : Bool, ∑ i ∈ s, weightAt F i ≤
        ∑ i ∈ s, weightAt (fun a x => F a (Function.update x j b)) i := by
      have hw := sum_le_sum (s := s) fun i hi =>
        weightAt_le_branches F (ne_of_mem_of_not_mem hi h.1)
      rw [← mul_sum, sum_add_distrib] at hw
      by_contra! hn
      linarith [hn false, hn true]
    obtain ⟨z, hz⟩ := ih (fun a x => F a (Function.update x j b)) h.2
    exact ⟨Function.update z j b, (hb.trans hz).trans_eq <| by
      simp only [piecewise_insert, Function.update_self,
        T.piecewise_congr (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hj) _ _)
          fun _ _ => rfl]⟩

open scoped Classical in
private noncomputable def fibre (F : α → BooleanFunction n) (x : BitString n) : BooleanFunction n :=
  fun y => decide (∀ a, F a y = F a x)

section

variable [LinearOrder α]

private theorem degree_fibre_le {F : α → BooleanFunction n} (hF : Monotone F) {d : ℕ}
    (hd : ∀ a, degree (F a) ≤ d) (x : BitString n) :
    degree (fibre F x) ≤ d := by
  classical
  obtain ⟨f, hf, hT⟩ : ∃ f : BooleanFunction n,
      (fun y => bitVal ℝ (f y)) ∈ lowDegree ℝ (Fin n) d ∧
        ∀ y, f y = true ↔ ∀ a, F a x = true → F a y = true :=
    if h : ∃ a, F a x = true then
      let ⟨a, ha, hmin⟩ := exists_minimalFor_of_wellFoundedLT _ F h
      ⟨F a, degree_le_iff_mem_lowDegree.mp (hd a), fun y =>
        ⟨fun hya b hb => Bool.le_iff_imp.mp (((le_total a b).elim (hF ·) (hmin hb <| hF ·)) y) hya,
          (· a ha)⟩⟩
    else ⟨fun _ => true, const_mem_lowDegree d _, fun _ => by simp_all⟩
  obtain ⟨g, hg, hZ⟩ : ∃ g : BooleanFunction n,
      (fun y => bitVal ℝ (g y)) ∈ lowDegree ℝ (Fin n) d ∧
        ∀ y, g y = true ↔ ∃ b, F b x = false ∧ F b y = true :=
    if h : ∃ a, F a x = false then
      let ⟨a, ha, hmax⟩ := exists_maximalFor_of_wellFoundedGT _ F h
      ⟨F a, degree_le_iff_mem_lowDegree.mp (hd a), fun y =>
        ⟨fun hya => ⟨a, ha, hya⟩, fun ⟨b, hb, hyb⟩ =>
          Bool.le_iff_imp.mp (((le_total b a).elim (hF ·) (hmax hb <| hF ·)) y) hyb⟩⟩
    else ⟨fun _ => false, const_mem_lowDegree d _, fun _ => by simp_all⟩
  rw [degree_le_iff_mem_lowDegree]
  convert Submodule.sub_mem _ hf hg using 1
  funext y
  have hgf : g y = true → f y = true := fun hgy => (hT y).2 fun a hax =>
    let ⟨b, hbx, hby⟩ := (hZ y).1 hgy
    Bool.le_iff_imp.mp (hF ((le_total b a).resolve_right fun hab =>
      absurd (hF hab x) (by simp [hax, hbx])) y) hby
  have heq : fibre F x y = true ↔ f y = true ∧ g y = false := by
    simp only [fibre, decide_eq_true_eq, hT, ← Bool.not_eq_true, hZ, not_exists, not_and]
    exact ⟨fun h => ⟨fun a ha => (h a).trans ha, fun a ha hya => by simp [h a, ha] at hya⟩,
      fun ⟨ht, hf⟩ a => by cases ha : F a x <;> cases hya : F a y <;> simp_all⟩
  simp only [Pi.sub_apply]
  cases hf' : f y <;> cases hg' : g y <;> cases hh : fibre F x y <;>
    simp [hf', hg', hh] at heq hgf ⊢

/-- The cumulative charge up to degree `d`, less the charge of the `2 * d ^ 2 - b` blocks
already spent at degree `d`. The omitted tail is `(4 * d ^ 2 + 14 * d + 20) / 2 ^ d`. -/
private noncomputable def budget (d b : ℕ) : ℝ :=
  20 - (4 * (d : ℝ) ^ 2 + 14 * d + 20 + (2 * (d : ℝ) ^ 2 - b) * d) * 2⁻¹ ^ d

private theorem budget_degree_succ (d b c : ℕ) (hbc : c ≤ b) (hc : c ≤ 2 * d ^ 2) :
    budget d c ≤ budget (d + 1) b := by
  rw [← sub_nonneg, show budget (d + 1) b - budget d c =
      ((2 * (d : ℝ) ^ 2 - c) * (d - 1) + (b - (c : ℝ)) * (d + 1)) * (2 : ℝ)⁻¹ ^ (d + 1) by
    simp only [budget, pow_succ, Nat.cast_add, Nat.cast_one]
    ring]
  have hbc' : (0 : ℝ) ≤ b - c := sub_nonneg.mpr (by exact_mod_cast hbc)
  cases d with
  | zero => exact mul_nonneg (by simp [Nat.le_zero.mp hc]) (by positivity)
  | succ d =>
    have hc' : (0 : ℝ) ≤ 2 * ((d + 1 : ℕ) : ℝ) ^ 2 - c := sub_nonneg.mpr (by exact_mod_cast hc)
    have hd' : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) - 1 := by simp
    positivity

private theorem blockSensitivityAt_fibre_le {F : α → BooleanFunction n} (hF : Monotone F) {d : ℕ}
    (hd : ∀ a, degree (F a) ≤ d) (x : BitString n) :
    blockSensitivityAt (fibre F x) x ≤ 2 * d ^ 2 :=
  (blockSensitivityAt_le_blockSensitivity _ _).trans <|
    (blockSensitivity_le_two_mul_degree_sq _).trans <|
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (degree_fibre_le hF hd x) _)

private theorem sum_weightAt_le_budget (d b : ℕ) (F : α → BooleanFunction n)
    (hF : Monotone F) (hd : ∀ a, degree (F a) ≤ d)
    (hb : ∀ x, blockSensitivityAt (fibre F x) x ≤ b) :
    ∑ i, weightAt F i ≤ budget d b := by
  induction d generalizing b F with
  | zero =>
    simp [weightAt, budget, fun i => show ¬(supportsAt F i).Nonempty from fun ⟨S, hS⟩ =>
      let ⟨hi, a, ha⟩ := mem_supportsAt.mp hS
      (card_pos.mpr ⟨i, hi⟩).not_ge ((card_le_totalDegree_of_fourierCoeff_ne_zero ha).trans (hd a))]
  | succ d ih =>
    induction b using Nat.strong_induction_on generalizing F with
    | ind b ihb =>
      -- A drop in degree also caps the remaining number of blocks.
      by_cases hl : ∀ a, degree (F a) ≤ d
      · exact (ih (min b (2 * d ^ 2)) F hF hl fun x => le_min (hb x)
          (blockSensitivityAt_fibre_le hF hl x)).trans
            (budget_degree_succ _ _ _ (min_le_left ..) (min_le_right ..))
      obtain ⟨a, ha⟩ := not_forall.mp hl
      obtain ⟨S, hcard, hs⟩ := exists_card_eq_totalDegree_fourierCoeff_ne_zero
        (f := fun x => bitVal ℝ (F a x)) (show degree (F a) ≠ 0 by omega)
      have he : #S = d + 1 := hcard.trans (le_antisymm (hd a) (Nat.lt_of_not_le ha))
      -- Charge the variables of a maximum support and preserve all remaining weight.
      obtain ⟨z, hz⟩ := exists_restriction_le_sum_weightAt F (univ \ S) S sdiff_disjoint
      let G : α → BooleanFunction n := fun a x => F a (S.piecewise z x)
      have hdec (x) : blockSensitivityAt (fibre G x) x + 1 ≤ b :=
        let ⟨B, hB, hsens⟩ := exists_isSensitiveBlock_subset_of_fourierCoeff_maximal (f := F a)
          (card_pos.mp (by omega)) hs (fun T ht => fourierCoeff_eq_zero_of_mem_lowDegree
            (degree_le_iff_mem_lowDegree.mp (hd a)) (he.symm.trans_lt (card_lt_card ht)))
          (S.piecewise z x)
        (blockSensitivityAt_comp_piecewise_add_one_le (f := fibre F (S.piecewise z x))
          z x hB fun h' => hsens ((by simpa [fibre] using h' : ∀ c, F c _ = F c _) a)).trans (hb _)
      cases b with
      | zero => exact absurd (hdec z) (by omega)
      | succ b =>
        have hw : ∑ i ∈ S, weightAt F i ≤ ((d + 1 : ℕ) : ℝ) * 2⁻¹ ^ (d + 1) := by
          rw [← he, ← nsmul_eq_mul]
          exact sum_le_card_nsmul _ _ _ fun i hi => by
            have hi' : S ∈ supportsAt F i := mem_supportsAt.mpr ⟨hi, a, hs⟩
            simpa only [weightAt, ite_eq_left (show (supportsAt F i).Nonempty from ⟨S, hi'⟩)] using
              pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (le_sup hi')
        rw [← sum_sdiff (subset_univ S)]
        refine (add_le_add (hz.trans <| (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
          weightAt_nonneg G _).trans <| ihb b (Nat.lt_succ_self b) G (fun _ _ h _ => hF h _)
            (fun a => degree_le_iff_mem_lowDegree.mpr <|
              piecewise_mem_lowDegree (degree_le_iff_mem_lowDegree.mp (hd a)) S z)
            fun x => Nat.le_of_succ_le_succ (hdec x)) hw).trans_eq ?_
        simp only [budget, Nat.cast_add, Nat.cast_one]
        ring

end

/-- For a nested family of Boolean functions, the sum of `2 ^ (-q i)` over relevant coordinates
is at most `20` whenever `q i` bounds the size of each Fourier support containing `i` in any
member. This is an original extension of the Boolean restriction argument. -/
theorem sum_inv_two_pow_le_of_nested [LinearOrder α] (F : α → BooleanFunction n) (hF : Monotone F)
    (s : Finset (Fin n)) (q : Fin n → ℕ)
    (hr : ∀ i ∈ s, ∃ a x, F a (Function.update x i (!x i)) ≠ F a x)
    (hq : ∀ i ∈ s, ∀ a, ∀ S : Finset (Fin n), i ∈ S →
      fourierCoeff (fun x => bitVal ℝ (F a x)) S ≠ 0 → #S ≤ q i) :
    ∑ i ∈ s, (2 : ℝ)⁻¹ ^ q i ≤ 20 := by
  refine ((sum_le_sum fun i hi => by
    simpa only [weightAt, ite_eq_left ((supportsAt_nonempty_iff F i).mpr (hr i hi))] using
      pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
        (Finset.sup_le fun S hS => (mem_supportsAt.mp hS).elim fun hiS ⟨a, ha⟩ =>
          hq i hi a S hiS ha)).trans <|
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => weightAt_nonneg F i).trans <|
      sum_weightAt_le_budget n _ F hF (fun _ => degree_le_card _)
        (blockSensitivityAt_fibre_le hF fun _ => degree_le_card _)).trans ?_
  simp only [budget, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, sub_self, zero_mul, add_zero]
  exact sub_le_self _ (by positivity)

end QueryComplexity

end Cslib
