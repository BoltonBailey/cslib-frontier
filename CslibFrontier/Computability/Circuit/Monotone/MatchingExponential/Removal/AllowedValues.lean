/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Lifting.Tables
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.Property
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.Halfway
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.OneBit
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ExpectCalculus
import CslibFrontier.Probability.PMF.Variance

/-!
# Removal for tables of allowed values

The variable that lies halfway between an entry `x` and its set `y` of allowed values is one of the
two sets `y` and `{x}`, as
a coin decides. A fair coin would give `α = β = 1/2` in the removal lemma. A small bias makes their
sum less than 1.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open Cslib.Probability unitInterval

namespace Removal

variable {W : Type}

/-- The set that allows only the value `x`. -/
private def exactly : Option W → Allowed W
  | none => .empty
  | some w => .only w

/-- The halfway variable is `y` with probability `1/2` if `x = ⊥`, and with probability `p` if not.
Otherwise it is `{x}`. -/
private def setOrValue (y : Allowed W) (x : Option W) : PMF (Allowed W) :=
  (PMF.coin (if x.isSome then bias else half)).map fun heads => if heads then y else exactly x

/-- The halfway variable determines `x` if it has one element, and `y` if it has two. -/
private theorem setOrValue_determines (z : Allowed W) :
    (∃ x₀, ∀ y x, x ∈ y.sample.support → z ∈ (setOrValue y x).support → x = x₀) ∨
      ∀ y x, z ∈ (setOrValue y x).support → y = z := by
  have cases {y x} (h : z ∈ (setOrValue y x).support) : y = z ∨ exactly x = z := by
    obtain ⟨_ | _, -, same⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    exacts [.inr same, .inl same]
  have single (x₀ : Option W) (hz : z = exactly x₀) (y : Allowed W) (x) (hx : x ∈ y.sample.support)
      (h : z ∈ (setOrValue y x).support) : x = x₀ := by
    obtain rfl | same := hz ▸ cases h
    · cases x₀ <;> simpa [exactly, Allowed.sample] using hx
    · cases x₀ <;> cases x <;> cases same <;> rfl
  match z with
  | .empty => exact .inl ⟨none, single _ rfl⟩
  | .only w => exact .inl ⟨some w, single _ rfl⟩
  | .either w => exact .inr fun y x h => (cases h).resolve_right (by cases x <;> simp [exactly])

variable [Fintype W] [Nonempty W]

/-- The law of the set of allowed values, given the entry. -/
private def allowedGiven : Option W → PMF (Allowed W)
  | none => (PMF.uniformOfFintype W).bind fun w =>
      (PMF.uniformOfFintype Bool).map fun b : Bool => if b then .either w else .empty
  | some w => (PMF.uniformOfFintype Bool).map fun b : Bool => if b then .either w else .only w

private theorem isReverse_allowedGiven : IsReverse (allowedLaw W) Allowed.sample allowedGiven := by
  have mean (φ : Allowed W → ℝ) :
      PMF.expect (allowedLaw W) φ = PMF.expect (PMF.uniformOfFintype W) fun w =>
          (φ .empty + φ (.only w) + φ (.either w) + φ (.either w)) / 4 := by
    rw [allowedLaw]
    refine (PMF.sum_bind_mul _ _ φ).trans (Finset.sum_congr rfl fun w _ =>
      congrArg ((PMF.uniformOfFintype W w).toReal * ·) ((PMF.sum_map_mul _ _ φ).trans ?_))
    rw [← PMF.expect, PMF.expect_uniformOfFintype, Fintype.expect_eq_sum_div_card]
    simp [Fin.sum_univ_succ, add_assoc]
  simp only [PMF.expect] at mean
  refine PMF.ext_of_expect_eq fun φ => ?_
  -- Draw the allowed values and their entries, then the fair bits that choose the entries.
  simp only [joint, PMF.expect, PMF.sum_bind_mul, PMF.sum_map_mul, mean, Allowed.sample,
    PMF.sum_pure_toReal_mul (Finset.mem_univ _), Prod.swap]
  simp only [← PMF.expect.eq_1, PMF.expect_uniformOfFintype_bool, ↓reduceIte, Bool.false_eq_true]
  -- The reverse kernel at each entry.
  simp only [allowedGiven, PMF.expect, PMF.sum_bind_mul, PMF.sum_map_mul]
  simp only [← PMF.expect.eq_1, PMF.expect_uniformOfFintype_bool, ↓reduceIte, Bool.false_eq_true,
    div_eq_mul_inv, PMF.expect_mul_const, PMF.expect_add, PMF.expect_const]
  ring

/-- Given `x`, the halfway variable reveals at most half of the information about `y`. -/
private theorem contracts_given_value (x : Option W) :
    Contracts (allowedGiven x) (setOrValue · x) (1 / 2) 0 :=
  match x with
  | none => by
    have erase := contracts_erase (allowedGiven (W := W) none) id .empty
    simp only [setOrValue, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      PMF.coin_eq_uniformOfFintype coe_half]
    exact erase
  | some w =>
    contracts_and_coin.map (e := fun b => if b then .either w else .only w)
      (by rintro (_ | _) (_ | _) <;> simp)
      (fun b => if b then .either w else .only w) rfl fun b => by
        cases b <;> exact (congrArg (PMF.map · _) (funext (by rintro (_ | _) <;> rfl))).trans
          (PMF.map_comp _ _ _).symm

private theorem isHalfway_setOrValue :
    IsHalfway (allowedLaw W) Allowed.sample setOrValue (1 / 2) (1 / 2 - 1 / 300) 0 where
  indep z := by
    classical
    let weight (y : Allowed W) (x : Option W) : ℝ :=
      (allowedLaw W y).toReal * (y.sample x).toReal * (setOrValue y x z).toReal
    have possible {y x} (h : weight y x ≠ 0) :
        x ∈ y.sample.support ∧ z ∈ (setOrValue y x).support :=
      ⟨(PMF.mem_support_iff _ _).2 fun h0 => h (by simp [weight, h0]),
        (PMF.mem_support_iff _ _).2 fun h0 => h (by simp [weight, h0])⟩
    obtain ⟨x₀, determined⟩ | determined := setOrValue_determines z
    · refine ⟨(weight · x₀), fun x => if x = x₀ then 1 else 0, fun y x => ?_⟩
      by_cases same : x = x₀
      · simp [same, weight]
      · simpa only [ite_eq_right same, mul_zero] using not_not.1 fun h =>
          same (determined y x (possible h).1 (possible h).2)
    · refine ⟨fun y => if y = z then 1 else 0, weight z, fun y x => ?_⟩
      by_cases same : y = z
      · simp [same, weight]
      · simpa only [ite_eq_right same, zero_mul] using not_not.1 fun h =>
          same (determined y x (possible h).2)
  given_x := ⟨_, isReverse_allowedGiven, contracts_given_value⟩
  -- Given `y`, the halfway variable reveals a little less than half of the information about `x`.
  given_y y :=
    match y with
    | .empty | .only _ => contracts_pure _ _ _
    | .either w =>
      contracts_biased_erase.map (e := fun b => if b then some w else none)
        (by rintro (_ | _) (_ | _) <;> simp)
        (fun z => z.elim (.either w) fun b => if b then .only w else .empty) rfl fun b => by
          cases b <;> exact (congrArg (PMF.map · _) (funext (by rintro (_ | _) <;> rfl))).trans
            (PMF.map_comp _ _ _).symm

end Removal

/-- **Lemma 3.6.** Tables of allowed values have the removal property, with absolute constants. -/
theorem hasRemoval_tableIn {V : Type} [Fintype V] [DecidableEq V] (L : Type) [Fintype L]
    [DecidableEq L] (W : V → Type)
    [∀ u, Fintype (W u)] [∀ u, Nonempty (W u)] :
    HasRemoval (PMF.pi fun u => PMF.pi fun _ : L => allowedLaw (W u))
      (fun y => PMF.pi fun u => tableIn (y u)) 1 (1 / 600) := by
  have halfway := Removal.IsHalfway.pi fun u =>
      Removal.IsHalfway.pi fun _ : L => Removal.isHalfway_setOrValue (W := W u)
  have removal := halfway.hasRemoval (by norm_num) (by norm_num) (by norm_num)
  rwa [mul_zero, mul_zero, zero_div, Real.exp_zero,
      show ((1 - (1 / 2 + (1 / 2 - 1 / 300))) / 2 : ℝ) = 1 / 600 by norm_num]
    at removal

end MonotoneMatching

end Cslib.CryptoNotes
