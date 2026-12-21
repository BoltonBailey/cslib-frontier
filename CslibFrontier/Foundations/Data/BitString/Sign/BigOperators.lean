/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Foundations/Data/BitString.lean`)

public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.BitString.Flip
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.BigOperators.Fin

/-!
# Signs of sums of bits, sign correlations, and Rademacher hypercube moments

In the two-element Boolean ring, where `a + b = (a ^^ b)`, the sign of a sum of bits is the product
of their signs (`BitString.signVal_sum`), and the value of a product of bits is the product of
their values (`BitString.bitVal_prod`).

The **sign correlation** `∑ x, signVal (f x) * signVal (g x)` of two words `f g : X → Bool` counts
the positions where they agree minus those where they differ. It is
`2 #{x | f x = g x} - |X|` (`BitString.sum_signVal_mul_signVal_eq_two_mul_card_sub`) and
`|X| - 2 d(f, g)` for the Hamming distance `d` (`BitString.sum_signVal_mul_signVal_eq_card_sub`)
[O'Donnell, Section 1.4][ODonnell2014]. So `f` agrees with `g` on at least a `1 / 2 + ε` fraction
of the positions exactly when their correlation is at least `2 ε |X|`. Its exact integer counterpart
is `BitString.signInner`.

Over the Boolean hypercube `ι → Bool`, weighted Rademacher sums satisfy exact 2nd, 4th, and 6th
moment identities (`BitString.sum_signVal_mul_pow_two`, `BitString.sum_signVal_mul_pow_four`,
`BitString.sum_signVal_mul_pow_six`), alternating-parity vanishing and even-weight subcube reduction
for powers below the dimension (`BitString.sum_prod_signVal_mul_pow_eq_zero`,
`BitString.sum_evenSign_signVal_mul_pow_eq`), and Rademacher symmetrization over Cartesian powers
of finite sets (`BitString.sum_piFinset_rademacher_symmetrization`,
`BitString.sum_piFinset_rademacher_symmetrization_pow`).

## Main definitions

* `Cslib.BitString.signInner`: integer `±1` inner product of two words `f g : X → Bool`.

## Main results

* `Cslib.BitString.signVal_sum`: the sign of a sum of bits is the product of their signs.
* `Cslib.BitString.bitVal_prod`: the value of a product of bits is the product of their values.
* `Cslib.BitString.bitVal_decide_exists_mem`: a finite OR is the complement of the product of
  the complemented indicators.
* `Cslib.BitString.sum_signVal_mul_signVal_eq_two_mul_card_sub`,
  `Cslib.BitString.sum_signVal_mul_signVal_eq_card_sub`: the sign correlation of two words by
  agreements and by Hamming distance.
* `Cslib.BitString.signInner_cast_eq_sum_signVal`,
  `Cslib.BitString.signInner_eq_card_sub_two_mul_hammingDist`, `Cslib.BitString.signInner_comm`,
  `Cslib.BitString.signInner_not_left`: real cast, Hamming distance identity, symmetry, and
  negation of `signInner`.
* `Cslib.BitString.sum_signVal_mul_pow_two`, `Cslib.BitString.sum_signVal_mul_pow_four`,
  `Cslib.BitString.sum_signVal_mul_pow_six`: exact 2nd, 4th, and 6th Rademacher hypercube moments.
* `Cslib.BitString.sum_prod_signVal_mul_pow_eq_zero`,
  `Cslib.BitString.sum_evenSign_signVal_mul_pow_eq`: alternating parity vanishing and even-weight
  subcube reduction for powers strictly below the dimension.
* `Cslib.BitString.sum_piFinset_rademacher_symmetrization`,
  `Cslib.BitString.sum_piFinset_rademacher_symmetrization_pow`: Rademacher symmetrization over
  Cartesian powers of a finite set.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset

/-- The indicator that some `a ∈ s` satisfies `p` is one minus the product of the indicators
of failure. -/
theorem bitVal_decide_exists_mem {α R : Type*} [CommRing R] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    bitVal R (decide (∃ a ∈ s, p a)) = 1 - ∏ a ∈ s, (1 - bitVal R (decide (p a))) := by
  simp only [← bitVal_not]
  simp only [bitVal, Bool.not_eq_true', decide_eq_false_iff_not, Finset.prod_boole,
    decide_eq_true_eq]
  simp only [← not_and, ← not_exists, ite_not]
  split <;> simp

/-- The sign of a sum in the two-element Boolean ring is the product of the signs. -/
theorem signVal_sum {α : Type*} (s : Finset α) (f : α → Bool) :
    signVal (∑ a ∈ s, f a) = ∏ a ∈ s, signVal (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty]; rfl
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, Bool.add_eq_xor, signVal_xor, ih]

/-- Reading a product of bits in a commutative monoid with zero preserves the product. -/
theorem bitVal_prod {α R : Type*} [CommMonoidWithZero R] (s : Finset α) (f : α → Bool) :
    bitVal R (∏ a ∈ s, f a) = ∏ a ∈ s, bitVal R (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty]; rfl
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, ← ih, Bool.mul_eq_and]
    cases f a <;> simp

variable {X : Type*} [Fintype X]

/-- **Correlation counts agreements**: the sign correlation of two words is twice the number of
positions where they agree, minus the number of positions. -/
theorem sum_signVal_mul_signVal_eq_two_mul_card_sub (f g : X → Bool) :
    ∑ x, signVal (f x) * signVal (g x) = 2 * #{x | f x = g x} - Fintype.card X := by
  have h (x : X) : signVal (f x) * signVal (g x) = 2 * (if f x = g x then 1 else 0) - 1 := by
    rw [signVal_mul_signVal]
    split_ifs <;> norm_num
  simp only [h, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul,
    mul_one]

/-- **Correlation is the length minus twice the distance**: the sign correlation of two words is
the number of positions minus twice their Hamming distance. -/
theorem sum_signVal_mul_signVal_eq_card_sub (f g : X → Bool) :
    ∑ x, signVal (f x) * signVal (g x) = Fintype.card X - 2 * hammingDist f g := by
  rw [sum_signVal_mul_signVal_eq_two_mul_card_sub, ← card_filter_eq_add_hammingDist f g]
  push_cast
  ring

/-- The integer `±1` inner product `∑ x, (if f x then 1 else -1) * (if g x then 1 else -1)` of two
Boolean words `f g : X → Bool`. -/
@[expose] def signInner (f g : X → Bool) : ℤ :=
  ∑ x, (if f x then (1 : ℤ) else -1) * (if g x then 1 else -1)

/-- Casting `signInner` to `ℝ` equals the real sign correlation `∑ x, signVal (f x) * signVal (g x)`
(the two sign flips cancel pairwise). -/
theorem signInner_cast_eq_sum_signVal (f g : X → Bool) :
    (signInner f g : ℝ) = ∑ x, signVal (f x) * signVal (g x) := by
  unfold signInner
  push_cast
  refine sum_congr rfl fun x _ => ?_
  cases f x <;> cases g x <;> simp

/-- Exact integer identity relating `signInner` and `hammingDist`:
`signInner f g = |X| - 2 * hammingDist f g`. -/
theorem signInner_eq_card_sub_two_mul_hammingDist (f g : X → Bool) :
    signInner f g = Fintype.card X - 2 * hammingDist f g := by
  have h : (signInner f g : ℝ) = Fintype.card X - 2 * hammingDist f g :=
    (signInner_cast_eq_sum_signVal f g).trans (sum_signVal_mul_signVal_eq_card_sub f g)
  exact_mod_cast h

/-- Symmetry of the integer `±1` inner product. -/
theorem signInner_comm (f g : X → Bool) : signInner f g = signInner g f := by
  unfold signInner
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Bitwise negation negates the integer `±1` inner product. -/
theorem signInner_not_left (f g : X → Bool) :
    signInner (fun x => !f x) g = -signInner f g := by
  unfold signInner
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases hf : f x <;> cases g x <;> simp [hf]

section RademacherMoments

private theorem sum_signVal_mul_pow_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (w : κ → ℝ) (p : ℕ) :
    ∑ σ : κ → Bool, (∑ k, signVal (σ k) * w k) ^ p =
      ∑ τ : ι → Bool, (∑ i, signVal (τ i) * w (e i)) ^ p :=
  Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)).symm _ _ fun σ => by
    congr 1
    exact (e.sum_comp fun k => signVal (σ k) * w k).symm

private theorem sum_signVal_mul_pow_succ {n p : ℕ} (w : Fin (n + 1) → ℝ) :
    ∑ σ : Fin (n + 1) → Bool, (∑ k, signVal (σ k) * w k) ^ p =
      ∑ τ : Fin n → Bool,
        ((w 0 + ∑ k, signVal (τ k) * w k.succ) ^ p +
          (-w 0 + ∑ k, signVal (τ k) * w k.succ) ^ p) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fintype.sum_bool, signVal_true, signVal_false, one_mul, neg_one_mul]
  ring

private theorem sum_signVal_mul_pow_two_fin : ∀ (n : ℕ) (w : Fin n → ℝ),
    ∑ σ : Fin n → Bool, (∑ k, signVal (σ k) * w k) ^ 2 = (2 : ℝ) ^ n * ∑ i, w i ^ 2
  | 0, _ => by simp
  | n + 1, w => by
    rw [sum_signVal_mul_pow_succ, Fin.sum_univ_succ]
    have hexp (τ : Fin n → Bool) :
        (w 0 + ∑ k, signVal (τ k) * w k.succ) ^ 2 + (-w 0 + ∑ k, signVal (τ k) * w k.succ) ^ 2 =
          2 * w 0 ^ 2 + 2 * (∑ k, signVal (τ k) * w k.succ) ^ 2 := by ring
    simp_rw [hexp, sum_add_distrib, ← mul_sum]
    rw [sum_signVal_mul_pow_two_fin n (fun i => w i.succ), pow_succ]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring

private theorem sum_signVal_mul_pow_four_fin : ∀ (n : ℕ) (w : Fin n → ℝ),
    ∑ σ : Fin n → Bool, (∑ k, signVal (σ k) * w k) ^ 4 =
      (2 : ℝ) ^ n * (3 * (∑ i, w i ^ 2) ^ 2 - 2 * ∑ i, w i ^ 4)
  | 0, _ => by simp
  | n + 1, w => by
    rw [sum_signVal_mul_pow_succ, Fin.sum_univ_succ (fun i => w i ^ 2),
      Fin.sum_univ_succ (fun i => w i ^ 4)]
    have hexp (τ : Fin n → Bool) :
        (w 0 + ∑ k, signVal (τ k) * w k.succ) ^ 4 + (-w 0 + ∑ k, signVal (τ k) * w k.succ) ^ 4 =
          2 * w 0 ^ 4 + 12 * w 0 ^ 2 * (∑ k, signVal (τ k) * w k.succ) ^ 2 +
            2 * (∑ k, signVal (τ k) * w k.succ) ^ 4 := by ring
    simp_rw [hexp, sum_add_distrib, ← mul_sum]
    rw [sum_signVal_mul_pow_two_fin n (fun i => w i.succ),
      sum_signVal_mul_pow_four_fin n (fun i => w i.succ), pow_succ]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring

private theorem sum_signVal_mul_pow_six_fin : ∀ (n : ℕ) (w : Fin n → ℝ),
    ∑ σ : Fin n → Bool, (∑ k, signVal (σ k) * w k) ^ 6 =
      (2 : ℝ) ^ n * (16 * ∑ i, w i ^ 6 - 30 * (∑ i, w i ^ 4) * (∑ i, w i ^ 2) +
        15 * (∑ i, w i ^ 2) ^ 3)
  | 0, _ => by simp
  | n + 1, w => by
    rw [sum_signVal_mul_pow_succ, Fin.sum_univ_succ (fun i => w i ^ 2),
      Fin.sum_univ_succ (fun i => w i ^ 4), Fin.sum_univ_succ (fun i => w i ^ 6)]
    have hexp (τ : Fin n → Bool) :
        (w 0 + ∑ k, signVal (τ k) * w k.succ) ^ 6 + (-w 0 + ∑ k, signVal (τ k) * w k.succ) ^ 6 =
          2 * w 0 ^ 6 + 30 * w 0 ^ 4 * (∑ k, signVal (τ k) * w k.succ) ^ 2 +
            30 * w 0 ^ 2 * (∑ k, signVal (τ k) * w k.succ) ^ 4 +
            2 * (∑ k, signVal (τ k) * w k.succ) ^ 6 := by ring
    simp_rw [hexp, sum_add_distrib, ← mul_sum]
    rw [sum_signVal_mul_pow_two_fin n (fun i => w i.succ),
      sum_signVal_mul_pow_four_fin n (fun i => w i.succ),
      sum_signVal_mul_pow_six_fin n (fun i => w i.succ), pow_succ]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring

/-- **Exact second Rademacher hypercube moment**:
`∑ σ : ι → Bool, (∑ i, signVal (σ i) * w i) ^ 2 = 2 ^ |ι| * ∑ i, w i ^ 2`. -/
theorem sum_signVal_mul_pow_two {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    ∑ σ : ι → Bool, (∑ i, signVal (σ i) * w i) ^ 2 = (2 : ℝ) ^ Fintype.card ι * ∑ i, w i ^ 2 := by
  let e := (Fintype.equivFin ι).symm
  rw [sum_signVal_mul_pow_equiv e, sum_signVal_mul_pow_two_fin, ← e.sum_comp]

/-- **Exact fourth Rademacher hypercube moment**:
`∑ σ : ι → Bool, (∑ i, signVal (σ i) * w i) ^ 4 =`
`2 ^ |ι| * (3 * (∑ i, w i ^ 2) ^ 2 - 2 * ∑ i, w i ^ 4)`. -/
theorem sum_signVal_mul_pow_four {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    ∑ σ : ι → Bool, (∑ i, signVal (σ i) * w i) ^ 4 =
      (2 : ℝ) ^ Fintype.card ι * (3 * (∑ i, w i ^ 2) ^ 2 - 2 * ∑ i, w i ^ 4) := by
  let e := (Fintype.equivFin ι).symm
  rw [sum_signVal_mul_pow_equiv e, sum_signVal_mul_pow_four_fin,
    ← e.sum_comp (fun i => w i ^ 2), ← e.sum_comp (fun i => w i ^ 4)]

/-- **Exact sixth Rademacher hypercube moment**:
`∑ σ : ι → Bool, (∑ i, signVal (σ i) * w i) ^ 6 = 2 ^ |ι| * (16 * ∑ w⁶ - 30 * ∑ w⁴ * ∑ w² +`
`15 * (∑ w²)³)`. -/
theorem sum_signVal_mul_pow_six {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    ∑ σ : ι → Bool, (∑ i, signVal (σ i) * w i) ^ 6 =
      (2 : ℝ) ^ Fintype.card ι *
        (16 * ∑ i, w i ^ 6 - 30 * (∑ i, w i ^ 4) * (∑ i, w i ^ 2) + 15 * (∑ i, w i ^ 2) ^ 3) := by
  let e := (Fintype.equivFin ι).symm
  rw [sum_signVal_mul_pow_equiv e, sum_signVal_mul_pow_six_fin,
    ← e.sum_comp (fun i => w i ^ 2), ← e.sum_comp (fun i => w i ^ 4),
    ← e.sum_comp (fun i => w i ^ 6)]

/-- **Alternating parity vanishing**: multiplying a degree-`p` power of a Rademacher linear form by
the full sign product `∏ i, signVal (σ i)` sums to `0` over the hypercube whenever `p < |ι|`. -/
theorem sum_prod_signVal_mul_pow_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (hp : p < Fintype.card ι) (w : ι → ℝ) :
    ∑ σ : ι → Bool, (∏ i, signVal (σ i)) * (∑ i, signVal (σ i) * w i) ^ p = 0 := by
  simp_rw [Fintype.sum_pow, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun f _ => ?_
  have hcard : (univ.image f).card < (univ : Finset ι).card :=
    card_image_le.trans_lt (by simpa only [card_univ, Fintype.card_fin] using hp)
  obtain ⟨k₀, -, hk₀⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hnot (r : Fin p) : f r ≠ k₀ := fun hr => hk₀ (mem_image.mpr ⟨r, mem_univ _, hr⟩)
  have hflip := sum_update_not k₀ fun σ : ι → Bool =>
    (∏ k, signVal (σ k)) * ∏ r : Fin p, signVal (σ (f r)) * w (f r)
  have hterm (σ : ι → Bool) :
      (∏ k, signVal (Function.update σ k₀ (!σ k₀) k)) *
          (∏ r : Fin p, signVal (Function.update σ k₀ (!σ k₀) (f r)) * w (f r)) =
        -((∏ k, signVal (σ k)) * ∏ r : Fin p, signVal (σ (f r)) * w (f r)) := by
    have hprod : ∏ k, signVal (Function.update σ k₀ (!σ k₀) k) = -(∏ k, signVal (σ k)) := by
      rw [← mul_prod_erase univ _ (mem_univ k₀),
        ← mul_prod_erase univ (fun k => signVal (σ k)) (mem_univ k₀),
        Function.update_self, signVal_not, neg_mul]
      congr 2
      exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
    have hmon : ∏ r : Fin p, signVal (Function.update σ k₀ (!σ k₀) (f r)) * w (f r) =
        ∏ r : Fin p, signVal (σ (f r)) * w (f r) :=
      prod_congr rfl fun r _ => by rw [Function.update_of_ne (hnot r)]
    rw [hprod, hmon, neg_mul]
  simp_rw [hterm, sum_neg_distrib] at hflip
  linarith

/-- **Even-sign subcube reduction**: for `p < |ι|`, summing `(∑ k, signVal (σ k) * w k) ^ p` over
the even-Hamming-weight subcube equals half the sum over the full hypercube. -/
theorem sum_evenSign_signVal_mul_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (hp : p < Fintype.card ι) (w : ι → ℝ) :
    ∑ σ ∈ univ.filter (fun σ : ι → Bool => #{k | σ k} % 2 = 0),
        (∑ k, signVal (σ k) * w k) ^ p =
      (1 / 2 : ℝ) * ∑ σ : ι → Bool, (∑ k, signVal (σ k) * w k) ^ p := by
  have hprod (σ : ι → Bool) : ∏ k, signVal (σ k) = (-1 : ℝ) ^ #{k | σ k} := by
    have hs (k : ι) : signVal (σ k) = if σ k = true then (-1 : ℝ) else 1 := by
      cases σ k <;> simp
    simp only [hs, prod_ite, prod_const, one_pow, mul_one]
  rw [sum_filter]
  have hterm (σ : ι → Bool) :
      (if #{k | σ k} % 2 = 0 then (∑ k, signVal (σ k) * w k) ^ p else 0) =
        (1 / 2 : ℝ) * ((∑ k, signVal (σ k) * w k) ^ p +
          (∏ k, signVal (σ k)) * (∑ k, signVal (σ k) * w k) ^ p) := by
    rw [hprod]
    rcases Nat.even_or_odd #{k | σ k} with he | ho
    · simp only [Nat.even_iff.mp he, ↓reduceIte, he.neg_one_pow]; ring
    · simp only [Nat.odd_iff.mp ho, one_ne_zero, ↓reduceIte, ho.neg_one_pow]; ring
  simp_rw [hterm, ← mul_sum, sum_add_distrib, sum_prod_signVal_mul_pow_eq_zero hp w, add_zero]

/-- **General Rademacher symmetrization**: swapping coordinates `j` with `ε j = true` between two
independent tuples `s, s' ∈ S ^ ι` is an involution preserving the double sum of any function of
`∑ j, (h (s j) - h (s' j)) * signVal (ε j)`. -/
theorem sum_piFinset_rademacher_symmetrization {α ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] (S : Finset α) (h : α → ℝ) (F : ℝ → M) (ε : ι → Bool) :
    ∑ s ∈ Fintype.piFinset (fun _ : ι => S), ∑ s' ∈ Fintype.piFinset (fun _ : ι => S),
        F (∑ j, (h (s j) - h (s' j)) * signVal (ε j)) =
      ∑ s ∈ Fintype.piFinset (fun _ : ι => S), ∑ s' ∈ Fintype.piFinset (fun _ : ι => S),
        F (∑ j, (h (s j) - h (s' j))) := by
  set piS := Fintype.piFinset fun _ : ι => S
  rw [← sum_product', ← sum_product']
  let sw : (ι → α) × (ι → α) → (ι → α) × (ι → α) :=
    fun p => (fun j => if ε j then p.2 j else p.1 j, fun j => if ε j then p.1 j else p.2 j)
  have hmem (p : (ι → α) × (ι → α)) (hp : p ∈ piS ×ˢ piS) : sw p ∈ piS ×ˢ piS := by
    simp only [sw, piS, mem_product, Fintype.mem_piFinset] at hp ⊢
    refine ⟨fun j => ?_, fun j => ?_⟩
    · cases ε j
      · exact hp.1 j
      · exact hp.2 j
    · cases ε j
      · exact hp.2 j
      · exact hp.1 j
  have hinv (p : (ι → α) × (ι → α)) : sw (sw p) = p :=
    Prod.ext (funext fun j => by dsimp only [sw]; cases ε j <;> rfl)
      (funext fun j => by dsimp only [sw]; cases ε j <;> rfl)
  refine sum_nbij' sw sw hmem hmem (fun p _ => hinv p) (fun p _ => hinv p) fun p _ => ?_
  congr 1
  refine sum_congr rfl fun j _ => ?_
  dsimp only [sw]
  cases ε j <;> simp

/-- **Scaled power Rademacher symmetrization**: for any finite set `S`, real weight `h`, scale `c`,
exponent `m`, and sign pattern `ε : ι → Bool`, inserting Rademacher signs `signVal (ε j)` leaves the
double sum of `(c * ∑ j, h (s j) - c * ∑ j, h (s' j)) ^ m` over `(S ^ ι) × (S ^ ι)` invariant. -/
theorem sum_piFinset_rademacher_symmetrization_pow {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) (h : α → ℝ) (c : ℝ) (m : ℕ) (ε : ι → Bool) :
    ∑ s ∈ Fintype.piFinset (fun _ : ι => S), ∑ s' ∈ Fintype.piFinset (fun _ : ι => S),
        (c * ∑ j, (h (s j) - h (s' j)) * signVal (ε j)) ^ m =
      ∑ s ∈ Fintype.piFinset (fun _ : ι => S), ∑ s' ∈ Fintype.piFinset (fun _ : ι => S),
        (c * ∑ j, h (s j) - c * ∑ j, h (s' j)) ^ m := by
  simpa only [← mul_sub, ← sum_sub_distrib] using
    sum_piFinset_rademacher_symmetrization S h (fun x => (c * x) ^ m) ε

end RademacherMoments

end Cslib.BitString
