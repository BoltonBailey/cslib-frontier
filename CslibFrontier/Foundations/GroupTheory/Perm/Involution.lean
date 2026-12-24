/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import CslibFrontier.Foundations.Data.Finset.Involution
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.ConjAct

/-!
# Products of two involutions, and counts of involutions

A permutation `σ` with `σ * σ = 1` and no fixed point is what Bauer calls a properly
self-reciprocal permutation: the Enigma's reflector, and its whole enciphering at one position.

## Main results

* `apply_zpow_apply`, `not_sameCycle_apply`: **the pairing Rejewski used.** Let `σ` and `τ` be
  fixed-point-free involutions and `ρ = σ τ`. Then `σ (ρⁱ x) = ρ⁻ⁱ (σ x)`, and `x` and `σ x` lie on
  different cycles of `ρ`: `σ` carries each cycle of `ρ` onto another one, read backwards.
* `even_count_cycleType`, `even_card_fixedPoints`: so the cycles of `ρ` of each length come in
  pairs, its fixed points included. This is the "theorem of group theory about products of
  properly self-reciprocal permutations" behind Rejewski's solution of the Enigma's doubled
  indicators [Bauer, §19.6.2.1, p. 391][Bauer2002]: "the cycles of PᵢPᵢ₊₃ occur in pairs of equal
  length".
* `card_cycleType_replicate_two_mul`: the involutions of `N` letters with `k` swaps number
  `N! / (2ᵏ (N − 2k)! k!)`, Bauer's count `d(k, N)` of plugboard settings with `k` cables
  [Bauer, §3.2.2, p. 46][Bauer2002]; `card_cycleType_replicate_two`: the fixed-point-free ones of
  `2k` letters number `(2k − 1)!!` [Bauer, §3.2.2, p. 46, and §12.1.1.3, p. 221][Bauer2002].
* `cycleType_eq_replicate_iff`: a permutation is an involution with no fixed point exactly when
  its cycle type is `k` twos with `2k` the number of letters, so the last count is the number of
  fixed-point-free involutions.

## References

* [F. L. Bauer, *Decrypted Secrets*][Bauer2002]
-/

public section

namespace Cslib.ForMathlib.Equiv.Perm

open _root_.Equiv _root_.Equiv.Perm Finset
open scoped Nat

variable {α : Type*}

section Rejewski

variable {σ τ : Perm α}

/-- `σ` reflects `ρ = σ τ`: `σ ρ σ⁻¹ = ρ⁻¹`. -/
private theorem mul_mul_inv_eq_inv (hσ : σ * σ = 1) (hτ : τ * τ = 1) :
    σ * (σ * τ) * σ⁻¹ = (σ * τ)⁻¹ := by
  rw [inv_eq_of_mul_eq_one_right hσ, mul_inv_rev, inv_eq_of_mul_eq_one_right hσ,
    inv_eq_of_mul_eq_one_right hτ, ← mul_assoc, hσ, one_mul]

/-- **`σ` reads each cycle of `σ τ` backwards**: `σ (ρⁱ x) = ρ⁻ⁱ (σ x)`. -/
theorem apply_zpow_apply (hσ : σ * σ = 1) (hτ : τ * τ = 1) (i : ℤ) (x : α) :
    σ (((σ * τ) ^ i) x) = ((σ * τ) ^ (-i)) (σ x) := by
  have h : σ * (σ * τ) ^ i * σ⁻¹ = (σ * τ) ^ (-i) := by
    rw [← conj_zpow, mul_mul_inv_eq_inv hσ hτ, inv_zpow, zpow_neg]
  rw [← h]
  simp [Perm.mul_apply]

/-- **The pairing of cycles**: when `σ` and `τ` are involutions with no fixed point, `x` and
`σ x` lie on different cycles of `σ τ`. If `σ x = ρᵏ x`, then `ρⁱ x` is fixed by `σ` when
`k = 2i` and by `τ = σ ρ` when `k = 2i + 1`. -/
theorem not_sameCycle_apply (hσ : σ * σ = 1) (hτ : τ * τ = 1) (hσ₀ : ∀ x, σ x ≠ x)
    (hτ₀ : ∀ x, τ x ≠ x) (x : α) : ¬(σ * τ).SameCycle x (σ x) := by
  rintro ⟨k, hk⟩
  have hadd : ∀ (a b : ℤ) (y : α), ((σ * τ) ^ a) (((σ * τ) ^ b) y) = ((σ * τ) ^ (a + b)) y :=
    fun a b y => by rw [← Perm.mul_apply, ← zpow_add]
  obtain ⟨i, rfl | rfl⟩ := Int.even_or_odd' k
  · apply hσ₀ (((σ * τ) ^ i) x)
    rw [apply_zpow_apply hσ hτ, ← hk, hadd]
    congr 2
    ring
  · apply hτ₀ (((σ * τ) ^ i) x)
    have hτy : ∀ y, τ y = σ (((σ * τ) ^ (1 : ℤ)) y) := fun y => by
      rw [zpow_one, Perm.mul_apply, ← Perm.mul_apply σ σ, hσ, Perm.one_apply]
    rw [hτy, hadd, apply_zpow_apply hσ hτ, ← hk, hadd]
    congr 2
    ring

variable [DecidableEq α] [Fintype α]

/-- The inverse of a cycle of `f` is a cycle of `f⁻¹`. -/
private theorem inv_mem_cycleFactorsFinset_inv {f c : Perm α} (hc : c ∈ f.cycleFactorsFinset) :
    c⁻¹ ∈ f⁻¹.cycleFactorsFinset := by
  rw [mem_cycleFactorsFinset_iff] at hc ⊢
  refine ⟨hc.1.inv, fun a ha => ?_⟩
  rw [supportFinset_inv] at ha
  have hmem : c⁻¹ a ∈ c.supportFinset := by
    rw [mem_supportFinset_iff] at ha ⊢
    intro h
    apply ha
    have h' : a = c⁻¹ a := by simpa using h
    nth_rewrite 1 [h']
    simp
  rw [eq_comm, Perm.inv_eq_iff_eq, ← hc.2 _ hmem]
  simp

/-- The partner of a cycle `c` of `σ τ`: `(σ c σ⁻¹)⁻¹`, the cycle through the `σ`-images of `c`'s
points. -/
private theorem partner_mem (hσ : σ * σ = 1) (hτ : τ * τ = 1) {c : Perm α}
    (hc : c ∈ (σ * τ).cycleFactorsFinset) : (σ * c * σ⁻¹)⁻¹ ∈ (σ * τ).cycleFactorsFinset := by
  have h1 : σ * c * σ⁻¹ ∈ (σ * τ)⁻¹.cycleFactorsFinset := by
    rw [← mul_mul_inv_eq_inv hσ hτ, ← MulAut.conj_apply, cycleFactorsFinset_conj]
    exact Finset.mem_map_of_mem _ hc
  simpa using inv_mem_cycleFactorsFinset_inv h1

private theorem partner_ne (hσ : σ * σ = 1) (hτ : τ * τ = 1) (hσ₀ : ∀ x, σ x ≠ x)
    (hτ₀ : ∀ x, τ x ≠ x) {c : Perm α} (hc : c ∈ (σ * τ).cycleFactorsFinset) :
    (σ * c * σ⁻¹)⁻¹ ≠ c := by
  intro h
  obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.1 hc).1.nonempty_supportFinset
  have hσx : σ x ∈ c.supportFinset := by
    rw [← h, supportFinset_inv, mem_supportFinset_iff, Perm.mul_apply, Perm.mul_apply,
      inv_eq_of_mul_eq_one_right hσ, ← Perm.mul_apply σ σ, hσ, Perm.one_apply, ne_eq,
      σ.injective.eq_iff, ← ne_eq, ← mem_supportFinset_iff]
    exact hx
  have hcyc := cycle_is_cycleOf hx hc
  rw [hcyc, mem_supportFinset_cycleOf_iff] at hσx
  exact not_sameCycle_apply hσ hτ hσ₀ hτ₀ x hσx.1

omit [DecidableEq α] [Fintype α] in
private theorem partner_partner (hσ : σ * σ = 1) (c : Perm α) :
    (σ * (σ * c * σ⁻¹)⁻¹ * σ⁻¹)⁻¹ = c := by
  have hσ' : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right hσ
  simp only [mul_inv_rev, inv_inv, hσ', mul_assoc]
  rw [hσ, mul_one, ← mul_assoc, hσ, one_mul]

/-- **The cycles of a product of two fixed-point-free involutions come in pairs of equal length**
[Bauer, §19.6.2.1, p. 391][Bauer2002]: each length occurs in the cycle type an even number of
times. -/
theorem even_count_cycleType (hσ : σ * σ = 1) (hτ : τ * τ = 1) (hσ₀ : ∀ x, σ x ≠ x)
    (hτ₀ : ∀ x, τ x ≠ x) (n : ℕ) : Even ((σ * τ).cycleType.count n) := by
  set T := (σ * τ).cycleFactorsFinset.filter (fun c => c.supportFinset.card = n)
  have hcount : (σ * τ).cycleType.count n = T.card := by
    rw [cycleType_def, Multiset.count_map, Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun c _ => eq_comm
  rw [hcount]
  refine Finset.even_card_of_involution (fun c => (σ * c * σ⁻¹)⁻¹) (fun c hc => ?_)
    (fun c _ => partner_partner hσ c)
    (fun c hc => partner_ne hσ hτ hσ₀ hτ₀ (Finset.mem_filter.1 hc).1)
  rw [Finset.mem_filter] at hc ⊢
  refine ⟨partner_mem hσ hτ hc.1, ?_⟩
  rw [supportFinset_inv, card_supportFinset_conj, hc.2]

/-- And the fixed points of `σ τ` come in pairs, exchanged by `σ`. -/
theorem even_card_fixedPoints (hσ : σ * σ = 1) (hτ : τ * τ = 1) (hσ₀ : ∀ x, σ x ≠ x) :
    Even #{x | (σ * τ) x = x} := by
  have hmem : ∀ x ∈ ({x | (σ * τ) x = x} : Finset α),
      σ x ∈ ({x | (σ * τ) x = x} : Finset α) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hinv : ((σ * τ) ^ (-1 : ℤ)) x = x := by
      rw [zpow_neg_one, Perm.inv_eq_iff_eq, hx.2]
    have h := apply_zpow_apply hσ hτ (-1) x
    rw [hinv, neg_neg, zpow_one] at h
    exact h.symm
  exact Finset.even_card_of_involution σ hmem
    (fun x _ => by simp only [← Perm.mul_apply, hσ, Perm.one_apply]) (fun x _ => hσ₀ x)

end Rejewski

section Counts

variable [DecidableEq α] [Fintype α]

/-- A permutation of `2k` letters is an involution with no fixed point exactly when its cycle type
is `k` twos. -/
theorem cycleType_eq_replicate_iff {k : ℕ} (hk : Fintype.card α = 2 * k) (g : Perm α) :
    g.cycleType = Multiset.replicate k 2 ↔ g * g = 1 ∧ ∀ x, g x ≠ x := by
  have hfix : (∀ x, g x ≠ x) ↔ #g.supportFinset = Fintype.card α := by
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp [mem_supportFinset_iff]
  rw [hfix, ← sum_cycleType, ← sq]
  constructor
  · intro h
    refine ⟨(pow_prime_eq_one_iff (p := 2)).2 fun c hc => ?_, ?_⟩
    · rw [h] at hc
      exact Multiset.eq_of_mem_replicate hc
    · rw [h, Multiset.sum_replicate, smul_eq_mul, hk, mul_comm]
  · rintro ⟨h1, h2⟩
    have hrep := cycleType_of_pow_prime_eq_one (p := 2) h1
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, hk] at h2
    rw [hrep]
    congr 1
    omega

/-- **The involutions of `N` letters with `k` swaps** [Bauer, §3.2.2, p. 46][Bauer2002]: there are
`d(k, N) = N! / (2ᵏ (N − 2k)! k!)` of them, Bauer's count of plugboard settings with `k` cables. -/
theorem card_cycleType_replicate_two_mul {k : ℕ} (hk : 2 * k ≤ Fintype.card α) :
    #({g | g.cycleType = Multiset.replicate k 2} : Finset (Perm α)) *
      (2 ^ k * (Fintype.card α - 2 * k)! * k !) = (Fintype.card α)! := by
  have h := card_of_cycleType_mul_eq α (Multiset.replicate k 2)
  rw [ite_eq_left_iff.2 fun hc => absurd ⟨by simpa [Multiset.sum_replicate, mul_comm] using hk,
    fun a ha => (Multiset.eq_of_mem_replicate ha).ge⟩ hc] at h
  rw [← h]
  congr 1
  rcases k with _ | k
  · simp
  · simp only [Multiset.sum_replicate, smul_eq_mul, Multiset.prod_replicate,
      Multiset.toFinset_replicate, add_eq_zero, one_ne_zero, and_false, ↓reduceIte,
      Finset.prod_singleton, Multiset.count_replicate_self]
    rw [mul_comm (k + 1) 2]
    ring

/-- **The fixed-point-free involutions of `2k` letters number `(2k − 1)!!`** [Bauer, §3.2.2,
p. 46, and §12.1.1.3, p. 221][Bauer2002]; with 26 letters, the Enigma reflectors, about
`7.91 · 10¹²`. -/
theorem card_cycleType_replicate_two {k : ℕ} (hk : Fintype.card α = 2 * k) :
    #({g | g.cycleType = Multiset.replicate k 2} : Finset (Perm α)) = (2 * k - 1)‼ := by
  have h := card_cycleType_replicate_two_mul (α := α) (k := k) hk.ge
  rw [hk, Nat.sub_self, Nat.factorial_zero, mul_one] at h
  rcases k with _ | k
  · simpa using h
  · have hf : (2 * (k + 1))! = 2 ^ (k + 1) * (k + 1)! * (2 * (k + 1) - 1)‼ := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_eq_mul_doubleFactorial,
        show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.doubleFactorial_two_mul,
        show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    rw [hf, mul_comm] at h
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h

end Counts

end Cslib.ForMathlib.Equiv.Perm
