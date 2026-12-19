/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.KneserVosperAndMannSchnirelmann.Kneser
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring.RingNF

/-!
# Kneser Coset-AP Sharpness and Non-Abelian `S₃` / `S₄` Counterexamples

Proves unit-exact attainment of Kneser's bound by coset progressions in `ZMod (q * d)`, alongside
explicit counterexamples showing that two-sided, coset-expanded, left-stabilizer, and
right-stabilizer analogues of Kneser's inequality fail in non-abelian symmetric groups
`Equiv.Perm (Fin 3)` and `Equiv.Perm (Fin 4)`.

## Main results

* `Cslib.Combinatorics.Additive.exists_kneser_coset_ap_eq_zmod`: unit-exact coset-progression
  attainment of Kneser's bound in `ZMod (q * d)`.
* `Cslib.Combinatorics.Additive.exists_nonabelian_twoSided_kneser_failure_perm3`,
  `Cslib.Combinatorics.Additive.exists_nonabelian_left_right_kneser_failure_perm4`: failures of
  two-sided, coset, left, and right Kneser inequalities in `S₃` and `S₄`.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Additive

open Finset
open scoped Pointwise

private def cosetAP (q d k : ℕ) : Finset (ZMod (q * d)) :=
  (Finset.range k ×ˢ Finset.range d).image fun p => ((p.1 + p.2 * q : ℕ) : ZMod (q * d))

private theorem val_add_mod_left_zmod {q d : ℕ} [NeZero (q * d)] (x y : ZMod (q * d)) :
    (x + y).val % q = (x.val % q + y.val % q) % q := by
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_right q d), Nat.add_mod]

private theorem cosetAP_lt {q d i t : ℕ} (hi : i < q) (ht : t < d) : i + t * q < q * d := by
  calc
    i + t * q < q + t * q := Nat.add_lt_add_right hi _
    _ = (t + 1) * q := by ring
    _ ≤ d * q := Nat.mul_le_mul_right q ht
    _ = q * d := Nat.mul_comm d q

private theorem card_cosetAP {q d k : ℕ} (hq : 2 ≤ q) (hk : k ≤ q) :
    #(cosetAP q d k) = k * d := by
  have hqpos : 0 < q := by omega
  rw [cosetAP, card_image_of_injOn, card_product, card_range, card_range]
  intro p₁ hp₁ p₂ hp₂ heq
  obtain ⟨hi₁, ht₁⟩ := mem_product.mp hp₁
  obtain ⟨hi₂, ht₂⟩ := mem_product.mp hp₂
  rw [mem_range] at hi₁ ht₁ hi₂ ht₂
  have hlt₁ := cosetAP_lt (lt_of_lt_of_le hi₁ hk) ht₁
  have hlt₂ := cosetAP_lt (lt_of_lt_of_le hi₂ hk) ht₂
  have hnat : p₁.1 + p₁.2 * q = p₂.1 + p₂.2 * q := by
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
  have hfst : p₁.1 = p₂.1 := by
    have hm := congrArg (· % q) hnat
    rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (lt_of_lt_of_le hi₁ hk), Nat.mod_eq_of_lt (lt_of_lt_of_le hi₂ hk)] at hm
  have hsnd : p₁.2 = p₂.2 := by
    have hdiv := congrArg (· / q) hnat
    rwa [Nat.add_mul_div_right _ _ hqpos, Nat.add_mul_div_right _ _ hqpos,
      Nat.div_eq_zero_iff.mpr (Or.inr (lt_of_lt_of_le hi₁ hk)),
      Nat.div_eq_zero_iff.mpr (Or.inr (lt_of_lt_of_le hi₂ hk)), zero_add, zero_add] at hdiv
  exact Prod.ext hfst hsnd

private theorem mem_cosetAP_iff {q d k : ℕ} (hq : 2 ≤ q) (hk : k ≤ q)
    [NeZero (q * d)] (x : ZMod (q * d)) :
    x ∈ cosetAP q d k ↔ x.val % q < k := by
  have hqpos : 0 < q := by omega
  rw [cosetAP, mem_image]
  refine ⟨?_, fun hxmod => ⟨(x.val % q, x.val / q), ?_, ?_⟩⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hi, ht⟩ := mem_product.mp hp
    rw [mem_range] at hi ht
    rw [ZMod.val_natCast_of_lt (cosetAP_lt (lt_of_lt_of_le hi hk) ht),
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le hi hk)]
    exact hi
  · refine mem_product.mpr ⟨mem_range.mpr hxmod, mem_range.mpr ?_⟩
    exact (Nat.div_lt_iff_lt_mul hqpos).mpr (Nat.mul_comm q d ▸ ZMod.val_lt x)
  · dsimp only
    rw [Nat.mul_comm (x.val / q) q, Nat.mod_add_div, ZMod.natCast_zmod_val]

private theorem natCast_mem_cosetAP {q d m j : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hm : m ≤ q) (hj : j < m) [NeZero (q * d)] :
    ((j : ZMod (q * d)).val % q = j) ∧ ((j : ZMod (q * d)) ∈ cosetAP q d m) := by
  have hj_qd : j < q * d :=
    lt_of_lt_of_le (lt_of_lt_of_le hj hm) (Nat.le_mul_of_pos_right q (by omega))
  have hval : (j : ZMod (q * d)).val % q = j := by
    rw [ZMod.val_natCast_of_lt hj_qd, Nat.mod_eq_of_lt (lt_of_lt_of_le hj hm)]
  exact ⟨hval, (mem_cosetAP_iff hq hm (j : ZMod (q * d))).mpr (by omega)⟩

private theorem cosetAP_add {q d r s : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r + s ≤ q + 1) :
    cosetAP q d r + cosetAP q d s = cosetAP q d (r + s - 1) := by
  have : NeZero (q * d) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))⟩
  ext x
  rw [mem_add, mem_cosetAP_iff hq (by omega)]
  refine ⟨?_, fun hxmod => ?_⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    have ha' := (mem_cosetAP_iff hq (by omega) a).mp ha
    have hb' := (mem_cosetAP_iff hq (by omega) b).mp hb
    rw [val_add_mod_left_zmod, Nat.mod_eq_of_lt (by omega)]
    omega
  · set u := x.val % q
    set i := min u (r - 1)
    set a : ZMod (q * d) := (i : ZMod (q * d))
    have ⟨haval, ha⟩ := natCast_mem_cosetAP hq hd (by omega : r ≤ q) (by omega : i < r)
    refine ⟨a, ha, x - a, (mem_cosetAP_iff hq (by omega) (x - a)).mpr ?_, add_sub_cancel a x⟩
    have hsum : (a + (x - a)).val % q = u := by rw [add_sub_cancel]
    rw [val_add_mod_left_zmod, haval] at hsum
    have hb_lt := Nat.mod_lt (x - a).val (by omega : 0 < q)
    by_cases hwrap : i + (x - a).val % q < q
    · rw [Nat.mod_eq_of_lt hwrap] at hsum
      omega
    · have hwrap' : (i + (x - a).val % q) % q = i + (x - a).val % q - q := by
        conv_lhs => rw [show i + (x - a).val % q = (i + (x - a).val % q - q) + 1 * q by omega]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hwrap'] at hsum
      omega

private theorem sumsetStabilizer_cosetAP {q d m : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hm₁ : 1 ≤ m) (hmq : m < q) :
    sumsetStabilizer (cosetAP q d m) = cosetAP q d 1 := by
  have : NeZero (q * d) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))⟩
  have hne : (cosetAP q d m).Nonempty := Finset.card_pos.mp (by
    rw [card_cosetAP hq (by omega)]
    exact Nat.mul_pos (by omega) (by omega))
  ext g
  rw [mem_sumsetStabilizer_iff hne, mem_cosetAP_iff hq (by omega)]
  refine ⟨fun hg => by_contra fun hgnz => ?_, fun hg0 x hx => ?_⟩
  · set c := g.val % q
    have hc_lt := Nat.mod_lt g.val (by omega : 0 < q)
    set j := min (m - 1) (q - 1 - c)
    have ⟨hxval, hxmem⟩ := natCast_mem_cosetAP hq hd (by omega : m ≤ q) (by omega : j < m)
    have hgx := (mem_cosetAP_iff hq (by omega) (g + (j : ZMod (q * d)))).mp (hg _ hxmem)
    rw [val_add_mod_left_zmod, hxval, Nat.mod_eq_of_lt (by omega)] at hgx
    omega
  · rw [mem_cosetAP_iff hq (by omega)] at hx ⊢
    rw [val_add_mod_left_zmod, show g.val % q = 0 by omega, zero_add, Nat.mod_mod]
    exact hx

/-- Unit-exact attainment of Kneser's inequality (and strict `d - 1` failure of Cauchy–Davenport)
by unions of cosets of the order-`d` subgroup of `ZMod (q * d)` for all `d ≥ 2`, `r, s ≥ 1`, and
`r + s ≤ q`. -/
theorem exists_kneser_coset_ap_eq_zmod {q d r s : ℕ} (hd : 2 ≤ d)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r + s ≤ q) :
    ∃ A B : Finset (ZMod (q * d)),
      #A = r * d ∧ #B = s * d ∧ #(A + B) = (r + s - 1) * d ∧
      #(sumsetStabilizer (A + B)) = d ∧
      #(A + sumsetStabilizer (A + B)) + #(B + sumsetStabilizer (A + B)) =
        #(A + B) + #(sumsetStabilizer (A + B)) ∧
      #(A + B) + 1 < #A + #B := by
  have hq : 2 ≤ q := by omega
  have hadd := cosetAP_add hq hd hr hs (by omega)
  have hstab : sumsetStabilizer (cosetAP q d r + cosetAP q d s) = cosetAP q d 1 := by
    rw [hadd, sumsetStabilizer_cosetAP hq hd (by omega) (by omega)]
  have hsplit : (r + s - 1) * d + d = r * d + s * d := by
    rw [show (r + s - 1) * d + d = (r + s - 1 + 1) * d by ring,
      Nat.sub_add_cancel (by omega), Nat.add_mul]
  refine ⟨cosetAP q d r, cosetAP q d s, card_cosetAP hq (by omega), card_cosetAP hq (by omega),
    by rw [hadd, card_cosetAP hq (by omega)],
    by rw [hstab, card_cosetAP hq (by omega), one_mul], ?_, ?_⟩
  · rw [hstab, hadd, cosetAP_add hq hd hr le_rfl (by omega),
      cosetAP_add hq hd hs le_rfl (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel,
      card_cosetAP hq (by omega), card_cosetAP hq (by omega),
      card_cosetAP hq (by omega), card_cosetAP hq (by omega), one_mul]
    exact hsplit.symm
  · rw [hadd, card_cosetAP hq (by omega), card_cosetAP hq (by omega), card_cosetAP hq (by omega)]
    omega

/-- Non-abelian failure in `S₃ = Equiv.Perm (Fin 3)` (order `6`): both two-sided stabilizer Kneser
(`4 + 1 < 2 + 4`) and right-coset expansion by the left stabilizer `HL` (`4 + 2 < 2 + 6`) fail. -/
theorem exists_nonabelian_twoSided_kneser_failure_perm3 :
    ∃ A B : Finset (Equiv.Perm (Fin 3)),
      A.Nonempty ∧ B.Nonempty ∧
      let HL := univ.filter fun g : Equiv.Perm (Fin 3) => ∀ s ∈ A * B, g * s ∈ A * B
      let H2 := univ.filter fun g : Equiv.Perm (Fin 3) =>
        (∀ s ∈ A * B, g * s ∈ A * B) ∧ (∀ s ∈ A * B, s * g ∈ A * B)
      #H2 = 1 ∧ #(A * B) + #H2 < #A + #B ∧ #(A * B) + #HL < #(A * HL) + #(B * HL) := by
  refine ⟨{1, Equiv.swap 0 1}, univ.filter fun σ : Equiv.Perm (Fin 3) => σ 0 ≠ 2, ?_⟩
  decide

/-- Non-abelian failure of single-sided Kneser in `S₄ = Equiv.Perm (Fin 4)` (order `24`): there
exist nonempty `A, B` with trivial left stabilizer `#HL = 1` yet `#(A * B) + #HL < #A + #B`
(`6 + 1 < 6 + 2`), and symmetrically with trivial right stabilizer `#HR = 1`. -/
theorem exists_nonabelian_left_right_kneser_failure_perm4 :
    (∃ A B : Finset (Equiv.Perm (Fin 4)),
      A.Nonempty ∧ B.Nonempty ∧
      #{g : Equiv.Perm (Fin 4) | ∀ s ∈ A * B, g * s ∈ A * B} = 1 ∧
      #(A * B) + #{g : Equiv.Perm (Fin 4) | ∀ s ∈ A * B, g * s ∈ A * B} < #A + #B) ∧
    (∃ A B : Finset (Equiv.Perm (Fin 4)),
      A.Nonempty ∧ B.Nonempty ∧
      #{g : Equiv.Perm (Fin 4) | ∀ s ∈ A * B, s * g ∈ A * B} = 1 ∧
      #(A * B) + #{g : Equiv.Perm (Fin 4) | ∀ s ∈ A * B, s * g ∈ A * B} < #A + #B) := by
  let A₀ : Finset (Equiv.Perm (Fin 4)) := univ.filter fun σ =>
    (σ 2 = 1 ∧ σ 3 = 0) ∨ (σ 2 = 0 ∧ σ 3 = 2) ∨ (σ 2 = 2 ∧ σ 3 = 3)
  let B₀ : Finset (Equiv.Perm (Fin 4)) := {1, Equiv.swap 0 1}
  have hB₀_card : #B₀ = 2 := card_pair (by decide)
  have hB₀_ne : B₀.Nonempty := ⟨1, mem_insert_self _ _⟩
  have hA₀B₀ : A₀ * B₀ = A₀ := Subset.antisymm (fun x hx => by
    obtain ⟨σ, hσ, τ, hτ, rfl⟩ := mem_mul.mp hx
    have hτ23 : τ 2 = 2 ∧ τ 3 = 3 :=
      (mem_insert.mp hτ).elim (fun h => h ▸ ⟨rfl, rfl⟩) fun h => mem_singleton.mp h ▸ by decide
    simpa only [A₀, mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply, hτ23.1, hτ23.2] using hσ)
    fun σ hσ => mem_mul.mpr ⟨σ, hσ, 1, mem_insert_self _ _, mul_one σ⟩
  let p10 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  let p02 : Equiv.Perm (Fin 4) := Equiv.swap 2 3 * Equiv.swap 0 2
  have hp10v : p10 2 = 1 ∧ p10 3 = 0 := by decide
  have hp02v : p02 2 = 0 ∧ p02 3 = 2 := by decide
  have hp1 : (1 : Equiv.Perm (Fin 4)) ∈ A₀ :=
    mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have hA₀_ne : A₀.Nonempty := ⟨1, hp1⟩
  have hHL : univ.filter (fun g : Equiv.Perm (Fin 4) => ∀ s ∈ A₀, g * s ∈ A₀) = {1} := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun hg => Equiv.ext fun x => ?_, fun h => h ▸ fun s hs => by rwa [one_mul]⟩
    have h10 := (mem_filter.mp (hg p10 (mem_filter.mpr ⟨mem_univ _, Or.inl hp10v⟩))).2
    have h02 := (mem_filter.mp (hg p02 (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl hp02v)⟩))).2
    have h23 := (mem_filter.mp (hg 1 hp1)).2
    simp only [Equiv.Perm.mul_apply, hp10v.1, hp10v.2, hp02v.1, hp02v.2, mul_one] at h10 h02 h23
    have hvals : g 0 = 0 ∧ g 1 = 1 ∧ g 2 = 2 ∧ g 3 = 3 := by grind
    match x with
    | ⟨0, _⟩ => exact hvals.1
    | ⟨1, _⟩ => exact hvals.2.1
    | ⟨2, _⟩ => exact hvals.2.2.1
    | ⟨3, _⟩ => exact hvals.2.2.2
  have hB₀_inv : B₀⁻¹ = B₀ := by
    simp only [B₀, inv_insert, inv_singleton, inv_one, Equiv.swap_inv]
  have hBA : B₀ * A₀⁻¹ = A₀⁻¹ := by rw [← hB₀_inv, ← mul_inv_rev, hA₀B₀]
  have hHR : univ.filter (fun g : Equiv.Perm (Fin 4) => ∀ s ∈ A₀⁻¹, s * g ∈ A₀⁻¹) = {1} := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun hg => inv_eq_one.mp (mem_singleton.mp
        (hHL ▸ mem_filter.mpr ⟨mem_univ _, fun s hs => ?_⟩)),
      fun h => h ▸ fun s hs => by rwa [mul_one]⟩
    have := mem_inv'.mp (hg s⁻¹ (mem_inv'.mpr (by rwa [inv_inv])))
    rwa [mul_inv_rev, inv_inv] at this
  refine ⟨⟨A₀, B₀, hA₀_ne, hB₀_ne, by rw [hA₀B₀, hHL, card_singleton], ?_⟩,
    ⟨B₀, A₀⁻¹, hB₀_ne, hA₀_ne.inv, by rw [hBA, hHR, card_singleton], ?_⟩⟩
  · rw [hA₀B₀, hHL, card_singleton, hB₀_card]
    omega
  · rw [hBA, hHR, card_singleton, hB₀_card]
    omega

end Cslib.Combinatorics.Additive
