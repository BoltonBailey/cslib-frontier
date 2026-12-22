/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.DicksonClassification
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Bilinear Forms on `𝔽₂ⁿ` and Quadratic Fiber Weight Counts

This module establishes the exact cardinality of `RM(2, n)` (`card_boolAlgDeg_le_two`), canonical
upper-triangular quadratic lifts `quadOfAlt` of alternating symmetric `𝔽₂`-bilinear forms
(`IsAltSymBilin` from `Basic`), and the exact fiber count `card_fiber_weight_of_alt` of quadratic
Boolean functions of non-balanced weight over a fixed alternating form.

## Main results

* `Cslib.BooleanAnalysis.DicksonBent.boolAlgDeg_le_two_of_quadPolarForm_add_right`:
  additivity of the polar form implies algebraic degree at most two.
* `Cslib.BooleanAnalysis.DicksonBent.card_boolAlgDeg_le_two`: the exact cardinality
  `2 ^ (1 + n + n.choose 2)` of the second-order Reed–Muller code `RM(2, n)`.

## Implementation notes

* Every alternating bilinear form `B` lifts canonically to the quadratic Boolean function
  `quadOfAlt B x = ∑_{i < j} B(e_i, e_j) x_i x_j` with `quadPolarForm (quadOfAlt B) = B`.
* The fiber `{f | deg(f) ≤ 2, quadPolarForm f = B}` is an affine translate `f₀ + ⟨·, α⟩ + c`, so
  counting codewords of weight `2 ^ (n - 1) ∓ 2 ^ (n - 1 - h)` reduces directly to the flat Walsh
  support of `f₀` from `quadratic_boolWalshSum_spectrum`.
-/

assert_not_exists Real

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset

public section

/-! ### Cardinality of `RM(2, n)` and alternating bilinear forms -/

/-- Exact cardinality of the second-order binary Reed–Muller code `RM(2, n)`. -/
theorem card_boolAlgDeg_le_two (n : ℕ) :
    (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 => boolAlgDeg f ≤ 2).card =
      2 ^ (1 + n + n.choose 2) := by
  let S2 : Finset (Finset (Fin n)) := univ.filter fun S : Finset (Fin n) => S.card ≤ 2
  -- Partition `S2` by monomial size `0`, `1`, `2`.
  have hS2_card : S2.card = 1 + n + n.choose 2 := by
    have hsplit : S2 = (univ.powersetCard 0 ∪ univ.powersetCard 1) ∪ univ.powersetCard 2 := by
      ext S
      simp only [S2, mem_filter, mem_univ, true_and, mem_union, mem_powersetCard,
        Finset.subset_univ]
      omega
    have hd01 : Disjoint (univ.powersetCard 0 : Finset (Finset (Fin n))) (univ.powersetCard 1) := by
      rw [Finset.disjoint_left]
      intro S h0 h1
      have c0 := (mem_powersetCard.mp h0).2
      have c1 := (mem_powersetCard.mp h1).2
      omega
    have hd012 : Disjoint ((univ.powersetCard 0 : Finset (Finset (Fin n))) ∪ univ.powersetCard 1)
        (univ.powersetCard 2) := by
      rw [Finset.disjoint_left]
      intro S h01 h2
      have c2 := (mem_powersetCard.mp h2).2
      rcases mem_union.mp h01 with h0 | h1
      · have c0 := (mem_powersetCard.mp h0).2
        omega
      · have c1 := (mem_powersetCard.mp h1).2
        omega
    rw [hsplit, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    simp
  -- Functions of degree `≤ 2` biject with coefficient tables `S2 → ZMod 2`.
  have hbij : (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 => boolAlgDeg f ≤ 2).card =
      (univ : Finset (S2 → ZMod 2)).card := by
    refine Finset.card_bij (fun f _ (S : S2) => boolAnfCoeff f S.val) ?_ ?_ ?_
    · intro _ _
      exact mem_univ _
    · intro f₁ hf₁ f₂ hf₂ heq
      have hd₁ : boolAlgDeg f₁ ≤ 2 := (mem_filter.mp hf₁).2
      have hd₂ : boolAlgDeg f₂ ≤ 2 := (mem_filter.mp hf₂).2
      ext x
      rw [anf_expansion f₁ x, anf_expansion f₂ x]
      refine sum_congr rfl fun S _ => ?_
      by_cases hS : S.card ≤ 2
      · have hmem : S ∈ S2 := mem_filter.mpr ⟨mem_univ _, hS⟩
        rw [congrFun heq ⟨S, hmem⟩]
      · rw [(boolAlgDeg_le_iff f₁ 2).mp hd₁ S (by omega),
          (boolAlgDeg_le_iff f₂ 2).mp hd₂ S (by omega)]
    · intro c _
      let f : (Fin n → ZMod 2) → ZMod 2 :=
        fun x => ∑ S : Finset (Fin n),
          (if hS : S ∈ S2 then c ⟨S, hS⟩ else 0) * ∏ i ∈ S, x i
      refine ⟨f, ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        refine boolAlgDeg_le_of_sum_monomials f (fun S => if hS : S ∈ S2 then c ⟨S, hS⟩ else 0)
          ?_ (fun _ => rfl)
        intro S hS
        have hnot : S ∉ S2 := by
          simp only [S2, mem_filter, mem_univ, true_and, not_le]
          exact hS
        simp [hnot]
      · ext ⟨S, hS⟩
        rw [boolAnfCoeff_unique f (fun T => if hT : T ∈ S2 then c ⟨T, hT⟩ else 0) (fun _ => rfl) S]
        simp [hS]
  rw [hbij, Finset.card_univ, Fintype.card_pi]
  simp [hS2_card]

/-! ### Canonical quadratic lift and fiber weight counts -/

private def quadOfAlt {n : ℕ} (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
    B (Pi.single i 1) (Pi.single j 1) * (x i * x j)

private theorem boolAlgDeg_quadOfAlt_le {n : ℕ}
    (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2) :
    boolAlgDeg (quadOfAlt B) ≤ 2 :=
  boolAlgDeg_sum_le univ _ fun i _ =>
    boolAlgDeg_sum_le _ _ fun j _ =>
      (boolAlgDeg_const_mul_le _ _).trans <|
        (boolAlgDeg_mul_le _ _).trans
          (Nat.add_le_add (boolAlgDeg_coord_le_one i) (boolAlgDeg_coord_le_one j))

private theorem quadPolarForm_quadOfAlt {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B) :
    quadPolarForm (quadOfAlt B) = B := by
  ext u v
  have hpair : ∀ x₁ x₂ y₁ y₂ : ZMod 2,
      (x₁ + y₁) * (x₂ + y₂) + x₁ * x₂ + y₁ * y₂ = x₁ * y₂ + y₁ * x₂ :=
    fun x₁ x₂ y₁ y₂ => by
      fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;> rfl
  have hpol : quadPolarForm (quadOfAlt B) u v =
      ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
        B (Pi.single i 1) (Pi.single j 1) * (u i * v j + v i * u j) := by
    unfold quadPolarForm quadOfAlt
    simp only [← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.zero_apply, mul_zero, add_zero]
    rw [← mul_add, ← mul_add]
    congr 1
    exact hpair (u i) (u j) (v i) (v j)
  rw [hpol]
  -- Expand `B u v` in the standard basis and split into upper (`i < j`) and lower (`j < i`) parts.
  have hu : u = ∑ i : Fin n, u i • Pi.single i (1 : ZMod 2) := by
    ext k
    simp [Pi.single_apply]
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ZMod 2) := by
    ext k
    simp [Pi.single_apply]
  conv_rhs => rw [hu, hv, isAltSymBilin_sum_left hB]
  have hBexp : (∑ i : Fin n, B (u i • Pi.single i 1) (∑ j : Fin n, v j • Pi.single j 1)) =
      ∑ i : Fin n, ∑ j : Fin n, B (Pi.single i 1) (Pi.single j 1) * (u i * v j) := by
    refine sum_congr rfl fun i _ => ?_
    rw [isAltSymBilin_sum_right hB]
    refine sum_congr rfl fun j _ => ?_
    rw [isAltSymBilin_smul_left hB, isAltSymBilin_smul_right hB]
    ring
  rw [hBexp]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, B (Pi.single i 1) (Pi.single j 1) * (u i * v j)) =
      (∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
        B (Pi.single i 1) (Pi.single j 1) * (u i * v j)) +
      (∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => j < i),
        B (Pi.single i 1) (Pi.single j 1) * (u i * v j)) := by
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hdisj : Disjoint (univ.filter fun j : Fin n => i < j)
        (univ.filter fun j : Fin n => j < i) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_lt] at hnot
    have hij : i = j := le_antisymm hnot.2 hnot.1
    subst hij
    rw [hB.self_zero, zero_mul]
  rw [hsplit]
  have hswap : (∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => j < i),
        B (Pi.single i 1) (Pi.single j 1) * (u i * v j)) =
      ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
        B (Pi.single i 1) (Pi.single j 1) * (v i * u j) := by
    have h1 : ∀ f : Fin n → Fin n → ZMod 2,
        (∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => j < i), f i j) =
        ∑ j : Fin n, ∑ i ∈ univ.filter (fun i : Fin n => j < i), f i j := fun f => by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [h1]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hB.symm (Pi.single j 1) (Pi.single i 1), mul_comm (u j) (v i)]
  rw [hswap]
  sum_ring

/-- A Boolean function with additive polar form has degree at most two.
Subtract a quadratic lift of the polar form to leave an affine function. -/
theorem boolAlgDeg_le_two_of_quadPolarForm_add_right {n : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2}
    (h : ∀ u v w, quadPolarForm f u (v + w) = quadPolarForm f u v + quadPolarForm f u w) :
    boolAlgDeg f ≤ 2 := by
  have hb : IsAltSymBilin (quadPolarForm f) :=
    ⟨h, quadPolarForm_symm f, quadPolarForm_self f⟩
  let g := quadOfAlt (quadPolarForm f)
  have hz : ∀ u v, quadPolarForm (fun x => f x + g x) u v = 0 := by
    intro u v
    rw [quadPolarForm_add, show quadPolarForm g = _ from quadPolarForm_quadOfAlt hb,
      CharTwo.add_self_eq_zero]
  obtain ⟨a, ha⟩ := eq_dotProduct_add_of_quadPolarForm_eq_zero hz
  have hf : f = ((fun x => dotProduct x a) + (fun _ => f 0 + g 0)) + g := by
    funext x
    simp only [Pi.add_apply, ← ha x, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hf]
  exact (boolAlgDeg_add_le _ _).trans (max_le
    ((boolAlgDeg_add_le _ _).trans (max_le ((boolAlgDeg_dotProduct_le_one a).trans (by decide))
      (by simp [boolAlgDeg_const]))) (boolAlgDeg_quadOfAlt_le _))

theorem card_fiber_weight_of_alt {n h : ℕ} (hh1 : 1 ≤ h) (hhn : 2 * h ≤ n)
    (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2) (hB : IsAltSymBilin B)
    (hrad : (univ.filter fun u : Fin n → ZMod 2 => ∀ v, B u v = 0).card = 2 ^ (n - 2 * h)) :
    (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ quadPolarForm f = B ∧
      boolHammingWeight f = 2 ^ (n - 1) - 2 ^ (n - 1 - h)).card = 2 ^ (2 * h) ∧
    (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ quadPolarForm f = B ∧
      boolHammingWeight f = 2 ^ (n - 1) + 2 ^ (n - 1 - h)).card = 2 ^ (2 * h) := by
  -- Step 1: Take the canonical lift `f₀ = quadOfAlt B` and extract its flat Walsh spectrum.
  let f₀ := quadOfAlt B
  have hf₀ : boolAlgDeg f₀ ≤ 2 := boolAlgDeg_quadOfAlt_le B
  have hpol₀ : quadPolarForm f₀ = B := quadPolarForm_quadOfAlt hB
  have hfr : Module.finrank (ZMod 2) (polarRadical f₀ hf₀) = n - 2 * h := by
    classical
    refine finrank_eq_of_card_submodule (polarRadical f₀ hf₀) ?_
    simpa [polarRadical, hpol₀] using hrad
  have hrank : 2 * h + Module.finrank (ZMod 2) (polarRadical f₀ hf₀) = n := by omega
  obtain ⟨_, hS_card, hspec_sq, _⟩ := quadratic_boolWalshSum_spectrum hf₀ hrank
  have hval_pm : ∀ α : Fin n → ZMod 2, boolWalshSum f₀ α ≠ 0 →
      boolWalshSum f₀ α = (2 : ℤ) ^ (n - h) ∨ boolWalshSum f₀ α = -((2 : ℤ) ^ (n - h)) := by
    intro α hne
    have hsq := hspec_sq α hne
    rw [show 2 * n - 2 * h = (n - h) * 2 by omega, pow_mul] at hsq
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  -- Step 2: Characterize the fiber over `B` as affine translates `f₀ + ⟨·, α⟩ + c`.
  have hfib_iff : ∀ f : (Fin n → ZMod 2) → ZMod 2,
      (boolAlgDeg f ≤ 2 ∧ quadPolarForm f = B) ↔
        ∃ (α : Fin n → ZMod 2) (c : ZMod 2), ∀ x, f x = f₀ x + dotProduct x α + c := fun f => by
    constructor
    · rintro ⟨_, hpol⟩
      have hg0 : ∀ u v, quadPolarForm (fun x => f x + f₀ x) u v = 0 := fun u v => by
        rw [quadPolarForm_add, hpol, hpol₀, CharTwo.add_self_eq_zero]
      obtain ⟨α, hα⟩ := eq_dotProduct_add_of_quadPolarForm_eq_zero hg0
      refine ⟨α, f 0 + f₀ 0, fun x => ?_⟩
      apply CharTwo.add_eq_zero.mp
      calc f x + (f₀ x + dotProduct x α + (f 0 + f₀ 0))
          = (f x + f₀ x) + (dotProduct x α + (f 0 + f₀ 0)) := by ring
        _ = 0 := by rw [hα x, CharTwo.add_self_eq_zero]
    · rintro ⟨α, c, hfeq⟩
      refine ⟨?_, ?_⟩
      · rw [show f = (f₀ + (fun x => dotProduct x α)) + (fun _ => c) from funext hfeq]
        refine (boolAlgDeg_add_le _ _).trans
          (max_le ((boolAlgDeg_add_le _ _).trans
              (max_le hf₀ ((boolAlgDeg_dotProduct_le_one α).trans (by omega)))) ?_)
        rw [boolAlgDeg_const]
        exact Nat.zero_le 2
      · ext u v
        rw [funext hfeq, quadPolarForm_add, quadPolarForm_const, add_zero, quadPolarForm_add,
          quadPolarForm_dotProduct, add_zero, hpol₀]
  -- Step 3: Biject each sign class `boolWalshSum f 0 = ± 2 ^ (n - h)` with the Walsh support.
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ (n - h) := by positivity
  have hbij_sign : ∀ s : ℤ, s = 1 ∨ s = -1 →
      (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
        boolAlgDeg f ≤ 2 ∧ quadPolarForm f = B ∧
        boolWalshSum f 0 = s * (2 : ℤ) ^ (n - h)).card = 2 ^ (2 * h) := fun s hs => by
    rw [← hS_card]
    symm
    refine Finset.card_bij
      (fun α _ x => f₀ x + dotProduct x α +
        if boolWalshSum f₀ α = s * (2 : ℤ) ^ (n - h) then 0 else 1) ?_ ?_ ?_
    · intro α hα
      let c : ZMod 2 := if boolWalshSum f₀ α = s * (2 : ℤ) ^ (n - h) then 0 else 1
      have hfib := (hfib_iff (fun x => f₀ x + dotProduct x α + c)).mpr ⟨α, c, fun _ => rfl⟩
      refine mem_filter.mpr ⟨mem_univ _, hfib.1, hfib.2, ?_⟩
      rw [boolWalshSum_add_affine_zero]
      rcases hval_pm α (mem_filter.mp hα).2 with hval | hval <;> rcases hs with rfl | rfl
      · simp [hval, zmod2Sign_zero]
      · simp [hval, show (2 : ℤ) ^ (n - h) ≠ -((2 : ℤ) ^ (n - h)) by omega, zmod2Sign_one]
      · simp [hval, show -((2 : ℤ) ^ (n - h)) ≠ (2 : ℤ) ^ (n - h) by omega, zmod2Sign_one]
      · simp [hval, zmod2Sign_zero]
    · intro α₁ _ α₂ _ heq
      have h0 := congrFun heq 0
      simp only [zero_dotProduct, add_zero] at h0
      have hc_eq : (if boolWalshSum f₀ α₁ = s * (2 : ℤ) ^ (n - h) then (0 : ZMod 2) else 1) =
          if boolWalshSum f₀ α₂ = s * (2 : ℤ) ^ (n - h) then 0 else 1 := by
        simpa [CharTwo.add_cancel_left] using congrArg (f₀ 0 + ·) h0
      ext i
      have hi := congrFun heq (Pi.single i 1)
      rw [hc_eq] at hi
      have h1 := congrArg (· + if boolWalshSum f₀ α₂ = s * (2 : ℤ) ^ (n - h) then 0 else 1) hi
      simp only [CharTwo.add_cancel_right] at h1
      simpa [dotProduct, Pi.single_apply, CharTwo.add_cancel_left] using
        congrArg (f₀ (Pi.single i 1) + ·) h1
    · intro f hf
      rcases (mem_filter.mp hf).2 with ⟨hdeg, hpol, hws⟩
      obtain ⟨α, c, hfeq⟩ := (hfib_iff f).mp ⟨hdeg, hpol⟩
      rw [show f = fun x => f₀ x + dotProduct x α + c from funext hfeq,
        boolWalshSum_add_affine_zero] at hws
      have hne : boolWalshSum f₀ α ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hws
        rcases hs with rfl | rfl <;> omega
      refine ⟨α, mem_filter.mpr ⟨mem_univ _, hne⟩, funext fun x => ?_⟩
      rw [hfeq x]
      congr 1
      rcases ZMod.eq_zero_or_one c with rfl | rfl
      · rw [zmod2Sign_zero, one_mul] at hws
        simp [hws]
      · rw [zmod2Sign_one, neg_one_mul] at hws
        have hne_val : boolWalshSum f₀ α ≠ s * (2 : ℤ) ^ (n - h) := by
          rcases hs with rfl | rfl <;> omega
        simp [hne_val]
  have hsub : n - 1 - h = (n - h) - 1 := by omega
  refine ⟨?_, ?_⟩
  · rw [← hbij_sign 1 (Or.inl rfl)]
    congr 1
    ext f
    simp [hsub, boolHammingWeight_eq_sub_iff_walsh_zero (d := n - h) (by omega) (by omega)
      (by omega) f]
  · rw [← hbij_sign (-1) (Or.inr rfl)]
    congr 1
    ext f
    simp [hsub, boolHammingWeight_eq_add_iff_walsh_zero (d := n - h) (by omega) (by omega) f]

end

end Cslib.BooleanAnalysis.DicksonBent
