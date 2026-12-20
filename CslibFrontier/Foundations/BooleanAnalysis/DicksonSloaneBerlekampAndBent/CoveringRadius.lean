/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic

import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.DicksonNormalForm
import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.DicksonClassification
import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.BentDuality
import CslibFrontier.Foundations.Data.Finset.Involution
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covering Radius of `RM(1, n)` and the Berlekamp–Welch `n = 5` Theorem

This module formalizes the distance `rm1Dist` and covering radius `rm1CoveringRadius` of the
first-order binary Reed–Muller code `RM(1, n)`:

* exact even-variable covering radius `rm1CoveringRadius (2 * k) = 2 ^ (2 * k - 1) - 2 ^ (k - 1)`,
  attained by `f` iff `IsBent f` (`rm1CoveringRadius_even_and_iff_isBent`);
* odd-variable Parseval pincer and exact quadratic covering radius `2 ^ (2 * k) - 2 ^ k`
  (`rm1CoveringRadius_odd_pincer`);
* exact values `rm1CoveringRadius 1 = 0`, `rm1CoveringRadius 3 = 2`, and the Berlekamp–Welch (1972)
  theorem `rm1CoveringRadius 5 = 12` (`rm1CoveringRadius_one_three_five`).

## Main definitions

* `Cslib.BooleanAnalysis.DicksonBent.rm1Dist`
* `Cslib.BooleanAnalysis.DicksonBent.rm1CoveringRadius`

## Main results

* `Cslib.BooleanAnalysis.DicksonBent.rm1CoveringRadius_even_and_iff_isBent`
* `Cslib.BooleanAnalysis.DicksonBent.rm1CoveringRadius_odd_pincer`
* `Cslib.BooleanAnalysis.DicksonBent.titsworth_fourth_moment`
* `Cslib.BooleanAnalysis.DicksonBent.rm1CoveringRadius_one`
* `Cslib.BooleanAnalysis.DicksonBent.rm1CoveringRadius_three`
* `Cslib.BooleanAnalysis.DicksonBent.rm1CoveringRadius_five`
* `Cslib.BooleanAnalysis.DicksonBent.rm1CoveringRadius_one_three_five`

## Implementation notes

* The fundamental link between nonlinearity and the peak Walsh coefficient is the exact integer
  identity `2 * rm1Dist f + sup_α |boolWalshSum f α| = 2 ^ n` (`two_mul_rm1Dist_add_sup_walsh`).
* The `n = 5` impossibility proof rules out `rm1Dist f = 13` (which forces `|W_f(α)| ≤ 6` for all
  `α`) by combining the mod-`4` Walsh congruence, Parseval's identity (forcing `28` values with
  `W_f(α)² = 36` and `4` with `W_f(α)² = 4`, so `∑ W_f(α)⁴ = 36,352`), and Titsworth's fourth-moment
  identity (`titsworth_fourth_moment`), which gives `∑ W_f(α)⁴ ≥ 48,640`.
-/

assert_not_exists Real

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset

public section

/-! ### Distance to `RM(1, n)` and covering radius definitions -/

/-- Distance (nonlinearity) `min_{α, c} #{x | f x ≠ x ⬝ᵥ α + c}` of `f` to `RM(1, n)`. -/
@[expose] def rm1Dist {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : ℕ :=
  univ.inf' univ_nonempty fun p : (Fin n → ZMod 2) × ZMod 2 =>
    (univ.filter fun x : Fin n → ZMod 2 => f x ≠ dotProduct x p.fst + p.snd).card

/-- Covering radius `max_f rm1Dist f` of the first-order binary Reed–Muller code `RM(1, n)`. -/
@[expose] def rm1CoveringRadius (n : ℕ) : ℕ :=
  univ.sup (@rm1Dist n)

private theorem rm1Dist_pair_walsh {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (α : Fin n → ZMod 2) (c : ZMod 2) :
    (2 : ℤ) * ((univ.filter fun x : Fin n → ZMod 2 => f x ≠ dotProduct x α + c).card : ℤ) =
      (2 : ℤ) ^ n - zmod2Sign c * boolWalshSum f α := by
  have h2 := boolWalshSum_zero_eq (fun x => f x + dotProduct x α + c)
  rw [boolWalshSum_add_affine_zero f α c] at h2
  have hwt : boolHammingWeight (fun x => f x + dotProduct x α + c) =
      (univ.filter fun x : Fin n → ZMod 2 => f x ≠ dotProduct x α + c).card := by
    unfold boolHammingWeight
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, ne_eq, add_assoc, CharTwo.add_eq_zero]
  rw [hwt] at h2
  linarith only [h2]

private theorem two_mul_rm1Dist_add_sup_walsh {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    2 * rm1Dist f + univ.sup (fun α : Fin n → ZMod 2 => (boolWalshSum f α).natAbs) = 2 ^ n := by
  refine le_antisymm ?_ ?_
  · obtain ⟨α, _, hα⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin n → ZMod 2)) univ_nonempty
      (fun α => (boolWalshSum f α).natAbs)
    let c : ZMod 2 := if 0 ≤ boolWalshSum f α then 0 else 1
    have hrel := rm1Dist_pair_walsh f α c
    have hsign : zmod2Sign c * boolWalshSum f α = ((boolWalshSum f α).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      dsimp only [c]
      split_ifs with h
      · rw [zmod2Sign_zero, one_mul, abs_of_nonneg h]
      · rw [zmod2Sign_one, neg_one_mul, abs_of_neg (not_le.mp h)]
    have hle := Finset.inf'_le (f := fun p : (Fin n → ZMod 2) × ZMod 2 =>
      (univ.filter fun x : Fin n → ZMod 2 => f x ≠ dotProduct x p.fst + p.snd).card)
      (mem_univ (α, c))
    change rm1Dist f ≤ _ at hle
    rw [hα]
    exact_mod_cast (by linarith only [hrel, hsign, Nat.cast_le (α := ℤ).mpr hle] :
      (2 : ℤ) * (rm1Dist f : ℤ) + ((boolWalshSum f α).natAbs : ℤ) ≤ (2 : ℤ) ^ n)
  · obtain ⟨⟨α, c⟩, _, hp⟩ := Finset.exists_mem_eq_inf' univ_nonempty
      (fun p : (Fin n → ZMod 2) × ZMod 2 =>
        (univ.filter fun x : Fin n → ZMod 2 => f x ≠ dotProduct x p.fst + p.snd).card)
    have hrel := rm1Dist_pair_walsh f α c
    change rm1Dist f = _ at hp
    rw [← hp] at hrel
    have hsign : zmod2Sign c * boolWalshSum f α ≤ ((boolWalshSum f α).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      rcases ZMod.eq_zero_or_one c with rfl | rfl
      · simpa [zmod2Sign_zero] using le_abs_self (boolWalshSum f α)
      · simpa [zmod2Sign_one] using neg_le_abs (boolWalshSum f α)
    have hge_nat : 2 ^ n ≤ 2 * rm1Dist f + (boolWalshSum f α).natAbs := by
      exact_mod_cast (by linarith only [hrel, hsign] :
        (2 : ℤ) ^ n ≤ (2 : ℤ) * (rm1Dist f : ℤ) + ((boolWalshSum f α).natAbs : ℤ))
    have hsup_ge := Finset.le_sup (f := fun β : Fin n → ZMod 2 => (boolWalshSum f β).natAbs)
      (mem_univ α)
    omega

private theorem exists_walsh_sq_ge {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    ∃ α : Fin n → ZMod 2, (2 : ℤ) ^ n ≤ boolWalshSum f α ^ 2 := by
  by_contra hlt
  push Not at hlt
  have hsum := Finset.sum_lt_sum_of_nonempty (univ_nonempty (α := Fin n → ZMod 2)) fun α _ => hlt α
  rw [sum_boolWalshSum_sq f, Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, two_mul] at hsum
  exact lt_irrefl _ hsum

private theorem pow_le_natAbs_of_two_mul_pow_le_sq {z : ℤ} {m : ℕ}
    (h : (2 : ℤ) ^ (2 * m) ≤ z ^ 2) : 2 ^ m ≤ z.natAbs := by
  refine (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ?_
  exact_mod_cast (by rwa [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm m 2, Int.natAbs_sq] :
    ((2 ^ m : ℕ) : ℤ) ^ 2 ≤ (z.natAbs : ℤ) ^ 2)

private theorem natAbs_eq_two_pow_of_sq_eq {z : ℤ} {m : ℕ}
    (h : z ^ 2 = (2 : ℤ) ^ (2 * m)) : z.natAbs = 2 ^ m := by
  refine Nat.pow_left_injective (by decide : 2 ≠ 0) ?_
  exact_mod_cast (by rw [Int.natAbs_sq, h, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm m 2] :
    (z.natAbs : ℤ) ^ 2 = ((2 ^ m : ℕ) : ℤ) ^ 2)

/-! ### Even and odd covering radius theorems -/

/-- **Exact covering radius of `RM(1, 2k)` (`1 ≤ k`, Rothaus 1976):**
`rm1CoveringRadius (2 * k) = 2 ^ (2 * k - 1) - 2 ^ (k - 1)`, attained by `f` iff `IsBent f`. -/
theorem rm1CoveringRadius_even_and_iff_isBent {k : ℕ} (hk : 1 ≤ k) :
    rm1CoveringRadius (2 * k) = 2 ^ (2 * k - 1) - 2 ^ (k - 1) ∧
    ∀ f : (Fin (2 * k) → ZMod 2) → ZMod 2,
      rm1Dist f = 2 ^ (2 * k - 1) - 2 ^ (k - 1) ↔ IsBent f := by
  have h2_2k : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := (mul_pow_sub_one (by omega) 2).symm
  have h2_k : 2 ^ k = 2 * 2 ^ (k - 1) := (mul_pow_sub_one (by omega) 2).symm
  have hle_pow : 2 ^ (k - 1) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hiff : ∀ f : (Fin (2 * k) → ZMod 2) → ZMod 2,
      rm1Dist f = 2 ^ (2 * k - 1) - 2 ^ (k - 1) ↔ IsBent f := fun f => by
    have hrel := two_mul_rm1Dist_add_sup_walsh f
    refine ⟨fun hdist α => ?_, fun hbent => ?_⟩
    · have hsup_eq : univ.sup (fun β : Fin (2 * k) → ZMod 2 => (boolWalshSum f β).natAbs) =
          2 ^ k := by omega
      have hle_all : ∀ β : Fin (2 * k) → ZMod 2, boolWalshSum f β ^ 2 ≤ (2 : ℤ) ^ (2 * k) :=
        fun β => by
          have h2 : ((boolWalshSum f β).natAbs : ℤ) ^ 2 ≤ ((2 : ℤ) ^ k) ^ 2 := by
            exact_mod_cast Nat.pow_le_pow_left
              (hsup_eq ▸ Finset.le_sup (f := fun γ => (boolWalshSum f γ).natAbs) (mem_univ β)) 2
          rwa [Int.natAbs_sq, ← pow_mul, mul_comm k 2] at h2
      by_contra hne
      have hsum := Finset.sum_lt_sum (fun β _ => hle_all β)
        ⟨α, mem_univ α, lt_of_le_of_ne (hle_all α) hne⟩
      rw [sum_boolWalshSum_sq f, Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, two_mul] at hsum
      exact lt_irrefl _ hsum
    · have hsup_eq : univ.sup (fun α : Fin (2 * k) → ZMod 2 => (boolWalshSum f α).natAbs) =
          2 ^ k :=
        le_antisymm (Finset.sup_le fun α _ => (natAbs_eq_two_pow_of_sq_eq (hbent α)).le)
          (natAbs_eq_two_pow_of_sq_eq (hbent 0) ▸
            Finset.le_sup (f := fun β => (boolWalshSum f β).natAbs) (mem_univ 0))
      omega
  refine ⟨le_antisymm (Finset.sup_le fun f _ => ?_) ?_, hiff⟩
  · obtain ⟨α, hα⟩ := exists_walsh_sq_ge f
    have hsup_ge := (pow_le_natAbs_of_two_mul_pow_le_sq hα).trans
      (Finset.le_sup (f := fun β : Fin (2 * k) → ZMod 2 => (boolWalshSum f β).natAbs) (mem_univ α))
    have hrel := two_mul_rm1Dist_add_sup_walsh f
    omega
  · obtain ⟨f₀, hf₀⟩ := (exists_isBent_iff_even (2 * k)).mpr ⟨k, two_mul k⟩
    exact (hiff f₀).mpr hf₀ ▸ Finset.le_sup (f := @rm1Dist (2 * k)) (mem_univ f₀)

/-- **Odd-variable `RM(1, 2k + 1)` covering-radius pincer and exact quadratic covering radius**
(`1 ≤ k`). -/
theorem rm1CoveringRadius_odd_pincer {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (2 * k) - 2 ^ k ≤ rm1CoveringRadius (2 * k + 1) ∧
    2 ^ (2 * k - 1) + 1 ≤ (2 ^ (2 * k) - rm1CoveringRadius (2 * k + 1)) ^ 2 ∧
    (univ.filter fun f : (Fin (2 * k + 1) → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2).sup rm1Dist = 2 ^ (2 * k) - 2 ^ k := by
  have h2_2k1 : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [pow_succ, mul_comm]
  have h2_k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  have hle_pow : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  set f₀ := dicksonNormalForm (2 * k + 1) k false 0
  have hf₀_deg : boolAlgDeg f₀ ≤ 2 := boolAlgDeg_dicksonNormalForm_le _ _ _ _
  obtain ⟨_, hf₀_card, hf₀_sq, _⟩ :=
    quadratic_boolWalshSum_spectrum hf₀_deg (finrank_polarRadical_dicksonNormalForm (by omega))
  have hf₀_dist : rm1Dist f₀ = 2 ^ (2 * k) - 2 ^ k := by
    have hrel := two_mul_rm1Dist_add_sup_walsh f₀
    have habs_eq : ∀ α : Fin (2 * k + 1) → ZMod 2, boolWalshSum f₀ α ≠ 0 →
        (boolWalshSum f₀ α).natAbs = 2 ^ (k + 1) := fun α h0 =>
      natAbs_eq_two_pow_of_sq_eq
        (by rw [hf₀_sq α h0, show 2 * (2 * k + 1) - 2 * k = 2 * (k + 1) by omega])
    obtain ⟨α, hα⟩ := Finset.card_pos.mp (hf₀_card.symm ▸ Nat.pow_pos (by omega : 0 < 2))
    have hsup_eq : univ.sup (fun β : Fin (2 * k + 1) → ZMod 2 => (boolWalshSum f₀ β).natAbs) =
        2 ^ (k + 1) :=
      le_antisymm
        (Finset.sup_le fun β _ =>
          if h0 : boolWalshSum f₀ β = 0 then by simp [h0] else (habs_eq β h0).le)
        (habs_eq α (mem_filter.mp hα).2 ▸
          Finset.le_sup (f := fun β => (boolWalshSum f₀ β).natAbs) (mem_univ α))
    omega
  refine ⟨hf₀_dist ▸ Finset.le_sup (f := @rm1Dist (2 * k + 1)) (mem_univ f₀), ?_, ?_⟩
  · obtain ⟨f, _, hf_eq⟩ := Finset.exists_mem_eq_sup
      (univ : Finset ((Fin (2 * k + 1) → ZMod 2) → ZMod 2)) univ_nonempty (@rm1Dist (2 * k + 1))
    rw [show rm1CoveringRadius (2 * k + 1) = rm1Dist f from hf_eq]
    obtain ⟨α, hα⟩ := exists_walsh_sq_ge f
    have hstrict : 2 ^ (2 * k + 1) < (boolWalshSum f α).natAbs ^ 2 :=
      lt_of_le_of_ne
        (by exact_mod_cast (by rwa [Int.natAbs_sq] :
          (2 : ℤ) ^ (2 * k + 1) ≤ ((boolWalshSum f α).natAbs : ℤ) ^ 2))
        fun heq => by
          obtain ⟨t, ht⟩ := even_of_sq_eq_two_pow heq.symm
          omega
    have h2dvd : (2 : ℤ) ∣ boolWalshSum f α := by
      have hpair := rm1Dist_pair_walsh f α 0
      rw [zmod2Sign_zero, one_mul, pow_succ] at hpair
      exact ⟨(2 : ℤ) ^ (2 * k) -
        ((univ.filter fun x : Fin (2 * k + 1) → ZMod 2 => f x ≠ dotProduct x α + 0).card : ℤ),
        by linarith only [hpair]⟩
    obtain ⟨m, hm⟩ := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h2dvd)
    have hrel := two_mul_rm1Dist_add_sup_walsh f
    rw [h2_2k1] at hrel
    have hsup_ge :
        2 * m ≤ univ.sup (fun β : Fin (2 * k + 1) → ZMod 2 => (boolWalshSum f β).natAbs) :=
      hm ▸ Finset.le_sup (f := fun β => (boolWalshSum f β).natAbs) (mem_univ α)
    rw [hm, show 2 ^ (2 * k + 1) = 4 * 2 ^ (2 * k - 1) by
        rw [show 2 * k + 1 = (2 * k - 1) + 2 by omega, pow_add]
        ring,
      show (2 * m) ^ 2 = 4 * m ^ 2 by ring] at hstrict
    exact (by omega : 2 ^ (2 * k - 1) + 1 ≤ m ^ 2).trans
      (Nat.pow_le_pow_left (by omega : m ≤ 2 ^ (2 * k) - rm1Dist f) 2)
  · refine le_antisymm (Finset.sup_le fun f hf => ?_)
      (hf₀_dist ▸ Finset.le_sup (f := @rm1Dist (2 * k + 1)) (mem_filter.mpr ⟨mem_univ _, hf₀_deg⟩))
    have hdeg := (mem_filter.mp hf).2
    obtain ⟨⟨h, ε, c⟩, ⟨hv, heq⟩, _⟩ := existsUnique_dicksonNormalForm f hdeg
    obtain ⟨hrank, _, _⟩ := dickson_invariants_and_weight hdeg hv heq
    obtain ⟨_, hspec_card, hspec_sq, _⟩ := quadratic_boolWalshSum_spectrum hdeg hrank
    obtain ⟨α, hα⟩ := Finset.card_pos.mp (hspec_card.symm ▸ Nat.pow_pos (by omega : 0 < 2))
    have hsup_ge := (pow_le_natAbs_of_two_mul_pow_le_sq (m := k + 1) (by
        rw [hspec_sq α (mem_filter.mp hα).2]
        have := hv.two_mul_le
        exact pow_le_pow_right₀ (by omega) (by omega))).trans
      (Finset.le_sup (f := fun β => (boolWalshSum f β).natAbs) (mem_univ α))
    have hrel := two_mul_rm1Dist_add_sup_walsh f
    omega

/-! ### Titsworth's fourth-moment identity and Berlekamp–Welch `n = 1, 3, 5` theorem -/

/-- **Titsworth's fourth-moment identity:** `∑ α, W_f(α)⁴ = 2ⁿ ∑ u, Δ_f(u)²`, relating the fourth
Walsh–Hadamard moment of a Boolean function `f` to the squared autocorrelation spectrum. -/
theorem titsworth_fourth_moment {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 4) =
      (2 : ℤ) ^ n * ∑ u : Fin n → ZMod 2,
        (∑ x : Fin n → ZMod 2, if f x + f (x + u) = 0 then (1 : ℤ) else -1) ^ 2 := by
  let Δ (u : Fin n → ZMod 2) : ℤ := ∑ x : Fin n → ZMod 2, zmod2Sign (f x + f (x + u))
  have horth : ∀ (g : (Fin n → ZMod 2) → ℤ) (v : Fin n → ZMod 2),
      (∑ y : Fin n → ZMod 2, ∑ α : Fin n → ZMod 2,
        g y * zmod2Sign (dotProduct α (y + v))) = (2 : ℤ) ^ n * g v := fun g v => by
    rw [Finset.sum_eq_single v]
    · rw [← Finset.mul_sum, show v + v = 0 from funext fun _ => CharTwo.add_self_eq_zero _,
        sum_zmod2Sign_dotProduct, ite_eq_left rfl, mul_comm]
    · intro y _ hyv
      rw [← Finset.mul_sum, sum_zmod2Sign_dotProduct,
        ite_eq_right
          (fun h0 : y + v = 0 => hyv (funext fun i => CharTwo.add_eq_zero.mp (congrFun h0 i))),
        mul_zero]
    · simp
  have hwiener : ∀ u : Fin n → ZMod 2,
      (∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 2 * zmod2Sign (dotProduct u α)) =
        (2 : ℤ) ^ n * Δ u := fun u => by
    have h1 : ∀ α : Fin n → ZMod 2,
        boolWalshSum f α ^ 2 * zmod2Sign (dotProduct u α) =
          ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
            zmod2Sign (f x + f y) * zmod2Sign (dotProduct α (y + (x + u))) := fun α => by
      simp_rw [show ∀ x y : Fin n → ZMod 2, y + (x + u) = x + y + u from
        fun _ _ => by rw [add_left_comm, add_assoc]]
      sum_ring [boolWalshSum_eq_sum_sign, dotProduct_comm α, add_dotProduct, zmod2Sign_add]
    simp_rw [h1]
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm, horth]).trans
      (Finset.mul_sum ..).symm
  have hparseval : (∑ u : Fin n → ZMod 2, ((2 : ℤ) ^ n * Δ u) ^ 2) =
      (2 : ℤ) ^ n * ∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 4 := by
    simp_rw [← hwiener]
    have hsq : ∀ u : Fin n → ZMod 2,
        (∑ α : Fin n → ZMod 2, boolWalshSum f α ^ 2 * zmod2Sign (dotProduct u α)) ^ 2 =
          ∑ α : Fin n → ZMod 2, ∑ β : Fin n → ZMod 2,
            (boolWalshSum f α ^ 2 * boolWalshSum f β ^ 2) * zmod2Sign (dotProduct u (β + α)) :=
      fun u => by
        simp_rw [add_comm _ (_ : Fin n → ZMod 2)]
        sum_ring [dotProduct_add, zmod2Sign_add]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun α _ => ?_).trans (Finset.mul_sum ..).symm
    rw [Finset.sum_comm, horth]
    ring
  refine mul_left_cancel₀ (by positivity : (2 : ℤ) ^ n ≠ 0) ?_
  rw [← hparseval]
  simp only [Δ, zmod2Sign, mul_pow, ← Finset.mul_sum]
  ring

private theorem rm1CoveringRadius_odd_le {k m : ℕ} (hk : 1 ≤ k)
    (hsq_lt : (2 ^ (2 * k) - (m + 1)) ^ 2 < 2 ^ (2 * k - 1) + 1) :
    rm1CoveringRadius (2 * k + 1) ≤ m := by
  obtain ⟨_, hp, _⟩ := rm1CoveringRadius_odd_pincer hk
  have hle_half : rm1CoveringRadius (2 * k + 1) ≤ 2 ^ (2 * k) := Finset.sup_le fun f _ => by
    have hrel := two_mul_rm1Dist_add_sup_walsh f
    have h2 : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [pow_succ, mul_comm]
    omega
  by_contra hgt
  have hsq := Nat.pow_le_pow_left
    (by omega : 2 ^ (2 * k) - rm1CoveringRadius (2 * k + 1) ≤ 2 ^ (2 * k) - (m + 1)) 2
  omega

private theorem zmod2Sign_add_eq (a b : ZMod 2) :
    zmod2Sign (a + b) =
      zmod2Sign a + zmod2Sign b - 1 + 4 * if a ≠ 0 ∧ b ≠ 0 then (1 : ℤ) else 0 := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one b with rfl | rfl <;>
    simp [zmod2Sign, CharTwo.add_self_eq_zero]

private theorem four_dvd_boolWalshSum_sub_zero {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin n → ZMod 2) → ZMod 2) (α : Fin n → ZMod 2) :
    (4 : ℤ) ∣ boolWalshSum f α - boolWalshSum f 0 := by
  have hsum_pt : boolWalshSum f α = boolWalshSum f 0 + (if α = 0 then (2 : ℤ) ^ n else 0) -
      (2 : ℤ) ^ n +
        4 * ∑ x : Fin n → ZMod 2, if f x ≠ 0 ∧ dotProduct x α ≠ 0 then (1 : ℤ) else 0 := by
    rw [boolWalshSum_eq_sum_sign,
      Finset.sum_congr rfl fun x _ => zmod2Sign_add_eq (f x) (dotProduct x α)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_zmod2Sign_dotProduct, Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    simp [boolWalshSum_eq_sum_sign]
  have h4n : (4 : ℤ) ∣ (2 : ℤ) ^ n := by
    simpa [show (2 : ℤ) ^ 2 = 4 by norm_num] using pow_dvd_pow (2 : ℤ) hn
  rw [show boolWalshSum f α - boolWalshSum f 0 =
      4 * (∑ x : Fin n → ZMod 2, if f x ≠ 0 ∧ dotProduct x α ≠ 0 then (1 : ℤ) else 0) +
      ((if α = 0 then (2 : ℤ) ^ n else 0) - (2 : ℤ) ^ n) by linarith only [hsum_pt]]
  exact dvd_add (dvd_mul_right 4 _) (by by_cases hα : α = 0 <;> simp [hα, h4n])

/-- Exact covering radius of `RM(1, 1)`: every 1-bit Boolean function is affine, so
`rm1CoveringRadius 1 = 0`. -/
theorem rm1CoveringRadius_one : rm1CoveringRadius 1 = 0 := by
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun f _ => ?_)
  let α : Fin 1 → ZMod 2 := fun _ => f (fun _ => 1) + f 0
  refine (Finset.inf'_le (f := fun p : (Fin 1 → ZMod 2) × ZMod 2 =>
      (univ.filter fun x : Fin 1 → ZMod 2 => f x ≠ dotProduct x p.fst + p.snd).card)
      (mem_univ (α, f 0))).trans_eq ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  rw [not_not]
  rcases ZMod.eq_zero_or_one (x 0) with hx0 | hx1
  · simp [show x = 0 from funext (Fin.forall_fin_one.mpr hx0)]
  · simp [show x = fun _ => 1 from funext (Fin.forall_fin_one.mpr hx1), dotProduct, α,
      CharTwo.add_cancel_right]

/-- Exact covering radius of `RM(1, 3)`: `rm1CoveringRadius 3 = 2`. -/
theorem rm1CoveringRadius_three : rm1CoveringRadius 3 = 2 := by
  have hlo : 2 ≤ rm1CoveringRadius 3 := (rm1CoveringRadius_odd_pincer (k := 1) (le_refl 1)).1
  have hhi : rm1CoveringRadius 3 ≤ 2 :=
    rm1CoveringRadius_odd_le (k := 1) (m := 2) (le_refl 1) (by decide)
  omega

/-- **Berlekamp–Welch theorem (1972):** exact covering radius `rm1CoveringRadius 5 = 12` of
`RM(1, 5)`, ruling out distance `13` via Titsworth's fourth-moment identity. -/
theorem rm1CoveringRadius_five : rm1CoveringRadius 5 = 12 := by
  have hlo : 12 ≤ rm1CoveringRadius 5 := (rm1CoveringRadius_odd_pincer (k := 2) (by omega)).1
  have hle13 : rm1CoveringRadius 5 ≤ 13 :=
    rm1CoveringRadius_odd_le (k := 2) (m := 13) (by omega) (by decide)
  by_contra hne
  obtain ⟨f, _, hf_eq⟩ := Finset.exists_mem_eq_sup
    (univ : Finset ((Fin 5 → ZMod 2) → ZMod 2)) univ_nonempty (@rm1Dist 5)
  have hdist13 : rm1Dist f = 13 := by
    change rm1CoveringRadius 5 = rm1Dist f at hf_eq
    omega
  have hw_le6 : ∀ α : Fin 5 → ZMod 2, |boolWalshSum f α| ≤ 6 := fun α => by
    have hrel := two_mul_rm1Dist_add_sup_walsh f
    have hle :=
      Finset.le_sup (f := fun β : Fin 5 → ZMod 2 => (boolWalshSum f β).natAbs) (mem_univ α)
    rw [← Int.natCast_natAbs]
    exact_mod_cast (by omega : (boolWalshSum f α).natAbs ≤ 6)
  have hparseval : (∑ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 2) = 1024 := by
    simpa using sum_boolWalshSum_sq f
  by_cases hev : Even (boolHammingWeight f)
  · obtain ⟨m, hm⟩ := hev
    have h4w0 : (4 : ℤ) ∣ boolWalshSum f 0 := ⟨8 - (m : ℤ), by
      rw [boolWalshSum_zero_eq, hm]
      omega⟩
    have hsq_le16 : ∀ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 2 ≤ 16 := fun α => by
      obtain ⟨q, hq⟩ := dvd_add (four_dvd_boolWalshSum_sub_zero (by omega) f α) h4w0
      have hval : boolWalshSum f α = 4 * q := by linarith only [hq]
      have habs := abs_le.mp (hval ▸ hw_le6 α)
      nlinarith only [hval, show -1 ≤ q ∧ q ≤ 1 by omega]
    have hsum_le : (∑ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 2) ≤ 512 :=
      (Finset.sum_le_sum fun α _ => hsq_le16 α).trans_eq
        (by simp [Fintype.card_pi, Fintype.card_fin])
    linarith only [hparseval, hsum_le]
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
    have h0 : (4 : ℤ) ∣ boolWalshSum f 0 - 2 := ⟨7 - (m : ℤ), by
      rw [boolWalshSum_zero_eq, hm]
      omega⟩
    have hsq_poly : ∀ α : Fin 5 → ZMod 2,
        boolWalshSum f α ^ 4 = 40 * boolWalshSum f α ^ 2 - 144 := fun α => by
      obtain ⟨q, hq⟩ := dvd_add (four_dvd_boolWalshSum_sub_zero (by omega) f α) h0
      have hval : boolWalshSum f α = 4 * q + 2 := by linarith only [hq]
      have habs := abs_le.mp (hval ▸ hw_le6 α)
      rw [hval]
      rcases (by omega : q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1) with rfl | rfl | rfl | rfl <;> norm_num
    have hsum4 : (∑ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 4) = 36352 := by
      rw [Finset.sum_congr rfl fun α _ => hsq_poly α, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hparseval, Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      norm_num
    let Δ (u : Fin 5 → ZMod 2) : ℤ := ∑ x : Fin 5 → ZMod 2, zmod2Sign (f x + f (x + u))
    have hΔ_ge16 : ∀ u : Fin 5 → ZMod 2, u ≠ 0 → (16 : ℤ) ≤ Δ u ^ 2 := fun u hu => by
      have hsum : Δ u = (∑ x : Fin 5 → ZMod 2, (zmod2Sign (f x) + zmod2Sign (f (x + u)) - 1 +
          4 * if f x ≠ 0 ∧ f (x + u) ≠ 0 then (1 : ℤ) else 0)) :=
        Finset.sum_congr rfl fun x _ => zmod2Sign_add_eq (f x) (f (x + u))
      have hshift : (∑ x : Fin 5 → ZMod 2, zmod2Sign (f (x + u))) = boolWalshSum f 0 :=
        (Equiv.sum_comp (Equiv.addRight u) (fun x => zmod2Sign (f x))).trans
          (by simp [boolWalshSum_eq_sum_sign])
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hshift,
        show (∑ x : Fin 5 → ZMod 2, zmod2Sign (f x)) = boolWalshSum f 0 by
          simp [boolWalshSum_eq_sum_sign],
        boolWalshSum_zero_eq, Finset.sum_boole, Finset.sum_const, card_univ, Fintype.card_fun,
        Fintype.card_fin, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hsum
      obtain ⟨r, hr⟩ : Even (univ.filter fun x : Fin 5 → ZMod 2 => f x ≠ 0 ∧ f (x + u) ≠ 0).card :=
        Finset.even_card_of_involution (· + u)
          (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2,
            (show x + u + u = x from funext fun i => CharTwo.add_cancel_right (x i) (u i)).symm ▸
              (mem_filter.mp hx).2.1⟩)
          (fun x _ => funext fun i => CharTwo.add_cancel_right (x i) (u i))
          (fun x _ hEq => hu (add_left_cancel (hEq.trans (add_zero x).symm)))
      have hm' : (boolHammingWeight f : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
      have hr' : ((univ.filter fun x : Fin 5 → ZMod 2 => f x ≠ 0 ∧ f (x + u) ≠ 0).card : ℤ) =
          2 * (r : ℤ) := by
        rw [hr, Nat.cast_add]
        ring
      have hfactor : Δ u = 4 * (7 - 2 * (m : ℤ) + 2 * (r : ℤ)) := by linarith only [hsum, hm', hr']
      nlinarith only [hfactor, sq_pos_of_ne_zero (by omega : (7 - 2 * (m : ℤ) + 2 * (r : ℤ)) ≠ 0)]
    have hΔ0 : Δ 0 ^ 2 = 1024 := by
      simp [Δ, CharTwo.add_self_eq_zero, zmod2Sign_zero, Fintype.card_pi]
    have hrest : ∑ _u ∈ univ.erase (0 : Fin 5 → ZMod 2), (16 : ℤ) ≤ ∑ u ∈ univ.erase 0, Δ u ^ 2 :=
      Finset.sum_le_sum fun u hu => hΔ_ge16 u (Finset.mem_erase.mp hu).1
    have hcard : ∑ _u ∈ univ.erase (0 : Fin 5 → ZMod 2), (16 : ℤ) = 496 := by
      simp [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin, ZMod.card]
    rw [hcard] at hrest
    have htits := titsworth_fourth_moment f
    change (∑ α : Fin 5 → ZMod 2, boolWalshSum f α ^ 4) = (2 : ℤ) ^ 5 * ∑ u, Δ u ^ 2 at htits
    rw [← Finset.add_sum_erase univ (fun u => Δ u ^ 2) (mem_univ (0 : Fin 5 → ZMod 2))] at htits
    linarith only [hsum4, htits, hΔ0, hrest]

/-- **Exact odd covering radii for `n = 1, 3, 5` (including Berlekamp–Welch 1972 at `n = 5`).** -/
theorem rm1CoveringRadius_one_three_five :
    rm1CoveringRadius 1 = 0 ∧ rm1CoveringRadius 3 = 2 ∧ rm1CoveringRadius 5 = 12 :=
  ⟨rm1CoveringRadius_one, rm1CoveringRadius_three, rm1CoveringRadius_five⟩

end

end Cslib.BooleanAnalysis.DicksonBent
