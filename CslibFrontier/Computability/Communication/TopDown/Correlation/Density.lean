/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.AverageCase
public import CslibFrontier.Computability.Communication.TopDown.Majority
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Computability.Communication.TopDown.Adversary
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.Data.BitString.Flip
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Purely top-down constant-error and middle-layer hardness for round protocols

This module proves the density-limit near-agreement lower bounds of Korten's top-down
Karchmer–Wigderson adversary [Korten2026] (`TopDown.Adversary`, `TopDown.Majority`), measuring
agreement via `Cslib.Circuits.Frontier.agreement`:

* Any `(d + 1)`-round `KWRoundProtocol` solving `KW(g)` under the triangular parity budget
  `128 * 194 ^ (d * (d - 1) / 2) * (32768 * (m + 3)) ^ d ≤ n` satisfies
  `agreement {x | parity n x = true} {x | g x = true} < 127 / 128`
  (`RoundProtocol.agreement_parity_lt_of_triangular`,
  `RoundProtocol.abs_agreement_parity_sub_half_lt_of_triangular`).
* Any `(d + 1)`-round `KWRoundProtocol` solving `KW(g)` under the triangular majority budget
  cannot agree with `strictMajority n` on `39 / 40` of both middle Hamming layers
  (`RoundProtocol.not_agree_middleLayers_strictMajority_of_triangular`), hence satisfies
  `agreement {x | strictMajority n x = true} {x | g x = true} < 1 - 1 / (80 * (n + 1))`
  (`RoundProtocol.agreement_strictMajority_lt_of_triangular`,
  `RoundProtocol.agreement_majority_lt_of_triangular`).

## Main results

* `Cslib.Communication.RoundProtocol.agreement_parity_lt_of_triangular`,
  `Cslib.Communication.RoundProtocol.abs_agreement_parity_sub_half_lt_of_triangular`:
  purely top-down `127 / 128` agreement bound for parity with exact `1 / (d - 1)` exponent.
* `Cslib.Communication.RoundProtocol.not_agree_middleLayers_strictMajority_of_triangular`,
  `Cslib.Communication.RoundProtocol.agreement_strictMajority_lt_of_triangular`,
  `Cslib.Communication.RoundProtocol.agreement_majority_lt_of_triangular`:
  purely top-down middle-layer error-tolerant hardness for strict majority and majority.

## References

* [O. Korten, *Top-Down Lower Bounds for All Depths*][Korten2026]
-/

public section

namespace Cslib.Communication

open Cslib.BitString Cslib.Circuits.Frontier Finset
open scoped BigOperators

/-! ### Section 1: Purely top-down constant-error hardness for parity -/

section ParityNearAgreement

private theorem expect_coordinateDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Finset (ι → Bool)) (S : ι → Bool) :
    (𝔼 x, coordinateDensity E S x) = (E.card : ℝ) / (2 : ℝ) ^ Fintype.card ι := by
  simp_rw [coordinateDensity_eq_expect]
  rw [expect_resample (fun z => if z ∈ E then (1 : ℝ) else 0) S]
  simp [Fintype.expect_eq_sum_div_card]

private theorem coordinateDensity_union_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Finset (ι → Bool)} (hdisj : Disjoint A B) (S x : ι → Bool) :
    coordinateDensity (A ∪ B) S x = coordinateDensity A S x + coordinateDensity B S x := by
  simp_rw [coordinateDensity_eq_expect]
  rw [← expect_add_distrib]
  refine expect_congr rfl fun y _ => ?_
  by_cases ha : resample S x y ∈ A
  · simp [ha, Finset.disjoint_left.mp hdisj ha]
  · simp [ha]

private theorem parity_near_agreement_card_bounds {n : ℕ} (hn1 : 1 ≤ n)
    {g : BitString n → Bool}
    (hagree : 127 / 128 ≤ agreement {x | parity n x = true} {x | g x = true}) (b : Bool) :
    (63 / 128 : ℝ) * (2 : ℝ) ^ n ≤
        ((univ.filter fun x : Fin n → Bool => parity n x = b ∧ g x = b).card : ℝ) ∧
      ((univ.filter fun x : Fin n → Bool => parity n x = !b ∧ g x = b).card : ℝ) ≤
        (1 / 128 : ℝ) * (2 : ℝ) ^ n := by
  let A := univ.filter fun x : Fin n → Bool => parity n x = b ∧ g x = b
  let Eb := univ.filter fun x : Fin n → Bool => parity n x = b ∧ g x = !b
  let Enb := univ.filter fun x : Fin n → Bool => parity n x = !b ∧ g x = b
  have hP2 : 2 * #{x : Fin n → Bool | parity n x = b} = 2 ^ n := by
    have hnat : #{x : Fin n → Bool | parity n x = b} = 2 ^ (n - 1) := by
      cases b
      · exact card_filter_parity_eq_false hn1
      · exact card_filter_parity_eq_true hn1
    rw [hnat, ← pow_succ', Nat.sub_add_cancel hn1]
  have hsplit_b : A.card + Eb.card = #{x : Fin n → Bool | parity n x = b} := by
    simp only [A, Eb, card_filter, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by cases parity n x <;> cases g x <;> cases b <;> rfl
  have hdisagree : Eb.card + Enb.card = #{x : Fin n → Bool | g x ≠ parity n x} := by
    simp only [Eb, Enb, card_filter, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by cases parity n x <;> cases g x <;> cases b <;> rfl
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
    fun x => g x = parity n x
  simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
  have hag : (127 / 128 : ℝ) * (2 : ℝ) ^ n ≤ #{x : BitString n | g x = parity n x} := by
    rwa [agreement_eq_card_div, Fintype.card_fin, le_div_iff₀ (by positivity)] at hagree
  exact ⟨by cast_linarith, by cast_linarith⟩

private theorem expect_bad_parity_density_le {n : ℕ} (hn : 32 ≤ n)
    {g : BitString n → Bool} (b : Bool)
    (hEnb_le : ((univ.filter fun x : Fin n → Bool => parity n x = !b ∧ g x = b).card : ℝ) ≤
      (1 / 128 : ℝ) * (2 : ℝ) ^ n) :
    let B := univ.filter fun x : Fin n → Bool => parity n x = !b ∧ g x = !b
    (𝔼 x : Fin n → Bool, bernoulliAverage (32 / n)
      (fun S => if coordinateDensity B S x < (2 : ℝ) ^ (-(2 : ℝ)) then 1 else 0)) ≤ 1 / 16 := by
  intro B
  set p : ℝ := 32 / n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hnpos).mpr (by exact_mod_cast hn)
  let Enb := univ.filter fun x : Fin n → Bool => parity n x = !b ∧ g x = b
  have hPnb_eq : B ∪ Enb = univ.filter fun x : Fin n → Bool => parity n x = !b := by
    ext x
    simp only [B, Enb, mem_union, mem_filter, mem_univ, true_and]
    cases g x <;> cases b <;> simp
  have hpoint (x S : Fin n → Bool) :
      (if coordinateDensity B S x < (2 : ℝ) ^ (-(2 : ℝ)) then (1 : ℝ) else 0) ≤
        (if S = fun _ => false then (1 : ℝ) else 0) + 4 * coordinateDensity Enb S x := by
    have hEnb_nn := coordinateDensity_nonneg Enb S x
    by_cases hS : S = fun _ => false
    · subst hS
      simp only [↓reduceIte]
      split_ifs <;> linarith
    · obtain ⟨i, hi⟩ : ∃ i, S i = true := by simpa [funext_iff] using hS
      have hsum : coordinateDensity B S x + coordinateDensity Enb S x = 1 / 2 := by
        rw [← coordinateDensity_union_disjoint
          (disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1.2] at h2), hPnb_eq]
        exact coordinateDensity_filter_eq_one_half_of_update_not (parity n) i
          (fun z => parity_update_not z i) S x hi (!b)
      rw [show (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 by norm_num]
      simp only [hS, ↓reduceIte, zero_add]
      split_ifs <;> linarith
  have hstep1 := expect_le_expect fun x (_ : x ∈ univ) => bernoulliAverage_mono hp0 hp1 (hpoint x)
  simp_rw [bernoulliAverage_add, bernoulliAverage_const_mul, expect_add_distrib,
    Fintype.expect_const, ← mul_expect] at hstep1
  rw [← bernoulliAverage_expect_comm (f := fun S x => coordinateDensity Enb S x)] at hstep1
  have hterm1 : bernoulliAverage p
      (fun S : Fin n → Bool => if S = fun _ => false then (1 : ℝ) else 0) ≤ 1 / 33 := by
    have ht := Real.one_sub_pow_mul_one_add_mul_le_one hp1 n
    rw [show (n : ℝ) * p = 32 from mul_div_cancel₀ 32 hnpos.ne'] at ht
    rw [show bernoulliAverage p
        (fun S : Fin n → Bool => if S = fun _ => false then (1 : ℝ) else 0) =
      (1 - p) ^ n by simp [bernoulliAverage, bernoulliWeight]]
    linarith
  have hterm2 : bernoulliAverage p (fun S => 𝔼 x, coordinateDensity Enb S x) ≤ 1 / 128 := by
    simp_rw [expect_coordinateDensity, Fintype.card_fin, bernoulliAverage_const]
    exact (div_le_iff₀ (by positivity)).mpr hEnb_le
  exact hstep1.trans (by linarith)

/-- For a Boolean function `g` agreeing with `parity n` on at least `127 / 128` of inputs (with
`32 ≤ n`), each agreement class `A_b = {x | parity n x = b ∧ g x = b}` contains a subset of deficit
at most `3` all of whose points are `(32 / n, 3)`-limits of the opposite agreement class. -/
private theorem parity_near_agreement_density_limits {n : ℕ} (hn : 32 ≤ n)
    {g : BitString n → Bool}
    (hagree : 127 / 128 ≤ agreement {x | parity n x = true} {x | g x = true}) (b : Bool) :
    let A := univ.filter fun x : Fin n → Bool => parity n x = b ∧ g x = b
    let B := univ.filter fun x : Fin n → Bool => parity n x = !b ∧ g x = !b
    ∃ X : Finset (Fin n → Bool), X ⊆ A ∧ X.Nonempty ∧ uniformDeficit X ≤ 3 ∧
      ∀ x ∈ X, IsDensityLimit B (32 / n) 3 x := by
  classical
  intro A B
  set p : ℝ := 32 / n
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hnpos).mpr (by exact_mod_cast hn)
  obtain ⟨hAcard_ge, hEnb_le⟩ := parity_near_agreement_card_bounds (by omega) hagree b
  let bad (x : Fin n → Bool) : ℝ :=
    bernoulliAverage p (fun S => if coordinateDensity B S x < (2 : ℝ) ^ (-(2 : ℝ)) then 1 else 0)
  have hbad_nn (x : Fin n → Bool) : 0 ≤ bad x := by
    simpa only [bernoulliAverage_const] using
      bernoulliAverage_mono hp0 hp1 (f := fun _ => 0) fun _ => by split_ifs <;> norm_num
  have hexp_bad : (𝔼 x, bad x) ≤ 1 / 16 := expect_bad_parity_density_le hn b hEnb_le
  have hbad_add (x : Fin n → Bool) :
      bernoulliAverage p
          (fun S => if (2 : ℝ) ^ (-(2 : ℝ)) ≤ coordinateDensity B S x then 1 else 0) +
        bad x = 1 := by
    rw [← bernoulliAverage_add, show (fun S => (if (2 : ℝ) ^ (-(2 : ℝ)) ≤ coordinateDensity B S x
        then (1 : ℝ) else 0) + if coordinateDensity B S x < (2 : ℝ) ^ (-(2 : ℝ)) then 1 else 0) =
        fun _ => 1 from funext fun S => by split_ifs <;> linarith, bernoulliAverage_const]
  have hbad_count : ((univ.filter fun x : Fin n → Bool => ¬ IsDensityLimit B p 2 x).card : ℝ) ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ n := by
    have hmarkov : (𝔼 x : Fin n → Bool, if ¬ IsDensityLimit B p 2 x then (1 : ℝ) else 0) ≤
        4 * 𝔼 x, bad x := by
      rw [mul_expect]
      refine expect_le_expect fun x _ => ?_
      split_ifs with hx
      · linarith [hbad_nn x]
      · rw [IsDensityLimit, eq_sub_of_add_eq (hbad_add x)] at hx
        linarith
    rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)] at hmarkov
    nlinarith only [hmarkov, hexp_bad, show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
  let X := A.filter (IsDensityLimit B p 2)
  have hXcard_ge : (31 / 128 : ℝ) * (2 : ℝ) ^ n ≤ (X.card : ℝ) := by
    have := card_filter_add_card_filter_not (s := A) (IsDensityLimit B p 2)
    have := card_le_card (filter_subset_filter (fun x => ¬ IsDensityLimit B p 2 x) (subset_univ A))
    cast_linarith
  have hXne : X.Nonempty := card_pos.mp <| Nat.cast_pos.mp <|
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (31 / 128 : ℝ) * (2 : ℝ) ^ n) hXcard_ge
  refine ⟨X, filter_subset _ _, hXne, (uniformDeficit_le_iff hXne).mpr ?_, fun x hx =>
    ((mem_filter.mp hx).2).mono_right hp0 hp1 (by norm_num)⟩
  rw [Fintype.card_fin, Real.rpow_sub two_pos, Real.rpow_natCast]
  norm_num
  linarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]

namespace RoundProtocol

variable {M : Type*} [Fintype M]

/-- **Purely top-down constant-error hardness for parity**: any `(d + 1)`-round protocol over an
alphabet of size at most `2 ^ m` solving `KW(g)` agrees with `parity n` on strictly less than
`127 / 128` of inputs whenever `128 * 194 ^ (d * (d - 1) / 2) * (32768 * (m + 3)) ^ d ≤ n`. -/
theorem agreement_parity_lt_of_triangular {n d : ℕ}
    (P : KWRoundProtocol (Fin n) M (d + 1)) {g : BitString n → Bool} (hsol : P.SolvesKW g)
    {m : ℝ} (hM : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ m) (hm : 0 ≤ m)
    (hsize : 128 * (194 : ℝ) ^ (d * (d - 1) / 2) * (32768 * (m + 3)) ^ d ≤ (n : ℝ)) :
    agreement {x | parity n x = true} {x | g x = true} < 127 / 128 := by
  by_contra hge
  push Not at hge
  have hn128 : (128 : ℝ) ≤ n := by
    have h1 : (1 : ℝ) ≤ (194 : ℝ) ^ (d * (d - 1) / 2) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (32768 * (m + 3)) ^ d := one_le_pow₀ (by linarith)
    nlinarith only [h1, h2, hsize]
  have hn32 : 32 ≤ n := by exact_mod_cast (show (32 : ℝ) ≤ n by linarith)
  have hnpos : (0 : ℝ) < n := by linarith
  obtain ⟨X, hXA₀, hXne, hXdef, hXlim⟩ := parity_near_agreement_density_limits hn32 hge false
  obtain ⟨Y, hYA₁, hYne, hYdef, hYlim⟩ := parity_near_agreement_density_limits hn32 hge true
  simp only [Bool.not_false, Bool.not_true] at hXlim hYlim
  exact P.not_solves_bilateral_split hM hm (show (0 : ℝ) < 32 / n by positivity)
    hXA₀ hYA₁ hXne hYne hXdef hYdef hXlim hYlim
    ((mul_div_assoc _ _ _).symm.trans_le ((div_le_iff₀ hnpos).mpr (by linarith)))
    (fun x hx y hy => hsol x y (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.2)

/-- Two-sided constant-error hardness for parity: under the triangular budget, the agreement of `g`
with `parity n` stays strictly within `63 / 128` of `1 / 2`. -/
theorem abs_agreement_parity_sub_half_lt_of_triangular {n d : ℕ}
    (P : KWRoundProtocol (Fin n) M (d + 1)) {g : BitString n → Bool} (hsol : P.SolvesKW g)
    {m : ℝ} (hM : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ m) (hm : 0 ≤ m)
    (hsize : 128 * (194 : ℝ) ^ (d * (d - 1) / 2) * (32768 * (m + 3)) ^ d ≤ (n : ℝ)) :
    |agreement {x | parity n x = true} {x | g x = true} - 1 / 2| < 63 / 128 := by
  have h1 := P.agreement_parity_lt_of_triangular hsol hM hm hsize
  have h2 := P.swapPlayers.agreement_parity_lt_of_triangular hsol.swapPlayers hM hm hsize
  rw [agreement_not_right] at h2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end RoundProtocol

end ParityNearAgreement

/-! ### Section 2: Purely top-down middle-layer error-tolerant hardness for majority -/

section MajorityNearAgreement

/-- Single-bit-neighbor density limit at rate `18 / n` whenever a point has at least
`(11 / 24) * n` single-bit neighbors in `X`. -/
private theorem isDensityLimit_of_many_neighbors_eighteen {n : ℕ} (hn : 18 ≤ n)
    (X : Finset (Fin n → Bool)) (x s : Fin n → Bool) (hs : 11 * n ≤ 24 * weight s)
    (hneighbor : ∀ i, s i = true → Function.update x i (!x i) ∈ X) :
    IsDensityLimit X (18 / n) 128 x := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcn : (18 : ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (18 : ℝ) / n ≤ 1 := (div_le_one hnpos).mpr hcn
  have hhit : 33 / 4 ≤ (weight s : ℝ) * (18 / n) := by
    have h1 := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hs : (11 : ℝ) * n ≤ 24 * weight s) (by positivity : (0 : ℝ) ≤ 18 / n)
    have hmean : (n : ℝ) * (18 / n) = 18 := mul_div_cancel₀ 18 hnpos.ne'
    linarith
  have hnone : (1 - (18 : ℝ) / n) ^ weight s ≤ 4 / 37 := by
    have ht := Real.one_sub_pow_mul_one_add_mul_le_one hp' (weight s)
    nlinarith only [ht, hhit, pow_nonneg (sub_nonneg.mpr hp') (weight s)]
  exact isDensityLimit_of_many_neighbors_rate (by norm_num) hcn X x s (by linarith) hneighbor

/-- Symmetric double-counting of `b → !b` single-bit flip edges between `A` and `B`. -/
private theorem sum_flip_neighbors_comm {n : ℕ} (A B : Finset (Fin n → Bool)) (b : Bool) :
    ∑ x ∈ A, #{i : Fin n | x i = b ∧ Function.update x i (!b) ∈ B} =
      ∑ y ∈ B, #{i : Fin n | y i = !b ∧ Function.update y i b ∈ A} := by
  classical
  simp only [card_filter]
  rw [sum_comm, sum_comm (s := B)]
  refine sum_congr rfl fun i _ => ?_
  rw [← univ_inter A, ← sum_ite_mem, ← univ_inter B, ← sum_ite_mem, ← sum_update_not i]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x i = !b
  · have hupd : Function.update x i (!b) = x := by rw [← hx, Function.update_eq_self]
    simp only [hx, Bool.not_not, Function.update_self, Function.update_idem, hupd, true_and]
    by_cases hA : Function.update x i b ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]
  · cases hxi : x i <;> cases b <;> simp_all [Function.update_self]

private theorem uniformDeficit_le_add_one_of_two_mul_card {n : ℕ}
    {L X : Finset (Fin n → Bool)} (hL : L.Nonempty) (hcard : L.card ≤ 2 * X.card) :
    X.Nonempty ∧ uniformDeficit X ≤ uniformDeficit L + 1 := by
  have hX : X.Nonempty := card_pos.mp (by have := hL.card_pos; omega)
  refine ⟨hX, (uniformDeficit_le_iff hX).mpr ?_⟩
  rw [show (Fintype.card (Fin n) : ℝ) - (uniformDeficit L + 1) =
    ((Fintype.card (Fin n) : ℝ) - uniformDeficit L) - 1 by ring,
    Real.rpow_sub two_pos, Real.rpow_one, ← card_eq_rpow_sub_uniformDeficit hL, div_le_iff₀ two_pos]
  exact_mod_cast (mul_comm X.card 2 ▸ hcard)

/-- One-sided near-layer limit extraction shared by both middle Hamming layers. -/
private theorem exists_near_layer_limits_one_side {n d d' : ℕ} (hn : 18 ≤ n)
    (b : Bool) {L L' A A' : Finset (Fin n → Bool)}
    (hLne : L.Nonempty) (hLdef : uniformDeficit L ≤ strictMajorityDeficitBound n)
    (hAsub : A ⊆ L) (hA'sub : A' ⊆ L')
    (hAcard : 39 * L.card ≤ 40 * A.card) (hA'card : 39 * L'.card ≤ 40 * A'.card)
    (hd : 0 < d) (hdn : n ≤ 2 * d)
    (hdeg : ∀ x ∈ L, #{i : Fin n | x i = b} = d)
    (hstep : ∀ x ∈ L, ∀ i : Fin n, x i = b → Function.update x i (!b) ∈ L')
    (hdeg' : ∀ y ∈ L', #{i : Fin n | y i = !b} = d')
    (hstep' : ∀ y ∈ L', ∀ i : Fin n, y i = !b → Function.update y i b ∈ L) :
    ∃ X ⊆ A, X.Nonempty ∧ uniformDeficit X ≤ strictMajorityDeficitBound n + 1 ∧
      ∀ x ∈ X, IsDensityLimit A' (18 / n) (strictMajorityDeficitBound n + 1) x := by
  classical
  set E' := L' \ A'
  have hsum_deg (U V : Finset (Fin n → Bool)) (c c' : Bool) (k : ℕ)
      (hU : ∀ z ∈ U, #{i : Fin n | z i = c} = k)
      (hUV : ∀ z ∈ U, ∀ i : Fin n, z i = c → Function.update z i c' ∈ V) :
      ∑ z ∈ U, #{i : Fin n | z i = c ∧ Function.update z i c' ∈ V} = k * U.card := by
    rw [sum_congr rfl fun z hz => by
        rw [filter_congr fun i _ => ⟨(·.1), fun hi => ⟨hi, hUV z hz i hi⟩⟩, hU z hz],
      sum_const, smul_eq_mul, mul_comm]
  have hsum : ∑ x ∈ L, #{i : Fin n | x i = b ∧ Function.update x i (!b) ∈ E'} = d' * E'.card :=
    (sum_flip_neighbors_comm L E' b).trans <|
      hsum_deg E' L (!b) b d' (fun y hy => hdeg' y (mem_sdiff.mp hy).1)
        (fun y hy => hstep' y (mem_sdiff.mp hy).1)
  have hreg : d' * L'.card = d * L.card :=
    (hsum_deg L' L (!b) b d' hdeg' hstep').symm.trans
      ((sum_flip_neighbors_comm L L' b).symm.trans (hsum_deg L L' b (!b) d hdeg hstep))
  let bad := L.filter fun x => d < 12 * #{i : Fin n | x i = b ∧ Function.update x i (!b) ∈ E'}
  have hbad_card : 40 * bad.card ≤ 12 * L.card :=
    Nat.le_of_mul_le_mul_right (by
      have hsum1 : bad.card * d ≤ 12 * (d' * E'.card) := by
        rw [← hsum, ← smul_eq_mul, ← sum_const, mul_sum]
        exact (sum_le_sum fun x hx => (mem_filter.mp hx).2.le).trans
          (sum_le_sum_of_subset (filter_subset _ _))
      have : 40 * E'.card ≤ L'.card := by
        have : E'.card + A'.card = L'.card := card_sdiff_add_card_eq_card hA'sub
        omega
      nlinarith only [hsum1, this, hreg]) hd
  set X := A \ bad
  have hXhalf : L.card ≤ 2 * X.card := by
    have : X.card + (A ∩ bad).card = A.card := card_sdiff_add_card_inter A bad
    have := card_le_card (inter_subset_right (s₁ := A) (s₂ := bad))
    omega
  obtain ⟨hXne, hXd⟩ := uniformDeficit_le_add_one_of_two_mul_card hLne hXhalf
  have hp1 : (18 : ℝ) / n ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hn)
  refine ⟨X, sdiff_subset, hXne, hXd.trans (by linarith), fun x hx => ?_⟩
  have hxL : x ∈ L := hAsub (mem_sdiff.mp hx).1
  have hbad_le : 12 * #{i : Fin n | x i = b ∧ Function.update x i (!b) ∈ E'} ≤ d :=
    not_lt.mp <| mt (fun h => mem_filter.mpr ⟨hxL, h⟩) (mem_sdiff.mp hx).2
  let s : Fin n → Bool := fun i => decide (x i = b ∧ Function.update x i (!b) ∈ A')
  have hws : 11 * n ≤ 24 * weight s := by
    have hpart : weight s + #{i : Fin n | x i = b ∧ Function.update x i (!b) ∈ E'} = d := by
      rw [← hdeg x hxL]
      simp only [weight, s, decide_eq_true_eq, card_filter, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : x i = b
      · by_cases hA' : Function.update x i (!b) ∈ A' <;>
          simp [hi, hA', E', mem_sdiff, hstep x hxL i hi]
      · simp [hi]
    omega
  refine (isDensityLimit_of_many_neighbors_eighteen hn A' x s hws fun i hi => ?_).mono_right
    (by positivity) hp1 (by linarith [le_strictMajorityDeficitBound n])
  have hcond : x i = b ∧ Function.update x i (!b) ∈ A' := by simpa [s] using hi
  simpa [hcond.1] using hcond.2

/-- If `A₀ ⊆ weightLayer n (n / 2)` and `A₁ ⊆ weightLayer n (n / 2 + 1)` each retain at least
`39 / 40` of their Hamming layer (with `18 ≤ n`), then each contains a subset of deficit at most
`strictMajorityDeficitBound n + 1` whose points are `(18 / n, strictMajorityDeficitBound n + 1)`-
limits of the other. -/
private theorem majority_near_layers_limits {n : ℕ} (hn : 18 ≤ n)
    {A₀ A₁ : Finset (Fin n → Bool)}
    (hA₀sub : A₀ ⊆ weightLayer n (n / 2)) (hA₁sub : A₁ ⊆ weightLayer n (n / 2 + 1))
    (hA₀card : 39 * (weightLayer n (n / 2)).card ≤ 40 * A₀.card)
    (hA₁card : 39 * (weightLayer n (n / 2 + 1)).card ≤ 40 * A₁.card) :
    (∃ X ⊆ A₀, X.Nonempty ∧ uniformDeficit X ≤ strictMajorityDeficitBound n + 1 ∧
      ∀ x ∈ X, IsDensityLimit A₁ (18 / n) (strictMajorityDeficitBound n + 1) x) ∧
    (∃ Y ⊆ A₁, Y.Nonempty ∧ uniformDeficit Y ≤ strictMajorityDeficitBound n + 1 ∧
      ∀ y ∈ Y, IsDensityLimit A₀ (18 / n) (strictMajorityDeficitBound n + 1) y) := by
  have ⟨⟨hL₀ne, hL₀def⟩, ⟨hL₁ne, hL₁def⟩⟩ := majority_layers_deficit (show 2 ≤ n by omega)
  have hdeg₀ : ∀ x ∈ weightLayer n (n / 2), #{i : Fin n | x i = false} = n - n / 2 := fun x hx => by
    rw [card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin, mem_weightLayer.mp hx]
  have hstep₀ : ∀ x ∈ weightLayer n (n / 2), ∀ i : Fin n,
      x i = false → Function.update x i true ∈ weightLayer n (n / 2 + 1) := fun x hx i hi =>
    mem_weightLayer.mpr (by rw [weight_update_true hi, mem_weightLayer.mp hx])
  have hdeg₁ : ∀ y ∈ weightLayer n (n / 2 + 1), #{i : Fin n | y i = true} = n / 2 + 1 :=
    fun y hy => mem_weightLayer.mp hy
  have hstep₁ : ∀ y ∈ weightLayer n (n / 2 + 1), ∀ i : Fin n,
      y i = true → Function.update y i false ∈ weightLayer n (n / 2) := fun y hy i hi =>
    mem_weightLayer.mpr (by have := weight_update_false hi; have := mem_weightLayer.mp hy; omega)
  exact ⟨exists_near_layer_limits_one_side hn false hL₀ne hL₀def hA₀sub hA₁sub hA₀card hA₁card
      (by omega) (by omega) hdeg₀ hstep₀ hdeg₁ hstep₁,
    exists_near_layer_limits_one_side hn true hL₁ne hL₁def hA₁sub hA₀sub hA₁card hA₀card
      (Nat.succ_pos _) (by omega) hdeg₁ hstep₁ hdeg₀ hstep₀⟩

private theorem seventyTwo_le_of_majority_triangular_budget {n d : ℕ} {m : ℝ} (hm : 0 ≤ m)
    (hsize : 72 * (194 : ℝ) ^ (d * (d - 1) / 2) *
      (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d ≤ (n : ℝ)) :
    (72 : ℝ) ≤ n := by
  have h1 : (1 : ℝ) ≤ (194 : ℝ) ^ (d * (d - 1) / 2) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d :=
    one_le_pow₀ (by linarith [le_strictMajorityDeficitBound n])
  nlinarith only [h1, h2, hsize]

namespace RoundProtocol

variable {M : Type*} [Fintype M]

/-- **Purely top-down middle-layer error-tolerant hardness for strict majority**: under the
triangular budget
`72 * 194 ^ (d * (d - 1) / 2) * (32768 * (m + strictMajorityDeficitBound n + 1)) ^ d ≤ n`,
no `(d + 1)`-round protocol solving `KW(g)` can agree with `strictMajority n` on `39 / 40` of both
middle Hamming layers `weightLayer n (n / 2)` and `weightLayer n (n / 2 + 1)`. -/
theorem not_agree_middleLayers_strictMajority_of_triangular {n d : ℕ}
    (P : KWRoundProtocol (Fin n) M (d + 1)) {g : BitString n → Bool} (hsol : P.SolvesKW g)
    {m : ℝ} (hM : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ m) (hm : 0 ≤ m)
    (hsize : 72 * (194 : ℝ) ^ (d * (d - 1) / 2) *
      (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d ≤ (n : ℝ)) :
    ¬ (39 * (weightLayer n (n / 2)).card ≤
          40 * ((weightLayer n (n / 2)).filter fun x => g x = false).card ∧
       39 * (weightLayer n (n / 2 + 1)).card ≤
          40 * ((weightLayer n (n / 2 + 1)).filter fun y => g y = true).card) := by
  rintro ⟨h0, h1⟩
  have hn72 : (72 : ℝ) ≤ n := seventyTwo_le_of_majority_triangular_budget hm hsize
  have hn18 : 18 ≤ n := by exact_mod_cast (show (18 : ℝ) ≤ n by linarith)
  have hnpos : (0 : ℝ) < n := by linarith
  obtain ⟨⟨X, hXA₀, hXne, hXdef, hXlim⟩, ⟨Y, hYA₁, hYne, hYdef, hYlim⟩⟩ :=
    majority_near_layers_limits hn18 (filter_subset _ _) (filter_subset _ _) h0 h1
  exact P.not_solves_bilateral_split hM hm (show (0 : ℝ) < 18 / n by positivity)
    hXA₀ hYA₁ hXne hYne hXdef hYdef hXlim hYlim
    ((mul_div_assoc _ _ _).symm.trans_le ((div_le_iff₀ hnpos).mpr (by linarith)))
    (fun x hx y hy => hsol x y (mem_filter.mp hx).2 (mem_filter.mp hy).2)

/-- **Purely top-down uniform agreement upper bound for strict majority**: under the triangular
budget, any `g` with a `(d + 1)`-round `KWRoundProtocol` satisfies
`agreement {x | strictMajority n x = true} {x | g x = true} < 1 - 1 / (80 * (n + 1))`. -/
theorem agreement_strictMajority_lt_of_triangular {n d : ℕ}
    (P : KWRoundProtocol (Fin n) M (d + 1)) {g : BitString n → Bool} (hsol : P.SolvesKW g)
    {m : ℝ} (hM : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ m) (hm : 0 ≤ m)
    (hsize : 72 * (194 : ℝ) ^ (d * (d - 1) / 2) *
      (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d ≤ (n : ℝ)) :
    agreement {x | strictMajority n x = true} {x | g x = true} < 1 - 1 / (80 * ((n : ℝ) + 1)) := by
  by_contra hge
  push Not at hge
  have hn2 : 2 ≤ n := by
    have := seventyTwo_le_of_majority_triangular_budget hm hsize
    exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hdis_le : (#{x : BitString n | g x ≠ strictMajority n x} : ℝ) ≤
      (2 : ℝ) ^ n / (80 * ((n : ℝ) + 1)) := by
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
      fun x => g x = strictMajority n x
    simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
    rw [agreement_eq_card_div, Fintype.card_fin, le_div_iff₀ (by positivity)] at hge
    cast_linarith [show (1 - 1 / (80 * ((n : ℝ) + 1))) * (2 : ℝ) ^ n =
      (2 : ℝ) ^ n - (2 : ℝ) ^ n / (80 * ((n : ℝ) + 1)) by ring]
  obtain ⟨hL₀nat, hL₁nat⟩ := majority_layers_card_ge hn2
  have hlayer_agree {r : ℕ} {b : Bool}
      (hb : ∀ x ∈ weightLayer n r, strictMajority n x = b)
      (hLnat : 2 ^ n ≤ 2 * (n + 1) * (weightLayer n r).card) :
      39 * (weightLayer n r).card ≤ 40 * ((weightLayer n r).filter fun x => g x = b).card := by
    have hL40 : (2 : ℝ) ^ n / (80 * ((n : ℝ) + 1)) ≤ ((weightLayer n r).card : ℝ) / 40 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).mpr <|
        by exact_mod_cast (by linarith : 2 ^ n * 40 ≤ (weightLayer n r).card * (80 * (n + 1)))
    have herr_sub : ((weightLayer n r).filter fun x => g x ≠ b).card ≤
        #{x : BitString n | g x ≠ strictMajority n x} :=
      card_le_card fun x hx =>
        let ⟨hxL, hgx⟩ := mem_filter.mp hx
        mem_filter.mpr ⟨mem_univ _, by rwa [hb x hxL]⟩
    have hsp := card_filter_add_card_filter_not (s := weightLayer n r) (fun x => g x = b)
    exact_mod_cast (by cast_linarith : (39 : ℝ) * (weightLayer n r).card ≤
      40 * ((weightLayer n r).filter fun x => g x = b).card)
  exact P.not_agree_middleLayers_strictMajority_of_triangular hsol hM hm hsize
    ⟨hlayer_agree (fun x hx => strictMajority_eq_false_iff.mpr (mem_weightLayer.mp hx).le) hL₀nat,
     hlayer_agree (fun y hy => strictMajority_eq_true_iff.mpr (by
       have := mem_weightLayer.mp hy
       omega)) hL₁nat⟩

/-- **Purely top-down uniform agreement upper bound for majority**: under the triangular budget,
any `g` with a `(d + 1)`-round `KWRoundProtocol` satisfies
`agreement {x | majority n x = true} {x | g x = true} < 1 - 1 / (80 * (n + 1))`. -/
theorem agreement_majority_lt_of_triangular {n d : ℕ}
    (P : KWRoundProtocol (Fin n) M (d + 1)) {g : BitString n → Bool} (hsol : P.SolvesKW g)
    {m : ℝ} (hM : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ m) (hm : 0 ≤ m)
    (hsize : 72 * (194 : ℝ) ^ (d * (d - 1) / 2) *
      (32768 * (m + (strictMajorityDeficitBound n + 1))) ^ d ≤ (n : ℝ)) :
    agreement {x | majority n x = true} {x | g x = true} < 1 - 1 / (80 * ((n : ℝ) + 1)) := by
  let g' : BitString n → Bool := fun x => !g xᶜ
  have hlt := (P.swapPlayers.comap compl compl).agreement_strictMajority_lt_of_triangular
    (by simpa [g'] using hsol.swapPlayers.comap_compl) hM hm hsize
  have heq : agreement {x | majority n x = true} {x | g x = true} =
      agreement {x | strictMajority n x = true} {x | g' x = true} := by
    rw [agreement_eq_card_div, agreement_eq_card_div]
    congr 1
    exact_mod_cast (card_equiv ⟨compl, compl, compl_compl, compl_compl⟩ fun x => by
      have hsm : strictMajority n x = !majority n xᶜ := by simpa using strictMajority_not xᶜ
      simp only [mem_filter, mem_univ, true_and, g', Equiv.coe_fn_mk, hsm]
      cases g xᶜ <;> cases majority n xᶜ <;> simp).symm
  rwa [heq]

end RoundProtocol

end MajorityNearAgreement

end Cslib.Communication
