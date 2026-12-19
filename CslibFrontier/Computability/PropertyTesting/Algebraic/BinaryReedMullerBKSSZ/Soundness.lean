/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ.Defs
public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Finset.Card
import CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ.Characterization
import CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ.HyperplaneSewing
import CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ.Internal.AffineAndFlat
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BKSSZ Bonferroni Lower Bound, Hyperplane Averaging, Inductive Soundness, and Amplification

Proves `Cslib.PropertyTesting.ReedMuller.bkssz_rmFlatTest_complete_and_sound`
[BhattacharyyaKoppartySchoenebeckSudanZuckerman2010]: completeness, universal-constant
`min(2 ^ d · δ, 1 / 64)` single-trial soundness of `rmFlatTest n d`, and `O(1 / ε + 2 ^ d)`
query amplification.

## Main results

* `Cslib.PropertyTesting.ReedMuller.bkssz_rmFlatTest_complete_and_sound`: completeness,
  universal-constant soundness, and amplified query bound.
-/

public section

namespace Cslib.PropertyTesting.ReedMuller

open Finset Function Cslib.BitString Internal
open scoped BigOperators

/-! ### Local `𝔽₂` helpers, closest codeword, and small-distance Bonferroni lower bound -/

private theorem vec_add_cancel_left {n : ℕ} (u v : Fin n → ZMod 2) : u + (u + v) = v :=
  funext fun i => by
    rw [Pi.add_apply, Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

private theorem map_linComb {n m k : ℕ} {F : Type*} [FunLike F (Fin n → ZMod 2) (Fin m → ZMod 2)]
    [LinearMapClass F (ZMod 2) (Fin n → ZMod 2) (Fin m → ZMod 2)]
    (T : F) (v : Fin k → Fin n → ZMod 2) (c : Fin k → ZMod 2) :
    T (linComb v c) = linComb (T ∘ v) c := by
  simp only [linComb, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Function.comp_apply]

private theorem exists_closest_reedMuller {n d : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    ∃ P ∈ Code.reedMuller (ZMod 2) n d, relDistRM n d f = (hammingDist f P : ℝ) / 2 ^ n := by
  classical
  obtain ⟨P, hP, hdist⟩ := Nat.sInf_mem
    (⟨hammingDist f 0, 0, Submodule.zero_mem _, rfl⟩ :
      ((fun g => hammingDist f g) '' (Code.reedMuller (ZMod 2) n d : Set _)).Nonempty)
  refine ⟨P, hP, congrArg (· / (2 : ℝ) ^ n) (IsLeast.csInf_eq ⟨⟨P, hP, rfl⟩, ?_⟩)⟩
  rintro _ ⟨g, hg, rfl⟩
  dsimp only at hdist
  exact Nat.cast_le.2 (hdist ▸ Nat.sInf_le ⟨g, hg, rfl⟩)

private noncomputable def rejProb (n d : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) : ℝ :=
  (#{p : (Fin n → ZMod 2) × FlatFrame n (d + 1) | flatSum f p.1 p.2.val ≠ 0} : ℝ) /
    Fintype.card ((Fin n → ZMod 2) × FlatFrame n (d + 1))

private theorem passes_rmFlatTest_iff (n d : ℕ) (g : (Fin n → Bool) → Bool)
    (r : (Fin n → ZMod 2) × FlatFrame n (d + 1)) :
    (rmFlatTest n d).Passes g r ↔ flatSum (ofBoolTable g) r.1 r.2.val = 0 := by
  simp only [PCP.LocalTest.Passes, rmFlatTest, flatSum, ofBoolTable, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem one_sub_acceptProb_rmFlatTest {n d : ℕ} (hdn : d + 1 ≤ n)
    (g : (Fin n → Bool) → Bool) :
    1 - (rmFlatTest n d).acceptProb g = rejProb n d (ofBoolTable g) := by
  have : Nonempty (FlatFrame n (d + 1)) := nonempty_flatFrame hdn
  rw [PCP.LocalTest.one_sub_acceptProb, rejProb]
  congr 3
  ext r
  simp only [mem_filter, mem_univ, true_and, passes_rmFlatTest_iff]

private theorem rejProb_nonneg (n d : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) : 0 ≤ rejProb n d f := by
  unfold rejProb
  positivity

private theorem card_flat_space (n d : ℕ) :
    (Fintype.card ((Fin n → ZMod 2) × FlatFrame n (d + 1)) : ℝ) =
      (2 : ℝ) ^ n * Fintype.card (FlatFrame n (d + 1)) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]

private def mapFlatFrame {n k : ℕ} (T : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (v : FlatFrame n k) : FlatFrame n k :=
  ⟨T ∘ v.val, fun a ha => v.property a <| T.injective <| by
    change T (linComb v.val a) = T 0
    rw [map_zero, map_linComb]
    exact ha⟩

private theorem card_flatFrame_linComb_mul {n k : ℕ} {c : Fin k → ZMod 2} (hc : c ≠ 0)
    {u : Fin n → ZMod 2} (hu : u ≠ 0) :
    (2 ^ n - 1) * #{v : FlatFrame n k | linComb v.val c = u} = Fintype.card (FlatFrame n k) := by
  have hn : 1 ≤ n :=
    Nat.pos_of_ne_zero fun h0 => hu <| funext fun i => Fin.elim0 (h0 ▸ i)
  have hfiber (w : Fin n → ZMod 2) (hw : w ≠ 0) :
      #{v : FlatFrame n k | linComb v.val c = u} = #{v : FlatFrame n k | linComb v.val c = w} := by
    obtain ⟨b₁, hb₁, hbu₁⟩ := exists_extend_flatFrame hn (isFlatFrame_singleton hu)
    obtain ⟨b₂, hb₂, hbu₂⟩ := exists_extend_flatFrame hn (isFlatFrame_singleton hw)
    let T := (linCombEquiv ⟨b₁, hb₁⟩).symm.trans (linCombEquiv ⟨b₂, hb₂⟩)
    let e₀ : Fin n → ZMod 2 := Pi.single (Fin.castLE hn (0 : Fin 1)) (1 : ZMod 2)
    have hT : T u = w := by
      have h1 : linCombEquiv ⟨b₁, hb₁⟩ e₀ = u := by
        simpa [linCombEquiv, e₀, linComb_single] using hbu₁ 0
      rw [LinearEquiv.trans_apply, ← h1, LinearEquiv.symm_apply_apply]
      simpa [linCombEquiv, e₀, linComb_single] using hbu₂ 0
    refine card_equiv
      { toFun := mapFlatFrame T
        invFun := mapFlatFrame T.symm
        left_inv := fun v => Subtype.ext <| funext fun j => T.symm_apply_apply (v.val j)
        right_inv := fun v => Subtype.ext <| funext fun j => T.apply_symm_apply (v.val j) }
      fun v => by
        simp only [mem_filter, mem_univ, true_and, Equiv.coe_fn_mk, mapFlatFrame, ← map_linComb T]
        exact ⟨fun h => by rw [h, hT], fun h => T.injective (h.trans hT.symm)⟩
  have hsum : ∑ w ∈ (univ : Finset (Fin n → ZMod 2)).erase 0,
        #{v : FlatFrame n k | linComb v.val c = w} = Fintype.card (FlatFrame n k) := by
    rw [← card_univ (α := FlatFrame n k),
      card_eq_sum_card_fiberwise (f := fun v : FlatFrame n k => linComb v.val c)]
    exact fun v _ => mem_coe.2 (mem_erase.2 ⟨fun h0 => hc (v.property c h0), mem_univ _⟩)
  rw [← hsum, ← sum_congr rfl fun w hw => hfiber w (mem_erase.1 hw).1, sum_const, smul_eq_mul,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]

private theorem sum_flat_err_count {n d : ℕ} (E : Finset (Fin n → ZMod 2)) :
    (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1),
      #{c : Fin (d + 1) → ZMod 2 | p.1 + linComb p.2.val c ∈ E}) =
    2 ^ (d + 1) * #E * Fintype.card (FlatFrame n (d + 1)) := by
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type_right,
    show ∀ (c : Fin (d + 1) → ZMod 2) (v : FlatFrame n (d + 1)),
      (∑ x₀ : Fin n → ZMod 2, if x₀ + linComb v.val c ∈ E then 1 else 0) = #E from fun c v => by
        rw [Fintype.sum_equiv (Equiv.addRight (linComb v.val c))
          (fun x₀ => if x₀ + linComb v.val c ∈ E then 1 else 0)
          (fun x => if x ∈ E then 1 else 0) fun _ => rfl]
        simp, sum_const, card_univ, smul_eq_mul]
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  ring

private theorem sum_flat_pair_count {n d : ℕ} (E : Finset (Fin n → ZMod 2))
    {c₁ c₂ : Fin (d + 1) → ZMod 2} (hne : c₂ ≠ c₁) :
    (2 ^ n - 1) * (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1),
      if p.1 + linComb p.2.val c₁ ∈ E ∧ p.1 + linComb p.2.val c₂ ∈ E then 1 else 0) =
    #E * (#E - 1) * Fintype.card (FlatFrame n (d + 1)) := by
  have hcne : c₁ + c₂ ≠ 0 := fun h0 => hne (vec_eq_of_add_eq_zero h0).symm
  have hcount : (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1),
      if p.1 + linComb p.2.val c₁ ∈ E ∧ p.1 + linComb p.2.val c₂ ∈ E then 1 else 0) =
      ∑ x ∈ E, ∑ y ∈ E.erase x, #{v : FlatFrame n (d + 1) | linComb v.val (c₁ + c₂) = x + y} := by
    rw [Fintype.sum_prod_type_right]
    simp only [show ∀ v : FlatFrame n (d + 1),
        (∑ x₀ : Fin n → ZMod 2,
          if x₀ + linComb v.val c₁ ∈ E ∧ x₀ + linComb v.val c₂ ∈ E then 1 else 0) =
        ∑ x : Fin n → ZMod 2, if x ∈ E ∧ x + linComb v.val (c₁ + c₂) ∈ E then 1 else 0 from
      fun v => Fintype.sum_equiv (Equiv.addRight (linComb v.val c₁)) _ _ fun _ => by
        simp only [Equiv.coe_addRight, map_add, add_assoc, vec_add_cancel_left]]
    rw [sum_comm, ← sum_subset (subset_univ E) fun _ _ hxE => sum_eq_zero fun _ _ => by simp [hxE]]
    refine sum_congr rfl fun x hx => ?_
    have hstep (v : FlatFrame n (d + 1)) :
        (if x ∈ E ∧ x + linComb v.val (c₁ + c₂) ∈ E then (1 : ℕ) else 0) =
        ∑ y ∈ E.erase x, if linComb v.val (c₁ + c₂) = x + y then 1 else 0 := by
      have hvne : x + linComb v.val (c₁ + c₂) ≠ x := fun hEq =>
        hcne (v.property (c₁ + c₂) (by
          have hx0 : x + x = 0 := funext fun _ => CharTwo.add_self_eq_zero _
          change linComb v.val (c₁ + c₂) = 0
          simpa only [vec_add_cancel_left, hx0] using congrArg (x + ·) hEq))
      simp only [hx, true_and, show ∀ y : Fin n → ZMod 2,
          (linComb v.val (c₁ + c₂) = x + y) ↔ x + linComb v.val (c₁ + c₂) = y from fun _ =>
        ⟨fun h => by rw [h, vec_add_cancel_left], fun h => by rw [← h, vec_add_cancel_left]⟩,
        sum_ite_eq, mem_erase, hvne, ne_eq, not_false_eq_true]
    simp_rw [hstep]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => (card_filter _ _).symm
  rw [hcount, mul_sum, sum_congr rfl fun x hx => by
    rw [mul_sum, sum_congr rfl fun y hy => card_flatFrame_linComb_mul hcne
      (fun h0 => (mem_erase.1 hy).1 (vec_eq_of_add_eq_zero h0).symm),
      sum_const, card_erase_of_mem hx, smul_eq_mul],
    sum_const, smul_eq_mul, mul_assoc]

private theorem sum_flat_err_pairs_le {n d : ℕ} (hn : 1 ≤ n) (E : Finset (Fin n → ZMod 2)) :
    let N (p : (Fin n → ZMod 2) × FlatFrame n (d + 1)) : ℕ :=
      #{c : Fin (d + 1) → ZMod 2 | p.1 + linComb p.2.val c ∈ E}
    (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1), (N p : ℝ) * ((N p : ℝ) - 1)) ≤
      (2 : ℝ) ^ (d + 1) * ((2 : ℝ) ^ (d + 1) - 1) * ((#E : ℝ) / 2 ^ n) ^ 2 *
        Fintype.card ((Fin n → ZMod 2) × FlatFrame n (d + 1)) := by
  intro N
  have hnat : (2 ^ n - 1) * (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1), N p * (N p - 1)) =
      2 ^ (d + 1) * (2 ^ (d + 1) - 1) * (#E * (#E - 1)) * Fintype.card (FlatFrame n (d + 1)) := by
    have hpair_id (p : (Fin n → ZMod 2) × FlatFrame n (d + 1)) : N p * (N p - 1) =
        ∑ c ∈ (univ : Finset (Fin (d + 1) → ZMod 2)).offDiag,
          if p.1 + linComb p.2.val c.1 ∈ E ∧ p.1 + linComb p.2.val c.2 ∈ E then 1 else 0 := by
      rw [← card_filter, show (univ : Finset (Fin (d + 1) → ZMod 2)).offDiag.filter
          (fun c => p.1 + linComb p.2.val c.1 ∈ E ∧ p.1 + linComb p.2.val c.2 ∈ E) =
          (univ.filter fun c : Fin (d + 1) → ZMod 2 => p.1 + linComb p.2.val c ∈ E).offDiag by
        ext ⟨_, _⟩
        simp only [mem_offDiag, mem_filter, mem_univ, true_and]
        tauto, offDiag_card, ← Nat.mul_sub_one]
    simp_rw [hpair_id]
    rw [sum_comm, mul_sum,
      sum_congr rfl fun c hc => sum_flat_pair_count E (mem_offDiag.1 hc).2.2.symm,
      sum_const, offDiag_card, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      ← Nat.mul_sub_one, smul_eq_mul]
    ring
  have h2n_ge2 : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega : n ≠ 0)
  have hE_le : #E ≤ 2 ^ n :=
    (card_le_univ E).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin, ZMod.card])
  have hnat_cast := congrArg (Nat.cast (R := ℝ)) hnat
  simp only [Nat.cast_mul, Nat.cast_sum,
    show ∀ m : ℕ, ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) from fun m => by
      cases m <;> simp,
    Nat.cast_sub (by omega : 1 ≤ 2 ^ n), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hnat_cast
  refine le_of_mul_le_mul_left ?_ (by cast_linarith : (0 : ℝ) < (2 : ℝ) ^ n - 1)
  rw [hnat_cast, card_flat_space]
  have hcore : (#E : ℝ) * ((#E : ℝ) - 1) ≤
      ((#E : ℝ) / 2 ^ n) ^ 2 * ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1)) := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 2)]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n * (#E : ℝ))
      (by cast_linarith : (0 : ℝ) ≤ (2 : ℝ) ^ n - (#E : ℝ))]
  have h2d_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 1) * ((2 : ℝ) ^ (d + 1) - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (one_le_pow₀ (by norm_num)))
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcore h2d_nn)
    (by positivity : (0 : ℝ) ≤ Fintype.card (FlatFrame n (d + 1)))]

private theorem bonferroni_rejProb_ge {n d : ℕ} (hdn : d + 1 ≤ n) (f : (Fin n → ZMod 2) → ZMod 2)
    (hsmall : relDistRM n d f ≤ (2 : ℝ) ^ (-(d + 2 : ℤ))) :
    (2 : ℝ) ^ d * relDistRM n d f ≤ rejProb n d f := by
  have : Nonempty (FlatFrame n (d + 1)) := nonempty_flatFrame hdn
  obtain ⟨P, hPmem, hPdist⟩ := exists_closest_reedMuller (n := n) (d := d) f
  let E : Finset (Fin n → ZMod 2) := univ.filter fun x => f x ≠ P x
  set δ : ℝ := (#E : ℝ) / 2 ^ n
  rw [show relDistRM n d f = δ from hPdist] at hsmall ⊢
  let N (p : (Fin n → ZMod 2) × FlatFrame n (d + 1)) : ℕ :=
    #{c : Fin (d + 1) → ZMod 2 | p.1 + linComb p.2.val c ∈ E}
  set M : ℝ := (Fintype.card ((Fin n → ZMod 2) × FlatFrame n (d + 1)) : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.2 Fintype.card_pos
  have hsum_N : (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1), (N p : ℝ)) =
      (2 : ℝ) ^ (d + 1) * δ * M := by
    rw [show (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1), (N p : ℝ)) =
        (2 : ℝ) ^ (d + 1) * (#E : ℝ) * Fintype.card (FlatFrame n (d + 1)) by
          exact_mod_cast sum_flat_err_count (d := d) E,
      show M = (2 : ℝ) ^ n * Fintype.card (FlatFrame n (d + 1)) from card_flat_space n d]
    simp only [δ]
    field_simp
  have hsum_pairs := sum_flat_err_pairs_le (d := d) (by omega : 1 ≤ n) E
  have h1 : (∑ p : (Fin n → ZMod 2) × FlatFrame n (d + 1),
        ((N p : ℝ) - (N p : ℝ) * ((N p : ℝ) - 1))) ≤
      (#{p : (Fin n → ZMod 2) × FlatFrame n (d + 1) | flatSum f p.1 p.2.val ≠ 0} : ℝ) := by
    rw [card_filter, Nat.cast_sum]
    refine sum_le_sum fun p _ => ?_
    rcases Nat.lt_trichotomy (N p) 1 with h0 | h1 | hge2
    · rw [show N p = 0 by omega]
      split_ifs <;> norm_num
    · have hfs : flatSum f p.1 p.2.val ≠ 0 := by
        have hdiff : flatSum f p.1 p.2.val =
            ∑ c : Fin (d + 1) → ZMod 2,
              if p.1 + linComb p.2.val c ∈ E then (1 : ZMod 2) else 0 := by
          rw [show flatSum f p.1 p.2.val = flatSum f p.1 p.2.val + flatSum P p.1 p.2.val by
              rw [flatSum_eq_zero_of_mem_reedMuller hPmem p.1 p.2, add_zero],
            flatSum, flatSum, ← sum_add_distrib]
          refine sum_congr rfl fun c _ => ?_
          change f (p.1 + linComb p.2.val c) + P (p.1 + linComb p.2.val c) = _
          simp only [E, mem_filter, mem_univ, true_and]
          rcases ZMod.eq_zero_or_one (f (p.1 + linComb p.2.val c)) with hf0 | hf0 <;>
            rcases ZMod.eq_zero_or_one (P (p.1 + linComb p.2.val c)) with hp0 | hp0 <;>
            simp [hf0, hp0, CharTwo.add_self_eq_zero]
        obtain ⟨c₀, hc₀⟩ := card_eq_one.1 h1
        rw [hdiff, ← sum_filter, hc₀, sum_singleton]
        exact one_ne_zero
      rw [h1, ite_eq_left hfs]
      norm_num
    · exact (by cast_nlinarith : (N p : ℝ) - (N p : ℝ) * ((N p : ℝ) - 1) ≤ 0).trans
        (by split_ifs <;> norm_num)
  rw [sum_sub_distrib, hsum_N] at h1
  have h2d_small : (2 : ℝ) ^ (d + 1) * δ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans_eq (by
      rw [two_pow_mul_zpow_eq (c := -1) (by omega)]
      norm_num)
  have hquad : (2 : ℝ) ^ d * δ ≤
      (2 : ℝ) ^ (d + 1) * δ - (2 : ℝ) ^ (d + 1) * ((2 : ℝ) ^ (d + 1) - 1) * δ ^ 2 := by
    have hring : (2 : ℝ) ^ (d + 1) * δ - (2 : ℝ) ^ (d + 1) * ((2 : ℝ) ^ (d + 1) - 1) * δ ^ 2 -
        (2 : ℝ) ^ d * δ = ((2 : ℝ) ^ (d + 1) * δ) * (1 / 2 - (2 : ℝ) ^ (d + 1) * δ) +
          (2 : ℝ) ^ (d + 1) * δ ^ 2 := by
      rw [pow_succ']
      ring
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 1) * δ)
      (by linarith : (0 : ℝ) ≤ 1 / 2 - (2 : ℝ) ^ (d + 1) * δ),
      show (0 : ℝ) ≤ (2 : ℝ) ^ (d + 1) * δ ^ 2 by positivity]
  exact (le_div_iff₀ hMpos).2 (by linarith [mul_le_mul_of_nonneg_right hquad hMpos.le])

/-! ### Private named affine hyperplanes, `exists_linearEquiv_dot_eq` embeddings, and averaging -/

@[ext]
private structure Hyperplane (n : ℕ) where
  normal : Fin n → ZMod 2
  ne_zero : normal ≠ 0
  rhs : ZMod 2
  deriving DecidableEq

private def Hyperplane.equivProd (n : ℕ) :
    Hyperplane n ≃ {a : Fin n → ZMod 2 // a ≠ 0} × ZMod 2 where
  toFun h := (⟨h.normal, h.ne_zero⟩, h.rhs)
  invFun p := ⟨p.1.val, p.1.property, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeHyperplane (n : ℕ) : Fintype (Hyperplane n) :=
  Fintype.ofEquiv _ (Hyperplane.equivProd n).symm

private theorem card_hyperplanes (n : ℕ) : Fintype.card (Hyperplane n) = 2 * (2 ^ n - 1) := by
  rw [Fintype.card_congr (Hyperplane.equivProd n), Fintype.card_prod, Fintype.card_subtype_compl,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_unique, mul_comm]

private theorem card_hyperplanes_pos (m : ℕ) : (0 : ℝ) < Fintype.card (Hyperplane (m + 1)) := by
  rw [card_hyperplanes]
  have := Nat.one_lt_two_pow (Nat.succ_ne_zero m)
  exact_mod_cast (by omega : 0 < 2 * (2 ^ (m + 1) - 1))

private noncomputable def hyperplaneEquiv {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0) :
    (Fin (n + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 1) → ZMod 2) :=
  Classical.choose (exists_linearEquiv_dot_eq (Nat.succ_pos n) (isFlatFrame_singleton ha))

private theorem hyperplaneEquiv_zero {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0)
    (x : Fin (n + 1) → ZMod 2) : hyperplaneEquiv a ha x 0 = ∑ i, a i * x i :=
  Classical.choose_spec (exists_linearEquiv_dot_eq (Nat.succ_pos n) (isFlatFrame_singleton ha)) 0 x

private noncomputable def hyperplaneLin {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n + 1) → ZMod 2) :=
  (hyperplaneEquiv a ha).symm.toLinearMap.comp (insertNthZeroLin 0)

private noncomputable def hyperplaneProj {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0) :
    (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun x := Fin.tail (hyperplaneEquiv a ha x)
  map_add' _ _ := funext fun _ => by simp [Fin.tail]
  map_smul' _ _ := funext fun _ => by simp [Fin.tail]

private noncomputable def hyperplaneEmb {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0)
    (b : ZMod 2) (y : Fin n → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  (hyperplaneEquiv a ha).symm (Fin.cons b y)

private theorem hyperplaneEmb_zero {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0) :
    hyperplaneEmb a ha 0 = hyperplaneLin a ha := funext fun y => by
  simp only [hyperplaneEmb, hyperplaneLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    insertNthZeroLin, LinearMap.coe_mk, AddHom.coe_mk, Fin.insertNth_zero, cast_eq]

private theorem hyperplaneEmb_add {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0) (b : ZMod 2)
    (x y : Fin n → ZMod 2) :
    hyperplaneEmb a ha b (x + y) = hyperplaneEmb a ha b x + hyperplaneLin a ha y := by
  rw [← hyperplaneEmb_zero, hyperplaneEmb, hyperplaneEmb, hyperplaneEmb, ← map_add]
  exact congrArg _ <| funext fun i => Fin.cases (by simp) (fun _ => by simp) i

private theorem hyperplaneEmb_dot {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0) (b : ZMod 2)
    (y : Fin n → ZMod 2) : (∑ i : Fin (n + 1), a i * hyperplaneEmb a ha b y i) = b := by
  rw [← hyperplaneEquiv_zero a ha, hyperplaneEmb, LinearEquiv.apply_symm_apply, Fin.cons_zero]

private theorem hyperplaneProj_emb {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0) (b : ZMod 2) :
    LeftInverse (hyperplaneProj a ha) (hyperplaneEmb a ha b) := fun y => by
  simp only [hyperplaneProj, hyperplaneEmb, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.apply_symm_apply, Fin.tail_cons]

private theorem hyperplaneEmb_eq_self {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0) (b : ZMod 2)
    {x : Fin (n + 1) → ZMod 2} (hx : (∑ i, a i * x i) = b) :
    hyperplaneEmb a ha b (hyperplaneProj a ha x) = x := by
  simp only [hyperplaneEmb, hyperplaneProj, LinearMap.coe_mk, AddHom.coe_mk, ← hx,
    ← hyperplaneEquiv_zero a ha, Fin.cons_self_tail, LinearEquiv.symm_apply_apply]

private theorem hyperplaneLin_injective {n : ℕ} (a : Fin (n + 1) → ZMod 2) (ha : a ≠ 0) :
    Injective (hyperplaneLin a ha) :=
  hyperplaneEmb_zero a ha ▸ (hyperplaneProj_emb a ha 0).injective

private noncomputable abbrev Hyperplane.emb {n : ℕ} (h : Hyperplane (n + 1)) :
    (Fin n → ZMod 2) → (Fin (n + 1) → ZMod 2) := hyperplaneEmb h.normal h.ne_zero h.rhs

private noncomputable abbrev Hyperplane.lin {n : ℕ} (h : Hyperplane (n + 1)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n + 1) → ZMod 2) := hyperplaneLin h.normal h.ne_zero

private abbrev FlatInHyperplane (n d : ℕ) : Type :=
  Hyperplane (n + 1) × ((Fin n → ZMod 2) × FlatFrame n (d + 1))

private noncomputable def hyperplaneFlatLift {n d : ℕ} :
    FlatInHyperplane n d → (Fin (n + 1) → ZMod 2) × FlatFrame (n + 1) (d + 1)
  | (h, (x₀, v)) =>
    (h.emb x₀, ⟨h.lin ∘ v.val, fun c hc => v.property c <|
      hyperplaneLin_injective h.normal h.ne_zero <| by
        change h.lin (linComb v.val c) = h.lin 0
        rw [map_zero, map_linComb]
        exact hc⟩)

private theorem hyperplaneFlatLift_flatSum {n d : ℕ} (f : (Fin (n + 1) → ZMod 2) → ZMod 2)
    (h : Hyperplane (n + 1)) (p : (Fin n → ZMod 2) × FlatFrame n (d + 1)) :
    flatSum (f ∘ h.emb) p.1 p.2.val =
      flatSum f (hyperplaneFlatLift (h, p)).1 (hyperplaneFlatLift (h, p)).2.val :=
  sum_congr rfl fun _ _ => congrArg f <| by
    simp only [hyperplaneFlatLift, Hyperplane.emb, Hyperplane.lin, hyperplaneEmb_add, map_sum,
      map_smul, Function.comp_apply]

private theorem hyperplaneFlatLift_card_fiber {n d : ℕ} (hdn : d + 1 ≤ n)
    (x : (Fin (n + 1) → ZMod 2) × FlatFrame (n + 1) (d + 1)) :
    #{y : FlatInHyperplane n d | hyperplaneFlatLift y = x} = 2 ^ (n + 1 - (d + 1)) - 1 := by
  have horth : #{a : Fin (n + 1) → ZMod 2 | a ≠ 0 ∧ ∀ j : Fin (d + 1),
      (∑ i, a i * x.2.val j i) = 0} = 2 ^ (n + 1 - (d + 1)) - 1 := by
    obtain ⟨E, hE⟩ := exists_linearEquiv_dot_eq (by omega : d + 1 ≤ n + 1) x.2.property
    have hbij : #{a : Fin (n + 1) → ZMod 2 | a ≠ 0 ∧ ∀ j : Fin (d + 1),
          (∑ i, a i * x.2.val j i) = 0} =
        #((univ.filter fun y : Fin (n + 1) → ZMod 2 =>
            ∀ j : Fin (d + 1), y (Fin.castLE (by omega) j) = 0).erase 0) :=
      card_equiv E.toEquiv fun a => by
        simp only [mem_filter, mem_univ, true_and, mem_erase, LinearEquiv.coe_toEquiv,
          map_ne_zero_iff E E.injective, hE, mul_comm]
    rw [hbij, card_erase_of_mem (by simp), card_filter_prefix_eq (by omega) 0]
  rw [← horth]
  refine card_nbij (fun y => y.1.normal) ?_ ?_ ?_
  · rintro ⟨h, p₀, w⟩ hy
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hy ⊢
    refine ⟨h.ne_zero, fun j => ?_⟩
    rw [← congrFun (congrArg (fun p => p.2.val) hy) j]
    simpa only [hyperplaneFlatLift, Function.comp_apply, Hyperplane.lin, ← hyperplaneEmb_zero] using
      hyperplaneEmb_dot h.normal h.ne_zero 0 (w.val j)
  · rintro ⟨h₁, p₁, w₁⟩ hy₁ ⟨h₂, p₂, w₂⟩ hy₂ haEq
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hy₁ hy₂ haEq
    have hx₁ : h₁.emb p₁ = x.1 := congrArg Prod.fst hy₁
    have hx₂ : h₂.emb p₂ = x.1 := congrArg Prod.fst hy₂
    obtain rfl : h₁ = h₂ := Hyperplane.ext haEq <| by
      rw [← hyperplaneEmb_dot h₁.normal h₁.ne_zero h₁.rhs p₁,
        ← hyperplaneEmb_dot h₂.normal h₂.ne_zero h₂.rhs p₂]
      change (∑ i, h₁.normal i * h₁.emb p₁ i) = ∑ i, h₂.normal i * h₂.emb p₂ i
      rw [hx₁, hx₂, haEq]
    exact Prod.ext rfl (Prod.ext
      ((hyperplaneProj_emb h₁.normal h₁.ne_zero h₁.rhs).injective (hx₁.trans hx₂.symm))
      (Subtype.ext <| funext fun j => hyperplaneLin_injective h₁.normal h₁.ne_zero <|
        (congrFun (congrArg (fun q => q.2.val) hy₁) j).trans
          (congrFun (congrArg (fun q => q.2.val) hy₂) j).symm))
  · intro a ha
    simp only [mem_coe, mem_filter, mem_univ, true_and] at ha
    let b : ZMod 2 := ∑ i, a i * x.1 i
    let wfun : Fin (d + 1) → Fin n → ZMod 2 := fun j => hyperplaneProj a ha.1 (x.2.val j)
    have hw_lin (j : Fin (d + 1)) : hyperplaneLin a ha.1 (wfun j) = x.2.val j := by
      simpa only [← hyperplaneEmb_zero] using hyperplaneEmb_eq_self a ha.1 0 (ha.2 j)
    have hwFrame : IsFlatFrame wfun := fun c hc => x.2.property c <| by
      simpa only [map_sum, map_smul, hw_lin, map_zero] using congrArg (hyperplaneLin a ha.1) hc
    refine ⟨(⟨a, ha.1, b⟩, (hyperplaneProj a ha.1 x.1, ⟨wfun, hwFrame⟩)),
      mem_coe.2 (mem_filter.2 ⟨mem_univ _,
        Prod.ext (hyperplaneEmb_eq_self a ha.1 b rfl) (Subtype.ext (funext hw_lin))⟩), rfl⟩

private theorem rejProb_succ_eq_expect_hyperplanes {n d : ℕ} (hdn : d + 1 ≤ n)
    (f : (Fin (n + 1) → ZMod 2) → ZMod 2) :
    rejProb (n + 1) d f = 𝔼 h : Hyperplane (n + 1), rejProb n d (f ∘ h.emb) := by
  have : Nonempty (FlatFrame n (d + 1)) := nonempty_flatFrame hdn
  have : Nonempty (FlatFrame (n + 1) (d + 1)) := nonempty_flatFrame (by omega)
  let Y := FlatInHyperplane n d
  let X := (Fin (n + 1) → ZMod 2) × FlatFrame (n + 1) (d + 1)
  set C : ℕ := 2 ^ (n + 1 - (d + 1)) - 1
  have hCpos : 0 < C := by
    have := Nat.one_lt_two_pow (by omega : n + 1 - (d + 1) ≠ 0)
    omega
  have hcard_pre (P : X → Prop) [DecidablePred P] :
      #{y : Y | P (hyperplaneFlatLift y)} = C * #{x : X | P x} := by
    rw [card_eq_sum_card_fiberwise (f := hyperplaneFlatLift) (t := univ.filter P)
      fun _ hy => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hy)).2⟩),
      sum_congr (g := fun _ => C) rfl fun x hx => by
        rw [show C = 2 ^ (n + 1 - (d + 1)) - 1 from rfl, ← hyperplaneFlatLift_card_fiber hdn x]
        exact congrArg card (ext fun y => by
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ (mem_filter.1 hx).2, h⟩⟩),
      sum_const, smul_eq_mul, mul_comm]
  have hYcard : Fintype.card Y = C * Fintype.card X := by
    simpa only [filter_true, card_univ] using hcard_pre (fun _ => True)
  have hYrej : #{y : Y | flatSum (f ∘ y.1.emb) y.2.1 y.2.2.val ≠ 0} =
      C * #{x : X | flatSum f x.1 x.2.val ≠ 0} := by
    convert hcard_pre (fun x => flatSum f x.1 x.2.val ≠ 0) using 2
    ext ⟨h, p⟩
    simp only [mem_filter, mem_univ, true_and, hyperplaneFlatLift_flatSum]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [rejProb, div_eq_mul_inv, ← sum_mul, mul_assoc, ← mul_inv]
  rw [show (∑ h : Hyperplane (n + 1), (#{p : (Fin n → ZMod 2) × FlatFrame n (d + 1) |
        flatSum (f ∘ h.emb) p.1 p.2.val ≠ 0} : ℝ)) =
      (C : ℝ) * (#{x : X | flatSum f x.1 x.2.val ≠ 0} : ℝ) from by
      exact_mod_cast (by
        rw [← hYrej, card_filter, Fintype.sum_prod_type]
        simp only [card_filter]),
    show (Fintype.card ((Fin n → ZMod 2) × FlatFrame n (d + 1)) : ℝ) *
        Fintype.card (Hyperplane (n + 1)) = (C : ℝ) * Fintype.card X from by
      exact_mod_cast (by
        rw [← hYcard, mul_comm]
        exact (Fintype.card_prod _ _).symm),
    ← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_left _ _ (by exact_mod_cast hCpos.ne')]

/-! ### Base induction: `2 ^ (d + 1 - n) ≤ rejProb n d f` for `f ∉ RM(n, d)` -/

private theorem base_rejProb_eq_one_of_eq {d : ℕ} {f : (Fin (d + 1) → ZMod 2) → ZMod 2}
    (hf : f ∉ Code.reedMuller (ZMod 2) (d + 1) d) : rejProb (d + 1) d f = 1 := by
  have : Nonempty (FlatFrame (d + 1) (d + 1)) := nonempty_flatFrame le_rfl
  have hflat_eq (x₀ : Fin (d + 1) → ZMod 2) (v : FlatFrame (d + 1) (d + 1)) :
      flatSum f x₀ v.val = ∑ x : Fin (d + 1) → ZMod 2, f x :=
    Fintype.sum_equiv ((linCombEquiv v).toEquiv.trans (Equiv.addLeft x₀))
      (fun c => f (x₀ + linComb v.val c)) f fun _ => rfl
  have hsum_ne : (∑ x : Fin (d + 1) → ZMod 2, f x) ≠ 0 := fun h0 =>
    hf <| (mem_reedMuller_zmod2_iff_forall_flatSum f).2 fun x₀ v => by rw [hflat_eq x₀ v, h0]
  unfold rejProb
  rw [show (univ.filter fun p : (Fin (d + 1) → ZMod 2) × FlatFrame (d + 1) (d + 1) =>
      flatSum f p.1 p.2.val ≠ 0) = univ by
    ext p
    simpa only [mem_filter, mem_univ, true_and, iff_true, hflat_eq p.1 p.2] using hsum_ne,
    card_univ, div_self (by exact_mod_cast Fintype.card_ne_zero)]

private theorem mem_reedMuller_of_deg_succ_and_slices {m d : ℕ} (hdm : d + 1 ≤ m)
    {f' : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hf'1 : f' ∈ Code.reedMuller (ZMod 2) (m + 1) (d + 1))
    (hf'0 : ∀ j : Fin (m + 1),
      (fun z : Fin m → ZMod 2 => f' (j.insertNth 0 z)) ∈ Code.reedMuller (ZMod 2) m d) :
    f' ∈ Code.reedMuller (ZMod 2) (m + 1) d := by
  rw [mem_reedMuller_zmod2_iff_subsetMobius]
  intro T hT
  by_cases hT1 : d + 1 < #T
  · exact (mem_reedMuller_zmod2_iff_subsetMobius.1 hf'1) T hT1
  · obtain ⟨j, hjT⟩ : ∃ j : Fin (m + 1), j ∉ T := by finset_card
    set T' : Finset (Fin m) := T.preimage j.succAbove Fin.succAbove_right_injective.injOn
    have hT'img : T'.image j.succAbove = T := by
      ext i
      refine Fin.succAboveCases j (by simp [Fin.succAbove_ne, hjT])
        (fun _ => by simp [T', mem_image, mem_preimage]) i
    have hT'card : #T' = #T := by
      rw [← hT'img, card_image_of_injective _ Fin.succAbove_right_injective]
    rw [← hT'img, powerset_image,
      sum_image (Finset.image_injective Fin.succAbove_right_injective).injOn]
    simpa only [show ∀ U : Finset (Fin m), setInd (U.image j.succAbove) = j.insertNth 0 (setInd U)
      from fun _ => funext fun i => Fin.succAboveCases j
        (by simp [setInd, mem_image, Fin.succAbove_ne]) (fun _ => by simp [setInd, mem_image]) i]
      using (mem_reedMuller_zmod2_iff_subsetMobius.1 (hf'0 j)) T' (by omega)

open scoped Classical in
private theorem bad_hyperplanes_ge_of_deg_succ {m d : ℕ} (hdm : d + 1 ≤ m)
    {f : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hf : f ∉ Code.reedMuller (ZMod 2) (m + 1) d)
    (hf1 : f ∈ Code.reedMuller (ZMod 2) (m + 1) (d + 1)) :
    2 ^ (m + 1) - 1 ≤ #{h : Hyperplane (m + 1) | f ∘ h.emb ∉ Code.reedMuller (ZMod 2) m d} := by
  classical
  set B := (univ : Finset (Hyperplane (m + 1))).filter fun h =>
    f ∘ h.emb ∉ Code.reedMuller (ZMod 2) m d
  set S : Finset (Fin (m + 1) → ZMod 2) :=
    univ.filter fun a => ∃ ha : a ≠ 0, f ∘ hyperplaneEmb a ha 0 ∈ Code.reedMuller (ZMod 2) m d
  have hS_lt : #S < 2 ^ m := by
    by_contra hge
    push Not at hge
    obtain ⟨a, haS, haFrame⟩ := exists_flatFrame_of_card_ge_pow
      (fun h0 => (mem_filter.1 h0).2.1 rfl) hge
    obtain ⟨E, hE⟩ := exists_linearEquiv_dot_eq le_rfl haFrame
    have hf'0 (j : Fin (m + 1)) :
        (fun z : Fin m → ZMod 2 => f (E.symm (j.insertNth 0 z))) ∈
          Code.reedMuller (ZMod 2) m d := by
      obtain ⟨haj0, hmemj⟩ := (mem_filter.1 (haS j)).2
      convert comp_linear_mem_reedMuller hmemj
        ((hyperplaneProj (a j) haj0).comp (E.symm.toLinearMap.comp (insertNthZeroLin j))) using 1
      ext z
      refine congrArg f (hyperplaneEmb_eq_self (a j) haj0 0 ?_).symm
      simpa only [LinearEquiv.apply_symm_apply, Fin.castLE_refl, Fin.insertNth_apply_same] using
        (hE j (E.symm (j.insertNth 0 z))).symm
    have hf'd := mem_reedMuller_of_deg_succ_and_slices hdm
      (comp_linear_mem_reedMuller hf1 E.symm.toLinearMap) hf'0
    exact hf (by
      simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] using
        comp_linear_mem_reedMuller hf'd E.toLinearMap)
  have hboth_iff (a : Fin (m + 1) → ZMod 2) (ha : a ≠ 0) :
      f ∘ hyperplaneEmb a ha 0 ∈ Code.reedMuller (ZMod 2) m d ↔
        f ∘ hyperplaneEmb a ha 1 ∈ Code.reedMuller (ZMod 2) m d := by
    have hdiff : (f ∘ hyperplaneEmb a ha 1) + (f ∘ hyperplaneEmb a ha 0) ∈
        Code.reedMuller (ZMod 2) m d := by
      convert comp_linear_mem_reedMuller
        (translate_add_mem_reedMuller hf1 ((hyperplaneEquiv a ha).symm (Pi.single 0 1)))
        (hyperplaneLin a ha) using 1
      ext y
      simp only [Function.comp_apply, Pi.add_apply, ← hyperplaneEmb_zero]
      rw [show hyperplaneEmb a ha 0 y + (hyperplaneEquiv a ha).symm (Pi.single 0 1) =
          hyperplaneEmb a ha 1 y by
        rw [hyperplaneEmb, hyperplaneEmb, ← map_add]
        exact congrArg _ <| funext fun i => Fin.cases (by simp) (fun _ => by simp) i]
    rw [show f ∘ hyperplaneEmb a ha 1 =
        ((f ∘ hyperplaneEmb a ha 1) + (f ∘ hyperplaneEmb a ha 0)) + (f ∘ hyperplaneEmb a ha 0) from
      funext fun _ => by
        simp only [Pi.add_apply]
        grind, Submodule.add_mem_iff_right _ hdiff]
  have hcompl_le : #(univ \ B) ≤ 2 * #S :=
    (card_le_card_of_injOn (t := S ×ˢ (univ : Finset (ZMod 2))) (fun h => (h.normal, h.rhs))
      (fun h hh => by
        simp only [B, mem_coe, mem_sdiff, mem_filter, mem_univ, true_and, not_not] at hh
        refine mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h.ne_zero, ?_⟩, mem_univ _⟩)
        rcases ZMod.eq_zero_or_one h.rhs with hr | hr
        · simpa only [Hyperplane.emb, hr] using hh
        · exact (hboth_iff h.normal h.ne_zero).2 (by simpa only [Hyperplane.emb, hr] using hh))
      fun _ _ _ _ hEq => Hyperplane.ext (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)).trans_eq
      (by rw [card_product, card_univ, ZMod.card, mul_comm])
  have htot : #B + #(univ \ B) = Fintype.card (Hyperplane (m + 1)) := by finset_card
  rw [card_hyperplanes] at htot
  have : 2 ^ (m + 1) = 2 * 2 ^ m := Nat.pow_succ'
  omega

open scoped Classical in
private theorem bad_hyperplanes_ge_of_not_deg_succ {m d : ℕ}
    {f : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hf1 : f ∉ Code.reedMuller (ZMod 2) (m + 1) (d + 1)) :
    2 ^ (m + 1) - 1 ≤ #{h : Hyperplane (m + 1) | f ∘ h.emb ∉ Code.reedMuller (ZMod 2) m d} := by
  classical
  set B := (univ : Finset (Hyperplane (m + 1))).filter fun h =>
    f ∘ h.emb ∉ Code.reedMuller (ZMod 2) m d
  have hexB (a : Fin (m + 1) → ZMod 2) (ha : a ≠ 0) :
      ∃ b : ZMod 2, (⟨a, ha, b⟩ : Hyperplane (m + 1)) ∈ B := by
    by_contra hnone
    push Not at hnone
    have hb (b : ZMod 2) : f ∘ hyperplaneEmb a ha b ∈ Code.reedMuller (ZMod 2) m d := by
      simpa only [B, Hyperplane.emb, mem_filter, mem_univ, true_and, not_not] using hnone b
    let proj := hyperplaneProj a ha
    let g (b : ZMod 2) : (Fin (m + 1) → ZMod 2) → ZMod 2 :=
      fun x => (f ∘ hyperplaneEmb a ha b) (proj x)
    have hf_eq : f = g 0 + (fun x => ∑ i, a i * x i) * (g 0 + g 1) := funext fun x => by
      simp only [g, proj, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
      rcases ZMod.eq_zero_or_one (∑ i, a i * x i) with hx0 | hx1
      · rw [hx0, zero_mul, add_zero, hyperplaneEmb_eq_self a ha 0 hx0]
      · rw [hx1, one_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add,
          hyperplaneEmb_eq_self a ha 1 hx1]
    have hg_ld (b : ZMod 2) := mem_reedMuller_zmod2_iff_lowDegree.1
      (comp_linear_mem_reedMuller (hb b) proj)
    have hL : (fun x : Fin (m + 1) → ZMod 2 => ∑ i, a i * x i) ∈
        Code.reedMuller (ZMod 2) (m + 1) 1 :=
      Code.mem_reedMuller.2 ⟨∑ i, MvPolynomial.C (a i) * MvPolynomial.X i, by total_degree,
        funext fun x => by simp [map_sum, map_mul]⟩
    have hmul := mul_mem_lowDegree (mem_reedMuller_zmod2_iff_lowDegree.1 hL)
      (Submodule.add_mem _ (hg_ld 0) (hg_ld 1))
    rw [Nat.add_comm 1 d] at hmul
    exact hf1 (hf_eq ▸ mem_reedMuller_zmod2_iff_lowDegree.2
      (Submodule.add_mem _ (lowDegree_mono (Nat.le_succ d) (hg_ld 0)) hmul))
  rw [show 2 ^ (m + 1) - 1 = #((univ : Finset (Fin (m + 1) → ZMod 2)).erase 0) by
    rw [card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]]
  exact card_le_card_of_injOn
    (fun a => if ha : a ≠ 0 then ⟨a, ha, Classical.choose (hexB a ha)⟩
      else ⟨Pi.single 0 1, fun h0 => by simpa using congrFun h0 0, 0⟩)
    (fun a ha => by
      have ha0 : a ≠ 0 := (mem_erase.1 (mem_coe.1 ha)).1
      simpa only [dite_eq_left ha0] using mem_coe.2 (Classical.choose_spec (hexB a ha0)))
    fun a₁ ha₁ a₂ ha₂ h => by
      have h1 : a₁ ≠ 0 := (mem_erase.1 (mem_coe.1 ha₁)).1
      have h2 : a₂ ≠ 0 := (mem_erase.1 (mem_coe.1 ha₂)).1
      simpa only [dite_eq_left h1, dite_eq_left h2] using congrArg Hyperplane.normal h

private theorem base_rejProb_ge {n d : ℕ} (hdn : d + 1 ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : f ∉ Code.reedMuller (ZMod 2) n d) :
    (2 : ℝ) ^ ((d + 1 : ℤ) - n) ≤ rejProb n d f := by
  classical
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hbase : m = d
    · subst m
      rw [base_rejProb_eq_one_of_eq hf, show (d + 1 : ℤ) - ((d + 1 : ℕ) : ℤ) = 0 by omega,
        zpow_zero]
    · have hdm : d + 1 ≤ m := by omega
      rw [rejProb_succ_eq_expect_hyperplanes hdm]
      set B : Finset (Hyperplane (m + 1)) := univ.filter fun h =>
        f ∘ h.emb ∉ Code.reedMuller (ZMod 2) m d
      have hB_ge : 2 ^ (m + 1) - 1 ≤ #B :=
        if hf1 : f ∈ Code.reedMuller (ZMod 2) (m + 1) (d + 1) then
          bad_hyperplanes_ge_of_deg_succ hdm hf hf1
        else bad_hyperplanes_ge_of_not_deg_succ hf1
      rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ (card_hyperplanes_pos m)]
      calc (2 : ℝ) ^ ((d + 1 : ℤ) - ↑(m + 1)) * Fintype.card (Hyperplane (m + 1))
          = ((2 ^ (m + 1) - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((d + 1 : ℤ) - m) := by
            rw [card_hyperplanes, Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ), ← mul_assoc,
              mul_comm _ ((2 ^ (m + 1) - 1 : ℕ) : ℝ), mul_assoc,
              ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 2
            omega
        _ ≤ (#B : ℝ) * (2 : ℝ) ^ ((d + 1 : ℤ) - m) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hB_ge) (zpow_pos (by norm_num) _).le
        _ ≤ ∑ h ∈ B, rejProb m d (f ∘ h.emb) :=
            (nsmul_eq_mul _ _).symm.trans_le
              (card_nsmul_le_sum B _ _ fun h hh => ih hdm (mem_filter.1 hh).2)
        _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => rejProb_nonneg _ _ _

/-! ### BKSSZ universal-constant `1 / 64` induction and amplification -/

private theorem bkssz_bad_hyperplane_mem {m d : ℕ} {f : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (h : Hyperplane (m + 1))
    (hab : relDistRM m d (f ∘ h.emb) ≤ (2 : ℝ) ^ (-(d + 5 : ℤ))) :
    ∃ P ∈ Code.reedMuller (ZMod 2) (m + 1) d,
      (#{x : Fin (m + 1) → ZMod 2 | (∑ i, h.normal i * x i) = h.rhs ∧ f x ≠ P x} : ℝ) ≤
        (2 : ℝ) ^ (-(d + 5 : ℤ)) * 2 ^ ((m + 1) - 1) := by
  obtain ⟨P₀, hP₀mem, hP₀dist⟩ := exists_closest_reedMuller (n := m) (d := d) (f ∘ h.emb)
  refine ⟨fun x => P₀ (hyperplaneProj h.normal h.ne_zero x),
    comp_linear_mem_reedMuller hP₀mem (hyperplaneProj h.normal h.ne_zero), ?_⟩
  have hcard_eq : #{x : Fin (m + 1) → ZMod 2 |
        (∑ i, h.normal i * x i) = h.rhs ∧ f x ≠ P₀ (hyperplaneProj h.normal h.ne_zero x)} =
      hammingDist (f ∘ h.emb) P₀ :=
    (card_nbij' h.emb (hyperplaneProj h.normal h.ne_zero)
      (fun y hy => by
        simp only [mem_coe, mem_filter, mem_univ, true_and, Function.comp_apply] at hy ⊢
        exact ⟨hyperplaneEmb_dot h.normal h.ne_zero h.rhs y, by
          rwa [hyperplaneProj_emb h.normal h.ne_zero h.rhs y]⟩)
      (fun x hx => by
        simp only [mem_coe, mem_filter, mem_univ, true_and, Function.comp_apply,
          Hyperplane.emb] at hx ⊢
        rw [hyperplaneEmb_eq_self h.normal h.ne_zero h.rhs hx.1]
        exact hx.2)
      (fun y _ => hyperplaneProj_emb h.normal h.ne_zero h.rhs y)
      (fun x hx => hyperplaneEmb_eq_self h.normal h.ne_zero h.rhs (mem_filter.1 hx).2.1)).symm
  rw [hcard_eq, Nat.add_sub_cancel]
  exact (div_le_iff₀ (by positivity)).1 (hP₀dist ▸ hab)

open scoped Classical in
private theorem bkssz_bad_hyperplanes_le {m d : ℕ} (hdm : d + 6 ≤ m)
    {f : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hfar : (2 : ℝ) ^ (-(d + 3 : ℤ)) ≤ relDistRM (m + 1) d f) :
    let Bad : Finset (Hyperplane (m + 1)) := univ.filter fun h =>
      relDistRM m d (f ∘ h.emb) ≤ (2 : ℝ) ^ (-(d + 5 : ℤ))
    (#Bad : ℝ) ≤ (2 : ℝ) ^ ((d + 5 : ℤ) - ↑(m + 1)) * Fintype.card (Hyperplane (m + 1)) := by
  intro Bad
  have hbad_b (b : ZMod 2) : #(Bad.filter fun h => h.rhs = b) < 2 ^ (d + 5) :=
    (card_le_card_of_injOn Hyperplane.normal
      (fun h hh => by
        rcases mem_filter.1 (mem_coe.1 hh) with ⟨hBad, rfl⟩
        exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h.ne_zero,
          bkssz_bad_hyperplane_mem h (mem_filter.1 hBad).2⟩))
      fun h₁ hh₁ h₂ hh₂ hEq =>
        Hyperplane.ext hEq ((mem_filter.1 hh₁).2.trans (mem_filter.1 hh₂).2.symm)).trans_lt
      (bkssz_hyperplane_sewing_bound (by omega) b hfar)
  have hBad_card : #Bad ≤ 2 * (2 ^ (d + 5) - 1) := by
    have hsplit := card_filter_add_card_filter_not (s := Bad) (fun h => h.rhs = 0)
    rw [show Bad.filter (fun h => ¬ h.rhs = 0) = Bad.filter fun h => h.rhs = 1 by
      ext h
      simp only [mem_filter, ForMathlib.ZMod.ne_zero_iff_eq_one]] at hsplit
    have := hbad_b 0
    have := hbad_b 1
    omega
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1))
  rw [mul_right_comm, mul_comm ((2 : ℝ) ^ ((d + 5 : ℤ) - ↑(m + 1))),
    two_pow_mul_zpow_eq (c := ((d + 5 : ℕ) : ℤ)) (by omega), zpow_natCast, card_hyperplanes,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (Nat.one_le_pow _ 2 (by norm_num)), Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]
  have hBad_r : (#Bad : ℝ) ≤ 2 * ((2 : ℝ) ^ (d + 5) - 1) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (Nat.one_le_pow _ 2 (by norm_num)),
      Nat.cast_pow, Nat.cast_one] using (Nat.cast_le (α := ℝ)).2 hBad_card
  have hpow_le : (2 : ℝ) ^ (d + 5) ≤ (2 : ℝ) ^ (m + 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : d + 5 ≤ m + 1)
  nlinarith

private theorem not_mem_reedMuller_of_pos_le_relDist {n d : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    {r : ℝ} (hr : 0 < r) (h : r ≤ relDistRM n d f) : f ∉ Code.reedMuller (ZMod 2) n d :=
  fun hf => by
    linarith [relDistRM_le_hammingDist (f := f) hf, show (hammingDist f f : ℝ) / 2 ^ n = 0 by simp]

private theorem bkssz_far_rejProb_ge {n d : ℕ} (hdn : d + 6 ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hfar : (2 : ℝ) ^ (-(d + 3 : ℤ)) ≤ relDistRM n d f) :
    (1 / 64 : ℝ) * (1 + (2 : ℝ) ^ ((d + 6 : ℤ) - n)) ≤ rejProb n d f := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = d + 6 + k := ⟨n - (d + 6), by omega⟩
  clear hdn
  induction k with
  | zero =>
    have hbase := base_rejProb_ge (n := d + 6 + 0) (d := d) (by omega)
      (not_mem_reedMuller_of_pos_le_relDist (zpow_pos (by norm_num) _) hfar)
    rw [show (d + 6 : ℤ) - ↑(d + 6 + 0) = 0 by omega, zpow_zero]
    exact (by norm_num : (1 / 64 : ℝ) * (1 + 1) = (2 : ℝ) ^ (-5 : ℤ)).trans_le
      ((show (d + 1 : ℤ) - ↑(d + 6 + 0) = -5 by omega) ▸ hbase)
  | succ k ih =>
    set m := d + 6 + k
    change (1 / 64 : ℝ) * (1 + (2 : ℝ) ^ ((d + 6 : ℤ) - ↑(m + 1))) ≤ rejProb (m + 1) d f
    rw [rejProb_succ_eq_expect_hyperplanes (by omega : d + 1 ≤ m),
      Fintype.expect_eq_sum_div_card, le_div_iff₀ (card_hyperplanes_pos m)]
    set Bad : Finset (Hyperplane (m + 1)) := univ.filter fun h =>
      relDistRM m d (f ∘ h.emb) ≤ (2 : ℝ) ^ (-(d + 5 : ℤ))
    set u : ℝ := (2 : ℝ) ^ ((d + 5 : ℤ) - ↑(m + 1))
    have hu_le : u ≤ 1 / 4 := (zpow_le_zpow_right₀ (by norm_num) (by omega :
      (d + 5 : ℤ) - ↑(m + 1) ≤ -2)).trans_eq (by norm_num)
    have hu_pos : 0 < u := zpow_pos (by norm_num) _
    have h4u : 4 * u = (2 : ℝ) ^ ((d + 6 : ℤ) - ↑m) :=
      (show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num) ▸ two_zpow_mul_eq (by omega)
    have h2u : 2 * u = (2 : ℝ) ^ ((d + 6 : ℤ) - ↑(m + 1)) := by
      simpa only [u, zpow_one] using
        two_zpow_mul_eq (a := 1) (b := (d + 5 : ℤ) - ↑(m + 1)) (c := (d + 6 : ℤ) - ↑(m + 1))
          (by omega)
    have hgood_card : (1 - u) * Fintype.card (Hyperplane (m + 1)) ≤ (#(univ \ Bad) : ℝ) := by
      have hcard_sdiff : #(univ \ Bad) + #Bad = Fintype.card (Hyperplane (m + 1)) := by finset_card
      have hbad : (#Bad : ℝ) ≤ u * Fintype.card (Hyperplane (m + 1)) :=
        bkssz_bad_hyperplanes_le (by omega : d + 6 ≤ m) hfar
      cast_linarith
    have hgood_rej (h : Hyperplane (m + 1)) (hh : h ∈ univ \ Bad) :
        (1 / 64 : ℝ) * (1 + 4 * u) ≤ rejProb m d (f ∘ h.emb) := by
      have hgood : (2 : ℝ) ^ (-(d + 5 : ℤ)) < relDistRM m d (f ∘ h.emb) := by
        simpa only [Bad, mem_sdiff, mem_filter, mem_univ, true_and, not_le] using hh
      by_cases hfar_h : (2 : ℝ) ^ (-(d + 3 : ℤ)) ≤ relDistRM m d (f ∘ h.emb)
      · exact h4u ▸ ih hfar_h
      · push Not at hfar_h
        have hbonf := bonferroni_rejProb_ge (by omega : d + 1 ≤ m) (f ∘ h.emb)
          (hfar_h.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega)))
        have h132 : (1 / 32 : ℝ) ≤ (2 : ℝ) ^ d * relDistRM m d (f ∘ h.emb) :=
          (by
            rw [two_pow_mul_zpow_eq (c := -5) (by omega)]
            norm_num : (1 / 32 : ℝ) = (2 : ℝ) ^ d * (2 : ℝ) ^ (-(d + 5 : ℤ))).trans_le
            (mul_le_mul_of_nonneg_left hgood.le (by positivity))
        linarith
    rw [← h2u]
    calc (1 / 64 : ℝ) * (1 + 2 * u) * Fintype.card (Hyperplane (m + 1))
        ≤ (1 - u) * Fintype.card (Hyperplane (m + 1)) * ((1 / 64 : ℝ) * (1 + 4 * u)) := by
          rw [mul_right_comm (1 - u)]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (card_hyperplanes_pos m).le
      _ ≤ (#(univ \ Bad) : ℝ) * ((1 / 64 : ℝ) * (1 + 4 * u)) :=
          mul_le_mul_of_nonneg_right hgood_card (by linarith)
      _ ≤ ∑ h ∈ univ \ Bad, rejProb m d (f ∘ h.emb) :=
          (nsmul_eq_mul _ _).symm.trans_le (card_nsmul_le_sum (univ \ Bad) _ _ hgood_rej)
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => rejProb_nonneg _ _ _

private theorem bkssz_rmFlatTest_single_sound {n d : ℕ} (hdn : d + 1 ≤ n)
    (g : (Fin n → Bool) → Bool) :
    min ((2 : ℝ) ^ d * relDistRM n d (ofBoolTable g)) (1 / 64) ≤
      1 - (rmFlatTest n d).acceptProb g := by
  rw [one_sub_acceptProb_rmFlatTest hdn g]
  set f := ofBoolTable g
  by_cases hfar : (2 : ℝ) ^ (-(d + 3 : ℤ)) ≤ relDistRM n d f
  · refine (min_le_right _ _).trans ?_
    by_cases h6 : d + 6 ≤ n
    · linarith [bkssz_far_rejProb_ge h6 hfar,
        show (0 : ℝ) ≤ (2 : ℝ) ^ ((d + 6 : ℤ) - n) from (zpow_pos (by norm_num) _).le]
    · exact ((by norm_num : (1 / 64 : ℝ) ≤ (2 : ℝ) ^ (-5 : ℤ)).trans
        (zpow_le_zpow_right₀ (by norm_num) (by omega))).trans
        (base_rejProb_ge hdn (not_mem_reedMuller_of_pos_le_relDist (zpow_pos (by norm_num) _) hfar))
  · push Not at hfar
    exact (min_le_left _ _).trans (bonferroni_rejProb_ge hdn f
      (hfar.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))))

/-- **BKSSZ universal-constant `1 / 64` soundness and `O(1 / ε + 2 ^ d)` tester** (`k` repeated
trials of `rmFlatTest n d`, bounding both the query-index cardinality and the image of `query r` for
every random choice `r` by `4 / ε + 256 * 2 ^ d`)
[BhattacharyyaKoppartySchoenebeckSudanZuckerman2010]. -/
theorem bkssz_rmFlatTest_complete_and_sound {n d : ℕ} (hdn : d + 1 ≤ n) :
    (∀ g : (Fin n → Bool) → Bool, ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d →
      ∀ k : ℕ, ((rmFlatTest n d).repeatAll k).acceptProb g = 1) ∧
    (∀ g : (Fin n → Bool) → Bool,
      min ((2 : ℝ) ^ d * relDistRM n d (ofBoolTable g)) (1 / 64) ≤
        1 - (rmFlatTest n d).acceptProb g) ∧
    (∀ g : (Fin n → Bool) → Bool, ∀ ε : ℝ, 0 < ε → ε ≤ relDistRM n d (ofBoolTable g) →
      let k := max ⌈2 / ((2 : ℝ) ^ d * ε)⌉₊ 128
      ((rmFlatTest n d).repeatAll k).acceptProb g ≤ 1 / 3) ∧
    (∀ ε : ℝ, 0 < ε →
      let k := max ⌈2 / ((2 : ℝ) ^ d * ε)⌉₊ 128
      (fun {P R Q Γ : Type} [Fintype Q] (_ : PCP.LocalTest P R Q Γ) => (Fintype.card Q : ℝ))
          ((rmFlatTest n d).repeatAll k) ≤ 4 / ε + 256 * (2 : ℝ) ^ d ∧
      ∀ r, (#(univ.image (((rmFlatTest n d).repeatAll k).query r)) : ℝ) ≤
          4 / ε + 256 * (2 : ℝ) ^ d) := by
  have : Nonempty (FlatFrame n (d + 1)) := nonempty_flatFrame hdn
  refine ⟨fun g hg k => ?_, bkssz_rmFlatTest_single_sound hdn, fun g ε hε hdist => ?_,
    fun ε hε => ?_⟩
  · rw [PCP.LocalTest.acceptProb_repeatAll,
      (PCP.LocalTest.acceptProb_eq_one_iff _).2 fun r => (passes_rmFlatTest_iff n d g r).2
        (flatSum_eq_zero_of_mem_reedMuller hg r.1 r.2), one_pow]
  · intro k
    set p : ℝ := 1 - (rmFlatTest n d).acceptProb g
    have hp_le1 : p ≤ 1 := by linarith [(rmFlatTest n d).acceptProb_nonneg g]
    have hp_ge : min ((2 : ℝ) ^ d * ε) (1 / 64) ≤ p :=
      (min_le_min_right (1 / 64) (mul_le_mul_of_nonneg_left hdist (by positivity))).trans
        (bkssz_rmFlatTest_single_sound hdn g)
    have hkp : (2 : ℝ) ≤ (k : ℝ) * p := by
      rcases le_total ((2 : ℝ) ^ d * ε) (1 / 64) with hle | hle
      · calc (2 : ℝ) = (2 / ((2 : ℝ) ^ d * ε)) * ((2 : ℝ) ^ d * ε) := by field_simp
          _ ≤ (k : ℝ) * p := mul_le_mul ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_left _ 128)))
              ((min_eq_left hle).symm ▸ hp_ge) (by positivity) (Nat.cast_nonneg k)
      · have hp1 : (1 / 64 : ℝ) ≤ p := (min_eq_right hle).symm ▸ hp_ge
        have hk1 : 128 ≤ k := le_max_right _ 128
        cast_nlinarith
    rw [PCP.LocalTest.acceptProb_repeatAll, show (rmFlatTest n d).acceptProb g = 1 - p by simp [p]]
    exact (Real.one_sub_pow_le_one_div_one_add_mul
      ((le_min (by positivity) (by norm_num)).trans hp_ge) hp_le1 k).trans
      ((div_le_div_iff₀ (by linarith) (by norm_num)).2 (by linarith))
  · intro k
    have hk_le : (k : ℝ) ≤ 2 / ((2 : ℝ) ^ d * ε) + 128 := by
      rw [Nat.cast_max]
      exact max_le ((Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith))
        (by linarith [show (0 : ℝ) ≤ 2 / ((2 : ℝ) ^ d * ε) by positivity])
    have hQ_le :
        (Fintype.card (Fin k × (Fin (d + 1) → ZMod 2)) : ℝ) ≤ 4 / ε + 256 * (2 : ℝ) ^ d := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card, pow_succ',
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact (mul_le_mul_of_nonneg_right hk_le (by positivity)).trans_eq (by
        field_simp [show (2 : ℝ) ^ d ≠ 0 by positivity]
        ring)
    exact ⟨hQ_le, fun r => (Nat.cast_le.mpr (card_image_le.trans_eq card_univ)).trans hQ_le⟩

end Cslib.PropertyTesting.ReedMuller
