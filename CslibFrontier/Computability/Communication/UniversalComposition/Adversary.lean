/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.KhrapchenkoTiling
public import CslibFrontier.Computability.Communication.KRWUniversal
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.Data.Nat.Clog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Walsh–Fourier–Hoffman, derangement, and Hamming-1 tiling bounds for `KRWUniversalCompose`

This module proves unconditional adversary / rectangle-tiling lower bounds for
`KRWUniversalCompose m n` (`U_m ⋄_{KRW} U_n`):

1. **Walsh–Fourier–Hoffman non-equality tensor bound (`card_mul_card_le_of_forall_exists_eq`)**:
   any rectangle `A × B ⊆ (Fin t → BitString n)²` avoiding coordinatewise non-equal pairs
   satisfies `#A * #B * (2 ^ n - 1) ^ 2 ≤ (2 ^ (t * n)) ^ 2`, giving per-leaf slice and
   cross-fiber intersection bounds on `KRWUniversalCompose m n`.
2. **Derangement diagonal tiling bound (`two_pow_pred_le_relTilingNumber_krwUniversalCompose`,
   `pred_le_ecomplexity_krwUniversalCompose_left`)**: `2 ^ (m - 1) ≤ relTilingNumber` and
   `m - 1 ≤ CC(U_m ⋄_{KRW} U_n)` for all `m, n : ℕ`.
3. **Hamming-1 fiber tiling bound (`mul_two_pow_pred_le_relTilingNumber_krwUniversalCompose`,
   `clog_add_sub_one_le_ecomplexity_krwUniversalCompose`)**: `m * 2 ^ (n - 1) ≤ relTilingNumber`
   and `Nat.clog 2 m + n - 1 ≤ CC(U_m ⋄_{KRW} U_n)` for all `m, n : ℕ`.

## Main results

* `Cslib.Communication.card_mul_card_le_of_forall_exists_eq`,
  `.card_slice_mul_le_of_krwUniversalCompose`,
  `.card_inter_fiber_le_of_krwUniversalCompose`: tensor non-equality and per-leaf fiber bounds.
* `Cslib.Communication.two_pow_pred_le_relTilingNumber_krwUniversalCompose`,
  `.mul_two_pow_pred_le_relTilingNumber_krwUniversalCompose`,
  `.pred_le_ecomplexity_krwUniversalCompose_left`,
  `.clog_add_sub_one_le_ecomplexity_krwUniversalCompose`: unconditional tiling and depth bounds.
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString

/-! ### Shared coordinate-projection fiber bound -/

/-- Fiber cardinality bound for restricting `Fin m → BitString n` to a coordinate subset `I`:
every fiber over `I` has size at most `2 ^ ((m - I.card) * n)`. -/
private theorem card_le_card_image_restrict_mul_two_pow {m n : ℕ} {κ : Type*}
    [DecidableEq (κ → BitString n)]
    (I : Finset (Fin m)) (e : κ ≃ {j : Fin m // j ∈ I}) (S : Finset (Fin m → BitString n)) :
    S.card ≤ (S.image fun W k => W (e k).val).card * 2 ^ ((m - I.card) * n) := by
  classical
  have hle : S.card ≤ ((S.image fun W k => W (e k).val) ×ˢ
      (Finset.univ : Finset ({j : Fin m // j ∉ I} → BitString n))).card :=
    Finset.card_le_card_of_injOn (fun W => (fun k => W (e k).val, fun j => W j.val))
      (fun W hW => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hW, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => funext fun j => by
        by_cases hj : j ∈ I
        · simpa only [Equiv.apply_symm_apply] using congrFun (congrArg Prod.fst h) (e.symm ⟨j, hj⟩)
        · exact congrFun (congrArg Prod.snd h) ⟨j, hj⟩)
  simpa [BitString, Finset.card_product, Fintype.card_subtype_compl, ← pow_mul, mul_comm] using hle

/-! ### Walsh–Fourier–Hoffman non-equality tensor bound on `(K_{2^n})^{⊗ t}` -/

section FourierHoffmanTensor

/-- **Walsh–Fourier–Hoffman non-equality tensor bound:** on `(K_{2^n})^{⊗ t}`,
any rectangle `A × B ⊆ (Fin t → BitString n)²` avoiding all coordinatewise non-equal pairs
(`∀ X ∈ A, ∀ Y ∈ B, ∃ i, X i = Y i`) satisfies `#A * #B * (2 ^ n - 1) ^ 2 ≤ (2 ^ (t * n)) ^ 2`. -/
theorem card_mul_card_le_of_forall_exists_eq {t n : ℕ}
    (A B : Finset (Fin t → BitString n))
    (havoid : ∀ X ∈ A, ∀ Y ∈ B, ∃ i : Fin t, X i = Y i) :
    A.card * B.card * (2 ^ n - 1) ^ 2 ≤ (2 ^ (t * n)) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases Nat.eq_zero_or_pos (A.card * B.card) with hAB0 | hABpos
  · simp [hAB0]
  have ht : 1 ≤ t := by
    obtain ⟨X, hX⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_right hABpos)
    obtain ⟨Y, hY⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left hABpos)
    obtain ⟨i, _⟩ := havoid X hX Y hY
    exact Fin.pos i
  have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.le_self_pow hn.ne' 2
  have hd_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
  let w (S : Finset (Fin n)) : ℝ := (if S = ∅ then (2 : ℝ) ^ n else 0) - 1
  let hat (C : Finset (Fin t → BitString n)) (T : Fin t → Finset (Fin n)) : ℝ :=
    ∑ X ∈ C, ∏ i : Fin t, chi ℝ (T i) (X i)
  have hbilin (f : Finset (Fin n) → ℝ) (C D : Finset (Fin t → BitString n)) :
      ∑ T : Fin t → Finset (Fin n), (∏ i : Fin t, f (T i)) * hat C T * hat D T =
        ∑ Y ∈ D, ∑ X ∈ C, ∏ i : Fin t,
          ∑ S : Finset (Fin n), f S * chi ℝ S (X i) * chi ℝ S (Y i) := by
    simp_rw [hat, Finset.mul_sum, Finset.sum_mul, ← Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun X _ =>
      (Fintype.prod_sum (fun i S => f S * chi ℝ S (X i) * chi ℝ S (Y i))).symm
  have hsq (C : Finset (Fin t → BitString n)) :
      ∑ T : Fin t → Finset (Fin n), (hat C T) ^ 2 = (2 : ℝ) ^ (t * n) * C.card := by
    have h1 := hbilin (fun _ => 1) C C
    simp only [Finset.prod_const_one, one_mul, ← sq] at h1
    rw [h1]
    trans ∑ _Y ∈ C, (2 : ℝ) ^ (t * n)
    · refine Finset.sum_congr rfl fun Y hY => ?_
      trans ∑ X ∈ C, if X = Y then (2 : ℝ) ^ (t * n) else 0
      · refine Finset.sum_congr rfl fun X _ => ?_
        simp only [sum_chi_mul_chi, Fintype.card_fin]
        by_cases hXY : X = Y
        · subst hXY
          simp [← pow_mul, mul_comm]
        · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hXY
          rw [ite_eq_right hXY]
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
      · rw [Finset.sum_ite_eq', ite_eq_left hY]
    · simp [Finset.sum_const, mul_comm]
  have hzero : ∑ T : Fin t → Finset (Fin n), (∏ i : Fin t, w (T i)) * hat A T * hat B T = 0 := by
    rw [hbilin w A B]
    refine Finset.sum_eq_zero fun Y hY => Finset.sum_eq_zero fun X hX => ?_
    obtain ⟨i₀, hi₀⟩ := havoid X hX Y hY
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp only [w, sub_mul, one_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, chi_empty, mul_one,
      sum_chi_mul_chi, Fintype.card_fin, hi₀, sub_self]
  let T₀ : Fin t → Finset (Fin n) := fun _ => ∅
  have hcancel : (A.card : ℝ) * B.card * ((2 : ℝ) ^ n - 1) ≤
      ∑ T : Fin t → Finset (Fin n), |hat A T| * |hat B T| := by
    have hT₀ : (∏ i : Fin t, w (T₀ i)) * hat A T₀ * hat B T₀ =
        ((2 : ℝ) ^ n - 1) ^ t * A.card * B.card := by simp [T₀, w, hat]
    refine le_of_mul_le_mul_left ?_ (pow_pos hd_pos (t - 1))
    calc ((2 : ℝ) ^ n - 1) ^ (t - 1) * ((A.card : ℝ) * B.card * ((2 : ℝ) ^ n - 1))
        = ((2 : ℝ) ^ n - 1) ^ (t - 1) * ((2 : ℝ) ^ n - 1) * A.card * B.card := by ring
      _ = -(∑ T ∈ Finset.univ.erase T₀, (∏ i : Fin t, w (T i)) * hat A T * hat B T) := by
          rw [← pow_succ, Nat.sub_add_cancel ht]
          linarith [Finset.add_sum_erase Finset.univ
            (fun T => (∏ i : Fin t, w (T i)) * hat A T * hat B T) (Finset.mem_univ T₀)]
      _ ≤ ∑ T ∈ Finset.univ.erase T₀, |(∏ i : Fin t, w (T i)) * hat A T * hat B T| :=
          (neg_le_abs _).trans (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ T ∈ Finset.univ.erase T₀, ((2 : ℝ) ^ n - 1) ^ (t - 1) * (|hat A T| * |hat B T|) := by
          refine Finset.sum_le_sum fun T hT => ?_
          rw [abs_mul, abs_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (Finset.ne_of_mem_erase hT)
          rw [Finset.abs_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            show |w (T i₀)| = 1 by simp [w, show T i₀ ≠ ∅ from hi₀], one_mul]
          refine (Finset.prod_le_prod₀ (g := fun _ => (2 : ℝ) ^ n - 1) (fun _ _ => abs_nonneg _)
            fun i _ => ?_).trans_eq (by simp [Finset.prod_const])
          by_cases hi : T i = ∅
          · simp only [w, hi, ↓reduceIte, abs_of_pos hd_pos, le_rfl]
          · simp only [w, hi, ↓reduceIte, zero_sub, abs_neg, abs_one]
            linarith
      _ ≤ ((2 : ℝ) ^ n - 1) ^ (t - 1) * ∑ T, |hat A T| * |hat B T| := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset T₀ _) fun _ _ _ => by
              positivity)
            (pow_nonneg hd_pos.le _)
  suffices ((A.card * B.card * (2 ^ n - 1) ^ 2 : ℕ) : ℝ) ≤ (((2 ^ (t * n)) ^ 2 : ℕ) : ℝ) by
    exact_mod_cast this
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_ofNat,
    Nat.cast_one]
  refine le_of_mul_le_mul_right ?_ (by exact_mod_cast hABpos : (0 : ℝ) < (A.card : ℝ) * B.card)
  calc (A.card : ℝ) * B.card * ((2 : ℝ) ^ n - 1) ^ 2 * ((A.card : ℝ) * B.card)
      = ((A.card : ℝ) * B.card * ((2 : ℝ) ^ n - 1)) ^ 2 := by ring
    _ ≤ (∑ T : Fin t → Finset (Fin n), |hat A T| * |hat B T|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcancel 2
    _ ≤ (∑ T : Fin t → Finset (Fin n), (hat A T) ^ 2) *
          (∑ T : Fin t → Finset (Fin n), (hat B T) ^ 2) := by
        simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
          (f := fun T => |hat A T|) (g := fun T => |hat B T|)
    _ = ((2 : ℝ) ^ (t * n)) ^ 2 * ((A.card : ℝ) * B.card) := by
        rw [hsq A, hsq B]
        ring

/-- **Per-leaf slice product bound for `KRWUniversalCompose m n`:** on any valid leaf `A × B`
labelled `(i*, j*)`, for any distinct outer strings `u ≠ v` and bit `c`, the slices
`A_{u, c} = {X | (u, X) ∈ A ∧ X i* j* = c}` and `B_{v, c} = {Y | (v, Y) ∈ B ∧ Y i* j* = c}`
satisfy `#A_{u,c} * #B_{v,c} * (2 ^ n - 1) ^ 2 ≤ (2 ^ (m * n)) ^ 2`. -/
theorem card_slice_mul_le_of_krwUniversalCompose {m n : ℕ}
    {A B : Set (BitString m × (Fin m → BitString n))} {out : Fin m × Fin n}
    (hrect : ∀ a ∈ A, ∀ b ∈ B, KRWUniversalCompose m n a b out)
    {u v : BitString m} (huv : u ≠ v) (c : Bool)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    (Finset.univ.filter fun X : Fin m → BitString n => (u, X) ∈ A ∧ X out.1 out.2 = c).card *
      (Finset.univ.filter fun Y : Fin m → BitString n => (v, Y) ∈ B ∧ Y out.1 out.2 = c).card *
      (2 ^ n - 1) ^ 2 ≤ (2 ^ (m * n)) ^ 2 := by
  classical
  let diffS : Finset (Fin m) := Finset.univ.filter fun i => u i ≠ v i
  let e : Fin diffS.card ≃ {i : Fin m // i ∈ diffS} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe diffS)).symm
  let proj (X : Fin m → BitString n) : Fin diffS.card → BitString n := fun k => X (e k).val
  let Au := Finset.univ.filter fun X : Fin m → BitString n => (u, X) ∈ A ∧ X out.1 out.2 = c
  let Bv := Finset.univ.filter fun Y : Fin m → BitString n => (v, Y) ∈ B ∧ Y out.1 out.2 = c
  have havoid : ∀ x ∈ Au.image proj, ∀ y ∈ Bv.image proj, ∃ k : Fin diffS.card, x k = y k := by
    rintro _ hx _ hy
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hy
    simp only [Au, Bv, Finset.mem_filter, Finset.mem_univ, true_and] at hX hY
    by_contra! hnone
    exact (krwUniversalCompose_iff.mp (hrect (u, X) hX.1 (v, Y) hY.1))
      ⟨huv, fun i hi => by
        simpa only [proj, Equiv.apply_symm_apply] using
          hnone (e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)⟩
      (hX.2.trans hY.2.symm)
  calc Au.card * Bv.card * (2 ^ n - 1) ^ 2
      ≤ ((Au.image proj).card * 2 ^ ((m - diffS.card) * n)) *
          ((Bv.image proj).card * 2 ^ ((m - diffS.card) * n)) * (2 ^ n - 1) ^ 2 := by
        gcongr
        · exact card_le_card_image_restrict_mul_two_pow diffS e Au
        · exact card_le_card_image_restrict_mul_two_pow diffS e Bv
    _ = ((Au.image proj).card * (Bv.image proj).card * (2 ^ n - 1) ^ 2) *
          (2 ^ ((m - diffS.card) * n)) ^ 2 := by ring
    _ ≤ (2 ^ (diffS.card * n)) ^ 2 * (2 ^ ((m - diffS.card) * n)) ^ 2 := by
        gcongr
        exact card_mul_card_le_of_forall_exists_eq _ _ havoid
    _ = (2 ^ (m * n)) ^ 2 := by
        rw [← mul_pow, ← pow_add, ← Nat.add_mul,
          Nat.add_sub_cancel' ((Finset.card_le_univ diffS).trans_eq (Fintype.card_fin m))]

/-- **Per-leaf cross-fiber intersection bound:** on any valid leaf `A × B` of
`KRWUniversalCompose m n`, for any distinct outer strings `u ≠ v`,
`#(A_u ∩ B_v) * (2 ^ n - 1) ≤ 2 * 2 ^ (m * n)`. -/
theorem card_inter_fiber_le_of_krwUniversalCompose {m n : ℕ}
    {A B : Set (BitString m × (Fin m → BitString n))} {out : Fin m × Fin n}
    (hrect : ∀ a ∈ A, ∀ b ∈ B, KRWUniversalCompose m n a b out)
    {u v : BitString m} (huv : u ≠ v)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    (Finset.univ.filter fun W : Fin m → BitString n => (u, W) ∈ A ∧ (v, W) ∈ B).card *
      (2 ^ n - 1) ≤ 2 * 2 ^ (m * n) := by
  classical
  let S := Finset.univ.filter fun W : Fin m → BitString n => (u, W) ∈ A ∧ (v, W) ∈ B
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (p := fun W => W out.1 out.2 = false)
  simp only [Bool.not_eq_false] at hsplit
  have hhalf (c : Bool) :
      (S.filter fun W => W out.1 out.2 = c).card * (2 ^ n - 1) ≤ 2 ^ (m * n) := by
    refine (Nat.pow_le_pow_iff_left two_ne_zero).mp ?_
    calc ((S.filter fun W => W out.1 out.2 = c).card * (2 ^ n - 1)) ^ 2
        = (S.filter fun W => W out.1 out.2 = c).card *
            (S.filter fun W => W out.1 out.2 = c).card * (2 ^ n - 1) ^ 2 := by ring
      _ ≤ (Finset.univ.filter fun X : Fin m → BitString n => (u, X) ∈ A ∧ X out.1 out.2 = c).card *
            (Finset.univ.filter fun Y : Fin m → BitString n =>
              (v, Y) ∈ B ∧ Y out.1 out.2 = c).card * (2 ^ n - 1) ^ 2 := by
          gcongr <;> intro W hW <;> simp_all [S]
      _ ≤ (2 ^ (m * n)) ^ 2 := card_slice_mul_le_of_krwUniversalCompose hrect huv c
  change S.card * (2 ^ n - 1) ≤ 2 * 2 ^ (m * n)
  rw [← hsplit, Nat.add_mul]
  linarith [hhalf false, hhalf true]

end FourierHoffmanTensor

/-! ### Derangement diagonal bound and Hamming-1 fiber tiling bound -/

section DerangementAndHammingFiber

/-- **Inductive derangement bound:** any set `S ⊆ BitString m × (Fin m → BitString n)` avoiding all
consistency-valid distinct-outer pairs (`∀ a ∈ S, ∀ b ∈ S, a.1 ≠ b.1 → ∃ i, a.1 i ≠ b.1 i ∧
a.2 i = b.2 i`) has cardinality at most `2 ^ (m * n)` (for `1 ≤ n`). -/
private theorem card_le_two_pow_mul_of_forall_ne_exists_eq {n : ℕ} (hn : 1 ≤ n) :
    ∀ (m : ℕ) (S : Finset (BitString m × (Fin m → BitString n))),
      (∀ a ∈ S, ∀ b ∈ S, a.1 ≠ b.1 → ∃ i : Fin m, a.1 i ≠ b.1 i ∧ a.2 i = b.2 i) →
      S.card ≤ 2 ^ (m * n)
  | 0, S, _ => (Finset.card_le_univ S).trans_eq (by simp)
  | m + 1, S, hS => by
    classical
    let e : BitString n := fun _ => true
    have he_ne (x : BitString n) : x ≠ x + e := fun h => by
      have h0 := congrFun h ⟨0, hn⟩
      simp [e] at h0
    let key (a : BitString (m + 1) × (Fin (m + 1) → BitString n)) : BitString n :=
      if a.1 0 then a.2 0 + e else a.2 0
    let splitHead (a : BitString (m + 1) × (Fin (m + 1) → BitString n)) :=
      (Fin.tail a.1, Fin.tail a.2)
    have hfiber (x : BitString n) : (S.filter fun a => key a = x).card ≤ 2 ^ (m * n) := by
      have h0 {a b} (ha : key a = x) (hb : key b = x) (h1 : a.1 0 ≠ b.1 0) : a.2 0 ≠ b.2 0 := by
        intro h2
        have hkey := ha.trans hb.symm
        simp only [key, h2] at hkey
        cases ha1 : a.1 0 <;> cases hb1 : b.1 0 <;> simp_all [(he_ne _).symm]
      have hinj : Set.InjOn splitHead (S.filter fun a => key a = x) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
        obtain ⟨ht1, ht2⟩ := Prod.mk.inj hab
        have hhead1 : a.1 0 = b.1 0 := by
          by_contra hne0
          obtain ⟨i, hi1, hi2⟩ := hS a ha.1 b hb.1 (fun h => hne0 (congrFun h 0))
          refine Fin.cases ?_ (fun i' htail _ => htail (congrFun ht1 i')) i hi1 hi2
          exact fun _ h => h0 ha.2 hb.2 hne0 h
        have hhead2 : a.2 0 = b.2 0 := by
          have hkey := ha.2.trans hb.2.symm
          simp only [key, hhead1] at hkey
          split_ifs at hkey
          · exact add_right_cancel hkey
          · exact hkey
        exact Prod.ext
          (Fin.cons_self_tail a.1 ▸ Fin.cons_self_tail b.1 ▸ by rw [hhead1, ht1])
          (Fin.cons_self_tail a.2 ▸ Fin.cons_self_tail b.2 ▸ by rw [hhead2, ht2])
      rw [← Finset.card_image_of_injOn hinj]
      refine card_le_two_pow_mul_of_forall_ne_exists_eq hn m _ fun p hp q hq hpq => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
      simp only [Finset.mem_filter] at ha hb
      obtain ⟨i, hi1, hi2⟩ := hS a ha.1 b hb.1 (fun h => hpq (congrArg Fin.tail h))
      refine Fin.cases ?_ (fun i' h1 h2 => ⟨i', h1, h2⟩) i hi1 hi2
      exact fun h1 h2 => (h0 ha.2 hb.2 h1 h2).elim
    calc S.card
        = ∑ x : BitString n, (S.filter fun a => key a = x).card :=
          Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
      _ ≤ ∑ _x : BitString n, 2 ^ (m * n) := Finset.sum_le_sum fun x _ => hfiber x
      _ = 2 ^ ((m + 1) * n) := by
          simp [Finset.sum_const, BitString, ← pow_add, Nat.succ_mul, add_comm]

private theorem false_of_rectanglePartition_empty {X Y Z : Type*} [Nonempty X] [Nonempty Y]
    [IsEmpty Z] (P : RectanglePartition X Y Z) : False :=
  IsEmpty.false (P.output (P.part (Classical.arbitrary X) (Classical.arbitrary Y)))

/-- **Derangement rectangle-tiling lower bound:** every rectangle partition solving
`KRWUniversalCompose m n` has at least `2 ^ (m - 1)` pieces (and at least `2 ^ m / 2`,
i.e. `m - 1` bits, upgraded to `m` via `UniversalRel` or `n ≥ 2`). -/
theorem two_pow_pred_le_relTilingNumber_krwUniversalCompose {m n : ℕ} :
    ((2 ^ (m - 1) : ℕ) : ℕ∞) ≤
      relTilingNumber (KRWUniversalCompose m n) Set.univ Set.univ := by
  classical
  refine le_relTilingNumber_iff.mpr fun P hP => Nat.cast_le.mpr ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (false_of_rectanglePartition_empty P).elim
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (false_of_rectanglePartition_empty P).elim
  have hP' := RectanglePartition.solves_iff.mp hP
  have hpiece (r : Fin P.size) :
      (Finset.univ.filter fun a : BitString m × (Fin m → BitString n) =>
        a ∈ P.alice r ∧ a ∈ P.bob r).card ≤ 2 * 2 ^ (m * n) := by
    have hhalf (c : Bool) :
        (Finset.univ.filter fun a : BitString m × (Fin m → BitString n) =>
          (a ∈ P.alice r ∧ a ∈ P.bob r) ∧ a.2 (P.output r).1 (P.output r).2 = c).card ≤
          2 ^ (m * n) := by
      refine card_le_two_pow_mul_of_forall_ne_exists_eq hn m _ fun a ha b hb hab => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      by_contra! hnone
      exact (krwUniversalCompose_iff.mp (hP' r a trivial b trivial ha.1.1 hb.1.2))
        ⟨hab, hnone⟩ (ha.2.trans hb.2.symm)
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun a : BitString m × (Fin m → BitString n) =>
        a ∈ P.alice r ∧ a ∈ P.bob r)
      (p := fun a => a.2 (P.output r).1 (P.output r).2 = false)
    simp only [Finset.filter_filter, Bool.not_eq_false] at hsplit
    linarith [hhalf false, hhalf true]
  refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * 2 ^ (m * n))
  calc 2 ^ (m - 1) * (2 * 2 ^ (m * n))
      = 2 ^ ((m - 1) + 1) * 2 ^ (m * n) := by
        rw [pow_succ]
        ring
    _ = (Finset.univ : Finset (BitString m × (Fin m → BitString n))).card := by
        rw [Nat.sub_add_cancel hm]
        simp [BitString, ← pow_mul, mul_comm]
    _ = ∑ r : Fin P.size, (Finset.univ.filter fun a => P.part a a = r).card :=
        Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
    _ ≤ ∑ r : Fin P.size, (Finset.univ.filter fun a => a ∈ P.alice r ∧ a ∈ P.bob r).card :=
        Finset.sum_le_sum fun r _ => Finset.card_le_card fun a ha => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact ha ▸ P.part_mem a a
    _ ≤ ∑ _r : Fin P.size, 2 * 2 ^ (m * n) := Finset.sum_le_sum fun r _ => hpiece r
    _ = P.size * (2 * 2 ^ (m * n)) := by simp [Finset.sum_const]

/-- **Hamming-1 fiber leaf bound:** on any valid leaf `A × B` of `KRWUniversalCompose m n`
(`1 ≤ m, 1 ≤ n`) and bit `c`, summing `#(A_{u, c} ∩ B_{u ⊕ e_i, c})` over all `u : BitString m`
and all `i : Fin m` is at most `2 ^ m * 2 ^ ((m - 1) * n)`. -/
private theorem sum_hammingOne_inter_leaf_krwUniversalCompose_le {m n : ℕ} (hn : 1 ≤ n)
    {A B : Set (BitString m × (Fin m → BitString n))} {out : Fin m × Fin n}
    (hrect : ∀ a ∈ A, ∀ b ∈ B, KRWUniversalCompose m n a b out) (c : Bool)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    ∑ u : BitString m, ∑ i : Fin m,
      (Finset.univ.filter fun W : Fin m → BitString n =>
        (u, W) ∈ A ∧ (Function.update u i (!u i), W) ∈ B ∧ W out.1 out.2 = c).card ≤
      2 ^ m * 2 ^ ((m - 1) * n) := by
  classical
  have hu_le (u : BitString m) :
      ∑ i : Fin m,
        (Finset.univ.filter fun W : Fin m → BitString n =>
          (u, W) ∈ A ∧ (Function.update u i (!u i), W) ∈ B ∧ W out.1 out.2 = c).card ≤
        2 ^ ((m - 1) * n) := by
    let Au : Finset (Fin m → BitString n) :=
      Finset.univ.filter fun W => (u, W) ∈ A ∧ W out.1 out.2 = c
    let active : Finset (Fin m) := Finset.univ.filter fun i =>
      ∃ W : Fin m → BitString n,
        (u, W) ∈ A ∧ (Function.update u i (!u i), W) ∈ B ∧ W out.1 out.2 = c
    have hsum_active :
        ∑ i : Fin m,
            (Finset.univ.filter fun W : Fin m → BitString n =>
              (u, W) ∈ A ∧ (Function.update u i (!u i), W) ∈ B ∧ W out.1 out.2 = c).card ≤
          active.card * Au.card := by
      rw [← Finset.sum_subset (Finset.subset_univ active) fun i _ hi => Finset.card_eq_zero.mpr <|
        Finset.eq_empty_of_forall_notMem fun W hW =>
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, W, (Finset.mem_filter.mp hW).2⟩)]
      refine (Finset.sum_le_sum (g := fun _ => Au.card) fun i _ =>
        Finset.card_le_card fun W hW => ?_).trans_eq (by simp [Finset.sum_const])
      simp only [Au, Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
      exact ⟨hW.1, hW.2.2⟩
    rcases hact : active.card with _ | k
    · rw [hact, Nat.zero_mul] at hsum_active
      exact hsum_active.trans (Nat.zero_le _)
    · have himg_le :
          (Au.image fun W (j : {j : Fin m // j ∈ active}) => W j.val).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        rintro _ h1 _ h2
        obtain ⟨W₁, hW₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨W₂, hW₂, rfl⟩ := Finset.mem_image.mp h2
        funext ⟨i, hi⟩
        obtain ⟨W₀, _, hB₀, hbit₀⟩ := (Finset.mem_filter.mp hi).2
        have heq (W : Fin m → BitString n) (hW : W ∈ Au) : W i = W₀ i := by
          simp only [Au, Finset.mem_filter, Finset.mem_univ, true_and] at hW
          by_contra hne
          exact (krwUniversalCompose_iff.mp
            (hrect (u, W) hW.1 (Function.update u i (!u i), W₀) hB₀))
            ⟨fun h => by
              have hi0 := congrFun h i
              simp at hi0,
             fun j hj => by
              by_cases hji : j = i
              · exact hji ▸ hne
              · simp [hji] at hj⟩
            (hW.2.trans hbit₀.symm)
        exact (heq W₁ hW₁).trans (heq W₂ hW₂).symm
      have hAu_le : Au.card ≤ 2 ^ ((m - (k + 1)) * n) :=
        hact ▸ (card_le_card_image_restrict_mul_two_pow active (.refl _) Au).trans
          (by simpa only [Equiv.refl_apply, one_mul] using Nat.mul_le_mul_right _ himg_le)
      have hact_le : k + 1 ≤ m :=
        hact ▸ (Finset.card_le_univ active).trans_eq (Fintype.card_fin m)
      calc ∑ i : Fin m, _
          ≤ (k + 1) * Au.card := hact ▸ hsum_active
        _ ≤ 2 ^ (k * n) * 2 ^ ((m - (k + 1)) * n) :=
            Nat.mul_le_mul
              ((Nat.succ_le_of_lt Nat.lt_two_pow_self).trans
                (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right k hn)))
              hAu_le
        _ = 2 ^ ((m - 1) * n) := by
            rw [← pow_add, ← Nat.add_mul, show k + (m - (k + 1)) = m - 1 by omega]
  calc ∑ u : BitString m, ∑ i : Fin m, _
      ≤ ∑ _u : BitString m, 2 ^ ((m - 1) * n) := Finset.sum_le_sum fun u _ => hu_le u
    _ = 2 ^ m * 2 ^ ((m - 1) * n) := by simp [Finset.sum_const]

/-- **Hamming-1 rectangle-tiling lower bound:** for every `m, n : ℕ`, every rectangle
partition solving `KRWUniversalCompose m n` has at least `m * 2 ^ (n - 1)` pieces. -/
theorem mul_two_pow_pred_le_relTilingNumber_krwUniversalCompose {m n : ℕ} :
    ((m * 2 ^ (n - 1) : ℕ) : ℕ∞) ≤
      relTilingNumber (KRWUniversalCompose m n) Set.univ Set.univ := by
  classical
  refine le_relTilingNumber_iff.mpr fun P hP => Nat.cast_le.mpr ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (false_of_rectanglePartition_empty P).elim
  have hP' := RectanglePartition.solves_iff.mp hP
  have hpiece (r : Fin P.size) :
      ∑ u : BitString m, ∑ i : Fin m,
        (Finset.univ.filter fun W : Fin m → BitString n =>
          (u, W) ∈ P.alice r ∧ (Function.update u i (!u i), W) ∈ P.bob r).card ≤
        2 * (2 ^ m * 2 ^ ((m - 1) * n)) := by
    have hsplit (u : BitString m) (i : Fin m) :=
      (Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter fun W : Fin m → BitString n =>
          (u, W) ∈ P.alice r ∧ (Function.update u i (!u i), W) ∈ P.bob r)
        (p := fun W => W (P.output r).1 (P.output r).2 = false)).symm
    simp only [Finset.filter_filter, and_assoc, Bool.not_eq_false] at hsplit
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hr (c : Bool) := sum_hammingOne_inter_leaf_krwUniversalCompose_le hn
      (fun a ha b hb => hP' r a trivial b trivial ha hb) c
    linarith [hr false, hr true]
  refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * (2 ^ m * 2 ^ ((m - 1) * n)))
  calc m * 2 ^ (n - 1) * (2 * (2 ^ m * 2 ^ ((m - 1) * n)))
      = m * 2 ^ m * (2 ^ ((m - 1) * n) * 2 ^ ((n - 1) + 1)) := by
        rw [pow_succ]
        ring
    _ = ∑ _u : BitString m, ∑ _i : Fin m, (2 ^ (m * n) : ℕ) := by
        rw [Nat.sub_add_cancel hn, ← pow_add, ← Nat.succ_mul, Nat.succ_eq_add_one,
          Nat.sub_add_cancel hm]
        simp [Finset.sum_const, BitString, mul_left_comm, mul_assoc]
    _ ≤ ∑ r : Fin P.size, ∑ u : BitString m, ∑ i : Fin m,
          (Finset.univ.filter fun W : Fin m → BitString n =>
            (u, W) ∈ P.alice r ∧ (Function.update u i (!u i), W) ∈ P.bob r).card := by
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin P.size)))]
        refine Finset.sum_le_sum fun u _ => ?_
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin P.size)))]
        refine Finset.sum_le_sum fun i _ => ?_
        calc 2 ^ (m * n)
            = (Finset.univ : Finset (Fin m → BitString n)).card := by
              simp [BitString, ← pow_mul, mul_comm]
          _ = ∑ r : Fin P.size,
                (Finset.univ.filter fun W =>
                  P.part (u, W) (Function.update u i (!u i), W) = r).card :=
              Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
          _ ≤ _ := Finset.sum_le_sum fun r _ => Finset.card_le_card fun W hW => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
              exact hW ▸ P.part_mem (u, W) (Function.update u i (!u i), W)
    _ ≤ ∑ _r : Fin P.size, 2 * (2 ^ m * 2 ^ ((m - 1) * n)) := Finset.sum_le_sum fun r _ => hpiece r
    _ = P.size * (2 * (2 ^ m * 2 ^ ((m - 1) * n))) := by simp [Finset.sum_const]

/-- **Unconditional derangement outer-width bound:** `m - 1 ≤ CC(U_m ⋄_{KRW} U_n)` for all
`m, n : ℕ`. -/
theorem pred_le_ecomplexity_krwUniversalCompose_left {m n : ℕ} :
    ((m - 1 : ℕ) : ℕ∞) ≤ Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ := by
  simpa only [Nat.clog_pow 2 (m - 1) one_lt_two] using
    clog_le_ecomplexity_of_relTilingNumber
      (two_pow_pred_le_relTilingNumber_krwUniversalCompose (m := m) (n := n))

/-- **Unconditional Hamming-1 communication depth lower bound (zero asymptotic threshold):**
for all `m, n : ℕ`, `Nat.clog 2 m + n - 1 ≤ CC(U_m ⋄_{KRW} U_n)`. -/
theorem clog_add_sub_one_le_ecomplexity_krwUniversalCompose {m n : ℕ} :
    ((Nat.clog 2 m + n - 1 : ℕ) : ℕ∞) ≤
      Protocol.ecomplexity (KRWUniversalCompose m n) Set.univ Set.univ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Protocol.le_ecomplexity_iff.mpr fun p _ =>
      Fin.elim0 (p.run (fun _ => false, fun _ _ => false) (fun _ => false, fun _ _ => false)).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Protocol.le_ecomplexity_iff.mpr fun p _ =>
      Fin.elim0 (p.run (fun _ => false, fun _ _ => false) (fun _ => false, fun _ _ => false)).2
  refine le_trans (Nat.cast_le.mpr ?_)
    (clog_le_ecomplexity_of_relTilingNumber
      (mul_two_pow_pred_le_relTilingNumber_krwUniversalCompose (m := m) (n := n)))
  rw [Nat.clog_mul_base_pow one_lt_two hm.ne' (n - 1)]
  omega

end DerangementAndHammingFiber

end Cslib.Communication
