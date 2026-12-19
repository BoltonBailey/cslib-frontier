/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ.Defs
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
import CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ.Internal.AffineAndFlat
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Data.ZMod.TwoSum
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BKSSZ Hyperplane Sewing Bound via ANF Stitching and Parseval's Identity

Proves `Cslib.PropertyTesting.ReedMuller.bkssz_hyperplane_sewing_bound`
[BhattacharyyaKoppartySchoenebeckSudanZuckerman2010]: any function at relative distance
`≥ 2 ^ (-(d + 3))` from `RM(n, d)` (`d + 6 ≤ n`) can be `2 ^ (-(d + 5))`-close to `RM(n, d)` on
fewer than `2 ^ (d + 5)` parallel affine hyperplanes `{x | ∑ i, a i * x i = b}`.

## Main results

* `Cslib.PropertyTesting.ReedMuller.bkssz_hyperplane_sewing_bound`: BKSSZ hyperplane-sewing bound.
-/

public section

namespace Cslib.PropertyTesting.ReedMuller

open Finset Function Cslib.BitString Internal
open scoped BigOperators

/-! ### Codimension-`r` affine uniqueness for binary Reed–Muller codewords -/

private theorem isFlatFrame_injective {n k : ℕ} {a : Fin k → Fin n → ZMod 2} (ha : IsFlatFrame a) :
    Injective a := fun i j hEq => by
  by_contra hij
  have hc : linComb a (Pi.single i 1 + Pi.single j 1) = 0 := by
    rw [map_add, linComb_single, linComb_single, hEq]
    exact funext fun _ => CharTwo.add_self_eq_zero _
  have h0 := congrFun (ha _ hc) i
  simp [Ne.symm hij] at h0

private theorem card_filter_toZModSpace {n : ℕ} (P : (Fin n → ZMod 2) → Prop) [DecidablePred P] :
    #{x : Fin n → Bool | P (toZModSpace (Fin n) x)} = #{x : Fin n → ZMod 2 | P x} :=
  card_equiv (toZModSpace (Fin n)).toEquiv fun _ => by
    simp only [mem_filter, mem_univ, true_and, LinearEquiv.coe_toEquiv]

private theorem isFlatFrame_pair_of_ne {n : ℕ} {a₁ a₂ : Fin n → ZMod 2}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hne : a₁ ≠ a₂) : IsFlatFrame ![a₁, a₂] := fun c hc => by
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
  rcases ZMod.eq_zero_or_one (c 0) with h0 | h0 <;>
    rcases ZMod.eq_zero_or_one (c 1) with h1 | h1
  · exact funext fun j => by fin_cases j <;> assumption
  · exact absurd (by simpa [h0, h1] using hc) ha₂
  · exact absurd (by simpa [h0, h1] using hc) ha₁
  · exact absurd (vec_eq_of_add_eq_zero (by simpa [h0, h1] using hc)) hne

private theorem eq_on_codim_of_card_lt {n r d : ℕ} (hrn : r ≤ n)
    {a : Fin r → Fin n → ZMod 2} (ha : IsFlatFrame a) (b : Fin r → ZMod 2)
    {P Q : (Fin n → ZMod 2) → ZMod 2}
    (hP : P ∈ Code.reedMuller (ZMod 2) n d) (hQ : Q ∈ Code.reedMuller (ZMod 2) n d)
    (hcard : #{x : Fin n → ZMod 2 | (∀ j : Fin r, (∑ i, a j i * x i) = b j) ∧ P x ≠ Q x} <
      2 ^ (n - r - d)) :
    ∀ x : Fin n → ZMod 2, (∀ j : Fin r, (∑ i, a j i * x i) = b j) → P x = Q x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = r + m := ⟨n - r, by omega⟩
  obtain ⟨E, hE⟩ := exists_linearEquiv_dot_eq hrn ha
  let appZero : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (r + m) → ZMod 2) :=
    { toFun := Fin.append 0
      map_add' := fun _ _ => funext fun k => Fin.addCases (fun _ => by simp) (fun _ => by simp) k
      map_smul' := fun _ _ => funext fun k => Fin.addCases (fun _ => by simp) (fun _ => by simp) k }
  let emb : (Fin m → ZMod 2) → (Fin (r + m) → ZMod 2) := fun y => E.symm (Fin.append b y)
  have hDmem : (fun y => (P + Q) (emb y)) ∈ Code.reedMuller (ZMod 2) m d := by
    convert comp_affine_mem_reedMuller (Submodule.add_mem _ hP hQ) (E.symm (Fin.append b 0))
      (E.symm.toLinearMap.comp appZero) using 1
    ext y
    change (P + Q) (E.symm (Fin.append b y)) =
      (P + Q) (E.symm (Fin.append b 0) + E.symm (Fin.append 0 y))
    rw [← map_add]
    exact congrArg (fun v => (P + Q) (E.symm v)) <| funext fun k =>
      Fin.addCases (fun _ => by simp) (fun _ => by simp) k
  have hDnorm : hammingNorm (fun y => (P + Q) (emb y)) < 2 ^ (m - d) := by
    rw [Nat.add_sub_cancel_left] at hcard
    exact (card_le_card_of_injOn emb (fun y hy => by
      simp only [mem_coe, mem_filter, mem_univ, true_and, Pi.add_apply] at hy ⊢
      refine ⟨fun j => ?_, fun hEq => hy (by rw [hEq, CharTwo.add_self_eq_zero])⟩
      rw [← hE j (emb y)]
      simp only [emb, LinearEquiv.apply_symm_apply]
      exact Fin.append_left b y j)
      fun _ _ _ _ hEq => funext fun k => by
        simpa only [Fin.append_right] using
          congrFun (E.symm.injective hEq) (Fin.natAdd r k)).trans_lt hcard
  have hD0 : (fun y => (P + Q) (emb y)) = 0 :=
    by_contra fun hne => absurd (pow_sub_le_hammingNorm_reedMuller hDmem hne) (not_le.2 hDnorm)
  intro x hx
  have hxemb : emb (fun k => E x (Fin.natAdd r k)) = x := by
    rw [show emb (fun k => E x (Fin.natAdd r k)) = E.symm (E x) from
      congrArg E.symm <| funext fun k => Fin.addCases
        (fun j => (Fin.append_left b _ j).trans ((hx j).symm.trans (hE j x).symm))
        (fun _ => by simp) k,
      LinearEquiv.symm_apply_apply]
  exact CharTwo.add_eq_zero.mp (hxemb ▸ congrFun hD0 (fun k => E x (Fin.natAdd r k)))

/-! ### Coordinate-hyperplane ANF sewing -/

private theorem monomial_toZModSpace_symm {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ZMod 2) :
    monomial (ZMod 2) S ((toZModSpace (Fin n)).symm x) = if ∀ i ∈ S, x i = 1 then 1 else 0 := by
  rw [monomial_apply]
  have hiff : (∀ i ∈ S, (toZModSpace (Fin n)).symm x i = true) ↔ ∀ i ∈ S, x i = 1 :=
    forall₂_congr fun _ _ => by
      rw [toZModSpace_symm_apply]
      simp [bitEquiv]
  simp only [hiff]

private theorem anf_eval_eq_sum {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    f x = ∑ S : Finset (Fin n),
      (∑ T ∈ S.powerset, f (setInd T)) * if ∀ i ∈ S, x i = 1 then 1 else 0 := by
  have h := congrFun (eq_sum_subsetMobius_smul_monomial fun b => f (toZModSpace (Fin n) b))
    ((toZModSpace (Fin n)).symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, subsetMobius_zmod2,
    toZModSpace_decide_mem, monomial_toZModSpace_symm] using h

private def anfSliceCoeff {n k : ℕ} (hkn : k ≤ n) (P : Fin k → (Fin n → ZMod 2) → ZMod 2)
    (j : Fin k) (S : Finset (Fin n)) : ZMod 2 :=
  ∑ T ∈ S.powerset, P j (setInd (insert (Fin.castLE hkn j) T))

private theorem anfSliceCoeff_eq_add {n k : ℕ} (hkn : k ≤ n)
    (P : Fin k → (Fin n → ZMod 2) → ZMod 2) (j : Fin k) {S : Finset (Fin n)}
    (hjS : Fin.castLE hkn j ∉ S) :
    anfSliceCoeff hkn P j S =
      (∑ T ∈ S.powerset, P j (setInd T)) +
        (∑ T ∈ (insert (Fin.castLE hkn j) S).powerset, P j (setInd T)) := by
  simp only [anfSliceCoeff, sum_powerset_insert hjS, ← add_assoc, CharTwo.add_self_eq_zero,
    zero_add]

private theorem anfSliceCoeff_compat {n k : ℕ} (hkn : k ≤ n)
    (P : Fin k → (Fin n → ZMod 2) → ZMod 2)
    (hPagree : ∀ i j : Fin k, i ≠ j → ∀ y : Fin n → ZMod 2,
      y (Fin.castLE hkn i) = 1 → y (Fin.castLE hkn j) = 1 → P i y = P j y)
    {i j : Fin k} (hij : i ≠ j) {S : Finset (Fin n)}
    (hiS : Fin.castLE hkn i ∉ S) (hjS : Fin.castLE hkn j ∉ S) :
    anfSliceCoeff hkn P i S + anfSliceCoeff hkn P i (insert (Fin.castLE hkn j) S) =
      anfSliceCoeff hkn P j S + anfSliceCoeff hkn P j (insert (Fin.castLE hkn i) S) := by
  have hfold (u v : Fin k) (hvS : Fin.castLE hkn v ∉ S) :
      anfSliceCoeff hkn P u S + anfSliceCoeff hkn P u (insert (Fin.castLE hkn v) S) =
        ∑ T ∈ S.powerset,
          P u (setInd (insert (Fin.castLE hkn u) (insert (Fin.castLE hkn v) T))) := by
    simp only [anfSliceCoeff, sum_powerset_insert hvS, ← add_assoc, CharTwo.add_self_eq_zero,
      zero_add]
  rw [hfold i j hjS, hfold j i hiS]
  refine sum_congr rfl fun T _ => ?_
  rw [insert_comm]
  exact hPagree i j hij _ (by simp [setInd]) (by simp [setInd])

private theorem anf_sewing_step {n d k : ℕ} (hdk : d + 2 ≤ k) (hkn : k ≤ n)
    (b : Fin k → Finset (Fin n) → ZMod 2)
    (hb_compat : ∀ i j : Fin k, i ≠ j → ∀ S : Finset (Fin n),
      Fin.castLE hkn i ∉ S → Fin.castLE hkn j ∉ S →
      b i S + b i (insert (Fin.castLE hkn j) S) = b j S + b j (insert (Fin.castLE hkn i) S))
    {t : ℕ} {α : Finset (Fin n) → ZMod 2} (hα0 : ∀ S, d < #S → α S = 0)
    (hαeq : ∀ S, d + 1 ≤ #S + t → ∀ j : Fin k, Fin.castLE hkn j ∉ S →
      α S + α (insert (Fin.castLE hkn j) S) = b j S) :
    ∃ α' : Finset (Fin n) → ZMod 2, (∀ S, d < #S → α' S = 0) ∧
      ∀ S, d + 1 ≤ #S + (t + 1) → ∀ j : Fin k, Fin.castLE hkn j ∉ S →
        α' S + α' (insert (Fin.castLE hkn j) S) = b j S := by
  classical
  have hex (S : Finset (Fin n)) (hS : #S ≤ d) : ∃ j : Fin k, Fin.castLE hkn j ∉ S := by
    have hnot : ¬ (univ : Finset (Fin k)).map (Fin.castLEEmb hkn) ⊆ S := by finset_card
    obtain ⟨_, hx, hxS⟩ := not_subset.1 hnot
    obtain ⟨j, _, rfl⟩ := mem_map.1 hx
    exact ⟨j, hxS⟩
  let α' : Finset (Fin n) → ZMod 2 := fun S =>
    if hS : #S + (t + 1) = d + 1 then
      let j₀ := Classical.choose (hex S (by omega))
      b j₀ S + α (insert (Fin.castLE hkn j₀) S)
    else α S
  refine ⟨α', fun S hS => by
      simp only [α', dite_eq_right (by omega : ¬ (#S + (t + 1) = d + 1))]
      exact hα0 S hS,
    fun S hS j hjS => ?_⟩
  have hne_ins : ¬ (#(insert (Fin.castLE hkn j) S) + (t + 1) = d + 1) := by finset_card
  by_cases hcur : #S + (t + 1) = d + 1
  · simp only [α', dite_eq_left hcur, dite_eq_right hne_ins]
    set j₀ := Classical.choose (hex S (by omega))
    have hj₀S : Fin.castLE hkn j₀ ∉ S := Classical.choose_spec (hex S (by omega))
    by_cases hjj₀ : j = j₀
    · subst hjj₀
      grind
    · have hne_val : Fin.castLE hkn j ≠ Fin.castLE hkn j₀ :=
        fun h => hjj₀ (Fin.castLE_injective hkn h)
      have h1 := hαeq (insert (Fin.castLE hkn j₀) S) (by finset_card) j
        (by simp [mem_insert, hne_val, hjS])
      rw [insert_comm] at h1
      have h2 := hαeq (insert (Fin.castLE hkn j) S) (by finset_card) j₀
        (by simp [mem_insert, hne_val.symm, hj₀S])
      have h3 := hb_compat j₀ j (Ne.symm hjj₀) S hj₀S hjS
      grind
  · simp only [α', dite_eq_right hcur, dite_eq_right hne_ins]
    exact hαeq S (by omega) j hjS

private theorem anf_eval_split_coord {n : ℕ} (j' : Fin n) {y : Fin n → ZMod 2} (hyj : y j' = 1)
    (c : Finset (Fin n) → ZMod 2) :
    (∑ S : Finset (Fin n), c S * if ∀ i ∈ S, y i = 1 then 1 else 0) =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => j' ∉ S),
        (c S + c (insert j' S)) * if ∀ i ∈ S, y i = 1 then 1 else 0 := by
  rw [← sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin n))) (fun S => j' ∉ S)]
  have hbij : (∑ S ∈ univ.filter (fun S => ¬ j' ∉ S), c S * if ∀ i ∈ S, y i = 1 then 1 else 0) =
      ∑ S ∈ univ.filter (fun S => j' ∉ S),
        c (insert j' S) * if ∀ i ∈ S, y i = 1 then 1 else 0 :=
    sum_nbij' (fun T => T.erase j') (fun S => insert j' S)
      (fun _ _ => by simp) (fun _ _ => by simp)
      (fun T hT => insert_erase (not_not.1 (mem_filter.1 hT).2))
      (fun S hS => erase_insert (mem_filter.1 hS).2)
      fun T hT => by
        have hiff : (∀ i ∈ T, y i = 1) ↔ ∀ i ∈ T.erase j', y i = 1 :=
          ⟨fun h i hi => h i (mem_of_mem_erase hi), fun h i hi =>
            if hEq : i = j' then hEq ▸ hyj else h i (mem_erase.2 ⟨hEq, hi⟩)⟩
        rw [insert_erase (not_not.1 (mem_filter.1 hT).2)]
        exact congrArg (_ * ·) (if_congr hiff rfl rfl)
  rw [hbij, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem anf_sewing {n d k : ℕ} (hdk : d + 2 ≤ k) (hkn : k ≤ n)
    (P : Fin k → (Fin n → ZMod 2) → ZMod 2)
    (hPmem : ∀ j, P j ∈ Code.reedMuller (ZMod 2) n d)
    (hPagree : ∀ i j : Fin k, i ≠ j → ∀ y : Fin n → ZMod 2,
      y (Fin.castLE hkn i) = 1 → y (Fin.castLE hkn j) = 1 → P i y = P j y) :
    ∃ Q ∈ Code.reedMuller (ZMod 2) n d,
      ∀ j : Fin k, ∀ y : Fin n → ZMod 2, y (Fin.castLE hkn j) = 1 → Q y = P j y := by
  have hbuild : ∀ t : ℕ, ∃ α : Finset (Fin n) → ZMod 2,
      (∀ S, d < #S → α S = 0) ∧
      ∀ S, d + 1 ≤ #S + t → ∀ j : Fin k, Fin.castLE hkn j ∉ S →
        α S + α (insert (Fin.castLE hkn j) S) = anfSliceCoeff hkn P j S := fun t => by
    induction t with
    | zero => exact ⟨fun _ => 0, fun _ _ => rfl, fun S hS j hjS => by
        rw [add_zero, anfSliceCoeff_eq_add hkn P j hjS,
          (mem_reedMuller_zmod2_iff_subsetMobius.1 (hPmem j)) S (by omega),
          (mem_reedMuller_zmod2_iff_subsetMobius.1 (hPmem j)) (insert (Fin.castLE hkn j) S)
            (by finset_card), add_zero]⟩
    | succ t ih =>
      obtain ⟨α, hα0, hαeq⟩ := ih
      exact anf_sewing_step hdk hkn (anfSliceCoeff hkn P)
        (fun _ _ hij _ hiS hjS => anfSliceCoeff_compat hkn P hPagree hij hiS hjS) hα0 hαeq
  obtain ⟨α, hα0, hαeq⟩ := hbuild (d + 1)
  refine ⟨fun y => ∑ S : Finset (Fin n), α S * if ∀ i ∈ S, y i = 1 then 1 else 0,
    mem_reedMuller_zmod2_iff_lowDegree.2 ?_, fun j y hyj => ?_⟩
  · convert Submodule.sum_mem (lowDegree (ZMod 2) (Fin n) d)
        (t := (univ : Finset (Finset (Fin n)))) (f := fun S => α S • monomial (ZMod 2) S)
        fun S _ => ?_ using 1
    · ext c
      have hc (S : Finset (Fin n)) := monomial_toZModSpace_symm S (toZModSpace (Fin n) c)
      simp only [LinearEquiv.symm_apply_apply] at hc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc]
    · by_cases hSd : #S ≤ d
      · exact Submodule.smul_mem _ _ (monomial_mem_lowDegree hSd)
      · rw [hα0 S (by omega), zero_smul]
        exact Submodule.zero_mem _
  · dsimp only
    rw [anf_eval_split_coord (Fin.castLE hkn j) hyj α, anf_eval_eq_sum (P j) y,
      anf_eval_split_coord (Fin.castLE hkn j) hyj]
    exact sum_congr rfl fun S hS => by
      rw [hαeq S (by omega) j (mem_filter.1 hS).2, anfSliceCoeff_eq_add hkn P j (mem_filter.1 hS).2]

/-! ### Fourier/Parseval bound on close hyperplanes -/

private theorem chi_dot_eq {n : ℕ} (a : Fin n → ZMod 2) (x : Fin n → Bool) :
    chi ℝ (supportZMod2Equiv n a) x =
      if (∑ i : Fin n, a i * toZModSpace (Fin n) x i) = 1 then (-1 : ℝ) else 1 := by
  have hpar (S : Finset (Fin n)) :
      chi ℝ S x = signVal (bitEquiv (∑ i ∈ S, toZModSpace (Fin n) x i)) := by
    induction S using Finset.induction_on with
    | empty => simp [signVal, bitEquiv]
    | insert i S hi ih =>
      rw [chi_eq_prod_signVal, prod_insert hi, ← chi_eq_prod_signVal, ih, sum_insert hi,
        signVal_bitEquiv_add, toZModSpace_apply]
      simp
  rw [hpar, show (∑ i ∈ supportZMod2Equiv n a, toZModSpace (Fin n) x i) =
      ∑ i : Fin n, a i * toZModSpace (Fin n) x i by
    simp only [supportZMod2Equiv_apply, ← smul_eq_mul, ForMathlib.sum_zmodTwo_smul_eq_sum_filter,
      ForMathlib.ZMod.ne_zero_iff_eq_one]]
  rcases ZMod.eq_zero_or_one (∑ i : Fin n, a i * toZModSpace (Fin n) x i) with h | h <;>
    rw [h] <;> simp [signVal, bitEquiv]

private theorem badHyperplanes_sew_global {n d : ℕ} (hdn : d + 6 ≤ n) (b : ZMod 2)
    {G : Finset (Fin n → ZMod 2)} (hGne0 : ∀ v ∈ G, v ≠ 0)
    {a : Fin (d + 6) → Fin n → ZMod 2} (haG : ∀ j, a j ∈ G) (haFrame : IsFlatFrame a)
    (Pof : (v : Fin n → ZMod 2) → v ∈ G → (Fin n → ZMod 2) → ZMod 2)
    (hPmem : ∀ v (hv : v ∈ G), Pof v hv ∈ Code.reedMuller (ZMod 2) n d)
    (hpair : ∀ v₁ v₂ (hv₁ : v₁ ∈ G) (hv₂ : v₂ ∈ G), v₁ ≠ v₂ →
      ∀ x : Fin n → ZMod 2, (∑ i, v₁ i * x i) = b → (∑ i, v₂ i * x i) = b →
        Pof v₁ hv₁ x = Pof v₂ hv₂ x) :
    ∃ Q ∈ Code.reedMuller (ZMod 2) n d, ∀ v (hv : v ∈ G),
      ∀ x : Fin n → ZMod 2, (∑ i, v i * x i) = b → Q x = Pof v hv x := by
  obtain ⟨E, hE⟩ := exists_linearEquiv_dot_eq hdn haFrame
  let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
    E.toEquiv.trans (Equiv.addRight fun _ => 1 + b)
  have hdot_iff (j : Fin (d + 6)) (x : Fin n → ZMod 2) :
      e x (Fin.castLE hdn j) = 1 ↔ (∑ i, a j i * x i) = b := by
    rw [← hE j x]
    change E x (Fin.castLE hdn j) + (1 + b) = 1 ↔ E x (Fin.castLE hdn j) = b
    grind
  let P' : Fin (d + 6) → (Fin n → ZMod 2) → ZMod 2 := fun j y => Pof (a j) (haG j) (e.symm y)
  have hP'mem (j : Fin (d + 6)) : P' j ∈ Code.reedMuller (ZMod 2) n d := by
    convert comp_affine_mem_reedMuller (hPmem (a j) (haG j)) (E.symm (-fun _ => 1 + b))
      E.symm.toLinearMap using 1
    ext y
    simp only [P', e, Equiv.symm_trans_apply, Equiv.addRight_symm, Equiv.coe_addRight,
      LinearEquiv.coe_toEquiv_symm, LinearEquiv.coe_toLinearMap, ← map_add, add_comm]
    rfl
  have hP'agree (i j : Fin (d + 6)) (hij : i ≠ j) (y : Fin n → ZMod 2)
      (hyi : y (Fin.castLE hdn i) = 1) (hyj : y (Fin.castLE hdn j) = 1) : P' i y = P' j y :=
    hpair (a i) (a j) (haG i) (haG j) ((isFlatFrame_injective haFrame).ne hij) (e.symm y)
      ((hdot_iff i (e.symm y)).1 (by simpa using hyi))
      ((hdot_iff j (e.symm y)).1 (by simpa using hyj))
  obtain ⟨Q', hQ'mem, hQ'agree⟩ := anf_sewing (by omega : d + 2 ≤ d + 6) hdn P' hP'mem hP'agree
  let Q : (Fin n → ZMod 2) → ZMod 2 := fun x => Q' (e x)
  have hQmem : Q ∈ Code.reedMuller (ZMod 2) n d := by
    convert comp_affine_mem_reedMuller hQ'mem (fun _ => 1 + b) E.toLinearMap using 1
    ext x
    simp only [Q, e, Equiv.trans_apply, Equiv.coe_addRight, LinearEquiv.coe_toEquiv,
      LinearEquiv.coe_toLinearMap, add_comm]
  have hQ_aj (j : Fin (d + 6)) (x : Fin n → ZMod 2) (hx : (∑ i, a j i * x i) = b) :
      Q x = Pof (a j) (haG j) x := by
    simpa only [Q, P', e.symm_apply_apply] using hQ'agree j (e x) ((hdot_iff j x).2 hx)
  refine ⟨Q, hQmem, fun v hv => ?_⟩
  by_cases hvmem : ∃ j : Fin (d + 6), a j = v
  · rcases hvmem with ⟨j, rfl⟩
    exact hQ_aj j
  · push Not at hvmem
    refine fun x hx => eq_on_codim_of_card_lt (by omega : 1 ≤ n)
      (isFlatFrame_singleton (hGne0 v hv)) (fun _ : Fin 1 => b) hQmem (hPmem v hv) ?_ x fun _ => hx
    have hsub : (univ.filter fun x : Fin n → ZMod 2 =>
          (∀ _ : Fin 1, (∑ i, v i * x i) = b) ∧ Q x ≠ Pof v hv x) ⊆
        univ.filter fun x : Fin n → ZMod 2 =>
          ∀ j : Fin (d + 6), e x (Fin.castLE hdn j) = 0 := fun x hx => by
      simp only [mem_filter, mem_univ, true_and, Fin.forall_fin_one] at hx ⊢
      intro j
      rcases ZMod.eq_zero_or_one (e x (Fin.castLE hdn j)) with h0 | h1
      · exact h0
      · have hxj := (hdot_iff j x).1 h1
        exact absurd ((hQ_aj j x hxj).trans (hpair (a j) v (haG j) hv (hvmem j) x hxj hx.1)) hx.2
    exact (card_le_card hsub).trans_lt
      (((card_equiv e fun _ => by simp only [mem_filter, mem_univ, true_and]).trans
        (card_filter_prefix_eq hdn 0)).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))

private theorem badHyperplanes_parseval_contra {n d : ℕ} (hdn : d + 6 ≤ n) (b : ZMod 2)
    {f Q : (Fin n → ZMod 2) → ZMod 2} {G : Finset (Fin n → ZMod 2)}
    (hge : 2 ^ (d + 5) ≤ #G) (hδ_ge : (2 : ℝ) ^ (-(d + 3 : ℤ)) ≤ (hammingDist f Q : ℝ) / 2 ^ n)
    (hQerr : ∀ v ∈ G, (#{x : Fin n → ZMod 2 | (∑ i, v i * x i) = b ∧ f x ≠ Q x} : ℝ) ≤
      (2 : ℝ) ^ (-(d + 5 : ℤ)) * 2 ^ (n - 1)) : False := by
  let indErr : (Fin n → Bool) → ℝ :=
    fun x => if f (toZModSpace (Fin n) x) ≠ Q (toZModSpace (Fin n) x) then 1 else 0
  set δ : ℝ := (hammingDist f Q : ℝ) / 2 ^ n
  have hδ_ge4 : 4 * (2 : ℝ) ^ (-(d + 5 : ℤ)) ≤ δ :=
    ((show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num) ▸
      two_zpow_mul_eq (a := 2) (b := -(d + 5 : ℤ)) (c := -(d + 3 : ℤ)) (by omega)).trans_le hδ_ge
  have hδ_pos : 0 < δ :=
    lt_of_lt_of_le (mul_pos (by norm_num) (zpow_pos (by norm_num) _)) hδ_ge4
  have hind_sum : (∑ x : Fin n → Bool, indErr x) = (hammingDist f Q : ℝ) := by
    simp only [indErr, sum_boole, card_filter_toZModSpace (fun x => f x ≠ Q x), hammingDist]
  have hcoeff (v : Fin n → ZMod 2) :
      fourierCoeff indErr (supportZMod2Equiv n v) =
        (if b = 1 then -1 else 1) *
          ((#{x : Fin n → ZMod 2 | (∑ i, v i * x i) = b ∧ f x ≠ Q x} : ℝ) /
            (2 : ℝ) ^ (n - 1) - δ) := by
    have hpow_split : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [fourierCoeff_eq_sum, Fintype.card_fin]
    have hterm (x : Fin n → Bool) : indErr x * chi ℝ (supportZMod2Equiv n v) x =
        (if b = 1 then -1 else 1) *
          (2 * (if (∑ i, v i * toZModSpace (Fin n) x i) = b ∧
              f (toZModSpace (Fin n) x) ≠ Q (toZModSpace (Fin n) x) then (1 : ℝ) else 0) -
            indErr x) := by
      rw [chi_dot_eq]
      simp only [indErr]
      rcases ZMod.eq_zero_or_one b with rfl | rfl <;>
        rcases ZMod.eq_zero_or_one (∑ i, v i * toZModSpace (Fin n) x i) with h | h <;>
        rw [h] <;> simp <;> split_ifs <;> norm_num
    simp only [hterm, ← mul_sum, sum_sub_distrib, sum_boole,
      card_filter_toZModSpace (fun x => (∑ i, v i * x i) = b ∧ f x ≠ Q x), hind_sum]
    rw [mul_div_assoc, sub_div, hpow_split, mul_div_mul_left _ _ (by norm_num), ← hpow_split]
  have hexp_sq : (𝔼 x : Fin n → Bool, indErr x ^ 2) = δ := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [show ∀ x : Fin n → Bool, indErr x ^ 2 = indErr x from fun _ => by
      simp only [indErr]
      split_ifs <;> norm_num, hind_sum, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, δ]
  have hparseval : (#G : ℝ) * ((3 / 4 : ℝ) * δ) ^ 2 ≤ δ :=
    calc (#G : ℝ) * ((3 / 4 : ℝ) * δ) ^ 2
        ≤ ∑ v ∈ G, fourierCoeff indErr (supportZMod2Equiv n v) ^ 2 := by
          rw [← nsmul_eq_mul]
          refine card_nsmul_le_sum G _ _ fun v hv => ?_
          have hratio :=
            (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n - 1))).2 (hQerr v hv)
          rw [hcoeff v]
          split_ifs <;> nlinarith
      _ = ∑ S ∈ G.image (supportZMod2Equiv n), fourierCoeff indErr S ^ 2 := by
          rw [sum_image (fun _ _ _ _ h => (supportZMod2Equiv n).injective h)]
      _ ≤ ∑ S : Finset (Fin n), fourierCoeff indErr S ^ 2 :=
          sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = δ := (expect_sq_eq_sum_fourierCoeff_sq indErr).symm.trans hexp_sq
  have hG_prod : (4 : ℝ) ≤ (#G : ℝ) * δ :=
    ((by
        rw [two_pow_mul_zpow_eq (c := 2) (by omega)]
        norm_num : (4 : ℝ) = (2 : ℝ) ^ (d + 5 : ℕ) * (2 : ℝ) ^ (-(d + 3 : ℤ))).trans_le
      (mul_le_mul (by exact_mod_cast hge) hδ_ge (zpow_pos (by norm_num) _).le (by positivity)))
  nlinarith

open scoped Classical in
/-- **BKSSZ hyperplane-sewing bound** (`d + 6 ≤ n`) for an affine hyperplane
`{x | ∑ i, a i * x i = b}` [BhattacharyyaKoppartySchoenebeckSudanZuckerman2010]. -/
theorem bkssz_hyperplane_sewing_bound {n d : ℕ} (hdn : d + 6 ≤ n) (b : ZMod 2)
    {f : (Fin n → ZMod 2) → ZMod 2} (hfar : (2 : ℝ) ^ (-(d + 3 : ℤ)) ≤ relDistRM n d f) :
    #{a : Fin n → ZMod 2 | a ≠ 0 ∧
      ∃ P ∈ Code.reedMuller (ZMod 2) n d,
        (#{x : Fin n → ZMod 2 | (∑ i, a i * x i) = b ∧ f x ≠ P x} : ℝ) ≤
          (2 : ℝ) ^ (-(d + 5 : ℤ)) * 2 ^ (n - 1)} < 2 ^ (d + 5) := by
  set G := (univ : Finset (Fin n → ZMod 2)).filter fun a => a ≠ 0 ∧
      ∃ P ∈ Code.reedMuller (ZMod 2) n d,
        (#{x : Fin n → ZMod 2 | (∑ i, a i * x i) = b ∧ f x ≠ P x} : ℝ) ≤
          (2 : ℝ) ^ (-(d + 5 : ℤ)) * 2 ^ (n - 1)
  by_contra hge
  push Not at hge
  obtain ⟨a, haG, haFrame⟩ := exists_flatFrame_of_card_ge_pow
    (fun h0 => (mem_filter.1 h0).2.1 rfl) hge
  let Pof : (v : Fin n → ZMod 2) → v ∈ G → (Fin n → ZMod 2) → ZMod 2 :=
    fun v hv => Classical.choose (mem_filter.1 hv).2.2
  have hPmem (v : Fin n → ZMod 2) (hv : v ∈ G) := (Classical.choose_spec (mem_filter.1 hv).2.2).1
  have hPdist (v : Fin n → ZMod 2) (hv : v ∈ G) := (Classical.choose_spec (mem_filter.1 hv).2.2).2
  have hpair (v₁ v₂ : Fin n → ZMod 2) (hv₁ : v₁ ∈ G) (hv₂ : v₂ ∈ G) (hne : v₁ ≠ v₂) :
      ∀ x : Fin n → ZMod 2, (∑ i, v₁ i * x i) = b → (∑ i, v₂ i * x i) = b →
        Pof v₁ hv₁ x = Pof v₂ hv₂ x := fun x hx₁ hx₂ => by
    refine eq_on_codim_of_card_lt (by omega : 2 ≤ n)
      (isFlatFrame_pair_of_ne (mem_filter.1 hv₁).2.1 (mem_filter.1 hv₂).2.1 hne)
      (fun _ : Fin 2 => b) (hPmem v₁ hv₁) (hPmem v₂ hv₂) ?_ x fun j => by fin_cases j <;> assumption
    set S₁ := univ.filter fun x : Fin n → ZMod 2 => (∑ i, v₁ i * x i) = b ∧ f x ≠ Pof v₁ hv₁ x
    set S₂ := univ.filter fun x : Fin n → ZMod 2 => (∑ i, v₂ i * x i) = b ∧ f x ≠ Pof v₂ hv₂ x
    have hsub : (univ.filter fun x : Fin n → ZMod 2 =>
          (∀ j : Fin 2, (∑ i, ![v₁, v₂] j i * x i) = b) ∧ Pof v₁ hv₁ x ≠ Pof v₂ hv₂ x) ⊆
        S₁ ∪ S₂ := fun x hx => by
      simp only [S₁, S₂, mem_filter, mem_univ, true_and, mem_union, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx ⊢
      by_contra hboth
      push Not at hboth
      exact hx.2 ((hboth.1 hx.1.1).symm.trans (hboth.2 hx.1.2))
    have h1 : #{x : Fin n → ZMod 2 |
        (∀ j : Fin 2, (∑ i, ![v₁, v₂] j i * x i) = b) ∧ Pof v₁ hv₁ x ≠ Pof v₂ hv₂ x} ≤
        #S₁ + #S₂ := by finset_card
    have hbound : (2 : ℝ) ^ (-(d + 5 : ℤ)) * 2 ^ (n - 1) +
        (2 : ℝ) ^ (-(d + 5 : ℤ)) * 2 ^ (n - 1) < (2 : ℝ) ^ (n - 2 - d : ℕ) := by
      rw [← two_mul, ← mul_assoc, ← zpow_one_add₀ (by norm_num),
        mul_comm, two_pow_mul_zpow_eq (c := ((n - d - 5 : ℕ) : ℤ)) (by omega), zpow_natCast]
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    have := hPdist v₁ hv₁
    have := hPdist v₂ hv₂
    cast_linarith
  obtain ⟨Q, hQmem, hQ_all⟩ := badHyperplanes_sew_global hdn b (fun v hv => (mem_filter.1 hv).2.1)
    haG haFrame Pof hPmem hpair
  refine badHyperplanes_parseval_contra hdn b hge (hfar.trans (relDistRM_le_hammingDist hQmem))
    fun v hv => ?_
  convert hPdist v hv using 3
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact and_congr_right fun hx => by rw [hQ_all v hv x hx]

end Cslib.PropertyTesting.ReedMuller
