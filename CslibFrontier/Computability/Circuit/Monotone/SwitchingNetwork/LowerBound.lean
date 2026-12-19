/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.SwitchingNetwork.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Cslib.Foundations.Relation.Preserves
import CslibFrontier.Computability.Circuit.Monotone.SwitchingNetwork.DualWitness
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potechin's `N ^ Ω(log k)` / `N ^ Ω(log N)` lower bounds and `mL ⊊ mNL`

This module combines the recursive truncated Fourier dual witness (`SwitchingNetwork.DualWitness`)
with layered path and cut encodings to prove unconditional `N ^ Ω(log k)` (for distance-`k`) and
`N ^ Ω(log N)` undirected monotone switching network lower bounds for directed `s-t` connectivity
[Potechin2010], [Potechin2017], [ChanPotechin2014], yielding the unconditional separation
`MonotoneL ⊂ MonotoneNL` (`mL ⊊ mNL`).

## Main results

* `Cslib.Circuits.Monotone.pow_le_size_undir_dirDistStConnectivity`: finite-parameter lower bound
  `m ^ (r + 1) ≤ N'.size ^ 2 * 2 ^ (3 * (r + 2) ^ 2 + 4)`.
* `Cslib.Circuits.Monotone.rpow_log_le_size_undir_dirDistStConnectivity`,
  `Cslib.Circuits.Monotone.rpow_log_le_size_undir_dirStConnectivity`: unconditional `N ^ Ω(log k)`
  and `N ^ Ω(log N)` undirected monotone switching network lower bounds for directed connectivity.
* `Cslib.Circuits.Monotone.dirStConnBitsLang_notMem_MonotoneL`,
  `Cslib.Circuits.Monotone.MonotoneL_ssubset_MonotoneNL`: unconditional separation `mL ⊊ mNL`.

## References

* [A. Potechin, *Bounds on Monotone Switching Networks for Directed Connectivity*, FOCS
  2010][Potechin2010]
* [A. Potechin, *Bounds on Monotone Switching Networks for Directed Connectivity*, J. ACM 64(4),
  2017][Potechin2017]
* [S. M. Chan and A. Potechin, *Tight Bounds for Monotone Switching Networks via Fourier Analysis*,
  Theory of Computing 10(15), 2014][ChanPotechin2014]
-/

public section

namespace Cslib.Circuits.Monotone

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-! ### Layered path and cut encodings -/

private def layerVertexFin {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (j : Fin (nDual r)) (u : Fin m) : Fin N :=
  ⟨1 + j.val * m + u.val, by nlinarith [Nat.mul_le_mul_right m j.isLt, u.isLt]⟩

private def pathNode {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (P : Fin (nDual r) → Fin m) (t : Fin (nDual r + 2)) : Fin N :=
  if _ : t.val = 0 then ⟨0, by omega⟩
  else if _ : t.val ≤ nDual r then
    layerVertexFin hN ⟨t.val - 1, by omega⟩ (P ⟨t.val - 1, by omega⟩)
  else ⟨N - 1, by omega⟩

private theorem pathNode_zero {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (P : Fin (nDual r) → Fin m) : pathNode hN P 0 = ⟨0, by omega⟩ := by
  simp [pathNode]

private theorem pathNode_last {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (P : Fin (nDual r) → Fin m) :
    pathNode hN P (Fin.last (nDual r + 1)) = ⟨N - 1, Nat.sub_lt (by omega) one_pos⟩ := by
  simp [pathNode]

@[local grind =]
private theorem pathNode_mid {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (P : Fin (nDual r) → Fin m) (j : Fin (nDual r)) :
    pathNode hN P ⟨j.val + 1, by omega⟩ = layerVertexFin hN j (P j) := by
  simp [pathNode, j.isLt]

private def pathBit {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (P : Fin (nDual r) → Fin m) : BitString (N * N) := fun e =>
  let u := (finProdFinEquiv.symm e).1
  let v := (finProdFinEquiv.symm e).2
  decide (∃ i : Fin (nDual r + 1), u = pathNode hN P i.castSucc ∧ v = pathNode hN P i.succ)

private theorem dirDistStConnectivity_pathBit {r m N k : ℕ} (hN : 2 + nDual r * m ≤ N)
    (hk : nDual r + 1 ≤ k) (P : Fin (nDual r) → Fin m) :
    dirDistStConnectivity N k (pathBit hN P) = true := by
  have hn : 0 < N := by omega
  rw [dirDistStConnectivity_eq_true hn]
  have hpref : ∀ t (ht : t ≤ nDual r + 1),
      reachIn (dirAdj (pathBit hN P)) t ⟨0, hn⟩ (pathNode hN P ⟨t, by omega⟩) := by
    intro t
    induction t with
    | zero => exact fun _ => (pathNode_zero hN P).symm
    | succ t ih =>
      exact fun ht => ⟨pathNode hN P ⟨t, by omega⟩, ih (by omega),
        Or.inr (by
          simp only [dirAdj, pathBit, Equiv.symm_apply_apply, decide_eq_true_eq]
          exact ⟨⟨t, by omega⟩, rfl, rfl⟩)⟩
  have hfull : reachIn (dirAdj (pathBit hN P)) (nDual r + 1) ⟨0, hn⟩
      (pathNode hN P (Fin.last (nDual r + 1))) := hpref (nDual r + 1) le_rfl
  rw [pathNode_last] at hfull
  exact reachIn_mono hk hfull

private def cutColor {r m N : ℕ} (_hN : 2 + nDual r * m ≤ N)
    (C : (Fin (nDual r) × Fin m) → Bool) (v : Fin N) : Bool :=
  if v.val = 0 then false
  else if hlt : v.val - 1 < nDual r * m then
    have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 => by simp [hm0] at hlt
    C (⟨(v.val - 1) / m, (Nat.div_lt_iff_lt_mul hm).2 hlt⟩, ⟨(v.val - 1) % m, Nat.mod_lt _ hm⟩)
  else true

private theorem cutColor_zero {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (C : (Fin (nDual r) × Fin m) → Bool) : cutColor hN C ⟨0, by omega⟩ = false := by
  simp [cutColor]

private theorem cutColor_last {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (C : (Fin (nDual r) × Fin m) → Bool) :
    cutColor hN C ⟨N - 1, Nat.sub_lt (by omega) one_pos⟩ = true := by
  simp [cutColor, show N - 1 ≠ 0 by omega, show ¬ N - 1 - 1 < nDual r * m by omega]

@[local grind =]
private theorem cutColor_layerVertexFin {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (C : (Fin (nDual r) × Fin m) → Bool) (j : Fin (nDual r)) (u : Fin m) :
    cutColor hN C (layerVertexFin hN j u) = C (j, u) := by
  have hm : 0 < m := Nat.zero_lt_of_lt u.isLt
  have hsub : (layerVertexFin hN j u).val - 1 = j.val * m + u.val := by
    simp only [layerVertexFin]
    omega
  have h2 : (layerVertexFin hN j u).val - 1 < nDual r * m := by
    nlinarith [Nat.mul_le_mul_right m j.isLt, u.isLt, hsub]
  simp only [cutColor, show (layerVertexFin hN j u).val ≠ 0 by simp [layerVertexFin], ↓reduceIte,
    h2, ↓reduceDIte]
  congr 1
  ext
  · simp [hsub, mul_comm j.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt u.isLt]
  · simp [hsub, mul_comm j.val m, Nat.mod_eq_of_lt u.isLt]

private def cutBit {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (C : (Fin (nDual r) × Fin m) → Bool) : BitString (N * N) := fun e =>
  let u := (finProdFinEquiv.symm e).1
  let v := (finProdFinEquiv.symm e).2
  decide (cutColor hN C u = true ∨ cutColor hN C v = false)

private theorem dirDistStConnectivity_cutBit {r m N k : ℕ} (hN : 2 + nDual r * m ≤ N)
    (C : (Fin (nDual r) × Fin m) → Bool) :
    dirDistStConnectivity N k (cutBit hN C) = false := by
  have hn : 0 < N := by omega
  rw [Bool.eq_false_iff, ne_eq]
  intro h
  have hpres : Relation.Preserves (dirAdj (cutBit hN C)) (fun v => cutColor hN C v = false) := by
    intro b c hab hb
    have hadj : cutColor hN C b = true ∨ cutColor hN C c = false := by
      simpa [dirAdj, cutBit] using hab
    grind
  have hlast := (Relation.preserves_reflTransGen_iff.2 hpres)
    ((dirStConnectivity_eq_true hn _).1 (dirDistStConnectivity_imp_dirStConnectivity h))
    (cutColor_zero hN C)
  simp [cutColor_last] at hlast

/-! ### Path fibers, Fourier decomposition, and averaging -/

private def cutJ (r m : ℕ) (P : Fin (nDual r) → Fin m) : Finset (Fin (nDual r) × Fin m) :=
  univ.image fun j => (j, P j)

private def liftSet {r m : ℕ} (P : Fin (nDual r) → Fin m) (U : Finset (Fin (nDual r))) :
    Finset (Fin (nDual r) × Fin m) :=
  U.image fun j => (j, P j)

private def evalOnP {r m : ℕ} (P : Fin (nDual r) → Fin m)
    (C : (Fin (nDual r) × Fin m) → Bool) : BitString (nDual r) :=
  fun j => C (j, P j)

private theorem eq_P_of_mem_cutJ {r m : ℕ} {P : Fin (nDual r) → Fin m} {j : Fin (nDual r)}
    {u : Fin m} (h : (j, u) ∈ cutJ r m P) : u = P j := by
  simp only [cutJ, mem_image, mem_univ, true_and, Prod.mk.injEq] at h
  rcases h with ⟨_, rfl, rfl⟩
  rfl

private theorem chi_liftSet {r m : ℕ} (P : Fin (nDual r) → Fin m) (U : Finset (Fin (nDual r)))
    (C : (Fin (nDual r) × Fin m) → Bool) :
    chi ℝ (liftSet P U) C = chi ℝ U (evalOnP P C) :=
  prod_image fun _ _ _ _ h => (Prod.mk.inj h).1

private theorem evalOnP_piecewise {r m : ℕ} (P : Fin (nDual r) → Fin m)
    (C z : (Fin (nDual r) × Fin m) → Bool) :
    evalOnP P ((cutJ r m P).piecewise C z) = evalOnP P C := by
  funext j
  have hj : (j, P j) ∈ cutJ r m P := mem_image_of_mem _ (mem_univ j)
  simp [evalOnP, Finset.piecewise, hj]

private theorem card_image_fst_of_subset_cutJ {r m : ℕ} {P : Fin (nDual r) → Fin m}
    {S : Finset (Fin (nDual r) × Fin m)} (hS : S ⊆ cutJ r m P) :
    #(S.image Prod.fst) = #S :=
  card_image_of_injOn fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ (heq : _ = _) => by
    subst heq
    exact Prod.ext rfl ((eq_P_of_mem_cutJ (hS h₁)).trans (eq_P_of_mem_cutJ (hS h₂)).symm)

private theorem exists_liftSet_of_subset {r m : ℕ} {P : Fin (nDual r) → Fin m}
    {S : Finset (Fin (nDual r) × Fin m)} (hS : S ⊆ cutJ r m P) :
    ∃ U : Finset (Fin (nDual r)), S = liftSet P U ∧ #U = #S := by
  refine ⟨S.image Prod.fst, ?_, card_image_fst_of_subset_cutJ hS⟩
  ext ⟨j, u⟩
  simp only [liftSet, mem_image, Prod.exists, exists_and_right, exists_eq_right, Prod.mk.injEq]
  exact ⟨fun h => ⟨j, ⟨u, h⟩, rfl, (eq_P_of_mem_cutJ (hS h)).symm⟩,
    fun ⟨_, ⟨u', hu'⟩, rfl, h2⟩ => h2 ▸ (eq_P_of_mem_cutJ (hS hu')).symm ▸ hu'⟩

private theorem expect_evalOnP {r m : ℕ} (hm : 1 ≤ m) (P : Fin (nDual r) → Fin m)
    (φ : BitString (nDual r) → ℝ) :
    𝔼 C : (Fin (nDual r) × Fin m) → Bool, φ (evalOnP P C) = 𝔼 x : BitString (nDual r), φ x := by
  have : Nonempty (Fin (nDual r) × Fin m) := ⟨⟨⟨0, by grind⟩, ⟨0, hm⟩⟩⟩
  have hexpand (C : (Fin (nDual r) × Fin m) → Bool) :
      φ (evalOnP P C) = ∑ U, fourierCoeff φ U * chi ℝ (liftSet P U) C := by
    rw [← sum_fourierCoeff_mul_chi φ (evalOnP P C)]
    exact sum_congr rfl fun U _ => by rw [chi_liftSet]
  simp_rw [hexpand, expect_sum_comm, ← mul_expect, expect_chi]
  rw [← fourierCoeff_empty]
  simp [liftSet, image_eq_empty]

private noncomputable def hLowPart {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ)
    (f : (ι → Bool) → ℝ) (J : Finset ι) (C : ι → Bool) : ℝ :=
  ∑ S with S ⊆ J ∧ #S ≤ r, fourierCoeff f S * chi ℝ S C

private noncomputable def hHighPart {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ)
    (f : (ι → Bool) → ℝ) (J : Finset ι) (C : ι → Bool) : ℝ :=
  ∑ S with S ⊆ J ∧ r < #S, fourierCoeff f S * chi ℝ S C

private theorem expect_piecewise_eq_hLow_add_hHigh {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (f : (ι → Bool) → ℝ) (J : Finset ι) (C : ι → Bool) :
    𝔼 z, f (J.piecewise C z) = hLowPart r f J C + hHighPart r f J C := by
  rw [expect_piecewise_eq_sum, hLowPart, hHighPart, sum_filter, sum_filter, sum_filter,
    ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases hJ : S ⊆ J <;> by_cases hdeg : #S ≤ r <;> simp [hJ, hdeg, not_le.1]

private theorem expect_hLowPart_mul_dualEdgeInd_mul_dualWitness {r m : ℕ} (hm : 1 ≤ m)
    (f : ((Fin (nDual r) × Fin m) → Bool) → ℝ) (P : Fin (nDual r) → Fin m)
    (i : Fin (nDual r + 1)) :
    𝔼 C : (Fin (nDual r) × Fin m) → Bool,
        hLowPart r f (cutJ r m P) C *
          (dualEdgeInd r i (evalOnP P C) * dualWitness r (evalOnP P C)) = 0 := by
  simp only [hLowPart, sum_mul, expect_sum_comm]
  refine sum_eq_zero fun S hS => ?_
  obtain ⟨U, rfl, hcardU⟩ := exists_liftSet_of_subset (mem_filter.1 hS).2.1
  have hrw (C : (Fin (nDual r) × Fin m) → Bool) :
      fourierCoeff f (liftSet P U) * chi ℝ (liftSet P U) C *
        (dualEdgeInd r i (evalOnP P C) * dualWitness r (evalOnP P C)) =
      fourierCoeff f (liftSet P U) *
        (dualEdgeInd r i (evalOnP P C) * dualWitness r (evalOnP P C) * chi ℝ U (evalOnP P C)) := by
    rw [chi_liftSet]
    ring
  simp_rw [hrw, ← mul_expect]
  rw [expect_evalOnP hm P fun x => dualEdgeInd r i x * dualWitness r x * chi ℝ U x,
    expect_dualEdgeInd_mul_dualWitness_mul_chi_eq_zero r i (hcardU ▸ (mem_filter.1 hS).2.2),
    mul_zero]

private theorem expect_hHighPart_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ)
    (f : (ι → Bool) → ℝ) (J : Finset ι) :
    𝔼 C, hHighPart r f J C ^ 2 = ∑ S with S ⊆ J ∧ r < #S, fourierCoeff f S ^ 2 := by
  have hrw : hHighPart r f J =
      fun C => ∑ S, (if S ⊆ J ∧ r < #S then fourierCoeff f S else 0) * chi ℝ S C := by
    funext C
    simp [hHighPart, sum_filter]
  rw [hrw, expect_sq_eq_sum_fourierCoeff_sq, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_sum_mul_chi]
  split_ifs <;> simp

private theorem card_goodP_le {r m : ℕ} (hm : 1 ≤ m)
    {T : Finset (Fin (nDual r) × Fin m)} (hT : r < #T) :
    #(univ.filter fun P : Fin (nDual r) → Fin m => T ⊆ cutJ r m P) ≤ m ^ (nDual r - (r + 1)) := by
  let goodP : Finset (Fin (nDual r) → Fin m) := univ.filter fun P => T ⊆ cutJ r m P
  rcases goodP.eq_empty_or_nonempty with hemp | ⟨P₀, hP₀⟩
  · change #goodP ≤ m ^ (nDual r - (r + 1))
    simp [hemp]
  · have hcard_fst : #(T.image Prod.fst) = #T :=
      card_image_fst_of_subset_cutJ (mem_filter.1 hP₀).2
    let rem := {j : Fin (nDual r) // j ∉ T.image Prod.fst}
    have hinj : Set.InjOn (fun P (j : rem) => P j.val) (goodP : Set (Fin (nDual r) → Fin m)) := by
      intro P₁ hP₁ P₂ hP₂ heq
      funext j
      by_cases hj : j ∈ T.image Prod.fst
      · rcases mem_image.1 hj with ⟨⟨_, _⟩, hmem, rfl⟩
        exact (eq_P_of_mem_cutJ ((mem_filter.1 hP₁).2 hmem)).symm.trans
          (eq_P_of_mem_cutJ ((mem_filter.1 hP₂).2 hmem))
      · exact congrFun heq ⟨j, hj⟩
    calc #goodP ≤ Fintype.card (rem → Fin m) :=
          card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj
      _ = m ^ (nDual r - #T) := by
          dsimp only [rem]
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe,
            Fintype.card_fin, hcard_fst]
      _ ≤ m ^ (nDual r - (r + 1)) := Nat.pow_le_pow_right hm (by omega)

private theorem exists_good_P {r m S : ℕ} (hm : 1 ≤ m)
    (h : Fin S → ((Fin (nDual r) × Fin m) → Bool) → ℝ)
    (hb : ∀ a C, |h a C| ≤ 1) :
    ∃ P : Fin (nDual r) → Fin m,
      ∑ a : Fin S, ∑ T with T ⊆ cutJ r m P ∧ r < #T, fourierCoeff (h a) T ^ 2 ≤
        (S : ℝ) / (m : ℝ) ^ (r + 1) := by
  have hr_le : r + 1 ≤ nDual r := by
    have := Nat.lt_two_pow_self (n := r + 2)
    simp only [nDual]
    omega
  have hsum_P : ∑ P : Fin (nDual r) → Fin m,
      ∑ a : Fin S, ∑ T with T ⊆ cutJ r m P ∧ r < #T, fourierCoeff (h a) T ^ 2 ≤
      ∑ _ : Fin (nDual r) → Fin m, ((S : ℝ) / (m : ℝ) ^ (r + 1)) := by
    have hcardP : ∑ _ : Fin (nDual r) → Fin m, ((S : ℝ) / (m : ℝ) ^ (r + 1)) =
        (S : ℝ) * (m : ℝ) ^ (nDual r - (r + 1)) := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      conv_lhs => rw [(Nat.sub_add_cancel hr_le).symm, pow_add]
      field_simp
    rw [hcardP]
    calc ∑ P : Fin (nDual r) → Fin m,
          ∑ a : Fin S, ∑ T with T ⊆ cutJ r m P ∧ r < #T, fourierCoeff (h a) T ^ 2
        = ∑ a : Fin S, ∑ T with r < #T,
            (#(univ.filter fun P : Fin (nDual r) → Fin m => T ⊆ cutJ r m P) : ℝ) *
              fourierCoeff (h a) T ^ 2 := by
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          simp_rw [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun T _ => ?_
          by_cases hT : r < #T <;> simp [hT, ← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ a : Fin S, ∑ T with r < #T,
            ((m ^ (nDual r - (r + 1)) : ℕ) : ℝ) * fourierCoeff (h a) T ^ 2 :=
          sum_le_sum fun a _ => sum_le_sum fun T hT =>
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast card_goodP_le hm (mem_filter.1 hT).2) (sq_nonneg _)
      _ = ((m ^ (nDual r - (r + 1)) : ℕ) : ℝ) *
            ∑ a : Fin S, ∑ T with r < #T, fourierCoeff (h a) T ^ 2 := by simp_rw [← mul_sum]
      _ ≤ ((m ^ (nDual r - (r + 1)) : ℕ) : ℝ) * (S : ℝ) := by
          gcongr
          simpa using sum_le_sum fun a (_ : a ∈ univ) =>
            sum_fourierCoeff_sq_le_one_of_abs_le_one (hb a) (univ.filter (r < ·.card))
      _ = (S : ℝ) * (m : ℝ) ^ (nDual r - (r + 1)) := by
          push_cast
          ring
  have : Nonempty (Fin (nDual r) → Fin m) := ⟨fun _ => ⟨0, hm⟩⟩
  obtain ⟨P, -, hP⟩ := exists_le_of_sum_le univ_nonempty hsum_P
  exact ⟨P, hP⟩

/-! ### Telescoping cut-vector argument and finite lower bound -/

private noncomputable def cutReach {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (N' : MonotoneSwitchingNetwork (N * N)) (a : Fin N'.size)
    (C : (Fin (nDual r) × Fin m) → Bool) : ℝ :=
  if reachIn (N'.undirAdj (cutBit hN C)) N'.size N'.start a then 1 else 0

private noncomputable def cutAvg {r m N : ℕ} (hN : 2 + nDual r * m ≤ N)
    (P : Fin (nDual r) → Fin m) (N' : MonotoneSwitchingNetwork (N * N)) (a : Fin N'.size)
    (C : (Fin (nDual r) × Fin m) → Bool) : ℝ :=
  𝔼 z, cutReach hN N' a ((cutJ r m P).piecewise C z)

private theorem sum_telescoping_path {S : ℕ} (u : Fin S → ℝ) :
    ∀ (M : ℕ) (f : Fin (M + 1) → Fin S),
      ∑ q : Fin M, (u (f q.castSucc) - u (f q.succ)) = u (f 0) - u (f (Fin.last M))
  | 0, _ => by simp
  | M + 1, f => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc]
    rw [sum_telescoping_path u M (fun j => f j.castSucc)]
    exact sub_add_sub_cancel _ _ _

private theorem reachIn_eq_of_undirAdj {n : ℕ} (N' : MonotoneSwitchingNetwork n)
    (x : BitString n) {a b : Fin N'.size} (hab : N'.undirAdj x a b) :
    reachIn (N'.undirAdj x) N'.size N'.start a ↔
      reachIn (N'.undirAdj x) N'.size N'.start b := by
  have hsym := N'.undirAdj_symm x hab
  grind

private theorem dualEdgeInd_evalOnP_eq_one_of_cutColor {r m N : ℕ}
    {hN : 2 + nDual r * m ≤ N} (P : Fin (nDual r) → Fin m)
    (C' : (Fin (nDual r) × Fin m) → Bool) (i : Fin (nDual r + 1))
    (hu : cutColor hN C' (pathNode hN P i.castSucc) = false)
    (hv : cutColor hN C' (pathNode hN P i.succ) = true) :
    dualEdgeInd r i (evalOnP P C') = 1 := by
  by_cases hi0 : i.val = 0
  · have his : i.succ = ⟨0 + 1, by grind⟩ := Fin.ext (by simp [hi0])
    have : C' (⟨0, by grind⟩, P ⟨0, by grind⟩) = true := by grind
    grind [evalOnP]
  · by_cases hilast : i.val = nDual r
    · have hic : i.castSucc = ⟨(nDual r - 1) + 1, by grind⟩ := Fin.ext (by grind)
      have : C' (⟨nDual r - 1, by grind⟩, P ⟨nDual r - 1, by grind⟩) = false := by grind
      grind [evalOnP]
    · have hi2 : i.val < nDual r := by omega
      have hic : i.castSucc = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by grind)
      have his : i.succ = ⟨i.val + 1, by omega⟩ := Fin.ext rfl
      have : C' (⟨i.val - 1, by omega⟩, P ⟨i.val - 1, by omega⟩) = false := by grind
      have : C' (⟨i.val, hi2⟩, P ⟨i.val, hi2⟩) = true := by grind
      grind [evalOnP]

private theorem telescoping_edge_factor {r m N : ℕ} {hN : 2 + nDual r * m ≤ N}
    (P : Fin (nDual r) → Fin m) (N' : MonotoneSwitchingNetwork (N * N))
    {u v : Fin N'.size} (hadjP : N'.undirAdj (pathBit hN P) u v) :
    (𝔼 C, (cutAvg hN P N' u C - cutAvg hN P N' v C) * dualWitness r (evalOnP P C)) = 0 ∨
      ∃ i : Fin (nDual r + 1), ∀ C,
        cutAvg hN P N' u C - cutAvg hN P N' v C =
          (cutAvg hN P N' u C - cutAvg hN P N' v C) * dualEdgeInd r i (evalOnP P C) := by
  classical
  rcases hadjP with ⟨e, he, huv, ha⟩
  cases hlab : e.label with
  | none =>
    left
    have heq (C : (Fin (nDual r) × Fin m) → Bool) : cutReach hN N' u C = cutReach hN N' v C := by
      simp only [cutReach, reachIn_eq_of_undirAdj N' (cutBit hN C)
        ⟨e, he, huv, by simp [MonotoneSwitchingEdge.active, hlab]⟩]
    simp [cutAvg, heq]
  | some idx =>
    have hidx : pathBit hN P idx = true := by simpa [MonotoneSwitchingEdge.active, hlab] using ha
    obtain ⟨i, h1, h2⟩ : ∃ i : Fin (nDual r + 1),
        (finProdFinEquiv.symm idx).1 = pathNode hN P i.castSucc ∧
        (finProdFinEquiv.symm idx).2 = pathNode hN P i.succ := by simpa [pathBit] using hidx
    right
    refine ⟨i, fun C => ?_⟩
    have hpt (C' : (Fin (nDual r) × Fin m) → Bool) :
        cutReach hN N' u C' - cutReach hN N' v C' =
          (cutReach hN N' u C' - cutReach hN N' v C') * dualEdgeInd r i (evalOnP P C') := by
      by_cases hact : cutBit hN C' idx = true
      · have hadj : N'.undirAdj (cutBit hN C') u v :=
          ⟨e, he, huv, by simpa [MonotoneSwitchingEdge.active, hlab] using hact⟩
        simp [cutReach, reachIn_eq_of_undirAdj N' (cutBit hN C') hadj]
      · have hfalse : cutBit hN C' idx = false := Bool.eq_false_iff.2 hact
        simp only [cutBit, h1, h2, decide_eq_false_iff_not, not_or, Bool.not_eq_true,
          Bool.not_eq_false] at hfalse
        rw [dualEdgeInd_evalOnP_eq_one_of_cutColor P C' i hfalse.1 hfalse.2, mul_one]
    simp only [cutAvg, ← expect_sub_distrib]
    rw [mul_comm _ (dualEdgeInd r i (evalOnP P C)), mul_expect]
    refine expect_congr rfl fun z _ => ?_
    rw [mul_comm]
    simpa [evalOnP_piecewise] using hpt ((cutJ r m P).piecewise C z)

private theorem expect_telescoping_step_sq_le {r m N : ℕ} (hm : 1 ≤ m) {hN : 2 + nDual r * m ≤ N}
    (P : Fin (nDual r) → Fin m) (N' : MonotoneSwitchingNetwork (N * N)) (u v : Fin N'.size)
    (i : Fin (nDual r + 1))
    (hstep : ∀ C, cutAvg hN P N' u C - cutAvg hN P N' v C =
      (cutAvg hN P N' u C - cutAvg hN P N' v C) * dualEdgeInd r i (evalOnP P C)) :
    (𝔼 C, (cutAvg hN P N' u C - cutAvg hN P N' v C) * dualWitness r (evalOnP P C)) ^ 2 ≤
      (2 * 𝔼 C, hHighPart r (cutReach hN N' u) (cutJ r m P) C ^ 2 +
       2 * 𝔼 C, hHighPart r (cutReach hN N' v) (cutJ r m P) C ^ 2) *
        (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 2) := by
  let L a C := hLowPart r (cutReach hN N' a) (cutJ r m P) C
  let H a C := hHighPart r (cutReach hN N' a) (cutJ r m P) C
  have hT_high : 𝔼 C, (cutAvg hN P N' u C - cutAvg hN P N' v C) * dualWitness r (evalOnP P C) =
      𝔼 C, (H u C - H v C) * (dualEdgeInd r i (evalOnP P C) * dualWitness r (evalOnP P C)) := by
    have hstep' (C : (Fin (nDual r) × Fin m) → Bool) :
        (cutAvg hN P N' u C - cutAvg hN P N' v C) * dualWitness r (evalOnP P C) =
        ((L u C - L v C) + (H u C - H v C)) *
          (dualEdgeInd r i (evalOnP P C) * dualWitness r (evalOnP P C)) := by
      conv_lhs => rw [hstep C]
      simp only [L, H, cutAvg, expect_piecewise_eq_hLow_add_hHigh r]
      ring
    simp_rw [hstep', add_mul, sub_mul, expect_add_distrib, expect_sub_distrib, L,
      expect_hLowPart_mul_dualEdgeInd_mul_dualWitness hm]
    ring
  rw [hT_high]
  refine (Finset.expect_mul_sq_le_sq_mul_sq univ _ _).trans
    (mul_le_mul ?_ ?_ (expect_nonneg fun _ _ => sq_nonneg _) (by positivity))
  · calc 𝔼 C, (H u C - H v C) ^ 2
        ≤ 𝔼 C, (2 * H u C ^ 2 + 2 * H v C ^ 2) :=
          expect_le_expect fun C _ => by nlinarith [sq_nonneg (H u C + H v C)]
      _ = _ := by simp only [H, expect_add_distrib, ← mul_expect]
  · calc 𝔼 C, (dualEdgeInd r i (evalOnP P C) * dualWitness r (evalOnP P C)) ^ 2
        ≤ 𝔼 C, dualWitness r (evalOnP P C) ^ 2 :=
          expect_le_expect fun C _ => by
            rw [mul_pow]
            exact (mul_le_mul_of_nonneg_right (dualEdgeInd_sq_le_one r i _)
              (sq_nonneg _)).trans_eq (one_mul _)
      _ = 𝔼 x, dualWitness r x ^ 2 := expect_evalOnP hm P fun x => dualWitness r x ^ 2
      _ ≤ (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 2) := expect_dualWitness_sq_le r

private theorem pow_le_sq_size_mul_two_pow_of_undir {r m N : ℕ} (hm : 1 ≤ m)
    (hN : 2 + nDual r * m ≤ N) {f : BooleanFunction (N * N)}
    (hpath : ∀ P : Fin (nDual r) → Fin m, f (pathBit hN P) = true)
    (hcut : ∀ C : (Fin (nDual r) × Fin m) → Bool, f (cutBit hN C) = false)
    (N' : MonotoneSwitchingNetwork (N * N)) (hN' : N'.UndirComputes f) :
    m ^ (r + 1) ≤ N'.size ^ 2 * 2 ^ (3 * (r + 2) ^ 2 + 4) := by
  classical
  obtain ⟨P, hP⟩ := exists_good_P hm (cutReach hN N') fun a C => by
    dsimp only [cutReach]
    split_ifs <;> norm_num
  obtain ⟨M, fp, hfp_inj, hfp0, hfpl, hfp_step, -⟩ := exists_injective_reachIn_of_reflTransGen
    ((N'.evalUndir_eq_true _).1 ((hN' (pathBit hN P)).trans (hpath P)))
  have htarget (C' : (Fin (nDual r) × Fin m) → Bool) :
      ¬ reachIn (N'.undirAdj (cutBit hN C')) N'.size N'.start N'.target := fun hr =>
    Bool.false_ne_true
      (((hcut C').symm.trans (hN' _).symm).trans
        ((N'.evalUndir_eq_true _).2 (reachIn_imp_reflTransGen hr)))
  let T : Fin M → ℝ := fun q =>
    𝔼 C, (cutAvg hN P N' (fp q.castSucc) C - cutAvg hN P N' (fp q.succ) C) *
      dualWitness r (evalOnP P C)
  have hsum_T : ∑ q : Fin M, T q = 1 := by
    rw [← expect_sum_comm]
    have htel (C : (Fin (nDual r) × Fin m) → Bool) :
        ∑ q : Fin M, (cutAvg hN P N' (fp q.castSucc) C - cutAvg hN P N' (fp q.succ) C) *
          dualWitness r (evalOnP P C) = dualWitness r (evalOnP P C) := by
      rw [← sum_mul, sum_telescoping_path (fun a => cutAvg hN P N' a C) M fp, hfp0, hfpl]
      simp [cutAvg, cutReach, htarget]
    simp_rw [htel]
    rw [expect_evalOnP hm P (dualWitness r), expect_dualWitness_eq_one]
  let F_high : Fin N'.size → ℝ := fun a => 𝔼 C, hHighPart r (cutReach hN N' a) (cutJ r m P) C ^ 2
  have hF_nn (a : Fin N'.size) : 0 ≤ F_high a := expect_nonneg fun _ _ => sq_nonneg _
  have hT_sq (q : Fin M) : T q ^ 2 ≤
      (2 * F_high (fp q.castSucc) + 2 * F_high (fp q.succ)) *
        (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 2) := by
    rcases telescoping_edge_factor P N' (hfp_step q) with h0 | ⟨i, hstep⟩
    · rw [show T q = 0 from h0, zero_pow two_ne_zero]
      exact mul_nonneg (by linarith [hF_nn (fp q.castSucc), hF_nn (fp q.succ)]) (by positivity)
    · exact expect_telescoping_step_sq_le hm P N' _ _ i hstep
  have hsum_high_inj {ι' : Fin M → Fin N'.size} (hinj : Function.Injective ι') :
      ∑ q : Fin M, F_high (ι' q) ≤ ∑ a : Fin N'.size, F_high a :=
    (sum_image fun _ _ _ _ h => hinj h).symm.trans_le
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => hF_nn a)
  have hM_le : M ≤ N'.size :=
    Nat.le_of_succ_le (by simpa using Fintype.card_le_of_injective fp hfp_inj)
  have hone : (1 : ℝ) ≤ (N'.size : ℝ) ^ 2 * (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 4) / (m : ℝ) ^ (r + 1) :=
    calc (1 : ℝ) ≤ (M : ℝ) * ∑ q : Fin M, T q ^ 2 := by
          simpa [hsum_T] using sq_sum_le_card_mul_sum_sq (s := univ) (f := T)
      _ ≤ (N'.size : ℝ) * (∑ q : Fin M, (2 * F_high (fp q.castSucc) + 2 * F_high (fp q.succ)) *
            (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 2)) :=
          mul_le_mul (by exact_mod_cast hM_le) (sum_le_sum fun q _ => hT_sq q)
            (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
      _ = (N'.size : ℝ) * ((2 * ∑ q : Fin M, F_high (fp q.castSucc) +
            2 * ∑ q : Fin M, F_high (fp q.succ)) * (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 2)) := by
          rw [← sum_mul, sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ (N'.size : ℝ) * ((4 * ((N'.size : ℝ) / (m : ℝ) ^ (r + 1))) *
            (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 2)) := by
          gcongr
          have hhigh_P : ∑ a : Fin N'.size, F_high a ≤ (N'.size : ℝ) / (m : ℝ) ^ (r + 1) := by
            simpa only [F_high, expect_hHighPart_sq] using hP
          have hcast : ∑ q : Fin M, F_high (fp q.castSucc) ≤ ∑ a : Fin N'.size, F_high a :=
            hsum_high_inj (hfp_inj.comp (Fin.castSucc_injective M))
          have hsucc : ∑ q : Fin M, F_high (fp q.succ) ≤ ∑ a : Fin N'.size, F_high a :=
            hsum_high_inj (hfp_inj.comp (Fin.succ_injective M))
          linarith
      _ = (N'.size : ℝ) ^ 2 * (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 4) / (m : ℝ) ^ (r + 1) := by
          rw [show (3 * (r + 2) ^ 2 + 4 : ℕ) = (3 * (r + 2) ^ 2 + 2) + 2 from rfl, pow_add]
          ring
  exact_mod_cast (le_div_iff₀ (by positivity)).1 hone |>.trans_eq' (one_mul _)

/-- **Finite-parameter undirected switching network lower bound for bounded-distance directed
connectivity** [Potechin2017] (`arXiv:0911.0664v7`, Section 5, Lemma 5.7, Corollary 5.10, and
Theorem 5.1 / Corollary 3.34, preprint pp. 39:28--39:31; finite distance-`k` form corresponding to
Theorem 1.13(1), preprint p. 39:6).

Source mapping: [Potechin2017] (Definition 1.9 and Definition 1.10, preprint p. 39:6) bounds the
smallest sound undirected monotone switching network accepting `P_{n,l}` (`n = |V(G) \ {s, t}|`
internal vertices, path length `l ≥ 2`), measured by vertex count `|V(G')|`. Here `N` is the
total vertex count (with `s = 0` and `t = N - 1`), `dirDistStConnectivity N k` is the total
`≤ k`-step reachability function on all `N * N` inputs (`l = k`), `N'` may also use always-active
`none` rectifier edges, and the explicit recursive dual witness gives
`m ^ (r + 1) ≤ N'.size ^ 2 * 2 ^ (3 * (r + 2) ^ 2 + 4)` for `nDual r = 2 ^ (r + 2) - 2` layers
of size `m` (`hN : 2 + nDual r * m ≤ N`) and `k ≥ nDual r + 1`. -/
theorem pow_le_size_undir_dirDistStConnectivity {r m N k : ℕ}
    (hN : 2 + (2 ^ (r + 2) - 2) * m ≤ N) (hk : 2 ^ (r + 2) - 1 ≤ k)
    {N' : MonotoneSwitchingNetwork (N * N)}
    (hN' : N'.UndirComputes (dirDistStConnectivity N k)) :
    m ^ (r + 1) ≤ N'.size ^ 2 * 2 ^ (3 * (r + 2) ^ 2 + 4) := by
  by_cases hzero : m = 0
  · simp [hzero]
  have hkd : nDual r + 1 ≤ k := by grind [nDual]
  exact pow_le_sq_size_mul_two_pow_of_undir (by omega) hN
    (fun P => dirDistStConnectivity_pathBit hN hkd P)
    (fun C => dirDistStConnectivity_cutBit hN C) N' hN'

/-! ### Asymptotic `N ^ Ω(log k)` / `N ^ Ω(log N)` bounds and `mL ⊊ mNL` -/

private theorem le_pow_succ_mul_div_sub_two {d N : ℕ} (hd4 : 4 ≤ 2 ^ d)
    (hm1 : 1 ≤ (N - 2) / (2 ^ d - 2)) :
    N ≤ 2 ^ (d + 1) * ((N - 2) / (2 ^ d - 2)) := by
  let m := (N - 2) / (2 ^ d - 2)
  have hlt := Nat.lt_div_mul_add (by omega : 0 < 2 ^ d - 2) (a := N - 2)
  have hlin : (m + 1) * (2 ^ d - 2) + 2 * (m + 1) = (m + 1) * 2 ^ d := by
    zify [show 2 ≤ 2 ^ d by omega]
    ring
  have hfac : m * (2 ^ d - 2) + (2 ^ d - 2) = (m + 1) * (2 ^ d - 2) := by ring
  calc N ≤ (m + 1) * 2 ^ d := by
        dsimp only [m] at hlt hlin hfac ⊢
        omega
    _ ≤ (2 * m) * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ (d + 1) * m := by
        rw [pow_succ']
        ring

private theorem min_le_two_pow_thirty_mul {N k : ℕ} (hN45 : 2 ^ 45 ≤ N) (hk : 3 ≤ k) :
    min k N ≤ 2 ^ (30 * (min (Nat.log 2 (k + 1)) (Nat.log 2 N / 15) - 1)) := by
  have hNpos : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos 45) hN45
  have hlogN : 45 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide) hNpos.ne').2 hN45
  have hlogk : 2 ≤ Nat.log 2 (k + 1) :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (by omega)
  rcases min_choice (Nat.log 2 (k + 1)) (Nat.log 2 N / 15) with hd | hd <;> rw [hd]
  · have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k + 1)
    exact (min_le_left k N).trans
      ((by omega : k ≤ 2 ^ (Nat.log 2 (k + 1) + 1)).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
  · have hN_lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have hdiv := Nat.lt_div_mul_add (by decide : 0 < 15) (a := Nat.log 2 N)
    exact (min_le_right k N).trans (hN_lt.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem pow_le_quart_size_of_dist {N k : ℕ} (hN45 : 2 ^ 45 ≤ N) (hk : 3 ≤ k)
    {N' : MonotoneSwitchingNetwork (N * N)}
    (hN' : N'.UndirComputes (dirDistStConnectivity N k)) :
    N ^ (min (Nat.log 2 (k + 1)) (Nat.log 2 N / 15) - 1) ≤ N'.size ^ 4 := by
  set d := min (Nat.log 2 (k + 1)) (Nat.log 2 N / 15)
  have hNpos : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos 45) hN45
  have hlogN45 : 45 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide) hNpos.ne').2 hN45
  have hd2 : 2 ≤ d :=
    le_min ((Nat.le_log_iff_pow_le (by decide) (by omega)).2 (by omega)) (by omega)
  have hd4 : 4 ≤ 2 ^ d := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hd2)
  have hpowN : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 hNpos.ne'
  have h15d : 15 * d ≤ Nat.log 2 N := by
    have := min_le_right (Nat.log 2 (k + 1)) (Nat.log 2 N / 15)
    omega
  set m := (N - 2) / (2 ^ d - 2)
  have hm1 : 1 ≤ m := Nat.div_pos (by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show d ≤ Nat.log 2 N by omega)
    omega) (by omega)
  have hlb : m ^ (d - 1) ≤ N'.size ^ 2 * 2 ^ (3 * d ^ 2 + 4) := by
    have hN2 : 2 + (2 ^ (d - 2 + 2) - 2) * m ≤ N := by
      have := Nat.mul_div_le (N - 2) (2 ^ d - 2)
      rw [Nat.sub_add_cancel hd2]
      dsimp only [m]
      omega
    have hk_b : 2 ^ (d - 2 + 2) - 1 ≤ k := by
      have hpowk : 2 ^ d ≤ k + 1 := (Nat.pow_le_pow_right (by decide) (min_le_left _ _)).trans
        (Nat.pow_log_le_self 2 (by omega))
      rw [Nat.sub_add_cancel hd2]
      omega
    simpa only [show d - 2 + 1 = d - 1 by omega, Nat.sub_add_cancel hd2] using
      pow_le_size_undir_dirDistStConnectivity hN2 hk_b hN'
  have hexp : 2 * ((d + 1) * (d - 1) + 3 * d ^ 2 + 4) ≤ Nat.log 2 N * (d - 1) := by
    rcases eq_or_lt_of_le hd2 with hd_eq | hd3
    · rw [← hd_eq]
      omega
    · refine le_trans ?_ (Nat.mul_le_mul_right (d - 1) h15d)
      zify [show 1 ≤ d by omega]
      nlinarith [show (3 : ℤ) ≤ d by exact_mod_cast hd3]
  exact Nat.le_of_mul_le_mul_right (
    calc N ^ (d - 1) * N ^ (d - 1) = (N ^ (d - 1)) ^ 2 := (sq _).symm
      _ ≤ ((2 ^ (d + 1) * m) ^ (d - 1)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left (le_pow_succ_mul_div_sub_two hd4 hm1) _) 2
      _ = (2 ^ ((d + 1) * (d - 1)) * m ^ (d - 1)) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ (2 ^ ((d + 1) * (d - 1)) * (N'.size ^ 2 * 2 ^ (3 * d ^ 2 + 4))) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hlb) 2
      _ = N'.size ^ 4 * 2 ^ (2 * ((d + 1) * (d - 1) + 3 * d ^ 2 + 4)) := by
          rw [mul_left_comm, ← pow_add, ← add_assoc, mul_pow, ← pow_mul, ← pow_mul]
          ring
      _ ≤ N'.size ^ 4 * 2 ^ (Nat.log 2 N * (d - 1)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp)
      _ ≤ N'.size ^ 4 * N ^ (d - 1) := by
          rw [pow_mul]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpowN _)) (pow_pos hNpos _)

/-- **Unconditional `N ^ Ω(log k)` undirected monotone switching network size lower bound for
distance-`k` directed `s-t` connectivity** [Potechin2010], [Potechin2017] (`arXiv:0911.0664v7`,
Section 1, Theorem 1.13(1), preprint p. 39:6; Section 5, Theorem 5.1, preprint p. 39:28).

Source mapping: [Potechin2017] Theorem 1.13(1) proves
`(1/2) * (n / (64 * (l - 1) ^ 2)) ^ (⌈lg l⌉ / 2) ≤ m(P_{n,l}) ≤ m(P_{n,≤l})` for `n ≥ 1`, `l ≥ 2`.
Here `N` includes `s = 0` and `t = N - 1`, `dirDistStConnectivity N k` replaces the promise
`P_{n,l}` by the total `≤ k`-step reachability function on `N * N` inputs (`k ≥ 3`), `N'` is any
undirected `MonotoneSwitchingNetwork (N * N)` (allowing `none` rectifier edges) with vertex count
`N'.size = |V(G')|`, and for `N ≥ N₀ = 2 ^ 45` the explicit constant `c = 1 / (120 * Real.log 2)`
gives `(N : ℝ) ^ (c * Real.log ((min k N : ℕ) : ℝ)) ≤ (N'.size : ℝ)`. -/
theorem rpow_log_le_size_undir_dirDistStConnectivity :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N k : ℕ, N₀ ≤ N → 3 ≤ k →
      ∀ N' : MonotoneSwitchingNetwork (N * N),
        N'.UndirComputes (dirDistStConnectivity N k) →
        (N : ℝ) ^ (c * Real.log ((min k N : ℕ) : ℝ)) ≤ (N'.size : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / (120 * Real.log 2), by positivity, 2 ^ 45, fun N k hN hk N' hN' => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos 45) hN
  set e := min (Nat.log 2 (k + 1)) (Nat.log 2 N / 15) - 1
  have hexp : (1 / (120 * Real.log 2)) * Real.log ((min k N : ℕ) : ℝ) ≤ (e : ℝ) / 4 :=
    calc (1 / (120 * Real.log 2)) * Real.log ((min k N : ℕ) : ℝ)
        ≤ (1 / (120 * Real.log 2)) * Real.log ((2 : ℝ) ^ (30 * e)) :=
          mul_le_mul_of_nonneg_left
            (Real.log_le_log (by exact_mod_cast le_min (by omega : 1 ≤ k) hNpos)
              (by exact_mod_cast min_le_two_pow_thirty_mul hN hk)) (by positivity)
      _ = (e : ℝ) / 4 := by
          rw [Real.log_pow]
          push_cast
          field_simp
          ring
  calc (N : ℝ) ^ ((1 / (120 * Real.log 2)) * Real.log ((min k N : ℕ) : ℝ))
      ≤ (N : ℝ) ^ ((e : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hNpos) hexp
    _ = ((N : ℝ) ^ e) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast (N : ℝ) e, ← Real.rpow_mul (Nat.cast_nonneg _), div_eq_mul_inv]
        ring_nf
    _ ≤ ((N'.size : ℝ) ^ 4) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast pow_le_quart_size_of_dist hN hk hN') (by norm_num)
    _ = (N'.size : ℝ) := by
        rw [← Real.rpow_natCast (N'.size : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num

/-- **Unconditional `N ^ Ω(log N)` undirected monotone switching network size lower bound for
directed `s-t` connectivity** [Potechin2010], [Potechin2017] (`arXiv:0911.0664v7`, Section 1,
Corollary 1.12 and Theorem 1.13(2), preprint p. 39:6; Section 5, Theorem 5.1, preprint p. 39:28).

Source mapping: [Potechin2017] Theorem 1.13(2) establishes
`(1/2) * n ^ (lg n / 16 - 3/4) ≤ m(P_n)` for undirected monotone switching networks solving
directed connectivity on `n = |V(G) \ {s, t}|` vertices. Here `dirStConnectivity N`
(`= dirDistStConnectivity N N`) is the total directed `s-t` connectivity predicate from `0` to
`N - 1` on `N * N` inputs, `N'` is any undirected `MonotoneSwitchingNetwork (N * N)` (allowing
`none` rectifier edges) with vertex-count size `N'.size`, and for `N ≥ 2 ^ 45` with
`c = 1 / (120 * Real.log 2) > 0` we obtain `(N : ℝ) ^ (c * Real.log (N : ℝ)) ≤ (N'.size : ℝ)`. -/
theorem rpow_log_le_size_undir_dirStConnectivity :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ N' : MonotoneSwitchingNetwork (N * N),
        N'.UndirComputes (dirStConnectivity N) →
        (N : ℝ) ^ (c * Real.log (N : ℝ)) ≤ (N'.size : ℝ) := by
  obtain ⟨c, hc, N₀, hN₀⟩ := rpow_log_le_size_undir_dirDistStConnectivity
  refine ⟨c, hc, max N₀ 3, fun N hN N' hN' => ?_⟩
  have h := hN₀ N N (le_trans (le_max_left _ _) hN) (le_trans (le_max_right _ _) hN) N'
    (by rwa [dirDistStConnectivity_self])
  simpa [min_self] using h

/-- **`dirStConnBitsLang ∉ MonotoneL`**: no family of polynomially sized undirected monotone
switching networks decides directed `s-t` connectivity [Potechin2010], [Potechin2017]
(`arXiv:0911.0664v7`, Section 1, Remark 1.1 and Theorem 1.13(2), preprint pp. 39:2--39:3, 39:6).

Source mapping: specializes `rpow_log_le_size_undir_dirStConnectivity` to square slice lengths
`len = N * N` (`N ≥ 1`) of `dirStConnBitsLang`, ruling out membership in non-uniform `MonotoneL`
(polynomial vertex-count undirected monotone switching network families, matching the switching-
network definition of non-uniform monotone-`L` in [Potechin2017] Remark 1.1). -/
theorem dirStConnBitsLang_notMem_MonotoneL : dirStConnBitsLang ∉ MonotoneL := by
  rintro ⟨s, hs, hN⟩
  obtain ⟨A, B, hAB⟩ := polynomiallyBounded_iff_le.1 hs
  obtain ⟨c, hc, N₀, hN₀⟩ := rpow_log_le_size_undir_dirStConnectivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℕ := Nat.ceil ((2 * B + 1 : ℝ) / (c * Real.log 2))
  let N : ℕ := max N₀ (max (2 ^ K) (A * 2 ^ B + 2))
  have hN_geK : 2 ^ K ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN_geA : A * 2 ^ B + 2 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hN1 : 1 ≤ N := by omega
  obtain ⟨N', hN'c, hN's⟩ := hN (N * N)
  have hlb := hN₀ N (le_max_left _ _) N' fun x => by
    simpa only [slice_dirStConnBitsLang_sq] using hN'c x
  have hub_real : (N'.size : ℝ) < (N : ℝ) ^ (2 * B + 1 : ℕ) := by
    exact_mod_cast (calc N'.size ≤ s (N * N) := hN's
      _ ≤ A * (N * N + 1) ^ B := hAB (N * N)
      _ ≤ A * (2 * N ^ 2) ^ B :=
          Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by nlinarith [Nat.mul_pos hN1 hN1]) B)
      _ = A * 2 ^ B * N ^ (2 * B) := by rw [mul_pow, ← pow_mul, mul_assoc]
      _ < N * N ^ (2 * B) := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hN1 (2 * B))
      _ = N ^ (2 * B + 1) := (pow_succ' N (2 * B)).symm)
  have hexp_ge : ((2 * B + 1 : ℕ) : ℝ) ≤ c * Real.log (N : ℝ) :=
    calc ((2 * B + 1 : ℕ) : ℝ) = c * (((2 * B + 1 : ℕ) : ℝ) / (c * Real.log 2) * Real.log 2) := by
          field_simp
      _ ≤ c * ((K : ℝ) * Real.log 2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by simpa [K] using Nat.le_ceil _) hlog2_pos.le) hc.le
      _ ≤ c * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left (by
          have h1 : Real.log ((2 : ℝ) ^ K) ≤ Real.log (N : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hN_geK)
          rwa [Real.log_pow] at h1) hc.le
  have hpow_cmp : (N : ℝ) ^ (2 * B + 1 : ℕ) ≤ (N : ℝ) ^ (c * Real.log (N : ℝ)) := by
    rw [← Real.rpow_natCast (N : ℝ) (2 * B + 1)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hexp_ge
  linarith

/-- **Unconditional separation `mL ⊊ mNL`** [Potechin2010], [Potechin2017] (`arXiv:0911.0664v7`,
Section 1, Remark 1.1 and Theorem 1.13(2), preprint pp. 39:2--39:3, 39:6): undirected polynomial-
size monotone switching networks are strictly weaker than directed polynomial-size monotone
switching networks (`MonotoneL ⊂ MonotoneNL`).

Source mapping: pairs the vertex-preserving edge-doubling inclusion `MonotoneL_subset_MonotoneNL`
(`toDir`) with the witnessing slice language `dirStConnBitsLang` (`dirStConnBitsLang_mem_MonotoneNL`
via `dirStConnSwitchingNetwork` of size `≤ N + 2`, versus `dirStConnBitsLang_notMem_MonotoneL`).
As noted in [Potechin2017] Remark 1.1, this separates the non-uniform polynomial switching-network
definitions of `mL` and `mNL`. -/
theorem MonotoneL_ssubset_MonotoneNL : MonotoneL ⊂ MonotoneNL :=
  Set.ssubset_iff_subset_ne.2 ⟨MonotoneL_subset_MonotoneNL, fun heq =>
    dirStConnBitsLang_notMem_MonotoneL (heq ▸ dirStConnBitsLang_mem_MonotoneNL)⟩

end Cslib.Circuits.Monotone
