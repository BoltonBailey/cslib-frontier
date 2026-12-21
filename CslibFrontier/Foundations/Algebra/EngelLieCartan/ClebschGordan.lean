/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.EngelLieCartan.Sl2Basic
public import Mathlib.Data.Fintype.Prod

import Mathlib.Tactic.Ring

/-!
# Tensor Products of `sl_2(K)`-Representations and Clebsch–Gordan Decomposition

This module constructs the Leibniz tensor product `V(m) ⊗ V(n)` of standard irreducible
`sl_2(K)`-representations and proves the full Clebsch–Gordan decomposition
`V(m) ⊗ V(n) ≅ ⨁_{j = 0}^{min m n} V(m + n - 2 j)` over every characteristic-zero field `K`.

## Main results

* `Cslib.Algebra.LieAndSl2.sl2_clebsch_gordan_decomposition`: constructs the Leibniz tensor
  representation `V(m) ⊗ V(n)` together with its explicit direct-sum decomposition into
  subrepresentations `S j ≅ sl2StdRep K (m + n - 2 j)` for `j ∈ Fin (min m n + 1)`.

## Implementation notes

* For each `j ≤ min m n`, comparing the dimensions `j + 1` and `j` of the weight spaces at
  `m + n - 2 j` and `m + n - 2 j + 2` yields a nonzero highest-weight vector generating a copy of
  `V(m + n - 2 j)`.
* Independence of the summands `S j` follows immediately from distinctness of their Casimir
  eigenvalues `(m + n - 2 j)(m + n - 2 j + 2)` via `sl2Casimir_eq_smul_of_stdRep_equiv` and
  `Module.End.eigenspaces_iSupIndep`, and equality with `⊤` follows by summing dimensions.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.LieAndSl2

open scoped BigOperators

universe u v

/-! ### Left/right tensor operators and `sl2TensorStdRep` -/

section TensorOps

variable {K : Type u} [Field K]

private def sl2TensorLeft {m n : ℕ} (A : Module.End K (Fin (m + 1) → K)) :
    Module.End K (Fin (m + 1) × Fin (n + 1) → K) where
  toFun f p := A (fun a => f (a, p.snd)) p.fst
  map_add' f g := funext fun p =>
    congrFun (A.map_add (fun a => f (a, p.snd)) (fun a => g (a, p.snd))) p.fst
  map_smul' c f := funext fun p => congrFun (A.map_smul c (fun a => f (a, p.snd))) p.fst

private def sl2TensorRight {m n : ℕ} (B : Module.End K (Fin (n + 1) → K)) :
    Module.End K (Fin (m + 1) × Fin (n + 1) → K) where
  toFun f p := B (fun b => f (p.fst, b)) p.snd
  map_add' f g := funext fun p =>
    congrFun (B.map_add (fun b => f (p.fst, b)) (fun b => g (p.fst, b))) p.snd
  map_smul' c f := funext fun p => congrFun (B.map_smul c (fun b => f (p.fst, b))) p.snd

private lemma sl2TensorLeft_pure {m n : ℕ}
    (A : Module.End K (Fin (m + 1) → K)) (u : Fin (m + 1) → K) (v : Fin (n + 1) → K) :
    sl2TensorLeft (n := n) A (fun p => u p.fst * v p.snd) = fun p => A u p.fst * v p.snd := by
  ext p
  have hfun : (fun a => u a * v p.snd) = v p.snd • u := funext fun a => mul_comm _ _
  simp only [sl2TensorLeft, LinearMap.coe_mk, AddHom.coe_mk, hfun, map_smul, Pi.smul_apply,
    smul_eq_mul, mul_comm]

private lemma sl2TensorRight_pure {m n : ℕ}
    (B : Module.End K (Fin (n + 1) → K)) (u : Fin (m + 1) → K) (v : Fin (n + 1) → K) :
    sl2TensorRight (m := m) B (fun p => u p.fst * v p.snd) = fun p => u p.fst * B v p.snd :=
  funext fun p => congrFun (B.map_smul (u p.fst) v) p.snd

private lemma sl2TensorLeft_comp {m n : ℕ} (A₁ A₂ : Module.End K (Fin (m + 1) → K)) :
    sl2TensorLeft (n := n) (A₁.comp A₂) = (sl2TensorLeft A₁).comp (sl2TensorLeft A₂) :=
  LinearMap.ext fun _ => funext fun _ => rfl

private lemma sl2TensorRight_comp {m n : ℕ} (B₁ B₂ : Module.End K (Fin (n + 1) → K)) :
    sl2TensorRight (m := m) (B₁.comp B₂) = (sl2TensorRight B₁).comp (sl2TensorRight B₂) :=
  LinearMap.ext fun _ => funext fun _ => rfl

private lemma sl2TensorLeft_sub {m n : ℕ} (A₁ A₂ : Module.End K (Fin (m + 1) → K)) :
    sl2TensorLeft (n := n) (A₁ - A₂) = sl2TensorLeft A₁ - sl2TensorLeft A₂ :=
  LinearMap.ext fun _ => funext fun _ => rfl

private lemma sl2TensorRight_sub {m n : ℕ} (B₁ B₂ : Module.End K (Fin (n + 1) → K)) :
    sl2TensorRight (m := m) (B₁ - B₂) = sl2TensorRight B₁ - sl2TensorRight B₂ :=
  LinearMap.ext fun _ => funext fun _ => rfl

private lemma sl2TensorLeft_smul {m n : ℕ} (c : K) (A : Module.End K (Fin (m + 1) → K)) :
    sl2TensorLeft (n := n) (c • A) = c • sl2TensorLeft A :=
  LinearMap.ext fun _ => funext fun _ => rfl

private lemma sl2TensorRight_smul {m n : ℕ} (c : K) (B : Module.End K (Fin (n + 1) → K)) :
    sl2TensorRight (m := m) (c • B) = c • sl2TensorRight B :=
  LinearMap.ext fun _ => funext fun _ => rfl

private lemma sl2TensorLeft_comm_right {m n : ℕ}
    (A : Module.End K (Fin (m + 1) → K)) (B : Module.End K (Fin (n + 1) → K)) :
    (sl2TensorLeft (n := n) A).comp (sl2TensorRight (m := m) B) =
      (sl2TensorRight (m := m) B).comp (sl2TensorLeft (n := n) A) := by
  apply LinearMap.ext
  intro f
  have hf : f = ∑ q : Fin (m + 1) × Fin (n + 1),
      f q • (fun p : Fin (m + 1) × Fin (n + 1) =>
        (Pi.single q.fst (1 : K) : Fin (m + 1) → K) p.fst *
          (Pi.single q.snd (1 : K) : Fin (n + 1) → K) p.snd) := by
    ext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      by_cases h1 : p.fst = q.fst
      · have h2 : p.snd ≠ q.snd := fun h2 => hqp (Prod.ext h1.symm h2.symm)
        simp [Pi.single_apply, h2]
      · simp [Pi.single_apply, h1]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  rw [hf, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
    sl2TensorRight_pure, sl2TensorLeft_pure, sl2TensorLeft_pure, sl2TensorRight_pure]

private lemma sl2Tensor_comm {m n : ℕ}
    (A₁ B₁ : Module.End K (Fin (m + 1) → K))
    (A₂ B₂ : Module.End K (Fin (n + 1) → K)) :
    (sl2TensorLeft A₁ + sl2TensorRight A₂).comp (sl2TensorLeft B₁ + sl2TensorRight B₂) -
      (sl2TensorLeft B₁ + sl2TensorRight B₂).comp (sl2TensorLeft A₁ + sl2TensorRight A₂) =
      sl2TensorLeft (A₁.comp B₁ - B₁.comp A₁) + sl2TensorRight (A₂.comp B₂ - B₂.comp A₂) := by
  simp only [LinearMap.comp_add, LinearMap.add_comp, ← sl2TensorLeft_comp, ← sl2TensorRight_comp]
  rw [sl2TensorLeft_comm_right A₁ B₂, sl2TensorLeft_comm_right B₁ A₂,
    sl2TensorLeft_sub, sl2TensorRight_sub]
  abel

private lemma sl2Tensor_add_pure {m n : ℕ}
    (A : Module.End K (Fin (m + 1) → K)) (B : Module.End K (Fin (n + 1) → K))
    (u : Fin (m + 1) → K) (v : Fin (n + 1) → K) :
    (sl2TensorLeft (n := n) A + sl2TensorRight (m := m) B)
      (fun p : Fin (m + 1) × Fin (n + 1) => u p.fst * v p.snd) =
      fun p => A u p.fst * v p.snd + u p.fst * B v p.snd := by
  rw [LinearMap.add_apply, sl2TensorLeft_pure, sl2TensorRight_pure]
  rfl

private def sl2TensorStdRep (K : Type u) [Field K] (m n : ℕ) :
    Sl2Rep K (Fin (m + 1) × Fin (n + 1) → K) where
  E := sl2TensorLeft (sl2StdRep K m).E + sl2TensorRight (sl2StdRep K n).E
  F := sl2TensorLeft (sl2StdRep K m).F + sl2TensorRight (sl2StdRep K n).F
  H := sl2TensorLeft (sl2StdRep K m).H + sl2TensorRight (sl2StdRep K n).H
  comm_H_E := by
    rw [sl2Tensor_comm, (sl2StdRep K m).comm_H_E, (sl2StdRep K n).comm_H_E,
      sl2TensorLeft_smul, sl2TensorRight_smul, smul_add]
  comm_H_F := by
    rw [sl2Tensor_comm, (sl2StdRep K m).comm_H_F, (sl2StdRep K n).comm_H_F,
      sl2TensorLeft_smul, sl2TensorRight_smul, smul_add]
  comm_E_F := by
    rw [sl2Tensor_comm, (sl2StdRep K m).comm_E_F, (sl2StdRep K n).comm_E_F]

end TensorOps

/-! ### Dimension helpers and Clebsch–Gordan decomposition -/

/-- `finrank` of an independent supremum over a finite index type equals the sum of `finrank`s. -/
private lemma finrank_iSup_of_iSupIndep {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ι : Type*} [Fintype ι] (S : ι → Submodule K V) (hS : iSupIndep S) :
    Module.finrank K ↥(⨆ i : ι, S i) = ∑ i : ι, Module.finrank K (S i) := by
  classical
  have hfin : ∀ s : Finset ι,
      Module.finrank K ↥(⨆ i ∈ s, S i) = ∑ i ∈ s, Module.finrank K (S i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hsup : (⨆ i ∈ insert a s, S i) = S a ⊔ (⨆ i ∈ s, S i) := by
        simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
      have hdisj : Disjoint (S a) (⨆ i ∈ s, S i) := by
        refine Disjoint.mono_right ?_ (hS.disjoint_biSup fun h => ha h)
        exact iSup₂_mono' fun i hi => ⟨i, hi, le_rfl⟩
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ i ∈ s, S i)
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hmod
      rw [hsup, hmod, ih]
  have htop : (⨆ i ∈ (Finset.univ : Finset ι), S i) = ⨆ i : ι, S i := by simp
  rw [← htop]
  exact hfin Finset.univ

private lemma clebschGordan_dim_sum (m n : ℕ) :
    (m + 1) * (n + 1) = ∑ j : Fin (min m n + 1), (m + n - 2 * j.val + 1) := by
  have hsum : ∀ k : ℕ, k ≤ min m n →
      ∑ j : Fin (k + 1), (m + n - 2 * j.val + 1) = (k + 1) * (m + n + 1 - k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have h1 : 2 * (k + 1) ≤ m + n := by omega
      have h2 : k + 1 ≤ m + n + 1 := by omega
      have h3 : k ≤ m + n + 1 := by omega
      zify [h1, h2, h3]
      ring
  rw [hsum (min m n) le_rfl]
  by_cases hmn : m ≤ n
  · rw [min_eq_left hmn]
    have hsub : m + n + 1 - m = n + 1 := by omega
    rw [hsub]
  · rw [min_eq_right (by omega)]
    have hsub : m + n + 1 - n = m + 1 := by omega
    rw [hsub, mul_comm]

private lemma clebschGordan_weight_card (m n : ℕ) (j : Fin (min m n + 1)) :
    ((Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).filter fun p =>
      ((m : ℤ) - 2 * (p.fst.val : ℤ)) + ((n : ℤ) - 2 * (p.snd.val : ℤ)) =
        (m : ℤ) + (n : ℤ) - 2 * (j.val : ℤ)).card = j.val + 1 := by
  set P := (Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).filter fun p =>
    ((m : ℤ) - 2 * (p.fst.val : ℤ)) + ((n : ℤ) - 2 * (p.snd.val : ℤ)) =
      (m : ℤ) + (n : ℤ) - 2 * (j.val : ℤ)
  have hj_le_m : j.val ≤ m := by omega
  have hj_le_n : j.val ≤ n := by omega
  let g : Fin (j.val + 1) → Fin (m + 1) × Fin (n + 1) :=
    fun a => (⟨a.val, by omega⟩, ⟨j.val - a.val, by omega⟩)
  have hbij : P = Finset.univ.image g := by
    ext ⟨a, b⟩
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
    constructor
    · intro h
      have hab : a.val + b.val = j.val := by omega
      have hsub : j.val - a.val = b.val := by omega
      refine ⟨⟨a.val, by omega⟩, Prod.ext rfl (Fin.ext hsub)⟩
    · rintro ⟨c, hcg⟩
      have h1 : c.val = a.val := congrArg (fun p => p.fst.val) hcg
      have h2 : j.val - c.val = b.val := congrArg (fun p => p.snd.val) hcg
      omega
  have hginj : Function.Injective g := fun _ _ h =>
    Fin.ext (congrArg (fun p => p.fst.val) h)
  rw [hbij, Finset.card_image_of_injective _ hginj, Finset.card_fin]

/-- **Clebsch–Gordan decomposition** `V(m) ⊗ V(n) ≅ ⨁_{j = 0}^{min m n} V(m + n - 2j)` for
finite-dimensional irreducible `sl_2(K)`-representations over every `[Field K] [CharZero K]`. -/
theorem sl2_clebsch_gordan_decomposition (K : Type u) [Field K] [CharZero K] (m n : ℕ) :
    ∃ (ρ : Sl2Rep K (Fin (m + 1) × Fin (n + 1) → K))
      (S : Fin (min m n + 1) → Submodule K (Fin (m + 1) × Fin (n + 1) → K)),
      (∀ (u : Fin (m + 1) → K) (v : Fin (n + 1) → K),
        ρ.E (fun p => u p.fst * v p.snd) =
          (fun p => (sl2StdRep K m).E u p.fst * v p.snd + u p.fst * (sl2StdRep K n).E v p.snd) ∧
        ρ.F (fun p => u p.fst * v p.snd) =
          (fun p => (sl2StdRep K m).F u p.fst * v p.snd + u p.fst * (sl2StdRep K n).F v p.snd) ∧
        ρ.H (fun p => u p.fst * v p.snd) =
          (fun p => (sl2StdRep K m).H u p.fst * v p.snd + u p.fst * (sl2StdRep K n).H v p.snd)) ∧
      (∀ (w : ℤ),
        Module.finrank K (ρ.weightSpace w) =
          ((Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).filter fun p =>
            ((m : ℤ) - 2 * (p.fst.val : ℤ)) + ((n : ℤ) - 2 * (p.snd.val : ℤ)) = w).card) ∧
      (⨆ j : Fin (min m n + 1), S j) = ⊤ ∧
      (∀ j : Fin (min m n + 1),
        ρ.IsSubrep (S j) ∧
        Disjoint (S j) (⨆ i : Fin (min m n + 1), if i = j then ⊥ else S i) ∧
        ∃ φ : (Fin (m + n - 2 * j.val + 1) → K) ≃ₗ[K] S j,
          (∀ x, (φ ((sl2StdRep K (m + n - 2 * j.val)).E x)).val = ρ.E (φ x).val) ∧
          (∀ x, (φ ((sl2StdRep K (m + n - 2 * j.val)).F x)).val = ρ.F (φ x).val) ∧
          ∀ x, (φ ((sl2StdRep K (m + n - 2 * j.val)).H x)).val = ρ.H (φ x).val) ∧
      (m + 1) * (n + 1) = ∑ j : Fin (min m n + 1), (m + n - 2 * j.val + 1) := by
  let ρ := sl2TensorStdRep K m n
  -- Verify diagonal weight-space dimensions on `V(m) ⊗ V(n)`.
  let wtOf (p : Fin (m + 1) × Fin (n + 1)) : ℤ :=
    ((m : ℤ) - 2 * (p.fst.val : ℤ)) + ((n : ℤ) - 2 * (p.snd.val : ℤ))
  have hH_apply : ∀ (f : Fin (m + 1) × Fin (n + 1) → K) (p : Fin (m + 1) × Fin (n + 1)),
      ρ.H f p = (wtOf p : K) * f p := fun f p => by
    simp only [ρ, sl2TensorStdRep, LinearMap.add_apply, Pi.add_apply, sl2TensorLeft, sl2TensorRight,
      LinearMap.coe_mk, AddHom.coe_mk, sl2StdRep_H_apply, ← add_mul, ← Int.cast_add, wtOf]
  have hwt_dim : ∀ w : ℤ,
      Module.finrank K (ρ.weightSpace w) =
        ((Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).filter fun p => wtOf p = w).card :=
    finrank_weightSpace_of_diag_H ρ wtOf hH_apply
  have hcard_wj2 : ∀ j : Fin (min m n + 1),
      ((Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).filter fun p =>
        wtOf p = (m : ℤ) + (n : ℤ) - 2 * (j.val : ℤ) + 2).card = j.val := fun j => by
    cases j using Fin.cases with
    | zero =>
      rw [Fin.val_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨a, b⟩ _
      dsimp only [wtOf]
      omega
    | succ j' =>
      simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
        show (m : ℤ) + (n : ℤ) - 2 * ((j'.val : ℤ) + 1) + 2 =
          (m : ℤ) + (n : ℤ) - 2 * (j'.val : ℤ) by ring] using
        clebschGordan_weight_card m n j'.castSucc
  -- Extract a highest-weight summand `S j ≅ sl2StdRep K (m + n - 2 j)` for each `j ≤ min m n`.
  have hex_summand : ∀ j : Fin (min m n + 1),
      ∃ (W : Submodule K (Fin (m + 1) × Fin (n + 1) → K))
        (φ : (Fin (m + n - 2 * j.val + 1) → K) ≃ₗ[K] W),
        ρ.IsSubrep W ∧
        (∀ x, (φ ((sl2StdRep K (m + n - 2 * j.val)).E x)).val = ρ.E (φ x).val) ∧
        (∀ x, (φ ((sl2StdRep K (m + n - 2 * j.val)).F x)).val = ρ.F (φ x).val) ∧
        (∀ x, (φ ((sl2StdRep K (m + n - 2 * j.val)).H x)).val = ρ.H (φ x).val) := by
    intro j
    let wj : ℤ := (m : ℤ) + (n : ℤ) - 2 * (j.val : ℤ)
    have hker_pos : 0 < Module.finrank K (LinearMap.ker (ρ.weightShiftE wj)) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (ρ.weightShiftE wj)
      have hrg_le := Submodule.finrank_le (LinearMap.range (ρ.weightShiftE wj))
      have hdom : Module.finrank K (ρ.weightSpace wj) = j.val + 1 :=
        (hwt_dim wj).trans (clebschGordan_weight_card m n j)
      have hcod : Module.finrank K (ρ.weightSpace (wj + 2)) = j.val :=
        (hwt_dim (wj + 2)).trans (hcard_wj2 j)
      omega
    have : Nontrivial (LinearMap.ker (ρ.weightShiftE wj)) :=
      Module.nontrivial_of_finrank_pos (R := K) hker_pos
    obtain ⟨⟨v, hv_ker⟩, hv_ne⟩ := exists_ne (0 : LinearMap.ker (ρ.weightShiftE wj))
    have hv_H : ρ.H v.val = ((m + n - 2 * j.val : ℕ) : K) • v.val := by
      have hw : wj = ((m + n - 2 * j.val : ℕ) : ℤ) := by
        dsimp only [wj]
        omega
      rw [← Int.cast_natCast, ← hw]
      exact (Sl2Rep.mem_weightSpace_iff ρ wj v.val).mp v.property
    obtain ⟨d, W, φ, rest⟩ :=
      sl2_subrep_of_highest_weight_vector ρ (fun h0 => hv_ne (Subtype.ext (Subtype.ext h0))) hv_H
        (congrArg Subtype.val hv_ker)
    obtain ⟨hd_eq, _, hrest⟩ := rest
    have hd_nat : m + n - 2 * j.val = d := Nat.cast_injective hd_eq
    subst hd_nat
    exact ⟨W, φ, hrest⟩
  choose S φ hS_sub hφE hφF hφH using hex_summand
  -- Separate the summands by distinct Casimir eigenvalues and conclude `⨆ S = ⊤` by dimension.
  let casVal (j : Fin (min m n + 1)) : K :=
    (((m + n - 2 * j.val) * (m + n - 2 * j.val + 2) : ℕ) : K)
  have hcas_inj : Function.Injective casVal := fun i j hij => Fin.ext (by
    have ha_eq := StrictMono.injective (f := fun a : ℕ => a * (a + 2))
      (fun _ _ h => Nat.mul_lt_mul_of_lt_of_lt h (by omega)) (Nat.cast_injective hij)
    omega)
  have hS_indep : iSupIndep S :=
    ((Module.End.eigenspaces_iSupIndep (sl2Casimir ρ)).comp hcas_inj).mono fun j _ hw =>
      Module.End.mem_eigenspace_iff.mpr
        (sl2Casimir_eq_smul_of_stdRep_equiv (φ j) (hφE j) (hφF j) (hφH j) hw)
  have hdim_sum := clebschGordan_dim_sum m n
  have hsup_top : (⨆ j : Fin (min m n + 1), S j) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_iSup_of_iSupIndep S hS_indep, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hdim_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (φ j).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  refine ⟨ρ, S, fun u v => ⟨sl2Tensor_add_pure .., sl2Tensor_add_pure .., sl2Tensor_add_pure ..⟩,
    hwt_dim, hsup_top, fun j => ⟨hS_sub j,
      (hS_indep.disjoint_biSup (Finset.notMem_erase j Finset.univ)).mono_right (iSup_le fun i => by
        split_ifs with hij
        · exact bot_le
        · exact le_iSup₂_of_le i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) le_rfl),
      φ j, hφE j, hφF j, hφH j⟩, hdim_sum⟩

end Cslib.Algebra.LieAndSl2
