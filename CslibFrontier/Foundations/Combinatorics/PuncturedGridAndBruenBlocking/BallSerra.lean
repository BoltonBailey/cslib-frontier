/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod.Multiplicity
public import CslibFrontier.Init

import CslibFrontier.Foundations.Combinatorics.Additive.CombinatorialNullstellensatzDysonAndRegularSubgraph.GridNullstellensatz
import CslibFrontier.Foundations.Combinatorics.PuncturedGridAndBruenBlocking.Internal
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees

/-!
# Ball–Serra Asymmetric Punctured-Grid Multiplicity Nullstellensatz

Proves the total-degree lower bound of Ball–Serra (2009, Theorem 4.1) for a multivariate
polynomial vanishing to Hasse order `t` outside an arbitrary nonempty subgrid
`∏_i D_i ⊆ ∏_i S_i` and to exact order `s < t` at some `u ∈ ∏_i D_i`, over any integral domain
in arbitrary characteristic.

## Main results

* `Cslib.CombinatorialNullstellensatz.ballSerra_punctured_grid_totalDegree`: Ball–Serra (2009,
  Theorem 4.1) subgrid-punctured Hasse multiplicity degree lower bound.
-/

public section

namespace Cslib.CombinatorialNullstellensatz

open Cslib.Combinatorics.Kakeya Finset MvPolynomial
open Cslib.CombinatorialNullstellensatz.Internal
open scoped BigOperators

private theorem vanishesToOrder_rename_equiv {σ τ R : Type*} [CommSemiring R]
    (e : σ ≃ τ) (P : MvPolynomial σ R) (a : τ → R) (m : ℕ) :
    VanishesToOrder (MvPolynomial.rename e P) a m ↔ VanishesToOrder P (a ∘ e) m := by
  have hshift : MvPolynomial.shift a (MvPolynomial.rename e P) =
      MvPolynomial.rename e (MvPolynomial.shift (a ∘ e) P) := by
    have h : (MvPolynomial.shift a : MvPolynomial τ R →ₐ[R] _).toRingHom.comp
          (MvPolynomial.rename e : MvPolynomial σ R →ₐ[R] _).toRingHom =
        (MvPolynomial.rename e : MvPolynomial σ R →ₐ[R] _).toRingHom.comp
          (MvPolynomial.shift (a ∘ e) : MvPolynomial σ R →ₐ[R] _).toRingHom :=
      MvPolynomial.ringHom_ext (fun r => by simp [MvPolynomial.shift])
        (fun i => by simp [MvPolynomial.shift_X])
    exact RingHom.congr_fun h P
  have hsum : ∀ α : σ →₀ ℕ, (Finsupp.mapDomain e α).sum (fun _ k => k) = α.sum (fun _ k => k) :=
    fun α => Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  constructor
  · intro h α hα
    rw [← coeff_shift_eq_eval_mvHasseDeriv, ← MvPolynomial.coeff_rename_mapDomain e e.injective,
      ← hshift, coeff_shift_eq_eval_mvHasseDeriv]
    exact h _ (by rw [hsum]; exact hα)
  · intro h β hβ
    let α : σ →₀ ℕ := β.comapDomain e e.injective.injOn
    have hβ_eq : β = Finsupp.mapDomain e α := by
      ext t
      rw [Finsupp.mapDomain_equiv_apply, Finsupp.comapDomain_apply, Equiv.apply_symm_apply]
    rw [← coeff_shift_eq_eval_mvHasseDeriv, hshift, hβ_eq,
      MvPolynomial.coeff_rename_mapDomain e e.injective, coeff_shift_eq_eval_mvHasseDeriv]
    exact h α (by rw [← hsum, ← hβ_eq]; exact hβ)

private theorem ballSerra_field_base {K : Type*} [Field K]
    {n : ℕ} (S : Fin n → Finset K) {u : Fin n → K} (hu : ∀ i, u i ∈ S i)
    {P : MvPolynomial (Fin n) K}
    (hvan : ∀ a : Fin n → K, (∀ i, a i ∈ S i) → a ≠ u → VanishesToOrder P a 1)
    (hun : MvPolynomial.eval u P ≠ 0) :
    ∑ i : Fin n, ((S i).card - 1) ≤ P.totalDegree := by
  classical
  by_contra hlt
  push Not at hlt
  let d : Fin n → ℕ := fun i => (S i).card - 1
  have hcard : ∀ i : Fin n, (S i).card = d i + 1 := fun i => by
    have hpos : 1 ≤ (S i).card := Finset.one_le_card.mpr ⟨u i, hu i⟩
    dsimp only [d]
    omega
  have hno_ge : ∀ m ∈ P.support, ¬ ∀ i : Fin n, d i ≤ m i := fun m hm hle => by
    have hsum_le : ∑ i : Fin n, d i ≤ m.sum (fun _ k => k) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact Finset.sum_le_sum fun i _ => hle i
    have hdeg_m : m.sum (fun _ k => k) ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
    dsimp only [d] at hsum_le
    omega
  have hlag := Cslib.Combinatorics.CombinatorialNullstellensatz.schauz_lason_grid_coeff
    P (Finsupp.equivFunOnFinite.symm d) S
    (fun m hm hle => absurd (fun i => hle i) (hno_ge m hm)) hcard
  have hcoeff0 : P.coeff (Finsupp.equivFunOnFinite.symm d) = 0 := by
    by_contra hne
    exact hno_ge _ (MvPolynomial.mem_support_iff.mpr hne) fun _ => le_rfl
  rw [hcoeff0, Finset.sum_eq_single u] at hlag
  · have hdenom_ne : (∏ i : Fin n, ∏ b ∈ (S i).erase (u i), (u i - b)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun b hb =>
        sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hb).1)
    exact div_ne_zero hun hdenom_ne hlag.symm
  · intro a ha hau
    have hev0 : MvPolynomial.eval a P = 0 := by
      simpa only [mvHasseDeriv_zero_order] using
        hvan a (Fintype.mem_piFinset.mp ha) hau 0 (by simp)
    rw [hev0, zero_div]
  · exact fun hnot => absurd (Fintype.mem_piFinset.mpr hu) hnot

private theorem ballSerra_field_zero_last {K : Type*} [Field K]
    {m t : ℕ} (S : Fin (m + 1) → Finset K) {u : Fin (m + 1) → K} (hu : ∀ i, u i ∈ S i)
    {P : MvPolynomial (Fin (m + 1)) K}
    (hvan : ∀ a : Fin (m + 1) → K, (∀ i, a i ∈ S i) → a ≠ u → VanishesToOrder P a (t + 1))
    (hun : MvPolynomial.eval u P ≠ 0) :
    ∃ Q : MvPolynomial (Fin (m + 1)) K,
      MvPolynomial.eval u Q ≠ 0 ∧
      Q.totalDegree + ((S (Fin.last m)).card - 1) ≤ P.totalDegree ∧
      ∀ a : Fin (m + 1) → K, (∀ i, a i ∈ S i) → a ≠ u → VanishesToOrder Q a t := by
  classical
  let Z : Finset K := (S (Fin.last m)).erase (u (Fin.last m))
  have hZ_card : Z.card = (S (Fin.last m)).card - 1 :=
    Finset.card_erase_of_mem (hu (Fin.last m))
  have hvanZ : ∀ x' ∈ Fintype.piFinset (fun i : Fin m => S i.castSucc), ∀ b ∈ Z,
      VanishesToOrder P (Fin.snoc x' b) (t + 1) := by
    intro x' hx' b hb
    refine hvan (Fin.snoc x' b) (fun i => Fin.lastCases
      (by simpa using Finset.mem_of_mem_erase hb)
      (fun k => by simpa using Fintype.mem_piFinset.mp hx' k) i) fun heq => ?_
    exact (Finset.mem_erase.mp hb).1 (by simpa using congrFun heq (Fin.last m))
  obtain ⟨Q, Rem, hdiv, hRem_van, hQdeg⟩ :=
    exists_divByMonic_prodLastSub_vanishes P Z (fun i : Fin m => S i.castSucc) hvanZ
  have hRem_S : ∀ a : Fin (m + 1) → K, (∀ i, a i ∈ S i) → VanishesToOrder Rem a (t + 1) := by
    intro a ha
    rw [← Fin.snoc_init_self a]
    exact hRem_van (Fin.init a) (Fintype.mem_piFinset.mpr fun i => ha i.castSucc) (a (Fin.last m))
  have hRem_u0 : MvPolynomial.eval u Rem = 0 := by
    simpa only [mvHasseDeriv_zero_order] using hRem_S u hu 0 (by simp)
  have hQu_ne : MvPolynomial.eval u Q ≠ 0 := fun hQ0 =>
    hun (by rw [hdiv, map_add, map_mul, hQ0, mul_zero, hRem_u0, add_zero])
  refine ⟨Q, hQu_ne, hZ_card ▸ hQdeg (fun h0 => hQu_ne (by rw [h0, map_zero])), ?_⟩
  intro a ha hau
  have hgQ : VanishesToOrder (prodLastSub Z * Q) a (t + 1) := by
    have hsub : prodLastSub Z * Q = P - Rem := by
      rw [hdiv]
      ring
    rw [hsub]
    exact vanishesToOrder_sub (hvan a ha hau) (hRem_S a ha)
  by_cases haZ : a (Fin.last m) ∈ Z
  · exact vanishesToOrder_of_prodLastSub_mul_of_mem (Nat.succ_pos t) hgQ haZ
  · exact vanishesToOrder_mono (Nat.le_succ t)
      (vanishesToOrder_of_prodLastSub_mul_of_notMem hgQ haZ)

private theorem ballSerra_field_zero {K : Type*} [Field K]
    {n t : ℕ} (ht : 1 ≤ t) (S : Fin n → Finset K) {u : Fin n → K} (hu : ∀ i, u i ∈ S i)
    {P : MvPolynomial (Fin n) K}
    (hvan : ∀ a : Fin n → K, (∀ i, a i ∈ S i) → a ≠ u → VanishesToOrder P a t)
    (hun : MvPolynomial.eval u P ≠ 0) (j : Fin n) :
    (∑ i : Fin n, ((S i).card - 1)) + (t - 1) * ((S j).card - 1) ≤ P.totalDegree := by
  induction t, ht using Nat.le_induction generalizing S u P j with
  | base =>
    simpa only [tsub_self, zero_mul, add_zero] using ballSerra_field_base S hu hvan hun
  | succ t ht ih =>
    cases n with
    | zero => exact Fin.elim0 j
    | succ m =>
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j (Fin.last m)
      let S' : Fin (m + 1) → Finset K := fun i => S (σ i)
      let P' := MvPolynomial.rename σ P
      have hu' : ∀ i, (u ∘ σ) i ∈ S' i := fun i => hu (σ i)
      have hun' : MvPolynomial.eval (u ∘ σ) P' ≠ 0 := by
        rw [MvPolynomial.eval_rename, show (u ∘ σ) ∘ σ = u from funext fun i => by simp [σ]]
        exact hun
      have hvan' : ∀ a : Fin (m + 1) → K, (∀ i, a i ∈ S' i) → a ≠ u ∘ σ →
          VanishesToOrder P' a (t + 1) := fun a ha hau =>
        (vanishesToOrder_rename_equiv σ P a (t + 1)).mpr
          (hvan (a ∘ σ) (fun i => by simpa [S', σ] using ha (σ i)) fun heq =>
            hau (funext fun i => by simpa [σ] using congrFun heq (σ i)))
      obtain ⟨Q, hQu_ne, hQdeg, hQ_van⟩ := ballSerra_field_zero_last S' hu' hvan' hun'
      have hQ_lb := ih S' hu' hQ_van hQu_ne (Fin.last m)
      have hS_sum : ∑ i : Fin (m + 1), ((S' i).card - 1) = ∑ i : Fin (m + 1), ((S i).card - 1) :=
        Equiv.sum_comp σ (fun i => (S i).card - 1)
      have hSj : S' (Fin.last m) = S j := by simp [S', σ]
      have hdegP' : P'.totalDegree ≤ P.totalDegree := MvPolynomial.totalDegree_rename_le σ P
      rw [hS_sum, hSj] at hQ_lb
      rw [hSj] at hQdeg
      have hmul : (t + 1 - 1) * ((S j).card - 1) =
          (t - 1) * ((S j).card - 1) + ((S j).card - 1) := by
        rw [Nat.add_sub_cancel, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ht]
      omega

private theorem ballSerra_single_point_totalDegree {R : Type*} [CommRing R] [IsDomain R]
    {n t s : ℕ} (S : Fin n → Finset R) {u : Fin n → R} (hu : ∀ i, u i ∈ S i)
    {P : MvPolynomial (Fin n) R} (hst : s < t)
    (hvan : ∀ a : Fin n → R, (∀ i, a i ∈ S i) → a ≠ u → VanishesToOrder P a t)
    (hus : VanishesToOrder P u s) (hun : ¬ VanishesToOrder P u (s + 1)) (j : Fin n) :
    (∑ i : Fin n, ((S i).card - 1)) + (t - 1 - s) * ((S j).card - 1) + s ≤ P.totalDegree := by
  classical
  have hex : ∃ γ : Fin n →₀ ℕ, γ.sum (fun _ k => k) = s ∧
      MvPolynomial.eval u (mvHasseDeriv γ P) ≠ 0 := by
    unfold VanishesToOrder at hun
    push Not at hun
    obtain ⟨γ, hlt, hne⟩ := hun
    exact ⟨γ, by
      by_contra hne_s
      exact hne (hus γ (by omega)), hne⟩
  obtain ⟨γ, hγs, hγ_ne⟩ := hex
  set Q := mvHasseDeriv γ P
  have hs_le : s ≤ P.totalDegree := by
    by_contra hlt
    exact hγ_ne (by
      rw [show Q = 0 from mvHasseDeriv_eq_zero_of_totalDegree_lt (by omega), map_zero])
  have hQ_deg : Q.totalDegree ≤ P.totalDegree - s := by
    simpa only [Q, hγs] using totalDegree_mvHasseDeriv_le γ P
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  let S' : Fin n → Finset K := fun i => (S i).image φ
  have hcard' : ∀ i : Fin n, (S' i).card = (S i).card := fun i =>
    Finset.card_image_of_injective _ hφ
  have hQ_van : ∀ a : Fin n → K, (∀ i, a i ∈ S' i) → a ≠ φ ∘ u →
      VanishesToOrder (MvPolynomial.map φ Q) a (t - s) := by
    intro a ha hau
    choose a₀ ha₀_mem ha₀_eq using fun i => Finset.mem_image.mp (ha i)
    have ha_eq : a = φ ∘ a₀ := funext fun i => (ha₀_eq i).symm
    rw [ha_eq, vanishesToOrder_map_iff hφ]
    simpa only [hγs] using vanishesToOrder_mvHasseDeriv
      (hvan a₀ ha₀_mem fun h => hau (by rw [ha_eq, h])) γ
  have hQu_ne : MvPolynomial.eval (φ ∘ u) (MvPolynomial.map φ Q) ≠ 0 := by
    rw [← MvPolynomial.map_eval φ u Q]
    exact fun h0 => hγ_ne (hφ (h0.trans (map_zero φ).symm))
  have hlb := ballSerra_field_zero (by omega : 1 ≤ t - s) S'
    (fun i => Finset.mem_image_of_mem φ (hu i)) hQ_van hQu_ne j
  have hdeg_map : (MvPolynomial.map φ Q).totalDegree ≤ Q.totalDegree :=
    MvPolynomial.totalDegree_map_le φ Q
  rw [Finset.sum_congr rfl fun i _ => by rw [hcard' i], hcard' j,
    show t - s - 1 = t - 1 - s by omega] at hlb
  omega

/-- Asymmetric punctured-grid Hasse multiplicity Nullstellensatz: degree lower bound of
Ball–Serra (2009, Theorem 4.1) for a polynomial vanishing to order `t` outside any nonempty
subgrid `∏_i D_i ⊆ ∏_i S_i` and to exact order `s < t` at some `u ∈ ∏_i D_i`, over any integral
domain `R` in arbitrary characteristic. -/
theorem ballSerra_punctured_grid_totalDegree {R : Type*} [CommRing R] [IsDomain R]
    {n t s : ℕ} (S D : Fin n → Finset R) (hDS : ∀ i, D i ⊆ S i)
    {u : Fin n → R} (hu : ∀ i, u i ∈ D i)
    {P : MvPolynomial (Fin n) R} (hst : s < t)
    (hvan : ∀ a : Fin n → R, (∀ i, a i ∈ S i) → (∃ i, a i ∉ D i) → VanishesToOrder P a t)
    (hus : VanishesToOrder P u s) (hun : ¬ VanishesToOrder P u (s + 1)) (j : Fin n) :
    (∑ i : Fin n, ((S i).card - (D i).card)) + (t - 1 - s) * ((S j).card - (D j).card) + s ≤
      P.totalDegree := by
  classical
  let T : Fin n → Finset R := fun i => insert (u i) (S i \ D i)
  have hT_card : ∀ i, (T i).card - 1 = (S i).card - (D i).card := fun i => by
    rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_sdiff.mp h).2 (hu i)),
      Nat.add_sub_cancel, Finset.card_sdiff_of_subset (hDS i)]
  have hvanT : ∀ a : Fin n → R, (∀ i, a i ∈ T i) → a ≠ u → VanishesToOrder P a t := by
    intro a ha hau
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hau
    refine hvan a (fun i => ?_) ⟨k, ?_⟩
    · rcases Finset.mem_insert.mp (ha i) with heq | hsdiff
      · rw [heq]
        exact hDS i (hu i)
      · exact (Finset.mem_sdiff.mp hsdiff).1
    · rcases Finset.mem_insert.mp (ha k) with heq | hsdiff
      · exact absurd heq hk
      · exact (Finset.mem_sdiff.mp hsdiff).2
  have hlb := ballSerra_single_point_totalDegree T (fun i => Finset.mem_insert_self _ _) hst hvanT
    hus hun j
  rw [Finset.sum_congr rfl fun i _ => hT_card i, hT_card j] at hlb
  exact hlb

end Cslib.CombinatorialNullstellensatz
