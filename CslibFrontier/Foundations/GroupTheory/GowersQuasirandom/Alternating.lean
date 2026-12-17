/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.GowersQuasirandom.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import CslibFrontier.Foundations.GroupTheory.GowersQuasirandom.AlternatingBase
import CslibFrontier.Foundations.GroupTheory.IcosahedralRep
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.NormNum

/-!
# Quasirandomness Bounds for Alternating Groups `Aₙ`

This module proves the uniform `(n - 2)`-quasirandomness lower bound for all alternating groups
`Aₙ` (`n ≥ 5`), pairs it with exactness at `n = 5` (`d(A₅) = 3`) via the faithful 3-dimensional
icosahedral representation `Cslib.icosahedralRep`, and establishes the `(n - 1)`-dimensional
standard permutation ceiling `¬ IsQuasirandomGroup n Aₙ` for all `n ≥ 3`.

## Main results

* `Cslib.GroupTheory.isQuasirandomGroup_alternatingGroup`: `IsQuasirandomGroup (n - 2) Aₙ` for
  every `n ≥ 5` (unit-exact at `n = 5`, where `d(A₅) = 3`; note that Frobenius's 1901 exact bound
  is `d(A₅) = 3` and `d(Aₙ) = n - 1` for `n ≥ 6`).
* `Cslib.GroupTheory.not_isQuasirandomGroup_four_alternatingGroup_five`: `¬ IsQuasirandomGroup 4 A₅`
  via `Cslib.icosahedralRep`, proving `d(A₅) = 3` is sharp.
* `Cslib.GroupTheory.not_isQuasirandomGroup_alternatingGroup`: `¬ IsQuasirandomGroup n Aₙ` for
  every `n ≥ 3` from the standard `(n - 1)`-dimensional permutation representation.

## Implementation notes

The strong induction for `n ≥ 8` proceeds in two factored stages (using the `n = 5, 6, 7` base cases
and order-3 spectral machinery from
`CslibFrontier.Foundations.GroupTheory.GowersQuasirandom.AlternatingBase`):

1. `threeCycleRankTwo_of_finrank_le`: assuming `dim V ≤ n - 3`, the inductive hypothesis on the
   disjoint `A_{n-3}` forces every 3-cycle `c = (a b d)` to satisfy `dim range (ρ c - id) = 2` and
   to have `range (ρ c - id)` fixed pointwise by every element disjoint from `{a, b, d}`.
2. `not_range_le_prev_chain`: the ascending chain `V_m = ⨆_{2 ≤ k ≤ m} range (ρ (0 1 k) - id)` grows
   strictly at every step `2 ≤ m ≤ n - 4` (an inclusion `U_{m+1} ≤ V_m` would make the embedded `A₅`
   on `{0, 1, m+1, m+2, m+3}` preserve the 2-dimensional space `U_{m+1}`, forcing
   `ρ (0 1 m+1) = id`). Evaluating against the disjoint 3-cycle `(n-3 n-2 n-1)` yields
   `dim V ≥ (n - 4) + 2 = n - 2`.
-/

public section

namespace Cslib.GroupTheory

open Finset
open scoped BigOperators

/-! ### Inductive Step Machinery for `Aₙ` (`n ≥ 8`) -/

section AlternatingInduction

variable {n : ℕ} {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Key structural property of a 3-cycle `c = (a b d)` in a low-dimensional faithful representation
of `Aₙ`: `range (ρ c - id)` has dimension `2` and is fixed pointwise by every element of `Aₙ` with
support disjoint from `{a, b, d}`. -/
private structure ThreeCycleRankTwo (ρ : alternatingGroup (Fin n) →* (V →ₗ[K] V))
    (a b d : Fin n) (hab : a ≠ b) (hbd : b ≠ d) : Prop where
  /-- `dim range (ρ (a b d) - id) = 2`. -/
  finrank_range :
    Module.finrank K (LinearMap.range (ρ (threeCycleAlt a b d hab hbd) - LinearMap.id)) = 2
  /-- Every `g ∈ Aₙ` disjoint from `{a, b, d}` fixes `range (ρ (a b d) - id)` pointwise. -/
  disjoint_fix :
    ∀ (g : alternatingGroup (Fin n)), Disjoint g.val.supportFinset {a, b, d} →
      ∀ v ∈ LinearMap.range (ρ (threeCycleAlt a b d hab hbd) - LinearMap.id), ρ g v = v

/-- Restricting `ρ ∘ emb` to an invariant submodule `W ≤ V`. -/
private def restrictRep {G H : Type*} [Group G] [Group H]
    (ρ : G →* (V →ₗ[K] V)) (emb : H →* G) (W : Submodule K V)
    (hpres : ∀ (h : H), ∀ v ∈ W, ρ (emb h) v ∈ W) : H →* (W →ₗ[K] W) where
  toFun h := (ρ (emb h)).restrict (hpres h)
  map_one' := by
    ext ⟨w, hw⟩
    change ρ (emb 1) w = w
    rw [map_one, map_one, one_apply_eq_self]
  map_mul' h₁ h₂ := by
    ext ⟨w, hw⟩
    change ρ (emb (h₁ * h₂)) w = ρ (emb h₁) (ρ (emb h₂) w)
    rw [map_mul, map_mul, mul_apply_eq_comp]

/-- Any 3-cycle supported strictly above `m` fixes the entire span
`⨆_{2 ≤ k ≤ m} range (ρ (0 1 k) - id)` pointwise. -/
private theorem iSup_range_threeCycle_le_ker
    {ρ : alternatingGroup (Fin n) →* (V →ₗ[K] V)}
    (htc : ∀ (a b d : Fin n) (hab : a ≠ b) (_ : a ≠ d) (hbd : b ≠ d),
      ThreeCycleRankTwo ρ a b d hab hbd)
    {m p q r : ℕ} (hm : 2 ≤ m) (hp : m < p) (hq : m < q) (hr : m < r)
    (hpn : p < n) (hqn : q < n) (hrn : r < n)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (⨆ (k : ℕ) (hk1 : 2 ≤ k) (_ : k ≤ m) (hk2 : k < n),
      LinearMap.range (ρ (threeCycleAlt ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨k, hk2⟩
        (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega))) - LinearMap.id)) ≤
      LinearMap.ker (ρ (threeCycleAlt ⟨p, hpn⟩ ⟨q, hqn⟩ ⟨r, hrn⟩
        (mt Fin.mk.inj hpq) (mt Fin.mk.inj hqr)) - LinearMap.id) := by
  let c : alternatingGroup (Fin n) :=
    threeCycleAlt ⟨p, hpn⟩ ⟨q, hqn⟩ ⟨r, hrn⟩ (mt Fin.mk.inj hpq) (mt Fin.mk.inj hqr)
  refine iSup_le fun k => iSup_le fun hk2 => iSup_le fun hkm => iSup_le fun hkn => ?_
  intro v hv
  rw [LinearMap.mem_ker]
  change ρ c v - v = 0
  rw [sub_eq_zero]
  have hdisj : Disjoint c.val.supportFinset
      ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨k, hkn⟩} : Finset (Fin n)) := by
    rw [threeCycleAlt_support (mt Fin.mk.inj hpq) (mt Fin.mk.inj hpr) (mt Fin.mk.inj hqr),
      Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h <;>
      exact absurd (Fin.mk.inj h) (by omega)
  exact (htc ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨k, hkn⟩
    (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega))
    (mt Fin.mk.inj (by omega))).disjoint_fix c hdisj v hv

/-- An operator `R` of order dividing `3` over a characteristic-zero field that fixes
`range (R - id)` pointwise must be the identity (`(R - id)² = 0` and `R³ = 1` give
`3 • (R - id) = 0`). -/
private theorem eq_id_of_pow_three_of_fixes_range_sub_id [CharZero K] {R : V →ₗ[K] V}
    (hR3 : R ^ 3 = 1) (hfix : ∀ v ∈ LinearMap.range (R - LinearMap.id), R v = v) :
    R = LinearMap.id := by
  ext v
  let N := R v - v
  have hRN : R N = N := hfix N ⟨v, rfl⟩
  have hR2 : R (R v) = v + (2 : K) • N := by
    have h1 : R (R v - v) = R v - v := hRN
    rw [map_sub] at h1
    have h2 : R (R v) = R v + N := by
      calc
        R (R v) = R (R v) - R v + R v := (sub_add_cancel _ _).symm
        _ = (R v - v) + R v := by rw [h1]
        _ = R v + N := add_comm _ _
    rw [h2, two_smul]
    dsimp only [N]
    abel
  have hR3v : R (R (R v)) = v + (3 : K) • N := by
    rw [hR2, map_add, map_smul, hRN]
    have h3 : (3 : K) = 1 + 2 := by norm_num
    rw [h3, add_smul, one_smul]
    dsimp only [N]
    abel
  have hR3_id : R (R (R v)) = v := by
    have h := congrArg (fun L : V →ₗ[K] V => L v) hR3
    simpa only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, one_apply_eq_self] using h
  have h3N : (3 : K) • N = 0 :=
    add_left_cancel ((hR3v.symm.trans hR3_id).trans (add_zero v).symm)
  have hN0 : N = 0 := (smul_eq_zero.mp h3N).resolve_left (by norm_num : (3 : K) ≠ 0)
  exact sub_eq_zero.mp hN0

/-- If `c' * g₁ * c'⁻¹ = g₂` and `ρ c'` fixes `range (ρ g₁ - id)` pointwise, then
`range (ρ g₂ - id) = range (ρ g₁ - id)`. -/
private theorem range_sub_id_conj_eq_of_fix {G : Type*} [Group G]
    (ρ : G →* (V →ₗ[K] V)) {c' g₁ g₂ : G} (hconj : c' * g₁ * c'⁻¹ = g₂)
    (hfix : ∀ v ∈ LinearMap.range (ρ g₁ - LinearMap.id), ρ c' v = v) :
    LinearMap.range (ρ g₂ - LinearMap.id) = LinearMap.range (ρ g₁ - LinearMap.id) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have h1 : ρ g₂ v - v = ρ c' (ρ g₁ (ρ c'⁻¹ v) - ρ c'⁻¹ v) := by
      rw [map_sub, ← hconj]
      simp only [map_mul, mul_apply_eq_comp]
      congr 1
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    change ρ g₂ v - v ∈ LinearMap.range (ρ g₁ - LinearMap.id)
    have hmem : ρ g₁ (ρ c'⁻¹ v) - ρ c'⁻¹ v ∈ LinearMap.range (ρ g₁ - LinearMap.id) :=
      ⟨ρ c'⁻¹ v, rfl⟩
    rw [h1, hfix _ hmem]
    exact hmem
  · rintro _ ⟨w, rfl⟩
    refine ⟨ρ c' w, ?_⟩
    change ρ g₂ (ρ c' w) - ρ c' w = ρ g₁ w - w
    have h1 : ρ g₂ (ρ c' w) - ρ c' w = ρ c' (ρ g₁ w - w) := by
      rw [map_sub, ← hconj, ← mul_apply_eq_comp, ← map_mul, mul_assoc, inv_mul_cancel, mul_one,
        map_mul, mul_apply_eq_comp]
    have hmem : ρ g₁ w - w ∈ LinearMap.range (ρ g₁ - LinearMap.id) := ⟨w, rfl⟩
    rw [h1, hfix _ hmem]

omit [Field K] [AddCommGroup V] [Module K V] in
/-- Stage 1 of the inductive step (`n ≥ 8`): if `dim V ≤ n - 3` and `A_{n-3}` is `(n - 5)`-
quasirandom, then every 3-cycle `c = (a b d)` satisfies `ThreeCycleRankTwo ρ a b d hab hbd`. -/
private theorem threeCycleRankTwo_of_finrank_le {K' : Type} [Field K'] [IsAlgClosed K']
    [CharZero K'] {V' : Type} [AddCommGroup V'] [Module K' V'] [Module.Finite K' V']
    (hn8 : 8 ≤ n) {ρ : alternatingGroup (Fin n) →* (V' →ₗ[K'] V')}
    (hinj : Function.Injective ρ) (hdim_le : Module.finrank K' V' ≤ n - 3)
    (hT_qr : IsQuasirandomGroup (n - 5) (alternatingGroup (Fin (n - 3))))
    {ω : K'} (hω : IsPrimitiveCubeRoot ω)
    (a b d : Fin n) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ThreeCycleRankTwo ρ a b d hab hbd := by
  let c := threeCycleAlt a b d hab hbd
  have hc3 : c ^ 3 = 1 := threeCycleAlt_pow_three hab had hbd
  have hρc3 : (ρ c) ^ 3 = 1 := by rw [← map_pow, hc3, map_one]
  have hdecomp := orderThreeEigenspaceDecomp hρc3 hω
  have hc_tc : c.val.IsThreeCycle := threeCycleAlt_isThreeCycle hab had hbd
  have hdim_ω_eq := finrank_threeCycle_eigenspace_eq (by omega) ρ hc_tc hω
  -- Embed the complement subgroup `A(T) ≅ A_{n-3}` commuting with `c`
  let T : Finset (Fin n) := Finset.univ \ {a, b, d}
  have hT_card : #T = n - 3 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have h3 : #({a, b, d} : Finset (Fin n)) = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbd]
      simp [hab, had]
    rw [h3]
  rw [isQuasirandomGroup_iff_forall_nontrivial_rep] at hT_qr
  have hT_fintype : Fintype.card T = n - 3 := by
    rw [Fintype.card_coe]
    exact hT_card
  let eT : Fin (n - 3) ≃ T := (Fintype.equivFinOfCardEq hT_fintype).symm
  let embT : alternatingGroup (Fin (n - 3)) →* alternatingGroup (Fin n) :=
    (alternatingGroup.ofSubtype T).comp (Equiv.altCongrHom eT).toMonoidHom
  have hembT_comm : ∀ x : alternatingGroup (Fin (n - 3)), embT x * c = c * embT x := by
    intro x
    apply Subtype.ext
    have hsupp_x : (embT x).val.supportFinset ⊆ T :=
      (alternatingGroup.mem_range_ofSubtype_iff T (embT x)).mp ⟨Equiv.altCongrHom eT x, rfl⟩
    have hdisj : Disjoint (embT x).val.supportFinset c.val.supportFinset := by
      rw [threeCycleAlt_support hab had hbd]
      exact Finset.disjoint_of_subset_left hsupp_x disjoint_sdiff_self_left
    exact (Equiv.Perm.disjoint_iff_disjoint_supportFinset.mpr hdisj).commute.eq
  have hpres_T : ∀ (μ : K') (x : alternatingGroup (Fin (n - 3))) (v : V'),
      v ∈ LinearMap.ker (ρ c - μ • LinearMap.id) →
      ρ (embT x) v ∈ LinearMap.ker (ρ c - μ • LinearMap.id) := by
    intro μ x v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hcv : ρ c v = μ • v := sub_eq_zero.mp hv
    change ρ c (ρ (embT x) v) - μ • ρ (embT x) v = 0
    rw [sub_eq_zero, ← mul_apply_eq_comp, ← map_mul, ← hembT_comm x, map_mul,
      mul_apply_eq_comp, hcv, map_smul]
  -- Since `2 * dim E_ω ≤ n - 3 < 2 * (n - 5)`, `A(T)` acts trivially on `E_ω` and `E_{ω²}`
  have hdimV := hdecomp.finrank_eq
  have hEω_lt : Module.finrank K' (LinearMap.ker (ρ c - ω • LinearMap.id)) < n - 5 := by omega
  have hT_triv_on : ∀ (μ : K'),
      Module.finrank K' (LinearMap.ker (ρ c - μ • LinearMap.id)) < n - 5 →
      ∀ (x : alternatingGroup (Fin (n - 3))) (v : V'),
        v ∈ LinearMap.ker (ρ c - μ • LinearMap.id) → ρ (embT x) v = v := by
    intro μ hltμ x v hv
    let Wμ := LinearMap.ker (ρ c - μ • LinearMap.id)
    let ρμ := restrictRep ρ embT Wμ (hpres_T μ)
    have htriv : ∀ y, ρμ y = LinearMap.id := by
      by_contra hne
      push Not at hne
      have hle := hT_qr K' Wμ ρμ hne
      dsimp only [Wμ] at hle
      omega
    exact congrArg (fun L : Wμ →ₗ[K'] Wμ => (L ⟨v, hv⟩).val) (htriv x)
  have hT_triv_ω := hT_triv_on ω hEω_lt
  have hT_triv_ω2 := hT_triv_on (ω ^ 2) (by omega)
  have hT_triv_range : ∀ (x : alternatingGroup (Fin (n - 3))) (v : V'),
      v ∈ LinearMap.range (ρ c - LinearMap.id) → ρ (embT x) v = v := by
    intro x v hv
    rw [hdecomp.range_sub_id_eq] at hv
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add, hT_triv_ω x u hu, hT_triv_ω2 x w hw]
  -- `A(T)` must act nontrivially on `E₁(c)`, forcing `n - 5 ≤ dim E₁(c)` and hence `dim range = 2`
  have hdim_range_eq2 : Module.finrank K' (LinearMap.range (ρ c - LinearMap.id)) = 2 := by
    let W1 := LinearMap.ker (ρ c - LinearMap.id)
    have hpres1 : ∀ y : alternatingGroup (Fin (n - 3)), ∀ v ∈ W1, ρ (embT y) v ∈ W1 := by
      intro y v hv
      have h1 : W1 = LinearMap.ker (ρ c - (1 : K') • LinearMap.id) := by simp [W1]
      rw [h1] at hv ⊢
      exact hpres_T 1 y v hv
    let ρ1 := restrictRep ρ embT W1 hpres1
    have hnt1 : ∃ y : alternatingGroup (Fin (n - 3)), ρ1 y ≠ LinearMap.id := by
      let y0 : alternatingGroup (Fin (n - 3)) :=
        threeCycleAlt ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega))
      refine ⟨y0, fun h1 => ?_⟩
      have hρy0 : ρ (embT y0) = LinearMap.id := by
        ext v
        have hv_mem : v ∈ W1 ⊔ LinearMap.range (ρ c - LinearMap.id) :=
          hdecomp.ker_sup_range_eq_top ▸ Submodule.mem_top
        obtain ⟨v1, hv1, vr, hvr, rfl⟩ := Submodule.mem_sup.mp hv_mem
        have hv1' : ρ (embT y0) v1 = v1 :=
          congrArg (fun L : W1 →ₗ[K'] W1 => (L ⟨v1, hv1⟩).val) h1
        rw [map_add, hv1', hT_triv_range y0 vr hvr, LinearMap.id_apply]
      have hy0_eq1 : y0 = 1 := by
        have hEq : embT y0 = embT 1 := by
          rw [map_one]
          exact hinj (hρy0.trans (map_one ρ).symm)
        exact (Equiv.altCongrHom eT).injective (alternatingGroup.ofSubtype_injective hEq)
      exact threeCycleAlt_ne_one (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega))
        (mt Fin.mk.inj (by omega)) hy0_eq1
    have hE1_ge : n - 5 ≤ Module.finrank K' W1 := hT_qr K' W1 ρ1 hnt1
    have hE1_eq : Module.finrank K' W1 =
        Module.finrank K' (LinearMap.ker (ρ c - LinearMap.id)) := rfl
    have hEω_pos : 1 ≤ Module.finrank K' (LinearMap.ker (ρ c - ω • LinearMap.id)) := by
      by_contra h0
      have hzero : Module.finrank K' (LinearMap.ker (ρ c - ω • LinearMap.id)) = 0 := by omega
      have hW1_top : W1 = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
      have hρc1 : ρ c = LinearMap.id := by
        ext v
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hW1_top ▸ Submodule.mem_top))
      exact threeCycleAlt_ne_one hab had hbd (hinj (hρc1.trans (map_one ρ).symm))
    have hdim_range := hdecomp.finrank_range_sub_id
    omega
  refine ⟨hdim_range_eq2, fun g hdisj v hv => ?_⟩
  have hg_sub : g.val.supportFinset ⊆ T := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisj hx⟩
  obtain ⟨y, hy⟩ := (alternatingGroup.mem_range_ofSubtype_iff T g).mpr hg_sub
  have hg_eq : embT ((Equiv.altCongrHom eT).symm y) = g := by
    change alternatingGroup.ofSubtype T (Equiv.altCongrHom eT ((Equiv.altCongrHom eT).symm y)) = g
    rw [MulEquiv.apply_symm_apply, hy]
  rw [← hg_eq]
  exact hT_triv_range _ v hv

/-- Embedding `A₅` into `Aₙ` along an injective 5-tuple `f : Fin 5 → Fin n` maps each generator
3-cycle `(0 1 i)` to `(f 0, f 1, f i)`. -/
private theorem exists_embedA5_threeCycles {f : Fin 5 → Fin n} (hf : Function.Injective f) :
    ∃ emb : alternatingGroup (Fin 5) →* alternatingGroup (Fin n),
      ∀ (i : Fin 5) (_ : (0 : Fin 5) ≠ i) (hi1 : (1 : Fin 5) ≠ i),
        emb (threeCycleAlt 0 1 i (by decide) hi1) =
          threeCycleAlt (f 0) (f 1) (f i) (hf.ne (by decide)) (hf.ne hi1) := by
  classical
  let S5 : Finset (Fin n) := Finset.univ.image f
  let e5 : Fin 5 ≃ S5 :=
    { toFun := fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      invFun := fun x => Classical.choose (Finset.mem_image.mp x.property)
      left_inv := fun i => hf
        (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem f (Finset.mem_univ i)))).right
      right_inv := fun x => Subtype.ext
        (Classical.choose_spec (Finset.mem_image.mp x.property)).right }
  let emb : alternatingGroup (Fin 5) →* alternatingGroup (Fin n) :=
    (alternatingGroup.ofSubtype S5).comp (Equiv.altCongrHom e5).toMonoidHom
  refine ⟨emb, fun i hi0 hi1 => ?_⟩
  apply Subtype.ext
  ext x
  by_cases hx : x ∈ S5
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    have h1 : (emb (threeCycleAlt 0 1 i (by decide) hi1)).val (f j) =
        f ((threeCycleAlt 0 1 i (by decide) hi1).val j) := by
      change Equiv.Perm.ofSubtype
        ((Equiv.altCongrHom e5 (threeCycleAlt 0 1 i (by decide) hi1)).val) (f j) = _
      have hj : f j = (e5 j).val := rfl
      rw [hj, Equiv.Perm.ofSubtype_apply_coe]
      simp only [Equiv.altCongrHom_apply_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rfl
    rw [h1]
    by_cases hj0 : j = 0
    · subst hj0
      rw [threeCycleAlt_apply_a (by decide) hi0 hi1,
        threeCycleAlt_apply_a (hf.ne (by decide)) (hf.ne hi0) (hf.ne hi1)]
    · by_cases hj1 : j = 1
      · subst hj1
        rw [threeCycleAlt_apply_b (by decide) hi0 hi1,
          threeCycleAlt_apply_b (hf.ne (by decide)) (hf.ne hi0) (hf.ne hi1)]
      · by_cases hji : j = i
        · subst hji
          rw [threeCycleAlt_apply_c (by decide) hi1,
            threeCycleAlt_apply_c (hf.ne (by decide)) (hf.ne hi1)]
        · rw [threeCycleAlt_apply_other (by decide) hi1 hj0 hj1 hji,
            threeCycleAlt_apply_other (hf.ne (by decide)) (hf.ne hi1)
              (hf.ne hj0) (hf.ne hj1) (hf.ne hji)]
  · have h1 : (emb (threeCycleAlt 0 1 i (by decide) hi1)).val x = x :=
      Equiv.Perm.ofSubtype_apply_of_not_mem _ hx
    have hxa : x ≠ f 0 := fun h => hx (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ 0))
    have hxb : x ≠ f 1 := fun h => hx (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ 1))
    have hxc : x ≠ f i := fun h => hx (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
    rw [h1, threeCycleAlt_apply_other _ _ hxa hxb hxc]

/-- Stage 2 obstruction (`n ≥ 8`): in a faithful representation where every 3-cycle satisfies
`ThreeCycleRankTwo`, the subspace `U (m + 1) = range (ρ (0 1 m+1) - id)` cannot lie inside the
previous span `⨆_{2 ≤ k ≤ m} U k` for `2 ≤ m` and `m + 1 ≤ n - 4`, because otherwise the embedded
`A₅` on `{0, 1, m+1, m+2, m+3}` preserves the 2-dimensional space `U (m + 1)` and acts trivially
there, forcing `ρ (0 1 m+1) = id`. -/
private theorem not_range_le_prev_chain [CharZero K] [Module.Finite K V]
    (hn8 : 8 ≤ n) {ρ : alternatingGroup (Fin n) →* (V →ₗ[K] V)}
    (hinj : Function.Injective ρ)
    (htc : ∀ (a b d : Fin n) (hab : a ≠ b) (_ : a ≠ d) (hbd : b ≠ d),
      ThreeCycleRankTwo ρ a b d hab hbd)
    {m : ℕ} (hm_ge2 : 2 ≤ m) (hm_le : m + 1 ≤ n - 4)
    (hsub : LinearMap.range (ρ (threeCycleAlt ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨m + 1, by omega⟩
      (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega))) - LinearMap.id) ≤
      ⨆ (k : ℕ) (hk1 : 2 ≤ k) (_ : k ≤ m) (hk2 : k < n),
        LinearMap.range (ρ (threeCycleAlt ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨k, hk2⟩
          (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega))) - LinearMap.id)) :
    False := by
  let r : ∀ k : ℕ, 2 ≤ k → k < n → alternatingGroup (Fin n) := fun k _ hk2 =>
    threeCycleAlt ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨k, hk2⟩
      (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega))
  let U : ∀ k : ℕ, 2 ≤ k → k < n → Submodule K V := fun k hk1 hk2 =>
    LinearMap.range (ρ (r k hk1 hk2) - LinearMap.id)
  let c' : alternatingGroup (Fin n) :=
    threeCycleAlt ⟨m + 1, by omega⟩ ⟨m + 2, by omega⟩ ⟨m + 3, by omega⟩
      (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega))
  -- `c' = (m+1 m+2 m+3)` fixes every `U k` for `2 ≤ k ≤ m`, hence fixes `W₀ := U (m + 1)`
  let W0 := U (m + 1) (by omega) (by omega)
  have hc'_fix_W0 : ∀ v ∈ W0, ρ c' v = v := by
    have hle_ker := iSup_range_threeCycle_le_ker htc hm_ge2 (p := m + 1) (q := m + 2) (r := m + 3)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    intro v hv
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle_ker (hsub hv)))
  -- Conjugating by `c'` forces `U (m + 2) = U (m + 3) = W₀`, so `A₅` preserves `W₀`
  have hc0 : c'.val ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    threeCycleAlt_apply_other _ _ (mt Fin.mk.inj (by omega))
      (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega))
  have hc1 : c'.val ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
    threeCycleAlt_apply_other _ _ (mt Fin.mk.inj (by omega))
      (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega))
  have hconj_r : ∀ (j1 j2 : ℕ) (hj1 : 2 ≤ j1) (hj1n : j1 < n)
      (hj2 : 2 ≤ j2) (hj2n : j2 < n),
      c'.val ⟨j1, hj1n⟩ = ⟨j2, hj2n⟩ →
      c' * r j1 hj1 hj1n * c'⁻¹ = r j2 hj2 hj2n := by
    intro j1 j2 hj1 hj1n hj2 hj2n hcj
    dsimp only [r]
    rw [threeCycleAlt_conj c' (mt Fin.mk.inj (by omega))
      (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega))]
    apply Subtype.ext
    simp only [threeCycleAlt, hc0, hc1, hcj]
  have hconj12 : c' * r (m + 1) (by omega) (by omega) * c'⁻¹ = r (m + 2) (by omega) (by omega) :=
    hconj_r (m + 1) (m + 2) (by omega) (by omega) (by omega) (by omega)
      (threeCycleAlt_apply_a _ (mt Fin.mk.inj (by omega)) _)
  have hconj23 : c' * r (m + 2) (by omega) (by omega) * c'⁻¹ = r (m + 3) (by omega) (by omega) :=
    hconj_r (m + 2) (m + 3) (by omega) (by omega) (by omega) (by omega)
      (threeCycleAlt_apply_b _ (mt Fin.mk.inj (by omega)) _)
  have hU2_eq : U (m + 2) (by omega) (by omega) = W0 :=
    range_sub_id_conj_eq_of_fix ρ hconj12 hc'_fix_W0
  have hU3_eq : U (m + 3) (by omega) (by omega) = W0 :=
    (range_sub_id_conj_eq_of_fix ρ hconj23 fun v hv => hc'_fix_W0 v (hU2_eq ▸ hv)).trans hU2_eq
  have hpres_r : ∀ (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j < n),
      U j hj1 hj2 = W0 → ∀ v ∈ W0, ρ (r j hj1 hj2) v ∈ W0 := by
    intro j hj1 hj2 hEq v hv
    have hsub_mem : ρ (r j hj1 hj2) v - v ∈ W0 := hEq ▸ ⟨v, rfl⟩
    have hadd := Submodule.add_mem W0 hsub_mem hv
    rwa [sub_add_cancel] at hadd
  -- Embed `A₅` on `{0, 1, m+1, m+2, m+3}` into `Aₙ` and verify it preserves `W₀`
  let f5 : Fin 5 → Fin n :=
    ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩, ⟨m + 3, by omega⟩]
  have hf5_inj : Function.Injective f5 := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    have hv := congrArg Fin.val hEq
    have hval : ∀ (k : ℕ) (hk : k < 5),
        (f5 ⟨k, hk⟩).val = if k = 0 then 0 else if k = 1 then 1 else m + k - 1 := by
      intro k hk
      match k with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | 4 => rfl
    rw [hval i hi, hval j hj] at hv
    apply Fin.ext
    dsimp only
    split_ifs at hv <;> omega
  obtain ⟨emb5, hemb5_r⟩ := exists_embedA5_threeCycles hf5_inj
  have hA5_pres : ∀ g : alternatingGroup (Fin 5), ∀ v ∈ W0, ρ (emb5 g) v ∈ W0 := by
    let Hpres : Subgroup (alternatingGroup (Fin 5)) :=
      { carrier := {g | ∀ v ∈ W0, ρ (emb5 g) v ∈ W0 ∧ ρ (emb5 g⁻¹) v ∈ W0}
        mul_mem' := fun {a b} ha hb => by
          intro v hv
          rw [Set.mem_ofPred_eq] at ha hb
          refine ⟨?_, ?_⟩
          · rw [map_mul, map_mul, mul_apply_eq_comp]
            exact (ha _ (hb v hv).left).left
          · rw [mul_inv_rev, map_mul, map_mul, mul_apply_eq_comp]
            exact (hb _ (ha v hv).right).right
        one_mem' := by
          intro v hv
          rw [inv_one, map_one, map_one, one_apply_eq_self]
          exact ⟨hv, hv⟩
        inv_mem' := fun {a} ha => by
          intro v hv
          rw [inv_inv]
          exact ⟨(ha v hv).right, (ha v hv).left⟩ }
    have hgen_pres : ∀ (i : Fin 5) (hi0 : (0 : Fin 5) ≠ i) (hi1 : (1 : Fin 5) ≠ i),
        (∀ v ∈ W0, ρ (emb5 (threeCycleAlt 0 1 i (by decide) hi1)) v ∈ W0) →
        threeCycleAlt 0 1 i (by decide) hi1 ∈ Hpres := by
      intro i hi0 hi1 hfwd v hv
      refine ⟨hfwd v hv, ?_⟩
      have hsq : (threeCycleAlt 0 1 i (by decide) hi1)⁻¹ =
          threeCycleAlt 0 1 i (by decide) hi1 * threeCycleAlt 0 1 i (by decide) hi1 := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_two, ← pow_succ', threeCycleAlt_pow_three (by decide) hi0 hi1]
      rw [hsq, map_mul, map_mul, mul_apply_eq_comp]
      exact hfwd _ (hfwd v hv)
    have htop : Hpres = ⊤ := by
      rw [eq_top_iff, ← closure_three_3cycles_eq_top_A5, Subgroup.closure_le]
      rintro g (rfl | rfl | rfl)
      · exact hgen_pres 2 (by decide) (by decide) (by
          rw [hemb5_r 2 (by decide) (by decide)]
          exact hpres_r (m + 1) (by omega) (by omega) rfl)
      · exact hgen_pres 3 (by decide) (by decide) (by
          rw [hemb5_r 3 (by decide) (by decide)]
          exact hpres_r (m + 2) (by omega) (by omega) hU2_eq)
      · exact hgen_pres 4 (by decide) (by decide) (by
          rw [hemb5_r 4 (by decide) (by decide)]
          exact hpres_r (m + 3) (by omega) (by omega) hU3_eq)
    intro g v hv
    exact ((htop ▸ Subgroup.mem_top g : g ∈ Hpres) v hv).left
  -- Since `dim W₀ = 2 < 3 = d(A₅)`, `A₅` acts trivially on `W₀`, forcing `ρ (r (m + 1)) = id`
  let ρ5 := restrictRep ρ emb5 W0 hA5_pres
  have hW0_dim2 : Module.finrank K W0 = 2 :=
    (htc ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨m + 1, by omega⟩
      (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega))
      (mt Fin.mk.inj (by omega))).finrank_range
  have hρ5_triv : ∀ g : alternatingGroup (Fin 5), ρ5 g = LinearMap.id := by
    by_contra hne
    push Not at hne
    have h3_le := three_le_finrank_of_nontrivial_rep_A5 ρ5 hne
    omega
  let g2 := threeCycleAlt (0 : Fin 5) 1 2 (by decide) (by decide)
  have hg2_eq : emb5 g2 = r (m + 1) (by omega) (by omega) := hemb5_r 2 (by decide) (by decide)
  have hfix_W0 : ∀ v ∈ W0, ρ (r (m + 1) (by omega) (by omega)) v = v := by
    intro v hv
    have h := congrArg (fun L : W0 →ₗ[K] W0 => (L ⟨v, hv⟩).val) (hρ5_triv g2)
    change ρ (emb5 g2) v = v at h
    rwa [hg2_eq] at h
  have hR13 : (ρ (r (m + 1) (by omega) (by omega))) ^ 3 = 1 := by
    rw [← map_pow, threeCycleAlt_pow_three (mt Fin.mk.inj (by omega))
      (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega)), map_one]
  have hrm1_id : ρ (r (m + 1) (by omega) (by omega)) = LinearMap.id :=
    eq_id_of_pow_three_of_fixes_range_sub_id hR13 hfix_W0
  exact threeCycleAlt_ne_one (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega))
    (mt Fin.mk.inj (by omega)) (hinj (hrm1_id.trans (map_one ρ).symm))

end AlternatingInduction

/-! ### Headlines for Alternating Groups `Aₙ` -/

/-- **Alternating-Group Quasirandomness (`∀ n ≥ 5`):** `Aₙ` is `(n - 2)`-quasirandom (unit-exact at
`n = 5`, where `d(A₅) = 3`!). -/
theorem isQuasirandomGroup_alternatingGroup {n : ℕ} (hn : 5 ≤ n) :
    IsQuasirandomGroup (n - 2) (alternatingGroup (Fin n)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [isQuasirandomGroup_iff_forall_nontrivial_rep]
    intro K _ _ _ V _ _ _ ρ hnt
    by_cases hn5 : n = 5
    · subst hn5
      exact three_le_finrank_of_nontrivial_rep_A5 ρ hnt
    · by_cases hn6 : n = 6
      · subst hn6
        exact four_le_finrank_of_nontrivial_rep_A6 ρ hnt
      · by_cases hn7 : n = 7
        · subst hn7
          exact five_le_finrank_of_nontrivial_rep_A7 ρ hnt
        · have hn8 : 8 ≤ n := by omega
          have hinj := injective_of_nontrivial_rep_alternatingGroup hn ρ hnt
          by_contra hlt
          have hdim_le : Module.finrank K V ≤ n - 3 := by omega
          obtain ⟨ω, hω⟩ := exists_isPrimitiveCubeRoot K
          have hT_qr : IsQuasirandomGroup (n - 5) (alternatingGroup (Fin (n - 3))) := by
            have hih := ih (n - 3) (by omega) (by omega)
            have hsub : n - 3 - 2 = n - 5 := by omega
            rwa [hsub] at hih
          have htc : ∀ (a b d : Fin n) (hab : a ≠ b) (_ : a ≠ d) (hbd : b ≠ d),
              ThreeCycleRankTwo ρ a b d hab hbd :=
            threeCycleRankTwo_of_finrank_le hn8 hinj hdim_le hT_qr hω
          -- Build the ascending chain `V_m = ⨆_{2 ≤ k ≤ m} range (ρ (0 1 k) - id)`
          let U : ∀ k : ℕ, 2 ≤ k → k < n → Submodule K V := fun k _ hk2 =>
            LinearMap.range (ρ (threeCycleAlt ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨k, hk2⟩
              (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega))) - LinearMap.id)
          let Vm : ℕ → Submodule K V := fun m =>
            ⨆ (k : ℕ) (hk1 : 2 ≤ k) (_ : k ≤ m) (hk2 : k < n), U k hk1 hk2
          have hVm_dim : ∀ m : ℕ, 2 ≤ m → m ≤ n - 4 → m ≤ Module.finrank K (Vm m) := by
            intro m hm2 hmn
            induction m with
            | zero => omega
            | succ m ihm =>
              by_cases hm_eq2 : m + 1 = 2
              · have hU2_le : U 2 (le_refl 2) (by omega) ≤ Vm (m + 1) :=
                  le_iSup_of_le 2 (le_iSup_of_le (le_refl 2)
                    (le_iSup_of_le (by omega) (le_iSup_of_le (by omega) le_rfl)))
                have hU2_dim : Module.finrank K (U 2 (le_refl 2) (by omega)) = 2 :=
                  (htc ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
                    (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega))
                    (mt Fin.mk.inj (by omega))).finrank_range
                have hle := Submodule.finrank_mono hU2_le
                omega
              · have hm_ge2 : 2 ≤ m := by omega
                have hih := ihm hm_ge2 (by omega)
                have hVm_le : Vm m ≤ Vm (m + 1) :=
                  iSup_le fun k => iSup_le fun hk2 => iSup_le fun hkm => iSup_le fun hkn =>
                    le_iSup_of_le k (le_iSup_of_le hk2 (le_iSup_of_le (by omega)
                      (le_iSup_of_le hkn le_rfl)))
                have hU_le_succ : U (m + 1) (by omega) (by omega) ≤ Vm (m + 1) :=
                  le_iSup_of_le (m + 1) (le_iSup_of_le (by omega)
                    (le_iSup_of_le (le_refl _) (le_iSup_of_le (by omega) le_rfl)))
                have hnot_sub : ¬ U (m + 1) (by omega) (by omega) ≤ Vm m :=
                  not_range_le_prev_chain hn8 hinj htc hm_ge2 hmn
                have hlt_sub : Vm m < Vm (m + 1) :=
                  lt_of_le_of_ne hVm_le fun hEq => hnot_sub (hEq ▸ hU_le_succ)
                have hlt_dim := Submodule.finrank_lt_finrank_of_lt hlt_sub
                omega
          -- `V_{n-4}` lies inside `ker (ρ c* - id)` for the disjoint 3-cycle `c* = (n-3 n-2 n-1)`
          let cStar : alternatingGroup (Fin n) :=
            threeCycleAlt ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
              (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega))
          have hVm_le_ker : Vm (n - 4) ≤ LinearMap.ker (ρ cStar - LinearMap.id) :=
            iSup_range_threeCycle_le_ker htc (by omega) (p := n - 3) (q := n - 2) (r := n - 1)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)
          have hcStar3 : (ρ cStar) ^ 3 = 1 := by
            rw [← map_pow, threeCycleAlt_pow_three (mt Fin.mk.inj (by omega))
              (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega)), map_one]
          have hdecompStar := orderThreeEigenspaceDecomp hcStar3 hω
          have hcStar_dim2 : Module.finrank K (LinearMap.range (ρ cStar - LinearMap.id)) = 2 :=
            (htc ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
              (mt Fin.mk.inj (by omega)) (mt Fin.mk.inj (by omega))
              (mt Fin.mk.inj (by omega))).finrank_range
          have hker_ge : n - 4 ≤ Module.finrank K (LinearMap.ker (ρ cStar - LinearMap.id)) :=
            le_trans (hVm_dim (n - 4) (by omega) (le_refl _)) (Submodule.finrank_mono hVm_le_ker)
          have hdimV := hdecompStar.finrank_eq
          have hdimr := hdecompStar.finrank_range_sub_id
          omega

/-- **Icosahedral Exactness at `n = 5`:** `A₅` is `3`-quasirandom but NOT `4`-quasirandom, proving
that the uniform `n ≥ 5` bound `n - 2` cannot be raised to `n - 1` at `n = 5`. -/
theorem not_isQuasirandomGroup_four_alternatingGroup_five :
    ¬ IsQuasirandomGroup 4 (alternatingGroup (Fin 5)) := by
  intro hG
  rw [isQuasirandomGroup_iff_forall_nontrivial_rep] at hG
  let ρ : alternatingGroup (Fin 5) →* ((Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) :=
    ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 3)).toMonoidHom.comp
      Complex.ofRealHom.mapMatrix.toMonoidHom).comp
      (Matrix.SpecialLinearGroup.coeMonoidHom.comp Cslib.icosahedralRep)
  have hnt : ∃ g : alternatingGroup (Fin 5), ρ g ≠ LinearMap.id := by
    refine ⟨threeCycleAlt (0 : Fin 5) 1 2 (by decide) (by decide), fun hEq =>
      threeCycleAlt_ne_one (a := (0 : Fin 5)) (b := 1) (c := 2) (by decide) (by decide) (by decide)
        (Cslib.icosahedralRep_injective <| Subtype.ext ?_)⟩
    rw [map_one, Matrix.SpecialLinearGroup.coe_one]
    have hmat_eq : Complex.ofRealHom.mapMatrix
        ((Matrix.SpecialLinearGroup.coeMonoidHom (Cslib.icosahedralRep _))) = 1 :=
      Matrix.toLinAlgEquiv'.injective (hEq.trans Matrix.toLinAlgEquiv'_one.symm)
    exact Matrix.map_injective Complex.ofReal_injective
      (hmat_eq.trans (map_one Complex.ofRealHom.mapMatrix).symm)
  have hle := hG ℂ (Fin 3 → ℂ) ρ hnt
  rw [Module.finrank_fin_fun] at hle
  omega

/-- Standard `(n - 1)`-dimensional permutation ceiling: `Aₙ` is never `n`-quasirandom
(`∀ n ≥ 3`). -/
theorem not_isQuasirandomGroup_alternatingGroup {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsQuasirandomGroup n (alternatingGroup (Fin n)) := by
  intro hG
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := mt Fin.mk.inj (by omega)
  have h02 : i0 ≠ i2 := mt Fin.mk.inj (by omega)
  have h12 : i1 ≠ i2 := mt Fin.mk.inj (by omega)
  let c := threeCycleAlt i0 i1 i2 h01 h12
  have hnt : ∃ (g : alternatingGroup (Fin n)) (x : Fin n),
      (alternatingGroup (Fin n)).subtype g⁻¹ x ≠ x := by
    refine ⟨c, i0, ?_⟩
    have hc_inv0 : c.val⁻¹ i0 = i2 :=
      Equiv.Perm.inv_eq_iff_eq.mpr (threeCycleAlt_apply_c h01 h12).symm
    change c.val⁻¹ i0 ≠ i0
    rw [hc_inv0]
    exact h02.symm
  have hle := hG.le_card_sub_one_of_nontrivial_permRep (alternatingGroup (Fin n)).subtype hnt
  rw [Fintype.card_fin] at hle
  omega

end Cslib.GroupTheory
