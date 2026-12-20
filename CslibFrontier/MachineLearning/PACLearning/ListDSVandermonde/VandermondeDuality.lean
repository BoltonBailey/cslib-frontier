/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Vandermonde Zero-Marginal Duality for List-DS Dimension

Proves the Vandermonde zero-marginal vanishing theorem over any field `K` and arbitrary label
type `β`, and derives the Vandermonde-junta spanning theorem (`span_vjGen_eq_top`) that drives
both the exact non-uniform Sauer–Shelah–DS growth bound and the sharp `L`-list one-inclusion
hypergraph excess bound.

## Main definitions

- `activeEmbed C`: canonical injection of `activeLabels C` into `ℚ`.
- `vjGen C ψ A σ t`: degree-`(≤ d, < L)` Vandermonde-junta generator on `C → K`.

## Main results

- `zero_vandermonde_marginals_eq_zero` (**Theorem 1**): over any field `K`, if
  `HasListDSDimLe L d (↑C)` (`L ≥ 1`) and `ψ : β → K` is injective on `activeLabels C`, then any
  weight `w : C → K` whose degree-`(≤ d, < L)` Vandermonde-junta marginals vanish must satisfy
  `w = 0`.
- `span_vjGen_eq_top`: the degree-`(≤ d, < L)` Vandermonde-junta generators span `C → K`.
- `vandermonde_span_of_inj`: finite Vandermonde polynomial interpolation over any field `K`.
-/

public section

open Finset BigOperators

namespace Cslib.MachineLearning.PACLearning

private theorem det_vandermonde_ne_zero {K : Type*} [Field K] {r : ℕ}
    (v : Fin r → K) (hv : Function.Injective v) :
    (Matrix.vandermonde v).det ≠ 0 := by
  rw [Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  rw [Finset.mem_Ioi] at hj
  exact sub_ne_zero.mpr fun h => (ne_of_gt hj) (hv h)

private theorem vandermonde_zero_of_moments_zero {K : Type*} [Field K]
    {m L : ℕ} (hm : m ≤ L) (v : Fin m → K) (hv : Function.Injective v)
    (w : Fin m → K) (hw : ∀ s : Fin L, ∑ k : Fin m, (v k) ^ (s : ℕ) * w k = 0) :
    ∀ k : Fin m, w k = 0 := by
  let M := Matrix.transpose (Matrix.vandermonde v)
  have hmul : M.mulVec w = 0 := funext fun s => by
    simpa only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply] using hw ⟨s.val, lt_of_lt_of_le s.isLt hm⟩
  have hdetT : M.det ≠ 0 := by
    simpa only [M, Matrix.det_transpose] using det_vandermonde_ne_zero v hv
  have hw0 : w = 0 := by
    rw [← Matrix.one_mulVec w, ← Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdetT),
      ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
  exact fun k => congrFun hw0 k

/-- Vandermonde interpolation: for `r` pairwise distinct nodes `v : Fin r → K` in any field `K`,
every target vector `g : Fin r → K` is realized by a degree-`< r` polynomial in `v`. -/
theorem vandermonde_span_of_inj {K : Type*} [Field K] {r : ℕ}
    (v : Fin r → K) (hv : Function.Injective v) (g : Fin r → K) :
    ∃ a : Fin r → K, ∀ k : Fin r, ∑ s : Fin r, a s * (v k) ^ (s : ℕ) = g k := by
  let M := Matrix.vandermonde v
  refine ⟨M⁻¹.mulVec g, fun k => ?_⟩
  have hmul : M.mulVec (M⁻¹.mulVec g) = g := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M
      (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero v hv)), Matrix.one_mulVec]
  simpa only [M, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm] using
    congrFun hmul k

private theorem filter_eq_on_univ_eq_singleton {ι β : Type*} [Fintype ι] [DecidableEq β]
    {C : Finset (ι → β)} {c : ι → β} (hcC : c ∈ C) :
    C.filter (fun c' => ∀ a : (Finset.univ : Finset ι), c' a.val = c a.val) = {c} :=
  Finset.ext fun c' => by
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ => funext fun i => h ⟨i, Finset.mem_univ i⟩,
      fun h => h.symm ▸ ⟨hcC, fun _ => rfl⟩⟩

private theorem projected_vandermonde_marginals_zero {K ι β : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] [DecidableEq β] {L d : ℕ} (C : Finset (ι → β)) (ψ : β → K)
    (w : (ι → β) → K)
    (hzero : ∀ (A : Finset ι), A.card ≤ d → ∀ (σ : A → β) (t : ι → Fin L),
      ∑ c ∈ C.filter (fun c => ∀ a : A, c a.val = σ a),
        w c * ∏ j ∈ Aᶜ, (ψ (c j)) ^ (t j : ℕ) = 0)
    (i : ι) (s : Fin L) [DecidableEq ({j : ι // j ≠ i} → β)]
    (A' : Finset {j : ι // j ≠ i}) (hA' : A'.card ≤ d)
    (σ' : A' → β) (t' : {j : ι // j ≠ i} → Fin L) :
    let C' := C.image (dropCoord i)
    let w' : ({j : ι // j ≠ i} → β) → K := fun u' =>
      if u' ∈ C' then ∑ c ∈ C.filter (fun c => dropCoord i c = u'), w c * (ψ (c i)) ^ (s : ℕ)
      else 0
    ∑ u' ∈ C'.filter (fun u' => ∀ a : A', u' a.val = σ' a),
      w' u' * ∏ j ∈ A'ᶜ, (ψ (u' j)) ^ (t' j : ℕ) = 0 := by
  classical
  intro C' w'
  let ι' := {j : ι // j ≠ i}
  let A : Finset ι := A'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hiA : i ∉ A := fun hi => by
    rcases Finset.mem_map.mp hi with ⟨x, _, hx⟩
    exact x.property hx
  have hmemA' (a : A) : (⟨a.val, fun h => hiA (h ▸ a.property)⟩ : ι') ∈ A' := by
    rcases Finset.mem_map.mp a.property with ⟨x, hx, hxa⟩
    exact (Subtype.ext hxa.symm : (⟨a.val, fun h => hiA (h ▸ a.property)⟩ : ι') = x) ▸ hx
  let σ : A → β := fun a => σ' ⟨⟨a.val, fun h => hiA (h ▸ a.property)⟩, hmemA' a⟩
  let t : ι → Fin L := fun j => if h : j = i then s else t' ⟨j, h⟩
  have hstep1 :
      ∑ u' ∈ C'.filter (fun u' => ∀ a : A', u' a.val = σ' a),
        w' u' * ∏ j ∈ A'ᶜ, (ψ (u' j)) ^ (t' j : ℕ) =
      ∑ u' ∈ C'.filter (fun u' => ∀ a : A', u' a.val = σ' a),
        ∑ c ∈ C.filter (fun c => dropCoord i c = u'), w c * ∏ j ∈ Aᶜ, (ψ (c j)) ^ (t j : ℕ) :=
    Finset.sum_congr rfl fun u' hu' => by
      simp only [w', (Finset.mem_filter.mp hu').1, ↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [mul_assoc,
        ← Finset.mul_prod_erase Aᶜ (fun j => (ψ (c j)) ^ (t j : ℕ)) (Finset.mem_compl.mpr hiA),
        show t i = s by simp only [t, ↓reduceDIte]]
      congr 2
      refine Finset.prod_bij (fun (j : ι') _ => j.val)
        (fun j hj => Finset.mem_erase.mpr ⟨j.property, Finset.mem_compl.mpr fun hjA => by
          rcases Finset.mem_map.mp hjA with ⟨x, hx, hxj⟩
          exact (Finset.mem_compl.mp hj) ((Subtype.ext hxj.symm : j = x) ▸ hx)⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun j hj => by
          rcases Finset.mem_erase.mp hj with ⟨hji, hjAc⟩
          exact ⟨⟨j, hji⟩, Finset.mem_compl.mpr fun hjA' =>
            (Finset.mem_compl.mp hjAc) (Finset.mem_map.mpr ⟨⟨j, hji⟩, hjA', rfl⟩), rfl⟩)
        fun j _ => by
          simp only [t, j.property, ↓reduceDIte, Subtype.coe_eta]
          exact congrArg (fun b => ψ b ^ (t' j : ℕ)) (congrFun (Finset.mem_filter.mp hc).2 j).symm
  rw [hstep1, ← Finset.sum_biUnion fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)]
  convert hzero A (by simpa only [A, Finset.card_map] using hA') σ t using 2
  ext c
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  exact ⟨fun ⟨_, ⟨_, hu'σ⟩, hcC, hcu⟩ => ⟨hcC, fun a => by
      simpa only [← hcu, dropCoord, σ] using
        hu'σ ⟨⟨a.val, fun h => hiA (h ▸ a.property)⟩, hmemA' a⟩⟩,
    fun ⟨hcC, hcσ⟩ => ⟨dropCoord i c, ⟨Finset.mem_image_of_mem _ hcC, fun a => by
      simpa only [dropCoord, σ] using
        hcσ ⟨a.val.val, Finset.mem_map.mpr ⟨a.val, a.property, rfl⟩⟩⟩, hcC, rfl⟩⟩

private theorem support_isListPseudoCube_of_zero_fiber_moments {K ι β : Type*} [Field K]
    [DecidableEq K] [Fintype ι] [DecidableEq ι] [DecidableEq β] {L : ℕ} (C : Finset (ι → β))
    (ψ : β → K) (hψ : Set.InjOn ψ (activeLabels C : Set β)) (w : (ι → β) → K)
    (hmom : ∀ (i : ι) (s : Fin L) (u : {j : ι // j ≠ i} → β),
      u ∈ C.image (dropCoord i) →
      ∑ c ∈ C.filter (fun c => dropCoord i c = u), w c * (ψ (c i)) ^ (s : ℕ) = 0)
    (hPne : (C.filter fun c => w c ≠ 0).Nonempty) :
    IsListPseudoCube L (C.filter fun c => w c ≠ 0) := by
  classical
  let P := C.filter fun c => w c ≠ 0
  refine ⟨hPne, fun f hfP i => ?_⟩
  let F : Finset (ι → β) := P.filter fun g => ∀ j, j ≠ i → g j = f j
  refine ⟨F, Finset.filter_subset _ _, ?_, fun g hg => (Finset.mem_filter.mp hg).2⟩
  by_contra hlt
  let eF : Fin F.card ≃ F := F.equivFin.symm
  let v : Fin F.card → K := fun r => ψ ((eF r).val i)
  let wF : Fin F.card → K := fun r => w (eF r).val
  have hv_inj : Function.Injective v := fun r₁ r₂ hEq => by
    have hmem (r : Fin F.card) : (eF r).val i ∈ activeLabels C :=
      Finset.mem_biUnion.mpr ⟨(eF r).val,
        (Finset.mem_filter.mp (Finset.mem_filter.mp (eF r).property).1).1,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    exact eF.injective <| Subtype.ext <|
      eq_of_eval_eq_of_ne (hψ (hmem r₁) (hmem r₂) hEq) fun j hji =>
      ((Finset.mem_filter.mp (eF r₁).property).2 j hji).trans
        ((Finset.mem_filter.mp (eF r₂).property).2 j hji).symm
  have hF_mom (s : Fin L) : ∑ r : Fin F.card, (v r) ^ (s : ℕ) * wF r = 0 := by
    rw [← hmom i s (dropCoord i f) (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hfP).1)]
    refine (Fintype.sum_equiv eF _ (fun c : F => w c.val * (ψ (c.val i)) ^ (s : ℕ))
      fun _ => by simp only [v, wF, mul_comm]).trans ?_
    rw [Finset.sum_coe_sort F (fun c => w c * (ψ (c i)) ^ (s : ℕ))]
    refine Finset.sum_subset (fun g hg =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1,
        funext fun j => (Finset.mem_filter.mp hg).2 j.val j.property⟩) fun g hg hgnF => ?_
    rcases Finset.mem_filter.mp hg with ⟨hgC, hgd⟩
    have hwg0 : w g = 0 := by_contra fun hnz => hgnF <|
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hgC, hnz⟩, fun j hj => congrFun hgd ⟨j, hj⟩⟩
    simp only [hwg0, zero_mul]
  have hwf0 : w f = 0 := by
    simpa only [wF, Equiv.apply_symm_apply] using
      vandermonde_zero_of_moments_zero (by omega) v hv_inj wF hF_mom
        (eF.symm ⟨f, Finset.mem_filter.mpr ⟨hfP, fun _ _ => rfl⟩⟩)
  exact (Finset.mem_filter.mp hfP).2 hwf0

private theorem zero_vandermonde_marginals_aux {K : Type*} [Field K] {β : Type*} [DecidableEq β]
    {L d : ℕ} (hL : 1 ≤ L) :
    ∀ n : ℕ, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
      ∀ (C : Finset (ι → β)), HasListDSDimLe L d (↑C : ConceptClass ι β) →
      ∀ (ψ : β → K), Set.InjOn ψ (activeLabels C : Set β) →
      ∀ (w : (ι → β) → K),
      (∀ (A : Finset ι), A.card ≤ d → ∀ (σ : A → β) (t : ι → Fin L),
        ∑ c ∈ C.filter (fun c => ∀ a : A, c a.val = σ a),
          w c * ∏ j ∈ Aᶜ, (ψ (c j)) ^ (t j : ℕ) = 0) →
      ∀ c ∈ C, w c = 0 := by
  intro n
  induction n with
  | zero =>
    intro ι _ _ hcard C _ _ _ w hzero c hcC
    have hspec := hzero Finset.univ (by simp only [Finset.card_univ, hcard, Nat.zero_le])
      (fun a => c a.val) (fun _ => ⟨0, hL⟩)
    rw [filter_eq_on_univ_eq_singleton hcC, Finset.sum_singleton] at hspec
    simpa only [Finset.compl_univ, Finset.prod_empty, mul_one] using hspec
  | succ m ih =>
    intro ι _ _ hcard C hC ψ hψ w hzero
    by_cases hmd : m + 1 ≤ d
    · intro c hcC
      have hspec := hzero Finset.univ (by simpa only [Finset.card_univ, hcard] using hmd)
        (fun a => c a.val) (fun _ => ⟨0, hL⟩)
      rw [filter_eq_on_univ_eq_singleton hcC, Finset.sum_singleton] at hspec
      simpa only [Finset.compl_univ, Finset.prod_empty, mul_one] using hspec
    · classical
      have hmom (i : ι) (s : Fin L) (u : {j : ι // j ≠ i} → β) (hu : u ∈ C.image (dropCoord i)) :
          ∑ c ∈ C.filter (fun c => dropCoord i c = u), w c * (ψ (c i)) ^ (s : ℕ) = 0 := by
        let C' := C.image (dropCoord i)
        let w' : ({j : ι // j ≠ i} → β) → K := fun u' =>
          if u' ∈ C' then ∑ c ∈ C.filter (fun c => dropCoord i c = u'), w c * (ψ (c i)) ^ (s : ℕ)
          else 0
        simpa only [w', show u ∈ C' from hu, ↓reduceIte] using ih (by
            simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_unique, hcard]
            omega) C' (hasListDSDimLe_image_dropCoord hC i) ψ
          (hψ.mono (Finset.coe_subset.mpr (activeLabels_image_dropCoord_subset C i))) w'
          (fun A' hA' σ' t' => projected_vandermonde_marginals_zero C ψ w hzero i s A' hA' σ' t')
          u hu
      intro c₀ hc₀C
      by_contra hwc₀
      have hle := hC Finset.univ <|
        listDSShatters_univ_of_isListPseudoCube (Finset.filter_subset _ C) <|
        support_isListPseudoCube_of_zero_fiber_moments C ψ hψ w hmom
          ⟨c₀, Finset.mem_filter.mpr ⟨hc₀C, hwc₀⟩⟩
      rw [Finset.card_univ, hcard] at hle
      exact hmd hle

/-- **Theorem 1 (Vandermonde Zero-Marginal Vanishing Theorem):** Over any field `K` and arbitrary
label type `β`, if `C : Finset (ι → β)` satisfies `HasListDSDimLe L d (↑C)` (`L ≥ 1`) and
`ψ : β → K` is injective on `activeLabels C`, then any weight `w : C → K` whose
degree-`(≤ d, < L)` Vandermonde-junta marginals all vanish must satisfy `w = 0`. -/
theorem zero_vandermonde_marginals_eq_zero {K : Type*} [Field K] {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {L d : ℕ} (hL : 1 ≤ L) {C : Finset (ι → β)} (hC : HasListDSDimLe L d (↑C : ConceptClass ι β))
    (ψ : β → K) (hψ : Set.InjOn ψ (activeLabels C : Set β))
    (w : C → K)
    (hw : ∀ (A : Finset ι), A.card ≤ d → ∀ (σ : A → β) (t : ι → Fin L),
      ∑ c : C, (if ∀ a : A, c.val a.val = σ a then
        w c * ∏ j ∈ Aᶜ, (ψ (c.val j)) ^ (t j : ℕ) else 0) = 0) :
    w = 0 := by
  classical
  let wExt : (ι → β) → K := fun c => if h : c ∈ C then w ⟨c, h⟩ else 0
  have h0 : ∀ c ∈ C, wExt c = 0 :=
    zero_vandermonde_marginals_aux hL (Fintype.card ι) rfl C hC ψ hψ wExt
      fun A hA σ t => by
        rw [← hw A hA σ t, Finset.sum_coe_sort_eq_attach, ← Finset.sum_filter]
        exact Finset.sum_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).1⟩)
          (fun _ hc => Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hc).2⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨c, hcC⟩ hc => ⟨c, Finset.mem_filter.mpr ⟨hcC, (Finset.mem_filter.mp hc).2⟩, rfl⟩)
          fun c hc => by simp only [wExt, (Finset.mem_filter.mp hc).1, ↓reduceDIte]
  exact funext fun ⟨c, hcC⟩ => by simpa only [wExt, hcC, ↓reduceDIte, Pi.zero_apply] using h0 c hcC

/-- Canonical injection of the finite active label set `activeLabels C` into `ℚ`. -/
noncomputable def activeEmbed {ι β : Type*} [Fintype ι] [DecidableEq β]
    (C : Finset (ι → β)) (y : β) : ℚ :=
  open Classical in
  if h : y ∈ activeLabels C then ((activeLabels C).equivFin ⟨y, h⟩ : ℕ) else 0

/-- `activeEmbed C` is injective on `activeLabels C`. -/
theorem activeEmbed_injOn {ι β : Type*} [Fintype ι] [DecidableEq β]
    (C : Finset (ι → β)) : Set.InjOn (activeEmbed C) (activeLabels C : Set β) := by
  classical
  intro y₁ hy₁ y₂ hy₂ hEq
  have hy₁' : y₁ ∈ activeLabels C := hy₁
  have hy₂' : y₂ ∈ activeLabels C := hy₂
  simp only [activeEmbed, hy₁', hy₂', ↓reduceDIte, Nat.cast_inj, Fin.val_inj] at hEq
  exact congrArg Subtype.val ((activeLabels C).equivFin.injective hEq)

/-- Degree-`(≤ d, < L)` Vandermonde-junta generator on `C → K`: indicator of `c|_A = σ`
multiplied by coordinate monomials `∏_{j ∉ A} ψ(c j)^{t j}`. -/
@[expose] noncomputable def vjGen {K : Type*} [Field K] {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] {L : ℕ} (C : Finset (ι → β)) (ψ : β → K)
    (A : Finset ι) (σ : A → β) (t : ι → Fin L) : C → K :=
  fun c => if ∀ a : A, c.val a.val = σ a then ∏ j ∈ Aᶜ, (ψ (c.val j)) ^ (t j : ℕ) else 0

/-- **Vandermonde-Junta Spanning Theorem:** Under `HasListDSDimLe L d (↑C)` (`L ≥ 1`) and
`Set.InjOn ψ (activeLabels C)`, the degree-`(≤ d, < L)` Vandermonde-junta generators span
the entire function space `C → K`. -/
theorem span_vjGen_eq_top {K : Type*} [Field K] {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {L d : ℕ} (hL : 1 ≤ L) {C : Finset (ι → β)} (hC : HasListDSDimLe L d (↑C : ConceptClass ι β))
    (ψ : β → K) (hψ : Set.InjOn ψ (activeLabels C : Set β)) :
    Submodule.span K {f : C → K | ∃ (A : Finset ι) (_ : A.card ≤ d) (σ : A → β) (t : ι → Fin L),
      f = vjGen C ψ A σ t} = ⊤ := by
  classical
  rw [Submodule.eq_top_iff']
  intro f
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφM
  rw [Submodule.mem_dualAnnihilator] at hφM
  let w : C → K := fun c => φ (Pi.single c 1)
  have hφ_eq (g : C → K) : φ g = ∑ c : C, w c * g c := by
    have hg : g = ∑ c : C, g c • Pi.single c (1 : K) := funext fun c => by
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hg]
    rw [map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hw0 : w = 0 := zero_vandermonde_marginals_eq_zero hL hC ψ hψ w fun A hA σ t =>
    (Finset.sum_congr rfl fun c _ => by
      dsimp only [vjGen]
      split_ifs <;> simp).trans <|
      (hφ_eq _).symm.trans (hφM _ (Submodule.subset_span ⟨A, hA, σ, t, rfl⟩))
  simp only [hφ_eq, hw0, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

end Cslib.MachineLearning.PACLearning
