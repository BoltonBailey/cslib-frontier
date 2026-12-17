/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.EngelLieCartan.Sl2Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Weyl's Complete Reducibility, Hard Lefschetz, and Classification of `sl_2(K)`-Representations

This module proves Weyl's complete reducibility theorem, integer weight-space decomposition, Hard
Lefschetz symmetry and unimodality, and the classification of finite-dimensional irreducible
`sl_2(K)`-representations over every characteristic-zero field `K`.

## Main results

* `Cslib.Algebra.LieAndSl2.sl2Rep_weyl_lefschetz_and_classification`: for any finite-dimensional
  `Sl2Rep K V` over `[CharZero K]`, establishes:
  1. Weyl's complete reducibility (every subrepresentation admits an invariant complement),
  2. full integer weight-space decomposition `⨆ w : ℤ, ρ.weightSpace w = ⊤`,
  3. Hard Lefschetz bijectivity of `E^w : V_{-w} → V_w` and weight symmetry,
  4. injectivity of `E` on weights `≤ -1` and surjectivity on weights `≥ -1` (unimodality),
  5. classification of every nontrivial irreducible representation as isomorphic to
     `sl2StdRep K (finrank K V - 1)`.

## Implementation notes

* Weyl's theorem is proved in two stages: first for codimension-1 subrepresentations via the
  Casimir operator (`sl2_weyl_codim_one`), and then for general subrepresentations by passing to
  the `Hom(V, W)` representation `sl2HomRep` (`sl2_weyl_complete_reducibility`).
* Weight decomposition and Hard Lefschetz are proved first on `sl2StdRep K m`
  (`sl2StdRep_lefschetz`) and then lifted to arbitrary finite-dimensional representations by
  strong induction on `finrank K V` splitting off an irreducible summand.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.LieAndSl2

open scoped BigOperators

universe u v w

/-! ### Restriction, quotient, and `Hom` helpers -/

section SubrepOps

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Restricted `sl_2`-representation on a subrepresentation `W`. -/
private def sl2Restrict (ρ : Sl2Rep K V) {W : Submodule K V} (hW : ρ.IsSubrep W) :
    Sl2Rep K W where
  E := ρ.E.restrict hW.map_E
  F := ρ.F.restrict hW.map_F
  H := ρ.H.restrict hW.map_H
  comm_H_E := by
    ext ⟨v, hv⟩
    exact LinearMap.congr_fun ρ.comm_H_E v
  comm_H_F := by
    ext ⟨v, hv⟩
    exact LinearMap.congr_fun ρ.comm_H_F v
  comm_E_F := by
    ext ⟨v, hv⟩
    exact LinearMap.congr_fun ρ.comm_E_F v

/-- Quotient `sl_2`-representation on `V ⧸ W` for a subrepresentation `W`. -/
private def sl2Quot (ρ : Sl2Rep K V) {W : Submodule K V} (hW : ρ.IsSubrep W) :
    Sl2Rep K (V ⧸ W) where
  E := Submodule.mapQ W W ρ.E (fun v hv => hW.map_E v hv)
  F := Submodule.mapQ W W ρ.F (fun v hv => hW.map_F v hv)
  H := Submodule.mapQ W W ρ.H (fun v hv => hW.map_H v hv)
  comm_H_E := by
    apply Submodule.linearMap_qext
    ext v
    change Submodule.Quotient.mk ((ρ.H.comp ρ.E - ρ.E.comp ρ.H) v) =
      Submodule.Quotient.mk (((2 : K) • ρ.E) v)
    rw [ρ.comm_H_E]
  comm_H_F := by
    apply Submodule.linearMap_qext
    ext v
    change Submodule.Quotient.mk ((ρ.H.comp ρ.F - ρ.F.comp ρ.H) v) =
      Submodule.Quotient.mk (((-2 : K) • ρ.F) v)
    rw [ρ.comm_H_F]
  comm_E_F := by
    apply Submodule.linearMap_qext
    ext v
    change Submodule.Quotient.mk ((ρ.E.comp ρ.F - ρ.F.comp ρ.E) v) =
      Submodule.Quotient.mk (ρ.H v)
    rw [ρ.comm_E_F]

private lemma sl2_isSubrep_map_subtype {ρ : Sl2Rep K V} {W : Submodule K V} (hW : ρ.IsSubrep W)
    {U : Submodule K W} (hU : (sl2Restrict ρ hW).IsSubrep U) :
    ρ.IsSubrep (U.map W.subtype) :=
  ⟨by rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨ρ.E w.val, hW.map_E w.val w.property⟩, hU.map_E w hw, rfl⟩,
   by rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨ρ.F w.val, hW.map_F w.val w.property⟩, hU.map_F w hw, rfl⟩,
   by rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨ρ.H w.val, hW.map_H w.val w.property⟩, hU.map_H w hw, rfl⟩⟩

private def actHom {W : Type w} [AddCommGroup W] [Module K W]
    (X : Module.End K V) (XW : Module.End K W) : Module.End K (V →ₗ[K] W) where
  toFun f := XW.comp f - f.comp X
  map_add' f g := by
    ext v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add]
    abel
  map_smul' c f := by
    ext v
    simp [map_smul, smul_sub]

private lemma actHom_comm {W : Type w} [AddCommGroup W] [Module K W]
    (A₁ B₁ : Module.End K V) (A₂ B₂ : Module.End K W) :
    (actHom A₁ A₂).comp (actHom B₁ B₂) - (actHom B₁ B₂).comp (actHom A₁ A₂) =
      actHom (A₁.comp B₁ - B₁.comp A₁) (A₂.comp B₂ - B₂.comp A₂) := by
  ext f v
  simp only [actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
    LinearMap.comp_apply, map_sub]
  abel

private lemma actHom_smul {W : Type w} [AddCommGroup W] [Module K W]
    (c : K) (A₁ : Module.End K V) (A₂ : Module.End K W) :
    actHom (c • A₁) (c • A₂) = c • actHom A₁ A₂ := by
  ext f v
  simp [actHom, map_smul, smul_sub]

/-- Natural `sl_2`-representation on `V →ₗ[K] W` via `(X · f)(v) = X_W(f v) - f(X_V v)`. -/
private def sl2HomRep {W : Type w} [AddCommGroup W] [Module K W]
    (ρ₁ : Sl2Rep K V) (ρ₂ : Sl2Rep K W) : Sl2Rep K (V →ₗ[K] W) where
  E := actHom ρ₁.E ρ₂.E
  F := actHom ρ₁.F ρ₂.F
  H := actHom ρ₁.H ρ₂.H
  comm_H_E := by rw [actHom_comm, ρ₁.comm_H_E, ρ₂.comm_H_E, actHom_smul]
  comm_H_F := by rw [actHom_comm, ρ₁.comm_H_F, ρ₂.comm_H_F, actHom_smul]
  comm_E_F := by rw [actHom_comm, ρ₁.comm_E_F, ρ₂.comm_E_F]

end SubrepOps

/-! ### Weyl's complete reducibility theorem -/

section Weyl

variable {K : Type u} [Field K] [CharZero K]

omit [CharZero K] in
/-- If `f : V →ₗ[K] W` restricts to nonzero scalar multiplication `c • ·` on `W ≤ V`,
then `IsCompl W (LinearMap.ker f)`. -/
private lemma isCompl_ker_of_scalar_on_submodule {V : Type v} [AddCommGroup V] [Module K V]
    {W : Submodule K V} (f : V →ₗ[K] W) {c : K} (hc : c ≠ 0)
    (hf : ∀ w : W, f w.val = c • w) : IsCompl W (LinearMap.ker f) := by
  rw [← LinearMap.ker_smul f c⁻¹ (inv_ne_zero hc)]
  exact LinearMap.isCompl_of_proj fun w => by
    rw [LinearMap.smul_apply, hf w, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Every `1`-dimensional `sl_2(K)`-representation over `[CharZero K]` is trivial
(`E = F = H = 0`). -/
private lemma sl2_trivial_of_finrank_eq_one {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : Sl2Rep K V) (h1 : Module.finrank K V = 1) :
    ρ.E = 0 ∧ ρ.F = 0 ∧ ρ.H = 0 := by
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨m, W, φ, _, hE, hF, hH⟩ := sl2_exists_highest_weight_subrep ρ hnt
  have hWdim : Module.finrank K W = m + 1 := by
    rw [← φ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hle : Module.finrank K W ≤ 1 := h1 ▸ Submodule.finrank_le W
  have hm0 : m = 0 := by omega
  subst hm0
  have hWtop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  have hzero : ∀ (f : Module.End K V) (g : Module.End K (Fin 1 → K)),
      (∀ x, (φ (g x)).val = f (φ x).val) → (∀ x, g x 0 = 0) → f = 0 := by
    intro f g hfg hg0
    ext v
    obtain ⟨x, hx⟩ := φ.surjective ⟨v, hWtop ▸ Submodule.mem_top⟩
    have hv : (φ x).val = v := congrArg Subtype.val hx
    have hgx : g x = 0 := funext fun j => by
      fin_cases j
      exact hg0 x
    rw [← hv, ← hfg x, hgx, map_zero]
    rfl
  exact ⟨hzero ρ.E (sl2StdRep K 0).E hE (fun _ => by simp),
    hzero ρ.F (sl2StdRep K 0).F hF (fun _ => by simp),
    hzero ρ.H (sl2StdRep K 0).H hH (fun _ => by simp)⟩

/-- Base case of codimension-1 Weyl splitting when `W ≅ sl2StdRep K m` is irreducible. -/
private lemma sl2_weyl_codim_one_irred {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : Sl2Rep K V) (W : Submodule K V) (hW : ρ.IsSubrep W)
    (him_E : ∀ v : V, ρ.E v ∈ W) (him_F : ∀ v : V, ρ.F v ∈ W) (him_H : ∀ v : V, ρ.H v ∈ W)
    {m : ℕ} (φ : (Fin (m + 1) → K) ≃ₗ[K] W)
    (hE : ∀ x, (φ ((sl2StdRep K m).E x)).val = ρ.E (φ x).val)
    (hF : ∀ x, (φ ((sl2StdRep K m).F x)).val = ρ.F (φ x).val)
    (hH : ∀ x, (φ ((sl2StdRep K m).H x)).val = ρ.H (φ x).val) :
    ∃ U : Submodule K V, ρ.IsSubrep U ∧ IsCompl W U := by
  have hW_dim : Module.finrank K W = m + 1 := by
    rw [← φ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  by_cases hm0 : m = 0
  · -- `dim W = 1`: `W` and `V/W` are both trivial, so `E = F = H = 0` on all of `V`.
    have hW_triv := sl2_trivial_of_finrank_eq_one (sl2Restrict ρ hW) (by omega)
    have hEW : ∀ w ∈ W, ρ.E w = 0 := fun w hw =>
      congrArg Subtype.val (LinearMap.congr_fun hW_triv.left ⟨w, hw⟩)
    have hFW : ∀ w ∈ W, ρ.F w = 0 := fun w hw =>
      congrArg Subtype.val (LinearMap.congr_fun hW_triv.right.left ⟨w, hw⟩)
    have hHW : ∀ w ∈ W, ρ.H w = 0 := fun w hw =>
      congrArg Subtype.val (LinearMap.congr_fun hW_triv.right.right ⟨w, hw⟩)
    have hH0 : ∀ v : V, ρ.H v = 0 := fun v => by
      have h := LinearMap.congr_fun ρ.comm_E_F v
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h
      rw [hEW _ (him_F v), hFW _ (him_E v), sub_self] at h
      exact h.symm
    have hE0 : ∀ v : V, ρ.E v = 0 := fun v => by
      have h := LinearMap.congr_fun ρ.comm_H_E v
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h
      rw [hH0 (ρ.E v), hH0 v, map_zero, sub_self] at h
      exact (smul_eq_zero.mp h.symm).resolve_left (by norm_num : (2 : K) ≠ 0)
    have hF0 : ∀ v : V, ρ.F v = 0 := fun v => by
      have h := LinearMap.congr_fun ρ.comm_H_F v
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h
      rw [hH0 (ρ.F v), hH0 v, map_zero, sub_self] at h
      exact (smul_eq_zero.mp h.symm).resolve_left (by norm_num : (-2 : K) ≠ 0)
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
    refine ⟨U, ⟨?_, ?_, ?_⟩, hU⟩
    · intro v _
      rw [hE0 v]
      exact zero_mem U
    · intro v _
      rw [hF0 v]
      exact zero_mem U
    · intro v _
      rw [hH0 v]
      exact zero_mem U
  · -- `m ≥ 1`: Casimir acts by `c = m(m + 2) ≠ 0` on `W` and maps `V → W`.
    let C := sl2Casimir ρ
    have hC_im : ∀ v : V, C v ∈ W := fun v => by
      simp only [C, sl2Casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
      exact add_mem (W.smul_mem _ (add_mem (him_E _) (him_F _))) (him_H _)
    have hc_ne : (((m * (m + 2) : ℕ) : K)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hm0 (by omega))
    have hU_sub : ρ.IsSubrep (LinearMap.ker C) := by
      have hker : ∀ (T : Module.End K V), (∀ v, C (T v) = T (C v)) →
          ∀ v ∈ LinearMap.ker C, T v ∈ LinearMap.ker C := fun T hT v hv => by
        rw [LinearMap.mem_ker] at hv ⊢
        rw [hT, hv, map_zero]
      exact ⟨hker ρ.E (sl2Casimir_comm_E ρ), hker ρ.F (sl2Casimir_comm_F ρ),
        hker ρ.H (sl2Casimir_comm_H ρ)⟩
    have hcompl : IsCompl W (LinearMap.ker C) := by
      rw [← LinearMap.ker_codRestrict W C hC_im]
      exact isCompl_ker_of_scalar_on_submodule (C.codRestrict W hC_im) hc_ne fun w =>
        Subtype.ext (sl2Casimir_eq_smul_of_stdRep_equiv φ hE hF hH w.property)
    exact ⟨LinearMap.ker C, hU_sub, hcompl⟩

/-- Codimension-1 complement in Weyl's theorem for `sl_2(K)` via the Casimir operator. -/
private lemma sl2_weyl_codim_one :
    ∀ (d : ℕ) {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ρ : Sl2Rep K V) (W : Submodule K V),
      ρ.IsSubrep W → Module.finrank K W = d → Module.finrank K (V ⧸ W) = 1 →
      ∃ U : Submodule K V, ρ.IsSubrep U ∧ IsCompl W U := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ ρ W hW hd hcodim
    have hq_triv := sl2_trivial_of_finrank_eq_one (sl2Quot ρ hW) hcodim
    have him : ∀ (T : Module.End K V) (hT : ∀ v ∈ W, T v ∈ W),
        Submodule.mapQ W W T hT = 0 → ∀ v : V, T v ∈ W := fun _ _ h0 v =>
      (Submodule.Quotient.mk_eq_zero W).mp (LinearMap.congr_fun h0 (Submodule.Quotient.mk v))
    by_cases hd0 : d = 0
    · have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp (hd.trans hd0)
      subst hWbot
      exact ⟨⊤, ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩, isCompl_bot_top⟩
    · have hW_nt : Nontrivial W := Module.nontrivial_of_finrank_pos (R := K) (by omega)
      obtain ⟨m, W₁', φ, hW₁'_sub, hE, hF, hH⟩ :=
        sl2_exists_highest_weight_subrep (sl2Restrict ρ hW) hW_nt
      let W₁ : Submodule K V := W₁'.map W.subtype
      have hW₁_le : W₁ ≤ W := Submodule.map_subtype_le W W₁'
      have hW₁_sub : ρ.IsSubrep W₁ := sl2_isSubrep_map_subtype hW hW₁'_sub
      by_cases hW₁_eq : W₁ = W
      · have hW₁'_top : W₁' = ⊤ := eq_top_iff.mpr fun w _ => by
          rcases (hW₁_eq.symm ▸ w.property : w.val ∈ W₁) with ⟨w', hw', hww'⟩
          exact (Subtype.ext hww') ▸ hw'
        let φW : (Fin (m + 1) → K) ≃ₗ[K] W :=
          φ.trans ((LinearEquiv.ofEq W₁' ⊤ hW₁'_top).trans Submodule.topEquiv)
        exact sl2_weyl_codim_one_irred ρ W hW (him ρ.E hW.map_E hq_triv.left)
          (him ρ.F hW.map_F hq_triv.right.left) (him ρ.H hW.map_H hq_triv.right.right) φW
          (fun x => congrArg Subtype.val (hE x)) (fun x => congrArg Subtype.val (hF x))
          (fun x => congrArg Subtype.val (hH x))
      · -- `W₁ < W`: pass to `V ⧸ W₁`, lift its complement `U`, and split `W₁ ⊂ U`.
        have hW₁_pos : 0 < Module.finrank K W₁ := by
          rw [Submodule.finrank_map_subtype_eq, ← φ.finrank_eq, Module.finrank_fintype_fun_eq_card,
            Fintype.card_fin]
          exact Nat.succ_pos m
        have hW₁_fin_lt : Module.finrank K W₁ < d :=
          hd ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hW₁_le hW₁_eq)
        let Wq : Submodule K (V ⧸ W₁) := W.map W₁.mkQ
        have hWq_sub : (sl2Quot ρ hW₁_sub).IsSubrep Wq :=
          ⟨fun _ ⟨w, hw, h⟩ => h ▸ ⟨ρ.E w, hW.map_E w hw, rfl⟩,
           fun _ ⟨w, hw, h⟩ => h ▸ ⟨ρ.F w, hW.map_F w hw, rfl⟩,
           fun _ ⟨w, hw, h⟩ => h ▸ ⟨ρ.H w, hW.map_H w hw, rfl⟩⟩
        have hWq_codim : Module.finrank K ((V ⧸ W₁) ⧸ Wq) = 1 := by
          rw [(Submodule.quotientQuotientEquivQuotient W₁ W hW₁_le).finrank_eq, hcodim]
        have hWq_dim_lt : Module.finrank K Wq < d := by
          have h1 := Submodule.finrank_quotient_add_finrank W₁
          have h2 := Submodule.finrank_quotient_add_finrank Wq
          have h3 := Submodule.finrank_quotient_add_finrank W
          omega
        obtain ⟨Uq, hUq_sub, hUq_compl⟩ :=
          ih (Module.finrank K Wq) hWq_dim_lt (sl2Quot ρ hW₁_sub) Wq hWq_sub rfl hWq_codim
        let U : Submodule K V := Uq.comap W₁.mkQ
        have hU_sub : ρ.IsSubrep U :=
          ⟨fun _ hv => hUq_sub.map_E _ hv, fun _ hv => hUq_sub.map_F _ hv,
            fun _ hv => hUq_sub.map_H _ hv⟩
        have hW₁_le_U : W₁ ≤ U := fun v hv => by
          change Submodule.Quotient.mk v ∈ Uq
          rw [(Submodule.Quotient.mk_eq_zero W₁).mpr hv]
          exact zero_mem Uq
        have hWU_top : W ⊔ U = ⊤ := eq_top_iff.mpr fun v _ => by
          rcases Submodule.mem_sup.mp (hUq_compl.sup_eq_top ▸ Submodule.mem_top :
            W₁.mkQ v ∈ Wq ⊔ Uq) with ⟨_, ⟨w, hw, rfl⟩, uq, huq, heq⟩
          obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective W₁ uq
          have hdiff : v - (w + u) ∈ W₁ := (Submodule.Quotient.mk_eq_zero W₁).mp (by
            change W₁.mkQ (v - (w + u)) = 0
            rw [map_sub, map_add, ← heq]
            simp [Submodule.mkQ_apply])
          exact Submodule.mem_sup.mpr
            ⟨w, hw, (v - (w + u)) + u, add_mem (hW₁_le_U hdiff) huq, by abel⟩
        have hWU_inf : W ⊓ U = W₁ := le_antisymm (fun v ⟨hvW, hvU⟩ =>
          (Submodule.Quotient.mk_eq_zero W₁).mp
            ((Submodule.mem_bot K).mp (hUq_compl.disjoint.le_bot ⟨⟨v, hvW, rfl⟩, hvU⟩)))
          (le_inf hW₁_le hW₁_le_U)
        let W₁U : Submodule K U := W₁.comap U.subtype
        have hW₁U_map : W₁U.map U.subtype = W₁ := by
          rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hW₁_le_U]
        have hW₁U_dim : Module.finrank K W₁U = Module.finrank K W₁ :=
          (hW₁U_map ▸ Submodule.finrank_map_subtype_eq U W₁U).symm
        have hW₁U_codim : Module.finrank K (U ⧸ W₁U) = 1 := by
          have h1 := Submodule.finrank_quotient_add_finrank W
          have h2 := Submodule.finrank_quotient_add_finrank W₁U
          have h3 := Submodule.finrank_sup_add_finrank_inf_eq W U
          rw [hWU_top, hWU_inf, finrank_top] at h3
          omega
        obtain ⟨LU, hLU_sub, hLU_compl⟩ :=
          ih (Module.finrank K W₁) hW₁_fin_lt (sl2Restrict ρ hU_sub) W₁U
            ⟨fun u hu => hW₁_sub.map_E u.val hu, fun u hu => hW₁_sub.map_F u.val hu,
              fun u hu => hW₁_sub.map_H u.val hu⟩ hW₁U_dim hW₁U_codim
        let Lsub : Submodule K V := LU.map U.subtype
        have hW₁_sup_Lsub : W₁ ⊔ Lsub = U := by
          rw [← hW₁U_map, ← Submodule.map_sup, hLU_compl.sup_eq_top, Submodule.map_top,
            Submodule.range_subtype]
        refine ⟨Lsub, sl2_isSubrep_map_subtype hU_sub hLU_sub,
          Submodule.disjoint_def.mpr fun v hvW ⟨u, huL, huEq⟩ => ?_, codisjoint_iff.mpr ?_⟩
        · have huW₁ : u ∈ W₁U := by
            change u.val ∈ W₁
            rw [← hWU_inf]
            exact ⟨(show u.val = v from huEq) ▸ hvW, u.property⟩
          rw [← huEq, Submodule.disjoint_def.mp hLU_compl.disjoint u huW₁ huL]
          rfl
        · rw [← sup_eq_left.mpr hW₁_le, sup_assoc, hW₁_sup_Lsub, hWU_top]

/-- Given an `sl_2(K)`-representation on `E` and a codimension-1 subrepresentation `U₀ = ker f`
cut out by a surjective functional `f : E →ₗ[K] K`, Weyl's codimension-1 lemma produces an
`sl_2`-invariant vector `x ∈ E` with `f x ≠ 0`. -/
private lemma sl2_codim_one_exists_invariant {E : Type v} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (ρ : Sl2Rep K E) (U₀ : Submodule K E) (hU₀ : ρ.IsSubrep U₀)
    (evalScal : E →ₗ[K] K) (hker : LinearMap.ker evalScal = U₀)
    (hsurj : Function.Surjective evalScal) :
    ∃ x : E, evalScal x ≠ 0 ∧ ρ.E x = 0 ∧ ρ.F x = 0 ∧ ρ.H x = 0 := by
  have hcodim1 : Module.finrank K (E ⧸ U₀) = 1 := by
    rw [← hker]
    have e := LinearMap.quotKerEquivOfSurjective evalScal hsurj
    rw [e.finrank_eq, Module.finrank_self]
  obtain ⟨L_rep, hL_sub, hL_compl⟩ :=
    sl2_weyl_codim_one (Module.finrank K U₀) ρ U₀ hU₀ rfl hcodim1
  have hL_dim : Module.finrank K L_rep = 1 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hL_compl
    have h2 := Submodule.finrank_quotient_add_finrank U₀
    rw [hcodim1] at h2
    omega
  have hL_triv := sl2_trivial_of_finrank_eq_one (sl2Restrict ρ hL_sub) hL_dim
  have hL_nt : Nontrivial L_rep := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨⟨φ₀, hφ₀_L⟩, hφ₀_ne⟩ := exists_ne (0 : L_rep)
  have hφ₀_not_U₀ : φ₀ ∉ U₀ := fun hU₀_mem =>
    hφ₀_ne (Subtype.ext (Submodule.disjoint_def.mp hL_compl.disjoint φ₀ hU₀_mem hφ₀_L))
  have hc_ne : evalScal φ₀ ≠ 0 := fun h0 => hφ₀_not_U₀ (hker ▸ h0)
  refine ⟨φ₀, hc_ne, ?_, ?_, ?_⟩
  · exact congrArg Subtype.val (LinearMap.congr_fun hL_triv.left ⟨φ₀, hφ₀_L⟩)
  · exact congrArg Subtype.val (LinearMap.congr_fun hL_triv.right.left ⟨φ₀, hφ₀_L⟩)
  · exact congrArg Subtype.val (LinearMap.congr_fun hL_triv.right.right ⟨φ₀, hφ₀_L⟩)

/-- **Weyl's complete reducibility theorem for `sl_2(K)`** over every `[Field K] [CharZero K]`. -/
private lemma sl2_weyl_complete_reducibility {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : Sl2Rep K V) (W : Submodule K V) (hW : ρ.IsSubrep W) :
    ∃ U : Submodule K V, ρ.IsSubrep U ∧ IsCompl W U := by
  by_cases hWbot : W = ⊥
  · subst hWbot
    exact ⟨⊤, ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩, isCompl_bot_top⟩
  -- Build the `Hom(V, W)` subrepresentations `U₀ ⊂ U₁` of maps restricting to `0` / scalars on `W`.
  set ρW := sl2Restrict ρ hW
  set ρHom : Sl2Rep K (V →ₗ[K] W) := sl2HomRep ρ ρW
  let U₁ : Submodule K (V →ₗ[K] W) :=
    { carrier := {f | ∃ c : K, ∀ w : W, f w.val = c • w}
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, fun w => by simp [ha w, hb w, add_smul]⟩
      zero_mem' := ⟨0, fun w => by simp⟩
      smul_mem' := fun c _ ⟨a, ha⟩ => ⟨c * a, fun w => by simp [ha w, mul_smul]⟩ }
  let U₀ : Submodule K U₁ :=
    { carrier := {f | ∀ w : W, f.val w.val = 0}
      add_mem' := fun hf hg w => by simp [hf w, hg w]
      zero_mem' := fun _ => rfl
      smul_mem' := fun _ _ hf w => by simp [hf w] }
  have hact_zero : ∀ (X : Module.End K V) (XW : Module.End K W),
      (∀ w : W, (XW w).val = X w.val) → ∀ f ∈ U₁, ∀ w : W, actHom X XW f w.val = 0 := by
    rintro X XW hXW f ⟨c, hc⟩ w
    change XW (f w.val) - f (X w.val) = 0
    rw [hc w, map_smul, ← hXW w, hc (XW w), sub_self]
  have hU₁_sub : ρHom.IsSubrep U₁ :=
    ⟨fun f hf => ⟨0, fun w =>
      (hact_zero ρ.E ρW.E (fun _ => rfl) f hf w).trans (zero_smul K w).symm⟩,
     fun f hf => ⟨0, fun w =>
      (hact_zero ρ.F ρW.F (fun _ => rfl) f hf w).trans (zero_smul K w).symm⟩,
     fun f hf => ⟨0, fun w =>
      (hact_zero ρ.H ρW.H (fun _ => rfl) f hf w).trans (zero_smul K w).symm⟩⟩
  have hU₀_sub : (sl2Restrict ρHom hU₁_sub).IsSubrep U₀ :=
    ⟨fun f _ w => hact_zero ρ.E ρW.E (fun _ => rfl) f.val f.property w,
     fun f _ w => hact_zero ρ.F ρW.F (fun _ => rfl) f.val f.property w,
     fun f _ w => hact_zero ρ.H ρW.H (fun _ => rfl) f.val f.property w⟩
  -- Read off the scalar `evalScal f` on `W` via a basis coordinate of `W`.
  have hW_pos : 0 < Module.finrank K W := by
    by_contra h0
    exact hWbot (Submodule.finrank_eq_zero.mp (by omega))
  let b := Module.finBasis K W
  let i₀ : Fin (Module.finrank K W) := ⟨0, hW_pos⟩
  let evalScal : U₁ →ₗ[K] K :=
    { toFun := fun f => b.repr (f.val (b i₀).val) i₀
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  have heval_spec : ∀ (f : U₁) (w : W), f.val w.val = evalScal f • w := by
    intro f w
    rcases f.property with ⟨c, hc⟩
    have hce : evalScal f = c := by
      change b.repr (f.val (b i₀).val) i₀ = c
      rw [hc (b i₀), map_smul, smul_apply, b.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    rw [hce, hc w]
  have heval_ker : LinearMap.ker evalScal = U₀ := by
    ext f
    refine ⟨fun h w => by rw [heval_spec f w, h, zero_smul], fun hf => ?_⟩
    change b.repr (f.val (b i₀).val) i₀ = 0
    rw [hf (b i₀), map_zero, zero_apply]
  obtain ⟨W_lin, hW_lin⟩ := Submodule.exists_isCompl W
  let π₀ : V →ₗ[K] W := W.projectionOnto W_lin hW_lin
  have hπ₀_mem : π₀ ∈ U₁ := ⟨1, fun w => by simp [π₀]⟩
  have heval_surj : Function.Surjective evalScal := fun c => ⟨c • ⟨π₀, hπ₀_mem⟩, by
    change b.repr (c • π₀ (b i₀).val) i₀ = c
    simp [π₀, b.repr_self]⟩
  obtain ⟨φ₀, hc_ne, hφ₀_E0, hφ₀_F0, hφ₀_H0⟩ :=
    sl2_codim_one_exists_invariant (sl2Restrict ρHom hU₁_sub) U₀ hU₀_sub
      evalScal heval_ker heval_surj
  have hker_inv : ∀ (X : Module.End K V) (XW : Module.End K W),
      actHom X XW φ₀.val = 0 → ∀ v ∈ LinearMap.ker φ₀.val, X v ∈ LinearMap.ker φ₀.val := by
    intro X XW h0 v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hcomm := (sub_eq_zero.mp (LinearMap.congr_fun h0 v)).symm
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hcomm
    rw [hcomm, hv, map_zero]
  exact ⟨LinearMap.ker φ₀.val,
    ⟨hker_inv ρ.E ρW.E (congrArg Subtype.val hφ₀_E0),
     hker_inv ρ.F ρW.F (congrArg Subtype.val hφ₀_F0),
     hker_inv ρ.H ρW.H (congrArg Subtype.val hφ₀_H0)⟩,
    isCompl_ker_of_scalar_on_submodule φ₀.val hc_ne (heval_spec φ₀)⟩

/-! ### Hard Lefschetz, weight symmetry, unimodality, and classification -/

/-- Unified Hard Lefschetz and weight-space decomposition predicate for an `sl_2`-representation. -/
private structure Sl2HasLefschetz {V : Type v} [AddCommGroup V] [Module K V]
    (ρ : Sl2Rep K V) : Prop where
  iSup_weightSpace_eq_top : (⨆ w : ℤ, ρ.weightSpace w) = ⊤
  pow_E_inj : ∀ (a : ℕ) (k : ℤ), k + (a : ℤ) ≤ 0 →
    ∀ v ∈ ρ.weightSpace k, (ρ.E ^ a) v = 0 → v = 0
  pow_E_surj : ∀ (a : ℕ) (k : ℤ), -(a : ℤ) ≤ k →
    ∀ u ∈ ρ.weightSpace (k + 2 * (a : ℤ)), ∃ v ∈ ρ.weightSpace k, (ρ.E ^ a) v = u

omit [CharZero K] in
private lemma sl2_pow_E_intertwine {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {ρ₁ : Sl2Rep K V₁} {ρ₂ : Sl2Rep K V₂}
    (f : V₁ →ₗ[K] V₂) (hE : ∀ x, f (ρ₁.E x) = ρ₂.E (f x)) (a : ℕ) (x : V₁) :
    (ρ₂.E ^ a) (f x) = f ((ρ₁.E ^ a) x) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.comp_apply, LinearMap.comp_apply, ih, hE]

/-- Hard Lefschetz and weight-space decomposition on the standard irreducible `sl2StdRep K m`. -/
private lemma sl2StdRep_lefschetz (K : Type u) [Field K] [CharZero K] (m : ℕ) :
    Sl2HasLefschetz (sl2StdRep K m) := by
  have hsingle_wt : ∀ j : Fin (m + 1),
      Pi.single j (1 : K) ∈ (sl2StdRep K m).weightSpace ((m : ℤ) - 2 * (j.val : ℤ)) := fun j =>
    (Sl2Rep.mem_weightSpace_iff ..).mpr (sl2StdRep_H_single K m j)
  have hE_pow_single : ∀ (a : ℕ) (j : Fin (m + 1)), a ≤ j.val →
      ∃ c : K, c ≠ 0 ∧
        ((sl2StdRep K m).E ^ a) (Pi.single j (1 : K)) =
          c • Pi.single ⟨j.val - a, by omega⟩ (1 : K) := by
    intro a
    induction a with
    | zero =>
      intro j _
      exact ⟨1, one_ne_zero, by simp⟩
    | succ a ih =>
      intro j ha
      obtain ⟨c, hc, hstep⟩ := ih j (by omega)
      have hpos_j : 0 < (⟨j.val - a, by omega⟩ : Fin (m + 1)).val := by
        dsimp only
        omega
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, hstep, map_smul,
        sl2StdRep_E_single K m ⟨j.val - a, by omega⟩ hpos_j, smul_smul]
      have hpos : 0 < (j.val - a) * (m + 1 - (j.val - a)) := Nat.mul_pos (by omega) (by omega)
      exact ⟨c * (((j.val - a) * (m + 1 - (j.val - a)) : ℕ) : K),
        mul_ne_zero hc (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)), rfl⟩
  refine ⟨eq_top_iff.mpr fun x _ => ?_, fun a k hk v hv hEv0 => ?_, fun a k hk u hu => ?_⟩
  · have hx : x = ∑ j : Fin (m + 1), x j • Pi.single j (1 : K) := by
      ext r
      simp [Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (hsingle_wt j))
  · by_cases hex : ∃ j : Fin (m + 1), k = (m : ℤ) - 2 * (j.val : ℤ)
    · rcases hex with ⟨j, hj⟩
      rw [hj, sl2StdRep_weightSpace_eq_span K m j, Submodule.mem_span_singleton] at hv
      rcases hv with ⟨r, rfl⟩
      obtain ⟨c, hc, hpow⟩ := hE_pow_single a j (by omega)
      rw [map_smul, hpow, smul_smul] at hEv0
      have hr0 : r * c = 0 := (smul_eq_zero.mp hEv0).resolve_right fun h =>
        (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h ⟨j.val - a, by omega⟩)
      rw [(mul_eq_zero.mp hr0).resolve_right hc, zero_smul]
    · exact (Submodule.mem_bot K).mp ((sl2StdRep_irred_and_weights K m).right.right k hex ▸ hv)
  · by_cases hex : ∃ j : Fin (m + 1), k + 2 * (a : ℤ) = (m : ℤ) - 2 * (j.val : ℤ)
    · rcases hex with ⟨j, hj⟩
      rw [hj, sl2StdRep_weightSpace_eq_span K m j, Submodule.mem_span_singleton] at hu
      rcases hu with ⟨r, rfl⟩
      let j' : Fin (m + 1) := ⟨j.val + a, by omega⟩
      have hj'_eq : k = (m : ℤ) - 2 * (j'.val : ℤ) := by
        dsimp only [j']
        omega
      obtain ⟨c, hc, hpow⟩ := hE_pow_single a j' (Nat.le_add_left a j.val)
      have hidx : (⟨j'.val - a, by omega⟩ : Fin (m + 1)) = j := Fin.ext (Nat.add_sub_cancel j.val a)
      rw [hidx] at hpow
      refine ⟨(r * c⁻¹) • Pi.single j' (1 : K), Submodule.smul_mem _ _ (hj'_eq ▸ hsingle_wt j'), ?_⟩
      rw [map_smul, hpow, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
    · rw [(sl2StdRep_irred_and_weights K m).right.right _ hex, Submodule.mem_bot] at hu
      exact ⟨0, zero_mem _, by rw [map_zero, hu]⟩

omit [CharZero K] in
private lemma mem_iSup_weightSpace_of_intertwine {V₁ : Type v} {V₂ : Type w}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ρ₁ : Sl2Rep K V₁} {ρ₂ : Sl2Rep K V₂} (f : V₁ →ₗ[K] V₂)
    (hH : ∀ x, f (ρ₁.H x) = ρ₂.H (f x)) (htop : (⨆ w : ℤ, ρ₁.weightSpace w) = ⊤) (x : V₁) :
    f x ∈ ⨆ w : ℤ, ρ₂.weightSpace w :=
  (iSup_mono fun w => by
    rintro _ ⟨y, hy, rfl⟩
    exact (Sl2Rep.mem_weightSpace_iff ..).mpr (by
      rw [← hH, (Sl2Rep.mem_weightSpace_iff ..).mp hy, map_smul]) :
    (⨆ w : ℤ, (ρ₁.weightSpace w).map f) ≤ ⨆ w : ℤ, ρ₂.weightSpace w)
    (Submodule.map_iSup f _ ▸ ⟨x, htop ▸ Submodule.mem_top, rfl⟩)

omit [CharZero K] in
private lemma Sl2HasLefschetz.of_equiv {V₁ : Type v} {V₂ : Type w}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ρ₁ : Sl2Rep K V₁} {ρ₂ : Sl2Rep K V₂} (h₁ : Sl2HasLefschetz ρ₁) (φ : V₁ ≃ₗ[K] V₂)
    (hE : ∀ x, φ (ρ₁.E x) = ρ₂.E (φ x)) (hH : ∀ x, φ (ρ₁.H x) = ρ₂.H (φ x)) :
    Sl2HasLefschetz ρ₂ := by
  have hwt : ∀ (w : ℤ) (x : V₁), φ x ∈ ρ₂.weightSpace w ↔ x ∈ ρ₁.weightSpace w := fun w x => by
    simp only [Sl2Rep.mem_weightSpace_iff, ← hH, ← map_smul, φ.injective.eq_iff]
  refine ⟨eq_top_iff.mpr fun v _ => ?_, fun a k hk v hv hEv => ?_, fun a k hk u hu => ?_⟩
  · obtain ⟨x, rfl⟩ := φ.surjective v
    exact mem_iSup_weightSpace_of_intertwine φ.toLinearMap hH h₁.iSup_weightSpace_eq_top x
  · obtain ⟨x, rfl⟩ := φ.surjective v
    have hEx : (ρ₁.E ^ a) x = 0 := φ.injective
      ((sl2_pow_E_intertwine φ.toLinearMap hE a x).symm.trans (hEv.trans (map_zero φ).symm))
    rw [h₁.pow_E_inj a k hk x ((hwt k x).mp hv) hEx, map_zero]
  · obtain ⟨y, rfl⟩ := φ.surjective u
    obtain ⟨x, hx, hEx⟩ := h₁.pow_E_surj a k hk y ((hwt _ y).mp hu)
    exact ⟨φ x, (hwt k x).mpr hx,
      (sl2_pow_E_intertwine φ.toLinearMap hE a x).trans (congrArg φ hEx)⟩

omit [CharZero K] in
private lemma Sl2HasLefschetz.of_isCompl {V : Type v} [AddCommGroup V] [Module K V]
    {ρ : Sl2Rep K V} {W U : Submodule K V} (hW : ρ.IsSubrep W) (hU : ρ.IsSubrep U)
    (hcompl : IsCompl W U) (hLW : Sl2HasLefschetz (sl2Restrict ρ hW))
    (hLU : Sl2HasLefschetz (sl2Restrict ρ hU)) : Sl2HasLefschetz ρ := by
  have hE_sub : ∀ {S : Submodule K V} (hS : ρ.IsSubrep S) (a : ℕ) (s : S),
      (ρ.E ^ a) s.val = (((sl2Restrict ρ hS).E ^ a) s).val := fun {S} _ a s =>
    sl2_pow_E_intertwine S.subtype (fun _ => rfl) a s
  have hWU_zero : ∀ {a b : V}, a ∈ W → b ∈ U → a + b = 0 → a = 0 ∧ b = 0 :=
    fun {a _} ha hb hab => by
    have ha0 : a = 0 := (Submodule.mem_bot K).mp
      (hcompl.disjoint.le_bot ⟨ha, eq_neg_of_add_eq_zero_left hab ▸ U.neg_mem hb⟩)
    exact ⟨ha0, by rwa [ha0, zero_add] at hab⟩
  have hwt_split : ∀ (w : ℤ) (v : V), v ∈ ρ.weightSpace w →
      ∃ (x : W) (u : U), v = x.val + u.val ∧
        x ∈ (sl2Restrict ρ hW).weightSpace w ∧ u ∈ (sl2Restrict ρ hU).weightSpace w := by
    intro w v hv
    rcases Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top : v ∈ W ⊔ U) with
      ⟨w0, hw0, u0, hu0, rfl⟩
    let x : W := ⟨w0, hw0⟩
    let u : U := ⟨u0, hu0⟩
    have hHsum : (ρ.H x.val - (w : K) • x.val) + (ρ.H u.val - (w : K) • u.val) = 0 := by
      have hker := (Sl2Rep.mem_weightSpace_iff ρ w _).mp hv
      rw [map_add, smul_add] at hker
      calc (ρ.H x.val - (w : K) • x.val) + (ρ.H u.val - (w : K) • u.val)
          = (ρ.H x.val + ρ.H u.val) - ((w : K) • x.val + (w : K) • u.val) := by abel
        _ = 0 := sub_eq_zero.mpr hker
    obtain ⟨hW0, hU0⟩ := hWU_zero
      (sub_mem (hW.map_H _ x.property) (W.smul_mem _ x.property))
      (sub_mem (hU.map_H _ u.property) (U.smul_mem _ u.property)) hHsum
    exact ⟨x, u, rfl, (Sl2Rep.mem_weightSpace_iff ..).mpr (Subtype.ext (sub_eq_zero.mp hW0)),
      (Sl2Rep.mem_weightSpace_iff ..).mpr (Subtype.ext (sub_eq_zero.mp hU0))⟩
  have hwt_join : ∀ (w : ℤ) (x : W) (u : U),
      x ∈ (sl2Restrict ρ hW).weightSpace w → u ∈ (sl2Restrict ρ hU).weightSpace w →
      x.val + u.val ∈ ρ.weightSpace w := fun w x u hx hu => by
    rw [Sl2Rep.mem_weightSpace_iff] at hx hu ⊢
    rw [map_add, smul_add, show ρ.H x.val = (w : K) • x.val from congrArg Subtype.val hx,
      show ρ.H u.val = (w : K) • u.val from congrArg Subtype.val hu]
  refine ⟨eq_top_iff.mpr fun v _ => ?_, fun a k hk v hv hEv0 => ?_, fun a k hk u hu => ?_⟩
  · rcases Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top : v ∈ W ⊔ U) with
      ⟨w0, hw0, u0, hu0, rfl⟩
    exact add_mem
      (mem_iSup_weightSpace_of_intertwine W.subtype (fun _ => rfl)
        hLW.iSup_weightSpace_eq_top ⟨w0, hw0⟩)
      (mem_iSup_weightSpace_of_intertwine U.subtype (fun _ => rfl)
        hLU.iSup_weightSpace_eq_top ⟨u0, hu0⟩)
  · rcases hwt_split k v hv with ⟨x, u, rfl, hx, hu⟩
    rw [map_add, hE_sub hW, hE_sub hU] at hEv0
    obtain ⟨hW0, hU0⟩ := hWU_zero (((sl2Restrict ρ hW).E ^ a) x).property
      (((sl2Restrict ρ hU).E ^ a) u).property hEv0
    rw [hLW.pow_E_inj a k hk x hx (Subtype.ext hW0), hLU.pow_E_inj a k hk u hu (Subtype.ext hU0)]
    simp
  · rcases hwt_split (k + 2 * (a : ℤ)) u hu with ⟨x, u', rfl, hx, hu'⟩
    obtain ⟨x', hx', hEx'⟩ := hLW.pow_E_surj a k hk x hx
    obtain ⟨u'', hu'', hEu''⟩ := hLU.pow_E_surj a k hk u' hu'
    exact ⟨x'.val + u''.val, hwt_join k x' u'' hx' hu'', by
      rw [map_add, hE_sub hW, hE_sub hU, hEx', hEu'']⟩

/-- Inductive proof of weight decomposition and Hard Lefschetz by splitting off an irreducible
summand via Weyl complete reducibility. -/
private lemma sl2Rep_weight_and_lefschetz :
    ∀ (d : ℕ) {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ρ : Sl2Rep K V), Module.finrank K V = d → Sl2HasLefschetz ρ := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ ρ hd
    by_cases hd0 : d = 0
    · have : Subsingleton V := Module.finrank_zero_iff.mp (hd.trans hd0)
      exact ⟨Subsingleton.elim _ _, fun _ _ _ _ _ _ => Subsingleton.elim _ _,
        fun _ _ _ _ _ => ⟨0, zero_mem _, Subsingleton.elim _ _⟩⟩
    · have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
      obtain ⟨m, W, φ, hW_sub, hE, _, hH⟩ := sl2_exists_highest_weight_subrep ρ hnt
      obtain ⟨U, hU_sub, hcompl⟩ := sl2_weyl_complete_reducibility ρ W hW_sub
      have hW_dim : Module.finrank K W = m + 1 := by
        rw [← φ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have hU_lt : Module.finrank K U < d := by
        have := Submodule.finrank_add_eq_of_isCompl hcompl
        omega
      exact Sl2HasLefschetz.of_isCompl hW_sub hU_sub hcompl
        ((sl2StdRep_lefschetz K m).of_equiv φ
          (fun x => Subtype.ext (hE x)) (fun x => Subtype.ext (hH x)))
        (ih (Module.finrank K U) hU_lt (sl2Restrict ρ hU_sub) rfl)

/-- **Complete `sl_2(K)` representation theory over every `[Field K] [CharZero K]`:** Weyl's
complete reducibility, integer weight-space decomposition, Hard Lefschetz symmetry and
unimodality, and classification of finite-dimensional irreducible representations. -/
theorem sl2Rep_weyl_lefschetz_and_classification {V : Type v}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Sl2Rep K V) :
    (∀ W : Submodule K V, ρ.IsSubrep W → ∃ U : Submodule K V, ρ.IsSubrep U ∧ IsCompl W U) ∧
    (⨆ w : ℤ, ρ.weightSpace w) = ⊤ ∧
    (∀ w : ℕ,
      (∀ v ∈ ρ.weightSpace (-(w : ℤ)), (ρ.E ^ w) v ∈ ρ.weightSpace (w : ℤ)) ∧
      (∀ v ∈ ρ.weightSpace (-(w : ℤ)), (ρ.E ^ w) v = 0 → v = 0) ∧
      (∀ u ∈ ρ.weightSpace (w : ℤ), ∃ v ∈ ρ.weightSpace (-(w : ℤ)), (ρ.E ^ w) v = u) ∧
      Module.finrank K (ρ.weightSpace (-(w : ℤ))) = Module.finrank K (ρ.weightSpace (w : ℤ))) ∧
    (∀ k : ℤ, k ≤ -1 →
      (∀ v ∈ ρ.weightSpace k, ρ.E v = 0 → v = 0) ∧
      Module.finrank K (ρ.weightSpace k) ≤ Module.finrank K (ρ.weightSpace (k + 2))) ∧
    (∀ k : ℤ, -1 ≤ k →
      (∀ u ∈ ρ.weightSpace (k + 2), ∃ v ∈ ρ.weightSpace k, ρ.E v = u) ∧
      Module.finrank K (ρ.weightSpace (k + 2)) ≤ Module.finrank K (ρ.weightSpace k)) ∧
    ((1 ≤ Module.finrank K V ∧ ∀ W : Submodule K V, ρ.IsSubrep W → W = ⊥ ∨ W = ⊤) →
      ∃ φ : (Fin (Module.finrank K V - 1 + 1) → K) ≃ₗ[K] V,
        (∀ x, φ ((sl2StdRep K (Module.finrank K V - 1)).E x) = ρ.E (φ x)) ∧
        (∀ x, φ ((sl2StdRep K (Module.finrank K V - 1)).F x) = ρ.F (φ x)) ∧
        ∀ x, φ ((sl2StdRep K (Module.finrank K V - 1)).H x) = ρ.H (φ x)) := by
  have hL := sl2Rep_weight_and_lefschetz (Module.finrank K V) ρ rfl
  refine ⟨sl2_weyl_complete_reducibility ρ, hL.iSup_weightSpace_eq_top, ?_, ?_, ?_, ?_⟩
  · -- Hard Lefschetz bijectivity and weight-space dimension symmetry.
    intro w
    have hmap : ∀ v ∈ ρ.weightSpace (-(w : ℤ)), (ρ.E ^ w) v ∈ ρ.weightSpace (w : ℤ) :=
      fun v hv => by
        rw [Sl2Rep.mem_weightSpace_iff] at hv ⊢
        rw [sl2_H_pow_E ρ hv w]
        congr 1
        push_cast
        ring
    have hinj_w := hL.pow_E_inj w (-(w : ℤ)) (by omega)
    have hsurj_w : ∀ u ∈ ρ.weightSpace (w : ℤ),
        ∃ v ∈ ρ.weightSpace (-(w : ℤ)), (ρ.E ^ w) v = u := by
      simpa [show (-(w : ℤ)) + 2 * (w : ℤ) = (w : ℤ) by omega] using
        hL.pow_E_surj w (-(w : ℤ)) le_rfl
    refine ⟨hmap, hinj_w, hsurj_w, ?_⟩
    let f : ρ.weightSpace (-(w : ℤ)) →ₗ[K] ρ.weightSpace (w : ℤ) :=
      { toFun := fun v => ⟨(ρ.E ^ w) v.val, hmap v.val v.property⟩
        map_add' := fun a b => Subtype.ext (map_add _ a.val b.val)
        map_smul' := fun c a => Subtype.ext (map_smul _ c a.val) }
    have hbij : Function.Bijective f :=
      ⟨fun a b h => Subtype.ext (sub_eq_zero.mp (hinj_w _ (sub_mem a.property b.property) (by
          rw [map_sub]
          exact sub_eq_zero.mpr (congrArg Subtype.val h)))),
       fun u => by
        obtain ⟨v, hv, hEv⟩ := hsurj_w u.val u.property
        exact ⟨⟨v, hv⟩, Subtype.ext hEv⟩⟩
    exact (LinearEquiv.ofBijective f hbij).finrank_eq
  · -- Unimodality (increasing leg): `E : V_k → V_{k + 2}` is injective for `k ≤ -1`.
    intro k hk
    have hinj : ∀ v ∈ ρ.weightSpace k, ρ.E v = 0 → v = 0 := by
      simpa [pow_one] using hL.pow_E_inj 1 k (by omega)
    refine ⟨hinj, LinearMap.finrank_le_finrank_of_injective (f := ρ.weightShiftE k) fun a b h =>
      Subtype.ext (sub_eq_zero.mp (hinj _ (sub_mem a.property b.property) (by
        rw [map_sub]
        exact sub_eq_zero.mpr (congrArg Subtype.val h))))⟩
  · -- Unimodality (decreasing leg): `E : V_k → V_{k + 2}` is surjective for `-1 ≤ k`.
    intro k hk
    have hsurj : ∀ u ∈ ρ.weightSpace (k + 2), ∃ v ∈ ρ.weightSpace k, ρ.E v = u := by
      simpa [pow_one] using hL.pow_E_surj 1 k (by omega)
    refine ⟨hsurj, ?_⟩
    have hf_surj : Function.Surjective (ρ.weightShiftE k) := fun u => by
      obtain ⟨v, hv, hEv⟩ := hsurj u.val u.property
      exact ⟨⟨v, hv⟩, Subtype.ext hEv⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker (ρ.weightShiftE k)
    rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top] at hrn
    omega
  · -- Classification of nontrivial irreducible representations.
    rintro ⟨hdim_pos, hirred⟩
    have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hdim_pos
    obtain ⟨m, W, φ, hW_sub, hE, hF, hH⟩ := sl2_exists_highest_weight_subrep ρ hnt
    have hW_ne : W ≠ ⊥ := fun hbot => by
      have hdim : Module.finrank K W = 0 := by rw [hbot, finrank_bot]
      have hdim' : Module.finrank K W = m + 1 := by
        rw [← φ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      omega
    have hW_top : W = ⊤ := (hirred W hW_sub).resolve_left hW_ne
    have hdim_V : Module.finrank K V = m + 1 := by
      rw [← finrank_top K V, ← hW_top, ← φ.finrank_eq, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
    have hm_eq : Module.finrank K V - 1 = m := by omega
    rw [hm_eq]
    exact ⟨φ.trans ((LinearEquiv.ofEq W ⊤ hW_top).trans Submodule.topEquiv), hE, hF, hH⟩

end Weyl

end Cslib.Algebra.LieAndSl2
