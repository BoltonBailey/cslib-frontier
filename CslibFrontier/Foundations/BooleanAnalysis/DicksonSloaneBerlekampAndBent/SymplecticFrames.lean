/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.Ring

/-!
# Symplectic Frame Double Counting and Sloane–Berlekamp Divisibility

This module establishes the symplectic frame double-counting identity for alternating bilinear
forms of rank `2 * h` on `𝔽₂ⁿ` and deduces the exact integer divisibility underlying the
Sloane–Berlekamp `RM(2, n)` weight enumerator.

## Main results

* `Cslib.BooleanAnalysis.DicksonBent.sloaneBerlekamp_den_dvd_num`: for `2 * h ≤ n`,
  `(∏ j ∈ range h, (4 ^ (j + 1) - 1)) ∣ (∏ i ∈ range (2 * h), (2 ^ (n - i) - 1))`.

## Implementation notes

* `IsSympFrameOf` indexes a symplectic `2 * h`-frame by `Fin h × Bool`, pairing `(i, false)` with
  `(i, true)` via `(p.1, !p.2)`, so both frame-extension recursion (`card_sympFrames_of_alt`) and
  the standard symplectic pullback (`card_altBilin_of_frame`) share one uniform pairing relation.
* `card_altBilin_of_frame` bijects admissible forms with linear sections
  `π : 𝔽₂ⁿ →ₗ 𝔽₂^(Fin h × Bool)` satisfying `π (v p) = Pi.single p 1` and counts that fiber via
  rank–nullity on restriction to `v`.
* Double counting pairs `(B, v)` where `v` is a symplectic `2 * h`-frame for `B` yields
  `sloaneBerlekamp_double_count_factor`, and coprimality of `∏ j ∈ range h, (4 ^ (j + 1) - 1)`
  with `2` strips the power-of-`2` factor to give exact integer divisibility.
-/

assert_not_exists Real

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset

public section

/-! ### Symplectic frame definition and standard symplectic form -/

private def flipBool {h : ℕ} : Fin h × Bool ≃ Fin h × Bool where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv := fun ⟨_, b⟩ => by cases b <;> rfl
  right_inv := fun ⟨_, b⟩ => by cases b <;> rfl

private theorem flipBool_flipBool {h : ℕ} (p : Fin h × Bool) : flipBool (flipBool p) = p :=
  flipBool.left_inv p

private def IsSympFrameOf {n h : ℕ}
    (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2)
    (v : Fin h × Bool → (Fin n → ZMod 2)) : Prop :=
  ∀ p q : Fin h × Bool, B (v p) (v q) = if q = flipBool p then 1 else 0

private theorem isSympFrameOf_eval_span_swap {n h : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    {v : Fin h × Bool → (Fin n → ZMod 2)} (hfr : IsSympFrameOf B v)
    (c : Fin h × Bool → ZMod 2) (p : Fin h × Bool) :
    B (∑ q : Fin h × Bool, c q • v q) (v (flipBool p)) = c p := by
  rw [isAltSymBilin_sum_left hB, Finset.sum_eq_single p]
  · rw [isAltSymBilin_smul_left hB, hfr]
    simp
  · intro q _ hqp
    rw [isAltSymBilin_smul_left hB, hfr]
    simp [flipBool.injective.eq_iff, Ne.symm hqp]
  · simp

private def stdSymp {h : ℕ} (a b : Fin h × Bool → ZMod 2) : ZMod 2 :=
  ∑ p : Fin h × Bool, a p * b (flipBool p)

/-! ### Counting symplectic frames of a fixed alternating form -/

private theorem card_sympFrames_of_alt {n h : ℕ} (hh : 2 * h ≤ n) :
    ∀ (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2), IsAltSymBilin B →
      (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h) →
      (open Classical in
        (univ.filter fun v : Fin h × Bool → (Fin n → ZMod 2) => IsSympFrameOf B v).card) =
        ∏ j ∈ range h, (2 ^ (n - 2 * j) - 2 ^ (n - 2 * h)) * 2 ^ (n - 2 * j - 1) := by
  classical
  induction h generalizing n with
  | zero =>
    intro B _ _
    rw [Finset.filter_true_of_mem fun _ _ p => p.1.elim0, Finset.card_univ, Fintype.card_pi]
    simp
  | succ h ih =>
    intro B hB hrad
    have hchoice_e0 : (univ.filter fun e₀ : Fin n → ZMod 2 => ¬ ∀ w, B e₀ w = 0).card =
        2 ^ n - 2 ^ (n - 2 * (h + 1)) := by
      have h := Finset.card_filter_add_card_filter_not (s := univ) (fun u => ∀ w, B u w = 0)
      simp only [card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, hrad] at h
      omega
    have hfiber_e0 : ∀ e₀ : Fin n → ZMod 2, (¬ ∀ w, B e₀ w = 0) →
        (univ.filter fun d₀ : Fin n → ZMod 2 => B e₀ d₀ = 1).card = 2 ^ (n - 1) := fun e₀ he₀ => by
      obtain ⟨w₀, hw₀⟩ := not_forall.mp he₀
      have h0 : B e₀ 0 = 0 := (hB.symm _ _).trans (isAltSymBilin_zero_left hB _)
      have hcard := AddMonoidHom.card_filter_eq_mul_card_of_surjective
        (⟨⟨B e₀, h0⟩, hB.add_right e₀⟩ : (Fin n → ZMod 2) →+ ZMod 2)
        (fun y => (ZMod.eq_zero_or_one y).elim (fun hy => ⟨0, hy.symm ▸ h0⟩)
          (fun hy => ⟨w₀, hy.symm ▸ ZMod.eq_one_of_ne_zero hw₀⟩)) 1
      have h2n : 2 ^ n = 2 ^ (n - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fintype.card_fun, Fintype.card_fin,
        ZMod.card, h2n] at hcard
      omega
    have htail_count : ∀ (e₀ d₀ : Fin n → ZMod 2), B e₀ d₀ = 1 →
        (univ.filter fun v' : Fin h × Bool → (Fin n → ZMod 2) =>
          IsSympFrameOf B v' ∧ ∀ p, v' p ∈ LinearMap.ker (sympPairMap hB e₀ d₀)).card =
        ∏ j ∈ range h, (2 ^ ((n - 2) - 2 * j) - 2 ^ ((n - 2) - 2 * h)) *
          2 ^ ((n - 2) - 2 * j - 1) := fun e₀ d₀ hed => by
      let eW := sympOrthoEquiv hB hed
      let BW (x y : Fin (n - 2) → ZMod 2) : ZMod 2 := B (eW x).val (eW y).val
      have hval (u : LinearMap.ker (sympPairMap hB e₀ d₀)) : (eW (eW.symm u)).val = u.val :=
        congrArg Subtype.val (eW.apply_symm_apply u)
      have hBW_rad : (univ.filter fun x : Fin (n - 2) → ZMod 2 => ∀ y, BW x y = 0).card =
          2 ^ ((n - 2) - 2 * h) := by
        rw [show (n - 2) - 2 * h = n - 2 * (h + 1) by omega, ← hrad]
        refine Finset.card_bij (fun x _ => (eW x).val)
          (fun x hx => mem_filter.mpr ⟨mem_univ _, fun w => by
            rw [← sympSplitEquiv_decomp hB hed w, hB.add_right, hB.add_right,
              isAltSymBilin_smul_right hB, isAltSymBilin_smul_right hB,
              (sympOrthoEquiv_orth hB hed x).1, (sympOrthoEquiv_orth hB hed x).2]
            change _ + _ + BW x ((sympSplitEquiv hB hed).symm w).snd = 0
            rw [(mem_filter.mp hx).2 ((sympSplitEquiv hB hed).symm w).snd]
            simp⟩)
          (fun _ _ _ _ h' => eW.injective (Subtype.ext h')) fun u hu =>
            ⟨eW.symm ⟨u, (mem_ker_sympPairMap_iff hB).mpr
                ⟨(mem_filter.mp hu).2 e₀, (mem_filter.mp hu).2 d₀⟩⟩,
              mem_filter.mpr ⟨mem_univ _, fun y =>
                (congrArg (B · _) (hval _)).trans ((mem_filter.mp hu).2 _)⟩, hval _⟩
      rw [← ih (by omega : 2 * h ≤ n - 2) BW
        ⟨fun _ y z => (congrArg (fun u => B _ u.val) (eW.map_add y z)).trans (hB.add_right ..),
          fun _ _ => hB.symm _ _, fun _ => hB.self_zero _⟩ hBW_rad]
      exact (Finset.card_bij (fun u _ p => (eW (u p)).val)
        (fun u h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2, fun p => (eW (u p)).property⟩)
        (fun _ _ _ _ h' => funext fun p => eW.injective (Subtype.ext (congrFun h' p)))
        fun v' hv' => ⟨fun p => eW.symm ⟨v' p, (mem_filter.mp hv').2.2 p⟩,
          mem_filter.mpr ⟨mem_univ _, fun p q =>
            (congrArg₂ B (hval _) (hval _)).trans ((mem_filter.mp hv').2.1 p q)⟩,
          funext fun _ => hval _⟩).symm
    let S_pair := (univ.filter fun e₀ : Fin n → ZMod 2 => ¬ ∀ w, B e₀ w = 0).sigma
      fun e₀ => univ.filter fun d₀ : Fin n → ZMod 2 => B e₀ d₀ = 1
    have hbij_triple :
        (univ.filter fun v : Fin (h + 1) × Bool → (Fin n → ZMod 2) => IsSympFrameOf B v).card =
          (S_pair.sigma fun p => univ.filter fun v' : Fin h × Bool → (Fin n → ZMod 2) =>
            IsSympFrameOf B v' ∧ ∀ q, v' q ∈ LinearMap.ker (sympPairMap hB p.fst p.snd)).card := by
      refine Finset.card_bij'
        (fun v _ => ⟨⟨v (0, false), v (0, true)⟩, fun p => v (p.1.succ, p.2)⟩)
        (fun t _ p => Fin.cases (if p.2 then t.1.2 else t.1.1) (fun k => t.2 (k, p.2)) p.1)
        ?_ ?_ (fun v _ => funext fun ⟨i, b⟩ => Fin.cases (by cases b <;> rfl) (fun _ => rfl) i)
        (fun _ _ => rfl)
      · intro v hv
        have hfr := (mem_filter.mp hv).2
        have h01 : B (v (0, false)) (v (0, true)) = 1 := hfr (0, false) (0, true)
        have h0 (q : Fin h × Bool) (b : Bool) : B (v (q.1.succ, q.2)) (v (0, b)) = 0 := by
          simpa [flipBool, Ne.symm (Fin.succ_ne_zero q.1)] using hfr (q.1.succ, q.2) (0, b)
        refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,
            fun hall => one_ne_zero (h01.symm.trans (hall _))⟩,
          mem_filter.mpr ⟨mem_univ _, h01⟩⟩, mem_filter.mpr ⟨mem_univ _,
          fun p q => by simpa [flipBool, Prod.ext_iff] using hfr (p.1.succ, p.2) (q.1.succ, q.2),
          fun q => (mem_ker_sympPairMap_iff hB).mpr ⟨h0 q false, h0 q true⟩⟩⟩
      · rintro ⟨⟨e₀, d₀⟩, v'⟩ hmem
        have hed : B e₀ d₀ = 1 :=
          (mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hmem).1).2).2
        rcases (mem_filter.mp (Finset.mem_sigma.mp hmem).2).2 with ⟨hfr', horth'⟩
        have horth q := (mem_ker_sympPairMap_iff hB).mp (horth' q)
        refine mem_filter.mpr ⟨mem_univ _, fun ⟨i, bi⟩ ⟨j, bj⟩ => ?_⟩
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · cases bi <;> cases bj <;> simp [flipBool, hB.self_zero, hed, hB.symm d₀ e₀]
        · cases bi <;> rw [hB.symm] <;>
            simp [flipBool, (horth (j', bj)).1, (horth (j', bj)).2, Fin.succ_ne_zero]
        · cases bj <;>
            simp [flipBool, (horth (i', bi)).1, (horth (i', bi)).2, Ne.symm (Fin.succ_ne_zero i')]
        · simpa [flipBool, Prod.ext_iff] using hfr' (i', bi) (j', bj)
    rw [hbij_triple, Finset.card_sigma,
      Finset.sum_congr (s₁ := S_pair) rfl fun p hp =>
        htail_count p.1 p.2 (mem_filter.mp (Finset.mem_sigma.mp hp).2).2,
      Finset.sum_const, smul_eq_mul, Finset.card_sigma,
      Finset.sum_congr (s₁ := univ.filter _) rfl fun e₀ he₀ => hfiber_e0 e₀ (mem_filter.mp he₀).2,
      Finset.sum_const, smul_eq_mul, hchoice_e0, Finset.prod_range_succ', mul_comm]
    exact congrArg (· * _) <| Finset.prod_congr rfl fun j _ => by
      rw [show (n - 2) - 2 * j = n - 2 * (j + 1) by omega,
        show (n - 2) - 2 * h = n - 2 * (h + 1) by omega]

/-! ### Counting alternating forms over a fixed linearly independent frame -/

private theorem card_altBilin_of_frame {n h : ℕ}
    (v : Fin h × Bool → (Fin n → ZMod 2)) (hli : LinearIndependent (ZMod 2) v) :
    (open Classical in
      (univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
        IsAltSymBilin B ∧
        (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h) ∧
        IsSympFrameOf B v).card) = 2 ^ (2 * h * (n - 2 * h)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite ((Fin n → ZMod 2) →ₗ[ZMod 2] (Fin h × Bool → ZMod 2)) :=
    Finite.of_injective _ DFunLike.coe_injective
  let _ : Fintype ((Fin n → ZMod 2) →ₗ[ZMod 2] (Fin h × Bool → ZMod 2)) := Fintype.ofFinite _
  have hstd_single : ∀ (a : Fin h × Bool → ZMod 2) (p : Fin h × Bool),
      stdSymp a (Pi.single (flipBool p) 1) = a p := fun a p => by
    simp [stdSymp, Pi.single_apply, flipBool.injective.eq_iff]
  have hker_card : ∀ π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin h × Bool → ZMod 2),
      (∀ p, π (v p) = Pi.single p 1) →
      (univ.filter fun u : Fin n → ZMod 2 => π u = 0).card = 2 ^ (n - 2 * h) := fun π hπv => by
    have hcard := LinearMap.card_ker_eq_pow_sub_finrank π
    rw [LinearMap.range_eq_top.mpr fun a =>
        ⟨∑ p, a p • v p, funext fun q => by simp [map_sum, hπv, Pi.single_apply]⟩,
      finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hcard
    simpa only [← Fintype.card_subtype, LinearMap.mem_ker, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_bool, mul_comm h 2, ZMod.card] using hcard
  let res : ((Fin n → ZMod 2) →ₗ[ZMod 2] (Fin h × Bool → ZMod 2)) →ₗ[ZMod 2]
      (Fin h × Bool → Fin h × Bool → ZMod 2) :=
    { toFun := fun π p => π (v p), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let mkB (π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin h × Bool → ZMod 2))
      (x y : Fin n → ZMod 2) : ZMod 2 := stdSymp (π x) (π y)
  have hbij : (univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
      IsAltSymBilin B ∧
      (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h) ∧
      IsSympFrameOf B v).card =
      (univ.filter fun π => res π = fun p => Pi.single p 1).card := by
    refine (Finset.card_bij' (fun π _ => mkB π)
      (fun B hB =>
        { toFun := fun x p => B x (v (flipBool p))
          map_add' := fun _ _ => funext fun _ => isAltSymBilin_add_left (mem_filter.mp hB).2.1 ..
          map_smul' := fun _ _ => funext fun _ =>
            isAltSymBilin_smul_left (mem_filter.mp hB).2.1 .. })
      ?_ ?_ ?_ ?_).symm
    · intro π hπ
      have hπv : ∀ p, π (v p) = Pi.single p 1 := congrFun (mem_filter.mp hπ).2
      have hrad_eq : (univ.filter fun u : Fin n → ZMod 2 => ∀ w, mkB π u w = 0) =
          univ.filter fun u : Fin n → ZMod 2 => π u = 0 :=
        Finset.filter_congr fun u _ => ⟨fun hall => funext fun p => by
            simpa [mkB, hπv, hstd_single] using hall (v (flipBool p)),
          fun hu w => by simp [mkB, stdSymp, hu]⟩
      refine mem_filter.mpr ⟨mem_univ _,
        ⟨fun _ _ _ => by simp [mkB, stdSymp, map_add, mul_add, Finset.sum_add_distrib],
          fun _ _ => Fintype.sum_equiv flipBool _ _ fun _ => by simp [flipBool_flipBool, mul_comm],
          fun x => (Fintype.sum_prod_type _).trans <| Finset.sum_eq_zero fun i _ => by
            simp [flipBool, mul_comm (π x (i, true)), CharTwo.add_self_eq_zero]⟩,
        hrad_eq ▸ hker_card π hπv, fun p q => ?_⟩
      simp only [mkB, hπv, stdSymp, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
        mem_univ, ↓reduceIte]
      by_cases hq : q = flipBool p <;> simp [hq, Ne.symm]
    · intro B hBmem
      exact mem_filter.mpr ⟨mem_univ _, funext fun p => funext fun q => by
        simpa [res, Pi.single_apply, flipBool.injective.eq_iff, LinearMap.coe_mk, AddHom.coe_mk]
          using (mem_filter.mp hBmem).2.2.2 p (flipBool q)⟩
    · intro π hπ
      have hπv : ∀ p, π (v p) = Pi.single p 1 := congrFun (mem_filter.mp hπ).2
      exact LinearMap.ext fun x => funext fun p => by simp [mkB, hπv, hstd_single]
    · intro B hBmem
      rcases (mem_filter.mp hBmem).2 with ⟨hB, hrad, hfr⟩
      let π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin h × Bool → ZMod 2) :=
        { toFun := fun x p => B x (v (flipBool p))
          map_add' := fun _ _ => funext fun _ => isAltSymBilin_add_left hB ..
          map_smul' := fun _ _ => funext fun _ => isAltSymBilin_smul_left hB .. }
      have hπv : ∀ p, π (v p) = Pi.single p 1 := fun p => funext fun q => by
        simpa [π, Pi.single_apply, flipBool.injective.eq_iff, LinearMap.coe_mk, AddHom.coe_mk] using
          hfr p (flipBool q)
      have hrad_eq : (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0) =
          univ.filter fun u : Fin n → ZMod 2 => π u = 0 :=
        Finset.eq_of_subset_of_card_le
          (fun u hu => mem_filter.mpr ⟨mem_univ _, funext fun p => (mem_filter.mp hu).2 _⟩)
          (by rw [hrad, hker_card π hπv])
      have hdecomp : ∀ z w, B (z + ∑ p, π z p • v p) w = 0 := fun z => by
        have hmem : z + ∑ p, π z p • v p ∈ univ.filter fun u : Fin n → ZMod 2 => π u = 0 :=
          mem_filter.mpr ⟨mem_univ _, funext fun q => by
            simp [map_add, map_sum, hπv, Pi.single_apply, CharTwo.add_self_eq_zero]⟩
        exact (mem_filter.mp (hrad_eq.symm ▸ hmem)).2
      refine funext fun x => funext fun y => ?_
      have hBx : B x y = B (∑ p, π x p • v p) (∑ q, π y q • v q) :=
        (CharTwo.add_eq_zero.mp ((isAltSymBilin_add_left hB ..).symm.trans (hdecomp x y))).trans <|
          CharTwo.add_eq_zero.mp ((hB.add_right ..).symm.trans ((hB.symm _ _).trans (hdecomp y _)))
      rw [hBx, isAltSymBilin_sum_left hB]
      refine sum_congr rfl fun p _ => ?_
      rw [isAltSymBilin_smul_left hB, hB.symm]
      exact congrArg (π x p * ·) <| by
        simpa [π, flipBool_flipBool, LinearMap.coe_mk, AddHom.coe_mk] using
          (isSympFrameOf_eval_span_swap hB hfr (π y) (flipBool p)).symm
  have hres_surj : Function.Surjective res := fun M => by
    obtain ⟨W₀, hcompl⟩ := Submodule.exists_isCompl (Submodule.span (ZMod 2) (Set.range v))
    refine ⟨((Module.Basis.span hli).constr (ZMod 2) M).comp
      (Submodule.projectionOnto _ W₀ hcompl), funext fun p => ?_⟩
    simp only [res, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp, Function.comp_apply,
      Submodule.projectionOnto_apply_of_mem_left hcompl (Submodule.subset_span ⟨p, rfl⟩)]
    rw [← Module.Basis.span_apply hli p, Module.Basis.constr_basis]
  rw [hbij, LinearMap.card_filter_eq_card_ker res (hres_surj _),
    LinearMap.card_ker_eq_pow_sub_finrank res, LinearMap.range_eq_top.mpr hres_surj, finrank_top,
    Module.finrank_linearMap]
  simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, card_univ,
    smul_eq_mul, mul_one, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, ZMod.card]
  exact congrArg (2 ^ ·) (by rw [show h * 2 = 2 * h by omega, mul_comm n (2 * h), ← Nat.mul_sub])

/-! ### Double counting and Sloane–Berlekamp integer divisibility -/

private theorem card_altBilin_mul_frames {n h : ℕ} (hh : 2 * h ≤ n) :
    (univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
      IsAltSymBilin B ∧
      (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h)).card *
      (∏ j ∈ range h, (2 ^ (n - 2 * j) - 2 ^ (n - 2 * h)) * 2 ^ (n - 2 * j - 1)) =
    (∏ i ∈ range (2 * h), (2 ^ n - 2 ^ i)) * 2 ^ (2 * h * (n - 2 * h)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set AB := univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
    IsAltSymBilin B ∧
    (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h)
  set LI := univ.filter fun v : Fin h × Bool → (Fin n → ZMod 2) => LinearIndependent (ZMod 2) v
  set S1 := AB.sigma fun B =>
    univ.filter fun v : Fin h × Bool → (Fin n → ZMod 2) => IsSympFrameOf B v
  set S2 := LI.sigma fun v => AB.filter fun B => IsSympFrameOf B v
  have h1 : S1.card = AB.card *
      ∏ j ∈ range h, (2 ^ (n - 2 * j) - 2 ^ (n - 2 * h)) * 2 ^ (n - 2 * j - 1) := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun B hB =>
        card_sympFrames_of_alt hh B (mem_filter.mp hB).2.1 (mem_filter.mp hB).2.2,
      Finset.sum_const, smul_eq_mul]
  have hLI : LI.card = ∏ i ∈ range (2 * h), (2 ^ n - 2 ^ i) := by
    obtain ⟨e⟩ := Fintype.card_eq.mp (by
      simp [Fintype.card_prod, mul_comm] : Fintype.card (Fin h × Bool) = Fintype.card (Fin (2 * h)))
    have hcard := card_linearIndependent (K := ZMod 2) (V := Fin n → ZMod 2) (k := 2 * h)
      (by simpa [Module.finrank_fintype_fun_eq_card] using hh)
    simp only [Fintype.card_fin, ZMod.card, Module.finrank_fintype_fun_eq_card,
      Fin.prod_univ_eq_prod_range (fun i => 2 ^ n - 2 ^ i)] at hcard
    rw [← hcard, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      (Equiv.subtypeEquiv (Equiv.arrowCongr e (Equiv.refl _)) fun v =>
        (linearIndependent_equiv e.symm).symm)
  have h2 : S2.card = (∏ i ∈ range (2 * h), (2 ^ n - 2 ^ i)) * 2 ^ (2 * h * (n - 2 * h)) := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun v hv => by
        convert card_altBilin_of_frame v (mem_filter.mp hv).2 using 2
        ext B
        simp only [AB, mem_filter, mem_univ, true_and, and_assoc],
      Finset.sum_const, smul_eq_mul, hLI]
  have hbij : S1.card = S2.card :=
    Finset.card_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩)
      (fun ⟨B, v⟩ hp => by
        rcases Finset.mem_sigma.mp hp with ⟨hBmem, hv⟩
        have hli : LinearIndependent (ZMod 2) v :=
          Fintype.linearIndependent_iff.mpr fun g hg p => by
          rw [← isSympFrameOf_eval_span_swap (mem_filter.mp hBmem).2.1 (mem_filter.mp hv).2 g p,
            hg, isAltSymBilin_zero_left (mem_filter.mp hBmem).2.1]
        exact Finset.mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hli⟩,
          mem_filter.mpr ⟨hBmem, (mem_filter.mp hv).2⟩⟩)
      (fun ⟨v, B⟩ hp => by
        rcases mem_filter.mp (Finset.mem_sigma.mp hp).2 with ⟨hBmem, hfr⟩
        exact Finset.mem_sigma.mpr ⟨hBmem, mem_filter.mpr ⟨mem_univ _, hfr⟩⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [← h1, ← h2, hbij]

theorem sloaneBerlekamp_double_count_factor {n h : ℕ} (hh : 2 * h ≤ n) :
    (univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
      IsAltSymBilin B ∧
      (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h)).card *
      (∏ j ∈ range h, (4 ^ (j + 1) - 1)) =
    2 ^ (h * (h - 1)) * (∏ i ∈ range (2 * h), (2 ^ (n - i) - 1)) := by
  set c := (univ.filter fun B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 =>
    IsAltSymBilin B ∧
    (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h)).card
  have hmain := card_altBilin_mul_frames hh
  have hG : (∏ i ∈ range (2 * h), (2 ^ n - 2 ^ i)) =
      2 ^ (h * (2 * h - 1)) * ∏ i ∈ range (2 * h), (2 ^ (n - i) - 1) := by
    have hterm : ∀ i ∈ range (2 * h), 2 ^ n - 2 ^ i = 2 ^ i * (2 ^ (n - i) - 1) := fun i hi => by
      have hilt : i < 2 * h := mem_range.mp hi
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le (by omega)]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.sum_range_id (2 * h), mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  have hF : (∏ j ∈ range h, (2 ^ (n - 2 * j) - 2 ^ (n - 2 * h)) * 2 ^ (n - 2 * j - 1)) =
      2 ^ (h * (2 * n - 3 * h)) * ∏ j ∈ range h, (4 ^ (j + 1) - 1) := by
    have hterm : ∀ j ∈ range h,
        (2 ^ (n - 2 * j) - 2 ^ (n - 2 * h)) * 2 ^ (n - 2 * j - 1) =
          2 ^ ((n - 2 * h) + (n - 2 * j - 1)) * (4 ^ (h - j) - 1) := fun j hj => by
      have hjlt : j < h := mem_range.mp hj
      have h4 : 4 ^ (h - j) = 2 ^ (2 * (h - j)) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
      have hsub : 2 ^ (n - 2 * j) - 2 ^ (n - 2 * h) =
          2 ^ (n - 2 * h) * (2 ^ (2 * (h - j)) - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add,
          show n - 2 * h + 2 * (h - j) = n - 2 * j by omega]
      rw [h4, pow_add, hsub]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    · congr 1
      have hsum1 : ∀ k ≤ n / 2, ∑ j ∈ range k, (n - 2 * j - 1) = k * (n - k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          intro hk
          rw [Finset.sum_range_succ, ih (by omega)]
          zify [show k ≤ n by omega, show k + 1 ≤ n by omega, show 2 * k ≤ n by omega,
            show 1 ≤ n - 2 * k by omega]
          ring
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        hsum1 h (by omega), ← Nat.mul_add, show (n - 2 * h) + (n - h) = 2 * n - 3 * h by omega]
    · rw [← Finset.prod_range_reflect (fun j => 4 ^ (j + 1) - 1) h]
      exact Finset.prod_congr rfl fun j hj =>
        congrArg (fun t => 4 ^ t - 1) (by
          have := mem_range.mp hj
          omega)
  have hexp_eq : h * (2 * n - 3 * h) + h * (h - 1) =
      h * (2 * h - 1) + 2 * h * (n - 2 * h) := by
    cases h with
    | zero => simp
    | succ k =>
      zify [show 3 * (k + 1) ≤ 2 * n by omega, show 2 * (k + 1) ≤ n by omega,
        show 1 ≤ 2 * (k + 1) by omega, show 1 ≤ k + 1 by omega]
      ring
  rw [hG, hF] at hmain
  refine Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) (n := h * (2 * n - 3 * h))) ?_
  calc 2 ^ (h * (2 * n - 3 * h)) * (c * ∏ j ∈ range h, (4 ^ (j + 1) - 1))
      = c * (2 ^ (h * (2 * n - 3 * h)) * ∏ j ∈ range h, (4 ^ (j + 1) - 1)) := by ring
    _ = 2 ^ (h * (2 * n - 3 * h) + h * (h - 1)) * ∏ i ∈ range (2 * h), (2 ^ (n - i) - 1) := by
          rw [hmain, hexp_eq, pow_add]
          ring
    _ = _ := by
          rw [pow_add]
          ring

/-- Exact integer divisibility underlying the Sloane–Berlekamp `RM(2, n)` weight enumerator. -/
theorem sloaneBerlekamp_den_dvd_num {n h : ℕ} (hh : 2 * h ≤ n) :
    (∏ j ∈ range h, (4 ^ (j + 1) - 1)) ∣ (∏ i ∈ range (2 * h), (2 ^ (n - i) - 1)) := by
  have hdvd : (∏ j ∈ range h, (4 ^ (j + 1) - 1)) ∣
      2 ^ (h * (h - 1)) * (∏ i ∈ range (2 * h), (2 ^ (n - i) - 1)) :=
    ⟨_, (sloaneBerlekamp_double_count_factor hh).symm.trans (mul_comm _ _)⟩
  have hcop : Nat.Coprime (∏ j ∈ range h, (4 ^ (j + 1) - 1)) (2 ^ (h * (h - 1))) :=
    Nat.Coprime.pow_right _ <| Nat.Coprime.prod_left fun j _ =>
      Nat.coprime_two_right.mpr <| Nat.odd_iff.mpr <| by
        have hpow : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by omega)
        rw [pow_succ]
        omega
  exact hcop.dvd_of_dvd_mul_left hdvd

end

end Cslib.BooleanAnalysis.DicksonBent
