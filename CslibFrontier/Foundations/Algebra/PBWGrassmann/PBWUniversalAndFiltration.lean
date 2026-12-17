/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.PBWGrassmann.PBWEnvelopingAlgebra
public import Mathlib.Algebra.Lie.UniversalEnveloping

import Mathlib.Tactic.Abel

/-!
# PBW Universal Property, Mathlib Bridge, Filtration, and Concrete Realizations

Establishes the `∃!` universal property of `PBWEnvAlg L`, builds the computable `R`-algebra
isomorphism `universalEnvelopingEquivPBW` with Mathlib's `UniversalEnvelopingAlgebra R L` for any
finite-rank free `R`-Lie algebra `e : L ≃ₗ[R] (Fin d → R)` (transferring PBW ordered-monomial bases
and unconditional injectivity of `UniversalEnvelopingAlgebra.ι R`), develops the PBW degree
filtration and associated graded commutativity, and realizes the `3`-dimensional Heisenberg and
`sl_2(R)` algebras together with universal integral Casimir centrality.

## Main results

* `Cslib.Algebra.PBWAndGrassmannPlucker.pbwLift`, `pbwLift_pbwEmbed`, and `pbwEnvAlg_universal`:
  computable universal algebra homomorphism and `∃!` universal property of `PBWEnvAlg L`.
* `Cslib.Algebra.PBWAndGrassmannPlucker.universalEnvelopingEquivPBW`,
  `universalEnvelopingAlgebra_ι_injective`, `universalEnvelopingPBWBasis`, and
  `exists_universalEnvelopingPBWBasis`: computable isomorphism with Mathlib's
  `UniversalEnvelopingAlgebra R L`, unconditional injectivity of `ι R`, and ordered-monomial basis.
* `Cslib.Algebra.PBWAndGrassmannPlucker.pbwFilteredSubmod`, `pbwFilteredEquiv`,
  `pbwGradedSuccEquiv`, `pbwFilteredSubmod_mul_mem`, and `pbwFilteredSubmod_comm_mem`: degree
  filtration, free filtered/graded isomorphisms, and commutator degree drop `[U_{≤ p}, U_{≤ q}] ⊆
  U_{≤ p + q - 1}`.
* `Cslib.Algebra.PBWAndGrassmannPlucker.heisenberg_pbw_comm`, `heisenberg_pbw_center`,
  `sl2_pbw_he`, `sl2_pbw_hf`, `sl2_pbw_ef`, and `sl2IntegralCasimir_comm`: universal all-`CommRing`
  presentations of `heis_3(R)` and `sl_2(R)` and centrality of the integral Casimir element.

## Implementation notes

* All definitions are strictly computable (`0 noncomputable`) and avoid `Real` and `Complex`.
* This module depends only on the public interface of `PBWEnvelopingAlgebra` (`pbwLinearLift`,
  `PBWEnvAlg.ext`, `pbwMonomialElem_span_top`, `pbwCoeff_pbwGen_mul_monomialElem_ne_zero`, and
  `pbwBasis`), keeping `PBWEnvAlg`'s quotient representation encapsulated.
* The commutator derivation identities `comm_mul_right` and `comm_mul_left` are shared between the
  filtered commutator degree-drop proof and the `sl_2(R)` integral Casimir centrality proof.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.PBWAndGrassmannPlucker

open scoped BigOperators
open PBWAction

universe u v

/-! ### 1. Shared bounded-degree expansion, generator induction, and universal property -/

section UniversalProperty

variable {R : Type u} [CommRing R] {d : ℕ}

private theorem pbwEnvAlg_eq_sum_of_degree_le (L : FreeLieStruct R d) {k : ℕ} {a : PBWEnvAlg L}
    (ha : ∀ w : PBWMonomial d, k < w.val.length → pbwCoeff L w a = 0) :
    a = ∑ u : PBWMonomialLe d k, pbwCoeff L u.val a • pbwMonomialElem L u.val := by
  refine PBWEnvAlg.ext fun z => ?_
  rw [map_sum]
  have hterm (u : PBWMonomialLe d k) :
      pbwCoeff L z (pbwCoeff L u.val a • pbwMonomialElem L u.val) =
        if u.val = z then pbwCoeff L u.val a else 0 := by
    rw [map_smul, smul_eq_mul, pbwCoeff_pbwMonomialElem]
    split_ifs <;> simp only [mul_one, mul_zero]
  simp_rw [hterm]
  by_cases hz : z.val.length ≤ k
  · rw [sum_eq_single ⟨z, hz⟩]
    · simp only [↓reduceIte]
    · intro u hu
      dsimp only at hu
      simp only [hu, ↓reduceIte]
  · rw [ha z (lt_of_not_ge hz)]
    refine (Finset.sum_eq_zero fun u _ => ?_).symm
    have hne : u.val ≠ z := fun h => hz (h ▸ u.property)
    simp only [hne, ↓reduceIte]

private theorem pbwEnvAlg_ind_gen (L : FreeLieStruct R d) (P : PBWEnvAlg L → Prop)
    (hzero : P 0) (hone : P 1)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (r : R) (a : PBWEnvAlg L), P a → P (r • a))
    (hgen : ∀ (i : Fin d) (a : PBWEnvAlg L), P a → P (pbwGen L i * a))
    (a : PBWEnvAlg L) : P a := by
  have hlist : ∀ l : List (Fin d), P (l.map (pbwGen L)).prod := fun l => by
    induction l with
    | nil => exact hone
    | cons i tl ih => exact hgen i _ ih
  have ha : a ∈ Submodule.span R (Set.range (pbwMonomialElem L)) :=
    (pbwMonomialElem_span_top L).symm ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ hzero (fun x y _ _ hx hy => hadd x y hx hy)
    (fun r x _ hx => hsmul r x hx) ha
  rintro _ ⟨w, rfl⟩
  rw [pbwMonomialElem_eq_list_prod]
  exact hlist w.val

private theorem lieBracketVec_stdBasis (L : FreeLieStruct R d) (x y : Fin d) :
    lieBracketVec L (fun j => if j = x then 1 else 0) (fun j => if j = y then 1 else 0) =
      ∑ m : Fin d, L.structConst x y m • (fun j => if j = m then 1 else 0) := by
  funext k
  simp only [lieBracketVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single x fun i hi =>
        Finset.sum_eq_zero fun _ _ => by simp only [hi, ↓reduceIte, zero_mul],
    Fintype.sum_eq_single y fun j hj => by simp only [hj, ↓reduceIte, mul_zero, zero_mul],
    Fintype.sum_eq_single k fun m hm => by simp only [Ne.symm hm, ↓reduceIte, mul_zero]]
  simp only [↓reduceIte, one_mul, mul_one]

private theorem pbwGen_comm (L : FreeLieStruct R d) (x y : Fin d) :
    pbwGen L x * pbwGen L y - pbwGen L y * pbwGen L x =
      ∑ m : Fin d, L.structConst x y m • pbwGen L m := by
  have h := pbwEmbed_lieBracketVec L
    (fun j => if j = x then 1 else 0) (fun j => if j = y then 1 else 0)
  rw [lieBracketVec_stdBasis, map_sum] at h
  dsimp only [pbwGen]
  simpa only [map_smul] using h.symm

private theorem pbwMonomialElem_cons (L : FreeLieStruct R d) (x : Fin d) (rest : List (Fin d))
    (h : (x :: rest).Pairwise (· ≤ ·)) :
    pbwMonomialElem L (⟨x :: rest, h⟩ : PBWMonomial d) =
      pbwGen L x * pbwMonomialElem L (⟨rest, (List.pairwise_cons.mp h).right⟩ : PBWMonomial d) := by
  let wx : PBWMonomial d := ⟨x :: rest, h⟩
  let wr : PBWMonomial d := ⟨rest, (List.pairwise_cons.mp h).right⟩
  change pbwMonomialElem L wx = pbwGen L x * pbwMonomialElem L wr
  rw [pbwMonomialElem_eq_list_prod L wx, pbwMonomialElem_eq_list_prod L wr]
  exact List.prod_cons

private theorem pbwGen_mul_monomialElem_cons (L : FreeLieStruct R d) (x y : Fin d)
    (v : List (Fin d)) (hyv : (y :: v).Pairwise (· ≤ ·)) :
    pbwGen L x * pbwMonomialElem L ⟨y :: v, hyv⟩ =
      pbwGen L y * (pbwGen L x * pbwMonomialElem L ⟨v, (List.pairwise_cons.mp hyv).right⟩) +
        ∑ m : Fin d, L.structConst x y m •
          (pbwGen L m * pbwMonomialElem L ⟨v, (List.pairwise_cons.mp hyv).right⟩) := by
  let hv : PBWMonomial d := ⟨v, (List.pairwise_cons.mp hyv).right⟩
  have hxy : pbwGen L x * pbwGen L y =
      pbwGen L y * pbwGen L x + ∑ m : Fin d, L.structConst x y m • pbwGen L m :=
    eq_add_of_sub_eq' (pbwGen_comm L x y)
  calc pbwGen L x * pbwMonomialElem L ⟨y :: v, hyv⟩
      = (pbwGen L x * pbwGen L y) * pbwMonomialElem L hv := by
        rw [pbwMonomialElem_cons, mul_assoc]
    _ = (pbwGen L y * pbwGen L x + ∑ m : Fin d, L.structConst x y m • pbwGen L m) *
          pbwMonomialElem L hv := by
        rw [hxy]
    _ = pbwGen L y * (pbwGen L x * pbwMonomialElem L hv) +
          ∑ m : Fin d, L.structConst x y m • (pbwGen L m * pbwMonomialElem L hv) := by
        rw [add_mul, mul_assoc, Finset.sum_mul]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun m _ => ?_)
        rw [Algebra.smul_mul_assoc]

private theorem pbwEval_mul_monomial (L : FreeLieStruct R d) {A : Type v} [Ring A] [Algebra R A]
    (f : (Fin d → R) →ₗ[R] A)
    (hf : ∀ u v : Fin d → R, f (lieBracketVec L u v) = f u * f v - f v * f u) :
    ∀ (n : ℕ) (w : PBWMonomial d), w.val.length ≤ n → ∀ (x : Fin d),
      pbwLinearLift L (fun u => (u.val.map fun i => f (fun j => if j = i then 1 else 0)).prod)
          (pbwGen L x * pbwMonomialElem L w) =
        f (fun j => if j = x then 1 else 0) *
          (w.val.map fun i => f (fun j => if j = i then 1 else 0)).prod := by
  let e : Fin d → A := fun i => f (fun j => if j = i then 1 else 0)
  let ev : PBWEnvAlg L →ₗ[R] A := pbwLinearLift L (fun u => (u.val.map e).prod)
  have hbracket (x y : Fin d) :
      ∑ m : Fin d, L.structConst x y m • e m = e x * e y - e y * e x := by
    have h := hf (fun j => if j = x then 1 else 0) (fun j => if j = y then 1 else 0)
    rw [lieBracketVec_stdBasis, map_sum] at h
    simpa only [map_smul] using h
  have hle_case (x : Fin d) (w : PBWMonomial d) (hxw : ∀ a ∈ w.val, x ≤ a) :
      ev (pbwGen L x * pbwMonomialElem L w) = e x * (w.val.map e).prod :=
    (congrArg ev (pbwMonomialElem_cons L x w.val
      (List.pairwise_cons.mpr ⟨hxw, w.property⟩)).symm).trans
        ((pbwLinearLift_monomialElem L _ _).trans List.prod_cons)
  -- Induct on monomial degree and leading letter via `monomial_ind_le_or_gt`.
  exact monomial_ind_le_or_gt
    (fun x w => ev (pbwGen L x * pbwMonomialElem L w) = e x * (w.val.map e).prod)
    hle_case
    (fun n x y v hwl hv_len hyx ih => by
      have hv_pair : v.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hwl).right
      have hy_le : ∀ a ∈ v, y ≤ a := (List.pairwise_cons.mp hwl).left
      let hv : PBWMonomial d := ⟨v, hv_pair⟩
      rw [pbwGen_mul_monomialElem_cons L x y v hwl, map_add, map_sum]
      -- Expand `pbwGen L x * pbwMonomialElem L hv` into bounded-degree monomials.
      have hxv_sum : pbwGen L x * pbwMonomialElem L hv =
          ∑ u : PBWMonomialLe d (v.length + 1),
            pbwCoeff L u.val (pbwGen L x * pbwMonomialElem L hv) • pbwMonomialElem L u.val :=
        pbwEnvAlg_eq_sum_of_degree_le L fun z hz => by
          by_contra hne
          have hlen := (pbwCoeff_pbwGen_mul_monomialElem_ne_zero L x hv z hne).left
          dsimp only [hv] at hlen
          omega
      have h1 : ev (pbwGen L y * (pbwGen L x * pbwMonomialElem L hv)) =
          e y * (e x * (v.map e).prod) := by
        rw [← ih hv hv_len x, hxv_sum, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Algebra.mul_smul_comm, map_smul, map_smul, Algebra.mul_smul_comm]
        by_cases htu : pbwCoeff L u.val (pbwGen L x * pbwMonomialElem L hv) = 0
        · rw [htu, zero_smul, zero_smul]
        · refine congrArg (pbwCoeff L u.val (pbwGen L x * pbwMonomialElem L hv) • ·) ?_
          rw [pbwLinearLift_monomialElem]
          by_cases hu_le : u.val.val.length ≤ n
          · exact ih u.val hu_le y
          · have hsupp := pbwCoeff_pbwGen_mul_monomialElem_ne_zero L x hv u.val htu
            have hlen_u := u.property
            dsimp only [hv] at hsupp
            exact hle_case y u.val fun a ha =>
              (hsupp.right (by omega) a ha).elim (fun h => h ▸ le_of_lt hyx) (hy_le a)
      have h2 :
          (∑ m : Fin d, ev (L.structConst x y m • (pbwGen L m * pbwMonomialElem L hv))) =
            (e x * e y - e y * e x) * (v.map e).prod := by
        rw [← hbracket x y, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_smul, Algebra.smul_mul_assoc]
        exact congrArg (L.structConst x y m • ·) (ih hv hv_len m)
      rw [h1, h2, List.map_cons, List.prod_cons, sub_mul, ← mul_assoc, ← mul_assoc,
        add_sub_cancel])

/-- Computable universal `R`-algebra homomorphism `PBWEnvAlg L →ₐ[R] A` extending any
bracket-preserving `R`-linear map `f : (Fin d → R) →ₗ[R] A`. -/
def pbwLift (L : FreeLieStruct R d) {A : Type v} [Ring A] [Algebra R A]
    (f : (Fin d → R) →ₗ[R] A)
    (hf : ∀ u v : Fin d → R, f (lieBracketVec L u v) = f u * f v - f v * f u) :
    PBWEnvAlg L →ₐ[R] A :=
  let e : Fin d → A := fun i => f (fun j => if j = i then 1 else 0)
  let ev : PBWEnvAlg L →ₗ[R] A := pbwLinearLift L (fun w => (w.val.map e).prod)
  let w0 : PBWMonomial d := ⟨[], List.Pairwise.nil⟩
  have h1 : (1 : PBWEnvAlg L) = pbwMonomialElem L w0 :=
    (pbwMonomialElem_eq_list_prod L w0).symm
  have hev1 : ev 1 = 1 := by
    rw [h1]
    exact pbwLinearLift_monomialElem L (fun w => (w.val.map e).prod) w0
  { toFun := ev
    map_one' := hev1
    map_mul' := fun a b => by
      have hgen (x : Fin d) (c : PBWEnvAlg L) : ev (pbwGen L x * c) = e x * ev c := by
        have hc : c ∈ Submodule.span R (Set.range (pbwMonomialElem L)) :=
          (pbwMonomialElem_span_top L).symm ▸ Submodule.mem_top
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
        · rintro _ ⟨w, rfl⟩
          rw [pbwLinearLift_monomialElem]
          exact pbwEval_mul_monomial L f hf w.val.length w le_rfl x
        · simp
        · intro y z _ _ hy hz
          rw [mul_add, map_add, map_add, mul_add, hy, hz]
        · intro r y _ hy
          rw [Algebra.mul_smul_comm, map_smul, map_smul, Algebra.mul_smul_comm, hy]
      exact pbwEnvAlg_ind_gen L (fun x => ev (x * b) = ev x * ev b)
        (by simp)
        (by rw [one_mul, hev1, one_mul])
        (fun x y hx hy => by rw [add_mul, map_add, map_add, add_mul, hx, hy])
        (fun r x hx => by rw [Algebra.smul_mul_assoc, map_smul, map_smul, Algebra.smul_mul_assoc,
          hx])
        (fun i x hx => by
          rw [mul_assoc, hgen i (x * b), hx, ← mul_assoc, ← hgen i x])
        a
    map_zero' := ev.map_zero
    map_add' := ev.map_add
    commutes' := fun r => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, Algebra.algebraMap_eq_smul_one, hev1] }

/-- `pbwLift L f hf` extends `f` along `pbwEmbed L`. -/
theorem pbwLift_pbwEmbed (L : FreeLieStruct R d) {A : Type v} [Ring A] [Algebra R A]
    (f : (Fin d → R) →ₗ[R] A)
    (hf : ∀ u v : Fin d → R, f (lieBracketVec L u v) = f u * f v - f v * f u)
    (u : Fin d → R) :
    pbwLift L f hf (pbwEmbed L u) = f u := by
  have hu : u = ∑ i : Fin d, u i • (fun j => if j = i then (1 : R) else 0) := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single k fun i hi => by simp only [Ne.symm hi, ↓reduceIte, mul_zero]]
    simp only [↓reduceIte, mul_one]
  conv_rhs => rw [hu]
  rw [map_sum, pbwEmbed_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul]
  change u i • pbwLinearLift L _ (pbwMonomialElem L (pbwSingleMon i)) = _
  rw [pbwLinearLift_monomialElem]
  exact congrArg (u i • ·) (mul_one _)

/-- Universal property of `PBWEnvAlg L` (`∃!`, over every commutative ring `R`). -/
theorem pbwEnvAlg_universal (L : FreeLieStruct R d) {A : Type v} [Ring A] [Algebra R A]
    (f : (Fin d → R) →ₗ[R] A)
    (hf : ∀ u v : Fin d → R, f (lieBracketVec L u v) = f u * f v - f v * f u) :
    ∃! F : PBWEnvAlg L →ₐ[R] A, ∀ u : Fin d → R, F (pbwEmbed L u) = f u := by
  refine ⟨pbwLift L f hf, pbwLift_pbwEmbed L f hf, fun F hF => ?_⟩
  ext a
  exact pbwEnvAlg_ind_gen L (fun x => F x = pbwLift L f hf x)
    (F.map_zero.trans (pbwLift L f hf).map_zero.symm)
    (F.map_one.trans (pbwLift L f hf).map_one.symm)
    (fun x y hx hy => (F.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans
      ((pbwLift L f hf).map_add x y).symm))
    (fun r x hx => (F.toLinearMap.map_smul r x).trans ((congrArg (r • ·) hx).trans
      ((pbwLift L f hf).toLinearMap.map_smul r x).symm))
    (fun i x hx => (F.map_mul (pbwGen L i) x).trans
      ((congrArg₂ (· * ·) ((hF _).trans (pbwLift_pbwEmbed L f hf _).symm) hx).trans
        ((pbwLift L f hf).map_mul (pbwGen L i) x).symm)) a

end UniversalProperty

/-! ### 2. Bridge to Mathlib's `UniversalEnvelopingAlgebra` -/

section UniversalEnvelopingBridge

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L] {d : ℕ}

section BridgeIso

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Computable `R`-algebra isomorphism between Mathlib's `UniversalEnvelopingAlgebra R L` and
`PBWEnvAlg (FreeLieStruct.ofLinearEquiv e)` for any finite-rank free `R`-Lie algebra
`e : L ≃ₗ[R] (Fin d → R)`. -/
def universalEnvelopingEquivPBW (e : L ≃ₗ[R] (Fin d → R)) :
    UniversalEnvelopingAlgebra R L ≃ₐ[R] PBWEnvAlg (FreeLieStruct.ofLinearEquiv e) :=
  let L' := FreeLieStruct.ofLinearEquiv e
  let fLie : L →ₗ⁅R⁆ PBWEnvAlg L' :=
    { (pbwEmbed L').comp e.toLinearMap with
      map_lie' := fun {x y} => by
        change pbwEmbed L' (e ⁅x, y⁆) = pbwEmbed L' (e x) * pbwEmbed L' (e y) -
          pbwEmbed L' (e y) * pbwEmbed L' (e x)
        rw [← lieBracketVec_ofLinearEquiv e x y, pbwEmbed_lieBracketVec] }
  let fwd : UniversalEnvelopingAlgebra R L →ₐ[R] PBWEnvAlg L' :=
    UniversalEnvelopingAlgebra.lift R fLie
  let gLin : (Fin d → R) →ₗ[R] UniversalEnvelopingAlgebra R L :=
    (UniversalEnvelopingAlgebra.ι R).toLinearMap.comp e.symm.toLinearMap
  let hg : ∀ u v : Fin d → R, gLin (lieBracketVec L' u v) = gLin u * gLin v - gLin v * gLin u :=
    fun u v => by
      have hbr : lieBracketVec L' u v = e ⁅e.symm u, e.symm v⁆ := by
        simpa using lieBracketVec_ofLinearEquiv e (e.symm u) (e.symm v)
      change UniversalEnvelopingAlgebra.ι R (e.symm (lieBracketVec L' u v)) =
        UniversalEnvelopingAlgebra.ι R (e.symm u) * UniversalEnvelopingAlgebra.ι R (e.symm v) -
          UniversalEnvelopingAlgebra.ι R (e.symm v) * UniversalEnvelopingAlgebra.ι R (e.symm u)
      rw [hbr, LinearEquiv.symm_apply_apply]
      exact (UniversalEnvelopingAlgebra.ι R).map_lie (e.symm u) (e.symm v)
  let inv : PBWEnvAlg L' →ₐ[R] UniversalEnvelopingAlgebra R L := pbwLift L' gLin hg
  AlgEquiv.ofAlgHom fwd inv
    (by
      obtain ⟨F, _, huniq⟩ := pbwEnvAlg_universal L' (pbwEmbed L') (pbwEmbed_lieBracketVec L')
      have h1 : fwd.comp inv = F := huniq (fwd.comp inv) fun u => by
        change fwd (inv (pbwEmbed L' u)) = pbwEmbed L' u
        rw [pbwLift_pbwEmbed]
        change UniversalEnvelopingAlgebra.lift R fLie (UniversalEnvelopingAlgebra.ι R (e.symm u)) =
          pbwEmbed L' u
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]
        change pbwEmbed L' (e (e.symm u)) = pbwEmbed L' u
        rw [LinearEquiv.apply_symm_apply]
      have h2 : AlgHom.id R (PBWEnvAlg L') = F := huniq (AlgHom.id R (PBWEnvAlg L')) fun _ => rfl
      exact h1.trans h2.symm)
    (by
      apply UniversalEnvelopingAlgebra.hom_ext
      ext x
      change inv (fwd (UniversalEnvelopingAlgebra.ι R x)) = UniversalEnvelopingAlgebra.ι R x
      change inv (UniversalEnvelopingAlgebra.lift R fLie (UniversalEnvelopingAlgebra.ι R x)) =
        UniversalEnvelopingAlgebra.ι R x
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      change pbwLift L' gLin hg (pbwEmbed L' (e x)) = UniversalEnvelopingAlgebra.ι R x
      rw [pbwLift_pbwEmbed]
      change UniversalEnvelopingAlgebra.ι R (e.symm (e x)) = UniversalEnvelopingAlgebra.ι R x
      rw [LinearEquiv.symm_apply_apply])

/-- `universalEnvelopingEquivPBW e` intertwines `UniversalEnvelopingAlgebra.ι R` with `pbwEmbed`. -/
theorem universalEnvelopingEquivPBW_ι (e : L ≃ₗ[R] (Fin d → R)) (x : L) :
    universalEnvelopingEquivPBW e (UniversalEnvelopingAlgebra.ι R x) =
      pbwEmbed (FreeLieStruct.ofLinearEquiv e) (e x) :=
  UniversalEnvelopingAlgebra.lift_ι_apply R _ x

/-- The inverse of `universalEnvelopingEquivPBW e` intertwines `pbwEmbed` with
`UniversalEnvelopingAlgebra.ι R`. -/
theorem universalEnvelopingEquivPBW_symm_pbwEmbed (e : L ≃ₗ[R] (Fin d → R)) (u : Fin d → R) :
    (universalEnvelopingEquivPBW e).symm (pbwEmbed (FreeLieStruct.ofLinearEquiv e) u) =
      UniversalEnvelopingAlgebra.ι R (e.symm u) := by
  apply (universalEnvelopingEquivPBW e).injective
  rw [AlgEquiv.apply_symm_apply, universalEnvelopingEquivPBW_ι, LinearEquiv.apply_symm_apply]

end BridgeIso

/-- Ordered PBW monomial `ι(b_{i_1}) ⋯ ι(b_{i_m})` in Mathlib's `UniversalEnvelopingAlgebra R L`
associated to `e : L ≃ₗ[R] (Fin d → R)`. -/
@[expose] def universalEnvelopingPBWMonomial (e : L ≃ₗ[R] (Fin d → R)) (w : PBWMonomial d) :
    UniversalEnvelopingAlgebra R L :=
  (w.val.map fun i =>
    UniversalEnvelopingAlgebra.ι R (e.symm (fun j => if j = i then 1 else 0))).prod

/-- `universalEnvelopingEquivPBW e` sends `universalEnvelopingPBWMonomial e w` to
`pbwMonomialElem (FreeLieStruct.ofLinearEquiv e) w`. -/
@[simp] theorem universalEnvelopingEquivPBW_pbwMonomial (e : L ≃ₗ[R] (Fin d → R))
    (w : PBWMonomial d) :
    universalEnvelopingEquivPBW e (universalEnvelopingPBWMonomial e w) =
      pbwMonomialElem (FreeLieStruct.ofLinearEquiv e) w := by
  rw [universalEnvelopingPBWMonomial, map_list_prod, List.map_map, pbwMonomialElem_eq_list_prod]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, universalEnvelopingEquivPBW_ι, LinearEquiv.apply_symm_apply]
  rfl

/-- **PBW Injectivity on Mathlib's `UniversalEnvelopingAlgebra`:** for any finite-rank free
`R`-Lie algebra `e : L ≃ₗ[R] (Fin d → R)` over any commutative ring `R`, the canonical map
`UniversalEnvelopingAlgebra.ι R` is injective. -/
theorem universalEnvelopingAlgebra_ι_injective (e : L ≃ₗ[R] (Fin d → R)) :
    Function.Injective (UniversalEnvelopingAlgebra.ι R (L := L)) := fun _ _ hxy => by
  have h := congrArg (universalEnvelopingEquivPBW e) hxy
  rw [universalEnvelopingEquivPBW_ι, universalEnvelopingEquivPBW_ι] at h
  exact e.injective (pbwEmbed_injective (FreeLieStruct.ofLinearEquiv e) h)

/-- **PBW Injectivity on Mathlib's `UniversalEnvelopingAlgebra`** from a finite `Module.Basis`. -/
theorem universalEnvelopingAlgebra_ι_injective_of_basis (B : Module.Basis (Fin d) R L) :
    Function.Injective (UniversalEnvelopingAlgebra.ι R (L := L)) :=
  universalEnvelopingAlgebra_ι_injective B.equivFun

/-- Computable PBW ordered-monomial `R`-module basis of Mathlib's `UniversalEnvelopingAlgebra R L`
for any finite-rank free `R`-Lie algebra `e : L ≃ₗ[R] (Fin d → R)` with `[DecidableEq R]`. -/
def universalEnvelopingPBWBasis [DecidableEq R] (e : L ≃ₗ[R] (Fin d → R)) :
    Module.Basis (PBWMonomial d) R (UniversalEnvelopingAlgebra R L) :=
  pbwBasisOfAlgEquiv (FreeLieStruct.ofLinearEquiv e) (universalEnvelopingEquivPBW e)

/-- The `w`-th basis vector of `universalEnvelopingPBWBasis e` is
`universalEnvelopingPBWMonomial e w`. -/
@[simp] theorem universalEnvelopingPBWBasis_apply [DecidableEq R] (e : L ≃ₗ[R] (Fin d → R))
    (w : PBWMonomial d) :
    universalEnvelopingPBWBasis e w = universalEnvelopingPBWMonomial e w := by
  apply (universalEnvelopingPBWBasis e).repr.injective
  rw [Module.Basis.repr_self]
  ext u
  rw [universalEnvelopingPBWBasis, pbwBasisOfAlgEquiv_repr_apply,
    universalEnvelopingEquivPBW_pbwMonomial, pbwCoeff_pbwMonomialElem, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- Linear independence of the PBW ordered monomials in Mathlib's `UniversalEnvelopingAlgebra R L`
over every commutative ring `R`. -/
theorem universalEnvelopingPBWMonomial_linearIndependent (e : L ≃ₗ[R] (Fin d → R)) :
    LinearIndependent R (universalEnvelopingPBWMonomial e) := by
  classical
  have hfn : (universalEnvelopingPBWBasis e : PBWMonomial d → UniversalEnvelopingAlgebra R L) =
      universalEnvelopingPBWMonomial e :=
    funext (universalEnvelopingPBWBasis_apply e)
  rw [← hfn]
  exact (universalEnvelopingPBWBasis e).linearIndependent

/-- The PBW ordered monomials span Mathlib's `UniversalEnvelopingAlgebra R L` over every
commutative ring `R`. -/
theorem universalEnvelopingPBWMonomial_span_top (e : L ≃ₗ[R] (Fin d → R)) :
    Submodule.span R (Set.range (universalEnvelopingPBWMonomial e)) = ⊤ := by
  classical
  have hfn : (universalEnvelopingPBWBasis e : PBWMonomial d → UniversalEnvelopingAlgebra R L) =
      universalEnvelopingPBWMonomial e :=
    funext (universalEnvelopingPBWBasis_apply e)
  rw [← hfn]
  exact (universalEnvelopingPBWBasis e).span_eq

/-- Existence of a PBW ordered-monomial `Module.Basis` of Mathlib's `UniversalEnvelopingAlgebra R L`
for any finite-rank free `R`-Lie algebra `e : L ≃ₗ[R] (Fin d → R)` over any commutative ring `R`. -/
theorem exists_universalEnvelopingPBWBasis (e : L ≃ₗ[R] (Fin d → R)) :
    ∃ B : Module.Basis (PBWMonomial d) R (UniversalEnvelopingAlgebra R L),
      ∀ w : PBWMonomial d, B w = universalEnvelopingPBWMonomial e w := by
  classical
  exact ⟨universalEnvelopingPBWBasis e, universalEnvelopingPBWBasis_apply e⟩

end UniversalEnvelopingBridge

/-! ### 3. Filtered and graded free isomorphisms and commutator degree drop -/

section Filtration

variable {R : Type u} [CommRing R] {d : ℕ}

/-- Degree-`≤ k` PBW filtration submodule `U_{≤ k}(L) ≤ PBWEnvAlg L`. -/
def pbwFilteredSubmod (L : FreeLieStruct R d) (k : ℕ) : Submodule R (PBWEnvAlg L) where
  carrier := {a : PBWEnvAlg L | ∀ w : PBWMonomial d, k < w.val.length → pbwCoeff L w a = 0}
  zero_mem' w _ := map_zero (pbwCoeff L w)
  add_mem' ha hb w hw := by rw [map_add, ha w hw, hb w hw, add_zero]
  smul_mem' r _ ha w hw := by rw [map_smul, ha w hw, smul_zero]

/-- Membership characterization of the degree-`≤ k` PBW filtration submodule `U_{≤ k}(L)`. -/
@[simp] theorem mem_pbwFilteredSubmod_iff (L : FreeLieStruct R d) (k : ℕ) (a : PBWEnvAlg L) :
    a ∈ pbwFilteredSubmod L k ↔ ∀ w : PBWMonomial d, k < w.val.length → pbwCoeff L w a = 0 :=
  Iff.rfl

private theorem pbwCoeff_sum_monomialLe (L : FreeLieStruct R d) (k : ℕ)
    (g : PBWMonomialLe d k → R) (w : PBWMonomial d) :
    pbwCoeff L w (∑ u : PBWMonomialLe d k, g u • pbwMonomialElem L u.val) =
      if h : w.val.length ≤ k then g ⟨w, h⟩ else 0 := by
  rw [map_sum]
  have hterm (u : PBWMonomialLe d k) :
      pbwCoeff L w (g u • pbwMonomialElem L u.val) = if u.val = w then g u else 0 := by
    rw [map_smul, smul_eq_mul, pbwCoeff_pbwMonomialElem]
    split_ifs <;> simp only [mul_one, mul_zero]
  simp_rw [hterm]
  split_ifs with hw
  · rw [sum_eq_single ⟨w, hw⟩]
    · simp only [↓reduceIte]
    · intro u hu
      dsimp only at hu
      simp only [hu, ↓reduceIte]
  · refine Finset.sum_eq_zero fun u _ => ?_
    have hne : u.val ≠ w := fun h => hw (h ▸ u.property)
    simp only [hne, ↓reduceIte]

/-- Computable `R`-linear isomorphism identifying `pbwFilteredSubmod L k` with
`PBWMonomialLe d k → R`. -/
def pbwFilteredEquiv (L : FreeLieStruct R d) (k : ℕ) :
    pbwFilteredSubmod L k ≃ₗ[R] (PBWMonomialLe d k → R) where
  toFun x w := pbwCoeff L w.val x.val
  map_add' _ _ := funext fun w => map_add (pbwCoeff L w.val) _ _
  map_smul' r _ := funext fun w => map_smul (pbwCoeff L w.val) r _
  invFun g := ⟨∑ u : PBWMonomialLe d k, g u • pbwMonomialElem L u.val, fun w hw => by
    rw [pbwCoeff_sum_monomialLe]
    simp only [not_le_of_gt hw, ↓reduceDIte]⟩
  left_inv x := Subtype.ext (pbwEnvAlg_eq_sum_of_degree_le L x.property).symm
  right_inv g := funext fun w => by
    change pbwCoeff L w.val (∑ u : PBWMonomialLe d k, g u • pbwMonomialElem L u.val) = g w
    rw [pbwCoeff_sum_monomialLe]
    simp only [w.property, ↓reduceDIte]
    rfl

/-- Evaluation of `pbwFilteredEquiv L k` extracts PBW coefficients. -/
@[simp] theorem pbwFilteredEquiv_apply (L : FreeLieStruct R d) (k : ℕ)
    (x : pbwFilteredSubmod L k) (w : PBWMonomialLe d k) :
    pbwFilteredEquiv L k x w = pbwCoeff L w.val x.val := by
  rfl

/-- Computable `R`-linear isomorphism identifying the `(r + 1)`-th associated graded piece
`U_{≤ r + 1}(L) / U_{≤ r}(L)` with `PBWMonomialDeg d (r + 1) → R`. -/
def pbwGradedSuccEquiv (L : FreeLieStruct R d) (r : ℕ) :
    (pbwFilteredSubmod L (r + 1) ⧸
      (pbwFilteredSubmod L r).comap (pbwFilteredSubmod L (r + 1)).subtype) ≃ₗ[R]
      (PBWMonomialDeg d (r + 1) → R) :=
  let toLin : pbwFilteredSubmod L (r + 1) →ₗ[R] (PBWMonomialDeg d (r + 1) → R) :=
    { toFun := fun x w => pbwCoeff L w.val x.val
      map_add' := fun _ _ => funext fun w => map_add (pbwCoeff L w.val) _ _
      map_smul' := fun c _ => funext fun w => map_smul (pbwCoeff L w.val) c _ }
  let fwd := Submodule.liftQ
    ((pbwFilteredSubmod L r).comap (pbwFilteredSubmod L (r + 1)).subtype) toLin
    (fun x hx => by
      rw [LinearMap.mem_ker]
      funext w
      exact hx w.val (w.property.symm ▸ Nat.lt_succ_self r))
  { toLinearMap := fwd
    invFun := fun g =>
      Submodule.Quotient.mk ⟨∑ u : PBWMonomialLe d (r + 1),
          (if hu : u.val.val.length = r + 1 then g ⟨u.val, hu⟩ else 0) •
            pbwMonomialElem L u.val,
        fun w hw => by
          rw [pbwCoeff_sum_monomialLe]
          simp only [not_le_of_gt hw, ↓reduceDIte]⟩
    left_inv := fun q => Quotient.inductionOn q fun x => by
      symm
      change Submodule.Quotient.mk x = Submodule.Quotient.mk _
      rw [Submodule.Quotient.eq]
      intro w hw
      change pbwCoeff L w (x.val - _) = 0
      rw [map_sub, pbwCoeff_sum_monomialLe]
      by_cases hw1 : w.val.length ≤ r + 1
      · have hweq : w.val.length = r + 1 := by omega
        simp only [hw1, ↓reduceDIte]
        change pbwCoeff L w x.val -
          (if hu : w.val.length = r + 1 then pbwCoeff L w x.val else 0) = 0
        simp only [hweq, ↓reduceDIte, sub_self]
      · simp only [hw1, ↓reduceDIte, x.property w (lt_of_not_ge hw1), sub_zero]
    right_inv := fun g => funext fun w => by
      change pbwCoeff L w.val (∑ u : PBWMonomialLe d (r + 1), _) = g w
      rw [pbwCoeff_sum_monomialLe]
      have hw1 : w.val.val.length ≤ r + 1 := le_of_eq w.property
      simp only [hw1, ↓reduceDIte]
      change (if hu : w.val.val.length = r + 1 then g ⟨w.val, hu⟩ else 0) = g w
      simp only [w.property, ↓reduceDIte]
      rfl }

/-- Evaluation of `pbwGradedSuccEquiv L k` on a coset extracts homogeneous degree-`(k + 1)`
PBW coefficients. -/
@[simp] theorem pbwGradedSuccEquiv_mk_apply (L : FreeLieStruct R d) (k : ℕ)
    (x : pbwFilteredSubmod L (k + 1)) (w : PBWMonomialDeg d (k + 1)) :
    pbwGradedSuccEquiv L k (Submodule.Quotient.mk x) w = pbwCoeff L w.val x.val := by
  rfl

private theorem pbwFilteredSubmod_mono {L : FreeLieStruct R d} {m n : ℕ} (hmn : m ≤ n) :
    pbwFilteredSubmod L m ≤ pbwFilteredSubmod L n :=
  fun _ hc w hw => hc w (lt_of_le_of_lt hmn hw)

private theorem pbwMonomialElem_mem_pbwFilteredSubmod (L : FreeLieStruct R d) (u : PBWMonomial d) :
    pbwMonomialElem L u ∈ pbwFilteredSubmod L u.val.length := fun w hw => by
  rw [pbwCoeff_pbwMonomialElem]
  have hne : u ≠ w := fun h => lt_irrefl _ (h ▸ hw)
  simp only [hne, ↓reduceIte]

/-- Every standard generator `pbwGen L i` lies in the degree-`≤ 1` PBW filtration piece. -/
theorem pbwGen_mem_pbwFilteredSubmod (L : FreeLieStruct R d) (i : Fin d) :
    pbwGen L i ∈ pbwFilteredSubmod L 1 := by
  rw [pbwGen_eq_monomialElem]
  exact pbwMonomialElem_mem_pbwFilteredSubmod L (pbwSingleMon i)

/-- Filtered multiplication law `U_{≤ p}(L) · U_{≤ q}(L) ⊆ U_{≤ p + q}(L)`. -/
theorem pbwFilteredSubmod_mul_mem {L : FreeLieStruct R d} {p q : ℕ} {a b : PBWEnvAlg L}
    (ha : a ∈ pbwFilteredSubmod L p) (hb : b ∈ pbwFilteredSubmod L q) :
    a * b ∈ pbwFilteredSubmod L (p + q) := by
  have hgen_mul : ∀ (k : ℕ) (x : Fin d) (c : PBWEnvAlg L),
      c ∈ pbwFilteredSubmod L k → pbwGen L x * c ∈ pbwFilteredSubmod L (k + 1) := by
    intro k x c hc
    rw [pbwEnvAlg_eq_sum_of_degree_le L hc, Finset.mul_sum]
    refine Submodule.sum_mem _ fun u _ => ?_
    rw [Algebra.mul_smul_comm]
    refine Submodule.smul_mem _ _ fun z hz => ?_
    by_contra hne
    have hlen := (pbwCoeff_pbwGen_mul_monomialElem_ne_zero L x u.val z hne).left
    have hu := u.property
    omega
  have hlist_mem : ∀ (u : List (Fin d)) (c : PBWEnvAlg L),
      c ∈ pbwFilteredSubmod L q →
        (u.map (pbwGen L)).prod * c ∈ pbwFilteredSubmod L (u.length + q) := by
    intro u
    induction u with
    | nil =>
      intro c hc
      simpa only [List.map_nil, List.prod_nil, one_mul, List.length_nil, zero_add] using hc
    | cons x tl ih =>
      intro c hc
      rw [List.map_cons, List.prod_cons, mul_assoc, List.length_cons, Nat.succ_add]
      exact hgen_mul (tl.length + q) x _ (ih c hc)
  rw [pbwEnvAlg_eq_sum_of_degree_le L ha, Finset.sum_mul]
  exact Submodule.sum_mem _ fun u _ => by
    rw [Algebra.smul_mul_assoc, pbwMonomialElem_eq_list_prod]
    exact Submodule.smul_mem _ _
      (pbwFilteredSubmod_mono (Nat.add_le_add_right u.property q) (hlist_mem u.val.val b hb))

/-- Right Leibniz commutator derivation `[x, y * z] = [x, y] * z + y * [x, z]`. -/
private theorem comm_mul_right {A : Type u} [Ring A] (x y z : A) :
    x * (y * z) - (y * z) * x = (x * y - y * x) * z + y * (x * z - z * x) := by
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

/-- Left Leibniz commutator derivation `[x * y, z] = x * [y, z] + [x, z] * y`. -/
private theorem comm_mul_left {A : Type u} [Ring A] (x y z : A) :
    (x * y) * z - z * (x * y) = x * (y * z - z * y) + (x * z - z * x) * y := by
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

private theorem pbwGen_comm_mem_pbwFilteredSubmod (L : FreeLieStruct R d) (x : Fin d) {q : ℕ}
    {b : PBWEnvAlg L} (hb : b ∈ pbwFilteredSubmod L q) :
    pbwGen L x * b - b * pbwGen L x ∈ pbwFilteredSubmod L q := by
  have hembed_mem (u : Fin d → R) : pbwEmbed L u ∈ pbwFilteredSubmod L 1 := by
    rw [pbwEmbed_apply]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (pbwGen_eq_monomialElem L i ▸ pbwGen_mem_pbwFilteredSubmod L i)
  have hgen_comm_mon (v : PBWMonomial d) :
      pbwGen L x * pbwMonomialElem L v - pbwMonomialElem L v * pbwGen L x ∈
        pbwFilteredSubmod L v.val.length := by
    rcases v with ⟨vl, hvl⟩
    induction vl with
    | nil =>
      have h1 : pbwMonomialElem L ⟨[], hvl⟩ = 1 := pbwMonomialElem_eq_list_prod L ⟨[], hvl⟩
      rw [h1, mul_one, one_mul, sub_self]
      exact Submodule.zero_mem _
    | cons y rest ih =>
      have hrest : rest.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hvl).right
      rw [pbwMonomialElem_cons L y rest hvl, comm_mul_right, List.length_cons,
        Nat.add_comm rest.length 1]
      refine Submodule.add_mem _ ?_
        (pbwFilteredSubmod_mul_mem (pbwGen_mem_pbwFilteredSubmod L y) (ih hrest))
      dsimp only [pbwGen]
      rw [← pbwEmbed_lieBracketVec L]
      exact pbwFilteredSubmod_mul_mem (hembed_mem _)
        (pbwMonomialElem_mem_pbwFilteredSubmod L ⟨rest, hrest⟩)
  rw [pbwEnvAlg_eq_sum_of_degree_le L hb, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun v _ => ?_
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
  exact Submodule.smul_mem _ _ (pbwFilteredSubmod_mono v.property (hgen_comm_mon v.val))

/-- Commutator degree drop `[U_{≤ p}(L), U_{≤ q}(L)] ⊆ U_{≤ p + q - 1}(L)` (commutativity of the
associated graded algebra `gr U(L)`, valid for all `p, q : ℕ` including `p = q = 0`). -/
theorem pbwFilteredSubmod_comm_mem {L : FreeLieStruct R d} {p q : ℕ} {a b : PBWEnvAlg L}
    (ha : a ∈ pbwFilteredSubmod L p) (hb : b ∈ pbwFilteredSubmod L q) :
    a * b - b * a ∈ pbwFilteredSubmod L (p + q - 1) := by
  have hnil_comm (k : ℕ) :
      pbwMonomialElem L ⟨[], List.Pairwise.nil⟩ * b -
        b * pbwMonomialElem L ⟨[], List.Pairwise.nil⟩ ∈ pbwFilteredSubmod L k := by
    have h1 : pbwMonomialElem L ⟨[], List.Pairwise.nil⟩ = 1 :=
      pbwMonomialElem_eq_list_prod L ⟨[], List.Pairwise.nil⟩
    rw [h1, one_mul, mul_one, sub_self]
    exact Submodule.zero_mem _
  -- Induct on the length of a single ordered monomial `ul` against `b ∈ U_{≤ q}(L)`.
  have hmon_comm : ∀ (ul : List (Fin d)) (hul : ul.Pairwise (· ≤ ·)),
      1 ≤ ul.length + q →
        pbwMonomialElem L ⟨ul, hul⟩ * b - b * pbwMonomialElem L ⟨ul, hul⟩ ∈
          pbwFilteredSubmod L (ul.length + q - 1) := by
    intro ul
    induction ul with
    | nil =>
      intro _ _
      exact hnil_comm _
    | cons x rest ih =>
      intro hul _
      have hrest : rest.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hul).right
      have hdeg : (x :: rest).length + q - 1 = rest.length + q := by
        rw [List.length_cons]
        omega
      rw [pbwMonomialElem_cons L x rest hul, comm_mul_left, hdeg]
      have hrest_le : q + (⟨rest, hrest⟩ : PBWMonomial d).val.length ≤ rest.length + q :=
        Nat.add_comm q rest.length ▸ le_rfl
      refine Submodule.add_mem _ ?_ (pbwFilteredSubmod_mono hrest_le
        (pbwFilteredSubmod_mul_mem (pbwGen_comm_mem_pbwFilteredSubmod L x hb)
          (pbwMonomialElem_mem_pbwFilteredSubmod L ⟨rest, hrest⟩)))
      rcases Nat.eq_zero_or_pos (rest.length + q) with hz | hpos
      · have hr0 : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hr0
        have h1 : pbwMonomialElem L ⟨[], hrest⟩ = 1 := pbwMonomialElem_eq_list_prod L ⟨[], hrest⟩
        rw [h1, one_mul, mul_one, sub_self, mul_zero]
        exact Submodule.zero_mem _
      · exact pbwFilteredSubmod_mono (by omega)
          (pbwFilteredSubmod_mul_mem (pbwGen_mem_pbwFilteredSubmod L x) (ih hrest hpos))
  -- Expand `a ∈ U_{≤ p}(L)` into degree-`≤ p` monomials and sum the commutator bounds.
  rw [pbwEnvAlg_eq_sum_of_degree_le L ha, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun u _ => ?_
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
  rcases Nat.eq_zero_or_pos (u.val.val.length + q) with hz | hpos
  · have hu0 : u.val = ⟨[], List.Pairwise.nil⟩ :=
      Subtype.ext (List.eq_nil_of_length_eq_zero (by omega))
    rw [hu0]
    exact Submodule.smul_mem _ _ (hnil_comm _)
  · have hu_le : u.val.val.length + q - 1 ≤ p + q - 1 :=
      Nat.sub_le_sub_right (Nat.add_le_add_right u.property q) 1
    exact Submodule.smul_mem _ _
      (pbwFilteredSubmod_mono hu_le
        (hmon_comm u.val.val u.val.property hpos))

end Filtration

/-! ### 4. Concrete `3`-dimensional Heisenberg and `sl_2(R)` realizations -/

section Examples

variable (R : Type u) [CommRing R]

/-- Computable `3`-dimensional Heisenberg Lie algebra `heis_3(R)` on `e_0 = x, e_1 = y, e_2 = z`
with `[x, y] = z`, `[y, x] = -z`, and `z` central, over any `[CommRing R]`. -/
@[expose] def heisenbergLieStruct : FreeLieStruct R 3 where
  structConst i j k :=
    if i = 0 ∧ j = 1 ∧ k = 2 then 1
    else if i = 1 ∧ j = 0 ∧ k = 2 then -1
    else 0
  alt i k := by fin_cases i <;> fin_cases k <;> simp
  skew i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  jacobi i j k r := by fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases r <;> simp

/-- Structure-constant defining equation for `heisenbergLieStruct R`. -/
@[simp] theorem heisenbergLieStruct_structConst (i j k : Fin 3) :
    (heisenbergLieStruct R).structConst i j k =
      if i = 0 ∧ j = 1 ∧ k = 2 then 1
      else if i = 1 ∧ j = 0 ∧ k = 2 then -1
      else 0 :=
  rfl

/-- Computable `3`-dimensional Chevalley-basis `sl_2(R)` Lie algebra on `e_0 = e, e_1 = h, e_2 = f`
with `[h, e] = 2 e`, `[h, f] = -2 f`, and `[e, f] = h`, over any `[CommRing R]`. -/
@[expose] def sl2LieStruct : FreeLieStruct R 3 where
  structConst i j k :=
    if i = 1 ∧ j = 0 ∧ k = 0 then 2
    else if i = 0 ∧ j = 1 ∧ k = 0 then -2
    else if i = 1 ∧ j = 2 ∧ k = 2 then -2
    else if i = 2 ∧ j = 1 ∧ k = 2 then 2
    else if i = 0 ∧ j = 2 ∧ k = 1 then 1
    else if i = 2 ∧ j = 0 ∧ k = 1 then -1
    else 0
  alt i k := by fin_cases i <;> fin_cases k <;> simp
  skew i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  jacobi i j k r := by fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases r <;> simp

/-- Structure-constant defining equation for `sl2LieStruct R`. -/
@[simp] theorem sl2LieStruct_structConst (i j k : Fin 3) :
    (sl2LieStruct R).structConst i j k =
      if i = 1 ∧ j = 0 ∧ k = 0 then 2
      else if i = 0 ∧ j = 1 ∧ k = 0 then -2
      else if i = 1 ∧ j = 2 ∧ k = 2 then -2
      else if i = 2 ∧ j = 1 ∧ k = 2 then 2
      else if i = 0 ∧ j = 2 ∧ k = 1 then 1
      else if i = 2 ∧ j = 0 ∧ k = 1 then -1
      else 0 :=
  rfl

/-- Integral quadratic Casimir element `C = 2 (e f + f e) + h ^ 2 ∈ U(sl_2(R))` (no `1 / 2`). -/
@[expose] def sl2IntegralCasimir : PBWEnvAlg (sl2LieStruct R) :=
  let e := pbwGen (sl2LieStruct R) 0
  let h := pbwGen (sl2LieStruct R) 1
  let f := pbwGen (sl2LieStruct R) 2
  2 • (e * f + f * e) + h ^ 2

private theorem pbw_central_of_comm_gens {R : Type u} [CommRing R] {d : ℕ}
    (L : FreeLieStruct R d) (c : PBWEnvAlg L) (hc : ∀ i : Fin d, c * pbwGen L i = pbwGen L i * c)
    (a : PBWEnvAlg L) : c * a = a * c :=
  pbwEnvAlg_ind_gen L (fun x => c * x = x * c)
    (by rw [mul_zero, zero_mul]) (by rw [mul_one, one_mul])
    (fun _ _ ha hb => by rw [mul_add, add_mul, ha, hb])
    (fun _ _ ha => by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ha])
    (fun i _ ha => by rw [← mul_assoc, hc i, mul_assoc, ha, mul_assoc]) a

private theorem pbwGen_comm_fin3 {R : Type u} [CommRing R] (L : FreeLieStruct R 3) (i j : Fin 3) :
    pbwGen L i * pbwGen L j - pbwGen L j * pbwGen L i =
      L.structConst i j 0 • pbwGen L 0 + L.structConst i j 1 • pbwGen L 1 +
        L.structConst i j 2 • pbwGen L 2 := by
  rw [pbwGen_comm, Fin.sum_univ_three]

/-- Heisenberg commutation relation `x * y - y * x = z` in `U(heis_3(R))`. -/
theorem heisenberg_pbw_comm :
    pbwGen (heisenbergLieStruct R) 0 * pbwGen (heisenbergLieStruct R) 1 -
      pbwGen (heisenbergLieStruct R) 1 * pbwGen (heisenbergLieStruct R) 0 =
        pbwGen (heisenbergLieStruct R) 2 := by
  rw [pbwGen_comm_fin3]
  simp

/-- Centrality of `z` in `U(heis_3(R))` over every commutative ring `R`. -/
theorem heisenberg_pbw_center (a : PBWEnvAlg (heisenbergLieStruct R)) :
    pbwGen (heisenbergLieStruct R) 2 * a = a * pbwGen (heisenbergLieStruct R) 2 := by
  refine pbw_central_of_comm_gens (heisenbergLieStruct R) (pbwGen (heisenbergLieStruct R) 2)
    (fun i => ?_) a
  fin_cases i
  · apply sub_eq_zero.mp
    rw [pbwGen_comm_fin3]
    simp
  · apply sub_eq_zero.mp
    rw [pbwGen_comm_fin3]
    simp
  · rfl

/-- Chevalley relation `h * e - e * h = 2 • e` in `U(sl_2(R))`. -/
theorem sl2_pbw_he :
    pbwGen (sl2LieStruct R) 1 * pbwGen (sl2LieStruct R) 0 -
      pbwGen (sl2LieStruct R) 0 * pbwGen (sl2LieStruct R) 1 =
        2 • pbwGen (sl2LieStruct R) 0 := by
  rw [pbwGen_comm_fin3]
  simp [two_smul]

/-- Chevalley relation `h * f - f * h = -(2 • f)` in `U(sl_2(R))`. -/
theorem sl2_pbw_hf :
    pbwGen (sl2LieStruct R) 1 * pbwGen (sl2LieStruct R) 2 -
      pbwGen (sl2LieStruct R) 2 * pbwGen (sl2LieStruct R) 1 =
        -(2 • pbwGen (sl2LieStruct R) 2) := by
  rw [pbwGen_comm_fin3]
  simp [two_smul]

/-- Chevalley relation `e * f - f * e = h` in `U(sl_2(R))`. -/
theorem sl2_pbw_ef :
    pbwGen (sl2LieStruct R) 0 * pbwGen (sl2LieStruct R) 2 -
      pbwGen (sl2LieStruct R) 2 * pbwGen (sl2LieStruct R) 0 =
        pbwGen (sl2LieStruct R) 1 := by
  rw [pbwGen_comm_fin3]
  simp

private theorem sl2IntegralCasimir_comm_expand (x : PBWEnvAlg (sl2LieStruct R)) :
    sl2IntegralCasimir R * x - x * sl2IntegralCasimir R =
      2 • (((pbwGen (sl2LieStruct R) 0 * pbwGen (sl2LieStruct R) 2) * x -
          x * (pbwGen (sl2LieStruct R) 0 * pbwGen (sl2LieStruct R) 2)) +
        ((pbwGen (sl2LieStruct R) 2 * pbwGen (sl2LieStruct R) 0) * x -
          x * (pbwGen (sl2LieStruct R) 2 * pbwGen (sl2LieStruct R) 0))) +
        ((pbwGen (sl2LieStruct R) 1 * pbwGen (sl2LieStruct R) 1) * x -
          x * (pbwGen (sl2LieStruct R) 1 * pbwGen (sl2LieStruct R) 1)) := by
  dsimp only [sl2IntegralCasimir]
  rw [sq]
  simp only [two_smul, add_mul, mul_add]
  abel

/-- Universal centrality of the integral Casimir `2 • (e * f + f * e) + h ^ 2` in `U(sl_2(R))`
over every commutative ring `R` (including `char 2` and `ZMod 4`). -/
theorem sl2IntegralCasimir_comm (b : PBWEnvAlg (sl2LieStruct R)) :
    sl2IntegralCasimir R * b = b * sl2IntegralCasimir R := by
  refine pbw_central_of_comm_gens (sl2LieStruct R) (sl2IntegralCasimir R) (fun i => ?_) b
  -- Verify centrality against each Chevalley generator `e = 0`, `h = 1`, `f = 2`.
  refine sub_eq_zero.mp ?_
  fin_cases i
  · change sl2IntegralCasimir R * pbwGen (sl2LieStruct R) 0 -
      pbwGen (sl2LieStruct R) 0 * sl2IntegralCasimir R = 0
    rw [sl2IntegralCasimir_comm_expand, comm_mul_left, comm_mul_left, comm_mul_left,
      sub_self, mul_zero, zero_mul, add_zero, zero_add,
      ← neg_sub (pbwGen (sl2LieStruct R) 0 * pbwGen (sl2LieStruct R) 2), sl2_pbw_ef, sl2_pbw_he]
    simp only [two_smul, mul_neg, neg_mul, mul_add, add_mul]
    abel
  · change sl2IntegralCasimir R * pbwGen (sl2LieStruct R) 1 -
      pbwGen (sl2LieStruct R) 1 * sl2IntegralCasimir R = 0
    rw [sl2IntegralCasimir_comm_expand, comm_mul_left, comm_mul_left, comm_mul_left,
      sub_self, mul_zero, zero_mul, add_zero, add_zero,
      ← neg_sub (pbwGen (sl2LieStruct R) 1 * pbwGen (sl2LieStruct R) 2),
      ← neg_sub (pbwGen (sl2LieStruct R) 1 * pbwGen (sl2LieStruct R) 0),
      sl2_pbw_hf, sl2_pbw_he, neg_neg]
    simp only [two_smul, mul_neg, neg_mul, mul_add, add_mul]
    abel
  · change sl2IntegralCasimir R * pbwGen (sl2LieStruct R) 2 -
      pbwGen (sl2LieStruct R) 2 * sl2IntegralCasimir R = 0
    rw [sl2IntegralCasimir_comm_expand, comm_mul_left, comm_mul_left, comm_mul_left,
      sub_self, mul_zero, zero_mul, add_zero, zero_add, sl2_pbw_ef, sl2_pbw_hf]
    simp only [two_smul, mul_neg, neg_mul, mul_add, add_mul]
    abel

end Examples

end Cslib.Algebra.PBWAndGrassmannPlucker
