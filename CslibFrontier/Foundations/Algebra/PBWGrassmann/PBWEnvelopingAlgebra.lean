/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.PBWGrassmann.FreeLieMonomials
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Computable Poincaré–Birkhoff–Witt Enveloping Algebra and Ordered-Monomial Basis

Constructs the strictly computable universal enveloping `R`-algebra `PBWEnvAlg L` of a finite-rank
free Lie algebra `L : FreeLieStruct R d` over an arbitrary commutative ring `R` (including
characteristic `2` and torsion rings such as `ZMod 4`) directly on bounded-degree `R`-linear
combinations of ordered monomials `PBWMonomial d`, following Humphreys's generator-action method
(Humphreys, *Introduction to Lie Algebras and Representation Theory*, §17.3).

## Main results

* `Cslib.Algebra.PBWAndGrassmannPlucker.PBWEnvAlg`: computable carrier with associative unital
  `Ring` (`instRingPBWEnvAlg`) and `Algebra R` (`instAlgebraPBWEnvAlg`) instances.
* `Cslib.Algebra.PBWAndGrassmannPlucker.pbwLinearLift`: computable free-module `R`-linear
  extension of any `PBWMonomial d → M` requiring no `[DecidableEq R]`.
* `Cslib.Algebra.PBWAndGrassmannPlucker.pbwEmbed`, `pbwEmbed_lieBracketVec`, and
  `pbwEmbed_injective`: Lie-bracket-preserving `R`-linear embedding and unconditional all-`CommRing`
  PBW injectivity.
* `Cslib.Algebra.PBWAndGrassmannPlucker.pbwBasis`, `pbwMonomialElem_linearIndependent`,
  `pbwMonomialElem_span_top`, and `exists_pbwBasis`: computable PBW ordered-monomial `Module.Basis`
  under `[DecidableEq R]` and linear independence, spanning, and basis existence over every
  `[CommRing R]`.
* `Cslib.Algebra.PBWAndGrassmannPlucker.pbwCoeff_pbwGen_mul_monomialElem_ne_zero`: degree bound
  and leading-term support of multiplying a PBW monomial on the left by a standard generator.

## Implementation notes

* All definitions are strictly computable (`0 noncomputable`) and avoid `Real` and `Complex`.
* `instAlgebraPBWEnvAlg` is constructed via `Algebra.ofModule` without exporting a separate public
  `Module R (PBWEnvAlg L)` instance, preventing `SMul` diamonds.
* `pbwLinearLift` captures the universal bounded-degree linear extension once so `leftMul` here and
  `pbwLift` in downstream modules avoid duplicating quotient well-definedness boilerplate.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.PBWAndGrassmannPlucker

open scoped BigOperators
open PBWAction

universe u v

/-! ### 1. Bounded-degree carrier `PBWEnvAlg L` and internal `R`-module operations -/

section Carrier

variable {R : Type u} [CommRing R] {d : ℕ}

private abbrev RawPBW (R : Type u) (d : ℕ) : Type u :=
  Σ N : ℕ, (PBWMonomialLe d N → R)

private def rawCoeff (x : RawPBW R d) (w : PBWMonomial d) : R :=
  coeffOfLe x.snd w

private def pbwSetoid (R : Type u) [CommRing R] (d : ℕ) : Setoid (RawPBW R d) :=
  Setoid.ker (rawCoeff (R := R) (d := d))

/-- Computable universal enveloping `R`-algebra `U(L)` of `L : FreeLieStruct R d` over an arbitrary
`[CommRing R]` (`0` `[DecidableEq R]`, `0` `noncomputable`), carried by bounded-degree `R`-linear
combinations of `PBWMonomial d` under Humphreys's ordered-monomial multiplication. -/
def PBWEnvAlg (_L : FreeLieStruct R d) : Type u :=
  Quotient (pbwSetoid R d)

private def pbwNilMon (d : ℕ) : PBWMonomial d :=
  ⟨[], List.Pairwise.nil⟩

private def pbwMk (L : FreeLieStruct R d) (N : ℕ) (f : PBWMonomialLe d N → R) : PBWEnvAlg L :=
  Quotient.mk (pbwSetoid R d) ⟨N, f⟩

private def pbwCoeffFun (L : FreeLieStruct R d) (w : PBWMonomial d) (a : PBWEnvAlg L) : R :=
  Quotient.liftOn a (fun x => rawCoeff x w) (fun _ _ h => congrFun h w)

private theorem pbwCoeffFun_mk (L : FreeLieStruct R d) (N : ℕ) (f : PBWMonomialLe d N → R)
    (w : PBWMonomial d) :
    pbwCoeffFun L w (pbwMk L N f) = if h : w.val.length ≤ N then f ⟨w, h⟩ else 0 :=
  rfl

@[elab_as_elim]
private theorem pbwEnvAlg_ind {L : FreeLieStruct R d} {P : PBWEnvAlg L → Prop}
    (h : ∀ r : RawPBW R d, P (pbwMk L r.fst r.snd)) (a : PBWEnvAlg L) : P a :=
  Quotient.inductionOn a h

private theorem pbwEnvAlg_ext {L : FreeLieStruct R d} {a b : PBWEnvAlg L}
    (h : ∀ w : PBWMonomial d, pbwCoeffFun L w a = pbwCoeffFun L w b) :
    a = b :=
  Quotient.inductionOn₂ a b (fun _ _ h => Quotient.sound (funext h)) h

private theorem rawCoeff_eq_zero_of_lt (x : RawPBW R d) {w : PBWMonomial d}
    (h : ¬ w.val.length ≤ x.fst) : rawCoeff x w = 0 :=
  dite_eq_right_iff.mpr fun h' => absurd h' h

private def pbwZero (L : FreeLieStruct R d) : PBWEnvAlg L :=
  pbwMk L 0 (fun _ => 0)

private theorem pbwCoeffFun_mk_add (L : FreeLieStruct R d) (x y : RawPBW R d) (w : PBWMonomial d) :
    pbwCoeffFun L w (pbwMk L (max x.fst y.fst) fun u => rawCoeff x u.val + rawCoeff y u.val) =
      rawCoeff x w + rawCoeff y w := by
  rw [pbwCoeffFun_mk]
  split_ifs with h
  · rfl
  · rw [rawCoeff_eq_zero_of_lt x (by omega), rawCoeff_eq_zero_of_lt y (by omega), add_zero]

private def pbwAdd (L : FreeLieStruct R d) : PBWEnvAlg L → PBWEnvAlg L → PBWEnvAlg L :=
  Quotient.lift₂
    (fun x y => pbwMk L (max x.fst y.fst) fun w => rawCoeff x w.val + rawCoeff y w.val)
    fun x₁ y₁ x₂ y₂ hx hy => pbwEnvAlg_ext fun w => by
      rw [pbwCoeffFun_mk_add, pbwCoeffFun_mk_add, congrFun hx w, congrFun hy w]

private theorem pbwAdd_mk (L : FreeLieStruct R d) (x y : RawPBW R d) :
    pbwAdd L (pbwMk L x.fst x.snd) (pbwMk L y.fst y.snd) =
      pbwMk L (max x.fst y.fst) (fun w => rawCoeff x w.val + rawCoeff y w.val) :=
  rfl

private theorem pbwCoeffFun_add (L : FreeLieStruct R d) (a b : PBWEnvAlg L) (w : PBWMonomial d) :
    pbwCoeffFun L w (pbwAdd L a b) = pbwCoeffFun L w a + pbwCoeffFun L w b :=
  Quotient.inductionOn₂ a b fun x y => pbwCoeffFun_mk_add L x y w

private theorem pbwCoeffFun_mk_smul (L : FreeLieStruct R d) (r : R) (x : RawPBW R d)
    (w : PBWMonomial d) :
    pbwCoeffFun L w (pbwMk L x.fst fun u => r * x.snd u) = r * rawCoeff x w := by
  rw [pbwCoeffFun_mk]
  dsimp only [rawCoeff, coeffOfLe]
  split_ifs
  · rfl
  · exact (mul_zero r).symm

private def pbwSMul (L : FreeLieStruct R d) (r : R) : PBWEnvAlg L → PBWEnvAlg L :=
  Quotient.lift (fun x => pbwMk L x.fst fun w => r * x.snd w)
    fun x₁ x₂ h => pbwEnvAlg_ext fun w => by
      rw [pbwCoeffFun_mk_smul, pbwCoeffFun_mk_smul, congrFun h w]

private theorem pbwSMul_mk (L : FreeLieStruct R d) (r : R) (x : RawPBW R d) :
    pbwSMul L r (pbwMk L x.fst x.snd) = pbwMk L x.fst (fun w => r * x.snd w) :=
  rfl

private theorem pbwCoeffFun_smul (L : FreeLieStruct R d) (r : R) (a : PBWEnvAlg L)
    (w : PBWMonomial d) :
    pbwCoeffFun L w (pbwSMul L r a) = r * pbwCoeffFun L w a :=
  Quotient.inductionOn a fun x => pbwCoeffFun_mk_smul L r x w

private def pbwNeg (L : FreeLieStruct R d) (a : PBWEnvAlg L) : PBWEnvAlg L :=
  pbwSMul L (-1) a

private theorem pbwCoeffFun_neg (L : FreeLieStruct R d) (a : PBWEnvAlg L) (w : PBWMonomial d) :
    pbwCoeffFun L w (pbwNeg L a) = -pbwCoeffFun L w a := by
  rw [pbwNeg, pbwCoeffFun_smul, neg_one_mul]

private theorem pbwCoeffFun_zero (L : FreeLieStruct R d) (w : PBWMonomial d) :
    pbwCoeffFun L w (pbwZero L) = 0 := by
  rw [pbwZero, pbwCoeffFun_mk]
  split_ifs <;> rfl

@[implicit_reducible]
private def pbwAddCommGroup (L : FreeLieStruct R d) : AddCommGroup (PBWEnvAlg L) :=
  letI : Zero (PBWEnvAlg L) := ⟨pbwZero L⟩
  letI : Add (PBWEnvAlg L) := ⟨pbwAdd L⟩
  letI : Neg (PBWEnvAlg L) := ⟨pbwNeg L⟩
  letI : Sub (PBWEnvAlg L) := ⟨fun a b => pbwAdd L a (pbwNeg L b)⟩
  letI : SMul ℕ (PBWEnvAlg L) := ⟨fun n a => pbwSMul L (n : R) a⟩
  letI : SMul ℤ (PBWEnvAlg L) := ⟨fun n a => pbwSMul L (n : R) a⟩
  Function.Injective.addCommGroup (fun a w => pbwCoeffFun L w a)
    (fun _ _ h => pbwEnvAlg_ext (congrFun h))
    (funext (pbwCoeffFun_zero L))
    (fun a b => funext (pbwCoeffFun_add L a b))
    (fun a => funext (pbwCoeffFun_neg L a))
    (fun a b => funext fun w =>
      (pbwCoeffFun_add L a (pbwNeg L b) w).trans
        ((congrArg (_ + ·) (pbwCoeffFun_neg L b w)).trans (sub_eq_add_neg _ _).symm))
    (fun a n => funext fun w => (pbwCoeffFun_smul L (n : R) a w).trans (nsmul_eq_mul n _).symm)
    (fun a n => funext fun w => (pbwCoeffFun_smul L (n : R) a w).trans (zsmul_eq_mul _ n).symm)

@[implicit_reducible]
private def pbwModule (L : FreeLieStruct R d) :
    @Module R (PBWEnvAlg L) _ (pbwAddCommGroup L).toAddCommMonoid :=
  letI : AddCommGroup (PBWEnvAlg L) := pbwAddCommGroup L
  letI : SMul R (PBWEnvAlg L) := ⟨pbwSMul L⟩
  Function.Injective.module R
    { toFun := fun a w => pbwCoeffFun L w a
      map_zero' := funext (pbwCoeffFun_zero L)
      map_add' := fun a b => funext (pbwCoeffFun_add L a b) }
    (fun _ _ h => pbwEnvAlg_ext (congrFun h))
    (fun r a => funext (pbwCoeffFun_smul L r a))

private def pbwOne (L : FreeLieStruct R d) : PBWEnvAlg L :=
  pbwMk L 0 (fun _ => 1)

/-- Canonical ordered-monomial basis vector `e_{i₁} ⋯ e_{i_k} ∈ PBWEnvAlg L` for
`w : PBWMonomial d`. -/
def pbwMonomialElem (L : FreeLieStruct R d) (w : PBWMonomial d) : PBWEnvAlg L :=
  pbwMk L w.val.length (fun u => if u.val = w then 1 else 0)

private theorem pbwCoeffFun_monomialElem (L : FreeLieStruct R d) (w w' : PBWMonomial d) :
    pbwCoeffFun L w' (pbwMonomialElem L w) = if w = w' then 1 else 0 := by
  rw [pbwMonomialElem, pbwCoeffFun_mk]
  by_cases heq : w = w'
  · subst heq
    simp only [le_rfl, ↓reduceDIte, ↓reduceIte]
  · simp only [heq, Ne.symm heq, ↓reduceIte, dite_eq_ite, ite_self]

end Carrier

/-! ### 2. Generator action `rhoGen` and Lie commutator relation on `PBWEnvAlg L` -/

section GeneratorAction

variable {R : Type u} [CommRing R] {d : ℕ}

section PBWInternal

private local instance instPBWAddCommGroupInternal (L : FreeLieStruct R d) :
    AddCommGroup (PBWEnvAlg L) :=
  pbwAddCommGroup L

private local instance instPBWModuleInternal (L : FreeLieStruct R d) :
    Module R (PBWEnvAlg L) :=
  pbwModule L

private def pbwCoeffHom (L : FreeLieStruct R d) (w : PBWMonomial d) : PBWEnvAlg L →ₗ[R] R where
  toFun := pbwCoeffFun L w
  map_add' a b := pbwCoeffFun_add L a b w
  map_smul' r a := pbwCoeffFun_smul L r a w

private theorem pbwCoeffHom_apply (L : FreeLieStruct R d) (w : PBWMonomial d) (a : PBWEnvAlg L) :
    pbwCoeffHom L w a = pbwCoeffFun L w a :=
  rfl

private theorem pbwEnvAlg_eq_sum_monomial (L : FreeLieStruct R d) (N : ℕ)
    (f : PBWMonomialLe d N → R) :
    pbwMk L N f = ∑ w : PBWMonomialLe d N, f w • pbwMonomialElem L w.val := by
  refine pbwEnvAlg_ext fun z => ?_
  rw [pbwCoeffFun_mk, ← pbwCoeffHom_apply, map_sum]
  have hterm (w : PBWMonomialLe d N) :
      pbwCoeffHom L z (f w • pbwMonomialElem L w.val) = if w.val = z then f w else 0 := by
    rw [map_smul, smul_eq_mul, pbwCoeffHom_apply, pbwCoeffFun_monomialElem]
    split_ifs <;> simp only [mul_one, mul_zero]
  simp_rw [hterm]
  split_ifs with hz
  · rw [sum_eq_single ⟨z, hz⟩]
    · simp only [↓reduceIte]
    · intro w hw
      simp only [hw, ↓reduceIte]
  · exact (Finset.sum_eq_zero fun w _ => by
      have hne : w.val ≠ z := fun h => hz (h ▸ w.property)
      simp only [hne, ↓reduceIte]).symm

private theorem pbwMk_basisVec (L : FreeLieStruct R d) {N : ℕ} (w : PBWMonomial d)
    (hw : w.val.length ≤ N) :
    pbwMk L N (basisVec N w) = pbwMonomialElem L w :=
  pbwEnvAlg_ext fun z => by
    rw [pbwCoeffFun_monomialElem]
    exact (coeffOfLe_basisVec N w hw z).trans (if_congr eq_comm rfl rfl)

/-- Shared bounded-degree `R`-linear lift out of `PBWEnvAlg L` (internal module instance). -/
private theorem pbwLiftRaw_sum {M : Type v} [AddCommMonoid M] [Module R M]
    (g : PBWMonomial d → M) (r : RawPBW R d) {N : ℕ} (hrN : r.fst ≤ N) :
    (∑ w : PBWMonomialLe d r.fst, r.snd w • g w.val) =
      ∑ w : PBWMonomialLe d N, rawCoeff r w.val • g w.val :=
  sum_le_congr hrN _ _
    (fun w => by
      simp only [rawCoeff, coeffOfLe, w.property, ↓reduceDIte]
      rfl)
    (fun _ hw => by simp only [rawCoeff, coeffOfLe, hw, ↓reduceDIte, zero_smul])

private def pbwLiftRaw (L : FreeLieStruct R d) {M : Type v} [AddCommMonoid M] [Module R M]
    (g : PBWMonomial d → M) (a : PBWEnvAlg L) : M :=
  Quotient.liftOn a
    (fun r => ∑ w : PBWMonomialLe d r.fst, r.snd w • g w.val)
    fun r₁ r₂ hr => by
      rw [pbwLiftRaw_sum g r₁ (le_max_left r₁.fst r₂.fst),
        pbwLiftRaw_sum g r₂ (le_max_right r₁.fst r₂.fst)]
      exact Finset.sum_congr rfl fun w _ => by rw [congrFun hr w.val]

private theorem pbwLiftRaw_mk (L : FreeLieStruct R d) {M : Type v} [AddCommMonoid M] [Module R M]
    (g : PBWMonomial d → M) (N : ℕ) (f : PBWMonomialLe d N → R) :
    pbwLiftRaw L g (pbwMk L N f) = ∑ w : PBWMonomialLe d N, f w • g w.val :=
  rfl

private theorem pbwLiftRaw_add (L : FreeLieStruct R d) {M : Type v} [AddCommMonoid M] [Module R M]
    (g : PBWMonomial d → M) (a b : PBWEnvAlg L) :
    pbwLiftRaw L g (pbwAdd L a b) = pbwLiftRaw L g a + pbwLiftRaw L g b := by
  induction a using pbwEnvAlg_ind with
  | h r₁ =>
    induction b using pbwEnvAlg_ind with
    | h r₂ =>
      rw [pbwAdd_mk, pbwLiftRaw_mk, pbwLiftRaw_mk, pbwLiftRaw_mk,
        pbwLiftRaw_sum g r₁ (le_max_left r₁.fst r₂.fst),
        pbwLiftRaw_sum g r₂ (le_max_right r₁.fst r₂.fst)]
      simp only [add_smul, Finset.sum_add_distrib]

private theorem pbwLiftRaw_smul (L : FreeLieStruct R d) {M : Type v} [AddCommMonoid M]
    [Module R M] (g : PBWMonomial d → M) (c : R) (a : PBWEnvAlg L) :
    pbwLiftRaw L g (pbwSMul L c a) = c • pbwLiftRaw L g a := by
  induction a using pbwEnvAlg_ind with
  | h r =>
    rw [pbwSMul_mk, pbwLiftRaw_mk, pbwLiftRaw_mk, Finset.smul_sum]
    exact Finset.sum_congr rfl fun w _ => mul_smul c (r.snd w) _

private theorem pbwLiftRaw_monomialElem (L : FreeLieStruct R d) {M : Type v} [AddCommMonoid M]
    [Module R M] (g : PBWMonomial d → M) (w : PBWMonomial d) :
    pbwLiftRaw L g (pbwMonomialElem L w) = g w := by
  rw [pbwMonomialElem, pbwLiftRaw_mk, sum_eq_single ⟨w, le_rfl⟩]
  · simp only [↓reduceIte, one_smul]
  · intro u hu
    simp only [hu, ↓reduceIte, zero_smul]

private def pbwLiftRawLin (L : FreeLieStruct R d) {M : Type v} [AddCommMonoid M] [Module R M]
    (g : PBWMonomial d → M) : PBWEnvAlg L →ₗ[R] M where
  toFun := pbwLiftRaw L g
  map_add' := pbwLiftRaw_add L g
  map_smul' := pbwLiftRaw_smul L g

private theorem pbwLinearMap_ext {L : FreeLieStruct R d} {M : Type v} [AddCommMonoid M]
    [Module R M] {f g : PBWEnvAlg L →ₗ[R] M}
    (h : ∀ w : PBWMonomial d, f (pbwMonomialElem L w) = g (pbwMonomialElem L w))
    (a : PBWEnvAlg L) : f a = g a := by
  induction a using pbwEnvAlg_ind with
  | h r =>
    rw [pbwEnvAlg_eq_sum_monomial L r.fst r.snd, map_sum, map_sum]
    exact Finset.sum_congr rfl fun w _ => by rw [map_smul, map_smul, h w.val]

private def rhoGenLin (L : FreeLieStruct R d) (x : Fin d) : PBWEnvAlg L →ₗ[R] PBWEnvAlg L :=
  pbwLiftRawLin L fun w => pbwMk L (w.val.length + 1) (rhoMon L w.val.length x ⟨w, le_rfl⟩)

private theorem rhoGen_monomialElem (L : FreeLieStruct R d) (x : Fin d) (w : PBWMonomial d) :
    rhoGenLin L x (pbwMonomialElem L w) =
      pbwMk L (w.val.length + 1) (rhoMon L w.val.length x ⟨w, le_rfl⟩) :=
  pbwLiftRaw_monomialElem L
    (fun u => pbwMk L (u.val.length + 1) (rhoMon L u.val.length x ⟨u, le_rfl⟩)) w

private theorem rhoGen_monomialElem_of_le (L : FreeLieStruct R d) (x : Fin d)
    (w : PBWMonomial d) (hxw : ∀ a ∈ w.val, x ≤ a) :
    rhoGenLin L x (pbwMonomialElem L w) =
      pbwMonomialElem L ⟨x :: w.val, List.pairwise_cons.mpr ⟨hxw, w.property⟩⟩ := by
  rw [rhoGen_monomialElem]
  rcases w with ⟨wl, hwl⟩
  cases wl with
  | nil =>
    exact (congrArg (pbwMk L 1) (rhoMon_zero L x _)).trans
      (pbwMk_basisVec L (pbwSingleMon x) le_rfl)
  | cons y rest =>
    exact (congrArg (pbwMk L (rest.length + 2))
      (rhoMon_succ_le L rest.length x y rest le_rfl (List.pairwise_cons.mpr ⟨hxw, hwl⟩))).trans
      (pbwMk_basisVec L ⟨x :: y :: rest, List.pairwise_cons.mpr ⟨hxw, hwl⟩⟩ le_rfl)

private theorem rhoGen_monomialElem_eq_sum (L : FreeLieStruct R d) (x : Fin d)
    (v : PBWMonomial d) :
    rhoGenLin L x (pbwMonomialElem L v) =
      ∑ u : PBWMonomialLe d (v.val.length + 1),
        rhoMon L v.val.length x ⟨v, le_rfl⟩ u • pbwMonomialElem L u.val := by
  rw [rhoGen_monomialElem]
  exact pbwEnvAlg_eq_sum_monomial L _ _

private theorem rhoGen_cons_gt (L : FreeLieStruct R d) (x y : Fin d) (v : List (Fin d))
    (hxy : y < x) (hyv : (y :: v).Pairwise (· ≤ ·)) :
    rhoGenLin L x (pbwMonomialElem L ⟨y :: v, hyv⟩) =
      rhoGenLin L y (rhoGenLin L x (pbwMonomialElem L ⟨v, (List.pairwise_cons.mp hyv).right⟩)) +
        ∑ m : Fin d, L.structConst x y m •
          rhoGenLin L m (pbwMonomialElem L ⟨v, (List.pairwise_cons.mp hyv).right⟩) := by
  have hv_pair : v.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hyv).right
  have hy_le : ∀ a ∈ v, y ≤ a := (List.pairwise_cons.mp hyv).left
  let wyv : PBWMonomial d := ⟨y :: v, hyv⟩
  let hv : PBWMonomial d := ⟨v, hv_pair⟩
  let t : PBWMonomialLe d (v.length + 1) → R := rhoMon L v.length x ⟨hv, le_rfl⟩
  refine pbwEnvAlg_ext fun z => ?_
  rw [← pbwCoeffHom_apply, ← pbwCoeffHom_apply,
    show pbwMonomialElem L ⟨y :: v, hyv⟩ = pbwMonomialElem L wyv from rfl,
    show pbwMonomialElem L ⟨v, hv_pair⟩ = pbwMonomialElem L hv from rfl,
    rhoGen_monomialElem, map_add, rhoGen_monomialElem_eq_sum L x hv,
    map_sum, map_sum, map_sum, pbwCoeffHom_apply, pbwCoeffFun_mk]
  -- Compare coefficients inside degree `≤ v.length + 2` and above it separately.
  by_cases hz : z.val.length ≤ v.length + 2
  · simp only [wyv, List.length_cons, hz, ↓reduceDIte]
    rw [show rhoMon L (v.length + 1) x ⟨⟨y :: v, hyv⟩, le_rfl⟩ ⟨z, hz⟩ = _ from
      rhoMon_succ_gt L v.length x y v hyv le_rfl (not_le_of_gt hxy) ⟨z, hz⟩]
    dsimp only [straightenStep]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ => ?_)
      (Finset.sum_congr rfl fun m _ => ?_)
    · rw [map_smul, map_smul, smul_eq_mul, pbwCoeffHom_apply]
      by_cases hwk : w.val.val.length ≤ v.length
      · simp only [hwk, ↓reduceDIte]
        refine congrArg (t w * ·) ?_
        rw [rhoGen_monomialElem, castLe_apply_mk]
        exact (rhoMon_cast_le L hwk y ⟨w.val, le_rfl⟩ z).symm
      · simp only [hwk, ↓reduceDIte]
        by_cases htw0 : t w = 0
        · dsimp only [t, hv] at htw0 ⊢
          split_ifs <;> simp only [htw0, zero_mul]
        · have hhead :=
            rhoMon_support_all_le L (le_of_lt hxy) hy_le hv_pair le_rfl w htw0 (by omega)
          rw [dite_eq_left_of_eq_true (eq_true hhead)]
          refine congrArg (t w * ·) ?_
          let wyw : PBWMonomial d :=
            ⟨y :: w.val.val, List.pairwise_cons.mpr ⟨hhead, w.val.property⟩⟩
          rw [rhoGen_monomialElem_of_le L y w.val hhead,
            show pbwMonomialElem L ⟨y :: w.val.val, _⟩ = pbwMonomialElem L wyw from rfl,
            pbwCoeffFun_monomialElem]
          have hif : (if z = wyw then (1 : R) else 0) = if wyw = z then 1 else 0 :=
            if_congr eq_comm rfl rfl
          exact hif
    · rw [map_smul, smul_eq_mul, pbwCoeffHom_apply, rhoGen_monomialElem]
      rfl
  · simp only [wyv, List.length_cons, hz, ↓reduceDIte]
    symm
    have hsum1 :
        (∑ w : PBWMonomialLe d (hv.val.length + 1),
          pbwCoeffHom L z (rhoGenLin L y (t w • pbwMonomialElem L w.val))) = 0 :=
      Finset.sum_eq_zero fun w _ => by
        rw [map_smul, map_smul, smul_eq_mul, pbwCoeffHom_apply, rhoGen_monomialElem,
          pbwCoeffFun_mk]
        have hw_prop := w.property
        have hlen : ¬ z.val.length ≤ w.val.val.length + 1 := by
          dsimp only [hv] at hw_prop
          omega
        simp only [hlen, ↓reduceDIte, mul_zero]
    have hsum2 :
        (∑ m : Fin d,
          pbwCoeffHom L z (L.structConst x y m • rhoGenLin L m (pbwMonomialElem L hv))) = 0 :=
      Finset.sum_eq_zero fun m _ => by
        rw [map_smul, smul_eq_mul, pbwCoeffHom_apply, rhoGen_monomialElem, pbwCoeffFun_mk]
        have hlen : ¬ z.val.length ≤ hv.val.length + 1 := by
          dsimp only [hv]
          omega
        simp only [hlen, ↓reduceDIte, mul_zero]
    exact (congrArg₂ (· + ·) hsum1 hsum2).trans (add_zero 0)

/-- Double-sum cancellation in `PBWEnvAlg L` expressing the Jacobi identity for `(x, y, z)`. -/
private theorem pbw_jacobi_double_sum_eq_zero (L : FreeLieStruct R d) (x y z : Fin d)
    (f : Fin d → PBWEnvAlg L) :
    (∑ m : Fin d, L.structConst x z m • ∑ r : Fin d, L.structConst m y r • f r) +
      (∑ m : Fin d, L.structConst y z m • ∑ r : Fin d, L.structConst x m r • f r) -
      (∑ m : Fin d, L.structConst x y m • ∑ r : Fin d, L.structConst m z r • f r) = 0 := by
  have hdouble (c₁ : Fin d → R) (c₂ : Fin d → Fin d → R) :
      (∑ m : Fin d, c₁ m • ∑ r : Fin d, c₂ m r • f r) =
        ∑ r : Fin d, (∑ m : Fin d, c₁ m * c₂ m r) • f r := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => (Finset.sum_smul ..).symm
  rw [hdouble (L.structConst x z) (fun m r => L.structConst m y r),
    hdouble (L.structConst y z) (L.structConst x),
    hdouble (L.structConst x y) (fun m r => L.structConst m z r),
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [← add_smul, ← sub_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    add_comm (∑ m : Fin d, L.structConst x z m * L.structConst m y r)]
  have h1 : (∑ m : Fin d, L.structConst x z m * L.structConst m y r) =
      ∑ m : Fin d, L.structConst z x m * L.structConst y m r :=
    Finset.sum_congr rfl fun m _ => by
      rw [eq_neg_of_add_eq_zero_left (L.skew x z m),
        eq_neg_of_add_eq_zero_left (L.skew m y r), neg_mul_neg]
  have h2 : (∑ m : Fin d, -(L.structConst x y m * L.structConst m z r)) =
      ∑ m : Fin d, L.structConst x y m * L.structConst z m r :=
    Finset.sum_congr rfl fun m _ => by
      rw [eq_neg_of_add_eq_zero_left (L.skew m z r), mul_neg, neg_neg]
  rw [h1, h2, L.jacobi x y z r, zero_smul]

/-- Commutator `[rhoGenLin a, rhoGenLin z]` on `rhoGenLin b (pbwMonomialElem L hv)` during the
Humphreys degree induction (`z < a`, `z < b`, all letters of `v` are `≥ z`). -/
private theorem rhoGen_comm_on_rhoGen (L : FreeLieStruct R d) {n : ℕ} {z a b : Fin d}
    {v : List (Fin d)} (hv_pair : v.Pairwise (· ≤ ·)) (hz_le : ∀ c ∈ v, z ≤ c)
    (hv_len : v.length ≤ n) (hzb : z < b)
    (ih : ∀ (u : PBWMonomial d), u.val.length ≤ n → ∀ p q : Fin d,
      rhoGenLin L p (rhoGenLin L q (pbwMonomialElem L u)) -
        rhoGenLin L q (rhoGenLin L p (pbwMonomialElem L u)) =
        ∑ m : Fin d, L.structConst p q m • rhoGenLin L m (pbwMonomialElem L u))
    (hgt_le : ∀ (w : PBWMonomial d), (∀ c ∈ w.val, z ≤ c) →
      rhoGenLin L a (rhoGenLin L z (pbwMonomialElem L w)) -
        rhoGenLin L z (rhoGenLin L a (pbwMonomialElem L w)) =
        ∑ m : Fin d, L.structConst a z m • rhoGenLin L m (pbwMonomialElem L w)) :
    rhoGenLin L a (rhoGenLin L z (rhoGenLin L b (pbwMonomialElem L ⟨v, hv_pair⟩))) -
      rhoGenLin L z (rhoGenLin L a (rhoGenLin L b (pbwMonomialElem L ⟨v, hv_pair⟩))) =
      ∑ m : Fin d, L.structConst a z m •
        rhoGenLin L m (rhoGenLin L b (pbwMonomialElem L ⟨v, hv_pair⟩)) := by
  let hv : PBWMonomial d := ⟨v, hv_pair⟩
  let t : PBWMonomialLe d (hv.val.length + 1) → R := rhoMon L hv.val.length b ⟨hv, le_rfl⟩
  rw [rhoGen_monomialElem_eq_sum L b hv]
  simp_rw [map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases htu : t u = 0
  · dsimp only [t] at htu
    simp only [htu, zero_smul, sub_self, smul_zero, Finset.sum_const_zero]
  · rw [← smul_sub]
    have hterm :
        rhoGenLin L a (rhoGenLin L z (pbwMonomialElem L u.val)) -
          rhoGenLin L z (rhoGenLin L a (pbwMonomialElem L u.val)) =
          ∑ m : Fin d, L.structConst a z m • rhoGenLin L m (pbwMonomialElem L u.val) := by
      by_cases hu_le : u.val.val.length ≤ n
      · exact ih u.val hu_le a z
      · exact hgt_le u.val
          (rhoMon_support_all_le L (k := v.length) (le_of_lt hzb) hz_le hv_pair le_rfl u htu
            (by omega))
    rw [hterm, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => smul_comm _ _ _

private theorem rhoGen_comm_monomial (L : FreeLieStruct R d) :
    ∀ (n : ℕ) (w : PBWMonomial d), w.val.length ≤ n →
      ∀ (x y : Fin d),
        rhoGenLin L x (rhoGenLin L y (pbwMonomialElem L w)) -
          rhoGenLin L y (rhoGenLin L x (pbwMonomialElem L w)) =
          ∑ m : Fin d, L.structConst x y m • rhoGenLin L m (pbwMonomialElem L w) := by
  have hof_gt (w : PBWMonomial d)
      (hgt : ∀ x y : Fin d, y < x →
        rhoGenLin L x (rhoGenLin L y (pbwMonomialElem L w)) -
          rhoGenLin L y (rhoGenLin L x (pbwMonomialElem L w)) =
          ∑ m : Fin d, L.structConst x y m • rhoGenLin L m (pbwMonomialElem L w))
      (x y : Fin d) :
      rhoGenLin L x (rhoGenLin L y (pbwMonomialElem L w)) -
        rhoGenLin L y (rhoGenLin L x (pbwMonomialElem L w)) =
        ∑ m : Fin d, L.structConst x y m • rhoGenLin L m (pbwMonomialElem L w) := by
    rcases lt_trichotomy y x with hlt | rfl | hlt
    · exact hgt x y hlt
    · rw [sub_self]
      exact (Finset.sum_eq_zero fun m _ => by rw [L.alt, zero_smul]).symm
    · rw [← neg_sub, hgt y x hlt, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ => by
        rw [← neg_smul, eq_neg_of_add_eq_zero_left (L.skew x y m)]
  have hgt_le (y : Fin d) (w : PBWMonomial d) (hyle : ∀ a ∈ w.val, y ≤ a)
      (x : Fin d) (hlt : y < x) :
      rhoGenLin L x (rhoGenLin L y (pbwMonomialElem L w)) -
        rhoGenLin L y (rhoGenLin L x (pbwMonomialElem L w)) =
        ∑ m : Fin d, L.structConst x y m • rhoGenLin L m (pbwMonomialElem L w) := by
    rw [rhoGen_monomialElem_of_le L y w hyle, rhoGen_cons_gt L x y w.val hlt _]
    exact add_sub_cancel_left _ _
  -- Induct on the degree bound using `monomial_ind_le_or_gt`.
  have hmain := monomial_ind_le_or_gt
    (fun y w => ∀ x : Fin d, y < x →
      rhoGenLin L x (rhoGenLin L y (pbwMonomialElem L w)) -
        rhoGenLin L y (rhoGenLin L x (pbwMonomialElem L w)) =
        ∑ m : Fin d, L.structConst x y m • rhoGenLin L m (pbwMonomialElem L w))
    hgt_le
    (fun n y z v hwl hv_len hzy ih_gt x hxy => by
      have ih : ∀ (u : PBWMonomial d), u.val.length ≤ n → ∀ a b : Fin d,
          rhoGenLin L a (rhoGenLin L b (pbwMonomialElem L u)) -
            rhoGenLin L b (rhoGenLin L a (pbwMonomialElem L u)) =
            ∑ m : Fin d, L.structConst a b m • rhoGenLin L m (pbwMonomialElem L u) :=
        fun u hu => hof_gt u fun a b hba => ih_gt u hu b a hba
      have hv_pair : v.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hwl).right
      have hz_le : ∀ a ∈ v, z ≤ a := (List.pairwise_cons.mp hwl).left
      let hv : PBWMonomial d := ⟨v, hv_pair⟩
      have hzx : z < x := lt_trans hzy hxy
      have hrz_v : rhoGenLin L z (pbwMonomialElem L hv) = pbwMonomialElem L ⟨z :: v, hwl⟩ :=
        rhoGen_monomialElem_of_le L z hv hz_le
      have hlhs_step (a b : Fin d) (hza : z < a) (hzb : z < b) :
          rhoGenLin L a (rhoGenLin L b (pbwMonomialElem L ⟨z :: v, hwl⟩)) =
            rhoGenLin L z (rhoGenLin L a (rhoGenLin L b (pbwMonomialElem L hv))) +
              (∑ m : Fin d,
                L.structConst a z m • rhoGenLin L m (rhoGenLin L b (pbwMonomialElem L hv))) +
              (∑ m : Fin d,
                L.structConst b z m • rhoGenLin L a (rhoGenLin L m (pbwMonomialElem L hv))) := by
        have hcomm := rhoGen_comm_on_rhoGen L hv_pair hz_le hv_len hzb ih
          (fun w hw => hgt_le z w hw a hza)
        rw [rhoGen_cons_gt L b z v hzb hwl, map_add, map_sum, eq_add_of_sub_eq' hcomm]
        simp_rw [map_smul]
        rfl
      have hrhs :
          (∑ m : Fin d, L.structConst x y m • rhoGenLin L m (pbwMonomialElem L ⟨z :: v, hwl⟩)) =
            rhoGenLin L z
                (∑ m : Fin d, L.structConst x y m • rhoGenLin L m (pbwMonomialElem L hv)) +
              ∑ m : Fin d, L.structConst x y m •
                ∑ r : Fin d, L.structConst m z r • rhoGenLin L r (pbwMonomialElem L hv) := by
        rw [map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_smul, ← smul_add, ← hrz_v]
        exact congrArg (L.structConst x y m • ·) (eq_add_of_sub_eq' (ih hv hv_len m z))
      have hdiff_sum (c : Fin d → R) (p q r : Fin d → PBWEnvAlg L) (h : ∀ m, p m - q m = r m) :
          (∑ m : Fin d, c m • p m) - (∑ m : Fin d, c m • q m) = ∑ m : Fin d, c m • r m := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ => by rw [← smul_sub, h m]
      have hdiff1 :
          rhoGenLin L z (rhoGenLin L x (rhoGenLin L y (pbwMonomialElem L hv))) -
            rhoGenLin L z (rhoGenLin L y (rhoGenLin L x (pbwMonomialElem L hv))) =
            rhoGenLin L z
              (∑ m : Fin d, L.structConst x y m • rhoGenLin L m (pbwMonomialElem L hv)) := by
        rw [← map_sub, ih hv hv_len x y]
      rw [hlhs_step x y hzx hzy, hlhs_step y x hzy hzx, hrhs]
      apply sub_eq_zero.mp
      have hrearr : ∀ (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : PBWEnvAlg L),
          (a₁ + b₁ + c₁) - (a₂ + c₂ + b₂) - (d₁ + d₂) =
            ((a₁ - a₂) - d₁) + ((b₁ - b₂) + (c₁ - c₂) - d₂) := fun _ _ _ _ _ _ _ _ => by abel
      rw [hrearr, hdiff1, sub_self, zero_add,
        hdiff_sum (L.structConst x z) _ _ _ (fun m => ih hv hv_len m y),
        hdiff_sum (L.structConst y z) _ _ _ (fun m => ih hv hv_len x m),
        pbw_jacobi_double_sum_eq_zero L x y z (fun r => rhoGenLin L r (pbwMonomialElem L hv))])
  exact fun n w hw => hof_gt w fun x y hlt => hmain n w hw y x hlt

private theorem rhoGen_comm (L : FreeLieStruct R d) (x y : Fin d) (a : PBWEnvAlg L) :
    rhoGenLin L x (rhoGenLin L y a) - rhoGenLin L y (rhoGenLin L x a) =
      ∑ m : Fin d, L.structConst x y m • rhoGenLin L m a := by
  have h := pbwLinearMap_ext
    (f := (rhoGenLin L x).comp (rhoGenLin L y) - (rhoGenLin L y).comp (rhoGenLin L x))
    (g := ∑ m : Fin d, L.structConst x y m • rhoGenLin L m)
    (fun w => by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        LinearMap.smul_apply]
      exact rhoGen_comm_monomial L w.val.length w le_rfl x y) a
  simpa only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply] using h

/-! ### 3. Left multiplication `leftMulLin` and associative `Ring` / `Algebra R` instances -/

private def rhoWord (L : FreeLieStruct R d) (w : List (Fin d)) : PBWEnvAlg L →ₗ[R] PBWEnvAlg L :=
  w.foldr (fun x acc => (rhoGenLin L x).comp acc) LinearMap.id

private theorem rhoWord_cons (L : FreeLieStruct R d) (x : Fin d) (w : List (Fin d))
    (a : PBWEnvAlg L) :
    rhoWord L (x :: w) a = rhoGenLin L x (rhoWord L w a) :=
  rfl

private theorem pbwOne_eq_monomialElem_nil (L : FreeLieStruct R d) :
    pbwOne L = pbwMonomialElem L (pbwNilMon d) := by
  rw [← pbwMk_basisVec L (pbwNilMon d) le_rfl]
  exact congrArg (pbwMk L 0) (funext fun u => by
    have hu : u.val = pbwNilMon d :=
      Subtype.ext (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp u.property))
    simp only [basisVec, hu, ↓reduceIte])

private theorem rhoWord_one (L : FreeLieStruct R d) (w : PBWMonomial d) :
    rhoWord L w.val (pbwOne L) = pbwMonomialElem L w := by
  rcases w with ⟨wl, hwl⟩
  induction wl with
  | nil => exact pbwOne_eq_monomialElem_nil L
  | cons x tl ih =>
    rw [rhoWord_cons, ih (List.pairwise_cons.mp hwl).right]
    exact rhoGen_monomialElem_of_le L x ⟨tl, (List.pairwise_cons.mp hwl).right⟩
      (List.pairwise_cons.mp hwl).left

private def leftMulLin (L : FreeLieStruct R d) :
    PBWEnvAlg L →ₗ[R] (PBWEnvAlg L →ₗ[R] PBWEnvAlg L) :=
  pbwLiftRawLin L fun w => rhoWord L w.val

private theorem leftMul_monomialElem (L : FreeLieStruct R d) (w : PBWMonomial d) :
    leftMulLin L (pbwMonomialElem L w) = rhoWord L w.val :=
  pbwLiftRaw_monomialElem L (fun u => rhoWord L u.val) w

private theorem rhoGen_comp_leftMul_sum (L : FreeLieStruct R d) (y : Fin d) {N : ℕ}
    (c : PBWMonomialLe d N → R)
    (hstep : ∀ u : PBWMonomialLe d N, c u ≠ 0 →
      (rhoGenLin L y).comp (rhoWord L u.val.val) =
        leftMulLin L (rhoGenLin L y (pbwMonomialElem L u.val))) :
    (rhoGenLin L y).comp
        (leftMulLin L (∑ u : PBWMonomialLe d N, c u • pbwMonomialElem L u.val)) =
      leftMulLin L (rhoGenLin L y (∑ u : PBWMonomialLe d N, c u • pbwMonomialElem L u.val)) := by
  simp_rw [map_sum, map_smul]
  have hcomp (g : PBWMonomialLe d N → PBWEnvAlg L →ₗ[R] PBWEnvAlg L) :
      (rhoGenLin L y).comp (∑ u : PBWMonomialLe d N, g u) =
        ∑ u : PBWMonomialLe d N, (rhoGenLin L y).comp (g u) := by
    ext a
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  rw [hcomp]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [LinearMap.comp_smul]
  by_cases hcu : c u = 0
  · simp only [hcu, zero_smul]
  · rw [leftMul_monomialElem, hstep u hcu]

private theorem rhoGen_comp_rhoWord (L : FreeLieStruct R d) :
    ∀ (n : ℕ) (w : PBWMonomial d), w.val.length ≤ n →
      ∀ (x : Fin d),
        (rhoGenLin L x).comp (rhoWord L w.val) =
          leftMulLin L (rhoGenLin L x (pbwMonomialElem L w)) := by
  have hle_case (x : Fin d) (w : PBWMonomial d) (hxw : ∀ a ∈ w.val, x ≤ a) :
      (rhoGenLin L x).comp (rhoWord L w.val) =
        leftMulLin L (rhoGenLin L x (pbwMonomialElem L w)) := by
    let wxw : PBWMonomial d := ⟨x :: w.val, List.pairwise_cons.mpr ⟨hxw, w.property⟩⟩
    rw [rhoGen_monomialElem_of_le L x w hxw,
      show pbwMonomialElem L ⟨x :: w.val, _⟩ = pbwMonomialElem L wxw from rfl,
      leftMul_monomialElem]
    rfl
  exact monomial_ind_le_or_gt
    (fun x w => (rhoGenLin L x).comp (rhoWord L w.val) =
      leftMulLin L (rhoGenLin L x (pbwMonomialElem L w)))
    hle_case
    (fun n x y v hwl hv_len hyx ih => by
      have hv_pair : v.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hwl).right
      have hy_le : ∀ a ∈ v, y ≤ a := (List.pairwise_cons.mp hwl).left
      let hv : PBWMonomial d := ⟨v, hv_pair⟩
      rw [rhoGen_cons_gt L x y v hyx hwl, map_add, map_sum]
      have hcomm_comp :
          (rhoGenLin L x).comp (rhoWord L (y :: v)) =
            (rhoGenLin L y).comp ((rhoGenLin L x).comp (rhoWord L v)) +
              ∑ m : Fin d, L.structConst x y m • (rhoGenLin L m).comp (rhoWord L v) := by
        ext c
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply,
          LinearMap.smul_apply]
        exact eq_add_of_sub_eq' (rhoGen_comm L x y (rhoWord L v c))
      rw [hcomm_comp, ih hv hv_len x]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun m _ => by
        rw [map_smul, ih hv hv_len m])
      rw [rhoGen_monomialElem_eq_sum L x hv]
      exact rhoGen_comp_leftMul_sum L y _ fun u htu => by
        by_cases hu_le : u.val.val.length ≤ n
        · exact ih u.val hu_le y
        · exact hle_case y u.val
            (rhoMon_support_all_le L (le_of_lt hyx) hy_le hv_pair le_rfl u htu (by omega)))

private theorem leftMul_comp_leftMul (L : FreeLieStruct R d) (a b : PBWEnvAlg L) :
    (leftMulLin L a).comp (leftMulLin L b) = leftMulLin L (leftMulLin L a b) := by
  have hgen (x : Fin d) (c : PBWEnvAlg L) :
      (rhoGenLin L x).comp (leftMulLin L c) = leftMulLin L (rhoGenLin L x c) := by
    induction c using pbwEnvAlg_ind with
    | h r =>
      rw [pbwEnvAlg_eq_sum_monomial L r.fst r.snd]
      exact rhoGen_comp_leftMul_sum L x r.snd fun w _ =>
        rhoGen_comp_rhoWord L w.val.val.length w.val le_rfl x
  have hword : ∀ (u : List (Fin d)) (c : PBWEnvAlg L),
      (rhoWord L u).comp (leftMulLin L c) = leftMulLin L (rhoWord L u c) := fun u => by
    induction u with
    | nil =>
      intro _
      rfl
    | cons x tl ih =>
      intro c
      rw [show rhoWord L (x :: tl) = (rhoGenLin L x).comp (rhoWord L tl) from rfl,
        LinearMap.comp_assoc, ih c, hgen]
      rfl
  let lhs : PBWEnvAlg L →ₗ[R] (PBWEnvAlg L →ₗ[R] PBWEnvAlg L) :=
    { toFun := fun x => (leftMulLin L x).comp (leftMulLin L b)
      map_add' := fun x y => by
        rw [map_add]
        ext z
        rfl
      map_smul' := fun r x => by
        rw [map_smul]
        ext z
        rfl }
  let rhs : PBWEnvAlg L →ₗ[R] (PBWEnvAlg L →ₗ[R] PBWEnvAlg L) :=
    { toFun := fun x => leftMulLin L (leftMulLin L x b)
      map_add' := fun x y => by simp only [map_add, LinearMap.add_apply]
      map_smul' := fun r x => by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  exact pbwLinearMap_ext (f := lhs) (g := rhs) (fun w => by
    dsimp only [lhs, rhs, LinearMap.coe_mk, AddHom.coe_mk]
    rw [leftMul_monomialElem]
    exact hword w.val b) a

private def pbwMul (L : FreeLieStruct R d) (a b : PBWEnvAlg L) : PBWEnvAlg L :=
  leftMulLin L a b

private theorem pbwMul_one (L : FreeLieStruct R d) (a : PBWEnvAlg L) :
    pbwMul L a (pbwOne L) = a := by
  induction a using pbwEnvAlg_ind with
  | h r =>
    rw [pbwMul, show leftMulLin L (pbwMk L r.fst r.snd) =
        pbwLiftRaw L (fun w => rhoWord L w.val) (pbwMk L r.fst r.snd) from rfl,
      pbwLiftRaw_mk, LinearMap.sum_apply]
    simp_rw [LinearMap.smul_apply, rhoWord_one]
    exact (pbwEnvAlg_eq_sum_monomial L r.fst r.snd).symm

private theorem one_pbwMul (L : FreeLieStruct R d) (a : PBWEnvAlg L) :
    pbwMul L (pbwOne L) a = a := by
  rw [pbwMul, pbwOne_eq_monomialElem_nil L, leftMul_monomialElem]
  rfl

private theorem pbwMul_assoc (L : FreeLieStruct R d) (a b c : PBWEnvAlg L) :
    pbwMul L (pbwMul L a b) c = pbwMul L a (pbwMul L b c) :=
  (LinearMap.congr_fun (leftMul_comp_leftMul L a b) c).symm

private theorem pbwMul_zero_left (L : FreeLieStruct R d) (a : PBWEnvAlg L) :
    pbwMul L (pbwZero L) a = pbwZero L :=
  LinearMap.congr_fun (leftMulLin L).map_zero a

private theorem pbwMul_zero_right (L : FreeLieStruct R d) (a : PBWEnvAlg L) :
    pbwMul L a (pbwZero L) = pbwZero L :=
  (leftMulLin L a).map_zero

private theorem pbwMul_add_right (L : FreeLieStruct R d) (a b c : PBWEnvAlg L) :
    pbwMul L a (pbwAdd L b c) = pbwAdd L (pbwMul L a b) (pbwMul L a c) :=
  (leftMulLin L a).map_add b c

private theorem pbwMul_add_left (L : FreeLieStruct R d) (a b c : PBWEnvAlg L) :
    pbwMul L (pbwAdd L a b) c = pbwAdd L (pbwMul L a c) (pbwMul L b c) :=
  LinearMap.congr_fun ((leftMulLin L).map_add a b) c

private theorem pbwMul_smul_left (L : FreeLieStruct R d) (r : R) (a b : PBWEnvAlg L) :
    pbwMul L (pbwSMul L r a) b = pbwSMul L r (pbwMul L a b) :=
  LinearMap.congr_fun ((leftMulLin L).map_smul r a) b

private theorem pbwMul_smul_right (L : FreeLieStruct R d) (r : R) (a b : PBWEnvAlg L) :
    pbwMul L a (pbwSMul L r b) = pbwSMul L r (pbwMul L a b) :=
  (leftMulLin L a).map_smul r b

end PBWInternal

end GeneratorAction

/-! ### 4. Public `Ring`, `Algebra R`, `pbwLinearLift`, Lie embedding, and PBW basis -/

section AlgebraStructure

variable {R : Type u} [CommRing R] {d : ℕ}

/-- Computable associative unital `Ring` instance on `PBWEnvAlg L`. -/
@[no_expose] instance instRingPBWEnvAlg (L : FreeLieStruct R d) : Ring (PBWEnvAlg L) :=
  { __ := pbwAddCommGroup L
    one := pbwOne L
    mul := pbwMul L
    mul_assoc := pbwMul_assoc L
    one_mul := one_pbwMul L
    mul_one := pbwMul_one L
    zero_mul := pbwMul_zero_left L
    mul_zero := pbwMul_zero_right L
    left_distrib := pbwMul_add_right L
    right_distrib := pbwMul_add_left L }

/-- Computable `Algebra R` instance on `PBWEnvAlg L` (constructed via `Algebra.ofModule` with no
separate public `Module` instance, preventing `SMul` diamonds). -/
@[no_expose] instance instAlgebraPBWEnvAlg (L : FreeLieStruct R d) : Algebra R (PBWEnvAlg L) :=
  @Algebra.ofModule R (PBWEnvAlg L) _ (instRingPBWEnvAlg L).toSemiring (pbwModule L)
    (pbwMul_smul_left L) (pbwMul_smul_right L)

/-- Computable `R`-linear coefficient extraction along the PBW monomial `w : PBWMonomial d`. -/
def pbwCoeff (L : FreeLieStruct R d) (w : PBWMonomial d) : PBWEnvAlg L →ₗ[R] R where
  toFun := pbwCoeffFun L w
  map_add' a b := pbwCoeffFun_add L a b w
  map_smul' r a := pbwCoeffFun_smul L r a w

/-- Computable `R`-linear extension of any family `g : PBWMonomial d → M` to `PBWEnvAlg L`,
requiring no `[DecidableEq R]`. -/
def pbwLinearLift (L : FreeLieStruct R d) {M : Type v} [AddCommMonoid M] [Module R M]
    (g : PBWMonomial d → M) : PBWEnvAlg L →ₗ[R] M where
  toFun := pbwLiftRaw L g
  map_add' := pbwLiftRaw_add L g
  map_smul' := pbwLiftRaw_smul L g

/-- `pbwLinearLift L g` agrees with `g` on every ordered PBW monomial `pbwMonomialElem L w`. -/
@[simp] theorem pbwLinearLift_monomialElem (L : FreeLieStruct R d) {M : Type v} [AddCommMonoid M]
    [Module R M] (g : PBWMonomial d → M) (w : PBWMonomial d) :
    pbwLinearLift L g (pbwMonomialElem L w) = g w :=
  pbwLiftRaw_monomialElem L g w

/-- Canonical `R`-linear Lie embedding `ι_L : (Fin d → R) →ₗ[R] PBWEnvAlg L` sending `e_i` to the
singleton PBW monomial `[i]`. -/
def pbwEmbed (L : FreeLieStruct R d) : (Fin d → R) →ₗ[R] PBWEnvAlg L where
  toFun u := ∑ i : Fin d, u i • pbwMonomialElem L (pbwSingleMon i)
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- Defining expansion of `pbwEmbed L u` in the singleton PBW monomial basis. -/
@[simp] theorem pbwEmbed_apply (L : FreeLieStruct R d) (u : Fin d → R) :
    pbwEmbed L u = ∑ i : Fin d, u i • pbwMonomialElem L (pbwSingleMon i) := by
  rfl

/-- Standard generator `pbwGen L i := pbwEmbed L e_i` in `PBWEnvAlg L`. -/
@[expose] def pbwGen (L : FreeLieStruct R d) (i : Fin d) : PBWEnvAlg L :=
  pbwEmbed L (fun j => if j = i then 1 else 0)

/-- Each standard generator `pbwGen L i` equals the singleton PBW monomial `[i]`. -/
theorem pbwGen_eq_monomialElem (L : FreeLieStruct R d) (i : Fin d) :
    pbwGen L i = pbwMonomialElem L (pbwSingleMon i) := by
  dsimp only [pbwGen, pbwEmbed, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [hj]

private theorem pbwGen_mul_eq_rhoGen (L : FreeLieStruct R d) (i : Fin d) (a : PBWEnvAlg L) :
    pbwGen L i * a = rhoGenLin L i a := by
  rw [show pbwGen L i * a = leftMulLin L (pbwGen L i) a from rfl, pbwGen_eq_monomialElem,
    leftMul_monomialElem]
  rfl

/-- Ordered-product representation `pbwMonomialElem L w = (w.val.map (pbwGen L)).prod`. -/
theorem pbwMonomialElem_eq_list_prod (L : FreeLieStruct R d) (w : PBWMonomial d) :
    pbwMonomialElem L w = (w.val.map (pbwGen L)).prod := by
  rcases w with ⟨wl, hwl⟩
  induction wl with
  | nil => exact (pbwOne_eq_monomialElem_nil L).symm
  | cons x tl ih =>
    rw [List.map_cons, List.prod_cons, ← ih (List.pairwise_cons.mp hwl).right,
      pbwGen_mul_eq_rhoGen]
    exact (rhoGen_monomialElem_of_le L x ⟨tl, (List.pairwise_cons.mp hwl).right⟩
      (List.pairwise_cons.mp hwl).left).symm

/-- Kronecker duality between `pbwCoeff` and `pbwMonomialElem`. -/
@[simp] theorem pbwCoeff_pbwMonomialElem (L : FreeLieStruct R d) (w w' : PBWMonomial d) :
    pbwCoeff L w' (pbwMonomialElem L w) = if w = w' then 1 else 0 :=
  pbwCoeffFun_monomialElem L w w'

/-- Coefficient extensionality on `PBWEnvAlg L`. -/
@[ext] theorem PBWEnvAlg.ext {L : FreeLieStruct R d} {a b : PBWEnvAlg L}
    (h : ∀ w : PBWMonomial d, pbwCoeff L w a = pbwCoeff L w b) :
    a = b :=
  pbwEnvAlg_ext h

/-- The singleton PBW coefficient of `pbwEmbed L u` recovers `u i`. -/
theorem pbwCoeff_pbwEmbed (L : FreeLieStruct R d) (u : Fin d → R) (i : Fin d) :
    pbwCoeff L (pbwSingleMon i) (pbwEmbed L u) = u i := by
  rw [pbwEmbed_apply, map_sum, Fintype.sum_eq_single i]
  · rw [map_smul, smul_eq_mul, pbwCoeff_pbwMonomialElem]
    simp
  · intro j hj
    rw [map_smul, smul_eq_mul, pbwCoeff_pbwMonomialElem]
    have hne : pbwSingleMon j ≠ pbwSingleMon i := fun h =>
      hj (List.cons.inj (congrArg Subtype.val h)).left
    simp [hne]

private theorem pbwCoeff_eq_fun (L : FreeLieStruct R d) (w : PBWMonomial d) (a : PBWEnvAlg L) :
    pbwCoeff L w a = pbwCoeffFun L w a :=
  rfl

/-- Degree bound and leading-term support for multiplying a PBW monomial on the left by a standard
generator `pbwGen L x`. -/
theorem pbwCoeff_pbwGen_mul_monomialElem_ne_zero (L : FreeLieStruct R d) (x : Fin d)
    (v z : PBWMonomial d) (hz : pbwCoeff L z (pbwGen L x * pbwMonomialElem L v) ≠ 0) :
    z.val.length ≤ v.val.length + 1 ∧
      (z.val.length = v.val.length + 1 → ∀ a ∈ z.val, a = x ∨ a ∈ v.val) := by
  rw [pbwGen_mul_eq_rhoGen, rhoGen_monomialElem, pbwCoeff_eq_fun, pbwCoeffFun_mk] at hz
  split_ifs at hz with hlen
  · exact rhoMon_support L v.val.length x ⟨v, le_rfl⟩ ⟨z, hlen⟩ hz
  · exact absurd rfl hz

/-- Lie-bracket compatibility of `pbwEmbed L` over every commutative ring `R`. -/
theorem pbwEmbed_lieBracketVec (L : FreeLieStruct R d) (u v : Fin d → R) :
    pbwEmbed L (lieBracketVec L u v) =
      pbwEmbed L u * pbwEmbed L v - pbwEmbed L v * pbwEmbed L u := by
  have hgen_comm (i j : Fin d) :
      pbwGen L i * pbwGen L j - pbwGen L j * pbwGen L i =
        ∑ m : Fin d, L.structConst i j m • pbwGen L m := by
    simpa only [← pbwGen_mul_eq_rhoGen, mul_one] using rhoGen_comm L i j (1 : PBWEnvAlg L)
  have hembed (x : Fin d → R) : pbwEmbed L x = ∑ i : Fin d, x i • pbwGen L i := by
    simp only [pbwEmbed_apply, pbwGen_eq_monomialElem]
  have hprod (a b : Fin d → R) :
      pbwEmbed L a * pbwEmbed L b =
        ∑ i : Fin d, ∑ j : Fin d, (a i * b j) • (pbwGen L i * pbwGen L j) := by
    rw [hembed a, hembed b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [hembed (lieBracketVec L u v), hprod u v, hprod v u]
  conv_rhs =>
    arg 2
    rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  have hsub :
      (∑ i : Fin d,
          ((∑ j : Fin d, (u i * v j) • (pbwGen L i * pbwGen L j)) -
            ∑ j : Fin d, (v j * u i) • (pbwGen L j * pbwGen L i))) =
        ∑ i : Fin d, ∑ j : Fin d, ∑ m : Fin d,
          (u i * v j * L.structConst i j m) • pbwGen L m :=
    Finset.sum_congr rfl fun i _ =>
      (Finset.sum_sub_distrib ..).symm.trans (Finset.sum_congr rfl fun j _ => by
        rw [mul_comm (v j) (u i), ← smul_sub, hgen_comm, Finset.smul_sum]
        exact Finset.sum_congr rfl fun m _ => smul_smul ..)
  rw [hsub]
  trans (∑ m : Fin d, ∑ i : Fin d, ∑ j : Fin d, (u i * v j * L.structConst i j m) • pbwGen L m)
  · refine Finset.sum_congr rfl fun m _ => ?_
    simp_rw [lieBracketVec, Finset.sum_smul]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Unconditional all-`CommRing` PBW injectivity of `pbwEmbed L` (including `ZMod 1`, `ZMod 2`,
and `ZMod 4`). -/
theorem pbwEmbed_injective (L : FreeLieStruct R d) : Function.Injective (pbwEmbed L) :=
  fun _ _ hxy => funext fun i => by
    simpa only [pbwCoeff_pbwEmbed] using congrArg (pbwCoeff L (pbwSingleMon i)) hxy

/-! ### 5. Computable PBW ordered-monomial `Module.Basis` -/

private def pbwToFinsupp [DecidableEq R] (L : FreeLieStruct R d) (a : PBWEnvAlg L) :
    PBWMonomial d →₀ R :=
  Quotient.liftOn a
    (fun r =>
      let emb : PBWMonomialLe d r.fst ↪ PBWMonomial d := ⟨Subtype.val, fun _ _ h => Subtype.ext h⟩
      { support :=
          ((Finset.univ : Finset (PBWMonomialLe d r.fst)).filter (fun w => r.snd w ≠ 0)).map emb
        toFun := rawCoeff r
        mem_support_toFun := fun w => by
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨u, hu, rfl⟩
            have heq : rawCoeff r (emb u) = r.snd u :=
              dite_eq_left_of_eq_true (eq_true u.property)
            exact heq.symm ▸ hu
          · intro hw
            dsimp only [rawCoeff, coeffOfLe] at hw
            split_ifs at hw with hlen
            · exact ⟨⟨w, hlen⟩, hw, rfl⟩
            · exact absurd rfl hw })
    (fun _ _ hr => Finsupp.ext fun w => congrFun hr w)

private def pbwOfFinsupp (L : FreeLieStruct R d) (g : PBWMonomial d →₀ R) : PBWEnvAlg L :=
  pbwMk L (g.support.sup fun w => w.val.length) fun w => g.toFun w.val

private theorem pbwToFinsupp_apply [DecidableEq R] (L : FreeLieStruct R d) (a : PBWEnvAlg L)
    (w : PBWMonomial d) :
    pbwToFinsupp L a w = pbwCoeff L w a :=
  Quotient.inductionOn a fun _ => rfl

private theorem pbwToFinsupp_add [DecidableEq R] (L : FreeLieStruct R d) (a b : PBWEnvAlg L) :
    pbwToFinsupp L (a + b) = pbwToFinsupp L a + pbwToFinsupp L b :=
  Finsupp.ext fun w => by
    rw [add_apply, pbwToFinsupp_apply, pbwToFinsupp_apply, pbwToFinsupp_apply, map_add]

private theorem pbwToFinsupp_smul [DecidableEq R] (L : FreeLieStruct R d) (c : R)
    (a : PBWEnvAlg L) :
    pbwToFinsupp L (c • a) = c • pbwToFinsupp L a :=
  Finsupp.ext fun w => by
    rw [smul_apply, pbwToFinsupp_apply, pbwToFinsupp_apply, map_smul]

private theorem pbwCoeff_pbwOfFinsupp (L : FreeLieStruct R d) (g : PBWMonomial d →₀ R)
    (w : PBWMonomial d) :
    pbwCoeff L w (pbwOfFinsupp L g) = g w := by
  rw [pbwCoeff_eq_fun, pbwOfFinsupp, pbwCoeffFun_mk]
  by_cases hw : g w = 0
  · split_ifs
    · rfl
    · exact hw.symm
  · have hle : w.val.length ≤ g.support.sup fun u => u.val.length :=
      Finset.le_sup (f := fun u : PBWMonomial d => u.val.length) (Finsupp.mem_support_iff.mpr hw)
    simp only [hle, ↓reduceDIte]
    rfl

private theorem pbwOfFinsupp_toFinsupp [DecidableEq R] (L : FreeLieStruct R d) (a : PBWEnvAlg L) :
    pbwOfFinsupp L (pbwToFinsupp L a) = a :=
  PBWEnvAlg.ext fun w => (pbwCoeff_pbwOfFinsupp L _ w).trans (pbwToFinsupp_apply L a w)

private theorem pbwToFinsupp_ofFinsupp [DecidableEq R] (L : FreeLieStruct R d)
    (g : PBWMonomial d →₀ R) :
    pbwToFinsupp L (pbwOfFinsupp L g) = g :=
  Finsupp.ext fun w => (pbwToFinsupp_apply L _ w).trans (pbwCoeff_pbwOfFinsupp L g w)

/-- Transfer the computable PBW ordered-monomial basis `pbwBasis L` across any `R`-algebra
equivalence `eqv : A ≃ₐ[R] PBWEnvAlg L` while remaining strictly computable. -/
def pbwBasisOfAlgEquiv [DecidableEq R] (L : FreeLieStruct R d) {A : Type v} [Ring A] [Algebra R A]
    (eqv : A ≃ₐ[R] PBWEnvAlg L) : Module.Basis (PBWMonomial d) R A :=
  Module.Basis.ofRepr
    { toFun := fun a => pbwToFinsupp L (eqv a)
      invFun := fun g => eqv.symm (pbwOfFinsupp L g)
      map_add' := fun a b => by
        rw [map_add, pbwToFinsupp_add]
      map_smul' := fun r a => by
        rw [map_smul, pbwToFinsupp_smul]
        rfl
      left_inv := fun a => by
        dsimp only
        rw [pbwOfFinsupp_toFinsupp, AlgEquiv.symm_apply_apply]
      right_inv := fun g => by
        dsimp only
        rw [AlgEquiv.apply_symm_apply, pbwToFinsupp_ofFinsupp] }

/-- Coordinate representation of `pbwBasisOfAlgEquiv L eqv` agrees with `pbwCoeff L` composed
with `eqv`. -/
@[simp] theorem pbwBasisOfAlgEquiv_repr_apply [DecidableEq R] (L : FreeLieStruct R d) {A : Type v}
    [Ring A] [Algebra R A] (eqv : A ≃ₐ[R] PBWEnvAlg L) (a : A) (w : PBWMonomial d) :
    (pbwBasisOfAlgEquiv L eqv).repr a w = pbwCoeff L w (eqv a) :=
  pbwToFinsupp_apply L (eqv a) w

/-- Computable PBW ordered-monomial `R`-module basis of `PBWEnvAlg L` for any finite-rank free
`R`-Lie algebra `L : FreeLieStruct R d` over a commutative ring with decidable equality
(`[DecidableEq R]`, required by `Finsupp.support`). -/
def pbwBasis [DecidableEq R] (L : FreeLieStruct R d) :
    Module.Basis (PBWMonomial d) R (PBWEnvAlg L) :=
  pbwBasisOfAlgEquiv L (AlgEquiv.refl : PBWEnvAlg L ≃ₐ[R] PBWEnvAlg L)

/-- Coordinate representation of `pbwBasis L` agrees with `pbwCoeff L`. -/
@[simp] theorem pbwBasis_repr_apply [DecidableEq R] (L : FreeLieStruct R d) (a : PBWEnvAlg L)
    (w : PBWMonomial d) :
    (pbwBasis L).repr a w = pbwCoeff L w a :=
  pbwToFinsupp_apply L a w

/-- The `w`-th basis vector of `pbwBasis L` is `pbwMonomialElem L w`. -/
@[simp] theorem pbwBasis_apply [DecidableEq R] (L : FreeLieStruct R d) (w : PBWMonomial d) :
    pbwBasis L w = pbwMonomialElem L w := by
  ext u
  rw [← pbwBasis_repr_apply, Module.Basis.repr_self, Finsupp.single_apply,
    pbwCoeff_pbwMonomialElem]
  exact if_congr eq_comm rfl rfl

/-- Linear independence of the PBW ordered monomials for any finite-rank free `R`-Lie algebra
over an arbitrary commutative ring `R` (no `[DecidableEq R]`). -/
theorem pbwMonomialElem_linearIndependent (L : FreeLieStruct R d) :
    LinearIndependent R (pbwMonomialElem L) := by
  classical
  have hfn : (pbwBasis L : PBWMonomial d → PBWEnvAlg L) = pbwMonomialElem L :=
    funext (pbwBasis_apply L)
  rw [← hfn]
  exact (pbwBasis L).linearIndependent

/-- The PBW ordered monomials span `PBWEnvAlg L` over any commutative ring `R`. -/
theorem pbwMonomialElem_span_top (L : FreeLieStruct R d) :
    Submodule.span R (Set.range (pbwMonomialElem L)) = ⊤ := by
  classical
  have hfn : (pbwBasis L : PBWMonomial d → PBWEnvAlg L) = pbwMonomialElem L :=
    funext (pbwBasis_apply L)
  rw [← hfn]
  exact (pbwBasis L).span_eq

/-- H. Poincaré (1900), G. Birkhoff (1937), and E. Witt's (1937) free `R`-module basis theorem
for finite-rank free `R`-Lie algebras over every commutative ring `R` (including `char 2` and
`ZMod 4`; see `pbwBasis` for the computable constructor under `[DecidableEq R]`). -/
theorem exists_pbwBasis (L : FreeLieStruct R d) :
    ∃ B : Module.Basis (PBWMonomial d) R (PBWEnvAlg L),
      (∀ w : PBWMonomial d, B w = pbwMonomialElem L w) ∧
        ∀ (a : PBWEnvAlg L) (w : PBWMonomial d), B.repr a w = pbwCoeff L w a := by
  classical
  exact ⟨pbwBasis L, pbwBasis_apply L, pbwBasis_repr_apply L⟩

end AlgebraStructure

end Cslib.Algebra.PBWAndGrassmannPlucker
