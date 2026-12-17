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
import Mathlib.Tactic.Ring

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

private theorem pbwEnvAlg_ext {L : FreeLieStruct R d} {a b : PBWEnvAlg L}
    (h : ∀ w : PBWMonomial d, pbwCoeffFun L w a = pbwCoeffFun L w b) :
    a = b := by
  induction a using Quotient.inductionOn with
  | h x =>
    induction b using Quotient.inductionOn with
    | h y =>
      exact Quotient.sound (funext h)

private theorem rawCoeff_eq_zero_of_lt (x : RawPBW R d) {w : PBWMonomial d}
    (h : ¬ w.val.length ≤ x.fst) : rawCoeff x w = 0 := by
  dsimp only [rawCoeff, coeffOfLe]
  exact dite_eq_right_iff.mpr fun h' => absurd h' h

private def pbwZero (L : FreeLieStruct R d) : PBWEnvAlg L :=
  pbwMk L 0 (fun _ => 0)

private def pbwAdd (L : FreeLieStruct R d) : PBWEnvAlg L → PBWEnvAlg L → PBWEnvAlg L :=
  Quotient.lift₂
    (fun x y => pbwMk L (max x.fst y.fst) (fun w => rawCoeff x w.val + rawCoeff y w.val))
    (fun x₁ y₁ x₂ y₂ hx hy => pbwEnvAlg_ext fun w => by
      have hside (x y : RawPBW R d) :
          pbwCoeffFun L w (pbwMk L (max x.fst y.fst)
            (fun u => rawCoeff x u.val + rawCoeff y u.val)) = rawCoeff x w + rawCoeff y w := by
        rw [pbwCoeffFun_mk]
        split_ifs with h
        · rfl
        · rw [rawCoeff_eq_zero_of_lt x (by omega), rawCoeff_eq_zero_of_lt y (by omega), add_zero]
      rw [hside x₁ y₁, hside x₂ y₂, congrFun hx w, congrFun hy w])

private theorem pbwCoeffFun_add (L : FreeLieStruct R d) (a b : PBWEnvAlg L) (w : PBWMonomial d) :
    pbwCoeffFun L w (pbwAdd L a b) = pbwCoeffFun L w a + pbwCoeffFun L w b := by
  induction a using Quotient.inductionOn with
  | h x =>
    induction b using Quotient.inductionOn with
    | h y =>
      change (if h : w.val.length ≤ max x.fst y.fst then
          rawCoeff x w + rawCoeff y w else 0) = rawCoeff x w + rawCoeff y w
      split_ifs with h
      · rfl
      · rw [rawCoeff_eq_zero_of_lt x (by omega), rawCoeff_eq_zero_of_lt y (by omega), add_zero]

private def pbwNeg (L : FreeLieStruct R d) : PBWEnvAlg L → PBWEnvAlg L :=
  Quotient.lift
    (fun x => pbwMk L x.fst (fun w => -x.snd w))
    (fun x₁ x₂ h => pbwEnvAlg_ext fun w => by
      have hside (x : RawPBW R d) :
          pbwCoeffFun L w (pbwMk L x.fst (fun u => -x.snd u)) = -rawCoeff x w := by
        rw [pbwCoeffFun_mk]
        dsimp only [rawCoeff, coeffOfLe]
        split_ifs <;> simp
      rw [hside x₁, hside x₂, congrFun h w])

private theorem pbwCoeffFun_neg (L : FreeLieStruct R d) (a : PBWEnvAlg L) (w : PBWMonomial d) :
    pbwCoeffFun L w (pbwNeg L a) = -pbwCoeffFun L w a := by
  induction a using Quotient.inductionOn with
  | h x =>
    change (if h : w.val.length ≤ x.fst then -x.snd ⟨w, h⟩ else 0) = -rawCoeff x w
    dsimp only [rawCoeff, coeffOfLe]
    split_ifs <;> simp

private def pbwSMul (L : FreeLieStruct R d) (r : R) : PBWEnvAlg L → PBWEnvAlg L :=
  Quotient.lift
    (fun x => pbwMk L x.fst (fun w => r * x.snd w))
    (fun x₁ x₂ h => pbwEnvAlg_ext fun w => by
      have hside (x : RawPBW R d) :
          pbwCoeffFun L w (pbwMk L x.fst (fun u => r * x.snd u)) = r * rawCoeff x w := by
        rw [pbwCoeffFun_mk]
        dsimp only [rawCoeff, coeffOfLe]
        split_ifs <;> simp
      rw [hside x₁, hside x₂, congrFun h w])

private theorem pbwCoeffFun_smul (L : FreeLieStruct R d) (r : R) (a : PBWEnvAlg L)
    (w : PBWMonomial d) :
    pbwCoeffFun L w (pbwSMul L r a) = r * pbwCoeffFun L w a := by
  induction a using Quotient.inductionOn with
  | h x =>
    change (if h : w.val.length ≤ x.fst then r * x.snd ⟨w, h⟩ else 0) = r * rawCoeff x w
    dsimp only [rawCoeff, coeffOfLe]
    split_ifs <;> simp

private theorem pbwCoeffFun_zero (L : FreeLieStruct R d) (w : PBWMonomial d) :
    pbwCoeffFun L w (pbwZero L) = 0 := by
  change (if h : w.val.length ≤ 0 then (0 : R) else 0) = 0
  split_ifs <;> rfl

@[implicit_reducible]
private def pbwAddCommGroup (L : FreeLieStruct R d) : AddCommGroup (PBWEnvAlg L) where
  zero := pbwZero L
  add := pbwAdd L
  neg := pbwNeg L
  nsmul n a := pbwSMul L (n : R) a
  zsmul n a := pbwSMul L (n : R) a
  add_assoc a b c := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwAdd L (pbwAdd L a b) c) =
      pbwCoeffFun L w (pbwAdd L a (pbwAdd L b c))
    simp only [pbwCoeffFun_add, add_assoc]
  zero_add a := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwAdd L (pbwZero L) a) = pbwCoeffFun L w a
    simp only [pbwCoeffFun_add, pbwCoeffFun_zero, zero_add]
  add_zero a := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwAdd L a (pbwZero L)) = pbwCoeffFun L w a
    simp only [pbwCoeffFun_add, pbwCoeffFun_zero, add_zero]
  nsmul_zero a := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwSMul L ((0 : ℕ) : R) a) = pbwCoeffFun L w (pbwZero L)
    simp only [pbwCoeffFun_smul, pbwCoeffFun_zero, Nat.cast_zero, zero_mul]
  nsmul_succ n a := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwSMul L ((n + 1 : ℕ) : R) a) =
      pbwCoeffFun L w (pbwAdd L (pbwSMul L (n : R) a) a)
    simp only [pbwCoeffFun_smul, pbwCoeffFun_add, Nat.cast_succ, add_mul, one_mul]
  zsmul_zero' a := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwSMul L ((0 : ℤ) : R) a) = pbwCoeffFun L w (pbwZero L)
    simp only [pbwCoeffFun_smul, pbwCoeffFun_zero, Int.cast_zero, zero_mul]
  zsmul_succ' n a := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwSMul L (((n.succ : ℕ) : ℤ) : R) a) =
      pbwCoeffFun L w (pbwAdd L (pbwSMul L ((n : ℤ) : R) a) a)
    rw [pbwCoeffFun_smul, pbwCoeffFun_add, pbwCoeffFun_smul]
    push_cast
    ring
  zsmul_neg' n a := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwSMul L ((Int.negSucc n : ℤ) : R) a) =
      pbwCoeffFun L w (pbwNeg L (pbwSMul L (((n.succ : ℕ) : ℤ) : R) a))
    rw [pbwCoeffFun_smul, pbwCoeffFun_neg, pbwCoeffFun_smul, Int.cast_negSucc]
    push_cast
    ring
  neg_add_cancel a := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwAdd L (pbwNeg L a) a) = pbwCoeffFun L w (pbwZero L)
    simp only [pbwCoeffFun_add, pbwCoeffFun_neg, pbwCoeffFun_zero, neg_add_cancel]
  add_comm a b := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwAdd L a b) = pbwCoeffFun L w (pbwAdd L b a)
    simp only [pbwCoeffFun_add, add_comm]

@[implicit_reducible]
private def pbwModule (L : FreeLieStruct R d) :
    @Module R (PBWEnvAlg L) _ (pbwAddCommGroup L).toAddCommMonoid :=
  letI : AddCommGroup (PBWEnvAlg L) := pbwAddCommGroup L
  { smul := pbwSMul L
    one_smul := fun a => pbwEnvAlg_ext fun w => by
      change pbwCoeffFun L w (pbwSMul L 1 a) = pbwCoeffFun L w a
      simp only [pbwCoeffFun_smul, one_mul]
    mul_smul := fun r s a => pbwEnvAlg_ext fun w => by
      change pbwCoeffFun L w (pbwSMul L (r * s) a) =
        pbwCoeffFun L w (pbwSMul L r (pbwSMul L s a))
      simp only [pbwCoeffFun_smul, mul_assoc]
    smul_zero := fun r => pbwEnvAlg_ext fun w => by
      change pbwCoeffFun L w (pbwSMul L r (pbwZero L)) = pbwCoeffFun L w (pbwZero L)
      simp only [pbwCoeffFun_smul, pbwCoeffFun_zero, mul_zero]
    smul_add := fun r a b => pbwEnvAlg_ext fun w => by
      change pbwCoeffFun L w (pbwSMul L r (pbwAdd L a b)) =
        pbwCoeffFun L w (pbwAdd L (pbwSMul L r a) (pbwSMul L r b))
      simp only [pbwCoeffFun_smul, pbwCoeffFun_add, mul_add]
    add_smul := fun r s a => pbwEnvAlg_ext fun w => by
      change pbwCoeffFun L w (pbwSMul L (r + s) a) =
        pbwCoeffFun L w (pbwAdd L (pbwSMul L r a) (pbwSMul L s a))
      simp only [pbwCoeffFun_smul, pbwCoeffFun_add, add_mul]
    zero_smul := fun a => pbwEnvAlg_ext fun w => by
      change pbwCoeffFun L w (pbwSMul L 0 a) = pbwCoeffFun L w (pbwZero L)
      simp only [pbwCoeffFun_smul, pbwCoeffFun_zero, zero_mul] }

private def pbwOne (L : FreeLieStruct R d) : PBWEnvAlg L :=
  pbwMk L 0 (fun _ => 1)

/-- Canonical ordered-monomial basis vector `e_{i₁} ⋯ e_{i_k} ∈ PBWEnvAlg L` for
`w : PBWMonomial d`. -/
def pbwMonomialElem (L : FreeLieStruct R d) (w : PBWMonomial d) : PBWEnvAlg L :=
  pbwMk L w.val.length (fun u => if u.val = w then 1 else 0)

private theorem pbwCoeffFun_monomialElem (L : FreeLieStruct R d) (w w' : PBWMonomial d) :
    pbwCoeffFun L w' (pbwMonomialElem L w) = if w = w' then 1 else 0 := by
  change (if h : w'.val.length ≤ w.val.length then if w' = w then 1 else 0 else 0) =
    if w = w' then 1 else 0
  by_cases heq : w = w'
  · subst heq
    simp
  · have hne : w' ≠ w := Ne.symm heq
    simp only [heq, hne, ↓reduceIte]
    split_ifs <;> rfl

end Carrier

/-! ### 2. Generator action `rhoGen` and Lie commutator relation on `PBWEnvAlg L` -/

section GeneratorAction

variable {R : Type u} [CommRing R] {d : ℕ}

private theorem rhoGen_raw_coeff (L : FreeLieStruct R d) (x : Fin d) (r : RawPBW R d)
    {M : ℕ} (hrM : r.fst ≤ M) (z : PBWMonomial d) :
    pbwCoeffFun L z (pbwMk L (r.fst + 1) fun z' =>
        ∑ u : PBWMonomialLe d r.fst, r.snd u * rhoMon L r.fst x u z') =
      ∑ u : PBWMonomialLe d M,
        rawCoeff r u.val * coeffOfLe (rhoMon L M x u) z := by
  trans (∑ u : PBWMonomialLe d r.fst, r.snd u * coeffOfLe (rhoMon L r.fst x u) z)
  · rw [pbwCoeffFun_mk]
    split_ifs with hz
    · refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [coeffOfLe]
      simp only [hz, ↓reduceDIte]
    · symm
      refine Finset.sum_eq_zero fun u _ => ?_
      dsimp only [coeffOfLe]
      simp only [hz, ↓reduceDIte, mul_zero]
  · refine sum_le_congr hrM _ _ ?_ ?_
    · intro u
      rw [rhoMon_cast_le L hrM x u z]
      dsimp only [rawCoeff, coeffOfLe]
      have hu : u.val.val.length ≤ r.fst := u.property
      simp only [hu, ↓reduceDIte]
      rfl
    · intro u hu
      dsimp only [rawCoeff, coeffOfLe]
      simp only [hu, ↓reduceDIte, zero_mul]

private def rhoGen (L : FreeLieStruct R d) (x : Fin d) (a : PBWEnvAlg L) : PBWEnvAlg L :=
  Quotient.liftOn a
    (fun r => pbwMk L (r.fst + 1) fun z =>
      ∑ u : PBWMonomialLe d r.fst, r.snd u * rhoMon L r.fst x u z)
    (fun r₁ r₂ hr => pbwEnvAlg_ext fun z => by
      rw [rhoGen_raw_coeff L x r₁ (le_max_left r₁.fst r₂.fst) z,
        rhoGen_raw_coeff L x r₂ (le_max_right r₁.fst r₂.fst) z]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [congrFun hr u.val])

private theorem rhoGen_add (L : FreeLieStruct R d) (x : Fin d) (a b : PBWEnvAlg L) :
    rhoGen L x (pbwAdd L a b) = pbwAdd L (rhoGen L x a) (rhoGen L x b) := by
  induction a using Quotient.inductionOn with
  | h r₁ =>
    induction b using Quotient.inductionOn with
    | h r₂ =>
      apply pbwEnvAlg_ext
      intro z
      rw [pbwCoeffFun_add]
      let M := max r₁.fst r₂.fst
      change pbwCoeffFun L z (pbwMk L (M + 1) _) =
        pbwCoeffFun L z (pbwMk L (r₁.fst + 1) _) + pbwCoeffFun L z (pbwMk L (r₂.fst + 1) _)
      rw [rhoGen_raw_coeff L x r₁ (le_max_left _ _) z,
        rhoGen_raw_coeff L x r₂ (le_max_right _ _) z, pbwCoeffFun_mk, ← Finset.sum_add_distrib]
      split_ifs with hz
      · refine Finset.sum_congr rfl fun u _ => ?_
        have h1 : coeffOfLe (rhoMon L M x u) z = rhoMon L M x u ⟨z, hz⟩ := by
          dsimp only [coeffOfLe]
          simp only [hz, ↓reduceDIte]
        rw [h1, add_mul]
      · symm
        refine Finset.sum_eq_zero fun u _ => ?_
        have h1 : coeffOfLe (rhoMon L M x u) z = 0 := by
          dsimp only [coeffOfLe]
          simp only [hz, ↓reduceDIte]
        rw [h1, mul_zero, mul_zero, add_zero]

private theorem rhoGen_smul (L : FreeLieStruct R d) (x : Fin d) (c : R) (a : PBWEnvAlg L) :
    rhoGen L x (pbwSMul L c a) = pbwSMul L c (rhoGen L x a) := by
  induction a using Quotient.inductionOn with
  | h r =>
    apply pbwEnvAlg_ext
    intro z
    rw [pbwCoeffFun_smul]
    change pbwCoeffFun L z (pbwMk L (r.fst + 1) _) = c * pbwCoeffFun L z (pbwMk L (r.fst + 1) _)
    rw [pbwCoeffFun_mk, pbwCoeffFun_mk]
    split_ifs with hz
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    · simp

private theorem rhoGen_monomialElem (L : FreeLieStruct R d) (x : Fin d) (w : PBWMonomial d) :
    rhoGen L x (pbwMonomialElem L w) =
      pbwMk L (w.val.length + 1) (rhoMon L w.val.length x ⟨w, le_rfl⟩) := by
  apply pbwEnvAlg_ext
  intro z
  change pbwCoeffFun L z (pbwMk L (w.val.length + 1) _) = _
  rw [pbwCoeffFun_mk, pbwCoeffFun_mk]
  split_ifs with hz
  · rw [sum_eq_single ⟨w, le_rfl⟩]
    · simp only [↓reduceIte, one_mul]
    · intro u hu
      dsimp only at hu ⊢
      simp only [hu, ↓reduceIte, zero_mul]
  · rfl

section PBWInternal

private local instance instPBWAddCommGroupInternal (L : FreeLieStruct R d) :
    AddCommGroup (PBWEnvAlg L) :=
  pbwAddCommGroup L

private local instance instPBWModuleInternal (L : FreeLieStruct R d) :
    Module R (PBWEnvAlg L) :=
  pbwModule L

private theorem pbwCoeffFun_sum (L : FreeLieStruct R d) {ι : Type} (s : Finset ι)
    (g : ι → PBWEnvAlg L) (z : PBWMonomial d) :
    pbwCoeffFun L z (∑ i ∈ s, g i) = ∑ i ∈ s, pbwCoeffFun L z (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact pbwCoeffFun_zero L z
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (pbwCoeffFun_add L _ _ z).trans (congrArg (pbwCoeffFun L z (g a) + ·) ih)

private theorem pbwEnvAlg_eq_sum_monomial (L : FreeLieStruct R d) (N : ℕ)
    (f : PBWMonomialLe d N → R) :
    pbwMk L N f = ∑ w : PBWMonomialLe d N, f w • pbwMonomialElem L w.val := by
  apply pbwEnvAlg_ext
  intro z
  rw [pbwCoeffFun_mk, pbwCoeffFun_sum]
  have hterm : ∀ w : PBWMonomialLe d N,
      pbwCoeffFun L z (f w • pbwMonomialElem L w.val) = if w.val = z then f w else 0 := by
    intro w
    change pbwCoeffFun L z (pbwSMul L (f w) (pbwMonomialElem L w.val)) = _
    rw [pbwCoeffFun_smul, pbwCoeffFun_monomialElem]
    split_ifs <;> simp only [mul_one, mul_zero]
  simp_rw [hterm]
  split_ifs with hz
  · rw [sum_eq_single ⟨z, hz⟩]
    · simp only [↓reduceIte]
    · intro w hw
      dsimp only at hw
      simp only [hw, ↓reduceIte]
  · refine (Finset.sum_eq_zero fun w _ => ?_).symm
    have hne : w.val ≠ z := fun h => hz (h ▸ w.property)
    simp only [hne, ↓reduceIte]

/-- Shared bounded-degree `R`-linear lift out of `PBWEnvAlg L` (internal module instance). -/
private theorem pbwLiftRaw_sum {M : Type v} [AddCommMonoid M] [Module R M]
    (g : PBWMonomial d → M) (r : RawPBW R d) {N : ℕ} (hrN : r.fst ≤ N) :
    (∑ w : PBWMonomialLe d r.fst, r.snd w • g w.val) =
      ∑ w : PBWMonomialLe d N, rawCoeff r w.val • g w.val := by
  refine sum_le_congr hrN _ _ ?_ ?_
  · intro w
    dsimp only [rawCoeff, coeffOfLe]
    have hw : w.val.val.length ≤ r.fst := w.property
    simp only [hw, ↓reduceDIte]
    rfl
  · intro w hw
    dsimp only [rawCoeff, coeffOfLe]
    simp only [hw, ↓reduceDIte, zero_smul]

private def pbwLiftRaw (L : FreeLieStruct R d) {M : Type v} [AddCommMonoid M] [Module R M]
    (g : PBWMonomial d → M) (a : PBWEnvAlg L) : M :=
  Quotient.liftOn a
    (fun r => ∑ w : PBWMonomialLe d r.fst, r.snd w • g w.val)
    (fun r₁ r₂ hr => by
      rw [pbwLiftRaw_sum g r₁ (le_max_left r₁.fst r₂.fst),
        pbwLiftRaw_sum g r₂ (le_max_right r₁.fst r₂.fst)]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [congrFun hr w.val])

private theorem pbwLiftRaw_add (L : FreeLieStruct R d) {M : Type v} [AddCommMonoid M] [Module R M]
    (g : PBWMonomial d → M) (a b : PBWEnvAlg L) :
    pbwLiftRaw L g (pbwAdd L a b) = pbwLiftRaw L g a + pbwLiftRaw L g b := by
  induction a using Quotient.inductionOn with
  | h r₁ =>
    induction b using Quotient.inductionOn with
    | h r₂ =>
      let N := max r₁.fst r₂.fst
      change (∑ w : PBWMonomialLe d N, (rawCoeff r₁ w.val + rawCoeff r₂ w.val) • g w.val) =
        (∑ w : PBWMonomialLe d r₁.fst, r₁.snd w • g w.val) +
          ∑ w : PBWMonomialLe d r₂.fst, r₂.snd w • g w.val
      rw [pbwLiftRaw_sum g r₁ (le_max_left r₁.fst r₂.fst),
        pbwLiftRaw_sum g r₂ (le_max_right r₁.fst r₂.fst)]
      simp only [add_smul, Finset.sum_add_distrib]
      rfl

private theorem pbwLiftRaw_smul (L : FreeLieStruct R d) {M : Type v} [AddCommMonoid M]
    [Module R M] (g : PBWMonomial d → M) (c : R) (a : PBWEnvAlg L) :
    pbwLiftRaw L g (pbwSMul L c a) = c • pbwLiftRaw L g a := by
  induction a using Quotient.inductionOn with
  | h r =>
    change (∑ w : PBWMonomialLe d r.fst, (c * r.snd w) • g w.val) =
      c • ∑ w : PBWMonomialLe d r.fst, r.snd w • g w.val
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => mul_smul c (r.snd w) _

private theorem pbwLiftRaw_monomialElem (L : FreeLieStruct R d) {M : Type v} [AddCommMonoid M]
    [Module R M] (g : PBWMonomial d → M) (w : PBWMonomial d) :
    pbwLiftRaw L g (pbwMonomialElem L w) = g w := by
  change (∑ u : PBWMonomialLe d w.val.length, (if u.val = w then (1 : R) else 0) • g u.val) = g w
  rw [sum_eq_single ⟨w, le_rfl⟩]
  · simp only [↓reduceIte, one_smul]
  · intro u hu
    dsimp only at hu
    simp only [hu, ↓reduceIte, zero_smul]

private def rhoGenLin (L : FreeLieStruct R d) (x : Fin d) : PBWEnvAlg L →ₗ[R] PBWEnvAlg L where
  toFun := rhoGen L x
  map_add' := rhoGen_add L x
  map_smul' := rhoGen_smul L x

private theorem rhoGen_nil (L : FreeLieStruct R d) (x : Fin d) :
    rhoGen L x (pbwMonomialElem L (pbwNilMon d)) = pbwMonomialElem L (pbwSingleMon x) := by
  rw [rhoGen_monomialElem]
  apply pbwEnvAlg_ext
  intro z
  let u0 : PBWMonomialLe d 0 := ⟨pbwNilMon d, le_rfl⟩
  change coeffOfLe (rhoMon L 0 x u0) z = pbwCoeffFun L z (pbwMonomialElem L (pbwSingleMon x))
  rw [pbwCoeffFun_monomialElem, rhoMon_zero, coeffOfLe_basisVec 1 _ le_rfl]
  by_cases hz : z = pbwSingleMon x
  · subst hz
    simp only [↓reduceIte]
  · simp only [hz, Ne.symm hz, ↓reduceIte]

private theorem rhoGen_cons_le (L : FreeLieStruct R d) (x y : Fin d) (v : List (Fin d))
    (hyv : (y :: v).Pairwise (· ≤ ·)) (hxyv : (x :: y :: v).Pairwise (· ≤ ·)) :
    rhoGen L x (pbwMonomialElem L (⟨y :: v, hyv⟩ : PBWMonomial d)) =
      pbwMonomialElem L (⟨x :: y :: v, hxyv⟩ : PBWMonomial d) := by
  let wyv : PBWMonomial d := ⟨y :: v, hyv⟩
  let wxy : PBWMonomial d := ⟨x :: y :: v, hxyv⟩
  change rhoGen L x (pbwMonomialElem L wyv) = pbwMonomialElem L wxy
  rw [rhoGen_monomialElem]
  apply pbwEnvAlg_ext
  intro z
  have hlen : (y :: v).length ≤ v.length + 1 := by rw [List.length_cons]
  have hrm := rhoMon_succ_le L v.length x y v hlen hxyv
  change coeffOfLe (rhoMon L (v.length + 1) x ⟨wyv, hlen⟩) z =
    pbwCoeffFun L z (pbwMonomialElem L wxy)
  have hlen_wxy : wxy.val.length ≤ v.length + 2 := by
    dsimp only [wxy]
    rw [List.length_cons, List.length_cons]
  rw [hrm, pbwCoeffFun_monomialElem, coeffOfLe_basisVec (v.length + 2) wxy hlen_wxy]
  by_cases hz : z = wxy
  · subst hz
    simp only [↓reduceIte]
  · simp only [hz, Ne.symm hz, ↓reduceIte]

private theorem rhoGen_monomialElem_of_le (L : FreeLieStruct R d) (x : Fin d) (w : PBWMonomial d)
    (hxw : ∀ a ∈ w.val, x ≤ a) :
    rhoGen L x (pbwMonomialElem L w) =
      pbwMonomialElem L ⟨x :: w.val, List.pairwise_cons.mpr ⟨hxw, w.property⟩⟩ := by
  rcases w with ⟨wl, hwl⟩
  cases wl with
  | nil => exact rhoGen_nil L x
  | cons y rest => exact rhoGen_cons_le L x y rest hwl _

private theorem rhoGen_monomialElem_eq_sum (L : FreeLieStruct R d) (x : Fin d) (v : PBWMonomial d) :
    rhoGen L x (pbwMonomialElem L v) =
      ∑ u : PBWMonomialLe d (v.val.length + 1),
        rhoMon L v.val.length x ⟨v, le_rfl⟩ u • pbwMonomialElem L u.val := by
  rw [rhoGen_monomialElem]
  exact pbwEnvAlg_eq_sum_monomial L _ _

private theorem rhoGen_rhoGen_monomialElem (L : FreeLieStruct R d) (y x : Fin d)
    (v : PBWMonomial d) :
    rhoGen L y (rhoGen L x (pbwMonomialElem L v)) =
      ∑ u : PBWMonomialLe d (v.val.length + 1),
        rhoMon L v.val.length x ⟨v, le_rfl⟩ u • rhoGen L y (pbwMonomialElem L u.val) := by
  change rhoGenLin L y (rhoGen L x (pbwMonomialElem L v)) = _
  rw [rhoGen_monomialElem_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun u _ => map_smul (rhoGenLin L y) _ _

private theorem rhoGen_cons_gt (L : FreeLieStruct R d) (x y : Fin d) (v : List (Fin d))
    (hxy : y < x) (hyv : (y :: v).Pairwise (· ≤ ·)) :
    rhoGen L x (pbwMonomialElem L ⟨y :: v, hyv⟩) =
      rhoGen L y (rhoGen L x (pbwMonomialElem L ⟨v, (List.pairwise_cons.mp hyv).right⟩)) +
        ∑ m : Fin d, L.structConst x y m •
          rhoGen L m (pbwMonomialElem L ⟨v, (List.pairwise_cons.mp hyv).right⟩) := by
  have hv_pair : v.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hyv).right
  have hy_le : ∀ a ∈ v, y ≤ a := (List.pairwise_cons.mp hyv).left
  let wyv : PBWMonomial d := ⟨y :: v, hyv⟩
  let hv : PBWMonomial d := ⟨v, hv_pair⟩
  let t : PBWMonomialLe d (v.length + 1) → R := rhoMon L v.length x ⟨hv, le_rfl⟩
  have hryrx :
      rhoGen L y (rhoGen L x (pbwMonomialElem L hv)) =
        ∑ w : PBWMonomialLe d (v.length + 1), t w • rhoGen L y (pbwMonomialElem L w.val) :=
    rhoGen_rhoGen_monomialElem L y x hv
  apply pbwEnvAlg_ext
  intro z
  change pbwCoeffFun L z (rhoGen L x (pbwMonomialElem L wyv)) =
    pbwCoeffFun L z (pbwAdd L (rhoGen L y (rhoGen L x (pbwMonomialElem L hv)))
      (∑ m : Fin d, L.structConst x y m • rhoGen L m (pbwMonomialElem L hv)))
  rw [pbwCoeffFun_add, hryrx, pbwCoeffFun_sum, pbwCoeffFun_sum, rhoGen_monomialElem, pbwCoeffFun_mk]
  have hnxy : ¬ x ≤ y := not_le_of_gt hxy
  -- Compare coefficients inside degree `≤ v.length + 2` and above it separately.
  by_cases hz : z.val.length ≤ v.length + 2
  · have hz' : z.val.length ≤ wyv.val.length + 1 := by
      dsimp only [wyv]
      rw [List.length_cons]
      omega
    simp only [hz', ↓reduceDIte]
    have hylen : (y :: v).length ≤ v.length + 1 := by rw [List.length_cons]
    change rhoMon L (v.length + 1) x ⟨⟨y :: v, hyv⟩, hylen⟩ ⟨z, hz⟩ = _
    rw [rhoMon_succ_gt L v.length x y v hyv hylen hnxy ⟨z, hz⟩]
    dsimp only [straightenStep]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ => ?_)
      (Finset.sum_congr rfl fun m _ => ?_)
    · change _ = pbwCoeffFun L z (pbwSMul L (t w) (rhoGen L y (pbwMonomialElem L w.val)))
      rw [pbwCoeffFun_smul]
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
          rw [rhoGen_monomialElem_of_le L y w.val hhead]
          change basisVec (v.length + 2) wyw ⟨z, hz⟩ = pbwCoeffFun L z (pbwMonomialElem L wyw)
          rw [pbwCoeffFun_monomialElem]
          dsimp only [basisVec]
          by_cases hzeq : z = wyw
          · subst hzeq
            simp only [↓reduceIte]
          · simp only [hzeq, Ne.symm hzeq, ↓reduceIte]
    · change _ = pbwCoeffFun L z (pbwSMul L (L.structConst x y m)
        (rhoGen L m (pbwMonomialElem L hv)))
      rw [pbwCoeffFun_smul, rhoGen_monomialElem]
      rfl
  · have hz' : ¬ z.val.length ≤ wyv.val.length + 1 := by
      dsimp only [wyv]
      rw [List.length_cons]
      omega
    simp only [hz', ↓reduceDIte]
    symm
    rw [Finset.sum_eq_zero fun w _ => by
        change pbwCoeffFun L z (pbwSMul L (t w) (rhoGen L y (pbwMonomialElem L w.val))) = 0
        rw [pbwCoeffFun_smul, rhoGen_monomialElem, pbwCoeffFun_mk]
        have hw_prop := w.property
        have hlen : ¬ z.val.length ≤ w.val.val.length + 1 := by omega
        simp only [hlen, ↓reduceDIte, mul_zero],
      Finset.sum_eq_zero fun m _ => by
        change pbwCoeffFun L z (pbwSMul L (L.structConst x y m)
          (rhoGen L m (pbwMonomialElem L hv))) = 0
        rw [pbwCoeffFun_smul, rhoGen_monomialElem, pbwCoeffFun_mk]
        have hlen : ¬ z.val.length ≤ hv.val.length + 1 :=
          show ¬ z.val.length ≤ v.length + 1 from by omega
        simp only [hlen, ↓reduceDIte, mul_zero],
      add_zero]

/-- Double-sum cancellation in `PBWEnvAlg L` expressing the Jacobi identity for `(x, y, z)`. -/
private theorem pbw_jacobi_double_sum_eq_zero (L : FreeLieStruct R d) (x y z : Fin d)
    (f : Fin d → PBWEnvAlg L) :
    (∑ m : Fin d, L.structConst x z m • ∑ r : Fin d, L.structConst m y r • f r) +
      (∑ m : Fin d, L.structConst y z m • ∑ r : Fin d, L.structConst x m r • f r) -
      (∑ m : Fin d, L.structConst x y m • ∑ r : Fin d, L.structConst m z r • f r) = 0 := by
  have hdouble (c₁ : Fin d → R) (c₂ : Fin d → Fin d → R) :
      (∑ m : Fin d, c₁ m • ∑ r : Fin d, c₂ m r • f r) =
        ∑ r : Fin d, (∑ m : Fin d, c₁ m * c₂ m r) • f r := by
    trans (∑ m : Fin d, ∑ r : Fin d, (c₁ m * c₂ m r) • f r)
    · exact Finset.sum_congr rfl fun m _ =>
        (Finset.smul_sum ..).trans (Finset.sum_congr rfl fun r _ => smul_smul ..)
    · rw [Finset.sum_comm]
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

/-- Commutator `[rhoGen a, rhoGen z]` on `rhoGen b (pbwMonomialElem L hv)` during the Humphreys
degree induction (`z < a`, `z < b`, all letters of `v` are `≥ z`). -/
private theorem rhoGen_comm_on_rhoGen (L : FreeLieStruct R d) {n : ℕ} {z a b : Fin d}
    {v : List (Fin d)} (hv_pair : v.Pairwise (· ≤ ·)) (hz_le : ∀ c ∈ v, z ≤ c)
    (hv_len : v.length ≤ n) (hzb : z < b)
    (ih : ∀ (u : PBWMonomial d), u.val.length ≤ n → ∀ p q : Fin d,
      rhoGen L p (rhoGen L q (pbwMonomialElem L u)) -
        rhoGen L q (rhoGen L p (pbwMonomialElem L u)) =
        ∑ m : Fin d, L.structConst p q m • rhoGen L m (pbwMonomialElem L u))
    (hgt_le : ∀ (w : PBWMonomial d), (∀ c ∈ w.val, z ≤ c) →
      rhoGen L a (rhoGen L z (pbwMonomialElem L w)) -
        rhoGen L z (rhoGen L a (pbwMonomialElem L w)) =
        ∑ m : Fin d, L.structConst a z m • rhoGen L m (pbwMonomialElem L w)) :
    rhoGen L a (rhoGen L z (rhoGen L b (pbwMonomialElem L ⟨v, hv_pair⟩))) -
      rhoGen L z (rhoGen L a (rhoGen L b (pbwMonomialElem L ⟨v, hv_pair⟩))) =
      ∑ m : Fin d, L.structConst a z m •
        rhoGen L m (rhoGen L b (pbwMonomialElem L ⟨v, hv_pair⟩)) := by
  let hv : PBWMonomial d := ⟨v, hv_pair⟩
  let t : PBWMonomialLe d (v.length + 1) → R := rhoMon L v.length b ⟨hv, le_rfl⟩
  have hlin (f : PBWEnvAlg L →ₗ[R] PBWEnvAlg L) :
      f (rhoGen L b (pbwMonomialElem L hv)) =
        ∑ u : PBWMonomialLe d (v.length + 1), t u • f (pbwMonomialElem L u.val) := by
    rw [rhoGen_monomialElem_eq_sum L b hv, map_sum]
    exact Finset.sum_congr rfl fun u _ => LinearMap.map_smul f (t u) _
  have hcomp_apply (i j : Fin d) (c : PBWEnvAlg L) :
      rhoGen L i (rhoGen L j c) = ((rhoGenLin L i).comp (rhoGenLin L j)) c := rfl
  have hrg (i : Fin d) (c : PBWEnvAlg L) : rhoGen L i c = rhoGenLin L i c := rfl
  rw [hcomp_apply a z, hcomp_apply z a, hlin ((rhoGenLin L a).comp (rhoGenLin L z)),
    hlin ((rhoGenLin L z).comp (rhoGenLin L a))]
  have hrhs_rb :
      (∑ m : Fin d, L.structConst a z m • rhoGen L m (rhoGen L b (pbwMonomialElem L hv))) =
        ∑ u : PBWMonomialLe d (v.length + 1), ∑ m : Fin d,
          L.structConst a z m • (t u • rhoGen L m (pbwMonomialElem L u.val)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hrg m, hlin (rhoGenLin L m), Finset.smul_sum]
    rfl
  rw [hrhs_rb, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases htu : t u = 0
  · rw [htu, zero_smul, zero_smul, sub_self]
    exact (Finset.sum_eq_zero fun _ _ => by rw [zero_smul, smul_zero]).symm
  · rw [← smul_sub]
    have hterm :
        rhoGen L a (rhoGen L z (pbwMonomialElem L u.val)) -
          rhoGen L z (rhoGen L a (pbwMonomialElem L u.val)) =
          ∑ m : Fin d, L.structConst a z m • rhoGen L m (pbwMonomialElem L u.val) := by
      by_cases hu_le : u.val.val.length ≤ n
      · exact ih u.val hu_le a z
      · exact hgt_le u.val
          (rhoMon_support_all_le L (k := v.length) (le_of_lt hzb) hz_le hv_pair le_rfl u htu
            (by omega))
    rw [← hcomp_apply a z, ← hcomp_apply z a, hterm, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => smul_comm _ _ _

private theorem rhoGen_comm_monomial (L : FreeLieStruct R d) :
    ∀ (n : ℕ) (w : PBWMonomial d), w.val.length ≤ n →
      ∀ (x y : Fin d),
        rhoGen L x (rhoGen L y (pbwMonomialElem L w)) -
          rhoGen L y (rhoGen L x (pbwMonomialElem L w)) =
          ∑ m : Fin d, L.structConst x y m • rhoGen L m (pbwMonomialElem L w) := by
  have hof_gt (w : PBWMonomial d)
      (hgt : ∀ x y : Fin d, y < x →
        rhoGen L x (rhoGen L y (pbwMonomialElem L w)) -
          rhoGen L y (rhoGen L x (pbwMonomialElem L w)) =
          ∑ m : Fin d, L.structConst x y m • rhoGen L m (pbwMonomialElem L w))
      (x y : Fin d) :
      rhoGen L x (rhoGen L y (pbwMonomialElem L w)) -
        rhoGen L y (rhoGen L x (pbwMonomialElem L w)) =
        ∑ m : Fin d, L.structConst x y m • rhoGen L m (pbwMonomialElem L w) := by
    rcases lt_trichotomy y x with hlt | rfl | hlt
    · exact hgt x y hlt
    · rw [sub_self]
      exact (Finset.sum_eq_zero fun m _ => by rw [L.alt, zero_smul]).symm
    · have h := hgt y x hlt
      rw [← neg_sub, h, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← neg_smul, eq_neg_of_add_eq_zero_left (L.skew x y m)]
  have hgt_le (y : Fin d) (w : PBWMonomial d) (hyle : ∀ a ∈ w.val, y ≤ a)
      (x : Fin d) (hlt : y < x) :
      rhoGen L x (rhoGen L y (pbwMonomialElem L w)) -
        rhoGen L y (rhoGen L x (pbwMonomialElem L w)) =
        ∑ m : Fin d, L.structConst x y m • rhoGen L m (pbwMonomialElem L w) := by
    rw [rhoGen_monomialElem_of_le L y w hyle, rhoGen_cons_gt L x y w.val hlt _]
    have hw' : (⟨w.val, (List.pairwise_cons.mp
        (List.pairwise_cons.mpr ⟨hyle, w.property⟩)).right⟩ : PBWMonomial d) = w :=
      Subtype.ext rfl
    rw [hw', add_sub_cancel_left]
  -- Induct on the degree bound using `monomial_ind_le_or_gt`.
  have hmain := monomial_ind_le_or_gt
    (fun y w => ∀ x : Fin d, y < x →
      rhoGen L x (rhoGen L y (pbwMonomialElem L w)) -
        rhoGen L y (rhoGen L x (pbwMonomialElem L w)) =
        ∑ m : Fin d, L.structConst x y m • rhoGen L m (pbwMonomialElem L w))
    hgt_le
    (fun n y z v hwl hv_len hzy ih_gt x hxy => by
      have ih : ∀ (u : PBWMonomial d), u.val.length ≤ n → ∀ a b : Fin d,
          rhoGen L a (rhoGen L b (pbwMonomialElem L u)) -
            rhoGen L b (rhoGen L a (pbwMonomialElem L u)) =
            ∑ m : Fin d, L.structConst a b m • rhoGen L m (pbwMonomialElem L u) :=
        fun u hu => hof_gt u fun a b hba => ih_gt u hu b a hba
      have hv_pair : v.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hwl).right
      have hz_le : ∀ a ∈ v, z ≤ a := (List.pairwise_cons.mp hwl).left
      let hv : PBWMonomial d := ⟨v, hv_pair⟩
      have hzx : z < x := lt_trans hzy hxy
      have hrz_v : rhoGen L z (pbwMonomialElem L hv) = pbwMonomialElem L ⟨z :: v, hwl⟩ :=
        rhoGen_monomialElem_of_le L z hv hz_le
      -- Expand `rhoGen a (rhoGen b (z :: v))` by pulling `z` to the outside.
      have hlhs_step (a b : Fin d) (hza : z < a) (hzb : z < b) :
          rhoGen L a (rhoGen L b (pbwMonomialElem L ⟨z :: v, hwl⟩)) =
            rhoGen L z (rhoGen L a (rhoGen L b (pbwMonomialElem L hv))) +
              (∑ m : Fin d, L.structConst a z m • rhoGen L m (rhoGen L b (pbwMonomialElem L hv))) +
              (∑ m : Fin d, L.structConst b z m •
                rhoGen L a (rhoGen L m (pbwMonomialElem L hv))) := by
        have hra (c : PBWEnvAlg L) : rhoGen L a c = rhoGenLin L a c := rfl
        have hcomm := rhoGen_comm_on_rhoGen L hv_pair hz_le hv_len hzb ih
          (fun w hw => hgt_le z w hw a hza)
        rw [rhoGen_cons_gt L b z v hzb hwl, hra, LinearMap.map_add, map_sum, ← hra,
          eq_add_of_sub_eq' hcomm]
        exact congrArg (_ + ·) (Finset.sum_congr rfl fun m _ =>
          (LinearMap.map_smul (rhoGenLin L a) _ _).trans
            (congrArg (L.structConst b z m • ·) (hra _).symm))
      have hrhs :
          (∑ m : Fin d, L.structConst x y m • rhoGen L m (pbwMonomialElem L ⟨z :: v, hwl⟩)) =
            rhoGen L z (∑ m : Fin d, L.structConst x y m • rhoGen L m (pbwMonomialElem L hv)) +
              ∑ m : Fin d, L.structConst x y m •
                ∑ r : Fin d, L.structConst m z r • rhoGen L r (pbwMonomialElem L hv) := by
        have hrz (c : PBWEnvAlg L) : rhoGen L z c = rhoGenLin L z c := rfl
        rw [hrz, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [LinearMap.map_smul, ← hrz, ← smul_add, ← hrz_v]
        exact congrArg (L.structConst x y m • ·) (eq_add_of_sub_eq' (ih hv hv_len m z))
      have hdiff_sum (c : Fin d → R) (p q r : Fin d → PBWEnvAlg L) (h : ∀ m, p m - q m = r m) :
          (∑ m : Fin d, c m • p m) - (∑ m : Fin d, c m • q m) = ∑ m : Fin d, c m • r m := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ => by rw [← smul_sub, h m]
      have hdiff1 :
          rhoGen L z (rhoGen L x (rhoGen L y (pbwMonomialElem L hv))) -
            rhoGen L z (rhoGen L y (rhoGen L x (pbwMonomialElem L hv))) =
            rhoGen L z (∑ m : Fin d, L.structConst x y m • rhoGen L m (pbwMonomialElem L hv)) := by
        have hr (a : PBWEnvAlg L) : rhoGen L z a = rhoGenLin L z a := rfl
        rw [hr, hr, hr, ← LinearMap.map_sub, ih hv hv_len x y]
      -- Combine the leading `rhoGen z` commutator with the Jacobi double-sum cancellation.
      rw [hlhs_step x y hzx hzy, hlhs_step y x hzy hzx, hrhs]
      apply sub_eq_zero.mp
      have hrearr : ∀ (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : PBWEnvAlg L),
          (a₁ + b₁ + c₁) - (a₂ + c₂ + b₂) - (d₁ + d₂) =
            ((a₁ - a₂) - d₁) + ((b₁ - b₂) + (c₁ - c₂) - d₂) := fun _ _ _ _ _ _ _ _ => by abel
      rw [hrearr, hdiff1, sub_self, zero_add,
        hdiff_sum (L.structConst x z) _ _ _ (fun m => ih hv hv_len m y),
        hdiff_sum (L.structConst y z) _ _ _ (fun m => ih hv hv_len x m),
        pbw_jacobi_double_sum_eq_zero L x y z (fun r => rhoGen L r (pbwMonomialElem L hv))])
  intro n w hw
  exact hof_gt w fun x y hlt => hmain n w hw y x hlt

private theorem rhoGen_comm (L : FreeLieStruct R d) (x y : Fin d) (a : PBWEnvAlg L) :
    rhoGen L x (rhoGen L y a) - rhoGen L y (rhoGen L x a) =
      ∑ m : Fin d, L.structConst x y m • rhoGen L m a := by
  induction a using Quotient.inductionOn with
  | h r =>
    have ha : (⟦r⟧ : PBWEnvAlg L) =
        ∑ w : PBWMonomialLe d r.fst, r.snd w • pbwMonomialElem L w.val :=
      pbwEnvAlg_eq_sum_monomial L r.fst r.snd
    have hcomp (i j : Fin d) (c : PBWEnvAlg L) :
        rhoGen L i (rhoGen L j c) = ((rhoGenLin L i).comp (rhoGenLin L j)) c := rfl
    have hrg (i : Fin d) (c : PBWEnvAlg L) : rhoGen L i c = rhoGenLin L i c := rfl
    have hlin (f : PBWEnvAlg L →ₗ[R] PBWEnvAlg L) :
        f ⟦r⟧ = ∑ w : PBWMonomialLe d r.fst, r.snd w • f (pbwMonomialElem L w.val) := by
      rw [ha, map_sum]
      exact Finset.sum_congr rfl fun w _ => LinearMap.map_smul f (r.snd w) _
    rw [hcomp x y ⟦r⟧, hcomp y x ⟦r⟧, hlin ((rhoGenLin L x).comp (rhoGenLin L y)),
      hlin ((rhoGenLin L y).comp (rhoGenLin L x)), ← Finset.sum_sub_distrib]
    have hrhs : (∑ m : Fin d, L.structConst x y m • rhoGen L m ⟦r⟧) =
        ∑ w : PBWMonomialLe d r.fst, ∑ m : Fin d,
          L.structConst x y m • (r.snd w • rhoGen L m (pbwMonomialElem L w.val)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => by
        rw [hrg m ⟦r⟧, hlin (rhoGenLin L m), Finset.smul_sum]
        rfl
    rw [hrhs]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← smul_sub, ← hcomp x y, ← hcomp y x,
      rhoGen_comm_monomial L w.val.val.length w.val le_rfl x y, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => smul_comm _ _ _

/-! ### 3. Left multiplication `leftMul` and associative `Ring` / `Algebra R` instances -/

private def rhoWord (L : FreeLieStruct R d) (w : List (Fin d)) : PBWEnvAlg L →ₗ[R] PBWEnvAlg L :=
  w.foldr (fun x acc => (rhoGenLin L x).comp acc) LinearMap.id

private theorem rhoWord_cons (L : FreeLieStruct R d) (x : Fin d) (w : List (Fin d))
    (a : PBWEnvAlg L) :
    rhoWord L (x :: w) a = rhoGen L x (rhoWord L w a) :=
  rfl

private theorem pbwOne_eq_monomialElem_nil (L : FreeLieStruct R d) :
    pbwOne L = pbwMonomialElem L (pbwNilMon d) := by
  apply pbwEnvAlg_ext
  intro z
  rw [pbwCoeffFun_monomialElem]
  change (if h : z.val.length ≤ 0 then (1 : R) else 0) = if pbwNilMon d = z then 1 else 0
  by_cases hz : z = pbwNilMon d
  · subst hz
    have h0 : (pbwNilMon d).val.length ≤ 0 := le_rfl
    simp only [h0, ↓reduceDIte, ↓reduceIte]
  · have hpos : ¬ z.val.length ≤ 0 := fun h =>
      hz (Subtype.ext (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)))
    simp only [hpos, ↓reduceDIte, Ne.symm hz, ↓reduceIte]

private theorem rhoWord_one (L : FreeLieStruct R d) (w : PBWMonomial d) :
    rhoWord L w.val (pbwOne L) = pbwMonomialElem L w := by
  have haux : ∀ (wl : List (Fin d)) (hwl : wl.Pairwise (· ≤ ·)),
      rhoWord L wl (pbwOne L) = pbwMonomialElem L ⟨wl, hwl⟩ := by
    intro wl
    induction wl with
    | nil =>
      intro _
      exact pbwOne_eq_monomialElem_nil L
    | cons x tl ih =>
      intro hwl
      rw [rhoWord_cons, ih (List.pairwise_cons.mp hwl).right]
      exact rhoGen_monomialElem_of_le L x ⟨tl, (List.pairwise_cons.mp hwl).right⟩
        (List.pairwise_cons.mp hwl).left
  exact haux w.val w.property

private def leftMul (L : FreeLieStruct R d) (a : PBWEnvAlg L) : PBWEnvAlg L →ₗ[R] PBWEnvAlg L :=
  pbwLiftRaw L (fun w => rhoWord L w.val) a

private theorem leftMul_monomialElem (L : FreeLieStruct R d) (w : PBWMonomial d) :
    leftMul L (pbwMonomialElem L w) = rhoWord L w.val :=
  pbwLiftRaw_monomialElem L (fun u => rhoWord L u.val) w

private theorem leftMul_add (L : FreeLieStruct R d) (a b : PBWEnvAlg L) :
    leftMul L (pbwAdd L a b) = leftMul L a + leftMul L b :=
  pbwLiftRaw_add L (fun u => rhoWord L u.val) a b

private theorem leftMul_smul (L : FreeLieStruct R d) (c : R) (a : PBWEnvAlg L) :
    leftMul L (pbwSMul L c a) = c • leftMul L a :=
  pbwLiftRaw_smul L (fun u => rhoWord L u.val) c a

private theorem leftMul_zero (L : FreeLieStruct R d) : leftMul L (pbwZero L) = 0 := by
  change (∑ w : PBWMonomialLe d 0, (0 : R) • rhoWord L w.val.val) = 0
  simp only [zero_smul, Finset.sum_const_zero]

private def leftMulLin (L : FreeLieStruct R d) :
    PBWEnvAlg L →ₗ[R] (PBWEnvAlg L →ₗ[R] PBWEnvAlg L) where
  toFun := leftMul L
  map_add' := leftMul_add L
  map_smul' := leftMul_smul L

private theorem rhoGen_comp_leftMul_sum (L : FreeLieStruct R d) (y : Fin d) {N : ℕ}
    (c : PBWMonomialLe d N → R)
    (hstep : ∀ u : PBWMonomialLe d N, c u ≠ 0 →
      (rhoGenLin L y).comp (rhoWord L u.val.val) =
        leftMul L (rhoGen L y (pbwMonomialElem L u.val))) :
    (rhoGenLin L y).comp (leftMul L (∑ u : PBWMonomialLe d N, c u • pbwMonomialElem L u.val)) =
      leftMul L (rhoGen L y (∑ u : PBWMonomialLe d N, c u • pbwMonomialElem L u.val)) := by
  have hl : ∀ a : PBWEnvAlg L, leftMul L a = leftMulLin L a := fun _ => rfl
  have hr : ∀ a : PBWEnvAlg L, rhoGen L y a = rhoGenLin L y a := fun _ => rfl
  rw [hl, hl, hr, map_sum, map_sum, map_sum]
  have hcomp (g : PBWMonomialLe d N → PBWEnvAlg L →ₗ[R] PBWEnvAlg L) :
      (rhoGenLin L y).comp (∑ u : PBWMonomialLe d N, g u) =
        ∑ u : PBWMonomialLe d N, (rhoGenLin L y).comp (g u) := by
    ext a
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  rw [hcomp]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.comp_smul]
  by_cases hcu : c u = 0
  · rw [hcu, zero_smul, zero_smul]
  · refine congrArg (c u • ·) ?_
    rw [← hl, leftMul_monomialElem, ← hr, ← hl]
    exact hstep u hcu

private theorem rhoGen_comp_rhoWord (L : FreeLieStruct R d) :
    ∀ (n : ℕ) (w : PBWMonomial d), w.val.length ≤ n →
      ∀ (x : Fin d),
        (rhoGenLin L x).comp (rhoWord L w.val) = leftMul L (rhoGen L x (pbwMonomialElem L w)) := by
  have hle_case (x : Fin d) (w : PBWMonomial d) (hxw : ∀ a ∈ w.val, x ≤ a) :
      (rhoGenLin L x).comp (rhoWord L w.val) = leftMul L (rhoGen L x (pbwMonomialElem L w)) := by
    let wxw : PBWMonomial d := ⟨x :: w.val, List.pairwise_cons.mpr ⟨hxw, w.property⟩⟩
    rw [rhoGen_monomialElem_of_le L x w hxw]
    change (rhoGenLin L x).comp (rhoWord L w.val) = leftMul L (pbwMonomialElem L wxw)
    rw [leftMul_monomialElem]
    rfl
  exact monomial_ind_le_or_gt
    (fun x w => (rhoGenLin L x).comp (rhoWord L w.val) =
      leftMul L (rhoGen L x (pbwMonomialElem L w)))
    hle_case
    (fun n x y v hwl hv_len hyx ih => by
      have hv_pair : v.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hwl).right
      have hy_le : ∀ a ∈ v, y ≤ a := (List.pairwise_cons.mp hwl).left
      let hv : PBWMonomial d := ⟨v, hv_pair⟩
      have hl : ∀ a : PBWEnvAlg L, leftMul L a = leftMulLin L a := fun _ => rfl
      rw [rhoGen_cons_gt L x y v hyx hwl, hl, map_add, map_sum]
      have hcomm_comp :
          (rhoGenLin L x).comp (rhoWord L (y :: v)) =
            (rhoGenLin L y).comp ((rhoGenLin L x).comp (rhoWord L v)) +
              ∑ m : Fin d, L.structConst x y m • (rhoGenLin L m).comp (rhoWord L v) := by
        ext c
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply,
          LinearMap.smul_apply]
        change rhoGen L x (rhoGen L y (rhoWord L v c)) =
          rhoGen L y (rhoGen L x (rhoWord L v c)) +
            ∑ m : Fin d, L.structConst x y m • rhoGen L m (rhoWord L v c)
        exact eq_add_of_sub_eq' (rhoGen_comm L x y (rhoWord L v c))
      have hxv : (rhoGenLin L x).comp (rhoWord L v) =
          leftMul L (rhoGen L x (pbwMonomialElem L hv)) := ih hv hv_len x
      rw [hcomm_comp, hxv]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun m _ => by
        rw [map_smul, ← hl]
        exact congrArg (L.structConst x y m • ·) (ih hv hv_len m))
      rw [← hl, rhoGen_monomialElem_eq_sum L x hv]
      exact rhoGen_comp_leftMul_sum L y _ fun u htu => by
        by_cases hu_le : u.val.val.length ≤ n
        · exact ih u.val hu_le y
        · exact hle_case y u.val
            (rhoMon_support_all_le L (le_of_lt hyx) hy_le hv_pair le_rfl u htu (by omega)))

private theorem leftMul_comp_leftMul (L : FreeLieStruct R d) (a b : PBWEnvAlg L) :
    (leftMul L a).comp (leftMul L b) = leftMul L (leftMul L a b) := by
  have hgen : ∀ (x : Fin d) (c : PBWEnvAlg L),
      (rhoGenLin L x).comp (leftMul L c) = leftMul L (rhoGen L x c) := by
    intro x c
    induction c using Quotient.inductionOn with
    | h r =>
      have hc : (⟦r⟧ : PBWEnvAlg L) =
          ∑ w : PBWMonomialLe d r.fst, r.snd w • pbwMonomialElem L w.val :=
        pbwEnvAlg_eq_sum_monomial L r.fst r.snd
      rw [hc]
      exact rhoGen_comp_leftMul_sum L x r.snd fun w _ =>
        rhoGen_comp_rhoWord L w.val.val.length w.val le_rfl x
  have hword : ∀ (u : List (Fin d)) (c : PBWEnvAlg L),
      (rhoWord L u).comp (leftMul L c) = leftMul L (rhoWord L u c) := by
    intro u
    induction u with
    | nil =>
      intro _
      rfl
    | cons x tl ih =>
      intro c
      change ((rhoGenLin L x).comp (rhoWord L tl)).comp (leftMul L c) =
        leftMul L (rhoGen L x (rhoWord L tl c))
      rw [LinearMap.comp_assoc, ih c, hgen]
  -- Reduce to monomials `a = ∑ r_w • e_w` by linearity of `leftMul`.
  induction a using Quotient.inductionOn with
  | h r =>
    have ha : (⟦r⟧ : PBWEnvAlg L) =
        ∑ w : PBWMonomialLe d r.fst, r.snd w • pbwMonomialElem L w.val :=
      pbwEnvAlg_eq_sum_monomial L r.fst r.snd
    have hl : ∀ x : PBWEnvAlg L, leftMul L x = leftMulLin L x := fun _ => rfl
    rw [ha, hl, hl, hl, map_sum]
    have hsum_comp :
        (∑ w : PBWMonomialLe d r.fst,
            leftMulLin L (r.snd w • pbwMonomialElem L w.val)).comp (leftMulLin L b) =
          ∑ w : PBWMonomialLe d r.fst,
            (leftMulLin L (r.snd w • pbwMonomialElem L w.val)).comp (leftMulLin L b) := by
      ext z
      simp only [LinearMap.comp_apply, LinearMap.sum_apply]
    rw [hsum_comp, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [map_smul, LinearMap.smul_comp, LinearMap.smul_apply]
    refine congrArg (r.snd w • ·) ?_
    rw [← hl, ← hl, leftMul_monomialElem]
    exact hword w.val.val b

private def pbwMul (L : FreeLieStruct R d) (a b : PBWEnvAlg L) : PBWEnvAlg L :=
  leftMul L a b

private theorem pbwMul_one (L : FreeLieStruct R d) (a : PBWEnvAlg L) :
    pbwMul L a (pbwOne L) = a := by
  induction a using Quotient.inductionOn with
  | h r =>
    change (∑ w : PBWMonomialLe d r.fst, r.snd w • rhoWord L w.val.val) (pbwOne L) = ⟦r⟧
    rw [LinearMap.sum_apply]
    simp_rw [LinearMap.smul_apply, rhoWord_one]
    exact (pbwEnvAlg_eq_sum_monomial L r.fst r.snd).symm

private theorem one_pbwMul (L : FreeLieStruct R d) (a : PBWEnvAlg L) :
    pbwMul L (pbwOne L) a = a := by
  rw [pbwMul, pbwOne_eq_monomialElem_nil L, leftMul_monomialElem]
  rfl

private theorem pbwMul_assoc (L : FreeLieStruct R d) (a b c : PBWEnvAlg L) :
    pbwMul L (pbwMul L a b) c = pbwMul L a (pbwMul L b c) := by
  change leftMul L (leftMul L a b) c = (leftMul L a).comp (leftMul L b) c
  rw [leftMul_comp_leftMul]

private theorem pbwMul_zero_left (L : FreeLieStruct R d) (a : PBWEnvAlg L) :
    pbwMul L (pbwZero L) a = pbwZero L := by
  change leftMul L (pbwZero L) a = 0
  rw [leftMul_zero]
  rfl

private theorem pbwMul_zero_right (L : FreeLieStruct R d) (a : PBWEnvAlg L) :
    pbwMul L a (pbwZero L) = pbwZero L :=
  (leftMul L a).map_zero

private theorem pbwMul_add_right (L : FreeLieStruct R d) (a b c : PBWEnvAlg L) :
    pbwMul L a (pbwAdd L b c) = pbwAdd L (pbwMul L a b) (pbwMul L a c) :=
  (leftMul L a).map_add b c

private theorem pbwMul_add_left (L : FreeLieStruct R d) (a b c : PBWEnvAlg L) :
    pbwMul L (pbwAdd L a b) c = pbwAdd L (pbwMul L a c) (pbwMul L b c) := by
  change leftMul L (pbwAdd L a b) c = leftMul L a c + leftMul L b c
  rw [leftMul_add]
  rfl

private theorem pbwMul_smul_left (L : FreeLieStruct R d) (r : R) (a b : PBWEnvAlg L) :
    pbwMul L (pbwSMul L r a) b = pbwSMul L r (pbwMul L a b) := by
  change leftMul L (pbwSMul L r a) b = r • leftMul L a b
  rw [leftMul_smul]
  rfl

private theorem pbwMul_smul_right (L : FreeLieStruct R d) (r : R) (a b : PBWEnvAlg L) :
    pbwMul L a (pbwSMul L r b) = pbwSMul L r (pbwMul L a b) :=
  (leftMul L a).map_smul r b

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
    pbwGen L i * a = rhoGen L i a := by
  have hmul (x y : PBWEnvAlg L) : x * y = leftMul L x y := rfl
  rw [hmul, pbwGen_eq_monomialElem, leftMul_monomialElem]
  rfl

/-- Ordered-product representation `pbwMonomialElem L w = (w.val.map (pbwGen L)).prod`. -/
theorem pbwMonomialElem_eq_list_prod (L : FreeLieStruct R d) (w : PBWMonomial d) :
    pbwMonomialElem L w = (w.val.map (pbwGen L)).prod := by
  have haux : ∀ (wl : List (Fin d)) (hwl : wl.Pairwise (· ≤ ·)),
      pbwMonomialElem L ⟨wl, hwl⟩ = (wl.map (pbwGen L)).prod := by
    intro wl
    induction wl with
    | nil =>
      intro _
      exact (pbwOne_eq_monomialElem_nil L).symm
    | cons x tl ih =>
      intro hwl
      rw [List.map_cons, List.prod_cons, ← ih (List.pairwise_cons.mp hwl).right,
        pbwGen_mul_eq_rhoGen]
      exact (rhoGen_monomialElem_of_le L x ⟨tl, (List.pairwise_cons.mp hwl).right⟩
        (List.pairwise_cons.mp hwl).left).symm
  exact haux w.val w.property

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

/-- Degree bound and leading-term support for multiplying a PBW monomial on the left by a standard
generator `pbwGen L x`. -/
theorem pbwCoeff_pbwGen_mul_monomialElem_ne_zero (L : FreeLieStruct R d) (x : Fin d)
    (v z : PBWMonomial d) (hz : pbwCoeff L z (pbwGen L x * pbwMonomialElem L v) ≠ 0) :
    z.val.length ≤ v.val.length + 1 ∧
      (z.val.length = v.val.length + 1 → ∀ a ∈ z.val, a = x ∨ a ∈ v.val) := by
  rw [pbwGen_mul_eq_rhoGen, rhoGen_monomialElem] at hz
  change pbwCoeffFun L z (pbwMk L (v.val.length + 1) (rhoMon L v.val.length x ⟨v, le_rfl⟩)) ≠ 0
    at hz
  rw [pbwCoeffFun_mk] at hz
  split_ifs at hz with hlen
  · exact rhoMon_support L v.val.length x ⟨v, le_rfl⟩ ⟨z, hlen⟩ hz
  · exact absurd rfl hz

/-- Lie-bracket compatibility of `pbwEmbed L` over every commutative ring `R`. -/
theorem pbwEmbed_lieBracketVec (L : FreeLieStruct R d) (u v : Fin d → R) :
    pbwEmbed L (lieBracketVec L u v) =
      pbwEmbed L u * pbwEmbed L v - pbwEmbed L v * pbwEmbed L u := by
  -- First establish the commutator relation on standard generators `pbwGen L i`.
  have hgen_comm (i j : Fin d) :
      pbwGen L i * pbwGen L j - pbwGen L j * pbwGen L i =
        ∑ m : Fin d, L.structConst i j m • pbwGen L m := by
    have h1 := rhoGen_comm L i j (1 : PBWEnvAlg L)
    have h2 : ∀ k : Fin d, rhoGen L k (1 : PBWEnvAlg L) = pbwGen L k := fun k => by
      rw [← pbwGen_mul_eq_rhoGen, mul_one]
    have h3 : rhoGen L i (rhoGen L j (1 : PBWEnvAlg L)) = pbwGen L i * pbwGen L j := by
      rw [h2 j, ← pbwGen_mul_eq_rhoGen]
    have h4 : rhoGen L j (rhoGen L i (1 : PBWEnvAlg L)) = pbwGen L j * pbwGen L i := by
      rw [h2 i, ← pbwGen_mul_eq_rhoGen]
    rw [h3, h4] at h1
    simpa only [h2] using h1
  have hembed (x : Fin d → R) : pbwEmbed L x = ∑ i : Fin d, x i • pbwGen L i := by
    rw [pbwEmbed_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pbwGen_eq_monomialElem]
  -- Expand both products by bilinearity and pair `(i, j)` commutators.
  rw [hembed (lieBracketVec L u v), hembed u, hembed v, Finset.sum_mul, Finset.sum_mul]
  have hprod (a b : Fin d → R) :
      (∑ i : Fin d, (a i • pbwGen L i) * ∑ j : Fin d, b j • pbwGen L j) =
        ∑ i : Fin d, ∑ j : Fin d, (a i * b j) • (pbwGen L i * pbwGen L j) :=
    Finset.sum_congr rfl fun i _ =>
      (Finset.mul_sum ..).trans (Finset.sum_congr rfl fun j _ => by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul])
  rw [hprod u v, hprod v u]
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
    dsimp only [lieBracketVec]
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_smul ..
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- Unconditional all-`CommRing` PBW injectivity of `pbwEmbed L` (including `ZMod 1`, `ZMod 2`,
and `ZMod 4`). -/
theorem pbwEmbed_injective (L : FreeLieStruct R d) : Function.Injective (pbwEmbed L) :=
  fun _ _ hxy => by
    funext i
    have hi := congrArg (pbwCoeff L (pbwSingleMon i)) hxy
    simpa only [pbwCoeff_pbwEmbed] using hi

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
            change rawCoeff r u.val ≠ 0
            dsimp only [rawCoeff, coeffOfLe]
            simp only [u.property, ↓reduceDIte]
            exact hu
          · intro hw
            dsimp only [rawCoeff, coeffOfLe] at hw
            by_cases hlen : w.val.length ≤ r.fst
            · simp only [hlen, ↓reduceDIte] at hw
              exact ⟨⟨w, hlen⟩, hw, rfl⟩
            · simp only [hlen, ↓reduceDIte] at hw
              exact absurd rfl hw })
    (fun _ _ hr => Finsupp.ext fun w => congrFun hr w)

private def pbwOfFinsupp (L : FreeLieStruct R d) (g : PBWMonomial d →₀ R) : PBWEnvAlg L :=
  let N := g.support.sup fun w => w.val.length
  pbwMk L N fun w => g.toFun w.val

private theorem pbwToFinsupp_apply [DecidableEq R] (L : FreeLieStruct R d) (a : PBWEnvAlg L)
    (w : PBWMonomial d) :
    pbwToFinsupp L a w = pbwCoeff L w a := by
  induction a using Quotient.inductionOn with
  | h r => rfl

private theorem pbwToFinsupp_add [DecidableEq R] (L : FreeLieStruct R d) (a b : PBWEnvAlg L) :
    pbwToFinsupp L (a + b) = pbwToFinsupp L a + pbwToFinsupp L b := by
  ext w
  rw [add_apply, pbwToFinsupp_apply, pbwToFinsupp_apply, pbwToFinsupp_apply, map_add]

private theorem pbwToFinsupp_smul [DecidableEq R] (L : FreeLieStruct R d) (c : R)
    (a : PBWEnvAlg L) :
    pbwToFinsupp L (c • a) = c • pbwToFinsupp L a := by
  ext w
  rw [smul_apply, pbwToFinsupp_apply, pbwToFinsupp_apply, map_smul]

private theorem pbwOfFinsupp_toFinsupp [DecidableEq R] (L : FreeLieStruct R d) (a : PBWEnvAlg L) :
    pbwOfFinsupp L (pbwToFinsupp L a) = a := by
  refine PBWEnvAlg.ext fun w => ?_
  change pbwCoeffFun L w (pbwOfFinsupp L (pbwToFinsupp L a)) = pbwCoeff L w a
  dsimp only [pbwOfFinsupp]
  rw [pbwCoeffFun_mk]
  by_cases hw : pbwCoeff L w a = 0
  · split_ifs
    · change pbwToFinsupp L a w = pbwCoeff L w a
      exact pbwToFinsupp_apply L a w
    · exact hw.symm
  · have hmem : w ∈ (pbwToFinsupp L a).support :=
      Finsupp.mem_support_iff.mpr ((pbwToFinsupp_apply L a w).symm ▸ hw)
    have hle : w.val.length ≤ (pbwToFinsupp L a).support.sup fun u => u.val.length :=
      Finset.le_sup (f := fun u : PBWMonomial d => u.val.length) hmem
    simp only [hle, ↓reduceDIte]
    exact pbwToFinsupp_apply L a w

private theorem pbwToFinsupp_ofFinsupp [DecidableEq R] (L : FreeLieStruct R d)
    (g : PBWMonomial d →₀ R) :
    pbwToFinsupp L (pbwOfFinsupp L g) = g := by
  ext w
  rw [pbwToFinsupp_apply]
  change pbwCoeffFun L w (pbwOfFinsupp L g) = g w
  dsimp only [pbwOfFinsupp]
  rw [pbwCoeffFun_mk]
  by_cases hw : g w = 0
  · split_ifs
    · rfl
    · exact hw.symm
  · have hmem : w ∈ g.support := Finsupp.mem_support_iff.mpr hw
    have hle : w.val.length ≤ g.support.sup fun u => u.val.length :=
      Finset.le_sup (f := fun u : PBWMonomial d => u.val.length) hmem
    simp only [hle, ↓reduceDIte]
    rfl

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
