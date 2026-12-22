/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import Mathlib.Algebra.Lie.Subalgebra

import CslibFrontier.Foundations.Algebra.PoincareBirkhoffWittAndGrassmannPlucker
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Lie.Classical

/-!
# Client Tests and Axiom Audits for `Foundations.Algebra.PoincareBirkhoffWittAndGrassmannPlucker`

Strictly computable (`0 noncomputable`), zero-`Real`, and zero-`Complex`
(`assert_not_exists Real`, `assert_not_exists Complex`) binder-free witnesses exercising every
public theorem across both pillars (including `UniversalEnvelopingAlgebra` bridged to Mathlib's
`LieAlgebra.SpecialLinear.sl (Fin 2) (ZMod 4)` and `(ZMod 2)`, `ZMod 3`, `d = 0`, `k = 0`,
`k = 3 > n = 2`, and `G(3, 5)` strictly beyond Klein's `G(2, 4)`), plus reduced-axiom
`#guard_msgs` `#print axioms` guards.
-/

set_option linter.privateModule false

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Algebra.PoincareBirkhoffWittAndGrassmannPlucker

open scoped BigOperators Matrix
open Cslib.Algebra.PBWAndGrassmannPlucker

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ### 1. PBW concrete witnesses over `ZMod 2`, `ZMod 4`, and Mathlib `sl_2` -/

/-- Binder-free witness exercising all 5 conjuncts of `lieBracketVec_lie_axioms` on
`sl2LieStruct (ZMod 4)` with explicit nonzero vectors. -/
example :
    let L := sl2LieStruct (ZMod 4)
    let u : Fin 3 → ZMod 4 := ![1, 2, 0]
    let v : Fin 3 → ZMod 4 := ![0, 1, 3]
    let w : Fin 3 → ZMod 4 := ![1, 0, 1]
    lieBracketVec L ((3 : ZMod 4) • u + v) w =
        (3 : ZMod 4) • lieBracketVec L u w + lieBracketVec L v w ∧
      lieBracketVec L u ((3 : ZMod 4) • v + w) =
        (3 : ZMod 4) • lieBracketVec L u v + lieBracketVec L u w ∧
      lieBracketVec L u u = 0 ∧
      lieBracketVec L v u = -lieBracketVec L u v ∧
      lieBracketVec L u (lieBracketVec L v w) + lieBracketVec L v (lieBracketVec L w u) +
        lieBracketVec L w (lieBracketVec L u v) = 0 := by
  have hL := lieBracketVec_lie_axioms (sl2LieStruct (ZMod 4))
  exact ⟨hL.linear_left 3 _ _ _, hL.linear_right 3 _ _ _, hL.alt _, hL.skew _ _, hL.jacobi _ _ _⟩

/-- Binder-free witness exercising the split PBW embedding, ordered-product, Kronecker-duality,
and injectivity theorems on `sl2LieStruct (ZMod 4)` and `sl2LieStruct (ZMod 2)`. -/
example :
    let L := sl2LieStruct (ZMod 4)
    let w02 : PBWMonomial 3 := ⟨[(0 : Fin 3), 2], by decide⟩
    let w1 : PBWMonomial 3 := pbwSingleMon 1
    pbwEmbed L (lieBracketVec L ![1, 0, 0] ![0, 0, 1]) =
        pbwEmbed L ![1, 0, 0] * pbwEmbed L ![0, 0, 1] -
          pbwEmbed L ![0, 0, 1] * pbwEmbed L ![1, 0, 0] ∧
      Function.Injective (pbwEmbed L) ∧
      Function.Injective (pbwEmbed (sl2LieStruct (ZMod 2))) ∧
      pbwGen L 1 = pbwMonomialElem L w1 ∧
      pbwMonomialElem L w02 = (w02.val.map (pbwGen L)).prod ∧
      pbwCoeff L w1 (pbwMonomialElem L w02) = 0 ∧
      pbwCoeff L w1 (pbwEmbed L ![2, 3, 1]) = 3 ∧
      ((∀ z : PBWMonomial 3, pbwCoeff L z (pbwGen L 0) = pbwCoeff L z (pbwGen L 2)) ↔
        pbwGen L 0 = pbwGen L 2) := by
  refine ⟨pbwEmbed_lieBracketVec _ _ _, pbwEmbed_injective _, pbwEmbed_injective _,
    pbwGen_eq_monomialElem _ 1, pbwMonomialElem_eq_list_prod _ _, ?_, ?_,
    ⟨PBWEnvAlg.ext, fun h _ => by rw [h]⟩⟩
  · let w02 : PBWMonomial 3 := ⟨[(0 : Fin 3), 2], by decide⟩
    change pbwCoeff (sl2LieStruct (ZMod 4)) (pbwSingleMon 1)
      (pbwMonomialElem (sl2LieStruct (ZMod 4)) w02) = 0
    rw [pbwCoeff_pbwMonomialElem]
    have hne : w02 ≠ pbwSingleMon 1 := fun h => by
      have := congrArg (fun z : PBWMonomial 3 => z.val) h
      simp [w02, pbwSingleMon] at this
    simp [hne]
  · exact pbwCoeff_pbwEmbed _ ![2, 3, 1] 1

/-- Computable `2 × 2` matrix representation of `sl_2(ZMod 4)` into
`Matrix (Fin 2) (Fin 2) (ZMod 4)` exercising `pbwLift_pbwEmbed` and `pbwEnvAlg_universal` (`∃!`). -/
private def sl2RepZMod4 : (Fin 3 → ZMod 4) →ₗ[ZMod 4] Matrix (Fin 2) (Fin 2) (ZMod 4) where
  toFun u := !![u 1, u 0; u 2, -u 1]
  map_add' u v := by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' r u := by ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem sl2RepZMod4_bracket (u v : Fin 3 → ZMod 4) :
    sl2RepZMod4 (lieBracketVec (sl2LieStruct (ZMod 4)) u v) =
      sl2RepZMod4 u * sl2RepZMod4 v - sl2RepZMod4 v * sl2RepZMod4 u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [sl2RepZMod4, lieBracketVec, Fin.sum_univ_three]; ring)

/-- Binder-free witness exercising `pbwLift_pbwEmbed`, `pbwEnvAlg_universal` (`∃!`), computable
`pbwBasis` (with `pbwBasis_apply` and `pbwBasis_repr_apply`), `pbwMonomialElem_linearIndependent`,
`pbwMonomialElem_span_top`, and `exists_pbwBasis`. -/
example :
    (∀ u : Fin 3 → ZMod 4,
      pbwLift (sl2LieStruct (ZMod 4)) sl2RepZMod4 sl2RepZMod4_bracket
        (pbwEmbed (sl2LieStruct (ZMod 4)) u) = sl2RepZMod4 u) ∧
    (∃! F : PBWEnvAlg (sl2LieStruct (ZMod 4)) →ₐ[ZMod 4] Matrix (Fin 2) (Fin 2) (ZMod 4),
      ∀ u : Fin 3 → ZMod 4, F (pbwEmbed (sl2LieStruct (ZMod 4)) u) = sl2RepZMod4 u) ∧
    pbwBasis (heisenbergLieStruct (ZMod 2)) (pbwSingleMon 2) =
      pbwMonomialElem (heisenbergLieStruct (ZMod 2)) (pbwSingleMon 2) ∧
    (pbwBasis (heisenbergLieStruct (ZMod 2))).repr
        (pbwGen (heisenbergLieStruct (ZMod 2)) 2) (pbwSingleMon 2) = 1 ∧
    LinearIndependent (ZMod 2) (pbwMonomialElem (heisenbergLieStruct (ZMod 2))) ∧
    Submodule.span (ZMod 2) (Set.range (pbwMonomialElem (heisenbergLieStruct (ZMod 2)))) = ⊤ ∧
    (∃ B : Module.Basis (PBWMonomial 3) (ZMod 2) (PBWEnvAlg (heisenbergLieStruct (ZMod 2))),
      (∀ w, B w = pbwMonomialElem (heisenbergLieStruct (ZMod 2)) w) ∧
      ∀ a w, B.repr a w = pbwCoeff (heisenbergLieStruct (ZMod 2)) w a) := by
  refine ⟨pbwLift_pbwEmbed _ _ _,
    pbwEnvAlg_universal (sl2LieStruct (ZMod 4)) sl2RepZMod4 sl2RepZMod4_bracket,
    pbwBasis_apply _ _, ?_,
    pbwMonomialElem_linearIndependent _, pbwMonomialElem_span_top _, exists_pbwBasis _⟩
  rw [pbwBasis_repr_apply, pbwGen_eq_monomialElem, pbwCoeff_pbwMonomialElem]
  simp

/-- Computable linear equivalence between Mathlib's `LieAlgebra.SpecialLinear.sl (Fin 2) R`
and `Fin 3 → R` in the Chevalley basis `(e, h, f)`. -/
private def sl2LinearEquiv (R : Type) [CommRing R] :
    LieAlgebra.SpecialLinear.sl (Fin 2) R ≃ₗ[R] (Fin 3 → R) where
  toFun M := ![M.val 0 1, M.val 0 0, M.val 1 0]
  invFun u := ⟨!![u 1, u 0; u 2, -u 1], by
    simp [LieAlgebra.SpecialLinear.sl, Matrix.trace, Fin.sum_univ_two]⟩
  map_add' M N := by funext i; fin_cases i <;> rfl
  map_smul' r M := by funext i; fin_cases i <;> rfl
  left_inv M := by
    apply Subtype.ext
    have htr : M.val 0 0 + M.val 1 1 = 0 := by
      simpa [LieAlgebra.SpecialLinear.sl, Matrix.trace, Fin.sum_univ_two] using M.property
    have h11 : M.val 1 1 = -M.val 0 0 := eq_neg_of_add_eq_zero_right htr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h11]
  right_inv u := by funext i; fin_cases i <;> rfl

/-- Binder-free witness exercising the Mathlib `UniversalEnvelopingAlgebra` bridge on
`LieAlgebra.SpecialLinear.sl (Fin 2) (ZMod 4)` and `LieAlgebra.SpecialLinear.sl (Fin 2) (ZMod 2)`.
-/
example :
    let e4 := sl2LinearEquiv (ZMod 4)
    let e2 := sl2LinearEquiv (ZMod 2)
    let E4 : LieAlgebra.SpecialLinear.sl (Fin 2) (ZMod 4) := e4.symm ![1, 0, 0]
    let F4 : LieAlgebra.SpecialLinear.sl (Fin 2) (ZMod 4) := e4.symm ![0, 0, 1]
    let w02 : PBWMonomial 3 := ⟨[(0 : Fin 3), 2], by decide⟩
    lieBracketVec (FreeLieStruct.ofLinearEquiv e4) (e4 E4) (e4 F4) = e4 ⁅E4, F4⁆ ∧
      universalEnvelopingEquivPBW e4 (UniversalEnvelopingAlgebra.ι (ZMod 4) E4) =
        pbwEmbed (FreeLieStruct.ofLinearEquiv e4) (e4 E4) ∧
      (universalEnvelopingEquivPBW e4).symm
          (pbwEmbed (FreeLieStruct.ofLinearEquiv e4) ![1, 0, 0]) =
        UniversalEnvelopingAlgebra.ι (ZMod 4) E4 ∧
      universalEnvelopingEquivPBW e4 (universalEnvelopingPBWMonomial e4 w02) =
        pbwMonomialElem (FreeLieStruct.ofLinearEquiv e4) w02 ∧
      Function.Injective (UniversalEnvelopingAlgebra.ι (ZMod 4)
          (L := LieAlgebra.SpecialLinear.sl (Fin 2) (ZMod 4))) ∧
      Function.Injective (UniversalEnvelopingAlgebra.ι (ZMod 2)
          (L := LieAlgebra.SpecialLinear.sl (Fin 2) (ZMod 2))) ∧
      universalEnvelopingPBWBasis e4 w02 = universalEnvelopingPBWMonomial e4 w02 ∧
      LinearIndependent (ZMod 4) (universalEnvelopingPBWMonomial e4) ∧
      Submodule.span (ZMod 4) (Set.range (universalEnvelopingPBWMonomial e4)) = ⊤ ∧
      (∃ B : Module.Basis (PBWMonomial 3) (ZMod 2)
          (UniversalEnvelopingAlgebra (ZMod 2) (LieAlgebra.SpecialLinear.sl (Fin 2) (ZMod 2))),
        ∀ w, B w = universalEnvelopingPBWMonomial e2 w) :=
  ⟨lieBracketVec_ofLinearEquiv _ _ _,
    universalEnvelopingEquivPBW_ι _ _,
    universalEnvelopingEquivPBW_symm_pbwEmbed _ _,
    universalEnvelopingEquivPBW_pbwMonomial _ _,
    universalEnvelopingAlgebra_ι_injective (sl2LinearEquiv (ZMod 4)),
    universalEnvelopingAlgebra_ι_injective_of_basis
      (Module.Basis.ofEquivFun (sl2LinearEquiv (ZMod 2))),
    universalEnvelopingPBWBasis_apply _ _,
    universalEnvelopingPBWMonomial_linearIndependent _,
    universalEnvelopingPBWMonomial_span_top _,
    exists_universalEnvelopingPBWBasis _⟩

/-- Binder-free witness exercising filtered/graded PBW ranks (including `d = 0` and `p = q = 0`),
unconditionally discharged filtration membership `e * f ∈ U_{≤ 2}` and `[e, f] = h ∈ U_{≤ 1}`
(with `h ≠ 0`), Heisenberg relations/center, `sl_2(ZMod 4)` Chevalley relations, integral Casimir
centrality, and torsion non-vanishing `(2 : ZMod 4) • z ≠ 0`. -/
example :
    let L := sl2LieStruct (ZMod 4)
    let e := pbwGen L 0
    let h := pbwGen L 1
    let f := pbwGen L 2
    let x := pbwGen (heisenbergLieStruct (ZMod 4)) 0
    let y := pbwGen (heisenbergLieStruct (ZMod 4)) 1
    let z := pbwGen (heisenbergLieStruct (ZMod 4)) 2
    Fintype.card (PBWMonomialLe 3 2) = 10 ∧
      Fintype.card (PBWMonomialDeg 3 2) = 6 ∧
      Fintype.card (PBWMonomialDeg 0 0) = 1 ∧
      Fintype.card (PBWMonomialDeg 0 2) = 0 ∧
      Fintype.card (PBWMonomialLe 0 2) = 1 ∧
      (∀ (v : pbwFilteredSubmod L 2) (w : PBWMonomialLe 3 2),
        pbwFilteredEquiv L 2 v w = pbwCoeff L w.val v.val) ∧
      (∀ (v : pbwFilteredSubmod L 3) (w : PBWMonomialDeg 3 3),
        pbwGradedSuccEquiv L 2 (Submodule.Quotient.mk v) w = pbwCoeff L w.val v.val) ∧
      e * f ∈ pbwFilteredSubmod L 2 ∧
      e * f - f * e ∈ pbwFilteredSubmod L 1 ∧
      e * f - f * e ≠ 0 ∧
      (1 : PBWEnvAlg L) * 1 - 1 * 1 ∈ pbwFilteredSubmod L 0 ∧
      x * y - y * x = z ∧
      z * (x * y) = (x * y) * z ∧
      h * e - e * h = 2 • e ∧
      h * f - f * h = -(2 • f) ∧
      e * f - f * e = h ∧
      sl2IntegralCasimir (ZMod 4) * (e * f) = (e * f) * sl2IntegralCasimir (ZMod 4) ∧
      (2 : ZMod 4) • z ≠ 0 := by
  have he1 : pbwGen (sl2LieStruct (ZMod 4)) 0 ∈ pbwFilteredSubmod (sl2LieStruct (ZMod 4)) 1 :=
    pbwGen_mem_pbwFilteredSubmod _ 0
  have hf1 : pbwGen (sl2LieStruct (ZMod 4)) 2 ∈ pbwFilteredSubmod (sl2LieStruct (ZMod 4)) 1 :=
    pbwGen_mem_pbwFilteredSubmod _ 2
  have h10 : (1 : PBWEnvAlg (sl2LieStruct (ZMod 4))) ∈
      pbwFilteredSubmod (sl2LieStruct (ZMod 4)) 0 := by
    rw [mem_pbwFilteredSubmod_iff]
    intro w hw
    let w0 : PBWMonomial 3 := ⟨[], List.Pairwise.nil⟩
    have h1 : (1 : PBWEnvAlg (sl2LieStruct (ZMod 4))) =
        pbwMonomialElem (sl2LieStruct (ZMod 4)) w0 := by
      rw [pbwMonomialElem_eq_list_prod]; rfl
    rw [h1, pbwCoeff_pbwMonomialElem]
    have hne : w0 ≠ w := fun h => by
      rw [← h] at hw; simp [w0] at hw
    simp [hne]
  have hne_h : pbwGen (sl2LieStruct (ZMod 4)) 0 * pbwGen (sl2LieStruct (ZMod 4)) 2 -
      pbwGen (sl2LieStruct (ZMod 4)) 2 * pbwGen (sl2LieStruct (ZMod 4)) 0 ≠ 0 := by
    rw [sl2_pbw_ef]
    intro h0
    have hc := congrArg (pbwCoeff (sl2LieStruct (ZMod 4)) (pbwSingleMon 1)) h0
    rw [pbwGen_eq_monomialElem, pbwCoeff_pbwMonomialElem, map_zero] at hc
    simp only [↓reduceIte] at hc
    exact absurd hc (by decide)
  have h2z4 : (2 : ZMod 4) • pbwGen (heisenbergLieStruct (ZMod 4)) 2 ≠ 0 := by
    intro h0
    have hc := congrArg (pbwCoeff (heisenbergLieStruct (ZMod 4)) (pbwSingleMon 2)) h0
    rw [map_smul, map_zero, pbwGen_eq_monomialElem, pbwCoeff_pbwMonomialElem] at hc
    simp only [↓reduceIte, smul_eq_mul, mul_one] at hc
    exact absurd hc (by decide)
  exact ⟨by rw [card_pbwMonomialLe]; decide,
    by rw [card_pbwMonomialDeg]; decide,
    by rw [card_pbwMonomialDeg]; decide,
    by rw [card_pbwMonomialDeg]; decide,
    by rw [card_pbwMonomialLe]; decide,
    fun v w => pbwFilteredEquiv_apply _ _ v w,
    fun v w => pbwGradedSuccEquiv_mk_apply _ _ v w,
    pbwFilteredSubmod_mul_mem he1 hf1,
    pbwFilteredSubmod_comm_mem he1 hf1,
    hne_h,
    pbwFilteredSubmod_comm_mem h10 h10,
    heisenberg_pbw_comm (ZMod 4),
    heisenberg_pbw_center (ZMod 4) _,
    sl2_pbw_he (ZMod 4),
    sl2_pbw_hf (ZMod 4),
    sl2_pbw_ef (ZMod 4),
    sl2IntegralCasimir_comm (ZMod 4) _,
    h2z4⟩

/-! ### 2. Odd alternating determinants, Sylvester–Plücker, Grassmann–Plücker, `GL_k`, & Klein -/

private def testA2 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j => if i = j then 0 else 1

private def testA4 : Matrix (Fin 3) (Fin 3) (ZMod 4) :=
  Matrix.of fun i j => if i < j then 1 else if j < i then -1 else 0

private def testM4 : Matrix (Fin 2) (Fin 4) (ZMod 4) :=
  !![1, 2, 0, 3; 0, 1, 2, 1]

private def testAlpha4 : Fin 1 → Fin 4 := ![0]

private def testBeta4 : Fin 3 → Fin 4 := ![1, 2, 3]

/-- Binder-free witness exercising `altMatrix_odd_det_eq_zero` over `ZMod 2` and `ZMod 4`,
the split `plueckerAltEval` theorems on both `G(2, 4)` and `k = 3 > n = 2`,
`plueckerMinorVec_mul` in the `k = 3 > n = 2` regime, and `sylvester_pluecker_exchange`. -/
example :
    testA2.det = 0 ∧
      testA4.det = 0 ∧
      Fintype.card (PlueckerIdx 4 2) = 6 ∧
      Fintype.card (PlueckerIdx 2 3) = 0 ∧
      (∀ I : PlueckerIdx 4 2, plueckerAltEval (plueckerMinorVec testM4) I.val =
        plueckerMinorVec testM4 I) ∧
      plueckerAltEval (fun _ : PlueckerIdx 2 3 => (0 : ZMod 4)) ![0, 1, 0] = 0 ∧
      plueckerAltEval (plueckerMinorVec testM4) ((![3, 1] : Fin 2 → Fin 4) ∘ Equiv.swap 0 1) =
        ((Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤˣ) : ZMod 4) *
          plueckerAltEval (plueckerMinorVec testM4) ![3, 1] ∧
      plueckerAltEval (plueckerMinorVec testM4) ![3, 1] = (testM4.submatrix id ![3, 1]).det ∧
      plueckerMinorVec
          ((1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) * (0 : Matrix (Fin 3) (Fin 2) (ZMod 4))) =
        (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)).det •
          plueckerMinorVec (0 : Matrix (Fin 3) (Fin 2) (ZMod 4)) ∧
      (∑ t : Fin 3, (-1 : ZMod 4) ^ t.val *
          plueckerAltEval (plueckerMinorVec testM4) (Fin.snoc testAlpha4 (testBeta4 t)) *
          plueckerAltEval (plueckerMinorVec testM4) (testBeta4 ∘ t.succAbove) = 0) ∧
      SatisfiesSylvesterPluecker (plueckerMinorVec testM4) ∧
      SatisfiesSylvesterPluecker (plueckerMinorVec (0 : Matrix (Fin 0) (Fin 3) (ZMod 4))) := by
  have hA2_skew : testA2ᵀ = -testA2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hA4_skew : testA4ᵀ = -testA4 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hnotinj23 : ¬ Function.Injective (![0, 1, 0] : Fin 3 → Fin 2) := fun hinj => by
    have h02 : (0 : Fin 3) = 2 := hinj (by decide)
    exact absurd h02 (by decide)
  exact ⟨altMatrix_odd_det_eq_zero (m := 1) hA2_skew (fun i => by simp [testA2]),
    altMatrix_odd_det_eq_zero (m := 1) hA4_skew (fun i => by simp [testA4]),
    by rw [card_plueckerIdx]; decide,
    by rw [card_plueckerIdx]; decide,
    fun I => plueckerAltEval_sorted _ I,
    plueckerAltEval_of_not_injective _ hnotinj23,
    plueckerAltEval_comp_perm _ _ _,
    plueckerAltEval_plueckerMinorVec _ _,
    plueckerMinorVec_mul _ _,
    sylvester_pluecker_exchange testM4 1 rfl testAlpha4 testBeta4,
    sylvester_pluecker_exchange testM4,
    sylvester_pluecker_exchange (0 : Matrix (Fin 0) (Fin 3) (ZMod 4))⟩

/-- Binder-free witness exercising `grassmann_pluecker_decomposable_iff`, `plueckerMinorVec_mul`,
`grassmann_pluecker_gl_unique` (`∃!`), `plueckerPair4_val`, `klein_quadric_g24_minor_identity`,
and `klein_quadric_g24_decomposable_iff` across `ZMod 2`, `ZMod 3`, and `ZMod 4`. -/
example :
    let i01 := plueckerPair4 0 1 (by decide)
    let i02 := plueckerPair4 0 2 (by decide)
    let i13 := plueckerPair4 1 3 (by decide)
    let i23 := plueckerPair4 2 3 (by decide)
    let pBad : PlueckerIdx 4 2 → ZMod 2 := fun I => if I = i01 ∨ I = i23 then 1 else 0
    let pGood : PlueckerIdx 4 2 → ZMod 2 :=
      fun I => if I = i01 ∨ I = i02 ∨ I = i13 ∨ I = i23 then 1 else 0
    let M₁ : Matrix (Fin 2) (Fin 4) (ZMod 3) := !![1, 0, 1, 2; 0, 1, 2, 1]
    let G : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; 0, 2]
    let M₂ : Matrix (Fin 2) (Fin 4) (ZMod 3) := G * M₁
    ((IsPlueckerDecomposable pBad ↔ SatisfiesSingleSwapPluecker pBad) ∧
      (SatisfiesSingleSwapPluecker pBad ↔ SatisfiesSylvesterPluecker pBad)) ∧
      ¬ IsPlueckerDecomposable pBad ∧
      ¬ SatisfiesSingleSwapPluecker pBad ∧
      ¬ SatisfiesSylvesterPluecker pBad ∧
      IsPlueckerDecomposable pGood ∧
      SatisfiesSingleSwapPluecker pGood ∧
      SatisfiesSylvesterPluecker pGood ∧
      plueckerMinorVec (G * M₁) = G.det • plueckerMinorVec M₁ ∧
      (∃! H : Matrix (Fin 2) (Fin 2) (ZMod 3), M₂ = H * M₁ ∧ IsUnit H ∧ H.det = 2) ∧
      (∀ (i j : Fin 4) (hij : i < j), (plueckerPair4 i j hij).val = ![i, j]) ∧
      (let M₀ : Matrix (Fin 2) (Fin 4) (ZMod 4) := !![1, 2, 3, 1; 2, 1, 0, 3]
       kleinQuadric (plueckerMinorVec M₀) = 0) ∧
      (IsPlueckerDecomposable pGood ↔ kleinQuadric pGood = 0) := by
  let i01 := plueckerPair4 0 1 (by decide)
  let i02 := plueckerPair4 0 2 (by decide)
  let i13 := plueckerPair4 1 3 (by decide)
  let i23 := plueckerPair4 2 3 (by decide)
  let pBad : PlueckerIdx 4 2 → ZMod 2 := fun I => if I = i01 ∨ I = i23 then 1 else 0
  let pGood : PlueckerIdx 4 2 → ZMod 2 :=
    fun I => if I = i01 ∨ I = i02 ∨ I = i13 ∨ I = i23 then 1 else 0
  have hpBad : pBad ≠ 0 := by
    intro h0
    have h1 := congrFun h0 i01
    simp [pBad] at h1
  have hpGood : pGood ≠ 0 := by
    intro h0
    have h1 := congrFun h0 i01
    simp [pGood] at h1
  let M₀ : Matrix (Fin 2) (Fin 4) (ZMod 4) := !![1, 2, 3, 1; 2, 1, 0, 3]
  have hklein_bad := klein_quadric_g24_decomposable_iff hpBad
  have hklein_good := klein_quadric_g24_decomposable_iff hpGood
  obtain ⟨hgp_bad, hss_bad⟩ := grassmann_pluecker_decomposable_iff hpBad
  obtain ⟨hgp_good, hss_good⟩ := grassmann_pluecker_decomposable_iff hpGood
  have hbad_quad : kleinQuadric pBad ≠ 0 := by decide
  have hgood_quad : kleinQuadric pGood = 0 := by decide
  have hnot_dec : ¬ IsPlueckerDecomposable pBad := fun h => hbad_quad (hklein_bad.mp h)
  have hnot_ss : ¬ SatisfiesSingleSwapPluecker pBad := fun h => hnot_dec (hgp_bad.mpr h)
  have hnot_sylv : ¬ SatisfiesSylvesterPluecker pBad := fun h => hnot_ss (hss_bad.mpr h)
  have hgood_dec : IsPlueckerDecomposable pGood := hklein_good.mpr hgood_quad
  have hgood_ss : SatisfiesSingleSwapPluecker pGood := hgp_good.mp hgood_dec
  have hgood_sylv : SatisfiesSylvesterPluecker pGood := hss_good.mp hgood_ss
  let M₁ : Matrix (Fin 2) (Fin 4) (ZMod 3) := !![1, 0, 1, 2; 0, 1, 2, 1]
  let G : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; 0, 2]
  have hM₁_ne : plueckerMinorVec M₁ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 i01
    simp [plueckerMinorVec, i01, M₁, Matrix.det_fin_two] at h1
  have hGdet : G.det = 2 := by simp [G, Matrix.det_fin_two]
  have hcov : plueckerMinorVec (G * M₁) = G.det • plueckerMinorVec M₁ := plueckerMinorVec_mul G M₁
  have hprop : plueckerMinorVec (G * M₁) = (2 : ZMod 3) • plueckerMinorVec M₁ := by
    rw [hcov, hGdet]
  exact ⟨⟨hgp_bad, hss_bad⟩, hnot_dec, hnot_ss, hnot_sylv, hgood_dec, hgood_ss, hgood_sylv,
    hcov, grassmann_pluecker_gl_unique hM₁_ne (by decide) hprop,
    plueckerPair4_val, klein_quadric_g24_minor_identity M₀, hklein_good⟩

/-- Higher-Grassmannian `k = 3`, `G(3, 5)` witness over `ZMod 2` exercising
`grassmann_pluecker_decomposable_iff` strictly beyond Klein's single `G(2, 4)` quadric:
both a genuinely decomposable `pGood35` and an indecomposable `pBad35`. -/
example :
    let i012 : PlueckerIdx 5 3 := ⟨![0, 1, 2], by decide⟩
    let i034 : PlueckerIdx 5 3 := ⟨![0, 3, 4], by decide⟩
    let M35 : Matrix (Fin 3) (Fin 5) (ZMod 2) :=
      !![1, 0, 0, 1, 0; 0, 1, 0, 0, 1; 0, 0, 1, 1, 1]
    let pGood35 : PlueckerIdx 5 3 → ZMod 2 := plueckerMinorVec M35
    let pBad35 : PlueckerIdx 5 3 → ZMod 2 := fun I => if I = i012 ∨ I = i034 then 1 else 0
    Fintype.card (PlueckerIdx 5 3) = 10 ∧
      SatisfiesSingleSwapPluecker pGood35 ∧
      SatisfiesSylvesterPluecker pGood35 ∧
      ¬ SatisfiesSingleSwapPluecker pBad35 ∧
      ¬ IsPlueckerDecomposable pBad35 := by
  let i012 : PlueckerIdx 5 3 := ⟨![0, 1, 2], by decide⟩
  let i034 : PlueckerIdx 5 3 := ⟨![0, 3, 4], by decide⟩
  let M35 : Matrix (Fin 3) (Fin 5) (ZMod 2) :=
    !![1, 0, 0, 1, 0; 0, 1, 0, 0, 1; 0, 0, 1, 1, 1]
  let pGood35 : PlueckerIdx 5 3 → ZMod 2 := plueckerMinorVec M35
  let pBad35 : PlueckerIdx 5 3 → ZMod 2 := fun I => if I = i012 ∨ I = i034 then 1 else 0
  have hpGood : pGood35 ≠ 0 := by
    intro h0
    have h1 := congrFun h0 i012
    have hsub : M35.submatrix id i012.val = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    simp [pGood35, plueckerMinorVec, hsub] at h1
  have hpBad : pBad35 ≠ 0 := by
    intro h0
    have h1 := congrFun h0 i012
    simp [pBad35] at h1
  have hsylv_good : SatisfiesSylvesterPluecker pGood35 := sylvester_pluecker_exchange M35
  have hss_good : SatisfiesSingleSwapPluecker pGood35 :=
    (grassmann_pluecker_decomposable_iff hpGood).right.mpr hsylv_good
  have hnot_ss_bad : ¬ SatisfiesSingleSwapPluecker pBad35 := by
    intro hss
    have h := hss 2 rfl i012 i034 (1 : Fin 3)
    dsimp only at h
    let α : Fin 2 → Fin 5 := i012.val ∘ (1 : Fin 3).succAbove
    let β : Fin 4 → Fin 5 := Fin.cons (i012.val 1) i034.val
    change ∑ t : Fin 4,
      (-1 : ZMod 2) ^ t.val * plueckerAltEval pBad35 (Fin.snoc α (β t)) *
        plueckerAltEval pBad35 (β ∘ t.succAbove) = 0 at h
    rw [Fin.sum_univ_four] at h
    have ht0 : Fin.snoc (α := fun _ => Fin 5) α (β 0) =
        i012.val ∘ Equiv.swap (1 : Fin 3) 2 := by
      funext j; fin_cases j <;> decide
    have hb0 : β ∘ (0 : Fin 4).succAbove = i034.val := by
      funext j; fin_cases j <;> rfl
    have hni1 : ¬ Function.Injective (Fin.snoc (α := fun _ => Fin 5) α (β 1)) := fun hinj => by
      have h02 : (0 : Fin 3) = 2 := hinj (by decide)
      exact absurd h02 (by decide)
    have h2 : plueckerAltEval pBad35 (Fin.snoc (α := fun _ => Fin 5) α (β 2)) = 0 := by
      let i023 : PlueckerIdx 5 3 := ⟨![0, 2, 3], by decide⟩
      have harg : Fin.snoc (α := fun _ => Fin 5) α (β 2) = i023.val := by
        funext j; fin_cases j <;> decide
      rw [harg, plueckerAltEval_sorted]
      decide
    have h3 : plueckerAltEval pBad35 (Fin.snoc (α := fun _ => Fin 5) α (β 3)) = 0 := by
      let i024 : PlueckerIdx 5 3 := ⟨![0, 2, 4], by decide⟩
      have harg : Fin.snoc (α := fun _ => Fin 5) α (β 3) = i024.val := by
        funext j; fin_cases j <;> decide
      rw [harg, plueckerAltEval_sorted]
      decide
    rw [ht0, hb0, plueckerAltEval_comp_perm, plueckerAltEval_sorted, plueckerAltEval_sorted,
      plueckerAltEval_of_not_injective _ hni1, h2, h3,
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)] at h
    simp [pBad35] at h
  exact ⟨by rw [card_plueckerIdx]; decide, hss_good, hsylv_good, hnot_ss_bad,
    fun hdec => hnot_ss_bad ((grassmann_pluecker_decomposable_iff hpBad).left.mp hdec)⟩

/-! ### 3. Reduced-axiom `#print axioms` guards -/

/-- info: 'Cslib.Algebra.PBWAndGrassmannPlucker.PBWMonomial' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algebra.PBWAndGrassmannPlucker.PBWMonomial

/--
info: 'Cslib.Algebra.PBWAndGrassmannPlucker.instDecidableEqPBWMonomial'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algebra.PBWAndGrassmannPlucker.instDecidableEqPBWMonomial

/-- info: 'Cslib.Algebra.PBWAndGrassmannPlucker.PBWMonomialDeg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algebra.PBWAndGrassmannPlucker.PBWMonomialDeg

/-- info: 'Cslib.Algebra.PBWAndGrassmannPlucker.PBWMonomialLe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algebra.PBWAndGrassmannPlucker.PBWMonomialLe

/--
info: 'Cslib.Algebra.PBWAndGrassmannPlucker.pbwSingleMon' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algebra.PBWAndGrassmannPlucker.pbwSingleMon

/--
info: 'Cslib.Algebra.PBWAndGrassmannPlucker.universalEnvelopingPBWMonomial'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algebra.PBWAndGrassmannPlucker.universalEnvelopingPBWMonomial

/-- info: 'Cslib.Algebra.PBWAndGrassmannPlucker.IsLieBracket' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algebra.PBWAndGrassmannPlucker.IsLieBracket

end CslibFrontierTests.Foundations.Algebra.PoincareBirkhoffWittAndGrassmannPlucker
