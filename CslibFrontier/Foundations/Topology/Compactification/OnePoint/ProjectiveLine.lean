/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib `Topology/Compactification/OnePoint/ProjectiveLine.lean`)

public import CslibFrontier.Init
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup

/-!
# Möbius maps act sharply 3-transitively on the extended line

Mathlib lets `GL(2, K)` act on the extended line `OnePoint K` of a field by Möbius maps
(`OnePoint.instGLAction`, with `OnePoint.smul_some_eq_ite`), and `PGL(2, K)` act on the
projectivization `Projectivization K (Fin 2 → K)`. It proves that the linear automorphisms, `GL`
and `SL` act 2-transitively on a projectivization, but has no multiple-transitivity instance for
`PGL(2, K)`, no 3-transitivity and no triviality of stabilizers.
Here `PGL(2, K)` acts on `OnePoint K` (`Cslib.ForMathlib.OnePoint.instPGLAction`), by transferring
its action on the projectivization along `OnePoint.equivProjectivization` as Mathlib does for
`GL(2, K)`; the class of `g` acts as `g` (`Cslib.ForMathlib.OnePoint.pgl_mk_smul`). The action is
**sharply 3-transitive**:

* the instance `IsMultiplyPretransitive PGL(2, K) (OnePoint K) 3`: any three distinct points are
  the image of `∞, 0, 1`;
* `Cslib.ForMathlib.OnePoint.fixingSubgroup_range_eq_bot`: a Möbius map fixing three distinct
  points is the identity;
* `Cslib.ForMathlib.OnePoint.fixingSubgroup_range_eq_bot_iff`: when `K` has an element other than
  `0` and `1`, three points have a trivial joint stabilizer **iff they are distinct**. Over the
  field with two elements, the extended line has three points and two of them already have a
  trivial joint stabilizer.

In the language of `CslibFrontier.Foundations.GroupTheory.Calibration.Basic`, three distinct
standards identify a Möbius instrument: this is the three-standard calibration of a
one-port reflectometer (`Cslib.Electrical.Reflectometer`).

## References

The facts are classical; the proofs here are original. The frame sending `∞, 0, 1` to three
distinct points `a, b, c` has columns `[c, b] a` and `[a, c] b` in homogeneous coordinates,
where `[u, v] = u₀ v₁ - u₁ v₀`.
-/

public section

open Matrix Matrix.ProjGenLinGroup MulAction Projectivization

open scoped MatrixGroups LinearAlgebra.Projectivization Pointwise

namespace Cslib.ForMathlib.OnePoint

open _root_.OnePoint

variable {K : Type*} [Field K]

/-- Homogeneous coordinates of a point of the extended line: `[1 : 0]` for `∞`, `[t : 1]` for
`t`. -/
private def vec (p : OnePoint K) : Fin 2 → K :=
  p.elim ![1, 0] fun t => ![t, 1]

private theorem vec_ne_zero (p : OnePoint K) : vec p ≠ 0 := by
  cases p <;> simp [vec]

/-- The bracket `[u, v] = u₀ v₁ - u₁ v₀` of homogeneous coordinates. -/
private def bracket (u v : Fin 2 → K) : K := u 0 * v 1 - u 1 * v 0

private theorem bracket_ne_zero {p q : OnePoint K} (h : p ≠ q) : bracket (vec p) (vec q) ≠ 0 := by
  cases p <;> cases q <;> simp_all [vec, bracket, sub_eq_zero]

/-- The points `∞, 0, 1` of the extended line. -/
private def std : Fin 3 → OnePoint K := ![∞, ((0 : K) : OnePoint K), ((1 : K) : OnePoint K)]

private theorem std_injective : Function.Injective (std (K := K)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [std]

variable [DecidableEq K]

/-- `PGL(2, K)` acts on the extended line `OnePoint K` by Möbius maps: its action on the
projectivization `Projectivization K (Fin 2 → K)`, transferred along
`OnePoint.equivProjectivization`, as Mathlib does for `GL(2, K)` (`OnePoint.instGLAction`). -/
instance instPGLAction : MulAction PGL(2, K) (OnePoint K) :=
  (equivProjectivization K).mulAction PGL(2, K)

/-- The identification with the projectivization is equivariant for `PGL(2, K)`. -/
theorem equivProjectivization_pgl_smul (g : PGL(2, K)) (x : OnePoint K) :
    equivProjectivization K (g • x) = g • equivProjectivization K x := by
  rw [Equiv.smul_def, Equiv.apply_symm_apply]

/-- The class of `g` in `PGL(2, K)` acts as `g` (`Projectivization.PGL.mk_smul_mk`). -/
@[simp]
theorem pgl_mk_smul (g : GL (Fin 2) K) (x : OnePoint K) :
    (ProjGenLinGroup.mk g : PGL(2, K)) • x = g • x := by
  apply (equivProjectivization K).injective
  rw [equivProjectivization_pgl_smul, equivProjectivization_smul]
  induction equivProjectivization K x using Projectivization.ind with | h v hv =>
  rw [PGL.mk_smul_mk, smul_mk]

private theorem equivProjectivization_eq (p : OnePoint K) :
    equivProjectivization K p = mk K (vec p) (vec_ne_zero p) := by
  cases p <;> rfl

/-- If `g` sends the homogeneous coordinates of `p` to a nonzero multiple of those of `q`, then
`g • p = q`. -/
private theorem smul_eq_of_smul_vec {g : GL (Fin 2) K} {p q : OnePoint K} {γ : K} (hγ : γ ≠ 0)
    (h : g • vec p = γ • vec q) : g • p = q := by
  apply (equivProjectivization K).injective
  rw [equivProjectivization_smul, equivProjectivization_eq, equivProjectivization_eq, smul_mk,
    mk_eq_mk_iff]
  exact ⟨Units.mk0 γ hγ, by simp [h, Units.smul_def]⟩

/-- The frame of three distinct points `a, b, c`: an element of `GL(2, K)` sending `∞, 0, 1` to
them. -/
private theorem exists_gl_smul_eq {a b c : OnePoint K} (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) : ∃ g : GL (Fin 2) K,
      g • (∞ : OnePoint K) = a ∧ g • ((0 : K) : OnePoint K) = b ∧
        g • ((1 : K) : OnePoint K) = c := by
  set α := bracket (vec c) (vec b)
  set β := bracket (vec a) (vec c)
  have hα : α ≠ 0 := bracket_ne_zero hbc.symm
  have hβ : β ≠ 0 := bracket_ne_zero hca.symm
  have hab' : bracket (vec a) (vec b) ≠ 0 := bracket_ne_zero hab
  let F : Matrix (Fin 2) (Fin 2) K :=
    !![α * vec a 0, β * vec b 0; α * vec a 1, β * vec b 1]
  have hF : F.det ≠ 0 := by
    have : F.det = α * β * bracket (vec a) (vec b) := by
      simp only [F, det_fin_two_of, bracket]
      ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero hα hβ) hab'
  refine ⟨GeneralLinearGroup.mkOfDetNeZero F hF, smul_eq_of_smul_vec hα ?_,
    smul_eq_of_smul_vec hβ ?_, smul_eq_of_smul_vec hab' ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [F, vec, α, β, bracket] <;> ring

/-- **3-transitivity**: three distinct points of the extended line are the image of `∞, 0, 1`
under a Möbius map. -/
private theorem exists_smul_eq_of_injective {p : Fin 3 → OnePoint K} (hp : Function.Injective p) :
    ∃ g : PGL(2, K), g • (∞ : OnePoint K) = p 0 ∧ g • ((0 : K) : OnePoint K) = p 1 ∧
      g • ((1 : K) : OnePoint K) = p 2 := by
  obtain ⟨g, h⟩ := exists_gl_smul_eq (hp.ne (by decide : (0 : Fin 3) ≠ 1))
    (hp.ne (by decide : (1 : Fin 3) ≠ 2)) (hp.ne (by decide : (2 : Fin 3) ≠ 0))
  exact ⟨ProjGenLinGroup.mk g, h⟩

instance : IsMultiplyPretransitive PGL(2, K) (OnePoint K) 3 := by
  have key (p : Fin 3 ↪ OnePoint K) : ∃ g : PGL(2, K), g • (⟨std, std_injective⟩ : _ ↪ _) = p := by
    obtain ⟨g, h0, h1, h2⟩ := exists_smul_eq_of_injective p.injective
    exact ⟨g, DFunLike.ext _ _ fun i => by fin_cases i <;> simpa [std, smul_apply]⟩
  refine ⟨fun p q => ?_⟩
  obtain ⟨g, rfl⟩ := key p
  obtain ⟨h, rfl⟩ := key q
  exact ⟨h * g⁻¹, by rw [mul_smul, inv_smul_smul]⟩

/-- A Möbius map fixing `∞`, `0` and `1` is the identity. -/
private theorem fixingSubgroup_std : fixingSubgroup PGL(2, K) (Set.range (std (K := K))) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
  have hfix := fun i => ((mem_fixingSubgroup_iff _).1 hg) (std i) ⟨i, rfl⟩
  induction g using ProjGenLinGroup.induction_on with | mk g =>
  have hinf := hfix 0
  have h0 := hfix 1
  have h1 := hfix 2
  simp only [std, pgl_mk_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hinf h0 h1
  have g10 : g 1 0 = 0 := smul_infty_eq_self_iff.1 hinf
  have hdet : g 0 0 * g 1 1 ≠ 0 := by
    simpa [det_fin_two, g10] using g.det_ne_zero
  have g11 : g 1 1 ≠ 0 := right_ne_zero_of_mul hdet
  have g00 : g 0 0 ≠ 0 := left_ne_zero_of_mul hdet
  rw [smul_some_eq_ite, ite_eq_right (by simpa [g10] using g11)] at h0 h1
  have g01 : g 0 1 = 0 := by simpa [g10, g11] using h0
  have hd : g 0 0 = g 1 1 := by
    have := coe_injective h1
    simp only [g10, g01, mul_one, add_zero, zero_add] at this
    exact (div_eq_one_iff_eq g11).1 this
  have : g = GeneralLinearGroup.scalar (Fin 2) (Units.mk0 _ g00) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g10, g01, hd]
  rw [this, mk_scalar]

/-- **Sharp 3-transitivity**: a Möbius map fixing three distinct points of the extended line is
the identity. A Möbius map `h` moves `∞, 0, 1` onto the three points, and the joint stabilizer
of the image is the conjugate by `h` of that of `∞, 0, 1`
(`SubMulAction.fixingSubgroup_smul_eq_fixingSubgroup_map_conj`). -/
theorem fixingSubgroup_range_eq_bot {p : Fin 3 → OnePoint K} (hp : Function.Injective p) :
    fixingSubgroup PGL(2, K) (Set.range p) = ⊥ := by
  obtain ⟨h, hh⟩ := exists_smul_eq PGL(2, K) (⟨std, std_injective⟩ : Fin 3 ↪ OnePoint K) ⟨p, hp⟩
  have hr : Set.range p = h • Set.range std := by
    rw [← Set.range_smul]
    exact congrArg Set.range (funext fun i => (congrArg (· i) hh).symm)
  rw [hr, SubMulAction.fixingSubgroup_smul_eq_fixingSubgroup_map_conj, fixingSubgroup_std,
    Subgroup.map_bot]

/-- Away from the field with two elements, any two points are fixed by a Möbius map other than
the identity. -/
private theorem exists_ne_one_fixing (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (q q' : OnePoint K) :
    ∃ g : PGL(2, K), g ≠ 1 ∧ g • q = q ∧ g • q' = q' := by
  obtain ⟨a, ha0, ha1⟩ := hK
  -- Reduce to two distinct points.
  wlog hqq : q ≠ q' generalizing q'
  · obtain ⟨q'', hq''⟩ : ∃ q'', q ≠ q'' := by
      by_cases h : q = ∞
      · exact ⟨((0 : K) : OnePoint K), by simp [h]⟩
      · exact ⟨∞, h⟩
    obtain ⟨g, hg, hgq, -⟩ := this q'' hq''
    exact ⟨g, hg, hgq, by rwa [not_not.1 hqq] at hgq⟩
  -- A third point.
  obtain ⟨r, hqr, hq'r⟩ : ∃ r, q ≠ r ∧ q' ≠ r := by
    by_cases hinf : q ≠ ∞ ∧ q' ≠ ∞
    · exact ⟨∞, hinf⟩
    by_cases h0 : q ≠ ((0 : K) : OnePoint K) ∧ q' ≠ ((0 : K) : OnePoint K)
    · exact ⟨_, h0⟩
    refine ⟨((1 : K) : OnePoint K), ?_⟩
    rw [not_and_or, not_not, not_not] at hinf h0
    rcases hinf with hinf | hinf <;> rcases h0 with h0 | h0 <;> simp_all
  obtain ⟨F, hFinf, hF0, hF1⟩ := exists_gl_smul_eq hqq hq'r hqr.symm
  let D : GL (Fin 2) K := GeneralLinearGroup.mkOfDetNeZero !![a, 0; 0, 1] (by simp [ha0])
  have hDinf : D • (∞ : OnePoint K) = ∞ := smul_infty_eq_self_iff.2 (by simp [D])
  have hD0 : D • ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) := by
    simp [D, smul_some_eq_ite]
  have hD1 : D • ((1 : K) : OnePoint K) = (a : OnePoint K) := by
    simp [D, smul_some_eq_ite]
  refine ⟨ProjGenLinGroup.mk (F * D * F⁻¹), fun h => ha1 ?_, ?_, ?_⟩
  · have := congrArg (· • r) h
    simp only [pgl_mk_smul, one_smul, mul_smul] at this
    rw [← hF1, inv_smul_smul, hD1, smul_left_cancel_iff] at this
    exact coe_injective this
  · simp only [pgl_mk_smul, mul_smul]
    rw [← hFinf, inv_smul_smul, hDinf]
  · simp only [pgl_mk_smul, mul_smul]
    rw [← hF0, inv_smul_smul, hD0]

/-- **Three standards identify iff they are distinct**, when `K` has an element other than `0`
and `1`: three points of the extended line have a trivial joint stabilizer in `PGL(2, K)` iff
they are pairwise distinct. -/
theorem fixingSubgroup_range_eq_bot_iff (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) {p : Fin 3 → OnePoint K} :
    fixingSubgroup PGL(2, K) (Set.range p) = ⊥ ↔ Function.Injective p := by
  refine ⟨fun h => ?_, fixingSubgroup_range_eq_bot⟩
  by_contra hp
  -- Two points `q, q'` take all the values of `p`.
  obtain ⟨q, q', hqq'⟩ : ∃ q q' : OnePoint K, ∀ i, p i = q ∨ p i = q' := by
    by_cases h01 : p 0 = p 1
    · exact ⟨p 0, p 2, fun i => by fin_cases i <;> simp [h01]⟩
    by_cases h12 : p 1 = p 2
    · exact ⟨p 0, p 1, fun i => by fin_cases i <;> simp [h12]⟩
    refine ⟨p 0, p 1, fun i => ?_⟩
    have h20 : p 2 = p 0 := by
      by_contra h20
      refine hp fun i j hij => ?_
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    fin_cases i <;> simp [h20]
  obtain ⟨g, hg, hgq, hgq'⟩ := exists_ne_one_fixing hK q q'
  refine hg ((Subgroup.eq_bot_iff_forall _).1 h g ((mem_fixingSubgroup_iff _).2 ?_))
  rintro _ ⟨i, rfl⟩
  rcases hqq' i with h | h <;> rw [h] <;> assumption

end Cslib.ForMathlib.OnePoint
