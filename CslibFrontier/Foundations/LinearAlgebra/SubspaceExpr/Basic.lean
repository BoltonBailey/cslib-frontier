/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.MatMap
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Pi

/-!
# Positive primitive subspace expressions

The subspace expressions of [OpenAI2026HamiltonianPermanent, Section 9.2]. Fix a field `K` and a
set `J` of labels. An expression `T` in `X^e` has inputs `v_s`, each in the subspace `U_j` of its
label `j` or unrestricted, scalar output rows `P` and scalar constraint rows `Q`; it denotes
`T = {P v : Q v = 0, v_s ∈ U_{lab s}}`. For every substitution of a `K`-module `M` for `X` and
submodules `S j` for the `U_j`, `T` evaluates to a submodule of `M^e`
(`Cslib.SubspaceExpr.PPExpr.eval`). An inclusion is *universal* if it holds at every substitution
(`Cslib.SubspaceExpr.PPExpr.Le`).

Images under scalar matrices, intersections with kernels of scalar matrices and direct sums of
families of expressions are again expressions, with the expected evaluations. A *dimension
calculus* (`Cslib.SubspaceExpr.DimCalculus`) is a real function on expressions with the
laws of [OpenAI2026HamiltonianPermanent, Proposition 9.2]: nonnegativity, monotonicity under
universal inclusion, additivity on direct sums, and the rank–nullity identity
`dim T = dim (A T) + dim (T ∩ ker A)` for every scalar matrix `A`. These are axioms of the interface
used by the subsequent threshold-rank construction.

Evaluation works for modules and output types in any universe. Universal inclusion quantifies over
`K`-modules in the universe of `K`, and a dimension calculus is defined on expressions with output
types in `Type`, which is where the threshold-rank construction uses them. The four laws do not
normalize the unrestricted line: the zero function satisfies them. The threshold-rank formula
`dim_* T = r(P; Q) - r(Q)` and the construction of a calculus from a `ThresholdRank` are
formalized in `Cslib.SubspaceExpr.ThresholdRank.toDimCalculus`
(`CslibFrontier/Foundations/LinearAlgebra/SubspaceExpr/DimOfRank.lean`); constructing a
`ThresholdRank` from suppliers remains open under #8623.

## Main definitions

* `Cslib.SubspaceExpr.PPExpr`, `Cslib.SubspaceExpr.PPExpr.eval`, `Cslib.SubspaceExpr.PPExpr.Le`.
* `Cslib.SubspaceExpr.PPExpr.image`, `Cslib.SubspaceExpr.PPExpr.kerInf`,
  `Cslib.SubspaceExpr.PPExpr.dsum`.
* `Cslib.SubspaceExpr.DimCalculus`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 9.2 and
  Proposition 9.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Matrix Cslib.ForMathlib.Matrix

namespace Cslib.SubspaceExpr

universe u

variable {K : Type u} [Field K]

variable (K) (J : Type*)

/-- A *positive primitive subspace expression* in `X^e`: inputs of type `σ`, each with a label or
unrestricted (`none`), output rows `P` and constraint rows `Q`. It denotes
`{P v : Q v = 0, v_s ∈ U_{lab s}}`. -/
structure PPExpr (e : Type*) where
  /-- The inputs. -/
  σ : Type
  [fintypeσ : Fintype σ]
  /-- The constraint rows. -/
  γ : Type
  [fintypeγ : Fintype γ]
  /-- The label of each input; `none` is unrestricted. -/
  lab : σ → Option J
  /-- The output rows. -/
  P : Matrix e σ K
  /-- The constraint rows. -/
  Q : Matrix γ σ K

attribute [instance] PPExpr.fintypeσ PPExpr.fintypeγ

variable {K J}

namespace PPExpr

variable {e M : Type*} [AddCommGroup M] [Module K M]

/-- The subspace of a label at a substitution; the unrestricted label is the whole module. -/
@[expose] def labSub (S : J → Submodule K M) : Option J → Submodule K M
  | none => ⊤
  | some j => S j

/-- **The evaluation** of an expression at a substitution: `{P v : Q v = 0, v_s ∈ S (lab s)}`. -/
@[expose] def eval (T : PPExpr K J e) (S : J → Submodule K M) : Submodule K (e → M) :=
  (Submodule.pi Set.univ (fun s => labSub S (T.lab s)) ⊓
    LinearMap.ker (matMap T.Q)).map (matMap T.P)

theorem mem_eval {T : PPExpr K J e} {S : J → Submodule K M} {w : e → M} :
    w ∈ T.eval S ↔ ∃ v : T.σ → M, (∀ s, v s ∈ labSub S (T.lab s)) ∧ matMap T.Q v = 0 ∧
      matMap T.P v = w := by
  simp only [eval, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi,
    Set.mem_univ, true_implies, LinearMap.mem_ker]
  constructor
  · rintro ⟨v, ⟨h1, h2⟩, h3⟩; exact ⟨v, h1, h2, h3⟩
  · rintro ⟨v, h1, h2, h3⟩; exact ⟨v, ⟨h1, h2⟩, h3⟩

/-- **Universal inclusion**: `T ⊆ T'` at every substitution. The substitution ranges over
`K`-modules in the universe of `K`; evaluation itself accepts modules in any universe. -/
@[expose] def Le {e : Type*} (T T' : PPExpr K J e) : Prop :=
  ∀ (N : Type u) [AddCommGroup N] [Module K N] (S : J → Submodule K N), T.eval S ≤ T'.eval S

/-- The image `A T` of an expression under a scalar matrix. -/
@[expose, reducible] def image [Fintype e] {m : Type*} (A : Matrix m e K) (T : PPExpr K J e) :
    PPExpr K J m where
  σ := T.σ
  γ := T.γ
  lab := T.lab
  P := A * T.P
  Q := T.Q

theorem eval_image [Fintype e] {m : Type*} (A : Matrix m e K) (T : PPExpr K J e)
    (S : J → Submodule K M) : (T.image A).eval S = (T.eval S).map (matMap A) := by
  simp only [eval, image, matMap_mul, Submodule.map_comp]

/-- The intersection `T ∩ ker A` of an expression with the kernel of a scalar matrix. -/
@[expose, reducible] def kerInf [Fintype e] {m : Type} [Fintype m] (A : Matrix m e K)
    (T : PPExpr K J e) :
    PPExpr K J e where
  σ := T.σ
  γ := T.γ ⊕ m
  lab := T.lab
  P := T.P
  Q := Matrix.fromRows T.Q (A * T.P)

theorem eval_kerInf [Fintype e] {m : Type} [Fintype m] (A : Matrix m e K) (T : PPExpr K J e)
    (S : J → Submodule K M) :
    (T.kerInf A).eval S = T.eval S ⊓ LinearMap.ker (matMap A) := by
  have hrows : LinearMap.ker (matMap (M := M) (Matrix.fromRows T.Q (A * T.P))) =
      LinearMap.ker (matMap (M := M) T.Q) ⊓ LinearMap.ker (matMap (M := M) (A * T.P)) := by
    ext v
    simp only [Submodule.mem_inf, LinearMap.mem_ker, funext_iff, Sum.forall, Pi.zero_apply,
      matMap_fromRows_inl, matMap_fromRows_inr]
  simp only [eval, kerInf]
  rw [hrows, ← inf_assoc, matMap_mul, LinearMap.ker_comp, Submodule.map_inf_eq_map_inf_comap]

/-- The direct sum of a finite family of expressions, in `X^{Σ i, e i}`. -/
@[expose, reducible] def dsum {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → Type*}
    (T : ∀ i, PPExpr K J (e i)) : PPExpr K J (Σ i, e i) where
  σ := Σ i, (T i).σ
  γ := Σ i, (T i).γ
  lab x := (T x.1).lab x.2
  P := Matrix.blockDiagonal' fun i => (T i).P
  Q := Matrix.blockDiagonal' fun i => (T i).Q

theorem mem_eval_dsum {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → Type*}
    (T : ∀ i, PPExpr K J (e i)) (S : J → Submodule K M) (w : (Σ i, e i) → M) :
    w ∈ (dsum T).eval S ↔ ∀ i, (fun r => w ⟨i, r⟩) ∈ (T i).eval S := by
  simp only [mem_eval]
  constructor
  · rintro ⟨v, h1, h2, rfl⟩ i
    refine ⟨fun x => v ⟨i, x⟩, fun x => h1 ⟨i, x⟩, ?_, ?_⟩
    · funext g
      have := congrFun h2 ⟨i, g⟩
      rwa [matMap_blockDiagonal'] at this
    · funext r
      exact (matMap_blockDiagonal' (fun i => (T i).P) v i r).symm
  · intro h
    choose v h1 h2 h3 using h
    refine ⟨fun x => v x.1 x.2, fun x => h1 x.1 x.2, ?_, ?_⟩
    · funext ⟨i, g⟩
      exact (matMap_blockDiagonal' (fun i => (T i).Q) (fun x : Σ i, (T i).σ => v x.1 x.2) i
        g).trans (congrFun (h2 i) g)
    · funext ⟨i, r⟩
      exact (matMap_blockDiagonal' (fun i => (T i).P) (fun x : Σ i, (T i).σ => v x.1 x.2) i
        r).trans (congrFun (h3 i) r)

end PPExpr

/-- A *dimension calculus* on subspace expressions with output types in `Type`: the laws of
[OpenAI2026HamiltonianPermanent, Proposition 9.2]. It is nonnegative, monotone under universal
inclusion, additive on finite direct sums, and satisfies `dim T = dim (A T) + dim (T ∩ ker A)` for
scalar matrices `A`. In the manuscript these laws hold for the dimension `dim_* T = r(P; Q) - r(Q)`
defined from a threshold rank (`Cslib.SubspaceExpr.ThresholdRank.toDimCalculus`). The laws alone do
not normalize the unrestricted line, since the zero function satisfies them; constructing a
`ThresholdRank` from suppliers remains open under #8623. -/
structure DimCalculus (K : Type u) (J : Type*) [Field K] where
  /-- The dimension of an expression. -/
  dim : ∀ {e : Type} [Fintype e], PPExpr K J e → ℝ
  dim_nonneg : ∀ {e : Type} [Fintype e] (T : PPExpr K J e), 0 ≤ dim T
  dim_mono : ∀ {e : Type} [Fintype e] {T T' : PPExpr K J e}, T.Le T' → dim T ≤ dim T'
  dim_dsum : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → Type} [∀ i, Fintype (e i)]
    (T : ∀ i, PPExpr K J (e i)), dim (PPExpr.dsum T) = ∑ i, dim (T i)
  dim_kernel : ∀ {e m : Type} [Fintype e] [Fintype m] (A : Matrix m e K) (T : PPExpr K J e),
    dim T = dim (T.image A) + dim (T.kerInf A)

namespace PPExpr

variable {e : Type*} [Fintype e]

omit [Fintype e] in
theorem Le.refl (T : PPExpr K J e) : T.Le T := fun _ _ _ _ => le_rfl

omit [Fintype e] in
theorem Le.trans {T T' T'' : PPExpr K J e} (h : T.Le T') (h' : T'.Le T'') : T.Le T'' :=
  fun N _ _ S => (h N S).trans (h' N S)

theorem Le.image {T T' : PPExpr K J e} (h : T.Le T') {m : Type*} (A : Matrix m e K) :
    (T.image A).Le (T'.image A) := fun N _ _ S => by
  rw [eval_image, eval_image]; exact Submodule.map_mono (h N S)

/-- Composing scalar matrices before taking an image gives the same evaluation. -/
theorem eval_image_mul {m l N : Type*} [Fintype m] [AddCommGroup N] [Module K N]
    (T : PPExpr K J e) (A : Matrix l m K) (B : Matrix m e K) (S : J → Submodule K N) :
    (T.image (A * B)).eval S = ((T.image B).image A).eval S := by
  rw [eval_image, eval_image, eval_image, matMap_mul, Submodule.map_comp]

end PPExpr

namespace DimCalculus

variable (D : DimCalculus K J) {e : Type} [Fintype e]

theorem dim_eq_of_le {T T' : PPExpr K J e} (h : T.Le T') (h' : T'.Le T) : D.dim T = D.dim T' :=
  le_antisymm (D.dim_mono h) (D.dim_mono h')

/-- Expressions with the same evaluation at every substitution have equal dimensions. -/
theorem dim_eq_of_eval_eq {T T' : PPExpr K J e}
    (h : ∀ (N : Type u) [AddCommGroup N] [Module K N] (S : J → Submodule K N),
      T.eval S = T'.eval S) : D.dim T = D.dim T' :=
  D.dim_eq_of_le (fun N _ _ S => (h N S).le) (fun N _ _ S => (h N S).ge)

theorem dim_image_le {m : Type} [Fintype m] (A : Matrix m e K) (T : PPExpr K J e) :
    D.dim (T.image A) ≤ D.dim T := by
  rw [D.dim_kernel A T]
  exact le_add_of_nonneg_right (D.dim_nonneg _)

theorem dim_image_zero {m : Type} [Fintype m] (T : PPExpr K J e) :
    D.dim (T.image (0 : Matrix m e K)) = 0 := by
  have hker : D.dim (T.kerInf (0 : Matrix m e K)) = D.dim T :=
    D.dim_eq_of_eval_eq fun _ _ _ S => by
      rw [PPExpr.eval_kerInf, matMap_zero, LinearMap.ker_zero, inf_top_eq]
  have h := D.dim_kernel (0 : Matrix m e K) T
  rw [hker, add_comm] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- An expression meeting the kernel of an injective scalar map only in zero has dimension
zero there. -/
private theorem dim_kerInf_of_leftInverse {m : Type} [Fintype m] [DecidableEq e] {A : Matrix m e K}
    {A' : Matrix e m K} (hA : A' * A = 1) (T : PPExpr K J e) : D.dim (T.kerInf A) = 0 := by
  refine le_antisymm ?_ (D.dim_nonneg _)
  calc D.dim (T.kerInf A) ≤ D.dim (T.image (0 : Matrix e e K)) := by
        apply D.dim_mono
        intro N _ _ S
        rw [PPExpr.eval_kerInf]
        intro w hw
        have : w = 0 := matMap_injective (M := N) hA (by
          rw [map_zero]; exact (Submodule.mem_inf.mp hw).2)
        rw [this]; exact Submodule.zero_mem _
    _ = 0 := D.dim_image_zero T

/-- **Injective scalar maps preserve dimension.** -/
theorem dim_image_of_leftInverse {m : Type} [Fintype m] [DecidableEq e] {A : Matrix m e K}
    {A' : Matrix e m K} (hA : A' * A = 1) (T : PPExpr K J e) : D.dim (T.image A) = D.dim T := by
  simpa only [D.dim_kerInf_of_leftInverse hA, add_zero] using (D.dim_kernel A T).symm

theorem dim_image_mul {m l : Type} [Fintype m] [Fintype l] (T : PPExpr K J e)
    (A : Matrix l m K) (B : Matrix m e K) :
    D.dim (T.image (A * B)) = D.dim ((T.image B).image A) :=
  D.dim_eq_of_eval_eq fun _ _ _ S => T.eval_image_mul A B S

end DimCalculus

end Cslib.SubspaceExpr
