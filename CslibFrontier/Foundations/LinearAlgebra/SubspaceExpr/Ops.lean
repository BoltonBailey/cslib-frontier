/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Basic

import Mathlib.Tactic.Linarith

/-!
# Operations on subspace expressions

Further constructions of positive primitive subspace expressions
[OpenAI2026HamiltonianPermanent, Section 9.2]: the whole space `X`
(`Cslib.SubspaceExpr.PPExpr.top`), zero, sums (`Cslib.SubspaceExpr.PPExpr.add`),
intersections (`Cslib.SubspaceExpr.PPExpr.inf`), and an expression in `X^e` plus scalar images
`c_k F_k` of a family of expressions `F_k` in `X` (`Cslib.SubspaceExpr.PPExpr.addImg`),
presented as the image of a direct sum (`Cslib.SubspaceExpr.PPExpr.base`) under a row of columns.

## Main definitions

* `Cslib.SubspaceExpr.PPExpr.top`, `Cslib.SubspaceExpr.PPExpr.zero`.
* `Cslib.SubspaceExpr.PPExpr.add`, `Cslib.SubspaceExpr.PPExpr.inf`.
* `Cslib.SubspaceExpr.PPExpr.base`, `Cslib.SubspaceExpr.PPExpr.addImg`.

## Main results

* `Cslib.SubspaceExpr.DimCalculus.dim_add_add_dim_inf` proves the modular law (9.3).
* `Cslib.SubspaceExpr.DimCalculus.dim_cell_nonneg` bounds the resulting flag cell masses.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 9.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Matrix Cslib.ForMathlib.Matrix

namespace Cslib.SubspaceExpr

universe u

variable {K : Type u} {J : Type*} [Field K]

section MatMap

variable {M : Type*} [AddCommGroup M] [Module K M]

private theorem matMap_fromCols {m n₁ n₂ : Type} [Fintype n₁] [Fintype n₂] (A : Matrix m n₁ K)
    (B : Matrix m n₂ K) (v : n₁ ⊕ n₂ → M) :
    matMap (Matrix.fromCols A B) v = matMap A (fun x => v (Sum.inl x)) +
      matMap B (fun x => v (Sum.inr x)) := by
  funext r
  simp [matMap_apply, Fintype.sum_sum_type]

private theorem matMap_fromBlocks_inl {m₁ m₂ n₁ n₂ : Type} [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ K) (B : Matrix m₁ n₂ K) (C : Matrix m₂ n₁ K) (D : Matrix m₂ n₂ K)
    (v : n₁ ⊕ n₂ → M) (r : m₁) :
    matMap (Matrix.fromBlocks A B C D) v (Sum.inl r) =
      matMap A (fun x => v (Sum.inl x)) r + matMap B (fun x => v (Sum.inr x)) r := by
  simp [matMap_apply, Fintype.sum_sum_type]

private theorem matMap_fromBlocks_inr {m₁ m₂ n₁ n₂ : Type} [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ K) (B : Matrix m₁ n₂ K) (C : Matrix m₂ n₁ K) (D : Matrix m₂ n₂ K)
    (v : n₁ ⊕ n₂ → M) (r : m₂) :
    matMap (Matrix.fromBlocks A B C D) v (Sum.inr r) =
      matMap C (fun x => v (Sum.inl x)) r + matMap D (fun x => v (Sum.inr x)) r := by
  simp [matMap_apply, Fintype.sum_sum_type]

end MatMap

namespace PPExpr

variable {M : Type*} [AddCommGroup M] [Module K M]

/-- The whole space `X`, as an unrestricted input. -/
@[expose, reducible] def top : PPExpr K J Unit where
  σ := Unit
  γ := Empty
  lab _ := none
  P := 1
  Q := 0

theorem eval_top (S : J → Submodule K M) : (top (K := K) (J := J)).eval S = ⊤ := by
  refine eq_top_iff.mpr fun w _ => mem_eval.mpr ⟨w, fun _ => trivial, ?_, ?_⟩
  · funext g; exact g.elim
  · funext r; simp [matMap_apply]

/-- The zero subspace of `X^e`. -/
@[expose, reducible] def zero (e : Type) : PPExpr K J e where
  σ := Empty
  γ := Empty
  lab x := x.elim
  P := 0
  Q := 0

theorem eval_zero (e : Type) (S : J → Submodule K M) : (zero (K := K) (J := J) e).eval S = ⊥ := by
  refine eq_bot_iff.mpr fun w hw => ?_
  obtain ⟨v, -, -, rfl⟩ := mem_eval.mp hw
  funext r
  simp [matMap_apply]

variable {e : Type}

/-- The sum of two expressions. -/
@[expose, reducible] def add (T T' : PPExpr K J e) : PPExpr K J e where
  σ := T.σ ⊕ T'.σ
  γ := T.γ ⊕ T'.γ
  lab := Sum.elim T.lab T'.lab
  P := Matrix.fromCols T.P T'.P
  Q := Matrix.fromBlocks T.Q 0 0 T'.Q

theorem eval_add (T T' : PPExpr K J e) (S : J → Submodule K M) :
    (T.add T').eval S = T.eval S ⊔ T'.eval S := by
  ext w
  rw [Submodule.mem_sup]
  constructor
  · intro hw
    obtain ⟨v, h1, h2, rfl⟩ := mem_eval.mp hw
    refine ⟨_, mem_eval.mpr ⟨fun x => v (Sum.inl x), fun x => h1 (Sum.inl x), ?_, rfl⟩,
      _, mem_eval.mpr ⟨fun x => v (Sum.inr x), fun x => h1 (Sum.inr x), ?_, rfl⟩, ?_⟩
    · funext g
      have := congrFun h2 (Sum.inl g)
      rw [matMap_fromBlocks_inl, matMap_zero, LinearMap.zero_apply, Pi.zero_apply,
        add_zero] at this
      exact this
    · funext g
      have := congrFun h2 (Sum.inr g)
      rw [matMap_fromBlocks_inr, matMap_zero, LinearMap.zero_apply, Pi.zero_apply,
        zero_add] at this
      exact this
    · exact (matMap_fromCols _ _ v).symm
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨v, h1, h2, rfl⟩ := mem_eval.mp hy
    obtain ⟨v', h1', h2', rfl⟩ := mem_eval.mp hz
    refine mem_eval.mpr ⟨Sum.elim v v', fun x => ?_, ?_, ?_⟩
    · rcases x with x | x
      · exact h1 x
      · exact h1' x
    · funext g
      rcases g with g | g
      · rw [matMap_fromBlocks_inl, matMap_zero]
        simpa using congrFun h2 g
      · rw [matMap_fromBlocks_inr, matMap_zero]
        simpa using congrFun h2' g
    · rw [matMap_fromCols]
      rfl

/-- The intersection of two expressions. -/
@[expose, reducible] def inf [Fintype e] (T T' : PPExpr K J e) : PPExpr K J e where
  σ := T.σ ⊕ T'.σ
  γ := (T.γ ⊕ T'.γ) ⊕ e
  lab := Sum.elim T.lab T'.lab
  P := Matrix.fromCols T.P 0
  Q := Matrix.fromRows (Matrix.fromBlocks T.Q 0 0 T'.Q) (Matrix.fromCols T.P (-T'.P))

theorem eval_inf [Fintype e] (T T' : PPExpr K J e) (S : J → Submodule K M) :
    (T.inf T').eval S = T.eval S ⊓ T'.eval S := by
  ext w
  rw [Submodule.mem_inf]
  constructor
  · intro hw
    obtain ⟨v, h1, h2, rfl⟩ := mem_eval.mp hw
    have hQ : matMap T.Q (fun x => v (Sum.inl x)) = 0 := by
      funext g
      have := congrFun h2 (Sum.inl (Sum.inl g))
      rw [matMap_fromRows_inl, matMap_fromBlocks_inl, matMap_zero] at this
      simpa using this
    have hQ' : matMap T'.Q (fun x => v (Sum.inr x)) = 0 := by
      funext g
      have := congrFun h2 (Sum.inl (Sum.inr g))
      rw [matMap_fromRows_inl, matMap_fromBlocks_inr, matMap_zero] at this
      simpa using this
    have hP : matMap T.P (fun x => v (Sum.inl x)) = matMap T'.P (fun x => v (Sum.inr x)) := by
      funext r
      have := congrFun h2 (Sum.inr r)
      rw [matMap_fromRows_inr, matMap_fromCols] at this
      have h := sub_eq_zero.mp (by simpa [sub_eq_add_neg, matMap_apply] using this)
      exact h
    have hw : matMap (Matrix.fromCols T.P 0) v = matMap T.P (fun x => v (Sum.inl x)) := by
      rw [matMap_fromCols, matMap_zero, LinearMap.zero_apply, add_zero]
    refine ⟨mem_eval.mpr ⟨_, fun x => h1 (Sum.inl x), hQ, hw.symm⟩,
      mem_eval.mpr ⟨_, fun x => h1 (Sum.inr x), hQ', ?_⟩⟩
    rw [hw, hP]
  · rintro ⟨hy, hz⟩
    obtain ⟨v, h1, h2, hv⟩ := mem_eval.mp hy
    obtain ⟨v', h1', h2', hv'⟩ := mem_eval.mp hz
    refine mem_eval.mpr ⟨Sum.elim v v', fun x => ?_, ?_, ?_⟩
    · rcases x with x | x
      · exact h1 x
      · exact h1' x
    · funext g
      rcases g with (g | g) | r
      · rw [matMap_fromRows_inl, matMap_fromBlocks_inl, matMap_zero]
        simpa using congrFun h2 g
      · rw [matMap_fromRows_inl, matMap_fromBlocks_inr, matMap_zero]
        simpa using congrFun h2' g
      · rw [matMap_fromRows_inr, matMap_fromCols]
        have : matMap (-T'.P) v' = -matMap T'.P v' := by
          funext r; simp [matMap_apply, sum_neg_distrib]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [this, hv, hv']
        simp
    · rw [matMap_fromCols, matMap_zero, LinearMap.zero_apply, add_zero]
      exact hv

/-- The output rows of a family of expressions in `X`, side by side. -/
@[expose] def famP {ι : Type} [DecidableEq ι] (F : ι → PPExpr K J Unit) :
    Matrix ι (Σ k, (F k).σ) K :=
  fun k x => if x.1 = k then (F x.1).P () x.2 else 0

private theorem matMap_famP {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → PPExpr K J Unit)
    (v : (Σ k, (F k).σ) → M) (k : ι) :
    matMap (famP F) v k = matMap (F k).P (fun x => v ⟨k, x⟩) () := by
  rw [matMap_apply, Fintype.sum_sigma, sum_eq_single k (fun b _ hb => sum_eq_zero fun x _ => by
    simp [famP, hb]) (by simp)]
  simp [famP, matMap_apply]

/-- The direct sum of an expression `U` in `X^e` and a family `F` of expressions in `X`, in
`X^{e ⊕ ι}`. -/
@[expose, reducible] def base {ι : Type} [Fintype ι] [DecidableEq ι] (U : PPExpr K J e)
    (F : ι → PPExpr K J Unit) : PPExpr K J (e ⊕ ι) where
  σ := U.σ ⊕ Σ k, (F k).σ
  γ := U.γ ⊕ Σ k, (F k).γ
  lab := Sum.elim U.lab fun x => (F x.1).lab x.2
  P := Matrix.fromBlocks U.P 0 0 (famP F)
  Q := Matrix.fromBlocks U.Q 0 0 (Matrix.blockDiagonal' fun k => (F k).Q)

/-- The row of columns `[1 | c_k]`. -/
@[expose] def rowMat [DecidableEq e] {ι : Type} (c : ι → e → K) : Matrix e (e ⊕ ι) K :=
  Matrix.fromCols 1 fun r k => c k r

theorem rowMat_inl [DecidableEq e] {ι : Type} (c : ι → e → K) (r r' : e) :
    rowMat c r (Sum.inl r') = if r = r' then 1 else 0 := by
  simp [rowMat, Matrix.fromCols, Matrix.one_apply]

theorem rowMat_inr [DecidableEq e] {ι : Type} (c : ι → e → K) (r : e) (k : ι) :
    rowMat c r (Sum.inr k) = c k r := by
  simp [rowMat, Matrix.fromCols]

/-- `U + ∑_k c_k F_k`: an expression in `X^e` plus scalar images of expressions in `X` along the
columns `c_k`. -/
@[expose, reducible] def addImg [Fintype e] [DecidableEq e] {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : PPExpr K J e) (F : ι → PPExpr K J Unit) (c : ι → e → K) : PPExpr K J e :=
  (base U F).image (rowMat c)

/-- An element of an expression in `X`. -/
@[expose] def MemOne (T : PPExpr K J Unit) (S : J → Submodule K M) (x : M) : Prop :=
  (fun _ : Unit => x) ∈ T.eval S

theorem mem_eval_base {ι : Type} [Fintype ι] [DecidableEq ι] (U : PPExpr K J e)
    (F : ι → PPExpr K J Unit) (S : J → Submodule K M) (w : e ⊕ ι → M) :
    w ∈ (base U F).eval S ↔ (fun r => w (Sum.inl r)) ∈ U.eval S ∧
      ∀ k, MemOne (F k) S (w (Sum.inr k)) := by
  constructor
  · intro hw
    obtain ⟨v, h1, h2, rfl⟩ := mem_eval.mp hw
    dsimp only [base] at h1 h2 v ⊢
    refine ⟨mem_eval.mpr ⟨fun x => v (Sum.inl x), fun x => h1 (Sum.inl x), ?_, ?_⟩, fun k => ?_⟩
    · funext g
      have := congrFun h2 (Sum.inl g)
      rw [matMap_fromBlocks_inl, matMap_zero] at this
      simpa using this
    · funext r
      rw [matMap_fromBlocks_inl, matMap_zero]
      simp
    · refine mem_eval.mpr ⟨fun x => v (Sum.inr ⟨k, x⟩), fun x => h1 (Sum.inr ⟨k, x⟩), ?_, ?_⟩
      · funext g
        have := congrFun h2 (Sum.inr ⟨k, g⟩)
        rw [matMap_fromBlocks_inr, matMap_zero, matMap_blockDiagonal'] at this
        simpa using this
      · funext u
        rw [matMap_fromBlocks_inr, matMap_zero, matMap_famP]
        simp
  · rintro ⟨hu, hF⟩
    obtain ⟨u, hu1, hu2, hu3⟩ := mem_eval.mp hu
    choose v hv1 hv2 hv3 using fun k => mem_eval.mp (hF k)
    dsimp only [base]
    refine mem_eval.mpr ⟨Sum.elim u fun x => v x.1 x.2, fun x => ?_, ?_, ?_⟩
    · rcases x with x | ⟨k, x⟩
      · exact hu1 x
      · exact hv1 k x
    · funext g
      rcases g with g | ⟨k, g⟩
      · rw [matMap_fromBlocks_inl, matMap_zero]
        simpa using congrFun hu2 g
      · rw [matMap_fromBlocks_inr, matMap_zero, matMap_blockDiagonal']
        simpa using congrFun (hv2 k) g
    · funext r
      rcases r with r | k
      · rw [matMap_fromBlocks_inl, matMap_zero]
        simpa using congrFun hu3 r
      · rw [matMap_fromBlocks_inr, matMap_zero, matMap_famP]
        simpa using congrFun (hv3 k) ()

theorem mem_eval_addImg [Fintype e] [DecidableEq e] {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : PPExpr K J e) (F : ι → PPExpr K J Unit) (c : ι → e → K) (S : J → Submodule K M)
    (w : e → M) :
    w ∈ (addImg U F c).eval S ↔ ∃ u ∈ U.eval S, ∃ x : ι → M, (∀ k, MemOne (F k) S (x k)) ∧
      w = u + ∑ k, fun r => c k r • x k := by
  rw [addImg, eval_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, mem_eval_base] at hy
    refine ⟨_, hy.1, fun k => y (Sum.inr k), hy.2, ?_⟩
    funext r
    simp [matMap_apply, Fintype.sum_sum_type, rowMat_inl, rowMat_inr, ite_smul,
      Finset.sum_apply]
  · rintro ⟨u, hu, x, hx, rfl⟩
    refine ⟨Sum.elim u x, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_eval_base]
      exact ⟨hu, hx⟩
    · funext r
      simp [matMap_apply, Fintype.sum_sum_type, rowMat_inl, rowMat_inr, ite_smul,
        Finset.sum_apply]

end PPExpr

namespace DimCalculus

variable (D : DimCalculus K J) {e : Type} [Fintype e]

/-- **The modular law** [OpenAI2026HamiltonianPermanent, Equation (9.3)]:
`dim_*(U + V) + dim_*(U ∩ V) = dim_* U + dim_* V`, from the kernel of addition on `U ⊕ V`. -/
theorem dim_add_add_dim_inf (U V : PPExpr K J e) :
    D.dim (U.add V) + D.dim (U.inf V) = D.dim U + D.dim V := by
  classical
  set F : Bool → PPExpr K J e := fun b => bif b then U else V
  let A : Matrix e (Σ _ : Bool, e) K := fun r y => if y.2 = r then 1 else 0
  let Δ : Matrix (Σ _ : Bool, e) e K := fun y c =>
    bif y.1 then (if y.2 = c then 1 else 0) else (if y.2 = c then -1 else 0)
  let Pr : Matrix e (Σ _ : Bool, e) K := fun c y => bif y.1 then (if y.2 = c then 1 else 0) else 0
  have hA : ∀ {N : Type u} [AddCommGroup N] [Module K N] (w : (Σ _ : Bool, e) → N) (r : e),
      matMap A w r = w ⟨true, r⟩ + w ⟨false, r⟩ := by
    intro N _ _ w r
    rw [matMap_apply, Fintype.sum_sigma, Fintype.sum_bool]
    simp [A, ite_smul, add_comm]
  have hΔt : ∀ {N : Type u} [AddCommGroup N] [Module K N] (u : e → N) (r : e),
      matMap Δ u ⟨true, r⟩ = u r := by
    intro N _ _ u r
    rw [matMap_apply]; simp [Δ, ite_smul]
  have hΔf : ∀ {N : Type u} [AddCommGroup N] [Module K N] (u : e → N) (r : e),
      matMap Δ u ⟨false, r⟩ = -u r := by
    intro N _ _ u r
    rw [matMap_apply]; simp [Δ, ite_smul]
  have hPr : Pr * Δ = 1 := by
    ext c c'
    rw [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_bool]
    simp only [Pr, Δ, Bool.cond_true, Bool.cond_false, mul_ite, mul_one, mul_zero, zero_mul,
      Matrix.one_apply, ite_self, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_ite_eq' Finset.univ c']
    simp only [Finset.mem_univ, ite_true]
    by_cases h : c = c'
    · simp [h]
    · simp [h, Ne.symm h]
  have hk := D.dim_kernel A (PPExpr.dsum F)
  rw [D.dim_dsum, Fintype.sum_bool] at hk
  have himg : D.dim ((PPExpr.dsum F).image A) = D.dim (U.add V) := by
    refine D.dim_eq_of_le (fun N _ _ S => ?_) (fun N _ _ S => ?_)
    · intro w hw
      rw [PPExpr.eval_image] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      rw [SetLike.mem_coe, PPExpr.mem_eval_dsum] at hv
      rw [PPExpr.eval_add]
      refine Submodule.mem_sup.mpr ⟨_, hv true, _, hv false, ?_⟩
      funext r
      rw [hA]; rfl
    · intro w hw
      rw [PPExpr.eval_add, Submodule.mem_sup] at hw
      obtain ⟨u, hu, v, hv, rfl⟩ := hw
      rw [PPExpr.eval_image]
      refine ⟨fun y => bif y.1 then u y.2 else v y.2, ?_, ?_⟩
      · rw [SetLike.mem_coe, PPExpr.mem_eval_dsum]
        intro b; cases b <;> simpa [F]
      · funext r
        rw [hA]; rfl
  have hker : D.dim ((PPExpr.dsum F).kerInf A) = D.dim (U.inf V) := by
    rw [← D.dim_image_of_leftInverse hPr (U.inf V)]
    refine D.dim_eq_of_le (fun N _ _ S => ?_) (fun N _ _ S => ?_)
    · intro w hw
      rw [PPExpr.eval_kerInf, Submodule.mem_inf, PPExpr.mem_eval_dsum, LinearMap.mem_ker] at hw
      obtain ⟨hw1, hw2⟩ := hw
      have h0 : ∀ r, w ⟨false, r⟩ = -w ⟨true, r⟩ := fun r => by
        have := congrFun hw2 r
        rw [hA, Pi.zero_apply] at this
        exact eq_neg_of_add_eq_zero_right this
      rw [PPExpr.eval_image, PPExpr.eval_inf]
      refine ⟨fun r => w ⟨true, r⟩, ⟨hw1 true, ?_⟩, ?_⟩
      · have : (fun r => w ⟨true, r⟩) = -fun r => w ⟨false, r⟩ := by
          funext r; simp [h0 r]
        rw [this]; exact neg_mem (hw1 false)
      · funext ⟨b, r⟩
        cases b
        · rw [hΔf, h0 r]
        · rw [hΔt]
    · intro w hw
      rw [PPExpr.eval_image, PPExpr.eval_inf] at hw
      obtain ⟨u, ⟨huU, huV⟩, rfl⟩ := hw
      rw [PPExpr.eval_kerInf, Submodule.mem_inf, PPExpr.mem_eval_dsum, LinearMap.mem_ker]
      refine ⟨fun b => ?_, ?_⟩
      · cases b
        · have : (fun r => matMap Δ u ⟨false, r⟩) = -u := by funext r; rw [hΔf]; rfl
          simp only [F, Bool.cond_false]
          rw [this]; exact neg_mem huV
        · have : (fun r => matMap Δ u ⟨true, r⟩) = u := by funext r; rw [hΔt]
          simp only [F, Bool.cond_true]
          rw [this]; exact huU
      · funext r
        rw [hA, hΔt, hΔf, Pi.zero_apply, add_neg_cancel]
  simp only [F, Bool.cond_true, Bool.cond_false] at hk
  linarith

/-- Swapping the two expressions in an intersection preserves its dimension. -/
theorem dim_inf_comm (A B : PPExpr K J e) : D.dim (A.inf B) = D.dim (B.inf A) :=
  D.dim_eq_of_eval_eq fun _ _ _ S => by rw [PPExpr.eval_inf, PPExpr.eval_inf, inf_comm]

/-- Intersecting with a test expression preserves equality of dimension for nested expressions. -/
theorem dim_inf_eq_of_le_of_dim_eq {A B : PPExpr K J e}
    (hle : A.Le B) (heq : D.dim A = D.dim B) (Q : PPExpr K J e) :
    D.dim (A.inf Q) = D.dim (B.inf Q) := by
  have hadd := D.dim_mono (T := A.add Q) (T' := B.add Q) fun M _ _ S => by
    simpa only [PPExpr.eval_add] using sup_le_sup_right (hle M S) (Q.eval S)
  have hinf := D.dim_mono (T := A.inf Q) (T' := B.inf Q) fun M _ _ S => by
    simpa only [PPExpr.eval_inf] using inf_le_inf_right (Q.eval S) (hle M S)
  linarith [D.dim_add_add_dim_inf A Q, D.dim_add_add_dim_inf B Q]

/-- **Pair-law cells have nonnegative mass** [OpenAI2026HamiltonianPermanent, Section 9.3]: for
`A' ⊆ A` and `B' ⊆ B` universally,
`dim_*(A ∩ B) - dim_*(A' ∩ B) - dim_*(A ∩ B') + dim_*(A' ∩ B') ≥ 0`. -/
theorem dim_cell_nonneg {A A' B B' : PPExpr K J e} (hA : A'.Le A) (hB : B'.Le B) :
    0 ≤ D.dim (A.inf B) - D.dim (A'.inf B) - D.dim (A.inf B') + D.dim (A'.inf B') := by
  have hmod := D.dim_add_add_dim_inf (A'.inf B) (A.inf B')
  have hsum : D.dim ((A'.inf B).add (A.inf B')) ≤ D.dim (A.inf B) := by
    refine D.dim_mono fun N _ _ S => ?_
    rw [PPExpr.eval_add, PPExpr.eval_inf, PPExpr.eval_inf, PPExpr.eval_inf]
    exact sup_le (inf_le_inf_right _ (hA N S)) (inf_le_inf_left _ (hB N S))
  have hint : D.dim ((A'.inf B).inf (A.inf B')) = D.dim (A'.inf B') := by
    refine D.dim_eq_of_le (fun N _ _ S => ?_) (fun N _ _ S => ?_)
    · simp only [PPExpr.eval_inf]
      exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
    · simp only [PPExpr.eval_inf]
      exact le_inf (le_inf inf_le_left (inf_le_right.trans (hB N S)))
        (le_inf (inf_le_left.trans (hA N S)) inf_le_right)
  linarith

/-- The zero expression has dimension zero. -/
theorem dim_zero_expr (e' : Type) [Fintype e'] : D.dim (PPExpr.zero e' : PPExpr K J e') = 0 := by
  classical
  refine le_antisymm ?_ (D.dim_nonneg _)
  calc D.dim (PPExpr.zero e' : PPExpr K J e')
      ≤ D.dim ((PPExpr.zero e' : PPExpr K J e').image (0 : Matrix e' e' K)) := by
        apply D.dim_mono
        intro N _ _ S
        rw [PPExpr.eval_zero]
        exact bot_le
    _ = 0 := D.dim_image_zero _

end DimCalculus

end Cslib.SubspaceExpr
