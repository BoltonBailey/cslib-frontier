/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
public import Mathlib.Data.Matrix.Block
import CslibFrontier.Foundations.Data.ENat.IInf
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive semidefinite rank, block-diagonal bounds, and rank-two collapse

Complex PSD factorizations `Cslib.ForMathlib.Matrix.HasPsdFactorization` and PSD rank
`Cslib.ForMathlib.Matrix.psdRank`, with `rk_psd ≤ rk_+`, `rk_ℝ ≤ rk_psd²`, block-diagonal bounds
(`Cslib.ForMathlib.Matrix.sum_rank_le_blockDiagonal`,
`Cslib.ForMathlib.Matrix.nonnegRank_blockDiagonal_le`,
`Cslib.ForMathlib.Matrix.sum_psdRank_le_blockDiagonal`), and rank-≤ 2 collapse
(`Cslib.ForMathlib.Matrix.nonnegRank_eq_rank_of_rank_le_two`,
`Cslib.ForMathlib.Matrix.psdRank_eq_rank_of_rank_le_two`).
-/

public section

open Matrix Finset
open scoped MatrixOrder ComplexOrder

namespace Cslib.ForMathlib.Matrix

variable {l m n o : Type*}

/-! ### 1. PSD factorizations and PSD rank -/

/-- `M` has a **complex PSD factorization** of size `q`: `q × q` complex PSD families `E i`, `F j`
with `Tr(E i * F j) = M i j`. -/
@[expose] def HasPsdFactorization (M : Matrix m n ℝ) (q : ℕ) : Prop :=
  ∃ (E : m → Matrix (Fin q) (Fin q) ℂ) (F : n → Matrix (Fin q) (Fin q) ℂ),
    (∀ i, (E i).PosSemidef) ∧ (∀ j, (F j).PosSemidef) ∧
    ∀ i j, (E i * F j).trace = (M i j : ℂ)

/-- The **complex PSD rank** `rk_psd M`: the least `q : ℕ` with a `q × q` PSD factorization, or
`⊤` if none exists. -/
noncomputable def psdRank (M : Matrix m n ℝ) : ℕ∞ :=
  ⨅ q : {q : ℕ // HasPsdFactorization M q}, (q.val : ℕ∞)

/-- Padding a PSD factorization by zeros enlarges its size to any `q' ≥ q`. -/
theorem HasPsdFactorization.mono {M : Matrix m n ℝ} {q q' : ℕ} (h : q ≤ q')
    (hM : HasPsdFactorization M q) : HasPsdFactorization M q' := by
  obtain ⟨E, F, hE, hF, hEF⟩ := hM
  let e : Fin q' ≃ Fin q ⊕ Fin (q' - q) :=
    (finCongr (Nat.add_sub_of_le h).symm).trans finSumFinEquiv.symm
  let pad (A : Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin q') (Fin q') ℂ :=
    (Matrix.fromBlocks A (0 : Matrix (Fin q) (Fin (q' - q)) ℂ) 0 0).submatrix e e
  have hpsd {A : Matrix (Fin q) (Fin q) ℂ} (hA : A.PosSemidef) : (pad A).PosSemidef := by
    refine PosSemidef.submatrix (Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩) _
    · ext a b
      cases a <;> cases b <;> simp only [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, star_zero]
      exact congrFun (congrFun hA.isHermitian.eq _) _
    · convert (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (x ∘ Sum.inl) using 1
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        mul_zero, Function.comp_apply]
  refine ⟨fun i => pad (E i), fun j => pad (F j),
    fun i => hpsd (hE i), fun j => hpsd (hF j), fun i j => ?_⟩
  dsimp only [pad]
  rw [Matrix.submatrix_mul_equiv,
    show ∀ X : Matrix (Fin q ⊕ Fin (q' - q)) (Fin q ⊕ Fin (q' - q)) ℂ,
      (X.submatrix e e).trace = X.trace from fun _ => Fintype.sum_equiv e _ _ fun _ => rfl,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.trace_fromBlocks,
    Matrix.trace_zero, hEF i j]

theorem HasPsdFactorization.psdRank_le {M : Matrix m n ℝ} {q : ℕ}
    (h : HasPsdFactorization M q) : psdRank M ≤ q :=
  iInf_le (fun r : {r : ℕ // HasPsdFactorization M r} => (r.val : ℕ∞)) ⟨q, h⟩
theorem le_psdRank_iff {M : Matrix m n ℝ} {c : ℕ∞} :
    c ≤ psdRank M ↔ ∀ q, HasPsdFactorization M q → c ≤ q := by
  simp only [psdRank, le_iInf_iff, Subtype.forall]
theorem psdRank_le_iff {M : Matrix m n ℝ} {q : ℕ} : psdRank M ≤ q ↔ HasPsdFactorization M q :=
  ⟨fun h => let ⟨⟨_, hr⟩, hrq⟩ := ENat.iInf_natCast_le_natCast_iff.mp h; hr.mono hrq,
    fun h => h.psdRank_le⟩
theorem HasPsdFactorization.nonneg {M : Matrix m n ℝ} {q : ℕ}
    (h : HasPsdFactorization M q) (i : m) (j : n) : 0 ≤ M i j := by
  obtain ⟨E, F, hE, hF, hEF⟩ := h
  have htr := (hE i).trace_mul_nonneg (hF j)
  rw [hEF i j] at htr; exact (Complex.nonneg_iff.mp htr).1
@[simp] theorem psdRank_zero : psdRank (0 : Matrix m n ℝ) = 0 :=
  nonpos_iff_eq_zero.mp <| psdRank_le_iff.mpr ⟨fun _ => 0, fun _ => 0, fun _ => PosSemidef.zero,
    fun _ => PosSemidef.zero, fun _ _ => by simp only [Matrix.mul_zero, Matrix.trace_zero,
      Matrix.zero_apply, Complex.ofReal_zero]⟩
theorem psdRank_eq_zero_iff {M : Matrix m n ℝ} : psdRank M = 0 ↔ M = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ psdRank_zero⟩
  obtain ⟨_, _, -, -, hEF⟩ := psdRank_le_iff.mp h.le
  ext i j; have h0 := hEF i j; rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at h0
  exact Complex.ofReal_eq_zero.mp h0.symm
theorem psdRank_submatrix_le (M : Matrix m n ℝ) (e₁ : l → m) (e₂ : o → n) :
    psdRank (M.submatrix e₁ e₂) ≤ psdRank M :=
  le_psdRank_iff.mpr fun _ ⟨E, F, hE, hF, hEF⟩ => psdRank_le_iff.mpr
    ⟨fun i => E (e₁ i), fun j => F (e₂ j), fun _ => hE _, fun _ => hF _, fun _ _ => hEF _ _⟩
theorem psdRank_submatrix_equiv (M : Matrix m n ℝ) (e₁ : l ≃ m) (e₂ : o ≃ n) :
    psdRank (M.submatrix e₁ e₂) = psdRank M :=
  le_antisymm (psdRank_submatrix_le M e₁ e₂) <| by
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using
      psdRank_submatrix_le (M.submatrix e₁ e₂) e₁.symm e₂.symm
theorem nonnegRank_submatrix_equiv {R : Type*} [Semiring R] [PartialOrder R]
    (M : Matrix m n R) (e₁ : l ≃ m) (e₂ : o ≃ n) :
    (M.submatrix e₁ e₂).nonnegRank = M.nonnegRank :=
  le_antisymm (nonnegRank_submatrix_le M e₁ e₂) <| by
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using
      nonnegRank_submatrix_le (M.submatrix e₁ e₂) e₁.symm e₂.symm

/-- Deleting all-zero rows and columns outside injective images preserves nonnegative rank. -/
theorem nonnegRank_submatrix_eq_of_eq_zero (M : Matrix m n ℝ) (e₁ : l ↪ m) (e₂ : o ↪ n)
    (hzero : ∀ i j, M i j ≠ 0 → (∃ a, e₁ a = i) ∧ (∃ b, e₂ b = j)) :
    (M.submatrix e₁ e₂).nonnegRank = M.nonnegRank := by
  classical
  refine le_antisymm (nonnegRank_submatrix_le M e₁ e₂) <|
    le_nonnegRank_iff.mpr fun _ ⟨T, U, hT, hU, hTU⟩ => nonnegRank_le_iff.mpr ?_
  refine ⟨Matrix.of fun i k => if h : ∃ a, e₁ a = i then T h.choose k else 0,
    Matrix.of fun k j => if h : ∃ b, e₂ b = j then U k h.choose else 0,
    fun _ _ => by dsimp only [Matrix.of_apply]; split_ifs <;> first | exact hT _ _ | exact le_rfl,
    fun _ _ => by dsimp only [Matrix.of_apply]; split_ifs <;> first | exact hU _ _ | exact le_rfl,
    ?_⟩
  ext i j; rw [Matrix.mul_apply]; simp only [Matrix.of_apply]
  by_cases hi : ∃ a, e₁ a = i
  · by_cases hj : ∃ b, e₂ b = j
    · simp only [hi, hj, ↓reduceDIte]
      have h1 := congrFun (congrFun hTU hi.choose) hj.choose
      rwa [Matrix.submatrix_apply, hi.choose_spec, hj.choose_spec] at h1
    · simp only [hj, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      by_contra hne; exact hj (hzero i j (Ne.symm hne)).2
  · simp only [hi, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
    by_contra hne; exact hi (hzero i j (Ne.symm hne)).1

theorem HasNonnegFactorization.hasPsdFactorization {M : Matrix m n ℝ} {r : ℕ}
    (h : M.HasNonnegFactorization (Fin r)) : HasPsdFactorization M r := by
  obtain ⟨T, U, hT, hU, rfl⟩ := h
  refine ⟨fun i => Matrix.diagonal (fun k => (T i k : ℂ)),
    fun j => Matrix.diagonal (fun k => (U k j : ℂ)),
    fun i => PosSemidef.diagonal fun k => Complex.nonneg_iff.mpr ⟨hT i k, rfl⟩,
    fun j => PosSemidef.diagonal fun k => Complex.nonneg_iff.mpr ⟨hU k j, rfl⟩, fun i j => ?_⟩
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Matrix.mul_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ => (Complex.ofReal_mul _ _).symm
/-- **PSD rank is at most nonnegative rank**: `rk_psd M ≤ rk_+ M`. -/
theorem psdRank_le_nonnegRank {M : Matrix m n ℝ} : psdRank M ≤ M.nonnegRank :=
  le_nonnegRank_iff.mpr fun _ h => (HasNonnegFactorization.hasPsdFactorization h).psdRank_le
theorem psdRank_ne_top_iff [Finite m] {M : Matrix m n ℝ} : psdRank M ≠ ⊤ ↔ ∀ i j, 0 ≤ M i j :=
  ⟨fun h i j => let ⟨_, hq⟩ := ENat.ne_top_iff_exists.mp h
      (psdRank_le_iff.mp hq.symm.le).nonneg i j,
    fun hM => ne_top_of_le_ne_top (nonnegRank_ne_top_iff.mpr hM) psdRank_le_nonnegRank⟩
/-- A pure-state Gram factorization `M i j = ‖∑ k, star (u i k) * v j k‖²` certifies
`HasPsdFactorization M q`. -/
theorem hasPsdFactorization_of_inner_sq {M : Matrix m n ℝ} {q : ℕ}
    (u : m → Fin q → ℂ) (v : n → Fin q → ℂ)
    (hM : ∀ i j, M i j = ‖∑ k : Fin q, star (u i k) * v j k‖ ^ 2) :
    HasPsdFactorization M q := by
  refine ⟨fun i => Matrix.vecMulVec (u i) (star (u i)),
    fun j => Matrix.vecMulVec (v j) (star (v j)),
    fun i => posSemidef_vecMulVec_self_star (u i),
    fun j => posSemidef_vecMulVec_self_star (v j), fun i j => ?_⟩
  rw [hM i j, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [show (∑ a, ∑ b, u i a * star (u i b) * (v j b * star (v j a))) =
      (∑ b, star (u i b) * v j b) * star (∑ a, star (u i a) * v j a) by
    rw [star_sum, Finset.sum_mul, Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [star_mul', star_star]; ring,
    mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-! ### 2. Real rank is at most the square of PSD rank -/

theorem HasPsdFactorization.rank_le_sq [Finite n] {M : Matrix m n ℝ} {q : ℕ}
    (h : HasPsdFactorization M q) : M.rank ≤ q ^ 2 := by
  obtain ⟨E, F, hE, hF, hEF⟩ := h
  let T : Matrix m (Fin q × Fin q) ℝ := Matrix.of fun i p =>
    if p.fst ≤ p.snd then (E i p.fst p.snd).re else (E i p.fst p.snd).im
  let U : Matrix (Fin q × Fin q) n ℝ := Matrix.of fun p j =>
    if p.fst ≤ p.snd then (if p.fst = p.snd then 1 else 2) * (F j p.fst p.snd).re
    else 2 * (F j p.fst p.snd).im
  have hTU : T * U = M := by
    ext i j
    rw [show M i j = ((E i * F j).trace).re by rw [hEF i j, Complex.ofReal_re],
      Matrix.mul_apply, Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    have hE_h (a b : Fin q) : E i b a = star (E i a b) :=
      (congrFun (congrFun (hE i).isHermitian.eq b) a).symm
    have hF_h (a b : Fin q) : F j b a = star (F j a b) :=
      (congrFun (congrFun (hF j).isHermitian.eq b) a).symm
    have hre (a b : Fin q) : (E i a b * F j b a).re =
        (E i a b).re * (F j a b).re + (E i a b).im * (F j a b).im := by
      rw [hF_h a b, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have hsw (a b : Fin q) : (E i b a * F j a b).re = (E i a b * F j b a).re := by
      rw [hE_h a b, hF_h b a, Complex.star_def, Complex.mul_re, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.conj_re, Complex.conj_im]; ring
    have hlt {a b : Fin q} (hab : a < b) : T i (a, b) * U (a, b) j + T i (b, a) * U (b, a) j =
        (E i a b * F j b a).re + (E i b a * F j a b).re := by
      simp only [T, U, Matrix.of_apply, hab.le, hab.ne, not_le_of_gt hab, ↓reduceIte,
        show (E i b a).im = -(E i a b).im by rw [hE_h a b, Complex.star_def, Complex.conj_im],
        show (F j b a).im = -(F j a b).im by rw [hF_h a b, Complex.star_def, Complex.conj_im],
        hsw, hre]; ring
    have h2eq : (∑ a, ∑ b, T i (a, b) * U (a, b) j) + (∑ a, ∑ b, T i (b, a) * U (b, a) j) =
        (∑ a, ∑ b, (E i a b * F j b a).re) + (∑ a, ∑ b, (E i b a * F j a b).re) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact hlt hab
      · have him : (E i a a).im = 0 := by
          have := congrArg Complex.im (hE_h a a); rw [Complex.star_def, Complex.conj_im] at this
          linarith
        simp only [T, U, Matrix.of_apply, le_refl, ↓reduceIte, hre, him, zero_mul, add_zero,
          one_mul]
      · rw [add_comm, add_comm (E i a b * F j b a).re]; exact hlt hba
    rw [Finset.sum_comm (f := fun a b => T i (b, a) * U (b, a) j),
      Finset.sum_comm (f := fun a b => (E i b a * F j a b).re)] at h2eq
    linarith
  exact hTU ▸ (rank_mul_le_right T U).trans
    ((rank_le_card_height U).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin, sq]))

/-- **Quadratic rank bound**: `rk_ℝ M ≤ (rk_psd M)²` in `ℕ∞`. -/
theorem rank_le_psdRank_sq [Finite n] {M : Matrix m n ℝ} : (M.rank : ℕ∞) ≤ psdRank M ^ 2 := by
  by_cases htop : psdRank M = ⊤
  · rw [htop, sq]; have : (⊤ : ℕ∞) * ⊤ = ⊤ := WithTop.top_mul_top; rw [this]; exact le_top
  · obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hq]; exact_mod_cast (psdRank_le_iff.mp hq.symm.le).rank_le_sq
/-! ### 3. Block-diagonal rank bounds for real, nonnegative, and PSD rank -/
private lemma finrank_iSup_finset_of_disjoint {K V ι : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (S : ι → Submodule K V)
    (hdisj : ∀ a (s : Finset ι), a ∉ s → S a ⊓ (⨆ b ∈ s, S b) = ⊥) (s : Finset ι) :
    ∑ k ∈ s, Module.finrank K (S k) = Module.finrank K (⨆ k ∈ s, S k : Submodule K V) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ k ∈ (∅ : Finset ι), S k : Submodule K V) = ⊥ :=
      bot_unique (iSup₂_le fun _ h => (Finset.notMem_empty _ h).elim)
    rw [hbot, finrank_bot, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, Finset.iSup_insert]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ k ∈ s, S k)
    rw [hdisj a s ha, finrank_bot, add_zero] at h; exact h.symm

/-- **Block-diagonal superadditivity of real rank**: `∑_k rk_ℝ(B k) ≤ rk_ℝ(⨁_k B k)`. -/
theorem sum_rank_le_blockDiagonal [Fintype o] [DecidableEq o] [Finite m] [Finite n]
    (B : o → Matrix m n ℝ) : ∑ k : o, (B k).rank ≤ (Matrix.blockDiagonal B).rank := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  let ι (k : o) : (m → ℝ) →ₗ[ℝ] (m × o → ℝ) :=
    { toFun := fun v p => if p.snd = k then v p.fst else 0
      map_add' := fun _ _ => funext fun p => by simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ => funext fun p => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
  let S (k : o) : Submodule ℝ (m × o → ℝ) := (LinearMap.range (B k).mulVecLin).map (ι k)
  have hS_zero (k : o) {v : m × o → ℝ} (hv : v ∈ S k) (i : m) {k' : o} (hne : k' ≠ k) :
      v (i, k') = 0 := by
    obtain ⟨_, _, rfl⟩ := hv; simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_right hne]
  have hle : (⨆ k ∈ (Finset.univ : Finset o), S k) ≤
      LinearMap.range (Matrix.blockDiagonal B).mulVecLin := by
    refine iSup₂_le fun k _ => ?_; rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨fun p => if p.snd = k then y p.fst else 0, ?_⟩; ext ⟨i, k'⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right,
      ι, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single k']
    · by_cases hk : k' = k
      · subst hk; simp only [↓reduceIte, Matrix.blockDiagonal_apply_eq]
      · simp only [hk, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => by
        rw [Matrix.blockDiagonal_apply_ne _ _ _ hne.symm, zero_mul]
    · exact fun hm => absurd (Finset.mem_univ k') hm
  have hdisj (a : o) (s : Finset o) (has : a ∉ s) : S a ⊓ (⨆ b ∈ s, S b) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v ⟨hva, hvs⟩; funext ⟨i, k⟩
    by_cases hka : k = a
    · subst hka; exact LinearMap.mem_ker.mp ((iSup₂_le fun b hb _ hy =>
        hS_zero b hy i fun h => has (h ▸ hb) : (⨆ b ∈ s, S b) ≤
          LinearMap.ker (LinearMap.proj (i, k))) hvs)
    · exact hS_zero a hva i hka
  rw [Finset.sum_congr rfl fun k _ => (by
        rw [← Matrix.finrank_range_mulVecLin]
        exact (Submodule.equivMapOfInjective (ι k) (fun _ _ h => funext fun i => by
          simpa only [ι, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte] using congrFun h (i, k))
          _).finrank_eq : (B k).rank = Module.finrank ℝ (S k)),
      finrank_iSup_finset_of_disjoint S hdisj Finset.univ, ← Matrix.finrank_range_mulVecLin]
  exact Submodule.finrank_mono hle

/-- **Block-diagonal subadditivity of nonnegative rank**: `rk_+(⨁_k B k) ≤ ∑_k rk_+(B k)`. -/
theorem nonnegRank_blockDiagonal_le [Fintype o] [DecidableEq o] [Finite m]
    (B : o → Matrix m n ℝ) : (Matrix.blockDiagonal B).nonnegRank ≤ ∑ k : o, (B k).nonnegRank := by
  classical
  by_cases hnn : ∀ k i j, 0 ≤ B k i j
  · choose r hr using fun k : o => ENat.ne_top_iff_exists.mp (nonnegRank_ne_top_iff.mpr (hnn k))
    choose T U hT hU hTU using fun k : o => nonnegRank_le_iff.mp (hr k).symm.le
    rw [show (∑ k : o, (B k).nonnegRank) = ((∑ k : o, r k : ℕ) : ℕ∞) by
      simp_rw [← hr, Nat.cast_sum]]
    have hblock : (Matrix.blockDiagonal B).HasNonnegFactorization (Σ k : o, Fin (r k)) := by
      refine ⟨Matrix.of fun ik p => if ik.snd = p.fst then T p.fst ik.fst p.snd else 0,
        Matrix.of fun p jk => if p.fst = jk.snd then U p.fst p.snd jk.fst else 0,
        fun _ _ => by
          dsimp only [Matrix.of_apply]; split_ifs <;> first | exact hT _ _ _ | exact le_rfl,
        fun _ _ => by
          dsimp only [Matrix.of_apply]; split_ifs <;> first | exact hU _ _ _ | exact le_rfl, ?_⟩
      ext ⟨i, k⟩ ⟨j, k'⟩; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.blockDiagonal_apply]
      rw [Fintype.sum_sigma]
      by_cases hkk : k = k'
      · subst hkk; rw [ite_eq_left rfl, Finset.sum_eq_single k]
        · simp only [↓reduceIte, ← hTU k, Matrix.mul_apply]
        · intro _ _ hck; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hck]
        · exact fun hm => absurd (Finset.mem_univ k) hm
      · rw [ite_eq_right hkk]; refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun _ _ => ?_
        by_cases hkc : k = c
        · subst hkc; simp only [hkk, ↓reduceIte, mul_zero]
        · simp only [hkc, ↓reduceIte, zero_mul]
    simpa only [Fintype.card_sigma, Fintype.card_fin] using hblock.nonnegRank_le
  · push Not at hnn; obtain ⟨k, i, j, hij⟩ := hnn
    have htop : (B k).nonnegRank = ⊤ := by
      by_contra hne; linarith [nonnegRank_ne_top_iff.mp hne i j]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), htop, top_add]; exact le_top

/-- **Block-diagonal superadditivity of complex PSD rank**: `∑_k rk_psd(B k) ≤ rk_psd(⨁_k B k)`. -/
theorem sum_psdRank_le_blockDiagonal [Fintype o] [DecidableEq o] [Finite m] [Finite n]
    (B : o → Matrix m n ℝ) : ∑ k : o, psdRank (B k) ≤ psdRank (Matrix.blockDiagonal B) := by
  classical
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  refine le_psdRank_iff.mpr fun Q hQ => ?_
  have hnn : ∀ k i j, 0 ≤ B k i j := fun k i j => by
    simpa only [Matrix.blockDiagonal_apply_eq] using hQ.nonneg (i, k) (j, k)
  obtain ⟨E', F', hE', hF', hEF'⟩ := hQ
  choose q hq using fun k : o => ENat.ne_top_iff_exists.mp (psdRank_ne_top_iff.mpr (hnn k))
  rw [show (∑ k : o, psdRank (B k)) = ((∑ k : o, q k : ℕ) : ℕ∞) by simp_rw [← hq, Nat.cast_sum]]
  let H := EuclideanSpace ℂ (Fin Q)
  let linE (i : m) (k : o) : H →ₗ[ℂ] H := Matrix.toEuclideanLin (E' (i, k))
  let linF (j : n) (k : o) : H →ₗ[ℂ] H := Matrix.toEuclideanLin (F' (j, k))
  let V (k : o) : Submodule ℂ H := ⨆ i, LinearMap.range (linE i k)
  let W (k : o) : Submodule ℂ H := ⨆ j, LinearMap.range (linF j k)
  let Wall : Submodule ℂ H := ⨆ k, W k
  let V0 (k : o) : Submodule ℂ H := V k ⊓ Wallᗮ; let Bsub (k : o) : Submodule ℂ H := V k ⊓ (V0 k)ᗮ
  have hherm_inner (A : Matrix (Fin Q) (Fin Q) ℂ) (hA : A.IsHermitian) (x y : H) :
      inner ℂ (Matrix.toEuclideanLin A x) y = inner ℂ x (Matrix.toEuclideanLin A y) := by
    have him (u v : H) : inner ℂ u (Matrix.toEuclideanLin A v) = star u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
      rw [PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [RCLike.inner_apply, Pi.star_apply, Complex.star_def, mul_comm]; rfl
    rw [← inner_conj_symm (x := Matrix.toEuclideanLin A x) (y := y), him, him]
    have h2 : star (star y.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) = star x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
        have hba : star (A a b) = A b a := congrFun (congrFun hA.eq b) a; rw [hba]; ring
    simpa only [Complex.star_def] using h2
  have hVW_orth {k₁ k₂ : o} (hne : k₁ ≠ k₂) : V k₁ ≤ (W k₂)ᗮ := by
    refine iSup_le fun i => ?_; rintro _ ⟨u, rfl⟩; rw [Submodule.mem_orthogonal]; intro w hw
    have hker : W k₂ ≤ LinearMap.ker (innerSL ℂ (linE i k₁ u)).toLinearMap := by
      refine iSup_le fun j => ?_; rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker]; change inner ℂ (linE i k₁ u) (linF j k₂ v) = 0
      rw [hherm_inner _ (hE' (i, k₁)).isHermitian]
      have hmul0 : E' (i, k₁) * F' (j, k₂) = 0 :=
        ((hE' (i, k₁)).trace_mul_eq_zero_iff (hF' (j, k₂))).mp <| by
          rw [hEF' (i, k₁) (j, k₂), Matrix.blockDiagonal_apply, ite_eq_right hne,
            Complex.ofReal_zero]
      have hcomp : Matrix.toEuclideanLin (E' (i, k₁)) (Matrix.toEuclideanLin (F' (j, k₂)) v) =
          0 := by
        ext a; change ((E' (i, k₁)) *ᵥ ((F' (j, k₂)) *ᵥ v.ofLp)) a = 0
        rw [Matrix.mulVec_mulVec, hmul0, Matrix.zero_mulVec, Pi.zero_apply]
      rw [hcomp, inner_zero_right]
    exact inner_eq_zero_symm.mp (LinearMap.mem_ker.mp (hker hw))
  have hBsub_disj (k : o) (s : Finset o) (hks : k ∉ s) : Bsub k ⊓ (⨆ k' ∈ s, Bsub k') = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x ⟨hxB, hxRest⟩
    have hxWk_orth : x ∈ (W k)ᗮ := (iSup₂_le fun _ hk' =>
      le_trans inf_le_left (hVW_orth fun he => hks (by subst he; exact hk'))) hxRest
    have hxWall_orth : x ∈ Wallᗮ := (Submodule.mem_orthogonal _ _).mpr fun w hw =>
      inner_eq_zero_symm.mp (LinearMap.mem_ker.mp ((iSup_le fun k' y hy => by
        rw [LinearMap.mem_ker]; change inner ℂ x y = 0
        by_cases hkk' : k = k'
        · subst hkk'; exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hxWk_orth y hy)
        · exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp (hVW_orth hkk' hxB.1) y hy)
        : Wall ≤ LinearMap.ker (innerSL ℂ x).toLinearMap) hw))
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hxB.2 x ⟨hxB.1, hxWall_orth⟩)
  have hq_le (k : o) : q k ≤ Module.finrank ℂ (Bsub k) := by
    let d := Module.finrank ℂ (Bsub k); let b := stdOrthonormalBasis ℂ (Bsub k)
    let U : Matrix (Fin d) (Fin Q) ℂ := Matrix.of fun a r => star ((b a : H).ofLp r)
    have hproj_eq (v : H) :
        Matrix.toEuclideanLin (Uᴴ * U) v = (Bsub k).orthogonalProjectionOnto v := by
      have hsum : ∑ a : Fin d, inner ℂ (b a : H) v • (b a : H) =
          ((Bsub k).orthogonalProjectionOnto v : H) := by
        have hval := congrArg (Bsub k).subtype (b.sum_repr ((Bsub k).orthogonalProjectionOnto v))
        rw [map_sum] at hval; change _ = (Bsub k).subtype ((Bsub k).orthogonalProjectionOnto v)
        rw [← hval]
        exact Finset.sum_congr rfl fun a _ => by
          rw [map_smul, b.repr_apply_apply, Submodule.coe_subtype,
            Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b a) v]
      rw [← hsum]; ext r; change ((Uᴴ * U) *ᵥ v.ofLp) r = _
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, U,
        Matrix.of_apply, star_star, Finset.sum_mul]
      rw [Finset.sum_comm, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by rw [RCLike.inner_apply, Complex.star_def]; ring
    have hV_split : Bsub k ⊔ V0 k = V k := by
      refine le_antisymm (sup_le inf_le_left inf_le_left) fun v hv => ?_
      have hpV0 := ((V0 k).orthogonalProjectionOnto v).property
      have hsub_orth : v - ((V0 k).orthogonalProjectionOnto v : H) ∈ (V0 k)ᗮ := by
        rw [Submodule.mem_orthogonal]; intro u hu
        have h1 : inner ℂ u ((V0 k).orthogonalProjectionOnto v : H) = inner ℂ u v :=
          Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := V0 k) ⟨u, hu⟩ v
        rw [inner_sub_right, h1, sub_self]
      rw [← sub_add_cancel v ((V0 k).orthogonalProjectionOnto v : H)]
      exact Submodule.add_mem_sup ⟨(V k).sub_mem hv hpV0.1, hsub_orth⟩ hpV0
    have hFE_proj (i : m) (j : n) : F' (j, k) * (Uᴴ * U) * E' (i, k) = F' (j, k) * E' (i, k) := by
      refine Matrix.toEuclideanLin.injective ?_; ext v r
      have hv_mem : linE i k v ∈ Bsub k ⊔ V0 k := by
        rw [hV_split]; exact le_iSup (fun i' => LinearMap.range (linE i' k)) i ⟨v, rfl⟩
      obtain ⟨b₁, hb₁, v₀, hv₀, hbv⟩ := Submodule.mem_sup.mp hv_mem
      have hproj_bv : (Bsub k).orthogonalProjectionOnto (linE i k v) = ⟨b₁, hb₁⟩ := by
        rw [← hbv, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨b₁, hb₁⟩,
          (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := Bsub k)).mpr
            ((Submodule.mem_orthogonal _ _).mpr fun _ hy =>
              inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hy.2 v₀ hv₀)), add_zero]
      have hkill : linF j k v₀ = 0 := by
        have h3 := (Submodule.mem_orthogonal _ _).mp (Submodule.orthogonal_le (le_iSup W k) hv₀.2)
          _ (le_iSup (fun j' => LinearMap.range (linF j' k)) j ⟨linF j k v₀, rfl⟩)
        rw [hherm_inner _ (hF' (j, k)).isHermitian] at h3
        exact inner_self_eq_zero.mp (inner_eq_zero_symm.mp h3)
      have hact1 : Matrix.toEuclideanLin (F' (j, k) * (Uᴴ * U) * E' (i, k)) v = linF j k b₁ := by
        rw [show Matrix.toEuclideanLin (F' (j, k) * (Uᴴ * U) * E' (i, k)) v =
            linF j k (Matrix.toEuclideanLin (Uᴴ * U) (linE i k v)) by
          ext s; change ((F' (j, k) * (Uᴴ * U) * E' (i, k)) *ᵥ v.ofLp) s = _
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; rfl, hproj_eq, hproj_bv]
      have hact2 : Matrix.toEuclideanLin (F' (j, k) * E' (i, k)) v = linF j k b₁ := by
        rw [show Matrix.toEuclideanLin (F' (j, k) * E' (i, k)) v = linF j k (linE i k v) by
          ext s; change ((F' (j, k) * E' (i, k)) *ᵥ v.ofLp) s = _; rw [← Matrix.mulVec_mulVec]; rfl,
          ← hbv, map_add, hkill, add_zero]
      exact congrArg (fun x : H => x.ofLp r) (hact1.trans hact2.symm)
    have hEF_proj (i : m) (j : n) : E' (i, k) * (Uᴴ * U) * F' (j, k) = E' (i, k) * F' (j, k) := by
      have hH := congrArg Matrix.conjTranspose (hFE_proj i j)
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (hE' (i, k)).isHermitian.eq, (hF' (j, k)).isHermitian.eq, Matrix.mul_assoc] at hH
      simpa only [Matrix.mul_assoc] using hH
    have hfac_k : HasPsdFactorization (B k) d :=
      ⟨fun i => U * E' (i, k) * Uᴴ, fun j => U * F' (j, k) * Uᴴ,
        fun i => (hE' (i, k)).mul_mul_conjTranspose_same U,
        fun j => (hF' (j, k)).mul_mul_conjTranspose_same U, fun i j => by
          have ha1 : U * E' (i, k) * Uᴴ * (U * F' (j, k) * Uᴴ) =
              (U * E' (i, k) * Uᴴ * (U * F' (j, k))) * Uᴴ := by simp only [Matrix.mul_assoc]
          have ha2 : Uᴴ * (U * E' (i, k) * Uᴴ * (U * F' (j, k))) =
              (Uᴴ * U) * (E' (i, k) * (Uᴴ * U) * F' (j, k)) := by simp only [Matrix.mul_assoc]
          have ha3 : F' (j, k) * (Uᴴ * U * E' (i, k)) = F' (j, k) * (Uᴴ * U) * E' (i, k) := by
            simp only [Matrix.mul_assoc]
          rw [ha1, Matrix.trace_mul_comm, ha2, hEF_proj i j, ← Matrix.mul_assoc,
            Matrix.trace_mul_comm _ (F' (j, k)), ha3, hFE_proj i j, Matrix.trace_mul_comm,
            hEF' (i, k) (j, k), Matrix.blockDiagonal_apply_eq]⟩
    have hle := hfac_k.psdRank_le; rw [← hq k] at hle; exact_mod_cast hle
  exact_mod_cast (Finset.sum_le_sum fun k _ => hq_le k).trans <|
    (finrank_iSup_finset_of_disjoint Bsub hBsub_disj Finset.univ).le.trans <|
      (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin

/-! ### 4. Rank-≤ 2 collapse: `rk_+ = rk_psd = rk_ℝ` -/

private lemma finrank_span_rows [Finite m] [Finite n] (M : Matrix m n ℝ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range M.row)) = M.rank := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  change Module.finrank ℝ (Submodule.span ℝ (Set.range Mᵀ.col)) = M.rank
  rw [Matrix.finrank_span_range_col, Matrix.rank_transpose]

private theorem nonnegRank_le_one_of_rank_eq_one [Finite m] [Finite n]
    {M : Matrix m n ℝ} (hM : ∀ i j, 0 ≤ M i j) (hr : M.rank = 1) : M.nonnegRank ≤ 1 := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  obtain ⟨i₀, j₀, h0⟩ : ∃ i₀ j₀, M i₀ j₀ ≠ 0 := by
    by_contra h; push Not at h
    have hM0 : M = 0 := Matrix.ext h; rw [hM0, Matrix.rank_zero] at hr; exact zero_ne_one hr
  have hne0 : M.row i₀ ≠ 0 := fun h => h0 (congrFun h j₀)
  have hspan : Submodule.span ℝ (Set.range M.row) =
      Submodule.span ℝ ({M.row i₀} : Set (n → ℝ)) := by
    have hle : Submodule.span ℝ ({M.row i₀} : Set (n → ℝ)) ≤ Submodule.span ℝ (Set.range M.row) :=
      Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨i₀, rfl⟩)
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_singleton hne0, finrank_span_rows, hr])).symm
  refine nonnegRank_le_iff.mpr ⟨Matrix.of fun i _ => M i j₀ / M i₀ j₀, Matrix.of fun _ j => M i₀ j,
    fun i _ => div_nonneg (hM i j₀) (lt_of_le_of_ne (hM i₀ j₀) h0.symm).le, fun _ j => hM i₀ j, ?_⟩
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_one]; simp only [Matrix.of_apply]
  have hmem : M.row i ∈ Submodule.span ℝ ({M.row i₀} : Set (n → ℝ)) := by
    rw [← hspan]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hj := congrFun hc j; rwa [eq_div_of_mul_eq h0 (congrFun hc j₀)] at hj

private theorem nonnegRank_le_two_of_rank_eq_two [Finite m] [Finite n]
    {M : Matrix m n ℝ} (hM : ∀ i j, 0 ≤ M i j) (hr : M.rank = 2) : M.nonnegRank ≤ 2 := by
  classical
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  have hdim_row : Module.finrank ℝ (Submodule.span ℝ (Set.range M.row)) = 2 := by
    rw [finrank_span_rows, hr]
  obtain ⟨i₁, hi1_ne⟩ : ∃ i₁ : m, M.row i₁ ≠ 0 := by
    by_contra h; push Not at h
    rw [Submodule.span_eq_bot.mpr (by rintro _ ⟨i, rfl⟩; exact h i), finrank_bot] at hdim_row
    exact absurd hdim_row (by decide)
  obtain ⟨i₂, hi2_nmem⟩ : ∃ i₂ : m, M.row i₂ ∉ Submodule.span ℝ ({M.row i₁} : Set (n → ℝ)) := by
    by_contra h; push Not at h
    have hfin := Submodule.finrank_mono (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i) :
      Submodule.span ℝ (Set.range M.row) ≤ Submodule.span ℝ ({M.row i₁} : Set (n → ℝ)))
    rw [hdim_row, finrank_span_singleton hi1_ne] at hfin; omega
  have hli : LinearIndependent ℝ ![M.row i₁, M.row i₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
    have hc1 : c 1 = 0 := by
      by_contra h1; apply hi2_nmem
      refine Submodule.mem_span_singleton.mpr ⟨-(c 0 / c 1), funext fun j => ?_⟩
      have hj := congrFun hc j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      field_simp [h1]; linarith
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero] at hc; exact (smul_eq_zero.mp hc).resolve_right hi1_ne
    intro k; fin_cases k <;> assumption
  have hi2_ne : M.row i₂ ≠ 0 := hli.ne_zero 1
  let rowSum (i : m) : ℝ := ∑ j : n, M i j
  have hrowSum_pos (i : m) (hi : M.row i ≠ 0) : 0 < rowSum i := by
    obtain ⟨j, hj⟩ : ∃ j, M i j ≠ 0 := by by_contra h; push Not at h; exact hi (funext h)
    exact lt_of_lt_of_le (lt_of_le_of_ne (hM i j) hj.symm)
      (Finset.single_le_sum (fun j' _ => hM i j') (Finset.mem_univ j))
  let normRow (i : m) : n → ℝ := (rowSum i)⁻¹ • M.row i
  have hspan_raw : Submodule.span ℝ (Set.range ![M.row i₁, M.row i₂]) =
      Submodule.span ℝ (Set.range M.row) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_)
      ((finrank_span_eq_card hli).trans ((Fintype.card_fin 2).trans hdim_row.symm))
    rintro _ ⟨k, rfl⟩; fin_cases k
    · exact Submodule.subset_span ⟨i₁, rfl⟩
    · exact Submodule.subset_span ⟨i₂, rfl⟩
  have hex_t (i : m) (hi : M.row i ≠ 0) :
      ∃ t : ℝ, normRow i = (1 - t) • normRow i₁ + t • normRow i₂ := by
    have hmem : M.row i ∈ Submodule.span ℝ (Set.range ![M.row i₁, M.row i₂]) := by
      rw [hspan_raw]; exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
    have hsum : c 0 * rowSum i₁ + c 1 * rowSum i₂ = rowSum i := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Matrix.row_apply] using congrArg (fun v : n → ℝ => ∑ j : n, v j) hc
    refine ⟨c 1 * rowSum i₂ / rowSum i, funext fun j => ?_⟩
    have hj := congrFun hc j
    simp only [normRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] at hj ⊢
    have hri := (hrowSum_pos i hi).ne'; have hr1 := (hrowSum_pos i₁ hi1_ne).ne'
    have hr2 := (hrowSum_pos i₂ hi2_ne).ne'
    rw [← hj]; field_simp [hri, hr1, hr2]; linear_combination M i₁ j * hsum
  let S : Finset m := Finset.univ.filter fun i => M.row i ≠ 0
  let t (i : m) : ℝ := if hi : M.row i ≠ 0 then (hex_t i hi).choose else 0
  have ht_spec {i : m} (hi : M.row i ≠ 0) :
      normRow i = (1 - t i) • normRow i₁ + t i • normRow i₂ := by
    rw [show t i = (hex_t i hi).choose from dite_eq_left hi]; exact (hex_t i hi).choose_spec
  have hi1S : i₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi1_ne⟩
  have hi2S : i₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hi2_ne⟩
  obtain ⟨imin, himinS, hmin⟩ := Finset.exists_min_image S t ⟨i₁, hi1S⟩
  obtain ⟨imax, himaxS, hmax⟩ := Finset.exists_max_image S t ⟨i₂, hi2S⟩
  have hdiff_pos : 0 < t imax - t imin := by
    have hne_t : t i₁ ≠ t i₂ := fun h => hi2_nmem <| by
      have hnorm_eq := (ht_spec hi1_ne).trans
        ((congrArg (fun s : ℝ => (1 - s) • normRow i₁ + s • normRow i₂) h).trans
          (ht_spec hi2_ne).symm)
      refine Submodule.mem_span_singleton.mpr ⟨rowSum i₂ / rowSum i₁, funext fun j => ?_⟩
      have hj := congrFun hnorm_eq j
      simp only [normRow, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] at hj ⊢
      have hr1 := (hrowSum_pos i₁ hi1_ne).ne'; have hr2 := (hrowSum_pos i₂ hi2_ne).ne'
      field_simp [hr1, hr2] at hj ⊢; linarith
    rcases lt_or_gt_of_ne hne_t with hlt | hgt <;>
      linarith [hmin i₁ hi1S, hmin i₂ hi2S, hmax i₁ hi1S, hmax i₂ hi2S]
  let lam (i : m) : ℝ := (t i - t imin) / (t imax - t imin)
  refine nonnegRank_le_iff.mpr ⟨
    Matrix.of fun i k =>
      if M.row i = 0 then 0 else if k = 0 then rowSum i * (1 - lam i) else rowSum i * lam i,
    Matrix.of fun k j => if k = 0 then normRow imin j else normRow imax j,
    fun i k => by
      dsimp only [Matrix.of_apply]; by_cases hi : M.row i = 0
      · simp only [hi, ↓reduceIte, le_rfl]
      · simp only [hi, ↓reduceIte]
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hlam0 : 0 ≤ lam i := div_nonneg (by linarith [hmin i hiS]) hdiff_pos.le
        have hlam1 : lam i ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith [hmax i hiS])
        split_ifs
        · exact mul_nonneg (hrowSum_pos i hi).le (by linarith)
        · exact mul_nonneg (hrowSum_pos i hi).le hlam0,
    fun _ j => by
      dsimp only [Matrix.of_apply]; split_ifs <;>
        exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => hM _ _)) (hM _ j), ?_⟩
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  by_cases hi : M.row i = 0
  · have hij : M i j = 0 := congrFun hi j; simp only [hi, ↓reduceIte, zero_mul, add_zero, hij]
  · simp only [hi, ↓reduceIte]
    have hcomb : (1 - lam i) * normRow imin j + lam i * normRow imax j = normRow i j := by
      have h1 := congrFun (ht_spec (Finset.mem_filter.mp himinS).2) j
      have h2 := congrFun (ht_spec (Finset.mem_filter.mp himaxS).2) j
      have h3 := congrFun (ht_spec hi) j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
      rw [h1, h2, h3]; dsimp only [lam]; field_simp [hdiff_pos.ne']; ring
    rw [show rowSum i * (1 - lam i) * normRow imin j + rowSum i * lam i * normRow imax j =
      rowSum i * ((1 - lam i) * normRow imin j + lam i * normRow imax j) by ring, hcomb]
    simp only [normRow, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
    rw [← mul_assoc, mul_inv_cancel₀ (hrowSum_pos i hi).ne', one_mul]

/-- **Rank-≤ 2 nonnegative collapse**: `rk_+ M = rk_ℝ M` for nonnegative `M` with `M.rank ≤ 2`. -/
theorem nonnegRank_eq_rank_of_rank_le_two [Finite m] [Finite n]
    {M : Matrix m n ℝ} (hM : ∀ i j, 0 ≤ M i j) (hr : M.rank ≤ 2) :
    M.nonnegRank = (M.rank : ℕ∞) := by
  classical
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  refine le_antisymm ?_ rank_le_nonnegRank
  interval_cases h : M.rank
  · have hM0 : M = 0 := by
      have hbot : LinearMap.range M.mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp (by rw [Matrix.finrank_range_mulVecLin]; exact h)
      ext i j; have hmem : M.mulVecLin (Pi.single j (1 : ℝ)) ∈ (⊥ : Submodule ℝ (m → ℝ)) :=
        hbot ▸ LinearMap.mem_range_self M.mulVecLin (Pi.single j (1 : ℝ))
      change M i j = 0
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_single, Pi.smul_apply,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one, Matrix.col_apply,
        Pi.zero_apply] using congrFun ((Submodule.mem_bot ℝ).mp hmem) i
    rw [hM0, nonnegRank_zero]; rfl
  · exact nonnegRank_le_one_of_rank_eq_one hM h
  · exact nonnegRank_le_two_of_rank_eq_two hM h

/-- **Rank-≤ 2 PSD collapse**: `rk_psd M = rk_ℝ M` for nonnegative `M` with `M.rank ≤ 2`. -/
theorem psdRank_eq_rank_of_rank_le_two [Finite m] [Finite n]
    {M : Matrix m n ℝ} (hM : ∀ i j, 0 ≤ M i j) (hr : M.rank ≤ 2) :
    psdRank M = (M.rank : ℕ∞) := by
  refine le_antisymm (psdRank_le_nonnegRank.trans (nonnegRank_eq_rank_of_rank_le_two hM hr).le) ?_
  have hsq : (M.rank : ℕ∞) ≤ psdRank M ^ 2 := rank_le_psdRank_sq
  obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp (psdRank_ne_top_iff.mpr hM); rw [← hq] at hsq ⊢
  have hqnat : M.rank ≤ q ^ 2 := by exact_mod_cast hsq
  exact_mod_cast (show M.rank ≤ q by interval_cases M.rank <;> nlinarith)

/-- If an entrywise nonnegative matrix has PSD rank `1`, then its nonnegative rank is `1`. -/
theorem nonnegRank_eq_one_of_psdRank_eq_one [Finite m] [Finite n]
    {M : Matrix m n ℝ} (hM : ∀ i j, 0 ≤ M i j) (h1 : psdRank M = 1) : M.nonnegRank = 1 := by
  have hr : M.rank ≤ 1 := by
    have hsq := rank_le_psdRank_sq (M := M); rw [h1] at hsq; exact_mod_cast hsq
  have hr_ne : M.rank ≠ 0 := fun h0 => by
    have hnn := nonnegRank_eq_rank_of_rank_le_two hM (by omega); rw [h0] at hnn
    have hM0 : M = 0 := nonnegRank_eq_zero_iff.mp (by simpa only [Nat.cast_zero] using hnn)
    rw [hM0, psdRank_zero] at h1; exact zero_ne_one h1
  rw [nonnegRank_eq_rank_of_rank_le_two hM (by omega), show M.rank = 1 by omega]; rfl

end Cslib.ForMathlib.Matrix
