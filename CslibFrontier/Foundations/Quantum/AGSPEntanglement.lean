/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DetectabilityLemma
public import CslibFrontier.Foundations.Quantum.ErrorCorrection.KnillLaflamme
public import Mathlib.Analysis.CStarAlgebra.Matrix
import CslibFrontier.Foundations.Data.Fin.Prefix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Fin.Tuple.Sort

/-!
# AGSP Entanglement-Rank / Schmidt-Tail Bounds (Arad–Landau–Vazirani 2012)

This module formalizes the **Arad–Landau–Vazirani (2012) Approximate Ground State Projection
(AGSP) product-state overlap bootstrap** ([AradLandauVazirani2012], arXiv:1111.2970v2, §II.B
Fact II.2 p. 4 and §III Definition III.1 and Lemma III.2 p. 6), together with the exponential
Schmidt-tail decay step from the Appendix proof of Lemma III.3 (p. 13) and its instantiation by
powers of the sharp detectability operator `DL(H)^ℓ` from `DetectabilityLemma`
([AnshuAradVidick2016], arXiv:1602.01210v2, Lemma 2 p. 4; [AharonovAradLandauVazirani2009]).

1. **Algebraic state and operator Schmidt rank** (`HasSchmidtRankLe`, `schmidtRank`,
   `hasSchmidtRankLe_iff_schmidtRank_le`, `HasOpSchmidtRankLe`):
   characterizes bipartite state Schmidt rank via `Cslib.Quantum.coefficients` without full SVD
   machinery, and establishes closure of operator Schmidt rank under Kronecker products, sums,
   products, powers, and actions on bipartite states.
2. **Squared Schmidt spectrum and tail via `partialTraceRight`** (`schmidtSqCoeffs`,
   `topSchmidtSq`, `schmidtTail`, `norm_inner_sq_le_one_sub_schmidtTail`,
   `norm_inner_sq_le_mul_topSchmidtSq`, `exists_product_state_overlap_eq_top_schmidt`,
   `exists_rank_le_state_overlap_eq_one_sub_tail`):
   extracts the antitone squared Schmidt spectrum from the eigenvalues of
   `Tr_B |Ω⟩⟨Ω|`, proves the Eckart–Young / Ky Fan best-rank-`R` overlap inequality
   ([AradLandauVazirani2012], Fact II.2, p. 4), the Cauchy–Schwarz rank-`D` overlap bound
   `|⟨Ω, ψ⟩|² ≤ D · λ₀`, and constructs optimal truncated states achieving equality.
3. **AGSP bootstrap and exponential Schmidt-tail decay** (`IsAGSP`, `IsAGSP.pow`,
   `agsp_top_schmidt_ge`, `agsp_exists_product_state_overlap_ge`, `agsp_schmidtTail_le`,
   `agsp_exists_rank_le_overlap`, `agsp_schmidtTail_pow_le`, `agsp_schmidtTail_pow_succ_le`):
   formalizes `(D, Δ)`-AGSPs directly under Definition III.1's state Schmidt-rank condition
   `SR(K |φ⟩) ≤ D · SR(|φ⟩)` (parameterized by unsquared norm shrinking factor `Δ`, so `Δ²`
   matches the source's squared shrinking factor), proves the exact Lemma III.2 product-state
   overlap bound `1 / √(2 D) ≤ |⟨Ω, φ⟩|` when `D Δ² ≤ 1 / 2` together with the sharper
   `1 / D - Δ² ≤ λ₀`, single-step rank-`D` tail/overlap consequences `schmidtTail Ω D ≤ D · Δ²`,
   and the exponential Schmidt-tail decay step used inside the Appendix proof of Lemma III.3
   (`schmidtTail Ω (D^r) ≤ (D / (1 - D Δ²)) Δ^{2r}` and `schmidtTail Ω (D^{r+1}) ≤ Δ^{2r}` when
   `D Δ² ≤ 1 / 2`).
4. **Detectability-power AGSP instantiation** (`reindexOp`, `hasOpSchmidtRankLe_reindexOp_liftOp`,
   `detectability_power_is_agsp_of_width`, `detectability_power_is_agsp`):
   for any frustration-free layered local projector Hamiltonian on `n` qudits of dimension `q`
   with unique unit ground state `Ω`, spectral gap `γ ≥ 0`, and conflict degree `≤ d` (`0 < d`),
   proves that across any bipartition `A ⊆ Fin n` (reindexed via `configSplitEquiv A` and
   `reindexVec`) with boundary width `w` (in particular, `b` crossing terms of crossing width
   `≤ 1`), `DL(H)^ℓ` is an AGSP with Schmidt-rank factor `q^{2 w ℓ}` (resp. `q^{2 b ℓ}`) and
   shrinking factor `(γ / d² + 1)^{-ℓ / 2}` (combining [AnshuAradVidick2016] Lemma 2 with
   [AradLandauVazirani2012] Fact II.1 and §III).

## Main definitions

* `Cslib.Quantum.HasSchmidtRankLe`, `Cslib.Quantum.schmidtRank`:
  algebraic Schmidt rank of a bipartite pure state (via `Cslib.Quantum.coefficients`).
* `Cslib.Quantum.HasOpSchmidtRankLe`: algebraic operator Schmidt rank bound via Kronecker sums.
* `Cslib.Quantum.schmidtSqCoeffs`, `Cslib.Quantum.topSchmidtSq`, `Cslib.Quantum.schmidtTail`:
  sorted squared Schmidt coefficients, leading coefficient, and tail weight from `Tr_B |Ω⟩⟨Ω|`.
* `Cslib.Quantum.IsAGSP`: `(D, Δ)`-AGSP structure matching [AradLandauVazirani2012]
  Definition III.1 (with unsquared shrinking factor `Δ`).
* `Cslib.Quantum.reindexOp`:
  reindexing `n`-qudit operators across a bipartition `A ⊔ Aᶜ` via `configSplitEquiv`.

## Main results

* `Cslib.Quantum.hasSchmidtRankLe_iff_schmidtRank_le`: equivalence of Kronecker-sum rank and
  matricization column-space dimension.
* `Cslib.Quantum.norm_inner_sq_le_one_sub_schmidtTail`: Eckart–Young / Ky Fan rank-`R` overlap
  upper bound ([AradLandauVazirani2012], Fact II.2, p. 4).
* `Cslib.Quantum.norm_inner_sq_le_mul_topSchmidtSq`: Cauchy–Schwarz rank-`D` overlap bound.
* `Cslib.Quantum.agsp_exists_product_state_overlap_ge`, `Cslib.Quantum.agsp_top_schmidt_ge`:
  exact ALV12 Lemma III.2 product-state overlap bound and sharper `1 / D - Δ² ≤ λ₀` bootstrap
  ([AradLandauVazirani2012], §III, p. 6).
* `Cslib.Quantum.agsp_schmidtTail_le`, `Cslib.Quantum.agsp_exists_rank_le_overlap`:
  single-step rank-`D` Schmidt-tail and overlap bounds (original quantitative consequences of the
  Lemma III.2 bootstrap and Fact II.2).
* `Cslib.Quantum.agsp_schmidtTail_pow_le`, `Cslib.Quantum.agsp_schmidtTail_pow_succ_le`:
  exponential Schmidt-tail decay step toward Lemma III.3 ([AradLandauVazirani2012], Appendix,
  p. 13).
* `Cslib.Quantum.detectability_power_is_agsp_of_width`,
  `Cslib.Quantum.detectability_power_is_agsp`: `DL(H)^ℓ` is an AGSP across any bipartition
  ([AnshuAradVidick2016], Lemma 2; [AradLandauVazirani2012], Fact II.1 & §III).

## References

* [D. Aharonov, I. Arad, Z. Landau, U. Vazirani, *The Detectability Lemma and Quantum Gap
  Amplification*][AharonovAradLandauVazirani2009].
* [I. Arad, Z. Landau, U. Vazirani, *Improved One-Dimensional Area Law for Frustration-Free
  Systems*][AradLandauVazirani2012], arXiv:1111.2970v2, §II.B Fact II.1–II.2 (p. 4), §III
  Definition III.1 & Lemma III.2 (p. 6), Appendix proof of Lemma III.3 (p. 13).
* [A. Anshu, I. Arad, T. Vidick, *Simple Proof of the Detectability Lemma and Spectral Gap
  Amplification*][AnshuAradVidick2016], arXiv:1602.01210v2, Lemma 2 (p. 4).
-/

public section

namespace Cslib.Quantum

open Matrix Finset Cslib.Quantum.ErrorCorrection
open scoped InnerProductSpace Kronecker ComplexOrder

/-! ### Algebraic state and operator Schmidt rank -/

section AlgebraicSchmidtRank

variable {α β : Type*}

private theorem sum_fin_dite_lt_eq_filter {M : Type*} [AddCommMonoid M] {r₁ r₂ : ℕ}
    (f : (m : ℕ) → m < r₁ → M) :
    (∑ m : Fin r₂, if hm : m.val < r₁ then f m.val hm else 0) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin r₁ => k.val < r₂), f k.val k.isLt := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin r₂ => m.val < r₁)]
  have hzero : ∑ m ∈ Finset.univ.filter (fun m : Fin r₂ => ¬ m.val < r₁),
      (if hm : m.val < r₁ then f m.val hm else 0) = 0 :=
    Finset.sum_eq_zero fun m hm => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      simp only [hm, ↓reduceDIte]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun (m : Fin r₂) hm => (⟨m.val, (Finset.mem_filter.mp hm).2⟩ : Fin r₁))
    ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, m.isLt]
  · intro m₁ _ m₂ _ h
    exact Fin.ext (congrArg (Fin.val : Fin r₁ → ℕ) h)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨⟨k.val, hk⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, k.isLt],
      Fin.ext rfl⟩
  · intro m hm
    simp only [(Finset.mem_filter.mp hm).2, ↓reduceDIte]

/-- Algebraic Schmidt-rank bound: `ψ` can be written as a sum of `r` product terms. -/
@[expose] def HasSchmidtRankLe (ψ : EuclideanSpace ℂ (α × β)) (r : ℕ) : Prop :=
  ∃ (u : Fin r → EuclideanSpace ℂ α) (v : Fin r → EuclideanSpace ℂ β),
    ∀ i j, ψ.ofLp (i, j) = ∑ m : Fin r, (u m).ofLp i * (v m).ofLp j

/-- The Schmidt rank of a bipartite pure state, defined as the column-space dimension of its
coefficient matrix `Cslib.Quantum.coefficients ψ`. -/
noncomputable def schmidtRank [Fintype β] (ψ : EuclideanSpace ℂ (α × β)) : ℕ :=
  Module.finrank ℂ (LinearMap.range (coefficients ψ).mulVecLin)

theorem HasSchmidtRankLe.mono {ψ : EuclideanSpace ℂ (α × β)}
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (hψ : HasSchmidtRankLe ψ r₁) : HasSchmidtRankLe ψ r₂ := by
  obtain ⟨u, v, huv⟩ := hψ
  refine ⟨fun m => if hm : m.val < r₁ then u ⟨m.val, hm⟩ else 0,
    fun m => if hm : m.val < r₁ then v ⟨m.val, hm⟩ else 0, fun i j => ?_⟩
  rw [huv i j]
  have hterm : ∀ m : Fin r₂,
      (if hm : m.val < r₁ then u ⟨m.val, hm⟩ else 0).ofLp i *
        (if hm : m.val < r₁ then v ⟨m.val, hm⟩ else 0).ofLp j =
      if hm : m.val < r₁ then (u ⟨m.val, hm⟩).ofLp i * (v ⟨m.val, hm⟩).ofLp j else 0 := by
    intro m
    by_cases hm : m.val < r₁ <;> simp only [hm, ↓reduceDIte, PiLp.zero_apply, zero_mul]
  simp_rw [hterm]
  exact (Fin.sum_pad_zero h (fun t : Fin r₁ => (u t).ofLp i * (v t).ofLp j)).symm

/-- `HasSchmidtRankLe ψ r` is equivalent to `schmidtRank ψ ≤ r`. -/
theorem hasSchmidtRankLe_iff_schmidtRank_le [Fintype β]
    (ψ : EuclideanSpace ℂ (α × β)) (r : ℕ) :
    HasSchmidtRankLe ψ r ↔ schmidtRank ψ ≤ r := by
  rw [schmidtRank, Matrix.finrank_range_mulVecLin]
  constructor
  · rintro ⟨u, v, huv⟩
    let U : Matrix α (Fin r) ℂ := fun i m => (u m).ofLp i
    let V : Matrix (Fin r) β ℂ := fun m j => (v m).ofLp j
    have hUV : coefficients ψ = U * V := Matrix.ext fun i j => huv i j
    rw [hUV]
    exact (Matrix.rank_mul_le_left U V).trans
      ((Matrix.rank_le_card_width U).trans_eq (Fintype.card_fin r))
  · intro hr
    obtain ⟨C, D, hCD⟩ := (coefficients ψ).exists_eq_mul_rank
    exact HasSchmidtRankLe.mono hr
      ⟨fun m => WithLp.toLp 2 (fun i => C i m), fun m => WithLp.toLp 2 (fun j => D m j),
        fun i j => congrFun (congrFun hCD i) j⟩

theorem hasSchmidtRankLe_zero (r : ℕ) : HasSchmidtRankLe (0 : EuclideanSpace ℂ (α × β)) r :=
  ⟨fun _ => 0, fun _ => 0, fun _ _ => by
    simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero]⟩

theorem hasSchmidtRankLe_smul {ψ : EuclideanSpace ℂ (α × β)} {r : ℕ}
    (hψ : HasSchmidtRankLe ψ r) (c : ℂ) : HasSchmidtRankLe (c • ψ) r := by
  obtain ⟨u, v, huv⟩ := hψ
  refine ⟨fun m => c • u m, v, fun i j => ?_⟩
  change c * ψ.ofLp (i, j) = ∑ m : Fin r, (c * (u m).ofLp i) * (v m).ofLp j
  rw [huv i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by ring

/-- Algebraic operator Schmidt-rank bound: `K` is a sum of `D` Kronecker products `A_m ⊗ₖ B_m`. -/
@[expose] def HasOpSchmidtRankLe (K : Matrix (α × β) (α × β) ℂ) (D : ℕ) : Prop :=
  ∃ (A : Fin D → Matrix α α ℂ) (B : Fin D → Matrix β β ℂ), K = ∑ m : Fin D, A m ⊗ₖ B m

theorem HasOpSchmidtRankLe.mono {K : Matrix (α × β) (α × β) ℂ} {D₁ D₂ : ℕ} (h : D₁ ≤ D₂)
    (hK : HasOpSchmidtRankLe K D₁) : HasOpSchmidtRankLe K D₂ := by
  obtain ⟨A, B, rfl⟩ := hK
  refine ⟨fun m => if hm : m.val < D₁ then A ⟨m.val, hm⟩ else 0,
    fun m => if hm : m.val < D₁ then B ⟨m.val, hm⟩ else 0, ?_⟩
  have hterm : ∀ m : Fin D₂,
      (if hm : m.val < D₁ then A ⟨m.val, hm⟩ else 0) ⊗ₖ
        (if hm : m.val < D₁ then B ⟨m.val, hm⟩ else 0) =
      if hm : m.val < D₁ then A ⟨m.val, hm⟩ ⊗ₖ B ⟨m.val, hm⟩ else 0 := by
    intro m
    by_cases hm : m.val < D₁ <;> simp only [hm, ↓reduceDIte, Matrix.zero_kronecker]
  simp_rw [hterm]
  exact (Fin.sum_pad_zero h (fun t : Fin D₁ => A t ⊗ₖ B t)).symm

private theorem hasOpSchmidtRankLe_reindex_prod {α' β' : Type*}
    (e₁ : α ≃ α') (e₂ : β ≃ β') {K : Matrix (α × β) (α × β) ℂ} {D : ℕ}
    (hK : HasOpSchmidtRankLe K D) :
    HasOpSchmidtRankLe (Matrix.reindex (e₁.prodCongr e₂) (e₁.prodCongr e₂) K) D := by
  obtain ⟨A, B, rfl⟩ := hK
  refine ⟨fun m => Matrix.reindex e₁ e₁ (A m), fun m => Matrix.reindex e₂ e₂ (B m), ?_⟩
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]

private theorem hasOpSchmidtRankLe_swap {K : Matrix (α × β) (α × β) ℂ} {D : ℕ}
    (hK : HasOpSchmidtRankLe K D) :
    HasOpSchmidtRankLe (Matrix.reindex (Equiv.prodComm α β) (Equiv.prodComm α β) K) D := by
  obtain ⟨A, B, rfl⟩ := hK
  refine ⟨B, A, ?_⟩
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    mul_comm]

theorem hasOpSchmidtRankLe_kronecker (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    HasOpSchmidtRankLe (A ⊗ₖ B) 1 :=
  ⟨fun _ => A, fun _ => B, by simp only [Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]⟩

theorem hasOpSchmidtRankLe_one [DecidableEq α] [DecidableEq β] :
    HasOpSchmidtRankLe (1 : Matrix (α × β) (α × β) ℂ) 1 := by
  have h1 : (1 : Matrix α α ℂ) ⊗ₖ (1 : Matrix β β ℂ) = (1 : Matrix (α × β) (α × β) ℂ) :=
    Matrix.one_kronecker_one
  rw [← h1]
  exact hasOpSchmidtRankLe_kronecker 1 1

theorem hasOpSchmidtRankLe_zero :
    HasOpSchmidtRankLe (0 : Matrix (α × β) (α × β) ℂ) 0 :=
  ⟨Fin.elim0, Fin.elim0, by simp only [Finset.univ_eq_empty, Finset.sum_empty]⟩

theorem hasOpSchmidtRankLe_smul {K : Matrix (α × β) (α × β) ℂ} {D : ℕ}
    (hK : HasOpSchmidtRankLe K D) (c : ℂ) : HasOpSchmidtRankLe (c • K) D := by
  obtain ⟨A, B, rfl⟩ := hK
  refine ⟨fun m => c • A m, B, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact (Matrix.smul_kronecker c (A m) (B m)).symm

theorem hasOpSchmidtRankLe_add {K₁ K₂ : Matrix (α × β) (α × β) ℂ} {D₁ D₂ : ℕ}
    (h₁ : HasOpSchmidtRankLe K₁ D₁) (h₂ : HasOpSchmidtRankLe K₂ D₂) :
    HasOpSchmidtRankLe (K₁ + K₂) (D₁ + D₂) := by
  obtain ⟨A₁, B₁, rfl⟩ := h₁
  obtain ⟨A₂, B₂, rfl⟩ := h₂
  let e := finSumFinEquiv (m := D₁) (n := D₂)
  refine ⟨fun m => Sum.elim A₁ A₂ (e.symm m), fun m => Sum.elim B₁ B₂ (e.symm m), ?_⟩
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

theorem hasOpSchmidtRankLe_mul [Fintype α] [Fintype β]
    {K₁ K₂ : Matrix (α × β) (α × β) ℂ} {D₁ D₂ : ℕ}
    (h₁ : HasOpSchmidtRankLe K₁ D₁) (h₂ : HasOpSchmidtRankLe K₂ D₂) :
    HasOpSchmidtRankLe (K₁ * K₂) (D₁ * D₂) := by
  obtain ⟨A₁, B₁, rfl⟩ := h₁
  obtain ⟨A₂, B₂, rfl⟩ := h₂
  let e := finProdFinEquiv (m := D₁) (n := D₂)
  refine ⟨fun m => A₁ (e.symm m).fst * A₂ (e.symm m).snd,
    fun m => B₁ (e.symm m).fst * B₂ (e.symm m).snd, ?_⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  simp only [Equiv.symm_apply_apply, Matrix.mul_kronecker_mul]

theorem hasOpSchmidtRankLe_pow [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {K : Matrix (α × β) (α × β) ℂ} {D : ℕ}
    (hK : HasOpSchmidtRankLe K D) (r : ℕ) : HasOpSchmidtRankLe (K ^ r) (D ^ r) := by
  induction r with
  | zero => simpa only [pow_zero] using hasOpSchmidtRankLe_one (α := α) (β := β)
  | succ r ih =>
    rw [pow_succ, pow_succ]
    exact hasOpSchmidtRankLe_mul ih hK

/-- Applying an operator of Schmidt rank `≤ D` to a state of Schmidt rank `≤ r` yields a state
of Schmidt rank `≤ D * r`. -/
theorem hasSchmidtRankLe_toEuclideanCLM_mul [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {K : Matrix (α × β) (α × β) ℂ} {D : ℕ}
    {ψ : EuclideanSpace ℂ (α × β)} {r : ℕ}
    (hK : HasOpSchmidtRankLe K D) (hψ : HasSchmidtRankLe ψ r) :
    HasSchmidtRankLe (Matrix.toEuclideanCLM (𝕜 := ℂ) K ψ) (D * r) := by
  obtain ⟨A, B, rfl⟩ := hK
  obtain ⟨u, v, huv⟩ := hψ
  have hψ_eq : ψ.ofLp = ∑ k : Fin r, (prodState (u k) (v k)).ofLp := by
    ext ⟨i, j⟩
    simpa only [Finset.sum_apply, prodState_apply] using huv i j
  let e := finProdFinEquiv (m := D) (n := r)
  refine ⟨fun t => WithLp.toLp 2 (A (e.symm t).fst *ᵥ (u (e.symm t).snd).ofLp),
    fun t => WithLp.toLp 2 (B (e.symm t).fst *ᵥ (v (e.symm t).snd).ofLp), fun i j => ?_⟩
  rw [congrFun (Matrix.ofLp_toEuclideanCLM _ ψ) (i, j), hψ_eq, Matrix.sum_mulVec,
    Finset.sum_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa only [Equiv.symm_apply_apply] using
    congrFun (kronecker_mulVec_prodState (A m) (B m) (u k) (v k)) (i, j)

end AlgebraicSchmidtRank

/-! ### Squared Schmidt spectrum, optimal truncation, and Eckart–Young / Cauchy–Schwarz bounds -/

section SchmidtSpectrum

variable {α β : Type*}

/-- Reduced density matrix `ρ_A = Tr_B |Ω⟩⟨Ω|` of a bipartite pure state `Ω`. -/
private noncomputable def reducedLeft [Fintype β] (Ω : EuclideanSpace ℂ (α × β)) :
    Matrix α α ℂ :=
  partialTraceRight (pureState Ω)

private theorem reducedLeft_posSemidef [Fintype β] (Ω : EuclideanSpace ℂ (α × β)) :
    (reducedLeft Ω).PosSemidef :=
  posSemidef_partialTraceRight (posSemidef_pureState Ω)

private theorem reducedLeft_isHermitian [Fintype β] (Ω : EuclideanSpace ℂ (α × β)) :
    (reducedLeft Ω).IsHermitian :=
  (reducedLeft_posSemidef Ω).isHermitian

private theorem trace_reducedLeft [Fintype α] [Fintype β] (Ω : EuclideanSpace ℂ (α × β)) :
    (reducedLeft Ω).trace = ((‖Ω‖ ^ 2 : ℝ) : ℂ) := by
  rw [reducedLeft, trace_partialTraceRight, trace_pureState]

variable [Fintype α] [Fintype β] [DecidableEq α]

private noncomputable def schmidtPerm (Ω : EuclideanSpace ℂ (α × β)) :
    Equiv.Perm (Fin (Fintype.card α)) :=
  Tuple.sort (fun k : Fin (Fintype.card α) =>
    -(reducedLeft_isHermitian Ω).eigenvalues ((Fintype.equivFin α).symm k))

/-- Squared Schmidt coefficients of `Ω`, sorted in non-increasing order on
`Fin (Fintype.card α)`. -/
noncomputable def schmidtSqCoeffs (Ω : EuclideanSpace ℂ (α × β)) :
    Fin (Fintype.card α) → ℝ :=
  fun k =>
    (reducedLeft_isHermitian Ω).eigenvalues ((Fintype.equivFin α).symm (schmidtPerm Ω k))

/-- The leading squared Schmidt coefficient `λ₀` (or `0` when `α` is empty). -/
noncomputable def topSchmidtSq (Ω : EuclideanSpace ℂ (α × β)) : ℝ :=
  if h : 0 < Fintype.card α then schmidtSqCoeffs Ω ⟨0, h⟩ else 0

/-- The Schmidt tail weight `∑_{k ≥ R} λ_k` beyond rank `R`. -/
noncomputable def schmidtTail (Ω : EuclideanSpace ℂ (α × β)) (R : ℕ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card α) => R ≤ k.val), schmidtSqCoeffs Ω k

theorem topSchmidtSq_def (Ω : EuclideanSpace ℂ (α × β)) :
    topSchmidtSq Ω = if h : 0 < Fintype.card α then schmidtSqCoeffs Ω ⟨0, h⟩ else 0 := by
  rfl

theorem schmidtTail_def (Ω : EuclideanSpace ℂ (α × β)) (R : ℕ) :
    schmidtTail Ω R =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card α) => R ≤ k.val),
        schmidtSqCoeffs Ω k := by
  rfl

/-- Orthonormal left Schmidt basis of `EuclideanSpace ℂ α` aligned with `schmidtSqCoeffs Ω`. -/
private noncomputable def schmidtLeftVec (Ω : EuclideanSpace ℂ (α × β)) :
    Fin (Fintype.card α) → EuclideanSpace ℂ α :=
  fun k =>
    (reducedLeft_isHermitian Ω).eigenvectorBasis ((Fintype.equivFin α).symm (schmidtPerm Ω k))

/-- Unnormalized right Schmidt vectors `v_k(j) = ∑_i star(u_k(i)) Ω(i, j)`. -/
private noncomputable def schmidtRightRaw (Ω : EuclideanSpace ℂ (α × β))
    (k : Fin (Fintype.card α)) : EuclideanSpace ℂ β :=
  WithLp.toLp 2 (fun j : β => ∑ i : α, star ((schmidtLeftVec Ω k).ofLp i) * Ω.ofLp (i, j))

theorem schmidtSqCoeffs_antitone (Ω : EuclideanSpace ℂ (α × β)) :
    Antitone (schmidtSqCoeffs Ω) := by
  intro k₁ k₂ hle
  have hmon := Tuple.monotone_sort
    (fun k : Fin (Fintype.card α) =>
      -(reducedLeft_isHermitian Ω).eigenvalues ((Fintype.equivFin α).symm k)) hle
  change -(schmidtSqCoeffs Ω k₁) ≤ -(schmidtSqCoeffs Ω k₂) at hmon
  linarith

theorem schmidtSqCoeffs_nonneg (Ω : EuclideanSpace ℂ (α × β)) (k : Fin (Fintype.card α)) :
    0 ≤ schmidtSqCoeffs Ω k :=
  (reducedLeft_posSemidef Ω).eigenvalues_nonneg _

theorem sum_schmidtSqCoeffs (Ω : EuclideanSpace ℂ (α × β)) :
    ∑ k : Fin (Fintype.card α), schmidtSqCoeffs Ω k = ‖Ω‖ ^ 2 := by
  let e : Fin (Fintype.card α) ≃ α := (schmidtPerm Ω).trans (Fintype.equivFin α).symm
  have hsum : ∑ k : Fin (Fintype.card α), schmidtSqCoeffs Ω k =
      ∑ i : α, (reducedLeft_isHermitian Ω).eigenvalues i :=
    Equiv.sum_comp e (reducedLeft_isHermitian Ω).eigenvalues
  rw [hsum]
  have htr := (reducedLeft_isHermitian Ω).trace_eq_sum_eigenvalues
  rw [trace_reducedLeft] at htr
  have hre := congrArg Complex.re htr
  simp only [Complex.ofReal_re, Complex.re_sum] at hre
  exact hre.symm

theorem schmidtSqCoeffs_le_topSchmidtSq (Ω : EuclideanSpace ℂ (α × β))
    (k : Fin (Fintype.card α)) : schmidtSqCoeffs Ω k ≤ topSchmidtSq Ω := by
  have hpos : 0 < Fintype.card α := Nat.pos_of_ne_zero (by intro h0; exact absurd k.isLt (by omega))
  simp only [topSchmidtSq, hpos, ↓reduceDIte]
  exact schmidtSqCoeffs_antitone Ω (Nat.zero_le k.val)

theorem topSchmidtSq_nonneg (Ω : EuclideanSpace ℂ (α × β)) : 0 ≤ topSchmidtSq Ω := by
  unfold topSchmidtSq
  split_ifs with h
  · exact schmidtSqCoeffs_nonneg Ω ⟨0, h⟩
  · exact le_refl 0

theorem schmidtTail_nonneg (Ω : EuclideanSpace ℂ (α × β)) (R : ℕ) : 0 ≤ schmidtTail Ω R :=
  Finset.sum_nonneg fun k _ => schmidtSqCoeffs_nonneg Ω k

theorem sum_lt_add_schmidtTail (Ω : EuclideanSpace ℂ (α × β)) (R : ℕ) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card α) => k.val < R),
      schmidtSqCoeffs Ω k) + schmidtTail Ω R = ‖Ω‖ ^ 2 := by
  rw [schmidtTail, ← sum_schmidtSqCoeffs Ω,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (Fintype.card α) => k.val < R)]
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]

private theorem schmidtLeftVec_orthonormal (Ω : EuclideanSpace ℂ (α × β)) :
    Orthonormal ℂ (schmidtLeftVec Ω) := by
  let e : Fin (Fintype.card α) ≃ α := (schmidtPerm Ω).trans (Fintype.equivFin α).symm
  exact (reducedLeft_isHermitian Ω).eigenvectorBasis.orthonormal.comp e e.injective

private noncomputable def schmidtLeftVec_orthonormalBasis (Ω : EuclideanSpace ℂ (α × β)) :
    OrthonormalBasis (Fin (Fintype.card α)) ℂ (EuclideanSpace ℂ α) :=
  let e : Fin (Fintype.card α) ≃ α := (schmidtPerm Ω).trans (Fintype.equivFin α).symm
  (reducedLeft_isHermitian Ω).eigenvectorBasis.reindex e.symm

private theorem schmidtLeftVec_eq_basis (Ω : EuclideanSpace ℂ (α × β))
    (k : Fin (Fintype.card α)) :
    schmidtLeftVec Ω k = schmidtLeftVec_orthonormalBasis Ω k := by
  simp only [schmidtLeftVec, schmidtLeftVec_orthonormalBasis, OrthonormalBasis.coe_reindex,
    Equiv.symm_symm, Equiv.trans_apply, Function.comp_apply]

private theorem reducedLeft_mulVec_schmidtLeftVec (Ω : EuclideanSpace ℂ (α × β))
    (k : Fin (Fintype.card α)) :
    reducedLeft Ω *ᵥ (schmidtLeftVec Ω k).ofLp =
      (schmidtSqCoeffs Ω k : ℂ) • (schmidtLeftVec Ω k).ofLp :=
  (reducedLeft_isHermitian Ω).mulVec_eigenvectorBasis _

private theorem inner_schmidtRightRaw (Ω : EuclideanSpace ℂ (α × β))
    (k₁ k₂ : Fin (Fintype.card α)) :
    ⟪schmidtRightRaw Ω k₁, schmidtRightRaw Ω k₂⟫_ℂ =
      if k₁ = k₂ then (schmidtSqCoeffs Ω k₁ : ℂ) else 0 := by
  have h1 : ⟪schmidtRightRaw Ω k₁, schmidtRightRaw Ω k₂⟫_ℂ =
      ∑ i₂ : α, star ((schmidtLeftVec Ω k₂).ofLp i₂) *
        (reducedLeft Ω *ᵥ (schmidtLeftVec Ω k₁).ofLp) i₂ := by
    sum_ring [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, schmidtRightRaw, Pi.star_apply,
      star_sum, star_mul', star_star, mulVec, reducedLeft, partialTraceRight_apply, pureState_apply]
  rw [h1, reducedLeft_mulVec_schmidtLeftVec]
  have h2 : ∑ i₂ : α, star ((schmidtLeftVec Ω k₂).ofLp i₂) *
      ((schmidtSqCoeffs Ω k₁ : ℂ) • (schmidtLeftVec Ω k₁).ofLp) i₂ =
      (schmidtSqCoeffs Ω k₁ : ℂ) * ⟪schmidtLeftVec Ω k₂, schmidtLeftVec Ω k₁⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Pi.star_apply]
    ring
  rw [h2, (orthonormal_iff_ite.mp (schmidtLeftVec_orthonormal Ω)) k₂ k₁]
  by_cases h : k₁ = k₂
  · subst h; simp only [ite_true, mul_one]
  · simp only [h, Ne.symm h, ite_false, mul_zero]

private theorem state_eq_schmidt_sum (Ω : EuclideanSpace ℂ (α × β)) (i : α) (j : β) :
    Ω.ofLp (i, j) =
      ∑ k : Fin (Fintype.card α), (schmidtLeftVec Ω k).ofLp i * (schmidtRightRaw Ω k).ofLp j := by
  let col : EuclideanSpace ℂ α := WithLp.toLp 2 (fun i' => Ω.ofLp (i', j))
  let B := schmidtLeftVec_orthonormalBasis Ω
  have hsum := B.sum_repr' col
  have hi := congrArg (fun x : EuclideanSpace ℂ α => x.ofLp i) hsum
  rw [WithLp.ofLp_sum, Finset.sum_apply] at hi
  change ∑ k : Fin (Fintype.card α), (⟪B k, col⟫_ℂ • B k).ofLp i = Ω.ofLp (i, j) at hi
  rw [← hi]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ⟪B k, col⟫_ℂ * (B k).ofLp i = (schmidtLeftVec Ω k).ofLp i * (schmidtRightRaw Ω k).ofLp j
  rw [← schmidtLeftVec_eq_basis Ω k]
  have hinner : ⟪schmidtLeftVec Ω k, col⟫_ℂ = (schmidtRightRaw Ω k).ofLp j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [col, Pi.star_apply]
    ring
  rw [hinner, mul_comm]

/-- Top-`R` Schmidt truncation of `Ω`. -/
private noncomputable def truncState (Ω : EuclideanSpace ℂ (α × β)) (R : ℕ) :
    EuclideanSpace ℂ (α × β) :=
  WithLp.toLp 2 (fun p : α × β =>
    ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card α) => k.val < R),
      (schmidtLeftVec Ω k).ofLp p.fst * (schmidtRightRaw Ω k).ofLp p.snd)

private theorem hasSchmidtRankLe_truncState (Ω : EuclideanSpace ℂ (α × β)) (R : ℕ) :
    HasSchmidtRankLe (truncState Ω R) R := by
  let u : Fin R → EuclideanSpace ℂ α := fun m =>
    if hm : m.val < Fintype.card α then schmidtLeftVec Ω ⟨m.val, hm⟩ else 0
  let v : Fin R → EuclideanSpace ℂ β := fun m =>
    if hm : m.val < Fintype.card α then schmidtRightRaw Ω ⟨m.val, hm⟩ else 0
  refine ⟨u, v, fun i j => ?_⟩
  change ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card α) => k.val < R),
      (schmidtLeftVec Ω k).ofLp i * (schmidtRightRaw Ω k).ofLp j =
    ∑ m : Fin R, (u m).ofLp i * (v m).ofLp j
  have hterm : ∀ m : Fin R, (u m).ofLp i * (v m).ofLp j =
      if hm : m.val < Fintype.card α then
        (schmidtLeftVec Ω ⟨m.val, hm⟩).ofLp i * (schmidtRightRaw Ω ⟨m.val, hm⟩).ofLp j
      else 0 := by
    intro m
    by_cases hm : m.val < Fintype.card α <;> simp only [u, v, hm, ↓reduceDIte, PiLp.zero_apply,
      zero_mul]
  simp_rw [hterm]
  exact (sum_fin_dite_lt_eq_filter (fun m hm =>
    (schmidtLeftVec Ω ⟨m, hm⟩).ofLp i * (schmidtRightRaw Ω ⟨m, hm⟩).ofLp j)).symm

private theorem inner_trunc_sum_aux (Ω : EuclideanSpace ℂ (α × β))
    (S₁ S₂ : Finset (Fin (Fintype.card α))) :
    ⟪WithLp.toLp 2 (fun p : α × β =>
        ∑ k ∈ S₁, (schmidtLeftVec Ω k).ofLp p.fst * (schmidtRightRaw Ω k).ofLp p.snd),
      WithLp.toLp 2 (fun p : α × β =>
        ∑ k ∈ S₂, (schmidtLeftVec Ω k).ofLp p.fst * (schmidtRightRaw Ω k).ofLp p.snd)⟫_ℂ =
    ∑ k ∈ S₁ ∩ S₂, (schmidtSqCoeffs Ω k : ℂ) := by
  have heq (S : Finset (Fin (Fintype.card α))) :
      WithLp.toLp 2 (fun p : α × β =>
        ∑ k ∈ S, (schmidtLeftVec Ω k).ofLp p.fst * (schmidtRightRaw Ω k).ofLp p.snd) =
      ∑ k ∈ S, prodState (schmidtLeftVec Ω k) (schmidtRightRaw Ω k) := by
    ext p
    simp only [WithLp.ofLp_sum, Finset.sum_apply, prodState_apply]
  rw [heq S₁, heq S₂, sum_inner]
  have hterm : ∀ k₁ ∈ S₁,
      ⟪prodState (schmidtLeftVec Ω k₁) (schmidtRightRaw Ω k₁),
        ∑ k₂ ∈ S₂, prodState (schmidtLeftVec Ω k₂) (schmidtRightRaw Ω k₂)⟫_ℂ =
      if k₁ ∈ S₂ then (schmidtSqCoeffs Ω k₁ : ℂ) else 0 := fun k₁ _ => by
    rw [inner_sum]
    have hinner : ∀ k₂ : Fin (Fintype.card α),
        ⟪prodState (schmidtLeftVec Ω k₁) (schmidtRightRaw Ω k₁),
          prodState (schmidtLeftVec Ω k₂) (schmidtRightRaw Ω k₂)⟫_ℂ =
        if k₁ = k₂ then (schmidtSqCoeffs Ω k₁ : ℂ) else 0 := fun k₂ => by
      rw [inner_prodState, (orthonormal_iff_ite.mp (schmidtLeftVec_orthonormal Ω)),
        inner_schmidtRightRaw]
      split_ifs <;> simp only [one_mul, zero_mul]
    simp_rw [hinner, Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_inter]) fun _ _ => rfl

private theorem norm_sq_truncState (Ω : EuclideanSpace ℂ (α × β)) (R : ℕ) :
    ‖truncState Ω R‖ ^ 2 = ‖Ω‖ ^ 2 - schmidtTail Ω R := by
  have h := inner_trunc_sum_aux Ω
    (Finset.univ.filter (fun k : Fin (Fintype.card α) => k.val < R))
    (Finset.univ.filter (fun k : Fin (Fintype.card α) => k.val < R))
  rw [Finset.inter_self] at h
  have hre := congrArg Complex.re h
  rw [inner_self_eq_norm_sq_to_K] at hre
  have h1 : (((‖truncState Ω R‖ : ℝ) : ℂ) ^ 2).re = ‖truncState Ω R‖ ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  change (((‖truncState Ω R‖ : ℝ) : ℂ) ^ 2).re = _ at hre
  rw [h1, Complex.re_sum] at hre
  simp only [Complex.ofReal_re] at hre
  linarith [sum_lt_add_schmidtTail Ω R]

private theorem inner_truncState (Ω : EuclideanSpace ℂ (α × β)) (R : ℕ) :
    ⟪Ω, truncState Ω R⟫_ℂ = ((‖Ω‖ ^ 2 - schmidtTail Ω R : ℝ) : ℂ) := by
  have hΩ : Ω = WithLp.toLp 2 (fun p : α × β =>
      ∑ k ∈ (Finset.univ : Finset (Fin (Fintype.card α))),
        (schmidtLeftVec Ω k).ofLp p.fst * (schmidtRightRaw Ω k).ofLp p.snd) := by
    ext ⟨i, j⟩
    exact state_eq_schmidt_sum Ω i j
  have hrew := inner_trunc_sum_aux Ω Finset.univ
    (Finset.univ.filter (fun k : Fin (Fintype.card α) => k.val < R))
  rw [← hΩ, Finset.univ_inter] at hrew
  change ⟪Ω, truncState Ω R⟫_ℂ = _ at hrew
  rw [hrew]
  have hsum : (∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card α) => k.val < R),
      schmidtSqCoeffs Ω k) = ‖Ω‖ ^ 2 - schmidtTail Ω R := by
    linarith [sum_lt_add_schmidtTail Ω R]
  rw [← hsum, Complex.ofReal_sum]

private theorem topSchmidtSq_pos_of_norm_eq_one {Ω : EuclideanSpace ℂ (α × β)} (hΩ : ‖Ω‖ = 1) :
    0 < Fintype.card α ∧ 0 < topSchmidtSq Ω := by
  have hα : 0 < Fintype.card α := by
    by_contra h0
    push Not at h0
    have hcard : Fintype.card α = 0 := Nat.eq_zero_of_le_zero h0
    have hsum := sum_schmidtSqCoeffs Ω
    rw [hΩ, one_pow] at hsum
    have hempty : IsEmpty (Fin (Fintype.card α)) := by rw [hcard]; infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    norm_num at hsum
  have hle : 1 ≤ (Fintype.card α : ℝ) * topSchmidtSq Ω := by
    calc (1 : ℝ) = ‖Ω‖ ^ 2 := by rw [hΩ, one_pow]
      _ = ∑ k : Fin (Fintype.card α), schmidtSqCoeffs Ω k := (sum_schmidtSqCoeffs Ω).symm
      _ ≤ ∑ _k : Fin (Fintype.card α), topSchmidtSq Ω :=
          Finset.sum_le_sum fun k _ => schmidtSqCoeffs_le_topSchmidtSq Ω k
      _ = (Fintype.card α : ℝ) * topSchmidtSq Ω := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hα
  exact ⟨hα, by nlinarith⟩

/-- Existence of an optimal rank-`R` unit state achieving overlap squared `1 - schmidtTail Ω R`. -/
theorem exists_rank_le_state_overlap_eq_one_sub_tail {Ω : EuclideanSpace ℂ (α × β)}
    (hΩ : ‖Ω‖ = 1) {R : ℕ} (hR : 0 < R) :
    ∃ φ : EuclideanSpace ℂ (α × β),
      ‖φ‖ = 1 ∧ HasSchmidtRankLe φ R ∧ ‖⟪Ω, φ⟫_ℂ‖ ^ 2 = 1 - schmidtTail Ω R := by
  obtain ⟨hα, htop_pos⟩ := topSchmidtSq_pos_of_norm_eq_one hΩ
  have hpos : 0 < 1 - schmidtTail Ω R := by
    have hmem : (⟨0, hα⟩ : Fin (Fintype.card α)) ∈
        Finset.univ.filter (fun k : Fin (Fintype.card α) => k.val < R) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hR]
    have hle := Finset.single_le_sum (fun k _ => schmidtSqCoeffs_nonneg Ω k) hmem
    have hsum := sum_lt_add_schmidtTail Ω R
    rw [hΩ, one_pow] at hsum
    simp only [topSchmidtSq, hα, ↓reduceDIte] at htop_pos
    linarith
  have hnorm_sq : ‖truncState Ω R‖ ^ 2 = 1 - schmidtTail Ω R := by
    rw [norm_sq_truncState, hΩ, one_pow]
  have hnorm_pos : 0 < ‖truncState Ω R‖ := by
    nlinarith [norm_nonneg (truncState Ω R)]
  let φ : EuclideanSpace ℂ (α × β) := ((‖truncState Ω R‖⁻¹ : ℝ) : ℂ) • truncState Ω R
  refine ⟨φ, ?_, hasSchmidtRankLe_smul (hasSchmidtRankLe_truncState Ω R) _, ?_⟩
  · simp only [φ, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
  · simp only [φ, inner_smul_right, inner_truncState, hΩ, one_pow, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos), abs_of_pos hpos, mul_pow, inv_pow,
      hnorm_sq]
    field_simp [hpos.ne']

/-- Existence of a unit product state achieving overlap squared `topSchmidtSq Ω` when `‖Ω‖ = 1`. -/
theorem exists_product_state_overlap_eq_top_schmidt {Ω : EuclideanSpace ℂ (α × β)}
    (hΩ : ‖Ω‖ = 1) :
    ∃ φ : EuclideanSpace ℂ (α × β),
      ‖φ‖ = 1 ∧ HasSchmidtRankLe φ 1 ∧ ‖⟪Ω, φ⟫_ℂ‖ ^ 2 = topSchmidtSq Ω := by
  obtain ⟨hα, _⟩ := topSchmidtSq_pos_of_norm_eq_one hΩ
  have hsum_top : (∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card α) => k.val < 1),
      schmidtSqCoeffs Ω k) = topSchmidtSq Ω := by
    have hfilt : Finset.univ.filter (fun k : Fin (Fintype.card α) => k.val < 1) =
        {(⟨0, hα⟩ : Fin (Fintype.card α))} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Nat.lt_one_iff, Fin.ext_iff]
    rw [hfilt, Finset.sum_singleton]
    simp only [topSchmidtSq, hα, ↓reduceDIte]
  obtain ⟨φ, hφ1, hφr, hφov⟩ := exists_rank_le_state_overlap_eq_one_sub_tail hΩ Nat.zero_lt_one
  refine ⟨φ, hφ1, hφr, ?_⟩
  have h := sum_lt_add_schmidtTail Ω 1
  rw [hΩ, one_pow, hsum_top] at h
  linarith

/-- Quadratic form identity evaluating `∑_j |⟨u, Ω_j⟩|² = ⟨u, ρ_A u⟩ = ∑_k λ_k |⟨u, u_k⟩|²`
in the orthonormal eigenbasis `schmidtLeftVec Ω` of `reducedLeft Ω`. -/
private theorem sum_norm_sq_inner_col_eq (Ω : EuclideanSpace ℂ (α × β))
    (u : EuclideanSpace ℂ α) :
    ∑ j : β, ‖⟪u, WithLp.toLp 2 (fun i => Ω.ofLp (i, j))⟫_ℂ‖ ^ 2 =
      ∑ k : Fin (Fintype.card α), schmidtSqCoeffs Ω k * ‖⟪u, schmidtLeftVec Ω k⟫_ℂ‖ ^ 2 := by
  have hnormC : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hcol_quad :
      ((∑ j : β, ‖⟪u, WithLp.toLp 2 (fun i => Ω.ofLp (i, j))⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
        ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) (reducedLeft Ω) u⟫_ℂ := by
    push_cast
    sum_ring [hnormC, EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM,
      mulVec, dotProduct, reducedLeft, partialTraceRight_apply, pureState_apply, Pi.star_apply,
      star_sum, star_mul', star_star]
  have hspec :
      ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) (reducedLeft Ω) u⟫_ℂ =
        ((∑ k : Fin (Fintype.card α),
          schmidtSqCoeffs Ω k * ‖⟪u, schmidtLeftVec Ω k⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    let B := schmidtLeftVec_orthonormalBasis Ω
    have hact : Matrix.toEuclideanCLM (𝕜 := ℂ) (reducedLeft Ω) u =
        ∑ k : Fin (Fintype.card α), (⟪B k, u⟫_ℂ * (schmidtSqCoeffs Ω k : ℂ)) • B k := by
      conv_lhs => rw [← B.sum_repr' u]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have heig : Matrix.toEuclideanCLM (𝕜 := ℂ) (reducedLeft Ω) (B k) =
          (schmidtSqCoeffs Ω k : ℂ) • B k := by
        apply WithLp.ofLp_injective 2
        rw [Matrix.ofLp_toEuclideanCLM, ← schmidtLeftVec_eq_basis Ω k,
          reducedLeft_mulVec_schmidtLeftVec Ω k]
        rfl
      rw [map_smul, heig, smul_smul]
    rw [hact, inner_sum]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, hnormC, ← schmidtLeftVec_eq_basis Ω k, ← inner_conj_symm,
      Complex.star_def]
    ring
  exact Complex.ofReal_injective (hcol_quad.trans hspec)

/-- Master spectral-weight inequality for any unit state `ψ` of Schmidt rank `≤ R`: there exist
weights `c_k ∈ [0, 1]` with `∑_k c_k ≤ R` such that `|⟨Ω, ψ⟩|² ≤ ∑_k λ_k c_k`. -/
private theorem exists_weights_norm_inner_sq_le (Ω : EuclideanSpace ℂ (α × β))
    {ψ : EuclideanSpace ℂ (α × β)} (hψ : ‖ψ‖ = 1) {R : ℕ} (hr : HasSchmidtRankLe ψ R) :
    ∃ c : Fin (Fintype.card α) → ℝ,
      (∀ k, 0 ≤ c k) ∧ (∀ k, c k ≤ 1) ∧
      (∑ k : Fin (Fintype.card α), c k ≤ (R : ℝ)) ∧
      ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 ≤ ∑ k : Fin (Fintype.card α), schmidtSqCoeffs Ω k * c k := by
  let eEuc : (α → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ α := (EuclideanSpace.equiv α ℂ).symm
  let W : Submodule ℂ (EuclideanSpace ℂ α) :=
    Submodule.map eEuc.toLinearMap (LinearMap.range (coefficients ψ).mulVecLin)
  have hW_dim : Module.finrank ℂ W ≤ R := by
    rw [LinearEquiv.finrank_map_eq]
    exact (hasSchmidtRankLe_iff_schmidtRank_le ψ R).mp hr
  let bW : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W := stdOrthonormalBasis ℂ W
  let w : Fin (Module.finrank ℂ W) → EuclideanSpace ℂ α := fun t => (bW t).val
  let P : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α := W.starProjection
  let Ωcol : β → EuclideanSpace ℂ α := fun j => WithLp.toLp 2 fun i => Ω.ofLp (i, j)
  let ψcol : β → EuclideanSpace ℂ α := fun j => WithLp.toLp 2 fun i => ψ.ofLp (i, j)
  have hP_expand : ∀ x : EuclideanSpace ℂ α,
      ‖P x‖ ^ 2 = ∑ t : Fin (Module.finrank ℂ W), ‖⟪w t, x⟫_ℂ‖ ^ 2 := fun x => by
    change ‖(⟨P x, W.starProjection_apply_mem x⟩ : W)‖ ^ 2 = _
    rw [← bW.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun t _ => congrArg (‖·‖ ^ 2) ?_
    change ⟪(bW t).val, W.starProjection x⟫_ℂ = ⟪(bW t).val, x⟫_ℂ
    rw [← W.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr (bW t).property]
  have hinner_eq : ⟪Ω, ψ⟫_ℂ = ∑ j : β, ⟪P (Ωcol j), ψcol j⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hP_col : P (ψcol j) = ψcol j :=
      W.starProjection_eq_self_iff.mpr
        ⟨_, (Matrix.range_mulVecLin (coefficients ψ)).symm ▸ Submodule.subset_span ⟨j, rfl⟩, rfl⟩
    change ⟪Ωcol j, ψcol j⟫_ℂ = _
    conv_lhs => rw [← hP_col]
    exact (W.inner_starProjection_left_eq_right (Ωcol j) (ψcol j)).symm
  have hcs_j : ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 ≤ ∑ j : β, ‖P (Ωcol j)‖ ^ 2 := by
    have hsum_ψ : ∑ j : β, ‖ψcol j‖ ^ 2 = 1 := by
      rw [← one_pow 2, ← hψ, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => EuclideanSpace.norm_sq_eq (ψcol j)
    have htri : ‖⟪Ω, ψ⟫_ℂ‖ ≤ ∑ j : β, ‖P (Ωcol j)‖ * ‖ψcol j‖ :=
      hinner_eq ▸ (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => norm_inner_le_norm _ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans <| by
      simpa only [hsum_ψ, mul_one] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : β => ‖P (Ωcol j)‖) (fun j : β => ‖ψcol j‖)
  have hsum_P : ∑ j : β, ‖P (Ωcol j)‖ ^ 2 =
      ∑ k : Fin (Fintype.card α), schmidtSqCoeffs Ω k * ‖P (schmidtLeftVec Ω k)‖ ^ 2 := by
    simp_rw [hP_expand]
    rw [Finset.sum_comm]
    simp_rw [Ωcol, sum_norm_sq_inner_col_eq Ω]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  refine ⟨fun k => ‖P (schmidtLeftVec Ω k)‖ ^ 2, fun _ => sq_nonneg _, fun k => ?_, ?_,
    hcs_j.trans_eq hsum_P⟩
  · have hle : ‖P (schmidtLeftVec Ω k)‖ ≤ 1 :=
      (W.norm_starProjection_apply_le _).trans_eq ((schmidtLeftVec_orthonormal Ω).1 k)
    nlinarith [norm_nonneg (P (schmidtLeftVec Ω k))]
  · simp_rw [hP_expand]
    rw [Finset.sum_comm]
    have hparseval : ∀ t : Fin (Module.finrank ℂ W),
        ∑ k : Fin (Fintype.card α), ‖⟪w t, schmidtLeftVec Ω k⟫_ℂ‖ ^ 2 = 1 := fun t => by
      have h1 := (schmidtLeftVec_orthonormalBasis Ω).sum_sq_norm_inner_right (w t)
      rw [show ‖w t‖ = 1 from bW.orthonormal.1 t, one_pow] at h1
      exact (Finset.sum_congr rfl fun k _ => by
        rw [← schmidtLeftVec_eq_basis Ω k, ← inner_conj_symm, RCLike.norm_conj]).trans h1
    simp_rw [hparseval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr hW_dim

/-- **Cauchy–Schwarz rank-`D` overlap bound**: any unit bipartite state `ψ` of Schmidt rank `≤ D`
has squared overlap with `Ω` at most `D * topSchmidtSq Ω`. -/
theorem norm_inner_sq_le_mul_topSchmidtSq (Ω : EuclideanSpace ℂ (α × β))
    {ψ : EuclideanSpace ℂ (α × β)} (hψ : ‖ψ‖ = 1) {D : ℕ} (hD : HasSchmidtRankLe ψ D) :
    ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 ≤ (D : ℝ) * topSchmidtSq Ω := by
  obtain ⟨c, hc0, _, hcsum, hov⟩ := exists_weights_norm_inner_sq_le Ω hψ hD
  calc ‖⟪Ω, ψ⟫_ℂ‖ ^ 2
      ≤ ∑ k : Fin (Fintype.card α), schmidtSqCoeffs Ω k * c k := hov
    _ ≤ ∑ k : Fin (Fintype.card α), topSchmidtSq Ω * c k :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (schmidtSqCoeffs_le_topSchmidtSq Ω k) (hc0 k)
    _ = topSchmidtSq Ω * ∑ k : Fin (Fintype.card α), c k := (Finset.mul_sum _ _ _).symm
    _ ≤ topSchmidtSq Ω * (D : ℝ) :=
        mul_le_mul_of_nonneg_left hcsum (topSchmidtSq_nonneg Ω)
    _ = (D : ℝ) * topSchmidtSq Ω := mul_comm _ _

/-- **Eckart–Young / Ky Fan best-rank-`R` overlap bound** ([AradLandauVazirani2012],
arXiv:1111.2970v2, §II.B, Fact II.2, p. 4): any unit bipartite state `ψ` of Schmidt rank `≤ R`
satisfies `|⟨Ω, ψ⟩|² ≤ ‖Ω‖² - schmidtTail Ω R`. -/
theorem norm_inner_sq_le_norm_sq_sub_schmidtTail (Ω : EuclideanSpace ℂ (α × β))
    {ψ : EuclideanSpace ℂ (α × β)} (hψ : ‖ψ‖ = 1) {R : ℕ} (hr : HasSchmidtRankLe ψ R) :
    ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 ≤ ‖Ω‖ ^ 2 - schmidtTail Ω R := by
  obtain ⟨c, hc0, hc1, hcsum, hov⟩ := exists_weights_norm_inner_sq_le Ω hψ hr
  by_cases hR : R < Fintype.card α
  · let s := Finset.univ.filter (fun k : Fin (Fintype.card α) => k.val < R)
    let t := Finset.univ.filter (fun k : Fin (Fintype.card α) => ¬ k.val < R)
    let μ : ℝ := schmidtSqCoeffs Ω ⟨R, hR⟩
    have hμ0 : 0 ≤ μ := schmidtSqCoeffs_nonneg Ω ⟨R, hR⟩
    have hcard_lt : s.card = R := by
      have hbij : s.card = (Finset.range R).card :=
        Finset.card_bij (fun k _ => k.val)
          (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun j hj => ⟨⟨j, lt_trans (Finset.mem_range.mp hj) hR⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    have hsum1 : ∑ k ∈ s, schmidtSqCoeffs Ω k * c k ≤
        (∑ k ∈ s, schmidtSqCoeffs Ω k) - μ * ((R : ℝ) - ∑ k ∈ s, c k) := by
      calc ∑ k ∈ s, schmidtSqCoeffs Ω k * c k
          ≤ ∑ k ∈ s, (schmidtSqCoeffs Ω k - μ * (1 - c k)) :=
            Finset.sum_le_sum fun k hk => by
              have hge : μ ≤ schmidtSqCoeffs Ω k :=
                schmidtSqCoeffs_antitone Ω (Nat.le_of_lt (Finset.mem_filter.mp hk).2)
              nlinarith [hc1 k]
        _ = (∑ k ∈ s, schmidtSqCoeffs Ω k) - μ * ((R : ℝ) - ∑ k ∈ s, c k) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
              Finset.sum_const, hcard_lt, nsmul_eq_mul, mul_one]
    have hsum2 : ∑ k ∈ t, schmidtSqCoeffs Ω k * c k ≤ μ * ∑ k ∈ t, c k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
        (schmidtSqCoeffs_antitone Ω (not_lt.mp (Finset.mem_filter.mp hk).2)) (hc0 k)
    have hsplit_c : (∑ k ∈ s, c k) + (∑ k ∈ t, c k) = ∑ k : Fin (Fintype.card α), c k :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have hsplit_lc : (∑ k ∈ s, schmidtSqCoeffs Ω k * c k) + (∑ k ∈ t, schmidtSqCoeffs Ω k * c k) =
        ∑ k : Fin (Fintype.card α), schmidtSqCoeffs Ω k * c k :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have hsum_top : ∑ k ∈ s, schmidtSqCoeffs Ω k = ‖Ω‖ ^ 2 - schmidtTail Ω R := by
      linarith [sum_lt_add_schmidtTail Ω R]
    nlinarith
  · push Not at hR
    have htail0 : schmidtTail Ω R = 0 := Finset.sum_eq_zero fun k hk =>
      absurd (le_trans hR (Finset.mem_filter.mp hk).2) (not_le_of_gt k.isLt)
    rw [htail0, sub_zero, ← sum_schmidtSqCoeffs Ω]
    exact hov.trans (Finset.sum_le_sum fun k _ => by nlinarith [schmidtSqCoeffs_nonneg Ω k, hc1 k])

/-- Unit-vector form of the Eckart–Young / Ky Fan rank-`R` overlap bound:
`‖⟪Ω, ψ⟫_ℂ‖² ≤ 1 - schmidtTail Ω R` (equivalently `schmidtTail Ω R ≤ 1 - ‖⟪Ω, ψ⟫_ℂ‖²`). -/
theorem norm_inner_sq_le_one_sub_schmidtTail {Ω : EuclideanSpace ℂ (α × β)} (hΩ : ‖Ω‖ = 1)
    {ψ : EuclideanSpace ℂ (α × β)} (hψ : ‖ψ‖ = 1) {R : ℕ} (hr : HasSchmidtRankLe ψ R) :
    ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 ≤ 1 - schmidtTail Ω R := by
  have h := norm_inner_sq_le_norm_sq_sub_schmidtTail Ω hψ hr
  rwa [hΩ, one_pow] at h

end SchmidtSpectrum

/-! ### AGSP definition and Arad–Landau–Vazirani (2012) Lemma III.2 -/

section AGSP

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- A `(D, Δ)`-**Approximate Ground State Projection (AGSP)** for a unit bipartite state `Ω`
([AradLandauVazirani2012], arXiv:1111.2970v2, §III, Definition III.1, p. 6): an operator `K`
fixing `Ω`, preserving `Ωᗮ`, shrinking every `φ ⊥ Ω` by at most `Δ` in norm (unsquared
operator-norm shrinking factor; `Δ²` matches the squared shrinking parameter `Δ` of Definition
III.1), and multiplying bipartite state Schmidt rank by at most `D`
(`SR(K |φ⟩) ≤ D · SR(|φ⟩)`). -/
structure IsAGSP (K : Matrix (α × β) (α × β) ℂ) (Ω : EuclideanSpace ℂ (α × β))
    (D : ℕ) (Δ : ℝ) : Prop where
  /-- The target ground state `Ω` has unit norm. -/
  unit_gs : ‖Ω‖ = 1
  /-- The shrinking factor `Δ` is nonnegative. -/
  nonneg_delta : 0 ≤ Δ
  /-- Ground-space invariance: `K |Ω⟩ = |Ω⟩`. -/
  fixed_gs : Matrix.toEuclideanCLM (𝕜 := ℂ) K Ω = Ω
  /-- Orthogonal-complement invariance: `K` maps `Ωᗮ` into `Ωᗮ`. -/
  maps_orth : ∀ φ : EuclideanSpace ℂ (α × β),
    ⟪Ω, φ⟫_ℂ = 0 → ⟪Ω, Matrix.toEuclideanCLM (𝕜 := ℂ) K φ⟫_ℂ = 0
  /-- Shrinking: `‖K φ‖ ≤ Δ ‖φ‖` for every `φ ⊥ Ω`. -/
  shrinking : ∀ φ : EuclideanSpace ℂ (α × β),
    ⟪Ω, φ⟫_ℂ = 0 → ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K φ‖ ≤ Δ * ‖φ‖
  /-- Entangling: `K` multiplies bipartite state Schmidt rank by at most `D`. -/
  entangling : ∀ (φ : EuclideanSpace ℂ (α × β)) (r : ℕ),
    HasSchmidtRankLe φ r → HasSchmidtRankLe (Matrix.toEuclideanCLM (𝕜 := ℂ) K φ) (D * r)

namespace IsAGSP

/-- Powers of a `(D, Δ)`-AGSP are `(D^r, Δ^r)`-AGSPs. -/
theorem pow {K : Matrix (α × β) (α × β) ℂ} {Ω : EuclideanSpace ℂ (α × β)}
    {D : ℕ} {Δ : ℝ} (h : IsAGSP K Ω D Δ) (r : ℕ) :
    IsAGSP (K ^ r) Ω (D ^ r) (Δ ^ r) := by
  have horth : ∀ k : ℕ, ∀ φ : EuclideanSpace ℂ (α × β), ⟪Ω, φ⟫_ℂ = 0 →
      ⟪Ω, Matrix.toEuclideanCLM (𝕜 := ℂ) (K ^ k) φ⟫_ℂ = 0 := fun k => by
    induction k with
    | zero =>
      intro φ hφ
      rwa [pow_zero, map_one, one_apply_eq_self]
    | succ k ih =>
      intro φ hφ
      rw [pow_succ', map_mul, mul_apply_eq_comp]
      exact h.maps_orth _ (ih φ hφ)
  refine
    { unit_gs := h.unit_gs
      nonneg_delta := pow_nonneg h.nonneg_delta r
      fixed_gs := ?_
      maps_orth := horth r
      shrinking := ?_
      entangling := ?_ }
  · induction r with
    | zero => rw [pow_zero, map_one, one_apply_eq_self]
    | succ r ih => rw [pow_succ', map_mul, mul_apply_eq_comp, ih, h.fixed_gs]
  · induction r with
    | zero =>
      intro φ _
      rw [pow_zero, pow_zero, map_one, one_apply_eq_self, one_mul]
    | succ r ih =>
      intro φ hφ
      rw [pow_succ', map_mul, mul_apply_eq_comp, pow_succ', mul_assoc]
      exact (h.shrinking _ (horth r φ hφ)).trans
        (mul_le_mul_of_nonneg_left (ih φ hφ) h.nonneg_delta)
  · induction r with
    | zero =>
      intro φ m hφ
      simpa only [pow_zero, map_one, one_apply_eq_self, one_mul] using hφ
    | succ r ih =>
      intro φ m hφ
      rw [pow_succ', map_mul, mul_apply_eq_comp, pow_succ', mul_assoc]
      exact h.entangling _ _ (ih φ m hφ)

end IsAGSP

/-- Orthogonal decomposition helper for applying an AGSP `K` to any unit vector `φ`. -/
private theorem agsp_apply_decomp {K : Matrix (α × β) (α × β) ℂ} {Ω : EuclideanSpace ℂ (α × β)}
    {D : ℕ} {Δ : ℝ} (h : IsAGSP K Ω D Δ) {φ : EuclideanSpace ℂ (α × β)} (hφ : ‖φ‖ = 1) :
    let a : ℂ := ⟪Ω, φ⟫_ℂ
    let φ_perp : EuclideanSpace ℂ (α × β) := φ - a • Ω
    ⟪Ω, Matrix.toEuclideanCLM (𝕜 := ℂ) K φ⟫_ℂ = a ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K φ‖ ^ 2 =
      ‖a‖ ^ 2 + ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K φ_perp‖ ^ 2 ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K φ_perp‖ ^ 2 ≤ Δ ^ 2 * (1 - ‖a‖ ^ 2) := by
  intro a φ_perp
  have hΩ2 : ⟪Ω, Ω⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, h.unit_gs]
    norm_num
  have hperp_orth : ⟪Ω, φ_perp⟫_ℂ = 0 := by
    simp only [φ_perp, inner_sub_right, inner_smul_right, hΩ2, mul_one, a, sub_self]
  have hφ_split : φ = a • Ω + φ_perp := by
    simp only [φ_perp, add_sub_cancel]
  have hKφ_split : Matrix.toEuclideanCLM (𝕜 := ℂ) K φ =
      a • Ω + Matrix.toEuclideanCLM (𝕜 := ℂ) K φ_perp := by
    conv_lhs => rw [hφ_split]
    rw [map_add, map_smul, h.fixed_gs]
  have hKperp_orth : ⟪Ω, Matrix.toEuclideanCLM (𝕜 := ℂ) K φ_perp⟫_ℂ = 0 :=
    h.maps_orth _ hperp_orth
  have hpyth_vec : ∀ u : EuclideanSpace ℂ (α × β), ⟪Ω, u⟫_ℂ = 0 →
      ‖a • Ω + u‖ ^ 2 = ‖a‖ ^ 2 + ‖u‖ ^ 2 := fun u hu => by
    have h0 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (a • Ω) u
      (by rw [inner_smul_left, hu, mul_zero])
    simpa only [sq, norm_smul, h.unit_gs, mul_one] using h0
  have hperp_sq : ‖φ_perp‖ ^ 2 = 1 - ‖a‖ ^ 2 := by
    have h := hpyth_vec φ_perp hperp_orth
    rw [← hφ_split, hφ, one_pow] at h
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hKφ_split, inner_add_right, inner_smul_right, hΩ2, mul_one, hKperp_orth, add_zero]
  · rw [hKφ_split]
    exact hpyth_vec (Matrix.toEuclideanCLM (𝕜 := ℂ) K φ_perp) hKperp_orth
  · have hsh := h.shrinking φ_perp hperp_orth
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hsh 2
    rw [mul_pow, hperp_sq] at hsq
    exact hsq

/-- Shared ALV12 Lemma III.2 bootstrap step on the optimal unit product state `φ`:
produces the normalized rank-`D` state `ψ = K φ / ‖K φ‖` together with
`1 ≤ D * (topSchmidtSq Ω + Δ²)` and `1 - D * Δ² ≤ ‖⟪Ω, ψ⟫‖²`. -/
private theorem agsp_product_bootstrap {K : Matrix (α × β) (α × β) ℂ}
    {Ω : EuclideanSpace ℂ (α × β)} {D : ℕ} {Δ : ℝ} (h : IsAGSP K Ω D Δ) :
    ∃ ψ : EuclideanSpace ℂ (α × β),
      ‖ψ‖ = 1 ∧ HasSchmidtRankLe ψ D ∧
      1 ≤ (D : ℝ) * (topSchmidtSq Ω + Δ ^ 2) ∧
      1 - (D : ℝ) * Δ ^ 2 ≤ ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 := by
  obtain ⟨φ, hφ1, hφr, hφov⟩ := exists_product_state_overlap_eq_top_schmidt h.unit_gs
  obtain ⟨hinner, hnorm_sq, hperp_le⟩ := agsp_apply_decomp h hφ1
  have htop_pos : 0 < topSchmidtSq Ω := (topSchmidtSq_pos_of_norm_eq_one h.unit_gs).2
  have hKφ_pos : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K φ‖ := by
    have hsq_pos : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K φ‖ ^ 2 := by
      rw [hnorm_sq, hφov]
      linarith [sq_nonneg ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K (φ - ⟪Ω, φ⟫_ℂ • Ω)‖]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) K φ)]
  have hKφ_sq_pos : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K φ‖ ^ 2 := pow_pos hKφ_pos 2
  let ψ : EuclideanSpace ℂ (α × β) :=
    ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) K φ‖⁻¹ : ℝ) : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) K φ
  have hψ1 : ‖ψ‖ = 1 := by
    simp only [ψ, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hKφ_pos), inv_mul_cancel₀ hKφ_pos.ne']
  have hψr : HasSchmidtRankLe ψ D := by
    have h1 := h.entangling φ 1 hφr
    rw [mul_one] at h1
    exact hasSchmidtRankLe_smul h1 _
  have hψov : ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 = topSchmidtSq Ω / ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K φ‖ ^ 2 := by
    simp only [ψ, inner_smul_right, hinner, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hKφ_pos), mul_pow, inv_pow, hφov]
    rw [inv_mul_eq_div]
  have h1_le_DK : 1 ≤ (D : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K φ‖ ^ 2 := by
    have hcs := norm_inner_sq_le_mul_topSchmidtSq Ω hψ1 hψr
    rw [hψov, div_le_iff₀ hKφ_sq_pos] at hcs
    nlinarith
  have hperp_le' : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K (φ - ⟪Ω, φ⟫_ℂ • Ω)‖ ^ 2 ≤ Δ ^ 2 := by
    nlinarith [hperp_le, hφov, htop_pos, sq_nonneg Δ]
  have hK_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K φ‖ ^ 2 ≤ topSchmidtSq Ω + Δ ^ 2 := by
    rw [hnorm_sq, hφov]; linarith
  have hψ_err : 1 - ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 ≤ (D : ℝ) * Δ ^ 2 := by
    have hsub : 1 - ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K (φ - ⟪Ω, φ⟫_ℂ • Ω)‖ ^ 2 /
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) K φ‖ ^ 2 := by
      rw [hψov, one_sub_div hKφ_sq_pos.ne', hnorm_sq, hφov]
      ring
    rw [hsub, div_le_iff₀ hKφ_sq_pos]
    nlinarith [hperp_le', h1_le_DK, sq_nonneg Δ]
  refine ⟨ψ, hψ1, hψr, ?_, by linarith⟩
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  nlinarith

private theorem agsp_pos_rank {K : Matrix (α × β) (α × β) ℂ} {Ω : EuclideanSpace ℂ (α × β)}
    {D : ℕ} {Δ : ℝ} (h : IsAGSP K Ω D Δ) : 0 < D := by
  obtain ⟨_, _, _, hboot, _⟩ := agsp_product_bootstrap h
  exact Nat.pos_of_ne_zero fun h0 => by subst h0; norm_num at hboot

/-- **Sharper ALV12 Lemma III.2 Bootstrap** ([AradLandauVazirani2012], arXiv:1111.2970v2, §III,
Lemma III.2, p. 6): for any `(D, Δ)`-AGSP (`1 ≤ D` follows automatically from `IsAGSP`), the
leading squared Schmidt coefficient of `Ω` obeys `1 / D - Δ² ≤ λ₀` (in particular, `1 / (2 D) ≤
λ₀` whenever `D * Δ² ≤ 1 / 2`). -/
theorem agsp_top_schmidt_ge {K : Matrix (α × β) (α × β) ℂ} {Ω : EuclideanSpace ℂ (α × β)}
    {D : ℕ} {Δ : ℝ} (h : IsAGSP K Ω D Δ) :
    1 / (D : ℝ) - Δ ^ 2 ≤ topSchmidtSq Ω := by
  obtain ⟨_, _, _, hboot, _⟩ := agsp_product_bootstrap h
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (agsp_pos_rank h)
  have hdiv : 1 / (D : ℝ) ≤ topSchmidtSq Ω + Δ ^ 2 := by
    rw [div_le_iff₀ hDpos]
    linarith
  linarith

/-- **Arad–Landau–Vazirani (2012) Lemma III.2** ([AradLandauVazirani2012], arXiv:1111.2970v2,
§III, p. 6): if there exists a `(D, Δ)`-AGSP for a unit bipartite state `Ω` with `D * Δ² ≤ 1 / 2`
(matching `D · Δ_ALV ≤ 1 / 2` in the source's squared-`Δ` convention), then there exists a unit
product state `φ` (`HasSchmidtRankLe φ 1`) whose overlap with `Ω` satisfies
`1 / √(2 * D) ≤ ‖⟪Ω, φ⟫_ℂ‖`. -/
theorem agsp_exists_product_state_overlap_ge {K : Matrix (α × β) (α × β) ℂ}
    {Ω : EuclideanSpace ℂ (α × β)} {D : ℕ} {Δ : ℝ} (h : IsAGSP K Ω D Δ)
    (hhalf : (D : ℝ) * Δ ^ 2 ≤ 1 / 2) :
    ∃ φ : EuclideanSpace ℂ (α × β),
      ‖φ‖ = 1 ∧ HasSchmidtRankLe φ 1 ∧ 1 / Real.sqrt (2 * (D : ℝ)) ≤ ‖⟪Ω, φ⟫_ℂ‖ := by
  obtain ⟨φ, hφ1, hφr, hφov⟩ := exists_product_state_overlap_eq_top_schmidt h.unit_gs
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (agsp_pos_rank h)
  have hge := agsp_top_schmidt_ge h
  have hΔ2 : Δ ^ 2 ≤ 1 / (2 * (D : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsq : (1 / Real.sqrt (2 * (D : ℝ))) ^ 2 ≤ ‖⟪Ω, φ⟫_ℂ‖ ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity), hφov]
    have h12 : 1 / (2 * (D : ℝ)) = 1 / (D : ℝ) - 1 / (2 * (D : ℝ)) := by
      field_simp [hDpos.ne']
      ring
    linarith
  refine ⟨φ, hφ1, hφr, ?_⟩
  nlinarith [norm_nonneg ⟪Ω, φ⟫_ℂ, div_nonneg zero_le_one (Real.sqrt_nonneg (2 * (D : ℝ)))]

/-- **Single-Step AGSP Schmidt-Tail Bound** (original quantitative consequence of the
[AradLandauVazirani2012] Lemma III.2 bootstrap and Fact II.2): for any `(D, Δ)`-AGSP for a unit
bipartite state `Ω`, `schmidtTail Ω D ≤ D * Δ²`. -/
theorem agsp_schmidtTail_le {K : Matrix (α × β) (α × β) ℂ}
    {Ω : EuclideanSpace ℂ (α × β)} {D : ℕ} {Δ : ℝ} (h : IsAGSP K Ω D Δ) :
    schmidtTail Ω D ≤ (D : ℝ) * Δ ^ 2 := by
  obtain ⟨ψ, hψ1, hψr, _, hψov⟩ := agsp_product_bootstrap h
  have hey := norm_inner_sq_le_one_sub_schmidtTail h.unit_gs hψ1 hψr
  linarith

/-- **Single-Step AGSP Rank-`D` Overlap Witness** (original quantitative consequence of the
[AradLandauVazirani2012] Lemma III.2 bootstrap): for any `(D, Δ)`-AGSP for a unit bipartite state
`Ω`, there exists a unit state `ψ` of Schmidt rank `≤ D` with `1 - D * Δ² ≤ ‖⟪Ω, ψ⟫_ℂ‖²`. -/
theorem agsp_exists_rank_le_overlap {K : Matrix (α × β) (α × β) ℂ}
    {Ω : EuclideanSpace ℂ (α × β)} {D : ℕ} {Δ : ℝ} (h : IsAGSP K Ω D Δ) :
    ∃ ψ : EuclideanSpace ℂ (α × β),
      ‖ψ‖ = 1 ∧ HasSchmidtRankLe ψ D ∧ 1 - (D : ℝ) * Δ ^ 2 ≤ ‖⟪Ω, ψ⟫_ℂ‖ ^ 2 := by
  obtain ⟨ψ, hψ1, hψr, _, hψov⟩ := agsp_product_bootstrap h
  exact ⟨ψ, hψ1, hψr, hψov⟩

/-- One-step iteration applying `K^s` to an optimal rank-`D` truncation of `Ω`. -/
private theorem agsp_schmidtTail_pow_succ_step {K : Matrix (α × β) (α × β) ℂ}
    {Ω : EuclideanSpace ℂ (α × β)} {D : ℕ} {Δ : ℝ} (h : IsAGSP K Ω D Δ)
    (hsmall : (D : ℝ) * Δ ^ 2 < 1) (s : ℕ) :
    schmidtTail Ω (D ^ (s + 1)) ≤
      (Δ ^ (2 * s) * schmidtTail Ω D) / (1 - (D : ℝ) * Δ ^ 2) := by
  have htail_D := agsp_schmidtTail_le h
  obtain ⟨ψ₀, hψ₀1, hψ₀r, hψ₀ov⟩ :=
    exists_rank_le_state_overlap_eq_one_sub_tail h.unit_gs (agsp_pos_rank h)
  have hKs := h.pow s
  obtain ⟨hKs_in, hKs_sq, hKs_perp⟩ := agsp_apply_decomp hKs hψ₀1
  have hdenom_pos : 0 < 1 - (D : ℝ) * Δ ^ 2 := by linarith
  have hKs_sq_ge : 1 - (D : ℝ) * Δ ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (K ^ s) ψ₀‖ ^ 2 := by
    rw [hKs_sq, hψ₀ov]
    linarith [htail_D,
      sq_nonneg ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (K ^ s) (ψ₀ - ⟪Ω, ψ₀⟫_ℂ • Ω)‖]
  have hKs_sq_pos : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (K ^ s) ψ₀‖ ^ 2 :=
    lt_of_lt_of_le hdenom_pos hKs_sq_ge
  have hKs_pos : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (K ^ s) ψ₀‖ := by
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (K ^ s) ψ₀)]
  let ψs : EuclideanSpace ℂ (α × β) :=
    ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) (K ^ s) ψ₀‖⁻¹ : ℝ) : ℂ) •
      Matrix.toEuclideanCLM (𝕜 := ℂ) (K ^ s) ψ₀
  have hψs1 : ‖ψs‖ = 1 := by
    simp only [ψs, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hKs_pos), inv_mul_cancel₀ hKs_pos.ne']
  have hψsr : HasSchmidtRankLe ψs (D ^ (s + 1)) := by
    have h1 := hKs.entangling ψ₀ D hψ₀r
    rw [← pow_succ] at h1
    exact hasSchmidtRankLe_smul h1 _
  have hsub : 1 - ‖⟪Ω, ψs⟫_ℂ‖ ^ 2 =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (K ^ s) (ψ₀ - ⟪Ω, ψ₀⟫_ℂ • Ω)‖ ^ 2 /
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (K ^ s) ψ₀‖ ^ 2 := by
    have hψsov : ‖⟪Ω, ψs⟫_ℂ‖ ^ 2 =
        (1 - schmidtTail Ω D) / ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (K ^ s) ψ₀‖ ^ 2 := by
      simp only [ψs, inner_smul_right, hKs_in, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hKs_pos), mul_pow, inv_pow, hψ₀ov]
      rw [inv_mul_eq_div]
    rw [hψsov, one_sub_div hKs_sq_pos.ne', hKs_sq, hψ₀ov]
    ring
  have hey := norm_inner_sq_le_one_sub_schmidtTail h.unit_gs hψs1 hψsr
  have hperp_num : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (K ^ s) (ψ₀ - ⟪Ω, ψ₀⟫_ℂ • Ω)‖ ^ 2 ≤
      Δ ^ (2 * s) * schmidtTail Ω D := by
    rw [hψ₀ov, sub_sub_cancel, ← pow_mul, mul_comm s 2] at hKs_perp
    exact hKs_perp
  have hfrac : 1 - ‖⟪Ω, ψs⟫_ℂ‖ ^ 2 ≤
      (Δ ^ (2 * s) * schmidtTail Ω D) / (1 - (D : ℝ) * Δ ^ 2) := by
    rw [hsub]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (K ^ s) (ψ₀ - ⟪Ω, ψ₀⟫_ℂ • Ω)‖ ^ 2 /
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (K ^ s) ψ₀‖ ^ 2
        ≤ (Δ ^ (2 * s) * schmidtTail Ω D) /
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (K ^ s) ψ₀‖ ^ 2 :=
          div_le_div_of_nonneg_right hperp_num hKs_sq_pos.le
      _ ≤ (Δ ^ (2 * s) * schmidtTail Ω D) / (1 - (D : ℝ) * Δ ^ 2) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (pow_nonneg h.nonneg_delta _) (schmidtTail_nonneg Ω D))
            hdenom_pos hKs_sq_ge
  linarith

/-- **Exponential Schmidt-Tail Decay Step** (step toward [AradLandauVazirani2012] Lemma III.3;
cf. the unnumbered tail estimate `∑_{i > D^ℓ} λ_i²` in arXiv:1111.2970v2, Appendix, p. 13):
for any `(D, Δ)`-AGSP with `D * Δ² < 1`, every `r : ℕ` satisfies
`schmidtTail Ω (D^r) ≤ (D / (1 - D * Δ²)) * Δ^(2 * r)`. -/
theorem agsp_schmidtTail_pow_le {K : Matrix (α × β) (α × β) ℂ}
    {Ω : EuclideanSpace ℂ (α × β)} {D : ℕ} {Δ : ℝ} (h : IsAGSP K Ω D Δ)
    (hsmall : (D : ℝ) * Δ ^ 2 < 1) (r : ℕ) :
    schmidtTail Ω (D ^ r) ≤ ((D : ℝ) / (1 - (D : ℝ) * Δ ^ 2)) * Δ ^ (2 * r) := by
  have hdenom_pos : 0 < 1 - (D : ℝ) * Δ ^ 2 := by linarith
  cases r with
  | zero =>
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast agsp_pos_rank h
    have htail1 : schmidtTail Ω 1 ≤ 1 := by
      have hsum := sum_lt_add_schmidtTail Ω 1
      rw [h.unit_gs, one_pow] at hsum
      have hnn : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card α) => k.val < 1),
          schmidtSqCoeffs Ω k := Finset.sum_nonneg fun k _ => schmidtSqCoeffs_nonneg Ω k
      linarith
    have h1le : (1 : ℝ) ≤ (D : ℝ) / (1 - (D : ℝ) * Δ ^ 2) := by
      rw [le_div_iff₀ hdenom_pos]
      nlinarith [sq_nonneg Δ]
    simpa only [pow_zero, mul_zero, mul_one] using htail1.trans h1le
  | succ s =>
    have hnum : Δ ^ (2 * s) * schmidtTail Ω D ≤ (D : ℝ) * Δ ^ (2 * (s + 1)) := by
      rw [show Δ ^ (2 * (s + 1)) = Δ ^ (2 * s) * Δ ^ 2 by rw [Nat.mul_add, mul_one, pow_add]]
      calc Δ ^ (2 * s) * schmidtTail Ω D
          ≤ Δ ^ (2 * s) * ((D : ℝ) * Δ ^ 2) :=
            mul_le_mul_of_nonneg_left (agsp_schmidtTail_le h) (pow_nonneg h.nonneg_delta _)
        _ = (D : ℝ) * (Δ ^ (2 * s) * Δ ^ 2) := by ring
    calc schmidtTail Ω (D ^ (s + 1))
        ≤ (Δ ^ (2 * s) * schmidtTail Ω D) / (1 - (D : ℝ) * Δ ^ 2) :=
          agsp_schmidtTail_pow_succ_step h hsmall s
      _ ≤ ((D : ℝ) * Δ ^ (2 * (s + 1))) / (1 - (D : ℝ) * Δ ^ 2) :=
          div_le_div_of_nonneg_right hnum hdenom_pos.le
      _ = ((D : ℝ) / (1 - (D : ℝ) * Δ ^ 2)) * Δ ^ (2 * (s + 1)) := by ring

/-- **Prefactor-Free Exponential Schmidt-Tail Decay Step** (step toward [AradLandauVazirani2012]
Lemma III.3; cf. arXiv:1111.2970v2, Appendix, p. 13): when `D * Δ² ≤ 1 / 2`, every `r : ℕ`
satisfies `schmidtTail Ω (D^(r + 1)) ≤ Δ^(2 * r)`. -/
theorem agsp_schmidtTail_pow_succ_le {K : Matrix (α × β) (α × β) ℂ}
    {Ω : EuclideanSpace ℂ (α × β)} {D : ℕ} {Δ : ℝ} (h : IsAGSP K Ω D Δ)
    (hhalf : (D : ℝ) * Δ ^ 2 ≤ 1 / 2) (r : ℕ) :
    schmidtTail Ω (D ^ (r + 1)) ≤ Δ ^ (2 * r) := by
  have hsmall : (D : ℝ) * Δ ^ 2 < 1 := by linarith
  have hdenom_ge : (1 / 2 : ℝ) ≤ 1 - (D : ℝ) * Δ ^ 2 := by linarith
  have hdenom_pos : 0 < 1 - (D : ℝ) * Δ ^ 2 := by linarith
  have hnum : Δ ^ (2 * r) * schmidtTail Ω D ≤ Δ ^ (2 * r) * (1 / 2) :=
    mul_le_mul_of_nonneg_left ((agsp_schmidtTail_le h).trans hhalf) (pow_nonneg h.nonneg_delta _)
  calc schmidtTail Ω (D ^ (r + 1))
      ≤ (Δ ^ (2 * r) * schmidtTail Ω D) / (1 - (D : ℝ) * Δ ^ 2) :=
        agsp_schmidtTail_pow_succ_step h hsmall r
    _ ≤ (Δ ^ (2 * r) * (1 / 2)) / (1 - (D : ℝ) * Δ ^ 2) :=
        div_le_div_of_nonneg_right hnum hdenom_pos.le
    _ ≤ (Δ ^ (2 * r) * (1 / 2)) / (1 / 2) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (pow_nonneg h.nonneg_delta _) (by norm_num)) (by norm_num) hdenom_ge
    _ = Δ ^ (2 * r) := by ring

end AGSP

/-! ### Bipartition reindexing and `detectability_power_is_agsp` -/

section DetectabilityAGSP

variable {n q : ℕ}

/-- Reindex an `n`-qudit operator across the bipartition `A ⊔ Aᶜ` via `configSplitEquiv`. -/
@[expose] def reindexOp (A : Finset (Fin n)) (M : QuditOp n q) :
    Matrix ((A → Fin q) × ((Aᶜ : Finset (Fin n)) → Fin q))
           ((A → Fin q) × ((Aᶜ : Finset (Fin n)) → Fin q)) ℂ :=
  Matrix.reindex (configSplitEquiv A) (configSplitEquiv A) M

private theorem configSplitEquiv_outside_iff (A S : Finset (Fin n))
    (xA yA : A → Fin q) (xB yB : (Aᶜ : Finset (Fin n)) → Fin q) :
    (∀ i : Fin n, i ∉ S →
      (configSplitEquiv A).symm (xA, xB) i = (configSplitEquiv A).symm (yA, yB) i) ↔
    (∀ a : A, a.val ∉ S → xA a = yA a) ∧
    (∀ b : (Aᶜ : Finset (Fin n)), b.val ∉ S → xB b = yB b) := by
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · have := h a.val ha
      simpa only [configSplitEquiv, Equiv.coe_fn_symm_mk, a.property, ↓reduceDIte] using this
    · have hnotA : b.val ∉ A := Finset.mem_compl.mp b.property
      have := h b.val hb
      simpa only [configSplitEquiv, Equiv.coe_fn_symm_mk, hnotA, ↓reduceDIte] using this
  · rintro ⟨hA, hB⟩ i hi
    by_cases hiA : i ∈ A
    · simpa only [configSplitEquiv, Equiv.coe_fn_symm_mk, hiA, ↓reduceDIte] using
        hA ⟨i, hiA⟩ hi
    · have hiB : i ∈ (Aᶜ : Finset (Fin n)) := Finset.mem_compl.mpr hiA
      simpa only [configSplitEquiv, Equiv.coe_fn_symm_mk, hiA, ↓reduceDIte] using
        hB ⟨i, hiB⟩ hi

/-- Helper: decomposing `reindexOp A (liftOp S M)` along the `A`-side intersection `S ∩ A` yields
operator Schmidt rank at most `q ^ (2 * (S ∩ A).card)`. -/
private theorem hasOpSchmidtRankLe_reindexOp_liftOp_left (A S : Finset (Fin n))
    (M : Matrix (S → Fin q) (S → Fin q) ℂ) :
    HasOpSchmidtRankLe (reindexOp A (liftOp S M)) (q ^ (2 * (S ∩ A).card)) := by
  let SA : Finset (Fin n) := S ∩ A
  let Bset : Finset (Fin n) := Aᶜ
  let toA : SA → A := fun i => ⟨i.val, (Finset.mem_inter.mp i.property).2⟩
  let e : (SA → Fin q) × (SA → Fin q) ≃ Fin (q ^ (2 * SA.card)) :=
    (Fintype.equivFin _).trans (finCongr (by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
        ← pow_add, two_mul]))
  let glue : (SA → Fin q) → (Bset → Fin q) → (S → Fin q) := fun u xB i =>
    if h : i.val ∈ A then u ⟨i.val, Finset.mem_inter.mpr ⟨i.property, h⟩⟩
    else xB ⟨i.val, Finset.mem_compl.mpr h⟩
  let opA : Fin (q ^ (2 * SA.card)) → Matrix (A → Fin q) (A → Fin q) ℂ := fun m xA yA =>
    if (∀ i : SA, xA (toA i) = (e.symm m).fst i ∧ yA (toA i) = (e.symm m).snd i) ∧
        (∀ a : A, a.val ∉ S → xA a = yA a)
    then 1 else 0
  let opB : Fin (q ^ (2 * SA.card)) → Matrix (Bset → Fin q) (Bset → Fin q) ℂ := fun m xB yB =>
    if ∀ b : Bset, b.val ∉ S → xB b = yB b then M (glue (e.symm m).fst xB) (glue (e.symm m).snd yB)
    else 0
  refine ⟨opA, opB, ?_⟩
  ext ⟨xA, xB⟩ ⟨yA, yB⟩
  rw [Matrix.sum_apply, ← Equiv.sum_comp e]
  let p₀ : (SA → Fin q) × (SA → Fin q) := (fun i => xA (toA i), fun i => yA (toA i))
  rw [Finset.sum_eq_single p₀]
  · change reindexOp A (liftOp S M) (xA, xB) (yA, yB) = opA (e p₀) xA yA * opB (e p₀) xB yB
    simp only [opA, opB, Equiv.symm_apply_apply, reindexOp, Matrix.reindex_apply,
      Matrix.submatrix_apply, liftOp_apply]
    have hglue : ∀ (uA : A → Fin q) (uB : Bset → Fin q),
        (fun i : S => (configSplitEquiv A).symm (uA, uB) i.val) =
          glue (fun i => uA (toA i)) uB := fun uA uB => funext fun i => by
      by_cases hiA : i.val ∈ A <;>
        simp only [configSplitEquiv, Equiv.coe_fn_symm_mk, glue, toA, hiA, ↓reduceDIte]
    have hmatch : ∀ i : SA, xA (toA i) = p₀.fst i ∧ yA (toA i) = p₀.snd i := fun _ => ⟨rfl, rfl⟩
    simp only [configSplitEquiv_outside_iff, hglue xA xB, hglue yA yB, Bset]
    by_cases hA : ∀ a : A, a.val ∉ S → xA a = yA a <;>
      by_cases hB : ∀ b : (Aᶜ : Finset (Fin n)), b.val ∉ S → xB b = yB b
    · simp only [eq_true hA, eq_true hB, eq_true hmatch, and_self, ↓reduceIte, one_mul]; rfl
    · simp only [eq_true hA, eq_false hB, eq_true hmatch, and_false, ↓reduceIte, mul_zero]
    · simp only [eq_false hA, eq_true hB, eq_true hmatch, false_and, and_false, ↓reduceIte,
        zero_mul]
    · simp only [eq_false hA, eq_false hB, eq_true hmatch, and_false, ↓reduceIte, zero_mul]
  · intro p _ hp
    change opA (e p) xA yA * opB (e p) xB yB = 0
    have hnot : ¬ ∀ i : SA, xA (toA i) = p.fst i ∧ yA (toA i) = p.snd i := fun hall =>
      hp (Prod.ext (funext fun i => (hall i).1.symm) (funext fun i => (hall i).2.symm))
    simp only [opA, Equiv.symm_apply_apply, hnot, false_and, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ p₀) h

/-- Helper: decomposing `reindexOp A (liftOp S M)` along the `B`-side intersection `S \ A`
follows from `hasOpSchmidtRankLe_reindexOp_liftOp_left` on `Aᶜ` by swapping bipartition
factors. -/
private theorem hasOpSchmidtRankLe_reindexOp_liftOp_right (A S : Finset (Fin n))
    (M : Matrix (S → Fin q) (S → Fin q) ℂ) :
    HasOpSchmidtRankLe (reindexOp A (liftOp S M)) (q ^ (2 * (S \ A).card)) := by
  let B : Finset (Fin n) := Aᶜ
  have hSB : S ∩ B = S \ A := by
    ext i
    simp only [B, Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff]
  let eA : ((Bᶜ : Finset (Fin n)) → Fin q) ≃ (A → Fin q) :=
    Equiv.arrowCongr
      (Equiv.subtypeEquivRight fun i => by simp only [B, Finset.mem_compl, not_not])
      (Equiv.refl _)
  have hswap :=
    hasOpSchmidtRankLe_reindex_prod eA (Equiv.refl _)
      (hasOpSchmidtRankLe_swap (hasOpSchmidtRankLe_reindexOp_liftOp_left B S M))
  rw [hSB] at hswap
  have heq :
      Matrix.reindex (eA.prodCongr (Equiv.refl _)) (eA.prodCongr (Equiv.refl _))
          (Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) (reindexOp B (liftOp S M))) =
        reindexOp A (liftOp S M) := by
    ext ⟨xA, xB⟩ ⟨yA, yB⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, reindexOp]
    have hcfg : ∀ (uA : A → Fin q) (uB : B → Fin q),
        (configSplitEquiv B).symm (uB, eA.symm uA) = (configSplitEquiv A).symm (uA, uB) := by
      intro uA uB
      funext i
      by_cases hiA : i ∈ A
      · have hiB : i ∉ B := by simp only [B, Finset.mem_compl, hiA, not_true_eq_false,
          not_false_eq_true]
        simp only [configSplitEquiv, Equiv.coe_fn_symm_mk, hiB, hiA, ↓reduceDIte]
        rfl
      · have hiB : i ∈ B := Finset.mem_compl.mpr hiA
        simp only [configSplitEquiv, Equiv.coe_fn_symm_mk, hiB, hiA, ↓reduceDIte]
    rw [hcfg xA xB, hcfg yA yB]
  rwa [heq] at hswap

/-- Operator Schmidt rank bound for any locally supported `n`-qudit operator across a cut `A`:
`HasOpSchmidtRankLe (reindexOp A (liftOp S M)) (q ^ (2 * min (S ∩ A).card (S \ A).card))`.
In particular, terms contained in `A` or `Aᶜ` have operator Schmidt rank `1`, and 2-local
crossing terms have operator Schmidt rank at most `q²`. -/
theorem hasOpSchmidtRankLe_reindexOp_liftOp (A S : Finset (Fin n))
    (M : Matrix (S → Fin q) (S → Fin q) ℂ) :
    HasOpSchmidtRankLe (reindexOp A (liftOp S M))
      (q ^ (2 * min (S ∩ A).card (S \ A).card)) := by
  by_cases h : (S ∩ A).card ≤ (S \ A).card
  · rw [min_eq_left h]
    exact hasOpSchmidtRankLe_reindexOp_liftOp_left A S M
  · rw [min_eq_right (le_of_not_ge h)]
    exact hasOpSchmidtRankLe_reindexOp_liftOp_right A S M

/-- Matrix-level layer projection `∏_{i : layer i = r} (1 - liftOp (S i) (Q_loc i))`. -/
@[expose] def localLayerMatrix {m g : ℕ} (S : Fin m → Finset (Fin n))
    (Q_loc : ∀ i : Fin m, Matrix (S i → Fin q) (S i → Fin q) ℂ)
    (layer : Fin m → Fin g) (r : Fin g) : QuditOp n q :=
  (((List.finRange m).filter (fun i => decide (layer i = r))).map
    (fun i => (1 : QuditOp n q) - liftOp (S i) (Q_loc i))).prod

/-- Matrix-level detectability operator `DL(H) = Π_{g-1} ⋯ Π_0` for a layered local projector
Hamiltonian. -/
@[expose] def localDLMatrix {m g : ℕ} (S : Fin m → Finset (Fin n))
    (Q_loc : ∀ i : Fin m, Matrix (S i → Fin q) (S i → Fin q) ℂ)
    (layer : Fin m → Fin g) : QuditOp n q :=
  ((List.finRange g).reverse.map (localLayerMatrix S Q_loc layer)).prod

/-- Package a layered local projector Hamiltonian on `n` qudits as a
`LayeredProjectorHamiltonian` on `EuclideanSpace ℂ (QuditConfig n q)`. -/
noncomputable def localLayeredHamiltonian {m g : ℕ} (S : Fin m → Finset (Fin n))
    (Q_loc : ∀ i : Fin m, Matrix (S i → Fin q) (S i → Fin q) ℂ)
    (hproj : ∀ i, IsCodeProjector (Q_loc i))
    (layer : Fin m → Fin g)
    (hcomm : ∀ i j, layer i = layer j →
      liftOp (S i) (Q_loc i) * liftOp (S j) (Q_loc j) =
      liftOp (S j) (Q_loc j) * liftOp (S i) (Q_loc i)) :
    LayeredProjectorHamiltonian (EuclideanSpace ℂ (QuditConfig n q)) m g where
  Q := fun i => Matrix.toEuclideanCLM (𝕜 := ℂ) (liftOp (S i) (Q_loc i))
  isIdemp := fun i => by
    rw [← map_mul, liftOp_mul, (hproj i).idempotent]
  isSelfAdjoint := fun i => by
    change star (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftOp (S i) (Q_loc i))) = _
    rw [← map_star]
    exact congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ))
      ((liftOp_conjTranspose (S i) (Q_loc i)).trans
        (congrArg (liftOp (S i)) (hproj i).isHermitian.eq))
  layer := layer
  comm_same_layer := fun i j hij => by
    rw [← map_mul, ← map_mul, hcomm i j hij]

@[simp] theorem localLayeredHamiltonian_Q {m g : ℕ} (S : Fin m → Finset (Fin n))
    (Q_loc : ∀ i : Fin m, Matrix (S i → Fin q) (S i → Fin q) ℂ)
    (hproj : ∀ i, IsCodeProjector (Q_loc i))
    (layer : Fin m → Fin g)
    (hcomm : ∀ i j, layer i = layer j →
      liftOp (S i) (Q_loc i) * liftOp (S j) (Q_loc j) =
      liftOp (S j) (Q_loc j) * liftOp (S i) (Q_loc i))
    (i : Fin m) :
    (localLayeredHamiltonian S Q_loc hproj layer hcomm).Q i =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (liftOp (S i) (Q_loc i)) := by
  rfl

@[simp] theorem localLayeredHamiltonian_layer {m g : ℕ} (S : Fin m → Finset (Fin n))
    (Q_loc : ∀ i : Fin m, Matrix (S i → Fin q) (S i → Fin q) ℂ)
    (hproj : ∀ i, IsCodeProjector (Q_loc i))
    (layer : Fin m → Fin g)
    (hcomm : ∀ i j, layer i = layer j →
      liftOp (S i) (Q_loc i) * liftOp (S j) (Q_loc j) =
      liftOp (S j) (Q_loc j) * liftOp (S i) (Q_loc i))
    (i : Fin m) :
    (localLayeredHamiltonian S Q_loc hproj layer hcomm).layer i = layer i := by
  rfl

/-- The Euclidean continuous linear map induced by `localDLMatrix` equals the abstract
detectability operator `dlOp` of `localLayeredHamiltonian`. -/
theorem toEuclideanCLM_localDLMatrix {m g : ℕ} (S : Fin m → Finset (Fin n))
    (Q_loc : ∀ i : Fin m, Matrix (S i → Fin q) (S i → Fin q) ℂ)
    (hproj : ∀ i, IsCodeProjector (Q_loc i))
    (layer : Fin m → Fin g)
    (hcomm : ∀ i j, layer i = layer j →
      liftOp (S i) (Q_loc i) * liftOp (S j) (Q_loc j) =
      liftOp (S j) (Q_loc j) * liftOp (S i) (Q_loc i)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (localDLMatrix S Q_loc layer) =
      (localLayeredHamiltonian S Q_loc hproj layer hcomm).dlOp := by
  let L := localLayeredHamiltonian S Q_loc hproj layer hcomm
  have hlayer : ∀ r : Fin g,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (localLayerMatrix S Q_loc layer r) = L.layerProj r := by
    intro r
    rw [localLayerMatrix, map_list_prod, List.map_map, L.layerProj_eq_prod]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, map_sub, map_one, L, localLayeredHamiltonian]
  rw [localDLMatrix, map_list_prod, List.map_map, L.dlOp_eq_prod]
  congr 1
  exact List.map_congr_left fun r _ => hlayer r

private theorem hasOpSchmidtRankLe_reindexOp_listProd {ι : Type*} (A : Finset (Fin n))
    (f : ι → QuditOp n q) (w : ι → ℕ)
    (hf : ∀ x, HasOpSchmidtRankLe (reindexOp A (f x)) (q ^ (2 * w x))) (xs : List ι) :
    HasOpSchmidtRankLe (reindexOp A (xs.map f).prod) (q ^ (2 * (xs.map w).sum)) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.prod_nil, reindexOp, Matrix.reindex_apply,
      Matrix.submatrix_one_equiv, List.sum_nil, mul_zero, pow_zero]
    exact hasOpSchmidtRankLe_one
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, reindexOp, Matrix.reindex_apply,
      ← Matrix.submatrix_mul_equiv (f x) (xs.map f).prod
        (configSplitEquiv A).symm (configSplitEquiv A).symm (configSplitEquiv A).symm,
      List.map_cons, List.sum_cons, Nat.mul_add, pow_add]
    exact hasOpSchmidtRankLe_mul (hf x) ih

private theorem hasOpSchmidtRankLe_reindexOp_localDLMatrix {m g : ℕ}
    (A : Finset (Fin n)) (S : Fin m → Finset (Fin n))
    (Q_loc : ∀ i : Fin m, Matrix (S i → Fin q) (S i → Fin q) ℂ)
    (layer : Fin m → Fin g) :
    HasOpSchmidtRankLe (reindexOp A (localDLMatrix S Q_loc layer))
      (q ^ (2 * ∑ i : Fin m, min (S i ∩ A).card (S i \ A).card)) := by
  let w : Fin m → ℕ := fun i => min (S i ∩ A).card (S i \ A).card
  let lw : Fin g → ℕ := fun r => ∑ i ∈ Finset.univ.filter (fun i : Fin m => layer i = r), w i
  have hterm : ∀ i : Fin m,
      HasOpSchmidtRankLe (reindexOp A ((1 : QuditOp n q) - liftOp (S i) (Q_loc i)))
        (q ^ (2 * w i)) := fun i => by
    have hsub : (1 : QuditOp n q) - liftOp (S i) (Q_loc i) =
        liftOp (S i) ((1 : Matrix (S i → Fin q) (S i → Fin q) ℂ) - Q_loc i) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, liftOp_add, liftOp_one, ← neg_one_smul ℂ (Q_loc i),
        liftOp_smul, neg_one_smul]
    rw [hsub]
    exact hasOpSchmidtRankLe_reindexOp_liftOp A (S i) (1 - Q_loc i)
  have hlayer : ∀ r : Fin g,
      HasOpSchmidtRankLe (reindexOp A (localLayerMatrix S Q_loc layer r)) (q ^ (2 * lw r)) :=
    fun r => by
      have h1 := hasOpSchmidtRankLe_reindexOp_listProd A _ w hterm
        ((List.finRange m).filter (fun i => decide (layer i = r)))
      have hsum : (((List.finRange m).filter (fun i => decide (layer i = r))).map w).sum =
          lw r := by
        rw [← List.sum_toFinset _ ((List.nodup_finRange m).filter _)]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
      rwa [hsum] at h1
  have hfull := hasOpSchmidtRankLe_reindexOp_listProd A (localLayerMatrix S Q_loc layer) lw hlayer
    (List.finRange g).reverse
  have hsum : (((List.finRange g).reverse).map lw).sum = ∑ i : Fin m, w i := by
    rw [← List.sum_toFinset _ (List.nodup_reverse.mpr (List.nodup_finRange g))]
    have hfinset : (List.finRange g).reverse.toFinset = Finset.univ := by
      ext r; simp only [List.mem_toFinset, List.mem_reverse, List.mem_finRange, Finset.mem_univ]
    rw [hfinset]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) w
  rwa [hsum] at hfull

/-- **Detectability-Power AGSP Theorem (general boundary width)** (combining
[AnshuAradVidick2016], arXiv:1602.01210v2, Lemma 2 p. 4 with [AradLandauVazirani2012],
arXiv:1111.2970v2, §II.B Fact II.1 p. 4 and §III p. 6):
for a frustration-free layered local projector Hamiltonian on `n` qudits of dimension `q` with
unique unit ground state `Ω`, spectral gap `γ ≥ 0`, and conflict degree `≤ d` (`0 < d`),
across any bipartition `A ⊆ Fin n` of boundary width
`w = ∑ i, min (S i ∩ A).card (S i \ A).card`, the `ℓ`-th power of `DL(H)` is a
`(q ^ (2 * w * ℓ), (1 / √(γ / d² + 1)) ^ ℓ)`-AGSP for `reindexVec (configSplitEquiv A) Ω`. -/
theorem detectability_power_is_agsp_of_width {m g : ℕ}
    (S : Fin m → Finset (Fin n))
    (Q_loc : ∀ i : Fin m, Matrix (S i → Fin q) (S i → Fin q) ℂ)
    (hproj : ∀ i, IsCodeProjector (Q_loc i))
    (layer : Fin m → Fin g)
    (hcomm : ∀ i j, layer i = layer j →
      liftOp (S i) (Q_loc i) * liftOp (S j) (Q_loc j) =
      liftOp (S j) (Q_loc j) * liftOp (S i) (Q_loc i))
    {d : ℕ} (hd_pos : 0 < d)
    (hd : ∀ i : Fin m,
      (conflictNeighbors (localLayeredHamiltonian S Q_loc hproj layer hcomm).Q i).card ≤ d)
    {Ω : EuclideanSpace ℂ (QuditConfig n q)} (hΩ : ‖Ω‖ = 1)
    (hgs : (localLayeredHamiltonian S Q_loc hproj layer hcomm).groundSubspace =
      Submodule.span ℂ {Ω})
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : ∀ φ ∈ (localLayeredHamiltonian S Q_loc hproj layer hcomm).groundSubspaceᗮ,
      γ * ‖φ‖ ^ 2 ≤ (localLayeredHamiltonian S Q_loc hproj layer hcomm).energy φ)
    (A : Finset (Fin n)) (ℓ : ℕ) :
    IsAGSP
      (reindexOp A (localDLMatrix S Q_loc layer) ^ ℓ)
      (reindexVec (configSplitEquiv A) Ω)
      (q ^ (2 * (∑ i : Fin m, min (S i ∩ A).card (S i \ A).card) * ℓ))
      ((1 / Real.sqrt (γ / (d : ℝ) ^ 2 + 1)) ^ ℓ) := by
  let L := localLayeredHamiltonian S Q_loc hproj layer hcomm
  let DL := localDLMatrix S Q_loc layer
  let U := reindexVec (configSplitEquiv (q := q) A)
  have hDL_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) DL = L.dlOp :=
    toEuclideanCLM_localDLMatrix S Q_loc hproj layer hcomm
  have hreindex : ∀ ψ : EuclideanSpace ℂ (QuditConfig n q),
      Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexOp A DL) (U ψ) =
        U (Matrix.toEuclideanCLM (𝕜 := ℂ) DL ψ) := fun ψ => by
    ext p
    rw [congrFun (Matrix.ofLp_toEuclideanCLM _ _) p, reindexVec_apply,
      congrFun (Matrix.ofLp_toEuclideanCLM _ _) _]
    simpa only [U, reindexOp, Matrix.reindex_apply, Function.comp_def, reindexVec_apply,
      Equiv.symm_symm, Equiv.symm_apply_apply] using
      congrFun (Matrix.submatrix_mulVec_equiv DL (U ψ).ofLp
        (configSplitEquiv A).symm (configSplitEquiv A).symm) p
  have hΩ_gs : Ω ∈ L.groundSubspace := by
    rw [hgs]
    exact Submodule.subset_span (Set.mem_singleton Ω)
  have h1 : IsAGSP (reindexOp A DL) (U Ω)
      (q ^ (2 * ∑ i : Fin m, min (S i ∩ A).card (S i \ A).card))
      (1 / Real.sqrt (γ / (d : ℝ) ^ 2 + 1)) := by
    refine
      { unit_gs := by rw [U.norm_map, hΩ]
        nonneg_delta := by positivity
        fixed_gs := by
          rw [hreindex, hDL_eq, L.dlOp_eq_self_of_mem_groundSubspace hΩ_gs]
        maps_orth := fun φ hφ => ?_
        shrinking := fun φ hφ => ?_
        entangling := fun _ _ hφ =>
          hasSchmidtRankLe_toEuclideanCLM_mul
            (hasOpSchmidtRankLe_reindexOp_localDLMatrix A S Q_loc layer) hφ }
    · obtain ⟨φ₀, rfl⟩ := U.surjective φ
      rw [U.inner_map_map] at hφ
      rw [hreindex, U.inner_map_map, hDL_eq, ← ContinuousLinearMap.adjoint_inner_left,
        L.adjoint_dlOp_eq_self_of_mem_groundSubspace hΩ_gs, hφ]
    · obtain ⟨φ₀, rfl⟩ := U.surjective φ
      rw [U.inner_map_map] at hφ
      have hφ₀_orth : φ₀ ∈ L.groundSubspaceᗮ := by
        rw [hgs, Submodule.mem_orthogonal]
        intro u hu
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        rw [inner_smul_left, hφ, mul_zero]
      rw [hreindex, U.norm_map, U.norm_map, hDL_eq]
      exact L.norm_dlOp_le_of_gap hd_pos hd hγ hgap hφ₀_orth
  have hpow := h1.pow ℓ
  rwa [← pow_mul] at hpow

/-- **Detectability-Power AGSP Theorem (bounded crossing terms)** (combining
[AnshuAradVidick2016], arXiv:1602.01210v2, Lemma 2 p. 4 with [AradLandauVazirani2012],
arXiv:1111.2970v2, §II.B Fact II.1 p. 4 and §III p. 6):
under the same hypotheses (with `0 < q`), if at most `b` terms cross the bipartition `A`
(having both `S i ∩ A` and `S i \ A` nonempty) and every crossing term has crossing width
`min (S i ∩ A).card (S i \ A).card ≤ 1` (in particular, all 2-local terms `(S i).card ≤ 2`),
then `DL(H)^ℓ` is a `(q ^ (2 * b * ℓ), (1 / √(γ / d² + 1)) ^ ℓ)`-AGSP for
`reindexVec (configSplitEquiv A) Ω`. -/
theorem detectability_power_is_agsp {m g : ℕ} (hq : 0 < q)
    (S : Fin m → Finset (Fin n))
    (Q_loc : ∀ i : Fin m, Matrix (S i → Fin q) (S i → Fin q) ℂ)
    (hproj : ∀ i, IsCodeProjector (Q_loc i))
    (layer : Fin m → Fin g)
    (hcomm : ∀ i j, layer i = layer j →
      liftOp (S i) (Q_loc i) * liftOp (S j) (Q_loc j) =
      liftOp (S j) (Q_loc j) * liftOp (S i) (Q_loc i))
    {d : ℕ} (hd_pos : 0 < d)
    (hd : ∀ i : Fin m,
      (conflictNeighbors (localLayeredHamiltonian S Q_loc hproj layer hcomm).Q i).card ≤ d)
    {Ω : EuclideanSpace ℂ (QuditConfig n q)} (hΩ : ‖Ω‖ = 1)
    (hgs : (localLayeredHamiltonian S Q_loc hproj layer hcomm).groundSubspace =
      Submodule.span ℂ {Ω})
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : ∀ φ ∈ (localLayeredHamiltonian S Q_loc hproj layer hcomm).groundSubspaceᗮ,
      γ * ‖φ‖ ^ 2 ≤ (localLayeredHamiltonian S Q_loc hproj layer hcomm).energy φ)
    (A : Finset (Fin n)) {b : ℕ}
    (hb_card : (Finset.univ.filter (fun i : Fin m =>
      (S i ∩ A).Nonempty ∧ (S i \ A).Nonempty)).card ≤ b)
    (hb_width : ∀ i : Fin m, min (S i ∩ A).card (S i \ A).card ≤ 1)
    (ℓ : ℕ) :
    IsAGSP
      (reindexOp A (localDLMatrix S Q_loc layer) ^ ℓ)
      (reindexVec (configSplitEquiv A) Ω)
      (q ^ (2 * b * ℓ))
      ((1 / Real.sqrt (γ / (d : ℝ) ^ 2 + 1)) ^ ℓ) := by
  have hbase := detectability_power_is_agsp_of_width S Q_loc hproj layer hcomm hd_pos hd hΩ hgs
    hγ hgap A ℓ
  have hw_le : (∑ i : Fin m, min (S i ∩ A).card (S i \ A).card) ≤ b := by
    let C := Finset.univ.filter (fun i : Fin m => (S i ∩ A).Nonempty ∧ (S i \ A).Nonempty)
    have hsplit : ∑ i : Fin m, min (S i ∩ A).card (S i \ A).card =
        ∑ i ∈ C, min (S i ∩ A).card (S i \ A).card := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin m => (S i ∩ A).Nonempty ∧ (S i \ A).Nonempty)]
      have hzero : ∑ i ∈ Finset.univ.filter
          (fun i : Fin m => ¬ ((S i ∩ A).Nonempty ∧ (S i \ A).Nonempty)),
          min (S i ∩ A).card (S i \ A).card = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
          Finset.not_nonempty_iff_eq_empty] at hi
        rcases hi with h1 | h2
        · rw [h1, Finset.card_empty, Nat.zero_min]
        · rw [h2, Finset.card_empty, Nat.min_zero]
      rw [hzero, add_zero]
    rw [hsplit]
    calc ∑ i ∈ C, min (S i ∩ A).card (S i \ A).card
        ≤ ∑ _i ∈ C, 1 := Finset.sum_le_sum fun i _ => hb_width i
      _ = C.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ b := hb_card
  have hpow_le : q ^ (2 * (∑ i : Fin m, min (S i ∩ A).card (S i \ A).card) * ℓ) ≤
      q ^ (2 * b * ℓ) :=
    Nat.pow_le_pow_right hq (Nat.mul_le_mul_right ℓ (Nat.mul_le_mul_left 2 hw_le))
  exact
    { unit_gs := hbase.unit_gs
      nonneg_delta := hbase.nonneg_delta
      fixed_gs := hbase.fixed_gs
      maps_orth := hbase.maps_orth
      shrinking := hbase.shrinking
      entangling := fun φ r hφ => (hbase.entangling φ r hφ).mono (Nat.mul_le_mul_right r hpow_le) }

end DetectabilityAGSP

end Cslib.Quantum
