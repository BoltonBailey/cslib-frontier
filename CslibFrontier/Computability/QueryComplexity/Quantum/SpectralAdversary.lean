/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.SpectralAdversary.Definitions
public import CslibFrontier.Computability.QueryComplexity.Quantum.SpectralAdversary.ProgressCore
public import CslibFrontier.Computability.QueryComplexity.Quantum.WeightedAdversary
public import CslibFrontier.Computability.QueryComplexity.SpectralSensitivity
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing

/-!
# Spectral and negative-weight quantum adversary bounds

Re-exports `Definitions` and `ProgressCore`, and proves phase-oracle bounds
(`one_sub_mul_generalAdversary_le`, `one_sub_mul_spectralAdversary_le`; [BarnumSaksSzegedy2003];
[HoyerLeeSpalek2007], §1.1), hierarchy bounds (`spectralSensitivity_le_spectralAdversary`,
`WeightScheme.le_spectralAdversary`, [Zhang2005]), and `spectralAdversary_le_div_of_hammingDist_ge`.
-/

public section

namespace Cslib.Quantum

open Finset Function Matrix
open Cslib.ForMathlib (two_mul_mul_le_of_sq_le_mul)
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

section PhaseOracleSpecializations

variable {N : ℕ} {W : Type*} [Fintype W]

/-- **Negative-weight adversary bound for Boolean outputs** ([HoyerLeeSpalek2007], Theorem 2):
for any real matrix `Γ` supported on `{(x, y) | P x ∧ P y ∧ f x ≠ f y}` and any `T`-query
algorithm accepting `x ∈ P` with `f x = true` with probability at least `1 - ε` and accepting
`x ∈ P` with `f x = false` with probability at most `ε ≤ 1/2`,
`(1 - 2√(ε(1-ε))) ‖Γ‖ ≤ 2 T · maxDiffNorm Γ`. -/
theorem one_sub_mul_opNorm_le_general_boolean {P : BitString N → Prop}
    {f : BitString N → Bool} {Γ : Matrix (BitString N) (BitString N) ℝ}
    (hΓ : IsAdversaryMatrix P f Γ)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (Fin N × Bool × W)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (h₁ : ∀ x, P x → f x = true → 1 - ε ≤ measureProb (run U ψ₀ x T) S_acc)
    (h₀ : ∀ x, P x → f x = false → measureProb (run U ψ₀ x T) S_acc ≤ ε) :
    (1 - 2 * √(ε * (1 - ε))) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ 2 * T * maxDiffNorm Γ :=
  one_sub_mul_opNorm_le_general_boolean_value hΓ phaseStep U hψ₀ T S_acc hε0 hε
    (by simpa only [runValue_phaseStep] using h₁) (by simpa only [runValue_phaseStep] using h₀)

/-- **Negative-weight adversary lower bound `ADV±(f)` for Boolean functions**
([HoyerLeeSpalek2007], Theorem 2): `(1 - 2√(ε(1-ε))) ADV±(f) ≤ 2 T`. -/
theorem one_sub_mul_generalAdversary_le_boolean {P : BitString N → Prop}
    {f : BitString N → Bool} (U : ℕ → State N W →ₗᵢ[ℂ] State N W)
    {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (Fin N × Bool × W)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (h₁ : ∀ x, P x → f x = true → 1 - ε ≤ measureProb (run U ψ₀ x T) S_acc)
    (h₀ : ∀ x, P x → f x = false → measureProb (run U ψ₀ x T) S_acc ≤ ε) :
    (1 - 2 * √(ε * (1 - ε))) * generalAdversary P f ≤ 2 * T :=
  one_sub_mul_generalAdversary_le_boolean_value phaseStep U hψ₀ T S_acc hε0 hε
    (by simpa only [runValue_phaseStep] using h₁) (by simpa only [runValue_phaseStep] using h₀)

/-- **Negative-weight adversary bound for arbitrary finite output alphabets**: if a `T`-query
algorithm outputs `f x` with probability at least `1 - ε` (`ε ≤ 1/2`) via pairwise disjoint
outcome regions `S_out a`, then `(1 - 2√(ε(1-ε)) - ε) ‖Γ‖ ≤ 2 T · maxDiffNorm Γ`. -/
theorem one_sub_mul_opNorm_le_general {α : Type*} {P : BitString N → Prop}
    {f : BitString N → α} {Γ : Matrix (BitString N) (BitString N) ℝ}
    (hΓ : IsAdversaryMatrix P f Γ)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_out : α → Finset (Fin N × Bool × W)) (hdisj : Pairwise (Disjoint on S_out))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (herr : ∀ x, P x → 1 - ε ≤ measureProb (run U ψ₀ x T) (S_out (f x))) :
    (1 - 2 * √(ε * (1 - ε)) - ε) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤
      2 * T * maxDiffNorm Γ :=
  one_sub_mul_opNorm_le_general_value (fun x y hxy => ⟨(hΓ x y hxy).1, (hΓ x y hxy).2.1⟩)
    phaseStep U hψ₀ T (fun x => S_out (f x)) (fun x y hxy => hdisj (hΓ x y hxy).2.2) hε0 hε
    (by simpa only [runValue_phaseStep] using herr)

/-- Weakened form matching [HoyerLeeSpalek2007], Theorem 2:
`(1 - 2√(ε(1-ε)) - 2ε) ‖Γ‖ ≤ 2 T · maxDiffNorm Γ`. -/
theorem one_sub_mul_opNorm_le_general_hls {α : Type*} {P : BitString N → Prop}
    {f : BitString N → α} {Γ : Matrix (BitString N) (BitString N) ℝ}
    (hΓ : IsAdversaryMatrix P f Γ)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_out : α → Finset (Fin N × Bool × W)) (hdisj : Pairwise (Disjoint on S_out))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (herr : ∀ x, P x → 1 - ε ≤ measureProb (run U ψ₀ x T) (S_out (f x))) :
    (1 - 2 * √(ε * (1 - ε)) - 2 * ε) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤
      2 * T * maxDiffNorm Γ := by
  have hb := one_sub_mul_opNorm_le_general hΓ U hψ₀ T S_out hdisj hε0 hε herr
  linarith [mul_le_mul_of_nonneg_right hε0 (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ))]

/-- **Negative-weight adversary bound `ADV±(f)` for finite outputs**:
`(1 - 2√(ε(1-ε)) - ε) ADV±(f) ≤ 2 T`. -/
theorem one_sub_mul_generalAdversary_le {α : Type*} {P : BitString N → Prop}
    {f : BitString N → α} (U : ℕ → State N W →ₗᵢ[ℂ] State N W)
    {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_out : α → Finset (Fin N × Bool × W)) (hdisj : Pairwise (Disjoint on S_out))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (herr : ∀ x, P x → 1 - ε ≤ measureProb (run U ψ₀ x T) (S_out (f x))) :
    (1 - 2 * √(ε * (1 - ε)) - ε) * generalAdversary P f ≤ 2 * T :=
  one_sub_mul_generalAdversary_le_value phaseStep U hψ₀ T S_out hdisj hε0 hε
    (by simpa only [runValue_phaseStep] using herr)

/-- Weakened form matching [HoyerLeeSpalek2007], Theorem 2:
`(1 - 2√(ε(1-ε)) - 2ε) ADV±(f) ≤ 2 T`. -/
theorem one_sub_mul_generalAdversary_le_hls {α : Type*} {P : BitString N → Prop}
    {f : BitString N → α} (U : ℕ → State N W →ₗᵢ[ℂ] State N W)
    {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_out : α → Finset (Fin N × Bool × W)) (hdisj : Pairwise (Disjoint on S_out))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (herr : ∀ x, P x → 1 - ε ≤ measureProb (run U ψ₀ x T) (S_out (f x))) :
    (1 - 2 * √(ε * (1 - ε)) - 2 * ε) * generalAdversary P f ≤ 2 * T := by
  have hb := one_sub_mul_generalAdversary_le U hψ₀ T S_out hdisj hε0 hε herr
  linarith [mul_le_mul_of_nonneg_right hε0 (generalAdversary_nonneg P f)]

/-- **Nonnegative spectral adversary matrix bound** ([BarnumSaksSzegedy2003], as reviewed in
[HoyerLeeSpalek2007], Section 1.1, Theorem 1): when `0 ≤ Γ` and `Γ` is supported on
`{(x, y) | P x ∧ P y ∧ f x ≠ f y}`, a final-state overlap bound `δ` yields
`(1 - δ) ‖Γ‖ ≤ 2 T · maxDiffNorm Γ` for any output type `α`. -/
theorem one_sub_mul_opNorm_le_spectral {α : Type*} {P : BitString N → Prop}
    {f : BitString N → α} {Γ : Matrix (BitString N) (BitString N) ℝ}
    (hnonneg : ∀ x y, 0 ≤ Γ x y) (hΓ : IsAdversaryMatrix P f Γ)
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    {δ : ℝ} (hδ : ∀ x y, P x → P y → f x ≠ f y → ‖inner ℂ (run U ψ₀ x T) (run U ψ₀ y T)‖ ≤ δ) :
    (1 - δ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ 2 * T * maxDiffNorm Γ :=
  one_sub_mul_opNorm_le_spectral_value hnonneg phaseStep U hψ₀ T fun x y hxy =>
    let ⟨hx, hy, hf⟩ := hΓ x y hxy
    by simpa only [runValue_phaseStep] using hδ x y hx hy hf

/-- **Nonnegative spectral adversary lower bound `ADV(f)`** ([BarnumSaksSzegedy2003],
Section 1.1 of [HoyerLeeSpalek2007]):
`(1 - δ) ADV(f) ≤ 2 T` from any final-state overlap bound `δ`. -/
theorem one_sub_mul_spectralAdversary_le_of_inner {α : Type*} {P : BitString N → Prop}
    {f : BitString N → α} (U : ℕ → State N W →ₗᵢ[ℂ] State N W)
    {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ) {δ : ℝ}
    (hδ : ∀ x y, P x → P y → f x ≠ f y → ‖inner ℂ (run U ψ₀ x T) (run U ψ₀ y T)‖ ≤ δ) :
    (1 - δ) * spectralAdversary P f ≤ 2 * T :=
  (spectralAdversary_eq_rel P f).symm ▸
    one_sub_mul_spectralAdversaryRel_le_of_inner_value phaseStep U hψ₀ T
      fun x y hx hy _ hrel => by
        simpa only [runValue_phaseStep] using hδ x y hx hy fun hf => hrel (f x) ⟨rfl, hf.symm⟩

/-- **Nonnegative spectral adversary lower bound `ADV(f)`** for finite-output algorithms with
error probability at most `ε ≤ 1/2`: `(1 - 2√(ε(1-ε))) ADV(f) ≤ 2 T`. -/
theorem one_sub_mul_spectralAdversary_le {α : Type*} {P : BitString N → Prop}
    {f : BitString N → α} (U : ℕ → State N W →ₗᵢ[ℂ] State N W)
    {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_out : α → Finset (Fin N × Bool × W)) (hdisj : Pairwise (Disjoint on S_out))
    {ε : ℝ} (hε : 2 * ε ≤ 1)
    (herr : ∀ x, P x → 1 - ε ≤ measureProb (run U ψ₀ x T) (S_out (f x))) :
    (1 - 2 * √(ε * (1 - ε))) * spectralAdversary P f ≤ 2 * T :=
  one_sub_mul_spectralAdversary_le_value phaseStep U hψ₀ T S_out hdisj hε
    (by simpa only [runValue_phaseStep] using herr)

end PhaseOracleSpecializations

section HierarchyAndBarriers

/-- **Spectral sensitivity is at most the nonnegative spectral adversary**
([AaronsonBenDavidKothariRaoTal2021], via the sensitivity-graph adjacency matrix):
`λ(f) ≤ ADV(f)`. -/
theorem spectralSensitivity_le_spectralAdversary {N : ℕ} (f : BooleanFunction N) :
    BitString.spectralSensitivity f ≤ spectralAdversary (fun _ => True) f := by
  let Γ := (BitString.sensitivityGraph f).adjMatrix ℝ
  have hsym : Γ.IsSymm := SimpleGraph.isSymm_adjMatrix _
  have hnonneg : ∀ x y, 0 ≤ Γ x y := fun x y => by
    simp only [Γ, SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have hΓ : IsAdversaryMatrix (fun _ => True) f Γ := fun x y hne => by
    obtain ⟨_, hi, rfl⟩ := BitString.sensitivityGraph_adj.1 (by simpa [Γ] using hne)
    exact ⟨trivial, trivial, hi.symm⟩
  have hmax : maxDiffNorm Γ ≤ 1 := (maxDiffNorm_le_iff zero_le_one).2 fun i => by
    have hrow (x : BitString N) : ∑ y, |(Γ.hadamard (diffMatrix i)) x y| ≤ 1 := by
      rw [Finset.sum_eq_single (Function.update x i (!x i))]
      · simp only [Matrix.hadamard_apply, Γ, SimpleGraph.adjMatrix_apply, diffMatrix_apply]
        split_ifs <;> norm_num
      · intro y _ hyne
        by_cases hadj : (BitString.sensitivityGraph f).Adj x y
        · obtain ⟨j, _, rfl⟩ := BitString.sensitivityGraph_adj.1 hadj
          simp [Function.update_of_ne (Ne.symm fun h : j = i => hyne (h ▸ rfl))]
        · simp [Γ, hadj]
      · exact fun hmem => absurd (mem_univ _) hmem
    refine (Matrix.opNorm_toEuclideanCLM_le_sqrt _ zero_le_one zero_le_one hrow fun y => ?_).trans
      (by norm_num)
    exact (sum_congr rfl fun x _ => by
      rw [Matrix.hadamard_apply, Matrix.hadamard_apply, ← Matrix.transpose_apply Γ x y, hsym.eq,
        ← Matrix.transpose_apply (diffMatrix i) x y, diffMatrix_transpose]).trans_le (hrow y)
  have hspec_le : BitString.spectralSensitivity f ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ :=
    BitString.spectralSensitivity_le_of_forall_sum_le (norm_nonneg _) fun u w _ _ hu1 hw1 => by
      rw [← BitString.inner_toEuclideanCLM_adjMatrix_sensitivityGraph]
      exact (le_abs_self _).trans <| Matrix.abs_inner_toEuclideanCLM_le_opNorm Γ
        ((EuclideanSpace.norm_le_one_iff_sum_sq_le_one _).2 hu1.le)
        ((EuclideanSpace.norm_le_one_iff_sum_sq_le_one _).2 hw1.le)
  rcases (maxDiffNorm_nonneg Γ).eq_or_lt with h0 | hm
  · exact (by simpa [eq_zero_of_maxDiffNorm_eq_zero hΓ h0.symm] using hspec_le :
      BitString.spectralSensitivity f ≤ 0).trans (spectralAdversary_nonneg _ _)
  · exact (hspec_le.trans_eq (div_one _).symm).trans <|
      (div_le_div_of_nonneg_left (norm_nonneg _) hm hmax).trans
        (le_spectralAdversary hsym hnonneg hΓ)

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- Weight matrix `A[x, y] = ∑_{p ∈ S.R, p = (x, y)} S.w p` associated with a weight scheme. -/
private noncomputable def wsRaw (S : WeightScheme ι α) : Matrix (ι → α) (ι → α) ℝ :=
  Matrix.of fun x y => ∑ p ∈ S.R with p = (x, y), S.w p

/-- Normalized nonnegative symmetric matrix associated with a weight scheme `S`:
`Γ[x, y] = (A[x, y] + A[y, x]) / (z(x) z(y))` with `z(x) = √(wtFst x + wtSnd x)`. -/
private noncomputable def wsMatrix (S : WeightScheme ι α) : Matrix (ι → α) (ι → α) ℝ :=
  Matrix.of fun x y =>
    (wsRaw S x y + wsRaw S y x) / (√(S.wtFst x + S.wtSnd x) * √(S.wtFst y + S.wtSnd y))

omit [DecidableEq ι] [Fintype α] in
private theorem wsMatrix_isSymm (S : WeightScheme ι α) : (wsMatrix S).IsSymm :=
  Matrix.ext fun _ _ => by simp only [Matrix.transpose_apply, wsMatrix, Matrix.of_apply, add_comm,
    mul_comm]

omit [DecidableEq ι] [Fintype α] in
private theorem wsMatrix_nonneg (S : WeightScheme ι α) (x y : ι → α) : 0 ≤ wsMatrix S x y := by
  refine div_nonneg (add_nonneg ?_ ?_) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) <;>
    exact sum_nonneg fun p hp => S.w_nonneg p (mem_filter.1 hp).1

private theorem sum_wsRaw_mul (S : WeightScheme ι α) (g : (ι → α) → (ι → α) → ℝ) :
    ∑ x, ∑ y, wsRaw S x y * g x y = ∑ p ∈ S.R, S.w p * g p.1 p.2 := by
  calc ∑ x, ∑ y, wsRaw S x y * g x y
      = ∑ p ∈ S.R, ∑ x, ∑ y, if p = (x, y) then S.w p * g x y else 0 := by
          sum_ring [wsRaw, Matrix.of_apply, sum_filter, ite_mul, zero_mul]
    _ = ∑ p ∈ S.R, S.w p * g p.1 p.2 :=
          sum_congr rfl fun p _ => by
            rw [← Fintype.sum_prod_type (f := fun xy : (ι → α) × (ι → α) =>
              if p = xy then S.w p * g xy.1 xy.2 else 0), Fintype.sum_ite_eq]

omit [DecidableEq ι] [Fintype α] in
private theorem wsMatrix_isRelAdversary {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    (S : WeightScheme ι α)
    (hS : ∀ p ∈ S.R, P p.1 ∧ P p.2 ∧ p.1 ≠ p.2 ∧ ∀ b, ¬(R p.1 b ∧ R p.2 b)) :
    IsRelAdversaryMatrix P R (wsMatrix S) := by
  intro x y hne
  by_contra hbad
  refine hne ?_
  have hw0 {a b : ι → α} (hab : ¬(P a ∧ P b ∧ a ≠ b ∧ ∀ c, ¬(R a c ∧ R b c))) :
      wsRaw S a b = 0 :=
    sum_eq_zero fun p hp => by
      obtain ⟨hpR, rfl⟩ := mem_filter.1 hp
      exact absurd (hS _ hpR) hab
  simp only [wsMatrix, Matrix.of_apply, hw0 hbad,
    hw0 fun ⟨h1, h2, h3, h4⟩ => hbad ⟨h2, h1, h3.symm, fun c ⟨hc1, hc2⟩ => h4 c ⟨hc2, hc1⟩⟩,
    add_zero, zero_div]

omit [DecidableEq ι] [Fintype α] in
private theorem wsMatrix_mul_sqrt (S : WeightScheme ι α) (x y : ι → α) :
    wsMatrix S x y * (√(S.wtFst x + S.wtSnd x) * √(S.wtFst y + S.wtSnd y)) =
      wsRaw S x y + wsRaw S y x := by
  by_cases hz : √(S.wtFst x + S.wtSnd x) * √(S.wtFst y + S.wtSnd y) = 0
  · have hzero (u v : ι → α) (hzu : √(S.wtFst u + S.wtSnd u) = 0) :
        wsRaw S u v = 0 ∧ wsRaw S v u = 0 := by
      have hsum0 := Real.sqrt_eq_zero'.1 hzu
      have hf0 := (sum_eq_zero_iff_of_nonneg fun q hq => S.w_nonneg q (mem_filter.1 hq).1).1
        (by linarith [S.wtFst_nonneg u, S.wtSnd_nonneg u] : S.wtFst u = 0)
      have hs0 := (sum_eq_zero_iff_of_nonneg fun q hq => S.w_nonneg q (mem_filter.1 hq).1).1
        (by linarith [S.wtFst_nonneg u, S.wtSnd_nonneg u] : S.wtSnd u = 0)
      exact ⟨sum_eq_zero fun p hp => hf0 p
          (mem_filter.2 ⟨(mem_filter.1 hp).1, congrArg Prod.fst (mem_filter.1 hp).2⟩),
        sum_eq_zero fun p hp => hs0 p
          (mem_filter.2 ⟨(mem_filter.1 hp).1, congrArg Prod.snd (mem_filter.1 hp).2⟩)⟩
    obtain ⟨h1, h2⟩ := (mul_eq_zero.1 hz).elim (hzero x y) fun h => (hzero y x h).symm
    simp only [wsMatrix, Matrix.of_apply, h1, h2, add_zero, zero_div, zero_mul]
  · exact div_mul_cancel₀ _ hz

private theorem wsMatrix_opNorm_ge_one (S : WeightScheme ι α) (hW : 0 < S.weightSum) :
    1 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (wsMatrix S)‖ := by
  let z : (ι → α) → ℝ := fun x => √(S.wtFst x + S.wtSnd x)
  let w₀ : EuclideanSpace ℝ (ι → α) := WithLp.toLp 2 fun x => z x / √(2 * S.weightSum)
  have hfst : ∑ x, S.wtFst x = S.weightSum :=
    sum_fiberwise_of_maps_to (s := S.R) (g := Prod.fst) (t := univ) (f := S.w) fun _ _ => mem_univ _
  have hsnd : ∑ y, S.wtSnd y = S.weightSum :=
    sum_fiberwise_of_maps_to (s := S.R) (g := Prod.snd) (t := univ) (f := S.w) fun _ _ => mem_univ _
  have hW2 : 0 ≤ 2 * S.weightSum := by positivity
  have hw₀ : ‖w₀‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg w₀) two_ne_zero).1 <| by
    simp only [EuclideanSpace.real_norm_sq_eq, w₀, z, div_pow,
      Real.sq_sqrt (add_nonneg (S.wtFst_nonneg _) (S.wtSnd_nonneg _)), Real.sq_sqrt hW2,
      ← sum_div, sum_add_distrib, hfst, hsnd, ← two_mul]
    exact div_self (by positivity)
  have hA_sum : ∑ x, ∑ y, wsRaw S x y = S.weightSum := by
    simpa only [mul_one, WeightScheme.weightSum] using sum_wsRaw_mul S fun _ _ => 1
  have hray : inner ℝ w₀ (Matrix.toEuclideanCLM (𝕜 := ℝ) (wsMatrix S) w₀) = 1 := by
    rw [Matrix.inner_toEuclideanCLM]
    simp only [dotProduct, Matrix.mulVec, w₀, mul_sum]
    calc ∑ x, ∑ y, (z x / √(2 * S.weightSum)) * (wsMatrix S x y * (z y / √(2 * S.weightSum)))
        = (∑ x, ∑ y, (wsRaw S x y + wsRaw S y x)) / (2 * S.weightSum) := by
            simp_rw [sum_div]
            refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
            rw [← mul_div_assoc, div_mul_div_comm, mul_left_comm (z x), wsMatrix_mul_sqrt,
              Real.mul_self_sqrt hW2]
      _ = 1 := by
            simp_rw [Finset.sum_add_distrib]
            rw [hA_sum, sum_comm (f := fun x y => wsRaw S y x), hA_sum, ← two_mul]
            exact div_self (by positivity)
  exact hray.symm.trans_le
    ((le_abs_self _).trans (Matrix.abs_inner_toEuclideanCLM_le_opNorm (wsMatrix S) hw₀.le hw₀.le))

private theorem wsMatrix_hadamard_bilin_eq (S : WeightScheme ι α) (i : ι)
    (a b : EuclideanSpace ℝ (ι → α)) :
    ∑ x, ∑ y, wsMatrix S x y * diffMatrix i x y * (|a.ofLp x| * |b.ofLp y|) =
      ∑ p ∈ S.R with p.1 i ≠ p.2 i,
        (S.w p / (√(S.wtFst p.1 + S.wtSnd p.1) * √(S.wtFst p.2 + S.wtSnd p.2))) *
          (|a.ofLp p.1| * |b.ofLp p.2| + |a.ofLp p.2| * |b.ofLp p.1|) := by
  let z : (ι → α) → ℝ := fun x => √(S.wtFst x + S.wtSnd x)
  let g (x y : ι → α) : ℝ := diffMatrix i x y * (|a.ofLp x| * |b.ofLp y|) / (z x * z y)
  calc ∑ x, ∑ y, wsMatrix S x y * diffMatrix i x y * (|a.ofLp x| * |b.ofLp y|)
      = (∑ x, ∑ y, wsRaw S x y * g x y) + (∑ x, ∑ y, wsRaw S y x * g x y) := by
          sum_ring [wsMatrix, Matrix.of_apply, z, g]
    _ = (∑ x, ∑ y, wsRaw S x y * g x y) + (∑ y, ∑ x, wsRaw S y x * g x y) := by
          rw [sum_comm (f := fun x y => wsRaw S y x * g x y)]
    _ = ∑ p ∈ S.R, S.w p * (g p.1 p.2 + g p.2 p.1) := by
          rw [sum_wsRaw_mul, sum_wsRaw_mul]
          sum_ring
    _ = ∑ p ∈ S.R with p.1 i ≠ p.2 i,
          (S.w p / (z p.1 * z p.2)) *
            (|a.ofLp p.1| * |b.ofLp p.2| + |a.ofLp p.2| * |b.ofLp p.1|) := by
          rw [sum_filter]
          refine sum_congr rfl fun p _ => ?_
          simp only [g, diffMatrix_apply, ne_comm]
          split_ifs with hpi
          · ring
          · simp only [zero_mul, zero_div, add_zero, mul_zero]

private theorem sum_fiber_endpoint_le (S : WeightScheme ι α) (i : ι)
    (k : (ι → α) × (ι → α) → (ι → α)) (wt : (ι → α) → ℝ) (hwt : ∀ x, 0 ≤ wt x)
    (g : (ι → α) × (ι → α) → ℝ) (φ : (ι → α) → ℝ) (hφ : ∀ x, 0 ≤ φ x) {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ x ∈ S.R.image k, (∑ p ∈ S.R with p.1 i ≠ p.2 i ∧ k p = x, g p) ≤ K * wt x) :
    ∑ p ∈ S.R with p.1 i ≠ p.2 i, φ (k p) * g p / (S.wtFst (k p) + S.wtSnd (k p)) ≤
      K * ∑ x, φ x * (wt x / (S.wtFst x + S.wtSnd x)) := by
  rw [← sum_fiberwise_of_maps_to (s := S.R.filter fun p => p.1 i ≠ p.2 i)
    (g := k) (t := univ) (fun _ _ => mem_univ _), mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hfiber : ∑ p ∈ (S.R.filter fun p => p.1 i ≠ p.2 i) with k p = x,
      φ (k p) * g p / (S.wtFst (k p) + S.wtSnd (k p)) =
      φ x * (∑ p ∈ S.R with p.1 i ≠ p.2 i ∧ k p = x, g p) / (S.wtFst x + S.wtSnd x) := by
    rw [mul_sum, sum_div]
    refine sum_congr (ext fun p => by simp only [mem_filter, and_assoc]) fun p hp => ?_
    rw [(mem_filter.1 hp).2.2]
  rw [hfiber]
  have hle : ∑ p ∈ S.R with p.1 i ≠ p.2 i ∧ k p = x, g p ≤ K * wt x := by
    by_cases hxk : x ∈ S.R.image k
    · exact hbd x hxk
    · rw [sum_eq_zero fun p hp =>
        absurd (mem_image.2 ⟨p, (mem_filter.1 hp).1, (mem_filter.1 hp).2.2⟩) hxk]
      exact mul_nonneg hK (hwt x)
  calc φ x * (∑ p ∈ S.R with p.1 i ≠ p.2 i ∧ k p = x, g p) / (S.wtFst x + S.wtSnd x)
      ≤ φ x * (K * wt x) / (S.wtFst x + S.wtSnd x) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (hφ x))
            (add_nonneg (S.wtFst_nonneg x) (S.wtSnd_nonneg x))
    _ = K * (φ x * (wt x / (S.wtFst x + S.wtSnd x))) := by ring

omit [DecidableEq ι] [Fintype α] in
private theorem wsMatrix_pair_bound (S : WeightScheme ι α) (i : ι)
    (a b : EuclideanSpace ℝ (ι → α)) {c : ℝ} (hc : 0 < c)
    (p : (ι → α) × (ι → α)) (hp : p ∈ S.R.filter fun p => p.1 i ≠ p.2 i) :
    (S.w p / (√(S.wtFst p.1 + S.wtSnd p.1) * √(S.wtFst p.2 + S.wtSnd p.2))) *
        (|a.ofLp p.1| * |b.ofLp p.2| + |a.ofLp p.2| * |b.ofLp p.1|) ≤
      ((a.ofLp p.1 ^ 2 + b.ofLp p.1 ^ 2) * (c * S.u p i) / (S.wtFst p.1 + S.wtSnd p.1) +
        (a.ofLp p.2 ^ 2 + b.ofLp p.2 ^ 2) * (S.v p i / c) / (S.wtFst p.2 + S.wtSnd p.2)) / 2 := by
  obtain ⟨hpR, hpi⟩ := mem_filter.1 hp
  have hu0 := S.u_nonneg p hpR i hpi
  have hv0 := S.v_nonneg p hpR i hpi
  have hwt1 := add_nonneg (S.wtFst_nonneg p.1) (S.wtSnd_nonneg p.1)
  have hwt2 := add_nonneg (S.wtFst_nonneg p.2) (S.wtSnd_nonneg p.2)
  set u' := (c * S.u p i) / (S.wtFst p.1 + S.wtSnd p.1)
  set v' := (S.v p i / c) / (S.wtFst p.2 + S.wtSnd p.2)
  have hsq : (S.w p / (√(S.wtFst p.1 + S.wtSnd p.1) * √(S.wtFst p.2 + S.wtSnd p.2))) ^ 2 ≤
      u' * v' := by
    rcases (S.w_nonneg p hpR).eq_or_lt with hw0 | _
    · rw [← hw0, zero_div, zero_pow two_ne_zero]
      positivity
    · rw [div_pow, mul_pow, Real.sq_sqrt hwt1, Real.sq_sqrt hwt2]
      refine (div_le_div_of_nonneg_right (S.sq_le p hpR i hpi)
        (mul_nonneg hwt1 hwt2)).trans_eq ?_
      dsimp only [u', v']
      rw [div_mul_div_comm, mul_comm c (S.u p i), mul_assoc (S.u p i), mul_comm c,
        div_mul_cancel₀ _ hc.ne']
  have h1 := two_mul_mul_le_of_sq_le_mul (abs_nonneg (a.ofLp p.1)) (abs_nonneg (b.ofLp p.2))
    (by positivity) (by positivity) hsq
  have h2 := two_mul_mul_le_of_sq_le_mul (abs_nonneg (b.ofLp p.1)) (abs_nonneg (a.ofLp p.2))
    (by positivity) (by positivity) hsq
  simp only [sq_abs, u', v'] at h1 h2
  rw [mul_div_assoc (_ + _), mul_div_assoc (_ + _), add_mul, add_mul, mul_comm (a.ofLp p.1 ^ 2),
    mul_comm (b.ofLp p.1 ^ 2), mul_comm (a.ofLp p.2 ^ 2), mul_comm (b.ofLp p.2 ^ 2)]
  linarith

private theorem wsMatrix_maxDiffNorm_le (S : WeightScheme ι α) {vA vB : ℝ}
    (hvA : 0 < vA) (hvB : 0 < vB)
    (hA : ∀ x ∈ S.R.image Prod.fst, ∀ i, S.loadFst x i ≤ vA * S.wtFst x)
    (hB : ∀ y ∈ S.R.image Prod.snd, ∀ i, S.loadSnd y i ≤ vB * S.wtSnd y) :
    maxDiffNorm (wsMatrix S) ≤ √(vA * vB) := by
  set c := √vB / √vA
  have hc : 0 < c := div_pos (Real.sqrt_pos.2 hvB) (Real.sqrt_pos.2 hvA)
  have hc_eq : c * vA = √(vA * vB) := by real_log [c]
  have hc_eq' : vB / c = √(vA * vB) := by real_log [c]
  refine (maxDiffNorm_le_iff (Real.sqrt_nonneg _)).2 fun i =>
    Matrix.opNorm_toEuclideanCLM_le_of_inner _ (Real.sqrt_nonneg _) fun a b ha hb => ?_
  rw [Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, mul_sum, Matrix.hadamard_apply]
  let φ : (ι → α) → ℝ := fun x => a.ofLp x ^ 2 + b.ofLp x ^ 2
  have hφ : ∀ x, 0 ≤ φ x := fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)
  calc ∑ x, ∑ y, a.ofLp x * (wsMatrix S x y * diffMatrix i x y * b.ofLp y)
      ≤ ∑ p ∈ S.R with p.1 i ≠ p.2 i,
          (S.w p / (√(S.wtFst p.1 + S.wtSnd p.1) * √(S.wtFst p.2 + S.wtSnd p.2))) *
            (|a.ofLp p.1| * |b.ofLp p.2| + |a.ofLp p.2| * |b.ofLp p.1|) := by
        rw [← wsMatrix_hadamard_bilin_eq]
        exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (abs_mul _ _))
            (mul_nonneg (wsMatrix_nonneg S x y)
              (by rw [diffMatrix_apply]; split_ifs <;> norm_num))).trans_eq' (by ring)
    _ ≤ (√(vA * vB) * (∑ x, φ x * (S.wtFst x / (S.wtFst x + S.wtSnd x)) +
          ∑ y, φ y * (S.wtSnd y / (S.wtFst y + S.wtSnd y)))) / 2 := by
        refine (sum_le_sum fun p hp => wsMatrix_pair_bound S i a b hc p hp).trans ?_
        rw [← sum_div, sum_add_distrib, mul_add]
        refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) zero_le_two
        · exact sum_fiber_endpoint_le S i Prod.fst S.wtFst S.wtFst_nonneg (fun p => c * S.u p i)
            φ hφ (Real.sqrt_nonneg _) fun x hx =>
              ((mul_le_mul_of_nonneg_left (hA x hx i) hc.le).trans_eq
                (by rw [← mul_assoc, hc_eq])).trans_eq' (mul_sum _ _ _)
        · exact sum_fiber_endpoint_le S i Prod.snd S.wtSnd S.wtSnd_nonneg (fun p => S.v p i / c)
            φ hφ (Real.sqrt_nonneg _) fun y hy =>
              ((div_le_div_of_nonneg_right (hB y hy i) hc.le).trans_eq
                (by rw [mul_div_right_comm, hc_eq'])).trans_eq' (sum_div _ _ _)
    _ ≤ √(vA * vB) * 2 / 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by
        rw [← sum_add_distrib]
        calc ∑ x, (φ x * (S.wtFst x / (S.wtFst x + S.wtSnd x)) +
              φ x * (S.wtSnd x / (S.wtFst x + S.wtSnd x)))
            ≤ ∑ x, φ x := sum_le_sum fun x _ => by
                by_cases hs : S.wtFst x + S.wtSnd x = 0
                · simp only [hs, div_zero, mul_zero, add_zero]
                  positivity
                · rw [← mul_add, ← add_div, div_self hs, mul_one]
          _ ≤ 2 := by
                simp only [φ, sum_add_distrib]
                linarith [(EuclideanSpace.norm_le_one_iff_sum_sq_le_one a).1 ha,
                  (EuclideanSpace.norm_le_one_iff_sum_sq_le_one b).1 hb])
        (Real.sqrt_nonneg _)) zero_le_two
    _ = √(vA * vB) := by ring

/-- **Weighted bounds are at most the relational spectral adversary** ([HoyerLeeSpalek2007]):
any `WeightScheme ι α` supported on distinguishing pairs of `(P, R)` with `0 < S.weightSum` and
`mA · loadFst x i ≤ wtFst x`, `mB · loadSnd y i ≤ wtSnd y` satisfies `√(mA · mB) ≤ ADV(P, R)`. -/
theorem WeightScheme.le_spectralAdversaryRel {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    (S : WeightScheme ι α) (hW : 0 < S.weightSum)
    (hS : ∀ p ∈ S.R, P p.1 ∧ P p.2 ∧ p.1 ≠ p.2 ∧ ∀ b, ¬(R p.1 b ∧ R p.2 b))
    {mA mB : ℝ} (hmA : 0 ≤ mA) (hmB : 0 ≤ mB)
    (hA : ∀ x ∈ S.R.image Prod.fst, ∀ i, mA * S.loadFst x i ≤ S.wtFst x)
    (hB : ∀ y ∈ S.R.image Prod.snd, ∀ i, mB * S.loadSnd y i ≤ S.wtSnd y) :
    √(mA * mB) ≤ spectralAdversaryRel P R := by
  rcases hmA.eq_or_lt with rfl | hmA_pos
  · simp only [zero_mul, Real.sqrt_zero, spectralAdversaryRel_nonneg]
  rcases hmB.eq_or_lt with rfl | hmB_pos
  · simp only [mul_zero, Real.sqrt_zero, spectralAdversaryRel_nonneg]
  let Γ := wsMatrix S
  have hΓ : IsRelAdversaryMatrix P R Γ := wsMatrix_isRelAdversary S hS
  have hnorm1 : 1 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ := wsMatrix_opNorm_ge_one S hW
  have hmax : maxDiffNorm Γ ≤ (√(mA * mB))⁻¹ := by
    rw [← Real.sqrt_inv, mul_inv]
    exact wsMatrix_maxDiffNorm_le S (inv_pos.2 hmA_pos) (inv_pos.2 hmB_pos)
      (fun x hx i => ((le_div_iff₀' hmA_pos).2 (hA x hx i)).trans_eq (inv_mul_eq_div _ _).symm)
      (fun y hy i => ((le_div_iff₀' hmB_pos).2 (hB y hy i)).trans_eq (inv_mul_eq_div _ _).symm)
  have hm_pos : 0 < maxDiffNorm Γ := (maxDiffNorm_nonneg Γ).lt_of_ne fun h0 => by
    simp only [eq_zero_of_maxDiffNorm_eq_zero_rel hΓ h0.symm, map_zero, norm_zero] at hnorm1
    linarith
  calc √(mA * mB) ≤ 1 / maxDiffNorm Γ :=
        (one_div (maxDiffNorm Γ)).symm ▸
          (le_inv_comm₀ hm_pos (Real.sqrt_pos.2 (mul_pos hmA_pos hmB_pos))).1 hmax
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ := by gcongr
    _ ≤ spectralAdversaryRel P R :=
        _root_.Cslib.Quantum.le_spectralAdversaryRel (wsMatrix_isSymm S) (wsMatrix_nonneg S) hΓ

/-- **Weighted bounds are at most the spectral adversary** ([HoyerLeeSpalek2007]): any
`WeightScheme ι α` supported on `{(x, y) | P x ∧ P y ∧ f x ≠ f y}` with `0 < S.weightSum` and
`mA · loadFst x i ≤ wtFst x`, `mB · loadSnd y i ≤ wtSnd y` satisfies `√(mA · mB) ≤ ADV(f)`. -/
theorem WeightScheme.le_spectralAdversary {P : (ι → α) → Prop} {f : (ι → α) → β}
    (S : WeightScheme ι α) (hW : 0 < S.weightSum)
    (hS : ∀ p ∈ S.R, P p.1 ∧ P p.2 ∧ f p.1 ≠ f p.2) {mA mB : ℝ} (hmA : 0 ≤ mA) (hmB : 0 ≤ mB)
    (hA : ∀ x ∈ S.R.image Prod.fst, ∀ i, mA * S.loadFst x i ≤ S.wtFst x)
    (hB : ∀ y ∈ S.R.image Prod.snd, ∀ i, mB * S.loadSnd y i ≤ S.wtSnd y) :
    √(mA * mB) ≤ spectralAdversary P f :=
  (spectralAdversary_eq_rel P f).symm ▸ S.le_spectralAdversaryRel hW (fun p hp =>
      let ⟨h1, h2, hf⟩ := hS p hp
      ⟨h1, h2, fun h => hf (congrArg f h), fun _ ⟨hb1, hb2⟩ => hf (hb1.trans hb2.symm)⟩)
      hmA hmB hA hB

/-- **Hamming-distance barrier for nonnegative adversary matrices** (property-testing / distance
barrier noted in [HoyerLeeSpalek2007], Section 7.2): if `0 ≤ Γ` and every nonzero entry
`(x, y)` has Hamming distance at least `k`, then `k · ‖Γ‖ ≤ |ι| · maxDiffNorm Γ`. -/
theorem mul_opNorm_le_mul_maxDiffNorm_of_hammingDist_ge
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hnonneg : ∀ x y, 0 ≤ Γ x y) {k : ℕ}
    (hk : ∀ x y, Γ x y ≠ 0 → k ≤ #{i : ι | x i ≠ y i}) :
    (k : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ (Fintype.card ι : ℝ) * maxDiffNorm Γ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa only [Nat.cast_zero, zero_mul] using
      mul_nonneg (Nat.cast_nonneg _) (maxDiffNorm_nonneg Γ)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk_pos
  have hnorm_le := Matrix.opNorm_toEuclideanCLM_le_of_inner Γ
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (maxDiffNorm_nonneg _)) hk0.le)
    fun u v hu hv => (le_div_iff₀' hk0).2 <| by
      have huPos := Matrix.norm_absVec_le hu
      have hvPos := Matrix.norm_absVec_le hv
      calc (k : ℝ) * inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ v)
          ≤ (k : ℝ) * inner ℝ (Matrix.absVec u)
              (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ (Matrix.absVec v)) :=
            mul_le_mul_of_nonneg_left (Matrix.inner_toEuclideanCLM_le_absVec hnonneg u v) hk0.le
        _ ≤ ∑ i : ι, inner ℝ (Matrix.absVec u) (Matrix.toEuclideanCLM (𝕜 := ℝ)
              (Γ.hadamard (diffMatrix i)) (Matrix.absVec v)) := by
            simp only [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec, mul_sum,
              Matrix.absVec_apply, Matrix.hadamard_apply]
            conv_rhs => rw [sum_comm]
            conv_rhs => enter [2, x]; rw [sum_comm]
            refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
            simp only [← sum_mul, ← mul_sum]
            by_cases hxy0 : Γ x y = 0
            · simp only [hxy0, mul_zero, zero_mul, le_refl]
            · have hdiff : (k : ℝ) ≤ ∑ i : ι, diffMatrix i x y := by
                simpa only [← Finset.sum_boole, diffMatrix_apply] using
                  (Nat.cast_le (α := ℝ)).2 (hk x y hxy0)
              convert mul_le_mul_of_nonneg_right hdiff
                (mul_nonneg (mul_nonneg (hnonneg x y) (abs_nonneg (u.ofLp x)))
                  (abs_nonneg (v.ofLp y))) using 1 <;> ring
        _ ≤ (Fintype.card ι : ℝ) * maxDiffNorm Γ := (sum_le_sum fun i _ => ((le_abs_self _).trans
              (Matrix.abs_inner_toEuclideanCLM_le_opNorm _ huPos hvPos)).trans
              (norm_toEuclideanCLM_hadamard_le_maxDiffNorm Γ i)).trans_eq
              (by simp only [sum_const, card_univ, nsmul_eq_mul])
  exact (le_div_iff₀' hk0).1 hnorm_le

/-- **Hamming-distance barrier on `ADV(P, R)`**: if every distinguishing pair `(x, y)` of valid
inputs has Hamming distance at least `k > 0`, then `ADV(P, R) ≤ |ι| / k`. -/
theorem spectralAdversaryRel_le_div_of_hammingDist_ge {P : (ι → α) → Prop}
    {R : (ι → α) → β → Prop} {k : ℕ} (hk0 : 0 < k)
    (hk : ∀ x y, P x → P y → x ≠ y → (∀ b, ¬(R x b ∧ R y b)) → k ≤ #{i : ι | x i ≠ y i}) :
    spectralAdversaryRel P R ≤ (Fintype.card ι : ℝ) / k := by
  refine (spectralAdversaryRel_le_iff (by positivity)).2 fun Γ _ hnonneg hΓ => ?_
  simpa only [div_mul_eq_mul_div, le_div_iff₀' (Nat.cast_pos (α := ℝ).2 hk0)] using
    mul_opNorm_le_mul_maxDiffNorm_of_hammingDist_ge hnonneg fun x y hxy =>
      let ⟨hx, hy, hne, hrel⟩ := hΓ x y hxy
      hk x y hx hy hne hrel

/-- **Hamming-distance barrier on `ADV(f)`**: if every distinguishing pair `(x, y)` of valid
inputs has Hamming distance at least `k > 0`, then `ADV(f) ≤ |ι| / k`. -/
theorem spectralAdversary_le_div_of_hammingDist_ge {P : (ι → α) → Prop}
    {f : (ι → α) → β} {k : ℕ} (hk0 : 0 < k)
    (hk : ∀ x y, P x → P y → f x ≠ f y → k ≤ #{i : ι | x i ≠ y i}) :
    spectralAdversary P f ≤ (Fintype.card ι : ℝ) / k :=
  (spectralAdversary_eq_rel P f).symm ▸
    spectralAdversaryRel_le_div_of_hammingDist_ge hk0 fun x y hx hy _ hrel =>
      hk x y hx hy fun hf => hrel (f x) ⟨rfl, hf.symm⟩

end HierarchyAndBarriers

end Cslib.Quantum
