/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.LogConcavity
public import CslibFrontier.Init
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivalence of Lorentzian and Strongly Log-Concave Polynomials

Establishes the reverse implication from Gurvits strong log-concavity to the Lorentzian
conditions (Brändén–Huh 2020, Theorem 2.30) and deduces coefficientwise limit closure of
`IsLorentzian`.

## Main results

* `Cslib.Lorentzian.isLorentzian_iff_isStronglyLogConcave`: Brändén–Huh Theorem 2.30, showing
  `IsLorentzian d P ↔ IsStronglyLogConcave d P`.
* `Cslib.Lorentzian.isLorentzian_of_tendsto`: coefficientwise limit closure of `IsLorentzian d`.

## Implementation notes

In the reverse direction (`IsStronglyLogConcave → IsLorentzian`), quadratic log-concavity yields
`HasAtMostOnePosEig` of degree-`2` Hessians and M-convexity for degree `2`. For degrees `≥ 3`,
when two support monomials `α, β` have disjoint coordinate supports, log-concavity along a scaled
midpoint (`exists_mixed_of_concaveOn_log`) forces a mixed monomial `γ` whose `β`-weight and
`α`-excess are minimized via induction on `pderiv`. Coefficientwise limit closure transfers
log-concavity along `IsStronglyLogConcave` over the finite box `degFinset σ d`.
-/

public section

namespace Cslib.Lorentzian

open Finset Matrix MvPolynomial
open scoped BigOperators

section Equivalence

variable {σ : Type*}

private lemma finset_sum_dec_at {s : Finset σ} {f g : σ → ℕ} {a : σ}
    (ha : a ∈ s) (hfa : 0 < f a)
    (hga : g a = f a - 1) (hrest : ∀ k ∈ s, k ≠ a → g k = f k) :
    ∑ k ∈ s, g k + 1 = ∑ k ∈ s, f k := by
  classical
  have hterm : ∀ k ∈ s, g k + (if k = a then 1 else 0) = f k := fun k hk => by
    by_cases hka : k = a
    · rcases hka with rfl
      simp only [↓reduceIte, hga]
      omega
    · simp only [hka, ↓reduceIte, add_zero, hrest k hk hka]
  calc ∑ k ∈ s, g k + 1
      = ∑ k ∈ s, g k + ∑ k ∈ s, (if k = a then 1 else 0) := by
        simp only [Finset.sum_ite_eq', ha, ↓reduceIte]
    _ = ∑ k ∈ s, (g k + if k = a then 1 else 0) := (Finset.sum_add_distrib).symm
    _ = ∑ k ∈ s, f k := Finset.sum_congr rfl hterm

private lemma finsupp_sum_filter_exchange (s : Finset σ)
    {γ : σ →₀ ℕ} {a b : σ} (ha : a ∈ s) (hγa : 0 < γ a) (hb : b ∉ s) :
    ∑ k ∈ s, (γ - Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ)) k = (∑ k ∈ s, γ k) - 1 := by
  classical
  have h1 : (∑ k ∈ s, (γ - Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ)) k) + 1 =
      ∑ k ∈ s, γ k := by
    refine finset_sum_dec_at ha hγa ?_ ?_
    · have hba : ¬ b = a := fun h => hb (h ▸ ha)
      simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply, ↓reduceIte, Ne.symm hba, add_zero]
    · intro k hk hka
      have hbk : ¬ b = k := fun h => hb (h ▸ hk)
      have hak : ¬ a = k := Ne.symm hka
      simp [hbk, hak]
  omega

private lemma hessian_zero_coeff_eq [DecidableEq σ] (P : MvPolynomial σ ℝ) (i j : σ) :
    MvPolynomial.hessian 0 P i j =
      if i = j then 2 * P.coeff (Finsupp.single i 2)
      else P.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
  have heval0 : MvPolynomial.eval (0 : σ → ℝ) (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) =
      (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)).coeff 0 := by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  simp only [MvPolynomial.hessian, heval0, MvPolynomial.coeff_pderiv]
  by_cases hij : i = j
  · subst hij
    have h1 : (0 : σ →₀ ℕ) + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ) =
        Finsupp.single i 2 := by
      rw [zero_add, ← Finsupp.single_add]
    have h2 : ((0 : σ →₀ ℕ) + Finsupp.single i (1 : ℕ)) i = 1 := by
      simp only [zero_add, Finsupp.single_eq_same]
    have h3 : (0 : σ →₀ ℕ) i = 0 := rfl
    simp only [↓reduceIte, h1, h2, h3]
    norm_num
    ring
  · have h1 : (0 : σ →₀ ℕ) + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ) =
        Finsupp.single i 1 + Finsupp.single j 1 := by rw [zero_add]
    have h2 : ((0 : σ →₀ ℕ) + Finsupp.single i (1 : ℕ)) j = 0 := by
      rw [zero_add, Finsupp.single_eq_of_ne (Ne.symm hij)]
    have h3 : (0 : σ →₀ ℕ) i = 0 := rfl
    simp only [hij, ↓reduceIte, h1, h2, h3]
    norm_num

/-- A monomial `γ` mixing coordinates from disjoint supports of `α` and `β` without leaving
their union. -/
private structure IsMixedMonomial (α β γ : σ →₀ ℕ) : Prop where
  exists_left : ∃ a : σ, 0 < α a ∧ 0 < γ a
  exists_right : ∃ b : σ, 0 < β b ∧ 0 < γ b
  subset_union : ∀ k : σ, 0 < γ k → 0 < α k ∨ 0 < β k

variable [Fintype σ]

private lemma isLorentzian_imp_isStronglyLogConcave
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P) :
    IsStronglyLogConcave d P := by
  refine ⟨hP.isHomogeneous, hP.coeff_nonneg, fun α => ?_⟩
  by_cases hle : (∑ i : σ, α i) ≤ d
  · exact (hP.iterPDeriv α hle).concaveOn_log_and_hessian.1
  · exact Or.inl (iterPDeriv_eq_zero_of_lt hP.isHomogeneous (by omega))

private lemma eval_deg_two_eq_half_quad
    {Q : MvPolynomial σ ℝ} (hQ : Q.IsHomogeneous 2) (x : σ → ℝ) :
    MvPolynomial.eval x Q = (1 / 2 : ℝ) * dotProduct x ((MvPolynomial.hessian 0 Q).mulVec x) := by
  have h1 := euler_identity hQ x
  have h2 : ∀ i : σ, MvPolynomial.eval x (MvPolynomial.pderiv i Q) =
      ((MvPolynomial.hessian 0 Q).mulVec x) i := fun i => by
    have hdeg1 : (MvPolynomial.pderiv i Q).IsHomogeneous 1 := isHomogeneous_pderiv hQ i
    have heul := euler_identity hdeg1 x
    simp only [Nat.cast_one, one_mul] at heul
    rw [← heul]
    simp only [mulVec, dotProduct, MvPolynomial.hessian]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    congr 1
    rw [MvPolynomial.pderiv_comm i j]
    exact eval_eq_eval_zero_of_isHomogeneous_zero (isHomogeneous_pderiv hdeg1 j) x
  simp_rw [h2] at h1
  have hdot : ∑ i : σ, x i * ((MvPolynomial.hessian 0 Q).mulVec x) i =
      dotProduct x ((MvPolynomial.hessian 0 Q).mulVec x) := rfl
  rw [hdot] at h1
  cast_linarith

private lemma hasAtMostOnePosEig_of_deg_two_concaveOn_log
    {Q : MvPolynomial σ ℝ} (hQ : Q.IsHomogeneous 2) (hnn : ∀ α, 0 ≤ Q.coeff α)
    (hconc : Q = 0 ∨ ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x Q))) :
    HasAtMostOnePosEig (MvPolynomial.hessian 0 Q) := by
  by_cases hQ0 : Q = 0
  · subst hQ0
    simpa only [hessian_zero] using hasAtMostOnePosEig_zero
  replace hconc := hconc.resolve_left hQ0
  set H := MvPolynomial.hessian 0 Q
  have hHsym : H.IsSymm := hessian_isSymm Q 0
  set w : σ → ℝ := fun _ => 1
  have hw : w ∈ posOrthant σ := fun _ => zero_lt_one
  have hQw : 0 < MvPolynomial.eval w Q := eval_pos_of_nonneg_ne_zero hnn hQ0 hw
  -- Test log-concavity at `w ± t • v` for any `v` orthogonal to `w` under `H`.
  refine hasAtMostOnePosEig_of_orth_nonpos hHsym (w := w) fun v hv => ?_
  set B : ℝ := 2 * (∑ i : σ, |v i|) + 2
  have hB : 0 < B := by positivity
  set t : ℝ := B⁻¹
  have ht : 0 < t := inv_pos.mpr hB
  have htv_lt : ∀ i : σ, |t * v i| < 1 := fun i => by
    have hle : |v i| ≤ ∑ j : σ, |v j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
    rw [abs_mul, abs_of_pos ht]
    exact (inv_mul_lt_iff₀ hB).mpr (by linarith)
  have hmem_add : w + t • v ∈ posOrthant σ := fun i => by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [(abs_lt.mp (htv_lt i)).1]
  have hmem_sub : w + (-t) • v ∈ posOrthant σ := fun i => by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [(abs_lt.mp (htv_lt i)).2]
  have heval_pm : ∀ s : ℝ, MvPolynomial.eval (w + s • v) Q =
      MvPolynomial.eval w Q + (1 / 2 : ℝ) * s ^ 2 * dotProduct v (H.mulVec v) := fun s => by
    rw [eval_deg_two_eq_half_quad hQ, eval_deg_two_eq_half_quad hQ,
      quad_add_smul hHsym v w s, dotProduct_mulVec_symm hHsym v w, hv]
    ring
  have hmid_pt : (1 / 2 : ℝ) • (w + t • v) + (1 / 2 : ℝ) • (w + (-t) • v) = w := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hmid := hconc.2 hmem_add hmem_sub (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  dsimp only at hmid
  rw [hmid_pt, heval_pm t, heval_pm (-t), neg_sq] at hmid
  simp only [smul_eq_mul] at hmid
  have hlog_le :
      Real.log (MvPolynomial.eval w Q + (1 / 2 : ℝ) * t ^ 2 * dotProduct v (H.mulVec v)) ≤
      Real.log (MvPolynomial.eval w Q) := by linarith
  have hpos_add : 0 < MvPolynomial.eval w Q + (1 / 2 : ℝ) * t ^ 2 * dotProduct v (H.mulVec v) := by
    rw [← heval_pm t]
    exact eval_pos_of_nonneg_ne_zero hnn hQ0 hmem_add
  have hle := (Real.log_le_log_iff hpos_add hQw).mp hlog_le
  have ht2 : 0 < (1 / 2 : ℝ) * t ^ 2 := by positivity
  nlinarith

private lemma exists_pair_of_sum_eq_two {α : σ →₀ ℕ} (hα : ∑ k : σ, α k = 2) :
    ∃ a b : σ, α = Finsupp.single a 1 + Finsupp.single b 1 := by
  obtain ⟨a, hα_eq, hsum'⟩ := finsupp_exists_sub_single (m := 1) hα
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
    ∑ k : σ, (α - Finsupp.single a (1 : ℕ)) k ≠ 0)
  have hα'eq : α - Finsupp.single a (1 : ℕ) = Finsupp.single b (1 : ℕ) :=
    finsupp_eq_single_of_sum_eq_one hsum' hb
  exact ⟨a, b, by rw [hα_eq, hα'eq, add_comm]⟩

/-- Every degree-`2` nonnegative quadratic form whose Hessian has at most one positive eigenvalue
has M-convex support. -/
private lemma isMConvexSupport_of_deg_two_lorentzian
    {P : MvPolynomial σ ℝ} (hdeg : P.IsHomogeneous 2) (hnn : ∀ α, 0 ≤ P.coeff α)
    (hH : HasAtMostOnePosEig (MvPolynomial.hessian 0 P)) :
    IsMConvexSupport P.support := by
  classical
  set H := MvPolynomial.hessian 0 P
  have hH_nonneg : ∀ a b, 0 ≤ H a b := fun a b => by
    dsimp only [H]
    rw [hessian_zero_coeff_eq]
    split_ifs
    · linarith [hnn (Finsupp.single a 2)]
    · exact hnn _
  have hH_pos_iff : ∀ a b : σ,
      0 < H a b ↔ Finsupp.single a 1 + Finsupp.single b 1 ∈ P.support := fun a b => by
    dsimp only [H]
    rw [hessian_zero_coeff_eq, MvPolynomial.mem_support_iff]
    by_cases hab : a = b
    · rcases hab with rfl
      have h2 : Finsupp.single a (1 : ℕ) + Finsupp.single a (1 : ℕ) = Finsupp.single a 2 := by
        rw [← Finsupp.single_add]
      simp only [↓reduceIte, h2]
      have hnn0 := hnn (Finsupp.single a 2)
      refine ⟨fun hpos h0 => ?_, fun hne => mul_pos two_pos (lt_of_le_of_ne hnn0 (Ne.symm hne))⟩
      rw [h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    · simp only [hab, ↓reduceIte]
      have hnn0 := hnn (Finsupp.single a 1 + Finsupp.single b 1)
      exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne hnn0 (Ne.symm h)⟩
  -- Decompose `α = e_i + e_k` and `β = e_a + e_b` and verify exchange from `i`.
  intro α hα β hβ i hi
  have hdegα : ∑ k : σ, α k = 2 :=
    (finsupp_weight_one_eq_sum α).symm.trans (hdeg (MvPolynomial.mem_support_iff.mp hα))
  have hdegβ : ∑ k : σ, β k = 2 :=
    (finsupp_weight_one_eq_sum β).symm.trans (hdeg (MvPolynomial.mem_support_iff.mp hβ))
  have hle_i : Finsupp.single i (1 : ℕ) ≤ α := finsupp_single_le_of_pos (by omega)
  have hsum_rem : ∑ m : σ, (α - Finsupp.single i (1 : ℕ)) m = 1 := by
    have h1 : ∑ m : σ, (α - Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ)) m = 2 := by
      rw [tsub_add_cancel_of_le hle_i]
      exact hdegα
    rw [finsupp_sum_add_single] at h1
    omega
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
    ∑ m : σ, (α - Finsupp.single i (1 : ℕ)) m ≠ 0)
  have hrem_eq : α - Finsupp.single i (1 : ℕ) = Finsupp.single k (1 : ℕ) :=
    finsupp_eq_single_of_sum_eq_one hsum_rem hk
  have hα_eq : α = Finsupp.single i 1 + Finsupp.single k 1 := by
    rw [← tsub_add_cancel_of_le hle_i, hrem_eq, add_comm]
  obtain ⟨a, b, hβ_eq⟩ := exists_pair_of_sum_eq_two hdegβ
  have hHki : 0 < H k i := (hH_pos_iff k i).mpr (by
    rw [add_comm, ← hα_eq]
    exact hα)
  have hHab : 0 < H a b := (hH_pos_iff a b).mpr (by
    rw [← hβ_eq]
    exact hβ)
  by_cases hka : k = a
  · refine ⟨b, ?_, ?_⟩
    · rw [hα_eq, hβ_eq, hka] at hi ⊢
      simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply] at hi ⊢
      by_cases hib : i = b <;> by_cases hab : a = b <;> simp_all <;> grind
    · rw [hrem_eq, hka, ← hβ_eq]
      exact hβ
  · by_cases hkb : k = b
    · refine ⟨a, ?_, ?_⟩
      · rw [hα_eq, hβ_eq, hkb] at hi ⊢
        simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply] at hi ⊢
        by_cases hia : i = a <;> by_cases hab : a = b <;> simp_all
        grind
      · rw [hrem_eq, hkb, add_comm, ← hβ_eq]
        exact hβ
    · have hia : i ≠ a := by
        intro heq
        subst heq
        rw [hα_eq, hβ_eq] at hi
        simp only [add_apply, Finsupp.single_apply, ↓reduceIte, Ne.symm hka] at hi
        omega
      have hib : i ≠ b := by
        intro heq
        subst heq
        rw [hα_eq, hβ_eq] at hi
        simp only [add_apply, Finsupp.single_apply, ↓reduceIte, Ne.symm hkb] at hi
        omega
      have hlt_a : α a < β a := by
        rw [hα_eq, hβ_eq]
        simp only [add_apply, Finsupp.single_apply, hia.symm, Ne.symm hka, ↓reduceIte]
        omega
      have hlt_b : α b < β b := by
        rw [hα_eq, hβ_eq]
        simp only [add_apply, Finsupp.single_apply, hib.symm, Ne.symm hkb, ↓reduceIte]
        omega
      by_cases hHka : 0 < H k a
      · refine ⟨a, hlt_a, ?_⟩
        rw [hrem_eq]
        exact (hH_pos_iff k a).mp hHka
      · by_cases hHkb : 0 < H k b
        · refine ⟨b, hlt_b, ?_⟩
          rw [hrem_eq]
          exact (hH_pos_iff k b).mp hHkb
        · -- If `H k a = H k b = 0`, two positive directions contradict Cauchy–Sylvester signature.
          exfalso
          have hka0 : H k a = 0 := le_antisymm (not_lt.mp hHka) (hH_nonneg k a)
          have hkb0 : H k b = 0 := le_antisymm (not_lt.mp hHkb) (hH_nonneg k b)
          have hak0 : H a k = 0 := by
            have hsym : H a k = H k a := hH.isSymm.apply k a
            rw [hsym, hka0]
          have hbk0 : H b k = 0 := by
            have hsym : H b k = H k b := hH.isSymm.apply k b
            rw [hsym, hkb0]
          let u : σ → ℝ := Pi.single a 1 + Pi.single b 1
          have huHu : dotProduct u (H.mulVec u) = H a a + 2 * H a b + H b b := by
            have hba : H b a = H a b := hH.isSymm.apply a b
            simp only [u, dotProduct, mulVec, Pi.add_apply, Pi.single_apply]
            have hstep : ∀ x : σ, ∑ y : σ, H x y * ((if y = a then (1 : ℝ) else 0) +
                if y = b then 1 else 0) = H x a + H x b := fun x => by
              simp [mul_add, Finset.sum_add_distrib]
            simp_rw [hstep]
            simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hba]
            ring
          have hu_pos : 0 < dotProduct u (H.mulVec u) := by
            rw [huHu]
            linarith [hH_nonneg a a, hH_nonneg b b]
          set C := H a i + H b i
          set M : ℝ := C ^ 2 / (dotProduct u (H.mulVec u) * H k i) + 1
          have hM_pos : 0 < M := by positivity
          let v : σ → ℝ := M • Pi.single k 1 + Pi.single i 1
          have hHv_row : ∀ x : σ, (H.mulVec v) x = M * H x k + H x i := fun x => by
            simp only [v, mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
              smul_eq_mul]
            have h1 : ∀ y : σ, H x y * (M * (if y = k then (1 : ℝ) else 0) +
                if y = i then 1 else 0) =
                (if y = k then M * H x k else 0) + (if y = i then H x i else 0) := fun y => by
              split_ifs with h1 h2 <;> subst_vars <;> ring
            simp_rw [h1]
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have huHv : dotProduct u (H.mulVec v) = C := by
            simp only [u, dotProduct, hHv_row, Pi.add_apply, Pi.single_apply]
            have h2 : ∀ x : σ, ((if x = a then (1 : ℝ) else 0) + if x = b then 1 else 0) *
                (M * H x k + H x i) =
                (if x = a then M * H a k + H a i else 0) +
                (if x = b then M * H b k + H b i else 0) := fun x => by
              split_ifs with h1 h2 <;> subst_vars <;> ring
            simp_rw [h2]
            simp [Finset.sum_add_distrib, hak0, hbk0, C]
          have hvHv : dotProduct v (H.mulVec v) = M ^ 2 * H k k + 2 * M * H k i + H i i := by
            have hik : H i k = H k i := hH.isSymm.apply k i
            simp only [v, dotProduct, hHv_row, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
              smul_eq_mul]
            have h2 : ∀ x : σ, (M * (if x = k then (1 : ℝ) else 0) + if x = i then 1 else 0) *
                (M * H x k + H x i) =
                (if x = k then M * (M * H k k + H k i) else 0) +
                (if x = i then M * H i k + H i i else 0) := fun x => by
              split_ifs with h1 h2 <;> subst_vars <;> ring
            simp_rw [h2]
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hik]
            ring
          have hcs := hH.cauchy_sylvester u v hu_pos
          rw [huHv, hvHv] at hcs
          have hv_ge : 2 * M * H k i ≤ M ^ 2 * H k k + 2 * M * H k i + H i i := by
            nlinarith [sq_nonneg M, hH_nonneg k k, hH_nonneg i i]
          have hmul_eq : dotProduct u (H.mulVec u) * (M * H k i) =
              C ^ 2 + dotProduct u (H.mulVec u) * H k i := by
            have hden : dotProduct u (H.mulVec u) * H k i ≠ 0 := (mul_pos hu_pos hHki).ne'
            dsimp only [M]
            field_simp [hden]
          have hpos_p : 0 < dotProduct u (H.mulVec u) * H k i := mul_pos hu_pos hHki
          nlinarith

private lemma two_mul_three_pow_lt_four_pow (d : ℕ) :
    2 * (3 : ℝ) ^ (d + 3) < (4 : ℝ) ^ (d + 3) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have h4 : (0 : ℝ) < (4 : ℝ) ^ (d + 3) := by positivity
    have h4s : (4 : ℝ) ^ (d + 1 + 3) = 4 * (4 : ℝ) ^ (d + 3) := by
      have hidx : d + 1 + 3 = (d + 3) + 1 := by omega
      rw [hidx, pow_succ]
      ring
    have h3s : (3 : ℝ) ^ (d + 1 + 3) = 3 * (3 : ℝ) ^ (d + 3) := by
      have hidx : d + 1 + 3 = (d + 3) + 1 := by omega
      rw [hidx, pow_succ]
      ring
    linarith

end Equivalence

/-- For a degree-`(d + 3)` log-concave polynomial with two disjoint-support monomials `α, β`,
there must exist a mixed support monomial `γ` hitting both `supp α` and `supp β` inside their
union. -/
private lemma exists_mixed_of_concaveOn_log {σ : Type*} [Finite σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hdeg : P.IsHomogeneous (d + 3)) (hnn : ∀ α, 0 ≤ P.coeff α)
    (hconc : ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x P)))
    {α β : σ →₀ ℕ} (hα : α ∈ P.support) (hβ : β ∈ P.support)
    (hdisj : ∀ k : σ, α k = 0 ∨ β k = 0) :
    ∃ γ ∈ P.support, IsMixedMonomial α β γ := by
  classical
  have := Fintype.ofFinite σ
  by_contra hNoMix
  push Not at hNoMix
  set SA := P.support.filter (fun γ => ∀ k : σ, 0 < γ k → 0 < α k)
  set SB := P.support.filter (fun γ => ∀ k : σ, 0 < γ k → 0 < β k)
  set A : ℝ := ∑ γ ∈ SA, P.coeff γ
  set B : ℝ := ∑ γ ∈ SB, P.coeff γ
  have hαSA : α ∈ SA := Finset.mem_filter.mpr ⟨hα, fun _ hk => hk⟩
  have hβSB : β ∈ SB := Finset.mem_filter.mpr ⟨hβ, fun _ hk => hk⟩
  have hA_pos : 0 < A := by
    have hα_pos : 0 < P.coeff α :=
      lt_of_le_of_ne (hnn α) (Ne.symm (MvPolynomial.mem_support_iff.mp hα))
    exact Finset.sum_pos' (fun γ _ => hnn γ) ⟨α, hαSA, hα_pos⟩
  have hB_pos : 0 < B := by
    have hβ_pos : 0 < P.coeff β :=
      lt_of_le_of_ne (hnn β) (Ne.symm (MvPolynomial.mem_support_iff.mp hβ))
    exact Finset.sum_pos' (fun γ _ => hnn γ) ⟨β, hβSB, hβ_pos⟩
  set D : ℕ := d + 3
  set a : ℝ := (1 / A) ^ (1 / (D : ℝ))
  set b : ℝ := (1 / B) ^ (1 / (D : ℝ))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (one_div_pos.mpr hA_pos) _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (one_div_pos.mpr hB_pos) _
  have hD_ne : (D : ℝ) ≠ 0 := by positivity
  have hAa : A * a ^ D = 1 := by
    have h1 : a ^ D = 1 / A := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (one_div_nonneg.mpr hA_pos.le),
        one_div_mul_cancel hD_ne, Real.rpow_one]
    rw [h1]
    exact mul_one_div_cancel hA_pos.ne'
  have hBb : B * b ^ D = 1 := by
    have h1 : b ^ D = 1 / B := by
      dsimp only [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (one_div_nonneg.mpr hB_pos.le),
        one_div_mul_cancel hD_ne, Real.rpow_one]
    rw [h1]
    exact mul_one_div_cancel hB_pos.ne'
  -- Send coordinates outside `supp α ∪ supp β` to `0`, converging to `A t^D + B s^D`.
  let mkPt : ℝ → ℝ → ℝ → σ → ℝ := fun t s ε k =>
    if 0 < α k then t else if 0 < β k then s else ε
  have hlim_eval : ∀ t s : ℝ, 0 < t → 0 < s →
      Filter.Tendsto (fun n : ℕ => MvPolynomial.eval (mkPt t s (1 / ((n : ℝ) + 1))) P)
        Filter.atTop (nhds (A * t ^ D + B * s ^ D)) := by
    intro t s ht hs
    have hlim_term : ∀ γ ∈ P.support,
        Filter.Tendsto (fun n : ℕ => P.coeff γ * ∏ k ∈ γ.support,
          (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k))
          Filter.atTop (nhds (if γ ∈ SA then P.coeff γ * t ^ D
            else if γ ∈ SB then P.coeff γ * s ^ D else 0)) := by
      intro γ hγ
      have hdegγ : ∑ k : σ, γ k = D :=
        (finsupp_weight_one_eq_sum γ).symm.trans (hdeg (MvPolynomial.mem_support_iff.mp hγ))
      have hconst_prod : ∀ (γ : σ →₀ ℕ) (v : ℝ), (∑ k : σ, γ k = D) →
          (∀ n : ℕ, ∀ k ∈ γ.support, mkPt t s (1 / ((n : ℝ) + 1)) k = v) →
          Filter.Tendsto (fun n : ℕ => P.coeff γ * ∏ k ∈ γ.support,
            (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k))
            Filter.atTop (nhds (P.coeff γ * v ^ D)) := by
        intro γ v hdegγ hv
        have hconst : ∀ n : ℕ, P.coeff γ * ∏ k ∈ γ.support,
            (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k) = P.coeff γ * v ^ D := fun n => by
          congr 1
          rw [Finset.prod_congr rfl fun k hk => by rw [hv n k hk], Finset.prod_pow_eq_pow_sum]
          congr 1
          rw [← hdegγ]
          exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk =>
            Finsupp.notMem_support_iff.mp hk
        simp_rw [hconst]
        exact tendsto_const_nhds
      by_cases hγA : γ ∈ SA
      · simp only [hγA, ↓reduceIte]
        exact hconst_prod γ t hdegγ fun _ k hk => by
          have hαk : 0 < α k := (Finset.mem_filter.mp hγA).2 k
            (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
          simp only [mkPt, hαk, ↓reduceIte]
      · simp only [hγA, ↓reduceIte]
        by_cases hγB : γ ∈ SB
        · simp only [hγB, ↓reduceIte]
          exact hconst_prod γ s hdegγ fun _ k hk => by
            have hβk : 0 < β k := (Finset.mem_filter.mp hγB).2 k
              (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
            have hαk : ¬ 0 < α k := by rcases hdisj k with h0 | h0 <;> omega
            simp only [mkPt, hαk, hβk, ↓reduceIte]
        · simp only [hγB, ↓reduceIte]
          -- Outside `SA ∪ SB` with no mixed monomial, `γ` hits a coordinate outside `α` and `β`.
          have hex_out : ∃ k₀ ∈ γ.support, α k₀ = 0 ∧ β k₀ = 0 := by
            by_contra hall
            push Not at hall
            have hin_union : ∀ k : σ, 0 < γ k → 0 < α k ∨ 0 < β k := by
              intro k hk
              have hmem : k ∈ γ.support := Finsupp.mem_support_iff.mpr hk.ne'
              by_contra hneither
              push Not at hneither
              have := hall k hmem (by omega)
              omega
            have hexA : ∃ a' : σ, 0 < α a' ∧ 0 < γ a' := by
              by_contra hnoA
              push Not at hnoA
              apply hγB
              refine Finset.mem_filter.mpr ⟨hγ, fun k hk => ?_⟩
              rcases hin_union k hk with hαk | hβk
              · exact absurd (hnoA k hαk) (by omega)
              · exact hβk
            have hexB : ∃ b' : σ, 0 < β b' ∧ 0 < γ b' := by
              by_contra hnoB
              push Not at hnoB
              apply hγA
              refine Finset.mem_filter.mpr ⟨hγ, fun k hk => ?_⟩
              rcases hin_union k hk with hαk | hβk
              · exact hαk
              · exact absurd (hnoB k hβk) (by omega)
            exact hNoMix γ hγ ⟨hexA, hexB, hin_union⟩
          obtain ⟨k₀, hk₀, hα0, hβ0⟩ := hex_out
          have hγk₀ : 1 ≤ γ k₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk₀)
          set M : ℝ := max t (max s 1)
          have hM_ge1 : 1 ≤ M := le_trans (le_max_right s 1) (le_max_right t _)
          have hM_nonneg : 0 ≤ M := by linarith
          have hbound : ∀ n : ℕ,
              |P.coeff γ * ∏ k ∈ γ.support, (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k)| ≤
                (P.coeff γ * M ^ D) * (1 / ((n : ℝ) + 1)) := by
            intro n
            have hε_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
            have hε_le1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]
              linarith
            have hprod_pos : 0 ≤ P.coeff γ * ∏ k ∈ γ.support,
                (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k) := by
              refine mul_nonneg (hnn γ) (Finset.prod_nonneg fun k _ => pow_nonneg ?_ _)
              simp only [mkPt]
              split_ifs <;> linarith
            rw [abs_of_nonneg hprod_pos, ← Finset.mul_prod_erase _ _ hk₀]
            have hk0_eq : mkPt t s (1 / ((n : ℝ) + 1)) k₀ = 1 / ((n : ℝ) + 1) := by
              simp only [mkPt, hα0, hβ0, lt_self_iff_false, ↓reduceIte]
            rw [hk0_eq]
            have hpow_le : (1 / ((n : ℝ) + 1)) ^ (γ k₀) ≤ 1 / ((n : ℝ) + 1) := by
              simpa only [pow_one] using pow_le_pow_of_le_one hε_pos.le hε_le1 hγk₀
            have hrest_le : ∏ k ∈ γ.support.erase k₀,
                (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k) ≤ M ^ D := by
              have hle_prod : ∏ k ∈ γ.support.erase k₀,
                  (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k) ≤
                  ∏ k ∈ γ.support.erase k₀, M ^ (γ k) := by
                have hgen : ∀ S : Finset σ,
                    ∏ k ∈ S, (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k) ≤
                    ∏ k ∈ S, M ^ (γ k) := by
                  intro S
                  induction S using Finset.induction_on with
                  | empty => simp only [Finset.prod_empty, le_refl]
                  | insert k S hk ihS =>
                    rw [Finset.prod_insert hk, Finset.prod_insert hk]
                    have hbase_nn : 0 ≤ mkPt t s (1 / ((n : ℝ) + 1)) k := by
                      simp only [mkPt]
                      split_ifs <;> linarith
                    have hbase_le : mkPt t s (1 / ((n : ℝ) + 1)) k ≤ M := by
                      simp only [mkPt]
                      split_ifs
                      · exact le_max_left _ _
                      · exact le_trans (le_max_left s 1) (le_max_right t _)
                      · exact hε_le1.trans hM_ge1
                    refine mul_le_mul (pow_le_pow_left₀ hbase_nn hbase_le _) ihS
                      (Finset.prod_nonneg fun j _ => pow_nonneg (by
                        simp only [mkPt]
                        split_ifs <;> linarith) _)
                      (pow_nonneg hM_nonneg _)
                exact hgen _
              calc ∏ k ∈ γ.support.erase k₀, (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k)
                  ≤ ∏ k ∈ γ.support.erase k₀, M ^ (γ k) := hle_prod
                _ = M ^ (∑ k ∈ γ.support.erase k₀, γ k) := Finset.prod_pow_eq_pow_sum _ _ _
                _ ≤ M ^ D := by
                    refine pow_le_pow_right₀ hM_ge1 ?_
                    rw [← hdegγ]
                    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      (fun _ _ _ => Nat.zero_le _)
            have hmul1 : (1 / ((n : ℝ) + 1)) ^ (γ k₀) *
                ∏ k ∈ γ.support.erase k₀, (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k) ≤
                (1 / ((n : ℝ) + 1)) * M ^ D :=
              mul_le_mul hpow_le hrest_le (Finset.prod_nonneg fun k _ => pow_nonneg (by
                simp only [mkPt]
                split_ifs <;> linarith) _) hε_pos.le
            have := mul_le_mul_of_nonneg_left hmul1 (hnn γ)
            linarith
          have hzero : Filter.Tendsto (fun n : ℕ => (P.coeff γ * M ^ D) * (1 / ((n : ℝ) + 1)))
              Filter.atTop (nhds 0) := by
            simpa only [mul_zero] using
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (P.coeff γ * M ^ D)
          exact squeeze_zero_norm hbound hzero
    have hsum_eval : ∀ n : ℕ, MvPolynomial.eval (mkPt t s (1 / ((n : ℝ) + 1))) P =
        ∑ γ ∈ P.support, P.coeff γ * ∏ k ∈ γ.support, (mkPt t s (1 / ((n : ℝ) + 1)) k) ^ (γ k) :=
      fun n => MvPolynomial.eval_eq _ _
    simp_rw [hsum_eval]
    have htot := tendsto_finsetSum P.support hlim_term
    have hdisjAB : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      intro γ hγA hγB
      have hdegγ : ∑ k : σ, γ k = D :=
        (finsupp_weight_one_eq_sum γ).symm.trans
          (hdeg (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hγA).1))
      obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k : σ, γ k ≠ 0)
      have hαk := (Finset.mem_filter.mp hγA).2 k (Nat.pos_of_ne_zero hk)
      have hβk := (Finset.mem_filter.mp hγB).2 k (Nat.pos_of_ne_zero hk)
      rcases hdisj k with h0 | h0 <;> omega
    have hrhs_eq : ∑ γ ∈ P.support,
        (if γ ∈ SA then P.coeff γ * t ^ D else if γ ∈ SB then P.coeff γ * s ^ D else 0) =
        A * t ^ D + B * s ^ D := by
      have hsplit : ∀ γ ∈ P.support,
          (if γ ∈ SA then P.coeff γ * t ^ D else if γ ∈ SB then P.coeff γ * s ^ D else 0) =
          (if γ ∈ SA then P.coeff γ * t ^ D else 0) +
          (if γ ∈ SB then P.coeff γ * s ^ D else 0) := fun γ _ => by
        by_cases h1 : γ ∈ SA
        · have h2 : γ ∉ SB := Finset.disjoint_left.mp hdisjAB h1
          simp only [h1, h2, ↓reduceIte, add_zero]
        · simp only [h1, ↓reduceIte, zero_add]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_filter,
        ← Finset.sum_filter]
      have hSA_eq : P.support.filter (fun γ => γ ∈ SA) = SA := by
        ext γ
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun h => (Finset.mem_filter.mp h).1
      have hSB_eq : P.support.filter (fun γ => γ ∈ SB) = SB := by
        ext γ
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun h => (Finset.mem_filter.mp h).1
      rw [hSA_eq, hSB_eq, ← Finset.sum_mul, ← Finset.sum_mul]
    rwa [hrhs_eq] at htot
  -- Apply midpoint log-concavity between `(2a, b)` and `(a, 2b)` and pass to the limit.
  have hineq_n : ∀ n : ℕ,
      MvPolynomial.eval (mkPt (2 * a) b (1 / ((n : ℝ) + 1))) P *
        MvPolynomial.eval (mkPt a (2 * b) (1 / ((n : ℝ) + 1))) P ≤
      (MvPolynomial.eval (mkPt ((3 / 2 : ℝ) * a) ((3 / 2 : ℝ) * b) (1 / ((n : ℝ) + 1))) P) ^ 2 := by
    intro n
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hx1 : mkPt (2 * a) b (1 / ((n : ℝ) + 1)) ∈ posOrthant σ := fun k => by
      simp only [mkPt]
      split_ifs <;> positivity
    have hx2 : mkPt a (2 * b) (1 / ((n : ℝ) + 1)) ∈ posOrthant σ := fun k => by
      simp only [mkPt]
      split_ifs <;> positivity
    have hmid_pt : (1 / 2 : ℝ) • mkPt (2 * a) b (1 / ((n : ℝ) + 1)) +
        (1 / 2 : ℝ) • mkPt a (2 * b) (1 / ((n : ℝ) + 1)) =
        mkPt ((3 / 2 : ℝ) * a) ((3 / 2 : ℝ) * b) (1 / ((n : ℝ) + 1)) := by
      ext k
      simp only [mkPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    have hmid := hconc.2 hx1 hx2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [hmid_pt] at hmid
    simp only [smul_eq_mul] at hmid
    have hPne : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨α, hα⟩
    have hp1 : 0 < MvPolynomial.eval (mkPt (2 * a) b (1 / ((n : ℝ) + 1))) P :=
      eval_pos_of_nonneg_ne_zero hnn hPne hx1
    have hp2 : 0 < MvPolynomial.eval (mkPt a (2 * b) (1 / ((n : ℝ) + 1))) P :=
      eval_pos_of_nonneg_ne_zero hnn hPne hx2
    have hpm : 0 < MvPolynomial.eval (mkPt ((3 / 2 : ℝ) * a) ((3 / 2 : ℝ) * b)
        (1 / ((n : ℝ) + 1))) P :=
      eval_pos_of_nonneg_ne_zero hnn hPne fun k => by
        simp only [mkPt]
        split_ifs <;> positivity
    have hlog_mul : Real.log (MvPolynomial.eval (mkPt (2 * a) b (1 / ((n : ℝ) + 1))) P *
        MvPolynomial.eval (mkPt a (2 * b) (1 / ((n : ℝ) + 1))) P) ≤
        Real.log ((MvPolynomial.eval (mkPt ((3 / 2 : ℝ) * a) ((3 / 2 : ℝ) * b)
          (1 / ((n : ℝ) + 1))) P) ^ 2) := by
      rw [Real.log_mul hp1.ne' hp2.ne', Real.log_pow]
      cast_linarith
    exact (Real.log_le_log_iff (mul_pos hp1 hp2) (sq_pos_of_pos hpm)).mp hlog_mul
  have hlim1 := hlim_eval (2 * a) b (by positivity) hb_pos
  have hlim2 := hlim_eval a (2 * b) ha_pos (by positivity)
  have hlim3 := hlim_eval ((3 / 2 : ℝ) * a) ((3 / 2 : ℝ) * b) (by positivity) (by positivity)
  have hlim_le := le_of_tendsto_of_tendsto (hlim1.mul hlim2) (hlim3.pow 2)
    (Filter.Eventually.of_forall hineq_n)
  have hv1 : A * (2 * a) ^ D + B * b ^ D = 2 ^ D + 1 := by
    rw [mul_pow, ← mul_assoc, mul_comm A, mul_assoc, hAa, hBb, mul_one]
  have hv2 : A * a ^ D + B * (2 * b) ^ D = 1 + 2 ^ D := by
    rw [mul_pow, ← mul_assoc, mul_comm B, mul_assoc, hAa, hBb, mul_one]
  have hv3 : A * ((3 / 2 : ℝ) * a) ^ D + B * ((3 / 2 : ℝ) * b) ^ D = 2 * (3 / 2 : ℝ) ^ D := by
    rw [mul_pow, mul_pow, ← mul_assoc, mul_comm A, mul_assoc, hAa, ← mul_assoc, mul_comm B,
      mul_assoc, hBb, mul_one]
    ring
  rw [hv1, hv2, hv3] at hlim_le
  have hsq : ((2 : ℝ) ^ D + 1) ^ 2 ≤ (2 * (3 / 2 : ℝ) ^ D) ^ 2 := by linarith
  have hlin : (2 : ℝ) ^ D + 1 ≤ 2 * (3 / 2 : ℝ) ^ D := by
    have hp1 : 0 ≤ (2 : ℝ) ^ D + 1 := by positivity
    have hp2 : 0 ≤ 2 * (3 / 2 : ℝ) ^ D := by positivity
    nlinarith
  have h2D : (0 : ℝ) < 2 ^ D := by positivity
  have hmul : ((2 : ℝ) ^ D + 1) * 2 ^ D ≤ 2 * (3 / 2 : ℝ) ^ D * 2 ^ D :=
    mul_le_mul_of_nonneg_right hlin h2D.le
  have hpow4 : (2 : ℝ) ^ D * 2 ^ D = 4 ^ D := by
    rw [← mul_pow]
    norm_num
  have hpow3 : (3 / 2 : ℝ) ^ D * 2 ^ D = 3 ^ D := by
    rw [← mul_pow]
    norm_num
  have hbad : (4 : ℝ) ^ D + 2 ^ D ≤ 2 * 3 ^ D := by
    calc (4 : ℝ) ^ D + 2 ^ D = ((2 : ℝ) ^ D + 1) * 2 ^ D := by rw [add_mul, one_mul, hpow4]
      _ ≤ 2 * (3 / 2 : ℝ) ^ D * 2 ^ D := hmul
      _ = 2 * 3 ^ D := by rw [mul_assoc, hpow3]
  have hstrict := two_mul_three_pow_lt_four_pow d
  linarith

section ReverseEquivalence

variable {σ : Type*} [Fintype σ]

private lemma isStronglyLogConcave_pderiv
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsStronglyLogConcave (d + 1) P) (i : σ) :
    IsStronglyLogConcave d (MvPolynomial.pderiv i P) := by
  refine ⟨isHomogeneous_pderiv hP.isHomogeneous i, isNonnegCoeff_pderiv hP.coeff_nonneg i,
    fun α => ?_⟩
  have hiter : iterPDeriv α (MvPolynomial.pderiv i P) =
      iterPDeriv (α + Finsupp.single i (1 : ℕ)) P := by
    rw [iterPDeriv_add_single, iterPDeriv_pderiv]
  rw [hiter]
  exact hP.concaveOn_log_iterPDeriv _

/-- Reverse direction of Brändén–Huh Theorem 2.30: strong log-concavity implies Lorentzian. -/
private lemma isStronglyLogConcave_imp_isLorentzian
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsStronglyLogConcave d P) :
    IsLorentzian d P := by
  classical
  have hhess : ∀ α : σ →₀ ℕ, (∑ i : σ, α i) + 2 = d →
      HasAtMostOnePosEig (MvPolynomial.hessian 0 (iterPDeriv α P)) := by
    intro α hα
    have hdeg2 : (iterPDeriv α P).IsHomogeneous 2 := by
      have h := isHomogeneous_iterPDeriv hP.isHomogeneous α (by omega)
      have hsub : d - ∑ i : σ, α i = 2 := by omega
      rwa [hsub] at h
    exact hasAtMostOnePosEig_of_deg_two_concaveOn_log hdeg2
      (isNonnegCoeff_iterPDeriv hP.coeff_nonneg α) (hP.concaveOn_log_iterPDeriv α)
  refine ⟨hP.isHomogeneous, hP.coeff_nonneg, ?_, hhess⟩
  clear hhess
  induction d generalizing P with
  | zero =>
    intro α hα β hβ i hi
    have hdegα : ∑ k : σ, α k = 0 :=
      (finsupp_weight_one_eq_sum α).symm.trans
        (hP.isHomogeneous (MvPolynomial.mem_support_iff.mp hα))
    have hle : α i ≤ ∑ k : σ, α k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  | succ d ih =>
    cases d with
    | zero =>
      intro α hα β hβ i hi
      have hdegα : ∑ k : σ, α k = 1 :=
        (finsupp_weight_one_eq_sum α).symm.trans
          (hP.isHomogeneous (MvPolynomial.mem_support_iff.mp hα))
      have hdegβ : ∑ k : σ, β k = 1 :=
        (finsupp_weight_one_eq_sum β).symm.trans
          (hP.isHomogeneous (MvPolynomial.mem_support_iff.mp hβ))
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k : σ, β k ≠ 0)
      have hα_eq : α = Finsupp.single i (1 : ℕ) :=
        finsupp_eq_single_of_sum_eq_one hdegα (by omega)
      have hβ_eq : β = Finsupp.single j (1 : ℕ) :=
        finsupp_eq_single_of_sum_eq_one hdegβ hj
      have hij : i ≠ j := by
        intro heq
        subst heq
        rw [hα_eq, hβ_eq] at hi
        exact lt_irrefl _ hi
      refine ⟨j, ?_, ?_⟩
      · rw [hα_eq, hβ_eq, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hij)]
        omega
      · rw [hα_eq, tsub_self, zero_add, ← hβ_eq]
        exact hβ
    | succ d =>
      cases d with
      | zero =>
        have hH : HasAtMostOnePosEig (MvPolynomial.hessian 0 P) :=
          hasAtMostOnePosEig_of_deg_two_concaveOn_log hP.isHomogeneous hP.coeff_nonneg (by
            simpa only [iterPDeriv_zero] using hP.concaveOn_log_iterPDeriv 0)
        exact isMConvexSupport_of_deg_two_lorentzian hP.isHomogeneous hP.coeff_nonneg hH
      | succ d =>
        -- Whenever two support monomials share a coordinate `k`, exchange lifts from `pderiv k P`.
        have hshared : ∀ γ ∈ P.support, ∀ δ ∈ P.support, ∀ k : σ, 0 < γ k → 0 < δ k →
            ∀ r : σ, δ r < γ r →
              ∃ j : σ, γ j < δ j ∧ γ - Finsupp.single r 1 + Finsupp.single j 1 ∈ P.support := by
          intro γ hγ δ hδ k hγk hδk r hr
          have hleγ : Finsupp.single k (1 : ℕ) ≤ γ := finsupp_single_le_of_pos hγk
          have hleδ : Finsupp.single k (1 : ℕ) ≤ δ := finsupp_single_le_of_pos hδk
          have hγ' : γ - Finsupp.single k (1 : ℕ) ∈ (MvPolynomial.pderiv k P).support :=
            (mem_support_pderiv_iff k _).mpr (by
              rw [tsub_add_cancel_of_le hleγ]
              exact hγ)
          have hδ' : δ - Finsupp.single k (1 : ℕ) ∈ (MvPolynomial.pderiv k P).support :=
            (mem_support_pderiv_iff k _).mpr (by
              rw [tsub_add_cancel_of_le hleδ]
              exact hδ)
          have hr' : (δ - Finsupp.single k (1 : ℕ)) r < (γ - Finsupp.single k (1 : ℕ)) r := by
            simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
            split_ifs with hkr
            · subst hkr
              omega
            · omega
          obtain ⟨j, hj', hstep⟩ := ih (isStronglyLogConcave_pderiv hP k) _ hγ' _ hδ' r hr'
          have hj : γ j < δ j := by
            simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply] at hj'
            split_ifs at hj' with hkj
            · subst hkj
              omega
            · omega
          refine ⟨j, hj, ?_⟩
          have hstep' := (mem_support_pderiv_iff k _).mp hstep
          have hrew : (γ - Finsupp.single k (1 : ℕ) - Finsupp.single r (1 : ℕ) +
              Finsupp.single j (1 : ℕ)) + Finsupp.single k (1 : ℕ) =
              γ - Finsupp.single r (1 : ℕ) + Finsupp.single j (1 : ℕ) := by
            ext m
            simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_apply]
            by_cases hmk : m = k
            · rcases hmk with rfl
              by_cases hmr : m = r
              · rcases hmr with rfl
                simp only [↓reduceIte]
                omega
              · simp only [↓reduceIte, hmr]
                omega
            · simp only [hmk, ↓reduceIte, Nat.sub_zero, add_zero]
          rwa [hrew] at hstep'
        intro α hα β hβ i hi
        by_cases hsh : ∃ k : σ, 0 < α k ∧ 0 < β k
        · obtain ⟨k, hαk, hβk⟩ := hsh
          exact hshared α hα β hβ k hαk hβk i hi
        · -- Disjoint supports: find a mixed monomial and minimize its weights.
          push Not at hsh
          have hdisj : ∀ k : σ, α k = 0 ∨ β k = 0 := fun k => by
            by_cases h0 : α k = 0
            · exact Or.inl h0
            · have := hsh k (Nat.pos_of_ne_zero h0)
              exact Or.inr (by omega)
          have hPne : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨α, hα⟩
          have hconc : ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x P)) := by
            have h0 := hP.concaveOn_log_iterPDeriv 0
            rw [iterPDeriv_zero] at h0
            exact h0.resolve_left hPne
          let Mix := P.support.filter (fun γ => IsMixedMonomial α β γ)
          have hMix_ne : Mix.Nonempty := by
            obtain ⟨γ, hγ, hmix⟩ :=
              exists_mixed_of_concaveOn_log hP.isHomogeneous hP.coeff_nonneg hconc hα hβ hdisj
            exact ⟨γ, Finset.mem_filter.mpr ⟨hγ, hmix⟩⟩
          let wB : (σ →₀ ℕ) → ℕ := fun γ => ∑ k ∈ Finset.univ.filter (fun k => 0 < β k), γ k
          have hstep_Mix : ∀ {μ : σ →₀ ℕ} {r a : σ},
              (∀ k : σ, 0 < μ k → 0 < α k ∨ 0 < β k) → 0 < α a →
              μ - Finsupp.single r 1 + Finsupp.single a 1 ∈ P.support →
              0 < wB (μ - Finsupp.single r 1 + Finsupp.single a 1) →
              μ - Finsupp.single r 1 + Finsupp.single a 1 ∈ Mix := by
            intro μ r a hsupp hαa hmem' hpos
            refine Finset.mem_filter.mpr ⟨hmem', ⟨?_, ?_, ?_⟩⟩
            · refine ⟨a, hαa, ?_⟩
              simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_eq_same]
              omega
            · obtain ⟨b', hb', hμ'b'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
              exact ⟨b', (Finset.mem_filter.mp hb').2, Nat.pos_of_ne_zero hμ'b'⟩
            · intro k hk
              by_cases hka : k = a
              · subst hka
                exact Or.inl hαa
              · have hak : ¬ a = k := Ne.symm hka
                rw [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hak),
                  add_zero] at hk
                exact hsupp k (by omega)
          -- Step 1: minimize `wB` over `Mix` to reach `wB γ₀ = 1`.
          obtain ⟨γ₀, hγ₀Mix, hγ₀min⟩ := Finset.exists_min_image Mix wB hMix_ne
          have hwB_eq1 : wB γ₀ = 1 := by
            obtain ⟨hγ₀_supp, hγ₀_mix⟩ := Finset.mem_filter.mp hγ₀Mix
            obtain ⟨b₀, hβb₀, hγ₀b₀⟩ := hγ₀_mix.exists_right
            have hwB_ge1 : 1 ≤ wB γ₀ := by
              have hle : γ₀ b₀ ≤ wB γ₀ := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hβb₀⟩)
              omega
            by_contra hne1
            have hwB_ge2 : 2 ≤ wB γ₀ := by omega
            obtain ⟨a₀, hαa₀, hγ₀a₀⟩ := hγ₀_mix.exists_left
            have hαb₀ : α b₀ = 0 := (hdisj b₀).resolve_right (by omega)
            obtain ⟨j, hj, hγ₁⟩ := hshared γ₀ hγ₀_supp α hα a₀ hγ₀a₀ hαa₀ b₀ (by omega)
            set γ₁ := γ₀ - Finsupp.single b₀ (1 : ℕ) + Finsupp.single j (1 : ℕ)
            have hαj : 0 < α j := by omega
            have hβj : β j = 0 := (hdisj j).resolve_left (by omega)
            have hj_not : j ∉ Finset.univ.filter (fun k => 0 < β k) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            have hwB_γ₁ : wB γ₁ = wB γ₀ - 1 :=
              finsupp_sum_filter_exchange (Finset.univ.filter (fun k => 0 < β k))
                (γ := γ₀) (a := b₀) (b := j)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hβb₀⟩) hγ₀b₀ hj_not
            have hwB_γ₁_pos : 0 < wB γ₁ := by
              rw [hwB_γ₁]
              omega
            have hγ₁Mix : γ₁ ∈ Mix := hstep_Mix hγ₀_mix.subset_union hαj hγ₁ hwB_γ₁_pos
            have hle := hγ₀min γ₁ hγ₁Mix
            omega
          -- Step 2: among `γ ∈ Mix` with `wB γ = 1`, minimize excess above `α` to reach `0`.
          let Mix1 := Mix.filter (fun γ => wB γ = 1)
          have hMix1_ne : Mix1.Nonempty := ⟨γ₀, Finset.mem_filter.mpr ⟨hγ₀Mix, hwB_eq1⟩⟩
          let excess : (σ →₀ ℕ) → ℕ :=
            fun γ => ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), (γ k - α k)
          obtain ⟨γ, hγMix1, hγmin⟩ := Finset.exists_min_image Mix1 excess hMix1_ne
          obtain ⟨hγMix, hγwB⟩ := Finset.mem_filter.mp hγMix1
          obtain ⟨hγ_supp, hγ_mix⟩ := Finset.mem_filter.mp hγMix
          have hexcess0 : excess γ = 0 := by
            by_contra hne0
            obtain ⟨a₁, ha₁, ha₁_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
            have hαa₁ : 0 < α a₁ := (Finset.mem_filter.mp ha₁).2
            have hlt_a₁ : α a₁ < γ a₁ := by omega
            obtain ⟨a₂, ha₂, hγ'⟩ := hshared γ hγ_supp α hα a₁ (by omega) hαa₁ a₁ hlt_a₁
            set γ' := γ - Finsupp.single a₁ (1 : ℕ) + Finsupp.single a₂ (1 : ℕ)
            have hαa₂ : 0 < α a₂ := by omega
            have hβa₁ : β a₁ = 0 := (hdisj a₁).resolve_left (by omega)
            have hβa₂ : β a₂ = 0 := (hdisj a₂).resolve_left (by omega)
            have ha₁₂ : a₁ ≠ a₂ := fun h => by
              subst h
              omega
            have hwB_γ' : wB γ' = 1 := by
              rw [← hγwB]
              refine Finset.sum_congr rfl fun k hk => ?_
              have hβk : 0 < β k := (Finset.mem_filter.mp hk).2
              have h1 : ¬ a₁ = k := fun h => by
                rw [h] at hβa₁
                omega
              have h2 : ¬ a₂ = k := fun h => by
                rw [h] at hβa₂
                omega
              simp [γ', h1, h2]
            have hwB_γ'_pos : 0 < wB γ' := by
              rw [hwB_γ']
              omega
            have hγ'Mix1 : γ' ∈ Mix1 :=
              Finset.mem_filter.mpr ⟨hstep_Mix hγ_mix.subset_union hαa₂ hγ' hwB_γ'_pos, hwB_γ'⟩
            have hexcess_lt : excess γ' < excess γ := by
              have h1 : excess γ' + 1 = excess γ := by
                refine finset_sum_dec_at (a := a₁) ha₁ (by omega) ?_ ?_
                · have ha₂₁ : ¬ a₂ = a₁ := Ne.symm ha₁₂
                  simp only [γ', add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
                    ↓reduceIte, Ne.symm ha₂₁, add_zero]
                  omega
                · intro k _ hka₁
                  by_cases h2 : k = a₂
                  · rcases h2 with rfl
                    simp only [γ', add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
                      hka₁, ↓reduceIte, Nat.sub_zero]
                    omega
                  · simp [γ', hka₁, h2]
              omega
            have hle := hγmin γ' hγ'Mix1
            omega
          -- Step 3: conclude `γ = α - e_{a₀} + e_{b₀}` and transfer the exchange to coordinate `i`.
          obtain ⟨b₀, hβb₀, hγb₀⟩ := hγ_mix.exists_right
          have hαb₀ : α b₀ = 0 := (hdisj b₀).resolve_right (by omega)
          have hγ_le_α : ∀ k : σ, 0 < α k → γ k ≤ α k := fun k hαk => by
            have hk : k ∈ Finset.univ.filter (fun k => 0 < α k) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ k, hαk⟩
            have hterm0 := (Finset.sum_eq_zero_iff.mp hexcess0) k hk
            omega
          have hγ_on_B : ∀ k : σ, 0 < β k → γ k = if k = b₀ then 1 else 0 := fun k hβk => by
            by_cases hkb : k = b₀
            · rcases hkb with rfl
              have hle : γ k ≤ wB γ := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hβb₀⟩)
              simp only [↓reduceIte]
              omega
            · simp only [hkb, ↓reduceIte]
              have hsub : ({b₀, k} : Finset σ) ⊆ Finset.univ.filter (fun m => 0 < β m) := by
                intro m hm
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
              have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun m => γ m)
                (fun _ _ _ => Nat.zero_le _)
              rw [Finset.sum_pair (Ne.symm hkb)] at hpair
              change γ b₀ + γ k ≤ wB γ at hpair
              omega
          have hsumA_α : ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), α k = d + 3 := by
            have htot : ∑ k : σ, α k = d + 3 :=
              (finsupp_weight_one_eq_sum α).symm.trans
                (hP.isHomogeneous (MvPolynomial.mem_support_iff.mp hα))
            rw [← htot, Finset.sum_subset (Finset.subset_univ _)]
            intro k _ hk
            have : ¬ 0 < α k := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
            omega
          have hsumA_γ : ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), γ k = d + 2 := by
            have htot : ∑ k : σ, γ k = d + 3 :=
              (finsupp_weight_one_eq_sum γ).symm.trans
                (hP.isHomogeneous (MvPolynomial.mem_support_iff.mp hγ_supp))
            have hdisjF : Disjoint (Finset.univ.filter (fun k => 0 < α k))
                (Finset.univ.filter (fun k => 0 < β k)) := by
              rw [Finset.disjoint_left]
              intro k hkA hkB
              have h1 := (Finset.mem_filter.mp hkA).2
              have h2 := (Finset.mem_filter.mp hkB).2
              rcases hdisj k with h0 | h0 <;> omega
            have hunion : ∑ k ∈ Finset.univ.filter (fun k => 0 < α k) ∪
                Finset.univ.filter (fun k => 0 < β k), γ k = d + 3 := by
              rw [← htot, Finset.sum_subset (Finset.subset_univ _)]
              intro k _ hk
              by_contra hne0
              apply hk
              rw [Finset.mem_union]
              rcases hγ_mix.subset_union k (Nat.pos_of_ne_zero hne0) with h1 | h2
              · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩)
              · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h2⟩)
            rw [Finset.sum_union hdisjF] at hunion
            change (∑ k ∈ Finset.univ.filter (fun k => 0 < α k), γ k) + wB γ = d + 3 at hunion
            omega
          have hdiff_sum : ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), (α k - γ k) = 1 := by
            have hadd : (∑ k ∈ Finset.univ.filter (fun k => 0 < α k), (α k - γ k)) +
                ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), γ k =
                ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), α k := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k hk =>
                Nat.sub_add_cancel (hγ_le_α k (Finset.mem_filter.mp hk).2)
            omega
          obtain ⟨a₀, ha₀, ha₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
            ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), (α k - γ k) ≠ 0)
          have hγ_eq : γ = α - Finsupp.single a₀ (1 : ℕ) + Finsupp.single b₀ (1 : ℕ) := by
            ext k
            simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_apply]
            by_cases hαk : 0 < α k
            · have hb₀k : ¬ b₀ = k := fun h => by
                rw [← h] at hαk
                omega
              simp only [Ne.symm hb₀k, ↓reduceIte, add_zero]
              have hkF : k ∈ Finset.univ.filter (fun m => 0 < α m) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ k, hαk⟩
              by_cases hka₀ : k = a₀
              · subst hka₀
                have hle : α k - γ k ≤ 1 := by
                  rw [← hdiff_sum]
                  exact Finset.single_le_sum (f := fun m => α m - γ m)
                    (fun _ _ => Nat.zero_le _) hkF
                have hle2 := hγ_le_α k hαk
                simp only [↓reduceIte]
                omega
              · have ha₀k : ¬ a₀ = k := Ne.symm hka₀
                have hpair : (α a₀ - γ a₀) + (α k - γ k) ≤ 1 := by
                  rw [← hdiff_sum]
                  have hsub : ({a₀, k} : Finset σ) ⊆ Finset.univ.filter (fun m => 0 < α m) := by
                    intro m hm
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with rfl | rfl <;> assumption
                  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun m => α m - γ m)
                    (fun _ _ _ => Nat.zero_le _)
                  rw [Finset.sum_pair ha₀k] at hs
                  exact hs
                have hle2 := hγ_le_α k hαk
                simp only [Ne.symm ha₀k, ↓reduceIte, Nat.sub_zero]
                omega
            · have hαk0 : α k = 0 := by omega
              have ha₀k : ¬ a₀ = k := fun h => by
                have := (Finset.mem_filter.mp ha₀).2
                rw [h] at this
                omega
              simp only [hαk0, Ne.symm ha₀k, ↓reduceIte, Nat.sub_zero, zero_add]
              by_cases hβk : 0 < β k
              · rw [hγ_on_B k hβk]
              · have hb₀k : ¬ b₀ = k := fun h => by
                  rw [← h] at hβk
                  exact hβk hβb₀
                simp only [Ne.symm hb₀k, ↓reduceIte]
                by_contra hne
                rcases hγ_mix.subset_union k (Nat.pos_of_ne_zero hne) with h1 | h2 <;> omega
          by_cases ha₀i : a₀ = i
          · refine ⟨b₀, by omega, ?_⟩
            rw [← ha₀i, ← hγ_eq]
            exact hγ_supp
          · have hαi : 0 < α i := by omega
            have hβi : β i = 0 := (hdisj i).resolve_left (by omega)
            have hγi : γ i = α i := by
              rw [hγ_eq]
              have h1 : ¬ a₀ = i := ha₀i
              have h2 : ¬ b₀ = i := fun h => by
                rw [← h] at hβi
                omega
              simp [h1, h2]
            obtain ⟨b₁, hb₁, hδ⟩ := hshared γ hγ_supp β hβ b₀ hγb₀ hβb₀ i (by omega)
            have hβb₁ : 0 < β b₁ := by omega
            have hαb₁ : α b₁ = 0 := (hdisj b₁).resolve_right (by omega)
            set δ := γ - Finsupp.single i (1 : ℕ) + Finsupp.single b₁ (1 : ℕ)
            have hsumA_δ : ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), δ k = d + 1 := by
              have hb₁_not : b₁ ∉ Finset.univ.filter (fun k => 0 < α k) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                omega
              have hdec := finsupp_sum_filter_exchange (Finset.univ.filter (fun k => 0 < α k))
                (γ := γ) (a := i) (b := b₁)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hαi⟩) (by omega : 0 < γ i) hb₁_not
              change ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), δ k = _ at hdec
              omega
            obtain ⟨a₂, ha₂, hδa₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
              ∑ k ∈ Finset.univ.filter (fun k => 0 < α k), δ k ≠ 0)
            have hδi : δ i < α i := by
              have hb₁i : ¬ b₁ = i := fun h => by
                rw [h] at hβb₁
                omega
              simp only [δ, add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
                ↓reduceIte, Ne.symm hb₁i, add_zero]
              omega
            obtain ⟨j, hj, hfinal⟩ := hshared α hα δ hδ a₂
              (Finset.mem_filter.mp ha₂).2 (Nat.pos_of_ne_zero hδa₂) i hδi
            have hj_mem : j = b₀ ∨ j = b₁ := by
              by_contra hneither
              push Not at hneither
              have hδj_le : δ j ≤ α j := by
                simp only [δ, hγ_eq, add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
                  hneither.2, hneither.1, ↓reduceIte, add_zero]
                omega
              omega
            refine ⟨j, ?_, hfinal⟩
            rcases hj_mem with rfl | rfl <;> omega

/-- **Brändén–Huh Theorem 2.30 (Lorentzian ↔ Strongly Log-Concave)**. -/
theorem isLorentzian_iff_isStronglyLogConcave {d : ℕ} {P : MvPolynomial σ ℝ} :
    IsLorentzian d P ↔ IsStronglyLogConcave d P :=
  ⟨isLorentzian_imp_isStronglyLogConcave, isStronglyLogConcave_imp_isLorentzian⟩

end ReverseEquivalence

/-! ### Coefficientwise Limit Closure of `IsLorentzian` -/

section LimitClosure

variable {σ : Type*} [Fintype σ]

private noncomputable def degFinset (σ : Type*) [Fintype σ] [DecidableEq σ] (d : ℕ) :
    Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun _ : σ => Finset.range (d + 1)).image Finsupp.equivFunOnFinite.symm

private lemma mem_degFinset_of_sum_le [DecidableEq σ]
    {d : ℕ} {α : σ →₀ ℕ} (hα : (∑ i : σ, α i) ≤ d) :
    α ∈ degFinset σ d := by
  unfold degFinset
  rw [Finset.mem_image]
  refine ⟨Finsupp.equivFunOnFinite α, ?_, Finsupp.equivFunOnFinite.symm_apply_apply α⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have hle : α i ≤ ∑ j : σ, α j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change α i < d + 1
  omega

private lemma eval_eq_sum_degFinset [DecidableEq σ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous d) (x : σ → ℝ) :
    MvPolynomial.eval x P =
      ∑ α ∈ degFinset σ d, P.coeff α * ∏ i : σ, (x i) ^ (α i) := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_subset ?_ ?_
  · intro α hα
    have hdeg : ∑ i : σ, α i = d :=
      (finsupp_weight_one_eq_sum α).symm.trans (hP (MvPolynomial.mem_support_iff.mp hα))
    exact mem_degFinset_of_sum_le hdeg.le
  · intro α _ hα
    rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]

/-- Coefficientwise limit closure of `IsLorentzian d`. -/
theorem isLorentzian_of_tendsto
    {d : ℕ} {seq : ℕ → MvPolynomial σ ℝ} {P : MvPolynomial σ ℝ}
    (hdegP : P.IsHomogeneous d) (hseq : ∀ k, IsLorentzian d (seq k))
    (hlim : ∀ α : σ →₀ ℕ,
      Filter.Tendsto (fun k => (seq k).coeff α) Filter.atTop (nhds (P.coeff α))) :
    IsLorentzian d P := by
  classical
  rw [isLorentzian_iff_isStronglyLogConcave]
  have hnnP : ∀ α, 0 ≤ P.coeff α := fun α =>
    ge_of_tendsto' (hlim α) fun k => (hseq k).coeff_nonneg α
  refine ⟨hdegP, hnnP, fun α => ?_⟩
  by_cases h0 : iterPDeriv α P = 0
  · exact Or.inl h0
  · right
    have hle : (∑ i : σ, α i) ≤ d := by
      by_contra hgt
      exact h0 (iterPDeriv_eq_zero_of_lt hdegP (by omega))
    have hlim_iter : ∀ β : σ →₀ ℕ,
        Filter.Tendsto (fun k => (iterPDeriv α (seq k)).coeff β) Filter.atTop
          (nhds ((iterPDeriv α P).coeff β)) := fun β => by
      simp_rw [coeff_iterPDeriv]
      exact (hlim (β + α)).mul_const _
    have hlim_eval : ∀ x : σ → ℝ,
        Filter.Tendsto (fun k => MvPolynomial.eval x (iterPDeriv α (seq k))) Filter.atTop
          (nhds (MvPolynomial.eval x (iterPDeriv α P))) := fun x => by
      have hdeg_iter := isHomogeneous_iterPDeriv hdegP α hle
      have heq_seq : ∀ k, MvPolynomial.eval x (iterPDeriv α (seq k)) =
          ∑ β ∈ degFinset σ (d - ∑ i : σ, α i),
            (iterPDeriv α (seq k)).coeff β * ∏ i : σ, (x i) ^ (β i) := fun k =>
        eval_eq_sum_degFinset (isHomogeneous_iterPDeriv (hseq k).isHomogeneous α hle) x
      rw [eval_eq_sum_degFinset hdeg_iter x]
      simp_rw [heq_seq]
      exact tendsto_finsetSum _ fun β _ => (hlim_iter β).mul_const _
    refine ⟨convex_posOrthant σ, fun x hx y hy a b ha hb hab => ?_⟩
    have hpos_x : 0 < MvPolynomial.eval x (iterPDeriv α P) :=
      eval_pos_of_nonneg_ne_zero (isNonnegCoeff_iterPDeriv hnnP α) h0 hx
    have hpos_y : 0 < MvPolynomial.eval y (iterPDeriv α P) :=
      eval_pos_of_nonneg_ne_zero (isNonnegCoeff_iterPDeriv hnnP α) h0 hy
    have hmid_orth : a • x + b • y ∈ posOrthant σ := convex_posOrthant σ hx hy ha hb hab
    have hpos_m : 0 < MvPolynomial.eval (a • x + b • y) (iterPDeriv α P) :=
      eval_pos_of_nonneg_ne_zero (isNonnegCoeff_iterPDeriv hnnP α) h0 hmid_orth
    have hlog_x := (hlim_eval x).log hpos_x.ne'
    have hlog_y := (hlim_eval y).log hpos_y.ne'
    have hlog_m := (hlim_eval (a • x + b • y)).log hpos_m.ne'
    have hne_ev : ∀ᶠ k in Filter.atTop, iterPDeriv α (seq k) ≠ 0 := by
      filter_upwards [(hlim_eval x).eventually (lt_mem_nhds hpos_x)] with k hk hzero
      rw [hzero, map_zero] at hk
      exact lt_irrefl 0 hk
    have hineq_ev : ∀ᶠ k in Filter.atTop,
        a * Real.log (MvPolynomial.eval x (iterPDeriv α (seq k))) +
          b * Real.log (MvPolynomial.eval y (iterPDeriv α (seq k))) ≤
        Real.log (MvPolynomial.eval (a • x + b • y) (iterPDeriv α (seq k))) := by
      filter_upwards [hne_ev] with k hk
      have hslc := (isLorentzian_iff_isStronglyLogConcave.mp (hseq k)).concaveOn_log_iterPDeriv α
      have hck := hslc.resolve_left hk
      simpa only [smul_eq_mul] using hck.2 hx hy ha hb hab
    simpa only [smul_eq_mul] using
      le_of_tendsto_of_tendsto ((hlog_x.const_mul a).add (hlog_y.const_mul b)) hlog_m hineq_ev

end LimitClosure

end Cslib.Lorentzian
