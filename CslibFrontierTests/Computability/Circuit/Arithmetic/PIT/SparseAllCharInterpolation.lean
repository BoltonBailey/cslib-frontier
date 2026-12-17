/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.SparseGenerator
import CslibFrontier.Computability.Circuit.Arithmetic.PIT.Sparse
import CslibFrontier.Computability.Circuit.Arithmetic.PIT.SparseAllCharInterpolation -- shake: keep
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for All-Characteristic Sparse Multivariate Polynomial Interpolation and PIT

Strict `module`, ordinary-`import` checks and concrete non-vacuity / boundary witnesses across
`ZMod 2`, `ZMod 5`, `ZMod 67`, and `ℚ` for
`CslibFrontier.Computability.Circuit.Arithmetic.PIT.SparseAllCharInterpolation`.
-/

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.PIT.SparseAllCharInterpolation

open Cslib.Circuits.Arithmetic Cslib.Circuits.Arithmetic.SparseAllCharInterp MvPolynomial

/-! ### 1. Concrete computable sanity checks -/

/-- Concrete base-`3` Kronecker weight, modular Klivans–Spielman weight, probe weight, and node
bound checks. -/
example :
    kroneckerWeight (n := 3) 3 ⟨2, by decide⟩ = 9 ∧
    ksWeight (n := 3) 3 7 ⟨2, by decide⟩ = 2 ∧
    probeWeight (n := 3) 3 (ksWeight 3 7) ⟨1, by decide⟩ ⟨1, by decide⟩ = 13 ∧
    sparseInterpNodeBound 1 1 1 = 66 := by
  decide

/-! ### 2. Characteristic-`2` (`ZMod 2`) Frobenius-vanishing witness & exact recovery -/

/-- `f₂(x₀, x₁) = x₀² x₁ + x₀ x₁²` over `ZMod 2` vanishes identically on `(ZMod 2)²`, yet is
nonzero and recovered by Kronecker unpacking and Klivans–Spielman probing (`q = 7`). -/
example :
    let f₂ : MvPolynomial (Fin 2) (ZMod 2) := X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2
    (∀ x : Fin 2 → ZMod 2, MvPolynomial.eval x f₂ = 0) ∧
    f₂ ≠ 0 ∧
    kroneckerUnpack 3 2 (kroneckerSubst 3 f₂) = f₂ ∧
    reconstructFromProbedPolys 3 7 (ksUnivarSubst 4 7 f₂)
      (fun k => probeUnivarSubst 3 4 7 k f₂) = f₂ := by
  intro f₂
  set m₂₁ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  set m₁₂ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
  have heval0 : ∀ x : Fin 2 → ZMod 2, MvPolynomial.eval x f₂ = 0 := fun x => by
    simp only [f₂, map_add, map_mul, map_pow, eval_X]
    exact (by decide : ∀ a b : ZMod 2, a ^ 2 * b + a * b ^ 2 = 0) (x 0) (x 1)
  have hmon : f₂ = monomial m₂₁ 1 + monomial m₁₂ 1 := by
    have hX2 (i : Fin 2) : (X i : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 =
        monomial (Finsupp.single i 2) 1 := by
      change (monomial (Finsupp.single i 1) (1 : ZMod 2)) ^ 2 = _
      rw [monomial_pow, one_pow, Finsupp.smul_single', mul_one]
    dsimp only [f₂, m₂₁, m₁₂]
    rw [hX2 0, hX2 1]
    change monomial (Finsupp.single 0 2) 1 * monomial (Finsupp.single 1 1) 1 +
      monomial (Finsupp.single 0 1) 1 * monomial (Finsupp.single 1 2) 1 = _
    rw [monomial_mul_monomial, monomial_mul_monomial, mul_one]
  have hne0 : f₂ ≠ 0 := fun h0 => by
    have hm_ne : m₁₂ ≠ m₂₁ := fun h => by
      have h' := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
      simp [m₁₂, m₂₁] at h'
    have hc : f₂.coeff m₂₁ = 1 := by
      rw [hmon, ← lcoeff_apply, map_add, lcoeff_apply, lcoeff_apply, coeff_monomial,
        coeff_monomial, ite_eq_left rfl, ite_eq_right hm_ne.symm, add_zero]
    rw [h0, ← lcoeff_apply, map_zero] at hc
    exact one_ne_zero hc.symm
  have hsub : f₂.support ⊆ {m₂₁, m₁₂} := by
    rw [hmon]
    refine support_add.trans (Finset.union_subset ?_ ?_)
    · exact support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp))
    · exact support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp))
  have hdeg3 : f₂.totalDegree ≤ 3 := by
    refine Finset.sup_le fun s hs => ?_
    rcases Finset.mem_insert.mp (hsub hs) with rfl | h2
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    · rw [Finset.mem_singleton.mp h2,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have hind3 : ∀ i : Fin 2, f₂.degreeOf i < 3 := fun i => by
    rw [degreeOf_eq_sup]
    refine Nat.lt_succ_of_le (Finset.sup_le fun s hs => ?_)
    rcases Finset.mem_insert.mp (hsub hs) with rfl | h2
    · fin_cases i <;> simp [m₂₁]
    · rw [Finset.mem_singleton.mp h2]
      fin_cases i <;> simp [m₁₂]
  have hinj7 : Set.InjOn (ksCode (n := 2) 4 7) (f₂.support : Set (Fin 2 →₀ ℕ)) := by
    refine Set.InjOn.mono hsub fun a ha b hb heq => ?_
    have hc1 : ksCode 4 7 m₂₁ = 6 := by simp [ksCode, ksWeight, Fin.sum_univ_two, m₂₁]
    have hc2 : ksCode 4 7 m₁₂ = 9 := by simp [ksCode, ksWeight, Fin.sum_univ_two, m₁₂]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · rw [hc1, hc2] at heq
      exact absurd heq (by decide)
    · rw [hc2, hc1] at heq
      exact absurd heq (by decide)
    · rfl
  exact ⟨heval0, hne0, kroneckerUnpack_kroneckerSubst (by decide) hind3,
    reconstructFromProbedPolys_eq_self (by decide) hdeg3 hinj7⟩

/-- `f₂(x₀, x₁) = x₀² x₁ + x₀ x₁²` over `ZMod 2` is recovered with exact coefficients and a
hitting point in `Q` via `exists_galoisField_blackBoxSparseInterpolate_zmod`. -/
example :
    let f₂ : MvPolynomial (Fin 2) (ZMod 2) := X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2
    ∃ (Q : Finset (Fin 2 → GaloisField 2 (sparseInterpExtDeg 2 2 3 2)))
      (interp :
        ((Fin 2 → GaloisField 2 (sparseInterpExtDeg 2 2 3 2)) →
          GaloisField 2 (sparseInterpExtDeg 2 2 3 2)) →
          MvPolynomial (Fin 2) (ZMod 2)),
      Q.card ≤ sparseInterpQueryBound 2 3 2 ∧
      interp (fun x => MvPolynomial.aeval x f₂) = f₂ ∧
      (interp (fun x => MvPolynomial.aeval x f₂)).coeff
        (Finsupp.single 0 2 + Finsupp.single 1 1) = 1 ∧
      (interp (fun x => MvPolynomial.aeval x f₂)).coeff 0 = 0 ∧
      ∃ x ∈ Q, MvPolynomial.aeval x f₂ ≠ 0 := by
  intro f₂
  set m₂₁ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  set m₁₂ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
  have hmon : f₂ = monomial m₂₁ 1 + monomial m₁₂ 1 := by
    have hX2 (i : Fin 2) : (X i : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 =
        monomial (Finsupp.single i 2) 1 := by
      change (monomial (Finsupp.single i 1) (1 : ZMod 2)) ^ 2 = _
      rw [monomial_pow, one_pow, Finsupp.smul_single', mul_one]
    dsimp only [f₂, m₂₁, m₁₂]
    rw [hX2 0, hX2 1]
    change monomial (Finsupp.single 0 2) 1 * monomial (Finsupp.single 1 1) 1 +
      monomial (Finsupp.single 0 1) 1 * monomial (Finsupp.single 1 2) 1 = _
    rw [monomial_mul_monomial, monomial_mul_monomial, mul_one]
  have hne0 (a b : Fin 2 →₀ ℕ) (h : a 0 ≠ b 0) : a ≠ b := fun he => h (congrArg (· 0) he)
  have hc₂₁ : f₂.coeff m₂₁ = 1 := by
    rw [hmon, ← lcoeff_apply, map_add, lcoeff_apply, lcoeff_apply, coeff_monomial,
      coeff_monomial, ite_eq_left rfl, ite_eq_right (hne0 _ _ (by simp [m₁₂, m₂₁])), add_zero]
  have hc0 : f₂.coeff 0 = 0 := by
    rw [hmon, ← lcoeff_apply, map_add, lcoeff_apply, lcoeff_apply, coeff_monomial, coeff_monomial,
      ite_eq_right (hne0 _ _ (by simp [m₂₁])), ite_eq_right (hne0 _ _ (by simp [m₁₂])), add_zero]
  have hsub : f₂.support ⊆ {m₂₁, m₁₂} := by
    rw [hmon]
    refine support_add.trans (Finset.union_subset ?_ ?_)
    · exact support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp))
    · exact support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp))
  have hsp2 : f₂.support.card ≤ 2 :=
    (Finset.card_le_card hsub).trans ((Finset.card_insert_le m₂₁ {m₁₂}).trans (by simp))
  have hdeg3 : f₂.totalDegree ≤ 3 := by
    refine Finset.sup_le fun s hs => ?_
    rcases Finset.mem_insert.mp (hsub hs) with rfl | h2
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    · rw [Finset.mem_singleton.mp h2,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  obtain ⟨Q, interp, hQcard, _, hspec⟩ := exists_galoisField_blackBoxSparseInterpolate_zmod 2 2 3 2
  obtain ⟨hrec, hcoeff, hpit⟩ := hspec f₂ hdeg3 hsp2
  have hexQ : ∃ x ∈ Q, MvPolynomial.aeval x f₂ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hf0 := hpit.mp hall
    rw [hf0, ← lcoeff_apply, map_zero] at hc₂₁
    exact one_ne_zero hc₂₁.symm
  exact ⟨Q, interp, hQcard, hrec, (hcoeff m₂₁).trans hc₂₁, (hcoeff 0).trans hc0, hexQ⟩

/-! ### 3. Characteristic-`5` (`ZMod 5`) primitive-root Ben-Or–Tiwari & Fermat witnesses -/

/-- Over `ZMod 5`, `3 x₀ + 4 x₁` is recovered directly via primitive root `2` and satisfies
`exists_zmod_unit_unique_sparse_recovery`. -/
example :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let f₅ : MvPolynomial (Fin 2) (ZMod 5) := C 3 * X 0 + C 4 * X 1
    vandermondeInterpolate {Finsupp.single 0 1, Finsupp.single 1 1}
      (kroneckerGenerator (n := 2) (2 : ZMod 5) 2)
      (fun j => MvPolynomial.eval
        (powerQueryPoint (kroneckerGenerator (n := 2) (2 : ZMod 5) 2) j) f₅) = f₅ ∧
    (∃ ζ : (ZMod 5)ˣ, ∀ g : MvPolynomial (Fin 2) (ZMod 5),
      g.support.card ≤ 2 → (∀ i, g.degreeOf i ≤ 1) →
      (∀ j < 4,
        MvPolynomial.eval
          (powerQueryPoint (kroneckerGenerator (n := 2) (ζ : ZMod 5) 2) j) f₅ =
        MvPolynomial.eval
          (powerQueryPoint (kroneckerGenerator (n := 2) (ζ : ZMod 5) 2) j) g) →
      f₅ = g) := by
  intro _ f₅
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmon : f₅ = monomial (Finsupp.single 0 1) 3 + monomial (Finsupp.single 1 1) 4 := by
    change C (3 : ZMod 5) * monomial (Finsupp.single 0 1) 1 +
      C (4 : ZMod 5) * monomial (Finsupp.single 1 1) 1 = _
    rw [C_mul_monomial, C_mul_monomial, mul_one, mul_one]
  have hsupp : f₅.support ⊆ {Finsupp.single 0 1, Finsupp.single 1 1} := by
    rw [hmon]
    refine support_add.trans (Finset.union_subset ?_ ?_)
    · exact support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp))
    · exact support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp))
  have hcard : f₅.support.card ≤ 2 :=
    (Finset.card_le_card hsupp).trans ((Finset.card_insert_le _ _).trans (by simp))
  have hdeg : ∀ i : Fin 2, f₅.degreeOf i ≤ 1 := fun i => by
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun s hs => ?_
    rcases Finset.mem_insert.mp (hsupp hs) with rfl | h2
    · fin_cases i <;> simp
    · rw [Finset.mem_singleton.mp h2]
      fin_cases i <;> simp
  have hinj : Set.InjOn (monomialEval (kroneckerGenerator (n := 2) (2 : ZMod 5) 2))
      (({Finsupp.single 0 1, Finsupp.single 1 1} : Finset (Fin 2 →₀ ℕ)) : Set (Fin 2 →₀ ℕ)) := by
    have hv0 : monomialEval (kroneckerGenerator (n := 2) (2 : ZMod 5) 2)
        (Finsupp.single 0 1) = 2 := by
      rw [monomialEval_kroneckerGenerator,
        show kroneckerCode 2 (Finsupp.single (0 : Fin 2) 1) = 1 by
          simp [kroneckerCode, Fin.sum_univ_two], pow_one]
    have hv1 : monomialEval (kroneckerGenerator (n := 2) (2 : ZMod 5) 2)
        (Finsupp.single 1 1) = 4 := by
      rw [monomialEval_kroneckerGenerator,
        show kroneckerCode 2 (Finsupp.single (1 : Fin 2) 1) = 2 by
          simp [kroneckerCode, Fin.sum_univ_two]]
      ring
    intro a ha b hb heq
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · rw [hv0, hv1] at heq
      have hval := congrArg ZMod.val heq
      change 2 = 4 at hval
      omega
    · rw [hv1, hv0] at heq
      have hval := congrArg ZMod.val heq
      change 4 = 2 at hval
      omega
    · rfl
  obtain ⟨ζ, hζ⟩ := exists_zmod_unit_unique_sparse_recovery (p := 5) (n := 2) (d := 1) (s := 2)
    (by decide)
  exact ⟨vandermondeInterpolate_eq_self hinj hsupp,
    ⟨ζ, fun g hg_sp hg_deg heval => hζ hcard hg_sp hdeg hg_deg heval⟩⟩

/-- `2 x₀⁵ x₁ + 3 x₀ x₁⁵` vanishes identically on `(ZMod 5)²` by Fermat's little theorem yet is
nonzero and recovered with exact coefficients `2` and `3` over `GaloisField 5`. -/
example :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let g₅ : MvPolynomial (Fin 2) (ZMod 5) := C 2 * X 0 ^ 5 * X 1 + C 3 * X 0 * X 1 ^ 5
    (∀ x : Fin 2 → ZMod 5, MvPolynomial.eval x g₅ = 0) ∧
    g₅ ≠ 0 ∧
    ∃ (Q : Finset (Fin 2 → GaloisField 5 (sparseInterpExtDeg 5 2 6 2)))
      (interp :
        ((Fin 2 → GaloisField 5 (sparseInterpExtDeg 5 2 6 2)) →
          GaloisField 5 (sparseInterpExtDeg 5 2 6 2)) →
          MvPolynomial (Fin 2) (ZMod 5)),
      interp (fun x => MvPolynomial.aeval x g₅) = g₅ ∧
      (interp (fun x => MvPolynomial.aeval x g₅)).coeff
        (Finsupp.single 0 5 + Finsupp.single 1 1) = 2 ∧
      (interp (fun x => MvPolynomial.aeval x g₅)).coeff
        (Finsupp.single 0 1 + Finsupp.single 1 5) = 3 := by
  intro _ g₅
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  set m₅₁ : Fin 2 →₀ ℕ := Finsupp.single 0 5 + Finsupp.single 1 1
  set m₁₅ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 5
  have heval0 : ∀ x : Fin 2 → ZMod 5, MvPolynomial.eval x g₅ = 0 := fun x => by
    simp only [g₅, map_add, map_mul, map_pow, eval_C, eval_X, ZMod.pow_card]
    calc (2 : ZMod 5) * x 0 * x 1 + 3 * x 0 * x 1
        = ((5 : ℕ) : ZMod 5) * (x 0 * x 1) := by push_cast; ring
      _ = 0 := by rw [CharP.cast_eq_zero (ZMod 5) 5, zero_mul]
  have hmon : g₅ = monomial m₅₁ 2 + monomial m₁₅ 3 := by
    have hX5 (i : Fin 2) : (X i : MvPolynomial (Fin 2) (ZMod 5)) ^ 5 =
        monomial (Finsupp.single i 5) 1 := by
      change (monomial (Finsupp.single i 1) (1 : ZMod 5)) ^ 5 = _
      rw [monomial_pow, one_pow, Finsupp.smul_single', mul_one]
    dsimp only [g₅, m₅₁, m₁₅]
    rw [hX5 0, hX5 1]
    change C (2 : ZMod 5) * monomial (Finsupp.single 0 5) 1 * monomial (Finsupp.single 1 1) 1 +
      C (3 : ZMod 5) * monomial (Finsupp.single 0 1) 1 * monomial (Finsupp.single 1 5) 1 = _
    rw [C_mul_monomial, C_mul_monomial, monomial_mul_monomial, monomial_mul_monomial]
    simp only [mul_one]
  have hm_ne : m₁₅ ≠ m₅₁ := fun h => by
    have h0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simp [m₁₅, m₅₁] at h0
  have hc₅₁ : g₅.coeff m₅₁ = 2 := by
    rw [hmon, ← lcoeff_apply, map_add, lcoeff_apply, lcoeff_apply, coeff_monomial,
      coeff_monomial, ite_eq_left rfl, ite_eq_right hm_ne.symm, add_zero]
  have hc₁₅ : g₅.coeff m₁₅ = 3 := by
    rw [hmon, ← lcoeff_apply, map_add, lcoeff_apply, lcoeff_apply, coeff_monomial,
      coeff_monomial, ite_eq_right hm_ne, ite_eq_left rfl, zero_add]
  have hne0 : g₅ ≠ 0 := fun h0 => by
    rw [h0, ← lcoeff_apply, map_zero] at hc₅₁
    have hval := congrArg ZMod.val hc₅₁
    change 0 = 2 at hval
    omega
  have hsub : g₅.support ⊆ {m₅₁, m₁₅} := by
    rw [hmon]
    refine support_add.trans (Finset.union_subset ?_ ?_)
    · exact support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp))
    · exact support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp))
  have hsp : g₅.support.card ≤ 2 :=
    (Finset.card_le_card hsub).trans ((Finset.card_insert_le m₅₁ {m₁₅}).trans (by simp))
  have hdeg : g₅.totalDegree ≤ 6 := by
    refine Finset.sup_le fun s hs => ?_
    rcases Finset.mem_insert.mp (hsub hs) with rfl | h2
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    · rw [Finset.mem_singleton.mp h2,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  obtain ⟨Q, interp, _, _, hspec⟩ := exists_galoisField_blackBoxSparseInterpolate_zmod 5 2 6 2
  obtain ⟨hrec, hcoeff, _⟩ := hspec g₅ hdeg hsp
  exact ⟨heval0, hne0, Q, interp, hrec, (hcoeff m₅₁).trans hc₅₁, (hcoeff m₁₅).trans hc₁₅⟩

/-! ### 4. Characteristic-`0` (`ℚ`) 3-variate witness, `2s - 1` tightness, Prony, and `ZMod 67` -/

/-- `3`-sparse rational polynomial `(3/2) x₀² x₂ - (5/7) x₁ x₂² + 4` in `3` variables recovered
with exact on-support and off-support coefficients. -/
example :
    let fQ : MvPolynomial (Fin 3) ℚ :=
      C (3 / 2 : ℚ) * X 0 ^ 2 * X 2 + C (-5 / 7 : ℚ) * X 1 * X 2 ^ 2 + C 4
    blackBoxSparseInterpolate (K := ℚ) (L := ℚ) 3 3 3 (Nat.cast : ℕ → ℚ)
      (fun x => MvPolynomial.eval x fQ) = fQ ∧
    (blackBoxSparseInterpolate (K := ℚ) (L := ℚ) 3 3 3 (Nat.cast : ℕ → ℚ)
      (fun x => MvPolynomial.aeval x fQ)).coeff
        (Finsupp.single 0 2 + Finsupp.single 2 1) = (3 / 2 : ℚ) ∧
    (blackBoxSparseInterpolate (K := ℚ) (L := ℚ) 3 3 3 (Nat.cast : ℕ → ℚ)
      (fun x => MvPolynomial.aeval x fQ)).coeff (Finsupp.single 0 1) = 0 := by
  intro fQ
  set mA : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 2 1
  set mB : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 2
  have hmon : fQ = (monomial mA (3 / 2 : ℚ) + monomial mB (-5 / 7 : ℚ)) + monomial 0 (4 : ℚ) := by
    have hX2 (i : Fin 3) : (X i : MvPolynomial (Fin 3) ℚ) ^ 2 =
        monomial (Finsupp.single i 2) 1 := by
      change (monomial (Finsupp.single i 1) (1 : ℚ)) ^ 2 = _
      rw [monomial_pow, one_pow, Finsupp.smul_single', mul_one]
    dsimp only [fQ, mA, mB]
    rw [hX2 0, hX2 2]
    change (C (3 / 2 : ℚ) * monomial (Finsupp.single 0 2) 1 * monomial (Finsupp.single 2 1) 1 +
      C (-5 / 7 : ℚ) * monomial (Finsupp.single 1 1) 1 * monomial (Finsupp.single 2 2) 1) +
      monomial 0 (4 : ℚ) = _
    rw [C_mul_monomial, C_mul_monomial, monomial_mul_monomial, monomial_mul_monomial]
    simp only [mul_one]
  have hsub : fQ.support ⊆ ({mA, mB, 0} : Finset (Fin 3 →₀ ℕ)) := by
    rw [hmon]
    refine support_add.trans
      (Finset.union_subset (support_add.trans (Finset.union_subset ?_ ?_)) ?_)
    · exact support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp))
    · exact support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp))
    · exact support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp))
  have hsp : fQ.support.card ≤ 3 :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le mA {mB, 0}).trans
        (Nat.add_le_add_right ((Finset.card_insert_le mB {0}).trans (by simp)) 1))
  have hdeg : fQ.totalDegree ≤ 3 := by
    refine Finset.sup_le fun s hs => ?_
    rcases Finset.mem_insert.mp (hsub hs) with rfl | hrest
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    · rcases Finset.mem_insert.mp hrest with rfl | h0
      · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
      · rw [Finset.mem_singleton.mp h0]
        simp
  have hne0 (a b : Fin 3 →₀ ℕ) (h : a 0 ≠ b 0) : a ≠ b := fun he => h (congrArg (· 0) he)
  have hcA : fQ.coeff mA = (3 / 2 : ℚ) := by
    rw [hmon, ← lcoeff_apply, map_add, map_add, lcoeff_apply, lcoeff_apply, lcoeff_apply,
      coeff_monomial, coeff_monomial, coeff_monomial, ite_eq_left rfl,
      ite_eq_right (hne0 _ _ (by simp [mA, mB])), ite_eq_right (hne0 _ _ (by simp [mA])),
      add_zero, add_zero]
  have hcOff : fQ.coeff (Finsupp.single 0 1) = 0 := by
    rw [hmon, ← lcoeff_apply, map_add, map_add, lcoeff_apply, lcoeff_apply, lcoeff_apply,
      coeff_monomial, coeff_monomial, coeff_monomial,
      ite_eq_right (hne0 _ _ (by simp [mA])), ite_eq_right (hne0 _ _ (by simp [mB])),
      ite_eq_right (hne0 _ _ (by simp)), add_zero, add_zero]
  have hrec := blackBoxSparseInterpolate_charZero_eq_self (n := 3) (d := 3) (s := 3) hdeg hsp
  have hrec_aeval :
      blackBoxSparseInterpolate (K := ℚ) (L := ℚ) 3 3 3 (Nat.cast : ℕ → ℚ)
        (fun x => MvPolynomial.aeval x fQ) = fQ := hrec
  exact ⟨hrec, by rw [hrec_aeval, hcA], by rw [hrec_aeval, hcOff]⟩

/-- Concrete `2s - 1` tightness at `s = 1`, `pronyLocator` witness (`5 x₀` with `ω 0 = 3`,
locator `X - 3`), and large-prime `ZMod 67` (`sparseInterpNodeBound 1 1 1 = 66 ≤ 67`) witness. -/
example :
    have : Fact (Nat.Prime 67) := ⟨by decide⟩
    let fQ : MvPolynomial (Fin 1) ℚ := C 5 * X 0
    let ωQ : Fin 1 → ℚ := fun _ => 3
    let f67 : MvPolynomial (Fin 1) (ZMod 67) := C 3 * X 0
    (∃ f₁ f₂ : MvPolynomial (Fin 3) ℚ,
      f₁ ≠ f₂ ∧ f₁.support.card ≤ 1 ∧ f₂.support.card ≤ 1 ∧
      ∀ j < 1,
        MvPolynomial.eval (powerQueryPoint (kroneckerGenerator (n := 3) (2 : ℚ) 2) j) f₁ =
          MvPolynomial.eval (powerQueryPoint (kroneckerGenerator (n := 3) (2 : ℚ) 2) j) f₂) ∧
    pronyLocator ωQ fQ = Polynomial.X - Polynomial.C (3 : ℚ) ∧
    (pronyLocator ωQ fQ).eval 3 = 0 ∧
    (∑ j ∈ Finset.range (fQ.support.card + 1),
      (pronyLocator ωQ fQ).coeff j * MvPolynomial.eval (powerQueryPoint ωQ (0 + j)) fQ) = 0 ∧
    blackBoxSparseInterpolate (K := ZMod 67) (L := ZMod 67) 1 1 1 (Nat.cast : ℕ → ZMod 67)
      (fun x => MvPolynomial.eval x f67) = f67 := by
  intro _ fQ ωQ f67
  have : Fact (Nat.Prime 67) := ⟨by decide⟩
  have hT_card : 2 * 1 ≤ ({Finsupp.single (0 : Fin 3) 1, Finsupp.single 1 1} :
      Finset (Fin 3 →₀ ℕ)).card := by
    rw [Finset.card_pair]
    intro h
    have h0 := congrArg (fun m : Fin 3 →₀ ℕ => m 0) h
    simp at h0
  obtain ⟨f₁, f₂, hne, _, _, hf₁s, hf₂s, heval1⟩ :=
    exists_ne_sparse_eval_powerQueryPoint_eq_lt
      (kroneckerGenerator (n := 3) (2 : ℚ) 2) le_rfl hT_card
  have hfQ_mon : fQ = monomial (Finsupp.single 0 1) (5 : ℚ) := by
    change C (5 : ℚ) * monomial (Finsupp.single 0 1) 1 = _
    rw [C_mul_monomial, mul_one]
  have hfQ_supp : fQ.support = {Finsupp.single (0 : Fin 1) 1} := by
    rw [hfQ_mon, support_monomial, ite_eq_right (by norm_num)]
  have hω_val : monomialEval ωQ (Finsupp.single (0 : Fin 1) 1) = 3 := by
    simp only [monomialEval, Finsupp.prod_single_index, pow_zero, pow_one, ωQ]
  have hprony : pronyLocator ωQ fQ = Polynomial.X - Polynomial.C (3 : ℚ) := by
    rw [pronyLocator, hfQ_supp, Finset.prod_singleton, hω_val]
  have heval : (pronyLocator ωQ fQ).eval 3 = 0 := by
    rw [hprony, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  have hf67_mon : f67 = monomial (Finsupp.single 0 1) (3 : ZMod 67) := by
    change C (3 : ZMod 67) * monomial (Finsupp.single 0 1) 1 = _
    rw [C_mul_monomial, mul_one]
  have hf67_sp : f67.support.card ≤ 1 := by
    rw [hf67_mon]
    exact (Finset.card_le_card support_monomial_subset).trans (by simp)
  have hf67_deg : f67.totalDegree ≤ 1 := by
    rw [hf67_mon]
    exact (totalDegree_monomial_le _ _).trans (by simp)
  have hbound : sparseInterpNodeBound 1 1 1 = 66 := by decide
  exact ⟨⟨f₁, f₂, hne, hf₁s, hf₂s, heval1⟩, hprony, heval, pronyLocator_hankel_eq_zero ωQ fQ 0,
    blackBoxSparseInterpolate_zmod_largePrime_eq_self (p := 67) (by omega) hf67_deg hf67_sp⟩

/-! ### 5. Computable sparse hitting-set generator, `PromiseP`, and `P` sparse PIT over `ℚ` -/

/-- Computable `genSparsePitHittingSet` reproduces `sparsePitQuerySet` over `ℚ`, runs in
polynomial time on unary `(n, d, s)`, satisfies its `poly(n, d, s)` size and `n = 0` bounds,
and hits a nonzero `3`-sparse rational polynomial. -/
example :
    let fQ : MvPolynomial (Fin 3) ℚ :=
      C (3 / 2 : ℚ) * X 0 ^ 2 * X 2 + C (-5 / 7 : ℚ) * X 1 * X 2 ^ 2 + C 4
    ((genSparsePitHittingSet 1 1 2).map (pointToVec ℚ 1)).toFinset =
      sparsePitQuerySet 1 1 2 (Nat.cast : ℕ → ℚ) ∧
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => genSparsePitHittingSet p.1 p.2.1 p.2.2)
      encSparseParams encNatPointList ∧
    (genSparsePitHittingSet 2 2 2).length ≤
      ksPrimeUpperBound 2 2 2 * (2 * ksPrimeUpperBound 2 2 2 + 1) ∧
    (∀ pt ∈ genSparsePitHittingSet 0 3 2, pt = []) ∧
    (∃ pt ∈ genSparsePitHittingSet 3 3 3, pt.length = 3 ∧
      MvPolynomial.eval (pointToVec ℚ 3 pt) fQ ≠ 0) := by
  intro fQ
  set mA : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 2 1
  set mB : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 2
  have hmon : fQ = (monomial mA (3 / 2 : ℚ) + monomial mB (-5 / 7 : ℚ)) + monomial 0 (4 : ℚ) := by
    have hX2 (i : Fin 3) : (X i : MvPolynomial (Fin 3) ℚ) ^ 2 =
        monomial (Finsupp.single i 2) 1 := by
      change (monomial (Finsupp.single i 1) (1 : ℚ)) ^ 2 = _
      rw [monomial_pow, one_pow, Finsupp.smul_single', mul_one]
    dsimp only [fQ, mA, mB]
    rw [hX2 0, hX2 2]
    change (C (3 / 2 : ℚ) * monomial (Finsupp.single 0 2) 1 * monomial (Finsupp.single 2 1) 1 +
      C (-5 / 7 : ℚ) * monomial (Finsupp.single 1 1) 1 * monomial (Finsupp.single 2 2) 1) +
      monomial 0 (4 : ℚ) = _
    rw [C_mul_monomial, C_mul_monomial, monomial_mul_monomial, monomial_mul_monomial]
    simp only [mul_one]
  have hsub : fQ.support ⊆ ({mA, mB, 0} : Finset (Fin 3 →₀ ℕ)) := by
    rw [hmon]
    refine support_add.trans
      (Finset.union_subset (support_add.trans (Finset.union_subset ?_ ?_)) ?_)
    · exact support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp))
    · exact support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp))
    · exact support_monomial_subset.trans (Finset.singleton_subset_iff.mpr (by simp))
  have hsp : fQ.support.card ≤ 3 :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le mA {mB, 0}).trans
        (Nat.add_le_add_right ((Finset.card_insert_le mB {0}).trans (by simp)) 1))
  have hdeg : fQ.totalDegree ≤ 3 := by
    refine Finset.sup_le fun s hs => ?_
    rcases Finset.mem_insert.mp (hsub hs) with rfl | hrest
    · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    · rcases Finset.mem_insert.mp hrest with rfl | h0
      · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
      · rw [Finset.mem_singleton.mp h0]
        simp
  have hne : fQ ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0 : ℚ))) h0
    norm_num [fQ] at hev
  exact ⟨toFinset_map_genSparsePitHittingSet ℚ 1 1 2,
    computableInPolyTime_genSparsePitHittingSet,
    length_genSparsePitHittingSet_le 2 2 2,
    fun _ hpt => List.length_eq_zero_iff.mp (length_eq_of_mem_genSparsePitHittingSet hpt),
    exists_mem_genSparsePitHittingSet_eval_ne_zero hdeg hsp hne⟩

/-- Two-sided witnesses for `SparseFormulaPITPromise`, `SparseFixedFormulaPITPromise`,
`SparseBoundedProductDepthCircuitPITPromise`, and unpromised `MonomialBoundedFormulaPIT` in
`Complexity.P`. -/
example :
    let F₀ : SPFormula ℚ 2 :=
      SPFormula.add ![1, -1, 1]
        ![SPFormula.mul ![SPFormula.add ![1, 1] ![.input 0, .input 1],
            SPFormula.add ![1, -1] ![.input 0, .input 1]],
          SPFormula.mul ![.input 0, .input 0],
          SPFormula.mul ![.input 1, .input 1]]
    let F₁ : SPFormula ℚ 2 :=
      SPFormula.add ![1, -1]
        ![SPFormula.mul ![.input 0, .input 0], SPFormula.mul ![.input 1, .input 1]]
    F₁.polynomial.support.card ≤ F₁.monomialBound ∧
    (∃ f, Turing.MultiTapeTM.ComputableInPolyTime f
        (Turing.MultiTapeTM.encProd encRatSPFormula Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBool ∧
      f (⟨2, F₀⟩, 2) = true ∧ f (⟨2, F₁⟩, 2) = false) ∧
    (∃ g, Turing.MultiTapeTM.ComputableInPolyTime g encRatSPFormula
        Turing.MultiTapeTM.encBool ∧
      g ⟨2, F₀⟩ = true ∧ g ⟨2, F₁⟩ = false) ∧
    (∃ h, Turing.MultiTapeTM.ComputableInPolyTime h
        (Turing.MultiTapeTM.encProd encRatSPCircuit Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBool ∧
      h (⟨2, F₀.toCircuit⟩, 2) = true ∧ h (⟨2, F₁.toCircuit⟩, 2) = false) ∧
    (∃ d, Turing.MultiTapeTM.ComputableInPolyTime d encRatSPFormula Turing.MultiTapeTM.encBool ∧
      d ⟨2, F₀⟩ = true ∧ d ⟨2, F₁⟩ = false ∧
      (⟨2, F₀⟩ : Σ n, SPFormula ℚ n) ∈ MonomialBoundedFormulaPIT 2 ∧
      (⟨2, F₁⟩ : Σ n, SPFormula ℚ n) ∉ MonomialBoundedFormulaPIT 2) := by
  intro F₀ F₁
  have hF0_poly : F₀.polynomial = 0 := by
    simp [F₀, SPFormula.add, SPFormula.mul, Fin.sum_univ_three, Fin.sum_univ_two, Fin.prod_univ_two]
    ring
  have hF1_ne : F₁.polynomial ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![1, 0]) h0
    simp [F₁, SPFormula.add, SPFormula.mul, Fin.sum_univ_two, Fin.prod_univ_two] at hev
  have hF1_sp : F₁.polynomial.support.card ≤ 2 := by
    refine F₁.card_support_polynomial_le_monomialBound.trans ?_
    simp [F₁, SPFormula.mul, SPFormula.monomialBound, Fin.sum_univ_two, Fin.prod_univ_two]
  have hF0_pd : F₀.productDepth ≤ 1 := by
    simp [F₀, SPFormula.mul, SPFormula.productDepth, Cslib.Circuits.Formula.depthWith,
      SigmaPiOp.mulCost, Fin.forall_fin_succ]
  have hF1_pd : F₁.productDepth ≤ 1 := by
    simp [F₁, SPFormula.mul, SPFormula.productDepth, Cslib.Circuits.Formula.depthWith,
      SigmaPiOp.mulCost]
  have hF0_mb : F₀.monomialBound ≤ F₀.nodeCount ^ 2 := by
    simp [F₀, SPFormula.add, SPFormula.mul, SPFormula.monomialBound,
      Cslib.Circuits.Formula.nodeCount, Fin.sum_univ_three, Fin.sum_univ_two, Fin.prod_univ_two]
  obtain ⟨f, hf, hf_yes, hf_no⟩ :=
    Cslib.Complexity.mem_PromiseP_iff.mp sparseFormulaPITPromise_mem_PromiseP
  obtain ⟨g, hg, hg_yes, hg_no⟩ :=
    Cslib.Complexity.mem_PromiseP_iff.mp (sparseFixedFormulaPITPromise_mem_PromiseP 2)
  obtain ⟨h, hh, hh_yes, hh_no⟩ :=
    Cslib.Complexity.mem_PromiseP_iff.mp (sparseBoundedProductDepthCircuitPITPromise_mem_PromiseP 1)
  obtain ⟨d, hd, hd_iff⟩ :=
    Cslib.Complexity.mem_P.mp (monomialBoundedFormulaPIT_mem_P 2)
  have hF0_mem : (⟨2, F₀⟩ : Σ n, SPFormula ℚ n) ∈ MonomialBoundedFormulaPIT 2 := ⟨hF0_mb, hF0_poly⟩
  have hF1_nmem : (⟨2, F₁⟩ : Σ n, SPFormula ℚ n) ∉ MonomialBoundedFormulaPIT 2 :=
    fun hmem => hF1_ne hmem.2
  refine ⟨F₁.card_support_polynomial_le_monomialBound,
    ⟨f, hf, hf_yes _ hF0_poly, hf_no _ ⟨hF1_sp, hF1_ne⟩⟩,
    ⟨g, hg, hg_yes _ hF0_poly, hg_no _ ⟨hF1_sp, hF1_ne⟩⟩,
    ⟨h, hh, hh_yes _ ⟨(SPCircuit.productDepth_toCircuit_le F₀).trans hF0_pd,
      by simp [hF0_poly]⟩,
      hh_no _ ⟨(SPCircuit.productDepth_toCircuit_le F₁).trans hF1_pd,
        by simp [hF1_sp], by simp [hF1_ne]⟩⟩,
    ⟨d, hd, (hd_iff _).mp hF0_mem,
      Bool.eq_false_iff.mpr (mt (hd_iff _).mpr hF1_nmem), hF0_mem, hF1_nmem⟩⟩

end CslibFrontierTests.Computability.Circuit.Arithmetic.PIT.SparseAllCharInterpolation
