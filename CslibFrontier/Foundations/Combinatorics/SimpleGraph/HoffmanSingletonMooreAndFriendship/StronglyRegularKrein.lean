/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.MooreBoundsAndStronglyRegular

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.StronglyRegularRationality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tier 2 Strongly Regular Graph Obstructions: Scott's Krein Inequalities

Pure-`ℚ`/`ℤ` (`assert_not_exists Real`) proof of Scott's (1973) Krein inequalities for strongly
regular graphs with square discriminant `srgDiscriminant k lam mu = d ^ 2`.

## Main results

* `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular.scott_krein_bounds`: when
  `srgDiscriminant k lam mu = d ^ 2`, the restricted integer eigenvalues
  `r = (λ - μ + d) / 2` and `s = (λ - μ - d) / 2` are exact integers and satisfy both Krein
  inequalities
  `(r + 1) * (k + r + 2 * r * s) ≤ (k + r) * (s + 1) ^ 2` and
  `(s + 1) * (k + s + 2 * r * s) ≤ (k + s) * (r + 1) ^ 2`.

## Implementation notes

* For any symmetric rational idempotent `E` (`Eᵀ = E`, `E * E = E`), the Hadamard-cube entry sum
  `∑ i, ∑ j, (E i j) ^ 3` equals `∑ a, ∑ b, ∑ c, (∑ i, E a i * E b i * E c i) ^ 2 ≥ 0`
  (`sum_cube_nonneg_of_symm_idem`).
* Applying this identity to the two Bose–Mesner primitive idempotents
  `E = (θ₁ - θ₂)⁻¹ • (A - θ₂ I - ((k - θ₂) / v) J)` for `(θ₁, θ₂) = (r, s)` and `(s, r)` yields
  both Krein inequalities without ever invoking real square roots or spectral diagonalization.

## References

* L. L. Scott Jr., *A condition on Higman's parameters* (1973).
* C. Godsil and G. Royle, *Algebraic Graph Theory* [GodsilRoyle2001].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.MooreAndFriendship

open scoped BigOperators Matrix

universe u

section KreinBounds

variable {V : Type u} [Fintype V]

/-- For every symmetric rational idempotent matrix `E`, the sum of entry cubes is a sum of squares
and hence nonnegative. -/
private theorem sum_cube_nonneg_of_symm_idem
    (E : Matrix V V ℚ) (hSymm : Eᵀ = E) (hIdem : E * E = E) :
    0 ≤ ∑ i : V, ∑ j : V, (E i j) ^ 3 := by
  have hstep (i j : V) : ∑ a : V, E a i * E a j = E i j := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
      congrFun (congrFun (by rw [hSymm, hIdem] : Eᵀ * E = E) i) j
  suffices ∑ i : V, ∑ j : V, (E i j) ^ 3 =
      ∑ p : V × V × V, (∑ i : V, E p.1 i * E p.2.1 i * E p.2.2 i) ^ 2 from
    this ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ i : V, ∑ j : V, (E i j) ^ 3
      = ∑ q : V × V, (E q.1 q.2) ^ 3 :=
          (Fintype.sum_prod_type fun q : V × V => (E q.1 q.2) ^ 3).symm
    _ = ∑ q : V × V, ∑ p : V × V × V,
          (E p.1 q.1 * E p.1 q.2) * (E p.2.1 q.1 * E p.2.1 q.2) *
            (E p.2.2 q.1 * E p.2.2 q.2) := Finset.sum_congr rfl fun q _ => by
        simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, hstep]
        ring
    _ = _ := Finset.sum_comm.trans <| Finset.sum_congr rfl fun p _ => by
        rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Row cube-sum of the unnormalized Bose–Mesner idempotent `X = A - θ₂ I - c J` for a `k`-regular
graph on `v` vertices. -/
private theorem srg_krein_row_cube_sum [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k : ℕ}
    (hcard : Fintype.card V = v) (hreg : G.IsRegularOfDegree k)
    (θ₂ c : ℚ) (u : V) :
    ∑ w : V,
        ((G.adjMatrix ℚ - θ₂ • 1 - c • (Matrix.of fun _ _ : V => (1 : ℚ))) u w) ^ 3 =
      (-θ₂ - c) ^ 3 + (k : ℚ) * (1 - c) ^ 3 + ((v : ℚ) - 1 - (k : ℚ)) * (-c) ^ 3 := by
  have hterm (w : V) :
      ((G.adjMatrix ℚ - θ₂ • 1 - c • (Matrix.of fun _ _ : V => (1 : ℚ))) u w) ^ 3 =
        (-c) ^ 3 + (if w = u then (-θ₂ - c) ^ 3 - (-c) ^ 3 else 0) +
          (if w ∈ G.neighborFinset u then (1 - c) ^ 3 - (-c) ^ 3 else 0) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      SimpleGraph.adjMatrix_apply, SimpleGraph.mem_neighborFinset, smul_eq_mul]
    by_cases hwu : w = u
    · subst hwu
      simp
    · by_cases hadj : G.Adj u w <;> simp [hwu, Ne.symm hwu, hadj]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter,
    G.card_neighborFinset_eq_degree, hreg u, nsmul_eq_mul]
  ring

private theorem srg_krein_poly_nonneg
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hv_pos : 1 ≤ v)
    (θ₁ θ₂ : ℚ) (hθ_ne : θ₁ ≠ θ₂)
    (hsum : θ₁ + θ₂ = (lam : ℚ) - (mu : ℚ))
    (hprod : θ₁ * θ₂ = (mu : ℚ) - (k : ℚ))
    (hvmu : ((k : ℚ) - θ₁) * ((k : ℚ) - θ₂) = (v : ℚ) * (mu : ℚ)) :
    0 ≤ (θ₁ - θ₂) * (k : ℚ) * ((k : ℚ) - θ₂) ^ 2 * (-θ₂ - 1) *
      (((k : ℚ) + θ₁) * (θ₂ + 1) ^ 2 - (θ₁ + 1) * ((k : ℚ) + θ₁ + 2 * θ₁ * θ₂)) := by
  classical
  have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff0 : θ₁ - θ₂ ≠ 0 := sub_ne_zero.mpr hθ_ne
  let A : Matrix V V ℚ := G.adjMatrix ℚ
  let J : Matrix V V ℚ := Matrix.of fun _ _ : V => (1 : ℚ)
  let c : ℚ := ((k : ℚ) - θ₂) / (v : ℚ)
  let X : Matrix V V ℚ := A - θ₂ • 1 - c • J
  let E : Matrix V V ℚ := (θ₁ - θ₂)⁻¹ • X
  have hESymm : Eᵀ = E := by
    simp only [E, X, A, J, Matrix.transpose_smul, Matrix.transpose_sub,
      SimpleGraph.transpose_adjMatrix, Matrix.transpose_one]
    rfl
  have hXX : X * X = (θ₁ - θ₂) • X := by
    simp only [X, A, J, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      MooreAndFriendship.adjMatrix_mul_ones hG.regular,
      MooreAndFriendship.ones_mul_adjMatrix hG.regular,
      MooreAndFriendship.ones_mul_ones hG.card_eq, hG.adjMatrix_sq_eq ℚ, one_mul, mul_one]
    ext u w
    dsimp only [c]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_one]
    field_simp [hv0]
    linear_combination
      (v : ℚ) * (G.adjMatrix ℚ u w * (-hsum) + (1 : Matrix V V ℚ) u w * hprod) - hvmu
  have hEIdem : E * E = E := by
    simp only [E, smul_mul_smul_comm, hXX, smul_smul]
    congr 1
    field_simp [hdiff0]
  suffices (v : ℚ) * (mu : ℚ) ^ 2 * (θ₁ - θ₂) ^ 4 * ∑ u : V, ∑ w : V, (E u w) ^ 3 =
      (θ₁ - θ₂) * (k : ℚ) * ((k : ℚ) - θ₂) ^ 2 * (-θ₂ - 1) *
        (((k : ℚ) + θ₁) * (θ₂ + 1) ^ 2 - (θ₁ + 1) * ((k : ℚ) + θ₁ + 2 * θ₁ * θ₂)) from
    this ▸ mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg v) (sq_nonneg _))
      (Even.pow_nonneg ⟨2, rfl⟩ _)) (sum_cube_nonneg_of_symm_idem E hESymm hEIdem)
  simp only [E, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, X, A, J,
    srg_krein_row_cube_sum hG.card_eq hG.regular θ₂ c, Finset.sum_const, Finset.card_univ,
    hG.card_eq, nsmul_eq_mul]
  dsimp only [c]
  calc _ = (θ₁ - θ₂) * (((v : ℚ) * (mu : ℚ)) ^ 2 * ((k : ℚ) - θ₂ ^ 3) -
        3 * ((v : ℚ) * (mu : ℚ)) * (mu : ℚ) * ((k : ℚ) + θ₂ ^ 2) * ((k : ℚ) - θ₂) +
        2 * (mu : ℚ) ^ 2 * ((k : ℚ) - θ₂) ^ 3) := by
          field_simp [hv0, hdiff0]
          ring
    _ = _ := by
          rw [← hvmu, show (mu : ℚ) = (k : ℚ) + θ₁ * θ₂ by linarith]
          ring

/-- **Tier 2 — Scott's (1973) Krein inequalities via pure-`ℚ` Bose–Mesner cubic SOS:** when
`srgDiscriminant k lam mu = d ^ 2`, both Krein bounds hold for the restricted integer
eigenvalues `r = (λ - μ + d) / 2` and `s = (λ - μ - d) / 2`. -/
theorem IsStronglyRegular.scott_krein_bounds
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu d : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hk : 1 ≤ k) (hkv : k + 1 < v) (hmu : 1 ≤ mu)
    (hsq : (d : ℤ) ^ 2 = srgDiscriminant k lam mu) :
    let r : ℤ := ((lam : ℤ) - (mu : ℤ) + (d : ℤ)) / 2
    let s : ℤ := ((lam : ℤ) - (mu : ℤ) - (d : ℤ)) / 2
    2 * r = (lam : ℤ) - (mu : ℤ) + (d : ℤ) ∧
      2 * s = (lam : ℤ) - (mu : ℤ) - (d : ℤ) ∧
      (r + 1) * ((k : ℤ) + r + 2 * r * s) ≤ ((k : ℤ) + r) * (s + 1) ^ 2 ∧
      (s + 1) * ((k : ℤ) + s + 2 * r * s) ≤ ((k : ℤ) + s) * (r + 1) ^ 2 := by
  classical
  intro r s
  obtain ⟨hlam_lt, hrect, _, _, _⟩ := hG.degree_mul_eq_and_compl hk hkv
  obtain ⟨_, _, hmu_le_k⟩ := hG.exists_adj_and_nonadj hk hkv
  have hsq' : (d : ℤ) ^ 2 = ((lam : ℤ) - (mu : ℤ)) ^ 2 + 4 * ((k : ℤ) - (mu : ℤ)) := hsq
  obtain ⟨m, hm⟩ : Even ((lam : ℤ) - (mu : ℤ) + (d : ℤ)) := by
    have h1 : Even ((d : ℤ) ^ 2 - ((lam : ℤ) - (mu : ℤ)) ^ 2) :=
      ⟨2 * ((k : ℤ) - (mu : ℤ)), by linear_combination hsq'⟩
    simpa only [Int.even_sub, Int.even_add, Int.even_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, and_true, Iff.comm] using h1
  have h2r : 2 * r = (lam : ℤ) - (mu : ℤ) + (d : ℤ) := by dsimp only [r]; omega
  have h2s : 2 * s = (lam : ℤ) - (mu : ℤ) - (d : ℤ) := by dsimp only [s]; omega
  clear_value r s
  have hrs_sum : r + s = (lam : ℤ) - (mu : ℤ) := by linarith
  have hrs_diff : r - s = (d : ℤ) := by linarith
  have hrs_prod : r * s = (mu : ℤ) - (k : ℤ) := by nlinarith only [h2r, h2s, hsq']
  have hvmu_int : ((k : ℤ) - r) * ((k : ℤ) - s) = (v : ℤ) * (mu : ℤ) := by
    rw [Nat.sub_sub, Nat.sub_sub] at hrect
    zify [hlam_lt, show k + 1 ≤ v by omega] at hrect
    linear_combination -(k : ℤ) * hrs_sum + hrs_prod + hrect
  have hd1 : (1 : ℤ) ≤ d := by
    nlinarith only [hsq, (hG.rationality_and_multiplicity_integrality hk hkv hmu).1,
      show (0 : ℤ) ≤ d by omega]
  have hr_nn : 0 ≤ r := by nlinarith only [hrs_prod, hrs_diff, hd1, show (mu : ℤ) ≤ k by omega]
  have hs_le_neg2 : s ≤ -2 := by
    have : s ≤ 0 := by nlinarith only [hrs_prod, hrs_diff, hd1, show (mu : ℤ) ≤ k by omega]
    by_contra hgt
    rcases (by omega : s = 0 ∨ s = -1) with hs | hs
    · rw [hs] at hrs_prod hvmu_int
      nlinarith only [hrs_prod, hvmu_int, hr_nn, show (1 : ℤ) ≤ k by omega,
        show (k : ℤ) + 1 < v by omega]
    · have hkm : (k : ℤ) - r = mu := by nlinarith only [hs, hrs_prod]
      nlinarith only [hs, hkm, hvmu_int, show (1 : ℤ) ≤ mu by omega,
        show (k : ℤ) + 1 < v by omega]
  have hkrein {θ₁ θ₂ : ℤ} (hne : θ₁ ≠ θ₂) (hsum : θ₁ + θ₂ = (lam : ℤ) - (mu : ℤ))
      (hprod : θ₁ * θ₂ = (mu : ℤ) - (k : ℤ))
      (hvmu : ((k : ℤ) - θ₁) * ((k : ℤ) - θ₂) = (v : ℤ) * (mu : ℤ))
      (hsign : 0 < (θ₁ - θ₂) * (-θ₂ - 1)) (hnek : (k : ℤ) ≠ θ₂) :
      (θ₁ + 1) * ((k : ℤ) + θ₁ + 2 * θ₁ * θ₂) ≤ ((k : ℤ) + θ₁) * (θ₂ + 1) ^ 2 := by
    have hq : 0 ≤ (θ₁ - θ₂) * (k : ℤ) * ((k : ℤ) - θ₂) ^ 2 * (-θ₂ - 1) *
        (((k : ℤ) + θ₁) * (θ₂ + 1) ^ 2 - (θ₁ + 1) * ((k : ℤ) + θ₁ + 2 * θ₁ * θ₂)) := by
      exact_mod_cast srg_krein_poly_nonneg hG (by omega) (θ₁ : ℚ) (θ₂ : ℚ)
        (by exact_mod_cast hne) (by exact_mod_cast hsum) (by exact_mod_cast hprod)
        (by exact_mod_cast hvmu)
    have hpos : 0 < ((θ₁ - θ₂) * (-θ₂ - 1)) * (k : ℤ) * ((k : ℤ) - θ₂) ^ 2 :=
      mul_pos (mul_pos hsign (by omega)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hnek))
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hq (by linarith))
  refine ⟨h2r, h2s,
    hkrein (by omega) hrs_sum hrs_prod hvmu_int (by nlinarith only [hrs_diff, hd1, hs_le_neg2])
      (by omega), ?_⟩
  simpa only [mul_right_comm 2 s r] using
    hkrein (by omega) (by omega : s + r = (lam : ℤ) - (mu : ℤ))
      (mul_comm r s ▸ hrs_prod) (mul_comm ((k : ℤ) - r) ((k : ℤ) - s) ▸ hvmu_int)
      (by nlinarith only [hrs_diff, hd1, hr_nn])
      fun h => (mul_pos (by omega : (0 : ℤ) < v) (by omega : (0 : ℤ) < mu)).ne'
        (by rw [← hvmu_int, h, sub_self, zero_mul])

end KreinBounds

end Cslib.Combinatorics.MooreAndFriendship
