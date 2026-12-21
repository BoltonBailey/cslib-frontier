/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CountingHelpers
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.EisensteinCollision
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.ReedSolomonDual
import CslibFrontier.Foundations.Data.Finset.OffDiag
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
import Mathlib.Algebra.Order.Chebyshev

/-!
# Super-Linear Exception Sets for Reed–Solomon Codes at Half the Minimum Distance

Establishes Theorem 9 (`rs_quadratic_badSet_at_halfDist`): at the exact unique-decoding boundary
`e = d / 2` for canonical Reed–Solomon codes `Cslib.Code.reedSolomon α (N - 5)` of minimum
distance `d = 6` over prime fields `ZMod p` [ReedSolomon1960],
[BenSassonCarmonIshaiKoppartySaraf2020], there exist words `u₀, u₁` whose joint correlated distance
to the code is at least `4` while the affine line `u₀ + β · u₁` falls within Hamming distance
`3 = d / 2` of the code on a set `S` of cardinality `Ω(N² / log² N)`.

The proof pairs explicit Lagrange syndrome basis vectors (`u₀` at degree `2`, `u₁` at degree `4`)
with weight-3 Euler–Lagrange error vectors supported on zero-sum triples `(a, b, -(a + b))`
indexed by `1 ≤ a < b ≤ K`, and applies Cauchy–Schwarz together with the Eisenstein-norm
collision bound `eisenstein_collision_bound` to lower-bound `|S|`.

## Main results

* `Cslib.Code.LinearCodeIOPP.rs_quadratic_badSet_at_halfDist`: explicit family of Reed–Solomon
  codes of exact minimum distance `6` admitting affine lines with correlated distance `≥ 4` and
  `Ω(K² / log² K)` exceptions at Hamming distance `≤ 3`.

## References

* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [I. S. Reed, G. Solomon, *Polynomial codes over certain finite fields*][ReedSolomon1960]
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- Sum of a function supported on three pairwise distinct indices `{i₁, i₂, i₃}`. -/
private lemma sum_triple_support {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    {i₁ i₂ i₃ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (f : ι → M) (hzero : ∀ i, i ≠ i₁ → i ≠ i₂ → i ≠ i₃ → f i = 0) :
    ∑ i : ι, f i = f i₁ + f i₂ + f i₃ := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({i₁, i₂, i₃} : Finset ι)) fun i _ hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hzero i hi.1 hi.2.1 hi.2.2,
    Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton, add_assoc]

/-- Cauchy–Schwarz image-size lower bound in terms of the collision count of `f` on `P`:
`|P|² ≤ |f(P)| * |{(p₁, p₂) ∈ P × P | f p₁ = f p₂}|`. -/
private lemma card_sq_le_card_image_mul_card_collisions {α β : Type*} [DecidableEq β]
    (P : Finset α) (f : α → β) :
    (P.card : ℝ) ^ 2 ≤
      ((P.image f).card : ℝ) * (((P ×ˢ P).filter (fun q => f q.1 = f q.2)).card : ℝ) := by
  classical
  have hColl : ((P ×ˢ P).filter (fun q => f q.1 = f q.2)).card =
      ∑ v ∈ P.image f, (P.filter (fun p => f p = v)).card ^ 2 := by
    rw [Finset.card_filter, Finset.sum_product,
      ← Finset.sum_fiberwise_of_maps_to (fun _ hp => Finset.mem_image_of_mem f hp)]
    exact Finset.sum_congr rfl fun v _ => by
      rw [sq, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun p hp => by
        rw [← Finset.card_filter]
        exact congrArg Finset.card
          (Finset.filter_congr fun _ _ => by rw [(Finset.mem_filter.1 hp).2, eq_comm])
  simpa only [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise
    (fun _ hp => Finset.mem_image_of_mem f hp), ← Nat.cast_pow, ← hColl] using
    sq_sum_le_card_mul_sum_sq (s := P.image f)
      (f := fun v => ((P.filter (fun p => f p = v)).card : ℝ))

/-- Injectivity of the centered evaluation grid `i ↦ (i - 2 K : ZMod p)` whenever `4 K + 1 < p`. -/
private lemma zmod_centered_grid_inj {K p : ℕ} (hp : 4 * K + 1 < p) :
    Function.Injective (fun i : Fin (4 * K + 1) => (((i : ℤ) - (2 * K : ℤ) : ℤ) : ZMod p)) :=
  fun i j hij => Fin.ext <| by
    have hsub : ((((i.val : ℤ) - (j.val : ℤ)) : ℤ) : ZMod p) = 0 := by
      simp only [Int.cast_sub] at hij ⊢
      linear_combination hij
    have := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hsub)
      (abs_lt.2 ⟨by omega, by omega⟩)
    omega

/-- Existence of a dual syndrome basis vector `u_s` with weighted power-sum syndromes `δ_{s, m}`
for `m < 5`, constructed from Lagrange basis polynomials on the first `5` coordinates. -/
private lemma rs_syndrome_basis_exists {F : Type*} [Field F] {N : ℕ} (hN : 5 ≤ N)
    {α w : Fin N → F} (hα : Function.Injective α) (hw : ∀ i, w i ≠ 0) (s : Fin 5) :
    ∃ u_s : Fin N → F,
      ∀ m : Fin 5, ∑ i : Fin N, u_s i * w i * (α i) ^ (m : ℕ) = if s = m then 1 else 0 := by
  let R5 : Finset (Fin N) := Finset.univ.image (Fin.castLE hN)
  have hR5_card : R5.card = 5 := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hN), Finset.card_univ,
      Fintype.card_fin]
  refine ⟨fun i => if i ∈ R5 then (w i)⁻¹ * (Lagrange.basis R5 α i).coeff (s : ℕ) else 0,
    fun m => ?_⟩
  have hsum : ∑ i ∈ R5,
      (if i ∈ R5 then (w i)⁻¹ * (Lagrange.basis R5 α i).coeff (s : ℕ) else 0) *
        w i * (α i) ^ (m : ℕ) =
      ∑ i ∈ R5, (Lagrange.basis R5 α i).coeff (s : ℕ) * (α i) ^ (m : ℕ) :=
    Finset.sum_congr rfl fun i hi => by simp only [hi, ↓reduceIte]; field_simp [hw i]
  rw [← Finset.sum_subset (Finset.subset_univ R5) fun _ _ hi => by
      simp only [hi, ↓reduceIte, zero_mul], hsum]
  have h := Lagrange.coeff_eq_sum_coeff_basis_smul_eval (R := F) (s := R5) (v := α) hα.injOn
    (q := Polynomial.X ^ (m : ℕ))
    (lt_of_le_of_lt (Polynomial.natDegree_X_pow_le _) (hR5_card.symm ▸ m.isLt)) (s : ℕ)
  simpa only [Polynomial.coeff_X_pow, Polynomial.eval_pow, Polynomial.eval_X,
    Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, Fin.ext_iff, eq_comm] using h.symm

/-- Any word `u₁` whose weighted degree-`m` syndromes (`m < 5`) equal `δ_{4, m}` lies at Hamming
distance at least `4` from `reedSolomon α (N - 5)`. -/
private lemma rs_syndrome_dist_ge_four {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    (hN : 5 ≤ N) {α : Fin N → F} (hα : Function.Injective α)
    (u₁ : Fin N → F)
    (hu₁ : ∀ m : Fin 5,
      ∑ i : Fin N, u₁ i * (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹ * (α i) ^ (m : ℕ) =
        if (⟨4, by omega⟩ : Fin 5) = m then 1 else 0)
    (v₁ : Fin N → F) (hv₁ : v₁ ∈ reedSolomon α (N - 5)) :
    4 ≤ hammingDist u₁ v₁ := by
  let w : Fin N → F := fun i => (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹
  have hmem := (mem_reedSolomon_iff_orthog (k := N - 5) (by omega) hα v₁).1 hv₁
  by_contra! hlt
  let z := u₁ - v₁
  let E := Finset.univ.filter (fun i : Fin N => z i ≠ 0)
  have hE_le : E.card ≤ 3 :=
    Nat.lt_succ_iff.1 (lt_of_eq_of_lt (Cslib.ForMathlib.hammingNorm_sub u₁ v₁) hlt)
  have hz_syn (m : Fin 5) : ∑ i : Fin N, (z i * w i) * (α i) ^ (m : ℕ) =
      if (⟨4, by omega⟩ : Fin 5) = m then 1 else 0 := by
    simp only [z, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
      show ∑ i : Fin N, v₁ i * w i * (α i) ^ (m : ℕ) = 0 from hmem ⟨m.val, by omega⟩, sub_zero]
    exact hu₁ m
  let Q : Polynomial F := ∏ j ∈ E, (Polynomial.X - Polynomial.C (α j))
  let P : Polynomial F := Polynomial.X ^ (4 - E.card) * Q
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic E _ fun _ _ => Polynomial.monic_X_sub_C _
  have hP_monic : P.Monic := (Polynomial.monic_X_pow (4 - E.card)).mul hQ_monic
  have hP_deg : P.natDegree = 4 := by
    rw [(Polynomial.monic_X_pow (4 - E.card)).natDegree_mul hQ_monic, Polynomial.natDegree_X_pow,
      Polynomial.natDegree_prod_of_monic E _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  have hsum0 : ∑ i : Fin N, (z i * w i) * P.eval (α i) = 0 := Finset.sum_eq_zero fun i _ => by
    by_cases hiE : i ∈ E
    · simp [P, Q, Polynomial.eval_prod, Finset.prod_eq_zero hiE]
    · simp [show z i = 0 by simpa [E] using hiE]
  have hsum1 : ∑ i : Fin N, (z i * w i) * P.eval (α i) = 1 := by
    rw [sum_mul_poly_eval_eq_sum_coeff (k := 5) (fun i => z i * w i) α P (by omega),
      Finset.sum_congr rfl fun m _ => by rw [hz_syn m]]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← hP_deg, hP_monic.coeff_natDegree]
  exact one_ne_zero (hsum1.symm.trans hsum0)

/-- Indexed `Fin 5` Euler–Lagrange 3-point divided-difference power moments on a zero-sum triple
`(x₁, x₂, x₃)`: the degree `0, 1, 2, 3, 4` moments equal `0, 0, 1, 0, x₁² + x₁ x₂ + x₂²`. -/
private lemma eulerLagrange_triple_moment_fin5 {F : Type*} [Field F] {x₁ x₂ x₃ : F}
    (h12 : x₁ - x₂ ≠ 0) (h13 : x₁ - x₃ ≠ 0) (h23 : x₂ - x₃ ≠ 0) (hsum : x₁ + x₂ + x₃ = 0)
    (m : Fin 5) :
    ((x₁ - x₂) * (x₁ - x₃))⁻¹ * x₁ ^ (m : ℕ) + ((x₂ - x₁) * (x₂ - x₃))⁻¹ * x₂ ^ (m : ℕ) +
      ((x₃ - x₁) * (x₃ - x₂))⁻¹ * x₃ ^ (m : ℕ) =
      (if (⟨2, by omega⟩ : Fin 5) = m then (1 : F) else 0) +
        (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) * (if (⟨4, by omega⟩ : Fin 5) = m then (1 : F) else 0) := by
  have h21 : x₂ - x₁ ≠ 0 := fun h => h12 (by linear_combination -h)
  have h31 : x₃ - x₁ ≠ 0 := fun h => h13 (by linear_combination -h)
  have h32 : x₃ - x₂ ≠ 0 := fun h => h23 (by linear_combination -h)
  have hx3 : x₃ = -(x₁ + x₂) := by linear_combination hsum
  fin_cases m <;>
    (simp only [Fin.ext_iff, Nat.reduceEqDiff, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
     field_simp [h12, h13, h23, h21, h31, h32]
     rw [hx3]
     ring)

/-- For each ordered pair `1 ≤ a < b ≤ K`, the affine-line point `u₀ + (a² + a b + b²) · u₁` lies
within Hamming distance `3` of `reedSolomon α (N - 5)` via the 3-point Euler–Lagrange error vector
supported on `{2 K + a, 2 K + b, 2 K - (a + b)}`. -/
private lemma rs_triple_close_of_pair {K p : ℕ} [Fact (Nat.Prime p)]
    {u₀ u₁ : Fin (4 * K + 1) → ZMod p}
    (hα_inj : Function.Injective (fun i : Fin (4 * K + 1) =>
      (((i : ℤ) - (2 * K : ℤ) : ℤ) : ZMod p)))
    (hu₀ : ∀ m : Fin 5,
      ∑ i : Fin (4 * K + 1), u₀ i *
        (∏ j ∈ Finset.univ.erase i,
          ((((i : ℤ) - (2 * K : ℤ) : ℤ) : ZMod p) - (((j : ℤ) - (2 * K : ℤ) : ℤ) : ZMod p)))⁻¹ *
        ((((i : ℤ) - (2 * K : ℤ) : ℤ) : ZMod p)) ^ (m : ℕ) =
        if (⟨2, by omega⟩ : Fin 5) = m then 1 else 0)
    (hu₁ : ∀ m : Fin 5,
      ∑ i : Fin (4 * K + 1), u₁ i *
        (∏ j ∈ Finset.univ.erase i,
          ((((i : ℤ) - (2 * K : ℤ) : ℤ) : ZMod p) - (((j : ℤ) - (2 * K : ℤ) : ℤ) : ZMod p)))⁻¹ *
        ((((i : ℤ) - (2 * K : ℤ) : ℤ) : ZMod p)) ^ (m : ℕ) =
        if (⟨4, by omega⟩ : Fin 5) = m then 1 else 0)
    {a b : ℕ} (ha : 1 ≤ a ∧ a ≤ K) (hb : 1 ≤ b ∧ b ≤ K) (hab : a < b) :
    let N := 4 * K + 1
    let α : Fin N → ZMod p := fun i => ((i : ℤ) - (2 * K : ℤ) : ℤ)
    ∃ c ∈ reedSolomon α (N - 5),
      hammingDist (fun i => u₀ i + ((a ^ 2 + a * b + b ^ 2 : ℕ) : ZMod p) * u₁ i) c ≤ 3 := by
  intro N α
  let w : Fin N → ZMod p := fun i => (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹
  have hw_ne : ∀ i : Fin N, w i ≠ 0 := fun i => inv_ne_zero (Finset.prod_ne_zero_iff.2 fun _ hj =>
    sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hj (hα_inj h.symm))
  let i₁ : Fin N := ⟨2 * K + a, by omega⟩
  let i₂ : Fin N := ⟨2 * K + b, by omega⟩
  let i₃ : Fin N := ⟨2 * K - (a + b), by omega⟩
  have hα_pos (x : ℕ) (hx : 2 * K + x < N) : α ⟨2 * K + x, hx⟩ = (x : ZMod p) := by
    simp only [α, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.cast_sub,
      Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, add_sub_cancel_left]
  have hα1 : α i₁ = (a : ZMod p) := hα_pos a _
  have hα2 : α i₂ = (b : ZMod p) := hα_pos b _
  have hα3 : α i₃ = -((a : ZMod p) + (b : ZMod p)) := by
    simp only [α, i₃, show ((2 * K - (a + b) : ℕ) : ℤ) = (2 * K : ℤ) - ((a : ℤ) + (b : ℤ)) by omega]
    push_cast
    ring
  have hi12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.add_lt_add_left hab _))
  have hi13 : i₁ ≠ i₃ := Fin.ne_of_val_ne (Nat.ne_of_gt (by omega : 2 * K - (a + b) < 2 * K + a))
  have hi23 : i₂ ≠ i₃ := Fin.ne_of_val_ne (Nat.ne_of_gt (by omega : 2 * K - (a + b) < 2 * K + b))
  let z1 : ZMod p := ((α i₁ - α i₂) * (α i₁ - α i₃))⁻¹
  let z2 : ZMod p := ((α i₂ - α i₁) * (α i₂ - α i₃))⁻¹
  let z3 : ZMod p := ((α i₃ - α i₁) * (α i₃ - α i₂))⁻¹
  let z : Fin N → ZMod p := fun i =>
    if i = i₁ then (w i₁)⁻¹ * z1 else if i = i₂ then (w i₂)⁻¹ * z2
    else if i = i₃ then (w i₃)⁻¹ * z3 else 0
  have hz_moment : ∀ m : Fin 5,
      ∑ i : Fin N, z i * w i * (α i) ^ (m : ℕ) =
        z1 * (α i₁) ^ (m : ℕ) + z2 * (α i₂) ^ (m : ℕ) + z3 * (α i₃) ^ (m : ℕ) := fun m => by
    rw [sum_triple_support hi12 hi13 hi23 _ fun i h1 h2 h3 => by
      simp only [z, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, zero_mul]]
    simp only [z, eq_self, ite_true, ite_eq_right hi12.symm, ite_eq_right hi13.symm,
      ite_eq_right hi23.symm]
    field_simp [hw_ne i₁, hw_ne i₂, hw_ne i₃]
  let β : ZMod p := ((a ^ 2 + a * b + b ^ 2 : ℕ) : ZMod p)
  let c : Fin N → ZMod p := fun i => (u₀ i + β * u₁ i) - z i
  refine ⟨c, (mem_reedSolomon_iff_orthog (k := N - 5) (by omega) hα_inj c).2 fun m' => ?_, ?_⟩
  · let m : Fin 5 := ⟨m'.val, by omega⟩
    have hlin : ∑ i : Fin N, c i * w i * (α i) ^ (m' : ℕ) =
        (∑ i : Fin N, u₀ i * w i * (α i) ^ (m : ℕ)) +
        β * (∑ i : Fin N, u₁ i * w i * (α i) ^ (m : ℕ)) -
        (∑ i : Fin N, z i * w i * (α i) ^ (m : ℕ)) := by
      simp only [c, m, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.mul_sum]
      exact congrArg (· - _) (congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => by ring))
    rw [hlin, hu₀ m, hu₁ m, hz_moment m,
      eulerLagrange_triple_moment_fin5 (sub_ne_zero.2 fun h => hi12 (hα_inj h))
        (sub_ne_zero.2 fun h => hi13 (hα_inj h)) (sub_ne_zero.2 fun h => hi23 (hα_inj h))
        (show α i₁ + α i₂ + α i₃ = 0 by rw [hα1, hα2, hα3, add_neg_cancel]) m,
      show α i₁ ^ 2 + α i₁ * α i₂ + α i₂ ^ 2 = β by
        simp only [hα1, hα2, β, Nat.cast_add, Nat.cast_mul, Nat.cast_pow],
      sub_self]
  · have hsub : Finset.univ.filter (fun i : Fin N => u₀ i + β * u₁ i ≠ c i) ⊆ {i₁, i₂, i₃} :=
      fun i hi => by_contra fun hnot => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hi hnot
        simp only [z, ite_eq_right hnot.1, ite_eq_right hnot.2.1, ite_eq_right hnot.2.2, sub_zero,
          ne_eq, not_true_eq_false] at hi
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))

/-- Cauchy–Schwarz + Eisenstein-norm lower bound on the image cardinality of
`(a, b) ↦ (a² + a b + b² : ZMod p)` over `1 ≤ a < b ≤ K` when `12 K² < p`. -/
private lemma card_eisenstein_image_zmod_lb {K p : ℕ} [Fact (Nat.Prime p)]
    (hK : 2 ≤ K) (hp : 12 * K ^ 2 < p) :
    let P_pairs := (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun q : ℕ × ℕ => q.fst < q.snd)
    let qform : ℕ × ℕ → ℕ := fun q => q.fst ^ 2 + q.fst * q.snd + q.snd ^ 2
    (((Nat.choose K 2 : ℝ) ^ 2) /
      ((Nat.choose K 2 : ℝ) + 36 * (K : ℝ) ^ 2 * (1 + Real.log (K : ℝ)) ^ 2)) ≤
      ((P_pairs.image (fun q => (qform q : ZMod p))).card : ℝ) := by
  intro P_pairs qform
  have hlt {q} (hq : q ∈ P_pairs) : qform q < p := by
    simp only [P_pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
    dsimp only [qform]
    nlinarith
  have hS_card_eq :
      (P_pairs.image (fun q => (qform q : ZMod p))).card = (P_pairs.image qform).card := by
    rw [show P_pairs.image (fun q => (qform q : ZMod p)) =
        (P_pairs.image qform).image (Nat.cast : ℕ → ZMod p) from (Finset.image_image ..).symm]
    refine Finset.card_image_of_injOn fun _ hx _ hy hxy => ?_
    obtain ⟨_, h1, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨_, h2, rfl⟩ := Finset.mem_image.1 hy
    simpa only [ZMod.val_natCast_of_lt (hlt h1), ZMod.val_natCast_of_lt (hlt h2)] using
      congrArg ZMod.val hxy
  have hP_card : P_pairs.card = Nat.choose K 2 := by
    rw [show P_pairs = (Finset.Icc 1 K).offDiag.filter (fun q : ℕ × ℕ => q.1 < q.2) from
        Finset.ext fun ⟨_, _⟩ => by
          simp only [P_pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
          exact ⟨fun ⟨⟨ha, hb⟩, h⟩ => ⟨⟨ha, hb, h.ne⟩, h⟩, fun ⟨⟨ha, hb, _⟩, h⟩ => ⟨⟨ha, hb⟩, h⟩⟩,
      show ({q ∈ (Finset.Icc 1 K).offDiag | q.1 < q.2}).card = (Finset.Icc 1 K).card.choose 2 by
        simpa only [id_eq] using Finset.card_offDiag_filter_lt (Finset.Icc 1 K) id (Set.injOn_id _),
      Nat.card_Icc, Nat.add_sub_cancel]
  have hden_pos : 0 < (Nat.choose K 2 : ℝ) + 36 * (K : ℝ) ^ 2 * (1 + Real.log (K : ℝ)) ^ 2 := by
    have : 0 < (Nat.choose K 2 : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hK)
    have : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
    positivity
  rw [hS_card_eq, div_le_iff₀ hden_pos]
  exact (hP_card ▸ card_sq_le_card_image_mul_card_collisions P_pairs qform).trans
    (mul_le_mul_of_nonneg_left
      (show (((P_pairs ×ˢ P_pairs).filter
          (fun q : (ℕ × ℕ) × (ℕ × ℕ) => qform q.1 = qform q.2)).card : ℝ) ≤
          (Nat.choose K 2 : ℝ) + 36 * (K : ℝ) ^ 2 * (1 + Real.log (K : ℝ)) ^ 2 by
        simpa only [P_pairs, qform, hP_card] using eisenstein_collision_bound K hK)
      (Nat.cast_nonneg _))

/-- **Theorem 9 (Super-Linear Exception Set for Reed–Solomon Codes at Half the Minimum Distance).**
For every integer `K ≥ 2` and prime `p > 12 K²`, the canonical Reed–Solomon code
`RS = reedSolomon α (N - 5)` of length `N = 4 K + 1` on `α i = i - 2 K ∈ ZMod p` has exact
minimum distance `6` (attained by a nonzero codeword of weight `6`), and admits words
`u₀, u₁ : Fin N → ZMod p` with correlated distance `≥ 4` from `RS` such that the affine line
`u₀ + β · u₁` has Hamming distance `≤ 3` from `RS` for at least
`C(K, 2)² / (C(K, 2) + 36 K² (1 + log K)²)` values of `β ∈ ZMod p`. -/
theorem rs_quadratic_badSet_at_halfDist
    {K p : ℕ} [Fact (Nat.Prime p)] (hK : 2 ≤ K) (hp : 12 * K ^ 2 < p) :
    let N := 4 * K + 1
    let α : Fin N → ZMod p := fun i => ((i : ℤ) - (2 * K : ℤ) : ℤ)
    let RS := reedSolomon α (N - 5)
    minDist (RS : Set (Fin N → ZMod p)) = 6 ∧
    (∃ c ∈ RS, c ≠ 0 ∧ hammingDist c 0 = 6) ∧
    ∃ (u₀ u₁ : Fin N → ZMod p) (S : Finset (ZMod p)),
      (∀ v₀ ∈ RS, ∀ v₁ ∈ RS,
        4 ≤ (Finset.univ.filter (fun i => u₀ i ≠ v₀ i ∨ u₁ i ≠ v₁ i)).card) ∧
      (∀ β ∈ S, ∃ c ∈ RS, hammingDist (fun i => u₀ i + β * u₁ i) c ≤ 3) ∧
      (((Nat.choose K 2 : ℝ) ^ 2) /
        ((Nat.choose K 2 : ℝ) + 36 * (K : ℝ) ^ 2 * (1 + Real.log (K : ℝ)) ^ 2)) ≤
        (S.card : ℝ) := by
  classical
  intro N α RS
  have hα_inj : Function.Injective α := zmod_centered_grid_inj (by nlinarith)
  have hw_ne : ∀ i : Fin N, (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹ ≠ 0 := fun i =>
    inv_ne_zero (Finset.prod_ne_zero_iff.2 fun _ hj =>
      sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hj (hα_inj h.symm))
  have hmin6 : minDist (RS : Set (Fin N → ZMod p)) = 6 := by
    have hmd := minDist_reedSolomon (k := N - 5) hα_inj (by omega)
      (by rw [Fintype.card_fin]; omega)
    rw [show Fintype.card (Fin N) - (N - 5) + 1 = 6 by rw [Fintype.card_fin]; omega] at hmd
    exact hmd.trans Nat.cast_ofNat
  obtain ⟨u₀, hu₀⟩ := rs_syndrome_basis_exists (by omega : 5 ≤ N) hα_inj hw_ne ⟨2, by omega⟩
  obtain ⟨u₁, hu₁⟩ := rs_syndrome_basis_exists (by omega : 5 ≤ N) hα_inj hw_ne ⟨4, by omega⟩
  let P_pairs := (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun q : ℕ × ℕ => q.fst < q.snd)
  let S : Finset (ZMod p) := P_pairs.image (fun q => ((q.1 ^ 2 + q.1 * q.2 + q.2 ^ 2 : ℕ) : ZMod p))
  have hS_close : ∀ β ∈ S, ∃ c ∈ RS, hammingDist (fun i => u₀ i + β * u₁ i) c ≤ 3 := fun _ hβ => by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hβ
    exact rs_triple_close_of_pair hα_inj hu₀ hu₁
      (Finset.mem_Icc.1 (Finset.mem_product.1 (Finset.mem_filter.1 hab).1).1)
      (Finset.mem_Icc.1 (Finset.mem_product.1 (Finset.mem_filter.1 hab).1).2)
      (Finset.mem_filter.1 hab).2
  exact ⟨hmin6, exists_minDist_witness_of_nontrivial (d := 6) (hmin6.trans Nat.cast_ofNat.symm),
    u₀, u₁, S,
    fun _ _ v₁ hv₁ => (rs_syndrome_dist_ge_four (by omega) hα_inj u₁ hu₁ v₁ hv₁).trans <|
      Finset.card_le_card fun _ hi =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.1 hi).2⟩,
    hS_close, card_eisenstein_image_zmod_lb hK hp⟩

end Cslib.Code.LinearCodeIOPP
