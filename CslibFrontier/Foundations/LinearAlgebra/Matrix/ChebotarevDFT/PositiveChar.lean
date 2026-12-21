/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.Chebotarev

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Positive-characteristic prime-DFT minor dichotomies

All-characteristic minor results for prime-order discrete Fourier transform matrices
`Cslib.ForMathlib.Matrix.rootDFTMatrix K p ζ`: complementary-minor duality, unconditional
nonsingularity of border
minors (`k ≤ 2` or `p - 2 ≤ k`), unconditional total regularity for `n ∈ {1, 2, 3, 5}`, and the
complete `p = 7` characteristic-`2` dichotomy (`ringChar K ≠ 2`).

## Main results

* `Cslib.ForMathlib.Matrix.det_submatrix_rootDFTMatrix_prime_ne_zero_of_border`: border minors
  (`k ≤ 2` or
  `p - 2 ≤ k`) of prime `rootDFTMatrix K p ζ` are nonsingular over every field `K`.
* `Cslib.ForMathlib.Matrix.isTotallyRegular_rootDFTMatrix_small`: unconditional all-characteristic
  total regularity
  of `rootDFTMatrix K n ζ` for `n ∈ {1, 2, 3, 5}`.
* `Cslib.ForMathlib.Matrix.isTotallyRegular_rootDFTMatrix_seven_iff`: over any field `K`,
  `rootDFTMatrix K 7 ζ` is
  totally regular if and only if `ringChar K ≠ 2`.

## Implementation notes

* Complementary-minor duality (`det_submatrix_rootDFTMatrix_of_compl`) uses the Fourier inversion
  identity `DFT(ζ⁻¹) * DFT(ζ) = p • I` (where `p ≠ 0` in `K` by
  `Cslib.ForMathlib.Matrix.ringChar_ne_of_isPrimitiveRoot_prime`) to convert any kernel vector of a
  `k × k` minor
  into a kernel vector of the complementary `(p - k) × (p - k)` minor of `DFT(ζ⁻¹)`.
* At `p = 7`, every injective triple in `ZMod 7` is classified up to permutation as either an
  arithmetic progression (giving a Vandermonde minor) or an affine translate of the quadratic
  residue triple `{1, 2, 4}` (whose Fano-plane minor has norm `2 * 7`, vanishing iff `char K = 2`).
-/

assert_not_exists Real

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix
open scoped BigOperators

section BorderAndSmall

variable {K : Type*} [Field K]

/-- Fourier inversion matrix identity `DFT(ζ⁻¹) * DFT(ζ) = p • I` for any primitive `p`-th root. -/
private theorem rootDFTMatrix_inv_mul {p : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    rootDFTMatrix K p ζ⁻¹ * rootDFTMatrix K p ζ = (p : K) • (1 : Matrix (Fin p) (Fin p) K) := by
  ext i l
  simpa only [Matrix.mul_apply, rootDFTMatrix_apply, mul_comm l.val, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero, Fin.ext_iff] using
    sum_pow_inv_mul_pow_eq hζ i.isLt l.isLt

/-- Complementary-minor duality for prime-order DFT matrices: if every `(p - k) × (p - k)` minor
of `DFT(ζ⁻¹)` is nonsingular, then every `k × k` minor of `DFT(ζ)` is nonsingular. -/
private theorem det_submatrix_rootDFTMatrix_of_compl {p k : ℕ}
    (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (hcompl : ∀ (f' g' : Fin (p - k) → Fin p), Function.Injective f' → Function.Injective g' →
      ((rootDFTMatrix K p ζ⁻¹).submatrix f' g').det ≠ 0)
    {f g : Fin k → Fin p} (hf : Function.Injective f) (hg : Function.Injective g) :
    ((rootDFTMatrix K p ζ).submatrix f g).det ≠ 0 := by
  intro hdet
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let v : Fin p → K := Function.extend g y 0
  let w : Fin p → K := rootDFTMatrix K p ζ *ᵥ v
  have hsum_inj {m : ℕ} {h : Fin m → Fin p} (hh : Function.Injective h) {F : Fin p → K}
      (h0 : ∀ x ∉ Set.range h, F x = 0) : ∑ x : Fin p, F x = ∑ a : Fin m, F (h a) :=
    (Finset.sum_of_injOn h hh.injOn (fun _ _ => Finset.mem_univ _)
      (fun x _ hx => h0 x (by simpa using hx)) fun _ _ => rfl).symm
  have hw_f (a : Fin k) : w (f a) = 0 := by
    rw [show w (f a) = ∑ j, rootDFTMatrix K p ζ (f a) j * v j from rfl,
      hsum_inj hg fun j hj => by rw [show v j = 0 from Function.extend_apply' _ _ _ hj, mul_zero]]
    simpa only [v, hg.extend_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      Pi.zero_apply] using congrFun hy a
  have hinv_w : rootDFTMatrix K p ζ⁻¹ *ᵥ w = (p : K) • v := by
    rw [Matrix.mulVec_mulVec, rootDFTMatrix_inv_mul hζ, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hw_ne0 : w ≠ 0 := fun hw0 =>
    smul_ne_zero
      (ringChar_ne_of_isPrimitiveRoot_prime hp hζ ∘ CharP.ringChar_of_prime_eq_zero hp)
      (fun hv0 => hy0 (funext fun b => (hg.extend_apply y 0 b).symm.trans (congrFun hv0 (g b))))
      (by simpa only [hw0, Matrix.mulVec_zero] using hinv_w.symm)
  have hcompl_idx {h : Fin k → Fin p} (hh : Function.Injective h) :
      ∃ h' : Fin (p - k) → Fin p, Function.Injective h' ∧
        ∀ x, x ∈ Set.range h' ↔ x ∉ Set.range h := by
    let e : Fin (p - k) ≃ {x : Fin p // x ∉ Finset.univ.image h} := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
        Finset.card_image_of_injective _ hh, Finset.card_fin])
    exact ⟨fun r => (e r).val, Subtype.val_injective.comp e.injective, fun x =>
      ⟨fun ⟨r, hr⟩ => by simpa [hr] using (e r).property,
       fun hx => ⟨e.symm ⟨x, by simpa using hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩⟩
  obtain ⟨g', hg', hg'_range⟩ := hcompl_idx hf
  obtain ⟨f', hf', hf'_range⟩ := hcompl_idx hg
  refine hcompl f' g' hf' hg'
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w ∘ g', fun h0 => hw_ne0 ?_, ?_⟩)
  · exact funext fun i => if hi : i ∈ Set.range f then hi.elim fun a ha => ha ▸ hw_f a
      else ((hg'_range i).mpr hi).elim fun c hc => hc ▸ congrFun h0 c
  · ext r
    have hrow := congrFun hinv_w (f' r)
    rw [Pi.smul_apply, show v (f' r) = 0 from Function.extend_apply' _ _ _
        ((hf'_range _).mp ⟨r, rfl⟩), smul_zero, Matrix.mulVec, dotProduct,
      hsum_inj hg' fun i hi => ((hg'_range i).not.mp hi |> not_not.mp).elim fun a ha => by
        rw [← ha, hw_f a, mul_zero]] at hrow
    exact hrow

private theorem det_submatrix_rootDFTMatrix_prime_le_two {p k : ℕ}
    (hp : p.Prime) {ω : K} (hω : IsPrimitiveRoot ω p) (hk : k ≤ 2) {f g : Fin k → Fin p}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ((rootDFTMatrix K p ω).submatrix f g).det ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp
  · simp [Matrix.det_unique, hω.ne_zero hp.ne_zero]
  · rw [Matrix.det_fin_two]
    intro h0
    have hmod : (((f 0).val * (g 0).val + (f 1).val * (g 1).val : ℕ) : ZMod p) =
        (((f 0).val * (g 1).val + (f 1).val * (g 0).val : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff ..).mpr (hω.pow_inj (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos)
        (by
          rw [← pow_eq_pow_mod _ hω.pow_eq_one, ← pow_eq_pow_mod _ hω.pow_eq_one, pow_add, pow_add]
          exact sub_eq_zero.mp h0))
    have hsub {h : Fin 2 → Fin p} (hh : Function.Injective h) :
        ((h 1).val : ZMod p) - (h 0).val ≠ 0 := fun h0 =>
      one_ne_zero (hh (Fin.ext (by
        simpa only [ZMod.val_natCast_of_lt (h 1).isLt, ZMod.val_natCast_of_lt (h 0).isLt] using
          congrArg ZMod.val (sub_eq_zero.mp h0))))
    push_cast at hmod
    exact mul_ne_zero (hsub hf) (hsub hg) (by linear_combination hmod)

/-- Border minors (`k ≤ 2` or `p - 2 ≤ k`) of prime `rootDFTMatrix K p ζ` are nonsingular over
every field `K` of arbitrary characteristic. -/
theorem det_submatrix_rootDFTMatrix_prime_ne_zero_of_border
    {p k : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) (hkp : k ≤ p)
    (hk : k ≤ 2 ∨ p - 2 ≤ k) {f g : Fin k → Fin p}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ((rootDFTMatrix K p ζ).submatrix f g).det ≠ 0 := by
  rcases hk with hk2 | hk_hi
  · exact det_submatrix_rootDFTMatrix_prime_le_two hp hζ hk2 hf hg
  · exact det_submatrix_rootDFTMatrix_of_compl hp hζ
      (fun _ _ => det_submatrix_rootDFTMatrix_prime_le_two hp hζ.inv (by omega)) hf hg

/-- Over every field `K` of arbitrary characteristic, `rootDFTMatrix K n ζ` is totally regular for
every `n ∈ {1, 2, 3, 5}` and every primitive `n`-th root of unity `ζ : K`. -/
theorem isTotallyRegular_rootDFTMatrix_small {n : ℕ}
    (hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (rootDFTMatrix K n ζ).IsTotallyRegular := by
  rcases hn with rfl | hn
  · exact isTotallyRegular_rootDFTMatrix_one ζ
  · intro k f g hf hg
    have hk : k ≤ n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    rcases hn with rfl | rfl | rfl <;>
      exact det_submatrix_rootDFTMatrix_prime_ne_zero_of_border (by decide) hζ hk (by omega) hf hg

end BorderAndSmall

section PrimeSeven

private def powModSeven {R : Type*} [CommRing R] (ω : R) (x : ZMod 7) : R :=
  ω ^ x.val

private theorem powModSeven_eq_pow {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 7 = 1) (m : ℕ) :
    ω ^ m = powModSeven ω (m : ZMod 7) := by
  rw [powModSeven, ZMod.val_natCast, pow_eq_pow_mod m hω]

private theorem powModSeven_add {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 7 = 1)
    (x y : ZMod 7) : powModSeven ω (x + y) = powModSeven ω x * powModSeven ω y := by
  conv_rhs => rw [powModSeven, powModSeven, ← pow_add, powModSeven_eq_pow hω]
  simp

private theorem powModSeven_pow {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 7 = 1)
    (x : ZMod 7) (n : ℕ) : (powModSeven ω x) ^ n = powModSeven ω (x * (n : ZMod 7)) := by
  rw [powModSeven, ← pow_mul, powModSeven_eq_pow hω]
  simp

private theorem geom_sum_seven_eq_zero {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω 7) :
    1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 + ω ^ 5 + ω ^ 6 = 0 := by
  simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one] using hω.geom_sum_eq_zero (by omega : 1 < 7)

private theorem classify_inj_fin3_zmod7 (x : Fin 3 → ZMod 7) (hx : Function.Injective x) :
    (∃ (a d : ZMod 7) (σ : Equiv.Perm (Fin 3)),
      d ≠ 0 ∧ ∀ r : Fin 3, x (σ r) = a + (r.val : ZMod 7) * d) ∨
    (∃ (a s : ZMod 7) (σ : Equiv.Perm (Fin 3)),
      s ≠ 0 ∧ ∀ r : Fin 3, x (σ r) = a + (![1, 2, 4] r : ZMod 7) * s) := by
  let perms : Fin 4 → Equiv.Perm (Fin 3) :=
    ![1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 0 2]
  have hnorm : ∀ t : ZMod 7, t ≠ 0 → t ≠ 1 →
      (∃ (a d : ZMod 7) (i : Fin 4),
        d ≠ 0 ∧ ∀ r : Fin 3, ![0, 1, t] (perms i r) = a + (r.val : ZMod 7) * d) ∨
      (∃ (a s : ZMod 7) (i : Fin 4),
        s ≠ 0 ∧ ∀ r : Fin 3, ![0, 1, t] (perms i r) = a + (![1, 2, 4] r : ZMod 7) * s) := by
    decide
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  set u : ZMod 7 := x 1 - x 0
  have hu0 : u ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  set t : ZMod 7 := (x 2 - x 0) * u⁻¹
  have hx_eq (r : Fin 3) : x r = x 0 + ![0, 1, t] r * u := by
    fin_cases r <;> simp [u, t, hu0]
  have ht0 : t ≠ 0 := fun h0 => hx.ne (by decide : (2 : Fin 3) ≠ 0) (by simpa [h0] using hx_eq 2)
  have ht1 : t ≠ 1 := fun h1 =>
    hx.ne (by decide : (2 : Fin 3) ≠ 1) (by simpa [h1, u] using hx_eq 2)
  rcases hnorm t ht0 ht1 with ⟨a, d, i, hd, h⟩ | ⟨a, s, i, hs, h⟩
  · exact Or.inl ⟨x 0 + a * u, d * u, perms i, mul_ne_zero hd hu0,
      fun r => by linear_combination hx_eq (perms i r) + u * h r⟩
  · exact Or.inr ⟨x 0 + a * u, s * u, perms i, mul_ne_zero hs hu0,
      fun r => by linear_combination hx_eq (perms i r) + u * h r⟩

variable {K : Type*} [Field K]

private theorem det_fano_ne_zero {ω : K} (hω : IsPrimitiveRoot ω 7)
    (hchar2 : ringChar K ≠ 2) :
    (Matrix.of fun r c : Fin 3 =>
      powModSeven ω ((![1, 2, 4] r : ZMod 7) * (![1, 2, 4] c : ZMod 7))).det ≠ 0 := by
  intro h0
  rw [Matrix.det_fin_three] at h0
  change ω ^ 1 * ω ^ 4 * ω ^ 2 - ω ^ 1 * ω ^ 1 * ω ^ 1 - ω ^ 2 * ω ^ 2 * ω ^ 2 +
    ω ^ 2 * ω ^ 1 * ω ^ 4 + ω ^ 4 * ω ^ 2 * ω ^ 1 - ω ^ 4 * ω ^ 4 * ω ^ 4 = 0 at h0
  have h27 : (2 : K) * 7 = 0 := by
    linear_combination (3 - (ω + ω ^ 2 + ω ^ 4)) * h0 -
      ((3 - ω ^ 5) * (3 - (ω + ω ^ 2 + ω ^ 4)) + (3 + ω + ω ^ 2 + ω ^ 3)) * hω.pow_eq_one +
      2 * geom_sum_seven_eq_zero hω
  exact mul_ne_zero (fun h => hchar2 (CharP.ringChar_of_prime_eq_zero Nat.prime_two h))
    (fun h => ringChar_ne_of_isPrimitiveRoot_prime Nat.prime_seven hω
      (CharP.ringChar_of_prime_eq_zero Nat.prime_seven h)) h27

private theorem det_submatrix_seven_three_of_ap {ω : K}
    (hω : IsPrimitiveRoot ω 7) {x y : Fin 3 → ZMod 7} (hy : Function.Injective y)
    {a d : ZMod 7} (hd : d ≠ 0) (σ : Equiv.Perm (Fin 3))
    (hx : ∀ r : Fin 3, x (σ r) = a + (r.val : ZMod 7) * d) :
    (Matrix.of fun r c : Fin 3 => powModSeven ω (x r * y c)).det ≠ 0 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  intro hA0
  have hdet0 : ((Matrix.of fun r c => powModSeven ω (x r * y c)).submatrix σ id).det = 0 := by
    rw [Matrix.det_permute, hA0, mul_zero]
  have hsub : (Matrix.of fun r c => powModSeven ω (x r * y c)).submatrix σ id =
      Matrix.of fun r c => powModSeven ω (a * y c) *
        (Matrix.vandermonde fun c' : Fin 3 => powModSeven ω (d * y c'))ᵀ r c := by
    ext r c
    simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply, hx r, add_mul, powModSeven_add hω.pow_eq_one,
      powModSeven_pow hω.pow_eq_one]
    congr 2
    ring
  rw [hsub, Matrix.det_mul_row, Matrix.det_transpose] at hdet0
  exact mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (hω.ne_zero Nat.prime_seven.ne_zero))
    (Matrix.det_vandermonde_ne_zero_iff.mpr fun c₁ c₂ heq =>
      hy (mul_left_cancel₀ hd (ZMod.val_injective 7
        (hω.pow_inj (d * y c₁).val_lt (d * y c₂).val_lt heq)))) hdet0

private theorem det_submatrix_seven_three_ne_zero {ω : K}
    (hω : IsPrimitiveRoot ω 7) (hchar2 : ringChar K ≠ 2) {f g : Fin 3 → Fin 7}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ((rootDFTMatrix K 7 ω).submatrix f g).det ≠ 0 := by
  have hcop : ∀ z : ZMod 7, z ≠ 0 → Nat.Coprime z.val 7 := by decide
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hω0 : ω ≠ 0 := hω.ne_zero Nat.prime_seven.ne_zero
  let x : Fin 3 → ZMod 7 := (ZMod.finEquiv 7) ∘ f
  let y : Fin 3 → ZMod 7 := (ZMod.finEquiv 7) ∘ g
  have hx : Function.Injective x := (ZMod.finEquiv 7).injective.comp hf
  have hy : Function.Injective y := (ZMod.finEquiv 7).injective.comp hg
  rw [show (rootDFTMatrix K 7 ω).submatrix f g =
      Matrix.of fun r c : Fin 3 => powModSeven ω (x r * y c) from Matrix.ext fun r c => by
    rw [Matrix.submatrix_apply, rootDFTMatrix_apply, Matrix.of_apply,
      powModSeven_eq_pow hω.pow_eq_one, Nat.cast_mul]
    exact congrArg (powModSeven ω) (congrArg₂ (· * ·) (ZMod.natCast_zmod_val (x r))
      (ZMod.natCast_zmod_val (y c)))]
  rcases classify_inj_fin3_zmod7 x hx with ⟨a, d, σ, hd, hxσ⟩ | ⟨a, s, σ₁, hs, hxσ⟩
  · exact det_submatrix_seven_three_of_ap hω hy hd σ hxσ
  · rcases classify_inj_fin3_zmod7 y hy with ⟨b, d, τ, hd, hyτ⟩ | ⟨b, t, σ₂, ht, hyσ⟩
    · rw [← Matrix.det_transpose, show (Matrix.of fun r c : Fin 3 => powModSeven ω (x r * y c))ᵀ =
          Matrix.of fun c r => powModSeven ω (y c * x r) from
        Matrix.ext fun c r => by simp [mul_comm]]
      exact det_submatrix_seven_three_of_ap hω hx hd τ hyτ
    · let ω' : K := powModSeven ω (s * t)
      have hω' : IsPrimitiveRoot ω' 7 := hω.pow_of_coprime (s * t).val (hcop _ (mul_ne_zero hs ht))
      let v : Fin 3 → ZMod 7 := ![1, 2, 4]
      intro hA0
      have hdet0 : ((Matrix.of fun r c => powModSeven ω (x r * y c)).submatrix σ₁ σ₂).det = 0 := by
        change (((Matrix.of fun r c => powModSeven ω (x r * y c)).submatrix id σ₂).submatrix
          σ₁ id).det = 0
        rw [Matrix.det_permute, Matrix.det_permute', hA0, mul_zero, mul_zero]
      have hsub : (Matrix.of fun r c => powModSeven ω (x r * y c)).submatrix σ₁ σ₂ =
          Matrix.of fun r c => powModSeven ω ((a + v r * s) * b) *
            (Matrix.of fun r' c' => powModSeven ω (a * (v c' * t)) *
              (Matrix.of fun r'' c'' => powModSeven ω' (v r'' * v c'')) r' c') r c := by
        ext r c
        simp only [Matrix.submatrix_apply, Matrix.of_apply, hxσ r, hyσ c]
        rw [show (a + v r * s) * (b + v c * t) =
            (a + v r * s) * b + (a * (v c * t) + (s * t) * (v r * v c)) by ring,
          powModSeven_add hω.pow_eq_one, powModSeven_add hω.pow_eq_one]
        congr 2
        exact ((powModSeven_pow hω.pow_eq_one (s * t) (v r * v c).val).trans (by simp)).symm
      rw [hsub, Matrix.det_mul_column, Matrix.det_mul_row] at hdet0
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hω0)
        (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hω0)
          (det_fano_ne_zero hω' hchar2)) hdet0

private theorem not_isTotallyRegular_seven_of_cubic_sum_zero {ζ : K}
    (hζ7 : ζ ^ 7 = 1) (c : ℕ)
    (hg : Function.Injective fun j : Fin 3 =>
      (⟨(c * (![1, 2, 4] j : Fin 7).val) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7))
    (hsum : ζ ^ c + (ζ ^ c) ^ 2 + (ζ ^ c) ^ 4 = 0) :
    ¬ (rootDFTMatrix K 7 ζ).IsTotallyRegular := by
  intro hreg
  let f : Fin 3 → Fin 7 := ![1, 2, 4]
  let g : Fin 3 → Fin 7 := fun j => ⟨(c * (f j).val) % 7, Nat.mod_lt _ (by decide)⟩
  refine hreg 3 f g (by decide) hg
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun _ => 1, fun h0 => one_ne_zero (congrFun h0 0), ?_⟩)
  ext r
  have hterm (j : Fin 3) :
      ζ ^ ((f r).val * (g j).val) = (ζ ^ c) ^ (((f r).val * (f j).val) % 7) := by
    rw [← pow_mul, powModSeven_eq_pow hζ7, powModSeven_eq_pow hζ7]
    congr 1
    simp only [g, Nat.cast_mul, ZMod.natCast_mod]
    ring
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.submatrix_apply, rootDFTMatrix_apply, mul_one, hterm]
  rcases (by decide : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2) r with rfl | rfl | rfl <;>
    simp only [show (f 0).val = 1 from rfl, show (f 1).val = 2 from rfl,
      show (f 2).val = 4 from rfl] <;>
    linear_combination hsum

/-- **All-field `p = 7` characteristic dichotomy:** for every field `K` and primitive `7`-th root
of unity `ζ : K`, `rootDFTMatrix K 7 ζ` is totally regular if and only if `ringChar K ≠ 2`. -/
theorem isTotallyRegular_rootDFTMatrix_seven_iff {ζ : K}
    (hζ : IsPrimitiveRoot ζ 7) :
    (rootDFTMatrix K 7 ζ).IsTotallyRegular ↔ ringChar K ≠ 2 := by
  refine ⟨fun hreg hc2 => ?_, fun hchar2 k f g hf hg => ?_⟩
  · have h2 : (2 : K) = 0 := by simpa [hc2] using ringChar.Nat.cast_ringChar (R := K)
    have hprod : (ζ + ζ ^ 2 + ζ ^ 4) * (ζ ^ 3 + ζ ^ 5 + ζ ^ 6) = 0 := by
      linear_combination (ζ ^ 3 + ζ ^ 2 + ζ + 3) * hζ.pow_eq_one + geom_sum_seven_eq_zero hζ + h2
    rcases mul_eq_zero.mp hprod with hη | hη'
    · exact not_isTotallyRegular_seven_of_cubic_sum_zero hζ.pow_eq_one 1 (by decide)
        (by linear_combination hη) hreg
    · exact not_isTotallyRegular_seven_of_cubic_sum_zero hζ.pow_eq_one 3 (by decide)
        (by linear_combination hη' + ζ ^ 5 * hζ.pow_eq_one) hreg
  · have hkp : k ≤ 7 := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    by_cases hk : k ≤ 2 ∨ 7 - 2 ≤ k
    · exact det_submatrix_rootDFTMatrix_prime_ne_zero_of_border Nat.prime_seven hζ hkp hk hf hg
    · rcases (by omega : k = 3 ∨ k = 4) with rfl | rfl
      · exact det_submatrix_seven_three_ne_zero hζ hchar2 hf hg
      · exact det_submatrix_rootDFTMatrix_of_compl (k := 4) Nat.prime_seven hζ
          (fun _ _ => det_submatrix_seven_three_ne_zero hζ.inv hchar2) hf hg

end PrimeSeven

end Cslib.ForMathlib.Matrix
