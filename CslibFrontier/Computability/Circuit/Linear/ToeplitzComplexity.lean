/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Linear.FourierSize
public import CslibFrontier.Computability.Circuit.Linear.ToeplitzPacking
import CslibFrontier.Foundations.Data.ZMod.Basic

/-!
# Gate bounds for the cyclic Fourier blocks of a Toeplitz reduction

Assuming `Cslib.Circuits.FourierSizeBounds`, this module translates the algebraic packing identity
`decode_mul_circulant_mul_encode` into a `linearComplexity` inequality: a fan-in-two linear circuit
over `ZMod 2` for `J` copies of the trace circulant yields a splitting-field circuit for all
`J * k` long cyclic Fourier transforms, incurring only the cost of the two short-axis transforms.

## Main results

* `Cslib.Circuits.ToeplitzPacking.linearComplexity_shortFourier_le_of_fourierSizeBounds`:
  short-axis batched upper bound extracted from `FourierSizeBounds`.
* `Cslib.Circuits.ToeplitzPacking.fourier_le_batchCost_add_of_bounds`: gate-count inequality
  parameterized directly by a long-axis batched lower bound and short-axis upper bounds.
* `Cslib.Circuits.ToeplitzPacking.fourier_le_batchCost_add`: specialization to
  `FourierSizeBounds`.

## References

* [OpenAI, *The Logarithmic Exponent of Finite Fourier Transforms*][OpenAI2026FiniteFourier],
  Theorem 1.1
-/

public section

namespace Cslib.Circuits.ToeplitzPacking

variable {K : Type} [Field K] {c C : ℝ}
variable {n : ℕ} [NeZero n]

private theorem char_fin_mul (χ : AddChar (ZMod n) K) (x y : Fin n) :
    χ (ZMod.finEquiv n x * ZMod.finEquiv n y) = (χ 1) ^ (x.val * y.val) := by
  rw [← χ.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, Nat.cast_mul, ZMod.finEquiv_eq_natCast,
    ZMod.finEquiv_eq_natCast]

private theorem exists_cyclic_batchBlock {T : Type} [Fintype T] [DecidableEq T]
    (χ : T → AddChar (ZMod n) K) (hχ : ∀ t, IsPrimitiveRoot (χ t 1) n) :
    ∃ B : Fin (Fintype.card T) → FourierBlock.{0, 0} K n,
      linearComplexity (Matrix.blockDiagonal fun t => Matrix.of (fun x y : ZMod n => χ t (x * y))) =
        linearComplexity (batchMatrix B) := by
  let e := (Fintype.equivFin T).symm
  let f := (ZMod.finEquiv n).toEquiv
  let B (t : Fin (Fintype.card T)) : FourierBlock.{0, 0} K n :=
    { G := ZMod n
      admissible := admissible_zmod (hχ (e t))
      points := f
      frequencies := cyclicCharacterEquiv (hχ (e t))
      inverse := false }
  have hB (t : Fin (Fintype.card T)) : (B t).matrix = dftMatrix n (χ (e t) 1) :=
    reindex_fourierMatrix_zmod (hχ (e t))
  let M := Matrix.blockDiagonal fun t => Matrix.of (fun x y : ZMod n => χ t (x * y))
  have hM : Matrix.reindex (f.prodCongr e).symm (f.prodCongr e).symm M = batchMatrix B := by
    ext ⟨x, t⟩ ⟨y, u⟩
    change (if e t = e u then χ (e t) (f x * f y) else 0) =
      if t = u then (B t).matrix x y else 0
    by_cases h : t = u
    · subst u
      simpa only [↓reduceIte, hB, dftMatrix, Matrix.of_apply, f, RingEquiv.toEquiv_eq_coe,
        RingEquiv.coe_toEquiv] using char_fin_mul (χ (e t)) x y
    · simp only [ite_eq_right h, ite_eq_right (e.injective.ne h)]
  exact ⟨B, by rw [← hM, linearComplexity_reindex]⟩

/-- Under `FourierSizeBounds K c C`, the short-axis cyclic transform `shortFourier ψ` has linear
complexity at most `C * (n * ℓ) * (1 + log₂ ℓ)`. -/
theorem linearComplexity_shortFourier_le_of_fourierSizeBounds {ℓ : ℕ} [NeZero ℓ]
    (hF : FourierSizeBounds K c C) (hℓ : 2 ≤ ℓ) (ψ : AddChar (ZMod ℓ) K)
    (hψ : IsPrimitiveRoot (ψ 1) ℓ) :
    (linearComplexity (shortFourier (n := n) ψ) : ℝ) ≤
      C * ((n : ℝ) * ℓ) * (1 + Real.logb 2 ℓ) := by
  let F := Matrix.blockDiagonal (fun _ : ZMod n => Matrix.of fun x y : ZMod ℓ => ψ (x * y))
  let e := Equiv.prodComm (ZMod ℓ) (ZMod n)
  have he : Matrix.reindex e e F = shortFourier ψ := by
    ext ⟨x, i⟩ ⟨y, j⟩
    rfl
  rw [← he, linearComplexity_reindex]
  have hcard : 1 ≤ Fintype.card (ZMod n) := by
    rw [ZMod.card]
    exact Nat.pos_of_neZero _
  obtain ⟨B, hB⟩ := exists_cyclic_batchBlock (fun _ : ZMod n => ψ) (fun _ => hψ)
  rw [hB]
  simpa only [ZMod.card] using (hF B hcard hℓ).right

private theorem linearComplexity_encode_le {ℓ k : ℕ} [NeZero ℓ]
    (ρ : AddChar (ZMod n) K) (ψ : AddChar (ZMod ℓ) K)
    (u : ZMod n) (hdistinct : Function.Injective fun j : Fin k => (2 : ZMod ℓ) ^ j.val) :
    linearComplexity (encode (k := k) ρ ψ u) ≤ linearComplexity (shortFourier (n := n) ψ) := by
  let f : ZMod n × Fin k ↪ ZMod n × ZMod ℓ :=
    Function.Embedding.prodMap (Function.Embedding.refl _) ⟨_, hdistinct⟩
  have heq : encode (k := k) ρ ψ u =
      Matrix.of fun a b => 1 * (chirp ρ u b * (shortFourier (n := n) ψ).submatrix id f a b) := by
    ext a ⟨x, i⟩
    simp [encode, Matrix.mul_diagonal, mul_comm, f, frequency]
  rw [heq]
  exact (linearComplexity_diagonal_le _ (fun _ => 1) (chirp ρ u)).trans
    (linearComplexity_submatrix_le _ id f)

private theorem linearComplexity_decode_le {ℓ k : ℕ} [NeZero ℓ]
    (ρ : AddChar (ZMod n) K) (ψ : AddChar (ZMod ℓ) K) (u : ZMod n) :
    linearComplexity (decode (k := k) ρ ψ u) ≤ linearComplexity (shortFourier (n := n) (-ψ)) := by
  have heq : decode (k := k) ρ ψ u =
      Matrix.of fun a b =>
        chirp ρ u a * (1 * (shortFourier (n := n) (-ψ)).submatrix
          (frequency (n := n) (ℓ := ℓ) (k := k)) (Function.Embedding.refl _) a b) := by
    ext a b
    simp [decode, Matrix.diagonal_mul]
  rw [heq]
  exact (linearComplexity_diagonal_le _ (chirp ρ u) (fun _ => 1)).trans
    (linearComplexity_submatrix_le _ (frequency (n := n) (ℓ := ℓ) (k := k))
      (Function.Embedding.refl _))

private theorem linearComplexity_repeated_blocks {ι T J : Type}
    [Fintype ι] [Fintype T] [Fintype J] [DecidableEq T] [DecidableEq J]
    (M : T → Matrix ι ι K) :
    linearComplexity (Matrix.blockDiagonal fun _ : J => Matrix.blockDiagonal M) =
      linearComplexity (Matrix.blockDiagonal fun t : T × J => M t.1) := by
  let e := Equiv.prodAssoc ι T J
  have he : Matrix.reindex e e (Matrix.blockDiagonal fun _ : J => Matrix.blockDiagonal M) =
      Matrix.blockDiagonal (fun t : T × J => M t.1) := by
    ext ⟨x, t, j⟩ ⟨y, a, b⟩
    by_cases ht : t = a <;> by_cases hj : j = b <;>
      simp [e, Matrix.reindex_apply, Matrix.blockDiagonal_apply, ht, hj]
  rw [← he, linearComplexity_reindex]

variable {ℓ k J : ℕ} [NeZero ℓ] [Finite K] [Algebra (ZMod 2) K]

/-- Given any batched long-axis lower bound at order `n` and short-axis upper bounds at `ψ` and
`-ψ`, a circuit over `ZMod 2` for `J` copies of the trace convolution yields a splitting-field
circuit for all `J * k` long Fourier transforms, incurring only the cost of the two short-axis
transforms. -/
theorem fourier_le_batchCost_add_of_bounds (hnOdd : Nat.Coprime 2 n)
    (ρ : AddChar (ZMod n) K) (ψ : AddChar (ZMod ℓ) K)
    (hρ : IsPrimitiveRoot (ρ 1) n) (hψ : ψ.IsPrimitive)
    (hℓK : (ℓ : K) = 1) (hdegree : Module.finrank (ZMod 2) K = k)
    (hdistinct : Function.Injective fun j : Fin k => (2 : ZMod ℓ) ^ j.val)
    (u : ZMod n) (hu : u + u = 1)
    (hlong : ∀ {J' : ℕ} (B : Fin J' → FourierBlock.{0, 0} K n), 1 ≤ J' →
      c * ((J' : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb 2 n) ≤ (linearComplexity (batchMatrix B) : ℝ))
    (hshort : (linearComplexity (shortFourier (n := n) ψ) : ℝ) ≤
      C * ((n : ℝ) * ℓ) * (1 + Real.logb 2 ℓ))
    (hshortNeg : (linearComplexity (shortFourier (n := n) (-ψ)) : ℝ) ≤
      C * ((n : ℝ) * ℓ) * (1 + Real.logb 2 ℓ)) :
    c * ((J * k : ℕ) : ℝ) * (n : ℝ) * Real.sqrt (Real.logb 2 n) ≤
      (linearComplexity (Matrix.blockDiagonal fun _ : Fin J =>
          Matrix.circulant (kernel ρ ψ u)) : ℝ) +
        2 * C * (J : ℝ) * n * ℓ * (1 + Real.logb 2 ℓ) := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  have : Module.Finite (ZMod 2) K := Module.Finite.of_finite
  have hk : 0 < k := hdegree ▸ Module.finrank_pos
  let A := Matrix.circulant (kernel ρ ψ u)
  let φ := algebraMap (ZMod 2) K
  let E := encode (k := k) ρ ψ u
  let H := decode (k := k) ρ ψ u
  let χ (j : Fin k) := ρ ^ (2 ^ j.val)
  let L (j : Fin k) := Matrix.of (fun x y : ZMod n => χ j (x * y))
  have hpack : H * A.map φ * E = Matrix.blockDiagonal L :=
    decode_mul_circulant_mul_encode ρ hψ hℓK hdegree hdistinct u hu
  let B := Matrix.blockDiagonal fun _ : Fin J => A
  have hB : linearComplexity (Matrix.blockDiagonal fun _ : Fin J => A.map φ) ≤
      linearComplexity B := by
    rw [← Matrix.blockDiagonal_map _ _ (map_zero _)]
    exact linearComplexity_map_le B φ
  have hH : linearComplexity (Matrix.blockDiagonal fun _ : Fin J => H) ≤
      J * linearComplexity (shortFourier (n := n) (-ψ)) := by
    simpa only [Fintype.card_fin] using
      (linearComplexity_blockDiagonal_le (Fin J) H).trans
        (Nat.mul_le_mul_left _ (linearComplexity_decode_le ρ ψ u))
  have hE : linearComplexity (Matrix.blockDiagonal fun _ : Fin J => E) ≤
      J * linearComplexity (shortFourier (n := n) ψ) := by
    simpa only [Fintype.card_fin] using
      (linearComplexity_blockDiagonal_le (Fin J) E).trans
        (Nat.mul_le_mul_left _ (linearComplexity_encode_le ρ ψ u hdistinct))
  have hmul :
      linearComplexity (Matrix.blockDiagonal fun _ : Fin J => Matrix.blockDiagonal L) ≤
        J * linearComplexity (shortFourier (n := n) (-ψ)) + linearComplexity B +
          J * linearComplexity (shortFourier (n := n) ψ) := by
    have hbd :
        (Matrix.blockDiagonal fun _ : Fin J => Matrix.blockDiagonal L) =
          (Matrix.blockDiagonal fun _ : Fin J => H) *
            (Matrix.blockDiagonal fun _ : Fin J => A.map φ) *
            (Matrix.blockDiagonal fun _ : Fin J => E) := by
      rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
      simp only [hpack]
    rw [hbd]
    have h1 := linearComplexity_mul_le
      ((Matrix.blockDiagonal fun _ : Fin J => H) *
        (Matrix.blockDiagonal fun _ : Fin J => A.map φ))
      (Matrix.blockDiagonal fun _ : Fin J => E)
    have h2 := linearComplexity_mul_le
      (Matrix.blockDiagonal fun _ : Fin J => H)
      (Matrix.blockDiagonal fun _ : Fin J => A.map φ)
    omega
  rw [linearComplexity_repeated_blocks] at hmul
  have hprim (j : Fin k × Fin J) : IsPrimitiveRoot (χ j.1 1) n :=
    hρ.pow_of_coprime _ (hnOdd.pow_left _)
  have hcount : 1 ≤ Fintype.card (Fin k × Fin J) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_pos hk hJ
  obtain ⟨Blk, hBlk⟩ := exists_cyclic_batchBlock (fun j : Fin k × Fin J => χ j.1) hprim
  have hl : c * ((Fintype.card (Fin k × Fin J) : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb 2 n) ≤
      (linearComplexity (Matrix.blockDiagonal fun j : Fin k × Fin J => L j.1) : ℝ) := by
    rw [hBlk]
    exact hlong Blk hcount
  have hcost' : (linearComplexity (Matrix.blockDiagonal fun j : Fin k × Fin J => L j.1) : ℝ) ≤
      J * (linearComplexity (shortFourier (n := n) (-ψ)) : ℝ) + (linearComplexity B : ℝ) +
        J * (linearComplexity (shortFourier (n := n) ψ) : ℝ) := by
    exact_mod_cast hmul
  have hsize := hl.trans hcost'
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hsize ⊢
  have h1 := mul_le_mul_of_nonneg_left hshort (Nat.cast_nonneg J)
  have h2 := mul_le_mul_of_nonneg_left hshortNeg (Nat.cast_nonneg J)
  change _ ≤ (linearComplexity B : ℝ) + _
  linarith only [hsize, h1, h2]

/-- Conditional on `FourierSizeBounds`, a circuit over `ZMod 2` for `J` copies of the trace
convolution gives one splitting-field circuit for all `J * k` long Fourier transforms, incurring
only the cost of the two short-axis transforms. -/
theorem fourier_le_batchCost_add (hF : FourierSizeBounds K c C) (hn : 2 ≤ n) (hℓ : 2 ≤ ℓ)
    (hnOdd : Nat.Coprime 2 n)
    (ρ : AddChar (ZMod n) K) (ψ : AddChar (ZMod ℓ) K)
    (hρ : IsPrimitiveRoot (ρ 1) n) (hψroot : IsPrimitiveRoot (ψ 1) ℓ) (hψ : ψ.IsPrimitive)
    (hℓK : (ℓ : K) = 1) (hdegree : Module.finrank (ZMod 2) K = k)
    (hdistinct : Function.Injective fun j : Fin k => (2 : ZMod ℓ) ^ j.val)
    (u : ZMod n) (hu : u + u = 1) :
    c * ((J * k : ℕ) : ℝ) * (n : ℝ) * Real.sqrt (Real.logb 2 n) ≤
      (linearComplexity (Matrix.blockDiagonal fun _ : Fin J =>
          Matrix.circulant (kernel ρ ψ u)) : ℝ) +
        2 * C * (J : ℝ) * n * ℓ * (1 + Real.logb 2 ℓ) :=
  fourier_le_batchCost_add_of_bounds hnOdd ρ ψ hρ hψ hℓK hdegree hdistinct u hu
    (fun B hJ' => (hF B hJ' hn).left)
    (linearComplexity_shortFourier_le_of_fourierSizeBounds (n := n) hF hℓ ψ hψroot)
    (linearComplexity_shortFourier_le_of_fourierSizeBounds (n := n) hF hℓ (-ψ)
      (by simpa only [AddChar.neg_apply'] using hψroot.inv))

end Cslib.Circuits.ToeplitzPacking
