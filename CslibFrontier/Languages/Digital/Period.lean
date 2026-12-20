/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Matrix
public import CslibFrontier.Foundations.FieldTheory.Finite.PrimitivePolynomial
public import Mathlib.Dynamics.PeriodicPts.Lemmas
import CslibFrontier.Foundations.FieldTheory.Finite.PolynomialExponent
import CslibFrontier.Foundations.LinearAlgebra.Matrix.IterateMulVec
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Companion matrices and the periods of linear feedback shift registers

A linear feedback shift register (LFSR) with feedback polynomial
`p = X ^ n + c_{n-1} X ^ (n-1) + ... + c_0` over `𝔽₂` is a netlist whose state matrix
(`Cslib.Digital.Netlist.stateMatrix`) is a companion matrix of `p`:

* **Fibonacci form** (`Cslib.Digital.companion`): flip-flop `i < n - 1` takes the state of
  flip-flop `i + 1`, and flip-flop `n - 1` the sum of the states `j` with `c_j = 1`. The register
  holds `n` consecutive terms of a sequence with `s_{t+n} = sum_j c_j s_{t+j}`.
* **Galois form** (the transpose of `companion n c`): flip-flop `0` takes `c_0` times the state
  of flip-flop `n - 1`, and flip-flop `i > 0` the state of flip-flop `i - 1` plus `c_i` times
  that of `n - 1`.
  The state is the remainder of a polynomial modulo `p`, multiplied by `X` in each cycle.

A netlist's state matrix is a companion matrix of a code `p` (`Cslib.polyOfCode`) when it equals
`companion n p.testBit` (or its transpose), a matrix identity that `decide` checks. Both forms
satisfy their polynomial (`Cslib.Digital.aeval_companion`,
`Cslib.Digital.aeval_companion_transpose`).

**Periods.** For a matrix `C` with `P(C) = 0` and `P` irreducible, the minimal period of every
nonzero state equals the multiplicative order of `X` modulo `P`: the map `g ↦ g(C)` from `K[X]`
sends every `g` coprime to `P` to an invertible matrix, so `(C ^ t - 1) x = 0` with `x ≠ 0`
forces that `P` divides `X ^ t - 1` (`Cslib.Digital.minimalPeriod_mulVec`). Both sides follow
Mathlib's conventions, in which the value `0` means that there is no positive return: for
`P = X` the root is `0`, of order `0`, and `C` may be the zero matrix, whose nonzero states
never return. With the order certified as
`2 ^ n - 1` (`Cslib.checkOrder`, with Pratt certificates or Lucas-Lehmer), an LFSR has period
`2 ^ n - 1` from every nonzero state (`Cslib.Digital.Netlist.minimalPeriod_step_of_primitive`).

**Similarity.** A matrix `T` with a left inverse and `T C₁ = C₂ T` carries the orbits of `C₁` to
those of `C₂` (`Cslib.Digital.minimalPeriod_mulVec_of_similar`), and every linear readout of a
sequence of one is a linear readout of the other (`Cslib.Digital.readout_of_similar`): for a
Fibonacci and a Galois implementation of one polynomial, the two families of output sequences
coincide. A concrete `T` is a certificate that `decide` checks.

**Combined periods.** A pair of systems run together returns after the least common multiple of
their periods (Mathlib's `Function.minimalPeriod_prodMap`). A period `2 ^ n - 1` is odd, so it is
coprime to every power of two, and the combined period with a modulator of period `2 ^ k` is the
product.

## Main definitions

* `Cslib.Digital.companion`: the companion matrix in Fibonacci form.
* `Cslib.Digital.ofRows`: a matrix of bits from its rows as bit masks.

## Main results

* `Cslib.Digital.aeval_companion`, `Cslib.Digital.aeval_companion_transpose`.
* `Cslib.Digital.minimalPeriod_mulVec`: the period of a nonzero state is the order of `X`.
* `Cslib.Digital.Netlist.minimalPeriod_step`,
  `Cslib.Digital.Netlist.minimalPeriod_step_of_primitive`,
  `Cslib.Digital.Netlist.isPeriodicPt_step`.
* `Cslib.Digital.minimalPeriod_mulVec_of_similar`, `Cslib.Digital.readout_of_similar`.
-/

@[expose] public section

namespace Cslib.Digital

open Polynomial Matrix Function
open Cslib.ForMathlib.Matrix (iterate_mulVec)

/-- **The companion matrix in Fibonacci form** of `X ^ n + sum_{j < n} c_j X ^ j`: row `i < n - 1`
is the unit row `i + 1`, and row `n - 1` is `c_0, ..., c_{n-1}`. -/
def companion (n : ℕ) (c : ℕ → Bool) : Matrix (Fin n) (Fin n) Bool :=
  of fun i j => if i.val + 1 < n then decide (j.val = i.val + 1) else c j

section Companion

variable {n : ℕ} {c : ℕ → Bool}

private theorem companion_mulVec_of_lt (y : Fin n → Bool) (i : ℕ) (h : i + 1 < n) :
    (companion n c *ᵥ y) ⟨i, by omega⟩ = y ⟨i + 1, h⟩ := by
  simp only [mulVec, dotProduct, companion, of_apply, h, ↓reduceIte]
  rw [Finset.sum_eq_single ⟨i + 1, h⟩]
  · simp only [decide_true]
    cases y ⟨i + 1, h⟩ <;> rfl
  · intro j _ hj
    have : j.val ≠ i + 1 := fun h' => hj (Fin.ext h')
    simp only [this, decide_false]
    cases y j <;> rfl
  · simp

private theorem companion_mulVec_last (y : Fin n → Bool) (hn : 0 < n) :
    (companion n c *ᵥ y) ⟨n - 1, by omega⟩ = ∑ j : Fin n, c j * y j := by
  simp only [mulVec, dotProduct, companion, of_apply, show ¬(n - 1 + 1 < n) by omega, ↓reduceIte]

/-- **The companion matrix satisfies its polynomial**:
`C ^ n + sum_{j < n} c_j C ^ j = 0` for `C = companion n c`. In Fibonacci form the register holds
consecutive terms of a sequence satisfying the recurrence, which gives the identity on every
state. -/
theorem aeval_companion_sum :
    companion n c ^ n + ∑ j ∈ Finset.range n, (c j : Bool) • companion n c ^ j = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact Fin.elim0 i
  set C := companion n c
  -- a matrix that kills every vector is zero
  suffices H : ∀ x : Fin n → Bool,
      (C ^ n + ∑ j ∈ Finset.range n, (c j : Bool) • C ^ j) *ᵥ x = 0 by
    ext i j
    have := congrFun (H (Pi.single j 1)) i
    simpa [mulVec_single] using this
  intro x
  let a : ℕ → Bool := fun t => (C ^ t *ᵥ x) ⟨0, hn⟩
  have hshift (t : ℕ) : C ^ (t + 1) *ᵥ x = C *ᵥ (C ^ t *ᵥ x) := by
    rw [pow_succ', mulVec_mulVec]
  have hA : ∀ i (hi : i < n) t, (C ^ t *ᵥ x) ⟨i, hi⟩ = a (t + i) := by
    intro i
    induction i with
    | zero => intro _ t; rfl
    | succ i ih =>
      intro hi t
      rw [← companion_mulVec_of_lt (c := c) (C ^ t *ᵥ x) i hi, ← hshift, ih (by omega),
        Nat.add_right_comm, Nat.add_assoc]
  have hrec (i : ℕ) : a (n + i) = ∑ j ∈ Finset.range n, c j * a (i + j) := by
    have h1 := hA (n - 1) (by omega) (i + 1)
    rw [show i + 1 + (n - 1) = n + i by omega, hshift, companion_mulVec_last _ hn] at h1
    rw [← h1, ← Fin.sum_univ_eq_sum_range (fun j => c j * a (i + j))]
    exact Finset.sum_congr rfl fun j _ => by rw [hA j j.isLt]
  funext i
  simp only [add_mulVec, sum_mulVec, smul_mulVec, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hA i i.isLt]
  have hcomm (j : ℕ) : a (j + i) = a (i + j) := by rw [Nat.add_comm]
  rw [hrec]
  simp only [hcomm]
  exact BooleanRing.add_self _

/-- The polynomial of the code `p`, over the bits `Bool`. -/
private theorem map_polyOfCode {p : ℕ} (hn : p.log2 = n) (hn0 : 0 < n) :
    (polyOfCode p).map BitString.bitEquiv.toRingHom =
      X ^ n + ∑ j ∈ Finset.range n, C (p.testBit j) * X ^ j := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hn; omega
  ext k
  simp only [coeff_map, coeff_polyOfCode, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul]
  rcases lt_trichotomy k n with hk | rfl | hk
  · rw [Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj]) (by simp [hk])]
    simp [hk.ne]
  · rw [Finset.sum_eq_zero (fun j hj => by simp [(Finset.mem_range.1 hj).ne']), ← hn,
      Nat.testBit_log2 hp0]
    simp only [↓reduceIte]
    rfl
  · rw [Finset.sum_eq_zero (fun j hj => by
      simp [show k ≠ j by have := Finset.mem_range.1 hj; omega]),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right two_pos (by omega)))]
    simp only [hk.ne', ↓reduceIte]
    rfl

/-- **The Fibonacci companion matrix of a code `p` of degree `n` satisfies `p`** over the bits. -/
theorem aeval_companion {p : ℕ} (hn : p.log2 = n) :
    aeval (companion n p.testBit) ((polyOfCode p).map BitString.bitEquiv.toRingHom) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · ext i; exact Fin.elim0 i
  rw [map_polyOfCode hn hn0, map_add, map_pow, aeval_X, map_sum]
  simp only [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]
  exact aeval_companion_sum

/-- **The Galois companion matrix**, the transpose, also satisfies `p`. -/
theorem aeval_companion_transpose {p : ℕ} (hn : p.log2 = n) :
    aeval (companion n p.testBit)ᵀ ((polyOfCode p).map BitString.bitEquiv.toRingHom) = 0 := by
  rw [aeval_eq_sum_range, ← transpose_zero, ← aeval_companion hn, aeval_eq_sum_range,
    transpose_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [transpose_smul, transpose_pow]

end Companion

/-! ### Periods -/

section Period

variable {ι S K : Type*} [Fintype ι] [DecidableEq ι] [CommRing S] [Field K]

/-- If `X ^ t = 1` modulo `P` and `f` kills `P`, then every vector returns under `f X` after `t`
steps. No irreducibility is needed. -/
theorem isPeriodicPt_mulVec_of_pow_eq_one (f : K[X] →+* Matrix ι ι S) {P : K[X]} (hfP : f P = 0)
    {t : ℕ} (ht : AdjoinRoot.root P ^ t = 1) (x : ι → S) : IsPeriodicPt (f X *ᵥ ·) t x := by
  rw [IsPeriodicPt, IsFixedPt, iterate_mulVec, ← map_pow]
  rw [← orderOf_dvd_iff_pow_eq_one, ← dvd_X_pow_sub_one_iff_orderOf_root_dvd] at ht
  obtain ⟨k, hk⟩ := ht
  have h1 : f (X ^ t) = 1 := by
    rw [← sub_eq_zero, ← map_one f, ← map_sub, hk, map_mul, hfP, zero_mul]
  rw [h1, one_mulVec]

/-- **The period of a nonzero state is the order of `X`.** If a ring homomorphism `f` from
`K[X]` to the square matrices kills an irreducible `P`, then a nonzero vector `x` returns under
`f X` after `t` steps exactly when `X ^ t = 1` modulo `P`. -/
theorem isPeriodicPt_mulVec_iff (f : K[X] →+* Matrix ι ι S) {P : K[X]} (hP : Irreducible P)
    (hfP : f P = 0) {x : ι → S} (hx : x ≠ 0) (t : ℕ) :
    IsPeriodicPt (f X *ᵥ ·) t x ↔ orderOf (AdjoinRoot.root P) ∣ t := by
  refine ⟨fun h => ?_, fun h =>
    isPeriodicPt_mulVec_of_pow_eq_one f hfP (orderOf_dvd_iff_pow_eq_one.1 h) x⟩
  rw [IsPeriodicPt, IsFixedPt, iterate_mulVec, ← map_pow] at h
  rw [← dvd_X_pow_sub_one_iff_orderOf_root_dvd]
  by_contra hdvd
  obtain ⟨u, v, huv⟩ := (hP.coprime_iff_not_dvd).2 hdvd
  have hz : f (X ^ t - 1) *ᵥ x = 0 := by
    rw [map_sub, sub_mulVec, h, map_one, one_mulVec, sub_self]
  apply hx
  have := congrArg (f · *ᵥ x) huv
  simp only [map_add, map_mul, hfP, mul_zero, zero_add, map_one, one_mulVec] at this
  rw [← this, ← mulVec_mulVec, hz, mulVec_zero]

/-- **The minimal period of a nonzero state is the order of `X` modulo `P`.** -/
theorem minimalPeriod_mulVec (f : K[X] →+* Matrix ι ι S) {P : K[X]} (hP : Irreducible P)
    (hfP : f P = 0) {x : ι → S} (hx : x ≠ 0) :
    minimalPeriod (f X *ᵥ ·) x = orderOf (AdjoinRoot.root P) := by
  refine Nat.dvd_antisymm ?_ ?_
  · exact isPeriodicPt_iff_minimalPeriod_dvd.1 <|
      (isPeriodicPt_mulVec_iff f hP hfP hx _).2 dvd_rfl
  · exact (isPeriodicPt_mulVec_iff f hP hfP hx _).1 (isPeriodicPt_minimalPeriod _ _)

end Period

/-- The evaluation of polynomials over `𝔽₂ = ZMod 2` at a matrix of bits. -/
private noncomputable def evalBits {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι Bool) :
    (ZMod 2)[X] →+* Matrix ι ι Bool :=
  (aeval M).toRingHom.comp (mapRingHom BitString.bitEquiv.toRingHom)

namespace Netlist

variable (N : Netlist)

/-- The step map from zero inputs of a netlist with an affine structure and `0` fixed is the
product with its state matrix. -/
theorem step_zero_eq_mulVec (hA : N.isAffine = true) (h0 : N.step 0 0 = 0) :
    N.step 0 = (N.stateMatrix *ᵥ ·) := by
  funext x
  rw [N.step_eq_mulVec hA, h0, mulVec_zero, zero_add, add_zero]

/-- **The period of an LFSR is the order of `X` modulo its feedback polynomial.** If a netlist
with an affine structure fixes `0`, its state matrix satisfies the polynomial of a code `p`, and
that polynomial is irreducible over `𝔽₂`, then every nonzero state returns exactly after the
order of `X` modulo `polyOfCode p`. -/
theorem minimalPeriod_step (hA : N.isAffine = true) (h0 : N.step 0 0 = 0) {p : ℕ}
    (hP : aeval N.stateMatrix ((polyOfCode p).map BitString.bitEquiv.toRingHom) = 0)
    (hirr : Irreducible (polyOfCode p)) {x : BitString N.regs} (hx : x ≠ 0) :
    minimalPeriod (N.step 0) x = orderOf (AdjoinRoot.root (polyOfCode p)) := by
  rw [N.step_zero_eq_mulVec hA h0, ← minimalPeriod_mulVec (evalBits N.stateMatrix) hirr hP hx]
  simp [evalBits]

/-- **Every state of an LFSR returns after `t` cycles when `X ^ t = 1` modulo its feedback
polynomial**, irreducible or not. -/
theorem isPeriodicPt_step (hA : N.isAffine = true) (h0 : N.step 0 0 = 0) {p : ℕ}
    (hP : aeval N.stateMatrix ((polyOfCode p).map BitString.bitEquiv.toRingHom) = 0) {t : ℕ}
    (ht : AdjoinRoot.root (polyOfCode p) ^ t = 1) (x : BitString N.regs) :
    IsPeriodicPt (N.step 0) t x := by
  have h := isPeriodicPt_mulVec_of_pow_eq_one (evalBits N.stateMatrix) hP ht x
  rw [N.step_zero_eq_mulVec hA h0]
  simpa [evalBits] using h

/-- **An LFSR with a primitive feedback polynomial has period `2 ^ n - 1` from every nonzero
state**, with primitivity certified by `Cslib.OrderCert.irreducible_and_orderOf_root` or
`Cslib.irreducible_and_orderOf_root_of_checkOrder`. -/
theorem minimalPeriod_step_of_primitive (hA : N.isAffine = true) (h0 : N.step 0 0 = 0) {p : ℕ}
    (hP : aeval N.stateMatrix ((polyOfCode p).map BitString.bitEquiv.toRingHom) = 0)
    (hprim : Irreducible (polyOfCode p) ∧
      orderOf (AdjoinRoot.root (polyOfCode p)) = 2 ^ p.log2 - 1)
    {x : BitString N.regs} (hx : x ≠ 0) :
    minimalPeriod (N.step 0) x = 2 ^ p.log2 - 1 := by
  rw [N.minimalPeriod_step hA h0 hP hprim.1 hx, hprim.2]

end Netlist

/-! ### Similarity -/

section Similar

/-- A square matrix of bits with its rows given as bit masks: entry `(i, j)` is bit `j` of row
`i`. A compact form for similarity certificates. -/
def ofRows (n : ℕ) (rows : List ℕ) : Matrix (Fin n) (Fin n) Bool :=
  of fun i j => (rows.getD i 0).testBit j

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {T T' C₁ C₂ : Matrix ι ι R}

/-- `T` carries the orbit of `x` under `C₁` to the orbit of `T x` under `C₂`. -/
private theorem pow_mulVec_of_similar (hs : T * C₁ = C₂ * T) (t : ℕ) (x : ι → R) :
    C₂ ^ t *ᵥ (T *ᵥ x) = T *ᵥ (C₁ ^ t *ᵥ x) := by
  rw [mulVec_mulVec, mulVec_mulVec, (SemiconjBy.pow_right hs t).eq]

/-- **Similar matrices have the same periods**: with `T' T = 1` and `T C₁ = C₂ T`, the state
`T x` has the same minimal period under `C₂` as `x` under `C₁`. -/
theorem minimalPeriod_mulVec_of_similar (hT : T' * T = 1) (hs : T * C₁ = C₂ * T) (x : ι → R) :
    minimalPeriod (C₂ *ᵥ ·) (T *ᵥ x) = minimalPeriod (C₁ *ᵥ ·) x := by
  have hiff (t : ℕ) : IsPeriodicPt (C₂ *ᵥ ·) t (T *ᵥ x) ↔ IsPeriodicPt (C₁ *ᵥ ·) t x := by
    simp only [IsPeriodicPt, IsFixedPt, iterate_mulVec, pow_mulVec_of_similar hs]
    constructor
    · intro h
      have := congrArg (T' *ᵥ ·) h
      simpa only [mulVec_mulVec, ← mul_assoc, hT, one_mul, one_mulVec] using this
    · intro h; rw [h]
  exact minimalPeriod_eq_minimalPeriod_iff.2 hiff

/-- **Similar matrices have the same readout sequences**: the readout `w` of the orbit of `x`
under `C₁` is the readout `w T'` of the orbit of `T x` under `C₂`, and conversely the readout
`w` of the orbit of `y` under `C₂` is the readout `w T` of the orbit of `T' y` under `C₁`. -/
theorem readout_of_similar (hT : T' * T = 1) (hs : T * C₁ = C₂ * T) (t : ℕ) :
    (∀ w x : ι → R, w ⬝ᵥ (C₁ ^ t *ᵥ x) = (w ᵥ* T') ⬝ᵥ (C₂ ^ t *ᵥ (T *ᵥ x))) ∧
      ∀ w y : ι → R, w ⬝ᵥ (C₂ ^ t *ᵥ y) = (w ᵥ* T) ⬝ᵥ (C₁ ^ t *ᵥ (T' *ᵥ y)) := by
  have hT' : T * T' = 1 := mul_eq_one_comm.1 hT
  refine ⟨fun w x => ?_, fun w y => ?_⟩
  · rw [pow_mulVec_of_similar hs, ← dotProduct_mulVec, mulVec_mulVec, hT, one_mulVec]
  · rw [← dotProduct_mulVec, ← pow_mulVec_of_similar hs]
    simp only [mulVec_mulVec, hT', mul_one]

end Similar

end Cslib.Digital
