/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.List.TwoBitTable
public import CslibFrontier.Foundations.Data.List.UnaryCode
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix-power bounds, threshold instances, and binary encoding

This module defines the nonnegative matrix-power bounds and the catalytic matrix-power threshold
language `Cslib.Complexity.MatPowThreshold`:

* `Cslib.Complexity.natMatrix_pow_le`, `Cslib.Complexity.natMatrix_pow_lt_two_pow`: entrywise and
  power-of-two upper bounds for powers of `{0, 1, 2}` nonnegative integer matrices.
* `Cslib.Complexity.blockMatrix_pow_spec`: block-augmented `(K + 1) × (K + 1)` matrix powering when
  the bottom row vanishes.
* `Cslib.Complexity.MatPowThresholdInstance`, `Cslib.Complexity.encMatPowThreshold`,
  `Cslib.Complexity.MatPowThreshold`: `{0, 1, 2}` matrix-power threshold instances, their injective
  unary-header plus row-major two-bit encoding, and the strict threshold language
  `2 ^ I.thr < (I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)) I.s I.t`.

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.Complexity

/-! ### Shared nonnegative-matrix power bounds and block-matrix powering -/

/-- Entrywise upper bound for powers of a nonnegative integer matrix with entries `≤ c`. -/
theorem natMatrix_pow_le {n c : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (hA : ∀ u v, A u v ≤ c) :
    ∀ (L : ℕ) (_ : 1 ≤ L) (u v : Fin n), (A ^ L) u v ≤ c ^ L * n ^ (L - 1)
  | 0, hL, _, _ => absurd hL (by decide)
  | 1, _, u, v => by simpa using hA u v
  | L + 2, _, u, v => by
    rw [pow_succ, Matrix.mul_apply]
    calc ∑ w : Fin n, (A ^ (L + 1)) u w * A w v
        ≤ ∑ _w : Fin n, (c ^ (L + 1) * n ^ L) * c :=
          Finset.sum_le_sum fun w _ =>
            Nat.mul_le_mul (natMatrix_pow_le A hA (L + 1) (by omega) u w) (hA w v)
      _ = c ^ (L + 2) * n ^ (L + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ,
            pow_succ]
          ring

/-- Power-of-two upper bound for powers of a `{0, 1, 2}`-valued `n × n` nonnegative integer matrix:
whenever `L * (Nat.clog 2 n + 1) < bitW`, every entry of `A ^ L` is `< 2 ^ bitW`. -/
theorem natMatrix_pow_lt_two_pow {n L bitW : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (hA : ∀ u v, A u v ≤ 2) (hW : L * (Nat.clog 2 n + 1) < bitW)
    (u v : Fin n) : (A ^ L) u v < 2 ^ bitW := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have h1 : (1 : Matrix (Fin n) (Fin n) ℕ) u v ≤ 2 ^ 0 := by
      by_cases h : u = v <;> simp [Matrix.one_apply, h]
    simpa only [pow_zero] using
      lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by decide) (by simpa using hW))
  · calc (A ^ L) u v
        ≤ 2 ^ L * n ^ (L - 1) := natMatrix_pow_le A hA L hL u v
      _ ≤ 2 ^ L * n ^ L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fin.pos u) (by omega))
      _ ≤ 2 ^ L * (2 ^ Nat.clog 2 n) ^ L :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) L)
      _ = 2 ^ (L * (Nat.clog 2 n + 1)) := by
          rw [← pow_mul, ← pow_add, mul_add, mul_one, add_comm, mul_comm]
      _ < 2 ^ bitW := Nat.pow_lt_pow_right (by decide) hW

/-- Block-augmented `(K + 1) × (K + 1)` matrix powering: when the bottom row `Fin.last K` of `A`
is identically zero, for every `L ≥ 1`, `A ^ L` has top-left block `C ^ L`, last column
`C ^ (L - 1) *ᵥ e`, and bottom row `0`. -/
theorem blockMatrix_pow_spec {K : ℕ} (A : Matrix (Fin (K + 1)) (Fin (K + 1)) ℕ)
    (hlast : ∀ v : Fin (K + 1), A (Fin.last K) v = 0) :
    let C : Matrix (Fin K) (Fin K) ℕ := Matrix.of fun u v => A u.castSucc v.castSucc
    let e : Fin K → ℕ := fun u => A u.castSucc (Fin.last K)
    ∀ L : ℕ, 1 ≤ L →
      (∀ u v : Fin K, (A ^ L) u.castSucc v.castSucc = (C ^ L) u v) ∧
      (∀ u : Fin K, (A ^ L) u.castSucc (Fin.last K) = Matrix.mulVec (C ^ (L - 1)) e u) ∧
      (∀ v : Fin (K + 1), (A ^ L) (Fin.last K) v = 0) := by
  intro C e L
  induction L with
  | zero =>
    intro hL
    exact absurd hL (by decide)
  | succ L ih =>
    intro _
    cases L with
    | zero => exact ⟨fun _ _ => by simp [C], fun _ => by simp [e], fun v => by simpa using hlast v⟩
    | succ L =>
      obtain ⟨ihCC, _, ihLast⟩ := ih (by omega)
      refine ⟨fun u v => ?_, fun u => ?_, fun v => ?_⟩
      · conv_lhs =>
          rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_castSucc, hlast, mul_zero, add_zero]
        conv_rhs => rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun w _ => congrArg (· * _) (ihCC u w)
      · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_castSucc, hlast, mul_zero, add_zero]
        exact Finset.sum_congr rfl fun w _ => congrArg (· * _) (ihCC u w)
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun w _ => by rw [ihLast w, zero_mul]

/-! ### Matrix-power threshold instances and binary encoding -/

/-- An instance of the catalytic matrix-power threshold problem: an `n × n` matrix with entries in
`{0, 1, 2}`, source `s`, target `t`, positive step parameter `steps` (power `2 ^ Nat.clog 2 steps`),
and threshold exponent `thr` testing `2 ^ thr < (A ^ (2 ^ Nat.clog 2 steps)) s t`. -/
structure MatPowThresholdInstance where
  /-- Matrix dimension. -/
  n : ℕ
  /-- Matrix entries in `{0, 1, 2}`. -/
  entry : Fin n → Fin n → Fin 3
  /-- Source row index. -/
  s : Fin n
  /-- Target column index. -/
  t : Fin n
  /-- Step parameter (the matrix is raised to `2 ^ Nat.clog 2 steps`). -/
  steps : ℕ
  /-- Positivity of `steps`. -/
  stepsPos : 0 < steps
  /-- Threshold exponent testing `2 ^ thr < (A ^ (2 ^ Nat.clog 2 steps)) s t`. -/
  thr : ℕ

namespace MatPowThresholdInstance

open Cslib.ForMathlib.List (twoBitTable length_twoBitTable getD_twoBitTable count_twoBitTable)

variable (I : MatPowThresholdInstance)

/-- Every instance has positive matrix dimension `0 < I.n`. -/
theorem n_pos : 0 < I.n := Fin.pos I.s

/-- The `n × n` matrix of `I` over an arbitrary semiring `R`. -/
@[expose] def toMatrix (R : Type*) [Semiring R] : Matrix (Fin I.n) (Fin I.n) R :=
  Matrix.of fun u v => (I.entry u v).val

/-- Bit width `2 ^ ⌈log₂ steps⌉ * (⌈log₂ n⌉ + 1) + thr + 2`, strictly exceeding both `I.thr + 1`
and the bit length of every entry of `I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)`. -/
@[expose] def bitWidth : ℕ :=
  2 ^ Nat.clog 2 I.steps * (Nat.clog 2 I.n + 1) + I.thr + 2

/-- Header length `n + s + t + steps + thr + 5` preceding the two-bit matrix body. -/
@[expose] def headerLen : ℕ :=
  I.n + I.s + I.t + I.steps + I.thr + 5

/-- Total `{0, 1, 2}` entry lookup on natural indices (returning `0` out of range). -/
@[expose] def entryNat (u v : ℕ) : ℕ :=
  if h : u < I.n ∧ v < I.n then (I.entry ⟨u, h.1⟩ ⟨v, h.2⟩).val else 0

/-- Row-major two-bit encoding of the matrix body of `I`. -/
@[expose] def matrixBits : List Bool :=
  twoBitTable I.n I.entryNat

/-- Unary header `1^n 0 1^s 0 1^t 0 1^steps 0 1^thr 0` followed by `I.matrixBits`. -/
@[expose] def encode : List Bool :=
  List.unaryCode I.n ++ List.unaryCode I.s ++ List.unaryCode I.t ++
    List.unaryCode I.steps ++ List.unaryCode I.thr ++ I.matrixBits

/-- Total length of `I.encode`: unary header length plus `2 * I.n ^ 2` matrix bits. -/
theorem length_encode : I.encode.length = I.headerLen + 2 * I.n ^ 2 := by
  simp only [encode, headerLen, matrixBits, List.unaryCode, List.length_append,
    List.length_replicate, List.length_singleton, length_twoBitTable]
  omega

/-- Injectivity of `MatPowThresholdInstance.encode`. -/
theorem encode_injective : Function.Injective MatPowThresholdInstance.encode := by
  rintro ⟨n₁, e₁, s₁, t₁, st₁, hst₁, thr₁⟩ ⟨n₂, e₂, s₂, t₂, st₂, hst₂, thr₂⟩ h
  simp only [encode, List.unaryCode, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hn, h1⟩ := List.replicate_true_append_false_inj h
  obtain ⟨hs, h2⟩ := List.replicate_true_append_false_inj h1
  obtain ⟨ht, h3⟩ := List.replicate_true_append_false_inj h2
  obtain ⟨hsteps, h4⟩ := List.replicate_true_append_false_inj h3
  obtain ⟨hthr, hmat⟩ := List.replicate_true_append_false_inj h4
  subst hn hsteps hthr
  obtain rfl : s₁ = s₂ := Fin.ext hs
  obtain rfl : t₁ = t₂ := Fin.ext ht
  congr 1
  funext u v
  let f (e : Fin n₁ → Fin n₁ → Fin 3) (a b : ℕ) : ℕ :=
    if h : a < n₁ ∧ b < n₁ then (e ⟨a, h.1⟩ ⟨b, h.2⟩).val else 0
  have hf (e : Fin n₁ → Fin n₁ → Fin 3) : f e u v ≤ 2 := by
    simp only [f, u.isLt, v.isLt, and_self, ↓reduceDIte]
    omega
  have h1' := count_twoBitTable n₁ (f e₁) u v (hf e₁)
  rw [show twoBitTable n₁ (f e₁) = twoBitTable n₁ (f e₂) from hmat] at h1'
  exact Fin.ext (by
    simpa [f, u.isLt, v.isLt] using
      h1'.symm.trans (count_twoBitTable n₁ (f e₂) u v (hf e₂)))

/-- Indexing `I.encode` at row-major entry `(u, v)` and bit `b : Fin 2` yields the threshold bit
`decide (b.val < (I.entry u v).val)`. -/
theorem getElem?_encode_entry (u v : Fin I.n) (b : Fin 2) :
    I.encode[I.headerLen + (2 * (u.val * I.n + v.val) + b.val)]? =
      some (decide (b.val < (I.entry u v).val)) := by
  have hhdr : (List.unaryCode I.n ++ List.unaryCode I.s ++ List.unaryCode I.t ++
      List.unaryCode I.steps ++ List.unaryCode I.thr).length = I.headerLen := by
    simp only [headerLen, List.length_append, List.length_unaryCode]
    omega
  rw [encode, ← hhdr, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hlt : 2 * (u.val * I.n + v.val) + b.val < (twoBitTable I.n I.entryNat).length := by
    rw [length_twoBitTable]
    have : u.val * I.n + v.val < I.n * I.n := by nlinarith [u.isLt, v.isLt]
    nlinarith [b.isLt]
  have hget := getD_twoBitTable I.n I.entryNat u v b
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hget
  dsimp only [matrixBits]
  rw [List.getElem?_eq_getElem hlt]
  simpa [entryNat, u.isLt, v.isLt] using congrArg some hget

end MatPowThresholdInstance

/-- Unary header `1^n 0 1^s 0 1^t 0 1^steps 0 1^thr 0` plus row-major two-bit matrix encoding of
`MatPowThresholdInstance`. Encoding the scalar parameters in unary keeps `bitWidth` and
`2 ^ Nat.clog 2 steps` polynomial in the input length. -/
@[expose] def encMatPowThreshold : MatPowThresholdInstance ↪ List Bool where
  toFun := MatPowThresholdInstance.encode
  inj' := MatPowThresholdInstance.encode_injective

@[simp] theorem encMatPowThreshold_apply (I : MatPowThresholdInstance) :
    encMatPowThreshold I = I.encode := rfl

/-- **Matrix-power threshold language**: instances where
`2 ^ I.thr < (I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)) I.s I.t`. -/
@[expose] def MatPowThreshold : Set MatPowThresholdInstance :=
  {I | 2 ^ I.thr < (I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)) I.s I.t}

@[simp] theorem mem_MatPowThreshold (I : MatPowThresholdInstance) :
    I ∈ MatPowThreshold ↔ 2 ^ I.thr < (I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)) I.s I.t :=
  Iff.rfl

end Cslib.Complexity
