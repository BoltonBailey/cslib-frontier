/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.StepMachine
public import CslibFrontier.Foundations.Data.List.TwoBitTable
public import CslibFrontier.Foundations.Data.List.UnaryCode
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Catalytic.TransparentProgram
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.PowClog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalytic `ZMod (2 ^ m)` matrix powering and threshold extraction

This module generalizes the prime-free `ZMod (2 ^ m)` catalytic matrix-powering stack machine from
`CslibFrontier.Computability.Catalytic.TransparentProgram` to arbitrary `{0, 1, 2}`
nonnegative integer matrices and exact power-of-two threshold testing:

* **`Cslib.Complexity.MatPowThresholdInstance`**: an `n × n` matrix with entries in `{0, 1, 2}`,
  source `s`, target `t`, positive step parameter `steps` (power `2 ^ Nat.clog 2 steps`), and
  threshold exponent `thr`.
* **`Cslib.Complexity.MatPowThreshold`**: the threshold language
  `2 ^ I.thr < (I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)) I.s I.t`.
* **`Cslib.Complexity.matPowThresholdCatProgram`**: a 117-instruction, 28-register
  `CatalyticCounterProgram` computing `(I.toMatrix (ZMod (2 ^ m)) ^ (2 ^ d)) s t` via transparent
  commutator squaring, streaming the exact bits of the result from LSB to MSB using one clean carry
  register (`Cslib.Catalytic.extractBit_zmod_add`), deciding the strict threshold `2 ^ thr < val`,
  and restoring the entire catalytic tape bit-for-bit identically to its arbitrary initial content
  `τ`.
* **`Cslib.Complexity.MatPowThreshold_mem_CL`**:
  **`MatPowThreshold ∈ Cslib.Complexity.CL encMatPowThreshold`**,
  following Buhrman, Cleve, Koucký, Loff, and Speelman [BuhrmanCleveKouckyLoffSpeelman2014].

## Main definitions

* `Cslib.Complexity.MatPowThresholdInstance`: matrix-power threshold instance.
* `Cslib.Complexity.encMatPowThreshold`: unary-header plus row-major two-bit matrix encoding.
* `Cslib.Complexity.MatPowThreshold`: threshold language `2 ^ thr < (A ^ (2 ^ ⌈log₂ steps⌉)) s t`.
* `Cslib.Complexity.matPowThresholdCatProgram`: 117-instruction catalytic counter decider.

## Main results

* `Cslib.Complexity.matPowThresholdCatProgram_reaches`: catalytic execution with exact tape
  restoration and exact threshold verdict.
* `Cslib.Complexity.MatPowThreshold_mem_CL`:
  **`MatPowThreshold ∈ Cslib.Complexity.CL encMatPowThreshold`**.

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.CounterProgram _root_.Turing.CounterProgram.Expr
open Cslib.Catalytic
open CatalyticCounterProgram (Reaches)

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
  · rw [pow_zero]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℕ) u v ≤ 2 ^ 0 := by
      by_cases h : u = v <;> simp [Matrix.one_apply, h]
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by decide) (by simpa using hW))
  · have hnle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
    calc (A ^ L) u v
        ≤ 2 ^ L * n ^ (L - 1) := natMatrix_pow_le A hA L hL u v
      _ ≤ 2 ^ L * n ^ L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fin.pos u) (by omega))
      _ ≤ 2 ^ L * (2 ^ Nat.clog 2 n) ^ L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnle L)
      _ = 2 ^ (L * (Nat.clog 2 n + 1)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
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
  | zero => intro hL; omega
  | succ L ih =>
    intro _
    cases L with
    | zero =>
      refine ⟨fun u v => by simp [C], fun u => by simp [e], fun v => by simpa using hlast v⟩
    | succ L =>
      obtain ⟨ihCC, ihCL, ihLast⟩ := ih (by omega)
      refine ⟨fun u v => ?_, fun u => ?_, fun v => ?_⟩
      · conv_lhs =>
          rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_castSucc, hlast, mul_zero, add_zero]
        conv_rhs => rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun w _ => by rw [ihCC u w]; rfl
      · conv_lhs =>
          rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_castSucc, hlast, mul_zero, add_zero]
        simp only [Nat.add_sub_cancel, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun w _ => by rw [ihCC u w]
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun w _ => by rw [ihLast w, zero_mul]

/-! ### Matrix-power threshold instances, encoding, and `ZMod (2 ^ m)` bounds -/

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
  List.twoBitTable I.n I.entryNat

/-- Unary header `1^n 0 1^s 0 1^t 0 1^steps 0 1^thr 0` followed by `I.matrixBits`. -/
@[expose] def encode : List Bool :=
  List.unaryCode I.n ++ List.unaryCode I.s ++ List.unaryCode I.t ++
    List.unaryCode I.steps ++ List.unaryCode I.thr ++ I.matrixBits

theorem length_encode : I.encode.length = I.headerLen + 2 * I.n ^ 2 := by
  simp only [encode, headerLen, matrixBits, List.unaryCode, List.length_append,
    List.length_replicate, List.length_singleton, List.length_twoBitTable]
  omega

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
  have h1' := List.count_twoBitTable n₁
    (fun a b => if h : a < n₁ ∧ b < n₁ then (e₁ ⟨a, h.1⟩ ⟨b, h.2⟩).val else 0) u v
    (by simp only [u.isLt, v.isLt, and_self, ↓reduceDIte]; omega)
  have h2' := List.count_twoBitTable n₁
    (fun a b => if h : a < n₁ ∧ b < n₁ then (e₂ ⟨a, h.1⟩ ⟨b, h.2⟩).val else 0) u v
    (by simp only [u.isLt, v.isLt, and_self, ↓reduceDIte]; omega)
  rw [show List.twoBitTable n₁
      (fun a b => if h : a < n₁ ∧ b < n₁ then (e₁ ⟨a, h.1⟩ ⟨b, h.2⟩).val else 0) =
    List.twoBitTable n₁
      (fun a b => if h : a < n₁ ∧ b < n₁ then (e₂ ⟨a, h.1⟩ ⟨b, h.2⟩).val else 0) from hmat] at h1'
  exact Fin.ext (by simpa [u.isLt, v.isLt] using h1'.symm.trans h2')

private theorem getElem?_encode_entry (u v : Fin I.n) (b : Fin 2) :
    I.encode[I.headerLen + (2 * (u.val * I.n + v.val) + b.val)]? =
      some (decide (b.val < (I.entry u v).val)) := by
  have hhdr : (List.unaryCode I.n ++ List.unaryCode I.s ++ List.unaryCode I.t ++
      List.unaryCode I.steps ++ List.unaryCode I.thr).length = I.headerLen := by
    simp only [headerLen, List.length_append, List.length_unaryCode]
    omega
  rw [encode, ← hhdr, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hlt : 2 * (u.val * I.n + v.val) + b.val < I.matrixBits.length := by
    simp only [matrixBits, List.length_twoBitTable]
    have := u.isLt
    have := v.isLt
    have := b.isLt
    have : u.val * I.n + v.val < I.n * I.n := by nlinarith
    nlinarith
  have hget := List.getD_twoBitTable I.n I.entryNat u v b
  have hlt' : 2 * (u.val * I.n + v.val) + b.val < (List.twoBitTable I.n I.entryNat).length := hlt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt'] at hget
  rw [List.getElem?_eq_getElem hlt]
  simpa [matrixBits, entryNat, u.isLt, v.isLt] using congrArg some hget

private theorem toMatrix_pow_lt_two_pow_bitWidth (u v : Fin I.n) :
    (I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)) u v < 2 ^ I.bitWidth :=
  natMatrix_pow_lt_two_pow (I.toMatrix ℕ)
    (fun a b => Nat.le_of_lt_succ (I.entry a b).isLt)
    (by dsimp only [bitWidth]; omega) u v

private theorem zmod_toMatrix_pow_val (u v : Fin I.n) :
    ((I.toMatrix (ZMod (2 ^ I.bitWidth)) ^ (2 ^ Nat.clog 2 I.steps)) u v).val =
      (I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)) u v := by
  have : NeZero (2 ^ I.bitWidth) := ⟨(Nat.two_pow_pos _).ne'⟩
  have hmat : I.toMatrix (ZMod (2 ^ I.bitWidth)) =
      (I.toMatrix ℕ).map (Nat.castRingHom (ZMod (2 ^ I.bitWidth))) := by
    ext a b
    rfl
  rw [hmat, ← Matrix.map_pow, Matrix.map_apply]
  change (((I.toMatrix ℕ ^ (2 ^ Nat.clog 2 I.steps)) u v : ℕ) : ZMod (2 ^ I.bitWidth)).val = _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (I.toMatrix_pow_lt_two_pow_bitWidth u v)]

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

/-! ### Bit-level layout of `2 * d + 1` catalytic `n × n` matrices over `ZMod (2 ^ m)` -/

private abbrev flatAddr : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := flatMatAddr 0

private def addrExpr (r u v b : Expr) : Expr :=
  add (mul (add (mul (add (mul r (reg 0)) u) (reg 0)) v) (reg 8)) b

private abbrev entryBits (n m : ℕ) (cat : List Bool) (r u v : ℕ) : Fin m → Bool :=
  flatMatEntryBits 0 n m cat r u v

private abbrev decodeMats (n d m : ℕ) (cat : List Bool) :
    Fin (2 * d + 1) → Matrix (Fin n) (Fin n) (ZMod (2 ^ m)) :=
  decodeMatRegFile 0 n d m cat

/-! ### The 117-instruction, 28-register catalytic counter program for `MatPowThreshold` -/

/-- 7-instruction ripple-carry / ripple-borrow block starting at `base`, returning to `ret`. -/
private def rippleBlock (base ret : ℕ) : List CatInstr :=
  let a := addrExpr (reg 18) (reg 22) (reg 23) (reg 27)
  [ .lt (reg 27) (reg 8) (base + 1) ret,
    .catRead a (base + 2) (base + 4) ret,
    .catFlip a (base + 3),
    .lt (const 0) (reg 21) (base + 6) ret,
    .catFlip a (base + 5),
    .lt (const 0) (reg 21) ret (base + 6),
    .assign 27 (add (reg 27) (const 1)) base ]

/-- Polynomial catalytic tape length `(2 * N + 1) * N * (2 * N ^ 2 + 3 * N + 2)`. -/
private noncomputable def matPowThresholdCatPoly : Polynomial ℕ :=
  (Polynomial.C 2 * Polynomial.X + 1) * Polynomial.X *
    (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 2)

private theorem matPowThresholdCatPoly_eval (N : ℕ) :
    matPowThresholdCatPoly.eval N = (2 * N + 1) * N * (2 * N ^ 2 + 3 * N + 2) := by
  simp [matPowThresholdCatPoly]

/-- Complete 117-instruction, 28-register catalytic counter program deciding `MatPowThreshold`
over `ZMod (2 ^ m)` with exact bit-for-bit catalytic tape restoration. -/
def matPowThresholdCatProgram : CatalyticCounterProgram where
  registers := 28
  code :=
    -- 0..9: unary header reader (n, s, t, steps, thr into regs 0..4)
    [ .inRead (reg 0) 1 2 2,
      .assign 0 (add (reg 0) (const 1)) 0,
      .inRead (add (add (reg 0) (const 1)) (reg 1)) 3 4 4,
      .assign 1 (add (reg 1) (const 1)) 2,
      .inRead (add (add (add (reg 0) (reg 1)) (const 2)) (reg 2)) 5 6 6,
      .assign 2 (add (reg 2) (const 1)) 4,
      .inRead (add (add (add (add (reg 0) (reg 1)) (reg 2)) (const 3)) (reg 3)) 7 8 8,
      .assign 3 (add (reg 3) (const 1)) 6,
      .inRead (add (add (add (add (add (reg 0) (reg 1)) (reg 2)) (reg 3)) (const 4)) (reg 4))
        9 10 10,
      .assign 4 (add (reg 4) (const 1)) 8,
      -- 10..19: setup hdr, d = clog 2 steps, pow2 = 2^d, clogN = clog 2 n, m
      .assign 5 (add (add (add (add (add (reg 0) (reg 1)) (reg 2)) (reg 3)) (reg 4)) (const 5)) 11,
      .assign 7 (const 1) 12,
      .lt (reg 7) (reg 3) 13 15,
      .assign 6 (add (reg 6) (const 1)) 14,
      .assign 7 (mul (const 2) (reg 7)) 12,
      .assign 25 (const 1) 16,
      .lt (reg 25) (reg 0) 17 19,
      .assign 24 (add (reg 24) (const 1)) 18,
      .assign 25 (mul (const 2) (reg 25)) 16,
      .assign 8 (add (add (mul (reg 7) (add (reg 24) (const 1))) (reg 4)) (const 2)) 20,
      -- 20..45: outer LSB-to-MSB streaming extraction & threshold comparison loop
      .lt (reg 9) (reg 8) 21 43,
      .catRead (addrExpr (const 0) (reg 1) (reg 2) (reg 9)) 22 23 23,
      .assign 10 (const 1) 24,
      .assign 10 (const 0) 24,
      .assign 15 (const 10) 25,
      .assign 16 (const 0) 26,
      .assign 14 (const 0) 46,
      .lt (const 0) (reg 14) 42 28,
      .catRead (addrExpr (const 0) (reg 1) (reg 2) (reg 9)) 29 30 30,
      .assign 25 (const 1) 31,
      .assign 25 (const 0) 31,
      .assign 26 (mod (add (add (reg 25) (reg 10)) (reg 11)) (const 2)) 32,
      .assign 11 (div (add (add (reg 10) (reg 26)) (reg 11)) (const 2)) 33,
      .lt (const 0) (reg 26) 34 39,
      .lt (reg 9) (reg 4) 35 36,
      .assign 12 (const 1) 39,
      .lt (reg 4) (reg 9) 38 37,
      .lt (const 0) (reg 12) 38 39,
      .assign 13 (const 1) 39,
      .assign 15 (const 1) 40,
      .assign 16 (const 0) 41,
      .assign 14 (const 1) 46,
      .assign 9 (add (reg 9) (const 1)) 20,
      .lt (const 0) (reg 13) 44 45,
      .halt true,
      .halt false,
      -- 46..73: iterative matPowIterStep dispatcher
      .lt (const 0) (reg 15) 47 27,
      .assign 17 (sub (mod (reg 15) (const 37)) (const 1)) 48,
      .assign 15 (div (reg 15) (const 37)) 49,
      .lt (const 0) (reg 16) 51 50,
      .assign 18 (const 0) 54,
      .lt (const 0) (div (reg 17) (const 18)) 53 52,
      .assign 18 (add (mul (const 2) (sub (reg 6) (reg 16))) (const 1)) 54,
      .assign 18 (add (mul (const 2) (sub (reg 6) (reg 16))) (const 2)) 54,
      .lt (const 0) (sub (reg 6) (reg 16)) 56 55,
      .assign 21 (mod (div (reg 17) (const 9)) (const 2)) 74,
      .assign 19 (add (mul (const 2) (sub (sub (reg 6) (reg 16)) (const 1))) (const 1)) 57,
      .assign 20 (add (mul (const 2) (sub (sub (reg 6) (reg 16)) (const 1))) (const 2)) 58,
      .lt (mod (reg 17) (const 9)) (const 8) 59 73,
      .lt (const 0) (mod (mod (reg 17) (const 9)) (const 2)) 64 60,
      .lt (const 0) (mod (div (mod (reg 17) (const 9)) (const 2)) (const 2)) 62 61,
      .assign 21 (mod (div (reg 17) (const 9)) (const 2)) 63,
      .assign 21 (sub (const 1) (mod (div (reg 17) (const 9)) (const 2))) 63,
      .assign 15 (add (mul (reg 15) (const 37)) (add (reg 17) (const 2))) 92,
      .assign 15 (add (mul (reg 15) (const 37)) (add (reg 17) (const 2))) 65,
      .lt (mod (reg 17) (const 9)) (const 3) 68 66,
      .lt (mod (reg 17) (const 9)) (const 5) 69 67,
      .lt (mod (reg 17) (const 9)) (const 7) 70 71,
      .assign 15 (add (mul (reg 15) (const 37)) (const 10)) 72,
      .assign 15 (add (mul (reg 15) (const 37)) (const 28)) 72,
      .assign 15 (add (mul (reg 15) (const 37)) (const 1)) 72,
      .assign 15 (add (mul (reg 15) (const 37)) (const 19)) 72,
      .assign 16 (add (reg 16) (const 1)) 46,
      .assign 16 (sub (reg 16) (const 1)) 46,
      -- 74..84: leaf matrix addition loop for 2-bit {0, 1, 2} entries (returns to 73)
      .assign 22 (const 0) 75,
      .lt (reg 22) (reg 0) 76 73,
      .assign 23 (const 0) 77,
      .lt (reg 23) (reg 0) 78 84,
      .assign 24 (const 0) 79,
      .inRead (add (reg 5) (add (mul (const 2) (add (mul (reg 22) (reg 0)) (reg 23))) (reg 24)))
        80 81 81,
      .assign 27 (const 0) 85,
      .lt (reg 24) (const 1) 82 83,
      .assign 24 (const 1) 79,
      .assign 23 (add (reg 23) (const 1)) 77,
      .assign 22 (add (reg 22) (const 1)) 75 ] ++
    -- 85..91: leaf rippleBlock (returns to 81)
    rippleBlock 85 81 ++
    -- 92..109: matrix addMul loop (returns to 46)
    [ .assign 22 (const 0) 93,
      .lt (reg 22) (reg 0) 94 46,
      .assign 23 (const 0) 95,
      .lt (reg 23) (reg 0) 96 106,
      .assign 24 (const 0) 97,
      .lt (reg 24) (reg 0) 98 105,
      .assign 25 (const 0) 99,
      .lt (reg 25) (reg 8) 100 104,
      .catRead (addrExpr (reg 19) (reg 22) (reg 24) (reg 25)) 101 103 103,
      .assign 26 (const 0) 102,
      .lt (reg 26) (reg 8) 107 103,
      .assign 25 (add (reg 25) (const 1)) 99,
      .assign 24 (add (reg 24) (const 1)) 97,
      .assign 23 (add (reg 23) (const 1)) 95,
      .assign 22 (add (reg 22) (const 1)) 93,
      .catRead (addrExpr (reg 20) (reg 24) (reg 23) (reg 26)) 108 109 109,
      .assign 27 (add (reg 25) (reg 26)) 110,
      .assign 26 (add (reg 26) (const 1)) 102 ] ++
    -- 110..116: addMul rippleBlock (returns to 109)
    rippleBlock 110 109

private theorem code_length : matPowThresholdCatProgram.code.length = 117 := by decide

private theorem mp_lt {w : List Bool} {B lbl onT onF dst : ℕ} {a b : Expr}
    {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 28)
    (hi : matPowThresholdCatProgram.instr lbl = .lt a b onT onF)
    (hdst : (if a.eval regs < b.eval regs then onT else onF) = dst) :
    matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
      ⟨lbl, regs, cat⟩ ⟨dst, regs, cat⟩ :=
  hdst ▸ Reaches.lt hB hlen hi

private theorem reaches_catRead_toReg {w : List Bool} {B lbl onT onF next dst idx : ℕ}
    {addr : Expr} {regs : List ℕ} {cat : List Bool}
    (hi : matPowThresholdCatProgram.instr lbl = .catRead addr onT onF onF)
    (hiT : matPowThresholdCatProgram.instr onT = .assign dst (const 1) next)
    (hiF : matPowThresholdCatProgram.instr onF = .assign dst (const 0) next)
    (h1B : 1 ≤ B) (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 28)
    (haddr : addr.eval regs = idx) (hidx : idx < cat.length) :
    let rg' := regs.set dst (cat.getD idx false).toNat
    matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
      ⟨lbl, regs, cat⟩ ⟨next, rg', cat⟩ ∧
    (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 28 ∧
    (∀ i, i ≠ dst → rg'.getD i 0 = regs.getD i 0) ∧
    (dst < 28 → rg'.getD dst 0 = (cat.getD idx false).toNat) := by
  have hs := Reaches.catRead (P := matPowThresholdCatProgram) (w := w) (cat := cat) hB hlen hi
  rw [haddr, List.getElem?_eq_getElem hidx] at hs
  cases hb : cat[idx]
  · simp only [hb] at hs
    obtain ⟨ha, hrest⟩ := Reaches.assign_bound (P := matPowThresholdCatProgram) (w := w)
      (cat := cat) hB hlen hiF rfl (Nat.zero_le _)
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, hb,
      Bool.toNat_false] using ⟨hs.trans ha, hrest⟩
  · simp only [hb] at hs
    obtain ⟨ha, hrest⟩ := Reaches.assign_bound (P := matPowThresholdCatProgram) (w := w)
      (cat := cat) hB hlen hiT rfl h1B
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, hb,
      Bool.toNat_true] using ⟨hs.trans ha, hrest⟩

/-- Immutable instance and setup registers `0, 1, 2, 4, 5, 6, 8` fixed after setup (`0 → 20`). -/
private structure InstanceRegs (I : MatPowThresholdInstance) (rg : List ℕ) : Prop where
  r0 : rg.getD 0 0 = I.n
  r1 : rg.getD 1 0 = I.s
  r2 : rg.getD 2 0 = I.t
  r4 : rg.getD 4 0 = I.thr
  r5 : rg.getD 5 0 = I.headerLen
  r6 : rg.getD 6 0 = Nat.clog 2 I.steps
  r8 : rg.getD 8 0 = I.bitWidth

private theorem InstanceRegs.of_eq {I : MatPowThresholdInstance} (k : ℕ) {rg rg' : List ℕ}
    (hk : 9 ≤ k) (heq : ∀ i < k, rg'.getD i 0 = rg.getD i 0) (h : InstanceRegs I rg) :
    InstanceRegs I rg' where
  r0 := (heq 0 (by omega)).trans h.r0
  r1 := (heq 1 (by omega)).trans h.r1
  r2 := (heq 2 (by omega)).trans h.r2
  r4 := (heq 4 (by omega)).trans h.r4
  r5 := (heq 5 (by omega)).trans h.r5
  r6 := (heq 6 (by omega)).trans h.r6
  r8 := (heq 8 (by omega)).trans h.r8

/-- Shared register-value upper bounds sufficient for the `matPow` dispatcher and outer loop. -/
private structure MatPowBounds (I : MatPowThresholdInstance) (B : ℕ) : Prop where
  two_bitWidth_le : 2 * I.bitWidth ≤ B
  pow37_le : 37 ^ (Nat.clog 2 I.steps + 1) ≤ B

private theorem MatPowBounds.one_le {I : MatPowThresholdInstance} {B : ℕ}
    (h : MatPowBounds I B) : 1 ≤ B :=
  (Nat.one_le_pow _ 37 (by decide)).trans h.pow37_le

private theorem MatPowBounds.two_clog_add_le {I : MatPowThresholdInstance} {B : ℕ}
    (h : MatPowBounds I B) : 2 * Nat.clog 2 I.steps + 2 ≤ B := by
  have hpow : Nat.clog 2 I.steps < 37 ^ Nat.clog 2 I.steps :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  have h1 : 1 ≤ 37 ^ Nat.clog 2 I.steps := Nat.one_le_pow _ 37 (by decide)
  have h37 := h.pow37_le
  rw [pow_succ] at h37
  omega

private theorem mp_forLoop {w : List Bool}
    {B lInit lHead lBody lInc lExit idxReg boundReg bound : ℕ}
    (hInit : matPowThresholdCatProgram.instr lInit = .assign idxReg (const 0) lHead)
    (hHead : matPowThresholdCatProgram.instr lHead = .lt (reg idxReg) (reg boundReg) lBody lExit)
    (hInc : matPowThresholdCatProgram.instr lInc =
      .assign idxReg (add (reg idxReg) (const 1)) lHead)
    (hidx : idxReg < 28) (hbLt : boundReg < idxReg)
    (CatInv : ℕ → List Bool → Prop)
    (regs : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 28) (hbd : regs.getD boundReg 0 = bound)
    (hC0 : CatInv 0 cat)
    (hbody : ∀ k < bound, ∀ rg ct,
      (∀ x ∈ rg, x ≤ B) → rg.length = 28 →
      (∀ i < idxReg, rg.getD i 0 = regs.getD i 0) → rg.getD idxReg 0 = k → CatInv k ct →
      ∃ rg1 ct1,
        matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
          ⟨lBody, rg, ct⟩ ⟨lInc, rg1, ct1⟩ ∧
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 28 ∧
        (∀ i ≤ idxReg, rg1.getD i 0 = rg.getD i 0) ∧ CatInv (k + 1) ct1) :
    ∃ rg' ct',
      matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
        ⟨lInit, regs, cat⟩ ⟨lExit, rg', ct'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 28 ∧
      (∀ i < idxReg, rg'.getD i 0 = regs.getD i 0) ∧ CatInv bound ct' := by
  obtain ⟨rg', ct', hrun, hB', hlen', hreg', hC'⟩ :=
    Reaches.forLoop_init (P := matPowThresholdCatProgram) (w := w) (B := B)
      hInit hHead hInc hidx (hbd ▸ List.getD_le_of_forall_le hB boundReg)
      (fun k rg ct => (∀ i < idxReg, rg.getD i 0 = regs.getD i 0) ∧ CatInv k ct)
      (fun _ _ _ _ ⟨hr, hc⟩ => ⟨fun i hi => (List.getD_set_ne (by omega)).trans (hr i hi), hc⟩)
      (fun _ _ _ _ ⟨hr, _⟩ => by simp only [eval_reg, hr boundReg hbLt, hbd])
      (fun k hk rg ct hBg hlg hix ⟨hr, hc⟩ => by
        obtain ⟨rg1, ct1, hb, hB1, hlen1, hreg1, hc1⟩ := hbody k hk rg ct hBg hlg hr hix hc
        exact ⟨rg1, ct1, hb, hB1, hlen1, (hreg1 idxReg le_rfl).trans hix,
          fun i hi => (hreg1 i (by omega)).trans (hr i hi), hc1⟩)
      regs cat hB hlen ⟨fun _ _ => rfl, hC0⟩
  exact ⟨rg', ct', hrun, hB', hlen', hreg', hC'⟩

private theorem entryBits_flip_self {n m : ℕ} {cat : List Bool} {r u v p : ℕ}
    (hp : p < m) (hidx : flatAddr n m r u v p < cat.length) :
    entryBits n m (flipBitList cat (flatAddr n m r u v p)) r u v =
      Function.update (entryBits n m cat r u v) ⟨p, hp⟩
        (!(entryBits n m cat r u v ⟨p, hp⟩)) := by
  funext b
  simp only [entryBits, flatMatEntryBits, getD_flipBitList hidx]
  by_cases hb : b.val = p
  · obtain rfl : b = ⟨p, hp⟩ := Fin.ext hb
    simp
  · have hne : flatAddr n m r u v b.val ≠ flatAddr n m r u v p := fun heq =>
      hb (Nat.add_left_cancel heq)
    have hbe : b ≠ ⟨p, hp⟩ := fun h => hb (congrArg Fin.val h)
    simp [flatMatEntryBits, hne, hbe, -List.getD_eq_getElem?_getD]

private abbrev OnlyDstEntry (n m dst u v : ℕ) (ct ct' : List Bool) : Prop :=
  ∀ idx, (∀ b < m, idx ≠ flatAddr n m dst u v b) → ct'.getD idx false = ct.getD idx false

private theorem entryBits_pres_of_onlyDst {n m dst u v r' u' v' : ℕ} {ct ct' : List Bool}
    (hu : u < n) (hv : v < n) (hu' : u' < n) (hv' : v' < n) (hne : r' ≠ dst)
    (hoth : OnlyDstEntry n m dst u v ct ct') :
    entryBits n m ct' r' u' v' = entryBits n m ct r' u' v' := by
  funext b
  exact hoth _ fun b' hb' heq => by
    obtain ⟨hr, _, _, _⟩ := flatMatAddr_inj hu' hv' b.isLt hu hv hb' heq
    exact hne hr

/-- Counted loop over `k : Fin bound` whose body preserves all non-`(dst, u, v)` catalytic bits and
adds `term ⟨k, hk⟩` to `(dst, u, v)`. Used by the `bj`, `bi`, and `wk` loops of `addMulBlock`. -/
private theorem mp_forLoop_dstSum {w : List Bool}
    {B n m dst u v lInit lHead lBody lInc lExit idxReg boundReg bound : ℕ}
    (hInit : matPowThresholdCatProgram.instr lInit = .assign idxReg (const 0) lHead)
    (hHead : matPowThresholdCatProgram.instr lHead = .lt (reg idxReg) (reg boundReg) lBody lExit)
    (hInc : matPowThresholdCatProgram.instr lInc =
      .assign idxReg (add (reg idxReg) (const 1)) lHead)
    (hidx : idxReg < 28) (hbLt : boundReg < idxReg)
    (term : Fin bound → ZMod (2 ^ m))
    (rg : List ℕ) (ct : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 28) (hbd : rg.getD boundReg 0 = bound)
    (hbody : ∀ (k : ℕ) (hk : k < bound) (rg0 : List ℕ) (ct0 : List Bool),
      (∀ x ∈ rg0, x ≤ B) → rg0.length = 28 →
      (∀ i < idxReg, rg0.getD i 0 = rg.getD i 0) → rg0.getD idxReg 0 = k →
      ct0.length = ct.length → OnlyDstEntry n m dst u v ct ct0 →
      ∃ rg1 ct1,
        matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
          ⟨lBody, rg0, ct0⟩ ⟨lInc, rg1, ct1⟩ ∧
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 28 ∧
        (∀ i ≤ idxReg, rg1.getD i 0 = rg0.getD i 0) ∧
        ct1.length = ct0.length ∧ OnlyDstEntry n m dst u v ct0 ct1 ∧
        ofBits (entryBits n m ct1 dst u v) =
          ofBits (entryBits n m ct0 dst u v) + term ⟨k, hk⟩) :
    ∃ rg' ct',
      matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
        ⟨lInit, rg, ct⟩ ⟨lExit, rg', ct'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 28 ∧
      (∀ i < idxReg, rg'.getD i 0 = rg.getD i 0) ∧
      ct'.length = ct.length ∧ OnlyDstEntry n m dst u v ct ct' ∧
      ofBits (entryBits n m ct' dst u v) =
        ofBits (entryBits n m ct dst u v) + ∑ k : Fin bound, term k := by
  let tNat (k : ℕ) : ZMod (2 ^ m) := if h : k < bound then term ⟨k, h⟩ else 0
  obtain ⟨rg', ct', hrun, hB', hlen', hreg', hcl', hoth', hof'⟩ :=
    mp_forLoop hInit hHead hInc hidx hbLt
      (fun k ct' => ct'.length = ct.length ∧ OnlyDstEntry n m dst u v ct ct' ∧
        ofBits (entryBits n m ct' dst u v) =
          ofBits (entryBits n m ct dst u v) + ∑ j ∈ Finset.range k, tNat j)
      rg ct hB hlen hbd ⟨rfl, fun _ _ => rfl, by rw [Finset.sum_range_zero, add_zero]⟩
      (fun k hk rg0 ct0 hB0 hlen0 hlt hidx0 ⟨hcl0, hoth0, hof0⟩ => by
        obtain ⟨rg1, ct1, hb, hB1, hlen1, hreg1, hcl1, hoth1, hof1⟩ :=
          hbody k hk rg0 ct0 hB0 hlen0 hlt hidx0 hcl0 hoth0
        refine ⟨rg1, ct1, hb, hB1, hlen1, hreg1, hcl1.trans hcl0,
          fun idx hidx => (hoth1 idx hidx).trans (hoth0 idx hidx), ?_⟩
        rw [hof1, hof0, Finset.sum_range_succ, ← add_assoc]
        simp [tNat, hk])
  refine ⟨rg', ct', hrun, hB', hlen', hreg', hcl', hoth', ?_⟩
  rw [hof', ← Fin.sum_univ_eq_sum_range]
  congr 1
  exact Finset.sum_congr rfl fun j _ => dite_eq_left j.isLt

/-- Execute a `.catRead` instruction targeting `(regX, r, c, b)` when `OnlyDstEntry` preserves
`regX ≠ dst`, branching to `lT` if `entryBits n m ct regX r c ⟨b, hb⟩ = true` and `lF` otherwise. -/
private theorem mp_catRead_entryBit {w : List Bool} {B n d m dst regX u v r c b l lT lF lO : ℕ}
    {e : Expr} (hregX : regX < 2 * d + 1) (hr : r < n) (hc : c < n) (hb : b < m)
    (hu : u < n) (hv : v < n) (hne : regX ≠ dst)
    {rg : List ℕ} {ct ct0 : List Bool}
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 28)
    (hi : matPowThresholdCatProgram.instr l = .catRead e lT lF lO)
    (he : e.eval rg = flatAddr n m regX r c b)
    (hclen : (2 * d + 1) * n * n * m ≤ ct0.length)
    (hoth : OnlyDstEntry n m dst u v ct ct0) :
    matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
      ⟨l, rg, ct0⟩ ⟨if entryBits n m ct regX r c ⟨b, hb⟩ then lT else lF, rg, ct0⟩ := by
  have hlt : flatAddr n m regX r c b < ct0.length :=
    (flatMatAddr_lt hregX hr hc hb).trans_le hclen
  have hbitEq : entryBits n m ct0 regX r c ⟨b, hb⟩ = entryBits n m ct regX r c ⟨b, hb⟩ :=
    congrFun (entryBits_pres_of_onlyDst hu hv hr hc hne hoth) ⟨b, hb⟩
  have hs := Reaches.catRead (P := matPowThresholdCatProgram) (w := w) (cat := ct0) hB hlen hi
  have hget : ct0[flatAddr n m regX r c b]? = some (entryBits n m ct regX r c ⟨b, hb⟩) := by
    rw [← hbitEq]
    simp [entryBits, flatMatEntryBits, List.getD_eq_getElem?_getD, hlt]
  rw [he, hget] at hs
  cases h : entryBits n m ct regX r c ⟨b, hb⟩ <;>
    simpa only [h, Bool.false_eq_true, ↓reduceIte] using hs

/-! ### Correctness of `rippleBlock`, `leafBlock`, and `addMulBlock` -/

private theorem reaches_rippleBlock {w : List Bool} {B base ret n d m dst u v : ℕ}
    (hcode : matPowThresholdCatProgram.CodeAt base (rippleBlock base ret))
    (hdst : dst < 2 * d + 1) (hu : u < n) (hv : v < n) (sgn : Bool) :
    ∀ (rem p : ℕ) (regs : List ℕ) (cat : List Bool),
      p + rem = m →
      (∀ x ∈ regs, x ≤ B) → regs.length = 28 →
      regs.getD 0 0 = n → regs.getD 8 0 = m → regs.getD 18 0 = dst →
      regs.getD 21 0 = (if sgn then 1 else 0) →
      regs.getD 22 0 = u → regs.getD 23 0 = v → regs.getD 27 0 = p →
      (2 * d + 1) * n * n * m ≤ cat.length →
      ∃ regs' cat',
        matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
          ⟨base, regs, cat⟩ ⟨ret, regs', cat'⟩ ∧
        (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 28 ∧
        (∀ i ≠ 27, regs'.getD i 0 = regs.getD i 0) ∧
        cat'.length = cat.length ∧
        entryBits n m cat' dst u v =
          (if sgn then rippleAddBit m p else rippleSubBit m p) (entryBits n m cat dst u v) ∧
        OnlyDstEntry n m dst u v cat cat' := by
  let a := addrExpr (reg 18) (reg 22) (reg 23) (reg 27)
  intro rem
  induction rem with
  | zero =>
    intro p regs cat hp hB hlen _ h8 _ _ _ _ h27 _
    obtain rfl : p = m := by omega
    refine ⟨regs, cat, mp_lt hB hlen (show matPowThresholdCatProgram.instr base = _ from
      hcode 0 (by simp [rippleBlock]))
      (by simp only [eval_reg, h27, h8, Nat.lt_irrefl, ↓reduceIte]),
      hB, hlen, fun _ _ => rfl, rfl, ?_, fun _ _ => rfl⟩
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [rippleSubBit_eq]
      simp
    · simp only [↓reduceIte]
      rw [rippleAddBit_eq]
      simp
  | succ rem ih =>
    intro p regs cat hp hB hlen h0 h8 h18 h21 h22 h23 h27 hclen
    have hpm : p < m := by omega
    have haddr_lt : flatAddr n m dst u v p < cat.length :=
      (flatMatAddr_lt hdst hu hv hpm).trans_le hclen
    let oldBit := entryBits n m cat dst u v ⟨p, hpm⟩
    let cat1 := flipBitList cat (flatAddr n m dst u v p)
    have hcat1_other : OnlyDstEntry n m dst u v cat cat1 := fun idx hidx => by
      simp [cat1, -List.getD_eq_getElem?_getD, getD_flipBitList haddr_lt, hidx p hpm]
    have ha : a.eval regs = flatAddr n m dst u v p := by
      simp only [a, addrExpr, flatAddr, flatMatAddr, eval_add, eval_mul, eval_reg, Nat.add_zero,
        h18, h22, h23, h27, h0, h8]
    have hs0 := mp_lt (w := w) (cat := cat) hB hlen
      (show matPowThresholdCatProgram.instr base = _ from hcode 0 (by simp [rippleBlock]))
      (dst := base + 1) (by simp only [eval_reg, h27, h8, hpm, ↓reduceIte])
    have hs1 := Reaches.catRead (P := matPowThresholdCatProgram) (w := w) (cat := cat) hB hlen
      (hcode 1 (by simp [rippleBlock]))
    rw [ha, show cat[flatAddr n m dst u v p]? = some oldBit by
      simp [oldBit, flatMatEntryBits, List.getD_eq_getElem?_getD, haddr_lt]] at hs1
    have hstep : matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
        ⟨base, regs, cat⟩ ⟨if oldBit = sgn then base + 6 else ret, regs, cat1⟩ := by
      have hfl {k lT lF : ℕ}
          (hf : matPowThresholdCatProgram.instr (base + k) = .catFlip a (base + k + 1))
          (hl : matPowThresholdCatProgram.instr (base + k + 1) = .lt (const 0) (reg 21) lT lF) :=
        (ha ▸ Reaches.catFlip (P := matPowThresholdCatProgram) (w := w) (cat := cat)
          hB hlen hf).trans
          (Reaches.lt (P := matPowThresholdCatProgram) (w := w) (cat := cat1) hB hlen hl)
      cases hold : oldBit <;> simp only [hold] at hs1
      · cases sgn <;> simpa only [eval_const, eval_reg, h21, Bool.false_eq_true, ↓reduceIte,
          Nat.lt_irrefl, Nat.zero_lt_one] using (hs0.trans hs1).trans
          (hfl (hcode 4 (by simp [rippleBlock])) (hcode 5 (by simp [rippleBlock])))
      · cases sgn <;> simpa only [eval_const, eval_reg, h21, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, Nat.lt_irrefl, Nat.zero_lt_one] using (hs0.trans hs1).trans
          (hfl (hcode 2 (by simp [rippleBlock])) (hcode 3 (by simp [rippleBlock])))
    have hop : (if sgn then rippleAddBit m p else rippleSubBit m p) (entryBits n m cat dst u v) =
        if oldBit = sgn then
          (if sgn then rippleAddBit m (p + 1) else rippleSubBit m (p + 1))
            (entryBits n m cat1 dst u v)
        else entryBits n m cat1 dst u v := by
      rw [entryBits_flip_self hpm haddr_lt]
      have hrip := rippleAddSub_step_eq hpm sgn (entryBits n m cat dst u v)
      cases sgn <;> simpa using hrip
    by_cases hcont : oldBit = sgn
    · simp only [hcont, ↓reduceIte] at hstep
      have hmB : m ≤ B := h8 ▸ List.getD_le_of_forall_le hB 8
      obtain ⟨hs6, hB1, hlen1, hne1, hself1⟩ := Reaches.assign_bound
        (P := matPowThresholdCatProgram) (w := w) (cat := cat1) (v := p + 1) hB hlen
        (hcode 6 (by simp [rippleBlock])) (by simp only [eval_add, eval_reg, eval_const, h27])
        (by omega)
      obtain ⟨regs', cat', hrest, hB', hlen', hreg', hcl', hent', hoth'⟩ :=
        ih (p + 1) (regs.set 27 (p + 1)) cat1 (by omega) hB1 hlen1
          ((hne1 0 (by decide)).trans h0) ((hne1 8 (by decide)).trans h8)
          ((hne1 18 (by decide)).trans h18) ((hne1 21 (by decide)).trans h21)
          ((hne1 22 (by decide)).trans h22) ((hne1 23 (by decide)).trans h23)
          (hself1 (by decide)) ((length_flipBitList _ _).symm ▸ hclen)
      exact ⟨regs', cat', (hstep.trans hs6).trans hrest, hB', hlen',
        fun i hi => (hreg' i hi).trans (hne1 i hi), hcl'.trans (length_flipBitList _ _),
        hent'.trans (by simp only [hop, hcont, ↓reduceIte]),
        fun idx hidx => (hoth' idx hidx).trans (hcat1_other idx hidx)⟩
    · simp only [hcont, ↓reduceIte] at hstep
      exact ⟨regs, cat1, hstep, hB, hlen, fun _ _ => rfl, length_flipBitList _ _,
        (by simp only [hop, hcont, ↓reduceIte]), hcat1_other⟩

private theorem codeAt_ripple85 : matPowThresholdCatProgram.CodeAt 85 (rippleBlock 85 81) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

private theorem codeAt_ripple110 : matPowThresholdCatProgram.CodeAt 110 (rippleBlock 110 109) :=
  CatalyticCounterProgram.codeAt_of_prefix ⟨_, rfl⟩

/-- Single bit-check step (`79 → 81`) inside `reaches_leafEntry` for bit `c ∈ {0, 1}` of entry
`(u, v)`. -/
private theorem reaches_leafBitStep (I : MatPowThresholdInstance) {B d m dst u v : ℕ}
    (hdst : dst < 2 * d + 1) (hu : u < I.n) (hv : v < I.n) (sgn : Bool)
    (c : Fin 2) (rg : List ℕ) (ct : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 28)
    (h0 : rg.getD 0 0 = I.n) (h5 : rg.getD 5 0 = I.headerLen)
    (h8 : rg.getD 8 0 = m) (h18 : rg.getD 18 0 = dst)
    (h21 : rg.getD 21 0 = (if sgn then 1 else 0))
    (h22 : rg.getD 22 0 = u) (h23 : rg.getD 23 0 = v) (h24 : rg.getD 24 0 = c.val)
    (hCI : (2 * d + 1) * I.n * I.n * m ≤ ct.length) :
    ∃ rg1 ct1,
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨79, rg, ct⟩ ⟨81, rg1, ct1⟩ ∧
      (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 28 ∧
      (∀ i ≤ 24, rg1.getD i 0 = rg.getD i 0) ∧
      ct1.length = ct.length ∧ OnlyDstEntry I.n m dst u v ct ct1 ∧
      ofBits (entryBits I.n m ct1 dst u v) =
        ofBits (entryBits I.n m ct dst u v) +
          if decide (c.val < (I.entry ⟨u, hu⟩ ⟨v, hv⟩).val) then signedOne sgn else 0 := by
  have hs79 := Reaches.inRead (P := matPowThresholdCatProgram) (w := I.encode) (cat := ct)
    hB hlen (show matPowThresholdCatProgram.instr 79 = _ from rfl)
  have haddr : (add (reg 5) (add (mul (const 2) (add (mul (reg 22) (reg 0)) (reg 23)))
      (reg 24))).eval rg = I.headerLen + (2 * (u * I.n + v) + c.val) := by
    simp only [eval_add, eval_mul, eval_reg, eval_const, h5, h22, h0, h23, h24]
  rw [haddr, I.getElem?_encode_entry ⟨u, hu⟩ ⟨v, hv⟩ c] at hs79
  cases hbit : decide (c.val < (I.entry ⟨u, hu⟩ ⟨v, hv⟩).val)
  · simp only [hbit] at hs79
    exact ⟨rg, ct, hs79, hB, hlen, fun _ _ => rfl, rfl, fun _ _ => rfl, by simp⟩
  · simp only [hbit] at hs79
    obtain ⟨hs80, hB0, hlen0, hne0, hself0⟩ := Reaches.assign_bound
      (P := matPowThresholdCatProgram) (w := I.encode) (cat := ct) (v := 0) hB hlen
      (show matPowThresholdCatProgram.instr 80 = _ from rfl) rfl (Nat.zero_le _)
    obtain ⟨rgB, ctB, hrip, hBB, hlenB, hregB, hclB, hentB, hothB⟩ :=
      reaches_rippleBlock (w := I.encode) codeAt_ripple85 hdst hu hv sgn
        m 0 (rg.set 27 0) ct (by omega) hB0 hlen0
        ((hne0 0 (by decide)).trans h0) ((hne0 8 (by decide)).trans h8)
        ((hne0 18 (by decide)).trans h18) ((hne0 21 (by decide)).trans h21)
        ((hne0 22 (by decide)).trans h22) ((hne0 23 (by decide)).trans h23)
        (hself0 (by decide)) hCI
    refine ⟨rgB, ctB, (hs79.trans hs80).trans hrip, hBB, hlenB,
      fun i hi => (hregB i (by omega)).trans (hne0 i (by omega)), hclB, hothB, ?_⟩
    rw [hentB]
    cases sgn <;> simp [ofBits_rippleAddBit, ofBits_rippleSubBit, sub_eq_add_neg]

/-- Entry update step (`78 → 83`) inside `reaches_leafBlock`: scans both unary bits of entry
`(u, v)` and adds `signedOne sgn * I.toMatrix (ZMod (2 ^ m)) u v`. -/
private theorem reaches_leafEntry (I : MatPowThresholdInstance) {B d m dst u v : ℕ}
    (hdst : dst < 2 * d + 1) (hu : u < I.n) (hv : v < I.n) (h1B : 1 ≤ B)
    (sgn : Bool) (rg : List ℕ) (ct : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 28)
    (h0 : rg.getD 0 0 = I.n) (h5 : rg.getD 5 0 = I.headerLen)
    (h8 : rg.getD 8 0 = m) (h18 : rg.getD 18 0 = dst)
    (h21 : rg.getD 21 0 = (if sgn then 1 else 0))
    (h22 : rg.getD 22 0 = u) (h23 : rg.getD 23 0 = v)
    (hCI : (2 * d + 1) * I.n * I.n * m ≤ ct.length) :
    ∃ rgB ctB,
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨78, rg, ct⟩ ⟨83, rgB, ctB⟩ ∧
      (∀ x ∈ rgB, x ≤ B) ∧ rgB.length = 28 ∧
      (∀ i < 24, rgB.getD i 0 = rg.getD i 0) ∧
      ctB.length = ct.length ∧ OnlyDstEntry I.n m dst u v ct ctB ∧
      ofBits (entryBits I.n m ctB dst u v) =
        ofBits (entryBits I.n m ct dst u v) +
          signedOne sgn * I.toMatrix (ZMod (2 ^ m)) ⟨u, hu⟩ ⟨v, hv⟩ := by
  obtain ⟨hs78, hB0, hlen0, hne0, hself0⟩ := Reaches.assign_bound
    (P := matPowThresholdCatProgram) (w := I.encode) (cat := ct) (v := 0) hB hlen
    (show matPowThresholdCatProgram.instr 78 = _ from rfl) rfl (Nat.zero_le _)
  obtain ⟨rgA, ctA, hb0, hBA, hlenA, hregA, hclA, hothA, hofA⟩ :=
    reaches_leafBitStep I hdst hu hv sgn 0 (rg.set 24 0) ct hB0 hlen0
      ((hne0 0 (by decide)).trans h0) ((hne0 5 (by decide)).trans h5)
      ((hne0 8 (by decide)).trans h8) ((hne0 18 (by decide)).trans h18)
      ((hne0 21 (by decide)).trans h21) ((hne0 22 (by decide)).trans h22)
      ((hne0 23 (by decide)).trans h23) (hself0 (by decide)) hCI
  have hrgA_lt24 (i : ℕ) (hi : i < 24) : rgA.getD i 0 = rg.getD i 0 :=
    (hregA i (by omega)).trans (hne0 i (by omega))
  have hs81a := mp_lt (w := I.encode) (cat := ctA) hBA hlenA
    (show matPowThresholdCatProgram.instr 81 = _ from rfl) (dst := 82)
    (by simp only [eval_reg, eval_const, hregA 24 le_rfl, hself0 (by decide), Nat.zero_lt_one,
      ↓reduceIte])
  obtain ⟨hs82, hB1, hlen1, hne1, hself1⟩ := Reaches.assign_bound
    (P := matPowThresholdCatProgram) (w := I.encode) (cat := ctA) (v := 1) hBA hlenA
    (show matPowThresholdCatProgram.instr 82 = _ from rfl) rfl h1B
  obtain ⟨rgB, ctB, hb1, hBB, hlenB, hregB, hclB, hothB, hofB⟩ :=
    reaches_leafBitStep I hdst hu hv sgn 1 (rgA.set 24 1) ctA hB1 hlen1
      ((hne1 0 (by decide)).trans ((hrgA_lt24 0 (by decide)).trans h0))
      ((hne1 5 (by decide)).trans ((hrgA_lt24 5 (by decide)).trans h5))
      ((hne1 8 (by decide)).trans ((hrgA_lt24 8 (by decide)).trans h8))
      ((hne1 18 (by decide)).trans ((hrgA_lt24 18 (by decide)).trans h18))
      ((hne1 21 (by decide)).trans ((hrgA_lt24 21 (by decide)).trans h21))
      ((hne1 22 (by decide)).trans ((hrgA_lt24 22 (by decide)).trans h22))
      ((hne1 23 (by decide)).trans ((hrgA_lt24 23 (by decide)).trans h23))
      (hself1 (by decide)) (hclA.symm ▸ hCI)
  have hs81b := mp_lt (w := I.encode) (cat := ctB) hBB hlenB
    (show matPowThresholdCatProgram.instr 81 = _ from rfl) (dst := 83)
    (by simp only [eval_reg, eval_const, hregB 24 le_rfl, hself1 (by decide), Nat.lt_irrefl,
      ↓reduceIte])
  refine ⟨rgB, ctB, ((((hs78.trans hb0).trans hs81a).trans hs82).trans hb1).trans hs81b,
    hBB, hlenB, fun i hi => (hregB i (by omega)).trans ((hne1 i (by omega)).trans (hrgA_lt24 i hi)),
    hclB.trans hclA, fun idx hidx => (hothB idx hidx).trans (hothA idx hidx), ?_⟩
  rw [hofB, hofA, add_assoc]
  congr 1
  simp only [Fin.val_zero, Fin.val_one, MatPowThresholdInstance.toMatrix, Matrix.of_apply]
  have he := (I.entry ⟨u, hu⟩ ⟨v, hv⟩).isLt
  rcases hval : (I.entry ⟨u, hu⟩ ⟨v, hv⟩).val with _ | _ | _ | k
  · simp
  · simp
  · simp [mul_two]
  · omega

/-- Shared 2D `(u, v)` matrix-entry accumulation loop (`idxReg = 22, 23`, bound `reg 0 = n`) used
by both `reaches_leafBlock` (`74 → 73`) and `reaches_addMulBlock` (`92 → 46`). -/
private theorem reaches_matrixAddLoop {w : List Bool}
    {B n d m dst lUInit lUHead lUBody lUInc lUExit lVHead lVBody lVInc : ℕ}
    (hUInit : matPowThresholdCatProgram.instr lUInit = .assign 22 (const 0) lUHead)
    (hUHead : matPowThresholdCatProgram.instr lUHead = .lt (reg 22) (reg 0) lUBody lUExit)
    (hUInc : matPowThresholdCatProgram.instr lUInc = .assign 22 (add (reg 22) (const 1)) lUHead)
    (hVInit : matPowThresholdCatProgram.instr lUBody = .assign 23 (const 0) lVHead)
    (hVHead : matPowThresholdCatProgram.instr lVHead = .lt (reg 23) (reg 0) lVBody lUInc)
    (hVInc : matPowThresholdCatProgram.instr lVInc = .assign 23 (add (reg 23) (const 1)) lVHead)
    (hdst : dst < 2 * d + 1)
    (M : Matrix (Fin n) (Fin n) (ZMod (2 ^ m)))
    (regs : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 28) (h0 : regs.getD 0 0 = n)
    (hEntry : ∀ (u v : ℕ) (hu : u < n) (hv : v < n) (rg : List ℕ) (ct : List Bool),
      (∀ x ∈ rg, x ≤ B) → rg.length = 28 →
      (∀ i < 22, rg.getD i 0 = regs.getD i 0) →
      rg.getD 22 0 = u → rg.getD 23 0 = v → ct.length = cat.length →
      (∀ r' : Fin (2 * d + 1), r'.val ≠ dst → decodeMats n d m ct r' = decodeMats n d m cat r') →
      ∃ rg1 ct1,
        matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
          ⟨lVBody, rg, ct⟩ ⟨lVInc, rg1, ct1⟩ ∧
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 28 ∧
        (∀ i < 24, rg1.getD i 0 = rg.getD i 0) ∧
        ct1.length = ct.length ∧ OnlyDstEntry n m dst u v ct ct1 ∧
        ofBits (entryBits n m ct1 dst u v) =
          ofBits (entryBits n m ct dst u v) + M ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ regs' cat',
      matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
        ⟨lUInit, regs, cat⟩ ⟨lUExit, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 28 ∧
      (∀ i < 22, regs'.getD i 0 = regs.getD i 0) ∧
      cat'.length = cat.length ∧
      decodeMats n d m cat' =
        Function.update (decodeMats n d m cat) ⟨dst, hdst⟩
          (decodeMats n d m cat ⟨dst, hdst⟩ + M) ∧
      (∀ idx, (2 * d + 1) * n * n * m ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  let CellInv (P : ℕ → ℕ → Prop) [∀ a b, Decidable (P a b)] (ct : List Bool) : Prop :=
    ct.length = cat.length ∧
    (∀ r' : Fin (2 * d + 1), ∀ u' v' : Fin n,
      decodeMats n d m ct r' u' v' =
        decodeMats n d m cat r' u' v' + if r'.val = dst ∧ P u'.val v'.val then M u' v' else 0) ∧
    (∀ idx, (2 * d + 1) * n * n * m ≤ idx → ct.getD idx false = cat.getD idx false)
  obtain ⟨regs', cat', hout, hB', hlen', hreg', hcl', hmat', hoth'⟩ :=
    mp_forLoop (w := w) (B := B) hUInit hUHead hUInc (by decide) (by decide)
      (fun u => CellInv fun u' _ => u' < u) regs cat hB hlen h0
      ⟨rfl, fun _ _ _ => by simp, fun _ _ => rfl⟩
      (fun u hu rg ct hBu hlenu hlt22 h22 hCu => by
        obtain ⟨rg1, ct1, hvRun, hB1, hlen1, hlt23, hcl1, hmat1, hoth1⟩ :=
          mp_forLoop (w := w) (B := B) hVInit hVHead hVInc (by decide) (by decide)
            (fun v => CellInv fun u' v' => u' < u ∨ u' = u ∧ v' < v) rg ct hBu hlenu
            ((hlt22 0 (by decide)).trans h0)
            ⟨hCu.1, fun r' u' v' => by simpa using hCu.2.1 r' u' v', hCu.2.2⟩
            (fun v hv rgV ctV hBv hlenv hlt23V h23 ⟨hclV, hmatV, hothV⟩ => by
              have hpres (r' : Fin (2 * d + 1)) (hne : r'.val ≠ dst) :
                  decodeMats n d m ctV r' = decodeMats n d m cat r' :=
                Matrix.ext fun u' v' => by simp [hmatV r' u' v', hne]
              obtain ⟨rg2, ct2, hent, hB2, hlen2, hlt24, hcl2, hoth2, hof2⟩ :=
                hEntry u v hu hv rgV ctV hBv hlenv
                  (fun i hi => (hlt23V i (by omega)).trans (hlt22 i hi))
                  ((hlt23V 22 (by decide)).trans h22) h23 hclV hpres
              refine ⟨rg2, ct2, hent, hB2, hlen2, fun i hi => hlt24 i (by omega),
                hcl2.trans hclV, fun r' u' v' => ?_, fun idx hidx =>
                  (hoth2 idx fun b hb =>
                    ne_of_gt ((flatMatAddr_lt hdst hu hv hb).trans_le hidx)).trans (hothV idx hidx)⟩
              by_cases hmeq : r'.val = dst ∧ u'.val = u ∧ v'.val = v
              · rcases hmeq with ⟨hr', hu', hv'⟩
                obtain rfl : u' = ⟨u, hu⟩ := Fin.ext hu'
                obtain rfl : v' = ⟨v, hv⟩ := Fin.ext hv'
                have hcur := hmatV r' ⟨u, hu⟩ ⟨v, hv⟩
                simp only [decodeMats, decodeMatRegFile, Matrix.of_apply, hr', lt_irrefl, false_or,
                  and_false, ↓reduceIte, add_zero] at hcur
                simpa only [decodeMats, decodeMatRegFile, Matrix.of_apply, hr', lt_irrefl,
                  Nat.lt_succ_self, and_self, false_or, ↓reduceIte, ← hcur] using hof2
              · have hct2 : decodeMats n d m ct2 r' u' v' = decodeMats n d m ctV r' u' v' :=
                  congrArg ofBits (funext fun b => hoth2 _ fun b' hb' heq =>
                    let ⟨h1, h2, h3, _⟩ := flatMatAddr_inj u'.isLt v'.isLt b.isLt hu hv hb' heq
                    hmeq ⟨h1, h2, h3⟩)
                rw [hct2, hmatV r' u' v']
                exact congrArg _ (if_congr (by omega) rfl rfl))
        refine ⟨rg1, ct1, hvRun, hB1, hlen1, fun i hi => hlt23 i (by omega), hcl1,
          fun r' u' v' => ?_, hoth1⟩
        rw [hmat1 r' u' v']
        have := v'.isLt
        exact congrArg _ (if_congr (by omega) rfl rfl))
  refine ⟨regs', cat', hout, hB', hlen', hreg', hcl', ?_, hoth'⟩
  funext r'
  ext u' v'
  rw [hmat' r' u' v']
  by_cases hr' : r' = ⟨dst, hdst⟩
  · subst hr'
    simp [u'.isLt]
  · simp [hr', show r'.val ≠ dst from fun h => hr' (Fin.ext h)]

/-- Leaf matrix addition block (`74 → 73`): adds `signedOne sgn * I.toMatrix (ZMod (2 ^ m))` to
matrix register `dst`, preserving all other matrix registers, tail bits, and registers `< 22`. -/
private theorem reaches_leafBlock (I : MatPowThresholdInstance) {B d m dst : ℕ}
    (hdst : dst < 2 * d + 1) (h1B : 1 ≤ B) (sgn : Bool)
    (regs : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 28)
    (h0 : regs.getD 0 0 = I.n) (h5 : regs.getD 5 0 = I.headerLen)
    (h8 : regs.getD 8 0 = m) (h18 : regs.getD 18 0 = dst)
    (h21 : regs.getD 21 0 = (if sgn then 1 else 0))
    (hclen : (2 * d + 1) * I.n * I.n * m ≤ cat.length) :
    ∃ regs' cat',
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨74, regs, cat⟩ ⟨73, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 28 ∧
      (∀ i < 22, regs'.getD i 0 = regs.getD i 0) ∧
      cat'.length = cat.length ∧
      decodeMats I.n d m cat' =
        Function.update (decodeMats I.n d m cat) ⟨dst, hdst⟩
          (decodeMats I.n d m cat ⟨dst, hdst⟩ + signedOne sgn * I.toMatrix (ZMod (2 ^ m))) ∧
      (∀ idx, (2 * d + 1) * I.n * I.n * m ≤ idx → cat'.getD idx false = cat.getD idx false) :=
  reaches_matrixAddLoop (w := I.encode) (B := B)
    (lUInit := 74) (lUHead := 75) (lUBody := 76) (lUInc := 84) (lUExit := 73)
    (lVHead := 77) (lVBody := 78) (lVInc := 83)
    rfl rfl rfl rfl rfl rfl hdst (signedOne sgn * I.toMatrix (ZMod (2 ^ m)))
    regs cat hB hlen h0 fun u v hu hv rg ct hBg hlg hlt h22 h23 hcl _ => by
      obtain ⟨rgB, ctB, hent, hBB, hlenB, hregB, hclB, hothB, hofB⟩ :=
        reaches_leafEntry I hdst hu hv h1B sgn rg ct hBg hlg
          ((hlt 0 (by decide)).trans h0) ((hlt 5 (by decide)).trans h5)
          ((hlt 8 (by decide)).trans h8) ((hlt 18 (by decide)).trans h18)
          ((hlt 21 (by decide)).trans h21) h22 h23 (hcl.symm ▸ hclen)
      refine ⟨rgB, ctB, hent, hBB, hlenB, hregB, hclB, hothB, ?_⟩
      cases sgn <;> simpa [signedOne] using hofB

/-- Inner bit loop `bj` (`101 → 103`) inside `reaches_addMulBlock`. -/
private theorem reaches_addMul_loopBJ {w : List Bool} {B n d m dst regB u v wk bi : ℕ}
    (hdst : dst < 2 * d + 1) (hb : regB < 2 * d + 1) (hdb : dst ≠ regB)
    (hm2B : 2 * m ≤ B) (sgn : Bool)
    (hu : u < n) (hv : v < n) (hwk : wk < n) (hbi : bi < m)
    (rg : List ℕ) (ct : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 28)
    (h0 : rg.getD 0 0 = n) (h8 : rg.getD 8 0 = m) (h18 : rg.getD 18 0 = dst)
    (h20 : rg.getD 20 0 = regB) (h21 : rg.getD 21 0 = (if sgn then 1 else 0))
    (h22 : rg.getD 22 0 = u) (h23 : rg.getD 23 0 = v)
    (h24 : rg.getD 24 0 = wk) (h25 : rg.getD 25 0 = bi)
    (hclen : (2 * d + 1) * n * n * m ≤ ct.length) :
    ∃ rg' ct',
      matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
        ⟨101, rg, ct⟩ ⟨103, rg', ct'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 28 ∧
      (∀ i < 26, rg'.getD i 0 = rg.getD i 0) ∧
      ct'.length = ct.length ∧ OnlyDstEntry n m dst u v ct ct' ∧
      ofBits (entryBits n m ct' dst u v) =
        ofBits (entryBits n m ct dst u v) +
          ∑ j : Fin m, if entryBits n m ct regB wk v j = true then
            signedOne sgn * (2 ^ (bi + j.val) : ZMod (2 ^ m)) else 0 :=
  mp_forLoop_dstSum (w := w) (B := B) (n := n) (m := m) (dst := dst) (u := u) (v := v)
    (lInit := 101) (lHead := 102) (lBody := 107) (lInc := 109) (lExit := 103)
    (idxReg := 26) (boundReg := 8) (bound := m)
    rfl rfl rfl (by decide) (by decide)
    (fun j => if entryBits n m ct regB wk v j = true then
        signedOne sgn * (2 ^ (bi + j.val) : ZMod (2 ^ m))
      else 0)
    rg ct hB hlen h8 fun bj hbjm rg0 ct0 hB0 hlen0 hlt26 h26 hcl0 hoth0 => by
      have hs107 := mp_catRead_entryBit (w := w) hb hwk hv hbjm hu hv hdb.symm hB0 hlen0
        (show matPowThresholdCatProgram.instr 107 = _ from rfl)
        (by simp only [addrExpr, flatAddr, flatMatAddr, eval_add, eval_mul, eval_reg, Nat.add_zero,
          (hlt26 0 (by decide)).trans h0, (hlt26 8 (by decide)).trans h8,
          (hlt26 20 (by decide)).trans h20, (hlt26 23 (by decide)).trans h23,
          (hlt26 24 (by decide)).trans h24, h26]) (hcl0.symm ▸ hclen) hoth0
      cases hbb : entryBits n m ct regB wk v ⟨bj, hbjm⟩
      · simp only [hbb, Bool.false_eq_true, ↓reduceIte] at hs107 ⊢
        exact ⟨rg0, ct0, hs107, hB0, hlen0, fun _ _ => rfl, rfl, fun _ _ => rfl, by simp⟩
      · simp only [hbb, ↓reduceIte] at hs107 ⊢
        obtain ⟨hs108, hB1, hlen1, hne1, hself1⟩ := Reaches.assign_bound
          (P := matPowThresholdCatProgram) (w := w) (cat := ct0) (v := bi + bj) hB0 hlen0
          (show matPowThresholdCatProgram.instr 108 = _ from rfl)
          (by simp only [eval_add, eval_reg, (hlt26 25 (by decide)).trans h25, h26]) (by omega)
        by_cases hsum : bi + bj < m
        · obtain ⟨rg1, ct1, hrip, hB2, hlen2, hreg2, hcl2, hent2, hoth2⟩ :=
            reaches_rippleBlock (w := w) codeAt_ripple110 hdst hu hv sgn
              (m - (bi + bj)) (bi + bj) (rg0.set 27 (bi + bj)) ct0 (by omega) hB1 hlen1
              ((hne1 0 (by decide)).trans ((hlt26 0 (by decide)).trans h0))
              ((hne1 8 (by decide)).trans ((hlt26 8 (by decide)).trans h8))
              ((hne1 18 (by decide)).trans ((hlt26 18 (by decide)).trans h18))
              ((hne1 21 (by decide)).trans ((hlt26 21 (by decide)).trans h21))
              ((hne1 22 (by decide)).trans ((hlt26 22 (by decide)).trans h22))
              ((hne1 23 (by decide)).trans ((hlt26 23 (by decide)).trans h23))
              (hself1 (by decide)) (hcl0.symm ▸ hclen)
          refine ⟨rg1, ct1, (hs107.trans hs108).trans hrip, hB2, hlen2,
            fun i hi => (hreg2 i (by omega)).trans (hne1 i (by omega)), hcl2, hoth2, ?_⟩
          rw [hent2]
          cases sgn <;> simp [ofBits_rippleAddBit, ofBits_rippleSubBit, sub_eq_add_neg]
        · have hs110 := mp_lt (w := w) (cat := ct0) hB1 hlen1
            (show matPowThresholdCatProgram.instr 110 = _ from rfl) (dst := 109)
            (by simp only [eval_reg, hself1 (by decide),
              (hne1 8 (by decide)).trans ((hlt26 8 (by decide)).trans h8), hsum, ↓reduceIte])
          have hpow0 : (2 ^ (bi + bj) : ZMod (2 ^ m)) = 0 := by
            have hc : ((2 ^ (bi + bj) : ℕ) : ZMod (2 ^ m)) = 0 :=
              (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow 2 (by omega))
            simpa using hc
          exact ⟨rg0.set 27 (bi + bj), ct0, (hs107.trans hs108).trans hs110, hB1, hlen1,
            fun i hi => hne1 i (by omega), rfl, fun _ _ => rfl, by simp [hpow0]⟩

/-- Bit loop `bi` (`98 → 104`) inside `reaches_addMulBlock`. -/
private theorem reaches_addMul_loopBI {w : List Bool} {B n d m dst regA regB u v wk : ℕ}
    (hdst : dst < 2 * d + 1) (ha : regA < 2 * d + 1) (hb : regB < 2 * d + 1)
    (hda : dst ≠ regA) (hdb : dst ≠ regB) (hm2B : 2 * m ≤ B) (sgn : Bool)
    (hu : u < n) (hv : v < n) (hwk : wk < n)
    (rg : List ℕ) (ct : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 28)
    (h0 : rg.getD 0 0 = n) (h8 : rg.getD 8 0 = m) (h18 : rg.getD 18 0 = dst)
    (h19 : rg.getD 19 0 = regA) (h20 : rg.getD 20 0 = regB)
    (h21 : rg.getD 21 0 = (if sgn then 1 else 0))
    (h22 : rg.getD 22 0 = u) (h23 : rg.getD 23 0 = v) (h24 : rg.getD 24 0 = wk)
    (hclen : (2 * d + 1) * n * n * m ≤ ct.length) :
    ∃ rg' ct',
      matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
        ⟨98, rg, ct⟩ ⟨104, rg', ct'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 28 ∧
      (∀ i < 25, rg'.getD i 0 = rg.getD i 0) ∧
      ct'.length = ct.length ∧ OnlyDstEntry n m dst u v ct ct' ∧
      ofBits (entryBits n m ct' dst u v) =
        ofBits (entryBits n m ct dst u v) +
          signedOne sgn *
            (ofBits (entryBits n m ct regA u wk) * ofBits (entryBits n m ct regB wk v)) := by
  obtain ⟨rg', ct', hrun, hB', hlen', hreg', hcl', hoth', hof'⟩ :=
    mp_forLoop_dstSum (w := w) (B := B) (n := n) (m := m) (dst := dst) (u := u) (v := v)
      (lInit := 98) (lHead := 99) (lBody := 100) (lInc := 103) (lExit := 104)
      (idxReg := 25) (boundReg := 8) (bound := m)
      rfl rfl rfl (by decide) (by decide)
      (fun bi => if entryBits n m ct regA u wk bi then
          signedOne sgn * ((2 ^ bi.val : ZMod (2 ^ m)) * ofBits (entryBits n m ct regB wk v))
        else 0)
      rg ct hB hlen h8 fun bi hbim rg0 ct0 hB0 hlen0 hlt25 h25 hcl0 hoth0 => by
        have hs100 := mp_catRead_entryBit (w := w) ha hu hwk hbim hu hv hda.symm hB0 hlen0
          (show matPowThresholdCatProgram.instr 100 = _ from rfl)
          (by simp only [addrExpr, flatAddr, flatMatAddr, eval_add, eval_mul, eval_reg,
            Nat.add_zero, (hlt25 0 (by decide)).trans h0, (hlt25 8 (by decide)).trans h8,
            (hlt25 19 (by decide)).trans h19, (hlt25 22 (by decide)).trans h22,
            (hlt25 24 (by decide)).trans h24, h25]) (hcl0.symm ▸ hclen) hoth0
        cases hab : entryBits n m ct regA u wk ⟨bi, hbim⟩
        · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hs100 ⊢
          exact ⟨rg0, ct0, hs100, hB0, hlen0, fun _ _ => rfl, rfl, fun _ _ => rfl, by simp⟩
        · simp only [hab, ↓reduceIte] at hs100 ⊢
          obtain ⟨rg1, ct1, hbj, hB1, hlen1, hreg1, hcl1, hoth1, hof1⟩ :=
            reaches_addMul_loopBJ hdst hb hdb hm2B sgn hu hv hwk hbim rg0 ct0 hB0 hlen0
              ((hlt25 0 (by decide)).trans h0) ((hlt25 8 (by decide)).trans h8)
              ((hlt25 18 (by decide)).trans h18) ((hlt25 20 (by decide)).trans h20)
              ((hlt25 21 (by decide)).trans h21) ((hlt25 22 (by decide)).trans h22)
              ((hlt25 23 (by decide)).trans h23) ((hlt25 24 (by decide)).trans h24) h25
              (hcl0.symm ▸ hclen)
          refine ⟨rg1, ct1, hs100.trans hbj, hB1, hlen1, fun i hi => hreg1 i (by omega),
            hcl1, hoth1, ?_⟩
          rw [hof1, entryBits_pres_of_onlyDst hu hv hwk hv hdb.symm hoth0]
          congr 1
          simp only [ofBits, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          cases entryBits n m ct regB wk v j <;> simp [pow_add]
  refine ⟨rg', ct', hrun, hB', hlen', hreg', hcl', hoth', ?_⟩
  rw [hof']
  congr 1
  conv_rhs => rw [ofBits, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases entryBits n m ct regA u wk i <;> simp

/-- Inner summation loop `wk` (`96 → 105`) inside `reaches_addMulBlock`. -/
private theorem reaches_addMul_loopW {w : List Bool} {B n d m dst regA regB u v : ℕ}
    (hdst : dst < 2 * d + 1) (ha : regA < 2 * d + 1) (hb : regB < 2 * d + 1)
    (hda : dst ≠ regA) (hdb : dst ≠ regB) (hm2B : 2 * m ≤ B) (sgn : Bool)
    (hu : u < n) (hv : v < n) (rg : List ℕ) (ct : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 28)
    (h0 : rg.getD 0 0 = n) (h8 : rg.getD 8 0 = m) (h18 : rg.getD 18 0 = dst)
    (h19 : rg.getD 19 0 = regA) (h20 : rg.getD 20 0 = regB)
    (h21 : rg.getD 21 0 = (if sgn then 1 else 0))
    (h22 : rg.getD 22 0 = u) (h23 : rg.getD 23 0 = v)
    (hclen : (2 * d + 1) * n * n * m ≤ ct.length) :
    ∃ rg' ct',
      matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
        ⟨96, rg, ct⟩ ⟨105, rg', ct'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 28 ∧
      (∀ i < 24, rg'.getD i 0 = rg.getD i 0) ∧
      ct'.length = ct.length ∧ OnlyDstEntry n m dst u v ct ct' ∧
      ofBits (entryBits n m ct' dst u v) =
        ofBits (entryBits n m ct dst u v) +
          ∑ k : Fin n, signedOne sgn * (ofBits (entryBits n m ct regA u k.val) *
            ofBits (entryBits n m ct regB k.val v)) :=
  mp_forLoop_dstSum (w := w) (B := B) (n := n) (m := m) (dst := dst) (u := u) (v := v)
    (lInit := 96) (lHead := 97) (lBody := 98) (lInc := 104) (lExit := 105)
    (idxReg := 24) (boundReg := 0) (bound := n)
    rfl rfl rfl (by decide) (by decide)
    (fun k => signedOne sgn *
      (ofBits (entryBits n m ct regA u k.val) * ofBits (entryBits n m ct regB k.val v)))
    rg ct hB hlen h0 fun wk hwkn rg0 ct0 hB0 hlen0 hlt24 h24 hcl0 hoth0 => by
      obtain ⟨rg1, ct1, hbi, hB1, hlen1, hreg1, hcl1, hoth1, hof1⟩ :=
        reaches_addMul_loopBI hdst ha hb hda hdb hm2B sgn hu hv hwkn rg0 ct0 hB0 hlen0
          ((hlt24 0 (by decide)).trans h0) ((hlt24 8 (by decide)).trans h8)
          ((hlt24 18 (by decide)).trans h18) ((hlt24 19 (by decide)).trans h19)
          ((hlt24 20 (by decide)).trans h20) ((hlt24 21 (by decide)).trans h21)
          ((hlt24 22 (by decide)).trans h22) ((hlt24 23 (by decide)).trans h23) h24
          (hcl0.symm ▸ hclen)
      refine ⟨rg1, ct1, hbi, hB1, hlen1, fun i hi => hreg1 i (by omega), hcl1, hoth1, ?_⟩
      rw [hof1, entryBits_pres_of_onlyDst hu hv hu hwkn hda.symm hoth0,
        entryBits_pres_of_onlyDst hu hv hwkn hv hdb.symm hoth0]

/-- Matrix multiply-accumulate block (`92 → 46`): adds `signedOne sgn * (S regA * S regB)` into
matrix register `dst` (for `dst ≠ regA`, `dst ≠ regB`), preserving registers `< 22`. -/
private theorem reaches_addMulBlock {w : List Bool} {B n d m dst regA regB : ℕ}
    (hdst : dst < 2 * d + 1) (ha : regA < 2 * d + 1) (hb : regB < 2 * d + 1)
    (hda : dst ≠ regA) (hdb : dst ≠ regB) (hm2B : 2 * m ≤ B) (sgn : Bool)
    (regs : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 28)
    (h0 : regs.getD 0 0 = n) (h8 : regs.getD 8 0 = m) (h18 : regs.getD 18 0 = dst)
    (h19 : regs.getD 19 0 = regA) (h20 : regs.getD 20 0 = regB)
    (h21 : regs.getD 21 0 = (if sgn then 1 else 0))
    (hclen : (2 * d + 1) * n * n * m ≤ cat.length) :
    ∃ regs' cat',
      matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
        ⟨92, regs, cat⟩ ⟨46, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 28 ∧
      (∀ i < 22, regs'.getD i 0 = regs.getD i 0) ∧
      cat'.length = cat.length ∧
      decodeMats n d m cat' =
        Function.update (decodeMats n d m cat) ⟨dst, hdst⟩
          (decodeMats n d m cat ⟨dst, hdst⟩ +
            signedOne sgn *
              (decodeMats n d m cat ⟨regA, ha⟩ * decodeMats n d m cat ⟨regB, hb⟩)) ∧
      (∀ idx, (2 * d + 1) * n * n * m ≤ idx → cat'.getD idx false = cat.getD idx false) :=
  reaches_matrixAddLoop (w := w) (B := B)
    (lUInit := 92) (lUHead := 93) (lUBody := 94) (lUInc := 106) (lUExit := 46)
    (lVHead := 95) (lVBody := 96) (lVInc := 105)
    rfl rfl rfl rfl rfl rfl hdst
    (signedOne sgn * (decodeMats n d m cat ⟨regA, ha⟩ * decodeMats n d m cat ⟨regB, hb⟩))
    regs cat hB hlen h0 fun u v hu hv rg ct hBg hlg hlt h22 h23 hcl hpres => by
      obtain ⟨rg1, ct1, hwRun, hB1, hlen1, hreg1, hcl1, hoth1, hof1⟩ :=
        reaches_addMul_loopW hdst ha hb hda hdb hm2B sgn hu hv rg ct hBg hlg
          ((hlt 0 (by decide)).trans h0) ((hlt 8 (by decide)).trans h8)
          ((hlt 18 (by decide)).trans h18) ((hlt 19 (by decide)).trans h19)
          ((hlt 20 (by decide)).trans h20) ((hlt 21 (by decide)).trans h21)
          h22 h23 (hcl.symm ▸ hclen)
      refine ⟨rg1, ct1, hwRun, hB1, hlen1, hreg1, hcl1, hoth1, ?_⟩
      have hA := hpres ⟨regA, ha⟩ hda.symm
      have hBmat := hpres ⟨regB, hb⟩ hdb.symm
      rw [hof1]
      congr 1
      have hmul : ∀ k : Fin n,
          ofBits (entryBits n m ct regA u k.val) * ofBits (entryBits n m ct regB k.val v) =
            decodeMats n d m cat ⟨regA, ha⟩ ⟨u, hu⟩ k *
              decodeMats n d m cat ⟨regB, hb⟩ k ⟨v, hv⟩ := fun k => by
        rw [← hA, ← hBmat]
        rfl
      simp only [hmul]
      cases sgn
      · simp only [signedOne, Bool.false_eq_true, ↓reduceIte, neg_one_mul, Matrix.neg_apply,
          Finset.sum_neg_distrib]
        rw [Matrix.mul_apply]
      · simp only [signedOne, ↓reduceIte, one_mul]
        rw [Matrix.mul_apply]

/-! ### Iterative `matPowIterStep` dispatcher (`46 → 27`) -/

private theorem encodeStack_push_next (wT sgn : Bool) {ph : ℕ} (hph : ph < 8)
    (rest : List MatPowFrame) :
    encodeMatPowStack rest * 37 + (encodeMatPowFrame ⟨wT, sgn, ⟨ph, by omega⟩⟩ + 2) =
      encodeMatPowStack (⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest) := by
  cases wT <;> cases sgn <;> simp [encodeMatPowStack, encodeStackBase, encodeMatPowFrame] <;> omega

/-- Even phase (`ph ∈ {0, 2, 4, 6}`) of `reaches_matPow_oneStep_succ` (`60 → 46`): runs
`addMulBlock` and advances the frame phase by `+ 1`. -/
private theorem reaches_matPow_succ_even (I : MatPowThresholdInstance) {B k' : ℕ}
    (hMB : MatPowBounds I B) (wT sgn : Bool) {ph : ℕ} (hph8 : ph < 8)
    (rest : List MatPowFrame)
    (hk : Nat.clog 2 I.steps - rest.length = k' + 1) (r58 : List ℕ) (cat : List Bool)
    (hB58 : ∀ x ∈ r58, x ≤ B) (hlen58 : r58.length = 28) (hI : InstanceRegs I r58)
    (h58_15 : r58.getD 15 0 = encodeMatPowStack rest) (h58_16 : r58.getD 16 0 = rest.length)
    (h58_17 : r58.getD 17 0 = encodeMatPowFrame ⟨wT, sgn, ⟨ph, by omega⟩⟩)
    (h58_18 : r58.getD 18 0 = (matPowTarget (Nat.clog 2 I.steps) rest.length wT).val)
    (h58_19 : r58.getD 19 0 = 2 * k' + 1) (h58_20 : r58.getD 20 0 = 2 * k' + 2)
    (hclen : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ cat.length) :
    let d := Nat.clog 2 I.steps
    let m := I.bitWidth
    let opSgn := if ph / 2 % 2 = 0 then sgn else !sgn
    let dstFin := matPowTarget d rest.length wT
    ∃ regs' cat',
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨60, r58, cat⟩ ⟨46, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 28 ∧
      (∀ i < 15, regs'.getD i 0 = r58.getD i 0) ∧
      regs'.getD 15 0 = encodeMatPowStack (⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest) ∧
      regs'.getD 16 0 = rest.length ∧
      cat'.length = cat.length ∧
      decodeMats I.n d m cat' =
        Function.update (decodeMats I.n d m cat) dstFin
          (decodeMats I.n d m cat dstFin +
            signedOne opSgn * (decodeMats I.n d m cat ⟨2 * k' + 1, by omega⟩ *
              decodeMats I.n d m cat ⟨2 * k' + 2, by omega⟩)) ∧
      (∀ idx, (2 * d + 1) * I.n * I.n * m ≤ idx →
        cat'.getD idx false = cat.getD idx false) := by
  intro d m opSgn dstFin
  have hph_m : encodeMatPowFrame ⟨wT, sgn, ⟨ph, by omega⟩⟩ % 9 = ph := encodeMatPowFrame_mod_9 _
  have hsgn_div : encodeMatPowFrame ⟨wT, sgn, ⟨ph, by omega⟩⟩ / 9 % 2 = if sgn then 1 else 0 :=
    encodeMatPowFrame_div_9_mod_2 _
  have hdisj : dstFin.val ≠ 2 * k' + 1 ∧ dstFin.val ≠ 2 * k' + 2 := by
    have hd := matPowTarget_disjoint wT hk
    exact ⟨fun h => hd.1 (Fin.ext h), fun h => hd.2 (Fin.ext h)⟩
  have hopB : (if opSgn then 1 else 0) ≤ B := by cases opSgn <;> simp [hMB.one_le]
  have hto63 : matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
      ⟨60, r58, cat⟩ ⟨63, r58.set 21 (if opSgn then 1 else 0), cat⟩ := by
    by_cases hdiv : ph / 2 % 2 = 0
    · have hs60 := mp_lt (w := I.encode) (cat := cat) hB58 hlen58
        (show matPowThresholdCatProgram.instr 60 = _ from rfl) (dst := 61)
        (by simp only [eval_const, eval_mod, eval_div, eval_reg, h58_17, hph_m, hdiv,
          Nat.lt_irrefl, ↓reduceIte])
      exact hs60.trans (Reaches.assign_bound (P := matPowThresholdCatProgram) (w := I.encode)
        (cat := cat) (v := if opSgn then 1 else 0) hB58 hlen58
        (show matPowThresholdCatProgram.instr 61 = _ from rfl)
        (by simp only [eval_mod, eval_div, eval_reg, eval_const, h58_17, hsgn_div, opSgn, hdiv,
          ↓reduceIte]) hopB).1
    · have hs60 := mp_lt (w := I.encode) (cat := cat) hB58 hlen58
        (show matPowThresholdCatProgram.instr 60 = _ from rfl) (dst := 62)
        (by simp only [eval_const, eval_mod, eval_div, eval_reg, h58_17, hph_m,
          show 0 < ph / 2 % 2 by omega, ↓reduceIte])
      have hsub : 1 - (if sgn then 1 else 0) = if !sgn then 1 else 0 := by cases sgn <;> rfl
      exact hs60.trans (Reaches.assign_bound (P := matPowThresholdCatProgram) (w := I.encode)
        (cat := cat) (v := if opSgn then 1 else 0) hB58 hlen58
        (show matPowThresholdCatProgram.instr 62 = _ from rfl)
        (by simp only [eval_sub, eval_const, eval_mod, eval_div, eval_reg, h58_17, hsgn_div, hsub,
          opSgn, hdiv, ↓reduceIte]) hopB).1
  have hB63 : ∀ x ∈ r58.set 21 (if opSgn then 1 else 0), x ≤ B :=
    List.forall_mem_set_of_forall_mem hB58 hopB
  have hlen63 : (r58.set 21 (if opSgn then 1 else 0)).length = 28 := by simp [hlen58]
  obtain ⟨hs63, hB92, hlen92, hne92, hself92⟩ := Reaches.assign_bound
    (P := matPowThresholdCatProgram) (w := I.encode) (cat := cat)
    (v := encodeMatPowStack (⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest)) hB63 hlen63
    (show matPowThresholdCatProgram.instr 63 = _ from rfl)
    (by simp only [eval_add, eval_mul, eval_reg, eval_const, List.getD_set_ne (show 21 ≠ 15 by
      decide), List.getD_set_ne (show 21 ≠ 17 by decide), h58_15, h58_17,
      encodeStack_push_next wT sgn hph8 rest])
    (encodeMatPowStack_le_bound (by simp; omega) hMB.pow37_le)
  obtain ⟨regs', cat', hmul, hB', hlen', hreg', hcl', hmat', hoth'⟩ :=
    reaches_addMulBlock (w := I.encode) dstFin.isLt (by omega) (by omega) hdisj.1 hdisj.2
      hMB.two_bitWidth_le opSgn _ cat hB92 hlen92
      ((hne92 0 (by decide)).trans ((List.getD_set_ne (by decide)).trans hI.r0))
      ((hne92 8 (by decide)).trans ((List.getD_set_ne (by decide)).trans hI.r8))
      ((hne92 18 (by decide)).trans ((List.getD_set_ne (by decide)).trans h58_18))
      ((hne92 19 (by decide)).trans ((List.getD_set_ne (by decide)).trans h58_19))
      ((hne92 20 (by decide)).trans ((List.getD_set_ne (by decide)).trans h58_20))
      ((hne92 21 (by decide)).trans (List.getD_set_self (by omega))) hclen
  exact ⟨regs', cat', (hto63.trans hs63).trans hmul, hB', hlen',
    fun i hi => (hreg' i (by omega)).trans
      ((hne92 i (by omega)).trans (List.getD_set_ne (by omega))),
    (hreg' 15 (by decide)).trans (hself92 (by decide)),
    (hreg' 16 (by decide)).trans ((hne92 16 (by decide)).trans
      ((List.getD_set_ne (by decide)).trans h58_16)),
    hcl', hmat', hoth'⟩

/-- Odd phase (`ph ∈ {1, 3, 5, 7}`) of `reaches_matPow_oneStep_succ` (`64 → 46`): pushes the child
call frame onto the stack and increments the stack depth register `16`. -/
private theorem reaches_matPow_succ_odd {w : List Bool} {B d : ℕ}
    (h37B : 37 ^ (d + 1) ≤ B)
    (wT sgn : Bool) {ph : ℕ} (hph8 : ph < 8) (hodd : ph % 2 = 1)
    (rest : List MatPowFrame) (hrest : rest.length < d)
    (r58 : List ℕ) (cat : List Bool)
    (hB58 : ∀ x ∈ r58, x ≤ B) (hlen58 : r58.length = 28)
    (h58_15 : r58.getD 15 0 = encodeMatPowStack rest) (h58_16 : r58.getD 16 0 = rest.length)
    (h58_17 : r58.getD 17 0 = encodeMatPowFrame ⟨wT, sgn, ⟨ph, by omega⟩⟩) :
    let cw := decide (ph = 3 ∨ ph = 7)
    let cs := decide (ph = 1 ∨ ph = 3)
    ∃ regs',
      matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
        ⟨64, r58, cat⟩ ⟨46, regs', cat⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 28 ∧
      (∀ i < 15, regs'.getD i 0 = r58.getD i 0) ∧
      regs'.getD 15 0 =
        encodeMatPowStack (⟨cw, cs, ⟨0, by decide⟩⟩ :: ⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest) ∧
      regs'.getD 16 0 = rest.length + 1 := by
  intro cw cs
  have hph_m : encodeMatPowFrame ⟨wT, sgn, ⟨ph, by omega⟩⟩ % 9 = ph := encodeMatPowFrame_mod_9 _
  let s1 := encodeMatPowStack (⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest)
  obtain ⟨hs64, hB65, hlen65, hne65, hself65⟩ := Reaches.assign_bound
    (P := matPowThresholdCatProgram) (w := w) (cat := cat) (v := s1) hB58 hlen58
    (show matPowThresholdCatProgram.instr 64 = _ from rfl)
    (by simp only [eval_add, eval_mul, eval_reg, eval_const, h58_15, h58_17,
      encodeStack_push_next wT sgn hph8 rest, s1])
    (encodeMatPowStack_le_bound (by simp; omega) h37B)
  let r65 := r58.set 15 s1
  let s2 := encodeMatPowStack (⟨cw, cs, ⟨0, by decide⟩⟩ :: ⟨wT, sgn, ⟨ph + 1, by omega⟩⟩ :: rest)
  have h65_ph : r65.getD 17 0 % 9 = ph := by rw [hne65 17 (by decide), h58_17, hph_m]
  have hs2_le : s2 ≤ B := encodeMatPowStack_le_bound (by simp; omega) h37B
  have hto72 : matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
      ⟨65, r65, cat⟩ ⟨72, r65.set 15 s2, cat⟩ := by
    have hbr (l lT lF k : ℕ)
        (hi : matPowThresholdCatProgram.instr l = .lt (mod (reg 17) (const 9)) (const k) lT lF) :
        matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
          ⟨l, r65, cat⟩ ⟨if ph < k then lT else lF, r65, cat⟩ :=
      mp_lt hB65 hlen65 hi (by simp only [eval_mod, eval_reg, eval_const, h65_ph])
    have hpush (l ccode : ℕ) (hcc : s1 * 37 + ccode = s2)
        (hi : matPowThresholdCatProgram.instr l =
          .assign 15 (add (mul (reg 15) (const 37)) (const ccode)) 72) :
        matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
          ⟨l, r65, cat⟩ ⟨72, r65.set 15 s2, cat⟩ :=
      (Reaches.assign_bound (P := matPowThresholdCatProgram) (w := w) (cat := cat) (v := s2)
        hB65 hlen65 hi (by simp only [eval_add, eval_mul, eval_reg, eval_const, hself65 (by decide),
          hcc]) hs2_le).1
    have hcases : ph = 1 ∨ ph = 3 ∨ ph = 5 ∨ ph = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact (hbr 65 68 66 3 rfl).trans (hpush 68 10 rfl rfl)
    · exact ((hbr 65 68 66 3 rfl).trans (hbr 66 69 67 5 rfl)).trans (hpush 69 28 rfl rfl)
    · exact (((hbr 65 68 66 3 rfl).trans (hbr 66 69 67 5 rfl)).trans (hbr 67 70 71 7 rfl)).trans
        (hpush 70 1 rfl rfl)
    · exact (((hbr 65 68 66 3 rfl).trans (hbr 66 69 67 5 rfl)).trans (hbr 67 70 71 7 rfl)).trans
        (hpush 71 19 rfl rfl)
  have hB72 : ∀ x ∈ r65.set 15 s2, x ≤ B := List.forall_mem_set_of_forall_mem hB65 hs2_le
  have hlen72 : (r65.set 15 s2).length = 28 := by simp [r65, hlen58]
  have hd_le_B : d ≤ B :=
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) d)).trans
      ((Nat.pow_le_pow_right (by decide) (Nat.le_succ d)).trans h37B)
  obtain ⟨hs72, hB', hlen', hne', hself'⟩ := Reaches.assign_bound
    (P := matPowThresholdCatProgram) (w := w) (cat := cat) (v := rest.length + 1) hB72 hlen72
    (show matPowThresholdCatProgram.instr 72 = _ from rfl)
    (by simp only [eval_add, eval_reg, eval_const, List.getD_set_ne (show 15 ≠ 16 by decide),
      r65, h58_16]) (by omega)
  exact ⟨(r65.set 15 s2).set 16 (rest.length + 1), (hs64.trans hto72).trans hs72, hB', hlen',
    fun i hi => (hne' i (by omega)).trans
      ((List.getD_set_ne (by omega)).trans (hne65 i (by omega))),
    (hne' 15 (by decide)).trans (List.getD_set_self (by simp [r65, hlen58])), hself' (by decide)⟩

private theorem reaches_matPow_oneStep_succ (I : MatPowThresholdInstance) {B k' : ℕ}
    (hMB : MatPowBounds I B) (f : MatPowFrame) (rest : List MatPowFrame)
    (hk : Nat.clog 2 I.steps - rest.length = k' + 1)
    (r54 : List ℕ) (cat : List Bool)
    (hB54 : ∀ x ∈ r54, x ≤ B) (hlen54 : r54.length = 28) (hI : InstanceRegs I r54)
    (h54_15 : r54.getD 15 0 = encodeMatPowStack rest) (h54_16 : r54.getD 16 0 = rest.length)
    (h54_17 : r54.getD 17 0 = encodeMatPowFrame f)
    (h54_18 : r54.getD 18 0 = (matPowTarget (Nat.clog 2 I.steps) rest.length f.whichTarget).val)
    (hclen : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ cat.length) :
    let d := Nat.clog 2 I.steps
    let m := I.bitWidth
    let res := matPowIterStep (I.toMatrix (ZMod (2 ^ m))) d (f :: rest, decodeMats I.n d m cat)
    ∃ regs' cat',
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨54, r54, cat⟩ ⟨46, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 28 ∧
      (∀ i < 15, regs'.getD i 0 = r54.getD i 0) ∧
      regs'.getD 15 0 = encodeMatPowStack res.1 ∧
      (res.1 ≠ [] → regs'.getD 16 0 = res.1.length - 1) ∧
      cat'.length = cat.length ∧
      decodeMats I.n d m cat' = res.2 ∧
      (∀ idx, (2 * d + 1) * I.n * I.n * m ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  intro d m res
  have hdB := hMB.two_clog_add_le
  have hs54 := mp_lt (w := I.encode) (cat := cat) hB54 hlen54
    (show matPowThresholdCatProgram.instr 54 = _ from rfl) (dst := 56)
    (by simp only [eval_const, eval_sub, eval_reg, hI.r6, h54_16, hk, Nat.zero_lt_succ, ↓reduceIte])
  obtain ⟨hs567, hB58, hlen58, h58_ne, h58_19, h58_20⟩ := Reaches.assign_pair (w := I.encode)
    (cat := cat) (v₁ := 2 * k' + 1) (v₂ := 2 * k' + 2) hB54 hlen54
    (show matPowThresholdCatProgram.instr 56 = _ from rfl)
    (show matPowThresholdCatProgram.instr 57 = _ from rfl)
    (by simp only [eval_add, eval_mul, eval_sub, eval_reg, eval_const, hI.r6, h54_16, hk,
      Nat.add_sub_cancel]) (by omega)
    (by simp only [eval_add, eval_mul, eval_sub, eval_reg, eval_const,
      List.getD_set_ne (show 19 ≠ 6 by decide), List.getD_set_ne (show 19 ≠ 16 by decide),
      hI.r6, h54_16, hk, Nat.add_sub_cancel]) (by omega)
  have h58_lt15 (i : ℕ) (hi : i < 15) : _ = r54.getD i 0 := h58_ne i (by omega) (by omega)
  have hI58 : InstanceRegs I _ := hI.of_eq 15 (by decide) h58_lt15
  have h58_15 : _ = encodeMatPowStack rest := (h58_ne 15 (by decide) (by decide)).trans h54_15
  have h58_16 : _ = rest.length := (h58_ne 16 (by decide) (by decide)).trans h54_16
  have h58_17 : _ = encodeMatPowFrame f := (h58_ne 17 (by decide) (by decide)).trans h54_17
  have h58_18 : _ = (matPowTarget d rest.length f.whichTarget).val :=
    (h58_ne 18 (by decide) (by decide)).trans h54_18
  have hpre58 := hs54.trans hs567
  rcases f with ⟨wT, sgn, ⟨ph, hph⟩⟩
  have hres_def := matPowIterStep_succ_eq (I.toMatrix (ZMod (2 ^ m))) d k' wT sgn hph rest hk
    (decodeMats I.n d m cat)
  change res = _ at hres_def
  have hph_m : encodeMatPowFrame ⟨wT, sgn, ⟨ph, hph⟩⟩ % 9 = ph := encodeMatPowFrame_mod_9 _
  have hs58 := mp_lt (w := I.encode) (cat := cat) hB58 hlen58
    (show matPowThresholdCatProgram.instr 58 = _ from rfl) (dst := if ph < 8 then 59 else 73)
    (by simp only [eval_mod, eval_reg, eval_const, h58_17, hph_m])
  by_cases hph8 : ph < 8
  · simp only [hph8, ↓reduceIte] at hs58
    by_cases heven : ph % 2 = 0
    · have hs59 := mp_lt (w := I.encode) (cat := cat) hB58 hlen58
        (show matPowThresholdCatProgram.instr 59 = _ from rfl) (dst := 60)
        (by simp only [eval_const, eval_mod, eval_reg, h58_17, hph_m, heven, Nat.lt_irrefl,
          ↓reduceIte])
      obtain ⟨rg', ct', hrun, hB', hlen', hreg', h15', h16', hcl', hmat', hoth'⟩ :=
        reaches_matPow_succ_even I hMB wT sgn hph8 rest hk _ cat hB58 hlen58 hI58
          h58_15 h58_16 h58_17 h58_18 (h58_19 (by decide) (by decide)) (h58_20 (by decide)) hclen
      rw [hres_def]
      simp only [hph8, ↓reduceDIte, heven, ↓reduceIte]
      exact ⟨rg', ct', ((hpre58.trans hs58).trans hs59).trans hrun, hB', hlen',
        fun i hi => (hreg' i hi).trans (h58_lt15 i hi), h15', fun _ => h16', hcl', hmat', hoth'⟩
    · have hs59 := mp_lt (w := I.encode) (cat := cat) hB58 hlen58
        (show matPowThresholdCatProgram.instr 59 = _ from rfl) (dst := 64)
        (by simp only [eval_const, eval_mod, eval_reg, h58_17, hph_m, show ph % 2 = 1 by omega,
          Nat.zero_lt_one, ↓reduceIte])
      obtain ⟨rg', hrun, hB', hlen', hreg', h15', h16'⟩ :=
        reaches_matPow_succ_odd (w := I.encode) hMB.pow37_le wT sgn hph8 (by omega)
          rest (by omega) _ cat hB58 hlen58 h58_15 h58_16 h58_17
      rw [hres_def]
      simp only [hph8, ↓reduceDIte, heven, ↓reduceIte]
      exact ⟨rg', cat, ((hpre58.trans hs58).trans hs59).trans hrun, hB', hlen',
        fun i hi => (hreg' i hi).trans (h58_lt15 i hi), h15', fun _ => h16',
        rfl, rfl, fun _ _ => rfl⟩
  · simp only [hph8, ↓reduceIte] at hs58
    obtain ⟨hs73, hB', hlen', hne', hself'⟩ := Reaches.assign_bound
      (P := matPowThresholdCatProgram) (w := I.encode) (cat := cat) (v := rest.length - 1)
      hB58 hlen58 (show matPowThresholdCatProgram.instr 73 = _ from rfl)
      (by simp only [eval_sub, eval_reg, eval_const, h58_16]) (by omega)
    rw [hres_def]
    simp only [hph8, ↓reduceDIte]
    exact ⟨_, cat, (hpre58.trans hs58).trans hs73, hB', hlen',
      fun i hi => (hne' i (by omega)).trans (h58_lt15 i hi),
      (hne' 15 (by decide)).trans h58_15, fun _ => hself' (by decide), rfl, rfl, fun _ _ => rfl⟩

/-- Compute `matPowTarget d rest.length f.whichTarget` into register `18` (`49 → 54`). -/
private theorem reaches_matPow_target {w : List Bool} {B d : ℕ}
    (f : MatPowFrame) (rest : List MatPowFrame) (hrest : rest.length ≤ d)
    (r49 : List ℕ) (cat : List Bool)
    (hB49 : ∀ x ∈ r49, x ≤ B) (hlen49 : r49.length = 28)
    (h6 : r49.getD 6 0 = d) (h49_16 : r49.getD 16 0 = rest.length)
    (h49_17 : r49.getD 17 0 = encodeMatPowFrame f) :
    matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
      ⟨49, r49, cat⟩ ⟨54, r49.set 18 (matPowTarget d rest.length f.whichTarget).val, cat⟩ := by
  have hwT_div := encodeMatPowFrame_div_18 f
  by_cases hr0 : rest.length = 0
  · have hs49 := mp_lt (w := w) (cat := cat) hB49 hlen49
      (show matPowThresholdCatProgram.instr 49 = _ from rfl) (dst := 50)
      (by simp only [eval_const, eval_reg, h49_16, hr0, Nat.lt_irrefl, ↓reduceIte])
    have hs50 := Reaches.assign (P := matPowThresholdCatProgram) (w := w) (cat := cat) hB49 hlen49
      (show matPowThresholdCatProgram.instr 50 = _ from rfl)
    simpa only [eval_const, matPowTarget, hr0, ↓reduceDIte, Fin.val_zero] using hs49.trans hs50
  · have hs49 := mp_lt (w := w) (cat := cat) hB49 hlen49
      (show matPowThresholdCatProgram.instr 49 = _ from rfl) (dst := 51)
      (by simp only [eval_const, eval_reg, h49_16, show 0 < rest.length by omega, ↓reduceIte])
    have hs51 := mp_lt (w := w) (cat := cat) hB49 hlen49
      (show matPowThresholdCatProgram.instr 51 = _ from rfl)
      (dst := if f.whichTarget then 53 else 52)
      (by cases hwT : f.whichTarget <;> simp [-List.getD_eq_getElem?_getD, h49_17, hwT_div, hwT])
    cases hwT : f.whichTarget
    · simp only [hwT, Bool.false_eq_true, ↓reduceIte] at hs51
      have hs52 := Reaches.assign (P := matPowThresholdCatProgram) (w := w) (cat := cat) hB49 hlen49
        (show matPowThresholdCatProgram.instr 52 = _ from rfl)
      simpa only [eval_add, eval_mul, eval_sub, eval_reg, eval_const, h6, h49_16, matPowTarget, hr0,
        hrest, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] using (hs49.trans hs51).trans hs52
    · simp only [hwT, ↓reduceIte] at hs51
      have hs53 := Reaches.assign (P := matPowThresholdCatProgram) (w := w) (cat := cat) hB49 hlen49
        (show matPowThresholdCatProgram.instr 53 = _ from rfl)
      simpa only [eval_add, eval_mul, eval_sub, eval_reg, eval_const, h6, h49_16, matPowTarget, hr0,
        hrest, ↓reduceDIte, ↓reduceIte] using (hs49.trans hs51).trans hs53

/-- Leaf case (`d - rest.length = 0`) of `reaches_matPow_oneStep` (`54 → 46`). -/
private theorem reaches_matPow_leaf_step (I : MatPowThresholdInstance) {B : ℕ}
    (hMB : MatPowBounds I B) (f : MatPowFrame) (rest : List MatPowFrame)
    (hk : Nat.clog 2 I.steps - rest.length = 0) (r54 : List ℕ) (cat : List Bool)
    (hB54 : ∀ x ∈ r54, x ≤ B) (hlen54 : r54.length = 28) (hI : InstanceRegs I r54)
    (h54_15 : r54.getD 15 0 = encodeMatPowStack rest) (h54_16 : r54.getD 16 0 = rest.length)
    (h54_17 : r54.getD 17 0 = encodeMatPowFrame f)
    (h54_18 : r54.getD 18 0 = (matPowTarget (Nat.clog 2 I.steps) rest.length f.whichTarget).val)
    (hclen : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ cat.length) :
    let d := Nat.clog 2 I.steps
    let m := I.bitWidth
    let res := matPowIterStep (I.toMatrix (ZMod (2 ^ m))) d (f :: rest, decodeMats I.n d m cat)
    ∃ regs' cat',
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨54, r54, cat⟩ ⟨46, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 28 ∧
      (∀ i < 15, regs'.getD i 0 = r54.getD i 0) ∧
      regs'.getD 15 0 = encodeMatPowStack res.1 ∧
      (res.1 ≠ [] → regs'.getD 16 0 = res.1.length - 1) ∧
      cat'.length = cat.length ∧
      decodeMats I.n d m cat' = res.2 ∧
      (∀ idx, (2 * d + 1) * I.n * I.n * m ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  intro d m res
  let dstFin := matPowTarget d rest.length f.whichTarget
  have hres_eq : res = (rest, Function.update (decodeMats I.n d m cat) dstFin
      (decodeMats I.n d m cat dstFin + signedOne f.sign * I.toMatrix (ZMod (2 ^ m)))) :=
    matPowIterStep_eq_zero _ d f rest _ hk
  have hs54 := mp_lt (w := I.encode) (cat := cat) hB54 hlen54
    (show matPowThresholdCatProgram.instr 54 = _ from rfl) (dst := 55)
    (by simp only [eval_const, eval_sub, eval_reg, hI.r6, h54_16, hk, Nat.lt_irrefl, ↓reduceIte])
  obtain ⟨hs55, hB74, hlen74, hne74, hself74⟩ := Reaches.assign_bound
    (P := matPowThresholdCatProgram) (w := I.encode) (cat := cat)
    (v := if f.sign then 1 else 0) hB54 hlen54
    (show matPowThresholdCatProgram.instr 55 = _ from rfl)
    (by simp only [eval_mod, eval_div, eval_reg, eval_const, h54_17, encodeMatPowFrame_div_9_mod_2])
    (by cases f.sign <;> simp [hMB.one_le])
  obtain ⟨r73, cat', hleaf, hB73, hlen73, hreg73, hcl', hmat', hoth'⟩ :=
    reaches_leafBlock I dstFin.isLt hMB.one_le f.sign
      _ cat hB74 hlen74
      ((hne74 0 (by decide)).trans hI.r0) ((hne74 5 (by decide)).trans hI.r5)
      ((hne74 8 (by decide)).trans hI.r8) ((hne74 18 (by decide)).trans h54_18)
      (hself74 (by decide)) hclen
  have hrestB : rest.length ≤ B := h54_16 ▸ List.getD_le_of_forall_le hB54 16
  obtain ⟨hs73, hB', hlen', hne', hself'⟩ := Reaches.assign_bound
    (P := matPowThresholdCatProgram) (w := I.encode) (cat := cat') (v := rest.length - 1)
    hB73 hlen73 (show matPowThresholdCatProgram.instr 73 = _ from rfl)
    (by simp only [eval_sub, eval_reg, eval_const, hreg73 16 (by decide), hne74 16 (by decide),
      h54_16]) (by omega)
  rw [hres_eq]
  exact ⟨_, cat', ((hs54.trans hs55).trans hleaf).trans hs73, hB', hlen',
    fun i hi => (hne' i (by omega)).trans ((hreg73 i (by omega)).trans (hne74 i (by omega))),
    (hne' 15 (by decide)).trans
      ((hreg73 15 (by decide)).trans ((hne74 15 (by decide)).trans h54_15)),
    fun _ => hself' (by decide), hcl', hmat', hoth'⟩

private theorem reaches_matPow_oneStep (I : MatPowThresholdInstance) {B : ℕ}
    (hMB : MatPowBounds I B) (f : MatPowFrame) (rest : List MatPowFrame)
    (hrest : rest.length ≤ Nat.clog 2 I.steps) (regs : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 28) (hI : InstanceRegs I regs)
    (h15 : regs.getD 15 0 = encodeMatPowStack (f :: rest)) (h16 : regs.getD 16 0 = rest.length)
    (hclen : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ cat.length) :
    let d := Nat.clog 2 I.steps
    let m := I.bitWidth
    let res := matPowIterStep (I.toMatrix (ZMod (2 ^ m))) d (f :: rest, decodeMats I.n d m cat)
    ∃ regs' cat',
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨46, regs, cat⟩ ⟨46, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 28 ∧
      (∀ i < 15, regs'.getD i 0 = regs.getD i 0) ∧
      regs'.getD 15 0 = encodeMatPowStack res.1 ∧
      (res.1 ≠ [] → regs'.getD 16 0 = res.1.length - 1) ∧
      cat'.length = cat.length ∧
      decodeMats I.n d m cat' = res.2 ∧
      (∀ idx, (2 * d + 1) * I.n * I.n * m ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  intro d m res
  have hfB : encodeMatPowFrame f ≤ B := by
    have hflt := encodeMatPowFrame_lt f
    have h37 : 37 ≤ 37 ^ (Nat.clog 2 I.steps + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) 37
    have := hMB.pow37_le
    omega
  have hrest_B : encodeMatPowStack rest ≤ B :=
    ((encodeStackBase_lt_pow (B := 37) (enc := encodeMatPowFrame)
      (fun g => Nat.succ_lt_succ (encodeMatPowFrame_lt g)) rest).le.trans
        (Nat.pow_le_pow_right (by omega) (by omega))).trans hMB.pow37_le
  have hf37 : encodeMatPowFrame f + 1 < 37 := Nat.succ_lt_succ (encodeMatPowFrame_lt f)
  have hs46 := mp_lt (w := I.encode) (cat := cat) hB hlen
    (show matPowThresholdCatProgram.instr 46 = _ from rfl) (dst := 47)
    (by simp only [eval_const, eval_reg, h15, encodeMatPowStack, encodeStackBase_cons_pos,
      ↓reduceIte])
  obtain ⟨hs478, hB49, hlen49, h49_ne, h49_17, h49_15⟩ := Reaches.assign_pair (w := I.encode)
    (cat := cat) (v₁ := encodeMatPowFrame f) (v₂ := encodeMatPowStack rest) hB hlen
    (show matPowThresholdCatProgram.instr 47 = _ from rfl)
    (show matPowThresholdCatProgram.instr 48 = _ from rfl)
    (by simp only [eval_sub, eval_mod, eval_reg, eval_const, h15, encodeMatPowStack,
      encodeStackBase_cons_mod hf37]) hfB
    (by simp only [eval_div, eval_reg, eval_const, List.getD_set_ne (show 17 ≠ 15 by decide),
      h15, encodeMatPowStack, encodeStackBase_cons_div hf37]) hrest_B
  let dstFin := matPowTarget d rest.length f.whichTarget
  have hto54 := reaches_matPow_target (w := I.encode) f rest hrest _ cat hB49 hlen49
    ((h49_ne 6 (by decide) (by decide)).trans hI.r6)
    ((h49_ne 16 (by decide) (by decide)).trans h16) (h49_17 (by decide) (by decide))
  let r54 :=
    ((regs.set 17 (encodeMatPowFrame f)).set 15 (encodeMatPowStack rest)).set 18 dstFin.val
  have hdstB : dstFin.val ≤ B :=
    dstFin.isLt.le.trans (Nat.le_trans (Nat.le_succ _) hMB.two_clog_add_le)
  have hB54 : ∀ x ∈ r54, x ≤ B := List.forall_mem_set_of_forall_mem hB49 hdstB
  have hlen54 : r54.length = 28 := by simp [r54, hlen]
  have h54_lt15 (i : ℕ) (hi : i < 15) : r54.getD i 0 = regs.getD i 0 :=
    (List.getD_set_ne (by omega)).trans (h49_ne i (by omega) (by omega))
  have hI54 : InstanceRegs I r54 := hI.of_eq 15 (by decide) h54_lt15
  have h54_15 : r54.getD 15 0 = encodeMatPowStack rest :=
    (List.getD_set_ne (by decide)).trans (h49_15 (by decide))
  have h54_16 : r54.getD 16 0 = rest.length :=
    (List.getD_set_ne (by decide)).trans ((h49_ne 16 (by decide) (by decide)).trans h16)
  have h54_17 : r54.getD 17 0 = encodeMatPowFrame f :=
    (List.getD_set_ne (by decide)).trans (h49_17 (by decide) (by decide))
  have h54_18 : r54.getD 18 0 = dstFin.val := List.getD_set_self (by simp [hlen])
  have hpre54 := (hs46.trans hs478).trans hto54
  cases hk : d - rest.length with
  | zero =>
    obtain ⟨rg', ct', hrun, hB', hlen', hreg', h15', h16', hcl', hmat', hoth'⟩ :=
      reaches_matPow_leaf_step I hMB f rest hk _ cat hB54 hlen54 hI54 h54_15 h54_16 h54_17 h54_18
        hclen
    exact ⟨rg', ct', hpre54.trans hrun, hB', hlen', fun i hi => (hreg' i hi).trans (h54_lt15 i hi),
      h15', h16', hcl', hmat', hoth'⟩
  | succ k' =>
    obtain ⟨rg', ct', hrun, hB', hlen', hreg', h15', h16', hcl', hmat', hoth'⟩ :=
      reaches_matPow_oneStep_succ I hMB f rest hk _ cat hB54 hlen54 hI54 h54_15 h54_16 h54_17
        h54_18 hclen
    exact ⟨rg', ct', hpre54.trans hrun, hB', hlen', fun i hi => (hreg' i hi).trans (h54_lt15 i hi),
      h15', h16', hcl', hmat', hoth'⟩

private theorem reaches_matPow (I : MatPowThresholdInstance) {B : ℕ}
    (hMB : MatPowBounds I B) (topSign : Bool) (regs : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 28) (hI : InstanceRegs I regs)
    (h15 : regs.getD 15 0 = encodeMatPowStack [⟨false, topSign, ⟨0, by decide⟩⟩])
    (h16 : regs.getD 16 0 = 0)
    (hclen : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ cat.length) :
    let d := Nat.clog 2 I.steps
    let m := I.bitWidth
    ∃ regs' cat',
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨46, regs, cat⟩ ⟨27, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 28 ∧
      (∀ i < 15, regs'.getD i 0 = regs.getD i 0) ∧
      cat'.length = cat.length ∧
      decodeMats I.n d m cat' =
        Function.update (decodeMats I.n d m cat) ⟨0, by omega⟩
          (decodeMats I.n d m cat ⟨0, by omega⟩ +
            signedOne topSign * (I.toMatrix (ZMod (2 ^ m)) ^ (2 ^ d))) ∧
      (∀ idx, (2 * d + 1) * I.n * I.n * m ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  intro d m
  let A : Matrix (Fin I.n) (Fin I.n) (ZMod (2 ^ m)) := I.toMatrix (ZMod (2 ^ m))
  let S0 := decodeMats I.n d m cat
  let st0 : List MatPowFrame := [⟨false, topSign, ⟨0, by decide⟩⟩]
  have hiter : ∀ t : ℕ, ∃ rg ct,
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨46, regs, cat⟩ ⟨46, rg, ct⟩ ∧
      (∀ x ∈ rg, x ≤ B) ∧ rg.length = 28 ∧
      (∀ i < 15, rg.getD i 0 = regs.getD i 0) ∧
      rg.getD 15 0 = encodeMatPowStack ((matPowIterStep A d)^[t] (st0, S0)).1 ∧
      (((matPowIterStep A d)^[t] (st0, S0)).1 ≠ [] →
        rg.getD 16 0 = ((matPowIterStep A d)^[t] (st0, S0)).1.length - 1) ∧
      ct.length = cat.length ∧
      decodeMats I.n d m ct = ((matPowIterStep A d)^[t] (st0, S0)).2 ∧
      (∀ idx, (2 * d + 1) * I.n * I.n * m ≤ idx → ct.getD idx false = cat.getD idx false) := by
    intro t
    induction t with
    | zero =>
      exact ⟨regs, cat, .refl _, hB, hlen, fun _ _ => rfl, h15, fun _ => h16, rfl, rfl,
        fun _ _ => rfl⟩
    | succ t ih =>
      obtain ⟨rg, ct, hrun, hB_, hlen_, hreg_, h15_, h16_, hcl_, hmat_, hoth_⟩ := ih
      have hst_le := matPowIterStep_stack_le A d t st0 (by simp [st0]) S0
      rw [Function.iterate_succ_apply']
      rcases hst : (matPowIterStep A d)^[t] (st0, S0) with ⟨_ | ⟨f, rest⟩, S⟩
      · exact ⟨rg, ct, hrun, hB_, hlen_, hreg_, by simpa [hst, matPowIterStep] using h15_,
          fun h => absurd rfl h, hcl_, by simpa [hst, matPowIterStep] using hmat_, hoth_⟩
      · rw [hst] at hst_le h15_ h16_ hmat_
        obtain ⟨rg', ct', hone, hB', hlen', hreg', h15', h16'', hcl', hmat', hoth'⟩ :=
          reaches_matPow_oneStep I hMB f rest (by simp only [List.length_cons] at hst_le; omega)
            rg ct hB_ hlen_ (hI.of_eq 15 (by decide) hreg_)
            h15_ (by simpa using h16_ (List.cons_ne_nil f rest)) (by omega)
        dsimp only at hmat_
        refine ⟨rg', ct', hrun.trans hone, hB', hlen', fun i hi => (hreg' i hi).trans (hreg_ i hi),
          by simpa [hst, hmat_, A, d, m] using h15',
          fun hne => by
            simpa [hst, hmat_, A, d, m] using h16'' (by simpa [hst, hmat_, A, d, m] using hne),
          hcl'.trans hcl_, by simpa [hst, hmat_, A, d, m] using hmat',
          fun idx hidx => (hoth' idx hidx).trans (hoth_ idx hidx)⟩
  obtain ⟨rg, ct, hrun, hB_, hlen_, hreg_, h15_, _, hcl_, hmat_, hoth_⟩ :=
    hiter (matPowIterSteps d)
  have hspec := matPowIterStep_spec A d topSign S0
  have h15_zero : rg.getD 15 0 = 0 := by rw [h15_, hspec]; rfl
  have hs46 := mp_lt (w := I.encode) (cat := ct) hB_ hlen_
    (show matPowThresholdCatProgram.instr 46 = _ from rfl) (dst := 27)
    (by simp only [eval_const, eval_reg, h15_zero, Nat.lt_irrefl, ↓reduceIte])
  refine ⟨rg, ct, hrun.trans hs46, hB_, hlen_, hreg_, hcl_, ?_, hoth_⟩
  rw [hmat_, hspec]
  rfl

/-! ### `Nat.clog 2` setup helper and outer streaming threshold extraction loop (`20 → 43`) -/

private theorem reaches_clog_loop {w : List Bool} {B lInit rTarget rLog rPow target : ℕ}
    (hiInit : matPowThresholdCatProgram.instr lInit = .assign rPow (const 1) (lInit + 1))
    (hi0 : matPowThresholdCatProgram.instr (lInit + 1) =
      .lt (reg rPow) (reg rTarget) (lInit + 2) (lInit + 4))
    (hi1 : matPowThresholdCatProgram.instr (lInit + 2) =
      .assign rLog (add (reg rLog) (const 1)) (lInit + 3))
    (hi2 : matPowThresholdCatProgram.instr (lInit + 3) =
      .assign rPow (mul (const 2) (reg rPow)) (lInit + 1))
    (hLog : rLog < 28) (hPow : rPow < 28)
    (hneLT : rLog ≠ rTarget) (hnePT : rPow ≠ rTarget) (hneLP : rLog ≠ rPow)
    (hpB : 2 ^ Nat.clog 2 target ≤ B) (regs : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 28)
    (hT : regs.getD rTarget 0 = target) (hL0 : regs.getD rLog 0 = 0) :
    ∃ rg',
      matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
        ⟨lInit, regs, cat⟩ ⟨lInit + 4, rg', cat⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 28 ∧
      (∀ i, i ≠ rLog → i ≠ rPow → rg'.getD i 0 = regs.getD i 0) ∧
      rg'.getD rLog 0 = Nat.clog 2 target ∧ rg'.getD rPow 0 = 2 ^ Nat.clog 2 target := by
  have hdB : Nat.clog 2 target ≤ B := Nat.lt_two_pow_self.le.trans hpB
  have hloop : ∀ (rem k : ℕ) (rg : List ℕ),
      k + rem = Nat.clog 2 target → (∀ x ∈ rg, x ≤ B) → rg.length = 28 →
      rg.getD rTarget 0 = target → rg.getD rLog 0 = k → rg.getD rPow 0 = 2 ^ k →
      ∃ rg',
        matPowThresholdCatProgram.Reaches w (matPowThresholdCatProgram.Running B)
          ⟨lInit + 1, rg, cat⟩ ⟨lInit + 4, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 28 ∧
        (∀ i, i ≠ rLog → i ≠ rPow → rg'.getD i 0 = rg.getD i 0) ∧
        rg'.getD rLog 0 = Nat.clog 2 target ∧ rg'.getD rPow 0 = 2 ^ Nat.clog 2 target := by
    intro rem
    induction rem with
    | zero =>
      intro k rg hk hBg hlg hTg hLg hPg
      obtain rfl : k = Nat.clog 2 target := by omega
      have hge : target ≤ 2 ^ Nat.clog 2 target := Nat.le_pow_clog (by decide) target
      exact ⟨rg, mp_lt hBg hlg hi0 (by simp only [eval_reg, hPg, hTg,
        show ¬ 2 ^ Nat.clog 2 target < target by omega, ↓reduceIte]),
        hBg, hlg, fun _ _ _ => rfl, hLg, hPg⟩
    | succ rem ih =>
      intro k rg hk hBg hlg hTg hLg hPg
      have hlt : 2 ^ k < target := by
        by_contra hge
        have := (Nat.clog_le_iff_le_pow (by decide)).mpr (show target ≤ 2 ^ k by omega)
        omega
      have hs0 := mp_lt (w := w) (cat := cat) hBg hlg hi0 (dst := lInit + 2)
        (by simp only [eval_reg, hPg, hTg, hlt, ↓reduceIte])
      obtain ⟨hs12, hB2, hlen2, hne2, h2L, h2P⟩ := Reaches.assign_pair (w := w) (cat := cat)
        (v₁ := k + 1) (v₂ := 2 ^ (k + 1)) hBg hlg hi1 hi2
        (by simp only [eval_add, eval_reg, eval_const, hLg]) (by omega)
        (by simp only [eval_mul, eval_const, eval_reg, List.getD_set_ne hneLP, hPg, pow_succ'])
        ((Nat.pow_le_pow_right (by decide) (by omega)).trans hpB)
      obtain ⟨rg', htail, hB', hlen', hne', hL', hP'⟩ := ih (k + 1) _ (by omega) hB2 hlen2
        ((hne2 rTarget hneLT.symm hnePT.symm).trans hTg) (h2L hneLP hLog) (h2P hPow)
      exact ⟨rg', (hs0.trans hs12).trans htail, hB', hlen',
        fun i h1 h2 => (hne' i h1 h2).trans (hne2 i h1 h2), hL', hP'⟩
  obtain ⟨hsInit, hB0, hlen0, hne0, hself0⟩ := Reaches.assign_bound
    (P := matPowThresholdCatProgram) (w := w) (cat := cat) (v := 1) hB hlen hiInit rfl
    (Nat.one_le_two_pow.trans hpB)
  obtain ⟨rg', hrun, hB', hlen', hne', hL', hP'⟩ :=
    hloop (Nat.clog 2 target) 0 _ (Nat.zero_add _) hB0 hlen0
      ((hne0 rTarget hnePT.symm).trans hT) ((hne0 rLog hneLP).trans hL0) (hself0 hPow)
  exact ⟨rg', hsInit.trans hrun, hB', hlen',
    fun i h1 h2 => (hne' i h1 h2).trans (hne0 i h2), hL', hP'⟩

private theorem bool_xor3_toNat (a b c : Bool) :
    (a.toNat + b.toNat + c.toNat) % 2 = (a ^^ b ^^ c).toNat := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_maj3_toNat (a b c : Bool) :
    (a.toNat + b.toNat + c.toNat) / 2 = ((a && b) || (a && c) || (b && c)).toNat := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Helper call site (`l0 → 46 → 27`) launching `reaches_matPow` with initial frame `c15` and
return selector `c14`. -/
private theorem reaches_matPow_call (I : MatPowThresholdInstance) {B l0 c15 c14 : ℕ}
    (hMB : MatPowBounds I B) (topSign : Bool)
    (hi0 : matPowThresholdCatProgram.instr l0 = .assign 15 (const c15) (l0 + 1))
    (hi1 : matPowThresholdCatProgram.instr (l0 + 1) = .assign 16 (const 0) (l0 + 2))
    (hi2 : matPowThresholdCatProgram.instr (l0 + 2) = .assign 14 (const c14) 46)
    (hc15 : c15 = encodeMatPowStack [⟨false, topSign, ⟨0, by decide⟩⟩])
    (hc14B : c14 ≤ B) (rgIn : List ℕ) (ctIn : List Bool)
    (hBIn : ∀ x ∈ rgIn, x ≤ B) (hlenIn : rgIn.length = 28) (hI : InstanceRegs I rgIn)
    (hctIn : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ ctIn.length) :
    let d := Nat.clog 2 I.steps
    let m := I.bitWidth
    ∃ rgOut ctOut,
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨l0, rgIn, ctIn⟩ ⟨27, rgOut, ctOut⟩ ∧
      (∀ x ∈ rgOut, x ≤ B) ∧ rgOut.length = 28 ∧
      (∀ i < 14, rgOut.getD i 0 = rgIn.getD i 0) ∧
      rgOut.getD 14 0 = c14 ∧
      ctOut.length = ctIn.length ∧
      decodeMats I.n d m ctOut =
        Function.update (decodeMats I.n d m ctIn) ⟨0, by omega⟩
          (decodeMats I.n d m ctIn ⟨0, by omega⟩ +
            signedOne topSign * (I.toMatrix (ZMod (2 ^ m)) ^ (2 ^ d))) ∧
      (∀ idx, (2 * d + 1) * I.n * I.n * m ≤ idx →
        ctOut.getD idx false = ctIn.getD idx false) := by
  intro d m
  obtain ⟨hs01, hBB, hlenB, hB_ne, hB_15, hB_16⟩ := Reaches.assign_pair (w := I.encode)
    (cat := ctIn) (v₁ := c15) (v₂ := 0) hBIn hlenIn hi0 hi1 rfl
    (hc15 ▸ encodeMatPowStack_le_bound (by simp) hMB.pow37_le) rfl (Nat.zero_le _)
  obtain ⟨hs2, hBC, hlenC, hC_ne, hC_14⟩ := Reaches.assign_bound
    (P := matPowThresholdCatProgram) (w := I.encode) (cat := ctIn) (v := c14)
    hBB hlenB hi2 rfl hc14B
  have hC_lt14 (i : ℕ) (hi : i < 14) : _ = rgIn.getD i 0 :=
    (hC_ne i (by omega)).trans (hB_ne i (by omega) (by omega))
  obtain ⟨rgOut, ctOut, hmp, hBOut, hlenOut, hregOut, hclOut, hmatOut, hothOut⟩ :=
    reaches_matPow I hMB topSign _ ctIn hBC hlenC
      (hI.of_eq 14 (by decide) hC_lt14)
      ((hC_ne 15 (by decide)).trans ((hB_15 (by decide) (by decide)).trans hc15))
      ((hC_ne 16 (by decide)).trans (hB_16 (by decide))) hctIn
  exact ⟨rgOut, ctOut, (hs01.trans hs2).trans hmp, hBOut, hlenOut,
    fun i hi => (hregOut i (by omega)).trans (hC_lt14 i hi),
    (hregOut 14 (by decide)).trans (hC_14 (by decide)), hclOut, hmatOut, hothOut⟩

/-- Streaming lower-bit flag: some bit `j < min k thr` of `x` is set. -/
private def hasLoBit (m thr x k : ℕ) : Prop :=
  ∃ j : Fin m, j.val < k ∧ j.val < thr ∧ x.testBit j.val = true

/-- Streaming strict-threshold witness among the first `k` bits of `x`: either some bit
`thr < j < k` is set, or `thr < k` with bit `thr` and some bit `< thr` both set. -/
private def hasThrWitness (m thr x k : ℕ) : Prop :=
  (∃ j : Fin m, j.val < k ∧ thr < j.val ∧ x.testBit j.val = true) ∨
    (thr < k ∧ x.testBit thr = true ∧ ∃ j : Fin m, j.val < thr ∧ x.testBit j.val = true)

/-- When bit `bitIdx` cannot trigger the strict threshold `2 ^ thr < val` (either it is `0`, below
`thr`, or at `thr` with no lower bit set), `hasThrWitness m thr val (bitIdx + 1)` is equivalent to
`hasThrWitness m thr val bitIdx`. -/
private theorem ansProp_step_iff {m thr bitIdx val : ℕ}
    (h : val.testBit bitIdx = false ∨ bitIdx < thr ∨
      (bitIdx = thr ∧ ¬ hasLoBit m thr val bitIdx)) :
    hasThrWitness m thr val (bitIdx + 1) ↔ hasThrWitness m thr val bitIdx := by
  refine ⟨fun h1 => ?_, fun h1 => h1.elim
    (fun ⟨j, hj1, hj2, hjt⟩ => Or.inl ⟨j, by omega, hj2, hjt⟩)
    (fun ⟨ht1, ht2, hj⟩ => Or.inr ⟨by omega, ht2, hj⟩)⟩
  rcases h1 with ⟨j, hj1, hj2, hjt⟩ | ⟨ht1, ht2, ⟨j, hj2, hjt⟩⟩
  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj1) with hlt | heq
    · exact Or.inl ⟨j, hlt, hj2, hjt⟩
    · rcases h with hF | hlt | ⟨rfl, _⟩
      · exact absurd (heq ▸ hjt) (by simp [hF])
      · omega
      · omega
  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht1) with hlt | heq
    · exact Or.inr ⟨hlt, ht2, ⟨j, hj2, hjt⟩⟩
    · rcases h with hF | hlt | ⟨rfl, hno⟩
      · exact absurd (heq ▸ ht2) (by simp [hF])
      · omega
      · exact absurd ⟨j, by omega, hj2, hjt⟩ hno

/-- Streaming threshold-state update (`33 → 39`): updates registers `12` (`hasLoBit`) and `13`
(`hasThrWitness`) upon observing extracted bit `xBit = powVal.val.testBit bitIdx`. -/
private theorem reaches_outerBit_threshold (I : MatPowThresholdInstance) {B bitIdx : ℕ}
    (h1B : 1 ≤ B) (hbit : bitIdx < I.bitWidth) (powVal : ZMod (2 ^ I.bitWidth)) (xBit : Bool)
    (hxBit : xBit = powVal.val.testBit bitIdx) (rg33 : List ℕ) (catPlus : List Bool)
    (hB33 : ∀ x ∈ rg33, x ≤ B) (hlen33 : rg33.length = 28)
    (h4 : rg33.getD 4 0 = I.thr) (h9 : rg33.getD 9 0 = bitIdx)
    (h26 : rg33.getD 26 0 = xBit.toNat)
    (h12 : rg33.getD 12 0 =
      (open scoped Classical in if hasLoBit I.bitWidth I.thr powVal.val bitIdx then 1 else 0))
    (h13 : rg33.getD 13 0 =
      (open scoped Classical in
        if hasThrWitness I.bitWidth I.thr powVal.val bitIdx then 1 else 0)) :
    ∃ rg39,
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨33, rg33, catPlus⟩ ⟨39, rg39, catPlus⟩ ∧
      (∀ x ∈ rg39, x ≤ B) ∧ rg39.length = 28 ∧
      (∀ i < 12, rg39.getD i 0 = rg33.getD i 0) ∧
      rg39.getD 12 0 =
        (open scoped Classical in
          if hasLoBit I.bitWidth I.thr powVal.val (bitIdx + 1) then 1 else 0) ∧
      rg39.getD 13 0 =
        (open scoped Classical in
          if hasThrWitness I.bitWidth I.thr powVal.val (bitIdx + 1) then 1 else 0) := by
  open scoped Classical in
  let jFin : Fin I.bitWidth := ⟨bitIdx, hbit⟩
  have hs33 := mp_lt (w := I.encode) (cat := catPlus) hB33 hlen33
    (show matPowThresholdCatProgram.instr 33 = _ from rfl) (dst := if xBit then 34 else 39)
    (by cases xBit <;> simp [-List.getD_eq_getElem?_getD, eval_const, eval_reg, h26])
  cases hxb : xBit with
  | false =>
    simp only [hxb, Bool.false_eq_true, ↓reduceIte] at hs33
    have htbF : powVal.val.testBit bitIdx = false := by rw [← hxBit, hxb]
    have hlo_eq : hasLoBit I.bitWidth I.thr powVal.val (bitIdx + 1) ↔
        hasLoBit I.bitWidth I.thr powVal.val bitIdx := by
      refine ⟨fun ⟨j, hj1, hj2, hjt⟩ => ?_, fun ⟨j, hj1, hj2, hjt⟩ => ⟨j, by omega, hj2, hjt⟩⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj1) with hlt | heq
      · exact ⟨j, hlt, hj2, hjt⟩
      · exact absurd (heq ▸ hjt) (by simp [htbF])
    exact ⟨rg33, hs33, hB33, hlen33, fun _ _ => rfl, h12.trans (if_congr hlo_eq.symm rfl rfl),
      h13.trans (if_congr (ansProp_step_iff (Or.inl htbF)).symm rfl rfl)⟩
  | true =>
    simp only [hxb, ↓reduceIte] at hs33
    have htbT : powVal.val.testBit bitIdx = true := by rw [← hxBit, hxb]
    have hs34 := mp_lt (w := I.encode) (cat := catPlus) hB33 hlen33
      (show matPowThresholdCatProgram.instr 34 = _ from rfl)
      (dst := if bitIdx < I.thr then 35 else 36) (by simp only [eval_reg, h9, h4])
    by_cases hlt_thr : bitIdx < I.thr
    · simp only [hlt_thr, ↓reduceIte] at hs34
      obtain ⟨hs35, hB', hlen', hne', hself'⟩ := Reaches.assign_bound
        (P := matPowThresholdCatProgram) (w := I.encode) (cat := catPlus) (v := 1) hB33 hlen33
        (show matPowThresholdCatProgram.instr 35 = _ from rfl) rfl h1B
      exact ⟨rg33.set 12 1, (hs33.trans hs34).trans hs35, hB', hlen', fun i hi => hne' i (by omega),
        (hself' (by decide)).trans (ite_eq_left ⟨jFin, by simp [jFin], hlt_thr, htbT⟩).symm,
        (hne' 13 (by decide)).trans
          (h13.trans (if_congr (ansProp_step_iff (Or.inr (Or.inl hlt_thr))).symm rfl rfl))⟩
    · simp only [hlt_thr, ↓reduceIte] at hs34
      have hlo_eq : hasLoBit I.bitWidth I.thr powVal.val (bitIdx + 1) ↔
          hasLoBit I.bitWidth I.thr powVal.val bitIdx :=
        ⟨fun ⟨j, hj1, hj2, hjt⟩ => ⟨j, by omega, hj2, hjt⟩,
         fun ⟨j, hj1, hj2, hjt⟩ => ⟨j, by omega, hj2, hjt⟩⟩
      obtain ⟨hs38, hB', hlen', hne', hself'⟩ := Reaches.assign_bound
        (P := matPowThresholdCatProgram) (w := I.encode) (cat := catPlus) (v := 1) hB33 hlen33
        (show matPowThresholdCatProgram.instr 38 = _ from rfl) rfl h1B
      have hs36 := mp_lt (w := I.encode) (cat := catPlus) hB33 hlen33
        (show matPowThresholdCatProgram.instr 36 = _ from rfl)
        (dst := if I.thr < bitIdx then 38 else 37) (by simp only [eval_reg, h4, h9])
      by_cases hgt_thr : I.thr < bitIdx
      · simp only [hgt_thr, ↓reduceIte] at hs36
        exact ⟨rg33.set 13 1, ((hs33.trans hs34).trans hs36).trans hs38, hB', hlen',
          fun i hi => hne' i (by omega),
          (hne' 12 (by decide)).trans (h12.trans (if_congr hlo_eq.symm rfl rfl)),
          (hself' (by decide)).trans
            (ite_eq_left (Or.inl ⟨jFin, by simp [jFin], hgt_thr, htbT⟩)).symm⟩
      · simp only [hgt_thr, ↓reduceIte] at hs36
        have heq_thr : bitIdx = I.thr := by omega
        by_cases hlo : hasLoBit I.bitWidth I.thr powVal.val bitIdx
        · have hs37 := mp_lt (w := I.encode) (cat := catPlus) hB33 hlen33
            (show matPowThresholdCatProgram.instr 37 = _ from rfl) (dst := 38)
            (by simp only [eval_const, eval_reg, h12.trans (ite_eq_left hlo), Nat.zero_lt_one,
              ↓reduceIte])
          obtain ⟨j, _, hj2, hjt⟩ := hlo
          exact ⟨rg33.set 13 1, (((hs33.trans hs34).trans hs36).trans hs37).trans hs38, hB', hlen',
            fun i hi => hne' i (by omega),
            (hne' 12 (by decide)).trans (h12.trans (if_congr hlo_eq.symm rfl rfl)),
            (hself' (by decide)).trans
              (ite_eq_left (Or.inr ⟨by omega, heq_thr ▸ htbT, ⟨j, hj2, hjt⟩⟩)).symm⟩
        · have hs37 := mp_lt (w := I.encode) (cat := catPlus) hB33 hlen33
            (show matPowThresholdCatProgram.instr 37 = _ from rfl) (dst := 39)
            (by simp only [eval_const, eval_reg, h12.trans (ite_eq_right hlo), Nat.lt_irrefl,
              ↓reduceIte])
          exact ⟨rg33, ((hs33.trans hs34).trans hs36).trans hs37, hB33, hlen33, fun _ _ => rfl,
            h12.trans (if_congr hlo_eq.symm rfl rfl),
            h13.trans (if_congr (ansProp_step_iff (Or.inr (Or.inr ⟨heq_thr, hlo⟩))).symm rfl rfl)⟩

/-- Extract `xBit` into register `26` and update the carry register `11` (`27 → 33`). -/
private theorem reaches_outerBit_extract (I : MatPowThresholdInstance) {B bitIdx : ℕ}
    (h1B : 1 ≤ B) (baseVal powVal : ZMod (2 ^ I.bitWidth))
    (snap : Bool) (hsnap : snap = baseVal.val.testBit bitIdx)
    (rg27a : List ℕ) (catPlus : List Bool)
    (hB27a : ∀ x ∈ rg27a, x ≤ B) (hlen27a : rg27a.length = 28) (hI : InstanceRegs I rg27a)
    (h9 : rg27a.getD 9 0 = bitIdx) (h10 : rg27a.getD 10 0 = snap.toNat)
    (h11 : rg27a.getD 11 0 = (extractCarry baseVal.val (baseVal + powVal).val bitIdx).toNat)
    (h14 : rg27a.getD 14 0 = 0)
    (haddr_lt : flatAddr I.n I.bitWidth 0 I.s I.t bitIdx < catPlus.length)
    (hafter : catPlus.getD (flatAddr I.n I.bitWidth 0 I.s I.t bitIdx) false =
      (baseVal + powVal).val.testBit bitIdx) :
    let xBit := extractBit baseVal.val (baseVal + powVal).val bitIdx
    let carryNext := extractCarry baseVal.val (baseVal + powVal).val (bitIdx + 1)
    let after := catPlus.getD (flatAddr I.n I.bitWidth 0 I.s I.t bitIdx) false
    let rg33 := ((rg27a.set 25 after.toNat).set 26 xBit.toNat).set 11 carryNext.toNat
    matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
      ⟨27, rg27a, catPlus⟩ ⟨33, rg33, catPlus⟩ ∧
    (∀ x ∈ rg33, x ≤ B) ∧ rg33.length = 28 ∧
    (∀ i < 10, rg33.getD i 0 = rg27a.getD i 0) ∧
    rg33.getD 11 0 = carryNext.toNat ∧
    rg33.getD 12 0 = rg27a.getD 12 0 ∧
    rg33.getD 13 0 = rg27a.getD 13 0 ∧
    rg33.getD 26 0 = xBit.toNat := by
  intro xBit carryNext after rg33
  let carryCur := extractCarry baseVal.val (baseVal + powVal).val bitIdx
  have hs27a := mp_lt (w := I.encode) (cat := catPlus) hB27a hlen27a
    (show matPowThresholdCatProgram.instr 27 = _ from rfl) (dst := 28)
    (by simp only [eval_const, eval_reg, h14, Nat.lt_irrefl, ↓reduceIte])
  obtain ⟨h28_31, hB31, hlen31, h31_ne, h31_25⟩ := reaches_catRead_toReg (w := I.encode)
    (show matPowThresholdCatProgram.instr 28 = _ from rfl) rfl rfl h1B hB27a hlen27a
    (by simp only [addrExpr, flatAddr, flatMatAddr, eval_add, eval_mul, eval_reg, eval_const,
      Nat.add_zero, hI.r0, hI.r1, hI.r2, hI.r8, h9]) haddr_lt
  have hxf : (after.toNat + snap.toNat + carryCur.toNat) % 2 = xBit.toNat := by
    rw [show xBit = (after ^^ snap ^^ carryCur) by
      simp only [xBit, extractBit, after, hsnap, carryCur, hafter]]
    exact bool_xor3_toNat after snap carryCur
  have hcf : (snap.toNat + xBit.toNat + carryCur.toNat) / 2 = carryNext.toNat := by
    rw [show carryNext = ((snap && xBit) || (snap && carryCur) || (xBit && carryCur)) by
      simp [carryNext, extractCarry, hsnap, xBit, extractBit, carryCur]]
    exact bool_maj3_toNat snap xBit carryCur
  dsimp only [after, carryCur] at hxf hcf
  obtain ⟨hs312, hB33, hlen33, h33_ne, h33_26, h33_11⟩ := Reaches.assign_pair (w := I.encode)
    (cat := catPlus) (v₁ := xBit.toNat) (v₂ := carryNext.toNat) hB31 hlen31
    (show matPowThresholdCatProgram.instr 31 = _ from rfl)
    (show matPowThresholdCatProgram.instr 32 = _ from rfl)
    (by simp only [eval_mod, eval_add, eval_reg, eval_const, h31_25 (by decide),
      h31_ne 10 (by decide), h31_ne 11 (by decide), h10, h11, hxf])
    (by cases xBit <;> simp [h1B])
    (by simp only [eval_div, eval_add, eval_reg, eval_const,
      List.getD_set_self (show 26 < (rg27a.set 25 _).length by rw [hlen31]; decide),
      List.getD_set_ne (show 26 ≠ 10 by decide), List.getD_set_ne (show 26 ≠ 11 by decide),
      h31_ne 10 (by decide), h31_ne 11 (by decide), h10, h11, hcf])
    (by cases carryNext <;> simp [h1B])
  exact ⟨(hs27a.trans h28_31).trans hs312, hB33, hlen33,
    fun i hi => (h33_ne i (by omega) (by omega)).trans (h31_ne i (by omega)),
    h33_11 (by decide),
    (h33_ne 12 (by decide) (by decide)).trans (h31_ne 12 (by decide)),
    (h33_ne 13 (by decide) (by decide)).trans (h31_ne 13 (by decide)),
    h33_26 (by decide) (by decide)⟩

/-- Restore the catalytic tape from `catPlus` back to `τ` by subtracting `A ^ (2 ^ d)` and
incrementing the bit index register `9` (`39 → 20`). -/
private theorem reaches_outerBit_restore (I : MatPowThresholdInstance) {B bitIdx : ℕ}
    (hMB : MatPowBounds I B) (hbit : bitIdx < I.bitWidth) (τ catPlus : List Bool)
    (hcat_fits : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ τ.length)
    (hcl_plus : catPlus.length = τ.length)
    (hmat_plus : decodeMats I.n (Nat.clog 2 I.steps) I.bitWidth catPlus =
      Function.update (decodeMats I.n (Nat.clog 2 I.steps) I.bitWidth τ) ⟨0, by omega⟩
        (decodeMats I.n (Nat.clog 2 I.steps) I.bitWidth τ ⟨0, by omega⟩ +
          signedOne true * I.toMatrix (ZMod (2 ^ I.bitWidth)) ^ (2 ^ Nat.clog 2 I.steps)))
    (hoth_plus : ∀ idx, (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ idx →
      catPlus.getD idx false = τ.getD idx false)
    (rg39 : List ℕ) (hB39 : ∀ x ∈ rg39, x ≤ B) (hlen39 : rg39.length = 28)
    (hI : InstanceRegs I rg39) (h9 : rg39.getD 9 0 = bitIdx) :
    ∃ rgNext,
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨39, rg39, catPlus⟩ ⟨20, rgNext, τ⟩ ∧
      (∀ x ∈ rgNext, x ≤ B) ∧ rgNext.length = 28 ∧
      (∀ i < 14, i ≠ 9 → rgNext.getD i 0 = rg39.getD i 0) ∧
      rgNext.getD 9 0 = bitIdx + 1 := by
  have hm2B := hMB.two_bitWidth_le
  obtain ⟨rg27b, catRest, hmp_sub, hB27b, hlen27b, hreg27b, h27b_14, hcl_rest, hmat_rest,
      hoth_rest⟩ :=
    reaches_matPow_call I (l0 := 39) (c15 := 1) (c14 := 1) hMB false rfl rfl rfl (by decide)
      hMB.one_le rg39 catPlus hB39 hlen39 hI (hcl_plus.symm ▸ hcat_fits)
  have hcat_eq : catRest = τ := by
    refine cat_eq_of_decodeMatRegFile_eq (base := 0) (n := I.n) (d := Nat.clog 2 I.steps)
      (m := I.bitWidth) (hcl_rest.trans hcl_plus) ?_ fun idx _ hidx =>
        (hoth_rest idx (by omega)).trans (hoth_plus idx (by omega))
    funext r
    change decodeMats I.n (Nat.clog 2 I.steps) I.bitWidth catRest r =
      decodeMats I.n (Nat.clog 2 I.steps) I.bitWidth τ r
    rw [hmat_rest, hmat_plus]
    by_cases hr : r = ⟨0, by omega⟩
    · subst hr
      simp only [Function.update_self]
      ext u v
      simp [signedOne, add_assoc]
    · simp only [Function.update_of_ne hr]
  rw [hcat_eq] at hmp_sub
  have hs27b := mp_lt (w := I.encode) (cat := τ) hB27b hlen27b
    (show matPowThresholdCatProgram.instr 27 = _ from rfl) (dst := 42)
    (by simp only [eval_const, eval_reg, h27b_14, Nat.zero_lt_one, ↓reduceIte])
  obtain ⟨hs42, hB', hlen', hne', hself'⟩ := Reaches.assign_bound
    (P := matPowThresholdCatProgram) (w := I.encode) (cat := τ) (v := bitIdx + 1) hB27b hlen27b
    (show matPowThresholdCatProgram.instr 42 = _ from rfl)
    (by simp only [eval_add, eval_reg, eval_const, hreg27b 9 (by decide), h9]) (by omega)
  exact ⟨rg27b.set 9 (bitIdx + 1), (hmp_sub.trans hs27b).trans hs42, hB', hlen',
    fun i hi hne => (hne' i hne).trans (hreg27b i hi), hself' (by decide)⟩

private theorem reaches_outerBit (I : MatPowThresholdInstance) {B : ℕ}
    (hMB : MatPowBounds I B) (τ : List Bool)
    (hcat_fits : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ τ.length) :
    let d := Nat.clog 2 I.steps
    let m := I.bitWidth
    let baseVal : ZMod (2 ^ m) := decodeMats I.n d m τ ⟨0, by omega⟩ I.s I.t
    let powVal : ZMod (2 ^ m) := (I.toMatrix (ZMod (2 ^ m)) ^ (2 ^ d)) I.s I.t
    ∀ (rem bitIdx : ℕ) (rg : List ℕ),
      bitIdx + rem = m →
      (∀ x ∈ rg, x ≤ B) → rg.length = 28 → InstanceRegs I rg → rg.getD 9 0 = bitIdx →
      rg.getD 11 0 = (extractCarry baseVal.val (baseVal + powVal).val bitIdx).toNat →
      rg.getD 12 0 =
        (open scoped Classical in if hasLoBit m I.thr powVal.val bitIdx then 1 else 0) →
      rg.getD 13 0 =
        (open scoped Classical in if hasThrWitness m I.thr powVal.val bitIdx then 1 else 0) →
      ∃ rg',
        matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
          ⟨20, rg, τ⟩ ⟨43, rg', τ⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 28 ∧
        rg'.getD 13 0 =
          (open scoped Classical in if hasThrWitness m I.thr powVal.val m then 1 else 0) := by
  intro d m baseVal powVal rem
  induction rem with
  | zero =>
    intro bitIdx rg hbm hB_ hlen_ hI_ h9_ _ _ h13_
    obtain rfl : bitIdx = m := by omega
    exact ⟨rg, mp_lt hB_ hlen_ (show matPowThresholdCatProgram.instr 20 = _ from rfl) (dst := 43)
      (by simp only [eval_reg, h9_, hI_.r8, m, Nat.lt_irrefl, ↓reduceIte]), hB_, hlen_, h13_⟩
  | succ rem ih =>
    intro bitIdx rg hbm hB_ hlen_ hI_ h9_ h11_ h12_ h13_
    have hbit : bitIdx < m := by omega
    have hbit_eq (ct : List Bool) (v : ZMod (2 ^ m))
        (hv : decodeMats I.n d m ct ⟨0, by omega⟩ I.s I.t = v) :
        ct.getD (flatAddr I.n m 0 I.s I.t bitIdx) false = v.val.testBit bitIdx := by
      have htb := congrFun (toBits_ofBits (entryBits I.n m ct 0 I.s I.t)) ⟨bitIdx, hbit⟩
      simpa [← hv, decodeMats, decodeMatRegFile, entryBits, flatMatEntryBits, toBits] using htb.symm
    have haddr_lt : flatAddr I.n m 0 I.s I.t bitIdx < τ.length :=
      (flatMatAddr_lt (by omega) I.s.isLt I.t.isLt hbit).trans_le hcat_fits
    have hs20 := mp_lt (w := I.encode) (cat := τ) hB_ hlen_
      (show matPowThresholdCatProgram.instr 20 = _ from rfl) (dst := 21)
      (by simp only [eval_reg, h9_, hI_.r8, m, hbit, ↓reduceIte])
    obtain ⟨h21_24, hB24, hlen24, h24_ne, h24_10⟩ := reaches_catRead_toReg (w := I.encode)
      (show matPowThresholdCatProgram.instr 21 = _ from rfl) rfl rfl hMB.one_le hB_ hlen_
      (by simp only [addrExpr, flatAddr, flatMatAddr, eval_add, eval_mul, eval_reg, eval_const,
        Nat.add_zero, hI_.r0, hI_.r1, hI_.r2, hI_.r8, h9_, m]) haddr_lt
    obtain ⟨rg27a, catPlus, hmp_plus, hB27a, hlen27a, hreg27a, h27a_14, hcl_plus, hmat_plus,
        hoth_plus⟩ :=
      reaches_matPow_call I (l0 := 24) (c15 := 10) (c14 := 0) hMB true rfl rfl rfl (by decide)
        (Nat.zero_le _) _ τ hB24 hlen24
        (hI_.of_eq 10 (by decide) fun _ hi => List.getD_set_ne (by omega)) hcat_fits
    have h27a_lt10 (i : ℕ) (hi : i < 10) : rg27a.getD i 0 = rg.getD i 0 :=
      (hreg27a i (by omega)).trans (h24_ne i (by omega))
    have hafter_bits := hbit_eq catPlus (baseVal + powVal) (by
      simpa [baseVal, powVal, signedOne] using
        congrFun (congrFun (congrFun hmat_plus ⟨0, by omega⟩) I.s) I.t)
    obtain ⟨h27_33, hB33, hlen33, h33_lt10', h33_11, h33_12', h33_13', h33_26⟩ :=
      reaches_outerBit_extract I hMB.one_le baseVal powVal _ (hbit_eq τ baseVal rfl) rg27a catPlus
        hB27a hlen27a (hI_.of_eq 10 (by decide) h27a_lt10) ((h27a_lt10 9 (by decide)).trans h9_)
        ((hreg27a 10 (by decide)).trans (h24_10 (by decide)))
        ((hreg27a 11 (by decide)).trans ((h24_ne 11 (by decide)).trans h11_)) h27a_14
        (hcl_plus.symm ▸ haddr_lt) hafter_bits
    have h33_lt10 (i : ℕ) (hi : i < 10) : _ = rg.getD i 0 := (h33_lt10' i hi).trans (h27a_lt10 i hi)
    obtain ⟨rg39, hrun33_39, hB39, hlen39, h39_lt12, h39_12, h39_13⟩ :=
      reaches_outerBit_threshold I hMB.one_le hbit powVal _
        (extractBit_zmod_add baseVal powVal ⟨bitIdx, hbit⟩) _ catPlus hB33 hlen33
        ((h33_lt10 4 (by decide)).trans hI_.r4) ((h33_lt10 9 (by decide)).trans h9_) h33_26
        (h33_12'.trans ((hreg27a 12 (by decide)).trans ((h24_ne 12 (by decide)).trans h12_)))
        (h33_13'.trans ((hreg27a 13 (by decide)).trans ((h24_ne 13 (by decide)).trans h13_)))
    have h39_lt10 (i : ℕ) (hi : i < 10) : rg39.getD i 0 = rg.getD i 0 :=
      (h39_lt12 i (by omega)).trans (h33_lt10 i hi)
    obtain ⟨rgNext, hrest39, hBN, hlenN, hN_pres, hN_9⟩ :=
      reaches_outerBit_restore I hMB hbit τ catPlus hcat_fits hcl_plus hmat_plus hoth_plus rg39
        hB39 hlen39 (hI_.of_eq 10 (by decide) h39_lt10)
        ((h39_lt10 9 (by decide)).trans h9_)
    obtain ⟨rg', htail, hB', hlen', h13'⟩ :=
      ih (bitIdx + 1) rgNext (by omega) hBN hlenN
        (hI_.of_eq 9 (by decide) fun i hi => (hN_pres i (by omega) (by omega)).trans
          (h39_lt10 i (by omega))) hN_9
        ((hN_pres 11 (by decide) (by decide)).trans ((h39_lt12 11 (by decide)).trans h33_11))
        ((hN_pres 12 (by decide) (by decide)).trans h39_12)
        ((hN_pres 13 (by decide) (by decide)).trans h39_13)
    exact ⟨rg', (((((hs20.trans h21_24).trans hmp_plus).trans h27_33).trans hrun33_39).trans
      hrest39).trans htail, hB', hlen', h13'⟩

/-! ### Full catalytic execution theorem and `MatPowThreshold ∈ CL` -/

/-- Register-value and catalytic-tape polynomial bounds inside `B = (I.encode.length + 1) ^ 18`. -/
private theorem matPowThreshold_bounds (I : MatPowThresholdInstance) :
    let B := (I.encode.length + 1) ^ 18
    let d := Nat.clog 2 I.steps
    MatPowBounds I B ∧ I.encode.length ≤ B ∧ 2 ^ d ≤ B ∧ 2 ^ Nat.clog 2 I.n ≤ B ∧
      (2 * d + 1) * I.n * I.n * I.bitWidth ≤ matPowThresholdCatPoly.eval I.encode.length := by
  intro B d
  set N := I.encode.length
  let clogN := Nat.clog 2 I.n
  have hN_eq : N = I.headerLen + 2 * I.n ^ 2 := I.length_encode
  have hhdr_eq : I.headerLen = I.n + I.s + I.t + I.steps + I.thr + 5 := rfl
  have hN_ge5 : 5 ≤ N := by omega
  have hd_le : d ≤ I.steps := (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have hclogN_le : clogN ≤ I.n := (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have h2d_lt : 2 ^ d < 2 * I.steps := Nat.pow_clog_lt_mul Nat.one_lt_two I.stepsPos.ne'
  have h2clogN_lt : 2 ^ clogN < 2 * I.n := Nat.pow_clog_lt_mul Nat.one_lt_two I.n_pos.ne'
  have h37B : 37 ^ (d + 1) ≤ B := by
    have h37 : 37 ^ d ≤ (2 ^ d) ^ 6 := by
      rw [← pow_mul, Nat.mul_comm d 6, pow_mul]
      exact Nat.pow_le_pow_left (by decide : 37 ≤ 2 ^ 6) d
    have h2N6 : 37 * (2 * N) ^ 6 ≤ (N + 1) ^ 18 := by
      have h3 : 2368 ≤ (N + 1) ^ 12 :=
        (show 2368 ≤ 6 ^ 12 by decide).trans (Nat.pow_le_pow_left (by omega) 12)
      calc 37 * (2 * N) ^ 6 = 2368 * N ^ 6 := by ring
        _ ≤ (N + 1) ^ 12 * (N + 1) ^ 6 :=
            Nat.mul_le_mul h3 (Nat.pow_le_pow_left (Nat.le_succ N) 6)
        _ = (N + 1) ^ 18 := by ring
    calc 37 ^ (d + 1) = 37 * 37 ^ d := by rw [pow_succ, mul_comm]
      _ ≤ 37 * (2 ^ d) ^ 6 := Nat.mul_le_mul_left 37 h37
      _ ≤ 37 * (2 * N) ^ 6 := Nat.mul_le_mul_left 37 (Nat.pow_le_pow_left (by omega) 6)
      _ ≤ (N + 1) ^ 18 := h2N6
  have hB_ge : (N + 1) ^ 3 ≤ B := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow3 : (N + 1) ^ 3 = N ^ 3 + 3 * N ^ 2 + 3 * N + 1 := by ring
  have hm_le : I.bitWidth ≤ 2 * N ^ 2 + 3 * N + 2 := by
    have h12 : 2 ^ d * (clogN + 1) ≤ (2 * N) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
    dsimp only [MatPowThresholdInstance.bitWidth]
    nlinarith
  have hm2B : 2 * I.bitWidth ≤ B := by nlinarith only [hm_le, hB_ge, hpow3, hN_ge5]
  have hN_le_B : N ≤ B := by nlinarith only [hB_ge, hpow3, hN_ge5]
  have hpoly : (2 * d + 1) * I.n * I.n * I.bitWidth ≤ matPowThresholdCatPoly.eval N := by
    rw [matPowThresholdCatPoly_eval]
    have h12 : (2 * d + 1) * (I.n * I.n) ≤ (2 * N + 1) * N :=
      Nat.mul_le_mul (by omega) (by nlinarith)
    calc (2 * d + 1) * I.n * I.n * I.bitWidth
        = (2 * d + 1) * (I.n * I.n) * I.bitWidth := by ring
      _ ≤ (2 * N + 1) * N * (2 * N ^ 2 + 3 * N + 2) := Nat.mul_le_mul h12 hm_le
  have h2clogNB : 2 ^ Nat.clog 2 I.n ≤ B := by
    dsimp only [clogN] at h2clogN_lt
    nlinarith only [h2clogN_lt, hN_eq, hhdr_eq, hB_ge, hpow3, hN_ge5]
  exact ⟨⟨hm2B, h37B⟩, hN_le_B, by nlinarith only [h2d_lt, hN_eq, hhdr_eq, hB_ge, hpow3, hN_ge5],
    h2clogNB, hpoly⟩

/-- Read the five unary header fields `n, s, t, steps, thr` into registers `0..4` (`0 → 10`). -/
private theorem reaches_read_header (I : MatPowThresholdInstance) {B : ℕ} (τ : List Bool)
    (hlenB : I.encode.length ≤ B) :
    ∃ r10,
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        (matPowThresholdCatProgram.initCfg τ) ⟨10, r10, τ⟩ ∧
      (∀ x ∈ r10, x ≤ B) ∧ r10.length = 28 ∧
      r10.getD 0 0 = I.n ∧ r10.getD 1 0 = I.s ∧ r10.getD 2 0 = I.t ∧
      r10.getD 3 0 = I.steps ∧ r10.getD 4 0 = I.thr ∧
      ∀ i, 5 ≤ i → r10.getD i 0 = 0 := by
  have hfield {lbl rIdx target off : ℕ} {addr : Expr} {rg : List ℕ} {pre : List Bool}
      (hiRead : matPowThresholdCatProgram.instr lbl = .inRead addr (lbl + 1) (lbl + 2) (lbl + 2))
      (hiInc : matPowThresholdCatProgram.instr (lbl + 1) =
        .assign rIdx (add (reg rIdx) (const 1)) lbl)
      (hrIdx : rIdx < 28) (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 28)
      (h0 : rg.getD rIdx 0 = 0)
      (haddr : ∀ rg', (∀ i < rIdx, rg'.getD i 0 = rg.getD i 0) →
        addr.eval rg' = off + rg'.getD rIdx 0)
      (henc : ∃ suf, I.encode = pre ++ (List.unaryCode target ++ suf)) (hoff : off = pre.length) :
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨lbl, rg, τ⟩ ⟨lbl + 2, rg.set rIdx target, τ⟩ ∧
      (∀ x ∈ rg.set rIdx target, x ≤ B) := by
    obtain ⟨suf, hsuf⟩ := henc
    have hget {j : ℕ} (hj : j ≤ target) : I.encode[off + j]? = some (decide (j < target)) := by
      rw [hsuf, hoff, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      rcases lt_or_eq_of_le hj with hlt | rfl
      · rw [List.unaryCode, List.append_assoc, List.getElem?_append_left (by simpa using hlt)]
        simp [hlt]
      · rw [List.unaryCode, List.append_assoc, List.getElem?_append_right (by simp)]
        simp
    rcases Reaches.unaryRead (P := matPowThresholdCatProgram) (w := I.encode) (B := B)
        hiRead hiInc hrIdx (by omega) (fun rg' => ∀ i < rIdx, rg'.getD i 0 = rg.getD i 0)
        (fun _ _ h i hi => (List.getD_set_ne (by omega)).trans (h i hi)) haddr rg τ hB hlen h0
        (fun _ _ => rfl) with ⟨u, _, hpt, hpf, hrun, hBu⟩ | ⟨hall, _, _⟩
    · have hu : u = target := by
        rcases lt_trichotomy u target with hlt | rfl | hgt
        · exact absurd (hpf.symm.trans (hget hlt.le)) (by simp [hlt])
        · rfl
        · exact absurd ((hpt target hgt).symm.trans (hget le_rfl)) (by simp)
      exact hu ▸ ⟨hrun, hBu⟩
    · have hf := hget le_rfl
      have hlt : off + target < I.encode.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hf
        cases hf
      exact absurd ((hall target hlt).symm.trans hf) (by simp)
  let r0 : List ℕ := List.replicate 28 0
  let r1 := r0.set 0 I.n
  let r2 := r1.set 1 I.s
  let r3 := r2.set 2 I.t
  let r4 := r3.set 3 I.steps
  let r5 := r4.set 4 I.thr
  have hB0 : ∀ x ∈ r0, x ≤ B := fun x hx => by
    rw [List.mem_replicate] at hx
    exact hx.2 ▸ Nat.zero_le _
  have hr0_get (i : ℕ) : r0.getD i 0 = 0 := by
    simp only [r0, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  obtain ⟨hr0, hB1⟩ := hfield (lbl := 0) (rIdx := 0) (target := I.n) (off := 0) (pre := [])
    rfl rfl (by decide) hB0 rfl rfl (fun _ _ => by simp)
    (by simp [MatPowThresholdInstance.encode, List.append_assoc]) rfl
  obtain ⟨hr1, hB2⟩ := hfield (lbl := 2) (rIdx := 1) (target := I.s) (off := I.n + 1)
    (pre := List.unaryCode I.n) rfl rfl (by decide) hB1 rfl rfl
    (fun _ h => by
      simp only [eval_add, eval_reg, eval_const, h 0 (by decide)]
      rfl)
    (by simp [MatPowThresholdInstance.encode, List.append_assoc]) (by simp)
  obtain ⟨hr2, hB3⟩ := hfield (lbl := 4) (rIdx := 2) (target := I.t) (off := I.n + I.s + 2)
    (pre := List.unaryCode I.n ++ List.unaryCode I.s) rfl rfl (by decide) hB2 rfl rfl
    (fun _ h => by
      simp only [eval_add, eval_reg, eval_const, h 0 (by decide), h 1 (by decide)]
      rfl)
    (by simp [MatPowThresholdInstance.encode, List.append_assoc])
    (by simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])
  obtain ⟨hr3, hB4⟩ := hfield (lbl := 6) (rIdx := 3) (target := I.steps)
    (off := I.n + I.s + I.t + 3)
    (pre := List.unaryCode I.n ++ List.unaryCode I.s ++ List.unaryCode I.t)
    rfl rfl (by decide) hB3 rfl rfl
    (fun _ h => by
      simp only [eval_add, eval_reg, eval_const, h 0 (by decide), h 1 (by decide), h 2 (by decide)]
      rfl)
    (by simp [MatPowThresholdInstance.encode, List.append_assoc])
    (by simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])
  obtain ⟨hr4, hB5⟩ := hfield (lbl := 8) (rIdx := 4) (target := I.thr)
    (off := I.n + I.s + I.t + I.steps + 4)
    (pre :=
      List.unaryCode I.n ++ List.unaryCode I.s ++ List.unaryCode I.t ++ List.unaryCode I.steps)
    rfl rfl (by decide) hB4 rfl rfl
    (fun _ h => by
      simp only [eval_add, eval_reg, eval_const, h 0 (by decide), h 1 (by decide), h 2 (by decide),
        h 3 (by decide)]
      rfl)
    (by simp [MatPowThresholdInstance.encode, List.append_assoc])
    (by simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])
  exact ⟨r5, (((hr0.trans hr1).trans hr2).trans hr3).trans hr4, hB5, rfl, rfl, rfl, rfl, rfl, rfl,
    fun i hi => by
      simp only [r5, r4, r3, r2, r1, List.getD_set_ne (show 4 ≠ i by omega),
        List.getD_set_ne (show 3 ≠ i by omega), List.getD_set_ne (show 2 ≠ i by omega),
        List.getD_set_ne (show 1 ≠ i by omega), List.getD_set_ne (show 0 ≠ i by omega), hr0_get]⟩

/-- Compute `headerLen`, `d`, `2 ^ d`, `⌈log₂ n⌉`, `2 ^ ⌈log₂ n⌉`, and `bitWidth` (`10 → 20`). -/
private theorem reaches_setup_params (I : MatPowThresholdInstance) {B : ℕ} (τ : List Bool)
    (hmB : I.bitWidth ≤ B) (hhdrB : I.headerLen ≤ B)
    (h2dB : 2 ^ Nat.clog 2 I.steps ≤ B) (h2clogNB : 2 ^ Nat.clog 2 I.n ≤ B)
    (r10 : List ℕ) (hB10 : ∀ x ∈ r10, x ≤ B) (hlen10 : r10.length = 28)
    (h10_0 : r10.getD 0 0 = I.n) (h10_1 : r10.getD 1 0 = I.s) (h10_2 : r10.getD 2 0 = I.t)
    (h10_3 : r10.getD 3 0 = I.steps) (h10_4 : r10.getD 4 0 = I.thr)
    (h10_hi : ∀ i, 5 ≤ i → r10.getD i 0 = 0) :
    ∃ r20,
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        ⟨10, r10, τ⟩ ⟨20, r20, τ⟩ ∧
      (∀ x ∈ r20, x ≤ B) ∧ r20.length = 28 ∧ InstanceRegs I r20 ∧
      r20.getD 9 0 = 0 ∧ r20.getD 11 0 = 0 ∧ r20.getD 12 0 = 0 ∧ r20.getD 13 0 = 0 := by
  obtain ⟨hs10, hB11, hlen11, h11_ne, h11_5⟩ := Reaches.assign_bound
    (P := matPowThresholdCatProgram) (w := I.encode) (cat := τ) (v := I.headerLen) hB10 hlen10
    (show matPowThresholdCatProgram.instr 10 = _ from rfl)
    (by simp only [eval_add, eval_reg, eval_const, h10_0, h10_1, h10_2, h10_3, h10_4,
      MatPowThresholdInstance.headerLen]) hhdrB
  obtain ⟨r15, hclog_steps, hB15, hlen15, h15_ne, h15_6, h15_7⟩ := reaches_clog_loop
    (w := I.encode) (B := B) (lInit := 11) (rTarget := 3) (rLog := 6) (rPow := 7)
    (target := I.steps) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    h2dB _ τ hB11 hlen11 ((h11_ne 3 (by decide)).trans h10_3)
    ((h11_ne 6 (by decide)).trans (h10_hi 6 (by decide)))
  obtain ⟨r19, hclog_n, hB19, hlen19, h19_ne, h19_24, _⟩ := reaches_clog_loop
    (w := I.encode) (B := B) (lInit := 15) (rTarget := 0) (rLog := 24) (rPow := 25)
    (target := I.n) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    h2clogNB r15 τ hB15 hlen15
    ((h15_ne 0 (by decide) (by decide)).trans ((h11_ne 0 (by decide)).trans h10_0))
    ((h15_ne 24 (by decide) (by decide)).trans ((h11_ne 24 (by decide)).trans
      (h10_hi 24 (by decide))))
  have h19_pres (i : ℕ) (h5 : i ≠ 5) (h6 : i ≠ 6) (h7 : i ≠ 7) (h24 : i ≠ 24) (h25 : i ≠ 25) :
      r19.getD i 0 = r10.getD i 0 :=
    (h19_ne i h24 h25).trans ((h15_ne i h6 h7).trans (h11_ne i h5))
  obtain ⟨hs19, hB20, hlen20, h20_ne, h20_8⟩ := Reaches.assign_bound
    (P := matPowThresholdCatProgram) (w := I.encode) (cat := τ) (v := I.bitWidth) hB19 hlen19
    (show matPowThresholdCatProgram.instr 19 = _ from rfl)
    (by simp only [eval_add, eval_mul, eval_reg, eval_const,
      (h19_ne 7 (by decide) (by decide)).trans h15_7, h19_24,
      (h19_pres 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h10_4,
      MatPowThresholdInstance.bitWidth]) hmB
  have h20_pres (i : ℕ) (hi : i ≤ 4 ∨ 9 ≤ i ∧ i ≤ 13) :
      (r19.set 8 I.bitWidth).getD i 0 = r10.getD i 0 :=
    (h20_ne i (by omega)).trans
      (h19_pres i (by omega) (by omega) (by omega) (by omega) (by omega))
  exact ⟨r19.set 8 I.bitWidth, ((hs10.trans hclog_steps).trans hclog_n).trans hs19, hB20, hlen20,
    ⟨(h20_pres 0 (by decide)).trans h10_0, (h20_pres 1 (by decide)).trans h10_1,
     (h20_pres 2 (by decide)).trans h10_2, (h20_pres 4 (by decide)).trans h10_4,
     (h20_ne 5 (by decide)).trans ((h19_ne 5 (by decide) (by decide)).trans
       ((h15_ne 5 (by decide) (by decide)).trans (h11_5 (by decide)))),
     (h20_ne 6 (by decide)).trans ((h19_ne 6 (by decide) (by decide)).trans h15_6),
     h20_8 (by decide)⟩,
    (h20_pres 9 (by decide)).trans (h10_hi 9 (by decide)),
    (h20_pres 11 (by decide)).trans (h10_hi 11 (by decide)),
    (h20_pres 12 (by decide)).trans (h10_hi 12 (by decide)),
    (h20_pres 13 (by decide)).trans (h10_hi 13 (by decide))⟩

/-- Full bounded execution of `matPowThresholdCatProgram`: for any instance `I` and any catalytic
bit-string `τ` of length at least `(2 * ⌈log₂ steps⌉ + 1) * n ^ 2 * I.bitWidth`, the program halts
with `cEnd.cat = τ` (exact bit-for-bit catalytic tape restoration) and exact threshold verdict
`decide (I ∈ MatPowThreshold)`. -/
theorem matPowThresholdCatProgram_reaches (I : MatPowThresholdInstance) (τ : List Bool)
    (hcat_fits : (2 * Nat.clog 2 I.steps + 1) * I.n * I.n * I.bitWidth ≤ τ.length) :
    let B := (I.encode.length + 1) ^ 18
    ∃ cEnd,
      matPowThresholdCatProgram.Reaches I.encode (matPowThresholdCatProgram.Running B)
        (matPowThresholdCatProgram.initCfg τ) cEnd ∧
      (∀ x ∈ cEnd.regs, x ≤ B) ∧
      cEnd.regs.length = matPowThresholdCatProgram.registers ∧
      cEnd.label ≤ matPowThresholdCatProgram.code.length ∧
      cEnd.cat = τ ∧
      matPowThresholdCatProgram.instr cEnd.label =
        .halt (open scoped Classical in decide (I ∈ MatPowThreshold)) := by
  intro B
  let d := Nat.clog 2 I.steps
  let m := I.bitWidth
  obtain ⟨hMB, hlenB, h2dB, h2clogNB, _⟩ := matPowThreshold_bounds I
  obtain ⟨r10, hread, hB10, hlen10, h10_0, h10_1, h10_2, h10_3, h10_4, h10_hi⟩ :=
    reaches_read_header I (B := B) τ hlenB
  have hhdrB : I.headerLen ≤ B := by
    have := I.length_encode
    omega
  have hmB : I.bitWidth ≤ B := (Nat.le_mul_of_pos_left _ (by decide)).trans hMB.two_bitWidth_le
  obtain ⟨r20, hsetup, hB20, hlen20, hI20, h20_9, h20_11, h20_12, h20_13⟩ :=
    reaches_setup_params I τ hmB hhdrB h2dB h2clogNB r10 hB10
      hlen10 h10_0 h10_1 h10_2 h10_3 h10_4 h10_hi
  let powVal : ZMod (2 ^ m) := (I.toMatrix (ZMod (2 ^ m)) ^ (2 ^ d)) I.s I.t
  obtain ⟨rg43, hloop, hB43, hlen43, h13_43⟩ :=
    reaches_outerBit I hMB τ hcat_fits m 0 r20 (Nat.zero_add m) hB20 hlen20 hI20 h20_9
      h20_11 (h20_12.trans (by simp [hasLoBit])) (h20_13.trans (by simp [hasThrWitness]))
  have hans_iff : hasThrWitness m I.thr powVal.val m ↔ I ∈ MatPowThreshold := by
    have hthr_lt_m : I.thr < m := by
      dsimp only [m, MatPowThresholdInstance.bitWidth]
      omega
    have hval_eq : powVal.val = (I.toMatrix ℕ ^ (2 ^ d)) I.s I.t := I.zmod_toMatrix_pow_val I.s I.t
    have hval_lt : powVal.val < 2 ^ m := hval_eq ▸ I.toMatrix_pow_lt_two_pow_bitWidth I.s I.t
    rw [mem_MatPowThreshold, ← hval_eq, two_pow_lt_iff_testBit hval_lt]
    exact ⟨fun h => h.elim (fun ⟨j, _, h1, h2⟩ => Or.inl ⟨j.val, j.isLt, h1, h2⟩)
        (fun ⟨_, h1, j, h2, h3⟩ => Or.inr ⟨h1, j.val, h2, h3⟩),
      fun h => h.elim (fun ⟨j, hjm, h1, h2⟩ => Or.inl ⟨⟨j, hjm⟩, hjm, h1, h2⟩)
        (fun ⟨h1, j, h2, h3⟩ => Or.inr ⟨hthr_lt_m, h1, ⟨j, h2.trans hthr_lt_m⟩, h2, h3⟩)⟩
  open scoped Classical in
  have h13_eq : rg43.getD 13 0 = if I ∈ MatPowThreshold then 1 else 0 :=
    h13_43.trans (if_congr hans_iff rfl rfl)
  have hs43 := mp_lt (w := I.encode) (cat := τ) hB43 hlen43
    (show matPowThresholdCatProgram.instr 43 = _ from rfl)
    (dst := if I ∈ MatPowThreshold then 44 else 45)
    (by by_cases hmem : I ∈ MatPowThreshold <;> simp [-List.getD_eq_getElem?_getD, h13_eq, hmem])
  refine ⟨⟨if I ∈ MatPowThreshold then 44 else 45, rg43, τ⟩,
    ((hread.trans hsetup).trans hloop).trans hs43, hB43, hlen43, ?_, rfl, ?_⟩
  · split_ifs <;> (dsimp only; rw [code_length]; decide)
  · by_cases hmem : I ∈ MatPowThreshold
    · simp only [hmem, ↓reduceIte, decide_true]
      rfl
    · simp only [hmem, ↓reduceIte, decide_false]
      rfl

/-- **Catalytic `ZMod (2 ^ m)` matrix powering threshold lies in `CL`**
(`MatPowThreshold ∈ Cslib.Complexity.CL encMatPowThreshold`)
[BuhrmanCleveKouckyLoffSpeelman2014]. -/
theorem MatPowThreshold_mem_CL : MatPowThreshold ∈ CL encMatPowThreshold :=
  matPowThresholdCatProgram.mem_CL 18 matPowThresholdCatPoly fun I τ hlen =>
    matPowThresholdCatProgram_reaches I τ (by
      rw [hlen, encMatPowThreshold_apply]
      exact (matPowThreshold_bounds I).2.2.2.2)

end Cslib.Complexity
