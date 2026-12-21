/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Defs
public import CslibFrontier.Crypto.Computational.RLWE.CRT
public import CslibFrontier.Foundations.Algebra.DFT
public import Cslib.Algorithms.Lean.Query.Bounds
public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Data.Nat.Log

import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Correctness
import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Cost
import CslibFrontier.Algorithms.Lean.Query.Arith.Lemmas
import CslibFrontier.Algorithms.Lean.Query.FreeM.MOfFn
import Mathlib.Tactic.Ring

/-!
# Radix-2 Twisted Negacyclic Number-Theoretic Transform

Formalizes a radix-2 twisted negacyclic NTT (forward, inverse, and multiplication) over
`Negacyclic R (2 ^ m)`, the power-of-two negacyclic rings used by Ring-LWE
([LyubashevskyPeikertRegev2010]), using the radix-2 programs `Cslib.Query.fft` and
`Cslib.Query.ifft` ([CooleyTukey1965]), `Cslib.Query.FFT.powersFrom`, and `Cslib.Crypto.RLWE.CRT`,
together with exact `O(N log N)` arithmetic ring-operation counts in `FreeM (ArithQuery R)`.

## Scope

* Correctness and query counts (`cost_*`, `countQueries_negacyclicNTTMul_le`,
  `negacyclicNTTMul_upperBound`) are proved in the arithmetic-query model `FreeM (ArithQuery R)`
  (index arithmetic and table lookups are free). They are ring-operation counts.
* The module is query-only: it has no `ComputableInPolyTime` or Word-RAM (`RAMTIME`) statement.
  Polynomial-time `List ℕ` residue realizations of negacyclic multiplication, CRT slot evaluation
  and the inverse evaluation map are `Cslib.negacyclicMulResidues`
  (`CslibFrontier/Computability/PolyTime/Int/Negacyclic.lean`) and `crtEvalSlot`,
  `negacyclicInvEvalResidues`
  (`CslibFrontier/Crypto/Computational/RLWE/SearchToDecision/Native.lean`).
* Primary PDFs were not opened locally for internal locators; references below are background
  context only, and no `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.negacyclicNTT`, `Cslib.Crypto.RLWE.negacyclicINTT`,
  `Cslib.Crypto.RLWE.negacyclicNTTMul`: arithmetic-query radix-2 twisted negacyclic NTT, inverse
  NTT, and self-contained multiplication over `Negacyclic R (2 ^ m)` for all `m : ℕ`.

## Main results

* `Cslib.Crypto.RLWE.eval_negacyclicNTT`,
  `Cslib.Crypto.RLWE.eval_negacyclicINTT_negacyclicNTT`,
  `Cslib.Crypto.RLWE.eval_negacyclicNTT_negacyclicINTT`,
  `Cslib.Crypto.RLWE.eval_negacyclicINTT_eq_negacyclicInvEval`,
  `Cslib.Crypto.RLWE.eval_negacyclicNTTMul`: exact correctness, two-sided inversion over any
  commutative ring, agreement with `negacyclicInvEval` over `ZMod q`, and negacyclic multiplication
  correctness under `ArithQuery.honest` (using the intermediate coefficient formula
  `Cslib.Crypto.RLWE.eval_negacyclicINTT`).
* `Cslib.Crypto.RLWE.cost_negacyclicNTT`, `Cslib.Crypto.RLWE.cost_negacyclicINTT`,
  `Cslib.Crypto.RLWE.cost_negacyclicNTTMul`, `Cslib.Crypto.RLWE.countQueries_negacyclicNTTMul_le`,
  `Cslib.Crypto.RLWE.negacyclicNTTMul_upperBound`: exact weighted ring-operation counts under every
  oracle and the `7 * N * (log₂ N + 1)` query bound (`N = 2 ^ m`).

## References

Background references (primary PDFs were not inspected locally for internal locators):

* [Cooley and Tukey, *An Algorithm for the Machine Calculation of Complex Fourier
  Series*][CooleyTukey1965] — radix-2 splitting underlying `Cslib.Query.fft` and `Cslib.Query.ifft`.
* [Lyubashevsky, Peikert, and Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010] — negacyclic power-of-two cyclotomic rings
  `R[X] / (X ^ (2 ^ m) + 1)` modeled by `Negacyclic R (2 ^ m)`.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Query Cslib.Query.ArithQuery Cslib.Negacyclic

/-! ### 1. Twisted Radix-2 Query-Model NTT Programs -/

section QueryDefs

variable {R : Type}

/-- Twisted radix-2 forward negacyclic NTT of length `2 ^ m`: multiplies coefficient `i` by `ψ i`
and runs `Cslib.Query.fft m` with the squared twiddle table `j ↦ ψ (2 * j)`. -/
@[expose] def negacyclicNTT (m : ℕ) (ψ : ℕ → R) (a : Negacyclic R (2 ^ m)) :
    FreeM (ArithQuery R) (Fin (2 ^ m) → R) := do
  let twisted ← List.Vector.mOfFn fun i : Fin (2 ^ m) => doMul (a.coeffs i) (ψ i.val)
  fft m (fun j => ψ (2 * j)) twisted.get

/-- Twisted radix-2 inverse negacyclic NTT of length `2 ^ m`: runs `Cslib.Query.ifft m` with
squared twiddle table `j ↦ ψ (2 * j)` and scale `nInv`, then untwists slot `i` by `ψInv i`. -/
@[expose] def negacyclicINTT (m : ℕ) (ψ ψInv : ℕ → R) (nInv : R) (y : Fin (2 ^ m) → R) :
    FreeM (ArithQuery R) (Negacyclic R (2 ^ m)) := do
  let z ← ifft m (fun j => ψ (2 * j)) nInv y
  let untwisted ← List.Vector.mOfFn fun i : Fin (2 ^ m) => doMul (z i) (ψInv i.val)
  return Negacyclic.ofCoeffs untwisted.get

/-- Self-contained radix-2 twisted NTT multiplication in `Negacyclic R (2 ^ m)`: computes the
power tables of `ζ` and `ζInv` of length `2 ^ m` via `FFT.powersFrom`, transforms both inputs,
multiplies pointwise, and applies `negacyclicINTT`. Works for all `m : ℕ`, including `m = 0`. -/
@[expose] def negacyclicNTTMul [One R] (m : ℕ) (ζ ζInv nInv : R)
    (a b : Negacyclic R (2 ^ m)) : FreeM (ArithQuery R) (Negacyclic R (2 ^ m)) := do
  let ψList ← FFT.powersFrom ζ (2 ^ m) 1
  let ψInvList ← FFT.powersFrom ζInv (2 ^ m) 1
  let ψ := fun j => ψList.getD j 1
  let ψInv := fun j => ψInvList.getD j 1
  let A ← negacyclicNTT m ψ a
  let B ← negacyclicNTT m ψ b
  let C ← List.Vector.mOfFn fun j : Fin (2 ^ m) => doMul (A j) (B j)
  negacyclicINTT m ψ ψInv nInv C.get

end QueryDefs

/-! ### 2. Correctness and Exact Arithmetic Query Costs -/

section QueryCorrectness

variable {R : Type} [CommRing R]

private theorem eval_fft_two_pow {m : ℕ} {ζ : R} {ψ : ℕ → R}
    (hψ : ∀ j < 2 ^ m, ψ j = ζ ^ j) (hζ : ζ ^ (2 ^ m) = -1) (v : Fin (2 ^ m) → R) :
    (fft m (fun j => ψ (2 * j)) v).eval honest = dft (ζ ^ 2) v := by
  cases m with
  | zero => exact eval_fft_zero _ _ v
  | succ k =>
    refine eval_fft (fun j hj => ?_) (by rw [← pow_mul, ← pow_succ', hζ]) v
    rw [hψ (2 * j) (by rw [pow_succ']; omega), pow_mul]

private theorem getD_eval_powersFrom (r : R) (n j : ℕ) (hj : j < n) :
    ((FFT.powersFrom r n 1).eval honest).getD j 1 = r ^ j := by
  have hlen := FFT.length_eval_powersFrom (fun {ι} => (honest : ArithQuery R ι → ι)) r n 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    FFT.getElem_eval_powersFrom, one_mul]

/-- Under `ArithQuery.honest`, `negacyclicNTT m ψ a` computes `negacyclicEval ζ hζ a`. -/
theorem eval_negacyclicNTT {m : ℕ} {ζ : R} {ψ : ℕ → R}
    (hψ : ∀ j < 2 ^ m, ψ j = ζ ^ j) (hζ : ζ ^ (2 ^ m) = -1) (a : Negacyclic R (2 ^ m)) :
    (negacyclicNTT m ψ a).eval honest = negacyclicEval ζ hζ a := by
  simp only [negacyclicNTT, FreeM.eval_bind, eval_fft_two_pow hψ hζ, FreeM.eval_mOfFn,
    negacyclicEval_eq_dft]
  congr 1
  funext i
  simp only [List.Vector.get_ofFn, doMul, FreeM.eval_lift, honest, hψ i.val i.isLt]

/-- Coefficient formula for `negacyclicINTT m ψ ψInv nInv y` under `ArithQuery.honest`. -/
theorem eval_negacyclicINTT {m : ℕ} {ζ ζInv : R} {ψ ψInv : ℕ → R}
    (hψ : ∀ j < 2 ^ m, ψ j = ζ ^ j) (hψInv : ∀ j < 2 ^ m, ψInv j = ζInv ^ j)
    (hζ : ζ ^ (2 ^ m) = -1) (nInv : R) (y : Fin (2 ^ m) → R) (i : Fin (2 ^ m)) :
    ((negacyclicINTT m ψ ψInv nInv y).eval honest).coeffs i =
      (nInv * dft (ζ ^ 2) y (-i)) * ζInv ^ i.val := by
  simp only [negacyclicINTT, ifft, FreeM.eval_bind, FreeM.eval_pure, eval_fft_two_pow hψ hζ,
    FreeM.eval_mOfFn, Negacyclic.coeffs_ofCoeffs, List.Vector.get_ofFn, doMul, FreeM.eval_lift,
    honest, hψInv i.val i.isLt]

/-- Left inverse: `negacyclicINTT` inverts `negacyclicEval` over any commutative ring `R`. -/
theorem eval_negacyclicINTT_negacyclicNTT {m : ℕ} {ζ ζInv nInv : R} {ψ ψInv : ℕ → R}
    (hψ : ∀ j < 2 ^ m, ψ j = ζ ^ j) (hψInv : ∀ j < 2 ^ m, ψInv j = ζInv ^ j)
    (hζ : ζ ^ (2 ^ m) = -1) (hζInv : ζInv * ζ = 1) (hn : nInv * (2 ^ m : R) = 1)
    (a : Negacyclic R (2 ^ m)) :
    (negacyclicINTT m ψ ψInv nInv (negacyclicEval ζ hζ a)).eval honest = a := by
  ext i
  rw [eval_negacyclicINTT hψ hψInv hζ, negacyclicEval_eq_dft,
    dft_dft_neg (isPrincipalRoot_sq_two_pow hζ), Nat.cast_pow, Nat.cast_ofNat]
  calc nInv * (2 ^ m * (a.coeffs i * ζ ^ i.val)) * ζInv ^ i.val
      = (nInv * 2 ^ m) * a.coeffs i * (ζInv * ζ) ^ i.val := by rw [mul_pow]; ring
    _ = a.coeffs i := by rw [hn, hζInv, one_pow, one_mul, mul_one]

/-- Right inverse: `negacyclicNTT` inverts `negacyclicINTT` over any commutative ring `R`. -/
theorem eval_negacyclicNTT_negacyclicINTT {m : ℕ} {ζ ζInv nInv : R} {ψ ψInv : ℕ → R}
    (hψ : ∀ j < 2 ^ m, ψ j = ζ ^ j) (hψInv : ∀ j < 2 ^ m, ψInv j = ζInv ^ j)
    (hζ : ζ ^ (2 ^ m) = -1) (hζInv : ζInv * ζ = 1) (hn : nInv * (2 ^ m : R) = 1)
    (y : Fin (2 ^ m) → R) :
    (negacyclicNTT m ψ ((negacyclicINTT m ψ ψInv nInv y).eval honest)).eval honest = y := by
  funext j
  rw [eval_negacyclicNTT hψ hζ, negacyclicEval_eq_dft, dft]
  have hterm (i : Fin (2 ^ m)) :
      ((negacyclicINTT m ψ ψInv nInv y).eval honest).coeffs i * ζ ^ i.val =
        nInv * dft (ζ ^ 2) y (-i) := by
    rw [eval_negacyclicINTT hψ hψInv hζ, mul_assoc, ← mul_pow, hζInv, one_pow, mul_one]
  simp only [hterm, mul_assoc, ← Finset.mul_sum]
  change nInv * dft (ζ ^ 2) (fun i => dft (ζ ^ 2) y (-i)) j = y j
  rw [dft_dft_comp_neg (isPrincipalRoot_sq_two_pow hζ), Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
    hn, one_mul]

/-- Over `ZMod q`, `negacyclicINTT` computes `negacyclicInvEval` when `ζ ^ (2 ^ m) = -1`. -/
theorem eval_negacyclicINTT_eq_negacyclicInvEval {m q : ℕ} {ζ : ZMod q} {ψ ψInv : ℕ → ZMod q}
    (hψ : ∀ j < 2 ^ m, ψ j = ζ ^ j) (hψInv : ∀ j < 2 ^ m, ψInv j = (ζ⁻¹) ^ j)
    (hζ : ζ ^ (2 ^ m) = -1) (y : Fin (2 ^ m) → ZMod q) :
    (negacyclicINTT m ψ ψInv (2 ^ m : ZMod q)⁻¹ y).eval honest = negacyclicInvEval ζ y := by
  ext i
  rw [eval_negacyclicINTT hψ hψInv hζ]
  simp only [negacyclicInvEval, Negacyclic.coeffs_ofCoeffs]
  ring

/-- `negacyclicNTTMul` computes `a * b` in `Negacyclic R (2 ^ m)` under `ArithQuery.honest`. -/
theorem eval_negacyclicNTTMul {m : ℕ} {ζ ζInv nInv : R}
    (hζ : ζ ^ (2 ^ m) = -1) (hζInv : ζInv * ζ = 1) (hn : nInv * (2 ^ m : R) = 1)
    (a b : Negacyclic R (2 ^ m)) :
    (negacyclicNTTMul m ζ ζInv nInv a b).eval honest = a * b := by
  have hψ := getD_eval_powersFrom ζ (2 ^ m)
  have hψInv := getD_eval_powersFrom ζInv (2 ^ m)
  simp only [negacyclicNTTMul, FreeM.eval_bind, eval_negacyclicNTT hψ hζ, FreeM.eval_mOfFn]
  have hC : (List.Vector.ofFn fun j : Fin (2 ^ m) =>
      (doMul (negacyclicEval ζ hζ a j) (negacyclicEval ζ hζ b j)).eval honest).get =
      negacyclicEval ζ hζ (a * b) := by
    funext j
    simp only [List.Vector.get_ofFn, doMul, FreeM.eval_lift, honest, map_mul, Pi.mul_apply]
  rw [hC, eval_negacyclicINTT_negacyclicNTT hψ hψInv hζ hζInv hn]

end QueryCorrectness

section QueryCost

variable {R : Type}

/-- Exact weighted ring-operation count of `negacyclicNTT m` under every oracle. -/
theorem cost_negacyclicNTT (oracle : {ι : Type} → ArithQuery R ι → ι) (c_add c_mul m : ℕ)
    (ψ : ℕ → R) (a : Negacyclic R (2 ^ m)) :
    (negacyclicNTT m ψ a).cost oracle (weight c_add c_mul) =
      c_mul * (2 ^ m / 2 * m + 2 ^ m) + c_add * (2 ^ m * m) := by
  simp only [negacyclicNTT, FreeM.cost_bind, FreeM.cost_mOfFn, cost_fft, doMul, FreeM.cost_lift,
    weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Exact weighted ring-operation count of `negacyclicINTT m` under every oracle. -/
theorem cost_negacyclicINTT (oracle : {ι : Type} → ArithQuery R ι → ι) (c_add c_mul m : ℕ)
    (ψ ψInv : ℕ → R) (nInv : R) (y : Fin (2 ^ m) → R) :
    (negacyclicINTT m ψ ψInv nInv y).cost oracle (weight c_add c_mul) =
      c_mul * (2 ^ m / 2 * m + 2 * 2 ^ m) + c_add * (2 ^ m * m) := by
  simp only [negacyclicINTT, FreeM.cost_bind, FreeM.cost_pure, FreeM.cost_mOfFn, cost_ifft, doMul,
    FreeM.cost_lift, weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    add_zero]
  ring

/-- Exact weighted ring-operation count of `negacyclicNTTMul m` under every oracle, including both
`2 ^ m - 1`-multiplication twiddle-table constructions. -/
theorem cost_negacyclicNTTMul [One R] (oracle : {ι : Type} → ArithQuery R ι → ι)
    (c_add c_mul m : ℕ) (ζ ζInv nInv : R) (a b : Negacyclic R (2 ^ m)) :
    (negacyclicNTTMul m ζ ζInv nInv a b).cost oracle (weight c_add c_mul) =
      c_mul * (3 * (2 ^ m / 2 * m) + 5 * 2 ^ m + 2 * (2 ^ m - 1)) + c_add * (3 * (2 ^ m * m)) := by
  have h1 : 2 ^ m = 2 ^ m - 1 + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  simp only [negacyclicNTTMul, FreeM.cost_bind, FreeM.cost_mOfFn, cost_negacyclicNTT,
    cost_negacyclicINTT, doMul, FreeM.cost_lift, weight, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  rw [h1, FFT.cost_powersFrom, FFT.cost_powersFrom, ← h1]
  ring

/-- `negacyclicNTTMul m` makes at most `7 * N * (log₂ N + 1)` arithmetic queries (`N = 2 ^ m`)
under every oracle, for all `m : ℕ` (including `m = 0`). -/
theorem countQueries_negacyclicNTTMul_le [One R] (oracle : {ι : Type} → ArithQuery R ι → ι)
    (m : ℕ) (ζ ζInv nInv : R) (a b : Negacyclic R (2 ^ m)) :
    (negacyclicNTTMul m ζ ζInv nInv a b).countQueries oracle ≤
      7 * 2 ^ m * (Nat.log 2 (2 ^ m) + 1) := by
  rw [ArithQuery.countQueries_eq_cost_weight_one, cost_negacyclicNTTMul, one_mul, one_mul,
    Nat.log_pow one_lt_two]
  have hm : 2 ^ m / 2 * m ≤ 2 ^ m * m := Nat.mul_le_mul_right m (Nat.div_le_self _ 2)
  have hsub : 2 ^ m - 1 ≤ 2 ^ m := Nat.sub_le _ 1
  nlinarith

/-- Arithmetic-query upper bound `7 * N * (log₂ N + 1)` for `negacyclicNTTMul m` (`N = 2 ^ m`). -/
theorem negacyclicNTTMul_upperBound [One R] (m : ℕ) (ζ ζInv nInv : R) :
    UpperBound (fun ab : Negacyclic R (2 ^ m) × Negacyclic R (2 ^ m) =>
        negacyclicNTTMul m ζ ζInv nInv ab.1 ab.2)
      (fun _ => 2 ^ m) (fun n => 7 * n * (Nat.log 2 n + 1)) :=
  UpperBound.of_pointwise
    (fun _ _ h => Nat.mul_le_mul (Nat.mul_le_mul_left _ h)
      (Nat.add_le_add_right (Nat.log_mono_right h) 1))
    fun oracle ab => countQueries_negacyclicNTTMul_le oracle m ζ ζInv nInv ab.1 ab.2

end QueryCost

/-! ### 3. Boundary and Non-Vacuity Witnesses -/

private example :
    let a : Negacyclic (ZMod 3) 1 := Negacyclic.ofCoeffs ![2]
    ((negacyclicNTTMul 0 (2 : ZMod 3) 2 1 a a).eval honest).coeffs = ![1] := by
  decide

private example :
    let a : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![1, 2, 3, 4]
    let b : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![5, 6, 7, 8]
    ((negacyclicNTTMul 2 (2 : ZMod 17) 9 13 a b).eval honest).coeffs = (a * b).coeffs ∧
      (a * b).coeffs = ![12, 15, 2, 9] := by
  decide

private example :
    let x : Negacyclic (ZMod 5) 2 := Negacyclic.ofCoeffs ![0, 1]
    ((negacyclicNTTMul 1 (1 : ZMod 5) 1 3 x x).eval honest).coeffs ≠ (x * x).coeffs := by
  decide

end Cslib.Crypto.RLWE
