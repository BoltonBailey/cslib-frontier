/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS
public import CslibFrontier.Foundations.Data.Polynomial.Chebyshev
public import CslibFrontier.Init

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Baby-Step / Giant-Step Chebyshev Polynomial Evaluation for CKKS

Defines and analyzes recursive baby-step / giant-step evaluation of Chebyshev-basis polynomials
`∑ i : Fin (2 ^ (b + s)), c i * T_i(x)` in leveled homomorphic CKKS, reusing the commutative-ring
splitting lemmas `chebQuot`, `chebRem`, `chebSum`, and `chebSum_split` from
`CslibFrontier/Foundations/Data/Polynomial/Chebyshev.lean`, together with a cosine-approximation
bridge to `CKKS.evalMod_realScalar_error_le` (background:
[CheonKimKimSong2017, CheonHanKimKimSong2018]):

1. **Leveled homomorphic CKKS evaluation** (`ckksChebBSGS`, `ckksChebBSGSErr`,
   `ckksChebBSGS_phase_and_error_le`, `decrypt_ckksChebBSGS_error_le`): consumes `b + s + 1`
   rescaling levels (`b` doubling rounds for the baby-step values, `1` level for leaf
   plaintext-scalar multiplication and rescaling, and `s` giant-step combination rounds). For real
   slot inputs in `[-1, 1]`, `Polynomial.Chebyshev.abs_eval_T_real_le_one` keeps every intermediate
   basis polynomial bounded in magnitude by `1`, and every recursive linear combination bounded by
   the `ℓ₁` norm of its coefficient vector.
2. **Scalar `EvalMod` bridge** (`bootstrap_modReduce_of_chebyshev`): combines
   `decrypt_ckksChebBSGS_error_le` with `CKKS.evalMod_realScalar_error_le` to bound the final
   slot error when `chebSum c (u j)` approximates
   `cos ((2 * π * x_c2s / q_boot - π / 2) / 2 ^ r)` at slot `j` (taking `.re` for `y₀ : ℝ` and
   keeping `x_c2s : ℝ` real).

## Scope

This module proves type-level multiplicative depth `b + s + 1` and deterministic worst-case
canonical-embedding `ℓ_∞` and decryption error bounds (building on the algebraic splitting identity
in `CslibFrontier/Foundations/Data/Polynomial/Chebyshev.lean`). It does **not** certify non-scalar
multiplication counts or subexpression sharing in `Cslib.Circuits` or in an arithmetic-query model,
and `ckksBabyTable` is a plain recursive function rather than a memoized table.

This module complements three existing components of the library:
* `Cslib.Crypto.RLWE.CKKS.Circuit` (`CslibFrontier/Crypto/Computational/RLWE/CKKS.lean`) provides
  level-indexed `input`, `add`, `mulRescale`, and `rotate` without plaintext-constant addition or
  real-scalar multiplication.
* `Cslib.Crypto.RLWE.CKKS.evalMod_realScalar_error_le` takes abstract real scalars `x_c2s, y₀ : ℝ`
  (with `y₀` approximating the scaled cosine within `δ₀`); `bootstrap_modReduce_of_chebyshev`
  discharges `y₀` from the real part of a decrypted `ckksChebBSGS` output slot.
* `Cslib.ForMathlib.Polynomial.Chebyshev.one_add_sq_mul_le_eval_T` proves the growth lower bound
  `T_n(1 + μ) ≥ 1 + n ^ 2 * μ` for `μ ≥ 0`, whereas here inputs lie in `[-1, 1]`.

`ckksChebBSGS` takes `LeveledParams.ValidRelinKeys` (from
`CslibFrontier/Crypto/Computational/RLWE/CKKS.lean`, projected from `LeveledParams.ValidKeys` via
`.toValidRelinKeys`) so no rotation keys are required. `ckksChebBSGS` is kept unexposed (matching
`encrypt`, `decrypt`, `rescale`, `rotate`, and `diagLinear`) and its internal evaluation helpers
are `private`, except the single-level drop `ckksDropLevel`, which is exported (unexposed) for
reuse by downstream circuits; `ckksChebBSGSErr` and its error helpers (reusing `rescaleNoise` and
`mulRescaleErr` from `CslibFrontier/Crypto/Computational/RLWE/CKKS.lean`) are marked `@[expose]`
so ordinary `module` clients can unfold them to evaluate bounds and discharge no-wrap-around
budgets. `ckksChebBSGS` uses `Real.round` and is therefore `noncomputable`. Explicit polynomial
coefficient synthesis (such as Remez or Chebyshev-node interpolation of `cos`), `ModRaise`, linear
transforms, RNS scaling, odd/even baby-step optimizations, and lazy rescaling beyond the single leaf
rescale are out of scope. No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksChebBSGS`: leveled homomorphic CKKS evaluation of a real
  length-`2 ^ (b + s)` Chebyshev expansion from level `ℓ + b + s + 1` to level `ℓ`.
* `Cslib.Crypto.RLWE.CKKS.ckksChebBSGSErr`: canonical-embedding `ℓ_∞` error bound tracked along
  `ckksChebBSGS` for real inputs in `[-1, 1]`, backed by the `@[expose]` step bounds
  `Cslib.Crypto.RLWE.CKKS.linCombErr`, `Cslib.Crypto.RLWE.CKKS.dropErr`,
  `Cslib.Crypto.RLWE.CKKS.babyTableErr`, `Cslib.Crypto.RLWE.CKKS.giantHeadErr`, and
  `Cslib.Crypto.RLWE.CKKS.bsgsRecErr`.
* `Cslib.Crypto.RLWE.CKKS.ckksDropLevel`: drop a ciphertext by one level via scalar multiplication
  by `1` and rescaling.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ckksChebBSGS_phase_and_error_le`: phase identity and canonical-embedding
  error bound (at most `ckksChebBSGSErr`) for `ckksChebBSGS` on real inputs in `[-1, 1]`.
* `Cslib.Crypto.RLWE.CKKS.decrypt_ckksChebBSGS_error_le`: slotwise decryption error bound (at most
  `ckksChebBSGSErr / P.Δ ℓ`) under a no-wrap-around budget.
* `Cslib.Crypto.RLWE.CKKS.bootstrap_modReduce_of_chebyshev`: combined real-input scalar `EvalMod`
  error bound discharging `y₀` in `CKKS.evalMod_realScalar_error_le` from `ckksChebBSGS`.
* `Cslib.Crypto.RLWE.CKKS.ckksDropLevel_phase_and_error_le`: phase identity and canonical-embedding
  error bound (at most `dropErr`) for `ckksDropLevel`.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624, pp. 409–437,
  Springer, 2017 (background on leveled approximate CKKS arithmetic and rescaling).
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, LNCS, pp. 360–384,
  Springer, 2018 (background on approximate trigonometric evaluation and CKKS bootstrapping).
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.Chebyshev
open Polynomial Polynomial.Chebyshev Finset

/-! ### Leveled Homomorphic CKKS Chebyshev Evaluation -/

/-- Trivial noiseless-mask CKKS encryption of a constant real scalar `a` at level `ℓ`. -/
private noncomputable def ckksScalar {m : ℕ} (P : LeveledParams m) (ℓ : ℕ) (a : ℝ) :
    Ciphertext (2 ^ m) (P.q ℓ) :=
  ⟨0, (round (P.Δ ℓ * a) : ZMod (P.q ℓ)) • (1 : Negacyclic (ZMod (P.q ℓ)) (2 ^ m))⟩

/-- Real-scalar linear combination of level-`ℓ + 1` ciphertexts followed by rescaling to `ℓ`. -/
private noncomputable def ckksLinCombRescale {m N : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (c : Fin N → ℝ) (cts : Fin N → Ciphertext (2 ^ m) (P.q (ℓ + 1))) :
    Ciphertext (2 ^ m) (P.q ℓ) :=
  rescale (P.q (ℓ + 1)) (P.q ℓ)
    ⟨∑ i : Fin N, (round (P.Δ (ℓ + 1) * c i) : ZMod (P.q (ℓ + 1))) • (cts i).mask,
     ∑ i : Fin N, (round (P.Δ (ℓ + 1) * c i) : ZMod (P.q (ℓ + 1))) • (cts i).body⟩

/-- Drop a ciphertext from level `ℓ + 1` to level `ℓ` via scalar multiplication by `1` and
rescaling. -/
noncomputable def ckksDropLevel {m : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  ckksLinCombRescale P ℓ (fun _ : Fin 1 => (1 : ℝ)) (fun _ => ct)

/-- Recursive (unmemoized) homomorphic evaluation of `T_n(x)` for `n ≤ 2 ^ r` at level `ℓ` from an
encryption of `x` at level `ℓ + r`. -/
private noncomputable def ckksBabyTable {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) :
    (r ℓ : ℕ) → Ciphertext (2 ^ m) (P.q (ℓ + r)) →
    (n : ℕ) → n ≤ 2 ^ r → Ciphertext (2 ^ m) (P.q ℓ)
  | 0, ℓ, ct_x, n, _ => if n = 0 then ckksScalar P ℓ 1 else ct_x
  | r + 1, ℓ, ct_x, n, hn =>
      let prev := ckksBabyTable P rlk r (ℓ + 1)
        (congrArg P.q (Nat.add_right_comm ℓ r 1) ▸ ct_x)
      if n = 0 then ckksScalar P ℓ 1
      else if hle : n ≤ 2 ^ r then ckksDropLevel P ℓ (prev n hle)
      else if hev : n % 2 = 0 then
        let t := mulRescale P rlk ℓ (prev (n / 2) (by omega)) (prev (n / 2) (by omega))
        (t + t) - ckksScalar P ℓ 1
      else
        let t := mulRescale P rlk ℓ (prev (n / 2 + 1) (by omega)) (prev (n / 2) (by omega))
        (t + t) - ckksDropLevel P ℓ (prev 1 Nat.one_le_two_pow)

/-- Level-aligned chain of `s` giant-step Chebyshev ciphertexts anchored at output level `ℓ`. -/
private inductive GiantChain {m : ℕ} (P : LeveledParams m) : ℕ → ℕ → Type
  /-- Empty chain for `s = 0` at output level `ℓ`. -/
  | nil (ℓ : ℕ) : GiantChain P ℓ 0
  /-- Cons a top giant-step ciphertext at level `ℓ + 1` onto a chain of length `s` at `ℓ + 1`. -/
  | cons {ℓ s : ℕ} (head : Ciphertext (2 ^ m) (P.q (ℓ + 1)))
      (tail : GiantChain P (ℓ + 1) s) : GiantChain P ℓ (s + 1)

/-- Build a `GiantChain` of length `s` by repeatedly applying `2 * g ^ 2 - 1` starting from `g` at
level `ℓ + s`. -/
private noncomputable def buildGiantChain {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) :
    (s ℓ : ℕ) → Ciphertext (2 ^ m) (P.q (ℓ + s)) → GiantChain P ℓ s
  | 0, ℓ, _ => .nil ℓ
  | 1, ℓ, g => .cons g (.nil (ℓ + 1))
  | s + 2, ℓ, g =>
      match buildGiantChain P rlk (s + 1) (ℓ + 1)
          (congrArg P.q (Nat.add_right_comm ℓ (s + 1) 1) ▸ g) with
      | .cons h tl =>
        let t := mulRescale P rlk (ℓ + 1) h h
        .cons ((t + t) - ckksScalar P (ℓ + 1) 1) (.cons h tl)

/-- Recursive homomorphic baby-step / giant-step evaluator given a prebuilt `GiantChain` and
baby-step encryptions of `T_0(x), ..., T_{2 ^ b - 1}(x)`. -/
private noncomputable def ckksChebBSGSRec {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (b : ℕ) :
    {s ℓ : ℕ} → GiantChain P ℓ s →
    (Fin (2 ^ b) → Ciphertext (2 ^ m) (P.q (ℓ + s + 1))) →
    (Fin (2 ^ (b + s)) → ℝ) → Ciphertext (2 ^ m) (P.q ℓ)
  | 0, ℓ, .nil _, baby, c =>
      ckksLinCombRescale P ℓ (fun i => c (Fin.cast (by rw [add_zero]) i)) baby
  | s + 1, ℓ, .cons hd tl, baby, c =>
      let baby' : Fin (2 ^ b) → Ciphertext (2 ^ m) (P.q ((ℓ + 1) + s + 1)) :=
        fun i => congrArg P.q (show ℓ + (s + 1) + 1 = (ℓ + 1) + s + 1 by omega) ▸ baby i
      let c' : Fin (2 * 2 ^ (b + s)) → ℝ :=
        fun i => c (Fin.cast (by rw [Nat.add_succ, pow_succ']) i)
      let qCt := ckksChebBSGSRec P rlk b tl baby' (chebQuot (2 ^ (b + s)) c')
      let rCt := ckksChebBSGSRec P rlk b tl baby' (chebRem (2 ^ (b + s)) c')
      mulRescale P rlk ℓ hd qCt + ckksDropLevel P ℓ rCt

/-- Leveled homomorphic CKKS evaluation of the real Chebyshev expansion `c : Fin (2 ^ (b + s)) → ℝ`
via baby-step / giant-step evaluation, consuming `b + s + 1` rescaling levels. -/
noncomputable def ckksChebBSGS {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (b s ℓ : ℕ) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + b + s + 1))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  let tbl := ckksBabyTable P rlk b (ℓ + s + 1)
    (congrArg P.q (show ℓ + b + s + 1 = (ℓ + s + 1) + b by omega) ▸ ct_x)
  let giants := buildGiantChain P rlk s ℓ (ckksDropLevel P (ℓ + s) (tbl (2 ^ b) le_rfl))
  ckksChebBSGSRec P rlk b giants (fun i => tbl i.val i.isLt.le) c

/-- Canonical-embedding error bound for a real-scalar linear combination and rescale from level
`ℓ + 1` to level `ℓ`. -/
@[expose] noncomputable def linCombErr {m N : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (c : Fin N → ℝ) (M E : ℝ) : ℝ :=
  ((P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ)) *
    (∑ i : Fin N, ((P.Δ (ℓ + 1) * |c i| + 1 / 2) * E + P.Δ (ℓ + 1) * M / 2)) +
    rescaleNoise P

/-- Canonical-embedding error bound for dropping a level from `ℓ + 1` to `ℓ` via rescaling. -/
@[expose] noncomputable def dropErr {m : ℕ} (P : LeveledParams m) (ℓ : ℕ) (M E : ℝ) : ℝ :=
  ((P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ)) * ((P.Δ (ℓ + 1) + 1 / 2) * E + P.Δ (ℓ + 1) * M / 2) +
    rescaleNoise P

/-- Uniform canonical-embedding error bound for the baby-step table after `r` doubling rounds. -/
@[expose] noncomputable def babyTableErr {m : ℕ} (P : LeveledParams m) (E_in : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => max (1 / 2) E_in
  | r + 1, ℓ =>
      let E := babyTableErr P E_in r (ℓ + 1)
      max (1 / 2) (dropErr P ℓ 1 E) + 2 * mulRescaleErr P ℓ 1 1 E E

/-- Canonical-embedding error bound for the head of a length-`j + 1` giant-step chain at level
`ℓ`. -/
@[expose] noncomputable def giantHeadErr {m : ℕ} (P : LeveledParams m) (E_g0 : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => E_g0
  | j + 1, ℓ =>
      let E := giantHeadErr P E_g0 j (ℓ + 1)
      2 * mulRescaleErr P (ℓ + 1) 1 1 E E + 1 / 2

/-- Recursive canonical-embedding error bound matching `ckksChebBSGS` recursion on inputs in
`[-1, 1]`. -/
@[expose] noncomputable def bsgsRecErr {m : ℕ} (P : LeveledParams m) (b : ℕ)
    (E_leaf E_g0 : ℝ) : (s ℓ : ℕ) → (Fin (2 ^ (b + s)) → ℝ) → ℝ
  | 0, ℓ, c => linCombErr P ℓ (fun i : Fin (2 ^ b) => c (Fin.cast (by rw [add_zero]) i)) 1 E_leaf
  | s + 1, ℓ, c =>
      let c' : Fin (2 * 2 ^ (b + s)) → ℝ :=
        fun i => c (Fin.cast (by rw [Nat.add_succ, pow_succ']) i)
      let cq := chebQuot (2 ^ (b + s)) c'
      let cr := chebRem (2 ^ (b + s)) c'
      let Eq := bsgsRecErr P b E_leaf E_g0 s (ℓ + 1) cq
      let Er := bsgsRecErr P b E_leaf E_g0 s (ℓ + 1) cr
      let Eg := giantHeadErr P E_g0 s ℓ
      mulRescaleErr P ℓ 1 (∑ i, |cq i|) Eg Eq + dropErr P ℓ (∑ i, |cr i|) Er

/-- Canonical-embedding `ℓ_∞` error bound for `ckksChebBSGS` on real slot inputs in `[-1, 1]`. -/
@[expose] noncomputable def ckksChebBSGSErr {m : ℕ} (P : LeveledParams m) (b s ℓ : ℕ) (E_in : ℝ)
    (c : Fin (2 ^ (b + s)) → ℝ) : ℝ :=
  let E_b := babyTableErr P E_in b (ℓ + s + 1)
  bsgsRecErr P b E_b (dropErr P (ℓ + s) 1 E_b) s ℓ c

/-! ### Error-Propagation Proofs -/

private def ApproxAt {m : ℕ} (P : LeveledParams m) (s_key : Negacyclic ℤ (2 ^ m))
    (ℓ : ℕ) (ct : Ciphertext (2 ^ m) (P.q ℓ)) (target : Fin (2 ^ m / 2) → ℝ) (E : ℝ) : Prop :=
  ∃ v : Negacyclic ℤ (2 ^ m),
    ct.phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v ∧
    ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v j - (P.Δ ℓ : ℂ) * (target j : ℂ)‖ ≤ E

private lemma approxAt_mono {m ℓ : ℕ} {P : LeveledParams m} {s_key : Negacyclic ℤ (2 ^ m)}
    {ct : Ciphertext (2 ^ m) (P.q ℓ)} {t : Fin (2 ^ m / 2) → ℝ} {E₁ E₂ : ℝ}
    (hle : E₁ ≤ E₂) (h : ApproxAt P s_key ℓ ct t E₁) : ApproxAt P s_key ℓ ct t E₂ :=
  let ⟨v, hp, he⟩ := h; ⟨v, hp, fun j => (he j).trans hle⟩

private lemma approxAt_cast {m ℓ₁ ℓ₂ : ℕ} {P : LeveledParams m} {s_key : Negacyclic ℤ (2 ^ m)}
    {ct : Ciphertext (2 ^ m) (P.q ℓ₁)} {t : Fin (2 ^ m / 2) → ℝ} {E : ℝ}
    (hℓ : ℓ₁ = ℓ₂) (h : ApproxAt P s_key ℓ₁ ct t E) :
    ApproxAt P s_key ℓ₂ (congrArg P.q hℓ ▸ ct) t E := by
  subst hℓ; exact h

private lemma rescaleNoise_nonneg {m : ℕ} (P : LeveledParams m) : 0 ≤ rescaleNoise P := by
  unfold rescaleNoise; positivity

private lemma mulRescaleErr_nonneg {m ℓ : ℕ} (P : LeveledParams m) {M₁ M₂ E₁ E₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) :
    0 ≤ mulRescaleErr P ℓ M₁ M₂ E₁ E₂ := by
  unfold mulRescaleErr
  have hΔ := (P.Δ_pos (ℓ + 1)).le
  have hr := rescaleNoise_nonneg P
  positivity

private lemma dropErr_nonneg {m ℓ : ℕ} (P : LeveledParams m) {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E) :
    0 ≤ dropErr P ℓ M E := by
  unfold dropErr
  have hΔ := (P.Δ_pos (ℓ + 1)).le
  have hr := rescaleNoise_nonneg P
  positivity

private lemma babyTableErr_nonneg {m : ℕ} (P : LeveledParams m) (E_in : ℝ) :
    ∀ r ℓ : ℕ, 0 ≤ babyTableErr P E_in r ℓ
  | 0, _ => le_trans (by norm_num) (le_max_left _ _)
  | r + 1, ℓ => by
      simp only [babyTableErr]
      have hE := babyTableErr_nonneg P E_in r (ℓ + 1)
      have hm := mulRescaleErr_nonneg P (ℓ := ℓ) zero_le_one zero_le_one hE hE
      have hd := dropErr_nonneg P (ℓ := ℓ) zero_le_one hE
      linarith [le_max_right (1 / 2 : ℝ) (dropErr P ℓ 1 (babyTableErr P E_in r (ℓ + 1)))]

private lemma approxAt_scalar {m ℓ : ℕ} (P : LeveledParams m) (s_key : Negacyclic ℤ (2 ^ m))
    (a : ℝ) : ApproxAt P s_key ℓ (ckksScalar P ℓ a) (fun _ => a) (1 / 2) := by
  refine ⟨(round (P.Δ ℓ * a) : ℤ) • (1 : Negacyclic ℤ (2 ^ m)), ?_, fun j => ?_⟩
  · simp [ckksScalar, Ciphertext.phase, Int.cast_smul_eq_zsmul]
  · simp only [zsmul_eq_mul, mul_one, map_intCast, Pi.intCast_apply, ← Complex.ofReal_intCast,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_sub_comm]
    exact abs_sub_round (P.Δ ℓ * a)

private lemma approxAt_add {m ℓ : ℕ} {P : LeveledParams m} {s_key : Negacyclic ℤ (2 ^ m)}
    {ct₁ ct₂ : Ciphertext (2 ^ m) (P.q ℓ)} {t₁ t₂ : Fin (2 ^ m / 2) → ℝ} {E₁ E₂ : ℝ}
    (h₁ : ApproxAt P s_key ℓ ct₁ t₁ E₁) (h₂ : ApproxAt P s_key ℓ ct₂ t₂ E₂) :
    ApproxAt P s_key ℓ (ct₁ + ct₂) (fun j => t₁ j + t₂ j) (E₁ + E₂) := by
  obtain ⟨v₁, hp₁, he₁⟩ := h₁; obtain ⟨v₂, hp₂, he₂⟩ := h₂
  refine ⟨v₁ + v₂, by rw [Ciphertext.phase_add, hp₁, hp₂, map_add], fun j => ?_⟩
  rw [map_add, Pi.add_apply, show (embedInt (pow_ne_zero m two_ne_zero) v₁ j +
      embedInt (pow_ne_zero m two_ne_zero) v₂ j) - (P.Δ ℓ : ℂ) * ((t₁ j + t₂ j : ℝ) : ℂ) =
      (embedInt (pow_ne_zero m two_ne_zero) v₁ j - (P.Δ ℓ : ℂ) * (t₁ j : ℂ)) +
      (embedInt (pow_ne_zero m two_ne_zero) v₂ j - (P.Δ ℓ : ℂ) * (t₂ j : ℂ)) by push_cast; ring]
  exact (norm_add_le _ _).trans (add_le_add (he₁ j) (he₂ j))

private lemma approxAt_sub {m ℓ : ℕ} {P : LeveledParams m} {s_key : Negacyclic ℤ (2 ^ m)}
    {ct₁ ct₂ : Ciphertext (2 ^ m) (P.q ℓ)} {t₁ t₂ : Fin (2 ^ m / 2) → ℝ} {E₁ E₂ : ℝ}
    (h₁ : ApproxAt P s_key ℓ ct₁ t₁ E₁) (h₂ : ApproxAt P s_key ℓ ct₂ t₂ E₂) :
    ApproxAt P s_key ℓ (ct₁ - ct₂) (fun j => t₁ j - t₂ j) (E₁ + E₂) := by
  obtain ⟨v₁, hp₁, he₁⟩ := h₁; obtain ⟨v₂, hp₂, he₂⟩ := h₂
  refine ⟨v₁ - v₂, by rw [Ciphertext.phase_sub, hp₁, hp₂, map_sub], fun j => ?_⟩
  rw [map_sub, Pi.sub_apply, show (embedInt (pow_ne_zero m two_ne_zero) v₁ j -
      embedInt (pow_ne_zero m two_ne_zero) v₂ j) - (P.Δ ℓ : ℂ) * ((t₁ j - t₂ j : ℝ) : ℂ) =
      (embedInt (pow_ne_zero m two_ne_zero) v₁ j - (P.Δ ℓ : ℂ) * (t₁ j : ℂ)) -
      (embedInt (pow_ne_zero m two_ne_zero) v₂ j - (P.Δ ℓ : ℂ) * (t₂ j : ℂ)) by push_cast; ring]
  exact (norm_sub_le _ _).trans (add_le_add (he₁ j) (he₂ j))

private lemma approxAt_mulRescale {m ℓ : ℕ} {P : LeveledParams m} {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk)
    {ct₁ ct₂ : Ciphertext (2 ^ m) (P.q (ℓ + 1))} {t₁ t₂ : Fin (2 ^ m / 2) → ℝ} {M₁ M₂ E₁ E₂ : ℝ}
    (h₁ : ApproxAt P s_key (ℓ + 1) ct₁ t₁ E₁) (h₂ : ApproxAt P s_key (ℓ + 1) ct₂ t₂ E₂)
    (hM₁ : ∀ j, |t₁ j| ≤ M₁) (hM₂ : ∀ j, |t₂ j| ≤ M₂) :
    ApproxAt P s_key ℓ (mulRescale P rlk ℓ ct₁ ct₂) (fun j => t₁ j * t₂ j)
      (mulRescaleErr P ℓ M₁ M₂ E₁ E₂) := by
  obtain ⟨v₁, hp₁, he₁⟩ := h₁
  obtain ⟨v₂, hp₂, he₂⟩ := h₂
  obtain ⟨v', hp', he'⟩ := mulRescale_phase_and_error_le_of_validRelinKeys P hrlk ct₁ ct₂ v₁ v₂
    (fun j => (t₁ j : ℂ)) (fun j => (t₂ j : ℂ))
    (fun j => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hM₁ j)
    (fun j => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hM₂ j)
    hp₁ hp₂ he₁ he₂
  exact ⟨v', hp', fun j => by simpa only [Complex.ofReal_mul] using he' j⟩

private lemma approxAt_linCombRescale {m N ℓ : ℕ} {P : LeveledParams m}
    {s_key : Negacyclic ℤ (2 ^ m)} (hs : ∀ i, |s_key.coeffs i| ≤ P.secretBound)
    (c : Fin N → ℝ) (cts : Fin N → Ciphertext (2 ^ m) (P.q (ℓ + 1)))
    (t : Fin N → Fin (2 ^ m / 2) → ℝ) {M E : ℝ}
    (hM : ∀ i j, |t i j| ≤ M)
    (hcts : ∀ i, ApproxAt P s_key (ℓ + 1) (cts i) (t i) E) :
    ApproxAt P s_key ℓ (ckksLinCombRescale P ℓ c cts) (fun j => ∑ i, c i * t i j)
      (linCombErr P ℓ c M E) := by
  have : NeZero (P.q (ℓ + 1)) := ⟨(P.q_pos (ℓ + 1)).ne'⟩
  have hΔ := P.Δ_pos (ℓ + 1)
  have hd : (2 ^ m : ℕ) ≠ 0 := pow_ne_zero m two_ne_zero
  choose v hv_ph hv_err using hcts
  let k : Fin N → ℤ := fun i => round (P.Δ (ℓ + 1) * c i)
  have hph : (⟨∑ i, (k i : ZMod (P.q (ℓ + 1))) • (cts i).mask,
      ∑ i, (k i : ZMod (P.q (ℓ + 1))) • (cts i).body⟩ : Ciphertext (2 ^ m) (P.q (ℓ + 1))).phase
      (castPoly s_key) = castPoly (∑ i, k i • v i) := by
    simp only [Ciphertext.phase, Finset.sum_mul, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, ← smul_sub, ← Ciphertext.phase, hv_ph i, map_zsmul, Int.cast_smul_eq_zsmul]
  obtain ⟨v', e_rs, hp', heq', _, hrs_emb⟩ := rescale_phase_error_le (q' := P.q ℓ) hd s_key _ _ hph
  refine ⟨v', hp', fun j => ?_⟩
  let r : ℝ := (P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ)
  have hrnd (i : Fin N) : |(k i : ℝ) - P.Δ (ℓ + 1) * c i| ≤ 1 / 2 :=
    (abs_sub_comm _ _).trans_le (abs_sub_round _)
  have hk_le (i : Fin N) : |(k i : ℝ)| ≤ P.Δ (ℓ + 1) * |c i| + 1 / 2 := by
    have h1 := abs_sub_abs_le_abs_sub (k i : ℝ) (P.Δ (ℓ + 1) * c i)
    rw [abs_mul, abs_of_pos hΔ] at h1
    linarith [hrnd i]
  have hinner : ‖embedInt hd (∑ i, k i • v i) j -
      ((P.Δ (ℓ + 1) : ℂ) ^ 2) * ((∑ i, c i * t i j : ℝ) : ℂ)‖ ≤
      ∑ i, ((P.Δ (ℓ + 1) * |c i| + 1 / 2) * E + P.Δ (ℓ + 1) * M / 2) := by
    rw [show embedInt hd (∑ i, k i • v i) j -
        ((P.Δ (ℓ + 1) : ℂ) ^ 2) * ((∑ i, c i * t i j : ℝ) : ℂ) =
        ∑ i, ((k i : ℂ) * (embedInt hd (v i) j - (P.Δ (ℓ + 1) : ℂ) * (t i j : ℂ)) +
          (((k i : ℝ) - P.Δ (ℓ + 1) * c i : ℝ) : ℂ) * (P.Δ (ℓ + 1) : ℂ) * (t i j : ℂ)) by
      simp only [map_sum, Finset.sum_apply, zsmul_eq_mul, Complex.ofReal_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, Pi.mul_apply, map_intCast, Pi.intCast_apply]
        push_cast
        ring]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_add_le _ _).trans ?_)
    simp only [norm_mul, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hΔ]
    linarith [mul_le_mul (hk_le i) (hv_err i j) (norm_nonneg _) (by positivity),
      mul_le_mul (mul_le_mul_of_nonneg_right (hrnd i) hΔ.le) (hM i j) (abs_nonneg _)
        (by positivity)]
  have hsum_s : ∑ l : Fin (2 ^ m), |(s_key.coeffs l : ℝ)| ≤ ((2 ^ m : ℕ) : ℝ) * P.secretBound :=
    (Finset.sum_le_sum fun l _ => (by exact_mod_cast hs l : _ ≤ (P.secretBound : ℝ))).trans_eq
      (by simp)
  have hr_nn : 0 ≤ r := by positivity
  rw [show embedInt hd v' j - (P.Δ ℓ : ℂ) * ((∑ i, c i * t i j : ℝ) : ℂ) =
      (r : ℂ) * (embedInt hd (∑ i, k i • v i) j -
        ((P.Δ (ℓ + 1) : ℂ) ^ 2) * ((∑ i, c i * t i j : ℝ) : ℂ)) +
      canonicalEmbed (2 ^ m) hd (mapPoly Complex.ofRealHom e_rs) j by
    simp only [embedInt_eq_canonicalEmbedReal, canonicalEmbedReal_apply, heq', map_add,
      mapPoly_smul, Complex.ofRealHom_eq_coe, canonicalEmbed_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul,
      (by exact_mod_cast P.scale_step ℓ : (P.Δ ℓ : ℂ) = (r : ℂ) * (P.Δ (ℓ + 1) : ℂ) ^ 2), r]
    ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nn]
  unfold linCombErr rescaleNoise
  nlinarith [mul_le_mul_of_nonneg_left hinner hr_nn, hrs_emb j]

private lemma approxAt_dropLevel {m ℓ : ℕ} {P : LeveledParams m} {s_key : Negacyclic ℤ (2 ^ m)}
    (hs : ∀ i, |s_key.coeffs i| ≤ P.secretBound) {ct : Ciphertext (2 ^ m) (P.q (ℓ + 1))}
    {t : Fin (2 ^ m / 2) → ℝ} {M E : ℝ} (hM : ∀ j, |t j| ≤ M)
    (hct : ApproxAt P s_key (ℓ + 1) ct t E) :
    ApproxAt P s_key ℓ (ckksDropLevel P ℓ ct) t (dropErr P ℓ M E) := by
  have h := approxAt_linCombRescale hs (fun _ : Fin 1 => (1 : ℝ)) (fun _ => ct) (fun _ => t)
    (fun _ => hM) (fun _ => hct)
  simpa only [ckksDropLevel, linCombErr, dropErr, Fin.sum_univ_one, abs_one, mul_one, one_mul]
    using h

/-- Phase and canonical-embedding error bound for `ckksDropLevel`: if `ct` has phase `v` with
`‖σ(v) j - Δ_{ℓ + 1} * t j‖ ≤ E` and `|t j| ≤ M`, then `ckksDropLevel P ℓ ct` has a phase `v'`
with `‖σ(v') j - Δ_ℓ * t j‖ ≤ dropErr P ℓ M E`. -/
theorem ckksDropLevel_phase_and_error_le {m ℓ : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)} (hs : ∀ i, |s_key.coeffs i| ≤ P.secretBound)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1))) (v : Negacyclic ℤ (2 ^ m)) (t : Fin (2 ^ m / 2) → ℝ)
    {M E : ℝ} (hM : ∀ j, |t j| ≤ M)
    (hph : ct.phase (castPoly (q := P.q (ℓ + 1)) s_key) = castPoly (q := P.q (ℓ + 1)) v)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (P.Δ (ℓ + 1) : ℂ) * (t j : ℂ)‖ ≤ E) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksDropLevel P ℓ ct).phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j - (P.Δ ℓ : ℂ) * (t j : ℂ)‖ ≤
        dropErr P ℓ M E :=
  approxAt_dropLevel hs hM ⟨v, hph, hE⟩

private lemma approxAt_babyTable {m : ℕ} {P : LeveledParams m} {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk) {x : Fin (2 ^ m / 2) → ℝ} (hx : ∀ j, |x j| ≤ 1)
    {E_in : ℝ} :
    ∀ (r ℓ : ℕ) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + r))),
      ApproxAt P s_key (ℓ + r) ct_x x E_in →
      ∀ (n : ℕ) (hn : n ≤ 2 ^ r),
        ApproxAt P s_key ℓ (ckksBabyTable P rlk r ℓ ct_x n hn)
          (fun j => (T ℝ (n : ℤ)).eval (x j)) (babyTableErr P E_in r ℓ)
  | 0, ℓ, ct_x, hct, n, hn => by
      simp only [ckksBabyTable, babyTableErr]
      split_ifs with h0
      · subst h0
        simpa only [Nat.cast_zero, T_zero, eval_one] using
          approxAt_mono (le_max_left (1 / 2) E_in) (approxAt_scalar P s_key 1)
      · have : n = 1 := by omega
        subst this
        simp only [Nat.cast_one, T_one, eval_X]
        exact approxAt_mono (le_max_right (1 / 2) E_in) hct
  | r + 1, ℓ, ct_x, hct, n, hn => by
      have hprev := approxAt_babyTable hrlk hx r (ℓ + 1) _
        (approxAt_cast (Nat.add_right_comm ℓ r 1) hct)
      have hE := babyTableErr_nonneg P E_in r (ℓ + 1)
      have hT : ∀ k : ℕ, ∀ j, |(T ℝ (k : ℤ)).eval (x j)| ≤ 1 :=
        fun k j => abs_eval_T_real_le_one (k : ℤ) (hx j)
      have hm_nn := mulRescaleErr_nonneg P (ℓ := ℓ) zero_le_one zero_le_one hE hE
      have hd_nn := dropErr_nonneg P (ℓ := ℓ) zero_le_one hE
      simp only [ckksBabyTable, babyTableErr]
      split_ifs with h0 hle hev
      · subst h0
        have hml := le_max_left (1 / 2 : ℝ) (dropErr P ℓ 1 (babyTableErr P E_in r (ℓ + 1)))
        simpa only [Nat.cast_zero, T_zero, eval_one] using
          approxAt_mono (by linarith) (approxAt_scalar P s_key 1)
      · have hmr := le_max_right (1 / 2 : ℝ) (dropErr P ℓ 1 (babyTableErr P E_in r (ℓ + 1)))
        exact approxAt_mono (by linarith)
          (approxAt_dropLevel hrlk.secret_le (hT n) (hprev n hle))
      · have ht := approxAt_mulRescale hrlk (hprev (n / 2) (by omega)) (hprev (n / 2) (by omega))
          (hT _) (hT _)
        have hstep := approxAt_sub (approxAt_add ht ht) (approxAt_scalar P s_key 1)
        have hml := le_max_left (1 / 2 : ℝ) (dropErr P ℓ 1 (babyTableErr P E_in r (ℓ + 1)))
        have hfun : (fun j => (T ℝ ((n / 2 : ℕ) : ℤ)).eval (x j) *
            (T ℝ ((n / 2 : ℕ) : ℤ)).eval (x j) + (T ℝ ((n / 2 : ℕ) : ℤ)).eval (x j) *
            (T ℝ ((n / 2 : ℕ) : ℤ)).eval (x j) - 1) = fun j => (T ℝ (n : ℤ)).eval (x j) := by
          funext j
          have h := eval_T_mul_T (n / 2 : ℕ) (n / 2 : ℕ) (x j)
          have heq : ((n / 2 : ℕ) : ℤ) + ((n / 2 : ℕ) : ℤ) = (n : ℤ) := by omega
          rw [heq, sub_self, T_zero, eval_one] at h; linarith
        rw [hfun] at hstep
        exact approxAt_mono (by linarith) hstep
      · have ht := approxAt_mulRescale hrlk (hprev (n / 2 + 1) (by omega))
          (hprev (n / 2) (by omega)) (hT _) (hT _)
        have hx' := approxAt_dropLevel hrlk.secret_le (hT 1) (hprev 1 Nat.one_le_two_pow)
        have hstep := approxAt_sub (approxAt_add ht ht) hx'
        have hmr := le_max_right (1 / 2 : ℝ) (dropErr P ℓ 1 (babyTableErr P E_in r (ℓ + 1)))
        have hfun : (fun j => (T ℝ ((n / 2 + 1 : ℕ) : ℤ)).eval (x j) *
            (T ℝ ((n / 2 : ℕ) : ℤ)).eval (x j) + (T ℝ ((n / 2 + 1 : ℕ) : ℤ)).eval (x j) *
            (T ℝ ((n / 2 : ℕ) : ℤ)).eval (x j) - (T ℝ ((1 : ℕ) : ℤ)).eval (x j)) =
            fun j => (T ℝ (n : ℤ)).eval (x j) := by
          funext j
          have h := eval_T_mul_T (n / 2 + 1 : ℕ) (n / 2 : ℕ) (x j)
          have heq : ((n / 2 + 1 : ℕ) : ℤ) + ((n / 2 : ℕ) : ℤ) = (n : ℤ) := by omega
          have h1 : ((n / 2 + 1 : ℕ) : ℤ) - ((n / 2 : ℕ) : ℤ) = 1 := by omega
          rw [heq, h1] at h; linarith
        rw [hfun] at hstep
        exact approxAt_mono (by linarith) hstep

private def GiantChainOK {m : ℕ} (P : LeveledParams m) (s_key : Negacyclic ℤ (2 ^ m))
    (b : ℕ) (x : Fin (2 ^ m / 2) → ℝ) (E_g0 : ℝ) : {s ℓ : ℕ} → GiantChain P ℓ s → Prop
  | 0, _, .nil _ => True
  | s + 1, ℓ, .cons hd tl =>
      ApproxAt P s_key (ℓ + 1) hd (fun j => (T ℝ ((2 ^ (b + s) : ℕ) : ℤ)).eval (x j))
        (giantHeadErr P E_g0 s ℓ) ∧ GiantChainOK P s_key b x E_g0 tl

private lemma buildGiantChain_ok {m : ℕ} {P : LeveledParams m} {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk) (b : ℕ) {x : Fin (2 ^ m / 2) → ℝ} (hx : ∀ j, |x j| ≤ 1)
    {E_g0 : ℝ} :
    ∀ (s ℓ : ℕ) (g : Ciphertext (2 ^ m) (P.q (ℓ + s))),
      ApproxAt P s_key (ℓ + s) g (fun j => (T ℝ ((2 ^ b : ℕ) : ℤ)).eval (x j)) E_g0 →
      GiantChainOK P s_key b x E_g0 (buildGiantChain P rlk s ℓ g)
  | 0, _, _, _ => trivial
  | 1, _, _, hg => ⟨by simpa [giantHeadErr, add_zero] using hg, trivial⟩
  | s + 2, ℓ, g, hg => by
      have htl := buildGiantChain_ok hrlk b hx (s + 1) (ℓ + 1) _
        (approxAt_cast (Nat.add_right_comm ℓ (s + 1) 1) hg)
      simp only [buildGiantChain]
      generalize hrec : buildGiantChain P rlk (s + 1) (ℓ + 1)
        (congrArg P.q (Nat.add_right_comm ℓ (s + 1) 1) ▸ g) = chain at htl ⊢
      cases chain with
      | cons h tl =>
        obtain ⟨hh, htl'⟩ := htl
        have hT : ∀ j, |(T ℝ ((2 ^ (b + s) : ℕ) : ℤ)).eval (x j)| ≤ 1 :=
          fun j => abs_eval_T_real_le_one _ (hx j)
        have ht := approxAt_mulRescale hrlk hh hh hT hT
        have hnew := approxAt_sub (approxAt_add ht ht) (approxAt_scalar P s_key 1)
        refine ⟨?_, hh, htl'⟩
        have hfun : (fun j => (T ℝ ((2 ^ (b + s) : ℕ) : ℤ)).eval (x j) *
            (T ℝ ((2 ^ (b + s) : ℕ) : ℤ)).eval (x j) + (T ℝ ((2 ^ (b + s) : ℕ) : ℤ)).eval (x j) *
            (T ℝ ((2 ^ (b + s) : ℕ) : ℤ)).eval (x j) - 1) =
            fun j => (T ℝ ((2 ^ (b + (s + 1)) : ℕ) : ℤ)).eval (x j) := by
          funext j
          have he := eval_T_mul_T (2 ^ (b + s) : ℕ) (2 ^ (b + s) : ℕ) (x j)
          have heq : ((2 ^ (b + s) : ℕ) : ℤ) + ((2 ^ (b + s) : ℕ) : ℤ) =
              ((2 ^ (b + (s + 1)) : ℕ) : ℤ) := by
            rw [← Nat.add_assoc, pow_succ]; push_cast; ring
          rw [heq, sub_self, T_zero, eval_one] at he; linarith
        rw [hfun] at hnew
        exact approxAt_mono (by simp only [giantHeadErr]; linarith) hnew

private lemma abs_chebSum_le {N : ℕ} (c : Fin N → ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    |chebSum c x| ≤ ∑ i : Fin N, |c i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_eval_T_real_le_one _ hx)

private lemma approxAt_chebBSGSRec {m : ℕ} {P : LeveledParams m} {s_key : Negacyclic ℤ (2 ^ m)}
    {rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)}
    (hrlk : P.ValidRelinKeys s_key rlk) (b : ℕ) {x : Fin (2 ^ m / 2) → ℝ} (hx : ∀ j, |x j| ≤ 1)
    {E_leaf E_g0 : ℝ} :
    ∀ {s ℓ : ℕ} (gc : GiantChain P ℓ s)
      (baby : Fin (2 ^ b) → Ciphertext (2 ^ m) (P.q (ℓ + s + 1)))
      (c : Fin (2 ^ (b + s)) → ℝ),
      GiantChainOK P s_key b x E_g0 gc →
      (∀ i : Fin (2 ^ b), ApproxAt P s_key (ℓ + s + 1) (baby i)
        (fun j => (T ℝ (i.val : ℤ)).eval (x j)) E_leaf) →
      ApproxAt P s_key ℓ (ckksChebBSGSRec P rlk b gc baby c)
        (fun j => chebSum c (x j)) (bsgsRecErr P b E_leaf E_g0 s ℓ c)
  | 0, ℓ, .nil _, baby, c, _, hbaby => by
      have h := approxAt_linCombRescale hrlk.secret_le
        (fun i => c (Fin.cast (by rw [add_zero]) i)) baby
        (fun i j => (T ℝ (i.val : ℤ)).eval (x j))
        (fun i j => abs_eval_T_real_le_one _ (hx j)) hbaby
      have hfun : (fun j => ∑ i : Fin (2 ^ b),
          c (Fin.cast (by rw [add_zero]) i) * (T ℝ (i.val : ℤ)).eval (x j)) =
          fun j => chebSum c (x j) := by
        funext j; simp only [chebSum]
        exact Fintype.sum_equiv (finCongr (by rw [add_zero])) _ _ fun _ => rfl
      simpa only [ckksChebBSGSRec, bsgsRecErr, hfun] using h
  | s + 1, ℓ, .cons hd tl, baby, c, ⟨hhd, htl⟩, hbaby => by
      let baby' : Fin (2 ^ b) → Ciphertext (2 ^ m) (P.q ((ℓ + 1) + s + 1)) :=
        fun i => congrArg P.q (show ℓ + (s + 1) + 1 = (ℓ + 1) + s + 1 by omega) ▸ baby i
      have hbaby' : ∀ i : Fin (2 ^ b), ApproxAt P s_key ((ℓ + 1) + s + 1) (baby' i)
          (fun j => (T ℝ (i.val : ℤ)).eval (x j)) E_leaf :=
        fun i => approxAt_cast (show ℓ + (s + 1) + 1 = (ℓ + 1) + s + 1 by omega) (hbaby i)
      let c' : Fin (2 * 2 ^ (b + s)) → ℝ :=
        fun i => c (Fin.cast (by rw [Nat.add_succ, pow_succ']) i)
      have hq := approxAt_chebBSGSRec hrlk b hx tl baby' (chebQuot (2 ^ (b + s)) c')
        htl hbaby'
      have hr := approxAt_chebBSGSRec hrlk b hx tl baby' (chebRem (2 ^ (b + s)) c')
        htl hbaby'
      have hmul := approxAt_mulRescale hrlk hhd hq
        (fun j => abs_eval_T_real_le_one _ (hx j))
        (fun j => abs_chebSum_le _ (hx j))
      have hdrop := approxAt_dropLevel hrlk.secret_le
        (fun j => abs_chebSum_le _ (hx j)) hr
      have hcomb := approxAt_add hmul hdrop
      have hfun : (fun j => (T ℝ ((2 ^ (b + s) : ℕ) : ℤ)).eval (x j) *
          chebSum (chebQuot (2 ^ (b + s)) c') (x j) +
          chebSum (chebRem (2 ^ (b + s)) c') (x j)) = fun j => chebSum c (x j) := by
        funext j; rw [← chebSum_split c' (x j)]; simp only [chebSum, c']
        exact Fintype.sum_equiv (finCongr (by rw [Nat.add_succ, pow_succ'])) _ _ fun _ => rfl
      simpa only [ckksChebBSGSRec, bsgsRecErr, hfun] using hcomb

/-- Phase identity and canonical-embedding `ℓ_∞` error bound for `ckksChebBSGS`: for real slot
inputs `x` in `[-1, 1]` encoded with initial error at most `E_in`, the output ciphertext has an
exact integer phase `v_out` whose canonical embedding in every slot `j` differs from
`P.Δ ℓ * chebSum c (x j)` by at most `ckksChebBSGSErr P b s ℓ E_in c`. -/
theorem ckksChebBSGS_phase_and_error_le {m b s ℓ : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (hrlk : P.ValidRelinKeys s_key rlk)
    (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + b + s + 1))) (v_in : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {E_in : ℝ}
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + b + s + 1)) s_key) =
      castPoly (q := P.q (ℓ + b + s + 1)) v_in)
    (hx : ∀ j, |x j| ≤ 1)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
      (P.Δ (ℓ + b + s + 1) : ℂ) * (x j : ℂ)‖ ≤ E_in) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (ckksChebBSGS P rlk b s ℓ c ct_x).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v_out ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
          (P.Δ ℓ : ℂ) * ((chebSum c (x j) : ℝ) : ℂ)‖ ≤
          ckksChebBSGSErr P b s ℓ E_in c := by
  have htbl := approxAt_babyTable hrlk hx b (ℓ + s + 1) _
    (approxAt_cast (by omega) ⟨v_in, hph, hE⟩)
  have hg0 := approxAt_dropLevel hrlk.secret_le
    (fun j => abs_eval_T_real_le_one _ (hx j)) (htbl (2 ^ b) le_rfl)
  have hgc := buildGiantChain_ok hrlk b hx s ℓ _ hg0
  exact approxAt_chebBSGSRec hrlk b hx _ _ c hgc
    fun i => htbl i.val i.isLt.le

/-- Slotwise decryption error bound for `ckksChebBSGS` when the unscaled magnitude
`P.Δ ℓ * (∑ i, |c i|) + ckksChebBSGSErr P b s ℓ E_in c` is strictly less than `P.q ℓ / 2`: the
decrypted slot `j` differs from `chebSum c (x j)` by at most
`ckksChebBSGSErr P b s ℓ E_in c / P.Δ ℓ`. (Existence of a slot index `j : Fin (2 ^ m / 2)`
automatically implies `1 ≤ m`.) -/
theorem decrypt_ckksChebBSGS_error_le {m b s ℓ : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (hrlk : P.ValidRelinKeys s_key rlk)
    (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + b + s + 1))) (v_in : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {E_in : ℝ}
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + b + s + 1)) s_key) =
      castPoly (q := P.q (ℓ + b + s + 1)) v_in)
    (hx : ∀ j, |x j| ≤ 1)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
      (P.Δ (ℓ + b + s + 1) : ℂ) * (x j : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ * (∑ i : Fin (2 ^ (b + s)), |c i|) + ckksChebBSGSErr P b s ℓ E_in c <
      (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksChebBSGS P rlk b s ℓ c ct_x) j - ((chebSum c (x j) : ℝ) : ℂ)‖ ≤
      ckksChebBSGSErr P b s ℓ E_in c / P.Δ ℓ := by
  have hm : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    have hj := j.isLt
    subst hm0
    norm_num at hj
  obtain ⟨v_out, hp_out, he_out⟩ :=
    ckksChebBSGS_phase_and_error_le P s_key rlk hrlk c ct_x v_in x hph hx hE
  refine decrypt_approx_error_le (pow_ne_zero m two_ne_zero) (P.Δ_pos ℓ) (castPoly s_key) _ v_out
    (fun j' => ((chebSum c (x j') : ℝ) : ℂ)) hp_out
    (fun i => (abs_coeffs_int_le_of_embedInt hm v_out (fun j' => ?_) i).trans_lt hnowrap) he_out j
  have hpl : ‖(P.Δ ℓ : ℂ) * ((chebSum c (x j') : ℝ) : ℂ)‖ ≤ P.Δ ℓ * (∑ i, |c i|) := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (P.Δ_pos ℓ)]
    exact mul_le_mul_of_nonneg_left (abs_chebSum_le c (hx j')) (P.Δ_pos ℓ).le
  linarith [norm_sub_norm_le (embedInt (pow_ne_zero m two_ne_zero) v_out j')
    ((P.Δ ℓ : ℂ) * ((chebSum c (x j') : ℝ) : ℂ)), he_out j']

/-! ### Bridge to Homomorphic-Sine Modular Reduction -/

/-- Combined real-input scalar `EvalMod` error-budget step discharging `y₀` in
`CKKS.evalMod_realScalar_error_le` from `(decrypt ...).re` of `ckksChebBSGS` on real slot inputs
`u` with `|u i| ≤ 1` (for `0 < q_boot`, pointwise polynomial approximation error at most `ε_approx`
at `u j`, the no-wrap-around budget `hnowrap`, and the double-angle budget `hδ`; `x_c2s : ℝ` is
real-only and any post-Chebyshev or imaginary-part error is absorbed into `ε_eval`). A uniform
approximation bound on `[-1, 1]` for a scaled input `u j = x_c2s / B` instantiates `happrox`
directly. -/
theorem bootstrap_modReduce_of_chebyshev {m b s ℓ : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (hrlk : P.ValidRelinKeys s_key rlk)
    (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + b + s + 1))) (v_in : Negacyclic ℤ (2 ^ m))
    (u : Fin (2 ^ m / 2) → ℝ) {E_in : ℝ}
    (hph : ct_x.phase (castPoly (q := P.q (ℓ + b + s + 1)) s_key) =
      castPoly (q := P.q (ℓ + b + s + 1)) v_in)
    (hu : ∀ i, |u i| ≤ 1)
    (hE : ∀ i, ‖embedInt (pow_ne_zero m two_ne_zero) v_in i -
      (P.Δ (ℓ + b + s + 1) : ℂ) * (u i : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ * (∑ i : Fin (2 ^ (b + s)), |c i|) + ckksChebBSGSErr P b s ℓ E_in c <
      (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2))
    {q_boot msg ε x x_c2s ε_c2s ε_approx ε_eval : ℝ} {k : ℤ} {r : ℕ} {out_eval : ℂ}
    (hq : 0 < q_boot) (hx : x = msg + (k : ℝ) * q_boot) (hmsg : |msg| ≤ ε)
    (hc2s : |x_c2s - x| ≤ ε_c2s)
    (happrox :
      |chebSum c (u j) - Real.cos ((2 * Real.pi * x_c2s / q_boot - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (hδ : r ≠ 0 →
      5 ^ (r - 1) * (ε_approx + ckksChebBSGSErr P b s ℓ E_in c / P.Δ ℓ) ≤ 1 / 2)
    (heval : ‖out_eval - (((q_boot / (2 * Real.pi)) * doubleAngleStep^[r]
      (decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksChebBSGS P rlk b s ℓ c ct_x) j).re : ℝ) : ℂ)‖ ≤ ε_eval) :
    ‖out_eval - (msg : ℂ)‖ ≤
      (2 * Real.pi ^ 2 / (3 * q_boot ^ 2)) * ε ^ 3 +
      (q_boot / (2 * Real.pi)) * (5 ^ r * (ε_approx + ckksChebBSGSErr P b s ℓ E_in c / P.Δ ℓ)) +
      ε_c2s + ε_eval := by
  have hdec := decrypt_ckksChebBSGS_error_le P s_key rlk hrlk c ct_x v_in u hph hu hE hnowrap j
  set y_dec : ℝ := (decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
    (ckksChebBSGS P rlk b s ℓ c ct_x) j).re
  have hre : |y_dec - chebSum c (u j)| ≤ ckksChebBSGSErr P b s ℓ E_in c / P.Δ ℓ := by
    have h1 := Complex.abs_re_le_norm (decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
      (castPoly (q := P.q ℓ) s_key) (ckksChebBSGS P rlk b s ℓ c ct_x) j -
      ((chebSum c (u j) : ℝ) : ℂ))
    simpa only [Complex.sub_re, Complex.ofReal_re, y_dec] using h1.trans hdec
  have htri := abs_sub_le y_dec (chebSum c (u j))
    (Real.cos ((2 * Real.pi * x_c2s / q_boot - Real.pi / 2) / 2 ^ r))
  exact evalMod_realScalar_error_le hq hx hmsg hc2s (by linarith) hδ heval

/-! ### Independent Boundary Witnesses -/

-- Exact degree-3 Chebyshev evaluation and split over `ℤ` (`N = 4`, `c = ![1, -2, 3, -1]` at
-- `x = 3`: `T_0 = 1, T_1 = 3, T_2 = 17, T_3 = 99`, sum `= -53`, quotient `= -3`, remainder `= -2`).
private example :
    let c : Fin 4 → ℤ := ![1, -2, 3, -1]
    chebSum c 3 = -53 ∧ chebSum (chebQuot 2 c) 3 = -3 ∧ chebSum (chebRem 2 c) 3 = -2 := by
  have hT3 : (T ℤ 3).eval 3 = 99 := by norm_num [eval_T_three]
  refine ⟨?_, ?_, ?_⟩
  · simp [chebSum, Fin.sum_univ_four, T_zero, T_one, T_two, hT3]
  · simp [chebSum, chebQuot, Fin.sum_univ_two, T_zero, T_one]
  · simp [chebSum, chebRem, Fin.sum_univ_two, T_zero, T_one]

-- Boundary refutation for `|x| ≤ 1`: `T_2(2) = 7 > 1`.
private example : (1 : ℝ) < (T ℝ 2).eval 2 := by
  rw [T_two]; norm_num

private noncomputable def witnessParams : LeveledParams 2 where
  q k := 2 ^ (40 + 30 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 30
  Δ_pos _ := by positivity
  scale_step k := by
    have hpow : (2 : ℝ) ^ (40 + 30 * (k + 1)) = (2 : ℝ) ^ (40 + 30 * k) * (2 : ℝ) ^ 30 := by
      rw [← pow_add]
      congr 1
    push_cast
    rw [hpow, div_mul_eq_div_div, div_self (by positivity), one_div]
    ring
  b := 10
  ksLen k := 4 + 3 * k
  q_le_gadget k := Nat.pow_le_pow_right (by decide) (by omega)
  kskBound := 1
  secretBound := 1
  freshBound := 4

-- Joint-satisfiability instantiation (not an independent numeric evaluation) with `m = 2` (2
-- slots), `b = 1`, `s = 2` (exercising the giant-step squaring branch of `buildGiantChain` and
-- `giantHeadErr`), `ℓ = 0`, `N = 8`, nonzero ternary secret (`secretBound = 1`), nonzero KSK and
-- fresh noise (`kskBound = 1`, `E_in = 6`), distinct nonzero real slots `u = (1 / 2, -1 / 2)`,
-- degree-7 `c`, `decrypt_ckksChebBSGS_error_le`, and `bootstrap_modReduce_of_chebyshev` (`< 1`).
private example :
    let P := witnessParams
    let s_key : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let e_err : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let a_k (k : ℕ) : Negacyclic (ZMod (P.q k)) (2 ^ 2) := Negacyclic.ofCoeffs ![3, 5, 7, 11]
    let rlk : (k : ℕ) → KeySwitchKey (2 ^ 2) (P.q k) (P.ksLen k) := fun k =>
      ⟨fun j => let s' := castPoly (q := P.q k) s_key
        ⟨a_k k, a_k k * s' + (2 ^ (j.val * P.b) : ZMod (P.q k)) • s' ^ 2 + castPoly e_err⟩⟩
    let u : Fin (2 ^ 2 / 2) → ℝ := fun j => if j.val = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    let ct_x := encrypt (castPoly (q := P.q 4) s_key) (a_k 4)
      (encode (m := 2) (by decide) (P.Δ 4) (fun j => (u j : ℂ))) e_err
    let c : Fin (2 ^ (1 + 2)) → ℝ := fun i =>
      if i.val = 0 ∨ i.val = 7 then (1 / 200 : ℝ) else 0
    let E := ckksChebBSGSErr P 1 2 0 6 c
    let y₀ := (decrypt (pow_ne_zero 2 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) s_key)
      (ckksChebBSGS P rlk 1 2 0 c ct_x) ⟨0, by decide⟩).re
    let out_eval : ℂ := ((4 / (2 * Real.pi)) * doubleAngleStep^[1] y₀ : ℝ)
    P.ValidRelinKeys s_key rlk ∧ E < 2 ^ 15 ∧
      (∀ j : Fin (2 ^ 2 / 2), ‖decrypt (pow_ne_zero 2 two_ne_zero) (P.Δ 0)
          (castPoly (q := P.q 0) s_key) (ckksChebBSGS P rlk 1 2 0 c ct_x) j -
        ((chebSum c (u j) : ℝ) : ℂ)‖ ≤ E / P.Δ 0) ∧
      ‖out_eval - ((-1 : ℝ) : ℂ)‖ < 1 := by
  intro P s_key e_err a_k rlk u ct_x c E y₀ out_eval
  have hs : ∀ i : Fin (2 ^ 2), |s_key.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have he : ∀ i : Fin (2 ^ 2), |e_err.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  let rotk : (k : ℕ) → KeySwitchKey (2 ^ 2) (P.q k) (P.ksLen k) := fun k =>
    ⟨fun j => let s' := castPoly (q := P.q k) s_key
      ⟨a_k k, a_k k * s' + (2 ^ (j.val * P.b) : ZMod (P.q k)) •
        galoisAutomorph 5 odd_five s' + castPoly e_err⟩⟩
  have hkeys : P.ValidKeys s_key rlk rotk :=
    ⟨⟨hs, fun _ => ⟨fun _ => e_err, fun _ => by simp only [rlk, Ciphertext.phase]; ring,
        fun _ => he⟩⟩,
      fun _ => ⟨fun _ => e_err, fun _ => by simp only [rotk, Ciphertext.phase]; ring,
        fun _ => he⟩⟩
  have hE_in : ∀ j : Fin (2 ^ 2 / 2),
      ‖embedInt (pow_ne_zero 2 two_ne_zero)
          (encode (m := 2) (by decide) (P.Δ 4) (fun i => (u i : ℂ)) + e_err) j -
        (P.Δ 4 : ℂ) * (u j : ℂ)‖ ≤ 6 := fun j => by
    rw [map_add, Pi.add_apply, add_sub_right_comm]
    have h1 := norm_embedInt_encode_sub_le (m := 2) (by decide) (P.Δ_pos 4) (fun i => (u i : ℂ)) j
    have h2 := norm_embedInt_le (pow_ne_zero 2 two_ne_zero) e_err (B := 1)
      (fun i => by exact_mod_cast he i) j
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (by norm_num))
  have herr : E < 2 ^ 15 := by
    simp only [E, ckksChebBSGSErr, bsgsRecErr, linCombErr, babyTableErr, giantHeadErr, dropErr,
      mulRescaleErr, rescaleNoise, chebQuot, chebRem, P, witnessParams, c,
      Finset.sum_fin_eq_sum_range, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat]
    norm_num
  have hc : ∑ i : Fin (2 ^ (1 + 2)), |c i| = 1 / 100 := by
    simp only [c, Finset.sum_fin_eq_sum_range, Nat.reduceAdd, Nat.reducePow, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num
  have hnowrap : P.Δ 0 * (∑ i : Fin (2 ^ (1 + 2)), |c i|) + E < (P.q 0 : ℝ) / 2 := by
    rw [hc]
    simp only [P, witnessParams, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have hu : ∀ j : Fin (2 ^ 2 / 2), |u j| ≤ 1 := fun j => by
    simp only [u]
    split_ifs <;> norm_num
  have happrox : |chebSum c (u ⟨0, by decide⟩) -
      Real.cos ((2 * Real.pi * 3 / 4 - Real.pi / 2) / 2 ^ 1)| ≤ 1 / 100 := by
    rw [show (2 * Real.pi * 3 / 4 - Real.pi / 2) / 2 ^ 1 = Real.pi / 2 by ring,
      Real.cos_pi_div_two, sub_zero, ← hc]
    exact abs_chebSum_le c (hu ⟨0, by decide⟩)
  have hδ : (1 : ℕ) ≠ 0 → 5 ^ (1 - 1) * ((1 / 100 : ℝ) + E / P.Δ 0) ≤ 1 / 2 := fun _ => by
    simp only [P, witnessParams]
    linarith
  have hboot := bootstrap_modReduce_of_chebyshev P s_key rlk hkeys.toValidRelinKeys c ct_x _ u
    (phase_encrypt _ _ _ _) hu hE_in hnowrap ⟨0, by decide⟩ (q_boot := 4) (msg := -1) (ε := 1)
    (x := 3) (x_c2s := 3) (ε_c2s := 0) (ε_approx := 1 / 100) (ε_eval := 0) (k := 1) (r := 1)
    (out_eval := out_eval) (by norm_num) (by norm_num) (by norm_num) (by norm_num) happrox hδ
    (by simp [out_eval, y₀])
  refine ⟨hkeys.toValidRelinKeys, herr, decrypt_ckksChebBSGS_error_le P s_key rlk
    hkeys.toValidRelinKeys c ct_x _ u (phase_encrypt _ _ _ _) hu hE_in hnowrap, hboot.trans_lt ?_⟩
  have hfrac : (4 : ℝ) / (2 * Real.pi) < 2 / 3 :=
    (div_lt_iff₀ (by linarith [Real.pi_gt_three])).mpr (by linarith [Real.pi_gt_three])
  have hdiv : ckksChebBSGSErr P 1 2 0 6 c / P.Δ 0 < 1 / 100 := by
    have : E / witnessParams.Δ 0 < 1 / 100 := by simp only [witnessParams]; linarith
    exact this
  nlinarith [Real.pi_gt_three, Real.pi_lt_four, show 0 < (4 : ℝ) / (2 * Real.pi) by positivity]

end Cslib.Crypto.RLWE.CKKS
