/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.Lattice.GIVP
public import CslibFrontier.Crypto.Computational.Lattice.MR07Shorten
public import CslibFrontier.Crypto.Computational.SIS.Basic
public import CslibFrontier.Crypto.Computational.SIS.Ell2
public import CslibFrontier.Crypto.Computational.SIS.MR07Core
public import CslibFrontier.Crypto.Computational.SIS.MR07Reduction.IncGDD
public import CslibFrontier.Crypto.Computational.SIS.MR07Reduction.Shorten
public import CslibFrontier.Foundations.Data.Matrix.RowTable
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.ToReal

/-!
# Strict-PPT `GIVP` Reduction from `ℓ₂`-SIS (Micciancio–Regev Finite-Parameter Step)

This module assembles the full finite-parameter strict probabilistic polynomial-time (`IsPPTOn`)
basis-shortening reduction from worst-case `GIVP^{η_ε}_{8 β √n}` on full-rank integer lattice
bases to average-case `ℓ₂`-SIS, providing the finite-parameter reduction step toward
`[MicciancioRegev2007]` Theorem 5.9, Lemma 5.10, and Corollary 5.13 (see tracking issue #6861 for
the asymptotic worst-case hardness endpoints).

Re-exports `CslibFrontier.Crypto.Computational.SIS.MR07Reduction.Shorten` and
`CslibFrontier.Crypto.Computational.SIS.MR07Reduction.IncGDD`.

## Main definitions

* `Cslib.Crypto.SIS.MR07.GIVPInput`, `GIVPInput.enc`: structured input `(secParam, basisB)` and
  framing encoding for worst-case lattice basis solvers.
* `Cslib.Crypto.SIS.MR07.mr07ErrBits`, `mr07Prec`, `mr07MaxTrials`, `mr07AmpTrials`, `mr07Eps`:
  explicit unary/real error-budget schedules parameterized by `(n, m, β, κ, c, R)`.
* `Cslib.Crypto.SIS.MR07.mr07GIVPReduction`:
  guarded strict-PPT basis-shortening loop (`OracleComp.iterate`) composing
  `ratOrthoTargetIntTable`, `mr07IncGDDReduction`, and `guardedUpdateIntTable`.

## Main results

* `Cslib.Crypto.SIS.MR07.computableInPolyTime_mr07GIVPSchedules`: polynomial-time computability of
  all five unary parameter schedules from `GIVPInput.enc`.
* `Cslib.Crypto.SIS.MR07.mr07_hprec_ok`, `mr07_singleCall_eta_le`, `mr07_singleCall_succProb_ge`,
  `mr07_amp_round_failure_le`, `mr07_total_succProb_ge`: closed quantitative error-budget and
  amplification inequalities.
* `Cslib.Crypto.SIS.MR07.isPPTOn_mr07GIVPReduction`: unconditional strict-PPT certificate via
  `IsPPTOn.iterateWith_spec` with the disjunctive malformed-input and bounded-column-norm invariant.
* `Cslib.Crypto.SIS.MR07.mr07GIVPReduction_succProb_ge`: finite-parameter `GIVP` success
  probability lower bound `≥ 1 - (1 / 4) * 2 ^ (-κ)` (step toward `[MicciancioRegev2007]`
  Lemma 5.10 and Corollary 5.13).
-/

public section

namespace Cslib.Crypto.SIS.MR07

open Cslib Cslib.Crypto Cslib.Crypto.SIS Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Turing.MultiTapeTM ProbabilityTheory ZLattice
open scoped IntTable IncGDDInput BigOperators ENNReal NNReal RealInnerProductSpace _root_.Matrix

attribute [local irreducible] encRat encIntBin encNat IntTable.enc IncGDDInput.enc

/-! ### 1. `GIVPInput` & Explicit Error-Budget Schedules -/

/-- Input to the strict-PPT `GIVP` reduction (finite step toward `[MicciancioRegev2007]`
Lemma 5.10 and Corollary 5.13): unary security parameter `secParam` and row-major full-rank
integer lattice basis `basisB`. -/
structure GIVPInput where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Row-major integer basis matrix whose columns generate `intLattice B`. -/
  basisB : IntTable
  deriving DecidableEq, Repr

namespace GIVPInput

/-- Framing encoding of `GIVPInput`. -/
enc_structure enc : GIVPInput where
  secParam : encUnary,
  basisB : IntTable.enc

end GIVPInput

attribute [local irreducible] GIVPInput.enc
open scoped GIVPInput

/-- Unary error-bit parameter `L_err = ⌈log₂(48 m² n β (κ + 1)^c + 1)⌉ + 2` used for both
`tail` and `extraBits`. -/
@[expose] def mr07ErrBits (n m β κ c : ℕ) : ℕ :=
  Nat.clog 2 (48 * m ^ 2 * n * β * (κ + 1) ^ c + 1) + 2

/-- Unary dyadic acceptance-coin precision `prec` passed to `sampleGridGaussian`. -/
def mr07Prec (n m β κ c : ℕ) : ℕ :=
  let tail := mr07ErrBits n m β κ c
  Nat.clog 2 (48 * m ^ 2 * n * β * (κ + 1) ^ c * (8 * tail + 24) + 1) + 4

/-- Unary rejection-trial cap `maxTrials = 16 * (2 * tail + 6) * tail` for `sampleGridGaussian`. -/
def mr07MaxTrials (n m β κ c : ℕ) : ℕ :=
  let tail := mr07ErrBits n m β κ c
  16 * (2 * tail + 6) * tail

/-- Unary amplification trial count `T_amp` per shortening round. -/
def mr07AmpTrials (m β κ c R : ℕ) : ℕ :=
  12 * (2 * β * m) * (κ + 1) ^ c * (κ + Nat.clog 2 (R + 1) + 2)

/-- Target smoothing-parameter accuracy `ε = 1 / (400 β m² (κ + 1)^c)` for `mr07GIVPReduction`. -/
@[expose] noncomputable def mr07Eps (m β κ c : ℕ) : ℝ :=
  1 / (400 * (β : ℝ) * (m : ℝ) ^ 2 * ((κ + 1 : ℝ) ^ c))

/-- `mr07Eps m β κ c` is strictly positive whenever `1 ≤ m` and `1 ≤ β`. -/
theorem mr07Eps_pos {m β : ℕ} (κ c : ℕ) (hm : 1 ≤ m) (hβ : 1 ≤ β) :
    0 < mr07Eps m β κ c := by
  unfold mr07Eps
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hβR : (0 : ℝ) < β := Nat.cast_pos.mpr hβ
  positivity

/-- Polynomial-time computability of all five unary schedules (`R`, `L_err`, `prec`, `maxTrials`,
`T_amp`) from `GIVPInput.enc` under `MR07ParamPolyTime P`. -/
theorem computableInPolyTime_mr07GIVPSchedules {P : SISParams} (hP : MR07ParamPolyTime P) (c : ℕ) :
    let R := fun inp : GIVPInput =>
      MR07Shorten.shortenRoundBound (P.n inp.secParam) (intTableMaxColSqNorm inp.basisB)
    let Lerr := fun inp : GIVPInput =>
      mr07ErrBits (P.n inp.secParam) (P.m inp.secParam) (P.β inp.secParam) inp.secParam c
    let prec := fun inp : GIVPInput =>
      mr07Prec (P.n inp.secParam) (P.m inp.secParam) (P.β inp.secParam) inp.secParam c
    let maxTrials := fun inp : GIVPInput =>
      mr07MaxTrials (P.n inp.secParam) (P.m inp.secParam) (P.β inp.secParam) inp.secParam c
    let Tamp := fun inp : GIVPInput =>
      mr07AmpTrials (P.m inp.secParam) (P.β inp.secParam) inp.secParam c (R inp)
    ComputableInPolyTime R GIVPInput.enc encUnary ∧
    ComputableInPolyTime Lerr GIVPInput.enc encUnary ∧
    ComputableInPolyTime prec GIVPInput.enc encUnary ∧
    ComputableInPolyTime maxTrials GIVPInput.enc encUnary ∧
    ComputableInPolyTime Tamp GIVPInput.enc encUnary := by
  open ComputableInPolyTime in
  have hsec := GIVPInput.enc_secParam_polyTime (id' (encIn := GIVPInput.enc))
  have hn := hP.hn.comp hsec
  have hm := hP.hm.comp hsec
  have hβ := hP.hβ.comp hsec
  have hR := computableInPolyTime_shortenRoundBound.comp
    (hn.prod (computableInPolyTime_intTableMaxColSqNorm.comp
      (GIVPInput.enc_basisB_polyTime (id' (encIn := GIVPInput.enc)))))
  have hκcU := (unary_pow c).comp (unary_add' hsec (const 1))
  have hW := binary_mul' (binary_mul' (binary_mul'
    (binary_mul' (const 48) (unary_to_binary.comp ((unary_pow 2).comp hm)))
    (unary_to_binary.comp hn)) (unary_to_binary.comp hβ)) (unary_to_binary.comp hκcU)
  have hLerr := unary_add' (binary_clog_two.comp (binary_add' hW (const 1))) (const 2)
  exact ⟨hR, hLerr,
    unary_add' (binary_clog_two.comp (binary_add'
      (binary_mul' hW (unary_to_binary.comp (unary_add' (unary_mul' (const 8) hLerr) (const 24))))
      (const 1))) (const 4),
    unary_mul' (unary_mul' (const 16) (unary_add' (unary_mul' (const 2) hLerr) (const 6))) hLerr,
    unary_mul' (unary_mul' (unary_mul' (const 12) (unary_mul' (unary_mul' (const 2) hβ) hm)) hκcU)
      (unary_add'
        (unary_add' hsec (binary_clog_two.comp (unary_to_binary.comp (unary_add' hR (const 1)))))
        (const 2))⟩

/-! ### 2. Closed Quantitative Error-Budget & Amplification Bounds -/

/-- Exact dyadic-precision side condition `8 * (2 * tail + 6) ≤ 2 ^ prec` for
`closeTo_eval_singleIncGDDCall_idealIncGDDStep`. -/
theorem mr07_hprec_ok {n m β : ℕ} (κ c : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hβ : 1 ≤ β) :
    8 * (2 * mr07ErrBits n m β κ c + 6) ≤ 2 ^ mr07Prec n m β κ c :=
  sampleGridGaussian_hprec_ok (W := 48 * m ^ 2 * n * β * (κ + 1) ^ c)
    (Nat.succ_le_of_lt (by positivity))

/-- Complete 5-term `CloseTo` error bound for one `singleIncGDDCall`:
`mr07SingleCallErr ≤ 6 / (96 K) = 1 / (16 K) ≤ 1 / (12 K)` where `K = 2 β m (κ + 1)^c`. -/
theorem mr07_singleCall_eta_le {n m β : ℕ} (κ c : ℕ)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hβ : 1 ≤ β) :
    let L := mr07ErrBits n m β κ c
    let prec := mr07Prec n m β κ c
    let maxTrials := mr07MaxTrials n m β κ c
    let ε := mr07Eps m β κ c
    let K : ℝ := 2 * (β : ℝ) * (m : ℝ) * ((κ + 1 : ℝ) ^ c)
    mr07SingleCallErr n m L prec maxTrials L ε ≤ 1 / (12 * K) := by
  intro L prec maxTrials ε K
  unfold mr07SingleCallErr
  set W : ℕ := 48 * m ^ 2 * n * β * (κ + 1) ^ c
  have hW : 1 ≤ W := Nat.succ_le_of_lt (by positivity)
  have hKpos : 0 < K := by positivity
  have hW_eq : (W : ℝ) = 24 * (m : ℝ) * (n : ℝ) * K := by
    dsimp only [W, K]
    push_cast
    ring
  have hmn_div_2L : (m : ℝ) * (n : ℝ) / (2 : ℝ) ^ L ≤ 1 / (96 * K) := by
    have hden : 4 * (W : ℝ) ≤ (2 : ℝ) ^ L := by
      exact_mod_cast (show 4 * W ≤ 2 ^ L by
        dsimp only [L, mr07ErrBits, W]
        rw [pow_add, mul_comm 4]
        exact Nat.mul_le_mul_right 4 ((Nat.le_succ W).trans (Nat.le_pow_clog (by decide) (W + 1))))
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      show (m : ℝ) * (n : ℝ) * (96 * K) = 4 * (W : ℝ) by rw [hW_eq]; ring]
    exact hden
  have ht1 : 2 * (2 : ℝ) ^ (-(L : ℤ)) ≤ 2 / (96 * K) := by
    have hmn1 : (1 : ℝ) ≤ (m : ℝ) * (n : ℝ) := by exact_mod_cast Nat.mul_le_mul hm hn
    rw [zpow_neg, zpow_natCast, ← one_div]
    exact (mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hmn1 (by positivity)).trans hmn_div_2L) two_pos.le).trans_eq
      (mul_one_div 2 _)
  have hε_le : ε ≤ 1 / 400 := one_div_le_one_div_of_le (by norm_num) <| by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul hβ (Nat.one_le_pow 2 m hm))
      (Nat.one_le_pow c (κ + 1) (Nat.succ_pos κ))
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
      mul_assoc] using Nat.cast_le (α := ℝ).mpr (Nat.le_mul_of_pos_right 400 h1)
  have hmid := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sampleGridGaussian_threeTermErr_le hW hε_le) (Nat.cast_nonneg n))
      (Nat.cast_nonneg m)).trans_eq (show _ = 3 / (96 * K) by
    rw [hW_eq, ← mul_assoc, mul_div_assoc',
      show 4 * (24 * (m : ℝ) * (n : ℝ) * K) = ((m : ℝ) * (n : ℝ)) * (96 * K) by ring]
    exact mul_div_mul_left 3 (96 * K) (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (Nat.cast_ne_zero.mpr (by omega))))
  refine (add_le_add (add_le_add ht1 hmid)
    (by simpa only [mul_div_assoc'] using hmn_div_2L)).trans ?_
  rw [← add_div, ← add_div, show (2 : ℝ) + 3 + 1 = 6 by norm_num,
    show 96 * K = 6 * (16 * K) by ring, div_mul_eq_div_div, div_self (by norm_num)]
  exact one_div_le_one_div_of_le (by positivity) (by linarith only [hKpos])

/-- Single-call success probability lower bound: when `1 / (κ + 1)^c ≤ adv` and
`η ≤ 1 / (12 K)`, `mr07Eps` satisfies the `MR07Core` threshold and the single-call success
probability is at least `1 / (12 * (2 * β * m) * (κ + 1)^c)`. -/
theorem mr07_singleCall_succProb_ge {m β : ℕ} (κ c : ℕ)
    (hm : 1 ≤ m) (hβ : 1 ≤ β) {adv η : ℝ}
    (hadv : 1 / ((κ + 1 : ℝ) ^ c) ≤ adv)
    (hη : η ≤ 1 / (12 * (2 * (β : ℝ) * (m : ℝ) * ((κ + 1 : ℝ) ^ c)))) :
    let ε := mr07Eps m β κ c
    ε ≤ 1 / (400 * max 1 (Real.sqrt m)) ∧
    1 / (12 * (2 * (β : ℝ) * (m : ℝ)) * ((κ + 1 : ℝ) ^ c)) ≤
      (1 / 3 : ℝ) * (adv / (2 * (β : ℝ) * (m : ℝ)) - (m : ℝ) * ε / (2 * (1 - ε))) - η := by
  intro ε
  have hκc : (1 : ℝ) ≤ ((κ + 1 : ℝ) ^ c) := one_le_pow₀ (by linarith)
  set K : ℝ := 2 * (β : ℝ) * (m : ℝ) * ((κ + 1 : ℝ) ^ c)
  have hKpos : 0 < K := by positivity
  have hbm1 : (1 : ℝ) ≤ (β : ℝ) * (m : ℝ) ^ 2 := by
    exact_mod_cast Nat.mul_le_mul hβ (Nat.one_le_pow 2 m hm)
  have hbm : (m : ℝ) ≤ (β : ℝ) * (m : ℝ) ^ 2 := by
    exact_mod_cast (sq m ▸ Nat.le_mul_self m).trans (Nat.le_mul_of_pos_left (m ^ 2) hβ)
  have hsqrt_le_m : Real.sqrt (m : ℝ) ≤ (m : ℝ) :=
    (Real.sqrt_le_sqrt (show (m : ℝ) ≤ (m : ℝ) ^ 2 by
      exact_mod_cast (sq m).symm ▸ Nat.le_mul_self m)).trans_eq (Real.sqrt_sq (Nat.cast_nonneg m))
  have h1 := one_le_mul_of_one_le_of_one_le hbm1 hκc
  refine ⟨one_div_le_one_div_of_le (by positivity)
    ((mul_le_mul_of_nonneg_left (max_le h1 (hsqrt_le_m.trans
      (hbm.trans (le_mul_of_one_le_right (by positivity) hκc))))
      (by norm_num)).trans_eq (by ring)), ?_⟩
  have hε_le_half : ε ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
  have hmeps_eq : (m : ℝ) * ε = 1 / (200 * K) := by
    dsimp only [ε, mr07Eps, K]
    rw [mul_one_div, show 400 * (β : ℝ) * (m : ℝ) ^ 2 * ((κ + 1 : ℝ) ^ c) =
      (m : ℝ) * (200 * (2 * (β : ℝ) * (m : ℝ) * ((κ + 1 : ℝ) ^ c))) by ring,
      ← mul_one (m : ℝ), mul_assoc, one_mul, mul_div_mul_left 1 _ (Nat.cast_ne_zero.mpr (by omega))]
  have hmeps_le : (m : ℝ) * ε / (2 * (1 - ε)) ≤ 1 / (200 * K) :=
    (div_le_self (hmeps_eq.symm ▸ (by positivity)) (by linarith)).trans_eq hmeps_eq
  have hadv_div : 1 / K ≤ adv / (2 * (β : ℝ) * (m : ℝ)) :=
    (div_le_div_of_nonneg_right hadv (by positivity)).trans_eq'
      (by dsimp only [K]; rw [div_div, mul_comm])
  have hcomb : 1 / (12 * K) ≤ (1 / 3 : ℝ) * (1 / K - 1 / (200 * K)) - 1 / (12 * K) := by
    rw [show (1 / 3 : ℝ) * (1 / K - 1 / (200 * K)) - 1 / (12 * K) =
      ((1 / 3 : ℝ) * (1 - 1 / 200) - 1 / 12) * (1 / K) by ring,
      show 1 / (12 * K) = (1 / 12 : ℝ) * (1 / K) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [show 1 / (12 * (2 * (β : ℝ) * (m : ℝ)) * ((κ + 1 : ℝ) ^ c)) = 1 / (12 * K) by
    dsimp only [K]
    ring_nf]
  linarith [hadv_div, hmeps_le, hη, hcomb]

/-- Per-round failure bound after `mr07AmpTrials m β κ c R` independent trials. -/
theorem mr07_amp_round_failure_le {m β : ℕ} (κ c R : ℕ)
    (hm : 1 ≤ m) (hβ : 1 ≤ β) {p : ℝ}
    (hp_ge : 1 / (12 * (2 * (β : ℝ) * (m : ℝ)) * ((κ + 1 : ℝ) ^ c)) ≤ p) (hp_le1 : p ≤ 1) :
    (1 - p) ^ (mr07AmpTrials m β κ c R) ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-(κ : ℤ)) / ((R : ℝ) + 1) := by
  set P : ℝ := 12 * (2 * (β : ℝ) * (m : ℝ)) * ((κ + 1 : ℝ) ^ c)
  set E : ℕ := κ + Nat.clog 2 (R + 1) + 2
  have hpow : (1 - p) ^ (mr07AmpTrials m β κ c R) ≤ 1 / (2 : ℝ) ^ E :=
    (Real.one_sub_pow_le_exp hp_le1 <| by
      rw [show (mr07AmpTrials m β κ c R : ℝ) = P * E by
          dsimp only [mr07AmpTrials, P, E]
          push_cast
          ring,
        mul_right_comm]
      exact le_mul_of_one_le_left (Nat.cast_nonneg E)
        ((div_le_iff₀' (by positivity)).mp (by simpa only [one_div] using hp_ge))).trans
      ((Real.exp_le_half_pow E le_rfl).trans_eq (one_div_pow 2 E))
  have hclog : ((R : ℝ) + 1) ≤ (2 : ℝ) ^ Nat.clog 2 (R + 1) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (R + 1)
  refine (hpow.trans_eq (show 1 / (2 : ℝ) ^ E =
      1 / (4 * (2 : ℝ) ^ κ * (2 : ℝ) ^ Nat.clog 2 (R + 1)) by
    dsimp only [E]
    rw [pow_add, pow_add]
    ring)).trans <|
    (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hclog (by positivity))).trans_eq ?_
  rw [zpow_neg, zpow_natCast, one_div, one_div, div_eq_mul_inv, mul_inv, mul_inv]

/-- Union bound over `R` shortening rounds yields total success probability
`≥ 1 - (1 / 4) * 2 ^ (-κ) ≥ 1 / 2` for every `κ : ℕ`. -/
theorem mr07_total_succProb_ge (κ R : ℕ) {roundFail : ℝ}
    (hfail : roundFail ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(κ : ℤ)) / ((R : ℝ) + 1)) :
    (1 / 2 : ℝ) ≤ 1 - (R : ℝ) * roundFail ∧
    1 - (1 / 4 : ℝ) * (2 : ℝ) ^ (-(κ : ℤ)) ≤ 1 - (R : ℝ) * roundFail := by
  have hR_le : (R : ℝ) / ((R : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hprod : (R : ℝ) * roundFail ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(κ : ℤ)) := by
    calc (R : ℝ) * roundFail
        ≤ (R : ℝ) * ((1 / 4 : ℝ) * (2 : ℝ) ^ (-(κ : ℤ)) / ((R : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hfail (Nat.cast_nonneg R)
      _ = (1 / 4 : ℝ) * (2 : ℝ) ^ (-(κ : ℤ)) * ((R : ℝ) / ((R : ℝ) + 1)) := by ring
      _ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(κ : ℤ)) * 1 :=
          mul_le_mul_of_nonneg_left hR_le (by positivity)
      _ = (1 / 4 : ℝ) * (2 : ℝ) ^ (-(κ : ℤ)) := mul_one _
  have h2inv : (2 : ℝ) ^ (-(κ : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  constructor <;> linarith

/-! ### 3. Guarded Strict-PPT Shortening Reduction (`mr07GIVPReduction`) -/

private def mr07ShortenIncInput (P : SISParams) (c : ℕ) (inp : GIVPInput) (T : IntTable) :
    IncGDDInput :=
  let κ := inp.secParam
  let n := P.n κ
  let m := P.m κ
  let β := P.β κ
  let R := MR07Shorten.shortenRoundBound n (intTableMaxColSqNorm inp.basisB)
  let L := mr07ErrBits n m β κ c
  ⟨κ, inp.basisB, T, ratOrthoTargetIntTable T,
    ((intTableColSqNorm T (intTableMaxSqNormIdx T) : ℕ) : ℚ) / 64,
    mr07AmpTrials m β κ c R, L, mr07Prec n m β κ c, mr07MaxTrials n m β κ c, L⟩

/-- One guarded basis-shortening round of `mr07GIVPReduction`: computes the rational orthogonal
target `ratOrthoTargetIntTable T`, calls `mr07IncGDDReduction`, and applies
`guardedUpdateIntTable`. -/
private noncomputable def mr07GIVPShortenStep (P : SISParams) (c : ℕ) (F : P.Solver)
    (inp : GIVPInput) (T : IntTable) : ProbComp IntTable := do
  let u ← mr07IncGDDReduction P F (mr07ShortenIncInput P c inp T)
  pure (guardedUpdateIntTable (P.n inp.secParam) T (intTableMaxSqNormIdx T) u)

/-- Guarded strict-PPT basis-shortening reduction solving `GIVP` via `OracleComp.iterate`
(finite-parameter reduction step toward `[MicciancioRegev2007]` Lemma 5.10 and Corollary 5.13). -/
noncomputable def mr07GIVPReduction (P : SISParams) (c : ℕ) (F : P.Solver) (inp : GIVPInput) :
    ProbComp IntTable :=
  let R := MR07Shorten.shortenRoundBound (P.n inp.secParam) (intTableMaxColSqNorm inp.basisB)
  OracleComp.iterate R (mr07GIVPShortenStep P c F inp) inp.basisB

private theorem isPPTOn_mr07GIVPShortenStep {P : SISParams} (hP : MR07ParamPolyTime P) (c : ℕ)
    {F : P.Solver} (hF : F.IsPPT) :
    IsPPTOn (encProd GIVPInput.enc IntTable.enc) IntTable.enc
      (fun p => mr07GIVPShortenStep P c F p.1 p.2) := by
  open ComputableInPolyTime in
  obtain ⟨_, hL, hPrec, hMaxT, hTamp⟩ := computableInPolyTime_mr07GIVPSchedules hP c
  let encGI := encProd GIVPInput.enc IntTable.enc
  have hp1 := fst GIVPInput.enc IntTable.enc
  have hp2 := snd GIVPInput.enc IntTable.enc
  have hT := hp2.comp (fst encGI (encList encIntBin))
  exact ((isPPTOn_mr07IncGDDReduction hP hF).preprocess <|
    IncGDDInput.enc_mk_polyTime (GIVPInput.enc_secParam_polyTime hp1)
      (GIVPInput.enc_basisB_polyTime hp1) hp2 (computableInPolyTime_ratOrthoTargetIntTable.comp hp2)
      (rat_div' (rat_natCast.comp (computableInPolyTime_intTableColSqNorm.comp
        (hp2.prod (computableInPolyTime_intTableMaxSqNormIdx.comp hp2)))) (const 64))
      (hTamp.comp hp1) (hL.comp hp1) (hPrec.comp hp1) (hMaxT.comp hp1) (hL.comp hp1)).bind_with
    (computableInPolyTime_guardedUpdateIntTable.comp <|
      ((hP.hn.comp
        (GIVPInput.enc_secParam_polyTime (hp1.comp (fst encGI (encList encIntBin))))).prod hT).prod
        ((computableInPolyTime_intTableMaxSqNormIdx.comp hT).prod
          (snd encGI (encList encIntBin)))).isPPTOn

/-- Unconditional strict-PPT certificate for `mr07GIVPReduction` via `IsPPTOn.iterateWith_spec`,
handling all inputs (including malformed `inp.basisB`) with the cubic encoding-length bound
`14 * ((GIVPInput.enc inp).length + 1) ^ 3`. -/
theorem isPPTOn_mr07GIVPReduction {P : SISParams} (hP : MR07ParamPolyTime P) (c : ℕ)
    {F : P.Solver} (hF : F.IsPPT) :
    IsPPTOn GIVPInput.enc IntTable.enc (mr07GIVPReduction P c F) := by
  obtain ⟨hR, _, _, _, _⟩ := computableInPolyTime_mr07GIVPSchedules hP c
  let inv : GIVPInput → ℕ → IntTable → Prop := fun inp _ T =>
    T = inp.basisB ∨
      (T.numRows = P.n inp.secParam ∧ T.numCols = P.n inp.secParam ∧ T.WellFormed ∧
       inp.basisB.numRows = P.n inp.secParam ∧ inp.basisB.numCols = P.n inp.secParam ∧
       inp.basisB.WellFormed ∧
       ∀ j < P.n inp.secParam, intTableColSqNorm T j ≤ intTableMaxColSqNorm inp.basisB)
  have hB_le (inp : GIVPInput) : (IntTable.enc inp.basisB).length ≤ (GIVPInput.enc inp).length := by
    rw [GIVPInput.enc_apply, length_encProd]
    dsimp only
    omega
  refine (IsPPTOn.iterateWith_spec (input := GIVPInput.enc) (stateEncoding := IntTable.enc)
    (count := fun inp =>
      MR07Shorten.shortenRoundBound (P.n inp.secParam) (intTableMaxColSqNorm inp.basisB))
    (initial := GIVPInput.basisB) (step := mr07GIVPShortenStep P c F)
    (invariant := inv) (size := fun inp => 14 * ((GIVPInput.enc inp).length + 1) ^ 3)
    (hcount := hR) (hinitial := GIVPInput.enc_basisB_polyTime ComputableInPolyTime.id')
    (hstep := isPPTOn_mr07GIVPShortenStep hP c hF) (hbase := fun _ => Or.inl rfl)
    (hpreserve := fun inp _ T _ hT T' hT' => by
      rw [mr07GIVPShortenStep, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hT'
      obtain ⟨u, _, hT'⟩ := hT'
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hT'
      obtain ⟨hbad, hgood⟩ :=
        hT' ▸ guardedUpdateIntTable_invariants (P.n inp.secParam) T (intTableMaxSqNormIdx T) u
      rcases hT with rfl | ⟨hTr, hTc, hTwf, hBr, hBc, hBwf, hnorm⟩
      · by_cases hwfB : inp.basisB.numRows = P.n inp.secParam ∧
            inp.basisB.numCols = P.n inp.secParam ∧ inp.basisB.WellFormed
        · obtain ⟨hTr', hTc', hTwf', hnorm'⟩ := hgood hwfB
          exact Or.inr ⟨hTr', hTc', hTwf', hwfB.1, hwfB.2.1, hwfB.2.2, hnorm'⟩
        · exact Or.inl (hbad hwfB)
      · obtain ⟨hTr', hTc', hTwf', hnorm'⟩ := hgood ⟨hTr, hTc, hTwf⟩
        exact Or.inr ⟨hTr', hTc', hTwf', hBr, hBc, hBwf, fun j hj =>
          (hnorm' j hj).trans (intTableMaxColSqNorm_le T fun k hk => hnorm k (hTc ▸ hk))⟩)
    (hsize := PolyBounded.of_forall_le 14 3 fun _ => le_rfl)
    (hbound := fun inp _ T _ hT => by
      rcases hT with rfl | ⟨hTr, hTc, hTwf, hBr, hBc, _, hnorm⟩
      · have h1 := hB_le inp
        have hle : (GIVPInput.enc inp).length ≤ ((GIVPInput.enc inp).length + 1) ^ 3 :=
          (Nat.le_succ _).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
        omega
      · exact (length_intTableEnc_le_of_colSqNorm_le hBr hBc hTr hTc hTwf hnorm).trans
          (Nat.mul_le_mul_left 14 (Nat.pow_le_pow_left (Nat.add_le_add_right (hB_le inp) 1) 3)))).1

/-! ### 4. Quantitative `GIVP` Success Probability Theorem (`mr07GIVPReduction_succProb_ge`) -/

/-- Loop invariant of `mr07GIVPReduction`: `T` is a well-formed `n × n` table whose columns are
linearly independent vectors of `intLattice B`. -/
private abbrev ShortenGood {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) (T : IntTable) :
    Prop :=
  T.numRows = n ∧ T.numCols = n ∧ T.WellFormed ∧
    LinearIndependent ℝ (intColCast B (Matrix.of fun i j : Fin n => T.entry i.val j.val) hB) ∧
    ∀ j, intColCast B (Matrix.of fun i j : Fin n => T.entry i.val j.val) hB j ∈ intLattice B

/-- A table satisfying `ShortenGood` is the table of its entry matrix, which is a nonsingular basis
of a sublattice of `intLattice B`. -/
private lemma ShortenGood.props {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} {hB : B.det ≠ 0}
    {T : IntTable} (hT : ShortenGood B hB T) :
    let TMat : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => T.entry i.val j.val
    T = RowTable.ofMatrix TMat ∧ LinearIndependent ℝ (intCol TMat) ∧ TMat.det ≠ 0 ∧
      intLattice TMat ≤ intLattice B := by
  obtain ⟨hr, hc, hwf, hli, hmem⟩ := hT
  have hli_col := (linearIndependent_equiv (finCongr (finrank_intLattice hB))).mp hli
  refine ⟨intTable_eq_ofMatrix_of_wellFormed T hr hc hwf, hli_col,
    (linearIndependent_intCol_iff_det_ne_zero _).mp hli_col, Submodule.span_le.mpr ?_⟩
  rintro _ ⟨j, rfl⟩
  simpa [intColCast] using hmem (Fin.cast (finrank_intLattice hB).symm j)

/-- `ratOrthoTargetIntTable_spec` for any positive dimension `n`, with the selected column
`iStar` as a witness. -/
private lemma ratOrthoTargetIntTable_spec_of_pos {n : ℕ} (T : IntTable)
    (hr : T.numRows = n) (hc : T.numCols = n) (hn : 0 < n)
    (hli : LinearIndependent ℝ
      (intCol (Matrix.of fun i j : Fin n => T.entry i.val j.val))) :
    let TMat : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => T.entry i.val j.val
    let tE := MR07Shorten.toEuclidean
      (fun k : Fin n => (ratOrthoTargetIntTable T).getD k.val 0)
    ∃ iStar : Fin n, intTableMaxSqNormIdx T = iStar.val ∧
    ‖intCol TMat iStar‖ = ‖intCol TMat‖ ∧
    (∀ j, j ≠ iStar → ⟪tE, intCol TMat j⟫ = 0) ∧
    (1 / 2 : ℝ) * ‖intCol TMat‖ < ‖tE‖ ∧
    ‖tE‖ ≤ (9 / 16 : ℝ) * ‖intCol TMat‖ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨_, ratOrthoTargetIntTable_spec T hr hc hli⟩

private lemma mr07GIVPShortenStep_drop_failure_le
    (P : SISParams) (c : ℕ) (F : P.Solver) (κ : ℕ)
    (hn : 1 ≤ P.n κ) (hm : 1 ≤ P.m κ) (hβ : 1 ≤ P.β κ)
    (hq : 8 * (P.n κ : ℝ) * Real.sqrt (P.m κ) * (P.β κ : ℝ) ≤ (P.q κ : ℝ))
    (hadv : 1 / ((κ + 1 : ℝ) ^ c) ≤ (sisEll2Advantage (P.q κ) (P.β κ : ℝ) (F κ) : ℝ))
    (B : Matrix (Fin (P.n κ)) (Fin (P.n κ)) ℤ) (hB : B.det ≠ 0)
    (T : IntTable) (hT : ShortenGood B hB T)
    (hnotGIVP : ¬ GIVP.IsSolution
      (fun L => ZLattice.smoothingParameter L (mr07Eps (P.m κ) (P.β κ) κ c))
      (8 * ((P.β κ : ℝ) * Real.sqrt (P.n κ))) (intLattice B)
      (intColCast B (Matrix.of fun i j : Fin (P.n κ) => T.entry i.val j.val) hB)) :
    let n := P.n κ
    let R := MR07Shorten.shortenRoundBound n (intTableMaxColSqNorm (RowTable.ofMatrix B))
    let pSingle : ℝ := 1 / (12 * (2 * (P.β κ : ℝ) * (P.m κ : ℝ)) * ((κ + 1 : ℝ) ^ c))
    let entryMat : IntTable → Matrix (Fin n) (Fin n) ℤ :=
      fun U => Matrix.of fun i j => U.entry i.val j.val
    ((ProbComp.eval (mr07GIVPShortenStep P c F ⟨κ, RowTable.ofMatrix B⟩ T)).toOuterMeasure
      {T' | ¬ (MR07Shorten.sqNormProd (intColCast B (entryMat T') hB) ≤
        (13 / 16 : ℝ) ^ 2 * MR07Shorten.sqNormProd (intColCast B (entryMat T) hB))}).toReal ≤
      (1 - pSingle) ^ mr07AmpTrials (P.m κ) (P.β κ) κ c R := by
  intro n R pSingle entryMat
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  obtain ⟨hTeq, hliT, hdetT, hsubT⟩ := hT.props
  obtain ⟨hr, hc, hwf, hli, hmem⟩ := hT
  set B₀ : IntTable := RowTable.ofMatrix B
  set ε : ℝ := mr07Eps (P.m κ) (P.β κ) κ c
  have hε_pos : 0 < ε := mr07Eps_pos κ c hm hβ
  set S := intColCast B (entryMat T) hB
  have hval := (MR07Shorten.isSolution_givp_or_isValidInstance_incGDD
    (fun L => ZLattice.smoothingParameter L ε) ((P.β κ : ℝ) * Real.sqrt n) (intLattice B)
    S hli hmem).resolve_left hnotGIVP
  have hS_pos : 0 < ‖S‖ :=
    (norm_pos_iff.mpr (hli.ne_zero (Fin.cast (finrank_intLattice hB).symm ⟨0, hn⟩))).trans_le
      (norm_le_pi_norm _ _)
  obtain ⟨iStar, hiStar, hmax, horth, hlo, hhi⟩ :=
    ratOrthoTargetIntTable_spec_of_pos T hr hc hn hliT
  let iCast : Fin (Module.finrank ℤ (intLattice B)) := Fin.cast (finrank_intLattice hB).symm iStar
  set rSq : ℚ := ((intTableColSqNorm T iStar.val : ℕ) : ℚ) / 64
  have hr_eq : Real.sqrt (rSq : ℝ) = ‖S‖ / 8 := by
    rw [show (rSq : ℝ) = (‖S‖ / 8) ^ 2 by
      simp only [rSq, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat,
        intTableColSqNorm_cast_eq_norm_sq T hr iStar]
      rw [hmax, (norm_intColCast B _ hB).symm]
      ring, Real.sqrt_sq (by positivity)]
  have hr_pos : 0 < Real.sqrt (rSq : ℝ) := hr_eq ▸ (by positivity)
  have hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule
      (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
      (2 / (2 * Real.sqrt (rSq : ℝ) / ((P.β κ : ℝ) * Real.sqrt n))) 0 - 1 ≤ ε := by
    have hγ : (0 : ℝ) < (P.β κ : ℝ) * Real.sqrt n :=
      mul_pos (Nat.cast_pos.mpr hβ) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    rw [show 2 / (2 * Real.sqrt (rSq : ℝ) / ((P.β κ : ℝ) * Real.sqrt n)) =
      1 / (Real.sqrt (rSq : ℝ) / ((P.β κ : ℝ) * Real.sqrt n)) by field_simp]
    exact (ZLattice.smoothingParameter_le_iff (intLattice B) (by positivity) hε_pos).mp
      ((le_div_iff₀' hγ).mpr (hr_eq ▸ hval.radius_gt).le)
  obtain ⟨hε_le, hpSingle_le⟩ :=
    mr07_singleCall_succProb_ge (m := P.m κ) (β := P.β κ) κ c hm hβ hadv
    (mr07_singleCall_eta_le (n := n) (m := P.m κ) (β := P.β κ) κ c hn hm hβ)
  set L := mr07ErrBits n (P.m κ) (P.β κ) κ c
  let incInp : IncGDDInput :=
    ⟨κ, B₀, T, ratOrthoTargetIntTable T, rSq, mr07AmpTrials (P.m κ) (P.β κ) κ c R, L,
      mr07Prec n (P.m κ) (P.β κ) κ c, mr07MaxTrials n (P.m κ) (P.β κ) κ c, L⟩
  rw [show ProbComp.eval (mr07GIVPShortenStep P c F ⟨κ, B₀⟩ T) =
      (ProbComp.eval (mr07IncGDDReduction P F incInp)).map (guardedUpdateIntTable n T iStar.val) by
    simp only [mr07GIVPShortenStep, mr07ShortenIncInput, ProbComp.eval_bind,
      ProbComp.eval_pure, hiStar]
    rfl, PMF.toOuterMeasure_map_apply]
  refine le_trans ?_ (mr07IncGDDReduction_succProb_ge P F incInp hn hm hβ
    (by exact_mod_cast Real.sqrt_pos.mp hr_pos) (Nat.succ_le_of_lt (Nat.add_pos_right _ two_pos))
    (mr07_hprec_ok (n := n) (m := P.m κ) (β := P.β κ) κ c hn hm hβ)
    B (entryMat T) hB hdetT hsubT rfl hTeq (by norm_num : (0 : ℝ) < 8) hε_pos.le hε_le hq hdual
    hpSingle_le)
  refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun u hu ⟨hu_len, hu_sol⟩ => hu ?_
  rw [guardedUpdateIntTable_eq_shortenGuardedStep B hB T hr hc hwf iStar u hu_len hu_sol.mem]
  have hnorm_iStar : ‖S iCast‖ = ‖S‖ := (norm_intColCast B _ hB).symm ▸ hmax
  exact (MR07Shorten.shortenGuardedStep_of_incGDD hli hnorm_iStar
    (fun j hj => horth _ fun h => hj (Fin.ext (congrArg (fun x : Fin (P.n κ) => x.val) h)))
    ((norm_intColCast B _ hB).symm ▸ hlo.le) ((norm_intColCast B _ hB).symm ▸ hhi)
    (hr_eq ▸ hu_sol)).2

/-- Quantitative `GIVP` success probability lower bound (finite-parameter step toward
`[MicciancioRegev2007]` Lemma 5.10 and Corollary 5.13, §5.3, pp. 24–25): at any `κ` where
`64 * (P.n κ)^2 * P.m κ * (P.β κ)^2 ≤ (P.q κ)^2` and `1 / (κ + 1)^c ≤ sisEll2Advantage`, for every
full-rank `P.n κ × P.n κ` integer lattice basis `B`, `mr07GIVPReduction P c F ⟨κ, ofMatrix B⟩`
outputs a `GIVP^{η_ε}_{8 β √n}` solution on `intLattice B` with probability
`≥ 1 - (1 / 4) * 2 ^ (-κ)` at `ε := mr07Eps (P.m κ) (P.β κ) κ c`. -/
theorem mr07GIVPReduction_succProb_ge
    (P : SISParams) (c : ℕ) (F : P.Solver) (κ : ℕ)
    (hn : 1 ≤ P.n κ) (hm : 1 ≤ P.m κ) (hβ : 1 ≤ P.β κ)
    (hq : 64 * (P.n κ) ^ 2 * P.m κ * (P.β κ) ^ 2 ≤ (P.q κ) ^ 2)
    (hadv : 1 / ((κ + 1 : ℝ) ^ c) ≤ (sisEll2Advantage (P.q κ) (P.β κ : ℝ) (F κ) : ℝ))
    (B : Matrix (Fin (P.n κ)) (Fin (P.n κ)) ℤ) (hB : B.det ≠ 0) :
    let n := P.n κ
    let ε := mr07Eps (P.m κ) (P.β κ) κ c
    let φ : Submodule ℤ (EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun L => ZLattice.smoothingParameter L ε
    1 - (1 / 4 : ℝ) * (2 : ℝ) ^ (-(κ : ℤ)) ≤
      ((ProbComp.eval (mr07GIVPReduction P c F ⟨κ, RowTable.ofMatrix B⟩)).toOuterMeasure
        {T | ∃ S : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix S ∧
          GIVP.IsSolution φ (8 * (P.β κ : ℝ) * Real.sqrt n) (intLattice B)
            (intColCast B S hB)}).toReal := by
  intro n ε φ
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  set B₀ : IntTable := RowTable.ofMatrix B
  set R : ℕ := MR07Shorten.shortenRoundBound n (intTableMaxColSqNorm B₀)
  have hqR : 8 * (n : ℝ) * Real.sqrt (P.m κ) * (P.β κ : ℝ) ≤ (P.q κ : ℝ) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show (8 : ℝ) ^ 2 = 64 by norm_num]
      using Nat.cast_le (α := ℝ).mpr hq
  let entryMat (T : IntTable) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => T.entry i.val j.val
  let cols T := intColCast B (entryMat T) hB
  let Solves T := GIVP.IsSolution φ (8 * (P.β κ : ℝ) * Real.sqrt n) (intLattice B) (cols T)
  let potential T := MR07Shorten.sqNormProd (cols T)
  set pSingle : ℝ := 1 / (12 * (2 * (P.β κ : ℝ) * (P.m κ : ℝ)) * ((κ + 1 : ℝ) ^ c))
  have hp_le1 : pSingle ≤ 1 := (div_le_one (by positivity)).mpr <| by
    have h1 := one_le_mul_of_one_le_of_one_le
      (show (1 : ℝ) ≤ (P.β κ : ℝ) * (P.m κ : ℝ) by exact_mod_cast Nat.mul_le_mul hβ hm)
      (one_le_pow₀ (by linarith) : (1 : ℝ) ≤ (κ + 1 : ℝ) ^ c)
    linarith
  have hB₀_mat : (Matrix.of fun i j => B₀.entry i.val j.val) = B :=
    Matrix.ext fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt
  have hGood₀ : ShortenGood B hB B₀ := by
    refine ⟨rfl, rfl, RowTable.wellFormed_ofMatrix B, ?_, fun j => ?_⟩ <;> rw [hB₀_mat]
    · exact (linearIndependent_equiv (finCongr (finrank_intLattice hB))).mpr
        ((linearIndependent_intCol_iff_det_ne_zero B).mpr hB)
    · exact Submodule.subset_span ⟨Fin.cast (finrank_intLattice hB) j, rfl⟩
  have hPot_lb (T : IntTable) (hG : ShortenGood B hB T) : 1 ≤ potential T :=
    MR07Shorten.one_le_sqNormProd hG.2.2.2.1 fun i j =>
      Cslib.Algorithms.LatticeReduction.exists_int_inner_of_mem_span (fun a b =>
        ⟨∑ k : Fin n, B k b * B k a, by
          simp only [intCol, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
          push_cast
          rfl⟩) (hG.2.2.2.2 i) (hG.2.2.2.2 j)
  have hPot_end : ((13 / 16 : ℝ) ^ 2) ^ R * potential B₀ < 1 := by
    have hB_le : potential B₀ ≤ (intTableMaxColSqNorm B₀ : ℝ) ^ n := by
      have h1 := MR07Shorten.sqNormProd_le_pow (B := (intTableMaxColSqNorm B₀ : ℝ)) fun j => by
        let k : Fin n := Fin.cast (finrank_intLattice hB) j
        rw [show ‖cols B₀ j‖ ^ 2 = ((intTableColSqNorm B₀ k.val : ℕ) : ℝ) from
          (intTableColSqNorm_cast_eq_norm_sq B₀ rfl k).symm]
        exact_mod_cast intTableColSqNorm_le_max B₀ k.isLt
      exact h1.trans_eq (congrArg _ (finrank_intLattice hB))
    exact (mul_le_mul_of_nonneg_left hB_le (by positivity)).trans_lt
      (MR07Shorten.pow_shortenRoundBound_mul_lt_one hn)
  have hstep (T : IntTable) {T' : IntTable} (hGood : ShortenGood B hB T)
      (hT' : T' ∈ (ProbComp.eval (mr07GIVPShortenStep P c F ⟨κ, B₀⟩ T)).support) :
      ShortenGood B hB T' ∧ ‖cols T'‖ ≤ ‖cols T‖ := by
    obtain ⟨hTeq, -, hdetT, hsubT⟩ := hGood.props
    obtain ⟨hr, hc, hwf, hli, hmem⟩ := hGood
    rw [mr07GIVPShortenStep, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hT'
    obtain ⟨u, hu, hT'⟩ := hT'
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hT'
    subst hT'
    obtain ⟨hu_len, hu_mem⟩ := mem_support_mr07IncGDDReduction_mem_intLattice P F
      (mr07ShortenIncInput P c ⟨κ, B₀⟩ T) B (entryMat T) hB hdetT hsubT rfl hTeq hu
    let iStar : Fin n := ⟨intTableMaxSqNormIdx T,
      (intTableMaxSqNormIdx_lt T (by omega)).trans_eq hc⟩
    have hwf' := (guardedUpdateIntTable_invariants n T iStar.val u).2 ⟨hr, hc, hwf⟩
    have hinv :=
      guardedUpdateIntTable_eq_shortenGuardedStep B hB T hr hc hwf iStar u hu_len hu_mem ▸
        MR07Shorten.shortenGuardedStep_invariants hli hmem
          (Fin.cast (finrank_intLattice hB).symm iStar)
        (WithLp.toLp 2 fun i => (u.getD i.val 0 : ℝ))
    exact ⟨⟨hwf'.1, hwf'.2.1, hwf'.2.2.1, hinv.1, hinv.2.1⟩, hinv.2.2⟩
  let inv : ℕ → IntTable → Prop := fun i T =>
    ShortenGood B hB T ∧ (Solves T ∨ potential T ≤ ((13 / 16 : ℝ) ^ 2) ^ i * potential B₀)
  have hloop := ProbComp.iterate_failure_toReal_le_mul R (mr07GIVPShortenStep P c F ⟨κ, B₀⟩) B₀ inv
    ⟨hGood₀, Or.inr (by simp)⟩
    (pow_nonneg (sub_nonneg.mpr hp_le1) (mr07AmpTrials (P.m κ) (P.β κ) κ c R))
    fun i _ T ⟨hGood, hdisj⟩ => by
      by_cases hSol : Solves T
      · have hT := (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity)
            (ZLattice.smoothingParameter_nonneg (intLattice B) _))).mpr hSol.norm_le
        rw [Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
            (s := {T' | ¬ inv (i + 1) T'}) fun T' hT' hbad =>
            let ⟨hGood', hle⟩ := hstep T hGood hT'
            hbad ⟨hGood', Or.inl ⟨hGood'.2.2.2.1, hGood'.2.2.2.2,
              fun j => (norm_le_pi_norm _ j).trans (hle.trans hT)⟩⟩,
          ENNReal.toReal_zero]
        exact pow_nonneg (sub_nonneg.mpr hp_le1) _
      · exact le_trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono_on_support _
            fun T' hT' hbad hle => hbad ⟨(hstep T hGood hT').1, Or.inr ((hle.trans
              (mul_le_mul_of_nonneg_left (hdisj.resolve_left hSol) (by positivity))).trans_eq
              (by ring))⟩)
          (mr07GIVPShortenStep_drop_failure_le P c F κ hn hm hβ hqR hadv B hB T hGood
            fun h => hSol (by rwa [← mul_assoc] at h))
  have htot := (mr07_total_succProb_ge κ R (mr07_amp_round_failure_le κ c R hm hβ le_rfl hp_le1)).2
  set μ := ProbComp.eval (OracleComp.iterate R (mr07GIVPShortenStep P c F ⟨κ, B₀⟩) B₀)
  let Solved : Set IntTable := {T | ∃ S : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix S ∧
    GIVP.IsSolution φ (8 * (P.β κ : ℝ) * Real.sqrt n) (intLattice B) (intColCast B S hB)}
  have hfail := (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ (s := Solvedᶜ)
    (t := {T | ¬ inv R T}) fun T hT ⟨hGood, hdisj⟩ => hT <| hdisj.elim
      (fun h => ⟨entryMat T, hGood.props.1, h⟩)
      fun h => absurd (hPot_lb T hGood) (not_le.mpr (h.trans_lt hPot_end))).trans hloop
  change 1 - _ ≤ (μ.toOuterMeasure Solved).toReal
  linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ Solved]

end Cslib.Crypto.SIS.MR07
